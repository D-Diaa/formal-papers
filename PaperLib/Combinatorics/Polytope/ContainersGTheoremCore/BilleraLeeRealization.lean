module

public import PaperLib.Combinatorics.SimplePolytope.GTheorem
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.MomentCurve
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.PolytopeAlgebraBridge
import PaperLib.Combinatorics.Polytope.SimplePolytope.CyclicDual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Unconditional Geometric Realization of the Billera--Lee Theorem

This module completes the unconditional proof of the Billera--Lee (1981) sufficiency direction
of McMullen's $g$-theorem strictly under standard Lean axioms (`0` megatheorems, `0` custom
axioms).

Given any $d \ge 1$ and any sequence `f : ℕ → ℤ` satisfying `CombPolytope.IsMcMullenFVector d f`,
we handle the degenerate simplex case (`billeraLeeG d f 1 = 0`, including `d = 1`) via
`stdSimplex d`, and for `d ≥ 2`, `m = billeraLeeG d f 1 ≥ 1` we simultaneously construct the
even-dimensional slice polytope `P_even : GeomHPolytope (Fin n) (2 * k)` and odd-dimensional
cap polytope `P_odd : GeomHPolytope (Fin (n + 1)) (2 * k + 1)` (`k = d / 2`) from the
centered polar dual cyclic polytope `mcDual t` and separating vector `z'` of
`PaperLib.Combinatorics.Polytope.SimplePolytope.CyclicDual`. Using the Billera--Lee shelling
of the upper ball and Dehn--Sommerville symmetry (`PolytopeAlgebraBridge`), both polytopes
realize the target $h$-vector on `0 ≤ i ≤ k`, yielding the exact target $f$-vector in both
even and odd dimensions.

## Main Results

- `GeomHPolytope.exists_isCompactSimpleHPolytope_of_isMcMullenFVector_unconditional`:
  unconditional Billera--Lee sufficiency theorem under standard Lean axioms.
- `GeomHPolytope.exists_compactSimpleHPolytope_cube_three_unconditional`,
  `GeomHPolytope.exists_compactSimpleHPolytope_cube_four_unconditional`,
  `GeomHPolytope.exists_compactSimpleHPolytope_g153_four_unconditional`:
  concrete non-vacuity witnesses in dimensions `3` and `4`.
-/

public section

open Finset _root_.CombPolytope PaperLib.CombPolytope
open scoped Matrix

namespace PaperLib.GeomHPolytope
open PaperLib _root_.GeomHPolytope
open PaperLib.SimplePolytope (dotProduct_self_eq_zero_iff eq_smul_of_dotProduct_ker
  exists_activeFacets_eq_singleton_of_geomSimple ray_push_preserve_set
  exists_max_active_vertex_of_card_le mcCenter mcDual mcDual_normal mcDual_bound
  card_activeFacets_mcDual_le linearIndependent_mcDual_of_faceSet isBounded_mcDual
  mcDual_vertex_unique mcDual_z_dot_vertex_of_separating)

/-! ### 1. Unified slice-and-cap realization and Dehn--Sommerville $h$-vector identity -/

section UnifiedRealization

private lemma simple_isGaleEvenSubset_iff {n : ℕ} {F : Finset (Fin n)} :
    PaperLib.SimplePolytope.IsGaleEvenSubset F ↔ IsGaleEvenSubset F := by
  rw [PaperLib.SimplePolytope.isGaleEvenSubset_iff, isGaleEvenSubset_iff]

private lemma simple_isUpperGaleEven_iff {n : ℕ} {F : Finset (Fin n)} :
    PaperLib.SimplePolytope.IsUpperGaleEven F ↔ IsUpperGaleEven F := by
  rw [PaperLib.SimplePolytope.isUpperGaleEven_iff, isUpperGaleEven_iff,
    simple_isGaleEvenSubset_iff]

private lemma simple_facetPoly_eq {n : ℕ} (t : Fin n → ℝ) (F : Finset (Fin n)) :
    PaperLib.SimplePolytope.facetPoly t F = facetPoly t F := by
  rw [PaperLib.SimplePolytope.facetPoly_eq, facetPoly_def]

private lemma mcDual_z_dot_vertex {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    (hm : 1 ≤ billeraLeeG d f 1) :
    let k := d / 2
    let D := 2 * k + 1
    let m := billeraLeeG d f 1
    let n := m + 2 * k + 1
    let B_even := (billeraLeeOrderIdeal d f).image (billeraLeeFacet (2 * k) m)
    ∃ (t : Fin n → ℝ) (z' : Fin D → ℝ),
      StrictMono t ∧
      ∀ F : Finset (Fin n), F.card = D → IsGaleEvenSubset F →
        ∃ w : Fin D → ℝ,
          w ∈ (mcDual (D := D) t).carrier ∧
          (mcDual (D := D) t).activeFacets w = F ∧
          (F ∈ B_even → 1 < z' ⬝ᵥ w) ∧
          (F ∉ B_even → z' ⬝ᵥ w < 1) := by
  intro k D m n B_even
  obtain ⟨t, z, ht, hsep⟩ := exists_momentCurve_separating_billeraLeeFacets hf hm
  have hB_upper : ∀ F ∈ B_even, PaperLib.SimplePolytope.IsUpperGaleEven F := by
    intro F hFB
    obtain ⟨e, _, rfl⟩ := mem_image.mp hFB
    exact simple_isUpperGaleEven_iff.mpr (isUpperGaleEven_billeraLeeFacet_even k m e)
  have hsep' : ∀ F : Finset (Fin n), F.card = D → PaperLib.SimplePolytope.IsGaleEvenSubset F →
      let P := PaperLib.SimplePolytope.facetPoly t F
      let val := (∑ j : Fin D, P.coeff (j.val + 1) * z j) + P.coeff 0
      (F ∈ B_even → 0 < val) ∧
      (PaperLib.SimplePolytope.IsUpperGaleEven F → F ∉ B_even → val < 0) ∧
      (¬ PaperLib.SimplePolytope.IsUpperGaleEven F → 0 < val) := by
    intro F hFcard hFgale
    have h := hsep F hFcard (simple_isGaleEvenSubset_iff.mp hFgale)
    dsimp only at h ⊢
    rw [simple_facetPoly_eq]
    exact ⟨h.1, fun hU ↦ h.2.1 (simple_isUpperGaleEven_iff.mp hU),
      fun hnotU ↦ h.2.2 (mt simple_isUpperGaleEven_iff.mpr hnotU)⟩
  refine ⟨t, z - mcCenter (D := D) t, ht, fun F hFcard hFgale ↦ ?_⟩
  exact mcDual_z_dot_vertex_of_separating (by omega) ht hB_upper hsep'
    F hFcard (simple_isGaleEvenSubset_iff.mpr hFgale)

private lemma exists_mem_billeraLeeFacet_even {d : ℕ} (hd : 2 ≤ d)
    {f : ℕ → ℤ} (hf : IsMcMullenFVector d f) (_hm : 1 ≤ billeraLeeG d f 1) :
    let k := d / 2
    let m := billeraLeeG d f 1
    let n := m + 2 * k + 1
    ∀ i : Fin n, ∃ e ∈ billeraLeeOrderIdeal d f, i ∈ billeraLeeFacet (2 * k) m e := by
  intro k m n i
  by_cases him : m ≤ i.val
  · refine ⟨0, zero_mem_billeraLeeOrderIdeal d f, ?_⟩
    rw [mem_billeraLeeFacet_iff]
    by_cases hlast : i.val = m + 2 * k
    · exact Or.inr (Or.inl hlast)
    · have hj_lt : (i.val - m) / 2 < (2 * k) / 2 := by have := i.isLt; omega
      refine Or.inl ⟨⟨(i.val - m) / 2, hj_lt⟩, ?_⟩
      have hrk : billeraLeeRank (0 : Fin m →₀ ℕ) ((i.val - m) / 2) = m :=
        (billeraLeeRank_eq_m_iff 0 _).mpr (by simp)
      dsimp only; rw [billeraLeePairLeft_def, hrk]
      have hmod : (2 * k) % 2 = 0 := by omega
      rw [hmod]; omega
  · let a : Fin m := ⟨i.val, by omega⟩
    let e : Fin m →₀ ℕ := Finsupp.single a 1
    have he_mem : e ∈ billeraLeeOrderIdeal d f := by
      let U : Finset (Fin m →₀ ℕ) := Finset.univ.image fun b : Fin m ↦ Finsupp.single b 1
      have hsub : (billeraLeeOrderIdeal d f).filter (fun u ↦ u.degree = 1) ⊆ U := by
        intro u hu
        have hdeg1 : u.degree = 1 := (mem_filter.mp hu).2
        have hdeg_eq : u.degree = ∑ b : Fin m, u b := by
          rw [Finsupp.degree_apply]
          exact Finset.sum_subset (subset_univ _) fun _ _ hb ↦ by simpa using hb
        have hsum : ∑ b : Fin m, u b = 1 := by omega
        have hex : ∃ b : Fin m, 1 ≤ u b := by
          by_contra h; push Not at h
          have h0 : ∑ b : Fin m, u b = 0 := Finset.sum_eq_zero fun b _ ↦ by have := h b; omega
          omega
        obtain ⟨b, hb⟩ := hex
        have hu_eq : u = Finsupp.single b 1 := by
          have hsplit := Finset.add_sum_erase Finset.univ (fun c : Fin m ↦ u c) (mem_univ b)
          have hrest : ∑ c ∈ Finset.univ.erase b, u c = 0 := by omega
          ext c
          rw [Finsupp.single_apply]
          split_ifs with hcb
          · subst hcb; omega
          · exact Finset.sum_eq_zero_iff.mp hrest c (mem_erase.mpr ⟨Ne.symm hcb, mem_univ c⟩)
        exact mem_image.mpr ⟨b, mem_univ b, hu_eq.symm⟩
      have hUcard : U.card = m := by
        rw [Finset.card_image_of_injective _ (fun b₁ b₂ h ↦ by
          by_contra hne
          have h1 := congrArg (fun u : Fin m →₀ ℕ ↦ u b₁) h
          simp [hne] at h1), Finset.card_fin]
      have hFcard : ((billeraLeeOrderIdeal d f).filter fun u ↦ u.degree = 1).card = m :=
        card_filter_degree_billeraLeeOrderIdeal hf (by omega)
      have heq : (billeraLeeOrderIdeal d f).filter (fun u ↦ u.degree = 1) = U :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hUcard, hFcard])
      have heU : e ∈ U := mem_image.mpr ⟨a, mem_univ a, rfl⟩
      exact (mem_filter.mp (heq.symm ▸ heU)).1
    refine ⟨e, he_mem, ?_⟩
    rw [mem_billeraLeeFacet_iff]
    refine Or.inl ⟨⟨0, by omega⟩, Or.inl ?_⟩
    have hrk : billeraLeeRank e 0 = a.val := by
      have hpref : ∀ b : Fin m, billeraLeePrefixSum e b ≤ 0 ↔ b.val < a.val := fun b ↦ by
        rw [billeraLeePrefixSum_def]
        by_cases hab : a ≤ b
        · have hge : 1 ≤ ∑ c ∈ Finset.univ.filter (· ≤ b), e c := by
            have ha_mem : a ∈ Finset.univ.filter (· ≤ b) := mem_filter.mpr ⟨mem_univ a, hab⟩
            have := Finset.single_le_sum (f := fun c : Fin m ↦ e c) (fun _ _ ↦ Nat.zero_le _) ha_mem
            simpa [e] using this
          have : a.val ≤ b.val := hab
          constructor <;> intro <;> omega
        · have h0 : ∑ c ∈ Finset.univ.filter (· ≤ b), e c = 0 :=
            Finset.sum_eq_zero fun c hc ↦ by
              have hcb : c ≤ b := (mem_filter.mp hc).2
              have hne : a ≠ c := fun h ↦ hab (h ▸ hcb)
              simp [e, hne]
          have : b.val < a.val := not_le.mp hab
          constructor <;> intro <;> omega
      have hiff : ∀ b : Fin m, b.val < billeraLeeRank e 0 ↔ b.val < a.val := fun b ↦
        (billeraLeePrefixSum_le_iff_lt_billeraLeeRank e b 0).symm.trans (hpref b)
      have hle := billeraLeeRank_le e 0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_irrefl _ ((hiff ⟨billeraLeeRank e 0, lt_of_lt_of_le hlt a.isLt.le⟩).mpr hlt)
      · exact lt_irrefl _ ((hiff a).mp hgt)
    dsimp only; rw [billeraLeePairLeft_def, hrk]
    have hmod : (2 * k) % 2 = 0 := by omega
    dsimp only [a]; omega

private lemma exists_lower_galeEven_mem {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (i : Fin (m + 2 * k + 1)) :
    ∃ F : Finset (Fin (m + 2 * k + 1)),
      F.card = 2 * k + 1 ∧ IsGaleEvenSubset F ∧ ¬ IsUpperGaleEven F ∧ i ∈ F := by
  let n := m + 2 * k + 1
  by_cases hi : i.val ≤ 2 * k
  · let F : Finset (Fin n) := Finset.univ.filter fun j ↦ j.val ≤ 2 * k
    have hcard : F.card = 2 * k + 1 := by
      have hmap : F.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range (2 * k + 1) := by
        ext x; simp only [F, mem_map, mem_filter, mem_univ, true_and,
          Function.Embedding.coeFn_mk, mem_range]
        exact ⟨fun ⟨j, hj, h⟩ ↦ by omega,
          fun hx ↦ ⟨⟨x, by dsimp only [n]; omega⟩, by dsimp; omega, rfl⟩⟩
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, card_range]
    have hev_gt : ∀ u ∉ F, Even ((F.filter fun j ↦ u < j).card) := fun u hu ↦ by
      have hu_gt : 2 * k < u.val := by
        by_contra hle; exact hu (mem_filter.mpr ⟨mem_univ u, not_lt.mp hle⟩)
      have hemp : F.filter (u < ·) = ∅ := by
        ext j; simp only [F, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro hj hlt; have : u.val < j.val := hlt; omega
      rw [hemp, card_empty]; exact Even.zero
    have hgale : IsGaleEvenSubset F := by
      rw [isGaleEvenSubset_iff]; intro u hu v hv huv
      have hu_gt : 2 * k < u.val := by
        by_contra hle; exact (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ u, not_lt.mp hle⟩)
      have hemp : F.filter (fun j ↦ u < j ∧ j < v) = ∅ := by
        ext j; simp only [F, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro hj hlt _; have : u.val < j.val := hlt; omega
      rw [hemp, card_empty]; exact Even.zero
    have hnotU : ¬ IsUpperGaleEven F := fun hU ↦ by
      let u : Fin n := Fin.last (m + 2 * k)
      have hu : u ∉ F := by simp [F, u]; omega
      exact (Nat.not_odd_iff_even.mpr (hev_gt u hu)) ((isUpperGaleEven_iff.mp hU).2 u hu)
    exact ⟨F, hcard, hgale, hnotU, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  · let lo := i.val - (2 * k - 1)
    let B : Finset (Fin n) := Finset.univ.filter fun j ↦ lo ≤ j.val ∧ j.val ≤ i.val
    let F : Finset (Fin n) := insert 0 B
    have h0B : (0 : Fin n) ∉ B := by
      simp only [B, mem_filter, mem_univ, true_and, Fin.val_zero, lo]; omega
    have hBcard : B.card = 2 * k := by
      have hmap : B.map ⟨Fin.val, Fin.val_injective⟩ = Finset.Icc lo i.val := by
        ext x; simp only [B, mem_map, mem_filter, mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_Icc]
        exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hx ↦ ⟨⟨x, lt_of_le_of_lt hx.2 i.isLt⟩, hx, rfl⟩⟩
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap,
        Nat.card_Icc]; dsimp only [lo]; omega
    have hcard : F.card = 2 * k + 1 := by rw [Finset.card_insert_of_notMem h0B, hBcard]
    have hev_gt : ∀ u ∉ F, Even ((F.filter fun j ↦ u < j).card) := fun u hu ↦ by
      have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ mem_insert_self 0 B)
      have huB : u ∉ B := fun h ↦ hu (mem_insert_of_mem h)
      have hu_cases : u.val < lo ∨ i.val < u.val := by
        by_contra h; push Not at h
        exact huB (mem_filter.mpr ⟨mem_univ u, h.1, h.2⟩)
      rcases hu_cases with hlt | hgt
      · have heq : F.filter (u < ·) = B := by
          ext j; simp only [F, mem_filter, mem_insert, B, mem_univ, true_and]
          constructor
          · rintro ⟨rfl | hj, huj⟩
            · have : u.val < 0 := huj; omega
            · exact hj
          · intro hj; exact ⟨Or.inr hj, Fin.lt_def.mpr (by omega)⟩
        rw [heq, hBcard]; exact ⟨k, by ring⟩
      · have hemp : F.filter (u < ·) = ∅ := by
          ext j; simp only [F, mem_filter, mem_insert, B, mem_univ, true_and,
            notMem_empty, iff_false, not_and]
          rintro (rfl | hj) huj
          · have : u.val < 0 := huj; omega
          · have : u.val < j.val := huj; omega
        rw [hemp, card_empty]; exact Even.zero
    have hgale : IsGaleEvenSubset F := by
      rw [isGaleEvenSubset_iff]; intro u hu v hv huv
      have hsplit : F.filter (u < ·) = (F.filter fun j ↦ u < j ∧ j < v) ∪ F.filter (v < ·) := by
        ext j; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hjF, huj⟩
          rcases lt_trichotomy j v with hjv | rfl | hvj
          · exact Or.inl ⟨hjF, huj, hjv⟩
          · exact absurd hjF (mem_compl.mp hv)
          · exact Or.inr ⟨hjF, hvj⟩
        · rintro (⟨hjF, huj, _⟩ | ⟨hjF, hvj⟩)
          · exact ⟨hjF, huj⟩
          · exact ⟨hjF, huv.trans hvj⟩
      have hdisj : Disjoint (F.filter fun j ↦ u < j ∧ j < v) (F.filter (v < ·)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_filter.mp h1).2.2 (mem_filter.mp h2).2
      have hsum := congrArg Finset.card hsplit
      rw [Finset.card_union_of_disjoint hdisj] at hsum
      obtain ⟨r, hr⟩ := hev_gt u (mem_compl.mp hu)
      obtain ⟨s, hs⟩ := hev_gt v (mem_compl.mp hv)
      exact Nat.even_iff.mpr (by omega)
    have hnotU : ¬ IsUpperGaleEven F := fun hU ↦ by
      let u : Fin n := ⟨1, by dsimp only [n]; omega⟩
      have hu : u ∉ F := by
        simp only [F, mem_insert, B, mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.val_zero,
          u, lo]
        omega
      exact (Nat.not_odd_iff_even.mpr (hev_gt u hu)) ((isUpperGaleEven_iff.mp hU).2 u hu)
    exact ⟨F, hcard, hgale, hnotU, mem_insert_of_mem (mem_filter.mpr ⟨mem_univ i, by omega,
      le_rfl⟩)⟩

private lemma billeraLee_shelling_ridge_even {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (he : e ∈ billeraLeeOrderIdeal d f)
    {v : Fin (billeraLeeG d f 1 + 2 * (d / 2) + 1)}
    (hv : v ∈ billeraLeeRestriction (2 * (d / 2)) (billeraLeeG d f 1) e) :
    ∃ e' ∈ billeraLeeOrderIdeal d f, billeraLeeLt e' e ∧
      billeraLeeFacet (2 * (d / 2)) (billeraLeeG d f 1) e \ {v} ⊆
        billeraLeeFacet (2 * (d / 2)) (billeraLeeG d f 1) e' := by
  let m := billeraLeeG d f 1
  let k := d / 2
  rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hdeq : d = 2 * k := by omega
    obtain ⟨j, hje, hv_val⟩ := mem_billeraLeeRestriction_iff.mp hv
    have hv_lt : v.val < m + 2 * k + 1 := v.isLt
    let v' : Fin (m + d + 1) := ⟨v.val, by omega⟩
    have hv'_mem : v' ∈ billeraLeeRestriction d m e := by
      rw [mem_billeraLeeRestriction_iff]
      refine ⟨⟨j.val, by omega⟩, hje, ?_⟩
      dsimp only [v']; rw [hv_val, billeraLeePairLeft_def, billeraLeePairLeft_def]
      have h1 : d % 2 = 0 := by omega
      have h2 : (2 * k) % 2 = 0 := by omega
      omega
    obtain ⟨e', he'M, he'lt, hsub⟩ := billeraLee_shelling_ridge hf he hv'_mem
    refine ⟨e', he'M, he'lt, fun x hx ↦ ?_⟩
    obtain ⟨hxF, hxv⟩ := mem_sdiff.mp hx
    have hx_ne : x.val ≠ v.val := fun h ↦ hxv (mem_singleton.mpr (Fin.ext h))
    let x' : Fin (m + d + 1) := ⟨x.val, by have := x.isLt; omega⟩
    have hx'_in : x' ∈ billeraLeeFacet d m e \ {v'} := by
      refine mem_sdiff.mpr ⟨?_, fun h ↦ hx_ne (by
        have := congrArg Fin.val (mem_singleton.mp h); dsimp only [x', v'] at this; omega)⟩
      rw [mem_billeraLeeFacet_iff]
      rcases mem_billeraLeeFacet_iff.mp hxF with ⟨t, ht⟩ | hlast | ⟨hodd, _⟩
      · refine Or.inl ⟨⟨t.val, by omega⟩, ?_⟩
        dsimp only [x'] at ht ⊢
        rw [billeraLeePairLeft_def] at ht; rw [billeraLeePairLeft_def]
        have h1 : d % 2 = 0 := by omega
        have h2 : (2 * k) % 2 = 0 := by omega
        omega
      · exact Or.inr (Or.inl (by dsimp only [x']; omega))
      · omega
    have hx'F' := hsub hx'_in
    rw [mem_billeraLeeFacet_iff]
    rcases mem_billeraLeeFacet_iff.mp hx'F' with ⟨t, ht⟩ | hlast | ⟨hodd, _⟩
    · refine Or.inl ⟨⟨t.val, by omega⟩, ?_⟩
      dsimp only [x'] at ht ⊢
      rw [billeraLeePairLeft_def] at ht; rw [billeraLeePairLeft_def]
      have h1 : d % 2 = 0 := by omega
      have h2 : (2 * k) % 2 = 0 := by omega
      omega
    · exact Or.inr (Or.inl (by dsimp only [x'] at hlast; omega))
    · omega
  · have hdeq : d = 2 * k + 1 := by omega
    obtain ⟨j, hje, hv_val⟩ := mem_billeraLeeRestriction_iff.mp hv
    have hv_lt : v.val < m + 2 * k + 1 := v.isLt
    let v' : Fin (m + d + 1) := ⟨v.val + 1, by omega⟩
    have hv'_mem : v' ∈ billeraLeeRestriction d m e := by
      rw [mem_billeraLeeRestriction_iff]
      refine ⟨⟨j.val, by omega⟩, hje, ?_⟩
      dsimp only [v']; rw [hv_val, billeraLeePairLeft_def, billeraLeePairLeft_def]
      have h1 : d % 2 = 1 := by omega
      have h2 : (2 * k) % 2 = 0 := by omega
      omega
    obtain ⟨e', he'M, he'lt, hsub⟩ := billeraLee_shelling_ridge hf he hv'_mem
    refine ⟨e', he'M, he'lt, fun x hx ↦ ?_⟩
    obtain ⟨hxF, hxv⟩ := mem_sdiff.mp hx
    have hx_ne : x.val ≠ v.val := fun h ↦ hxv (mem_singleton.mpr (Fin.ext h))
    let x' : Fin (m + d + 1) := ⟨x.val + 1, by have := x.isLt; omega⟩
    have hx'_in : x' ∈ billeraLeeFacet d m e \ {v'} := by
      refine mem_sdiff.mpr ⟨?_, fun h ↦ hx_ne (by
        have := congrArg Fin.val (mem_singleton.mp h); dsimp only [x', v'] at this; omega)⟩
      rw [mem_billeraLeeFacet_iff]
      rcases mem_billeraLeeFacet_iff.mp hxF with ⟨t, ht⟩ | hlast | ⟨hodd, _⟩
      · refine Or.inl ⟨⟨t.val, by omega⟩, ?_⟩
        dsimp only [x'] at ht ⊢
        rw [billeraLeePairLeft_def] at ht; rw [billeraLeePairLeft_def]
        have h1 : d % 2 = 1 := by omega
        have h2 : (2 * k) % 2 = 0 := by omega
        omega
      · exact Or.inr (Or.inl (by dsimp only [x']; omega))
      · omega
    have hx'F' := hsub hx'_in
    rw [mem_billeraLeeFacet_iff]
    rcases mem_billeraLeeFacet_iff.mp hx'F' with ⟨t, ht⟩ | hlast | ⟨_, h0⟩
    · refine Or.inl ⟨⟨t.val, by omega⟩, ?_⟩
      dsimp only [x'] at ht ⊢
      rw [billeraLeePairLeft_def] at ht; rw [billeraLeePairLeft_def]
      have h1 : d % 2 = 1 := by omega
      have h2 : (2 * k) % 2 = 0 := by omega
      omega
    · exact Or.inr (Or.inl (by dsimp only [x'] at hlast; omega))
    · dsimp only [x'] at h0; omega

private lemma exists_min_billeraLeeLt {m : ℕ} {T : Finset (Fin m →₀ ℕ)} (hT : T.Nonempty) :
    ∃ e ∈ T, ∀ e' ∈ T, e' ≠ e → billeraLeeLt e e' := by
  induction T using Finset.induction_on with
  | empty => exact absurd rfl hT.ne_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, mem_singleton_self a, fun e' he' hne ↦ absurd (mem_singleton.mp he') hne⟩
    · obtain ⟨b, hb, hmin⟩ := ih hsne
      rcases billeraLeeLt_trichotomous a b with hab | rfl | hba
      · refine ⟨a, mem_insert_self a s, fun e' he' hne ↦ ?_⟩
        rcases mem_insert.mp he' with rfl | he's
        · exact absurd rfl hne
        · rcases eq_or_ne e' b with rfl | hneb
          · exact hab
          · exact billeraLeeLt_trans hab (hmin e' he's hneb)
      · exact absurd hb ha
      · refine ⟨b, mem_insert_of_mem hb, fun e' he' hne ↦ ?_⟩
        rcases mem_insert.mp he' with rfl | he's
        · exact hba
        · exact hmin e' he's hne

private lemma hPoly_billeraLeeBall_even {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f) :
    let k := d / 2
    let D := 2 * k + 1
    let m := billeraLeeG d f 1
    let B_ball := ((billeraLeeOrderIdeal d f).image (billeraLeeFacet (2 * k) m)).biUnion
      Finset.powerset
    ∑ σ ∈ B_ball, (Polynomial.X - 1 : Polynomial ℤ) ^ (D - σ.card) =
      ∑ r ∈ range (k + 1), Polynomial.C (billeraLeeG d f r : ℤ) * Polynomial.X ^ (D - r) := by
  classical
  intro k D m B_ball
  let M := billeraLeeOrderIdeal d f
  let I : (Fin m →₀ ℕ) → Finset (Finset (Fin (m + 2 * k + 1))) := fun e ↦
    (billeraLeeFacet (2 * k) m e).powerset.filter (billeraLeeRestriction (2 * k) m e ⊆ ·)
  have hpart : B_ball = M.biUnion I := by
    ext σ
    simp only [B_ball, mem_biUnion, mem_image, mem_powerset, I, mem_filter]
    constructor
    · rintro ⟨_, ⟨e₀, he₀M, rfl⟩, hσF₀⟩
      let T := M.filter fun e ↦ σ ⊆ billeraLeeFacet (2 * k) m e
      have hTne : T.Nonempty := ⟨e₀, mem_filter.mpr ⟨he₀M, hσF₀⟩⟩
      obtain ⟨e, heT, hmin⟩ := exists_min_billeraLeeLt hTne
      obtain ⟨heM, hσF⟩ := mem_filter.mp heT
      refine ⟨e, heM, hσF, fun v hvR ↦ ?_⟩
      by_contra hvσ
      obtain ⟨e', he'M, he'lt, hsub⟩ := billeraLee_shelling_ridge_even hf heM hvR
      have hσF' : σ ⊆ billeraLeeFacet (2 * k) m e' := fun x hx ↦
        hsub (mem_sdiff.mpr ⟨hσF hx, fun h ↦ hvσ (mem_singleton.mp h ▸ hx)⟩)
      have he'T : e' ∈ T := mem_filter.mpr ⟨he'M, hσF'⟩
      have hne : e' ≠ e := fun h ↦ billeraLeeLt_irrefl e (h ▸ he'lt)
      exact billeraLeeLt_irrefl e (billeraLeeLt_trans (hmin e' he'T hne) he'lt)
    · rintro ⟨e, heM, hσF, _⟩
      exact ⟨billeraLeeFacet (2 * k) m e, ⟨e, heM, rfl⟩, hσF⟩
  have hdisj : (M : Set (Fin m →₀ ℕ)).PairwiseDisjoint I := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hσ₁ hσ₂
    obtain ⟨hσF₁, hR₁σ⟩ := mem_filter.mp hσ₁
    obtain ⟨hσF₂, hR₂σ⟩ := mem_filter.mp hσ₂
    have hd1 : e₁.degree ≤ (2 * k) / 2 := by
      have := degree_le_of_mem_billeraLeeOrderIdeal hf he₁; omega
    have hd2 : e₂.degree ≤ (2 * k) / 2 := by
      have := degree_le_of_mem_billeraLeeOrderIdeal hf he₂; omega
    rcases billeraLeeLt_trichotomous e₁ e₂ with h12 | rfl | h21
    · obtain ⟨v, hvR, hvF⟩ := billeraLee_shelling_inter (d := 2 * k) hd2 h12
      exact hvF ((mem_powerset.mp hσF₁) (hR₂σ hvR))
    · exact hne rfl
    · obtain ⟨v, hvR, hvF⟩ := billeraLee_shelling_inter (d := 2 * k) hd1 h21
      exact hvF ((mem_powerset.mp hσF₂) (hR₁σ hvR))
  have hI_sum : ∀ e ∈ M,
      ∑ σ ∈ I e, (Polynomial.X - 1 : Polynomial ℤ) ^ (D - σ.card) =
        (Polynomial.X : Polynomial ℤ) ^ (D - e.degree) := by
    intro e heM
    let F := billeraLeeFacet (2 * k) m e
    let R := billeraLeeRestriction (2 * k) m e
    let S := F \ R
    have hRF : R ⊆ F := billeraLeeRestriction_subset_facet (2 * k) m e
    have hFcard : F.card = D := card_billeraLeeFacet (2 * k) m e
    have hdeg_le : e.degree ≤ (2 * k) / 2 := by
      have hdeg := degree_le_of_mem_billeraLeeOrderIdeal hf heM
      omega
    have hRcard : R.card = e.degree := card_billeraLeeRestriction (d := 2 * k) hdeg_le
    have hScard : S.card = D - e.degree := by
      rw [Finset.card_sdiff_of_subset hRF, hFcard, hRcard]
    have hbij : ∑ σ ∈ I e, (Polynomial.X - 1 : Polynomial ℤ) ^ (D - σ.card) =
        ∑ τ ∈ S.powerset, (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - τ.card) := by
      refine Finset.sum_bij (fun σ _ ↦ σ \ R) ?_ ?_ ?_ ?_
      · intro σ hσ; obtain ⟨hσF, _⟩ := mem_filter.mp hσ
        exact mem_powerset.mpr (Finset.sdiff_subset_sdiff (mem_powerset.mp hσF) Subset.rfl)
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        rw [← Finset.sdiff_union_of_subset (mem_filter.mp hσ₁).2, heq,
          Finset.sdiff_union_of_subset (mem_filter.mp hσ₂).2]
      · intro τ hτ; have hτS := mem_powerset.mp hτ
        have hdisj' : Disjoint τ R := Disjoint.mono_left hτS Finset.sdiff_disjoint
        exact ⟨τ ∪ R, mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hτS.trans sdiff_subset) hRF),
          subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj'⟩
      · intro σ hσ; obtain ⟨hσF, hRσ⟩ := mem_filter.mp hσ
        have h1 := Finset.card_le_card (mem_powerset.mp hσF)
        have h2 := Finset.card_sdiff_of_subset hRσ
        have h3 := Finset.card_le_card hRσ
        congr 1; rw [hScard, h2, ← hRcard]; dsimp only [R] at *; omega
    rw [hbij, ← hScard]
    have hgrp := Finset.sum_fiberwise_of_maps_to (s := S.powerset) (t := range (S.card + 1))
      (g := Finset.card) (f := fun τ ↦ (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - τ.card))
      fun τ hτ ↦ mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (mem_powerset.mp hτ)))
    rw [← hgrp]
    have hbin := (Commute.all (1 : Polynomial ℤ) (Polynomial.X - 1)).add_pow S.card
    simp only [one_pow, one_mul, add_sub_cancel] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (S.powerset.filter fun τ ↦ τ.card = j).card = S.card.choose j := by
      rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    trans ∑ _τ ∈ S.powerset.filter (fun τ ↦ τ.card = j),
        (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - j)
    · exact Finset.sum_congr rfl fun τ hτ ↦ by rw [(mem_filter.mp hτ).2]
    · rw [Finset.sum_const, hc, nsmul_eq_mul]; ring
  rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hI_sum]
  have hgrp := Finset.sum_fiberwise_of_maps_to (s := M) (t := range (k + 1))
    (g := Finsupp.degree) (f := fun e ↦ (Polynomial.X : Polynomial ℤ) ^ (D - e.degree))
    fun e he ↦ mem_range.mpr (Nat.lt_succ_of_le (degree_le_of_mem_billeraLeeOrderIdeal hf he))
  rw [← hgrp]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
  trans ∑ _e ∈ M.filter (fun e ↦ e.degree = r), (Polynomial.X : Polynomial ℤ) ^ (D - r)
  · exact Finset.sum_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2]
  · rw [Finset.sum_const, card_filter_degree_billeraLeeOrderIdeal hf hr_le, nsmul_eq_mul,
      Polynomial.C_eq_natCast]

private lemma exists_billeraLee_pair_realization {d : ℕ} (hd : 2 ≤ d)
    {f : ℕ → ℤ} (hf : IsMcMullenFVector d f) (hm : 1 ≤ billeraLeeG d f 1) :
    let k := d / 2
    let D := 2 * k + 1
    let m := billeraLeeG d f 1
    let n := m + 2 * k + 1
    ∃ (P_even : GeomHPolytope (Fin n) (2 * k)) (P_odd : GeomHPolytope (Fin (n + 1)) D),
      P_even.IsCompactSimpleHPolytope ∧
      P_odd.IsCompactSimpleHPolytope ∧
      (∀ i ≤ k, (CombPolytope.mk (2 * k) P_even.geomNerve).hVector i = mcmullenG d f i) ∧
      (∀ i ≤ k, (CombPolytope.mk D P_odd.geomNerve).hVector i = mcmullenG d f i) := by
  classical
  intro k D m n
  let B_even := (billeraLeeOrderIdeal d f).image (billeraLeeFacet (2 * k) m)
  let B_ball := B_even.biUnion Finset.powerset
  have hk : 1 ≤ k := by omega
  have hn : D + 1 ≤ n := by omega
  obtain ⟨t, z', ht, hvert⟩ := mcDual_z_dot_vertex hf hm
  have hF0_mem : billeraLeeFacet (2 * k) m 0 ∈ B_even :=
    mem_image.mpr ⟨0, zero_mem_billeraLeeOrderIdeal d f, rfl⟩
  obtain ⟨w₀, hw₀P, _, hw₀_gt, _⟩ := hvert (billeraLeeFacet (2 * k) m 0)
    (card_billeraLeeFacet (2 * k) m 0) (isGaleEvenSubset_billeraLeeFacet (2 * k) m 0)
  have hz'w₀ : 1 < z' ⬝ᵥ w₀ := hw₀_gt hF0_mem
  have hz'_ne : z' ≠ 0 := fun h ↦ by rw [h, zero_dotProduct] at hz'w₀; linarith
  let y₀ : Fin D → ℝ := (z' ⬝ᵥ w₀)⁻¹ • w₀
  have hy₀_z : z' ⬝ᵥ y₀ = 1 := by
    dsimp only [y₀]; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (by linarith)]
  have hy₀_int : ∀ i : Fin n, (mcDual (D := D) t).normal i ⬝ᵥ y₀ < 1 := fun i ↦ by
    dsimp only [y₀]; rw [dotProduct_smul, smul_eq_mul]
    have h1 : (mcDual (D := D) t).normal i ⬝ᵥ w₀ ≤ 1 := by
      simpa using mem_carrier_iff.mp hw₀P i
    have hpos : 0 < (z' ⬝ᵥ w₀)⁻¹ := inv_pos.mpr (by linarith)
    have hlt1 : (z' ⬝ᵥ w₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz'w₀
    nlinarith
  let zLin : (Fin D → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ z' ⬝ᵥ u
      map_add' := fun x y ↦ dotProduct_add z' x y
      map_smul' := fun r x ↦ by simp [dotProduct_smul] }
  have hker_rank : Module.finrank ℝ (LinearMap.ker zLin) = 2 * k := by
    have hrk := LinearMap.finrank_range_add_finrank_ker zLin
    have hsurj : LinearMap.range zLin = ⊤ := by
      rw [eq_top_iff]; intro r _
      have hzz : z' ⬝ᵥ z' ≠ 0 := fun h ↦ hz'_ne ((dotProduct_self_eq_zero_iff z').mp h)
      refine ⟨(r / (z' ⬝ᵥ z')) • z', ?_⟩
      change z' ⬝ᵥ ((r / (z' ⬝ᵥ z')) • z') = r
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hzz]
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    omega
  let φ : (Fin (2 * k) → ℝ) ≃ₗ[ℝ] LinearMap.ker zLin :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hker_rank])
  let P_even : GeomHPolytope (Fin n) (2 * k) :=
    { normal := fun i a ↦ (mcDual (D := D) t).normal i ⬝ᵥ (φ (Pi.single a 1)).1
      bound := fun i ↦ 1 - (mcDual (D := D) t).normal i ⬝ᵥ y₀ }
  let P_odd : GeomHPolytope (Fin (n + 1)) D :=
    { normal := Fin.cases (-z') (mcDual (D := D) t).normal
      bound := Fin.cases (-1) (fun _ ↦ 1) }
  have hPe_dot : ∀ (i : Fin n) (x : Fin (2 * k) → ℝ),
      P_even.normal i ⬝ᵥ x = (mcDual (D := D) t).normal i ⬝ᵥ (φ x).1 := fun i x ↦ by
    have hx_eq : x = ∑ a : Fin (2 * k), x a • Pi.single a (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx_eq, map_sum]
    simp only [P_even, dotProduct, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hψ_z : ∀ x : Fin (2 * k) → ℝ, z' ⬝ᵥ (y₀ + (φ x).1) = 1 := fun x ↦ by
    have h0 : z' ⬝ᵥ (φ x).1 = 0 := LinearMap.mem_ker.mp (φ x).2
    rw [dotProduct_add, hy₀_z, h0, add_zero]
  have hψ_carrier : ∀ x : Fin (2 * k) → ℝ,
      x ∈ P_even.carrier ↔ y₀ + (φ x).1 ∈ (mcDual (D := D) t).carrier := fun x ↦ by
    simp only [mem_carrier_iff, mcDual_bound]
    refine forall_congr' fun i ↦ ?_
    rw [hPe_dot i x, dotProduct_add]; dsimp only [P_even]
    constructor <;> intro h <;> linarith
  have hψ_faceSet : ∀ (σ : Finset (Fin n)) (x : Fin (2 * k) → ℝ),
      x ∈ P_even.faceSet σ ↔ y₀ + (φ x).1 ∈ (mcDual (D := D) t).faceSet σ := fun σ x ↦ by
    simp only [mem_faceSet_iff, hψ_carrier, mcDual_bound]
    refine and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
    rw [hPe_dot i x, dotProduct_add]; dsimp only [P_even]
    constructor <;> intro h <;> linarith
  have hψ_surj : ∀ y : Fin D → ℝ, z' ⬝ᵥ y = 1 → ∃ x : Fin (2 * k) → ℝ, y₀ + (φ x).1 = y := by
    intro y hyz
    have hmem : y - y₀ ∈ LinearMap.ker zLin := by
      rw [LinearMap.mem_ker]; change z' ⬝ᵥ (y - y₀) = 0
      rw [dotProduct_sub, hyz, hy₀_z, sub_self]
    refine ⟨φ.symm ⟨y - y₀, hmem⟩, ?_⟩
    have h2 : (φ (φ.symm ⟨y - y₀, hmem⟩)).1 = y - y₀ :=
      congrArg Subtype.val (φ.apply_symm_apply ⟨y - y₀, hmem⟩)
    rw [h2]; abel
  have hPo_carrier : ∀ y : Fin D → ℝ,
      y ∈ P_odd.carrier ↔ y ∈ (mcDual (D := D) t).carrier ∧ 1 ≤ z' ⬝ᵥ y := fun y ↦ by
    simp only [mem_carrier_iff, P_odd, mcDual_bound]
    constructor
    · intro h
      refine ⟨fun i ↦ by simpa using h i.succ, ?_⟩
      have h0 := h 0; simp only [Fin.cases_zero] at h0; rw [neg_dotProduct] at h0; linarith
    · rintro ⟨hyC, hyz⟩ j
      refine Fin.cases ?_ (fun i ↦ by simpa using hyC i) j
      simp only [Fin.cases_zero]; rw [neg_dotProduct]; linarith
  have hPo_act0 : ∀ y : Fin D → ℝ, (0 : Fin (n + 1)) ∈ P_odd.activeFacets y ↔ z' ⬝ᵥ y = 1 := by
    intro y; simp only [mem_activeFacets_iff, P_odd, Fin.cases_zero]; rw [neg_dotProduct]
    constructor <;> intro h <;> linarith
  have hPo_actS : ∀ (y : Fin D → ℝ) (i : Fin n),
      i.succ ∈ P_odd.activeFacets y ↔ i ∈ (mcDual (D := D) t).activeFacets y := fun y i ↦ by
    simp [mem_activeFacets_iff, P_odd]
  let succPart (τ : Finset (Fin (n + 1))) : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ i.succ ∈ τ
  have hτ_not0 : ∀ {τ : Finset (Fin (n + 1))}, (0 : Fin (n + 1)) ∉ τ →
      τ = (succPart τ).map (Fin.succEmb n) := fun {τ} h0 ↦ by
    ext j; simp only [mem_map, succPart, mem_filter, mem_univ, true_and, Fin.succEmb]
    refine Fin.cases ⟨fun h ↦ absurd h h0, fun ⟨i, _, hi⟩ ↦ absurd hi (Fin.succ_ne_zero i)⟩
      (fun i ↦ ⟨fun h ↦ ⟨i, h, rfl⟩, fun ⟨a, ha, h⟩ ↦ Fin.succ_injective _ h ▸ ha⟩) j
  have hτ_in0 : ∀ {τ : Finset (Fin (n + 1))}, (0 : Fin (n + 1)) ∈ τ →
      τ = insert 0 ((succPart τ).map (Fin.succEmb n)) := fun {τ} h0 ↦ by
    ext j; simp only [mem_insert, mem_map, succPart, mem_filter, mem_univ, true_and, Fin.succEmb]
    refine Fin.cases ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h0⟩
      (fun i ↦ ⟨fun h ↦ Or.inr ⟨i, h, rfl⟩,
        fun h ↦ h.elim (fun h' ↦ absurd h' (Fin.succ_ne_zero i))
          (fun ⟨a, ha, h'⟩ ↦ Fin.succ_injective _ h' ▸ ha)⟩) j
  have halpha_zero : ∀ {S : Finset (Fin n)} {y : Fin D → ℝ} {c : S → ℝ} {α : ℝ},
      y ∈ (mcDual (D := D) t).faceSet S → z' ⬝ᵥ y = 1 →
      (∑ i : S, c i • (mcDual (D := D) t).normal i.1) = α • z' → α = 0 := by
    intro S y c α hyS hyz hw_eq
    have hdot_S : ∀ x ∈ (mcDual (D := D) t).faceSet S,
        (∑ i : S, c i • (mcDual (D := D) t).normal i.1) ⬝ᵥ x = ∑ i : S, c i := fun x hx ↦ by
      calc (∑ i : S, c i • (mcDual (D := D) t).normal i.1) ⬝ᵥ x
          = ∑ i : S, c i * ((mcDual (D := D) t).normal i.1 ⬝ᵥ x) := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ i : S, c i := Finset.sum_congr rfl fun i _ ↦ by
            rw [(mem_faceSet_iff.mp hx).2 i.1 i.2, mcDual_bound, mul_one]
    have hsum_y : ∑ i : S, c i = α := by
      have h1 := hdot_S y hyS; rw [hw_eq, smul_dotProduct, hyz, smul_eq_mul,
        mul_one] at h1; exact h1.symm
    obtain ⟨v_vert, hv_face, hv_card⟩ :=
      exists_max_active_vertex_of_card_le (isBounded_mcDual hn ht)
        (fun x _ ↦ card_activeFacets_mcDual_le ht) ⟨y, hyS⟩
    let F := (mcDual (D := D) t).activeFacets v_vert
    have hFgale := simple_isGaleEvenSubset_iff.mp
      (PaperLib.SimplePolytope.isGaleEvenSubset_of_mcDual_vertex hn ht
        (mem_faceSet_iff.mp hv_face).1 hv_card)
    obtain ⟨wF, hwFP, hwFA, hwF_gt, hwF_lt⟩ := hvert F hv_card hFgale
    have hv_eq : v_vert = wF :=
      mcDual_vertex_unique ht hv_card
        ((subset_activeFacets_iff_mem_faceSet (mem_faceSet_iff.mp hv_face).1).mp Subset.rfl)
        ((subset_activeFacets_iff_mem_faceSet hwFP).mp (hwFA ▸ Subset.rfl))
    have hzwF_ne : z' ⬝ᵥ wF ≠ 1 :=
      (Classical.em (F ∈ B_even)).elim (fun h ↦ (hwF_gt h).ne') (fun h ↦ (hwF_lt h).ne)
    have hsum_v : ∑ i : S, c i = α * (z' ⬝ᵥ wF) := by
      have h1 := hdot_S v_vert hv_face; rw [hw_eq, smul_dotProduct, hv_eq, smul_eq_mul] at h1
      exact h1.symm
    have hmul : α * (z' ⬝ᵥ wF - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hzwF_ne)
  -- 1. P_even properties
  have hPe_bd : Bornology.IsBounded P_even.carrier := by
    let φ_inv : LinearMap.ker zLin →L[ℝ] (Fin (2 * k) → ℝ) :=
      φ.symm.toLinearMap.toContinuousLinearMap
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin D → ℝ)).mp
      (isBounded_mcDual hn ht)
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (2 * k) → ℝ)]
    refine ⟨‖φ_inv‖ * (R + ‖y₀‖), fun x hx ↦ ?_⟩
    have hy_norm : ‖y₀ + (φ x).1‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ((hψ_carrier x).mp hx)
    have hφ_norm : ‖φ x‖ ≤ R + ‖y₀‖ := by
      have h1 : ‖(φ x).1‖ ≤ ‖y₀ + (φ x).1‖ + ‖y₀‖ := by
        simpa using norm_sub_le (y₀ + (φ x).1) y₀
      change ‖(φ x).1‖ ≤ R + ‖y₀‖
      linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_eq : x = φ_inv (φ x) := by simp [φ_inv]
    rw [hx_eq]
    exact (φ_inv.le_opNorm (φ x)).trans (mul_le_mul_of_nonneg_left hφ_norm (norm_nonneg _))
  have hPe_int : P_even.strictInterior.Nonempty :=
    ⟨0, mem_strictInterior_iff.mpr fun i ↦ by
      rw [hPe_dot i 0, map_zero]; simp only [ZeroMemClass.coe_zero, dotProduct_zero, P_even]
      linarith [hy₀_int i]⟩
  have hPe_simple : ∀ σ : Finset (Fin n), (P_even.faceSet σ).Nonempty →
      LinearIndependent ℝ (fun i : σ ↦ P_even.normal i.1) := by
    intro σ ⟨x, hx⟩
    have hy_face := (hψ_faceSet σ x).mp hx
    have hli_mc := linearIndependent_mcDual_of_faceSet ht ⟨_, hy_face⟩
    rw [Fintype.linearIndependent_iff]; intro c hc
    let w : Fin D → ℝ := ∑ i : σ, c i • (mcDual (D := D) t).normal i.1
    have hw_ker : ∀ u : Fin D → ℝ, z' ⬝ᵥ u = 0 → w ⬝ᵥ u = 0 := by
      intro u huz
      let x' := φ.symm ⟨u, huz⟩
      have hx' : (φ x').1 = u := congrArg Subtype.val (φ.apply_symm_apply ⟨u, huz⟩)
      have hdot : (∑ i : σ, c i • P_even.normal i.1) ⬝ᵥ x' = 0 := by rw [hc]; simp
      calc w ⬝ᵥ u = (∑ i : σ, c i • (mcDual (D := D) t).normal i.1) ⬝ᵥ (φ x').1 := by rw [hx']
        _ = ∑ i : σ, c i * ((mcDual (D := D) t).normal i.1 ⬝ᵥ (φ x').1) := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ i : σ, c i * (P_even.normal i.1 ⬝ᵥ x') :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hPe_dot i.1 x']
        _ = (∑ i : σ, c i • P_even.normal i.1) ⬝ᵥ x' := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := hdot
    obtain ⟨α, hα⟩ := eq_smul_of_dotProduct_ker hz'_ne hw_ker
    have hα0 : α = 0 := halpha_zero hy_face (hψ_z x) hα
    rw [hα0, zero_smul] at hα
    exact Fintype.linearIndependent_iff.mp hli_mc c hα
  have hPe_irred : ∀ i : Fin n, ∃ x ∈ P_even.carrier, P_even.activeFacets x = {i} := by
    intro i
    obtain ⟨e₁, he₁M, hiF₁⟩ := exists_mem_billeraLeeFacet_even hd hf hm i
    let F₁ := billeraLeeFacet (2 * k) m e₁
    have hF₁B : F₁ ∈ B_even := mem_image.mpr ⟨e₁, he₁M, rfl⟩
    obtain ⟨w₁, hw₁P, hw₁A, hw₁_gt, _⟩ := hvert F₁ (card_billeraLeeFacet (2 * k) m e₁)
      (isGaleEvenSubset_billeraLeeFacet (2 * k) m e₁)
    obtain ⟨F₂, hF₂card, hF₂gale, hF₂notU, hiF₂⟩ := exists_lower_galeEven_mem hk hm i
    have hF₂notB : F₂ ∉ B_even := fun h ↦ by
      obtain ⟨e₂, _, rfl⟩ := mem_image.mp h
      exact hF₂notU (isUpperGaleEven_billeraLeeFacet_even k m e₂)
    obtain ⟨w₂, hw₂P, hw₂A, _, hw₂_lt⟩ := hvert F₂ hF₂card hF₂gale
    have hzw₁ : 1 < z' ⬝ᵥ w₁ := hw₁_gt hF₁B
    have hzw₂ : z' ⬝ᵥ w₂ < 1 := hw₂_lt hF₂notB
    let α : ℝ := (1 - z' ⬝ᵥ w₂) / (z' ⬝ᵥ w₁ - z' ⬝ᵥ w₂)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hα1 : 0 ≤ 1 - α := by
      have : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
    let y_i : Fin D → ℝ := α • w₁ + (1 - α) • w₂
    have hy_iz : z' ⬝ᵥ y_i = 1 := by
      simp only [y_i, dotProduct_add, dotProduct_smul, smul_eq_mul, α]
      have hne : z' ⬝ᵥ w₁ - z' ⬝ᵥ w₂ ≠ 0 := by linarith
      field_simp; ring
    have hy_iface : y_i ∈ (mcDual (D := D) t).faceSet {i} :=
      (mcDual (D := D) t).convex_faceSet {i}
        ((subset_activeFacets_iff_mem_faceSet hw₁P).mp
          (hw₁A ▸ Finset.singleton_subset_iff.mpr hiF₁))
        ((subset_activeFacets_iff_mem_faceSet hw₂P).mp
          (hw₂A ▸ Finset.singleton_subset_iff.mpr hiF₂))
        hα0 hα1 (by ring)
    obtain ⟨x_i, hx_i⟩ := hψ_surj y_i hy_iz
    exact exists_activeFacets_eq_singleton_of_geomSimple hPe_simple
      ⟨x_i, (hψ_faceSet {i} x_i).mpr (hx_i.symm ▸ hy_iface)⟩
  have hP_even : P_even.IsCompactSimpleHPolytope := ⟨hPe_bd, hPe_int, hPe_irred, hPe_simple⟩
  -- 2. P_odd properties
  have hPo_bd : Bornology.IsBounded P_odd.carrier :=
    (isBounded_mcDual hn ht).subset fun y hy ↦ ((hPo_carrier y).mp hy).1
  have hPo_int : P_odd.strictInterior.Nonempty := by
    let θ : ℝ := (1 + (z' ⬝ᵥ w₀)⁻¹) / 2
    have hinv_lt : (z' ⬝ᵥ w₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz'w₀
    have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
    have hθ_gt : (z' ⬝ᵥ w₀)⁻¹ < θ := by dsimp only [θ]; linarith
    have hθ_pos : 0 < θ := lt_trans (inv_pos.mpr (by linarith)) hθ_gt
    refine ⟨θ • w₀, mem_strictInterior_iff.mpr fun j ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [P_odd, Fin.cases_zero]; rw [neg_dotProduct, dotProduct_smul, smul_eq_mul]
      have h1 : 1 < θ * (z' ⬝ᵥ w₀) := by
        have := mul_lt_mul_of_pos_right hθ_gt (by linarith : 0 < z' ⬝ᵥ w₀)
        rwa [inv_mul_cancel₀ (by linarith)] at this
      linarith
    · simp only [P_odd, Fin.cases_succ]; rw [dotProduct_smul, smul_eq_mul]
      have h1 : (mcDual (D := D) t).normal i ⬝ᵥ w₀ ≤ 1 := by
        simpa using mem_carrier_iff.mp hw₀P i
      nlinarith
  have hPo_simple : ∀ τ : Finset (Fin (n + 1)), (P_odd.faceSet τ).Nonempty →
      LinearIndependent ℝ (fun j : τ ↦ P_odd.normal j.1) := by
    intro τ ⟨y, hy⟩
    obtain ⟨hyP, hyτ⟩ := mem_faceSet_iff.mp hy
    have hyC : y ∈ (mcDual (D := D) t).carrier := ((hPo_carrier y).mp hyP).1
    let S := succPart τ
    have hi_mem : ∀ i : S, i.1.succ ∈ τ := fun i ↦ (mem_filter.mp i.2).2
    have hyS : y ∈ (mcDual (D := D) t).faceSet S :=
      mem_faceSet_iff.mpr ⟨hyC, fun i hi ↦ by
        have h := hyτ i.succ (mem_filter.mp hi).2; simpa [P_odd] using h⟩
    have hli_S := linearIndependent_mcDual_of_faceSet ht ⟨y, hyS⟩
    rw [Fintype.linearIndependent_iff]; intro c hc
    by_cases h0 : (0 : Fin (n + 1)) ∈ τ
    · have hyz : z' ⬝ᵥ y = 1 := (hPo_act0 y).mp (mem_activeFacets_iff.mpr (hyτ 0 h0))
      let c₀ : ℝ := c ⟨0, h0⟩
      let cS : S → ℝ := fun i ↦ c ⟨i.1.succ, hi_mem i⟩
      have hsplit_sum : ∑ j : τ, c j • P_odd.normal j.1 =
          c₀ • (-z') + ∑ i : S, cS i • (mcDual (D := D) t).normal i.1 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, h0⟩ : τ))]
        congr 1
        refine (Finset.sum_bij (fun i _ ↦ (⟨i.1.succ, hi_mem i⟩ : τ))
          (fun i _ ↦ mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero i.1 (congrArg Subtype.val h),
            mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h)))
          (fun j hj ↦ by
            have hj0 : j.1 ≠ 0 := fun h ↦ (mem_erase.mp hj).1 (Subtype.ext h)
            obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj0
            exact ⟨⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ j.2⟩⟩, mem_univ _, Subtype.ext hi⟩)
          (fun i _ ↦ by simp [P_odd, cS])).symm
      have hw_eq : (∑ i : S, cS i • (mcDual (D := D) t).normal i.1) = c₀ • z' := by
        rw [hsplit_sum, smul_neg] at hc
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hc)
      have hc₀0 : c₀ = 0 := halpha_zero hyS hyz hw_eq
      rw [hc₀0, zero_smul] at hw_eq
      have hcS0 := Fintype.linearIndependent_iff.mp hli_S cS hw_eq
      intro j
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, h0⟩ := Subtype.ext hj0; rw [hj_eq]; exact hc₀0
      · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj0
        have hj_eq : j = ⟨i.succ, hi ▸ j.2⟩ := Subtype.ext hi.symm
        rw [hj_eq]; exact hcS0 ⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ j.2⟩⟩
    · have hsum_eq : ∑ i : S, c ⟨i.1.succ, hi_mem i⟩ •
          (mcDual (D := D) t).normal i.1 = 0 := by
        rw [← hc]
        refine Finset.sum_bij (fun i _ ↦ (⟨i.1.succ, hi_mem i⟩ : τ))
          (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h)))
          (fun j _ ↦ by
            have hj0 : j.1 ≠ 0 := fun h ↦ h0 (h ▸ j.2)
            obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj0
            exact ⟨⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ j.2⟩⟩, mem_univ _, Subtype.ext hi⟩)
          (fun i _ ↦ by simp [P_odd])
      have hcS0 := Fintype.linearIndependent_iff.mp hli_S
        (fun i : S ↦ c ⟨i.1.succ, hi_mem i⟩) hsum_eq
      intro j
      have hj0 : j.1 ≠ 0 := fun h ↦ h0 (h ▸ j.2)
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj0
      have hj_eq : j = ⟨i.succ, hi ▸ j.2⟩ := Subtype.ext hi.symm
      rw [hj_eq]; exact hcS0 ⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ j.2⟩⟩
  have hPo_irred : ∀ j : Fin (n + 1), ∃ y ∈ P_odd.carrier, P_odd.activeFacets y = {j} := by
    intro j
    refine exists_activeFacets_eq_singleton_of_geomSimple hPo_simple ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · refine ⟨y₀, mem_faceSet_iff.mpr ⟨(hPo_carrier y₀).mpr
        ⟨mem_carrier_iff.mpr fun i ↦ by simpa using (hy₀_int i).le, hy₀_z.ge⟩, fun a ha ↦ ?_⟩⟩
      rw [mem_singleton.mp ha]; exact mem_activeFacets_iff.mp ((hPo_act0 y₀).mpr hy₀_z)
    · obtain ⟨e₁, he₁M, hiF₁⟩ := exists_mem_billeraLeeFacet_even hd hf hm i
      let F₁ := billeraLeeFacet (2 * k) m e₁
      obtain ⟨w₁, hw₁P, hw₁A, hw₁_gt, _⟩ := hvert F₁ (card_billeraLeeFacet (2 * k) m e₁)
        (isGaleEvenSubset_billeraLeeFacet (2 * k) m e₁)
      refine ⟨w₁, mem_faceSet_iff.mpr ⟨(hPo_carrier w₁).mpr
        ⟨hw₁P, (hw₁_gt (mem_image.mpr ⟨e₁, he₁M, rfl⟩)).le⟩, fun a ha ↦ ?_⟩⟩
      rw [mem_singleton.mp ha]; exact mem_activeFacets_iff.mp ((hPo_actS w₁ i).mpr (hw₁A ▸ hiF₁))
  have hP_odd : P_odd.IsCompactSimpleHPolytope := ⟨hPo_bd, hPo_int, hPo_irred, hPo_simple⟩
  -- 3. Nerve decomposition of P_odd into B_ball (0 ∉ τ) and P_even.geomNerve (0 ∈ τ)
  have hPo_not0_iff : ∀ σ : Finset (Fin n),
      σ.map (Fin.succEmb n) ∈ P_odd.geomNerve ↔ σ ∈ B_ball := by
    intro σ
    rw [mem_geomNerve_iff]
    constructor
    · intro hne
      obtain ⟨y_v, hy_v, hyv_card⟩ :=
        exists_max_active_vertex_of_card_le hPo_bd
          (fun y hy ↦ by
            have hli := hPo_simple (P_odd.activeFacets y)
              ⟨y, (subset_activeFacets_iff_mem_faceSet hy).mp Subset.rfl⟩
            have h1 := hli.fintype_card_le_finrank
            rw [Fintype.card_coe, Module.finrank_fin_fun] at h1
            exact h1)
          hne
      let G := P_odd.activeFacets y_v
      have hy_vP : y_v ∈ P_odd.carrier := (mem_faceSet_iff.mp hy_v).1
      have hσG : σ.map (Fin.succEmb n) ⊆ G := (subset_activeFacets_iff_mem_faceSet hy_vP).mpr hy_v
      have hy_vC : y_v ∈ (mcDual (D := D) t).carrier := ((hPo_carrier y_v).mp hy_vP).1
      have hy_vz : 1 ≤ z' ⬝ᵥ y_v := ((hPo_carrier y_v).mp hy_vP).2
      have hσ_succ : σ ⊆ succPart G := fun i hi ↦
        mem_filter.mpr ⟨mem_univ i, hσG (mem_map.mpr ⟨i, hi, rfl⟩)⟩
      by_cases h0G : (0 : Fin (n + 1)) ∈ G
      · let G₀ := succPart G
        have hG_eq : G = insert 0 (G₀.map (Fin.succEmb n)) := hτ_in0 h0G
        have hG₀_card : G₀.card = 2 * k := by
          have h1 := congrArg Finset.card hG_eq
          rw [Finset.card_insert_of_notMem (by simp [Fin.succEmb]), Finset.card_map, hyv_card] at h1
          omega
        have hy_vz1 : z' ⬝ᵥ y_v = 1 := (hPo_act0 y_v).mp h0G
        have hy_vactC : (mcDual (D := D) t).activeFacets y_v = G₀ := by
          ext i; simp only [G₀, succPart, mem_filter, mem_univ, true_and, G, hPo_actS]
        let L_G : (Fin D → ℝ) →ₗ[ℝ] (G₀ → ℝ) :=
          { toFun := fun u i ↦ (mcDual (D := D) t).normal i.1 ⬝ᵥ u
            map_add' := fun u₁ u₂ ↦ by ext i; exact dotProduct_add _ u₁ u₂
            map_smul' := fun r u ↦ by ext i; simp [dotProduct_smul] }
        have hker_ne : LinearMap.ker L_G ≠ ⊥ := by
          intro hbot
          have hrank := LinearMap.finrank_range_add_finrank_ker L_G
          rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrank
          have hrange_le : Module.finrank ℝ (LinearMap.range L_G) ≤ G₀.card := by
            have h1 := Submodule.finrank_le (LinearMap.range L_G)
            simpa [Module.finrank_fintype_fun_eq_card] using h1
          omega
        obtain ⟨u₀, hu₀_ker, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hu₀_G : ∀ i ∈ G₀, (mcDual (D := D) t).normal i ⬝ᵥ u₀ = 0 := fun i hi ↦ by
          have h0 := congrFun (LinearMap.mem_ker.mp hu₀_ker) ⟨i, hi⟩; simpa [L_G] using h0
        have hzu₀_ne : z' ⬝ᵥ u₀ ≠ 0 := by
          intro h0
          have hli := hPo_simple G ⟨y_v, (subset_activeFacets_iff_mem_faceSet hy_vP).mp Subset.rfl⟩
          let M' : (G → ℝ) →ₗ[ℝ] (Fin D → ℝ) :=
            { toFun := fun c ↦ ∑ j : G, c j • P_odd.normal j.1
              map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun r c ↦ by simp [Finset.smul_sum, mul_smul] }
          have hM'_inj : Function.Injective M' := by
            rw [injective_iff_map_eq_zero]; intro c hc; ext j
            exact Fintype.linearIndependent_iff.mp hli c hc j
          have hfr : Module.finrank ℝ (G → ℝ) = Module.finrank ℝ (Fin D → ℝ) := by
            rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun, Fintype.card_coe,
              hyv_card]
          obtain ⟨c, hc⟩ :=
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hM'_inj u₀
          have hu0_sq : u₀ ⬝ᵥ u₀ = 0 := by
            calc u₀ ⬝ᵥ u₀ = (∑ j : G, c j • P_odd.normal j.1) ⬝ᵥ u₀ := by rw [← hc]; rfl
              _ = ∑ j : G, c j * (P_odd.normal j.1 ⬝ᵥ u₀) := by
                  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                    Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  rw [Finset.sum_comm]
              _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
                  rcases j with ⟨j, hjG⟩
                  refine Fin.cases ?_ (fun i hi ↦ ?_) j hjG
                  · intro _
                    simp only [P_odd, Fin.cases_zero]; rw [neg_dotProduct, h0]; ring
                  · simp only [P_odd, Fin.cases_succ, hu₀_G i (mem_filter.mpr ⟨mem_univ i, hi⟩),
                      mul_zero]
          exact hu₀_ne ((dotProduct_self_eq_zero_iff u₀).mp hu0_sq)
        let u : Fin D → ℝ := if 0 < z' ⬝ᵥ u₀ then u₀ else -u₀
        have hzu_pos : 0 < z' ⬝ᵥ u := by
          dsimp only [u]; split_ifs with h
          · exact h
          · rw [dotProduct_neg]; linarith [lt_of_le_of_ne (not_lt.mp h) hzu₀_ne]
        have hu_ne : u ≠ 0 :=
          fun h ↦ by rw [h, dotProduct_zero] at hzu_pos; exact lt_irrefl 0 hzu_pos
        have hu_G : ∀ i ∈ G₀, (mcDual (D := D) t).normal i ⬝ᵥ u = 0 := fun i hi ↦ by
          dsimp only [u]; split_ifs
          · exact hu₀_G i hi
          · rw [dotProduct_neg, hu₀_G i hi, neg_zero]
        obtain ⟨s₁, hs₁_pos, j₁, hj₁A, hy₁P, hG₁, hj₁A'⟩ :=
          ray_push_preserve_set (isBounded_mcDual hn ht) hy_vC (hy_vactC ▸ Subset.rfl)
            hu_ne hu_G (fun i hi ↦ (hu_G i (hy_vactC ▸ hi)).le)
        let F₁ := (mcDual (D := D) t).activeFacets (y_v + s₁ • u)
        have hF₁card : F₁.card = D := by
          have h1 := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hj₁A', hG₁⟩)
          rw [Finset.card_insert_of_notMem (hy_vactC ▸ hj₁A), hG₀_card] at h1
          have h2 : F₁.card ≤ D := card_activeFacets_mcDual_le ht
          dsimp only [F₁, D] at h1 h2 ⊢; omega
        have hF₁gale := simple_isGaleEvenSubset_iff.mp
          (PaperLib.SimplePolytope.isGaleEvenSubset_of_mcDual_vertex hn ht hy₁P hF₁card)
        obtain ⟨w₁, hw₁P, hw₁A, _, hw₁_lt⟩ := hvert F₁ hF₁card hF₁gale
        have hy₁_eq : y_v + s₁ • u = w₁ :=
          mcDual_vertex_unique ht hF₁card
            ((subset_activeFacets_iff_mem_faceSet hy₁P).mp Subset.rfl)
            ((subset_activeFacets_iff_mem_faceSet hw₁P).mp (hw₁A ▸ Subset.rfl))
        have hF₁_in : F₁ ∈ B_even := by
          by_contra hnot
          have hgt : 1 < z' ⬝ᵥ w₁ := by
            rw [← hy₁_eq, dotProduct_add, hy_vz1, dotProduct_smul, smul_eq_mul]
            linarith [mul_pos hs₁_pos hzu_pos]
          linarith [hw₁_lt hnot]
        exact mem_biUnion.mpr ⟨F₁, hF₁_in, mem_powerset.mpr (hσ_succ.trans hG₁)⟩
      · let F := succPart G
        have hG_eq : G = F.map (Fin.succEmb n) := hτ_not0 h0G
        have hFcard : F.card = D := by
          have h1 := congrArg Finset.card hG_eq; rw [Finset.card_map, hyv_card] at h1; exact h1.symm
        have hy_vactC : (mcDual (D := D) t).activeFacets y_v = F := by
          ext i; simp only [F, succPart, mem_filter, mem_univ, true_and, G, hPo_actS]
        have hFgale := simple_isGaleEvenSubset_iff.mp
          (PaperLib.SimplePolytope.isGaleEvenSubset_of_mcDual_vertex hn ht hy_vC
            (hy_vactC ▸ hFcard))
        rw [hy_vactC] at hFgale
        obtain ⟨wF, hwFP, hwFA, _, hwF_lt⟩ := hvert F hFcard hFgale
        have hy_eq : y_v = wF :=
          mcDual_vertex_unique ht hFcard
            ((subset_activeFacets_iff_mem_faceSet hy_vC).mp (hy_vactC ▸ Subset.rfl))
            ((subset_activeFacets_iff_mem_faceSet hwFP).mp (hwFA ▸ Subset.rfl))
        have hF_in : F ∈ B_even := by
          by_contra hnot; have hlt := hwF_lt hnot; rw [← hy_eq] at hlt; linarith
        exact mem_biUnion.mpr ⟨F, hF_in, mem_powerset.mpr hσ_succ⟩
    · intro hσB
      obtain ⟨F, hFB, hσF⟩ := mem_biUnion.mp hσB
      obtain ⟨e, _, rfl⟩ := mem_image.mp hFB
      obtain ⟨wF, hwFP, hwFA, hwF_gt, _⟩ := hvert (billeraLeeFacet (2 * k) m e)
        (card_billeraLeeFacet (2 * k) m e) (isGaleEvenSubset_billeraLeeFacet (2 * k) m e)
      refine ⟨wF, mem_faceSet_iff.mpr ⟨(hPo_carrier wF).mpr ⟨hwFP, (hwF_gt hFB).le⟩, fun j hj ↦ ?_⟩⟩
      obtain ⟨i, hiσ, rfl⟩ := mem_map.mp hj
      exact mem_activeFacets_iff.mp ((hPo_actS wF i).mpr (hwFA ▸ (mem_powerset.mp hσF) hiσ))
  have hPo_in0_iff : ∀ σ : Finset (Fin n),
      insert (0 : Fin (n + 1)) (σ.map (Fin.succEmb n)) ∈ P_odd.geomNerve ↔
        σ ∈ P_even.geomNerve := by
    intro σ
    rw [mem_geomNerve_iff, mem_geomNerve_iff]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨hyP, hyτ⟩ := mem_faceSet_iff.mp hy
      have hyz : z' ⬝ᵥ y = 1 :=
        (hPo_act0 y).mp (mem_activeFacets_iff.mpr (hyτ 0 (mem_insert_self 0 _)))
      have hyS : y ∈ (mcDual (D := D) t).faceSet σ :=
        mem_faceSet_iff.mpr ⟨((hPo_carrier y).mp hyP).1, fun i hi ↦
          mem_activeFacets_iff.mp ((hPo_actS y i).mp (mem_activeFacets_iff.mpr
            (hyτ i.succ (mem_insert_of_mem (mem_map.mpr ⟨i, hi, rfl⟩)))))⟩
      obtain ⟨x, hx⟩ := hψ_surj y hyz
      exact ⟨x, (hψ_faceSet σ x).mpr (hx.symm ▸ hyS)⟩
    · rintro ⟨x, hx⟩
      have hyS := (hψ_faceSet σ x).mp hx
      refine ⟨y₀ + (φ x).1, mem_faceSet_iff.mpr
        ⟨(hPo_carrier _).mpr ⟨(mem_faceSet_iff.mp hyS).1, (hψ_z x).ge⟩, fun j hj ↦ ?_⟩⟩
      rcases mem_insert.mp hj with rfl | hmap
      · exact mem_activeFacets_iff.mp ((hPo_act0 _).mpr (hψ_z x))
      · obtain ⟨i, hiσ, rfl⟩ := mem_map.mp hmap
        exact mem_activeFacets_iff.mp ((hPo_actS _ i).mpr
          (mem_activeFacets_iff.mpr ((mem_faceSet_iff.mp hyS).2 i hiσ)))
  -- 4. h-polynomial splitting: hPoly(P_odd) = h_B(X) + hPoly(P_even)
  let C_even : CombPolytope (Fin n) := ⟨2 * k, P_even.geomNerve⟩
  let C_odd : CombPolytope (Fin (n + 1)) := ⟨D, P_odd.geomNerve⟩
  have hhPoly_split : C_odd.hPoly =
      (∑ r ∈ range (k + 1), Polynomial.C (billeraLeeG d f r : ℤ) * Polynomial.X ^ (D - r)) +
        C_even.hPoly := by
    rw [CombPolytope.hPoly_eq_sum_nerve (fun τ hτ ↦ hP_odd.card_le_of_nonempty_faceSet
        (mem_geomNerve_iff.mp hτ)),
      CombPolytope.hPoly_eq_sum_nerve (fun σ hσ ↦ hP_even.card_le_of_nonempty_faceSet
        (mem_geomNerve_iff.mp hσ))]
    dsimp only [C_odd, C_even]
    have hsplit : P_odd.geomNerve =
        (P_odd.geomNerve.filter fun τ ↦ (0 : Fin (n + 1)) ∉ τ) ∪
        (P_odd.geomNerve.filter fun τ ↦ (0 : Fin (n + 1)) ∈ τ) := by
      ext τ; simp only [mem_union, mem_filter]
      exact ⟨fun h ↦ (Classical.em ((0 : Fin (n + 1)) ∈ τ)).elim (fun h0 ↦ Or.inr ⟨h, h0⟩)
        (fun h0 ↦ Or.inl ⟨h, h0⟩), fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint (P_odd.geomNerve.filter fun τ ↦ (0 : Fin (n + 1)) ∉ τ)
        (P_odd.geomNerve.filter fun τ ↦ (0 : Fin (n + 1)) ∈ τ) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_filter.mp h1).2 (mem_filter.mp h2).2
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj, ← hPoly_billeraLeeBall_even hf]
    congr 1
    · refine (Finset.sum_bij (fun σ _ ↦ σ.map (Fin.succEmb n))
        (fun σ hσ ↦ mem_filter.mpr ⟨(hPo_not0_iff σ).mpr hσ, by simp [Fin.succEmb]⟩)
        (fun _ _ _ _ h ↦ Finset.map_injective _ h)
        (fun τ hτ ↦ by
          obtain ⟨hτN, h0⟩ := mem_filter.mp hτ
          have hτeq := hτ_not0 h0
          exact ⟨succPart τ, (hPo_not0_iff (succPart τ)).mp (hτeq ▸ hτN), hτeq.symm⟩)
        (fun σ _ ↦ by rw [Finset.card_map])).symm
    · refine (Finset.sum_bij (fun σ _ ↦ insert (0 : Fin (n + 1)) (σ.map (Fin.succEmb n)))
        (fun σ hσ ↦ mem_filter.mpr ⟨(hPo_in0_iff σ).mpr hσ, mem_insert_self 0 _⟩)
        (fun σ₁ _ σ₂ _ h ↦ by
          ext i
          have hi : i.succ ∈ insert (0 : Fin (n + 1)) (σ₁.map (Fin.succEmb n)) ↔
              i.succ ∈ insert (0 : Fin (n + 1)) (σ₂.map (Fin.succEmb n)) := by rw [h]
          simpa [Fin.succEmb] using hi)
        (fun τ hτ ↦ by
          obtain ⟨hτN, h0⟩ := mem_filter.mp hτ
          have hτeq := hτ_in0 h0
          exact ⟨succPart τ, (hPo_in0_iff (succPart τ)).mp (hτeq ▸ hτN), hτeq.symm⟩)
        (fun σ _ ↦ by
          rw [Finset.card_insert_of_notMem (by simp [Fin.succEmb]), Finset.card_map]
          congr 1; dsimp only [D]; omega)).symm
  -- 5. Extract h-vectors via Dehn--Sommerville on P_even and P_odd
  have hh_coeff : ∀ t : ℕ, C_odd.hVector t =
      (∑ r ∈ range (k + 1), if t = D - r then (billeraLeeG d f r : ℤ) else 0) +
        C_even.hVector t := fun t ↦ by
    rw [CombPolytope.hVector_def, hhPoly_split, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      ← CombPolytope.hVector_def]
    simp only [Polynomial.coeff_C_mul_X_pow]
  have hh_eq_low : ∀ i ≤ k, C_odd.hVector i = C_even.hVector i := fun i hi ↦ by
    rw [hh_coeff i]
    have h0 : ∑ r ∈ range (k + 1), (if i = D - r then (billeraLeeG d f r : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := mem_range.mp hr; dsimp only [D] at h; omega
    rw [h0, zero_add]
  have hh_even_eq : ∀ i ≤ k, C_even.hVector i = mcmullenG d f i := by
    intro i hi
    induction i with
    | zero =>
      rw [(IsCompactSimpleHPolytope.hVector_zero_eq_one hP_even), hf.g_zero_eq_one]
    | succ j ih =>
      have hj_lt : j < k := by omega
      have hds_odd : C_odd.hVector (D - (j + 1)) = C_odd.hVector (j + 1) :=
        (IsCompactSimpleHPolytope.hVector_sub_eq hP_odd) (by dsimp only [D]; omega)
      have hds_even : C_even.hVector (D - (j + 1)) = C_even.hVector j := by
        rw [show D - (j + 1) = 2 * k - j by dsimp only [D]; omega]
        exact (IsCompactSimpleHPolytope.hVector_sub_eq hP_even) (by omega)
      have hstep := hh_coeff (D - (j + 1))
      have hsum_single :
          (∑ r ∈ range (k + 1), if D - (j + 1) = D - r then (billeraLeeG d f r : ℤ) else 0) =
            (billeraLeeG d f (j + 1) : ℤ) := by
        rw [Finset.sum_eq_single (j + 1)]
        · simp
        · intro r hr hrj
          have := mem_range.mp hr
          exact ite_eq_right_iff.mpr fun h ↦ by dsimp only [D] at h; omega
        · intro h; exact absurd (mem_range.mpr (by omega)) h
      rw [hds_odd, hds_even, hsum_single, hh_eq_low (j + 1) hi, ih (by omega),
        billeraLeeG_succ_intCast hf hj_lt] at hstep
      linarith
  refine ⟨P_even, P_odd, hP_even, hP_odd, hh_even_eq,
    fun i hi ↦ (hh_eq_low i hi).trans (hh_even_eq i hi)⟩

end UnifiedRealization

/-! ### 2. Main unconditional Billera--Lee theorem and concrete witnesses -/

section MainTheorem

private lemma exists_of_dim_eq {F : Type*} [Fintype F] {d₁ d₂ : ℕ} (h : d₁ = d₂)
    {P : GeomHPolytope F d₁} (hP : P.IsCompactSimpleHPolytope) {f : ℕ → ℤ}
    (hf : ∀ i ≤ d₁ / 2, (CombPolytope.mk d₁ P.geomNerve).hVector i = mcmullenG d₂ f i) :
    ∃ Q : GeomHPolytope F d₂, Q.IsCompactSimpleHPolytope ∧
      ∀ i ≤ d₂ / 2, (CombPolytope.mk d₂ Q.geomNerve).hVector i = mcmullenG d₂ f i := by
  subst h
  exact ⟨P, hP, hf⟩

/-- **Unconditional Billera--Lee (1981) sufficiency direction of McMullen's $g$-theorem**:
for every dimension `d ≥ 1` and every sequence `f : ℕ → ℤ` satisfying McMullen's conditions
`CombPolytope.IsMcMullenFVector d f`, there exists a compact simple $H$-polytope
`P : GeomHPolytope (Fin m) d` whose geometric $f$-vector equals `f` on `0 ≤ k ≤ d`.
Proved strictly under standard Lean axioms (`0` megatheorems, `0` custom axioms). -/
theorem exists_isCompactSimpleHPolytope_of_isMcMullenFVector_unconditional
    {d : ℕ} (hd : 1 ≤ d) {f : ℕ → ℤ} (hf : CombPolytope.IsMcMullenFVector d f) :
    ∃ (m : ℕ) (P : GeomHPolytope (Fin m) d),
      P.IsCompactSimpleHPolytope ∧ ∀ k ≤ d, (P.fVector k : ℤ) = f k := by
  by_cases hg1 : billeraLeeG d f 1 = 0
  · refine ⟨d + 1, stdSimplex d, isCompactSimpleHPolytope_stdSimplex d hd, fun k hk ↦ ?_⟩
    have hm_one : ∀ i ≤ d, mcmullenG d f i = 1 := fun i hi ↦ by
      have hhalf : ∀ j ≤ d / 2, mcmullenG d f j = 1 := fun j hj ↦ by
        rw [← sum_billeraLeeG_eq_mcmullenG hf hj, Finset.sum_eq_single 0]
        · simp
        · intro r hr hr0
          have hr_le : r ≤ d / 2 := by have := mem_range.mp hr; omega
          simp [billeraLeeG_eq_zero_of_g1_eq_zero hf hg1 (by omega) hr_le]
        · intro h; exact absurd (mem_range.mpr (Nat.succ_pos j)) h
      by_cases hle : i ≤ d / 2
      · exact hhalf i hle
      · rw [hf.symm_all hi]; exact hhalf (d - i) (by omega)
    rw [fVector_stdSimplex hd k, CombPolytope.f_eq_sum_mcmullenG d f hk,
      CombPolytope.f_eq_sum_mcmullenG d (fun j ↦ ((simplexCombPolytope d).fVector j : ℤ)) hk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hm_s := CombPolytope.mcmullenG_fVector_eq_hVector (simplexCombPolytope d) i
    rw [dim_simplexCombPolytope, hVector_simplexCombPolytope,
      ite_eq_left_iff.mpr fun h ↦ absurd hi_le h] at hm_s
    rw [hm_s, hm_one i hi_le]
  · have hm : 1 ≤ billeraLeeG d f 1 := Nat.pos_of_ne_zero hg1
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      subst hd1
      have h1 : mcmullenG 1 f 1 = 1 := by rw [mcmullenG_self, hf.top_eq_one]
      have h0 : mcmullenG 1 f 0 = 1 := hf.g_zero_eq_one
      have hg0 : billeraLeeG 1 f 1 = 0 := by
        rw [billeraLeeG_def, ite_eq_right_iff.mpr (by omega), h1, h0]; simp
      omega
    obtain ⟨P_even, P_odd, hPe, hPo, hh_even, hh_odd⟩ :=
      exists_billeraLee_pair_realization hd2 hf hm
    have h_fVec_of_hVec : ∀ {N : ℕ} (P : GeomHPolytope (Fin N) d),
        P.IsCompactSimpleHPolytope →
        (∀ i ≤ d / 2, (CombPolytope.mk d P.geomNerve).hVector i = mcmullenG d f i) →
        ∀ j ≤ d, (P.fVector j : ℤ) = f j := by
      intro N P hP hh j hj
      have hh_all : ∀ i ≤ d, (CombPolytope.mk d P.geomNerve).hVector i = mcmullenG d f i := by
        intro i hi
        by_cases hle : i ≤ d / 2
        · exact hh i hle
        · rw [← (IsCompactSimpleHPolytope.hVector_sub_eq hP) hi, hf.symm_all hi]
          exact hh (d - i) (by omega)
      rw [CombPolytope.f_eq_sum_mcmullenG d (fun r ↦ (P.fVector r : ℤ)) hj,
        CombPolytope.f_eq_sum_mcmullenG d f hj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hm_P : mcmullenG d (fun r ↦ (P.fVector r : ℤ)) i =
          (CombPolytope.mk d P.geomNerve).hVector i := by
        have h1 := CombPolytope.mcmullenG_fVector_eq_hVector (CombPolytope.mk d P.geomNerve) i
        simpa [GeomHPolytope.fVector_eq_combPolytope] using h1
      rw [hm_P, hh_all i hi_le]
    rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hdeq : 2 * (d / 2) = d := by omega
      obtain ⟨Q, hQ, hQh⟩ := exists_of_dim_eq hdeq hPe
        (fun i hi ↦ hh_even i (by omega))
      exact ⟨billeraLeeG d f 1 + 2 * (d / 2) + 1, Q, hQ, h_fVec_of_hVec Q hQ hQh⟩
    · have hdeq : 2 * (d / 2) + 1 = d := by omega
      obtain ⟨Q, hQ, hQh⟩ := exists_of_dim_eq hdeq hPo
        (fun i hi ↦ hh_odd i (by omega))
      exact ⟨billeraLeeG d f 1 + 2 * (d / 2) + 1 + 1, Q, hQ, h_fVec_of_hVec Q hQ hQh⟩

/-- Non-degenerate odd-dimensional witness (`d = 3`, $3$-cube $f$-vector `(8, 12, 6, 1)`):
there exists a compact simple $H$-polytope in $\mathbb{R}^3$ realizing the $3$-cube $f$-vector
under standard Lean axioms. -/
theorem exists_compactSimpleHPolytope_cube_three_unconditional :
    ∃ (m : ℕ) (P : GeomHPolytope (Fin m) 3),
      P.IsCompactSimpleHPolytope ∧
      ∀ k ≤ 3, (P.fVector k : ℤ) = ((cubeCombPolytope 3).fVector k : ℤ) :=
  exists_isCompactSimpleHPolytope_of_isMcMullenFVector_unconditional (by omega)
    isMcMullenFVector_cubeCombPolytope_three

/-- Non-degenerate even-dimensional witness (`d = 4`, $4$-cube $f$-vector `(16, 32, 24, 8, 1)`):
there exists a compact simple $H$-polytope in $\mathbb{R}^4$ realizing the $4$-cube $f$-vector
under standard Lean axioms. -/
theorem exists_compactSimpleHPolytope_cube_four_unconditional :
    ∃ (m : ℕ) (P : GeomHPolytope (Fin m) 4),
      P.IsCompactSimpleHPolytope ∧
      ∀ k ≤ 4, (P.fVector k : ℤ) = ((cubeCombPolytope 4).fVector k : ℤ) :=
  exists_isCompactSimpleHPolytope_of_isMcMullenFVector_unconditional (by omega)
    isMcMullenFVector_cubeCombPolytope_four

/-- Non-degenerate `d = 4` witness with $g$-vector `(1, 5, 3)` ($h$-vector `(1, 6, 9, 6, 1)`,
$f$-vector `(23, 46, 33, 10, 1)`): there exists a compact simple $H$-polytope in $\mathbb{R}^4$
realizing `(23, 46, 33, 10, 1)` strictly under standard Lean axioms. -/
theorem exists_compactSimpleHPolytope_g153_four_unconditional :
    let f : ℕ → ℤ := fun k ↦ match k with | 0 => 23 | 1 => 46 | 2 => 33 | 3 => 10 | 4 => 1 | _ => 0
    ∃ (m : ℕ) (P : GeomHPolytope (Fin m) 4),
      P.IsCompactSimpleHPolytope ∧ ∀ k ≤ 4, (P.fVector k : ℤ) = f k := by
  intro f
  have hg0 : mcmullenG 4 f 0 = 1 := by decide
  have hg1 : mcmullenG 4 f 1 = 6 := by decide
  have hg2 : mcmullenG 4 f 2 = 9 := by decide
  have hg3 : mcmullenG 4 f 3 = 6 := by decide
  have hg4 : mcmullenG 4 f 4 = 1 := by decide
  have hf : IsMcMullenFVector 4 f := by
    refine ⟨rfl, fun k hk ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i h1 hi ↦ ?_⟩
    · interval_cases k <;> decide
    · interval_cases i
      · rw [hg0, hg4]
      · rw [hg1, hg3]
    · interval_cases i
      · rw [hg0, zero_add, hg1]; omega
      · rw [hg1, show (1 : ℕ) + 1 = 2 by rfl, hg2]; omega
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [hg2, hg1, hg0, Nat.macaulayUpper_one]
      decide
  exact exists_isCompactSimpleHPolytope_of_isMcMullenFVector_unconditional (by omega) hf

end MainTheorem

end PaperLib.GeomHPolytope
