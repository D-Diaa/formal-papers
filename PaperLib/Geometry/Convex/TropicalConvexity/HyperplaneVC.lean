/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.TropicalConvexity.ConvexHull
public import PaperLib.Probability.EmpiricalProcess.HalfspaceVC

import PaperLib.Topology.BorsukUlam.KuhnParity

/-!
# Distance to Tropical Hyperplanes, Tropical Radon Partitions, and Sector VC Dimension

This module develops metric, convexity, and combinatorial separation theory for max-tropical
hyperplanes and open max-tropical sectors in the tropical projective torus
`PaperLib.Tropical.ProjTorus ι`:

1. **Open max-tropical sectors**: `PaperLib.Tropical.openMaxSector` and the family
   `PaperLib.Tropical.openMaxSectors`, together with representative and canonical-coordinate
   characterizations, hyperplane disjointness, pairwise disjointness across sector indices,
   openness, and max-tropical convexity of both `openMaxSector v i` and `(openMaxSector v i)ᶜ`.
2. **Distance to a tropical hyperplane (Gärtner–Jaggi)**: `PaperLib.Tropical.tropHyperplaneDist`,
   proving that the `symmDist` distance from `x` to `maxHyperplane 0` equals max minus second-max
   coordinate (`canonCoord (-x) j` over `j ≠ i₀`), plus translation invariance.
3. **Tropical Radon theorem (Briec–Horvath / Jaggi)**:
   `PaperLib.Tropical.exists_radon_partition_maxTropHull`,
   showing via the Borsuk–Ulam theorem (`no_antipodal_map_sphere_succ`) that any
   `Fintype.card ι + 1` points in `ProjTorus ι` admit a partition `(I, J)` into nonempty disjoint
   subsets whose max-tropical convex hulls intersect, blocking separation by convex/co-convex
   sets or complementary sector unions.
4. **VC dimension of open tropical sectors (Jaggi–Katz–Wagner)**:
   `PaperLib.Tropical.hasVCDimLe_openMaxSectors`,
   `PaperLib.Tropical.shattersSet_openMaxSectors_basis`, and
   `PaperLib.Tropical.vcDim_openMaxSectors`, proving that
   `vcDim (openMaxSectors ι) = Fintype.card ι` whenever `2 ≤ Fintype.card ι` (and `0` when
   `Fintype.card ι ≤ 1`).

## Main declarations

* `PaperLib.Tropical.openMaxSector`, `PaperLib.Tropical.openMaxSector_def`,
  `PaperLib.Tropical.projTorusMk_mem_openMaxSector_iff`,
  `PaperLib.Tropical.mem_openMaxSector_iff_canonCoord`,
  `PaperLib.Tropical.openMaxSector_zero_subset_maxSector`,
  `PaperLib.Tropical.openMaxSector_disjoint_maxHyperplane`,
  `PaperLib.Tropical.openMaxSector_pairwise_disjoint`,
  `PaperLib.Tropical.isOpen_openMaxSector`,
  `PaperLib.Tropical.isMaxTropConvex_openMaxSector`,
  `PaperLib.Tropical.isMaxTropConvex_openMaxSector_compl`,
  `PaperLib.Tropical.openMaxSectors`, `PaperLib.Tropical.openMaxSectors_def`,
  `PaperLib.Tropical.mem_openMaxSectors_iff`.
* `PaperLib.Tropical.tropHyperplaneDist`, `PaperLib.Tropical.tropHyperplaneDist_def`,
  `PaperLib.Tropical.isLeast_symmDist_maxHyperplane_zero`,
  `PaperLib.Tropical.tropHyperplaneDist_zero_eq_inf'`,
  `PaperLib.Tropical.tropHyperplaneDist_zero_projTorusMk`,
  `PaperLib.Tropical.tropHyperplaneDist_eq_sub`,
  `PaperLib.Tropical.tropHyperplaneDist_nonneg`,
  `PaperLib.Tropical.tropHyperplaneDist_eq_zero_iff`.
* `PaperLib.Tropical.not_separable_of_maxTropHull_inter_nonempty`,
  `PaperLib.Tropical.not_sectorSeparable_of_maxTropHull_inter_nonempty`,
  `PaperLib.Tropical.exists_radon_partition_maxTropHull`.
* `PaperLib.Tropical.not_shattersSet_openMaxSectors_of_card_eq`,
  `PaperLib.Tropical.hasVCDimLe_openMaxSectors`, `PaperLib.Tropical.tropBasisPoint`,
  `PaperLib.Tropical.shattersSet_openMaxSectors_basis`,
  `PaperLib.Tropical.vcDim_openMaxSectors`,
  `PaperLib.Tropical.vcDim_openMaxSectors_of_le_one`.
-/

public section

noncomputable section

namespace PaperLib.Tropical

open Filter Set

/-! ### 1. Open Max-Tropical Sectors -/

section OpenMaxSector

variable {ι : Type*}

/-- The open `i`-th max-tropical sector centered at apex `v : ProjTorus ι`. -/
def openMaxSector (v : ProjTorus ι) (i : ι) : Set (ProjTorus ι) :=
  {x | ∃ y : ι → ℝ, projTorusMk y = x - v ∧ ∀ j, j ≠ i → y j < y i}

/-- Definitional expansion of `PaperLib.Tropical.openMaxSector`. -/
theorem openMaxSector_def (v : ProjTorus ι) (i : ι) :
    openMaxSector v i =
      {x | ∃ y : ι → ℝ, projTorusMk y = x - v ∧ ∀ j, j ≠ i → y j < y i} := by rfl

/-- Representative characterization of membership in `openMaxSector (projTorusMk v) i`. -/
theorem projTorusMk_mem_openMaxSector_iff {v x : ι → ℝ} {i : ι} :
    projTorusMk x ∈ openMaxSector (projTorusMk v) i ↔ ∀ j, j ≠ i → x j - v j < x i - v i := by
  refine ⟨fun ⟨y, hyx, hlt⟩ j hj ↦ ?_, fun h ↦ ⟨x - v, map_sub projTorusMk x v, h⟩⟩
  rw [← map_sub] at hyx
  obtain ⟨c, hc⟩ := projTorusMk_eq_iff.mp hyx.symm
  have hlt' := hlt j hj
  have hcj := congrFun hc j
  have hci := congrFun hc i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one] at hcj hci
  linarith

/-- Translation equivariance of `openMaxSector`:
`x ∈ openMaxSector v i ↔ x - v ∈ openMaxSector 0 i`. -/
theorem mem_openMaxSector_iff_sub {v x : ProjTorus ι} {i : ι} :
    x ∈ openMaxSector v i ↔ x - v ∈ openMaxSector 0 i := by
  obtain ⟨v', rfl⟩ := projTorusMk_surjective v
  obtain ⟨x', rfl⟩ := projTorusMk_surjective x
  rw [← map_zero projTorusMk, ← map_sub, projTorusMk_mem_openMaxSector_iff,
    projTorusMk_mem_openMaxSector_iff]
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]

/-- The open sector `openMaxSector 0 i` is contained in the closed sector `maxSector i`. -/
theorem openMaxSector_zero_subset_maxSector (i : ι) :
    openMaxSector (0 : ProjTorus ι) i ⊆ maxSector i := by
  rintro u ⟨y, hy, hlt⟩
  rw [maxSector_def]
  refine ⟨y, by simpa using hy, fun j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · exact le_rfl
  · exact (hlt j hj).le

/-- Two open max-tropical sectors at the same apex `v` with distinct indices are disjoint. -/
theorem openMaxSector_pairwise_disjoint (v : ProjTorus ι) :
    Pairwise (fun i j : ι ↦ Disjoint (openMaxSector v i) (openMaxSector v j)) := by
  intro i j hij
  rw [Set.disjoint_iff]
  rintro x ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩
  obtain ⟨c, rfl⟩ := projTorusMk_eq_iff.mp (hy₁.trans hy₂.symm)
  have hlt₁ := h₁ j hij.symm
  have hlt₂ := h₂ i hij
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hlt₁
  linarith

/-- For a finite index set `ι`, every `openMaxSector v i` is open in `ProjTorus ι`. -/
theorem isOpen_openMaxSector [Finite ι] (v : ProjTorus ι) (i : ι) :
    IsOpen (openMaxSector v i) := by
  rw [← (constLine ι).isQuotientMap_mkQ.isOpen_preimage]
  obtain ⟨v', rfl⟩ := projTorusMk_surjective v
  have hEq : (constLine ι).mkQ ⁻¹' openMaxSector (projTorusMk v') i =
      ⋂ (j : ι) (_ : j ≠ i), {x : ι → ℝ | x j - v' j < x i - v' i} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, ← projTorusMk_def,
      projTorusMk_mem_openMaxSector_iff]
  rw [hEq]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_lt ((continuous_apply j).sub continuous_const)
    ((continuous_apply i).sub continuous_const)

/-- Every open max-tropical sector `openMaxSector v i` is max-tropically convex. -/
theorem isMaxTropConvex_openMaxSector (v : ProjTorus ι) (i : ι) :
    IsMaxTropConvex (openMaxSector v i) := by
  obtain ⟨v', rfl⟩ := projTorusMk_surjective v
  rw [isMaxTropConvex_iff_preimage, isMaxTropCone_iff]
  intro x hx y hy a b
  rw [Set.mem_preimage, projTorusMk_mem_openMaxSector_iff] at hx hy ⊢
  intro j hj
  simp only [Pi.sup_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rcases le_total (x j + a) (y j + b) with hxy | hyx
  · rw [sup_eq_right.mpr hxy]
    linarith [le_max_right (x i + a) (y i + b), hy j hj]
  · rw [sup_eq_left.mpr hyx]
    linarith [le_max_left (x i + a) (y i + b), hx j hj]

/-- The complement `(openMaxSector v i)ᶜ` of every open max-tropical sector is max-tropically
convex. -/
theorem isMaxTropConvex_openMaxSector_compl (v : ProjTorus ι) (i : ι) :
    IsMaxTropConvex (openMaxSector v i)ᶜ := by
  obtain ⟨v', rfl⟩ := projTorusMk_surjective v
  rw [isMaxTropConvex_iff_preimage, isMaxTropCone_iff]
  intro x hx y hy a b
  rw [Set.mem_preimage, Set.mem_compl_iff, projTorusMk_mem_openMaxSector_iff] at hx hy ⊢
  push Not at hx hy ⊢
  obtain ⟨jx, hjx_ne, hjx_le⟩ := hx
  obtain ⟨jy, hjy_ne, hjy_le⟩ := hy
  simp only [Pi.sup_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rcases le_total (x i + a) (y i + b) with hxy | hyx
  · refine ⟨jy, hjy_ne, ?_⟩
    rw [sup_eq_right.mpr hxy]
    linarith [le_max_right (x jy + a) (y jy + b), hjy_le]
  · refine ⟨jx, hjx_ne, ?_⟩
    rw [sup_eq_left.mpr hyx]
    linarith [le_max_left (x jx + a) (y jx + b), hjx_le]

/-- Canonical-coordinate characterization of `openMaxSector v i` for finite nonempty `ι`. -/
theorem mem_openMaxSector_iff_canonCoord [Fintype ι] [Nonempty ι] {v x : ProjTorus ι} {i : ι} :
    x ∈ openMaxSector v i ↔
      canonCoord (v - x) i = 0 ∧ ∀ j, j ≠ i → 0 < canonCoord (v - x) j := by
  obtain ⟨v', rfl⟩ := projTorusMk_surjective v
  obtain ⟨x', rfl⟩ := projTorusMk_surjective x
  rw [projTorusMk_mem_openMaxSector_iff, ← map_sub]
  simp_rw [canonCoord_projTorusMk]
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (v' - x')
  refine ⟨fun h ↦ ⟨?_, fun j hj ↦ ?_⟩, fun ⟨hi, hjpos⟩ j hj ↦ ?_⟩
  · have hle : ∀ k : ι, v' i - x' i ≤ v' k - x' k := fun k ↦ by
      rcases eq_or_ne k i with rfl | hki
      · exact le_rfl
      · linarith [h k hki]
    have hm : m = v' i - x' i := le_antisymm
      (Finset.inf'_le (v' - x') (Finset.mem_univ i))
      (Finset.le_inf' Finset.univ_nonempty (v' - x') fun k _ ↦ hle k)
    change (v' - x') i - m = 0
    simp [hm]
  · have hlt := h j hj
    have hm_le : m ≤ v' i - x' i := Finset.inf'_le (v' - x') (Finset.mem_univ i)
    simp only [Pi.sub_apply, sub_pos]
    linarith
  · have hpi : (v' - x') i - m = 0 := hi
    have hpj : 0 < (v' - x') j - m := hjpos j hj
    simp only [Pi.sub_apply, sub_eq_zero, sub_pos] at hpi hpj
    linarith

/-- Every open max-tropical sector `openMaxSector v i` is disjoint from `maxHyperplane v`. -/
theorem openMaxSector_disjoint_maxHyperplane [Fintype ι] [Nonempty ι] (v : ProjTorus ι) (i : ι) :
    Disjoint (openMaxSector v i) (maxHyperplane v) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hx_open, hx_hp⟩
  rw [mem_openMaxSector_iff_canonCoord] at hx_open
  rw [mem_maxHyperplane_iff] at hx_hp
  obtain ⟨j₁, j₂, hne, hj₁, hj₂⟩ := hx_hp
  by_cases h1 : j₁ = i
  · subst h1
    have hpos := hx_open.2 j₂ hne.symm
    linarith
  · have hpos := hx_open.2 j₁ h1
    linarith

/-- The family `{openMaxSector v i | v : ProjTorus ι, i : ι}` of all open max-tropical sectors in
`ProjTorus ι`. -/
def openMaxSectors (ι : Type*) : Set (Set (ProjTorus ι)) :=
  {S | ∃ (v : ProjTorus ι) (i : ι), openMaxSector v i = S}

/-- Definitional expansion of `PaperLib.Tropical.openMaxSectors`. -/
theorem openMaxSectors_def (ι : Type*) :
    openMaxSectors ι = {S | ∃ (v : ProjTorus ι) (i : ι), openMaxSector v i = S} := by rfl

/-- Membership characterization of `PaperLib.Tropical.openMaxSectors`. -/
theorem mem_openMaxSectors_iff {S : Set (ProjTorus ι)} :
    S ∈ openMaxSectors ι ↔ ∃ (v : ProjTorus ι) (i : ι), openMaxSector v i = S := by rfl

end OpenMaxSector

/-! ### 2. Tropical Distance to a Hyperplane (Gärtner–Jaggi) -/

section HyperplaneDistance

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The symmetric tropical distance `sInf (symmDist x '' maxHyperplane v)` from `x` to the
max-tropical hyperplane `maxHyperplane v`. -/
def tropHyperplaneDist (v x : ProjTorus ι) : ℝ :=
  sInf (symmDist x '' maxHyperplane v)

/-- Definitional expansion of `PaperLib.Tropical.tropHyperplaneDist`. -/
theorem tropHyperplaneDist_def (v x : ProjTorus ι) :
    tropHyperplaneDist v x = sInf (symmDist x '' maxHyperplane v) := by rfl

/-- Gärtner–Jaggi Lemma 2.1 (attainment form): if `canonCoord (-x) i₀ = 0` and `j ≠ i₀` exists,
then the minimum `symmDist` from `x` to `maxHyperplane 0` is attained and equals
`(Finset.univ.erase i₀).inf' hne (canonCoord (-x))`. -/
theorem isLeast_symmDist_maxHyperplane_zero [DecidableEq ι] (x : ProjTorus ι) {i₀ : ι}
    (hi₀ : canonCoord (-x) i₀ = 0) (hne : (Finset.univ.erase i₀).Nonempty) :
    IsLeast (symmDist x '' maxHyperplane 0)
      ((Finset.univ.erase i₀).inf' hne (canonCoord (-x))) := by
  set u : ι → ℝ := canonCoord (-x)
  set δ : ℝ := (Finset.univ.erase i₀).inf' hne u
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hne u
  have hj₀_ne : j₀ ≠ i₀ := (Finset.mem_erase.mp hj₀_mem).1
  have hu_nonneg : ∀ k, 0 ≤ u k := canonCoord_nonneg (-x)
  have hx_eq : x = projTorusMk (-u) := by
    simp [u]
  refine ⟨?_, ?_⟩
  · let w : ι → ℝ := fun k ↦ if k = j₀ then 0 else -u k
    refine ⟨projTorusMk w, ?_, ?_⟩
    · have hw_nonpos : ∀ k, w k ≤ 0 := fun k ↦ by
        dsimp only [w]
        split_ifs
        · exact le_rfl
        · linarith [hu_nonneg k]
      have hcw : ∀ k, canonCoord (-projTorusMk w) k = -w k := fun k ↦ by
        rw [← map_neg, canonCoord_projTorusMk]
        have hinf : Finset.univ.inf' Finset.univ_nonempty (-w) = 0 := by
          refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty (-w) fun m _ ↦ ?_)
          · exact (Finset.inf'_le (-w) (Finset.mem_univ j₀)).trans_eq (by simp [w])
          · simp only [Pi.neg_apply]; linarith [hw_nonpos m]
        rw [hinf, Pi.neg_apply, sub_zero]
      refine mem_maxHyperplane_iff.mpr ⟨i₀, j₀, hj₀_ne.symm, ?_, ?_⟩
      · simpa [hcw, w, hj₀_ne.symm] using hi₀
      · simp [hcw, w]
    · rw [hx_eq, symmDist_comm, symmDist_projTorusMk]
      have hdiff : ∀ k, (-u - w) k = if k = j₀ then -δ else 0 := fun k ↦ by
        dsimp only [w]
        simp only [Pi.sub_apply, Pi.neg_apply]
        split_ifs with hkj
        · subst hkj; linarith [hj₀_eq]
        · ring
      have hsup : Finset.univ.sup' Finset.univ_nonempty (-u - w) = 0 := by
        refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
        · rw [hdiff k]; split_ifs <;> linarith [hj₀_eq.symm ▸ hu_nonneg j₀]
        · exact (by simp [hdiff i₀, hj₀_ne.symm] : (0 : ℝ) = (-u - w) i₀).trans_le
            (Finset.le_sup' (-u - w) (Finset.mem_univ i₀))
      have hinf : Finset.univ.inf' Finset.univ_nonempty (-u - w) = -δ := by
        refine le_antisymm ?_ (Finset.le_inf' _ _ fun k _ ↦ ?_)
        · exact (Finset.inf'_le (f := -u - w) (Finset.mem_univ j₀)).trans_eq (by simp [hdiff j₀])
        · rw [hdiff k]; split_ifs <;> linarith [hj₀_eq.symm ▸ hu_nonneg j₀]
      rw [hsup, hinf]
      ring
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, rfl⟩ := projTorusMk_surjective y
    rw [mem_maxHyperplane_iff] at hy
    obtain ⟨i₁, i₂, hi_ne, hy₁, hy₂⟩ := hy
    have hex_ne : ∃ j : ι, j ≠ i₀ ∧ canonCoord (-(projTorusMk w)) j = 0 := by
      by_cases h1 : i₁ = i₀
      · exact ⟨i₂, h1 ▸ hi_ne.symm, by simpa using hy₂⟩
      · exact ⟨i₁, h1, by simpa using hy₁⟩
    obtain ⟨j, hj_ne, hj_zero⟩ := hex_ne
    rw [← map_neg, canonCoord_projTorusMk] at hj_zero
    have hw_max : w i₀ ≤ w j := by
      have hinf_le : Finset.univ.inf' Finset.univ_nonempty (-w) ≤ (-w) i₀ :=
        Finset.inf'_le (-w) (Finset.mem_univ i₀)
      have hj_eq : Finset.univ.inf' Finset.univ_nonempty (-w) = (-w) j :=
        (sub_eq_zero.mp hj_zero).symm
      rw [hj_eq] at hinf_le
      simp only [Pi.neg_apply] at hinf_le
      linarith
    have hδ_le_uj : δ ≤ u j := Finset.inf'_le u (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)
    rw [hx_eq, symmDist_comm, symmDist_projTorusMk]
    have hle_sup := Finset.le_sup' (-u - w) (Finset.mem_univ i₀)
    have hinf_le := Finset.inf'_le (-u - w) (Finset.mem_univ j)
    simp only [Pi.sub_apply, Pi.neg_apply, hi₀, neg_zero, zero_sub] at hle_sup hinf_le
    linarith

/-- Gärtner–Jaggi Lemma 2.1: `tropHyperplaneDist 0 x` equals the minimum of `canonCoord (-x)` over
indices other than a vanishing coordinate `i₀`. -/
theorem tropHyperplaneDist_zero_eq_inf' [DecidableEq ι] (x : ProjTorus ι) {i₀ : ι}
    (hi₀ : canonCoord (-x) i₀ = 0) (hne : (Finset.univ.erase i₀).Nonempty) :
    tropHyperplaneDist 0 x = (Finset.univ.erase i₀).inf' hne (canonCoord (-x)) :=
  (isLeast_symmDist_maxHyperplane_zero x hi₀ hne).csInf_eq

/-- Gärtner–Jaggi Lemma 2.1 in representative `max - second max` form: if `i₀` maximizes `x'`
and `j ≠ i₀` exists, then `tropHyperplaneDist 0 (projTorusMk x') = x' i₀ - sup' (univ.erase i₀) x'`.
-/
theorem tropHyperplaneDist_zero_projTorusMk [DecidableEq ι] (x' : ι → ℝ) {i₀ : ι}
    (hi₀ : ∀ k : ι, x' k ≤ x' i₀) (hne : (Finset.univ.erase i₀).Nonempty) :
    tropHyperplaneDist 0 (projTorusMk x') = x' i₀ - (Finset.univ.erase i₀).sup' hne x' := by
  have hinf_neg : Finset.univ.inf' Finset.univ_nonempty (-x') = -x' i₀ :=
    le_antisymm (Finset.inf'_le (-x') (Finset.mem_univ i₀))
      (Finset.le_inf' Finset.univ_nonempty (-x') fun k _ ↦ by simpa using hi₀ k)
  have hc₀ : canonCoord (-projTorusMk x') i₀ = 0 := by
    rw [← map_neg, canonCoord_projTorusMk, hinf_neg]
    simp
  rw [tropHyperplaneDist_zero_eq_inf' (projTorusMk x') hc₀ hne]
  obtain ⟨j₁, hj₁_mem, hj₁_eq⟩ := Finset.exists_mem_eq_inf' hne (canonCoord (-projTorusMk x'))
  obtain ⟨j₂, hj₂_mem, hj₂_eq⟩ := Finset.exists_mem_eq_sup' hne x'
  have hc_apply : ∀ k, canonCoord (-projTorusMk x') k = x' i₀ - x' k := fun k ↦ by
    rw [← map_neg, canonCoord_projTorusMk, hinf_neg]
    simp only [Pi.neg_apply]
    ring
  have h1 : (Finset.univ.erase i₀).inf' hne (canonCoord (-projTorusMk x')) ≤
      x' i₀ - (Finset.univ.erase i₀).sup' hne x' := by
    rw [hj₂_eq, ← hc_apply j₂]
    exact Finset.inf'_le _ hj₂_mem
  have h2 : x' i₀ - (Finset.univ.erase i₀).sup' hne x' ≤
      (Finset.univ.erase i₀).inf' hne (canonCoord (-projTorusMk x')) := by
    rw [hj₁_eq, hc_apply j₁]
    linarith [Finset.le_sup' x' hj₁_mem]
  exact le_antisymm h1 h2

/-- Gärtner–Jaggi Corollary 2.3: distance to `maxHyperplane v` reduces by translation to
`tropHyperplaneDist 0 (x - v)`. -/
theorem tropHyperplaneDist_eq_sub (v x : ProjTorus ι) :
    tropHyperplaneDist v x = tropHyperplaneDist 0 (x - v) := by
  rw [tropHyperplaneDist_def, tropHyperplaneDist_def]
  congr 1
  ext d
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - v, ?_, ?_⟩
    · rw [mem_maxHyperplane_iff] at hy ⊢
      rwa [show (0 : ProjTorus ι) - (y - v) = v - y by abel]
    · simp [sub_eq_add_neg]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z + v, ?_, ?_⟩
    · rw [mem_maxHyperplane_iff] at hz ⊢
      rwa [show v - (z + v) = 0 - z by abel]
    · simpa [sub_add_cancel] using symmDist_add_right (x - v) z v

/-- Nonnegativity of `tropHyperplaneDist v x`. -/
theorem tropHyperplaneDist_nonneg (v x : ProjTorus ι) : 0 ≤ tropHyperplaneDist v x := by
  rw [tropHyperplaneDist_def]
  by_cases hne : (symmDist x '' maxHyperplane v).Nonempty
  · exact le_csInf hne fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ symmDist_nonneg _ _
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- When `2 ≤ Fintype.card ι`, `tropHyperplaneDist v x = 0 ↔ x ∈ maxHyperplane v`. -/
theorem tropHyperplaneDist_eq_zero_iff (hcard : 2 ≤ Fintype.card ι) {v x : ProjTorus ι} :
    tropHyperplaneDist v x = 0 ↔ x ∈ maxHyperplane v := by
  classical
  rw [tropHyperplaneDist_eq_sub]
  obtain ⟨i₀, hi₀⟩ := exists_canonCoord_eq_zero (-(x - v))
  have hne : (Finset.univ.erase i₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    omega
  have hneg : -(x - v) = v - x := by abel
  rw [tropHyperplaneDist_zero_eq_inf' (x - v) hi₀ hne, hneg]
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hne (canonCoord (v - x))
  rw [hj₀_eq]
  refine ⟨fun h0 ↦ ?_, fun hx ↦ ?_⟩
  · exact mem_maxHyperplane_iff.mpr
      ⟨i₀, j₀, (Finset.mem_erase.mp hj₀_mem).1.symm, by simpa [hneg] using hi₀, h0⟩
  · rw [mem_maxHyperplane_iff] at hx
    obtain ⟨i₁, i₂, hne12, h1, h2⟩ := hx
    have hj_zero : ∃ j ∈ Finset.univ.erase i₀, canonCoord (v - x) j = 0 := by
      by_cases hi1 : i₁ = i₀
      · exact ⟨i₂, Finset.mem_erase.mpr ⟨hi1 ▸ hne12.symm, Finset.mem_univ _⟩, h2⟩
      · exact ⟨i₁, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩, h1⟩
    obtain ⟨j, hj_mem, hj_eq⟩ := hj_zero
    refine le_antisymm ?_ (canonCoord_nonneg (v - x) j₀)
    calc canonCoord (v - x) j₀
        = (Finset.univ.erase i₀).inf' hne (canonCoord (v - x)) := hj₀_eq.symm
      _ ≤ canonCoord (v - x) j := Finset.inf'_le _ hj_mem
      _ = 0 := hj_eq

end HyperplaneDistance

/-! ### 3. Tropical Radon Lemma and Non-Separability -/

section RadonAndSeparation

/-- If the max-tropical convex hulls of `A` and `B` intersect, then no set `C` that is both
max-tropically convex and co-max-tropically convex can separate `A` from `B`. -/
theorem not_separable_of_maxTropHull_inter_nonempty {ι : Type*}
    {A B C : Set (ProjTorus ι)} (hC : IsMaxTropConvex C) (hCc : IsMaxTropConvex Cᶜ)
    (hAB : (maxTropHull A ∩ maxTropHull B).Nonempty) (hAC : A ⊆ C) (hBC : B ⊆ Cᶜ) : False := by
  obtain ⟨z, hzA, hzB⟩ := hAB
  have hzC : z ∈ C := maxTropHull_min hAC hC hzA
  have hzCc : z ∈ Cᶜ := maxTropHull_min hBC hCc hzB
  exact hzCc hzC

/-- Union of open max-tropical sectors over a subset `K : Set ι` of indices, together with
points whose maximizers all lie in `K`. -/
private def sectorUnionMax {ι : Type*} (v : ProjTorus ι) (K : Set ι) : Set (ProjTorus ι) :=
  {x | ∃ y : ι → ℝ, projTorusMk y = x - v ∧ ∀ k, k ∉ K → ∃ j ∈ K, y k < y j}

private lemma isMaxTropConvex_sectorUnionMax {ι : Type*} (v : ProjTorus ι) (K : Set ι) :
    IsMaxTropConvex (sectorUnionMax v K) := by
  obtain ⟨v', rfl⟩ := projTorusMk_surjective v
  rw [isMaxTropConvex_iff_preimage, isMaxTropCone_iff]
  intro x hx y hy a b
  obtain ⟨ux, hux, hx_cond⟩ := hx
  obtain ⟨uy, huy, hy_cond⟩ := hy
  rw [← map_sub] at hux huy
  obtain ⟨cx, hcx⟩ := projTorusMk_eq_iff.mp hux
  obtain ⟨cy, hcy⟩ := projTorusMk_eq_iff.mp huy
  have hux_sub : ∀ k, ux k = (x k - v' k) + cx := fun k ↦ by simpa using congrFun hcx k
  have huy_sub : ∀ k, uy k = (y k - v' k) + cy := fun k ↦ by simpa using congrFun hcy k
  refine ⟨((x + a • (1 : ι → ℝ)) ⊔ (y + b • (1 : ι → ℝ))) - v', by rw [map_sub], fun k hk ↦ ?_⟩
  obtain ⟨jx, hjxK, hjx⟩ := hx_cond k hk
  obtain ⟨jy, hjyK, hjy⟩ := hy_cond k hk
  simp only [Pi.sub_apply, Pi.sup_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one]
  have hkx : x k - v' k < x jx - v' jx := by linarith [hux_sub k, hux_sub jx]
  have hky : y k - v' k < y jy - v' jy := by linarith [huy_sub k, huy_sub jy]
  rcases le_total (x k + a) (y k + b) with hxy | hyx
  · refine ⟨jy, hjyK, ?_⟩
    rw [sup_eq_right.mpr hxy]
    linarith [le_max_right (x jy + a) (y jy + b), hky]
  · refine ⟨jx, hjxK, ?_⟩
    rw [sup_eq_left.mpr hyx]
    linarith [le_max_left (x jx + a) (y jx + b), hkx]

/-- If `(maxTropHull A ∩ maxTropHull B).Nonempty`, then no hyperplane `v` and disjoint sector
index sets `KA, KB` can separate `A` into `⋃ i ∈ KA, openMaxSector v i` and `B` into
`⋃ i ∈ KB, openMaxSector v i`. -/
theorem not_sectorSeparable_of_maxTropHull_inter_nonempty {ι : Type*} [Finite ι] [Nonempty ι]
    {A B : Set (ProjTorus ι)} (hAB : (maxTropHull A ∩ maxTropHull B).Nonempty)
    (v : ProjTorus ι) {KA KB : Set ι} (hdisj : Disjoint KA KB)
    (hA : A ⊆ ⋃ i ∈ KA, openMaxSector v i) (hB : B ⊆ ⋃ i ∈ KB, openMaxSector v i) : False := by
  cases nonempty_fintype ι
  have hA' : A ⊆ sectorUnionMax v KA := fun a ha ↦ by
    obtain ⟨i, hiK, hi⟩ := Set.mem_iUnion₂.mp (hA ha)
    obtain ⟨y, hy, hlt⟩ := hi
    exact ⟨y, hy, fun k hk ↦ ⟨i, hiK, hlt k fun hki ↦ hk (hki ▸ hiK)⟩⟩
  have hB' : B ⊆ sectorUnionMax v KB := fun b hb ↦ by
    obtain ⟨i, hiK, hi⟩ := Set.mem_iUnion₂.mp (hB hb)
    obtain ⟨y, hy, hlt⟩ := hi
    exact ⟨y, hy, fun k hk ↦ ⟨i, hiK, hlt k fun hki ↦ hk (hki ▸ hiK)⟩⟩
  obtain ⟨z, hzA, hzB⟩ := hAB
  obtain ⟨ya, hya, ha_cond⟩ := maxTropHull_min hA' (isMaxTropConvex_sectorUnionMax v KA) hzA
  obtain ⟨yb, hyb, hb_cond⟩ := maxTropHull_min hB' (isMaxTropConvex_sectorUnionMax v KB) hzB
  obtain ⟨c, hc⟩ := projTorusMk_eq_iff.mp (hya.trans hyb.symm)
  obtain ⟨i₀, hi₀⟩ := Finset.univ.exists_max_image ya Finset.univ_nonempty
  by_cases hiA : i₀ ∈ KA
  · have hiB : i₀ ∉ KB := fun h ↦ Set.disjoint_left.mp hdisj hiA h
    obtain ⟨j, _, hj_lt⟩ := hb_cond i₀ hiB
    have hya_j := congrFun hc j
    have hya_i := congrFun hc i₀
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hya_j hya_i
    have hle := hi₀.2 j (Finset.mem_univ j)
    linarith
  · obtain ⟨j, _, hj_lt⟩ := ha_cond i₀ hiA
    have hle := hi₀.2 j (Finset.mem_univ j)
    linarith

private lemma continuous_sup'_finset {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.sup' hs fun a ↦ f a x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hEq : (fun x ↦ (Finset.cons a t hat).sup' ⟨a, Finset.mem_cons_self a t⟩ fun b ↦ f b x) =
        fun x ↦ max (f a x) (t.sup' ht fun b ↦ f b x) := funext fun x ↦ by
      rw [Finset.sup'_cons ht]
    rw [hEq]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma radon_fin_succ {m : ℕ} (p : Fin ((m + 1) + 1) → ProjTorus (Fin (m + 1))) :
    ∃ I J : Finset (Fin ((m + 1) + 1)), I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧
      I ∪ J = Finset.univ ∧ (maxTropHull (p '' I) ∩ maxTropHull (p '' J)).Nonempty := by
  let d : ℕ := m + 1
  choose v hv using fun r : Fin (d + 1) ↦ projTorusMk_surjective (p r)
  let D : ℝ := 1 + 2 * ∑ r : Fin (d + 1), ∑ j : Fin d, |v r j|
  let K : ℝ := 2 * ((d + 1 : ℕ) : ℝ) * D
  have hD_pos : 0 < D := by
    have : 0 ≤ ∑ r : Fin (d + 1), ∑ j : Fin d, |v r j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hK_pos : 0 < K := by positivity
  let phiPos : EuclideanSpace ℝ (Fin (d + 1)) → Fin d → ℝ := fun x j ↦
    Finset.univ.sup' Finset.univ_nonempty fun r ↦ K * x r + v r j
  let phiNeg : EuclideanSpace ℝ (Fin (d + 1)) → Fin d → ℝ := fun x j ↦
    Finset.univ.sup' Finset.univ_nonempty fun r ↦ K * (-x r) + v r j
  let F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) := fun x ↦
    WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦
      (phiPos x i.castSucc - phiPos x (Fin.last m)) -
        (phiNeg x i.castSucc - phiNeg x (Fin.last m))) (∑ r : Fin (d + 1), x r))
  have hphiPos_cont : ∀ j : Fin d, Continuous (fun x ↦ phiPos x j) := fun j ↦
    continuous_sup'_finset Finset.univ Finset.univ_nonempty _ fun r _ ↦
      (continuous_const.mul (PiLp.continuous_apply 2 _ r)).add continuous_const
  have hphiNeg_cont : ∀ j : Fin d, Continuous (fun x ↦ phiNeg x j) := fun j ↦
    continuous_sup'_finset Finset.univ Finset.univ_nonempty _ fun r _ ↦
      (continuous_const.mul ((PiLp.continuous_apply 2 _ r).neg)).add continuous_const
  have hF_cont : Continuous F := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [Fin.snoc_last]
      exact continuous_finsetSum Finset.univ fun r _ ↦ PiLp.continuous_apply 2 _ r
    · simp only [Fin.snoc_castSucc]
      exact ((hphiPos_cont i.castSucc).sub (hphiPos_cont (Fin.last m))).sub
        ((hphiNeg_cont i.castSucc).sub (hphiNeg_cont (Fin.last m)))
  have hphi_neg : ∀ x j, phiPos (-x) j = phiNeg x j ∧ phiNeg (-x) j = phiPos x j := fun x j ↦ by
    refine ⟨?_, ?_⟩
    · refine Finset.sup'_congr Finset.univ_nonempty rfl fun r _ ↦ ?_
      simp
    · refine Finset.sup'_congr Finset.univ_nonempty rfl fun r _ ↦ ?_
      simp
  have hF_odd : ∀ x, F (-x) = -F x := fun x ↦ by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [F, Finset.sum_neg_distrib]
    · simp only [F, PiLp.neg_apply, Fin.snoc_castSucc, (hphi_neg x _).1, (hphi_neg x _).2]
      ring
  have hex_zero : ∃ x : AntipodalSphere (d + 1), F x.1 = 0 := by
    by_contra! hne
    let g : AntipodalSphere (d + 1) → AntipodalSphere d := fun x ↦
      ⟨‖F x.1‖⁻¹ • F x.1, mem_sphere_zero_iff_norm.mpr (by
        have hpos : 0 < ‖F x.1‖ := norm_pos_iff.mpr (hne x)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])⟩
    have hg_cont : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_norm.comp (hF_cont.comp AntipodalSphere.continuous_val)).inv₀
        fun x ↦ norm_ne_zero_iff.mpr (hne x)).smul
        (hF_cont.comp AntipodalSphere.continuous_val)
    have hg_anti : ∀ a : Multiplicative (ZMod 2), ∀ x : AntipodalSphere (d + 1),
        g (a • x) = a • g x := fun a x ↦ by
      rcases eq_or_ne a 1 with rfl | ha
      · simp
      · have hsign := AntipodalSphere.zmod2Sign_of_ne_one ha
        have hax : (a • x).1 = -x.1 := by
          ext r
          rw [AntipodalSphere.val_smul_apply, hsign, neg_one_mul, PiLp.neg_apply]
        apply AntipodalSphere.ext
        intro k
        have h1 : (a • g x).1 k = -((g x).1 k) := by
          rw [AntipodalSphere.val_smul_apply, hsign, neg_one_mul]
        rw [h1]
        simp only [g, hax, hF_odd x.1, norm_neg, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        ring
    exact no_antipodal_map_sphere_succ d g hg_cont hg_anti
  obtain ⟨x, hx0⟩ := hex_zero
  have hsum0 : ∑ r : Fin (d + 1), x.1 r = 0 := by
    have hlast := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u (Fin.last m)) hx0
    simpa [F] using hlast
  have hsum_sq : ∑ r : Fin (d + 1), (x.1 r) ^ 2 = 1 := AntipodalSphere.sum_sq_val x
  have hsum_abs : (1 : ℝ) ≤ ∑ r : Fin (d + 1), |x.1 r| := by
    calc (1 : ℝ) = ∑ r : Fin (d + 1), (x.1 r) ^ 2 := hsum_sq.symm
      _ ≤ ∑ r : Fin (d + 1), |x.1 r| := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have habs : |x.1 r| ≤ 1 := AntipodalSphere.abs_apply_le_one x r
        nlinarith [sq_abs (x.1 r), abs_nonneg (x.1 r)]
  let I₀ : Finset (Fin (d + 1)) := Finset.univ.filter fun r ↦ 0 < x.1 r
  let J₀ : Finset (Fin (d + 1)) := Finset.univ.filter fun r ↦ x.1 r < 0
  have hsplit_pos : ∑ r ∈ I₀, x.1 r = ∑ r ∈ J₀, (-x.1 r) := by
    have h1 : (∑ r ∈ I₀, x.1 r) - (∑ r ∈ J₀, (-x.1 r)) = ∑ r : Fin (d + 1), x.1 r := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r ↦ 0 < x.1 r)]
      have hsub : Finset.univ.filter (fun r ↦ ¬ 0 < x.1 r) =
          J₀ ∪ Finset.univ.filter (fun r ↦ x.1 r = 0) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, J₀]
        grind
      rw [hsub, Finset.sum_union (Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ h1.ne h2)]
      have hz : ∑ r ∈ Finset.univ.filter (fun r ↦ x.1 r = 0), x.1 r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ (Finset.mem_filter.mp hr).2
      rw [hz, add_zero, Finset.sum_neg_distrib]
      ring
    linarith
  have hsplit_abs : ∑ r ∈ I₀, x.1 r + ∑ r ∈ J₀, (-x.1 r) = ∑ r : Fin (d + 1), |x.1 r| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r ↦ 0 < x.1 r)]
    have hsub : Finset.univ.filter (fun r ↦ ¬ 0 < x.1 r) =
        J₀ ∪ Finset.univ.filter (fun r ↦ x.1 r = 0) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, J₀]
      grind
    rw [hsub, Finset.sum_union (Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ h1.ne h2)]
    have hz : ∑ r ∈ Finset.univ.filter (fun r ↦ x.1 r = 0), |x.1 r| = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
    rw [hz, add_zero]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r hr ↦ (abs_of_pos (Finset.mem_filter.mp hr).2).symm)
      (Finset.sum_congr rfl fun r hr ↦ (abs_of_neg (Finset.mem_filter.mp hr).2).symm)
  have hI₀_sum : (1 / 2 : ℝ) ≤ ∑ r ∈ I₀, x.1 r := by linarith
  have hJ₀_sum : (1 / 2 : ℝ) ≤ ∑ r ∈ J₀, (-x.1 r) := by linarith
  have hI₀_ne : I₀.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hI₀_sum
    linarith
  have hJ₀_ne : J₀.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hJ₀_sum
    linarith
  obtain ⟨r₁, hr₁_mem, hr₁_le⟩ : ∃ r₁ ∈ I₀, (1 : ℝ) / (2 * ((d + 1 : ℕ) : ℝ)) ≤ x.1 r₁ := by
    by_contra! hall
    have hlt : ∑ r ∈ I₀, x.1 r < ∑ _ ∈ I₀, (1 : ℝ) / (2 * ((d + 1 : ℕ) : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hI₀_ne hall
    have hle_sum : ∑ _ ∈ I₀, (1 : ℝ) / (2 * ((d + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (I₀.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_univ I₀).trans_eq (Fintype.card_fin (d + 1))
      calc (I₀.card : ℝ) * (1 / (2 * ((d + 1 : ℕ) : ℝ)))
          ≤ ((d + 1 : ℕ) : ℝ) * (1 / (2 * ((d + 1 : ℕ) : ℝ))) := by gcongr
        _ = 1 / 2 := by field_simp
    linarith
  obtain ⟨r₂, hr₂_mem, hr₂_le⟩ : ∃ r₂ ∈ J₀, (1 : ℝ) / (2 * ((d + 1 : ℕ) : ℝ)) ≤ -x.1 r₂ := by
    by_contra! hall
    have hlt : ∑ r ∈ J₀, (-x.1 r) < ∑ _ ∈ J₀, (1 : ℝ) / (2 * ((d + 1 : ℕ) : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hJ₀_ne hall
    have hle_sum : ∑ _ ∈ J₀, (1 : ℝ) / (2 * ((d + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (J₀.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_univ J₀).trans_eq (Fintype.card_fin (d + 1))
      calc (J₀.card : ℝ) * (1 / (2 * ((d + 1 : ℕ) : ℝ)))
          ≤ ((d + 1 : ℕ) : ℝ) * (1 / (2 * ((d + 1 : ℕ) : ℝ))) := by gcongr
        _ = 1 / 2 := by field_simp
    linarith
  have hv_gap : ∀ r a j, |v r j - v a j| < D := fun r a j ↦ by
    have hr : |v r j| ≤ ∑ s : Fin (d + 1), ∑ k : Fin d, |v s k| :=
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (v r k)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (fun (s : Fin (d + 1)) _ ↦ Finset.sum_nonneg fun (k : Fin d) _ ↦ abs_nonneg (v s k))
          (Finset.mem_univ r))
    have ha : |v a j| ≤ ∑ s : Fin (d + 1), ∑ k : Fin d, |v s k| :=
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (v a k)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (fun (s : Fin (d + 1)) _ ↦ Finset.sum_nonneg fun (k : Fin d) _ ↦ abs_nonneg (v s k))
          (Finset.mem_univ a))
    calc |v r j - v a j| ≤ |v r j| + |v a j| := abs_sub _ _
      _ < D := by dsimp only [D]; linarith
  have hK_half : K * ((1 : ℝ) / (2 * ((d + 1 : ℕ) : ℝ))) = D := by
    dsimp only [K]; field_simp
  have hphiPos_eq : ∀ j : Fin d, phiPos x.1 j = I₀.sup' hI₀_ne fun r ↦ K * x.1 r + v r j := by
    intro j
    refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_) ?_
    · by_cases hrI : r ∈ I₀
      · exact Finset.le_sup' (fun s ↦ K * x.1 s + v s j) hrI
      · have hrx : x.1 r ≤ 0 := by
          simpa [I₀, Finset.mem_filter] using hrI
        have hgap := (le_abs_self _).trans_lt (hv_gap r r₁ j)
        have hle1 : K * x.1 r + v r j ≤ v r j := by nlinarith
        have hle2 : D + v r₁ j ≤ K * x.1 r₁ + v r₁ j := by
          have := mul_le_mul_of_nonneg_left hr₁_le hK_pos.le
          linarith
        have hlt_r₁ : K * x.1 r + v r j < K * x.1 r₁ + v r₁ j := by linarith
        exact hlt_r₁.le.trans (Finset.le_sup' (fun s ↦ K * x.1 s + v s j) hr₁_mem)
    · refine Finset.sup'_le _ _ fun r _ ↦ ?_
      exact Finset.le_sup' (fun s ↦ K * x.1 s + v s j) (Finset.mem_univ r)
  have hphiNeg_eq : ∀ j : Fin d, phiNeg x.1 j = J₀.sup' hJ₀_ne fun r ↦ K * (-x.1 r) + v r j := by
    intro j
    refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_) ?_
    · by_cases hrJ : r ∈ J₀
      · exact Finset.le_sup' (fun s ↦ K * (-x.1 s) + v s j) hrJ
      · have hrx : -x.1 r ≤ 0 := by
          have : 0 ≤ x.1 r := by simpa [J₀, Finset.mem_filter] using hrJ
          linarith
        have hgap := (le_abs_self _).trans_lt (hv_gap r r₂ j)
        have hle1 : K * (-x.1 r) + v r j ≤ v r j := by nlinarith
        have hle2 : D + v r₂ j ≤ K * (-x.1 r₂) + v r₂ j := by
          have := mul_le_mul_of_nonneg_left hr₂_le hK_pos.le
          linarith
        have hlt_r₂ : K * (-x.1 r) + v r j < K * (-x.1 r₂) + v r₂ j := by linarith
        exact hlt_r₂.le.trans (Finset.le_sup' (fun s ↦ K * (-x.1 s) + v s j) hr₂_mem)
    · refine Finset.sup'_le _ _ fun r _ ↦ ?_
      exact Finset.le_sup' (fun s ↦ K * (-x.1 s) + v s j) (Finset.mem_univ r)
  let I : Finset (Fin (d + 1)) := Finset.univ.filter fun r ↦ 0 ≤ x.1 r
  have hI₀_sub : I₀ ⊆ I := fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.le⟩
  have hI_ne : I.Nonempty := hI₀_ne.mono hI₀_sub
  have hdisj : Disjoint I J₀ := Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ by linarith
  have hunion : I ∪ J₀ = Finset.univ := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, I, J₀]
    exact iff_true_intro (le_or_gt 0 (x.1 r))
  have hz_eq : projTorusMk (phiPos x.1) = projTorusMk (phiNeg x.1) := by
    refine projTorusMk_eq_iff.mpr
      ⟨phiPos x.1 (Fin.last m) - phiNeg x.1 (Fin.last m), funext fun j ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · ring
    · have hi := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i.castSucc) hx0
      simp only [F, PiLp.zero_apply, Fin.snoc_castSucc] at hi
      linarith
  have hzI₀ : projTorusMk (phiPos x.1) ∈ maxTropHull (p '' I₀) := by
    have hK_cone := isMaxTropConvex_iff_preimage.mp (isMaxTropConvex_maxTropHull (p '' I₀))
    have hrep : phiPos x.1 = I₀.sup' hI₀_ne (fun r ↦ v r + (K * x.1 r) • (1 : Fin d → ℝ)) := by
      ext j
      rw [hphiPos_eq j, Finset.sup'_apply]
      refine Finset.sup'_congr hI₀_ne rfl fun r _ ↦ ?_
      simp [add_comm]
    change phiPos x.1 ∈ projTorusMk ⁻¹' maxTropHull (p '' I₀)
    rw [hrep]
    refine hK_cone.finset_sup'_mem I₀ hI₀_ne fun r hr ↦ hK_cone.add_smul_one_mem ?_ (K * x.1 r)
    change projTorusMk (v r) ∈ maxTropHull (p '' I₀)
    rw [hv r]
    exact subset_maxTropHull _ ⟨r, hr, rfl⟩
  have hzJ₀ : projTorusMk (phiNeg x.1) ∈ maxTropHull (p '' J₀) := by
    have hK_cone := isMaxTropConvex_iff_preimage.mp (isMaxTropConvex_maxTropHull (p '' J₀))
    have hrep : phiNeg x.1 =
        J₀.sup' hJ₀_ne (fun r ↦ v r + (K * (-x.1 r)) • (1 : Fin d → ℝ)) := by
      ext j
      rw [hphiNeg_eq j, Finset.sup'_apply]
      refine Finset.sup'_congr hJ₀_ne rfl fun r _ ↦ ?_
      simp [add_comm]
    change phiNeg x.1 ∈ projTorusMk ⁻¹' maxTropHull (p '' J₀)
    rw [hrep]
    refine hK_cone.finset_sup'_mem J₀ hJ₀_ne fun r hr ↦
      hK_cone.add_smul_one_mem ?_ (K * (-x.1 r))
    change projTorusMk (v r) ∈ maxTropHull (p '' J₀)
    rw [hv r]
    exact subset_maxTropHull _ ⟨r, hr, rfl⟩
  have hzI : projTorusMk (phiPos x.1) ∈ maxTropHull (p '' I) :=
    maxTropHull_mono (Set.image_mono (Finset.coe_subset.mpr hI₀_sub)) hzI₀
  exact ⟨I, J₀, hI_ne, hJ₀_ne, hdisj, hunion, ⟨projTorusMk (phiPos x.1), hzI, hz_eq ▸ hzJ₀⟩⟩

/-- **Tropical Radon Lemma** (Briec–Horvath / Jaggi): any `Fintype.card ι + 1` points in
`ProjTorus ι` can be partitioned into two nonempty disjoint subsets whose max-tropical convex hulls
intersect. -/
theorem exists_radon_partition_maxTropHull {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : Fin (Fintype.card ι + 1) → ProjTorus ι) :
    ∃ I J : Finset (Fin (Fintype.card ι + 1)), I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧
      I ∪ J = Finset.univ ∧ (maxTropHull (p '' I) ∩ maxTropHull (p '' J)).Nonempty := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e' : ι ≃ Fin (m + 1) := e.trans (finCongr hm)
  let lFwd : (ι → ℝ) →ₗ[ℝ] ProjTorus (Fin (m + 1)) :=
    projTorusMk.comp (LinearEquiv.funCongrLeft ℝ ℝ e'.symm).toLinearMap
  have hlFwd_ker : constLine ι ≤ LinearMap.ker lFwd := fun x hx ↦ by
    obtain ⟨c, rfl⟩ := mem_constLine_iff.mp hx
    rw [LinearMap.mem_ker]
    change projTorusMk ((c • (1 : ι → ℝ)) ∘ e'.symm) = 0
    rw [show (c • (1 : ι → ℝ)) ∘ e'.symm = c • (1 : Fin (m + 1) → ℝ) by ext; simp]
    exact projTorusMk_smul_one c
  let lInv : (Fin (m + 1) → ℝ) →ₗ[ℝ] ProjTorus ι :=
    projTorusMk.comp (LinearEquiv.funCongrLeft ℝ ℝ e').toLinearMap
  have hlInv_ker : constLine (Fin (m + 1)) ≤ LinearMap.ker lInv := fun y hy ↦ by
    obtain ⟨c, rfl⟩ := mem_constLine_iff.mp hy
    rw [LinearMap.mem_ker]
    change projTorusMk ((c • (1 : Fin (m + 1) → ℝ)) ∘ e') = 0
    rw [show (c • (1 : Fin (m + 1) → ℝ)) ∘ e' = c • (1 : ι → ℝ) by ext; simp]
    exact projTorusMk_smul_one c
  let Φ : ProjTorus ι ≃+ ProjTorus (Fin (m + 1)) :=
    { toFun := (constLine ι).liftQ lFwd hlFwd_ker
      invFun := (constLine (Fin (m + 1))).liftQ lInv hlInv_ker
      left_inv := fun u ↦ by
        obtain ⟨x, rfl⟩ := projTorusMk_surjective u
        rw [projTorusMk_def, Submodule.mkQ_apply, Submodule.liftQ_apply]
        change (constLine (Fin (m + 1))).liftQ lInv hlInv_ker (projTorusMk (x ∘ e'.symm)) =
          (constLine ι).mkQ x
        rw [projTorusMk_def, Submodule.mkQ_apply, Submodule.liftQ_apply]
        change projTorusMk ((x ∘ e'.symm) ∘ e') = (constLine ι).mkQ x
        rw [← projTorusMk_def, show (x ∘ e'.symm) ∘ e' = x by ext; simp]
      right_inv := fun v ↦ by
        obtain ⟨y, rfl⟩ := projTorusMk_surjective v
        rw [projTorusMk_def, Submodule.mkQ_apply, Submodule.liftQ_apply]
        change (constLine ι).liftQ lFwd hlFwd_ker (projTorusMk (y ∘ e')) =
          (constLine (Fin (m + 1))).mkQ y
        rw [projTorusMk_def, Submodule.mkQ_apply, Submodule.liftQ_apply]
        change projTorusMk ((y ∘ e') ∘ e'.symm) = (constLine (Fin (m + 1))).mkQ y
        rw [← projTorusMk_def, show (y ∘ e') ∘ e'.symm = y by ext; simp]
      map_add' := ((constLine ι).liftQ lFwd hlFwd_ker).map_add }
  have hΦ : ∀ z : ι → ℝ, Φ (projTorusMk z) = projTorusMk (z ∘ e'.symm) := fun z ↦ by
    change (constLine ι).liftQ lFwd hlFwd_ker (projTorusMk z) = lFwd z
    rw [projTorusMk_def, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hΦ_symm : ∀ z : Fin (m + 1) → ℝ, Φ.symm (projTorusMk z) = projTorusMk (z ∘ e') :=
    fun z ↦ by
      change (constLine (Fin (m + 1))).liftQ lInv hlInv_ker (projTorusMk z) = lInv z
      rw [projTorusMk_def, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hΦ_max : ∀ A : Set (ProjTorus ι), IsMaxTropConvex A ↔ IsMaxTropConvex (Φ '' A) := by
    intro A
    rw [isMaxTropConvex_iff_preimage, isMaxTropConvex_iff_preimage,
      isMaxTropCone_iff, isMaxTropCone_iff]
    refine ⟨fun hK x hx y hy a b ↦ ?_, fun hK x hx y hy a b ↦ ?_⟩
    · have hmem : ∀ z : Fin (m + 1) → ℝ,
          projTorusMk z ∈ Φ '' A ↔ projTorusMk (z ∘ e') ∈ A := fun z ↦
        ⟨fun ⟨u, hu, huv⟩ ↦ by
           rw [← hΦ_symm z, ← huv, Φ.symm_apply_apply]
           exact hu,
         fun hz ↦ ⟨projTorusMk (z ∘ e'), hz, by
           rw [hΦ, show (z ∘ e') ∘ e'.symm = z by ext; simp]⟩⟩
      rw [Set.mem_preimage, hmem] at hx hy ⊢
      have hEq : ((x + a • (1 : Fin (m + 1) → ℝ)) ⊔ (y + b • (1 : Fin (m + 1) → ℝ))) ∘ e' =
          ((x ∘ e') + a • (1 : ι → ℝ)) ⊔ ((y ∘ e') + b • (1 : ι → ℝ)) := by
        ext k; simp
      rw [hEq]
      exact hK hx hy a b
    · have hmem : ∀ z : ι → ℝ,
          projTorusMk z ∈ A ↔ projTorusMk (z ∘ e'.symm) ∈ Φ '' A := fun z ↦
        ⟨fun hz ↦ ⟨projTorusMk z, hz, hΦ z⟩,
         fun ⟨u, hu, huv⟩ ↦ by
           rw [← hΦ z] at huv
           exact (Φ.injective huv) ▸ hu⟩
      rw [Set.mem_preimage, hmem] at hx hy ⊢
      have hEq : ((x + a • (1 : ι → ℝ)) ⊔ (y + b • (1 : ι → ℝ))) ∘ e'.symm =
          ((x ∘ e'.symm) + a • (1 : Fin (m + 1) → ℝ)) ⊔
            ((y ∘ e'.symm) + b • (1 : Fin (m + 1) → ℝ)) := by
        ext k; simp
      rw [hEq]
      exact hK hx hy a b
  have hΦ_hull : ∀ A : Set (ProjTorus ι), Φ '' maxTropHull A = maxTropHull (Φ '' A) := by
    intro A
    refine Set.Subset.antisymm ?_ ?_
    · rw [Set.image_subset_iff]
      refine maxTropHull_min (fun a ha ↦ subset_maxTropHull _ ⟨a, ha, rfl⟩) ?_
      rw [hΦ_max, Φ.surjective.image_preimage]
      exact isMaxTropConvex_maxTropHull (Φ '' A)
    · refine maxTropHull_min (Set.image_mono (subset_maxTropHull A)) ?_
      exact (hΦ_max (maxTropHull A)).mp (isMaxTropConvex_maxTropHull A)
  let p' : Fin ((m + 1) + 1) → ProjTorus (Fin (m + 1)) :=
    fun r ↦ Φ (p (Fin.cast (congrArg (· + 1) hm.symm) r))
  obtain ⟨I', J', hI'_ne, hJ'_ne, hdisj', hunion', ⟨z', hzI', hzJ'⟩⟩ := radon_fin_succ p'
  let f : Fin ((m + 1) + 1) → Fin (Fintype.card ι + 1) := Fin.cast (congrArg (· + 1) hm.symm)
  let emb : Fin ((m + 1) + 1) ↪ Fin (Fintype.card ι + 1) := ⟨f, Fin.cast_injective _⟩
  let I : Finset (Fin (Fintype.card ι + 1)) := I'.map emb
  let J : Finset (Fin (Fintype.card ι + 1)) := J'.map emb
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun r hrI hrJ ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hrI
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hrJ
    exact Finset.disjoint_left.mp hdisj' ha ((emb.injective hab) ▸ hb)
  refine ⟨I, J, hI'_ne.map, hJ'_ne.map, hdisj, ?_, ?_⟩
  · ext r
    have hmem := Finset.mem_univ (Fin.cast (congrArg (· + 1) hm) r)
    rw [← hunion', Finset.mem_union] at hmem
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hmem with hrI | hrJ
    · exact Or.inl (Finset.mem_map.mpr
        ⟨Fin.cast (congrArg (· + 1) hm) r, hrI, by ext; simp [emb, f]⟩)
    · exact Or.inr (Finset.mem_map.mpr
        ⟨Fin.cast (congrArg (· + 1) hm) r, hrJ, by ext; simp [emb, f]⟩)
  · have hpI : Φ '' (p '' (I : Set _)) = p' '' (I' : Set _) := by
      ext u
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨p (emb x), ⟨emb x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    have hpJ : Φ '' (p '' (J : Set _)) = p' '' (J' : Set _) := by
      ext u
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨p (emb x), ⟨emb x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    have hzI'' : z' ∈ Φ '' maxTropHull (p '' (I : Set _)) := by
      rw [hΦ_hull, hpI]; exact hzI'
    have hzJ'' : z' ∈ Φ '' maxTropHull (p '' (J : Set _)) := by
      rw [hΦ_hull, hpJ]; exact hzJ'
    obtain ⟨z, hz1, rfl⟩ := hzI''
    obtain ⟨w, hw1, hzw⟩ := hzJ''
    exact ⟨z, hz1, (Φ.injective hzw) ▸ hw1⟩

end RadonAndSeparation

/-! ### 4. VC Dimension of Open Max-Tropical Sectors (Jaggi–Katz–Wagner) -/

section VCDimension

/-- No set of `Fintype.card ι + 1` points in `ProjTorus ι` can be shattered by
`openMaxSectors ι`. -/
theorem not_shattersSet_openMaxSectors_of_card_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Finset (ProjTorus ι)} (hcard : S.card = Fintype.card ι + 1) :
    ¬ ProbabilityTheory.ShattersSet (openMaxSectors ι) (S : Set (ProjTorus ι)) := by
  intro hshat
  let e : Fin (Fintype.card ι + 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let p : Fin (Fintype.card ι + 1) → ProjTorus ι := fun r ↦ (e r).1
  obtain ⟨I, J, _, _, hdisj, _, hAB⟩ := exists_radon_partition_maxTropHull p
  have hT_sub : (p '' (I : Set _) : Set (ProjTorus ι)) ⊆ (S : Set (ProjTorus ι)) := by
    rintro _ ⟨r, _, rfl⟩; exact (e r).2
  obtain ⟨C, hC_mem, hC_eq⟩ := hshat hT_sub
  obtain ⟨v, i, rfl⟩ := mem_openMaxSectors_iff.mp hC_mem
  have hAC : p '' (I : Set _) ⊆ openMaxSector v i := by
    intro x hx
    have : x ∈ (S : Set (ProjTorus ι)) ∩ openMaxSector v i := hC_eq.symm ▸ hx
    exact this.2
  have hBC : p '' (J : Set _) ⊆ (openMaxSector v i)ᶜ := by
    rintro _ ⟨r, hrJ, rfl⟩ hmem
    have hmem_inter : p r ∈ (S : Set (ProjTorus ι)) ∩ openMaxSector v i := ⟨(e r).2, hmem⟩
    rw [hC_eq] at hmem_inter
    obtain ⟨s, hsI, hs_eq⟩ := hmem_inter
    have hes : e s = e r := Subtype.ext hs_eq
    have hrs : r = s := (e.injective hes).symm
    exact Finset.disjoint_right.mp hdisj hrJ (hrs ▸ hsI)
  exact not_separable_of_maxTropHull_inter_nonempty
    (isMaxTropConvex_openMaxSector v i) (isMaxTropConvex_openMaxSector_compl v i) hAB hAC hBC

/-- For any finite index type `ι`, `openMaxSectors ι` has VC dimension at most `Fintype.card ι`. -/
theorem hasVCDimLe_openMaxSectors (ι : Type*) [Fintype ι] :
    ProbabilityTheory.HasVCDimLe (openMaxSectors ι) (Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · intro S hcard hshat
    rw [Fintype.card_eq_zero] at hcard
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hS
    obtain ⟨C, hC_mem, _⟩ := hshat (Set.singleton_subset_iff.mpr hx)
    obtain ⟨_, i, _⟩ := mem_openMaxSectors_iff.mp hC_mem
    exact hEmpty.false i
  · exact fun _ hcard ↦ not_shattersSet_openMaxSectors_of_card_eq hcard

/-- Standard basis points in `ProjTorus ι`:
`tropBasisPoint ι i = projTorusMk (fun j ↦ if j = i then 1 else 0)`. -/
def tropBasisPoint (ι : Type*) [DecidableEq ι] (i : ι) : ProjTorus ι :=
  projTorusMk fun j ↦ if j = i then (1 : ℝ) else 0

/-- Definitional expansion of `PaperLib.Tropical.tropBasisPoint`. -/
theorem tropBasisPoint_def (ι : Type*) [DecidableEq ι] (i : ι) :
    tropBasisPoint ι i = projTorusMk fun j ↦ if j = i then (1 : ℝ) else 0 := by rfl

/-- Injectivity of `tropBasisPoint ι`. -/
theorem tropBasisPoint_injective {ι : Type*} [DecidableEq ι] :
    Function.Injective (tropBasisPoint ι) := by
  intro i₁ i₂ hEq
  by_contra hne
  obtain ⟨c, hc⟩ := projTorusMk_eq_iff.mp hEq
  have h1 : (1 : ℝ) = 0 + c := by
    have h := congrFun hc i₁
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ↓reduceIte] at h
    simpa [hne] using h
  have h2 : (0 : ℝ) = 1 + c := by
    have h := congrFun hc i₂
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ↓reduceIte] at h
    simpa [Ne.symm hne] using h
  linarith

/-- Jaggi–Katz–Wagner Lemma 27: when `2 ≤ Fintype.card ι`, the `Fintype.card ι` basis points in
`ProjTorus ι` are shattered by `openMaxSectors ι`. -/
theorem shattersSet_openMaxSectors_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) :
    ProbabilityTheory.ShattersSet (openMaxSectors ι) (Set.range (tropBasisPoint ι)) := by
  intro T hT
  classical
  let T₀ : Set ι := tropBasisPoint ι ⁻¹' T
  rcases T₀.eq_empty_or_nonempty with hEmpty | ⟨i₀, hi₀⟩
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let i_arb : ι := Classical.arbitrary ι
    let ω' : ι → ℝ := fun j ↦ if j = i_arb then 0 else 2
    refine ⟨openMaxSector (projTorusMk (-ω')) i_arb, ⟨_, i_arb, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range]
    refine ⟨fun ⟨⟨r, hr⟩, hmem⟩ ↦ ?_, fun hxT ↦ ?_⟩
    · subst hr
      rw [tropBasisPoint_def, projTorusMk_mem_openMaxSector_iff] at hmem
      have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨j₀, hj₀⟩ := exists_ne i_arb
      have hlt := hmem j₀ hj₀
      simp only [ω', Pi.neg_apply, sub_neg_eq_add, ↓reduceIte, add_zero, hj₀] at hlt
      split_ifs at hlt <;> linarith
    · have : i_arb ∈ (∅ : Set ι) := by
        obtain ⟨r, hr⟩ := hT hxT
        have hr0 : r ∈ T₀ := by simpa [T₀, hr] using hxT
        rwa [hEmpty] at hr0
      exact False.elim this
  · let ω' : ι → ℝ := fun j ↦ if j = i₀ then 0 else if j ∈ T₀ then -2 else (-1 / 2 : ℝ)
    refine ⟨openMaxSector (projTorusMk (-ω')) i₀, ⟨_, i₀, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range]
    refine ⟨fun ⟨⟨r, hr⟩, hmem⟩ ↦ ?_, fun hxT ↦ ?_⟩
    · subst hr
      rw [tropBasisPoint_def, projTorusMk_mem_openMaxSector_iff] at hmem
      by_cases hr_mem : r ∈ T₀
      · exact hr_mem
      · have hr_ne : r ≠ i₀ := fun h ↦ hr_mem (h ▸ hi₀)
        have hr_ne' : i₀ ≠ r := Ne.symm hr_ne
        have hlt := hmem r hr_ne
        simp only [ω', Pi.neg_apply, sub_neg_eq_add, ↓reduceIte, hr_ne, hr_ne', hr_mem,
          add_zero] at hlt
        linarith
    · obtain ⟨r, rfl⟩ := hT hxT
      refine ⟨⟨r, rfl⟩, ?_⟩
      rw [tropBasisPoint_def, projTorusMk_mem_openMaxSector_iff]
      intro j hj
      have hrT : r ∈ T₀ := hxT
      by_cases hr0 : r = i₀
      · subst hr0
        simp only [ω', Pi.neg_apply, sub_neg_eq_add, ↓reduceIte, hj]
        split_ifs <;> norm_num
      · have hr0' : i₀ ≠ r := Ne.symm hr0
        by_cases hjr : j = r
        · subst hjr
          simp only [ω', Pi.neg_apply, sub_neg_eq_add, ↓reduceIte, hr0, hr0', hrT]
          norm_num
        · simp only [ω', Pi.neg_apply, sub_neg_eq_add, ↓reduceIte, hj, hjr, hr0']
          split_ifs <;> norm_num

/-- **VC dimension of open max-tropical sectors** (Jaggi–Katz–Wagner 2008): when
`2 ≤ Fintype.card ι`, `vcDim (openMaxSectors ι) = Fintype.card ι`. -/
theorem vcDim_openMaxSectors {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    ProbabilityTheory.vcDim (openMaxSectors ι) = (Fintype.card ι : ℕ∞) := by
  classical
  refine le_antisymm
    (ProbabilityTheory.vcDim_le_iff_hasVCDimLe.mpr (hasVCDimLe_openMaxSectors ι)) ?_
  let S : Finset (ProjTorus ι) := Finset.univ.map ⟨tropBasisPoint ι, tropBasisPoint_injective⟩
  have hcoe : (S : Set (ProjTorus ι)) = Set.range (tropBasisPoint ι) := by ext; simp [S]
  have hcardS : S.card = Fintype.card ι := by simp [S]
  rw [← hcardS]
  exact ProbabilityTheory.le_vcDim_of_shattersSet
    (hcoe.symm ▸ shattersSet_openMaxSectors_basis hcard)

/-- Degenerate dimension bound: when `Fintype.card ι ≤ 1`, `vcDim (openMaxSectors ι) = 0`. -/
theorem vcDim_openMaxSectors_of_le_one {ι : Type*} [Fintype ι] (hcard : Fintype.card ι ≤ 1) :
    ProbabilityTheory.vcDim (openMaxSectors ι) = 0 := by
  refine le_antisymm ?_ bot_le
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, ProbabilityTheory.vcDim_le_iff_hasVCDimLe]
  intro S hScard hshat
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | _h1
  · exact hasVCDimLe_openMaxSectors ι S (by simpa [h0] using hScard) hshat
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨C0, hC0, hC0_eq⟩ := hshat (Set.empty_subset (S : Set (ProjTorus ι)))
    obtain ⟨v, i, rfl⟩ := mem_openMaxSectors_iff.mp hC0
    have hx_mem : x ∈ openMaxSector v i := by
      refine ⟨0, ?_, fun j hj ↦ absurd (Subsingleton.elim j i) hj⟩
      exact Subsingleton.elim _ _
    have hbot : x ∈ (∅ : Set (ProjTorus ι)) := by
      rw [← hC0_eq]; exact ⟨hx, hx_mem⟩
    exact hbot

end VCDimension

end PaperLib.Tropical
