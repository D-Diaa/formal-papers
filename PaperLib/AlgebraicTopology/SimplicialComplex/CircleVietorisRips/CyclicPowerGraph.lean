/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.DiscreteMorse.LexicographicMatching
public import PaperLib.AlgebraicTopology.SimplicialComplex.CircularArcNerve
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.AlgebraicTopology.DiscreteMorse.FundamentalTheorem
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

/-!
# Cyclic Power Graphs, Circle Grids, and Discrete Morse Sphere Equivalence

This module develops cyclic distance `cyclicDist`, cyclic power graphs `cyclicPowerGraph`,
equidistant circle grids `circleGridEmbed` and `circleGrid` inside `UnitAddCircle`, their exact
metric and simplicial identification with Vietoris–Rips complexes of finite equidistant grids,
the stage-by-stage equivalence between the lexicographic discrete Morse matching on
`(cyclicPowerGraph n d).cliqueComplex` and `circularArcNerve (n - d) d`, and the resulting homotopy
equivalence `|(cyclicPowerGraph n d).cliqueComplex| ≃ₕ TopCat.sphere (2 * k + 1)` in the
Adamaszek–Adams `(2k + 1)`-sphere regime.

## Main declarations

- `PaperLib.CircleVietorisRips.cyclicDist`, `PaperLib.CircleVietorisRips.cyclicPowerGraph`,
  `PaperLib.CircleVietorisRips.mem_cliqueComplex_cyclicPowerGraph_iff`:
  cyclic distance on `Fin n`, cyclic power graphs $C_n^d$, and Whitney clique membership.
- `PaperLib.CircleVietorisRips.circleGridEmbed`, `PaperLib.CircleVietorisRips.circleGrid`:
  equidistant `N`-point grid embeddings into `UnitAddCircle`.
- `PaperLib.CircleVietorisRips.unitAddCircle_dist_attained`,
  `PaperLib.CircleVietorisRips.dist_circleGridEmbed`,
  `PaperLib.CircleVietorisRips.gridToVRHomeomorph`,
  `PaperLib.CircleVietorisRips.hausdorffDist_circleGrid_le`:
  circle quotient metric attainment, grid distance formula, grid–VR realization homeomorphism with
  inclusion naturality, and grid Hausdorff bound `1 / (2N)`.
- `PaperLib.CircleVietorisRips.regime_arith`,
  `PaperLib.CircleVietorisRips.mem_lexUnmatched_cliqueComplex_cyclicPowerGraph_terminal`,
  `PaperLib.CircleVietorisRips.cliqueComplex_cyclicPowerGraph_homotopyEquiv_sphere`:
  regime arithmetic, stage-by-stage lexicographic Morse reduction to circular arc nerves, and
  `|(cyclicPowerGraph n d).cliqueComplex| ≃ₕ TopCat.sphere (2 * k + 1)`.
-/

public section

noncomputable section

open Set Metric PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace PaperLib.CircleVietorisRips

/-! ### 1. Cyclic Distance, Cyclic Power Graphs, and Equidistant Circle Grids -/

section CyclicAndGridDefs

/-- Cyclic distance between vertices `x, y : Fin n`, defined as
`min |x - y| (n - |x - y|)`. -/
@[expose] def cyclicDist (n : ℕ) (x y : Fin n) : ℕ :=
  let d := if x.val ≤ y.val then y.val - x.val else x.val - y.val
  min d (n - d)

/-- Definitional equation for `cyclicDist`. -/
lemma cyclicDist_def (n : ℕ) (x y : Fin n) :
    cyclicDist n x y =
      let d := if x.val ≤ y.val then y.val - x.val else x.val - y.val
      min d (n - d) := rfl

/-- Cyclic distance is symmetric. -/
theorem cyclicDist_symm (n : ℕ) (x y : Fin n) :
    cyclicDist n x y = cyclicDist n y x := by
  simp only [cyclicDist]
  rcases le_total x.val y.val with hxy | hyx
  · by_cases heq : x.val = y.val
    · simp [heq]
    · have hnot : ¬ y.val ≤ x.val := by omega
      simp [hxy, hnot]
  · by_cases heq : y.val = x.val
    · simp [heq]
    · have hnot : ¬ x.val ≤ y.val := by omega
      simp [hyx, hnot]

/-- Cyclic distance from a vertex to itself is zero. -/
@[simp] theorem cyclicDist_self (n : ℕ) (x : Fin n) :
    cyclicDist n x x = 0 := by
  simp [cyclicDist]

/-- Cyclic distance is zero if and only if the vertices are equal. -/
theorem cyclicDist_eq_zero_iff {n : ℕ} {x y : Fin n} :
    cyclicDist n x y = 0 ↔ x = y := by
  simp only [cyclicDist]
  constructor
  · intro h
    ext
    split_ifs at h with hxy <;> omega
  · rintro rfl; simp

/-- The cyclic power graph $C_n^d$ on `Fin n`: distinct vertices `x ≠ y` are adjacent iff
`cyclicDist n x y ≤ d`. -/
@[expose] def cyclicPowerGraph (n d : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ cyclicDist n x y ≤ d
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (cyclicDist_symm n _ _).symm ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `cyclicPowerGraph`. -/
lemma cyclicPowerGraph_def (n d : ℕ) :
    cyclicPowerGraph n d =
      { Adj := fun x y ↦ x ≠ y ∧ cyclicDist n x y ≤ d
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (cyclicDist_symm n _ _).symm ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `cyclicPowerGraph n d`. -/
@[simp] theorem cyclicPowerGraph_adj {n d : ℕ} {x y : Fin n} :
    (cyclicPowerGraph n d).Adj x y ↔ x ≠ y ∧ cyclicDist n x y ≤ d := Iff.rfl

/-- `cyclicPowerGraph n d` is monotone in `d`. -/
theorem cyclicPowerGraph_mono {n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    cyclicPowerGraph n d₁ ≤ cyclicPowerGraph n d₂ :=
  fun _ _ ⟨hne, hle⟩ ↦ ⟨hne, hle.trans hd⟩

/-- Membership characterization for `(cyclicPowerGraph n d).cliqueComplex`. -/
theorem mem_cliqueComplex_cyclicPowerGraph_iff {n d : ℕ} {σ : Finset (Fin n)} :
    σ ∈ (cyclicPowerGraph n d).cliqueComplex ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, cyclicDist n x y ≤ d := by
  rw [SimpleGraph.mem_cliqueComplex_iff]
  constructor
  · rintro ⟨hne, hcl⟩
    refine ⟨hne, fun x hx y hy ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · exact (hcl hx hy hxy).2
  · rintro ⟨hne, hle⟩
    exact ⟨hne, fun x hx y hy hxy ↦ ⟨hxy, hle x hx y hy⟩⟩

/-- Equidistant grid embedding `ι_N : Fin N → UnitAddCircle`, sending `i` to `[i / N]`. -/
@[expose] def circleGridEmbed (N : ℕ) (i : Fin N) : UnitAddCircle :=
  (((i.val : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)

/-- Definitional equation for `circleGridEmbed`. -/
lemma circleGridEmbed_def (N : ℕ) (i : Fin N) :
    circleGridEmbed N i = (((i.val : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) := rfl

/-- The finite equidistant grid `C_N := range (circleGridEmbed N) ⊆ UnitAddCircle`. -/
@[expose] def circleGrid (N : ℕ) : Set UnitAddCircle :=
  Set.range (circleGridEmbed N)

/-- Definitional equation for `circleGrid`. -/
lemma circleGrid_def (N : ℕ) :
    circleGrid N = Set.range (circleGridEmbed N) := rfl

end CyclicAndGridDefs

/-! ### 2. Metric and Simplicial Identification on Equidistant Grids -/

section GridVietorisRips

/-- The circle distance `dist (x : UnitAddCircle) (y : UnitAddCircle)` is attained by an integer
shift `m₀ : ℤ` and lies in `[0, 1 / 2]`. -/
theorem unitAddCircle_dist_attained (x y : ℝ) :
    ∃ m₀ : ℤ, dist (x : UnitAddCircle) (y : UnitAddCircle) = |x - y - (m₀ : ℝ)| ∧
      |x - y - (m₀ : ℝ)| ≤ 1 / 2 ∧ ∀ m : ℤ, |x - y - (m₀ : ℝ)| ≤ |x - y - (m : ℝ)| := by
  refine ⟨round (x - y), ?_, abs_sub_round (x - y), fun m ↦ ?_⟩
  · rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  · by_cases hm : m = round (x - y)
    · subst hm; exact le_rfl
    · have h1 : (1 : ℝ) ≤ |(round (x - y) : ℝ) - (m : ℝ)| := by
        have hne : round (x - y) - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
        have hpos : (1 : ℤ) ≤ |round (x - y) - m| := Int.one_le_abs hne
        exact_mod_cast hpos
      have htri : |(round (x - y) : ℝ) - (m : ℝ)| ≤
          |(x - y) - (round (x - y) : ℝ)| + |(x - y) - (m : ℝ)| := by
        have heq : (round (x - y) : ℝ) - (m : ℝ) =
            -((x - y) - (round (x - y) : ℝ)) + ((x - y) - (m : ℝ)) := by ring
        rw [heq]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      have hhalf := abs_sub_round (x - y)
      linarith

/-- Exact cyclic distance formula for equidistant grid points on `UnitAddCircle`. -/
theorem dist_circleGridEmbed {N : ℕ} (_hN : 1 ≤ N) (i j : Fin N) :
    dist (circleGridEmbed N i) (circleGridEmbed N j) = (cyclicDist N i j : ℝ) / (N : ℝ) := by
  have helper : ∀ {a b : Fin N}, b.val ≤ a.val →
      dist (circleGridEmbed N a) (circleGridEmbed N b) =
        ((min (a.val - b.val) (N - (a.val - b.val)) : ℕ) : ℝ) / (N : ℝ) := by
    intro a b hba
    have hdiff_lt : a.val - b.val < N := by omega
    have hmod : (a.val - b.val) % N = a.val - b.val := Nat.mod_eq_of_lt hdiff_lt
    have hcoe : circleGridEmbed N a - circleGridEmbed N b =
        ((↑(a.val - b.val) / (N : ℝ) * (1 : ℝ) : ℝ) : UnitAddCircle) := by
      simp only [circleGridEmbed, ← QuotientAddGroup.mk_sub, mul_one]
      congr 1
      rw [Nat.cast_sub hba, sub_div]
    rw [dist_eq_norm, hcoe, AddCircle.norm_div_natCast, one_mul, hmod]
  rcases le_total i.val j.val with hij | hji
  · rw [dist_comm, helper hij, cyclicDist_def]
    congr 2
    by_cases hij_eq : i.val = j.val
    · have : i = j := Fin.ext hij_eq
      subst this; simp
    · simp only [hij, ↓reduceIte]
  · rw [helper hji, cyclicDist_def]
    congr 2
    by_cases hji_eq : j.val = i.val
    · have : j = i := Fin.ext hji_eq
      subst this; simp
    · have hnot : ¬ i.val ≤ j.val := by omega
      simp only [hnot, ↓reduceIte]

/-- The grid embedding `circleGridEmbed N` is injective for `1 ≤ N`. -/
theorem circleGridEmbed_injective {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (circleGridEmbed N) := by
  intro i j hij
  have h0 : dist (circleGridEmbed N i) (circleGridEmbed N j) = 0 := by simp [hij]
  rw [dist_circleGridEmbed hN i j] at h0
  have hNpos : (0 : ℝ) < N := by positivity
  have hnat : cyclicDist N i j = 0 := by
    by_contra hne
    have hpos : (0 : ℝ) < (cyclicDist N i j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    exact (div_pos hpos hNpos).ne' h0
  exact cyclicDist_eq_zero_iff.mp hnat

private def circleGridToSubtype (N : ℕ) (i : Fin N) : circleGrid N :=
  ⟨circleGridEmbed N i, i, rfl⟩

private def circleGridFromSubtype {N : ℕ} (x : circleGrid N) : Fin N :=
  Classical.choose x.2

private lemma circleGridFromSubtype_toSubtype {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    circleGridFromSubtype (circleGridToSubtype N i) = i :=
  circleGridEmbed_injective hN (Classical.choose_spec (circleGridToSubtype N i).2)

private lemma circleGridToSubtype_fromSubtype {N : ℕ} (x : circleGrid N) :
    circleGridToSubtype N (circleGridFromSubtype x) = x :=
  Subtype.ext (Classical.choose_spec x.2)

private lemma cyclicDist_le_ceil_sub_one_iff {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s)
    (i j : Fin N) :
    cyclicDist N i j ≤ Nat.ceil ((N : ℝ) * s) - 1 ↔
      dist (circleGridEmbed N i) (circleGridEmbed N j) < s := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hNs : 0 < (N : ℝ) * s := mul_pos hNpos hs
  have hceil : 1 ≤ Nat.ceil ((N : ℝ) * s) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hNs)
  rw [dist_circleGridEmbed hN i j, div_lt_iff₀ hNpos]
  calc cyclicDist N i j ≤ Nat.ceil ((N : ℝ) * s) - 1
      ↔ cyclicDist N i j < Nat.ceil ((N : ℝ) * s) := by omega
    _ ↔ (cyclicDist N i j : ℝ) < (N : ℝ) * s :=
      Nat.lt_ceil (a := (N : ℝ) * s) (n := cyclicDist N i j)
    _ ↔ (cyclicDist N i j : ℝ) < s * (N : ℝ) := by rw [mul_comm]

/-- Canonical simplicial map `Cl(C_N^{d_s}) → VR_<(C_N; s)` induced by `circleGridEmbed N`
for `d_s = ⌈N * s⌉ - 1`. -/
def gridToVR {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    SimplicialMap
      (cyclicPowerGraph N (Nat.ceil ((N : ℝ) * s) - 1)).cliqueComplex.toPreAbstractSimplicialComplex
      (vietorisRipsComplex (circleGrid N) s hs).toPreAbstractSimplicialComplex where
  toFun := circleGridToSubtype N
  map_face' σ hσ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_cyclicPowerGraph_iff] at hσ
    rw [mem_toPreAbstractSimplicialComplex, mem_vietorisRipsComplex_iff]
    refine ⟨hσ.1.image _, fun x hx y hy ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    change dist (circleGridEmbed N i) (circleGridEmbed N j) < s
    exact (cyclicDist_le_ceil_sub_one_iff hN hs i j).mp (hσ.2 i hi j hj)

/-- Canonical inverse simplicial map `VR_<(C_N; s) → Cl(C_N^{d_s})`. -/
def vrToGrid {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    SimplicialMap
      (vietorisRipsComplex (circleGrid N) s hs).toPreAbstractSimplicialComplex
      (cyclicPowerGraph N
        (Nat.ceil ((N : ℝ) * s) - 1)).cliqueComplex.toPreAbstractSimplicialComplex where
  toFun := circleGridFromSubtype
  map_face' σ hσ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_vietorisRipsComplex_iff] at hσ
    rw [mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_cyclicPowerGraph_iff]
    refine ⟨hσ.1.image _, fun i hi j hj ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    have hxy := hσ.2 x hx y hy
    have hx' : circleGridEmbed N (circleGridFromSubtype x) = x.1 :=
      Classical.choose_spec x.2
    have hy' : circleGridEmbed N (circleGridFromSubtype y) = y.1 :=
      Classical.choose_spec y.2
    refine (cyclicDist_le_ceil_sub_one_iff hN hs _ _).mpr ?_
    simpa only [Subtype.dist_eq, hx', hy'] using hxy

/-- Homeomorphism `|Cl(C_N^{d_s})| ≃ₜ |VR_<(C_N; s)|` induced by `circleGridEmbed N`. -/
def gridToVRHomeomorph {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    (cyclicPowerGraph N (Nat.ceil ((N : ℝ) * s) - 1)).cliqueComplex.Realization ≃ₜ
      (vietorisRipsComplex (circleGrid N) s hs).Realization :=
  (gridToVR hN hs).realizationHomeomorph (vrToGrid hN hs)
    (DFunLike.ext _ _ fun i ↦ by
      rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
      exact circleGridFromSubtype_toSubtype hN i)
    (DFunLike.ext _ _ fun x ↦ by
      rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
      exact circleGridToSubtype_fromSubtype x)

/-- `gridToVRHomeomorph` acts as `(gridToVR hN hs).realizationMap`. -/
@[simp]
theorem gridToVRHomeomorph_apply {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s)
    (x : (cyclicPowerGraph N (Nat.ceil ((N : ℝ) * s) - 1)).cliqueComplex.Realization) :
    gridToVRHomeomorph hN hs x = (gridToVR hN hs).realizationMap x :=
  SimplicialMap.realizationHomeomorph_apply ..

/-- Naturality of `gridToVR` with respect to inclusions `0 < s₁ ≤ s₂`. -/
theorem gridToVR_natural {N : ℕ} (hN : 1 ≤ N) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hle : s₁ ≤ s₂) :
    (vietorisRipsInclusion (circleGrid N) hs₁ hs₂ hle).realizationMap.comp
        (gridToVR hN hs₁).realizationMap =
      (gridToVR hN hs₂).realizationMap.comp
        (SimplicialMap.inclusion (SimpleGraph.cliqueComplex_mono (cyclicPowerGraph_mono
          (Nat.sub_le_sub_right
            (Nat.ceil_mono (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)))
            1)))).realizationMap := by
  rw [← SimplicialMap.realizationMap_comp, ← SimplicialMap.realizationMap_comp]
  congr 1
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply, vietorisRipsInclusion_apply,
    SimplicialMap.inclusion_apply]
  rfl

/-- Every point on `UnitAddCircle` has distance at most `1 / (2 * N)` to `circleGrid N`. -/
theorem exists_dist_circleGrid_le {N : ℕ} (hN : 1 ≤ N) (x : UnitAddCircle) :
    ∃ y ∈ circleGrid N, dist x y ≤ 1 / (2 * (N : ℝ)) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  set t' : ℝ := Int.fract t
  have ht'_nonneg : 0 ≤ t' := Int.fract_nonneg t
  have ht'_lt : t' < 1 := Int.fract_lt_one t
  have hx_eq : (t : UnitAddCircle) = (t' : UnitAddCircle) := by
    have hsub : t - t' = (⌊t⌋ : ℤ) := by simp only [t', Int.fract]; ring
    rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨⌊t⌋, ?_⟩
    rw [zsmul_one]
    linarith
  have hNpos : (0 : ℝ) < N := by positivity
  set z : ℤ := ⌊(N : ℝ) * t' + 1 / 2⌋
  have hz_nonneg : 0 ≤ z := Int.floor_nonneg.mpr (by positivity)
  set k : ℕ := z.toNat
  have hk_cast : (k : ℤ) = z := Int.toNat_of_nonneg hz_nonneg
  have hz_lo : (k : ℝ) ≤ (N : ℝ) * t' + 1 / 2 := by
    have hfl := Int.floor_le ((N : ℝ) * t' + 1 / 2)
    have : (k : ℝ) = (z : ℝ) := by exact_mod_cast hk_cast
    linarith
  have hz_hi : (N : ℝ) * t' + 1 / 2 < (k : ℝ) + 1 := by
    have hfl := Int.lt_floor_add_one ((N : ℝ) * t' + 1 / 2)
    have : (k : ℝ) = (z : ℝ) := by exact_mod_cast hk_cast
    linarith
  have hk_le_N : k ≤ N := by
    have : (k : ℝ) < (N : ℝ) + 1 := by
      have : (N : ℝ) * t' < (N : ℝ) := by nlinarith
      linarith
    have : (k : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp this)
  by_cases hk_lt : k < N
  · refine ⟨circleGridEmbed N ⟨k, hk_lt⟩, ⟨⟨k, hk_lt⟩, rfl⟩, ?_⟩
    rw [hx_eq, dist_eq_norm, circleGridEmbed, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    have hle_half : |t' - (k : ℝ) / (N : ℝ)| ≤ 1 / (2 * (N : ℝ)) := by
      have hdiv_lo : ((k : ℝ) - 1 / 2) / (N : ℝ) ≤ t' := (div_le_iff₀ hNpos).mpr (by linarith)
      have hdiv_hi : t' ≤ ((k : ℝ) + 1 / 2) / (N : ℝ) := (le_div_iff₀ hNpos).mpr (by linarith)
      rw [sub_div] at hdiv_lo
      rw [add_div] at hdiv_hi
      rw [abs_le]
      constructor
      · have : (1 : ℝ) / (2 * (N : ℝ)) = (1 / 2) / (N : ℝ) := by field_simp
        linarith
      · have : (1 : ℝ) / (2 * (N : ℝ)) = (1 / 2) / (N : ℝ) := by field_simp
        linarith
    have hround_min := (unitAddCircle_dist_attained t' ((k : ℝ) / (N : ℝ))).choose_spec
    have hnorm : ‖((t' - (k : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)‖ =
        dist (t' : UnitAddCircle) (((k : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    rw [← UnitAddCircle.norm_eq, hnorm, hround_min.1]
    exact (hround_min.2.2 0).trans (by simpa using hle_half)
  · have hk_eq : k = N := by omega
    refine ⟨circleGridEmbed N ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, ?_⟩
    rw [hx_eq, dist_eq_norm, circleGridEmbed, ← QuotientAddGroup.mk_sub]
    have h1 : (((t' - ((0 : ℕ) : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)) =
        (((t' - 1 : ℝ) : UnitAddCircle)) := by
      rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨1, ?_⟩
      simp
    rw [h1]
    have hle_half : |t' - 1| ≤ 1 / (2 * (N : ℝ)) := by
      rw [abs_of_nonpos (by linarith), neg_sub]
      have hge : (N : ℝ) ≤ (N : ℝ) * t' + 1 / 2 := by
        have : (k : ℝ) = (N : ℝ) := by exact_mod_cast hk_eq
        linarith
      have hdiv : 1 - t' ≤ 1 / (2 * (N : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact hdiv
    have hnorm : ‖((t' - 1 : ℝ) : UnitAddCircle)‖ =
        dist (t' : UnitAddCircle) ((1 : ℝ) : UnitAddCircle) := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    have hround_min := (unitAddCircle_dist_attained t' 1).choose_spec
    rw [hnorm, hround_min.1]
    exact (hround_min.2.2 0).trans (by simpa using hle_half)

/-- Hausdorff distance bound `d_H(C_N, M) ≤ 1 / (2 * N)` for any `M ⊇ C_N`. -/
theorem hausdorffDist_circleGrid_le {N : ℕ} (hN : 1 ≤ N) {M : Set UnitAddCircle}
    (hCM : circleGrid N ⊆ M) :
    Metric.hausdorffDist (circleGrid N) M ≤ 1 / (2 * (N : ℝ)) := by
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · intro x hx
    exact ⟨x, hCM hx, by rw [dist_self]; positivity⟩
  · intro x _
    exact exists_dist_circleGrid_le hN x

/-- Grid inclusion `C_N ⊆ C_{M * N}` for `M ≥ 1` and `N ≥ 1`. -/
theorem circleGrid_subset_mul {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    circleGrid N ⊆ circleGrid (M * N) := by
  rintro _ ⟨i, rfl⟩
  have hi_lt : M * i.val < M * N := Nat.mul_lt_mul_of_pos_left i.isLt hM
  refine ⟨⟨M * i.val, hi_lt⟩, ?_⟩
  simp only [circleGridEmbed]
  congr 1
  have hMne : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hMne]

end GridVietorisRips

/-! ### 3. Arithmetic Bounds and Stage-by-Stage Lexicographic Equivalence -/

section LexicographicEquivalence

/-- Fraction-to-integer conversion for the `(2k + 1)`-sphere regime. -/
theorem regime_nat_mul_of_real {k n d : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hlo : (k : ℝ) / (2 * k + 1) < (d : ℝ) / n)
    (hhi : (d : ℝ) / n < (k + 1 : ℝ) / (2 * k + 3)) :
    k * n < (2 * k + 1) * d ∧ (2 * k + 3) * d < (k + 1) * n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h2k1 : (0 : ℝ) < 2 * k + 1 := by positivity
  have h2k3 : (0 : ℝ) < 2 * k + 3 := by positivity
  constructor
  · rw [div_lt_div_iff₀ h2k1 hn0] at hlo
    have hmul : (k : ℝ) * n < ((2 * k + 1 : ℕ) : ℝ) * d := by push_cast; linarith
    exact_mod_cast hmul
  · rw [div_lt_div_iff₀ hn0 h2k3] at hhi
    have hmul : ((2 * k + 3 : ℕ) : ℝ) * d < ((k + 1 : ℕ) : ℝ) * n := by push_cast; linarith
    exact_mod_cast hmul

/-- Arithmetic bounds in the `(2k + 1)`-sphere regime `k / (2k + 1) < d / n < (k + 1) / (2k + 3)`.
-/
theorem regime_arith {k n d : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hlo : k * n < (2 * k + 1) * d) (hhi : (2 * k + 3) * d < (k + 1) * n) :
    (2 * k + 1 ≤ d ∧ 3 ≤ d ∧ 2 ≤ n - 2 * d ∧ 2 * d + 1 < n) ∧
      (2 ≤ n - d ∧ d + 1 < n - d ∧ (n - d) * k < d * (k + 1) ∧
        d * (k + 2) < (n - d) * (k + 1)) := by
  have h1 : k * n + 1 ≤ (2 * k + 1) * d := hlo
  have h2 : (2 * k + 3) * d + 1 ≤ (k + 1) * n := hhi
  have hd : 2 * k + 1 ≤ d := by
    have ha : k * (k + 1) * n + (k + 1) ≤ (k + 1) * (2 * k + 1) * d := by nlinarith
    have hb : k * (2 * k + 3) * d + k ≤ k * (k + 1) * n := by nlinarith
    have hdiff : (k + 1) * (2 * k + 1) * d - k * (2 * k + 3) * d = d := by
      have : (k + 1) * (2 * k + 1) * d = k * (2 * k + 3) * d + d := by ring
      omega
    omega
  have hd3 : 3 ≤ d := by omega
  have hdelta : 2 ≤ n - 2 * d := by
    have : (k + 1) * (2 * d + 1) ≤ (2 * k + 3) * d := by nlinarith
    have hkn : (k + 1) * (2 * d + 2) ≤ (k + 1) * n := by nlinarith
    have : 2 * d + 2 ≤ n := by nlinarith
    omega
  have h2d1 : 2 * d + 1 < n := by omega
  refine ⟨⟨hd, hd3, hdelta, h2d1⟩, by omega, by omega, ?_, ?_⟩
  · have : (n - d) * k + d * k = n * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith
  · have : (n - d) * (k + 1) + d * (k + 1) = n * (k + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith

/-- Translation `y ↦ y + d` embedding `Fin (n - d)` into `Fin n`. -/
def shiftFinUp (d n : ℕ) (hd : d ≤ n) (y : Fin (n - d)) : Fin n :=
  ⟨y.val + d, by omega⟩

/-- Injectivity of `shiftFinUp d n hd`. -/
theorem shiftFinUp_injective {d n : ℕ} (hd : d ≤ n) :
    Function.Injective (shiftFinUp d n hd) := by
  intro a b h
  ext
  have := congrArg Fin.val h
  simp only [shiftFinUp] at this
  omega

private lemma cyclicDist_zero_le_iff {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 1 < n)
    (x : Fin n) :
    cyclicDist n ⟨0, by omega⟩ x ≤ d ↔ x.val ≤ d ∨ n - d ≤ x.val := by
  simp only [cyclicDist, Nat.zero_le, ↓reduceIte, tsub_zero]
  omega

private lemma cyclicDist_add_d_iff {n d : ℕ} (_hd : 1 ≤ d) (hn : 2 * d + 1 < n)
    {x y : Fin (n - d)} :
    cyclicDist n (shiftFinUp d n (by omega) x) (shiftFinUp d n (by omega) y) ≤ d ↔
      (x.val ≤ y.val → y.val - x.val ≤ d) ∧ (y.val ≤ x.val → x.val - y.val ≤ d) := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [cyclicDist, shiftFinUp, Fin.val_mk, Nat.add_sub_add_right]
  split_ifs with hxy <;> omega

private lemma cyclicDist_prefix_shift {n d : ℕ} (_hd : 1 ≤ d) (hn : 2 * d + 1 < n)
    (i : Fin n) (hi : i.val ≤ d) (x : Fin (n - d)) (hx1 : 1 ≤ x.val) :
    d < cyclicDist n i (shiftFinUp d n (by omega) x) ↔
      i.val + 1 ≤ x.val ∧ x.val ≤ i.val + (n - 2 * d - 1) := by
  have hx := x.isLt
  have hix : i.val ≤ x.val + d := by omega
  rw [cyclicDist]
  dsimp only [shiftFinUp]
  simp only [hix, ↓reduceIte]
  omega

private lemma cyclicDist_prefix_le_of_lt {n d : ℕ} (_hd : 1 ≤ d) (hn : 2 * d + 1 < n)
    {i j : Fin n} (hi : i.val ≤ d) (hj : j.val ≤ d) :
    cyclicDist n i j ≤ d := by
  simp only [cyclicDist]
  split_ifs <;> omega

/-- Stage-by-stage prefix invariant (`1 ≤ v ≤ d + 1`) for the lexicographic matching on
`Cl(C_n^d)`. -/
theorem mem_lexUnmatched_cliqueComplex_cyclicPowerGraph_prefix {n d : ℕ}
    (hd : 1 ≤ d) (hn : 2 * d + 1 < n) :
    ∀ v : ℕ, 1 ≤ v → v ≤ d + 1 →
      ({⟨0, by omega⟩} : Finset (Fin n)) ∈
        DiscreteVectorField.lexUnmatched
          (cyclicPowerGraph n d).cliqueComplex.toPreAbstractSimplicialComplex v ∧
      ∀ σ : Finset (Fin n),
        (σ ∈ DiscreteVectorField.lexUnmatched
            (cyclicPowerGraph n d).cliqueComplex.toPreAbstractSimplicialComplex v ∧
          σ ≠ {⟨0, by omega⟩}) ↔
        (σ ∈ (cyclicPowerGraph n d).cliqueComplex ∧
          (∀ x ∈ σ, v ≤ x.val) ∧
          ∀ i : Fin n, i.val < v → insert i σ ∉ (cyclicPowerGraph n d).cliqueComplex) := by
  intro v
  induction v with
  | zero => intro hv; omega
  | succ v ih =>
    intro _ hvd1
    set K := (cyclicPowerGraph n d).cliqueComplex.toPreAbstractSimplicialComplex
    by_cases hv0 : v = 0
    · subst hv0
      have hv_lt : (0 : ℕ) < n := by omega
      constructor
      · rw [DiscreteVectorField.mem_lexUnmatched_succ K hv_lt]
        refine ⟨?_, ?_⟩
        · simp [K]
        · simp only [Finset.mem_singleton, ↓reduceIte, DiscreteVectorField.mem_lexUnmatched_zero]
          simp [K]
      · intro σ
        rw [DiscreteVectorField.mem_lexUnmatched_succ K hv_lt]
        simp only [DiscreteVectorField.mem_lexUnmatched_zero]
        constructor
        · rintro ⟨⟨hσK, hcond⟩, hne⟩
          have h0σ : (⟨0, hv_lt⟩ : Fin n) ∉ σ := by
            intro hmem
            simp only [hmem, ↓reduceIte] at hcond
            apply hcond
            rw [mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_cyclicPowerGraph_iff]
            rw [mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_cyclicPowerGraph_iff] at hσK
            refine ⟨?_, fun x hx y hy ↦ hσK.2 x (Finset.erase_subset _ _ hx) y
              (Finset.erase_subset _ _ hy)⟩
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hne
            ext z
            simp only [Finset.mem_singleton]
            constructor
            · intro hz
              by_contra hz0
              have : z ∈ σ.erase ⟨0, hv_lt⟩ := Finset.mem_erase.mpr ⟨hz0, hz⟩
              simp [hempty] at this
            · rintro rfl; exact hmem
          simp only [h0σ, ↓reduceIte] at hcond
          refine ⟨hσK, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
          · by_contra hx0
            have hx_eq : x = ⟨0, hv_lt⟩ := Fin.ext (by dsimp only; omega)
            exact h0σ (hx_eq ▸ hx)
          · have hi0 : i = ⟨0, hv_lt⟩ := Fin.ext (by dsimp only; omega)
            exact hi0 ▸ hcond
        · rintro ⟨hσK, hge, hforb⟩
          have h0σ : (⟨0, hv_lt⟩ : Fin n) ∉ σ := fun hmem ↦ by
            have := hge ⟨0, hv_lt⟩ hmem
            dsimp only at this
            omega
          refine ⟨⟨hσK, ?_⟩, ?_⟩
          · simp only [h0σ, ↓reduceIte]
            exact hforb ⟨0, hv_lt⟩ (by simp)
          · rintro rfl
            have := hge ⟨0, hv_lt⟩ (Finset.mem_singleton_self _)
            dsimp only at this
            omega
    · have hv1 : 1 ≤ v := by omega
      have hvd : v ≤ d := by omega
      have hv_lt : v < n := by omega
      obtain ⟨ih0, ihσ⟩ := ih hv1 (by omega)
      have h0_mem : ({⟨0, by omega⟩} : Finset (Fin n)) ∈
          DiscreteVectorField.lexUnmatched K (v + 1) := by
        rw [DiscreteVectorField.mem_lexUnmatched_succ K hv_lt]
        refine ⟨ih0, ?_⟩
        have hv_not0 : (⟨v, hv_lt⟩ : Fin n) ∉ ({⟨0, by omega⟩} : Finset (Fin n)) := by
          simp only [Finset.mem_singleton, Fin.ext_iff]
          omega
        simp only [hv_not0, ↓reduceIte]
        intro hmem
        have hne0 : insert (⟨v, hv_lt⟩ : Fin n) ({⟨0, by omega⟩} : Finset (Fin n)) ≠
            {⟨0, by omega⟩} := by
          intro h
          have : (⟨v, hv_lt⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) :=
            h ▸ Finset.mem_insert_self _ _
          exact hv_not0 this
        have hlt := ((ihσ _).mp ⟨hmem, hne0⟩).2.1 ⟨0, by omega⟩ (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _))
        dsimp only at hlt
        omega
      refine ⟨h0_mem, fun σ ↦ ?_⟩
      rw [DiscreteVectorField.mem_lexUnmatched_succ K hv_lt]
      constructor
      · rintro ⟨⟨hσv, hcond⟩, hne0⟩
        obtain ⟨hσK, hge, hforb⟩ := (ihσ σ).mp ⟨hσv, hne0⟩
        have hvσ : (⟨v, hv_lt⟩ : Fin n) ∉ σ := by
          intro hmem
          simp only [hmem, ↓reduceIte] at hcond
          apply hcond
          have hσ_ne_v : σ ≠ {⟨v, hv_lt⟩} := by
            rintro rfl
            apply hforb ⟨0, by omega⟩ (by dsimp only; omega)
            rw [mem_cliqueComplex_cyclicPowerGraph_iff]
            refine ⟨Finset.insert_nonempty _ _, fun x hx y hy ↦ ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · simp
            · exact (cyclicDist_zero_le_iff hd hn ⟨v, hv_lt⟩).mpr (Or.inl hvd)
            · rw [cyclicDist_symm]; exact (cyclicDist_zero_le_iff hd hn ⟨v, hv_lt⟩).mpr (Or.inl hvd)
            · simp
          have herase_ne : (σ.erase ⟨v, hv_lt⟩).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hσ_ne_v
            ext z
            simp only [Finset.mem_singleton]
            constructor
            · intro hz
              by_contra hzv
              have : z ∈ σ.erase ⟨v, hv_lt⟩ := Finset.mem_erase.mpr ⟨hzv, hz⟩
              simp [hempty] at this
            · rintro rfl; exact hmem
          have herase0 : σ.erase ⟨v, hv_lt⟩ ≠ {⟨0, by omega⟩} := by
            intro h
            have h0mem : (⟨0, by omega⟩ : Fin n) ∈ σ :=
              Finset.erase_subset _ _ (h ▸ Finset.mem_singleton_self _)
            have h0lt := hge ⟨0, by omega⟩ h0mem
            dsimp only at h0lt
            omega
          refine ((ihσ _).mpr ⟨?_, ?_, ?_⟩).1
          · rw [mem_cliqueComplex_cyclicPowerGraph_iff] at hσK ⊢
            exact ⟨herase_ne, fun x hx y hy ↦ hσK.2 x (Finset.erase_subset _ _ hx) y
              (Finset.erase_subset _ _ hy)⟩
          · exact fun x hx ↦ hge x (Finset.erase_subset _ _ hx)
          · intro i hi
            have hnot := hforb i hi
            rw [mem_cliqueComplex_cyclicPowerGraph_iff] at hσK hnot ⊢
            rintro ⟨_, hcl⟩
            apply hnot
            refine ⟨Finset.insert_nonempty _ _, fun x hx y hy ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxσ <;>
              rcases Finset.mem_insert.mp hy with rfl | hyσ
            · simp
            · by_cases hy_v : y = ⟨v, hv_lt⟩
              · subst hy_v
                exact cyclicDist_prefix_le_of_lt hd hn (by omega) hvd
              · exact hcl x (Finset.mem_insert_self _ _) y
                  (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy_v, hyσ⟩))
            · by_cases hx_v : x = ⟨v, hv_lt⟩
              · subst hx_v
                exact cyclicDist_prefix_le_of_lt hd hn hvd (by omega)
              · exact hcl x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx_v, hxσ⟩))
                  y (Finset.mem_insert_self _ _)
            · exact hσK.2 x hxσ y hyσ
        simp only [hvσ, ↓reduceIte] at hcond
        refine ⟨hσK, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
        · have hxge := hge x hx
          have hxne : x.val ≠ v := fun heq ↦
            hvσ ((Fin.ext (by exact heq) : x = ⟨v, hv_lt⟩) ▸ hx)
          omega
        · by_cases hiv : i.val < v
          · exact hforb i hiv
          · have hi_eq : i = ⟨v, hv_lt⟩ := Fin.ext (by dsimp only; omega)
            subst hi_eq
            intro hmemK
            apply hcond
            have hne_ins : insert (⟨v, hv_lt⟩ : Fin n) σ ≠ {⟨0, by omega⟩} := by
              intro h
              have : (⟨v, hv_lt⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) :=
                h ▸ Finset.mem_insert_self _ _
              simp only [Finset.mem_singleton, Fin.ext_iff] at this
              omega
            refine ((ihσ _).mpr ⟨hmemK, ?_, ?_⟩).1
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxσ
              · exact le_rfl
              · exact hge x hxσ
            · intro j hj hmemJ
              apply hforb j hj
              rw [mem_cliqueComplex_cyclicPowerGraph_iff] at hmemJ ⊢
              exact ⟨Finset.insert_nonempty _ _, fun x hx y hy ↦
                hmemJ.2 x (Finset.insert_subset_insert j (Finset.subset_insert _ _) hx)
                  y (Finset.insert_subset_insert j (Finset.subset_insert _ _) hy)⟩
      · rintro ⟨hσK, hge, hforb⟩
        have hvσ : (⟨v, hv_lt⟩ : Fin n) ∉ σ := fun hmem ↦ by
          have hvle := hge ⟨v, hv_lt⟩ hmem
          dsimp only at hvle
          omega
        have hne0 : σ ≠ {⟨0, by omega⟩} := by
          rintro rfl
          have h0le := hge ⟨0, by omega⟩ (Finset.mem_singleton_self _)
          dsimp only at h0le
          omega
        have hσv : σ ∈ DiscreteVectorField.lexUnmatched K v :=
          ((ihσ σ).mpr ⟨hσK, fun x hx ↦ Nat.le_of_succ_le (hge x hx),
            fun i hi ↦ hforb i (Nat.lt_succ_of_lt hi)⟩).1
        refine ⟨⟨hσv, ?_⟩, hne0⟩
        simp only [hvσ, ↓reduceIte]
        intro hmemv
        have hne_ins : insert (⟨v, hv_lt⟩ : Fin n) σ ≠ {⟨0, by omega⟩} := by
          intro h
          have : (⟨v, hv_lt⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) :=
            h ▸ Finset.mem_insert_self _ _
          simp only [Finset.mem_singleton, Fin.ext_iff] at this
          omega
        have hK := ((ihσ _).mp ⟨hmemv, hne_ins⟩).1
        exact hforb ⟨v, hv_lt⟩ (Nat.lt_succ_self v) hK

private lemma mem_lexUnmatched_shift_base {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 1 < n)
    (σ : Finset (Fin n)) :
    (σ ∈ DiscreteVectorField.lexUnmatched
        (cyclicPowerGraph n d).cliqueComplex.toPreAbstractSimplicialComplex (d + 1) ∧
      σ ≠ {⟨0, by omega⟩}) ↔
    ∃ τ : Finset (Fin (n - d)),
      τ ∈ DiscreteVectorField.lexUnmatched (circularArcNerve (n - d) d) 1 ∧
        τ ≠ {⟨0, by omega⟩} ∧ σ = τ.image (shiftFinUp d n (by omega)) := by
  have hprefix := (mem_lexUnmatched_cliqueComplex_cyclicPowerGraph_prefix hd hn (d + 1)
    (by omega) le_rfl).2 σ
  rw [hprefix]
  set N := n - d
  have hN2 : 2 ≤ N := by omega
  have hdn : d + 1 < N := by omega
  have h0N : (0 : ℕ) < N := by omega
  set m0 := N - 1 - d
  have hm0_pos : 1 ≤ m0 := by omega
  have hm0_eq : N - 1 - m0 = d := by omega
  have hd0_eq : m0 + 1 = N - d := by omega
  constructor
  · rintro ⟨hσK, hge, hforb⟩
    have hσ_sub : ∀ x ∈ σ, d < x.val := hge
    let τ : Finset (Fin N) :=
      σ.attach.image fun x ↦ ⟨x.1.val - d, by have := hσ_sub x x.2; omega⟩
    have hσ_eq : σ = τ.image (shiftFinUp d n (by omega)) := by
      ext x
      simp only [τ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hx
        refine ⟨⟨x.val - d, by have := hσ_sub x hx; omega⟩, ⟨x, hx, rfl⟩, ?_⟩
        ext; simp only [shiftFinUp]; have := hσ_sub x hx; omega
      · rintro ⟨y, ⟨z, hz, hy⟩, rfl⟩
        have hzx : z = shiftFinUp d n (by omega) y := by
          ext; have := hσ_sub z hz; have := congrArg Fin.val hy; simp at this
          simp only [shiftFinUp]; omega
        exact hzx ▸ hz
    have h0τ : (⟨0, h0N⟩ : Fin N) ∉ τ := by
      intro hmem
      have : shiftFinUp d n (by omega) ⟨0, h0N⟩ ∈ σ :=
        hσ_eq ▸ Finset.mem_image_of_mem _ hmem
      have := hσ_sub _ this
      simp [shiftFinUp] at this
    have hτ_ne0 : τ ≠ {⟨0, h0N⟩} := by
      intro h
      rw [h] at h0τ
      exact h0τ (Finset.mem_singleton_self _)
    have hτ_ne : τ.Nonempty := by
      rcases (mem_cliqueComplex_cyclicPowerGraph_iff.mp hσK).1 with ⟨x, hx⟩
      obtain ⟨y, hy, _⟩ := Finset.mem_image.mp (hσ_eq ▸ hx)
      exact ⟨y, hy⟩
    refine ⟨τ, ?_, hτ_ne0, hσ_eq⟩
    rw [PaperLib.CircularArcNerve.mem_lexUnmatched_circularArcNerve_iff hN2 hdn le_rfl
      (by omega : 1 ≤ N) τ]
    right
    set a := (τ.min' hτ_ne).val
    set b := (τ.max' hτ_ne).val
    have ha_mem : τ.min' hτ_ne ∈ τ := Finset.min'_mem τ hτ_ne
    have hb_mem : τ.max' hτ_ne ∈ τ := Finset.max'_mem τ hτ_ne
    have ha_ge1 : 1 ≤ a := by
      by_contra hlt
      have ha0 : (τ.min' hτ_ne).val = 0 := by dsimp only [a] at hlt; omega
      have ha_eq0 : τ.min' hτ_ne = ⟨0, h0N⟩ := Fin.ext ha0
      exact h0τ (ha_eq0 ▸ ha_mem)
    have hba_le : b - a ≤ d := by
      have haσ : shiftFinUp d n (by omega) (τ.min' hτ_ne) ∈ σ := by
        have h := Finset.mem_image_of_mem (shiftFinUp d n (by omega)) ha_mem
        rwa [← hσ_eq] at h
      have hbσ : shiftFinUp d n (by omega) (τ.max' hτ_ne) ∈ σ := by
        have h := Finset.mem_image_of_mem (shiftFinUp d n (by omega)) hb_mem
        rwa [← hσ_eq] at h
      have hdist := (mem_cliqueComplex_cyclicPowerGraph_iff.mp hσK).2 _ haσ _ hbσ
      rw [cyclicDist_add_d_iff hd hn] at hdist
      have hab : a ≤ b := Fin.le_def.mp (Finset.min'_le _ _ hb_mem)
      exact hdist.1 hab
    have ha_le_m0 : a ≤ m0 := by
      by_contra hgt
      apply hforb ⟨0, by omega⟩ (by simp)
      rw [mem_cliqueComplex_cyclicPowerGraph_iff]
      refine ⟨Finset.insert_nonempty _ _, fun x hx y hy ↦ ?_⟩
      have h0x : ∀ z ∈ σ, cyclicDist n ⟨0, by omega⟩ z ≤ d := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hσ_eq ▸ hz)
        have hwa : a ≤ w.val := Fin.le_def.mp (Finset.min'_le _ _ hw)
        rw [cyclicDist_zero_le_iff hd hn]
        right
        dsimp only [a, m0, N] at hwa hgt
        simp only [shiftFinUp]
        omega
      rcases Finset.mem_insert.mp hx with rfl | hxσ <;>
        rcases Finset.mem_insert.mp hy with rfl | hyσ
      · simp
      · exact h0x y hyσ
      · rw [cyclicDist_symm]; exact h0x x hxσ
      · exact (mem_cliqueComplex_cyclicPowerGraph_iff.mp hσK).2 x hxσ y hyσ
    have hb_ge : d + 1 ≤ b := by
      by_contra hlt
      apply hforb ⟨d, by omega⟩ (by simp)
      rw [mem_cliqueComplex_cyclicPowerGraph_iff]
      refine ⟨Finset.insert_nonempty _ _, fun x hx y hy ↦ ?_⟩
      have hdx : ∀ z ∈ σ, cyclicDist n ⟨d, by omega⟩ z ≤ d := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hσ_eq ▸ hz)
        have hwb : w.val ≤ b := Fin.le_def.mp (Finset.le_max' _ _ hw)
        have hw1 : 1 ≤ w.val := by
          have := hσ_sub _ (hσ_eq ▸ Finset.mem_image_of_mem _ hw)
          simp only [shiftFinUp] at this
          omega
        dsimp only [b] at hwb hlt
        have hdw : d ≤ w.val + d := by omega
        rw [cyclicDist]
        dsimp only [shiftFinUp]
        simp only [hdw, ↓reduceIte]
        omega
      rcases Finset.mem_insert.mp hx with rfl | hxσ <;>
        rcases Finset.mem_insert.mp hy with rfl | hyσ
      · simp
      · exact hdx y hyσ
      · rw [cyclicDist_symm]; exact hdx x hxσ
      · exact (mem_cliqueComplex_cyclicPowerGraph_iff.mp hσK).2 x hxσ y hyσ
    have hsucc : ∀ x ∈ τ, x.val < b → ∃ y ∈ τ, x.val < y.val ∧ y.val ≤ x.val + m0 := by
      intro x hx hxb
      by_cases hbxm : b ≤ x.val + m0
      · exact ⟨τ.max' hτ_ne, hb_mem, hxb, hbxm⟩
      · have hx_lt_d : x.val < d := by
          dsimp only [m0, N] at hbxm
          have := (τ.max' hτ_ne).isLt
          omega
        have hx1 : 1 ≤ x.val := by
          have := hσ_sub _ (hσ_eq ▸ Finset.mem_image_of_mem _ hx)
          simp only [shiftFinUp] at this
          omega
        have hnot := hforb ⟨x.val, by omega⟩ (by simp only; omega)
        have hσ_cl := (mem_cliqueComplex_cyclicPowerGraph_iff.mp hσK).2
        have hex : ∃ z ∈ σ, d < cyclicDist n ⟨x.val, by omega⟩ z := by
          by_contra hall
          push Not at hall
          apply hnot
          rw [mem_cliqueComplex_cyclicPowerGraph_iff]
          refine ⟨Finset.insert_nonempty _ _, fun p hp q hq ↦ ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hpσ <;>
            rcases Finset.mem_insert.mp hq with rfl | hqσ
          · simp
          · exact hall q hqσ
          · rw [cyclicDist_symm]; exact hall p hpσ
          · exact hσ_cl p hpσ q hqσ
        obtain ⟨z, hz, hdz⟩ := hex
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hσ_eq ▸ hz)
        have hy1 : 1 ≤ y.val := by
          have := hσ_sub _ hz
          simp only [shiftFinUp] at this
          omega
        have hy_bnd := (cyclicDist_prefix_shift hd hn ⟨x.val, by omega⟩
          (by dsimp only; omega) y hy1).mp hdz
        dsimp only at hy_bnd
        exact ⟨y, hy, by omega, by dsimp only [m0, N]; omega⟩
    refine ⟨hτ_ne, h0τ, ?_, ?_, ?_, ?_⟩
    · have hb_ge_N : N - (N - 1 - d) ≤ b := by dsimp only [N]; omega
      have hba_N : b - a ≤ N - (N - 1 - d + 1) := by dsimp only [N]; omega
      exact ⟨ha_ge1, ha_le_m0, hb_ge_N, by omega, hba_N⟩
    · exact hsucc
    · simp only [Nat.sub_self, Nat.zero_min]
      split_ifs with h0a
      · dsimp only [N]; omega
      · exact absurd ha_ge1 h0a
    · intro w hwd hw1; omega
  · rintro ⟨τ, hτ_mem, hτ_ne0, rfl⟩
    rw [PaperLib.CircularArcNerve.mem_lexUnmatched_circularArcNerve_iff hN2 hdn le_rfl
      (by omega : 1 ≤ N) τ] at hτ_mem
    rcases hτ_mem with rfl | ⟨hne, h0τ, hbnd, hsucc, hhead, _⟩
    · exact absurd rfl hτ_ne0
    · set a := (τ.min' hne).val
      set b := (τ.max' hne).val
      have ha1 : 1 ≤ a := hbnd.1
      have ham0 : a ≤ m0 := hbnd.2.1
      have hbm0 : d + 1 ≤ b := by have := hbnd.2.2.1; omega
      have hba : b - a ≤ d := by have := hbnd.2.2.2.2; omega
      have hσ_ne : (τ.image (shiftFinUp d n (by omega))).Nonempty := hne.image _
      have hge : ∀ x ∈ τ.image (shiftFinUp d n (by omega)), d + 1 ≤ x.val := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hy_ge : a ≤ y.val := Fin.le_def.mp (Finset.min'_le _ _ hy)
        simp only [shiftFinUp]; omega
      have hσK : τ.image (shiftFinUp d n (by omega)) ∈ (cyclicPowerGraph n d).cliqueComplex := by
        rw [mem_cliqueComplex_cyclicPowerGraph_iff]
        refine ⟨hσ_ne, fun x hx y hy ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        rw [cyclicDist_add_d_iff hd hn]
        have hua : a ≤ u.val := Fin.le_def.mp (Finset.min'_le _ _ hu)
        have hub : u.val ≤ b := Fin.le_def.mp (Finset.le_max' _ _ hu)
        have hva : a ≤ v.val := Fin.le_def.mp (Finset.min'_le _ _ hv)
        have hvb : v.val ≤ b := Fin.le_def.mp (Finset.le_max' _ _ hv)
        constructor <;> intro _ <;> omega
      refine ⟨hσK, hge, fun i hi hmemK ↦ ?_⟩
      have hcl := (mem_cliqueComplex_cyclicPowerGraph_iff.mp hmemK).2
      by_cases hi0 : i.val = 0
      · have ha_mem := Finset.min'_mem τ hne
        have h0a := hcl i (Finset.mem_insert_self _ _)
          (shiftFinUp d n (by omega) (τ.min' hne))
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha_mem))
        have hi0_eq : (⟨0, by omega⟩ : Fin n) = i := Fin.ext hi0.symm
        rw [← hi0_eq, cyclicDist_zero_le_iff hd hn] at h0a
        simp only [shiftFinUp] at h0a
        omega
      · by_cases hid : i.val = d
        · have hb_mem := Finset.max'_mem τ hne
          have hdb := hcl i (Finset.mem_insert_self _ _)
            (shiftFinUp d n (by omega) (τ.max' hne))
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb_mem))
          simp only [cyclicDist, shiftFinUp, Fin.val_mk, hid] at hdb
          split_ifs at hdb <;> omega
        · have hi1 : 1 ≤ i.val := by omega
          have hi_lt_d : i.val < d := by omega
          have hex : ∃ y ∈ τ, i.val + 1 ≤ y.val ∧ y.val ≤ i.val + m0 := by
            by_cases hia : i.val < a
            · refine ⟨τ.min' hne, Finset.min'_mem τ hne, by omega, ?_⟩
              change a ≤ i.val + m0
              omega
            · let τ_le := τ.filter fun z : Fin N ↦ z.val ≤ i.val
              have hτ_le_ne : τ_le.Nonempty :=
                ⟨τ.min' hne, Finset.mem_filter.mpr ⟨Finset.min'_mem τ hne, by omega⟩⟩
              set x := τ_le.max' hτ_le_ne
              have hx_mem := Finset.max'_mem τ_le hτ_le_ne
              have hxτ : x ∈ τ := (Finset.mem_filter.mp hx_mem).1
              have hxi : x.val ≤ i.val := (Finset.mem_filter.mp hx_mem).2
              have hxb : x.val < b := by omega
              obtain ⟨y, hyτ, hxy, hym0⟩ := hsucc x hxτ hxb
              have hy_gt_i : i.val < y.val := by
                by_contra hle
                have hy_le : y ∈ τ_le := Finset.mem_filter.mpr ⟨hyτ, by omega⟩
                have : y.val ≤ x.val := Fin.le_def.mp (Finset.le_max' _ _ hy_le)
                omega
              exact ⟨y, hyτ, by omega, by omega⟩
          obtain ⟨y, hyτ, hy_lo, hy_hi⟩ := hex
          have hiy := hcl i (Finset.mem_insert_self _ _)
            (shiftFinUp d n (by omega) y)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hyτ))
          have hy1 : 1 ≤ y.val := by omega
          have hgt : d < cyclicDist n i (shiftFinUp d n (by omega) y) := by
            refine (cyclicDist_prefix_shift hd hn i (by omega) y hy1).mpr ⟨hy_lo, ?_⟩
            dsimp only [m0, N] at hy_hi
            omega
          omega

/-- Stage-by-stage equivalence (`0 ≤ j ≤ n - d - 1`) between the lexicographic matchings on
`Cl(C_n^d)` at stage `d + 1 + j` and `circularArcNerve (n - d) d` at stage `1 + j`. -/
theorem mem_lexUnmatched_cliqueComplex_cyclicPowerGraph_shift {n d : ℕ}
    (hd : 1 ≤ d) (hn : 2 * d + 1 < n) :
    ∀ j : ℕ, j ≤ n - d - 1 →
      ({⟨0, by omega⟩} : Finset (Fin n)) ∈
        DiscreteVectorField.lexUnmatched
          (cyclicPowerGraph n d).cliqueComplex.toPreAbstractSimplicialComplex (d + 1 + j) ∧
      ∀ σ : Finset (Fin n),
        (σ ∈ DiscreteVectorField.lexUnmatched
            (cyclicPowerGraph n d).cliqueComplex.toPreAbstractSimplicialComplex (d + 1 + j) ∧
          σ ≠ {⟨0, by omega⟩}) ↔
        ∃ τ : Finset (Fin (n - d)),
          τ ∈ DiscreteVectorField.lexUnmatched (circularArcNerve (n - d) d) (1 + j) ∧
            τ ≠ {⟨0, by omega⟩} ∧ σ = τ.image (shiftFinUp d n (by omega)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨(mem_lexUnmatched_cliqueComplex_cyclicPowerGraph_prefix hd hn (d + 1)
      (by omega) le_rfl).1, fun σ ↦ mem_lexUnmatched_shift_base hd hn σ⟩
  | succ j ih =>
    intro hj
    obtain ⟨ih0, ihσ⟩ := ih (by omega)
    set K := (cyclicPowerGraph n d).cliqueComplex.toPreAbstractSimplicialComplex
    set A := circularArcNerve (n - d) d
    have hw_lt : d + 1 + j < n := by omega
    have hu_lt : 1 + j < n - d := by omega
    set w : Fin n := ⟨d + 1 + j, hw_lt⟩
    set u : Fin (n - d) := ⟨1 + j, hu_lt⟩
    have hwu : shiftFinUp d n (by omega) u = w := by
      ext; simp only [shiftFinUp, Fin.val_mk, w, u]; omega
    have h0_mem : ({⟨0, by omega⟩} : Finset (Fin n)) ∈
        DiscreteVectorField.lexUnmatched K (d + 1 + (j + 1)) := by
      rw [← Nat.add_assoc (d + 1) j 1, DiscreteVectorField.mem_lexUnmatched_succ K hw_lt]
      refine ⟨ih0, ?_⟩
      have hw0 : w ∉ ({⟨0, by omega⟩} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton, Fin.ext_iff, w]; omega
      split_ifs with h_w0
      · exact absurd h_w0 hw0
      · intro hmem
        have hne0 : insert w ({⟨0, by omega⟩} : Finset (Fin n)) ≠ {⟨0, by omega⟩} := by
          intro h
          have : w ∈ ({⟨0, by omega⟩} : Finset (Fin n)) := h ▸ Finset.mem_insert_self _ _
          exact hw0 this
        obtain ⟨τ, _, _, heq⟩ := (ihσ _).mp ⟨hmem, hne0⟩
        have h0img : (⟨0, by omega⟩ : Fin n) ∈ τ.image (shiftFinUp d n (by omega)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h0img
        have := congrArg Fin.val hy
        simp only [shiftFinUp, Fin.val_mk] at this
        omega
    refine ⟨h0_mem, fun σ ↦ ?_⟩
    rw [← Nat.add_assoc (d + 1) j 1, DiscreteVectorField.mem_lexUnmatched_succ K hw_lt]
    constructor
    · rintro ⟨⟨hσ_prev, hcond⟩, hne0⟩
      obtain ⟨τ, hτ_prev, hτ_ne0, rfl⟩ := (ihσ σ).mp ⟨hσ_prev, hne0⟩
      refine ⟨τ, ?_, hτ_ne0, rfl⟩
      rw [← Nat.add_assoc 1 j 1, DiscreteVectorField.mem_lexUnmatched_succ A hu_lt]
      refine ⟨hτ_prev, ?_⟩
      have hinj := shiftFinUp_injective (d := d) (n := n) (by omega)
      have hmem_iff : w ∈ τ.image (shiftFinUp d n (by omega)) ↔ u ∈ τ :=
        ⟨fun h ↦ let ⟨y, hy, heq⟩ := Finset.mem_image.mp h
          (hinj (heq.trans hwu.symm)) ▸ hy,
         fun h ↦ hwu ▸ Finset.mem_image_of_mem _ h⟩
      by_cases huτ : u ∈ τ
      · have hw_img : w ∈ τ.image (shiftFinUp d n (by omega)) := hmem_iff.mpr huτ
        split_ifs at hcond with h_mem
        · split_ifs with h_u
          · intro hmem_erase
            apply hcond
            have heq_erase : (τ.image (shiftFinUp d n (by omega))).erase w =
                (τ.erase u).image (shiftFinUp d n (by omega)) := by
              ext z
              simp only [Finset.mem_erase, Finset.mem_image]
              constructor
              · rintro ⟨hzw, a, ha, rfl⟩
                exact ⟨a, ⟨fun hau ↦ hzw (hau ▸ hwu), ha⟩, rfl⟩
              · rintro ⟨a, ⟨hau, ha⟩, rfl⟩
                exact ⟨fun heq ↦ hau (hinj (heq.trans hwu.symm)), a, ha, rfl⟩
            have hne_0' : τ.erase u ≠ {⟨0, by omega⟩} := by
              intro h
              have h0_le : (⟨0, by omega⟩ : Fin (n - d)) ∈ τ :=
                Finset.erase_subset _ _ (h ▸ Finset.mem_singleton_self _)
              have := DiscreteVectorField.lexUnmatched_antitone A (by omega : 1 ≤ 1 + j) hτ_prev
              rw [PaperLib.CircularArcNerve.mem_lexUnmatched_circularArcNerve_iff (by omega)
                (by omega) le_rfl (by omega) τ] at this
              rcases this with rfl | ⟨_, h0τ, _⟩
              · exact hτ_ne0 rfl
              · exact h0τ h0_le
            exact ((ihσ _).mpr ⟨τ.erase u, hmem_erase, hne_0', heq_erase⟩).1
          · exact absurd huτ h_u
        · exact absurd hw_img h_mem
      · have hw_img : w ∉ τ.image (shiftFinUp d n (by omega)) := fun h ↦ huτ (hmem_iff.mp h)
        split_ifs at hcond with h_mem
        · exact absurd h_mem hw_img
        · split_ifs with h_u
          · exact absurd h_u huτ
          · intro hmem_ins
            apply hcond
            have heq_ins : insert w (τ.image (shiftFinUp d n (by omega))) =
                (insert u τ).image (shiftFinUp d n (by omega)) := by
              rw [← hwu, Finset.image_insert]
            have hne_0' : insert u τ ≠ {⟨0, by omega⟩} := by
              intro h
              have : u ∈ ({⟨0, by omega⟩} : Finset (Fin (n - d))) := h ▸ Finset.mem_insert_self _ _
              simp only [Finset.mem_singleton, Fin.ext_iff, u] at this
              omega
            exact ((ihσ _).mpr ⟨insert u τ, hmem_ins, hne_0', heq_ins⟩).1
    · rintro ⟨τ, hτ_succ, hτ_ne0, rfl⟩
      rw [← Nat.add_assoc 1 j 1, DiscreteVectorField.mem_lexUnmatched_succ A hu_lt] at hτ_succ
      obtain ⟨hτ_prev, hcond⟩ := hτ_succ
      have hσ_prev := ((ihσ (τ.image (shiftFinUp d n (by omega)))).mpr
        ⟨τ, hτ_prev, hτ_ne0, rfl⟩).1
      have hσ_ne0 : τ.image (shiftFinUp d n (by omega)) ≠ {⟨0, by omega⟩} := by
        intro h
        have : (⟨0, by omega⟩ : Fin n) ∈ τ.image (shiftFinUp d n (by omega)) :=
          h ▸ Finset.mem_singleton_self _
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp this
        have := congrArg Fin.val hy
        simp only [shiftFinUp, Fin.val_mk] at this
        omega
      refine ⟨⟨hσ_prev, ?_⟩, hσ_ne0⟩
      have hinj := shiftFinUp_injective (d := d) (n := n) (by omega)
      have hmem_iff : w ∈ τ.image (shiftFinUp d n (by omega)) ↔ u ∈ τ :=
        ⟨fun h ↦ let ⟨y, hy, heq⟩ := Finset.mem_image.mp h
          (hinj (heq.trans hwu.symm)) ▸ hy,
         fun h ↦ hwu ▸ Finset.mem_image_of_mem _ h⟩
      by_cases huτ : u ∈ τ
      · have hw_img : w ∈ τ.image (shiftFinUp d n (by omega)) := hmem_iff.mpr huτ
        split_ifs at hcond with h_u
        · split_ifs with h_mem
          · intro hmem_erase
            apply hcond
            have heq_erase : (τ.image (shiftFinUp d n (by omega))).erase w =
                (τ.erase u).image (shiftFinUp d n (by omega)) := by
              ext z
              simp only [Finset.mem_erase, Finset.mem_image]
              constructor
              · rintro ⟨hzw, a, ha, rfl⟩
                exact ⟨a, ⟨fun hau ↦ hzw (hau ▸ hwu), ha⟩, rfl⟩
              · rintro ⟨a, ⟨hau, ha⟩, rfl⟩
                exact ⟨fun heq ↦ hau (hinj (heq.trans hwu.symm)), a, ha, rfl⟩
            have hne_0' : (τ.image (shiftFinUp d n (by omega))).erase w ≠ {⟨0, by omega⟩} := by
              intro h
              have : (⟨0, by omega⟩ : Fin n) ∈ τ.image (shiftFinUp d n (by omega)) :=
                Finset.erase_subset _ _ (h ▸ Finset.mem_singleton_self _)
              obtain ⟨y, _, hy⟩ := Finset.mem_image.mp this
              have := congrArg Fin.val hy
              simp only [shiftFinUp, Fin.val_mk] at this
              omega
            obtain ⟨τ', hτ'_mem, _, heq'⟩ := (ihσ _).mp ⟨hmem_erase, hne_0'⟩
            have hτ'_eq : τ' = τ.erase u := by
              apply Finset.image_injective hinj
              exact heq'.symm.trans heq_erase
            exact hτ'_eq ▸ hτ'_mem
          · exact absurd hw_img h_mem
        · exact absurd huτ h_u
      · have hw_img : w ∉ τ.image (shiftFinUp d n (by omega)) := fun h ↦ huτ (hmem_iff.mp h)
        split_ifs at hcond with h_u
        · exact absurd h_u huτ
        · split_ifs with h_mem
          · exact absurd h_mem hw_img
          · intro hmem_ins
            apply hcond
            have heq_ins : insert w (τ.image (shiftFinUp d n (by omega))) =
                (insert u τ).image (shiftFinUp d n (by omega)) := by
              rw [← hwu, Finset.image_insert]
            have hne_0' : insert w (τ.image (shiftFinUp d n (by omega))) ≠ {⟨0, by omega⟩} := by
              intro h
              have : w ∈ ({⟨0, by omega⟩} : Finset (Fin n)) := h ▸ Finset.mem_insert_self _ _
              simp only [Finset.mem_singleton, Fin.ext_iff, w] at this
              omega
            obtain ⟨τ', hτ'_mem, _, heq'⟩ := (ihσ _).mp ⟨hmem_ins, hne_0'⟩
            have hτ'_eq : τ' = insert u τ := by
              apply Finset.image_injective hinj
              exact heq'.symm.trans heq_ins
            exact hτ'_eq ▸ hτ'_mem

/-- Terminal-stage equivalence (`v = n`) between the critical simplices of `Cl(C_n^d)` and
`circularArcNerve (n - d) d` under the lexicographic matching. -/
theorem mem_lexUnmatched_cliqueComplex_cyclicPowerGraph_terminal {n d : ℕ}
    (hd : 1 ≤ d) (hn : 2 * d + 1 < n) (σ : Finset (Fin n)) :
    σ ∈ DiscreteVectorField.lexUnmatched
        (cyclicPowerGraph n d).cliqueComplex.toPreAbstractSimplicialComplex n ↔
      σ = {⟨0, by omega⟩} ∨
        ∃ τ ∈ DiscreteVectorField.lexUnmatched (circularArcNerve (n - d) d) (n - d),
          τ ≠ {⟨0, by omega⟩} ∧ σ = τ.image (shiftFinUp d n (by omega)) := by
  have hsh := mem_lexUnmatched_cliqueComplex_cyclicPowerGraph_shift hd hn (n - d - 1) le_rfl
  have h1 : d + 1 + (n - d - 1) = n := by omega
  have h2 : 1 + (n - d - 1) = n - d := by omega
  rw [h1, h2] at hsh
  constructor
  · intro hmem
    by_cases h0 : σ = {⟨0, by omega⟩}
    · exact Or.inl h0
    · exact Or.inr ((hsh.2 σ).mp ⟨hmem, h0⟩)
  · rintro (rfl | h)
    · exact hsh.1
    · exact ((hsh.2 σ).mpr h).1

/-- Regime stage-by-stage characterization of `lexUnmatched (circularArcNerve N m) v` for
`1 ≤ v ≤ N`. -/
theorem mem_lexUnmatched_circularArcNerve_regime_iff {N m ℓ : ℕ} (hN : 2 ≤ N) (hm : m + 1 < N)
    (hlo : N * ℓ < m * (ℓ + 1)) (hhi : m * (ℓ + 2) < N * (ℓ + 1))
    {v : ℕ} (hv1 : 1 ≤ v) (hvN : v ≤ N) (s : Finset (Fin N)) :
    s ∈ DiscreteVectorField.lexUnmatched (circularArcNerve N m) v ↔
      s = {⟨0, by omega⟩} ∨
        ∃ hne : s.Nonempty, (⟨0, by omega⟩ : Fin N) ∉ s ∧
          let a := (s.min' hne).val
          let b := (s.max' hne).val
          let m0 := N - 1 - m
          let d0 := m0 + 1
          (1 ≤ a ∧ a ≤ m0 ∧ N - m0 ≤ b ∧ b ≤ N - 1 ∧ b - a ≤ N - d0) ∧
          (∀ x ∈ s, x.val < b → ∃ y ∈ s, x.val < y.val ∧ y.val ≤ x.val + m0) ∧
          (let u := min (v - 1) m0
           if u < a then N - d0 + u + 1 ≤ b
           else b = N - d0 + a ∧ ∀ x ∈ s, ¬ (a < x.val ∧ x.val ≤ m0)) ∧
          (∀ w, d0 ≤ w → w < v → w ≤ b →
            (w % d0 = 0 → ∃ hw : w < N, ⟨w, hw⟩ ∈ s ∧
              ∀ x ∈ s, ¬ (w < x.val ∧ x.val < w + a ∧ x.val ≤ b)) ∧
            (w % d0 = a → ∃ hw : w < N, ⟨w, hw⟩ ∈ s ∧
              ∀ x ∈ s, ¬ (w < x.val ∧ x.val < (w / d0 + 1) * d0 ∧ x.val ≤ b))) := by
  have _ := hlo
  have _ := hhi
  exact PaperLib.CircularArcNerve.mem_lexUnmatched_circularArcNerve_iff hN hm hv1 hvN s

/-- Regime terminal-stage critical-simplex characterization for `circularArcNerve N m`:
`{0}` together with a single `(2 * ℓ + 1)`-simplex of cardinality `2 * ℓ + 2`. -/
theorem exists_crit_circularArcNerve_regime {N m ℓ : ℕ} (hN : 2 ≤ N) (hm : m + 1 < N)
    (hlo : N * ℓ < m * (ℓ + 1)) (hhi : m * (ℓ + 2) < N * (ℓ + 1)) :
    ∃ σ₀ : Finset (Fin N), σ₀.card = 2 * ℓ + 2 ∧
      ∀ s : Finset (Fin N),
        s ∈ DiscreteVectorField.lexUnmatched (circularArcNerve N m) N ↔
          s = {⟨0, by omega⟩} ∨ s = σ₀ :=
  PaperLib.CircularArcNerve.exists_crit_lexUnmatched_circularArcNerve_odd hN hm hlo hhi

/-- **Homotopy type of cyclic power graphs**: in the `(2k + 1)`-sphere regime
`k / (2k + 1) < d / n < (k + 1) / (2k + 3)` (`k ≥ 1`, `n ≥ 1`), the realization of
`(cyclicPowerGraph n d).cliqueComplex` is homotopy equivalent to `TopCat.sphere.{u} (2 * k + 1)`.
-/
theorem cliqueComplex_cyclicPowerGraph_homotopyEquiv_sphere {k n d : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hlo : (k : ℝ) / (2 * k + 1) < (d : ℝ) / n)
    (hhi : (d : ℝ) / n < (k + 1 : ℝ) / (2 * k + 3)) :
    Nonempty ((cyclicPowerGraph n d).cliqueComplex.Realization ≃ₕ
      TopCat.sphere.{u} (2 * k + 1)) := by
  classical
  obtain ⟨hlo_nat, hhi_nat⟩ := regime_nat_mul_of_real hk hn hlo hhi
  obtain ⟨⟨_, hd3, _, h2d1⟩, hN2, hdn, hlo_N, hhi_N⟩ := regime_arith hk hn hlo_nat hhi_nat
  obtain ⟨τ₀, hτ₀_card, hτ₀_iff⟩ := exists_crit_circularArcNerve_regime hN2 hdn hlo_N hhi_N
  set σ₀ : Finset (Fin n) := τ₀.image (shiftFinUp d n (by omega))
  have hσ₀_card : σ₀.card = 2 * k + 2 := by
    rw [Finset.card_image_of_injective _ (shiftFinUp_injective (by omega)), hτ₀_card]
  have hτ₀_ne0 : τ₀ ≠ {⟨0, by omega⟩} := by
    intro h
    have := congrArg Finset.card h
    simp only [Finset.card_singleton] at this
    omega
  have hterm : ∀ σ : Finset (Fin n),
      (DiscreteVectorField.lexMatching
        (cyclicPowerGraph n d).cliqueComplex.toPreAbstractSimplicialComplex).IsCritical σ ↔
        σ = {⟨0, by omega⟩} ∨ σ = σ₀ := by
    intro σ
    rw [DiscreteVectorField.lexMatching_isCritical_iff,
      mem_lexUnmatched_cliqueComplex_cyclicPowerGraph_terminal (by omega : 1 ≤ d) h2d1]
    constructor
    · rintro (rfl | ⟨τ, hτ_mem, hτ_ne0, rfl⟩)
      · exact Or.inl rfl
      · rcases (hτ₀_iff τ).mp hτ_mem with h0 | rfl
        · exact absurd h0 hτ_ne0
        · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨τ₀, (hτ₀_iff τ₀).mpr (Or.inr rfl), hτ₀_ne0, rfl⟩
  have he_bq : Nonempty ((cyclicPowerGraph n d).cliqueComplex.Realization ≃ₕ
      TopCat.sphereBouquet 1 (2 * k + 1)) := by
    refine DiscreteVectorField.exists_homotopyEquiv_sphereBouquet_abstract
      (cyclicPowerGraph n d).cliqueComplex (Set.toFinite _)
      (DiscreteVectorField.lexMatching_isGradient _) 1 (2 * k + 1) ?_
    intro p
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun σ : Finset (Fin n) ↦
        (DiscreteVectorField.lexMatching
          (cyclicPowerGraph n d).cliqueComplex.toPreAbstractSimplicialComplex).IsCritical σ ∧
          σ.card = p + 1) =
        if p = 0 then {{⟨0, by omega⟩}} else if p = 2 * k + 1 then {σ₀} else ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hterm]
      by_cases hp0 : p = 0
      · subst hp0
        simp only [zero_add, ↓reduceIte, Finset.mem_singleton]
        exact ⟨fun ⟨h, hc⟩ ↦ h.elim id (fun he ↦ by rw [he, hσ₀_card] at hc; omega),
          fun h ↦ ⟨Or.inl h, h ▸ Finset.card_singleton _⟩⟩
      · by_cases hp1 : p = 2 * k + 1
        · subst hp1
          simp only [hp0, ↓reduceIte, Finset.mem_singleton]
          exact ⟨fun ⟨h, hc⟩ ↦ h.elim (fun he ↦ by rw [he, Finset.card_singleton] at hc; omega) id,
            fun h ↦ ⟨Or.inr h, h ▸ hσ₀_card⟩⟩
        · simp only [hp0, hp1, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) <;> [simp [hp0]; omega]
    rw [hfilt]
    by_cases hp0 : p = 0
    · subst hp0; simp
    · by_cases hp1 : p = 2 * k + 1
      · subst hp1; simp
      · simp [hp0, hp1]
  obtain ⟨e₁⟩ := he_bq
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_sphere_of_sphereBouquet_one.{u} (2 * k + 1)
  exact ⟨e₁.trans e₂⟩

end LexicographicEquivalence

end PaperLib.CircleVietorisRips

