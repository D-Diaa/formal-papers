/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.SubRiemannian.CarnotHaarMeasure
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank
public import PaperLib.GroupTheory.Growth.CayleyIsoperimetry
public import Mathlib.Data.ZMod.Defs

import PaperLib.GroupTheory.Growth.Nilpotent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Combination

/-!
# Spherical Word Growth Bounds and Carnot Annular Volume Estimates

This module develops lower and two-sided polynomial bounds for spherical word growth on groups,
together with sub-Finsler Haar annular shell estimates on stratified Carnot groups, proved under
standard Lean axioms inside `namespace PaperLib`.

## Main definitions

* `PaperLib.Group.nonStdInt3ZMod6GenFinset`: non-standard 5-element generating set on
  `Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6)`.

## Main results

* `PaperLib.Group.ncard_edgeBoundary_wordBall_le`,
  `PaperLib.Group.sphericalGrowth_lower_of_wordGrowth_lower`,
  `PaperLib.Group.sphericalGrowth_lower_of_growthEquiv_pow`: Coulhon--Saloff-Coste spherical
  lower bounds from Cayley edge-boundary comparison and polynomial volume growth.
* `PaperLib.Group.growthEquiv_wordGrowth_pow_mulTorsionFreeRank`,
  `PaperLib.Group.mulTorsionFreeRank_eq_of_growthEquiv_pow`,
  `PaperLib.Group.sphericalGrowth_upper_of_isMulCommutative`,
  `PaperLib.Group.sphericalGrowth_bounds_of_isMulCommutative`: torsion-free rank identification
  and two-sided spherical growth bounds `C₁ * n ^ (d - 1) ≤ sphericalGrowth S n ≤ C₂ * n ^ (d - 1)`
  for finitely generated commutative groups.
* `PaperLib.CarnotGroup.haarMeasure_annulus_eq`,
  `PaperLib.CarnotGroup.haarMeasure_annulus_le_const`,
  `PaperLib.CarnotGroup.haarMeasure_annulus_le`: exact Carnot Haar annular shell volume and
  mean-value bound `O(r ^ (homDim G - 1))`.
* `PaperLib.Group.closure_nonStdInt3ZMod6GenFinset_eq_top`,
  `PaperLib.Group.sphericalGrowth_bounds_nonStdInt3ZMod6`,
  `PaperLib.Group.sphericalGrowth_zmod6_eq_zero_of_ge`,
  `PaperLib.Group.not_sphericalGrowth_lower_zmod6`,
  `PaperLib.CarnotGroup.haarMeasure_annulus_heisenbergGroupNOne_eq`,
  `PaperLib.CarnotGroup.haarMeasure_annulus_heisenbergGroupNOne_le`: non-degenerate lattice-torsion,
  finite-group sharpness, and Heisenberg annular volume witnesses.

## References

* P. Pansu, *Croissance des boules et des géodésiques fermées dans les nilvariétés*, *Ergodic
  Theory Dynam. Systems* **3** (1983), no. 3, 415--445.
* T. Coulhon and L. Saloff-Coste, *Isopérimétrie pour les groupes et les variétés*, *Rev. Mat.
  Iberoam.* **9** (1993), no. 2, 293--314.
* E. Breuillard and E. Le Donne, *On the rate of convergence to the asymptotic cone for nilpotent
  groups and subFinsler geometry*, *Proc. Natl. Acad. Sci. USA* **110** (2013), no. 48,
  19220--19226.

## Tags

geometric group theory, spherical growth, Carnot group, Heisenberg group, isoperimetric inequality
-/

public section

open scoped BigOperators ENNReal Pointwise

namespace PaperLib

namespace Group

open _root_.Group

/-! ### 1. Coulhon–Saloff-Coste Spherical Lower Bound -/

section CoulhonSaloffCosteLower

/-- Every Cayley-graph edge crossing the word ball `wordBall S n` has one endpoint in the
`n`-sphere `wordSphereFinset S n` and differs by a generator in `S ∪ S⁻¹`, giving the
boundary bound `|∂ B_S(n)| ≤ 2 |S| σ_S(n)`. -/
theorem ncard_edgeBoundary_wordBall_le {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (n : ℕ) :
    ((SimpleGraph.mulCayley (S : Set G)).edgeBoundarySet (wordBall S n : Set G)).ncard ≤
      2 * S.card * sphericalGrowth S n := by
  let B : Finset (Sym2 G) :=
    ((wordSphereFinset S n) ×ˢ (S ∪ S⁻¹)).image fun p : G × G ↦ s(p.1, p.1 * p.2)
  have horient : ∀ {a b : G}, (SimpleGraph.mulCayley (S : Set G)).Adj a b →
      a ∈ wordBall S n → b ∉ wordBall S n → s(a, b) ∈ (B : Set (Sym2 G)) := by
    intro a b hadj ha hb
    obtain ⟨_, hmem⟩ := (SimpleGraph.mulCayley_adj (S : Set G) a b).mp hadj
    let s : G := a⁻¹ * b
    have hs_union : s ∈ S ∪ S⁻¹ := by
      rcases hmem with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_coe.mp h1)
      · exact Finset.mem_union_right _ (Finset.mem_inv.mpr ⟨b⁻¹ * a, Finset.mem_coe.mp h2, by
          simp [s, mul_inv_rev]⟩)
    have hs_symm : s ∈ symmUnit (S : Set G) := by
      rcases Finset.mem_union.mp hs_union with hsS | hsInv
      · exact subset_symmUnit (S : Set G) hsS
      · obtain ⟨y, hyS, hy_eq⟩ := Finset.mem_inv.mp hsInv
        exact mem_symmUnit_iff.mpr (Or.inr (Or.inl (by simpa [← hy_eq] using hyS)))
    obtain ⟨ha_cl, ha_le⟩ := mem_wordBall_iff.mp ha
    have ha_sphere : a ∈ wordSphereFinset S n := by
      refine mem_wordSphereFinset_iff.mpr ⟨ha_cl, le_antisymm ha_le ?_⟩
      by_contra! hlt
      have hs_cl : s ∈ Subgroup.closure (S : Set G) :=
        mem_closure_iff_exists_mem_symmUnit_pow.mpr ⟨1, by simpa using hs_symm⟩
      have hs_len : wordLength (S : Set G) s ≤ 1 :=
        wordLength_le_of_mem_symmUnit_pow (k := 1) (by simpa using hs_symm)
      have hb_eq : a * s = b := by simp [s]
      have hb_cl : b ∈ Subgroup.closure (S : Set G) := hb_eq ▸ Subgroup.mul_mem _ ha_cl hs_cl
      have hb_len : wordLength (S : Set G) b ≤ n := by
        have hmul := hb_eq ▸ wordLength_mul_le_of_mem_closure ha_cl hs_cl
        omega
      exact hb (mem_wordBall_iff.mpr ⟨hb_cl, hb_len⟩)
    have hmem_B : s(a, a * s) ∈ B :=
      Finset.mem_image.mpr ⟨(a, s), Finset.mem_product.mpr ⟨ha_sphere, hs_union⟩, rfl⟩
    have hab_eq : a * s = b := by simp [s]
    simpa only [Finset.mem_coe, hab_eq] using hmem_B
  have hsub :
      (SimpleGraph.mulCayley (S : Set G)).edgeBoundarySet (wordBall S n : Set G) ⊆
        (B : Set (Sym2 G)) := by
    intro e he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    rw [SimpleGraph.mem_edgeBoundarySet_mk] at huv
    rcases huv with ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact horient hadj hu hv
    · rw [Sym2.eq_swap]
      exact horient hadj.symm hv hu
  calc
    ((SimpleGraph.mulCayley (S : Set G)).edgeBoundarySet (wordBall S n : Set G)).ncard
        ≤ (B : Set (Sym2 G)).ncard := Set.ncard_le_ncard hsub B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B
    _ ≤ ((wordSphereFinset S n) ×ˢ (S ∪ S⁻¹)).card := Finset.card_image_le
    _ = (wordSphereFinset S n).card * (S ∪ S⁻¹).card := Finset.card_product _ _
    _ ≤ sphericalGrowth S n * (S.card + S⁻¹.card) := by
        rw [card_wordSphereFinset]
        exact Nat.mul_le_mul_left _ (Finset.card_union_le S S⁻¹)
    _ = 2 * S.card * sphericalGrowth S n := by
        rw [Finset.card_inv]
        ring

/-- **Coulhon–Saloff-Coste spherical lower bound from polynomial ball lower growth**:
if `S : Finset G`, `1 ≤ d`, `0 < c₁`, and `c₁ * r ^ d ≤ wordGrowth S r` for all `r ≥ 1`, then
`∃ C₁ > 0, ∀ n ≥ 1, C₁ * n ^ (d - 1) ≤ sphericalGrowth S n`. -/
theorem sphericalGrowth_lower_of_wordGrowth_lower {G : Type*} [Group G] (S : Finset G)
    {d : ℕ} (hd : 1 ≤ d) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hgrowth : ∀ r : ℕ, 1 ≤ r → c₁ * (r : ℝ) ^ d ≤ (wordGrowth S r : ℝ)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ ((d : ℝ) - 1) ≤ (sphericalGrowth S n : ℝ) := by
  classical
  have hS_pos : 0 < S.card := by
    by_contra! h0
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    have hwg_one : ∀ r : ℕ, wordGrowth S r = 1 := by
      intro r
      rw [← card_wordBall, wordBall_def, hS_empty]
      have hsymm : symmUnitFinset (∅ : Finset G) = {1} := by
        ext g
        simp [mem_symmUnitFinset_iff]
      rw [hsymm, Finset.singleton_pow, one_pow, Finset.card_singleton]
    let r : ℕ := max 1 ⌈2 / c₁⌉₊
    have hr1 : 1 ≤ r := le_max_left 1 _
    have hr_real : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
    have hr_ge : 2 / c₁ ≤ (r : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hbd := hgrowth r hr1
    rw [hwg_one r, Nat.cast_one] at hbd
    have hr_pow : (r : ℝ) ≤ (r : ℝ) ^ d := by
      calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (r : ℝ) ^ d := pow_le_pow_right₀ hr_real hd
    have h2 : (2 : ℝ) ≤ c₁ * (r : ℝ) := by
      calc (2 : ℝ) = c₁ * (2 / c₁) := by field_simp
        _ ≤ c₁ * (r : ℝ) := mul_le_mul_of_nonneg_left hr_ge hc₁.le
    nlinarith
  obtain ⟨K, hK_pos, hisop⟩ := hasDimIsop_mulCayley_of_wordGrowth_lower S hd hc₁ hgrowth
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hS_real : (0 : ℝ) < 2 * (S.card : ℝ) := by positivity
  let α : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  have hα_nn : 0 ≤ α := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    exact div_nonneg (sub_nonneg.mpr hd1) hd_pos.le
  refine ⟨K * c₁ ^ α / (2 * (S.card : ℝ)), by positivity, fun n hn ↦ ?_⟩
  have hF := hisop (wordBall S n) (wordBall_nonempty S n)
  have hbdry : (((SimpleGraph.mulCayley (S : Set G)).edgeBoundarySet
      (wordBall S n : Set G)).ncard : ℝ) ≤ 2 * (S.card : ℝ) * (sphericalGrowth S n : ℝ) := by
    exact_mod_cast ncard_edgeBoundary_wordBall_le S n
  have hball_ge : c₁ * (n : ℝ) ^ d ≤ ((wordBall S n).card : ℝ) := by
    rw [card_wordBall]
    exact hgrowth n hn
  have hrpow_le : (c₁ * (n : ℝ) ^ d) ^ α ≤ ((wordBall S n).card : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hball_ge hα_nn
  have hlhs_eq : (c₁ * (n : ℝ) ^ d) ^ α = c₁ ^ α * (n : ℝ) ^ ((d : ℝ) - 1) := by
    rw [Real.mul_rpow hc₁.le (pow_nonneg (Nat.cast_nonneg n) d),
      ← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 2
    dsimp [α]
    field_simp
  have hchain : K * (c₁ ^ α * (n : ℝ) ^ ((d : ℝ) - 1)) ≤
      2 * (S.card : ℝ) * (sphericalGrowth S n : ℝ) := by
    calc K * (c₁ ^ α * (n : ℝ) ^ ((d : ℝ) - 1))
        = K * (c₁ * (n : ℝ) ^ d) ^ α := by rw [hlhs_eq]
      _ ≤ K * ((wordBall S n).card : ℝ) ^ α := mul_le_mul_of_nonneg_left hrpow_le hK_pos.le
      _ ≤ (((SimpleGraph.mulCayley (S : Set G)).edgeBoundarySet
          (wordBall S n : Set G)).ncard : ℝ) := hF
      _ ≤ 2 * (S.card : ℝ) * (sphericalGrowth S n : ℝ) := hbdry
  rw [div_mul_eq_mul_div, div_le_iff₀' hS_real]
  linarith

/-- **Coulhon–Saloff-Coste spherical lower bound from `GrowthEquiv` polynomial growth**:
if `S : Finset G`, `1 ≤ d`, and `GrowthEquiv (wordGrowth S) (fun n ↦ n ^ d)`,
then `∃ C₁ > 0, ∀ n ≥ 1, C₁ * n ^ (d - 1) ≤ sphericalGrowth S n`. -/
theorem sphericalGrowth_lower_of_growthEquiv_pow {G : Type*} [Group G] (S : Finset G)
    {d : ℕ} (hd : 1 ≤ d)
    (hgrowth : GrowthEquiv (wordGrowth S) (fun n ↦ n ^ d)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ ((d : ℝ) - 1) ≤ (sphericalGrowth S n : ℝ) := by
  obtain ⟨C, hC1, hC⟩ := growthLe_iff.mp (growthEquiv_iff.mp hgrowth).2
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  let c₁ : ℝ := 1 / ((C : ℝ) * (2 * (C : ℝ)) ^ d)
  refine sphericalGrowth_lower_of_wordGrowth_lower S hd (by positivity : 0 < c₁) fun r hr ↦ ?_
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity : (0 : ℝ) < (C : ℝ) * (2 * (C : ℝ)) ^ d)]
  rcases lt_or_ge r C with hlt | hge
  · have hwg1 : (1 : ℝ) ≤ (wordGrowth S r : ℝ) := Nat.one_le_cast.mpr (one_le_wordGrowth S r)
    have hpow : (r : ℝ) ^ d ≤ (C : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg r) (Nat.cast_le.mpr hlt.le) d
    have hC_ge1 : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC1
    have hC_le_2C : (C : ℝ) ^ d ≤ (2 * (C : ℝ)) ^ d :=
      pow_le_pow_left₀ hC_pos.le (by linarith) d
    calc (r : ℝ) ^ d ≤ (C : ℝ) ^ d := hpow
      _ ≤ (2 * (C : ℝ)) ^ d := hC_le_2C
      _ ≤ (C : ℝ) * (2 * (C : ℝ)) ^ d := le_mul_of_one_le_left (by positivity) hC_ge1
      _ ≤ (C : ℝ) * (2 * (C : ℝ)) ^ d * (wordGrowth S r : ℝ) :=
          le_mul_of_one_le_right (by positivity) hwg1
  · let m : ℕ := r / C
    have hm1 : 1 ≤ m := Nat.div_pos hge hC1
    have hCm_le : C * m ≤ r := Nat.mul_div_le r C
    have hr_lt : r < C * m + C := by
      have hdiv := Nat.div_add_mod r C
      have hmod := Nat.mod_lt r hC1
      dsimp [m]
      omega
    have hr_le : r ≤ 2 * C * m := by
      have hCm : C ≤ C * m := Nat.le_mul_of_pos_right C hm1
      nlinarith
    have hr_pow : (r : ℝ) ^ d ≤ (2 * (C : ℝ)) ^ d * (m : ℝ) ^ d := by
      calc (r : ℝ) ^ d ≤ ((2 * C * m : ℕ) : ℝ) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg r) (Nat.cast_le.mpr hr_le) d
        _ = (2 * (C : ℝ)) ^ d * (m : ℝ) ^ d := by push_cast; ring
    have hm_bound : (m : ℝ) ^ d ≤ (C : ℝ) * (wordGrowth S (C * m) : ℝ) := by
      exact_mod_cast hC m hm1
    have hmono : (wordGrowth S (C * m) : ℝ) ≤ (wordGrowth S r : ℝ) :=
      Nat.cast_le.mpr (wordGrowth_mono hCm_le)
    calc (r : ℝ) ^ d ≤ (2 * (C : ℝ)) ^ d * (m : ℝ) ^ d := hr_pow
      _ ≤ (2 * (C : ℝ)) ^ d * ((C : ℝ) * (wordGrowth S (C * m) : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_bound (by positivity)
      _ ≤ (2 * (C : ℝ)) ^ d * ((C : ℝ) * (wordGrowth S r : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hC_pos.le) (by positivity)
      _ = (C : ℝ) * (2 * (C : ℝ)) ^ d * (wordGrowth S r : ℝ) := by ring

end CoulhonSaloffCosteLower

/-! ### 2. Exact Two-Sided Spherical Growth for Finitely Generated Commutative Groups -/

section CommutativeSphericalGrowth

private lemma wordGrowth_image_mulEquiv {G H : Type*} [Group G] [Group H] [DecidableEq H]
    (e : G ≃* H) (S : Finset G) (n : ℕ) :
    wordGrowth (S.image e.toMonoidHom) n = wordGrowth S n := by
  classical
  refine le_antisymm (wordGrowth_image_le e.toMonoidHom S n) ?_
  have himg : (S.image e.toMonoidHom).image e.symm.toMonoidHom = S := by
    ext g
    simp
  simpa only [himg] using wordGrowth_image_le e.symm.toMonoidHom (S.image e.toMonoidHom) n

/-- For any finitely generated commutative group `G` generated by `S : Finset G`, the word-growth
function `wordGrowth S` is growth-equivalent to `n ↦ n ^ mulTorsionFreeRank G`. -/
theorem growthEquiv_wordGrowth_pow_mulTorsionFreeRank {G : Type*} [CommGroup G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    GrowthEquiv (wordGrowth S) (fun n ↦ n ^ mulTorsionFreeRank G) := by
  classical
  have : Group.FG G := Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩
  obtain ⟨T, _, _, ⟨e⟩⟩ := exists_mulEquiv_pi_int_prod_finite G
  let _ : Fintype T := Fintype.ofFinite T
  let d : ℕ := mulTorsionFreeRank G
  let S_free := freeAbelianStdGenFinset d
  let S_T : Finset T := Finset.univ
  let S_prod := prodGenFinset S_free S_T
  let φ : G →* (Fin d → Multiplicative ℤ) × T := e.toMonoidHom
  have hS_prod : Subgroup.closure (S_prod : Set ((Fin d → Multiplicative ℤ) × T)) = ⊤ :=
    closure_prodGenFinset_eq_top (closure_freeAbelianStdGenFinset_eq_top d) (by simp [S_T])
  let S' : Finset ((Fin d → Multiplicative ℤ) × T) := S.image φ
  have hSe : Subgroup.closure (S' : Set ((Fin d → Multiplicative ℤ) × T)) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS,
      Subgroup.map_top_of_surjective _ e.surjective]
  have hwg_eq : wordGrowth S = wordGrowth S' :=
    funext fun n ↦ (wordGrowth_image_mulEquiv e S n).symm
  have hge1 : GrowthEquiv (wordGrowth S) (wordGrowth S_prod) := by
    rw [hwg_eq]
    exact growthEquiv_wordGrowth_of_closure_eq_top hSe hS_prod
  have hT_equiv : GrowthEquiv (wordGrowth S_T) (fun _ ↦ 1) :=
    growthEquiv_iff.mpr ⟨growthLe_iff.mpr ⟨Fintype.card T, Fintype.card_pos, fun n _ ↦ by
        rw [mul_one, ← card_wordBall]
        exact Finset.card_le_univ _⟩,
      GrowthLe.of_le fun n _ ↦ one_le_wordGrowth S_T n⟩
  have hmul : GrowthEquiv (fun n ↦ wordGrowth S_free n * wordGrowth S_T n) (fun n ↦ n ^ d * 1) :=
    GrowthEquiv.mul (growthEquiv_wordGrowth_freeAbelianStdGenFinset d) hT_equiv
      (monotone_wordGrowth S_free) (monotone_wordGrowth S_T)
      (fun _ _ h ↦ Nat.pow_le_pow_left h d) monotone_const
  simpa only [mul_one] using
    hge1.trans ((growthEquiv_wordGrowth_prodGenFinset S_free S_T).trans hmul)

/-- For a commutative group `G` generated by `S : Finset G`, `GrowthEquiv (wordGrowth S) (· ^ d)`
uniquely identifies `mulTorsionFreeRank G = d`. -/
theorem mulTorsionFreeRank_eq_of_growthEquiv_pow {G : Type*} [CommGroup G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) {d : ℕ}
    (hgrowth : GrowthEquiv (wordGrowth S) (fun n ↦ n ^ d)) :
    mulTorsionFreeRank G = d :=
  growthEquiv_pow_iff.mp ((growthEquiv_wordGrowth_pow_mulTorsionFreeRank S hS).symm.trans hgrowth)

private lemma smul_convexHull_symm {d : ℕ} {U : Finset (Fin d → ℝ)}
    (hsymm : ∀ v ∈ U, -v ∈ convexHull ℝ (U : Set (Fin d → ℝ))) :
    ∀ x ∈ convexHull ℝ (U : Set (Fin d → ℝ)), -x ∈ convexHull ℝ (U : Set (Fin d → ℝ)) := by
  let P := convexHull ℝ (U : Set (Fin d → ℝ))
  let Q : Set (Fin d → ℝ) := {x : Fin d → ℝ | -x ∈ P}
  have hQ_conv : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    change -(a • x + b • y) ∈ P
    rw [neg_add, ← smul_neg, ← smul_neg]
    exact (convex_convexHull ℝ (U : Set (Fin d → ℝ))) hx hy ha hb hab
  have hPQ : P ⊆ Q := convexHull_min (fun v hv ↦ hsymm v (Finset.mem_coe.mp hv)) hQ_conv
  exact fun x hx ↦ hPQ hx

private lemma unitCube_subset_convexHull {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    {P : Set (Fin d → ℝ)} (hP_conv : Convex ℝ P) (hP0 : (0 : Fin d → ℝ) ∈ P)
    (hP_symm : ∀ x ∈ P, -x ∈ P)
    (hbasis : ∀ i : Fin d, (1 / (L : ℝ)) • Pi.single (M := fun _ ↦ ℝ) i 1 ∈ P) :
    Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-(1 / ((d : ℝ) * (L : ℝ))))
      (1 / ((d : ℝ) * (L : ℝ)))) ⊆ P := by
  let ε : ℝ := 1 / ((d : ℝ) * (L : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  intro x hx
  let c : Fin d → ℝ := fun i ↦ (L : ℝ) * x i
  let z : Fin d → (Fin d → ℝ) := fun i ↦ (1 / (L : ℝ)) • Pi.single (M := fun _ ↦ ℝ) i 1
  have hsum_abs : ∑ i : Fin d, |c i| ≤ 1 := by
    have hle : ∀ i : Fin d, |c i| ≤ (L : ℝ) * ε := fun i ↦ by
      have hxi : |x i| ≤ ε := abs_le.mpr (hx i (Set.mem_univ i))
      rw [show c i = (L : ℝ) * x i from rfl, abs_mul, abs_of_nonneg hL_pos.le]
      exact mul_le_mul_of_nonneg_left hxi hL_pos.le
    calc ∑ i : Fin d, |c i| ≤ ∑ _i : Fin d, (L : ℝ) * ε := Finset.sum_le_sum fun i _ ↦ hle i
      _ = (d : ℝ) * ((L : ℝ) * ε) := by simp
      _ = 1 := by dsimp [ε]; field_simp
  have hx_eq : ∑ i : Fin d, c i • z i = x := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, z]
    have hterm : ∀ i : Fin d,
        (L : ℝ) * x i * ((1 / (L : ℝ)) * Pi.single (M := fun _ ↦ ℝ) i 1 j) =
          if i = j then x j else 0 := fun i ↦ by
      by_cases hij : i = j
      · subst hij
        rw [Pi.single_eq_same, mul_one]
        field_simp
        simp
      · simp [hij]
    simp_rw [hterm]
    simp
  rw [← hx_eq]
  exact hP_conv.sum_mem_of_sum_abs_le_one hP0 hP_symm hsum_abs fun i _ ↦ hbasis i

private lemma smul_add_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hP : Convex ℝ P) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {x y : E}
    (hx : x ∈ r • P) (hy : y ∈ s • P) : x + y ∈ (r + s) • P := by
  rcases hx with ⟨p, hp, rfl⟩
  rcases hy with ⟨q, hq, rfl⟩
  rcases (add_nonneg hr hs).eq_or_lt with h0 | hpos
  · have hr0 : r = 0 := by linarith
    have hs0 : s = 0 := by linarith
    subst hr0 hs0
    exact ⟨p, hp, by simp⟩
  · refine ⟨(r / (r + s)) • p + (s / (r + s)) • q, ?_, ?_⟩
    · exact hP hp hq (div_nonneg hr hpos.le) (div_nonneg hs hpos.le) (by
        rw [← add_div, div_self hpos.ne'])
    · dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne']

private lemma smul_subset_smul_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hP : Convex ℝ P) (h0 : (0 : E) ∈ P) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    r • P ⊆ s • P := by
  rintro _ ⟨p, hp, rfl⟩
  rcases (hr.trans hrs).eq_or_lt with hs0 | hs_pos
  · have hr0 : r = 0 := by linarith
    subst hr0
    rw [← hs0]
    exact ⟨0, h0, by simp⟩
  · refine ⟨(r / s) • p + (1 - r / s) • 0, ?_, ?_⟩
    · exact hP hp h0 (div_nonneg hr hs_pos.le)
        (sub_nonneg.mpr ((div_le_one hs_pos).mpr hrs)) (by ring)
    · dsimp only
      rw [smul_zero, add_zero, smul_smul, mul_div_cancel₀ _ hs_pos.ne']

private lemma pow_sub_pow_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ d : ℕ, b ^ d - a ^ d ≤ (b - a) * (d : ℝ) * b ^ (d - 1)
  | 0 => by simp
  | 1 => by simp
  | d + 2 => by
    have ih := pow_sub_pow_le_of_nonneg ha hab (d + 1)
    have hb : 0 ≤ b := ha.trans hab
    have hid : b ^ (d + 2) - a ^ (d + 2) =
        (b - a) * b ^ (d + 1) + a * (b ^ (d + 1) - a ^ (d + 1)) := by ring
    have hstep1 : a * (b ^ (d + 1) - a ^ (d + 1)) ≤
        b * ((b - a) * ((d + 1 : ℕ) : ℝ) * b ^ d) := by
      calc a * (b ^ (d + 1) - a ^ (d + 1))
          ≤ a * ((b - a) * ((d + 1 : ℕ) : ℝ) * b ^ d) := mul_le_mul_of_nonneg_left ih ha
        _ ≤ b * ((b - a) * ((d + 1 : ℕ) : ℝ) * b ^ d) :=
            mul_le_mul_of_nonneg_right hab (by positivity)
    calc b ^ (d + 2) - a ^ (d + 2)
        ≤ (b - a) * b ^ (d + 1) + b * ((b - a) * ((d + 1 : ℕ) : ℝ) * b ^ d) := by linarith
      _ = (b - a) * ((d + 2 : ℕ) : ℝ) * b ^ (d + 1) := by push_cast; ring

private lemma lattice_shell_card_le {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP_comp : IsCompact P) (hP_conv : Convex ℝ P) (hP0 : (0 : Fin d → ℝ) ∈ P)
    (hP_symm : ∀ x ∈ P, -x ∈ P) {ε : ℝ} (hε : 0 < ε)
    (hcube : Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-ε) ε) ⊆ P)
    {a b : ℝ} (ha : 1 / ε ≤ a) (hab : a ≤ b) (Z : Finset (Fin d → ℤ))
    (hZ_upper : ∀ z ∈ Z, (fun i ↦ (z i : ℝ)) ∈ b • P)
    (hZ_lower : ∀ z ∈ Z, (fun i ↦ (z i : ℝ)) ∉ a • P) :
    (Z.card : ℝ) ≤
      ((b + 1 / ε) ^ d - (a - 1 / ε) ^ d) * (MeasureTheory.volume P).toReal := by
  let K : ℝ := 1 / ε
  have hK : 0 < K := one_div_pos.mpr hε
  let Q : (Fin d → ℤ) → Set (Fin d → ℝ) := fun z ↦
    Set.pi Set.univ fun i : Fin d ↦ Set.Ico (z i : ℝ) ((z i : ℝ) + 1)
  have hdisj : Set.PairwiseDisjoint (Z : Set (Fin d → ℤ)) Q := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i, hi⟩ : ∃ i : Fin d, z₁ i ≠ z₂ i := by
      by_contra! h
      exact hne (funext h)
    have h1 := hx₁ i (Set.mem_univ i)
    have h2 := hx₂ i (Set.mem_univ i)
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have : (z₁ i : ℝ) + 1 ≤ (z₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [h1.2, h2.1]
    · have : (z₂ i : ℝ) + 1 ≤ (z₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [h2.2, h1.1]
  have hmeas : ∀ z ∈ Z, MeasurableSet (Q z) := fun _ _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hvol1 : ∀ z : Fin d → ℤ, MeasureTheory.volume (Q z) = 1 := fun z ↦ by
    simp only [Q, Real.volume_pi_Ico, add_sub_cancel_left, ENNReal.ofReal_one,
      Finset.prod_const_one]
  have hsub : (⋃ z ∈ Z, Q z) ⊆ ((b + K) • P) \ ((a - K) • P) := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨z, hz, hxQ⟩ := hx
    let zR : Fin d → ℝ := fun i ↦ (z i : ℝ)
    let w : Fin d → ℝ := x - zR
    have hw_unit : ε • w ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-ε) ε) := by
      intro i _
      have hi := hxQ i (Set.mem_univ i)
      have hwi : 0 ≤ w i ∧ w i < 1 := ⟨sub_nonneg.mpr hi.1, sub_lt_iff_lt_add'.mpr hi.2⟩
      simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
      exact ⟨by nlinarith, by nlinarith⟩
    have hw_P : ε • w ∈ P := hcube hw_unit
    have hw_KP : w ∈ K • P := ⟨ε • w, hw_P, by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, K]; field_simp⟩
    have hneg_w_KP : -w ∈ K • P := ⟨-(ε • w), hP_symm _ hw_P, by
      ext i; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, K]; field_simp⟩
    have hb0 : 0 ≤ b := (hK.le.trans ha).trans hab
    have hx_upper : x ∈ (b + K) • P := by
      rw [show x = zR + w by simp [w]]
      exact smul_add_smul_mem hP_conv hb0 hK.le (hZ_upper z hz) hw_KP
    have hx_not_lower : x ∉ (a - K) • P := by
      intro hx_low
      have haK : 0 ≤ a - K := sub_nonneg.mpr ha
      have hz_mem : zR ∈ a • P := by
        have heq : zR = x + (-w) := by simp [w]
        have hadd := smul_add_smul_mem hP_conv haK hK.le hx_low hneg_w_KP
        simpa [← heq, sub_add_cancel] using hadd
      exact hZ_lower z hz hz_mem
    exact ⟨hx_upper, hx_not_lower⟩
  have hvol_union : (Z.card : ℝ≥0∞) = MeasureTheory.volume (⋃ z ∈ Z, Q z) := by
    rw [MeasureTheory.measure_biUnion_finset hdisj hmeas]
    simp [hvol1]
  have haK : 0 ≤ a - K := sub_nonneg.mpr ha
  have hbK : 0 ≤ b + K := by linarith
  have hsub_ab : (a - K) • P ⊆ (b + K) • P :=
    smul_subset_smul_of_le hP_conv hP0 haK (by linarith)
  have hcomp_a : IsCompact ((a - K) • P) := hP_comp.image (continuous_const_smul (a - K))
  have hfin_a : MeasureTheory.volume ((a - K) • P) ≠ ⊤ := hcomp_a.measure_lt_top.ne
  have hfin_P : MeasureTheory.volume P ≠ ⊤ := hP_comp.measure_lt_top.ne
  have hvol_diff :
      MeasureTheory.volume (((b + K) • P) \ ((a - K) • P)) =
        ENNReal.ofReal ((b + K) ^ d - (a - K) ^ d) * MeasureTheory.volume P := by
    have := MeasureTheory.isAddHaarMeasure_volume_pi (Fin d)
    rw [MeasureTheory.measure_sdiff hsub_ab hcomp_a.measurableSet.nullMeasurableSet hfin_a,
      MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume hbK P,
      MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume haK P,
      Module.finrank_fin_fun ℝ, ← ENNReal.sub_mul (fun _ _ ↦ hfin_P),
      ← ENNReal.ofReal_sub _ (pow_nonneg haK d)]
  have hcard_enn : (Z.card : ℝ≥0∞) ≤
      ENNReal.ofReal ((b + K) ^ d - (a - K) ^ d) * MeasureTheory.volume P := by
    calc (Z.card : ℝ≥0∞) = MeasureTheory.volume (⋃ z ∈ Z, Q z) := hvol_union
      _ ≤ MeasureTheory.volume (((b + K) • P) \ ((a - K) • P)) :=
          MeasureTheory.measure_mono hsub
      _ = ENNReal.ofReal ((b + K) ^ d - (a - K) ^ d) * MeasureTheory.volume P := hvol_diff
  have hrhs_ne_top : ENNReal.ofReal ((b + K) ^ d - (a - K) ^ d) * MeasureTheory.volume P ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_P
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hcard_enn
  rw [ENNReal.toReal_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_pow_left₀ haK (by linarith) d))] at htoReal
  exact htoReal

private lemma wordLength_zpow_finset_prod_le {G : Type*} [CommGroup G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) {ι : Type*}
    (t : Finset ι) (u : ι → G) (hu : ∀ i ∈ t, u i ∈ symmUnit (S : Set G)) (k : ι → ℕ) :
    wordLength (S : Set G) (∏ i ∈ t, u i ^ k i) ≤ ∑ i ∈ t, k i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmem_a : u a ∈ symmUnit (S : Set G) := hu a (Finset.mem_insert_self a s)
    have hpow_mem : u a ^ k a ∈ symmUnit (S : Set G) ^ k a := by
      induction k a with
      | zero => simp
      | succ m ihm => simp_rw [pow_succ]; exact Set.mul_mem_mul ihm hmem_a
    have hlen_a : wordLength (S : Set G) (u a ^ k a) ≤ k a :=
      wordLength_le_of_mem_symmUnit_pow hpow_mem
    have hlen_s : wordLength (S : Set G) (∏ i ∈ s, u i ^ k i) ≤ ∑ i ∈ s, k i :=
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hmul := wordLength_mul_le hS (u a ^ k a) (∏ i ∈ s, u i ^ k i)
    omega

/-- **Convex-body spherical upper bound for finitely generated commutative groups**:
if `G` is a commutative group generated by `S : Finset G`, `1 ≤ d`, and
`GrowthEquiv (wordGrowth S) (fun n ↦ n ^ d)`, then `∃ C₂ > 0, ∀ n ≥ 1,
sphericalGrowth S n ≤ C₂ * n ^ (d - 1)`. -/
theorem sphericalGrowth_upper_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) {d : ℕ} (hd : 1 ≤ d)
    (hgrowth : GrowthEquiv (wordGrowth S) (fun n ↦ n ^ d)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
      (sphericalGrowth S n : ℝ) ≤ C₂ * (n : ℝ) ^ ((d : ℝ) - 1) := by
  classical
  let instComm : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
  have hfg : Group.FG G := Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩
  have hrk : mulTorsionFreeRank G = d := mulTorsionFreeRank_eq_of_growthEquiv_pow S hS hgrowth
  obtain ⟨T, instCommT, hfinT, ⟨e0⟩⟩ := exists_mulEquiv_pi_int_prod_finite G
  let _ : Fintype T := Fintype.ofFinite T
  let e : G ≃* (Fin d → Multiplicative ℤ) × T := hrk ▸ e0
  let πℤ : G → (Fin d → ℤ) := fun g i ↦ Multiplicative.toAdd ((e g).1 i)
  let π : G → (Fin d → ℝ) := fun g i ↦ (πℤ g i : ℝ)
  have hπ_zero : π 1 = 0 := by ext i; simp [π, πℤ]
  have hπ_add : ∀ x y : G, π (x * y) = π x + π y := fun x y ↦ by ext i; simp [π, πℤ]
  have hπ_neg : ∀ x : G, π x⁻¹ = -π x := fun x ↦ by ext i; simp [π, πℤ]
  have hπ_pow : ∀ (x : G) (k : ℕ), π (x ^ k) = (k : ℝ) • π x := fun x k ↦ by
    induction k with
    | zero => simp [hπ_zero]
    | succ k ih => rw [pow_succ, hπ_add, ih, Nat.cast_succ, add_smul, one_smul]
  let U : Finset G := symmUnitFinset S
  let V : Finset (Fin d → ℝ) := U.image π
  let P : Set (Fin d → ℝ) := convexHull ℝ (V : Set (Fin d → ℝ))
  have hP_comp : IsCompact P := Set.Finite.isCompact_convexHull (𝕜 := ℝ) V.finite_toSet
  have hP_conv : Convex ℝ P := convex_convexHull ℝ (V : Set (Fin d → ℝ))
  have hP0 : (0 : Fin d → ℝ) ∈ P :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨1, one_mem_symmUnitFinset S, hπ_zero⟩))
  have hP_symm : ∀ x ∈ P, -x ∈ P := smul_convexHull_symm fun v hv ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have hu_inv : u⁻¹ ∈ U := by
      dsimp only [U] at hu ⊢
      rw [← inv_symmUnitFinset S]
      exact Finset.inv_mem_inv hu
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨u⁻¹, hu_inv, hπ_neg u⟩))
  have hball_mem_P : ∀ {m : ℕ}, 1 ≤ m → ∀ g ∈ wordBall S m, π g ∈ (m : ℝ) • P := by
    intro m hm g hg
    have hg_pow : g ∈ symmUnit (S : Set G) ^ m := by
      rw [← coe_wordBall]; exact Finset.mem_coe.mpr hg
    obtain ⟨w, hw, hlen⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp hg_pow
    have hπ_sum : π g = ∑ j : Fin w.length, π (w.get j) := by
      have hprod : ∀ l : List G, π l.prod = ∑ j : Fin l.length, π (l.get j) := fun l ↦ by
        induction l with
        | nil => simp [hπ_zero]
        | cons a l ihl =>
          rw [List.prod_cons, hπ_add, ihl]
          simp [Fin.sum_univ_succ]
      rw [← hw.2, hprod]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    refine ⟨(1 / (m : ℝ)) • π g, ?_, ?_⟩
    · rw [hπ_sum, Finset.smul_sum]
      refine hP_conv.sum_mem (fun _ _ ↦ by positivity) (by simp [hlen, hm_pos.ne']) fun j _ ↦ ?_
      have hwj : w.get j ∈ U := by
        rw [← Finset.mem_coe, coe_symmUnitFinset]
        exact hw.1 (w.get j) (List.get_mem w j)
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w.get j, hwj, rfl⟩))
    · dsimp only
      rw [smul_smul, mul_one_div_cancel hm_pos.ne', one_smul]
  let gBasis : Fin d → G := fun i ↦ e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1), 1)
  have hgBasis_pi : ∀ i : Fin d, π (gBasis i) = Pi.single (M := fun _ ↦ ℝ) i 1 := fun i ↦ by
    ext j
    by_cases hji : j = i
    · subst hji; simp [π, πℤ, gBasis]
    · simp [π, πℤ, gBasis, Pi.mulSingle_eq_of_ne hji, Pi.single_eq_of_ne hji]
  have hgBasis_len : ∀ i : Fin d, 1 ≤ wordLength (S : Set G) (gBasis i) := fun i ↦ by
    by_contra! h0
    have hlen0 : wordLength (S : Set G) (gBasis i) = 0 := by omega
    have hg1 : gBasis i = 1 := (wordLength_eq_zero_iff (hS ▸ Subgroup.mem_top _)).mp hlen0
    have hbad := congrFun (hg1 ▸ hgBasis_pi i) i
    simp [hπ_zero] at hbad
  let L : ℕ := Finset.univ.sup fun i : Fin d ↦ wordLength (S : Set G) (gBasis i)
  have hL : 1 ≤ L :=
    (hgBasis_len ⟨0, hd⟩).trans
      (Finset.le_sup (s := Finset.univ) (f := fun i ↦ wordLength (S : Set G) (gBasis i))
        (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
  have hbasis_P : ∀ i : Fin d, (1 / (L : ℝ)) • Pi.single (M := fun _ ↦ ℝ) i 1 ∈ P := fun i ↦ by
    have hmem_ball : gBasis i ∈ wordBall S L := mem_wordBall_iff.mpr
      ⟨hS ▸ Subgroup.mem_top _, Finset.le_sup (s := Finset.univ)
        (f := fun j ↦ wordLength (S : Set G) (gBasis j)) (Finset.mem_univ i)⟩
    obtain ⟨p, hp, hpeq⟩ := hball_mem_P hL (gBasis i) hmem_ball
    rw [hgBasis_pi i] at hpeq
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hp_eq : p = (1 / (L : ℝ)) • Pi.single (M := fun _ ↦ ℝ) i 1 := by
      dsimp only at hpeq
      rw [← hpeq, smul_smul, one_div_mul_cancel hL_pos.ne', one_smul]
    exact hp_eq ▸ hp
  let ε : ℝ := 1 / ((d : ℝ) * (L : ℝ))
  have hε : 0 < ε := by positivity
  have hcube : Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-ε) ε) ⊆ P :=
    unitCube_subset_convexHull hd hL hP_conv hP0 hP_symm hbasis_P
  let R_coord : ℕ := ∑ v ∈ V, Finset.univ.sup fun i : Fin d ↦ ⌈|v i|⌉₊
  let BoxCoords : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R_coord : ℤ)) (R_coord : ℤ)
  let Box : Finset G :=
    (BoxCoords ×ˢ (Finset.univ : Finset T)).image
      fun p ↦ e.symm (fun i ↦ Multiplicative.ofAdd (p.1 i), p.2)
  let C_rem : ℕ := Box.sup (wordLength (S : Set G))
  let C₀ : ℕ := C_rem + 1
  have hlower : ∀ {n : ℕ}, C₀ < n → ∀ g ∈ wordSphereFinset S n,
      π g ∉ ((n : ℝ) - (C₀ : ℝ)) • P := by
    intro n hn g hg hmem
    let r : ℝ := (n : ℝ) - (C₀ : ℝ)
    have hr_pos : 0 < r := by
      have : (C₀ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
      linarith
    obtain ⟨y, hyP, hy_eq⟩ := hmem
    dsimp only [P] at hyP
    rw [Finset.convexHull_eq (R := ℝ) V] at hyP
    obtain ⟨w, hw_nn, hw_sum, hcm⟩ := hyP
    rw [Finset.centerMass_eq_of_sum_1 (t := V) (w := w) (z := id) hw_sum] at hcm
    let u_of : V → G := fun v ↦ (Finset.mem_image.mp v.2).choose
    have hu_mem : ∀ v : V, u_of v ∈ U := fun v ↦ (Finset.mem_image.mp v.2).choose_spec.1
    have hu_pi : ∀ v : V, π (u_of v) = v.1 := fun v ↦ (Finset.mem_image.mp v.2).choose_spec.2
    let c : V → ℝ := fun v ↦ r * w v.1
    have hc_nn : ∀ v : V, 0 ≤ c v := fun v ↦ mul_nonneg hr_pos.le (hw_nn v.1 v.2)
    have hc_sum : ∑ v : V, c v = r := by
      dsimp [c]
      rw [← Finset.mul_sum, Finset.sum_attach V w, hw_sum, mul_one]
    have hπg_eq : π g = ∑ v : V, c v • π (u_of v) := by
      dsimp only at hy_eq
      rw [← hy_eq, ← hcm, Finset.smul_sum, Finset.univ_eq_attach]
      rw [← Finset.sum_attach V (fun x ↦ r • (w x • id x))]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [c, hu_pi v, smul_smul]
    let k : V → ℕ := fun v ↦ ⌊c v⌋₊
    let δ : V → ℝ := fun v ↦ c v - (k v : ℝ)
    have hδ_nn : ∀ v : V, 0 ≤ δ v := fun v ↦ sub_nonneg.mpr (Nat.floor_le (hc_nn v))
    have hδ_lt : ∀ v : V, δ v < 1 := fun v ↦ sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (c v))
    have hk_sum_le : ∑ v : V, k v ≤ n - C₀ := by
      have hreal : ((∑ v : V, k v : ℕ) : ℝ) ≤ ((n - C₀ : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Nat.cast_sub hn.le]
        calc ∑ v : V, (k v : ℝ) ≤ ∑ v : V, c v :=
              Finset.sum_le_sum fun v _ ↦ Nat.floor_le (hc_nn v)
          _ = r := hc_sum
      exact_mod_cast hreal
    let h : G := ∏ v : V, u_of v ^ k v
    have hlen_h : wordLength (S : Set G) h ≤ n - C₀ :=
      (wordLength_zpow_finset_prod_le S hS Finset.univ u_of
        (fun v _ ↦ by
          have huv := hu_mem v
          dsimp only [U] at huv
          rwa [← Finset.mem_coe, coe_symmUnitFinset] at huv) k).trans hk_sum_le
    have hπh_eq : π h = ∑ v : V, (k v : ℝ) • π (u_of v) := by
      have hprod : ∀ s : Finset V, π (∏ v ∈ s, u_of v ^ k v) =
          ∑ v ∈ s, (k v : ℝ) • π (u_of v) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp [hπ_zero]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, hπ_add, ih, hπ_pow]
      exact hprod Finset.univ
    have hπrem : π (g * h⁻¹) = ∑ v : V, δ v • π (u_of v) := by
      rw [hπ_add, hπ_neg, hπg_eq, hπh_eq, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [δ, sub_smul]
    have hrem_mem_Box : g * h⁻¹ ∈ Box := by
      have hcoord_bd : ∀ i : Fin d, πℤ (g * h⁻¹) i ∈ Set.Icc (-(R_coord : ℤ)) (R_coord : ℤ) := by
        intro i
        have habs : |(πℤ (g * h⁻¹) i : ℝ)| ≤ (R_coord : ℝ) := by
          change |π (g * h⁻¹) i| ≤ (R_coord : ℝ)
          rw [hπrem, Finset.sum_apply]
          calc |∑ v : V, (δ v • π (u_of v)) i|
              ≤ ∑ v : V, |(δ v • π (u_of v)) i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ v : V, |v.1 i| := Finset.sum_le_sum fun v _ ↦ by
                rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hδ_nn v), hu_pi v]
                exact mul_le_of_le_one_left (abs_nonneg _) (hδ_lt v).le
            _ = ∑ v ∈ V, |v i| := Finset.sum_attach V (fun v ↦ |v i|)
            _ ≤ ∑ v ∈ V, ((Finset.univ.sup fun j : Fin d ↦ ⌈|v j|⌉₊ : ℕ) : ℝ) :=
                Finset.sum_le_sum fun v _ ↦ (Nat.le_ceil _).trans
                  (Nat.cast_le.mpr (Finset.le_sup (s := Finset.univ)
                    (f := fun j : Fin d ↦ ⌈|v j|⌉₊) (Finset.mem_univ i)))
            _ = (R_coord : ℝ) := by simp [R_coord]
        have habs_int : |πℤ (g * h⁻¹) i| ≤ (R_coord : ℤ) := by exact_mod_cast habs
        exact abs_le.mp habs_int
      refine Finset.mem_image.mpr ⟨(πℤ (g * h⁻¹), (e (g * h⁻¹)).2),
        Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hcoord_bd i),
          Finset.mem_univ _⟩, ?_⟩
      apply e.injective
      apply Prod.ext
      · ext i
        simp [πℤ]
      · simp
    have hlen_rem : wordLength (S : Set G) (g * h⁻¹) ≤ C_rem :=
      Finset.le_sup (f := wordLength (S : Set G)) hrem_mem_Box
    have hg_len : wordLength (S : Set G) g = n := (mem_wordSphereFinset_iff.mp hg).2
    have hsplit : g = h * (g * h⁻¹) := by
      rw [mul_comm' h, mul_assoc, inv_mul_cancel, mul_one]
    have htri : wordLength (S : Set G) g ≤
        wordLength (S : Set G) h + wordLength (S : Set G) (g * h⁻¹) := by
      calc wordLength (S : Set G) g
          = wordLength (S : Set G) (h * (g * h⁻¹)) := by rw [← hsplit]
        _ ≤ wordLength (S : Set G) h + wordLength (S : Set G) (g * h⁻¹) :=
            wordLength_mul_le hS h (g * h⁻¹)
    omega
  let K : ℝ := 1 / ε
  have hK : 0 < K := one_div_pos.mpr hε
  let N₀ : ℕ := C₀ + ⌈K⌉₊ + 1
  let M_small : ℕ := (Finset.Icc 1 N₀).sup (sphericalGrowth S)
  let C_large : ℝ :=
    ((C₀ : ℝ) + 2 * K) * (d : ℝ) * (1 + K) ^ (d - 1) *
      (MeasureTheory.volume P).toReal * (Fintype.card T : ℝ)
  refine ⟨max 1 (max (M_small : ℝ) C_large), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun n hn ↦ ?_⟩
  have hn_pow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((d : ℝ) - 1) := by
    refine Real.one_le_rpow (Nat.one_le_cast.mpr hn) ?_
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  rcases le_or_gt n N₀ with hsmall | hlarge
  · have hle_M : sphericalGrowth S n ≤ M_small :=
      Finset.le_sup (f := sphericalGrowth S) (Finset.mem_Icc.mpr ⟨hn, hsmall⟩)
    calc (sphericalGrowth S n : ℝ) ≤ (M_small : ℝ) := Nat.cast_le.mpr hle_M
      _ ≤ max 1 (max (M_small : ℝ) C_large) :=
          (le_max_left _ _).trans (le_max_right _ _)
      _ = max 1 (max (M_small : ℝ) C_large) * 1 := (mul_one _).symm
      _ ≤ max 1 (max (M_small : ℝ) C_large) * (n : ℝ) ^ ((d : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hn_pow_ge1 (by positivity)
  · have hC₀_lt : C₀ < n := by omega
    have hK_le_a : K ≤ (n : ℝ) - (C₀ : ℝ) := by
      have hceil : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
      have hN : (C₀ : ℝ) + (⌈K⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlarge.le
      linarith
    let Z : Finset (Fin d → ℤ) := (wordSphereFinset S n).image πℤ
    have hcard_sphere : (wordSphereFinset S n).card ≤ Z.card * Fintype.card T := by
      let embed : G ↪ (Fin d → ℤ) × T :=
        ⟨fun g ↦ (πℤ g, (e g).2), fun g₁ g₂ heq ↦ by
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          apply e.injective
          apply Prod.ext
          · ext i
            exact Multiplicative.toAdd.injective (congrFun h1 i)
          · exact h2⟩
      have hsub : (wordSphereFinset S n).map embed ⊆ Z ×ˢ (Finset.univ : Finset T) := by
        rintro p hp
        obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨g, hg, rfl⟩, Finset.mem_univ _⟩
      have hcard := (Finset.card_map embed).symm.trans_le (Finset.card_le_card hsub)
      simpa [Finset.card_product] using hcard
    have hZ_upper : ∀ z ∈ Z, (fun i ↦ (z i : ℝ)) ∈ (n : ℝ) • P := fun z hz ↦ by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hcl, hlen⟩ := mem_wordSphereFinset_iff.mp hg
      exact hball_mem_P hn g (mem_wordBall_iff.mpr ⟨hcl, hlen.le⟩)
    have hZ_lower : ∀ z ∈ Z, (fun i ↦ (z i : ℝ)) ∉ ((n : ℝ) - (C₀ : ℝ)) • P := fun z hz ↦ by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
      exact hlower hC₀_lt g hg
    have hZ_card : (Z.card : ℝ) ≤
        (((n : ℝ) + K) ^ d - ((n : ℝ) - (C₀ : ℝ) - K) ^ d) * (MeasureTheory.volume P).toReal :=
      lattice_shell_card_le hP_comp hP_conv hP0 hP_symm hε hcube hK_le_a
        (by linarith) Z hZ_upper hZ_lower
    have haK_nn : 0 ≤ (n : ℝ) - (C₀ : ℝ) - K := sub_nonneg.mpr hK_le_a
    have hab_le : (n : ℝ) - (C₀ : ℝ) - K ≤ (n : ℝ) + K := by linarith
    have hdiff_pow : ((n : ℝ) + K) ^ d - ((n : ℝ) - (C₀ : ℝ) - K) ^ d ≤
        ((C₀ : ℝ) + 2 * K) * (d : ℝ) * ((n : ℝ) + K) ^ (d - 1) := by
      have hpow := pow_sub_pow_le_of_nonneg haK_nn hab_le d
      rwa [show ((n : ℝ) + K) - ((n : ℝ) - (C₀ : ℝ) - K) = (C₀ : ℝ) + 2 * K by ring] at hpow
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hnk : (n : ℝ) + K ≤ (1 + K) * (n : ℝ) := by
      calc (n : ℝ) + K ≤ (n : ℝ) + K * (n : ℝ) := by
            gcongr
            exact le_mul_of_one_le_right hK.le hn_ge1
        _ = (1 + K) * (n : ℝ) := by ring
    have hnk_pow : ((n : ℝ) + K) ^ (d - 1) ≤ (1 + K) ^ (d - 1) * (n : ℝ) ^ (d - 1) := by
      calc ((n : ℝ) + K) ^ (d - 1) ≤ ((1 + K) * (n : ℝ)) ^ (d - 1) :=
            pow_le_pow_left₀ (by linarith) hnk (d - 1)
        _ = (1 + K) ^ (d - 1) * (n : ℝ) ^ (d - 1) := mul_pow _ _ _
    have hpow_cast : (n : ℝ) ^ (d - 1) = (n : ℝ) ^ ((d : ℝ) - 1) := by
      rw [← Real.rpow_natCast (n : ℝ) (d - 1), Nat.cast_sub hd, Nat.cast_one]
    have hZ_final : (Z.card : ℝ) * (Fintype.card T : ℝ) ≤ C_large * (n : ℝ) ^ ((d : ℝ) - 1) := by
      have hvol_nn : 0 ≤ (MeasureTheory.volume P).toReal := ENNReal.toReal_nonneg
      have hcardT_nn : 0 ≤ (Fintype.card T : ℝ) := Nat.cast_nonneg _
      calc (Z.card : ℝ) * (Fintype.card T : ℝ)
          ≤ (((n : ℝ) + K) ^ d - ((n : ℝ) - (C₀ : ℝ) - K) ^ d) *
              (MeasureTheory.volume P).toReal * (Fintype.card T : ℝ) :=
              mul_le_mul_of_nonneg_right hZ_card hcardT_nn
        _ ≤ (((C₀ : ℝ) + 2 * K) * (d : ℝ) * ((n : ℝ) + K) ^ (d - 1)) *
              (MeasureTheory.volume P).toReal * (Fintype.card T : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff_pow hvol_nn) hcardT_nn
        _ ≤ (((C₀ : ℝ) + 2 * K) * (d : ℝ) * ((1 + K) ^ (d - 1) * (n : ℝ) ^ (d - 1))) *
              (MeasureTheory.volume P).toReal * (Fintype.card T : ℝ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hvol_nn) hcardT_nn
              exact mul_le_mul_of_nonneg_left hnk_pow (by positivity)
        _ = C_large * (n : ℝ) ^ ((d : ℝ) - 1) := by
              rw [hpow_cast]
              dsimp [C_large]
              ring
    have hsg_le : (sphericalGrowth S n : ℝ) ≤ (Z.card : ℝ) * (Fintype.card T : ℝ) := by
      rw [← card_wordSphereFinset]
      exact_mod_cast hcard_sphere
    calc (sphericalGrowth S n : ℝ) ≤ C_large * (n : ℝ) ^ ((d : ℝ) - 1) := hsg_le.trans hZ_final
      _ ≤ max 1 (max (M_small : ℝ) C_large) * (n : ℝ) ^ ((d : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

/-- **Two-sided spherical word-growth bounds for finitely generated commutative groups**:
if `G` is commutative, `Subgroup.closure (S : Set G) = ⊤`, `1 ≤ d`, and
`GrowthEquiv (wordGrowth S) (fun n ↦ n ^ d)`, then there exist `C₁, C₂ > 0` such that
`C₁ * n ^ (d - 1) ≤ sphericalGrowth S n ≤ C₂ * n ^ (d - 1)` for all `n ≥ 1`. -/
theorem sphericalGrowth_bounds_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) {d : ℕ} (hd : 1 ≤ d)
    (hgrowth : GrowthEquiv (wordGrowth S) (fun n ↦ n ^ d)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ ((d : ℝ) - 1) ≤ (sphericalGrowth S n : ℝ) ∧
        (sphericalGrowth S n : ℝ) ≤ C₂ * (n : ℝ) ^ ((d : ℝ) - 1) := by
  obtain ⟨C₁, hC₁, hlow⟩ := sphericalGrowth_lower_of_growthEquiv_pow S hd hgrowth
  obtain ⟨C₂, hC₂, hup⟩ := sphericalGrowth_upper_of_isMulCommutative S hS hd hgrowth
  exact ⟨C₁, C₂, hC₁, hC₂, fun n hn ↦ ⟨hlow n hn, hup n hn⟩⟩

end CommutativeSphericalGrowth

end Group

/-! ### 3. Carnot Haar Annular Shell Volume Estimates -/

namespace CarnotGroup

open _root_.CarnotGroup

section AnnularVolume

open MeasureTheory Metric

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [_root_.CarnotGroup G]

/-- Exact Haar measure of a Carnot metric annulus `closedBall x (r + c) \ closedBall x r` for
`0 < r` and `0 ≤ c`. -/
theorem haarMeasure_annulus_eq (x : G) {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    HomogeneousGroup.haarMeasure G (closedBall x (r + c) \ closedBall x r) =
      ENNReal.ofReal ((r + c) ^ HomogeneousGroup.homDim G - r ^ HomogeneousGroup.homDim G) *
        HomogeneousGroup.haarMeasure G (closedBall (1 : G) 1) := by
  have hsub : closedBall x r ⊆ closedBall x (r + c) := closedBall_subset_closedBall (by linarith)
  have hmeas : MeasurableSet (closedBall x r) := isClosed_closedBall.measurableSet
  have hfin_r : HomogeneousGroup.haarMeasure G (closedBall x r) ≠ ⊤ :=
    (isCompact_closedBall x r).measure_lt_top.ne
  have hfin_1 : HomogeneousGroup.haarMeasure G (closedBall (1 : G) 1) ≠ ⊤ :=
    (isCompact_closedBall (1 : G) 1).measure_lt_top.ne
  rw [measure_sdiff hsub hmeas.nullMeasurableSet hfin_r, haarMeasure_closedBall x (by linarith),
    haarMeasure_closedBall x hr, ← ENNReal.sub_mul (fun _ _ ↦ hfin_1),
    ← ENNReal.ofReal_sub _ (Real.rpow_nonneg hr.le _)]

private theorem one_le_homDim_carnot : (1 : ℝ) ≤ HomogeneousGroup.homDim G := by
  have hdim_pos : 0 < HomogeneousGroup.dim G := HomogeneousGroup.dim_pos
  let i₀ : Fin (HomogeneousGroup.dim G) := ⟨0, hdim_pos⟩
  obtain ⟨k, hk1, _, hwk⟩ := _root_.CarnotGroup.weights_mem_Icc (G := G) i₀
  have h1 : (1 : ℝ) ≤ HomogeneousGroup.weights (G := G) i₀ := by
    rw [hwk]
    exact Nat.one_le_cast.mpr hk1
  have hsum : HomogeneousGroup.weights (G := G) i₀ ≤
      ∑ i : Fin (HomogeneousGroup.dim G), HomogeneousGroup.weights (G := G) i :=
    Finset.single_le_sum (fun i _ ↦ (HomogeneousGroup.weights_pos (G := G) i).le)
      (Finset.mem_univ i₀)
  rw [HomogeneousGroup.homDim_def]
  exact h1.trans hsum

/-- Explicit constant Carnot Haar annular shell upper bound: for `0 < c`, `1 ≤ r`, and any `x`,
`haarMeasure G (closedBall x (r + c) \ closedBall x r)` is bounded by
`ENNReal.ofReal (c * Q * (1 + c) ^ (Q - 1) * r ^ (Q - 1)) * haarMeasure G (closedBall 1 1)`. -/
theorem haarMeasure_annulus_le_const (x : G) {r c : ℝ} (hr : 1 ≤ r) (hc : 0 < c) :
    HomogeneousGroup.haarMeasure G (closedBall x (r + c) \ closedBall x r) ≤
      ENNReal.ofReal (c * HomogeneousGroup.homDim G * (1 + c) ^ (HomogeneousGroup.homDim G - 1) *
        r ^ (HomogeneousGroup.homDim G - 1)) *
        HomogeneousGroup.haarMeasure G (closedBall (1 : G) 1) := by
  let Q : ℝ := HomogeneousGroup.homDim G
  have hQ1 : 1 ≤ Q := one_le_homDim_carnot (G := G)
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ1
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rw [haarMeasure_annulus_eq x hr_pos hc.le]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ Q) (Set.Icc r (r + c)) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le hr_pos ht.1).ne'
  have hderiv : ∀ t ∈ Set.Ioo r (r + c), HasDerivAt (fun t : ℝ ↦ t ^ Q) (Q * t ^ (Q - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hr_pos ht.1.le).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ Q)
    (fun t ↦ Q * t ^ (Q - 1)) (by linarith : r < r + c) hcont hderiv
  have hdiff_eq : (r + c) ^ Q - r ^ Q = c * (Q * ξ ^ (Q - 1)) := by
    have hc_ne : (r + c) - r ≠ 0 := by linarith
    have heq := (eq_div_iff hc_ne).mp hslope
    have heq' : (r + c) ^ Q - r ^ Q = Q * ξ ^ (Q - 1) * c := by
      simpa [sub_self, add_sub_cancel_left] using heq.symm
    linarith
  have hξ_nn : 0 ≤ ξ := hr_pos.le.trans hξ.1.le
  have hξ_le : ξ ≤ (1 + c) * r := by
    have : r + c ≤ (1 + c) * r := by nlinarith
    exact hξ.2.le.trans this
  have hrpow_le : ξ ^ (Q - 1) ≤ (1 + c) ^ (Q - 1) * r ^ (Q - 1) := by
    rw [← Real.mul_rpow (by linarith) hr_pos.le]
    exact Real.rpow_le_rpow hξ_nn hξ_le (sub_nonneg.mpr hQ1)
  calc (r + c) ^ Q - r ^ Q = c * Q * ξ ^ (Q - 1) := by rw [hdiff_eq]; ring
    _ ≤ c * Q * ((1 + c) ^ (Q - 1) * r ^ (Q - 1)) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = c * Q * (1 + c) ^ (Q - 1) * r ^ (Q - 1) := by ring

/-- Existential Carnot Haar annular shell volume estimate: for every `c > 0`, there exists `C > 0`
such that `haarMeasure G (closedBall x (r + c) \ closedBall x r) ≤
ENNReal.ofReal (C * r ^ (homDim G - 1)) * haarMeasure G (closedBall 1 1)` for all `x : G` and
`1 ≤ r`. -/
theorem haarMeasure_annulus_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : G) {r : ℝ}, 1 ≤ r →
      HomogeneousGroup.haarMeasure G (closedBall x (r + c) \ closedBall x r) ≤
        ENNReal.ofReal (C * r ^ (HomogeneousGroup.homDim G - 1)) *
          HomogeneousGroup.haarMeasure G (closedBall (1 : G) 1) := by
  have hQ1 : (1 : ℝ) ≤ HomogeneousGroup.homDim G := one_le_homDim_carnot (G := G)
  have hQ_pos : 0 < HomogeneousGroup.homDim G := zero_lt_one.trans_le hQ1
  refine ⟨c * HomogeneousGroup.homDim G * (1 + c) ^ (HomogeneousGroup.homDim G - 1),
    by positivity, fun x r hr ↦ haarMeasure_annulus_le_const x hr hc⟩

end AnnularVolume

end CarnotGroup

/-! ### 4. Non-Degenerate and Sharpness Witnesses -/

namespace Group

open _root_.Group

section Witnesses

/-- Non-standard 5-element generating set on `Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6)`
consisting of the three coordinate vectors `e₀, e₁, e₂`, the diagonal vector `e₀ + e₁ + e₂`, and
the cyclic torsion generator `1` of `ZMod 6`. -/
@[expose]
def nonStdInt3ZMod6GenFinset : Finset (Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6)) :=
  { (Multiplicative.ofAdd (Pi.single 0 1), 1),
    (Multiplicative.ofAdd (Pi.single 1 1), 1),
    (Multiplicative.ofAdd (Pi.single 2 1), 1),
    (Multiplicative.ofAdd (fun _ ↦ 1), 1),
    (1, Multiplicative.ofAdd (1 : ZMod 6)) }

/-- Definitional unfolding of `PaperLib.Group.nonStdInt3ZMod6GenFinset`. -/
theorem nonStdInt3ZMod6GenFinset_def :
    nonStdInt3ZMod6GenFinset =
      ({ (Multiplicative.ofAdd (Pi.single 0 1), 1),
        (Multiplicative.ofAdd (Pi.single 1 1), 1),
        (Multiplicative.ofAdd (Pi.single 2 1), 1),
        (Multiplicative.ofAdd (fun _ ↦ 1), 1),
        (1, Multiplicative.ofAdd (1 : ZMod 6)) } :
        Finset (Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6))) :=
  rfl

@[simp]
theorem mem_nonStdInt3ZMod6GenFinset_iff
    {g : Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6)} :
    g ∈ nonStdInt3ZMod6GenFinset ↔
      g = (Multiplicative.ofAdd (Pi.single 0 1), 1) ∨
      g = (Multiplicative.ofAdd (Pi.single 1 1), 1) ∨
      g = (Multiplicative.ofAdd (Pi.single 2 1), 1) ∨
      g = (Multiplicative.ofAdd (fun _ ↦ 1), 1) ∨
      g = (1, Multiplicative.ofAdd (1 : ZMod 6)) := by
  simp [nonStdInt3ZMod6GenFinset_def]

/-- The non-standard generating set `PaperLib.Group.nonStdInt3ZMod6GenFinset` generates
`Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6)`. -/
theorem closure_nonStdInt3ZMod6GenFinset_eq_top :
    Subgroup.closure
      (nonStdInt3ZMod6GenFinset :
        Set (Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ _
  let eBasis : Fin 3 → Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6) :=
    fun i ↦ (Multiplicative.ofAdd (Pi.single i 1), 1)
  have he_mem : ∀ i : Fin 3, eBasis i ∈ Subgroup.closure (nonStdInt3ZMod6GenFinset :
      Set (Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6))) := fun i ↦ by
    apply Subgroup.subset_closure
    fin_cases i <;> simp [eBasis]
  have ht_mem : (1, Multiplicative.ofAdd (1 : ZMod 6)) ∈ Subgroup.closure
      (nonStdInt3ZMod6GenFinset :
        Set (Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6))) :=
    Subgroup.subset_closure (by simp)
  have hprod_eq : (∏ i : Fin 3, eBasis i ^ (Multiplicative.toAdd a i)) *
      (1, Multiplicative.ofAdd (1 : ZMod 6)) ^ (b.toAdd.val : ℤ) = (a, b) := by
    let p₁ := MonoidHom.fst (Multiplicative (Fin 3 → ℤ)) (Multiplicative (ZMod 6))
    let p₂ := MonoidHom.snd (Multiplicative (Fin 3 → ℤ)) (Multiplicative (ZMod 6))
    apply Prod.ext
    · change p₁ ((∏ i : Fin 3, eBasis i ^ (Multiplicative.toAdd a i)) *
          (1, Multiplicative.ofAdd (1 : ZMod 6)) ^ (b.toAdd.val : ℤ)) = a
      rw [map_mul, map_prod, map_zpow]
      simp only [p₁, MonoidHom.coe_fst, one_zpow, mul_one, Fin.prod_univ_three]
      ext i
      fin_cases i <;> simp [eBasis, ← ofAdd_zsmul]
    · change p₂ ((∏ i : Fin 3, eBasis i ^ (Multiplicative.toAdd a i)) *
          (1, Multiplicative.ofAdd (1 : ZMod 6)) ^ (b.toAdd.val : ℤ)) = b
      rw [map_mul, map_prod, map_zpow]
      have hsnd : ∀ i : Fin 3, p₂ (eBasis i ^ (Multiplicative.toAdd a i)) = 1 := fun i ↦ by
        rw [map_zpow]
        simp [p₂, eBasis]
      simp [hsnd, p₂, ← ofAdd_zsmul]
  rw [← hprod_eq]
  exact Subgroup.mul_mem _
    (Subgroup.prod_mem _ fun i _ ↦ Subgroup.zpow_mem _ (he_mem i) _)
    (Subgroup.zpow_mem _ ht_mem _)

/-- Positive non-degenerate spherical growth witness: over
`PaperLib.Group.nonStdInt3ZMod6GenFinset` on
`Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6)`, `C₁ * n ^ 2 ≤ σ_S(n) ≤ C₂ * n ^ 2` for
all `n ≥ 1`. -/
theorem sphericalGrowth_bounds_nonStdInt3ZMod6 :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ (2 : ℝ) ≤ (sphericalGrowth nonStdInt3ZMod6GenFinset n : ℝ) ∧
        (sphericalGrowth nonStdInt3ZMod6GenFinset n : ℝ) ≤ C₂ * (n : ℝ) ^ (2 : ℝ) := by
  have hrk : mulTorsionFreeRank (Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6)) = 3 := by
    have eAdd : Additive (Multiplicative (Fin 3 → ℤ) × Multiplicative (ZMod 6)) ≃+
        (Fin 3 → ℤ) × ZMod 6 :=
      { toFun := fun p ↦ (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
        invFun := fun p ↦ (Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    rw [mulTorsionFreeRank_def, ← AddCommGroup.torsionFreeRank_def,
      AddCommGroup.torsionFreeRank_congr eAdd,
      AddCommGroup.torsionFreeRank_prod_of_finite_right, AddCommGroup.torsionFreeRank_pi_int]
  have hge := growthEquiv_wordGrowth_pow_mulTorsionFreeRank
    nonStdInt3ZMod6GenFinset closure_nonStdInt3ZMod6GenFinset_eq_top
  rw [hrk] at hge
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ :=
    sphericalGrowth_bounds_of_isMulCommutative nonStdInt3ZMod6GenFinset
      closure_nonStdInt3ZMod6GenFinset_eq_top (by decide : 1 ≤ 3) hge
  refine ⟨C₁, C₂, hC₁, hC₂, fun n hn ↦ ?_⟩
  simpa only [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] using hbd n hn

/-- Sharpness witness on finite `Multiplicative (ZMod 6)`: over the single generator
`{Multiplicative.ofAdd (1 : ZMod 6)}`, the spherical growth vanishes for all `n ≥ 6`. -/
theorem sphericalGrowth_zmod6_eq_zero_of_ge {n : ℕ} (hn : 6 ≤ n) :
    sphericalGrowth ({Multiplicative.ofAdd (1 : ZMod 6)} : Finset (Multiplicative (ZMod 6))) n =
      0 := by
  classical
  let S : Finset (Multiplicative (ZMod 6)) := {Multiplicative.ofAdd (1 : ZMod 6)}
  rw [← card_wordSphereFinset, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro g hg
  have hlen : wordLength (S : Set (Multiplicative (ZMod 6))) g = n :=
    (mem_wordSphereFinset_iff.mp hg).2
  have hmem_pow : g ∈ symmUnit (S : Set (Multiplicative (ZMod 6))) ^ (g.toAdd.val) := by
    have h1 :
        Multiplicative.ofAdd (1 : ZMod 6) ∈ symmUnit (S : Set (Multiplicative (ZMod 6))) :=
      subset_symmUnit (S : Set (Multiplicative (ZMod 6)))
        (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
    have hpow : (Multiplicative.ofAdd (1 : ZMod 6)) ^ (g.toAdd.val) = g := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    let k : ℕ := g.toAdd.val
    have hk_mem : (Multiplicative.ofAdd (1 : ZMod 6)) ^ k ∈
        symmUnit (S : Set (Multiplicative (ZMod 6))) ^ k := by
      induction k with
      | zero => simp
      | succ m ihm => simp_rw [pow_succ]; exact Set.mul_mem_mul ihm h1
    change g ∈ symmUnit (S : Set (Multiplicative (ZMod 6))) ^ k
    rw [← hpow]
    exact hk_mem
  have hle_val : wordLength (S : Set (Multiplicative (ZMod 6))) g ≤ g.toAdd.val :=
    wordLength_le_of_mem_symmUnit_pow hmem_pow
  have hval_lt : g.toAdd.val < 6 := ZMod.val_lt g.toAdd
  omega

/-- Sharpness witness showing `1 ≤ d` cannot be dropped: `Multiplicative (ZMod 6)` has
growth degree `d = 0` (`GrowthEquiv` to `n ↦ n ^ 0`), yet admits no positive lower bound
`C₁ * n ^ (0 - 1) ≤ σ_S(n)` for all `n ≥ 1`. -/
theorem not_sphericalGrowth_lower_zmod6 :
    let S : Finset (Multiplicative (ZMod 6)) := {Multiplicative.ofAdd (1 : ZMod 6)}
    Subgroup.closure (S : Set (Multiplicative (ZMod 6))) = ⊤ ∧
      GrowthEquiv (wordGrowth S) (fun n ↦ n ^ 0) ∧
      ¬ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n →
        C₁ * (n : ℝ) ^ ((0 : ℝ) - 1) ≤ (sphericalGrowth S n : ℝ) := by
  intro S
  have hS : Subgroup.closure (S : Set (Multiplicative (ZMod 6))) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hpow : (Multiplicative.ofAdd (1 : ZMod 6)) ^ (g.toAdd.val) = g := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    exact hpow ▸ Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [S])) _
  refine ⟨hS, ?_, ?_⟩
  · have hge := growthEquiv_wordGrowth_pow_mulTorsionFreeRank S hS
    rwa [mulTorsionFreeRank_eq_zero_of_finite] at hge
  · rintro ⟨C₁, hC₁, hbd⟩
    have h6 := hbd 6 (by decide)
    rw [sphericalGrowth_zmod6_eq_zero_of_ge le_rfl, Nat.cast_zero, Nat.cast_ofNat] at h6
    have hpos : 0 < C₁ * (6 : ℝ) ^ ((0 : ℝ) - 1) := by positivity
    linarith

end Witnesses

end Group

namespace CarnotGroup

open _root_.CarnotGroup

section HeisenbergWitness

open MeasureTheory Metric

/-- Exact Haar annulus formula on `HeisenbergGroupN 1` (`homDim = 4`). -/
theorem haarMeasure_annulus_heisenbergGroupNOne_eq (x : HeisenbergGroupN 1) {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) :
    HomogeneousGroup.haarMeasure (HeisenbergGroupN 1)
        (closedBall x (r + c) \ closedBall x r) =
      ENNReal.ofReal ((r + c) ^ (4 : ℝ) - r ^ (4 : ℝ)) *
        HomogeneousGroup.haarMeasure (HeisenbergGroupN 1) (closedBall (1 : HeisenbergGroupN 1) 1)
          := by
  simpa only [homDim_heisenbergGroupNOne] using haarMeasure_annulus_eq x hr hc

/-- Carnot annular shell growth witness on `HeisenbergGroupN 1` (`homDim - 1 = 3`). -/
theorem haarMeasure_annulus_heisenbergGroupNOne_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : HeisenbergGroupN 1) {r : ℝ}, 1 ≤ r →
      HomogeneousGroup.haarMeasure (HeisenbergGroupN 1)
          (closedBall x (r + c) \ closedBall x r) ≤
        ENNReal.ofReal (C * r ^ (3 : ℝ)) *
          HomogeneousGroup.haarMeasure (HeisenbergGroupN 1)
            (closedBall (1 : HeisenbergGroupN 1) 1) := by
  obtain ⟨C, hC, hbd⟩ := haarMeasure_annulus_le (G := HeisenbergGroupN 1) hc
  rw [homDim_heisenbergGroupNOne, show (4 : ℝ) - 1 = (3 : ℝ) by norm_num] at hbd
  exact ⟨C, hC, hbd⟩

end HeisenbergWitness

end CarnotGroup

end PaperLib
