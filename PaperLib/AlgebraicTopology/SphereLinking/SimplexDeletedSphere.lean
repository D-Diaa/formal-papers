module

public import PaperLib.AlgebraicTopology.SphereLinking.RadialCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.TietzeExtension
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton

/-!
# Deleted-Product Sphere and Odd Double-Point Map for `Δ^{2n + 2}`

This module develops the zero-sum `ℓ¹`-unit sphere `Σ_{2n + 1}` inside `ℝ^{2n + 3}`, its odd
radial homeomorphism with `SphereModel (2 * n + 1)`, the canonical positive/negative barycentric
decomposition `(posBary, negBary)` onto `|Δ^{2n + 2}|`, the continuous skeleton-excess functional
`skelExcess`, Tietze extension from the `n`-skeleton `σ_{2n + 2}^n` to `|Δ^{2n + 2}|`, and the
associated odd test map `oddDoublePointMap`.

## Main declarations

- `AlgebraicTopology.zeroSumHyperplane`, `AlgebraicTopology.l1ZeroSphere`,
  `AlgebraicTopology.l1ZeroSphereInv`, `AlgebraicTopology.l1ZeroSphereHomeomorphSphere`,
  `AlgebraicTopology.l1ZeroSphereHomeomorphSphere_odd`: the zero-sum hyperplane, its `ℓ¹`-unit
  sphere with antipodal involution, and its odd homeomorphism to `SphereModel (2 * n + 1)`.
- `AlgebraicTopology.posBary`, `AlgebraicTopology.negBary`,
  `AlgebraicTopology.disjoint_support_posBary_negBary`,
  `AlgebraicTopology.l1ZeroSphere_of_disjoint_bary`: continuous barycentric decomposition on the
  `(2n + 2)`-simplex and its bijection with disjoint-support pairs.
- `AlgebraicTopology.skelExcess`, `AlgebraicTopology.skelExcess_eq_zero_iff`,
  `AlgebraicTopology.exists_tietze_extension_simplexSkeleton`: skeleton-excess functional and
  Tietze extension for the `n`-skeleton of `Δ^{2n + 2}`.
- `AlgebraicTopology.splitProdEquiv`, `AlgebraicTopology.splitTripleEquiv`,
  `AlgebraicTopology.oddDoublePointMap`, `AlgebraicTopology.oddDoublePointMap_eq_zero_iff`:
  Euclidean coordinate splittings and the continuous odd test map whose zeros characterize
  double points on the `n`-skeleton.
-/

public section

noncomputable section

open AbstractSimplicialComplex Finset Metric Module Set Topology

namespace AlgebraicTopology

/-! ### 1. Zero-sum `ℓ¹`-unit sphere and barycentric positive/negative decomposition -/

section L1ZeroSumSphere

private abbrev SimplexTop (n : ℕ) : AbstractSimplicialComplex (Fin (2 * n + 3)) := ⊤

private abbrev SimplexSkel (n : ℕ) : AbstractSimplicialComplex (Fin (2 * n + 3)) :=
  (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n

/-- The zero-sum hyperplane `{z ∈ ℝ^{2n + 3} | ∑ i, z_i = 0}`. -/
def zeroSumHyperplane (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * n + 3))) where
  carrier := {z | ∑ i : Fin (2 * n + 3), z.ofLp i = 0}
  add_mem' {a b} ha hb := by
    have ha' : ∑ i : Fin (2 * n + 3), a.ofLp i = 0 := ha
    have hb' : ∑ i : Fin (2 * n + 3), b.ofLp i = 0 := hb
    change ∑ i, (a + b).ofLp i = 0
    simp only [PiLp.add_apply, Finset.sum_add_distrib, ha', hb', add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    have hx' : ∑ i : Fin (2 * n + 3), x.ofLp i = 0 := hx
    change ∑ i, (c • x).ofLp i = 0
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx', mul_zero]

/-- The `ℓ¹`-unit sphere inside `zeroSumHyperplane n`. -/
def l1ZeroSphere (n : ℕ) : Set (zeroSumHyperplane n) :=
  {z | ∑ i : Fin (2 * n + 3), |z.1.ofLp i| = 1}

/-- The antipodal involution `z ↦ -z` on `l1ZeroSphere n`. -/
def l1ZeroSphereInv (n : ℕ) (z : l1ZeroSphere n) : l1ZeroSphere n :=
  ⟨-z.1, by
    have hz : ∑ i : Fin (2 * n + 3), |z.1.1.ofLp i| = 1 := z.2
    change ∑ i : Fin (2 * n + 3), |(-z.1.1).ofLp i| = 1
    simpa only [PiLp.neg_apply, abs_neg] using hz⟩

/-- Involutivity of `l1ZeroSphereInv`. -/
theorem l1ZeroSphereInv_involutive (n : ℕ) (z : l1ZeroSphere n) :
    l1ZeroSphereInv n (l1ZeroSphereInv n z) = z := Subtype.ext (neg_neg z.1)

/-- Every point of `l1ZeroSphere n` is nonzero. -/
theorem l1ZeroSphere_ne_zero (n : ℕ) (z : l1ZeroSphere n) : z.1 ≠ 0 := fun h0 ↦ by
  have h1 : ∑ i : Fin (2 * n + 3), |z.1.1.ofLp i| = 1 := z.2
  rw [h0] at h1; simp at h1

private def zeroSumHyperplaneEquiv (n : ℕ) :
    zeroSumHyperplane n ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 2)) :=
  let e : zeroSumHyperplane n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 2)) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin (2 * n + 2) ↦ z.1.ofLp i.castSucc)
      invFun := fun w ↦
        ⟨WithLp.toLp 2 (Fin.lastCases (-∑ i : Fin (2 * n + 2), w.ofLp i) (fun i ↦ w.ofLp i)), by
          change ∑ k : Fin (2 * n + 3), _ = 0
          rw [Fin.sum_univ_castSucc]; simp only [Fin.lastCases_castSucc, Fin.lastCases_last]; ring⟩
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl
      left_inv := fun z ↦ by
        apply Subtype.ext; ext k
        refine Fin.lastCases ?_ (fun i ↦ by simp) k
        have hz : ∑ j : Fin (2 * n + 3), z.1.ofLp j = 0 := z.2
        rw [Fin.sum_univ_castSucc] at hz
        simp only [Fin.lastCases_last]; linarith
      right_inv := fun w ↦ by ext i; simp }
  e.toContinuousLinearEquiv

/-- Odd radial homeomorphism from `l1ZeroSphere n` onto `SphereModel (2 * n + 1)`. -/
def l1ZeroSphereHomeomorphSphere (n : ℕ) :
    l1ZeroSphere n ≃ₜ SphereModel (2 * n + 1) := by
  let e := zeroSumHyperplaneEquiv n
  have he_ne : ∀ z : l1ZeroSphere n, e z.1 ≠ 0 := fun z h ↦
    l1ZeroSphere_ne_zero n z (e.injective (h.trans (map_zero e).symm))
  have hl1_pos : ∀ u : SphereModel (2 * n + 1),
      0 < ∑ i : Fin (2 * n + 3), |(e.symm u.1).1.ofLp i| := fun u ↦ by
    have hu_ne : e.symm u.1 ≠ 0 := fun h ↦ by
      have hu0 : u.1 = 0 := by simpa using congrArg e h
      have hnorm := mem_sphere_zero_iff_norm.mp u.2
      rw [hu0, norm_zero] at hnorm; norm_num at hnorm
    have hex : ∃ i : Fin (2 * n + 3), (e.symm u.1).1.ofLp i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu_ne (Subtype.ext (by ext i; exact hall i))
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (abs_pos.mpr hi₀)
      (Finset.single_le_sum (f := fun i : Fin (2 * n + 3) ↦ |(e.symm u.1).1.ofLp i|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i₀))
  have hce : Continuous (fun z : l1ZeroSphere n ↦ e z.1) := e.continuous.comp continuous_subtype_val
  have hces : Continuous (fun u : SphereModel (2 * n + 1) ↦ e.symm u.1) :=
    e.symm.continuous.comp continuous_subtype_val
  have hcl1 : Continuous (fun u : SphereModel (2 * n + 1) ↦
      ∑ i : Fin (2 * n + 3), |(e.symm u.1).1.ofLp i|) :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp hces))).abs
  have hinv : ∀ u : SphereModel (2 * n + 1),
      (∑ i : Fin (2 * n + 3), |(e.symm u.1).1.ofLp i|)⁻¹ • e.symm u.1 ∈ l1ZeroSphere n :=
    fun u ↦ by
      set s := ∑ i : Fin (2 * n + 3), |(e.symm u.1).1.ofLp i|
      have hs := hl1_pos u
      change ∑ i : Fin (2 * n + 3), |s⁻¹ * (e.symm u.1).1.ofLp i| = 1
      have habs : ∀ i : Fin (2 * n + 3),
          |s⁻¹ * (e.symm u.1).1.ofLp i| = s⁻¹ * |(e.symm u.1).1.ofLp i| :=
        fun i ↦ by rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
      simp_rw [habs, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hs.ne'
  exact
    { toFun := fun z ↦ ⟨‖e z.1‖⁻¹ • e z.1, norm_inv_smul_mem_sphereModel (he_ne z)⟩
      invFun := fun u ↦ ⟨(∑ i : Fin (2 * n + 3), |(e.symm u.1).1.ofLp i|)⁻¹ • e.symm u.1, hinv u⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        have hpos : 0 < ‖e z.1‖ := norm_pos_iff.mpr (he_ne z)
        have hsymm : e.symm (‖e z.1‖⁻¹ • e z.1) = ‖e z.1‖⁻¹ • z.1 := by
          rw [map_smul, e.symm_apply_apply]
        change (∑ i, |(e.symm (‖e z.1‖⁻¹ • e z.1)).1.ofLp i|)⁻¹ •
            e.symm (‖e z.1‖⁻¹ • e z.1) = z.1
        rw [hsymm]
        have hl1 : ∑ i : Fin (2 * n + 3), |(‖e z.1‖⁻¹ • z.1).1.ofLp i| = ‖e z.1‖⁻¹ := by
          change ∑ i, |‖e z.1‖⁻¹ * z.1.1.ofLp i| = ‖e z.1‖⁻¹
          simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), ← Finset.mul_sum]
          have hz1 : ∑ i : Fin (2 * n + 3), |z.1.1.ofLp i| = 1 := z.2
          rw [hz1, mul_one]
        rw [hl1, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      right_inv := fun u ↦ by
        apply Subtype.ext
        set s := ∑ i : Fin (2 * n + 3), |(e.symm u.1).1.ofLp i|
        have hs := hl1_pos u
        have heu : e (s⁻¹ • e.symm u.1) = s⁻¹ • u.1 := by rw [map_smul, e.apply_symm_apply]
        change ‖e (s⁻¹ • e.symm u.1)‖⁻¹ • e (s⁻¹ • e.symm u.1) = u.1
        rw [heu, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
          mem_sphere_zero_iff_norm.mp u.2, mul_one, inv_inv, smul_smul,
          mul_inv_cancel₀ hs.ne', one_smul]
      continuous_toFun :=
        ((hce.norm.inv₀ fun z ↦ norm_ne_zero_iff.mpr (he_ne z)).smul hce).subtype_mk _
      continuous_invFun := ((hcl1.inv₀ fun u ↦ (hl1_pos u).ne').smul hces).subtype_mk hinv }

/-- Oddness of `l1ZeroSphereHomeomorphSphere` with respect to `l1ZeroSphereInv`. -/
theorem l1ZeroSphereHomeomorphSphere_odd (n : ℕ) (z : l1ZeroSphere n) :
    l1ZeroSphereHomeomorphSphere n (l1ZeroSphereInv n z) =
      -l1ZeroSphereHomeomorphSphere n z := by
  apply Subtype.ext
  change ‖zeroSumHyperplaneEquiv n (-z.1)‖⁻¹ • zeroSumHyperplaneEquiv n (-z.1) =
    -(‖zeroSumHyperplaneEquiv n z.1‖⁻¹ • zeroSumHyperplaneEquiv n z.1)
  rw [map_neg, norm_neg, smul_neg]

private lemma sum_posPart_eq_half (n : ℕ) (z : l1ZeroSphere n) :
    ∑ i : Fin (2 * n + 3), max (z.1.1.ofLp i) 0 = 1 / 2 := by
  have hsum0 : ∑ i : Fin (2 * n + 3), z.1.1.ofLp i = 0 := z.1.2
  have hsum1 : ∑ i : Fin (2 * n + 3), |z.1.1.ofLp i| = 1 := z.2
  have h2 : ∑ i : Fin (2 * n + 3), (2 * max (z.1.1.ofLp i) 0) =
      ∑ i : Fin (2 * n + 3), (|z.1.1.ofLp i| + z.1.1.ofLp i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rcases le_total 0 (z.1.1.ofLp i) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum1, hsum0, add_zero] at h2; linarith

private lemma sum_negPart_eq_half (n : ℕ) (z : l1ZeroSphere n) :
    ∑ i : Fin (2 * n + 3), max (-z.1.1.ofLp i) 0 = 1 / 2 :=
  sum_posPart_eq_half n (l1ZeroSphereInv n z)

private def simplexTopOfNonneg {n : ℕ} (w : Fin (2 * n + 3) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization :=
  ⟨Finsupp.equivFunOnFinite.symm w, by
    rw [mem_realization_iff]
    refine ⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty, ?_⟩
    convert (mem_standardSimplex_iff (σ := (Finset.univ : Finset (Fin (2 * n + 3))))
      (x := Finsupp.equivFunOnFinite.symm w)).mpr ?_
    · ext f; simp
    · refine ⟨hw, ?_, fun i _ ↦ Finset.mem_univ i⟩
      rw [Finsupp.sum]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi).trans hsum⟩

/-- Positive barycentric point `2 • z⁺ ∈ |Δ^{2n + 2}|` of `z ∈ l1ZeroSphere n`. -/
def posBary (n : ℕ) (z : l1ZeroSphere n) :
    (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization :=
  simplexTopOfNonneg (fun i ↦ 2 * max (z.1.1.ofLp i) 0)
    (fun i ↦ mul_nonneg zero_le_two (le_max_right _ _))
    (by rw [← Finset.mul_sum, sum_posPart_eq_half]; norm_num)

/-- Negative barycentric point `2 • z⁻ ∈ |Δ^{2n + 2}|` of `z ∈ l1ZeroSphere n`. -/
def negBary (n : ℕ) (z : l1ZeroSphere n) :
    (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization :=
  posBary n (l1ZeroSphereInv n z)

/-- Coordinate formula for `posBary`. -/
theorem posBary_apply (n : ℕ) (z : l1ZeroSphere n) (i : Fin (2 * n + 3)) :
    (posBary n z).1 i = 2 * max (z.1.1.ofLp i) 0 := by rfl

/-- Coordinate formula for `negBary`. -/
theorem negBary_apply (n : ℕ) (z : l1ZeroSphere n) (i : Fin (2 * n + 3)) :
    (negBary n z).1 i = 2 * max (-z.1.1.ofLp i) 0 := by rfl

/-- `posBary` composed with the antipodal involution equals `negBary`. -/
theorem posBary_inv (n : ℕ) (z : l1ZeroSphere n) :
    posBary n (l1ZeroSphereInv n z) = negBary n z := by rfl

/-- `negBary` composed with the antipodal involution equals `posBary`. -/
theorem negBary_inv (n : ℕ) (z : l1ZeroSphere n) :
    negBary n (l1ZeroSphereInv n z) = posBary n z := by
  simp [negBary, l1ZeroSphereInv_involutive]

/-- Continuity of `posBary`. -/
theorem continuous_posBary (n : ℕ) : Continuous (posBary n) := by
  have hemb :=
    (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).isClosedEmbedding_realization_coe
      (Set.toFinite _)
  rw [hemb.isEmbedding.continuous_iff]
  exact continuous_pi fun i ↦ continuous_const.mul <|
    (((continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_subtype_val))).max continuous_const)

/-- Continuity of `negBary`. -/
theorem continuous_negBary (n : ℕ) : Continuous (negBary n) :=
  (continuous_posBary n).comp <| Continuous.subtype_mk (continuous_subtype_val.neg) _

/-- `posBary n z` and `negBary n z` have disjoint supports. -/
theorem disjoint_support_posBary_negBary (n : ℕ) (z : l1ZeroSphere n) :
    Disjoint (posBary n z).1.support (negBary n z).1.support := by
  rw [Finset.disjoint_left]; intro i hi₁ hi₂
  rw [Finsupp.mem_support_iff, posBary_apply] at hi₁
  rw [Finsupp.mem_support_iff, negBary_apply] at hi₂
  have h1 : 0 < z.1.1.ofLp i := by
    by_contra h; push Not at h; exact hi₁ (by simp [max_eq_right h])
  have h2 : 0 < -z.1.1.ofLp i := by
    by_contra h; push Not at h; exact hi₂ (by simp [max_eq_right h])
  linarith

/-- Recovery of coordinates of `z ∈ l1ZeroSphere n` from `posBary` and `negBary`. -/
theorem l1ZeroSphere_coord_eq_half_sub (n : ℕ) (z : l1ZeroSphere n) (i : Fin (2 * n + 3)) :
    z.1.1.ofLp i = ((posBary n z).1 i - (negBary n z).1 i) / 2 := by
  rw [posBary_apply, negBary_apply]
  rcases le_total 0 (z.1.1.ofLp i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring

/-- Bijection between disjoint-support pairs in `|Δ^{2n + 2}|` and `l1ZeroSphere n`. -/
theorem l1ZeroSphere_of_disjoint_bary (n : ℕ)
    {x y : (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization}
    (hdisj : Disjoint x.1.support y.1.support) :
    ∃! z : l1ZeroSphere n, posBary n z = x ∧ negBary n z = y := by
  have hx_sum : ∑ i : Fin (2 * n + 3), x.1 i = 1 := by
    have h := Realization.sum_eq_one (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))) x
    rwa [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi] at h
  have hy_sum : ∑ i : Fin (2 * n + 3), y.1 i = 1 := by
    have h := Realization.sum_eq_one (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))) y
    rwa [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi] at h
  have hx_nn : ∀ i, 0 ≤ x.1 i := fun i ↦ Realization.nonneg _ x i
  have hy_nn : ∀ i, 0 ≤ y.1 i := fun i ↦ Realization.nonneg _ y i
  have hdisj_mul : ∀ i, x.1 i = 0 ∨ y.1 i = 0 := fun i ↦ by
    by_cases hxi : x.1 i = 0
    · exact Or.inl hxi
    · exact Or.inr (Finsupp.notMem_support_iff.mp
        (Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr hxi)))
  let z₀ : l1ZeroSphere n :=
    ⟨⟨WithLp.toLp 2 (fun i ↦ (x.1 i - y.1 i) / 2), by
      change ∑ i : Fin (2 * n + 3), (x.1 i - y.1 i) / 2 = 0
      simp_rw [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, hx_sum, hy_sum, sub_self]⟩, by
      change ∑ i : Fin (2 * n + 3), |(x.1 i - y.1 i) / 2| = 1
      have habs : ∀ i, |(x.1 i - y.1 i) / 2| = (x.1 i + y.1 i) / 2 := fun i ↦ by
        rcases hdisj_mul i with hxi | hyi
        · rw [hxi, zero_sub, zero_add, neg_div, abs_neg,
            abs_of_nonneg (div_nonneg (hy_nn i) zero_le_two)]
        · rw [hyi, sub_zero, add_zero, abs_of_nonneg (div_nonneg (hx_nn i) zero_le_two)]
      simp_rw [habs, add_div, Finset.sum_add_distrib, ← Finset.sum_div, hx_sum, hy_sum]; norm_num⟩
  refine ⟨z₀, ⟨?_, ?_⟩, fun z ⟨hzx, hzy⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext; ext i
    rw [l1ZeroSphere_coord_eq_half_sub n z i, hzx, hzy]⟩
  · apply Subtype.ext; ext i
    rw [posBary_apply]; change 2 * max ((x.1 i - y.1 i) / 2) 0 = x.1 i
    rcases hdisj_mul i with hxi | hyi
    · rw [hxi, zero_sub, max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hy_nn i)) zero_le_two), mul_zero]
    · rw [hyi, sub_zero, max_eq_left (div_nonneg (hx_nn i) zero_le_two)]; ring
  · apply Subtype.ext; ext i
    rw [negBary_apply]; change 2 * max (-((x.1 i - y.1 i) / 2)) 0 = y.1 i
    rcases hdisj_mul i with hxi | hyi
    · rw [hxi, zero_sub, neg_div, neg_neg, max_eq_left (div_nonneg (hy_nn i) zero_le_two)]; ring
    · rw [hyi, sub_zero, max_eq_right (neg_nonpos.mpr (div_nonneg (hx_nn i) zero_le_two)),
        mul_zero]

end L1ZeroSumSphere

/-! ### 2. Skeleton-excess function and Tietze extension of `φ` -/

section SkeletonExcess

private def nFaceFinsets (n : ℕ) : Finset (Finset (Fin (2 * n + 3))) :=
  Finset.powersetCard (n + 1) Finset.univ

private lemma nFaceFinsets_nonempty (n : ℕ) : (nFaceFinsets n).Nonempty := by
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq
    (show n + 1 ≤ (Finset.univ : Finset (Fin (2 * n + 3))).card by
      rw [Finset.card_univ, Fintype.card_fin]; omega)
  exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩⟩

/-- Skeleton-excess functional `min_{|T| = n + 1} ∑_{v ∉ T} x_v` on `|Δ^{2n + 2}|`. -/
def skelExcess (n : ℕ) (x : (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization) : ℝ :=
  (nFaceFinsets n).inf' (nFaceFinsets_nonempty n) (fun T ↦ ∑ v ∈ Tᶜ, x.1 v)

/-- Continuity of `skelExcess`. -/
theorem continuous_skelExcess (n : ℕ) : Continuous (skelExcess n) :=
  Continuous.finset_inf'_apply (nFaceFinsets_nonempty n) fun T _ ↦
    continuous_finsetSum Tᶜ fun v _ ↦
      (continuous_apply v).comp
        (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).continuous_realization_coe

/-- Nonnegativity of `skelExcess`. -/
theorem skelExcess_nonneg (n : ℕ)
    (x : (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization) :
    0 ≤ skelExcess n x := by
  rw [skelExcess, Finset.le_inf'_iff]
  exact fun _ _ ↦ Finset.sum_nonneg fun v _ ↦ Realization.nonneg _ x v

/-- `skelExcess n x = 0` iff `x` lies in the `n`-skeleton. -/
theorem skelExcess_eq_zero_iff (n : ℕ)
    (x : (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization) :
    skelExcess n x = 0 ↔ x.1.support.card ≤ n + 1 := by
  constructor
  · intro h0
    obtain ⟨T, hT, hT_val⟩ := Finset.exists_mem_eq_inf' (nFaceFinsets_nonempty n)
      (fun T ↦ ∑ v ∈ Tᶜ, x.1 v)
    rw [← skelExcess, h0] at hT_val
    have hzero : ∀ v ∈ Tᶜ, x.1 v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        Realization.nonneg (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))) x v).mp hT_val.symm
    have hsub : x.1.support ⊆ T := fun v hv ↦ by
      by_contra hvT
      exact Finsupp.mem_support_iff.mp hv (hzero v (Finset.mem_compl.mpr hvT))
    exact (Finset.card_le_card hsub).trans (Finset.mem_powersetCard.mp hT).2.le
  · intro hcard
    have hcompl : n + 1 - x.1.support.card ≤ x.1.supportᶜ.card := by
      have := Finset.card_add_card_compl x.1.support; rw [Fintype.card_fin] at this; omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcompl
    let T : Finset (Fin (2 * n + 3)) := x.1.support ∪ t
    have hT_card : T.card = n + 1 := by
      rw [Finset.card_union_of_disjoint (Disjoint.mono_right ht_sub disjoint_compl_right), ht_card]
      omega
    have hle : skelExcess n x ≤ ∑ v ∈ Tᶜ, x.1 v :=
      Finset.inf'_le _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT_card⟩)
    have hsum0 : ∑ v ∈ Tᶜ, x.1 v = 0 := Finset.sum_eq_zero fun v hv ↦
      Finsupp.notMem_support_iff.mp fun hvs ↦
        Finset.mem_compl.mp hv (Finset.mem_union_left t hvs)
    exact le_antisymm (hle.trans_eq hsum0) (skelExcess_nonneg n x)

/-- Value of `skelExcess` when `x` is supported on `n + 2` vertices with a unique smallest entry. -/
theorem skelExcess_eq_of_one_extra {n : ℕ}
    {x : (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization}
    {s : Finset (Fin (2 * n + 3))} {q₀ : Fin (2 * n + 3)}
    (hs : s.card = n + 1) (hq₀ : q₀ ∉ s) (hsupp : x.1.support ⊆ insert q₀ s)
    (hmin : ∀ i ∈ s, x.1 q₀ ≤ x.1 i) :
    skelExcess n x = x.1 q₀ := by
  have hs_mem : s ∈ nFaceFinsets n := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩
  have hsum_s : ∑ v ∈ sᶜ, x.1 v = x.1 q₀ := by
    rw [Finset.sum_eq_single q₀]
    · intro v hv hvq
      refine Finsupp.notMem_support_iff.mp fun hvs ↦ ?_
      rcases Finset.mem_insert.mp (hsupp hvs) with rfl | hvs'
      · exact hvq rfl
      · exact Finset.mem_compl.mp hv hvs'
    · intro hq; exact (hq (Finset.mem_compl.mpr hq₀)).elim
  apply le_antisymm
  · exact (Finset.inf'_le _ hs_mem).trans_eq hsum_s
  · rw [skelExcess, Finset.le_inf'_iff]; intro T hT
    have hT_card : T.card = n + 1 := (Finset.mem_powersetCard.mp hT).2
    by_cases hqT : q₀ ∈ T
    · have hnot_sub : ¬ s ⊆ T := fun hsub ↦ by
        have hc := Finset.card_le_card (Finset.insert_subset hqT hsub)
        rw [Finset.card_insert_of_notMem hq₀, hs, hT_card] at hc; omega
      obtain ⟨i, his, hiT⟩ := Finset.not_subset.mp hnot_sub
      exact (hmin i his).trans (Finset.single_le_sum
        (fun v _ ↦ Realization.nonneg _ x v) (Finset.mem_compl.mpr hiT))
    · exact Finset.single_le_sum
        (fun v _ ↦ Realization.nonneg _ x v) (Finset.mem_compl.mpr hqT)

/-- Continuous Tietze extension from `|σ_{2n + 2}^n|` to `|Δ^{2n + 2}|`. -/
theorem exists_tietze_extension_simplexSkeleton (n : ℕ)
    {φ : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization →
      EuclideanSpace ℝ (Fin (2 * n))}
    (hφ : Continuous φ) :
    ∃ φExt : (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization →
        EuclideanSpace ℝ (Fin (2 * n)),
      Continuous φExt ∧
      ∀ x : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization,
        φExt (realizationMap ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton_le n)
          x) = φ x := by
  have he : IsClosedEmbedding
      (realizationMap ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton_le n)) :=
    isClosedEmbedding_realizationMap _
  let _ : TietzeExtension (EuclideanSpace ℝ (Fin (2 * n))) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin (2 * n)) ℝ).toHomeomorph
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' he ⟨φ, hφ⟩
  exact ⟨g, g.continuous, fun x ↦ congrFun hg x⟩

end SkeletonExcess

/-! ### 3. The odd map `G_φ`, local simplex parametrization, and local linear homotopy -/

section LocalChartAndHomotopy

/-- Continuous linear isomorphism `ℝ^{2n + 1} ≃L[ℝ] ℝ^{2n} × ℝ`. -/
def splitProdEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (2 * n)) × ℝ :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2 * n) (m := 1)).toContinuousLinearEquiv.trans <|
    ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _)
      ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))

/-- Continuous linear isomorphism `ℝ^{2n + 1} ≃L[ℝ] (ℝ^n × ℝ^n) × ℝ`. -/
def splitTripleEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ :=
  let e2n : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + n)) :=
    ((EuclideanSpace.equiv (Fin (2 * n)) ℝ).toLinearEquiv.trans <|
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (two_mul n)).symm).trans
        (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  (splitProdEquiv n).trans <|
    ContinuousLinearEquiv.prodCongr
      (e2n.trans
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := n)).toContinuousLinearEquiv)
      (ContinuousLinearEquiv.refl ℝ ℝ)

/-- Continuous odd double-point test map `l1ZeroSphere n → ℝ^{2n + 1}`. -/
def oddDoublePointMap (n : ℕ)
    (φExt : (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization →
      EuclideanSpace ℝ (Fin (2 * n)))
    (z : l1ZeroSphere n) : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  (splitProdEquiv n).symm
    (φExt (posBary n z) - φExt (negBary n z),
      skelExcess n (posBary n z) - skelExcess n (negBary n z))

/-- Continuity of `oddDoublePointMap`. -/
theorem continuous_oddDoublePointMap (n : ℕ)
    {φExt : (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization →
      EuclideanSpace ℝ (Fin (2 * n))}
    (hφExt : Continuous φExt) :
    Continuous (oddDoublePointMap n φExt) :=
  (splitProdEquiv n).symm.continuous.comp <|
    ((hφExt.comp (continuous_posBary n)).sub (hφExt.comp (continuous_negBary n))).prodMk
      (((continuous_skelExcess n).comp (continuous_posBary n)).sub
        ((continuous_skelExcess n).comp (continuous_negBary n)))

/-- Oddness of `oddDoublePointMap` under `l1ZeroSphereInv`. -/
theorem oddDoublePointMap_inv (n : ℕ)
    (φExt : (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization →
      EuclideanSpace ℝ (Fin (2 * n)))
    (z : l1ZeroSphere n) :
    oddDoublePointMap n φExt (l1ZeroSphereInv n z) = -oddDoublePointMap n φExt z := by
  simp only [oddDoublePointMap, posBary_inv, negBary_inv, ← map_neg]
  congr 1; ext <;> simp [neg_sub]

/-- Zero locus characterization of `oddDoublePointMap`. -/
theorem oddDoublePointMap_eq_zero_iff (n : ℕ)
    {φ : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization →
      EuclideanSpace ℝ (Fin (2 * n))}
    {φExt : (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization →
      EuclideanSpace ℝ (Fin (2 * n))}
    (hExt : ∀ x : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization,
      φExt (realizationMap ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton_le n) x)
        = φ x)
    (z : l1ZeroSphere n) :
    oddDoublePointMap n φExt z = 0 ↔
      ∃ x y : ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton n).Realization,
        realizationMap ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton_le n) x =
          posBary n z ∧
        realizationMap ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton_le n) y =
          negBary n z ∧
        φ x = φ y := by
  constructor
  · intro h0
    have hp0 : (φExt (posBary n z) - φExt (negBary n z),
        skelExcess n (posBary n z) - skelExcess n (negBary n z)) = 0 := by
      simpa [oddDoublePointMap] using congrArg (splitProdEquiv n) h0
    have hφeq := sub_eq_zero.mp (congrArg Prod.fst hp0)
    have hρeq := sub_eq_zero.mp (congrArg Prod.snd hp0)
    have hcard_sum : (posBary n z).1.support.card + (negBary n z).1.support.card ≤ 2 * n + 3 := by
      rw [← Finset.card_union_of_disjoint (disjoint_support_posBary_negBary n z)]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hx_card : (posBary n z).1.support.card ≤ n + 1 := by
      by_contra hx
      have hy : (negBary n z).1.support.card ≤ n + 1 := by omega
      exact hx ((skelExcess_eq_zero_iff n _).mp (hρeq.trans ((skelExcess_eq_zero_iff n _).mpr hy)))
    have hy_card : (negBary n z).1.support.card ≤ n + 1 :=
      (skelExcess_eq_zero_iff n _).mp (hρeq.symm.trans ((skelExcess_eq_zero_iff n _).mpr hx_card))
    obtain ⟨x, hx⟩ : posBary n z ∈
        Set.range (realizationMap
          ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton_le n)) := by
      rw [range_realizationMap_skeleton]; exact hx_card
    obtain ⟨y, hy⟩ : negBary n z ∈
        Set.range (realizationMap
          ((⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).skeleton_le n)) := by
      rw [range_realizationMap_skeleton]; exact hy_card
    exact ⟨x, y, hx, hy, by rw [← hExt x, ← hExt y, hx, hy, hφeq]⟩
  · rintro ⟨x, y, hx, hy, hφxy⟩
    have hx_card : (posBary n z).1.support.card ≤ n + 1 := by
      rw [← hx, realizationMap_val]; exact (mem_skeleton.mp (support_mem _ x)).2
    have hy_card : (negBary n z).1.support.card ≤ n + 1 := by
      rw [← hy, realizationMap_val]; exact (mem_skeleton.mp (support_mem _ y)).2
    rw [oddDoublePointMap, ← map_zero (splitProdEquiv n).symm]; congr 1; apply Prod.ext
    · rw [← hx, ← hy, hExt x, hExt y, hφxy, sub_self]; rfl
    · rw [(skelExcess_eq_zero_iff n _).mpr hx_card, (skelExcess_eq_zero_iff n _).mpr hy_card,
        sub_self]; rfl


/-- Membership characterization of `zeroSumHyperplane`. -/
@[simp]
theorem mem_zeroSumHyperplane {n : ℕ} {z : EuclideanSpace ℝ (Fin (2 * n + 3))} :
    z ∈ zeroSumHyperplane n ↔ ∑ i : Fin (2 * n + 3), z.ofLp i = 0 := by
  rfl

/-- Membership characterization of `l1ZeroSphere`. -/
@[simp]
theorem mem_l1ZeroSphere {n : ℕ} {z : zeroSumHyperplane n} :
    z ∈ l1ZeroSphere n ↔ ∑ i : Fin (2 * n + 3), |z.1.ofLp i| = 1 := by
  rfl

/-- Underlying vector of `l1ZeroSphereInv n z`. -/
@[simp]
theorem l1ZeroSphereInv_val (n : ℕ) (z : l1ZeroSphere n) :
    (l1ZeroSphereInv n z).1 = -z.1 := by
  rfl

/-- Definitional unfolding of `oddDoublePointMap`. -/
theorem oddDoublePointMap_def (n : ℕ)
    (φExt : (⊤ : AbstractSimplicialComplex (Fin (2 * n + 3))).Realization →
      EuclideanSpace ℝ (Fin (2 * n)))
    (z : l1ZeroSphere n) :
    oddDoublePointMap n φExt z =
      (splitProdEquiv n).symm
        (φExt (posBary n z) - φExt (negBary n z),
          skelExcess n (posBary n z) - skelExcess n (negBary n z)) := by
  rfl

end LocalChartAndHomotopy

end AlgebraicTopology
