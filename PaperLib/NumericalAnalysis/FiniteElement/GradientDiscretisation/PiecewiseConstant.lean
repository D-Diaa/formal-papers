module

public import PaperLib.NumericalAnalysis.FiniteElement.GradientDiscretisation.DualNorm

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Piecewise-Constant Gradient Discretisations and Concrete Two-Cell Witness

Formalization of piecewise-constant function reconstructions on spatial gradient discretisations
(Droniou–Eymard–Gallouët–Guichard–Herbin, *The Gradient Discretisation Method*, Springer 2018,
Definition 2.1(ii), Equation (2.1), and Definition 2.13) together with a concrete non-degenerate
2-cell witness on $(0, 1) \subset \mathbb{R}^1$:

1. **`PiecewiseConstantGD`**: extends `PaperLib.NumericalAnalysis.GradientDiscretisation` with a
   finite cell index type `Idx`, coordinate isomorphism `coordEquiv : X ≃ₗ[ℝ] (Idx → ℝ)`, pairwise
   disjoint finite-measure measurable cells `cell i ⊆ Θ`, and the a.e. piecewise-constant
   representation $\Pi_{\mathcal{D}} u = \sum_{i} (\mathrm{coord}\,u)_i \mathbf{1}_{\Omega_i}$.
2. **Coordinatewise composition and $L^\infty$ embedding**: `applyFun` commutes with
   `reconstruct` a.e. whenever `g 0 = 0`, yields integral formulas for
   $\langle \Pi_{\mathcal{D}} (g_{\mathcal{D}}(v)), \Pi_{\mathcal{D}} w \rangle_{L^2}$ and
   differences $g_{\mathcal{D}}(v_1) - g_{\mathcal{D}}(v_2)$, and embeds `D.reconstruct u` into
   $L^\infty(\Theta)$ (`reconstructInf`).
3. **Concrete 2-cell witness (`unitIntervalTwoCellGD`)**: an explicit piecewise-constant gradient
   discretisation on $\Theta = (0, 1) \subset \mathbb{R}^1$ with `X = Fin 2 → ℝ` (`finrank = 2`),
   two half-interval cells $(0, 1/2)$ and $(1/2, 1)$, strictly positive discrete Poincaré constant
   $C_{\mathcal{D}} > 0$, and nontrivial discrete dual norm.

## Main definitions

- `PaperLib.NumericalAnalysis.GradientDiscretisation.PiecewiseConstantGD`,
  `PiecewiseConstantGD.applyFun`, `PiecewiseConstantGD.reconstructInf`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.unitIntervalDom`, `unitIntervalTwoCellGD`

## Main results

- `PaperLib.NumericalAnalysis.GradientDiscretisation.PiecewiseConstantGD.coordEquiv_applyFun`,
  `applyFun_zero_of_map_zero`, `applyFun_id`, `applyFun_comp`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.PiecewiseConstantGD.memLp_top_reconstruct`,
  `reconstructInf_coe_ae_eq`
- `PiecewiseConstantGD.reconstruct_applyFun_ae_eq`, `inner_reconstruct_applyFun`,
  `reconstruct_sub_applyFun_ae_eq`, `inner_reconstruct_sub_applyFun`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.nontrivial_unitIntervalTwoCellGD`,
  `finrank_unitIntervalTwoCellGD`, `poincareConst_unitIntervalTwoCellGD_pos`,
  `dualNorm_unitIntervalTwoCellGD_pos`

## References

- Jérôme Droniou, Robert Eymard, Thierry Gallouët, Cindy Guichard, and Raphaèle Herbin,
  *The Gradient Discretisation Method*, Springer, 2018. DOI `10.1007/978-3-319-79042-8`.
- Robert Eymard, Thierry Gallouët, and Raphaèle Herbin, *Finite volume methods*, in *Handbook of
  Numerical Analysis*, Vol. VII, Elsevier, 2000. DOI `10.1016/s1570-8659(00)07005-8`.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.NumericalAnalysis.GradientDiscretisation

/-! ### 1. Piecewise-Constant Gradient Discretisation Structure -/

/-- A spatial gradient discretisation with piecewise-constant function reconstruction on a finite
family of pairwise disjoint finite-measure measurable cells inside `Θ`. -/
structure PiecewiseConstantGD.{u, v} (d : ℕ) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    extends GradientDiscretisation.{u} d Θ where
  /-- Finite index type for mesh cells. -/
  Idx : Type v
  /-- Fintype instance on cell indices. -/
  [fintypeIdx : Fintype Idx]
  /-- Linear identification between discrete unknowns `X` and cell coefficients `Idx → ℝ`. -/
  coordEquiv : X ≃ₗ[ℝ] (Idx → ℝ)
  /-- Disjoint spatial cells partitioning (part of) `Θ`. -/
  cell : Idx → Set (EuclideanSpace ℝ (Fin d))
  /-- Every cell lies inside `Θ`. -/
  cell_subset : ∀ i, cell i ⊆ Θ
  /-- Every cell is Borel measurable. -/
  cell_measurable : ∀ i, MeasurableSet (cell i)
  /-- Every cell has finite Lebesgue measure. -/
  cell_finiteMeasure : ∀ i, volume (cell i) ≠ ⊤
  /-- Cells are pairwise disjoint. -/
  cell_pairwiseDisjoint : Pairwise (Disjoint on cell)
  /-- A.e. piecewise-constant expansion of `reconstruct u` on `Θ`. -/
  reconstruct_ae_eq : ∀ u : X,
    (reconstruct u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Θ]
      fun x ↦ ∑ i : Idx, (cell i).indicator (fun _ ↦ coordEquiv u i) x

attribute [instance] PiecewiseConstantGD.fintypeIdx

namespace PiecewiseConstantGD

section API

variable {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} (D : PiecewiseConstantGD d Θ)

/-- Coordinatewise application of a scalar function `g : ℝ → ℝ` to a discrete vector `v : D.X`. -/
def applyFun (g : ℝ → ℝ) (v : D.X) : D.X :=
  D.coordEquiv.symm (fun i ↦ g (D.coordEquiv v i))

/-- Definitional unfolding of `PiecewiseConstantGD.applyFun`. -/
theorem applyFun_def (g : ℝ → ℝ) (v : D.X) :
    D.applyFun g v = D.coordEquiv.symm (fun i ↦ g (D.coordEquiv v i)) := by rfl

/-- Coordinate extraction after `D.applyFun`:
`D.coordEquiv (D.applyFun g v) i = g (D.coordEquiv v i)`. -/
@[simp, grind =]
theorem coordEquiv_applyFun (g : ℝ → ℝ) (v : D.X) (i : D.Idx) :
    D.coordEquiv (D.applyFun g v) i = g (D.coordEquiv v i) := by
  rw [applyFun_def, D.coordEquiv.apply_symm_apply]

/-- `D.applyFun g 0 = 0` whenever `g 0 = 0`. -/
@[simp, grind =]
theorem applyFun_zero_of_map_zero {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    D.applyFun g 0 = 0 := by
  apply D.coordEquiv.injective
  ext i
  simp [hg0]

/-- `D.applyFun id v = v`. -/
@[simp, grind =]
theorem applyFun_id (v : D.X) : D.applyFun id v = v := by
  apply D.coordEquiv.injective
  ext i
  simp

/-- Functoriality `D.applyFun (g₂ ∘ g₁) v = D.applyFun g₂ (D.applyFun g₁ v)`. -/
theorem applyFun_comp (g₁ g₂ : ℝ → ℝ) (v : D.X) :
    D.applyFun (g₂ ∘ g₁) v = D.applyFun g₂ (D.applyFun g₁ v) := by
  apply D.coordEquiv.injective
  ext i
  simp

/-- Every piecewise-constant reconstruction `D.reconstruct u` belongs to $L^\infty(\Theta)$. -/
theorem memLp_top_reconstruct (u : D.X) :
    MemLp (D.reconstruct u) ⊤ (volume.restrict Θ) := by
  let C : ℝ := ∑ i : D.Idx, |D.coordEquiv u i|
  refine memLp_top_of_bound (Lp.aestronglyMeasurable _) C ?_
  filter_upwards [D.reconstruct_ae_eq u] with x hx
  rw [hx, Real.norm_eq_abs]
  calc
    |∑ i : D.Idx, (D.cell i).indicator (fun _ ↦ D.coordEquiv u i) x|
        ≤ ∑ i : D.Idx, |(D.cell i).indicator (fun _ ↦ D.coordEquiv u i) x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : D.Idx, |D.coordEquiv u i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hxi : x ∈ D.cell i
        · simp [hxi]
        · simp [hxi]

/-- Canonical $L^\infty(\Theta)$ embedding of `D.reconstruct : D.X →ₗ[ℝ] L²(Θ)`. -/
def reconstructInf : D.X →ₗ[ℝ] Lp ℝ ⊤ (volume.restrict Θ) where
  toFun u := (D.memLp_top_reconstruct u).toLp (D.reconstruct u)
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [(D.memLp_top_reconstruct (u + v)).coeFn_toLp,
      Lp.coeFn_add ((D.memLp_top_reconstruct u).toLp (D.reconstruct u))
        ((D.memLp_top_reconstruct v).toLp (D.reconstruct v)),
      (D.memLp_top_reconstruct u).coeFn_toLp, (D.memLp_top_reconstruct v).coeFn_toLp,
      Lp.coeFn_add (D.reconstruct u) (D.reconstruct v)] with x h1 h2 h3 h4 h5
    rw [h1, map_add, h5, Pi.add_apply, h2, Pi.add_apply, h3, h4]
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [(D.memLp_top_reconstruct (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((D.memLp_top_reconstruct u).toLp (D.reconstruct u)),
      (D.memLp_top_reconstruct u).coeFn_toLp,
      Lp.coeFn_smul c (D.reconstruct u)] with x h1 h2 h3 h4
    rw [h1, map_smul, h4, Pi.smul_apply, RingHom.id_apply, h2, Pi.smul_apply, h3]

/-- A.e. agreement between `D.reconstructInf u` and `D.reconstruct u` on `Θ`. -/
theorem reconstructInf_coe_ae_eq (u : D.X) :
    (D.reconstructInf u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Θ]
      (D.reconstruct u : EuclideanSpace ℝ (Fin d) → ℝ) :=
  (D.memLp_top_reconstruct u).coeFn_toLp

/-- **Composition commutation**: for `g : ℝ → ℝ` with `g 0 = 0`, `D.reconstruct (D.applyFun g v)`
agrees a.e. on `Θ` with `x ↦ g (D.reconstruct v x)`. -/
theorem reconstruct_applyFun_ae_eq {g : ℝ → ℝ} (hg0 : g 0 = 0) (v : D.X) :
    (D.reconstruct (D.applyFun g v) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Θ]
      fun x ↦ g ((D.reconstruct v : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
  classical
  filter_upwards [D.reconstruct_ae_eq (D.applyFun g v), D.reconstruct_ae_eq v] with x hx1 hx2
  rw [hx1, hx2]
  by_cases hmem : ∃ i : D.Idx, x ∈ D.cell i
  · obtain ⟨i, hi⟩ := hmem
    have hsum1 : ∑ j : D.Idx, (D.cell j).indicator (fun _ ↦ D.coordEquiv (D.applyFun g v) j) x =
        g (D.coordEquiv v i) := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        have hnot : x ∉ D.cell j := fun hj ↦ (D.cell_pairwiseDisjoint hji).le_bot ⟨hj, hi⟩
        simp [hnot]
      · intro hmem_i
        exact absurd (Finset.mem_univ i) hmem_i
    have hsum2 : ∑ j : D.Idx, (D.cell j).indicator (fun _ ↦ D.coordEquiv v j) x =
        D.coordEquiv v i := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        have hnot : x ∉ D.cell j := fun hj ↦ (D.cell_pairwiseDisjoint hji).le_bot ⟨hj, hi⟩
        simp [hnot]
      · intro hmem_i
        exact absurd (Finset.mem_univ i) hmem_i
    rw [hsum1, hsum2]
  · push Not at hmem
    have hsum1 : ∑ j : D.Idx, (D.cell j).indicator (fun _ ↦ D.coordEquiv (D.applyFun g v) j) x =
        0 := Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hmem j) _
    have hsum2 : ∑ j : D.Idx, (D.cell j).indicator (fun _ ↦ D.coordEquiv v j) x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hmem j) _
    rw [hsum1, hsum2, hg0]

/-- $L^2(\Theta)$ inner product identity for coordinatewise nonlinear composition:
`⟪D.reconstruct (D.applyFun g v), D.reconstruct w⟫_ℝ =
∫ x in Θ, g (D.reconstruct v x) * D.reconstruct w x`. -/
theorem inner_reconstruct_applyFun {g : ℝ → ℝ} (hg0 : g 0 = 0) (v w : D.X) :
    ⟪D.reconstruct (D.applyFun g v), D.reconstruct w⟫_ℝ =
      ∫ x in Θ, g ((D.reconstruct v : EuclideanSpace ℝ (Fin d) → ℝ) x) *
        (D.reconstruct w : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [D.reconstruct_applyFun_ae_eq hg0 v] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- A.e. identity on `Θ` for differences of coordinatewise compositions:
`D.reconstruct (D.applyFun g v₁ - D.applyFun g v₂)` agrees a.e. with
`x ↦ g (D.reconstruct v₁ x) - g (D.reconstruct v₂ x)`. -/
theorem reconstruct_sub_applyFun_ae_eq {g : ℝ → ℝ} (hg0 : g 0 = 0) (v₁ v₂ : D.X) :
    (D.reconstruct (D.applyFun g v₁ - D.applyFun g v₂) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict Θ]
        fun x ↦ g ((D.reconstruct v₁ : EuclideanSpace ℝ (Fin d) → ℝ) x) -
          g ((D.reconstruct v₂ : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (D.reconstruct (D.applyFun g v₁))
    (D.reconstruct (D.applyFun g v₂)), D.reconstruct_applyFun_ae_eq hg0 v₁,
    D.reconstruct_applyFun_ae_eq hg0 v₂] with x hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2]

/-- $L^2(\Theta)$ inner product identity for differences of coordinatewise nonlinear compositions:
`⟪D.reconstruct (D.applyFun g v₁ - D.applyFun g v₂), D.reconstruct w⟫_ℝ =
∫ x in Θ, (g (D.reconstruct v₁ x) - g (D.reconstruct v₂ x)) * D.reconstruct w x`. -/
theorem inner_reconstruct_sub_applyFun {g : ℝ → ℝ} (hg0 : g 0 = 0) (v₁ v₂ w : D.X) :
    ⟪D.reconstruct (D.applyFun g v₁ - D.applyFun g v₂), D.reconstruct w⟫_ℝ =
      ∫ x in Θ, (g ((D.reconstruct v₁ : EuclideanSpace ℝ (Fin d) → ℝ) x) -
        g ((D.reconstruct v₂ : EuclideanSpace ℝ (Fin d) → ℝ) x)) *
          (D.reconstruct w : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [D.reconstruct_sub_applyFun_ae_eq hg0 v₁ v₂] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

end API

end PiecewiseConstantGD

/-! ### 2. Concrete Non-Degenerate Two-Cell Witness on `(0, 1)` -/

section TwoCellWitness

/-- Open unit interval `(0, 1)` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalDom : Set (EuclideanSpace ℝ (Fin 1)) :=
  { x | 0 < x 0 ∧ x 0 < 1 }

/-- Two-cell partition of `(0, 1) ⊂ ℝ¹`: cell `0` is `(0, 1/2)` and cell `1` is `(1/2, 1)`. -/
def unitIntervalCell (i : Fin 2) : Set (EuclideanSpace ℝ (Fin 1)) :=
  if i = 0 then { x | 0 < x 0 ∧ x 0 < 1 / 2 } else { x | 1 / 2 < x 0 ∧ x 0 < 1 }

/-- Every cell `unitIntervalCell i` is contained in `unitIntervalDom`. -/
theorem unitIntervalCell_subset (i : Fin 2) : unitIntervalCell i ⊆ unitIntervalDom := by
  fin_cases i
  · intro x hx
    exact ⟨hx.1, lt_trans hx.2 (by norm_num)⟩
  · intro x hx
    exact ⟨lt_trans (by norm_num) hx.1, hx.2⟩

/-- Every cell `unitIntervalCell i` is Borel measurable. -/
theorem unitIntervalCell_measurable (i : Fin 2) : MeasurableSet (unitIntervalCell i) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  fin_cases i
  · change MeasurableSet ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Ioo 0 (1 / 2))
    exact measurableSet_Ioo.preimage hcont.measurable
  · change MeasurableSet ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Ioo (1 / 2) 1)
    exact measurableSet_Ioo.preimage hcont.measurable

/-- Each cell `unitIntervalCell i` has Lebesgue measure `1 / 2`. -/
theorem unitIntervalCell_volume (i : Fin 2) :
    volume (unitIntervalCell i) = ENNReal.ofReal (1 / 2) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  fin_cases i
  · change volume (unitIntervalCell 0) = ENNReal.ofReal (1 / 2)
    have hpre : unitIntervalCell 0 = e ⁻¹' Set.Ioo 0 (1 / 2) := by ext x; rfl
    rw [hpre, he.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
    norm_num
  · change volume (unitIntervalCell 1) = ENNReal.ofReal (1 / 2)
    have hpre : unitIntervalCell 1 = e ⁻¹' Set.Ioo (1 / 2) 1 := by ext x; rfl
    rw [hpre, he.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
    norm_num

/-- Each cell `unitIntervalCell i` has finite Lebesgue measure. -/
theorem unitIntervalCell_measure_ne_top (i : Fin 2) : volume (unitIntervalCell i) ≠ ⊤ := by
  rw [unitIntervalCell_volume]
  exact ENNReal.ofReal_ne_top

private lemma unitIntervalCell_restrict_pos (i : Fin 2) :
    0 < (volume.restrict unitIntervalDom) (unitIntervalCell i) := by
  rw [Measure.restrict_apply (unitIntervalCell_measurable i),
    inter_eq_left.mpr (unitIntervalCell_subset i), unitIntervalCell_volume]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

/-- The two cells `unitIntervalCell 0` and `unitIntervalCell 1` are disjoint. -/
theorem unitIntervalCell_pairwiseDisjoint : Pairwise (Disjoint on unitIntervalCell) := by
  intro i j hij
  change Disjoint (unitIntervalCell i) (unitIntervalCell j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact absurd (lt_trans hxj.1 hxi.2) (lt_irrefl _)
  · exact absurd (lt_trans hxi.1 hxj.2) (lt_irrefl _)
  · exact hij rfl

private lemma exists_mem_of_ae_zero {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} {s : Set (EuclideanSpace ℝ (Fin 1))}
    (hs : 0 < μ s) {f : EuclideanSpace ℝ (Fin 1) → E} (hf : f =ᵐ[μ] 0) :
    ∃ x ∈ s, f x = 0 := by
  by_contra hnot
  push Not at hnot
  have hsub : s ⊆ { x | f x ≠ 0 } := hnot
  have hzero : μ { x | f x ≠ 0 } = 0 := ae_iff.mp hf
  exact absurd (lt_of_lt_of_le hs ((measure_mono hsub).trans hzero.le)) (lt_irrefl _)

/-- Standard unit basis vector in `EuclideanSpace ℝ (Fin 1)`. -/
def unitVecOne : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)

private lemma unitVecOne_ne_zero : unitVecOne ≠ 0 := by
  intro h
  have h0 : unitVecOne 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := by rw [h]
  change (1 : ℝ) = 0 at h0
  norm_num at h0

/-- Pointwise piecewise-constant scalar reconstruction for the 2-cell unit interval witness. -/
def unitIntervalReconstructFun (u : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ∑ i : Fin 2, (unitIntervalCell i).indicator (fun _ ↦ u i) x

/-- Pointwise piecewise-constant discrete gradient for the 2-cell unit interval witness. -/
def unitIntervalGradFun (u : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (unitIntervalCell 0).indicator (fun _ ↦ (2 * u 0) • unitVecOne) x +
    (unitIntervalCell 1).indicator (fun _ ↦ (2 * (u 1 - u 0)) • unitVecOne) x

/-- Square-integrability of `unitIntervalReconstructFun u` on `unitIntervalDom`. -/
theorem memLp_unitIntervalReconstructFun (u : Fin 2 → ℝ) :
    MemLp (unitIntervalReconstructFun u) 2 (volume.restrict unitIntervalDom) := by
  have hcell : ∀ i : Fin 2,
      MemLp ((unitIntervalCell i).indicator (fun _ ↦ u i)) 2 (volume.restrict unitIntervalDom) :=
    fun i ↦ memLp_indicator_const 2 (unitIntervalCell_measurable i).nullMeasurableSet (u i)
      (Or.inr (by
        rw [Measure.restrict_apply (unitIntervalCell_measurable i),
          inter_eq_left.mpr (unitIntervalCell_subset i)]
        exact unitIntervalCell_measure_ne_top i))
  have hsum : unitIntervalReconstructFun u =
      (unitIntervalCell 0).indicator (fun _ ↦ u 0) +
        (unitIntervalCell 1).indicator (fun _ ↦ u 1) := by
    ext x
    simp [unitIntervalReconstructFun, Fin.sum_univ_two]
  rw [hsum]
  exact (hcell 0).add (hcell 1)

/-- Square-integrability of `unitIntervalGradFun u` on `unitIntervalDom`. -/
theorem memLp_unitIntervalGradFun (u : Fin 2 → ℝ) :
    MemLp (unitIntervalGradFun u) 2 (volume.restrict unitIntervalDom) := by
  have h0 : MemLp ((unitIntervalCell 0).indicator (fun _ ↦ (2 * u 0) • unitVecOne))
      2 (volume.restrict unitIntervalDom) :=
    memLp_indicator_const 2 (unitIntervalCell_measurable 0).nullMeasurableSet _
      (Or.inr (by
        rw [Measure.restrict_apply (unitIntervalCell_measurable 0),
          inter_eq_left.mpr (unitIntervalCell_subset 0)]
        exact unitIntervalCell_measure_ne_top 0))
  have h1 : MemLp ((unitIntervalCell 1).indicator (fun _ ↦ (2 * (u 1 - u 0)) • unitVecOne))
      2 (volume.restrict unitIntervalDom) :=
    memLp_indicator_const 2 (unitIntervalCell_measurable 1).nullMeasurableSet _
      (Or.inr (by
        rw [Measure.restrict_apply (unitIntervalCell_measurable 1),
          inter_eq_left.mpr (unitIntervalCell_subset 1)]
        exact unitIntervalCell_measure_ne_top 1))
  exact h0.add h1

/-- Linear reconstruction operator for the 2-cell unit interval discretisation. -/
def unitIntervalReconstructLM :
    (Fin 2 → ℝ) →ₗ[ℝ] Lp ℝ 2 (volume.restrict unitIntervalDom) where
  toFun u := (memLp_unitIntervalReconstructFun u).toLp (unitIntervalReconstructFun u)
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [(memLp_unitIntervalReconstructFun (u + v)).coeFn_toLp,
      Lp.coeFn_add ((memLp_unitIntervalReconstructFun u).toLp (unitIntervalReconstructFun u))
        ((memLp_unitIntervalReconstructFun v).toLp (unitIntervalReconstructFun v)),
      (memLp_unitIntervalReconstructFun u).coeFn_toLp,
      (memLp_unitIntervalReconstructFun v).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    simp only [unitIntervalReconstructFun, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : x ∈ unitIntervalCell i <;> simp [hx]
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [(memLp_unitIntervalReconstructFun (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_unitIntervalReconstructFun u).toLp (unitIntervalReconstructFun u)),
      (memLp_unitIntervalReconstructFun u).coeFn_toLp] with x h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
    simp only [unitIntervalReconstructFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : x ∈ unitIntervalCell i <;> simp [hx]

/-- Linear discrete gradient operator for the 2-cell unit interval discretisation. -/
def unitIntervalGradLM :
    (Fin 2 → ℝ) →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict unitIntervalDom) where
  toFun u := (memLp_unitIntervalGradFun u).toLp (unitIntervalGradFun u)
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [(memLp_unitIntervalGradFun (u + v)).coeFn_toLp,
      Lp.coeFn_add ((memLp_unitIntervalGradFun u).toLp (unitIntervalGradFun u))
        ((memLp_unitIntervalGradFun v).toLp (unitIntervalGradFun v)),
      (memLp_unitIntervalGradFun u).coeFn_toLp,
      (memLp_unitIntervalGradFun v).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    simp only [unitIntervalGradFun, Pi.add_apply]
    by_cases hx0 : x ∈ unitIntervalCell 0 <;> by_cases hx1 : x ∈ unitIntervalCell 1
    · exact False.elim
        ((unitIntervalCell_pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)).le_bot ⟨hx0, hx1⟩)
    · simp only [hx0, hx1, indicator_of_mem, indicator_of_notMem, not_false_eq_true, add_zero,
        ← add_smul]
      congr 1
      ring
    · simp only [hx0, hx1, indicator_of_mem, indicator_of_notMem, not_false_eq_true, zero_add,
        ← add_smul]
      congr 1
      ring
    · simp [hx0, hx1]
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [(memLp_unitIntervalGradFun (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_unitIntervalGradFun u).toLp (unitIntervalGradFun u)),
      (memLp_unitIntervalGradFun u).coeFn_toLp] with x h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    simp only [unitIntervalGradFun, Pi.smul_apply]
    by_cases hx0 : x ∈ unitIntervalCell 0 <;> by_cases hx1 : x ∈ unitIntervalCell 1
    · exact False.elim
        ((unitIntervalCell_pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)).le_bot ⟨hx0, hx1⟩)
    · simp only [hx0, hx1, indicator_of_mem, indicator_of_notMem, not_false_eq_true, add_zero,
        smul_smul]
      congr 1
      ring
    · simp only [hx0, hx1, indicator_of_mem, indicator_of_notMem, not_false_eq_true, zero_add,
        smul_smul]
      congr 1
      ring
    · simp [hx0, hx1]

/-- Injectivity of `unitIntervalGradLM`. -/
theorem unitIntervalGradLM_injective : Function.Injective unitIntervalGradLM := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hae : unitIntervalGradFun u =ᵐ[volume.restrict unitIntervalDom] 0 := by
    filter_upwards [(memLp_unitIntervalGradFun u).coeFn_toLp,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict unitIntervalDom)] with x h1 h2
    have hval : ((memLp_unitIntervalGradFun u).toLp (unitIntervalGradFun u) :
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x =
        (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict unitIntervalDom)) x := by
      change (unitIntervalGradLM u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x =
        (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict unitIntervalDom)) x
      rw [hu]
    exact h1.symm.trans (hval.trans h2)
  obtain ⟨x0, hx0, hgx0⟩ := exists_mem_of_ae_zero (unitIntervalCell_restrict_pos 0) hae
  have hx0_not1 : x0 ∉ unitIntervalCell 1 :=
    fun hx1 ↦ (unitIntervalCell_pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)).le_bot ⟨hx0, hx1⟩
  have hu0_smul : (2 * u 0) • unitVecOne = 0 := by
    simpa [unitIntervalGradFun, hx0, hx0_not1] using hgx0
  have hu0 : u 0 = 0 := by
    have hmul := (smul_eq_zero.mp hu0_smul).resolve_right unitVecOne_ne_zero
    linarith
  obtain ⟨x1, hx1, hgx1⟩ := exists_mem_of_ae_zero (unitIntervalCell_restrict_pos 1) hae
  have hx1_not0 : x1 ∉ unitIntervalCell 0 :=
    fun hx0' ↦ (unitIntervalCell_pairwiseDisjoint (by decide : (1 : Fin 2) ≠ 0)).le_bot ⟨hx1, hx0'⟩
  have hu1_smul : (2 * (u 1 - u 0)) • unitVecOne = 0 := by
    simpa [unitIntervalGradFun, hx1, hx1_not0] using hgx1
  have hu1 : u 1 = 0 := by
    have hmul := (smul_eq_zero.mp hu1_smul).resolve_right unitVecOne_ne_zero
    linarith
  ext i
  fin_cases i <;> assumption

/-- Concrete non-degenerate 2-cell piecewise-constant gradient discretisation on
`unitIntervalDom = (0, 1) ⊂ ℝ¹`, with `X = Fin 2 → ℝ`, cells `(0, 1/2)` and `(1/2, 1)`, and
homogeneous Dirichlet left-endpoint gradient scaling. -/
def unitIntervalTwoCellGD : PiecewiseConstantGD 1 unitIntervalDom where
  X := Fin 2 → ℝ
  reconstruct := unitIntervalReconstructLM
  grad := unitIntervalGradLM
  grad_injective := unitIntervalGradLM_injective
  Idx := Fin 2
  coordEquiv := LinearEquiv.refl ℝ (Fin 2 → ℝ)
  cell := unitIntervalCell
  cell_subset := unitIntervalCell_subset
  cell_measurable := unitIntervalCell_measurable
  cell_finiteMeasure := unitIntervalCell_measure_ne_top
  cell_pairwiseDisjoint := unitIntervalCell_pairwiseDisjoint
  reconstruct_ae_eq u := (memLp_unitIntervalReconstructFun u).coeFn_toLp

/-- `unitIntervalTwoCellGD.X` is nontrivial. -/
theorem nontrivial_unitIntervalTwoCellGD : Nontrivial unitIntervalTwoCellGD.X := by
  change Nontrivial (Fin 2 → ℝ)
  infer_instance

/-- `unitIntervalTwoCellGD.X` has real dimension `2`. -/
theorem finrank_unitIntervalTwoCellGD : Module.finrank ℝ unitIntervalTwoCellGD.X = 2 := by
  change Module.finrank ℝ (Fin 2 → ℝ) = 2
  simp

private lemma unitIntervalTwoCellGD_reconstruct_ones_ne_zero :
    unitIntervalTwoCellGD.reconstruct (fun _ ↦ 1) ≠ 0 := by
  intro hzero
  have hae : unitIntervalReconstructFun (fun _ ↦ 1) =ᵐ[volume.restrict unitIntervalDom] 0 := by
    filter_upwards [(memLp_unitIntervalReconstructFun (fun _ ↦ 1)).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (volume.restrict unitIntervalDom)] with x h1 h2
    have hval : ((memLp_unitIntervalReconstructFun (fun _ ↦ 1)).toLp
        (unitIntervalReconstructFun (fun _ ↦ 1)) : EuclideanSpace ℝ (Fin 1) → ℝ) x =
        (0 : Lp ℝ 2 (volume.restrict unitIntervalDom)) x := by
      change (unitIntervalReconstructLM (fun _ ↦ 1) : EuclideanSpace ℝ (Fin 1) → ℝ) x =
        (0 : Lp ℝ 2 (volume.restrict unitIntervalDom)) x
      rw [show unitIntervalReconstructLM (fun _ ↦ 1) = 0 from hzero]
    exact h1.symm.trans (hval.trans h2)
  obtain ⟨x, hx0, hrx⟩ := exists_mem_of_ae_zero (unitIntervalCell_restrict_pos 0) hae
  have hx0_not1 : x ∉ unitIntervalCell 1 :=
    fun hx1 ↦ (unitIntervalCell_pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)).le_bot ⟨hx0, hx1⟩
  have h1 : unitIntervalReconstructFun (fun _ ↦ 1) x = 1 := by
    simp [unitIntervalReconstructFun, Fin.sum_univ_two, hx0, hx0_not1]
  linarith

/-- Strict positivity of the discrete Poincaré constant for `unitIntervalTwoCellGD`. -/
theorem poincareConst_unitIntervalTwoCellGD_pos : 0 < unitIntervalTwoCellGD.poincareConst :=
  unitIntervalTwoCellGD.toGradientDiscretisation.poincareConst_pos_of_reconstruct_ne_zero
    ⟨fun _ ↦ 1, unitIntervalTwoCellGD_reconstruct_ones_ne_zero⟩

/-- Existence of a discrete unknown whose reconstruction has strictly positive discrete dual norm
for `unitIntervalTwoCellGD`. -/
theorem dualNorm_unitIntervalTwoCellGD_pos :
    ∃ v : unitIntervalTwoCellGD.X,
      0 < unitIntervalTwoCellGD.dualNorm (unitIntervalTwoCellGD.reconstruct v) :=
  ⟨fun _ ↦ 1,
    (unitIntervalTwoCellGD.toGradientDiscretisation.dualNorm_reconstruct_pos_iff _).mpr
      unitIntervalTwoCellGD_reconstruct_ones_ne_zero⟩

end TwoCellWitness

end PaperLib.NumericalAnalysis.GradientDiscretisation
