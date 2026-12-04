module

public import PaperLib.Analysis.StokesOseenExterior.BoxIntegralRepresentation
public import PaperLib.Analysis.StokesOseenExterior.DyadicBoxPaley

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Marcinkiewicz $L^q(\mathbb{R}^d)$ Fourier Multiplier Theorem

This module proves the $d$-dimensional Marcinkiewicz Fourier multiplier theorem
(`TauCeti.PDE.marcinkiewicz_multiplier_proved`), i.e. the $\beta = 0$ case of
`TauCeti.PDE.lizorkin_fourier_multiplier`:

1. **Dyadic box weights and Minkowski square-function estimate**: on every sharp dyadic box
   $R_\alpha$, the FTC weights from `BoxIntegralRepresentation` are uniformly bounded by $B$.
   Representing each truncated multiplier as an explicit jointly strongly measurable inverse
   Fourier integral allows applying Minkowski's integral inequality
   (`TauCeti.lintegral_Lp_lintegral_le`) in both $\ell^2(A)$ and $L^q(\mathbb{R}^d)$, followed by
   iterated coordinate vector-valued half-line projection bounds
   (`exists_eLpNorm_vector_halfLineProjCoord_le`).
2. **Marcinkiewicz multiplier theorem**: combining the square-function bound with the forward and
   reverse $d$-dimensional sharp dyadic Littlewood–Paley inequalities from `DyadicBoxPaley` yields
   `IsEuclideanLpMultiplier d q q (C * B) m` for every $q \in (1, \infty)$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform NNReal SchwartzMap

/-! ### Dyadic Box Weights, Truncated Multipliers, and Minkowski Square-Function Bound -/

section MarcinkiewiczSquareBound

private def dyadicLower (ι : ℤ × Bool) : ℝ :=
  if ι.2 then (2 : ℝ) ^ ι.1 else -((2 : ℝ) ^ (ι.1 + 1))

private def dyadicUpper (ι : ℤ × Bool) : ℝ :=
  if ι.2 then (2 : ℝ) ^ (ι.1 + 1) else -((2 : ℝ) ^ ι.1)

private lemma dyadicUpper_sub_dyadicLower (ι : ℤ × Bool) :
    dyadicUpper ι - dyadicLower ι = (2 : ℝ) ^ ι.1 := by
  rcases ι with ⟨k, _ | _⟩ <;>
    simp [dyadicUpper, dyadicLower, zpow_add_one₀ (two_ne_zero (α := ℝ))] <;> ring

private lemma dyadicLower_lt_dyadicUpper (ι : ℤ × Bool) : dyadicLower ι < dyadicUpper ι := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ι.1 := zpow_pos two_pos _
  linarith [dyadicUpper_sub_dyadicLower ι]

private lemma dyadicInterval1D_subset_Icc (ι : ℤ × Bool) :
    dyadicInterval1D ι ⊆ Set.Icc (dyadicLower ι) (dyadicUpper ι) := by
  rcases ι with ⟨k, _ | _⟩
  · simp only [dyadicInterval1D_false, dyadicLower, dyadicUpper, Bool.false_eq_true, ↓reduceIte]
    exact Set.Ico_subset_Icc_self
  · simp only [dyadicInterval1D_true, dyadicLower, dyadicUpper, ↓reduceIte]
    exact Set.Ioc_subset_Icc_self

private lemma dyadicWidth_le_abs_of_mem_Icc (ι : ℤ × Bool) {t : ℝ}
    (ht : t ∈ Set.Icc (dyadicLower ι) (dyadicUpper ι)) :
    dyadicUpper ι - dyadicLower ι ≤ |t| := by
  rw [dyadicUpper_sub_dyadicLower]
  rcases ι with ⟨k, _ | _⟩
  · simp only [dyadicLower, dyadicUpper, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] at ht
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos _
    rw [abs_of_neg (by linarith)]
    linarith
  · simp only [dyadicLower, dyadicUpper, ↓reduceIte, Set.mem_Icc] at ht
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos _
    rw [abs_of_pos (by linarith)]
    exact ht.1

private lemma closedBox_dyadic_subset_nonZeroCoordSet {d : ℕ} (α : Fin d → ℤ × Bool) :
    closedBox (fun j ↦ dyadicLower (α j)) (fun j ↦ dyadicUpper (α j)) ⊆ nonZeroCoordSet d := by
  intro ξ hξ
  rw [mem_nonZeroCoordSet]
  intro j
  have hle := dyadicWidth_le_abs_of_mem_Icc (α j) (mem_closedBox.1 hξ j)
  rw [dyadicUpper_sub_dyadicLower] at hle
  have hpos : (0 : ℝ) < |ξ j| := lt_of_lt_of_le (zpow_pos two_pos _) hle
  exact abs_pos.1 hpos

private lemma dyadicBox_subset_closedBox {d : ℕ} (α : Fin d → ℤ × Bool) :
    dyadicBox α ⊆ closedBox (fun j ↦ dyadicLower (α j)) (fun j ↦ dyadicUpper (α j)) := by
  intro ξ hξ
  rw [mem_closedBox]
  intro j
  exact dyadicInterval1D_subset_Icc (α j) (mem_dyadicBox.1 hξ j)

private def dyadicCorner {d : ℕ} (α : Fin d → ℤ × Bool) (S : Finset (Fin d))
    (u : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  cornerPt (fun j ↦ dyadicLower (α j)) (fun j ↦ dyadicUpper (α j)) S u

private def dyadicWeight {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin d → ℤ × Bool) (S : Finset (Fin d)) (u : Fin d → ℝ) : ℂ :=
  (∏ j ∈ S, ((dyadicUpper (α j) - dyadicLower (α j) : ℝ) : ℂ)) *
    complexMultiIndexPartialDeriv (indMultiIndex S) m (dyadicCorner α S u)

private lemma norm_dyadicWeight_le {d : ℕ} {B : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : SatisfiesLizorkinSymbolBound d 0 B m) (α : Fin d → ℤ × Bool) (S : Finset (Fin d))
    {u : Fin d → ℝ} (hu : u ∈ unitCube d) :
    ‖dyadicWeight m α S u‖ ≤ B := by
  obtain ⟨_, _, _, _, _, hbd_all⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  have hbox : dyadicCorner α S u ∈
      closedBox (fun j ↦ dyadicLower (α j)) (fun j ↦ dyadicUpper (α j)) :=
    cornerPt_mem_closedBox (fun j ↦ (dyadicLower_lt_dyadicUpper (α j)).le) S hu
  have hnz : dyadicCorner α S u ∈ nonZeroCoordSet d :=
    closedBox_dyadic_subset_nonZeroCoordSet α hbox
  have hbd := hbd_all (indMultiIndex S) (isBinaryMultiIndex_indMultiIndex S)
    (dyadicCorner α S u) hnz
  have hprod_le :
      (∏ j ∈ S, (dyadicUpper (α j) - dyadicLower (α j))) ≤
        ∏ j : Fin d, |dyadicCorner α S u j| ^ ((0 : ℝ) + (indMultiIndex S j : ℝ)) := by
    have hrhs : (∏ j : Fin d, |dyadicCorner α S u j| ^ ((0 : ℝ) + (indMultiIndex S j : ℝ))) =
        ∏ j ∈ S, |dyadicCorner α S u j| := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [hj]
      · intro j _ hj
        simp [hj]
    rw [hrhs]
    gcongr
    · intro j _
      exact (sub_pos.2 (dyadicLower_lt_dyadicUpper (α j))).le
    · exact dyadicWidth_le_abs_of_mem_Icc (α _) (mem_closedBox.1 hbox _)
  have hnorm_w : ‖dyadicWeight m α S u‖ =
      (∏ j ∈ S, (dyadicUpper (α j) - dyadicLower (α j))) *
        ‖complexMultiIndexPartialDeriv (indMultiIndex S) m (dyadicCorner α S u)‖ := by
    rw [dyadicWeight, norm_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 (dyadicLower_lt_dyadicUpper _))]
  rw [hnorm_w]
  exact (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)).trans hbd

private lemma continuousOn_dyadicWeight {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : ContDiffOn ℝ (d : ℕ) m (nonZeroCoordSet d))
    (α : Fin d → ℤ × Bool) (S : Finset (Fin d)) :
    ContinuousOn (dyadicWeight m α S) (unitCube d) := by
  have hre : ContinuousOn
      (multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (m y).re)) (nonZeroCoordSet d) :=
    (contDiffOn_multiIndexPartialDerivEuc_indMultiIndex (isOpen_nonZeroCoordSet d)
      (Complex.reCLM.contDiff.comp_contDiffOn hm) S).continuousOn
  have him : ContinuousOn
      (multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (m y).im)) (nonZeroCoordSet d) :=
    (contDiffOn_multiIndexPartialDerivEuc_indMultiIndex (isOpen_nonZeroCoordSet d)
      (Complex.imCLM.contDiff.comp_contDiffOn hm) S).continuousOn
  have hcomp : ContinuousOn (fun u ↦ complexMultiIndexPartialDeriv (indMultiIndex S) m
      (dyadicCorner α S u)) (unitCube d) := by
    have hcd : ContinuousOn (complexMultiIndexPartialDeriv (indMultiIndex S) m)
        (nonZeroCoordSet d) :=
      (Complex.continuous_ofReal.comp_continuousOn hre).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn him))
    exact hcd.comp (continuous_cornerPt _ _ S).continuousOn fun u hu ↦
      closedBox_dyadic_subset_nonZeroCoordSet α
        (cornerPt_mem_closedBox (fun j ↦ (dyadicLower_lt_dyadicUpper (α j)).le) S hu)
  exact continuousOn_const.mul hcomp

private def truncSet {d : ℕ} (α : Fin d → ℤ × Bool) (S : Finset (Fin d)) (u : Fin d → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  dyadicBox α ∩ {ξ | ∀ j ∈ S,
    dyadicLower (α j) + (dyadicUpper (α j) - dyadicLower (α j)) * u j < ξ j}

private lemma measurableSet_truncSet {d : ℕ} (α : Fin d → ℤ × Bool) (S : Finset (Fin d))
    (u : Fin d → ℝ) : MeasurableSet (truncSet α S u) := by
  refine (measurableSet_dyadicBox α).inter ?_
  have heq : {ξ : EuclideanSpace ℝ (Fin d) | ∀ j ∈ S,
      dyadicLower (α j) + (dyadicUpper (α j) - dyadicLower (α j)) * u j < ξ j} =
      ⋂ j ∈ S, {ξ : EuclideanSpace ℝ (Fin d) |
        dyadicLower (α j) + (dyadicUpper (α j) - dyadicLower (α j)) * u j < ξ j} := by
    ext ξ; simp
  rw [heq]
  exact Finset.measurableSet_biInter S fun j _ ↦
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable

private def truncMul {d : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (α : Fin d → ℤ × Bool)
    (S : Finset (Fin d)) (u : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  𝓕⁻ (fun ξ ↦ (truncSet α S u).indicator (fun _ ↦ (1 : ℂ)) ξ * 𝓕 φ ξ) x

private lemma stronglyMeasurable_truncMul {d : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (α : Fin d → ℤ × Bool) (S : Finset (Fin d)) :
    StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ truncMul φ α S p.2 p.1) := by
  let G : (EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun p ξ ↦ Real.fourierChar (inner ℝ ξ p.1) •
      ((truncSet α S p.2).indicator (fun _ ↦ (1 : ℂ)) ξ * 𝓕 φ ξ)
  have hEq : (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ truncMul φ α S p.2 p.1) =
      fun p ↦ ∫ ξ, G p ξ ∂volume := by
    ext p
    rw [truncMul, Real.fourierInv_eq]
  rw [hEq]
  refine StronglyMeasurable.integral_prod_right (f := G) ?_
  let T : Set ((EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin d)) :=
    (Prod.snd ⁻¹' dyadicBox α) ∩
      ⋂ j ∈ S, {q | dyadicLower (α j) +
        (dyadicUpper (α j) - dyadicLower (α j)) * q.1.2 j < q.2 j}
  have hT_meas : MeasurableSet T := by
    refine ((measurableSet_dyadicBox α).preimage measurable_snd).inter
      (Finset.measurableSet_biInter S fun j _ ↦ ?_)
    exact measurableSet_lt
      (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))))
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp measurable_snd)
  have hchar : Continuous
      (fun q : (EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (inner ℝ q.2 q.1.1)) :=
    Real.continuous_fourierChar.comp
      (continuous_snd.inner (continuous_fst.comp continuous_fst))
  have hFφ : Continuous
      (fun q : (EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin d) ↦
        𝓕 φ q.2) :=
    (𝓕 φ).continuous.comp continuous_snd
  have hind : StronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin d) ↦
        T.indicator (fun _ ↦ (1 : ℂ)) q) :=
    stronglyMeasurable_const.indicator hT_meas
  have hunc : Function.uncurry G =
      fun q ↦ Real.fourierChar (inner ℝ q.2 q.1.1) •
        (T.indicator (fun _ ↦ (1 : ℂ)) q * 𝓕 φ q.2) := by
    ext ⟨⟨x, u⟩, ξ⟩
    have hmem : ((x, u), ξ) ∈ T ↔ ξ ∈ truncSet α S u := by
      simp [T, truncSet]
    by_cases h : ξ ∈ truncSet α S u
    · simp [G, Function.uncurry, Set.indicator_of_mem h, Set.indicator_of_mem (hmem.2 h)]
    · simp [G, Function.uncurry, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (mt hmem.1 h)]
  rw [hunc]
  exact hchar.stronglyMeasurable.smul (hind.mul hFφ.stronglyMeasurable)

private lemma fourierInv_dyadicBox_mul_eq {d : ℕ} {B : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : SatisfiesLizorkinSymbolBound d 0 B m) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (α : Fin d → ℤ × Bool) (x : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ (fun ξ ↦ (dyadicBox α).indicator m ξ * 𝓕 φ ξ) x =
      ∑ S : Finset (Fin d),
        ∫ u in unitCube d, dyadicWeight m α S u * truncMul φ α S u x ∂volume := by
  obtain ⟨_, _, hB, _, hcd, _⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  have hprod_eq : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (dyadicBox α).indicator m ξ * 𝓕 φ ξ =
        ∫ u in unitCube d,
          ∑ S : Finset (Fin d),
            dyadicWeight m α S u *
              ((truncSet α S u).indicator (fun _ ↦ (1 : ℂ)) ξ * 𝓕 φ ξ) ∂volume := fun ξ ↦ by
    by_cases hξ : ξ ∈ dyadicBox α
    · rw [Set.indicator_of_mem hξ,
        complex_box_ftc (isOpen_nonZeroCoordSet d) (fun j ↦ dyadicLower_lt_dyadicUpper (α j))
          (closedBox_dyadic_subset_nonZeroCoordSet α) hcd (dyadicBox_subset_closedBox α hξ),
        ← integral_mul_const]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hind : (∏ i ∈ S, if dyadicLower (α i) + (dyadicUpper (α i) - dyadicLower (α i)) * u i <
            ξ i then (1 : ℂ) else 0) =
          (truncSet α S u).indicator (fun _ ↦ (1 : ℂ)) ξ := by
        by_cases hlt : ∀ j ∈ S,
            dyadicLower (α j) + (dyadicUpper (α j) - dyadicLower (α j)) * u j < ξ j
        · rw [Set.indicator_of_mem (show ξ ∈ truncSet α S u from ⟨hξ, hlt⟩)]
          exact Finset.prod_eq_one fun j hj ↦ by simp [hlt j hj]
        · rw [Set.indicator_of_notMem (fun (h : ξ ∈ truncSet α S u) ↦ hlt h.2)]
          push Not at hlt
          obtain ⟨j, hj, hnot⟩ := hlt
          exact Finset.prod_eq_zero hj (by simp [not_lt.2 hnot])
      rw [hind, dyadicWeight, dyadicCorner]
      ring
    · rw [Set.indicator_of_notMem hξ, zero_mul]
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ Finset.sum_eq_zero fun S _ ↦ ?_
      rw [Set.indicator_of_notMem (fun (h : ξ ∈ truncSet α S u) ↦ hξ h.1), zero_mul, mul_zero]
  have hjoint_int : ∀ S : Finset (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
        Real.fourierChar (inner ℝ p.1 x) •
          (dyadicWeight m α S p.2 *
            ((truncSet α S p.2).indicator (fun _ ↦ (1 : ℂ)) p.1 * 𝓕 φ p.1)))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (unitCube d))) := by
    intro S
    let T : Set (EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)) :=
      (Prod.fst ⁻¹' dyadicBox α) ∩
        ⋂ j ∈ S, {p | dyadicLower (α j) +
          (dyadicUpper (α j) - dyadicLower (α j)) * p.2 j < p.1 j}
    have hT_meas : MeasurableSet T :=
      ((measurableSet_dyadicBox α).preimage measurable_fst).inter
        (Finset.measurableSet_biInter S fun j _ ↦
          measurableSet_lt
            (measurable_const.add
              (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))
            ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp measurable_fst))
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
        (B * ‖𝓕 φ p.1‖) * (1 : ℝ))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (unitCube d))) :=
      (((𝓕 φ).integrable (μ := volume)).norm.const_mul B).mul_prod
        (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
    have haesm_w : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ dyadicWeight m α S p.2)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (unitCube d))) :=
      ((continuousOn_dyadicWeight hcd α S).aestronglyMeasurable
        (measurableSet_unitCube d)).comp_snd
    have haesm_ind : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
          (truncSet α S p.2).indicator (fun _ ↦ (1 : ℂ)) p.1)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (unitCube d))) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
          (truncSet α S p.2).indicator (fun _ ↦ (1 : ℂ)) p.1) = T.indicator (fun _ ↦ (1 : ℂ)) := by
        ext ⟨ξ, u⟩
        have hiff : (ξ, u) ∈ T ↔ ξ ∈ truncSet α S u := by simp [T, truncSet]
        by_cases h : ξ ∈ truncSet α S u
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.2 h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.1 h)]
      rw [heq]
      exact (stronglyMeasurable_const.indicator hT_meas).aestronglyMeasurable
    have haesm_char : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ Real.fourierChar (inner ℝ p.1 x))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (unitCube d))) :=
      (Real.continuous_fourierChar.comp
        (continuous_fst.inner continuous_const)).aestronglyMeasurable
    have haesm_F : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ 𝓕 φ p.1)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (unitCube d))) :=
      ((𝓕 φ).continuous.comp continuous_fst).aestronglyMeasurable
    refine hdom.mono' (haesm_char.smul (haesm_w.mul (haesm_ind.mul haesm_F))) ?_
    have hae_u : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (unitCube d))),
        p.2 ∈ unitCube d :=
      Measure.ae_prod_iff_ae_ae (by exact (measurableSet_unitCube d).preimage measurable_snd) |>.2
        (.of_forall fun _ ↦ ae_restrict_mem (measurableSet_unitCube d))
    filter_upwards [hae_u] with ⟨ξ, u⟩ hu
    rw [Circle.norm_smul, norm_mul, norm_mul, mul_one]
    have hind_le : ‖(truncSet α S u).indicator (fun _ ↦ (1 : ℂ)) ξ‖ ≤ 1 := by
      by_cases h : ξ ∈ truncSet α S u <;> simp [h]
    calc ‖dyadicWeight m α S u‖ *
          (‖(truncSet α S u).indicator (fun _ ↦ (1 : ℂ)) ξ‖ * ‖𝓕 φ ξ‖)
        ≤ B * (1 * ‖𝓕 φ ξ‖) := by gcongr; exact norm_dyadicWeight_le hm α S hu
      _ = B * ‖𝓕 φ ξ‖ := by ring
  have hsum_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
      ∑ S : Finset (Fin d), Real.fourierChar (inner ℝ p.1 x) •
        (dyadicWeight m α S p.2 *
          ((truncSet α S p.2).indicator (fun _ ↦ (1 : ℂ)) p.1 * 𝓕 φ p.1)))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (unitCube d))) :=
    integrable_finsetSum _ fun S _ ↦ hjoint_int S
  have hslice_int : ∀ (u : Fin d → ℝ) (S : Finset (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (inner ℝ ξ x) •
          (dyadicWeight m α S u *
            ((truncSet α S u).indicator (fun _ ↦ (1 : ℂ)) ξ * 𝓕 φ ξ))) volume := fun u S ↦ by
    refine (((𝓕 φ).integrable (μ := volume)).norm.const_mul ‖dyadicWeight m α S u‖).mono' ?_
      (.of_forall fun ξ ↦ ?_)
    · have h1 : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          Real.fourierChar (inner ℝ ξ x)) volume :=
        (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (truncSet α S u).indicator (fun _ ↦ (1 : ℂ)) ξ) volume :=
        (stronglyMeasurable_const (b := (1 : ℂ)).indicator
          (measurableSet_truncSet α S u)).aestronglyMeasurable
      exact h1.smul (aestronglyMeasurable_const.mul (h2.mul (𝓕 φ).continuous.aestronglyMeasurable))
    · rw [Circle.norm_smul, norm_mul, norm_mul]
      have hind_le : ‖(truncSet α S u).indicator (fun _ ↦ (1 : ℂ)) ξ‖ ≤ 1 := by
        by_cases h : ξ ∈ truncSet α S u <;> simp [h]
      calc ‖dyadicWeight m α S u‖ *
            (‖(truncSet α S u).indicator (fun _ ↦ (1 : ℂ)) ξ‖ * ‖𝓕 φ ξ‖)
          ≤ ‖dyadicWeight m α S u‖ * (1 * ‖𝓕 φ ξ‖) := by gcongr
        _ = ‖dyadicWeight m α S u‖ * ‖𝓕 φ ξ‖ := by ring
  rw [Real.fourierInv_eq]
  simp_rw [hprod_eq, Circle.smul_def, ← integral_smul, Finset.smul_sum, ← Circle.smul_def]
  rw [integral_integral_swap hsum_int]
  simp_rw [integral_finsetSum _ fun S _ ↦ hslice_int _ S]
  rw [integral_finsetSum _ fun S _ ↦ (hjoint_int S).integral_prod_right]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun u _ ↦ ?_
  rw [truncMul, Real.fourierInv_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

private def halfLineInterSet {d : ℕ} (S : Finset (Fin d)) (c : Fin d → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ j ∈ S, c j < ξ j}

private lemma measurableSet_halfLineInterSet {d : ℕ} (S : Finset (Fin d)) (c : Fin d → ℝ) :
    MeasurableSet (halfLineInterSet S c) := by
  have heq : halfLineInterSet S c = ⋂ j ∈ S, {ξ : EuclideanSpace ℝ (Fin d) | c j < ξ j} := by
    ext ξ; simp [halfLineInterSet]
  rw [heq]
  exact Finset.measurableSet_biInter S fun j _ ↦
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable

private def iterHalfLineProj {d : ℕ} (S : Finset (Fin d)) (c : Fin d → ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.fourierMultiplierCLM ℂ
    (indicatorSymbolLp (halfLineInterSet S c) (measurableSet_halfLineInterSet S c))

private lemma iterHalfLineProj_empty {d : ℕ} (c : Fin d → ℝ) :
    iterHalfLineProj (∅ : Finset (Fin d)) c = ContinuousLinearMap.id ℂ _ := by
  rw [iterHalfLineProj]
  have hone : (indicatorSymbolLp (halfLineInterSet (∅ : Finset (Fin d)) c)
      (measurableSet_halfLineInterSet ∅ c) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [coeFn_indicatorSymbolLp (halfLineInterSet (∅ : Finset (Fin d)) c)
      (measurableSet_halfLineInterSet ∅ c)] with ξ hξ
    rw [hξ]
    have hmem : ξ ∈ halfLineInterSet (∅ : Finset (Fin d)) c := by simp [halfLineInterSet]
    rw [Set.indicator_of_mem hmem]
  rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) hone, one_smul]

private lemma iterHalfLineProj_insert {d : ℕ} (j : Fin d) (S : Finset (Fin d)) (c : Fin d → ℝ) :
    iterHalfLineProj (insert j S) c = halfLineProjCoord ℂ j (c j) ∘L iterHalfLineProj S c := by
  rw [iterHalfLineProj, halfLineProjCoord_def, iterHalfLineProj,
    Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  congr 1
  apply Lp.ext
  filter_upwards [coeFn_indicatorSymbolLp (halfLineInterSet (insert j S) c)
      (measurableSet_halfLineInterSet (insert j S) c),
    Lp.coeFn_lpSMul (r := ∞)
      (indicatorSymbolLp {ξ : EuclideanSpace ℝ (Fin d) | c j < ξ j}
        (measurableSet_lt measurable_const
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable))
      (indicatorSymbolLp (halfLineInterSet S c) (measurableSet_halfLineInterSet S c)),
    coeFn_indicatorSymbolLp {ξ : EuclideanSpace ℝ (Fin d) | c j < ξ j}
      (measurableSet_lt measurable_const
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable),
    coeFn_indicatorSymbolLp (halfLineInterSet S c) (measurableSet_halfLineInterSet S c)]
    with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply', h3, h4, smul_eq_mul]
  by_cases ha : c j < ξ j <;> by_cases hb : ∀ i ∈ S, c i < ξ i
  · have h1' : ξ ∈ halfLineInterSet (insert j S) c := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ha
      · exact hb i hi
    have h2' : ξ ∈ {ξ : EuclideanSpace ℝ (Fin d) | c j < ξ j} := ha
    have h3' : ξ ∈ halfLineInterSet S c := hb
    rw [Set.indicator_of_mem h1', Set.indicator_of_mem h2', Set.indicator_of_mem h3', mul_one]
  · have h1' : ξ ∉ halfLineInterSet (insert j S) c := fun h ↦
      hb fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have h3' : ξ ∉ halfLineInterSet S c := hb
    rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem h3', mul_zero]
  · have h1' : ξ ∉ halfLineInterSet (insert j S) c := fun h ↦ ha (h j (Finset.mem_insert_self j S))
    have h2' : ξ ∉ {ξ : EuclideanSpace ℝ (Fin d) | c j < ξ j} := ha
    rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2', zero_mul]
  · have h1' : ξ ∉ halfLineInterSet (insert j S) c := fun h ↦ ha (h j (Finset.mem_insert_self j S))
    have h2' : ξ ∉ {ξ : EuclideanSpace ℝ (Fin d) | c j < ξ j} := ha
    rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2', zero_mul]

private lemma coeFn_iterHalfLineProj_dyadicBoxProj_schwartz {d : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (α : Fin d → ℤ × Bool) (S : Finset (Fin d))
    (u : Fin d → ℝ) :
    (iterHalfLineProj S
        (fun j ↦ dyadicLower (α j) + (dyadicUpper (α j) - dyadicLower (α j)) * u j)
        (dyadicBoxProj ℂ α (φ.toLp 2 volume)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      truncMul φ α S u := by
  let c : Fin d → ℝ := fun j ↦ dyadicLower (α j) + (dyadicUpper (α j) - dyadicLower (α j)) * u j
  have hcomp : iterHalfLineProj S c (dyadicBoxProj ℂ α (φ.toLp 2 volume)) =
      Lp.fourierMultiplierCLM ℂ
        (indicatorSymbolLp (truncSet α S u) (measurableSet_truncSet α S u)) (φ.toLp 2 volume) := by
    change (iterHalfLineProj S c ∘L dyadicBoxProj ℂ α) (φ.toLp 2 volume) = _
    rw [iterHalfLineProj, dyadicBoxProj_def, Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
    congr 2
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := ∞)
        (indicatorSymbolLp (halfLineInterSet S c) (measurableSet_halfLineInterSet S c))
        (indicatorSymbolLp (dyadicBox α) (measurableSet_dyadicBox α)),
      coeFn_indicatorSymbolLp (halfLineInterSet S c) (measurableSet_halfLineInterSet S c),
      coeFn_indicatorSymbolLp (dyadicBox α) (measurableSet_dyadicBox α),
      coeFn_indicatorSymbolLp (truncSet α S u) (measurableSet_truncSet α S u)] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply', h2, h3, h4, smul_eq_mul]
    by_cases ha : ξ ∈ dyadicBox α <;> by_cases hb : ∀ j ∈ S, c j < ξ j
    · have h1' : ξ ∈ halfLineInterSet S c := hb
      have h3' : ξ ∈ truncSet α S u := ⟨ha, hb⟩
      rw [Set.indicator_of_mem h1', Set.indicator_of_mem ha, Set.indicator_of_mem h3', mul_one]
    · have h1' : ξ ∉ halfLineInterSet S c := hb
      have h3' : ξ ∉ truncSet α S u := fun h ↦ hb h.2
      rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem h3', zero_mul]
    · have h3' : ξ ∉ truncSet α S u := fun h ↦ ha h.1
      rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem h3', mul_zero]
    · have h3' : ξ ∉ truncSet α S u := fun h ↦ ha h.1
      rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem h3', mul_zero]
  rw [hcomp]
  have hint : Integrable (fun ξ ↦ (truncSet α S u).indicator (fun _ ↦ (1 : ℂ)) ξ • 𝓕 φ ξ)
      volume := by
    simp_rw [smul_eq_mul]
    refine ((𝓕 φ).integrable (μ := volume)).norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact ((stronglyMeasurable_const (b := (1 : ℂ)).indicator
        (measurableSet_truncSet α S u)).aestronglyMeasurable).mul
        (𝓕 φ).continuous.aestronglyMeasurable
    · rw [norm_mul]
      by_cases h : ξ ∈ truncSet α S u <;> simp [Set.indicator, h]
  have hclm := coeFn_fourierMultiplierCLM_schwartz
    (coeFn_indicatorSymbolLp (truncSet α S u) (measurableSet_truncSet α S u)) φ hint
  filter_upwards [hclm] with x hx
  simpa [truncMul, smul_eq_mul] using hx

private lemma exists_eLpNorm_vector_iterHalfLineProj_le {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (S : Finset (Fin d)) (m : ℕ) (c : Fin m → Fin d → ℝ)
      (g : Fin m → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (fun x ↦ (∑ i : Fin m, ‖iterHalfLineProj S (c i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤
        (C : ℝ≥0∞) ^ S.card *
          eLpNorm (fun x ↦ (∑ i : Fin m, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  have hcoord : ∀ j : Fin d, ∃ Cj : ℝ≥0, ∀ (m : ℕ) (a : Fin m → ℝ)
      (g : Fin m → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (fun x ↦ (∑ i : Fin m, ‖halfLineProjCoord ℂ j (a i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤
        Cj * eLpNorm (fun x ↦ (∑ i : Fin m, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume :=
    fun j ↦ exists_eLpNorm_vector_halfLineProjCoord_le (F := ℂ) j hp hp_top
  choose Cj hCj using hcoord
  let C : ℝ≥0 := Finset.univ.sup Cj
  refine ⟨C, fun S ↦ ?_⟩
  induction S using Finset.induction_on with
  | empty =>
    intro m c g
    simp [iterHalfLineProj_empty]
  | insert j S hj ih =>
    intro m c g
    have hCj_le : Cj j ≤ C := Finset.le_sup (f := Cj) (Finset.mem_univ j)
    have hstep := hCj j m (fun i ↦ c i j) (fun i ↦ iterHalfLineProj S (c i) (g i))
    have hrew : (fun x ↦ (∑ i : Fin m, ‖iterHalfLineProj (insert j S) (c i) (g i) x‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) =
        (fun x ↦ (∑ i : Fin m,
          ‖halfLineProjCoord ℂ j (c i j) (iterHalfLineProj S (c i) (g i)) x‖ₑ ^ 2) ^
            (2⁻¹ : ℝ)) := by
      ext x
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iterHalfLineProj_insert j S (c i)]
      rfl
    rw [hrew, Finset.card_insert_of_notMem hj, pow_succ', mul_assoc]
    calc eLpNorm (fun x ↦ (∑ i : Fin m,
            ‖halfLineProjCoord ℂ j (c i j) (iterHalfLineProj S (c i) (g i)) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          p volume
        ≤ ↑(Cj j) * eLpNorm (fun x ↦ (∑ i : Fin m,
            ‖iterHalfLineProj S (c i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := hstep
      _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) ^ S.card *
            eLpNorm (fun x ↦ (∑ i : Fin m, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) := by
          gcongr
          exact ih m c g

private lemma l2_sum_le_sum_l2 {ι : Type*} {d : ℕ} (A : Finset ι)
    (S : Finset (Finset (Fin d))) (f : Finset (Fin d) → ι → ℝ≥0∞) :
    (∑ α ∈ A, (∑ k ∈ S, f k α) ^ 2) ^ (2⁻¹ : ℝ) ≤
      ∑ k ∈ S, (∑ α ∈ A, (f k α) ^ 2) ^ (2⁻¹ : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    have hadd := ENNReal.Lp_add_le (s := A) (f := f k) (g := fun α ↦ ∑ j ∈ S, f j α)
      (p := 2) (by norm_num)
    simp only [one_div, ENNReal.rpow_two] at hadd
    exact hadd.trans (add_le_add_right ih _)

/-- Every symbol satisfying the $\beta = 0$ Lizorkin (Marcinkiewicz) condition lies in
$L^\infty(\mathbb{R}^d)$. -/
theorem memLp_top_of_lizorkin_zero {d : ℕ} {B : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : SatisfiesLizorkinSymbolBound d 0 B m) : MemLp m ∞ volume := by
  obtain ⟨_, _, _, _, hcd, hbd⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  have hae_nz : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d) ∂volume, ξ ∈ nonZeroCoordSet d := by
    rw [ae_iff]
    exact volume_compl_nonZeroCoordSet d
  have hm_aesm : AEStronglyMeasurable m volume := by
    have h1 : AEStronglyMeasurable ((nonZeroCoordSet d).indicator m) volume :=
      (aestronglyMeasurable_indicator_iff (isOpen_nonZeroCoordSet d).measurableSet).2
        (hcd.continuousOn.aestronglyMeasurable (isOpen_nonZeroCoordSet d).measurableSet)
    refine h1.congr ?_
    filter_upwards [hae_nz] with ξ hξ
    exact Set.indicator_of_mem hξ m
  refine memLp_top_of_bound hm_aesm B ?_
  filter_upwards [hae_nz] with ξ hξ
  have h0 := hbd 0 (isBinaryMultiIndex_zero d) ξ hξ
  simpa using h0

private theorem exists_eLpNorm_dyadicBox_marcinkiewicz_le {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (B : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℂ)
      (hm : SatisfiesLizorkinSymbolBound d 0 B m)
      (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (A : Finset (Fin d → ℤ × Bool)),
      eLpNorm (fun x ↦ (∑ α ∈ A, ‖dyadicBoxProj ℂ α
          (Lp.fourierMultiplierCLM ℂ ((memLp_top_of_lizorkin_zero hm).toLp m)
            (φ.toLp 2 volume)) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * ENNReal.ofReal B *
          eLpNorm (fun x ↦ (∑ α ∈ A, ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
            p volume := by
  obtain ⟨Ch, hCh⟩ := exists_eLpNorm_vector_iterHalfLineProj_le (d := d) hp hp_top
  refine ⟨∑ S : Finset (Fin d), Ch ^ S.card, fun B m hm φ A ↦ ?_⟩
  obtain ⟨_, _, _, hint_all, _, _⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal (by norm_num) hp_top).2 hp.le
  let mLp : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (memLp_top_of_lizorkin_zero hm).toLp m
  let hbox : (Fin d → ℤ × Bool) → EuclideanSpace ℝ (Fin d) → ℂ := fun α ↦
    𝓕⁻ (fun ξ ↦ (dyadicBox α).indicator m ξ * 𝓕 φ ξ)
  have hbox_ae : ∀ α : Fin d → ℤ × Bool,
      (dyadicBoxProj ℂ α (Lp.fourierMultiplierCLM ℂ mLp (φ.toLp 2 volume)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] hbox α := fun α ↦ by
    change ((dyadicBoxProj ℂ α ∘L Lp.fourierMultiplierCLM ℂ mLp) (φ.toLp 2 volume) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] hbox α
    rw [dyadicBoxProj_def, Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
    have hsym : ((indicatorSymbolLp (dyadicBox α) (measurableSet_dyadicBox α) • mLp :
        Lp ℂ ∞ volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] (dyadicBox α).indicator m := by
      filter_upwards [Lp.coeFn_lpSMul (r := ∞)
          (indicatorSymbolLp (dyadicBox α) (measurableSet_dyadicBox α)) mLp,
        coeFn_indicatorSymbolLp (dyadicBox α) (measurableSet_dyadicBox α),
        (memLp_top_of_lizorkin_zero hm).coeFn_toLp] with ξ h1 h2 h3
      rw [h1, Pi.smul_apply', h2, h3, smul_eq_mul]
      by_cases h : ξ ∈ dyadicBox α <;> simp [Set.indicator, h]
    have hint : Integrable (fun ξ ↦ (dyadicBox α).indicator m ξ • 𝓕 φ ξ) volume := by
      have hmφ := hint_all φ
      have hsub : (fun ξ ↦ (dyadicBox α).indicator m ξ • 𝓕 φ ξ) =
          (dyadicBox α).indicator (fun ξ ↦ m ξ * 𝓕 φ ξ) := by
        ext ξ; by_cases h : ξ ∈ dyadicBox α <;> simp [Set.indicator, h]
      rw [hsub]
      exact hmφ.indicator (measurableSet_dyadicBox α)
    have hclm := coeFn_fourierMultiplierCLM_schwartz hsym φ hint
    filter_upwards [hclm] with x hx
    simpa [hbox, smul_eq_mul] using hx
  have hLHS_eq : eLpNorm (fun x ↦ (∑ α ∈ A, ‖dyadicBoxProj ℂ α
      (Lp.fourierMultiplierCLM ℂ mLp (φ.toLp 2 volume)) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume =
      eLpNorm (fun x ↦ (∑ α ∈ A, ‖hbox α x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_all_iff.2 hbox_ae] with x hx
    congr 1
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hx α]
  rw [hLHS_eq]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      (∑ α ∈ A, ‖hbox α x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
        ENNReal.ofReal B * ∑ S : Finset (Fin d),
          ∫⁻ u in unitCube d,
            (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume := fun x ↦ by
    have hα_le : ∀ α ∈ A, ‖hbox α x‖ₑ ≤
        ∑ S : Finset (Fin d),
          ENNReal.ofReal B * ∫⁻ u in unitCube d, ‖truncMul φ α S u x‖ₑ ∂volume := fun α _ ↦ by
      dsimp only [hbox]
      rw [fourierInv_dyadicBox_mul_eq hm φ α x]
      refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' (measurableSet_unitCube d) (.of_forall fun u hu ↦ ?_)
      rw [eNorm_mul]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_dyadicWeight_le hm α S hu)
    have h1 : (∑ α ∈ A, ‖hbox α x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
        ∑ S : Finset (Fin d),
          (∑ α ∈ A, (ENNReal.ofReal B *
            ∫⁻ u in unitCube d, ‖truncMul φ α S u x‖ₑ ∂volume) ^ 2) ^ (2⁻¹ : ℝ) :=
      (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun α hα ↦
        pow_le_pow_left' (hα_le α hα) 2) (by norm_num)).trans
        (l2_sum_le_sum_l2 A Finset.univ _)
    have h2 : ∀ S : Finset (Fin d),
        (∑ α ∈ A, (ENNReal.ofReal B *
          ∫⁻ u in unitCube d, ‖truncMul φ α S u x‖ₑ ∂volume) ^ 2) ^ (2⁻¹ : ℝ) ≤
          ENNReal.ofReal B * ∫⁻ u in unitCube d,
            (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume := fun S ↦ by
      have hfactor : (∑ α ∈ A, (ENNReal.ofReal B *
            ∫⁻ u in unitCube d, ‖truncMul φ α S u x‖ₑ ∂volume) ^ 2) ^ (2⁻¹ : ℝ) =
          ENNReal.ofReal B *
            (∑ α ∈ A, (∫⁻ u in unitCube d, ‖truncMul φ α S u x‖ₑ ∂volume) ^ 2) ^ (2⁻¹ : ℝ) := by
        simp_rw [mul_pow, ← Finset.mul_sum]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num
      rw [hfactor]
      gcongr
      let e : Fin A.card ≃ {α // α ∈ A} := A.equivFin.symm
      have hmeas_a : AEMeasurable
          (Function.uncurry fun (i : Fin A.card) (u : Fin d → ℝ) ↦ ‖truncMul φ (e i).1 S u x‖ₑ)
          ((Measure.count : Measure (Fin A.card)).prod (volume.restrict (unitCube d))) := by
        refine Measurable.aemeasurable ?_
        exact measurable_from_prod_countable_right fun i ↦
          ((stronglyMeasurable_truncMul φ (e i).1 S).comp_measurable
            (measurable_const.prodMk measurable_id)).eNorm
      have hmink := TauCeti.lintegral_Lp_lintegral_le
        (μ := (Measure.count : Measure (Fin A.card))) (ν := volume.restrict (unitCube d))
        hmeas_a (p := 2) (by norm_num)
      simp only [lintegral_count, tsum_fintype, one_div, ENNReal.rpow_two] at hmink
      have hsum1 : ∑ i : Fin A.card,
          (∫⁻ u in unitCube d, ‖truncMul φ (e i).1 S u x‖ₑ ∂volume) ^ 2 =
          ∑ α ∈ A, (∫⁻ u in unitCube d, ‖truncMul φ α S u x‖ₑ ∂volume) ^ 2 := by
        rw [← Finset.sum_attach A (fun α ↦ (∫⁻ u in unitCube d, ‖truncMul φ α S u x‖ₑ ∂volume) ^ 2)]
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      have hsum2 : ∀ u, ∑ i : Fin A.card, ‖truncMul φ (e i).1 S u x‖ₑ ^ 2 =
          ∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2 := fun u ↦ by
        rw [← Finset.sum_attach A (fun α ↦ ‖truncMul φ α S u x‖ₑ ^ 2)]
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      simpa only [hsum1, hsum2] using hmink
    calc (∑ α ∈ A, ‖hbox α x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
        ≤ ∑ S : Finset (Fin d), ENNReal.ofReal B * ∫⁻ u in unitCube d,
            (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume :=
          h1.trans (Finset.sum_le_sum fun S _ ↦ h2 S)
      _ = ENNReal.ofReal B * ∑ S : Finset (Fin d), ∫⁻ u in unitCube d,
            (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume :=
          (Finset.mul_sum _ _ _).symm
  have hS_bound : ∀ S : Finset (Fin d),
      eLpNorm (fun x ↦ ∫⁻ u in unitCube d,
          (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume) p volume ≤
        (Ch : ℝ≥0∞) ^ S.card *
          eLpNorm (fun x ↦ (∑ α ∈ A, ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
            p volume := fun S ↦ by
    have hmeas_xu : AEMeasurable
        (Function.uncurry fun (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) ↦
          (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (unitCube d))) :=
      ((Finset.measurable_sum A fun α _ ↦
        (stronglyMeasurable_truncMul φ α S).eNorm.pow_const 2).pow_const _).aemeasurable
    have hmink := TauCeti.lintegral_Lp_lintegral_le
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (ν := volume.restrict (unitCube d))
      hmeas_xu hp_ge1
    have hmeas_x : AEMeasurable (fun x ↦ ∫⁻ u in unitCube d,
        (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume) volume :=
      hmeas_xu.lintegral_prod_right'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas_x.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    refine hmink.trans ?_
    have hslice_le : ∀ u : Fin d → ℝ,
        (∫⁻ x, ((∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ^ p.toReal ∂volume) ^
            (1 / p.toReal) ≤
          (Ch : ℝ≥0∞) ^ S.card *
            eLpNorm (fun x ↦ (∑ α ∈ A, ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
              p volume := fun u ↦ by
      have hmeas_u : AEMeasurable
          (fun x ↦ (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
        ((Finset.measurable_sum A fun α _ ↦
          ((stronglyMeasurable_truncMul φ α S).comp_measurable
            (measurable_id.prodMk measurable_const)).eNorm.pow_const 2).pow_const _).aemeasurable
      have heq_u := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas_u.aestronglyMeasurable
      simp only [eNorm_eq_self] at heq_u
      rw [← heq_u]
      let e : Fin A.card ≃ {α // α ∈ A} := A.equivFin.symm
      let c_vec : Fin A.card → Fin d → ℝ := fun i j ↦
        dyadicLower ((e i).1 j) + (dyadicUpper ((e i).1 j) - dyadicLower ((e i).1 j)) * u j
      let g_vec : Fin A.card → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        fun i ↦ dyadicBoxProj ℂ (e i).1 (φ.toLp 2 volume)
      have h1 : eLpNorm (fun x ↦ (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume =
          eLpNorm (fun x ↦ (∑ i : Fin A.card,
            ‖iterHalfLineProj S (c_vec i) (g_vec i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_all_iff.2 fun i : Fin A.card ↦
          coeFn_iterHalfLineProj_dyadicBoxProj_schwartz φ (e i).1 S u] with x hx
        congr 1
        rw [← Finset.sum_attach A (fun α ↦ ‖truncMul φ α S u x‖ₑ ^ 2)]
        refine (Fintype.sum_equiv e (fun i ↦ ‖iterHalfLineProj S (c_vec i) (g_vec i) x‖ₑ ^ 2)
          (fun a ↦ ‖truncMul φ a.1 S u x‖ₑ ^ 2) fun i ↦ ?_).symm
        rw [hx i]
      have h2 : eLpNorm (fun x ↦ (∑ i : Fin A.card, ‖g_vec i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume =
          eLpNorm (fun x ↦ (∑ α ∈ A, ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
            p volume := by
        refine eLpNorm_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        congr 1
        rw [← Finset.sum_attach A (fun α ↦ ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2)]
        exact Fintype.sum_equiv e (fun i ↦ ‖g_vec i x‖ₑ ^ 2)
          (fun a ↦ ‖dyadicBoxProj ℂ a.1 (φ.toLp 2 volume) x‖ₑ ^ 2) fun _ ↦ rfl
      rw [h1, ← h2]
      exact hCh S A.card c_vec g_vec
    calc ∫⁻ u in unitCube d,
            (∫⁻ x, ((∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ^ p.toReal ∂volume) ^
              (1 / p.toReal) ∂volume
        ≤ ∫⁻ _ in unitCube d,
            (Ch : ℝ≥0∞) ^ S.card *
              eLpNorm (fun x ↦ (∑ α ∈ A, ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2) ^
                (2⁻¹ : ℝ)) p volume ∂volume := lintegral_mono hslice_le
      _ = (Ch : ℝ≥0∞) ^ S.card *
            eLpNorm (fun x ↦ (∑ α ∈ A, ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
              p volume := by
          rw [setLIntegral_const, volume_unitCube, mul_one]
  have hmeas_lhs : AEMeasurable (fun x ↦ (∑ α ∈ A, ‖hbox α x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume := by
    refine (Finset.aemeasurable_fun_sum A fun α _ ↦ ?_).pow_const _
    exact ((Lp.aestronglyMeasurable _).congr (hbox_ae α)).eNorm.pow_const 2
  have hmono : eLpNorm (fun x ↦ (∑ α ∈ A, ‖hbox α x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      ENNReal.ofReal B * eLpNorm (fun x ↦ ∑ S : Finset (Fin d), ∫⁻ u in unitCube d,
        (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume) p volume := by
    have hsmul := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := Real.toNNReal B)
      (g := fun x ↦ ∑ S : Finset (Fin d), ∫⁻ u in unitCube d,
        (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume)
      hmeas_lhs.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa only [eNorm_eq_self, ENNReal.ofReal] using hpt x) p
    simpa only [ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal] using hsmul
  calc eLpNorm (fun x ↦ (∑ α ∈ A, ‖hbox α x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume
      ≤ ENNReal.ofReal B * eLpNorm (fun x ↦ ∑ S : Finset (Fin d), ∫⁻ u in unitCube d,
          (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume) p volume := hmono
    _ ≤ ENNReal.ofReal B * ∑ S : Finset (Fin d),
          eLpNorm (fun x ↦ ∫⁻ u in unitCube d,
            (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume) p volume := by
        gcongr
        have hsum_eq : (fun x ↦ ∑ S : Finset (Fin d), ∫⁻ u in unitCube d,
            (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume) =
            ∑ S : Finset (Fin d), fun x ↦ ∫⁻ u in unitCube d,
              (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume := by
          ext x
          simp only [Finset.sum_apply]
        rw [hsum_eq]
        exact eLpNorm_sum_le (s := Finset.univ)
          (f := fun S x ↦ ∫⁻ u in unitCube d,
            (∑ α ∈ A, ‖truncMul φ α S u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂volume) hp.le
    _ ≤ ENNReal.ofReal B * ∑ S : Finset (Fin d),
          (Ch : ℝ≥0∞) ^ S.card *
            eLpNorm (fun x ↦ (∑ α ∈ A, ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
              p volume := by
        gcongr with S _
        exact hS_bound S
    _ = ↑(∑ S : Finset (Fin d), Ch ^ S.card) * ENNReal.ofReal B *
          eLpNorm (fun x ↦ (∑ α ∈ A, ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
            p volume := by
        rw [← Finset.sum_mul]
        push_cast
        ring

end MarcinkiewiczSquareBound

/-! ### Marcinkiewicz Fourier Multiplier Theorem on $L^q(\mathbb{R}^d)$ -/

section MarcinkiewiczTheorem

/-- **$d$-dimensional Marcinkiewicz $L^q(\mathbb{R}^d)$ Fourier multiplier theorem**: for every
dimension $d \in \mathbb{N}$ and exponent $1 < q < \infty$, there exists a constant $C > 0$
depending only on $(d, q)$ such that every symbol $m$ satisfying the $\beta = 0$ Lizorkin
(Marcinkiewicz) bound with constant $B$ is an $(L^q(\mathbb{R}^d), L^q(\mathbb{R}^d))$ Fourier
multiplier with bound $C B$. -/
theorem marcinkiewicz_multiplier_proved {d : ℕ} {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℂ),
      SatisfiesLizorkinSymbolBound d 0 B m →
      IsEuclideanLpMultiplier d q q (C * B) m := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hp : 1 < p := ENNReal.one_lt_ofReal.2 hq
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨Crev, hCrev⟩ := exists_eLpNorm_le_dyadicBox (F := ℂ) (d := d) hp hp_top
  obtain ⟨Csq, hCsq⟩ := exists_eLpNorm_dyadicBox_marcinkiewicz_le (d := d) hp hp_top
  obtain ⟨Cfwd, hCfwd⟩ := exists_eLpNorm_dyadicBox_le (F := ℂ) (d := d) hp hp_top
  let Cnn : ℝ≥0 := Crev * Csq * Cfwd
  let C : ℝ := max 1 (Cnn : ℝ)
  have hC_pos : 0 < C := lt_max_of_lt_left zero_lt_one
  refine ⟨C, hC_pos, fun B m hm ↦ ?_⟩
  obtain ⟨_, _, hB, hint_all, _, _⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  rw [isEuclideanLpMultiplier_iff]
  refine ⟨mul_nonneg hC_pos.le hB, fun φ ↦ ?_⟩
  have hint := hint_all φ
  let mLp : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (memLp_top_of_lizorkin_zero hm).toLp m
  let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Lp.fourierMultiplierCLM ℂ mLp (φ.toLp 2 volume)
  have hg_ae : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] euclideanFourierMultiplierOp m φ := by
    have hclm := coeFn_fourierMultiplierCLM_schwartz (memLp_top_of_lizorkin_zero hm).coeFn_toLp φ
      hint
    filter_upwards [hclm] with x hx
    simpa [g, euclideanFourierMultiplierOp_def, smul_eq_mul] using hx
  have hsq_le :
      eLpNorm (fun x ↦ (∑' α : Fin d → ℤ × Bool, ‖dyadicBoxProj ℂ α g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤
        ↑Csq * ENNReal.ofReal B * (↑Cfwd * eLpNorm (φ.toLp 2 volume) p volume) := by
    let GN : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun N x ↦
      (∑ α ∈ boxFinset d N, ‖dyadicBoxProj ℂ α g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
    have hGN_meas : ∀ N, AEMeasurable (GN N) volume := fun N ↦
      (Finset.aemeasurable_fun_sum _ fun α _ ↦
        (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
    have hGN_mono : ∀ x, Monotone (fun N ↦ GN N x) := fun x N₁ N₂ hN ↦
      ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (boxFinset_mono hN)) (by norm_num)
    have hGN_sup : ∀ x, (∑' α : Fin d → ℤ × Bool, ‖dyadicBoxProj ℂ α g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) =
        ⨆ N, GN N x := fun x ↦ by
      rw [← ENNReal.iSup_rpow_of_pos (by norm_num), tsum_eq_iSup_boxFinset]
    simp_rw [hGN_sup]
    rw [eLpNorm_iSup_eq_iSup_eLpNorm hGN_meas (.of_forall hGN_mono)]
    refine iSup_le fun N ↦ ?_
    calc eLpNorm (GN N) p volume
        ≤ ↑Csq * ENNReal.ofReal B *
            eLpNorm (fun x ↦ (∑ α ∈ boxFinset d N,
              ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume :=
          hCsq B m hm φ (boxFinset d N)
      _ ≤ ↑Csq * ENNReal.ofReal B *
            eLpNorm (fun x ↦ (∑' α : Fin d → ℤ × Bool,
              ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
          gcongr
          refine eLpNorm_mono_eNorm_ae
            (g := fun x ↦ (∑' α : Fin d → ℤ × Bool,
              ‖dyadicBoxProj ℂ α (φ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
            ((Finset.aemeasurable_fun_sum _ fun α _ ↦
              (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
            (.of_forall fun x ↦ ?_)
          simp only [eNorm_eq_self]
          exact ENNReal.rpow_le_rpow (sum_le_tsum (boxFinset d N)) (by norm_num)
      _ ≤ ↑Csq * ENNReal.ofReal B * (↑Cfwd * eLpNorm (φ.toLp 2 volume) p volume) := by
          gcongr
          exact hCfwd (φ.toLp 2 volume)
  have heLp : eLpNorm (euclideanFourierMultiplierOp m φ) p volume ≤
      ENNReal.ofReal (C * B) * eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) p volume := by
    rw [← eLpNorm_congr_ae hg_ae, ← eLpNorm_congr_ae (φ.coeFn_toLp 2 volume)]
    calc eLpNorm g p volume
        ≤ ↑Crev * eLpNorm (fun x ↦ (∑' α : Fin d → ℤ × Bool,
            ‖dyadicBoxProj ℂ α g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := hCrev g
      _ ≤ ↑Crev * (↑Csq * ENNReal.ofReal B * (↑Cfwd * eLpNorm (φ.toLp 2 volume) p volume)) := by
          gcongr
      _ = ↑Cnn * ENNReal.ofReal B * eLpNorm (φ.toLp 2 volume) p volume := by
          simp only [Cnn, ENNReal.coe_mul]
          ring
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal B * eLpNorm (φ.toLp 2 volume) p volume := by
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (le_max_right 1 (Cnn : ℝ))
      _ = ENNReal.ofReal (C * B) * eLpNorm (φ.toLp 2 volume) p volume := by
          rw [ENNReal.ofReal_mul hC_pos.le]
  have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) p volume := φ.memLp p volume
  have hmul_lt : ENNReal.ofReal (C * B) * eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) p volume < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_mem.eLpNorm_lt_top
  have hmem : MemLp (euclideanFourierMultiplierOp m φ) p volume := lt_of_le_of_lt heLp hmul_lt
  refine ⟨hint, hmem, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  calc (eLpNorm (euclideanFourierMultiplierOp m φ) p volume).toReal
      ≤ (ENNReal.ofReal (C * B) *
          eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) p volume).toReal :=
        ENNReal.toReal_mono hmul_lt.ne heLp
    _ = C * B * (eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) p volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC_pos.le hB)]

end MarcinkiewiczTheorem

end TauCeti.PDE
