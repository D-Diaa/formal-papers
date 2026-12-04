/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.PDE.Homogenization.DifferenceOperators
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.PDE.Homogenization.LipschitzDiscreteCompactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Discrete Fréchet–Kolmogorov Translation Estimate and Compactness

Uniform $L^2(\mathbb{R}^d)$ translation-increment estimate for piecewise-constant mesh extensions
of discrete $W^{1,2}_0(Q_\varepsilon)$ functions and joint strong-$L^2(Q)$ / weak-gradient /
weak-flux sequential compactness on bounded Lipschitz domains $Q \subseteq \mathbb{R}^d$.

## Main results

* `PaperLib.EllipticHomogenization.eLpNorm_meshExtend_translate_sub_le`
* `PaperLib.EllipticHomogenization.exists_subseq_discrete_compactness`

## References

* S. M. Kozlov, *Averaging of difference schemes*, Math. USSR-Sb. 57(2), 351--369, 1987.
* A. Piatnitski and E. Remy, *Homogenization of elliptic difference operators*, SIAM J. Math.
  Anal. 33(1), 53--83, 2001.

All results are proved under standard Lean axioms.
-/

public section

open EllipticHomogenization

namespace PaperLib.EllipticHomogenization

noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology

section Helpers
variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

/-! ### 1. Mesh-cell support and whole-space $L^2$ bounds -/

private lemma measurableSet_gridCell_dc (ε : ℝ) (k : ℤᵈ) : MeasurableSet (gridCell ε k) := by
  rw [show gridCell ε k = ⋂ r : Fin d, (fun x : ℝᵈ ↦ x r) ⁻¹'
      Set.Ico (ε * (k r : ℝ) - ε / 2) (ε * (k r : ℝ) + ε / 2) by ext x; simp [mem_gridCell]]
  exact MeasurableSet.iInter fun r ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable measurableSet_Ico

private lemma latticeDiffOp_eq_zero_of_notMem_closure {Q : Set ℝᵈ} {Λ : Finset ℤᵈ}
    (hΛ : IsSymmetricStencil Λ) {ε : ℝ} {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u)
    {z : ℤᵈ} (hz : z ∈ Λ) {k : ℤᵈ} (hk : k ∉ discreteClosure Q Λ ε) :
    latticeDiffOp ε z u k = 0 := by
  have hk_g : k ∉ discreteGrid Q ε := fun h ↦ hk (Or.inl h)
  simp [latticeDiffOp_def, hu k hk_g, hu (k + z) fun h ↦
    hk (Or.inr ⟨⟨k + z, h, -z, hΛ z hz, by simp⟩, hk_g⟩)]

private lemma integrable_meshExtend_of_finset_supp {ε : ℝ} (hε : 0 < ε)
    {w : ℤᵈ → ℝ} {S : Finset ℤᵈ} (hw : ∀ k ∉ S, w k = 0) : Integrable (meshExtend ε w) volume := by
  classical
  rw [show meshExtend ε w = fun x ↦ ∑ k ∈ S, (gridCell ε k).indicator (fun _ ↦ w k) x by
    ext x; by_cases hm : meshIndex ε x ∈ S
    · rw [Finset.sum_eq_single (meshIndex ε x) (fun k _ hkm ↦ Set.indicator_of_notMem (fun hxk ↦
          hkm ((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk).symm) _) (fun h ↦ absurd hm h),
        Set.indicator_of_mem ((mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl), meshExtend_def]
    · rw [meshExtend_def, hw _ hm, Finset.sum_eq_zero]
      exact fun k hk ↦ Set.indicator_of_notMem (fun hxk ↦
        hm (((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk) ▸ hk)) _]
  exact integrable_finsetSum S fun k _ ↦ (integrable_indicator_iff (measurableSet_gridCell_dc ε k))
    |>.mpr (integrableOn_const (hs := by rw [volume_gridCell hε k]; exact ENNReal.ofReal_ne_top))

private lemma memLp_meshExtend_of_finset_supp {ε : ℝ} (hε : 0 < ε)
    {w : ℤᵈ → ℝ} {S : Finset ℤᵈ} (hw : ∀ k ∉ S, w k = 0) : MemLp (meshExtend ε w) 2 volume :=
  (memLp_two_iff_integrable_sq (measurable_meshExtend ε w).aestronglyMeasurable).mpr <|
    integrable_meshExtend_of_finset_supp hε (w := fun k ↦ (w k) ^ 2) (S := S)
      fun k hk ↦ by rw [hw k hk]; ring

private lemma eLpNorm_meshExtend_sq_eq {ε : ℝ} (hε : 0 < ε) {w : ℤᵈ → ℝ} {S : Finset ℤᵈ}
    (hw : ∀ k ∉ S, w k = 0) :
    eLpNorm (meshExtend ε w) 2 volume =
      ENNReal.ofReal (Real.sqrt (ε ^ d * ∑ k ∈ S, (w k) ^ 2)) := by
  rw [(memLp_meshExtend_of_finset_supp hε hw).eLpNorm_two_eq_ofReal_sqrt_integral]; congr 2
  rw [show ∫ x, ‖meshExtend ε w x‖ ^ 2 = ∫ x, meshExtend ε w x * meshExtend ε w x from
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs, sq]), integral_meshExtend_mul hε hw]; simp_rw [sq]

private lemma discreteDiffOp_l2_le {Q : Set ℝᵈ} (hQ_bdd : Bornology.IsBounded Q) {Λ : Finset ℤᵈ}
    {ε : ℝ} (hε : 0 < ε) (u : ℤᵈ → ℝ) {z : ℤᵈ} (hz : z ∈ Λ) {M : ℝ}
    (hH : discreteH10NormSq Q Λ hQ_bdd ε hε u ≤ M ^ 2) :
    ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQ_bdd hε, (latticeDiffOp ε z u k) ^ 2 ≤ M ^ 2 :=
  le_trans (discreteH10NormSq_def Q Λ hQ_bdd ε hε u ▸ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum
      (f := fun i : Λ ↦ (latticeDiffOp ε i.1 u k) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ ⟨z, hz⟩)) (pow_nonneg hε.le d)) hH

private lemma eLpNorm_meshExtend_latticeDiffOp_volume_le {Q : Set ℝᵈ}
    (hQ_bdd : Bornology.IsBounded Q) {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ)
    {ε : ℝ} (hε : 0 < ε) {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u) {z : ℤᵈ} (hz : z ∈ Λ)
    {M : ℝ} (hM : 0 ≤ M) (hH : discreteH10NormSq Q Λ hQ_bdd ε hε u ≤ M ^ 2) :
    eLpNorm (meshExtend ε (latticeDiffOp ε z u)) 2 volume ≤ ENNReal.ofReal M := by
  rw [eLpNorm_meshExtend_sq_eq hε (S := discreteClosureFinset Q Λ hQ_bdd hε) fun k hk ↦
    latticeDiffOp_eq_zero_of_notMem_closure hΛ_symm hu hz fun hc ↦
      hk (mem_discreteClosureFinset.mpr hc)]
  exact ENNReal.ofReal_le_ofReal <| (Real.sqrt_sq hM) ▸
    Real.sqrt_le_sqrt (discreteDiffOp_l2_le hQ_bdd hε u hz hH)

/-! ### 2. Uniform $L^2(\mathbb{R}^d)$ translation-increment estimate -/

private lemma eLpNorm_translate_add_le {v : ℝᵈ → ℝ} (hv : Measurable v) (a b : ℝᵈ) :
    eLpNorm (fun x ↦ v (x + (a + b)) - v x) 2 volume ≤
      eLpNorm (fun x ↦ v (x + b) - v x) 2 volume + eLpNorm (fun x ↦ v (x + a) - v x) 2 volume := by
  let f₁ : ℝᵈ → ℝ := fun x ↦ v (x + b) - v x; let f₂ : ℝᵈ → ℝ := fun x ↦ v (x + a) - v x
  have hf₁ : AEStronglyMeasurable f₁ volume :=
    ((hv.comp (measurable_id.add_const b)).sub hv).aestronglyMeasurable
  rw [show (fun x ↦ v (x + (a + b)) - v x) = (f₁ ∘ (· + a)) + f₂ by
    ext x; simp only [Pi.add_apply, Function.comp_apply, f₁, f₂, ← add_assoc]; ring]
  exact (eLpNorm_add_le (by norm_num)).trans_eq <| by
    rw [eLpNorm_comp_measurePreserving hf₁ (measurePreserving_add_right volume a)]

private def stripCell (ε : ℝ) (r : Fin d) (s : ℝ) (k : ℤᵈ) : Set ℝᵈ :=
  {x | x ∈ gridCell ε k ∧ ε * (k r : ℝ) + ε / 2 - s ≤ x r}

private lemma measurableSet_stripCell (ε : ℝ) (r : Fin d) (s : ℝ) (k : ℤᵈ) :
    MeasurableSet (stripCell ε r s k) := (measurableSet_gridCell_dc ε k).inter <|
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable measurableSet_Ici

private lemma volume_stripCell {ε : ℝ} (hε : 0 < ε) (r : Fin d)
    {s : ℝ} (hs0 : 0 ≤ s) (hsε : s < ε) (k : ℤᵈ) :
    volume (stripCell ε r s k) = ENNReal.ofReal (s * ε ^ (d - 1)) := by
  let lo : Fin d → ℝ := fun i ↦ if i = r then ε * (k r : ℝ) + ε / 2 - s else ε * (k i : ℝ) - ε / 2
  let hi : Fin d → ℝ := fun i ↦ ε * (k i : ℝ) + ε / 2
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' stripCell ε r s k =
      Set.univ.pi fun i : Fin d ↦ Set.Ico (lo i) (hi i) := by
    ext y; simp only [Set.mem_preimage, stripCell, Set.mem_ofPred_eq, mem_gridCell, Set.mem_pi,
      Set.mem_univ, true_implies]
    refine ⟨fun ⟨hg, hs⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, by simpa [lo, hi] using (h r).1⟩⟩
    · by_cases hir : i = r <;> [subst hir; skip] <;> simp [lo, hi, *, hg i]
    · by_cases hir : i = r
      · subst hir; have hi' := h i; simp only [lo, hi, ite_true, Set.mem_Ico] at hi'
        exact ⟨by linarith, hi'.2⟩
      · simpa [lo, hi, hir] using h i
  have h2 : ∀ i ∈ Finset.univ.erase r, ENNReal.ofReal (hi i - lo i) = ENNReal.ofReal ε :=
    fun i hm ↦ by congr 1; simp only [lo, hi, Finset.ne_of_mem_erase hm, ite_false]; ring
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_stripCell ε r s k).nullMeasurableSet, hpre, Real.volume_pi_Ico,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    show hi r - lo r = s by simp only [lo, hi, ite_true]; ring, Finset.prod_congr rfl h2,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_mul hs0]

private lemma eLpNorm_meshExtend_shift_int_le {Q : Set ℝᵈ} (hQ_bdd : Bornology.IsBounded Q)
    {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ)
    {ε : ℝ} (hε : 0 < ε) {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u) {M : ℝ} (hM : 0 ≤ M)
    (hH : discreteH10NormSq Q Λ hQ_bdd ε hε u ≤ M ^ 2) (r : Fin d) (m : ℕ) :
    eLpNorm (fun x ↦ meshExtend ε u (x + ((m : ℝ) * ε) • EuclideanSpace.single r (1 : ℝ)) -
      meshExtend ε u x) 2 volume ≤ ENNReal.ofReal ((m : ℝ) * ε * M) := by
  let er : ℝᵈ := EuclideanSpace.single r (1 : ℝ)
  have hstep : eLpNorm (fun x ↦ meshExtend ε u (x + ε • er) - meshExtend ε u x) 2 volume ≤
      ENNReal.ofReal (ε * M) := by
    have hgp : gridPoint ε (Pi.single r 1) = ε • er := by
      ext i; by_cases h : i = r <;> [subst h; skip] <;> simp [er, EuclideanSpace.single, *]
    rw [show (fun x ↦ meshExtend ε u (x + ε • er) - meshExtend ε u x) =
          ε • meshExtend ε (latticeDiffOp ε (Pi.single r 1) u) by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]
        rw [← hgp, meshExtend_latticeDiffOp hε, mul_div_cancel₀ _ hε.ne'],
      eLpNorm_const_smul, Real.eNorm_eq_ofReal hε.le, ENNReal.ofReal_mul hε.le]
    gcongr
    exact eLpNorm_meshExtend_latticeDiffOp_volume_le hQ_bdd hΛ_symm hε hu (hΛ_basis r).1 hM hH
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (((m + 1 : ℕ) : ℝ) * ε) • er = ((m : ℝ) * ε) • er + ε • er by
      rw [← add_smul]; congr 1; push_cast; ring]
    exact (eLpNorm_translate_add_le (measurable_meshExtend ε u) _ _).trans <|
      (add_le_add hstep ih).trans_eq <| by
        rw [← ENNReal.ofReal_add (mul_nonneg hε.le hM)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hε.le) hM)]; congr 1; push_cast; ring

private lemma meshExtend_shift_frac_sq_eq {Q : Set ℝᵈ} (hQ_bdd : Bornology.IsBounded Q)
    {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ)
    {ε : ℝ} (hε : 0 < ε) {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u)
    (r : Fin d) {s : ℝ} (hs0 : 0 ≤ s) (hsε : s < ε) (x : ℝᵈ) :
    (meshExtend ε u (x + s • EuclideanSpace.single r (1 : ℝ)) - meshExtend ε u x) ^ 2 =
      ∑ k ∈ discreteClosureFinset Q Λ hQ_bdd hε, (stripCell ε r s k).indicator
        (fun _ ↦ (ε * latticeDiffOp ε (Pi.single r 1) u k) ^ 2) x := by
  classical
  let er : ℝᵈ := EuclideanSpace.single r (1 : ℝ); let k := meshIndex ε x
  have h1 : er r = 1 := by simp [er, EuclideanSpace.single]
  have h0 : ∀ i : Fin d, i ≠ r → er i = 0 := fun i hir ↦ by simp [er, EuclideanSpace.single, hir]
  have hxk : x ∈ gridCell ε k := (mem_gridCell_iff_meshIndex_eq hε x k).mpr rfl
  have hnot : ∀ k' : ℤᵈ, k' ≠ k → x ∉ stripCell ε r s k' := fun k' hk' hx' ↦
    hk' ((mem_gridCell_iff_meshIndex_eq hε x k').mp hx'.1).symm
  by_cases hstrip : ε * (k r : ℝ) + ε / 2 - s ≤ x r
  · have hshift : meshIndex ε (x + s • er) = k + Pi.single r 1 := by
      rw [← mem_gridCell_iff_meshIndex_eq hε]; intro i; have := hxk i; by_cases hir : i = r
      · subst hir; simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1]; exact ⟨by linarith, by linarith⟩
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hir, add_zero, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, h0 i hir]; exact ⟨by linarith, by linarith⟩
    rw [show meshExtend ε u (x + s • er) - meshExtend ε u x =
          ε * latticeDiffOp ε (Pi.single r 1) u k by
        rw [meshExtend_def, meshExtend_def, hshift]
        change u (k + Pi.single r 1) - u k = ε * latticeDiffOp ε (Pi.single r 1) u k
        rw [latticeDiffOp_def, mul_div_cancel₀ _ hε.ne']]
    by_cases hkT : k ∈ discreteClosureFinset Q Λ hQ_bdd hε
    · rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Set.indicator_of_notMem (hnot k' hk') _)
        (fun h ↦ absurd hkT h), Set.indicator_of_mem (⟨hxk, hstrip⟩ : x ∈ stripCell ε r s k)]
    · rw [latticeDiffOp_eq_zero_of_notMem_closure hΛ_symm hu (hΛ_basis r).1 fun hc ↦
          hkT (mem_discreteClosureFinset.mpr hc), mul_zero, zero_pow two_ne_zero,
        Finset.sum_eq_zero]
      exact fun k' hk' ↦ Set.indicator_of_notMem (hnot k' fun h ↦ hkT (h ▸ hk')) _
  · have hshift : meshIndex ε (x + s • er) = k := by
      rw [← mem_gridCell_iff_meshIndex_eq hε]; intro i; have := hxk i; by_cases hir : i = r
      · subst hir; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1]
        exact ⟨by linarith, by linarith⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0 i hir]
        exact ⟨by linarith, by linarith⟩
    rw [meshExtend_def, meshExtend_def, hshift, sub_self, zero_pow two_ne_zero,
      Finset.sum_eq_zero]
    exact fun k' _ ↦ Set.indicator_of_notMem (fun hx' ↦ by
      by_cases hk' : k' = k <;> [exact hstrip (hk' ▸ hx'.2); exact hnot k' hk' hx']) _

private lemma eLpNorm_meshExtend_shift_frac_le [NeZero d] {Q : Set ℝᵈ}
    (hQ_bdd : Bornology.IsBounded Q) {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u) {M : ℝ} (hM : 0 ≤ M)
    (hH : discreteH10NormSq Q Λ hQ_bdd ε hε u ≤ M ^ 2) (r : Fin d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsε : s < ε) :
    eLpNorm (fun x ↦ meshExtend ε u (x + s • EuclideanSpace.single r (1 : ℝ)) -
      meshExtend ε u x) 2 volume ≤ ENNReal.ofReal (Real.sqrt s * M) := by
  let er : ℝᵈ := EuclideanSpace.single r (1 : ℝ)
  have hpt : ∀ x, (meshExtend ε u (x + s • er) - meshExtend ε u x) ^ 2 =
      ∑ k ∈ discreteClosureFinset Q Λ hQ_bdd hε, (stripCell ε r s k).indicator
        (fun _ ↦ (ε * latticeDiffOp ε (Pi.single r 1) u k) ^ 2) x :=
    meshExtend_shift_frac_sq_eq hQ_bdd hΛ_symm hΛ_basis hε hu r hs0 hsε
  have hci : ∀ k : ℤᵈ, Integrable ((stripCell ε r s k).indicator
      fun _ ↦ (ε * latticeDiffOp ε (Pi.single r 1) u k) ^ 2) volume := fun k ↦
    (integrable_indicator_iff (measurableSet_stripCell ε r s k)).mpr <| integrableOn_const
      (hs := by rw [volume_stripCell hε r hs0 hsε k]; exact ENNReal.ofReal_ne_top)
  have hf_mem : MemLp (fun x ↦ meshExtend ε u (x + s • er) - meshExtend ε u x) 2 volume :=
    (memLp_two_iff_integrable_sq (((measurable_meshExtend ε u).comp (measurable_id.add_const _)).sub
      (measurable_meshExtend ε u)).aestronglyMeasurable).mpr <| by
        change Integrable (fun x ↦ (meshExtend ε u (x + s • er) - meshExtend ε u x) ^ 2) volume
        simp_rw [hpt]; exact integrable_finsetSum _ fun k _ ↦ hci k
  have hint : ∫ x, ‖meshExtend ε u (x + s • er) - meshExtend ε u x‖ ^ 2 =
      s * ε * (ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQ_bdd hε,
        (latticeDiffOp ε (Pi.single r 1) u k) ^ 2) := by
    have hpow : ε ^ (d - 1) * ε ^ 2 = ε * ε ^ d := by
      rw [show ε ^ (d - 1) * ε ^ 2 = ε * (ε ^ (d - 1) * ε) by ring, ← pow_succ,
        Nat.sub_add_cancel (NeZero.pos d)]
    rw [show ∫ x, ‖meshExtend ε u (x + s • er) - meshExtend ε u x‖ ^ 2 =
          ∫ x, ∑ k ∈ discreteClosureFinset Q Λ hQ_bdd hε, (stripCell ε r s k).indicator
            (fun _ ↦ (ε * latticeDiffOp ε (Pi.single r 1) u k) ^ 2) x from
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs, hpt]),
      integral_finsetSum _ fun k _ ↦ hci k, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_indicator (measurableSet_stripCell ε r s k), setIntegral_const, smul_eq_mul,
        Measure.real, volume_stripCell hε r hs0 hsε k,
        ENNReal.toReal_ofReal (mul_nonneg hs0 (pow_nonneg hε.le _)),
        show s * ε ^ (d - 1) * (ε * latticeDiffOp ε (Pi.single r 1) u k) ^ 2 =
          s * (ε ^ (d - 1) * ε ^ 2) * (latticeDiffOp ε (Pi.single r 1) u k) ^ 2 by ring, hpow]
      ring
  rw [hf_mem.eLpNorm_two_eq_ofReal_sqrt_integral, hint]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg s) hM)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt hs0]
  exact (mul_le_mul_of_nonneg_left (discreteDiffOp_l2_le hQ_bdd hε u (hΛ_basis r).1 hH)
    (mul_nonneg hs0 hε.le)).trans <| (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hε1 hs0) (sq_nonneg M)).trans_eq (by ring)

private lemma eLpNorm_meshExtend_shift_coord_le [NeZero d] {Q : Set ℝᵈ}
    (hQ_bdd : Bornology.IsBounded Q) {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u) {M : ℝ} (hM : 0 ≤ M)
    (hH : discreteH10NormSq Q Λ hQ_bdd ε hε u ≤ M ^ 2) (r : Fin d) (t : ℝ) :
    eLpNorm (fun x ↦ meshExtend ε u (x + t • EuclideanSpace.single r (1 : ℝ)) -
      meshExtend ε u x) 2 volume ≤ ENNReal.ofReal ((|t| + Real.sqrt |t|) * M) := by
  let er : ℝᵈ := EuclideanSpace.single r (1 : ℝ)
  have hnn : ∀ t₀ : ℝ, 0 ≤ t₀ →
      eLpNorm (fun x ↦ meshExtend ε u (x + t₀ • er) - meshExtend ε u x) 2 volume ≤
        ENNReal.ofReal ((t₀ + Real.sqrt t₀) * M) := fun t₀ ht₀ ↦ by
    let m : ℕ := ⌊t₀ / ε⌋₊; let s : ℝ := t₀ - (m : ℝ) * ε
    have hmε : (m : ℝ) * ε ≤ t₀ := (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg ht₀ hε.le))
    have hsε : s < ε := by
      have := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (t₀ / ε)); dsimp [s, m]; linarith
    have hs_le : s ≤ t₀ := by dsimp [s]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hε.le]
    rw [show t₀ • er = ((m : ℝ) * ε) • er + s • er by rw [← add_smul]; congr 1; dsimp [s]; ring]
    exact (eLpNorm_translate_add_le (measurable_meshExtend ε u) _ _).trans <|
      (add_le_add (eLpNorm_meshExtend_shift_frac_le hQ_bdd hΛ_symm hΛ_basis hε hε1 hu hM hH r
        (sub_nonneg.mpr hmε) hsε)
        (eLpNorm_meshExtend_shift_int_le hQ_bdd hΛ_symm hΛ_basis hε hu hM hH r m)).trans <|
      (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs_le)
        hM)) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmε hM))).trans_eq <| by
          rw [← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg t₀) hM) (mul_nonneg ht₀ hM)]
          congr 1; ring
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]; exact hnn t ht
  · push Not at ht; rw [abs_of_neg ht]
    let f : ℝᵈ → ℝ := fun x ↦ meshExtend ε u (x + (-t) • er) - meshExtend ε u x
    have hf : AEStronglyMeasurable f volume := (((measurable_meshExtend ε u).comp
      (measurable_id.add_const _)).sub (measurable_meshExtend ε u)).aestronglyMeasurable
    rw [show (fun x ↦ meshExtend ε u (x + t • er) - meshExtend ε u x) = -(f ∘ (· + t • er)) by
          ext x; simp only [Pi.neg_apply, Function.comp_apply, f, add_assoc, ← add_smul,
            add_neg_cancel, zero_smul, add_zero]; ring,
      eLpNorm_neg, eLpNorm_comp_measurePreserving hf (measurePreserving_add_right volume _)]
    exact hnn (-t) (by linarith)

/-- Uniform $L^2(\mathbb{R}^d)$ translation-increment estimate for the piecewise-constant mesh
extension of a grid function with bounded discrete $W^{1,2}_0(Q_\varepsilon)$ seminorm at scale
$\varepsilon \in (0, 1]$. -/
theorem eLpNorm_meshExtend_translate_sub_le [NeZero d]
    {Q : Set ℝᵈ} (hQ_bdd : Bornology.IsBounded Q) {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u) {M : ℝ} (hM : 0 ≤ M)
    (hH : discreteH10NormSq Q Λ hQ_bdd ε hε u ≤ M ^ 2) (h : ℝᵈ) :
    eLpNorm (fun x ↦ meshExtend ε u (x + h) - meshExtend ε u x) 2 volume ≤
      ENNReal.ofReal ((d : ℝ) * (‖h‖ + Real.sqrt ‖h‖) * M) := by
  let part : ℕ → ℝᵈ := fun n ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < n), h i • EuclideanSpace.single i (1 : ℝ)
  have hpart_ind : ∀ n ≤ d,
      eLpNorm (fun x ↦ meshExtend ε u (x + part n) - meshExtend ε u x) 2 volume ≤
        (n : ℕ) • ENNReal.ofReal ((‖h‖ + Real.sqrt ‖h‖) * M) := fun n hn ↦ by
    induction n with
    | zero => rw [show part 0 = 0 by simp [part]]; simp
    | succ n ih =>
      let r : Fin d := ⟨n, hn⟩
      have hcl : |h r| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h r
      have h1 := (eLpNorm_meshExtend_shift_coord_le hQ_bdd hΛ_symm hΛ_basis hε hε1 hu hM hH r
        (h r)).trans <| ENNReal.ofReal_le_ofReal <|
          mul_le_mul_of_nonneg_right (add_le_add hcl (Real.sqrt_le_sqrt hcl)) hM
      rw [show part (n + 1) = part n + h r • EuclideanSpace.single r (1 : ℝ) by
        dsimp only [part]; rw [show Finset.univ.filter (fun i : Fin d ↦ i.1 < n + 1) =
          insert r (Finset.univ.filter (fun i : Fin d ↦ i.1 < n)) by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, r]; omega, Finset.sum_insert (by simp [r]), add_comm]]
      exact (eLpNorm_translate_add_le (measurable_meshExtend ε u) _ _).trans <|
        (add_le_add h1 (ih (Nat.le_of_succ_le hn))).trans_eq (by rw [succ_nsmul', add_comm])
  have hpart_d : part d = h := by
    ext j; change (EuclideanSpace.proj (𝕜 := ℝ) j) (part d) = h j; dsimp only [part]
    rw [show Finset.univ.filter (fun i : Fin d ↦ i.1 < d) = Finset.univ by ext i; simp, map_sum,
      Finset.sum_eq_single j (fun i _ hij ↦ by simp [EuclideanSpace.proj, EuclideanSpace.single,
        hij.symm]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [EuclideanSpace.proj, EuclideanSpace.single]
  exact (hpart_d ▸ hpart_ind d le_rfl).trans_eq <| by
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d), mul_assoc]

/-! ### 3. Joint discrete-to-continuum compactness on bounded Lipschitz domains -/

private lemma norm_sub_gridPoint_le_of_mem_gridCell {ε : ℝ} (hε : 0 < ε)
    {x : ℝᵈ} {k : ℤᵈ} (hx : x ∈ gridCell ε k) : ‖x - gridPoint ε k‖ ≤ ε * Real.sqrt d := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hε.le (Real.sqrt_nonneg d))
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact (Finset.sum_le_sum fun r _ ↦ by
    have hr := hx r; rw [PiLp.sub_apply, gridPoint_apply, Real.norm_eq_abs, sq_abs]
    have : |x r - ε * (k r : ℝ)| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (x r - ε * (k r : ℝ)), abs_nonneg (x r - ε * (k r : ℝ))] :
      ∑ r : Fin d, ‖(x - gridPoint ε k) r‖ ^ 2 ≤ ∑ _r : Fin d, ε ^ 2).trans_eq (by simp [mul_comm])

private lemma meshExtend_eq_zero_outside_ball {Q : Set ℝᵈ} {R : ℝ} (hQ_ball : Q ⊆ Metric.ball 0 R)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u)
    {x : ℝᵈ} (hx : x ∉ Metric.ball (0 : ℝᵈ) (R + Real.sqrt d + 1)) : meshExtend ε u x = 0 := by
  by_contra hne; let gp := gridPoint ε (meshIndex ε x)
  have hk : meshIndex ε x ∈ discreteGrid Q ε := by by_contra hnot; exact hne (hu _ hnot)
  have hgp : ‖gp‖ < R := mem_ball_zero_iff.mp (hQ_ball hk)
  have hdiff : ‖x - gp‖ ≤ Real.sqrt d := (norm_sub_gridPoint_le_of_mem_gridCell hε
    ((mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl)).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg d) hε1)
  have htri : ‖x‖ ≤ ‖x - gp‖ + ‖gp‖ := by simpa [sub_add_cancel] using norm_add_le (x - gp) gp
  exact hx (mem_ball_zero_iff.mpr (by linarith))

private lemma ae_eq_zero_compl_of_tendsto_meshExtend [NeZero d]
    {Q : Set ℝᵈ} (hQ : IsBoundedLipschitzDomain Q) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) {u : ℕ → ℤᵈ → ℝ} (hu : ∀ n, IsSupportedOnGrid Q (ε n) (u n))
    {U_Lp : ℕ → Lp ℝ 2 volume} (hU_ae : ∀ n, (U_Lp n : ℝᵈ → ℝ) =ᵐ[volume] meshExtend (ε n) (u n))
    {U_top : Lp ℝ 2 volume} (hU_lim : Tendsto U_Lp atTop (𝓝 U_top)) :
    ∀ᵐ x ∂volume, x ∉ Q → U_top x = 0 := by
  have hfr : ∀ᵐ x ∂volume, x ∉ frontier Q := by
    rw [ae_iff]; simpa using volume_frontier_eq_zero_of_isBoundedLipschitzDomain hQ
  by_cases hQne : Q.Nonempty
  · let V : ℕ → Set ℝᵈ := fun m ↦ {x | 1 / ((m : ℝ) + 1) < Metric.infDist x (closure Q)}
    have hVo : ∀ m, IsOpen (V m) := fun m ↦
      isOpen_lt continuous_const (Metric.continuous_infDist_pt (closure Q))
    have hV0 : ∀ m, ∀ᵐ x ∂volume, x ∈ V m → U_top x = 0 := fun m ↦ by
      have hev : ∀ᶠ n in atTop, ∀ x ∈ V m, meshExtend (ε n) (u n) x = 0 := by
        filter_upwards [hε_lim.eventually (Iio_mem_nhds
          (show (0 : ℝ) < 1 / (((m : ℝ) + 1) * (Real.sqrt d + 1)) by positivity))] with n hn x hxV
        change 1 / ((m : ℝ) + 1) < Metric.infDist x (closure Q) at hxV; by_contra hne
        have hk : meshIndex (ε n) x ∈ discreteGrid Q (ε n) := by
          by_contra hnot; exact hne (hu n _ hnot)
        have hinf : Metric.infDist x (closure Q) ≤ ε n * Real.sqrt d :=
          (Metric.infDist_le_dist_of_mem (subset_closure (mem_discreteGrid.mp hk))).trans <| by
            rw [dist_eq_norm]; exact norm_sub_gridPoint_le_of_mem_gridCell (hε n)
              ((mem_gridCell_iff_meshIndex_eq (hε n) x _).mpr rfl)
        have h1 : ε n * (Real.sqrt d + 1) < 1 / ((m : ℝ) + 1) := by
          have := mul_lt_mul_of_pos_right hn (show (0 : ℝ) < Real.sqrt d + 1 by positivity)
          linarith [show 1 / (((m : ℝ) + 1) * (Real.sqrt d + 1)) * (Real.sqrt d + 1) =
              1 / ((m : ℝ) + 1) by
            field_simp [(by positivity : ((m : ℝ) + 1) * (Real.sqrt d + 1) ≠ 0)]]
        nlinarith [hε n]
      refine (ae_restrict_iff' (hVo m).measurableSet).mp
        ((eLpNorm_eq_zero_iff (p := 2) (by norm_num)).mp <| le_antisymm
          (le_of_tendsto_of_tendsto tendsto_const_nhds (by
            simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : Lp ℝ 2 volume)).comp
              (show Tendsto (fun n ↦ U_top - U_Lp n) atTop (𝓝 0) by
                simpa using (tendsto_const_nhds (x := U_top)).sub hU_lim)) ?_) zero_le)
      filter_upwards [hev] with n hn
      have hs : (U_top : ℝᵈ → ℝ) =ᵐ[volume.restrict (V m)] fun x ↦ U_top x - U_Lp n x := by
        filter_upwards [ae_restrict_of_ae (hU_ae n), ae_restrict_mem (hVo m).measurableSet]
          with x hxU hxV; rw [hxU, hn x hxV, sub_zero]
      rw [eLpNorm_congr_ae hs]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq <|
        (eLpNorm_congr_ae (Lp.coeFn_sub U_top (U_Lp n)).symm).trans (Lp.eNorm_def _).symm
    filter_upwards [ae_all_iff.mpr hV0, hfr] with x hxV hxfr hxQ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt ((isClosed_closure.notMem_iff_infDist_pos
      (hQne.mono subset_closure)).mp fun hc ↦ hxfr ⟨hc, by rwa [hQ.isOpen.interior_eq]⟩)
    exact hxV m hm
  · rw [Set.not_nonempty_iff_eq_empty] at hQne
    have h0 : U_top = 0 := tendsto_nhds_unique hU_lim <|
      (tendsto_const_nhds (x := (0 : Lp ℝ 2 volume))).congr fun n ↦ (Lp.ext <| by
        filter_upwards [hU_ae n, Lp.coeFn_zero ℝ 2 volume] with x hx h0
        rw [hx, h0, meshExtend_def]; exact hu n _ (by simp [hQne])).symm
    filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx _; rw [h0]; exact hx

private lemma tendsto_testDiffQuot_Lp {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) (ψ : 𝓓((⊤ : Opens ℝᵈ), ℝ)) (r : Fin d)
    (Dn_m : ∀ n, MemLp (fun x ↦ (ψ (x - ε n • EuclideanSpace.single r (1 : ℝ)) - ψ x) / ε n)
      2 volume)
    (g₀_m : MemLp (fun x ↦ -fderiv ℝ (ψ : ℝᵈ → ℝ) x (EuclideanSpace.single r (1 : ℝ))) 2 volume) :
    Tendsto (fun n ↦ (Dn_m n).toLp _) atTop (𝓝 (g₀_m.toLp _)) := by
  let er : ℝᵈ := EuclideanSpace.single r (1 : ℝ); have her : ‖er‖ = 1 := by simp [er]
  let K₁ : Set ℝᵈ := Metric.cthickening 1 (tsupport (ψ : _ → ℝ))
  let Dn : ℕ → ℝᵈ → ℝ := fun n x ↦ (ψ (x - ε n • er) - ψ x) / ε n
  let g₀ : ℝᵈ → ℝ := fun x ↦ -fderiv ℝ (ψ : _ → ℝ) x er
  rw [Metric.tendsto_nhds]; intro η hη
  let V := Real.sqrt (volume.real K₁); let η' := η / (2 * (V + 1))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp
    ((ψ.hasCompactSupport.fderiv ℝ).uniformContinuous_of_continuous
      (ψ.contDiff.continuous_fderiv (by simp))) η' (by positivity)
  filter_upwards [hε_lim.eventually (Iio_mem_nhds (lt_min zero_lt_one hδ₁_pos))] with n hn
  have hpt : ∀ x : ℝᵈ, ‖Dn n x - g₀ x‖ ≤ η' := fun x ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := (ψ : _ → ℝ))
      (φ := fderiv ℝ (ψ : _ → ℝ) x) (C := η') (s := segment ℝ x (x - ε n • er))
      (fun y _ ↦ (ψ.contDiff.differentiable (by simp)).differentiableAt) (fun y hy ↦ by
        rcases segment_eq_image ℝ x _ ▸ hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩; rw [← dist_eq_norm]
        refine (hδ₁ ?_).le
        rw [dist_eq_norm, show (1 - t) • x + t • (x - ε n • er) - x = (-(t * ε n)) • er by module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg ht0 (hε n).le), her,
          mul_one]
        exact (mul_le_of_le_one_left (hε n).le ht1).trans_lt (hn.trans_le (min_le_right _ _)))
      (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    rw [show ψ (x - ε n • er) - ψ x - fderiv ℝ (ψ : _ → ℝ) x ((x - ε n • er) - x) =
          ε n * (Dn n x - g₀ x) by
        rw [show (x - ε n • er) - x = -(ε n • er) by abel, map_neg, map_smul]
        simp [Dn, g₀, smul_eq_mul]; field_simp [(hε n).ne'],
      show η' * ‖(x - ε n • er) - x‖ = η' * ε n by
        rw [show (x - ε n • er) - x = -(ε n • er) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hε n), her, mul_one],
      Real.norm_eq_abs, abs_mul, abs_of_pos (hε n), ← Real.norm_eq_abs] at hmvt
    exact le_of_mul_le_mul_left (by linarith) (hε n)
  have hsd : ∀ x ∉ K₁, Dn n x - g₀ x = 0 := fun x hx ↦ by
    have hts : tsupport (ψ : _ → ℝ) ⊆ K₁ := Metric.self_subset_cthickening _
    have h2 : (ψ : _ → ℝ) (x - ε n • er) = 0 := image_eq_zero_of_notMem_tsupport fun hc ↦ hx <|
      Metric.closedBall_subset_cthickening hc 1 <| by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hε n), her, mul_one]; exact (hn.trans_le (min_le_left _ _)).le
    simp [Dn, g₀, image_eq_zero_of_notMem_tsupport fun hc ↦ hx (hts hc), h2,
      (notMem_tsupport_iff_eventuallyEq.mp fun hc ↦ hx (hts hc)).fderiv_eq]
  have hnl : ‖(Dn_m n).toLp _ - g₀_m.toLp _‖ ≤ η' * V := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    have : IsFiniteMeasure (volume.restrict K₁) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact ψ.hasCompactSupport.isCompact.isBounded.cthickening.measure_lt_top⟩
    have hsq : ‖(Dn_m n).toLp _ - g₀_m.toLp _‖ ^ 2 = ∫ x in K₁, ‖Dn n x - g₀ x‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq,
        ← integral_indicator Metric.isClosed_cthickening.measurableSet]
      refine integral_congr_ae (((Lp.coeFn_sub ((Dn_m n).toLp _) (g₀_m.toLp _)).and
          ((Dn_m n).coeFn_toLp.and g₀_m.coeFn_toLp)).mono fun x ⟨hsub, hd, hg⟩ ↦ ?_)
      dsimp only; rw [hsub, Pi.sub_apply, hd, hg]
      by_cases hx : x ∈ K₁ <;> [rw [Set.indicator_of_mem hx];
        rw [Set.indicator_of_notMem hx, hsd x hx, norm_zero, zero_pow two_ne_zero]]
    have hint_le : ∫ x in K₁, ‖Dn n x - g₀ x‖ ^ 2 ≤ (η' * V) ^ 2 := by
      dsimp only [V]; rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
      exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_const (η' ^ 2)) (Eventually.of_forall fun x ↦
          pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2)).trans_eq
        (by simp [Measure.real, Measure.restrict_apply, mul_comm])
    simpa only [sq] using hsq.trans_le hint_le
  rw [dist_eq_norm]
  exact hnl.trans_lt <| (show η' * V = η * V / (2 * (V + 1)) by dsimp [η']; ring) ▸
    ((div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (lt_add_one V) hη)
      (by positivity)).trans_eq (by field_simp [(by positivity : (0 : ℝ) < V + 1).ne'])).trans
        (half_lt_self hη)

private lemma hasWeakLineDerivOn_top_of_discrete_limits {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) {u : ℕ → ℤᵈ → ℝ} {U_Lp : ℕ → Lp ℝ 2 volume}
    (hU_ae : ∀ n, (U_Lp n : ℝᵈ → ℝ) =ᵐ[volume] meshExtend (ε n) (u n))
    {U_top : Lp ℝ 2 volume} (hU_lim : Tendsto U_Lp atTop (𝓝 U_top)) (r : Fin d)
    {D_Lp : ℕ → Lp ℝ 2 volume} (hD_ae : ∀ n, (D_Lp n : ℝᵈ → ℝ) =ᵐ[volume]
      meshExtend (ε n) (latticeDiffOp (ε n) (Pi.single r 1) (u n))) {G_top : Lp ℝ 2 volume}
    (hD_weak : ∀ W : Lp ℝ 2 volume, Tendsto (fun n ↦ ⟪D_Lp n, W⟫_ℝ) atTop (𝓝 ⟪G_top, W⟫_ℝ)) :
    HasWeakLineDerivOn volume (⊤ : Opens ℝᵈ) (U_top : ℝᵈ → ℝ) (G_top : ℝᵈ → ℝ)
      (EuclideanSpace.single r (1 : ℝ)) := by
  let er : ℝᵈ := EuclideanSpace.single r (1 : ℝ); rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, (Lp.memLp U_top).locallyIntegrable (by norm_num) |>.locallyIntegrableOn _,
    (Lp.memLp G_top).locallyIntegrable (by norm_num) |>.locallyIntegrableOn _, fun ψ ↦ ?_⟩
  have hψ_m : MemLp (ψ : _ → ℝ) 2 volume :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hg₀_m : MemLp (fun x ↦ -fderiv ℝ (ψ : _ → ℝ) x er) 2 volume :=
    ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).neg
      |>.memLp_of_hasCompactSupport (HasCompactSupport.intro ψ.hasCompactSupport.isCompact
        fun x hx ↦ by simp [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq])
  have hψs_m : ∀ n, MemLp (fun x ↦ (ψ : _ → ℝ) (x - ε n • er)) 2 volume := fun n ↦
    (ψ.continuous.comp (continuous_id.sub continuous_const)).memLp_of_hasCompactSupport <|
      HasCompactSupport.intro (ψ.hasCompactSupport.isCompact.image (continuous_id.add
        continuous_const)) fun x hx ↦ image_eq_zero_of_notMem_tsupport (f := (ψ : _ → ℝ)) fun hm ↦
          hx ⟨x - ε n • er, hm, sub_add_cancel _ _⟩
  have hDn_m : ∀ n, MemLp (fun x ↦ (ψ (x - ε n • er) - ψ x) / ε n) 2 volume := fun n ↦ by
    simpa only [div_eq_inv_mul, Pi.sub_apply] using ((hψs_m n).sub hψ_m).const_mul (ε n)⁻¹
  have hIBP : ∀ n, ⟪D_Lp n, hψ_m.toLp _⟫_ℝ = ⟪U_Lp n, (hDn_m n).toLp _⟫_ℝ := fun n ↦ by
    have hgp : gridPoint (ε n) (Pi.single r 1) = ε n • er := by
      ext i; by_cases h : i = r <;> [subst h; skip] <;> simp [er, EuclideanSpace.single, *]
    have hmp := measurePreserving_add_right volume (ε n • er)
    have hemb := (MeasurableEquiv.addRight (ε n • er)).measurableEmbedding
    have hB : Integrable (fun x ↦ meshExtend (ε n) (u n) x * ψ x) volume :=
      ((Lp.memLp (U_Lp n)).ae_eq (hU_ae n)).integrable_mul hψ_m
    have hBs : Integrable (fun x ↦ meshExtend (ε n) (u n) x * ψ (x - ε n • er)) volume :=
      ((Lp.memLp (U_Lp n)).ae_eq (hU_ae n)).integrable_mul (hψs_m n)
    have hA : Integrable (fun x ↦ meshExtend (ε n) (u n) (x + ε n • er) * ψ x) volume := by
      simpa only [Function.comp_def, add_sub_cancel_right] using
        (hmp.integrable_comp_emb hemb).mpr hBs
    rw [show ⟪D_Lp n, hψ_m.toLp _⟫_ℝ = ∫ x, (1 / ε n) *
          (meshExtend (ε n) (u n) (x + ε n • er) * ψ x - meshExtend (ε n) (u n) x * ψ x) by
        rw [L2.inner_def]; refine integral_congr_ae (((hD_ae n).and hψ_m.coeFn_toLp).mono
          fun x ⟨hd, hp⟩ ↦ ?_)
        dsimp only; rw [RCLike.inner_apply, conj_trivial, hd, hp, meshExtend_latticeDiffOp (hε n),
          hgp]; ring,
      show ⟪U_Lp n, (hDn_m n).toLp _⟫_ℝ = ∫ x, (1 / ε n) *
          (meshExtend (ε n) (u n) x * ψ (x - ε n • er) - meshExtend (ε n) (u n) x * ψ x) by
        rw [L2.inner_def]; refine integral_congr_ae (((hU_ae n).and (hDn_m n).coeFn_toLp).mono
          fun x ⟨hu', hd⟩ ↦ ?_)
        dsimp only; rw [RCLike.inner_apply, conj_trivial, hu', hd]; ring,
      integral_const_mul, integral_const_mul, integral_sub hA hB, integral_sub hBs hB]
    congr 2; simpa only [Function.comp_def, add_sub_cancel_right] using
      hmp.integral_comp hemb (fun y ↦ meshExtend (ε n) (u n) y * ψ (y - ε n • er))
  have hlim_r : Tendsto (fun n ↦ ⟪D_Lp n, hψ_m.toLp _⟫_ℝ) atTop
      (𝓝 (∫ x, (ψ : _ → ℝ) x • G_top x)) := by
    convert hD_weak (hψ_m.toLp _) using 2; rw [L2.inner_def]
    exact integral_congr_ae (hψ_m.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, smul_eq_mul])
  have hlim_l : Tendsto (fun n ↦ ⟪D_Lp n, hψ_m.toLp _⟫_ℝ) atTop
      (𝓝 (-∫ x, lineDeriv ℝ (ψ : _ → ℝ) x er • U_top x)) := by
    convert (hU_lim.inner (tendsto_testDiffQuot_Lp hε hε_lim ψ r hDn_m hg₀_m)).congr
      fun n ↦ (hIBP n).symm using 2
    rw [L2.inner_def, ← integral_neg]
    exact integral_congr_ae (hg₀_m.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hx]
      simp only [smul_eq_mul,
        (ψ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]; ring)
  linarith [tendsto_nhds_unique hlim_l hlim_r]

private lemma separableSpace_prod_Lp :
    SeparableSpace (PiLp 2 (fun _ : Fin d ⊕ Fin d ↦ Lp ℝ 2 (volume : Measure ℝᵈ))) := by
  have : MeasurableSpace.CountablyGenerated ℝᵈ := by
    obtain ⟨b, hb_cnt, -, hb_gen⟩ := TopologicalSpace.exists_countable_basis ℝᵈ
    exact ⟨b, hb_cnt, (BorelSpace.measurable_eq (α := ℝᵈ)).trans hb_gen.borel_eq_generateFrom⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure ℝᵈ)) :=
    MeasureTheory.Lp.SecondCountableTopology
  exact (WithLp.equiv 2 (Fin d ⊕ Fin d → Lp ℝ 2 (volume : Measure ℝᵈ))).symm.surjective.denseRange
    |>.separableSpace (PiLp.continuous_toLp 2 _)

private lemma setIntegral_mul_eq_inner_indicator {Q : Set ℝᵈ} (hQ_meas : MeasurableSet Q)
    {f g : ℝᵈ → ℝ} {F : Lp ℝ 2 volume} (hF : (F : ℝᵈ → ℝ) =ᵐ[volume.restrict Q] f)
    (hg : MemLp g 2 (volume.restrict Q)) :
    ∫ x in Q, f x * g x = ⟪F, ((memLp_indicator_iff_restrict
      hQ_meas.nullMeasurableSet).mpr hg).toLp (Q.indicator g)⟫_ℝ := by
  have hg_ind := (memLp_indicator_iff_restrict hQ_meas.nullMeasurableSet).mpr hg
  rw [show ∫ x in Q, f x * g x = ∫ x in Q, F x * g x from
      integral_congr_ae (hF.symm.mono fun x hx ↦ by dsimp only; rw [hx]),
    L2.inner_def, ← integral_indicator hQ_meas]
  refine integral_congr_ae (hg_ind.coeFn_toLp.mono fun x hge ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, hge]
  by_cases hx : x ∈ Q <;> [simp [hx, mul_comm]; simp [hx]]

/-- Joint discrete-to-continuum compactness on a bounded Lipschitz domain $Q \subseteq \mathbb{R}^d$
($d \ge 1$): any sequence of discrete $W^{1,2}_0(Q_{\varepsilon_n})$ functions with uniformly
bounded discrete $W^{1,2}_0$ seminorms and uniformly $L^2(\mathbb{R}^d)$-bounded discrete fluxes
admits a subsequence converging strongly in $L^2(Q)$ to some $u_0 \in W^{1,2}_0(Q)$, whose
coordinate difference quotients converge weakly in $L^2(Q)$ to $\nabla u_0$ and whose fluxes
converge weakly in $L^2(Q)$. -/
theorem exists_subseq_discrete_compactness [NeZero d]
    {Q : Set ℝᵈ} (hQ : IsBoundedLipschitzDomain Q) {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) {u : ℕ → ℤᵈ → ℝ}
    (hu : ∀ n, IsSupportedOnGrid Q (ε n) (u n)) {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ n, discreteH10NormSq Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 (ε n) (hε n) (u n) ≤
      M ^ 2)
    {ξ : ℕ → Fin d → ℤᵈ → ℝ}
    (hξ_supp : ∀ n r k,
      k ∉ discreteClosureFinset Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 (hε n) → ξ n r k = 0)
    {M_ξ : ℝ} (hM_ξ : 0 ≤ M_ξ)
    (hξ_bd : ∀ n r, eLpNorm (meshExtend (ε n) (ξ n r)) 2 volume ≤ ENNReal.ofReal M_ξ) :
    ∃ (u₀ : W1p0 volume ⟨Q, hQ.isOpen⟩ 2)
      (p : Fin d → Lp ℝ 2 (volume.restrict Q))
      (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ eLpNorm
        (fun x ↦ meshExtend (ε (φ n)) (u (φ n)) x -
          W1p.value (u₀ : W1p volume ⟨Q, hQ.isOpen⟩ 2) x)
        2 (volume.restrict Q)) atTop (𝓝 0) ∧
      (∀ (r : Fin d) (g : ℝᵈ → ℝ), MemLp g 2 (volume.restrict Q) →
        Tendsto (fun n ↦ ∫ x in Q,
          meshExtend (ε (φ n)) (latticeDiffOp (ε (φ n)) (Pi.single r 1) (u (φ n))) x * g x)
          atTop (𝓝 (∫ x in Q, W1p.gradient (u₀ : W1p volume ⟨Q, hQ.isOpen⟩ 2) x r * g x))) ∧
      (∀ (r : Fin d) (g : ℝᵈ → ℝ), MemLp g 2 (volume.restrict Q) →
        Tendsto (fun n ↦ ∫ x in Q, meshExtend (ε (φ n)) (ξ (φ n) r) x * g x)
          atTop (𝓝 (∫ x in Q, p r x * g x))) := by
  have hQ_bdd : Bornology.IsBounded Q := (isBoundedLipschitzDomain_iff.mp hQ).1
  obtain ⟨R₀, hR₀⟩ := hQ_bdd.subset_ball (0 : ℝᵈ)
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hQ_ball : Q ⊆ Metric.ball 0 R := hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hε_lim.eventually (Iio_mem_nhds zero_lt_one))
  have hU_m : ∀ n, MemLp (meshExtend (ε n) (u n)) 2 volume := fun n ↦
    memLp_meshExtend_of_finset_supp (hε n) (S := discreteGridFinset Q hQ_bdd (hε n))
      fun k hk ↦ hu n k fun hc ↦ hk (mem_discreteGridFinset.mpr hc)
  have hD_m : ∀ n r,
      MemLp (meshExtend (ε n) (latticeDiffOp (ε n) (Pi.single r 1) (u n))) 2 volume :=
    fun n r ↦ memLp_meshExtend_of_finset_supp (hε n) (S := discreteClosureFinset Q Λ hQ_bdd (hε n))
      fun k hk ↦ latticeDiffOp_eq_zero_of_notMem_closure hΛ_symm (hu n) (hΛ_basis r).1
        fun hc ↦ hk (mem_discreteClosureFinset.mpr hc)
  have hXi_m : ∀ n r, MemLp (meshExtend (ε n) (ξ n r)) 2 volume := fun n r ↦
    memLp_meshExtend_of_finset_supp (hε n) (hξ_supp n r)
  let U_Lp : ℕ → Lp ℝ 2 volume := fun n ↦ (hU_m n).toLp _
  let D_Lp : ℕ → Fin d → Lp ℝ 2 volume := fun n r ↦ (hD_m n r).toLp _
  let Xi_Lp : ℕ → Fin d → Lp ℝ 2 volume := fun n r ↦ (hXi_m n r).toLp _
  let S : Set (Lp ℝ 2 volume) := Set.range fun n : ℕ ↦ U_Lp (n + N₀)
  have hS_supp : ∀ f ∈ S, ∀ᵐ x ∂volume, x ∉ Metric.ball (0 : ℝᵈ) (R + Real.sqrt d + 1) → f x = 0 :=
    by rintro _ ⟨n, rfl⟩; filter_upwards [(hU_m (n + N₀)).coeFn_toLp] with x hx hxB
       rw [hx]; exact meshExtend_eq_zero_outside_ball hQ_ball (hε _)
         (hN₀ _ (Nat.le_add_left N₀ n)).le (hu _) hxB
  have hS_bdd : ∀ f ∈ S, eLpNorm f 2 volume ≤ ENNReal.ofReal ((2 * R + 1) * M) := by
    rintro _ ⟨n, rfl⟩
    rw [eLpNorm_congr_ae (hU_m (n + N₀)).coeFn_toLp, eLpNorm_meshExtend_sq_eq (hε _)
      (S := discreteGridFinset Q hQ_bdd (hε (n + N₀))) (fun k hk ↦ hu _ k fun hc ↦
        hk (mem_discreteGridFinset.mpr hc))]
    refine ENNReal.ofReal_le_ofReal <| (Real.sqrt_sq (mul_nonneg (by linarith : 0 ≤ 2 * R + 1)
      hM)) ▸ Real.sqrt_le_sqrt ?_
    have hp := discreteL2NormSq_le_mul_discreteH10NormSq hR_pos hQ_ball hQ_bdd hΛ_symm hΛ_basis
      (hε (n + N₀)) (hN₀ _ (Nat.le_add_left N₀ n)).le (hu (n + N₀))
    rw [discreteL2NormSq_def] at hp
    exact hp.trans <| (mul_le_mul_of_nonneg_left (hH _) (sq_nonneg _)).trans_eq (by ring)
  have hS_trans : ∀ η : ℝ≥0∞, 0 < η → ∃ δ > 0, ∀ f ∈ S, ∀ h : ℝᵈ,
      ‖h‖ < δ → eLpNorm (fun x ↦ f (x + h) - f x) 2 volume ≤ η := fun η hη ↦ by
    obtain ⟨η₀, hη₀_pos, hη₀_le⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ ENNReal.ofReal η₀ ≤ η := by
      cases η with
      | top => exact ⟨1, one_pos, le_top⟩
      | coe a => exact ⟨a, by exact_mod_cast hη, by simp⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    let c : ℝ := η₀ / (2 * (d : ℝ) * (M + 1)); have hc : 0 < c := by positivity
    refine ⟨min c (c ^ 2), lt_min hc (sq_pos_of_pos hc), ?_⟩; rintro _ ⟨n, rfl⟩ h hh
    have hhc : ‖h‖ ≤ c := (hh.trans_le (min_le_left _ _)).le
    have hhs : Real.sqrt ‖h‖ ≤ c :=
      (Real.sqrt_sq hc.le) ▸ Real.sqrt_le_sqrt (hh.trans_le (min_le_right _ _)).le
    have hae : (fun x ↦ U_Lp (n + N₀) (x + h) - U_Lp (n + N₀) x) =ᵐ[volume] fun x ↦
        meshExtend (ε (n + N₀)) (u (n + N₀)) (x + h) - meshExtend (ε (n + N₀)) (u (n + N₀)) x := by
      filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (hU_m (n + N₀)).coeFn_toLp, (hU_m (n + N₀)).coeFn_toLp] with x h1 h2
      dsimp only [Function.comp_def] at h1; rw [h1, h2]
    rw [eLpNorm_congr_ae hae]
    refine ((eLpNorm_meshExtend_translate_sub_le hQ_bdd hΛ_symm hΛ_basis (hε _)
      (hN₀ _ (Nat.le_add_left N₀ n)).le (hu _) hM (hH _) h).trans <|
        ENNReal.ofReal_le_ofReal ?_).trans hη₀_le
    have hden : 2 * (d : ℝ) * (M + 1) ≠ 0 := by positivity
    calc (d : ℝ) * (‖h‖ + Real.sqrt ‖h‖) * M ≤ (d : ℝ) * (c + c) * (M + 1) := by gcongr; linarith
      _ = η₀ := by dsimp only [c]; field_simp [hden]; ring
  obtain ⟨U_top, -, φ₁, hφ₁_mono, hU_lim₁⟩ :=
    (isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl ENNReal.ofNat_ne_top
      Metric.isBounded_ball hS_supp ENNReal.ofReal_ne_top hS_bdd hS_trans).tendsto_subseq
      (x := fun n ↦ U_Lp (n + N₀)) fun n ↦ subset_closure ⟨n, rfl⟩
  let ψ₁ : ℕ → ℕ := fun n ↦ φ₁ n + N₀
  have : SeparableSpace (PiLp 2 (fun _ : Fin d ⊕ Fin d ↦ Lp ℝ 2 (volume : Measure ℝᵈ))) :=
    separableSpace_prod_Lp
  let X : ℕ → PiLp 2 (fun _ : Fin d ⊕ Fin d ↦ Lp ℝ 2 (volume : Measure ℝᵈ)) :=
    fun n ↦ WithLp.toLp 2 (Sum.elim (D_Lp (ψ₁ n)) (Xi_Lp (ψ₁ n)))
  have hX_bdd : ∀ n, ‖X n‖ ≤ Real.sqrt ((d : ℝ) * (M ^ 2 + M_ξ ^ 2)) := fun n ↦ by
    have hD_n : ∀ r, ‖D_Lp (ψ₁ n) r‖ ≤ M := fun r ↦ (Lp.norm_toLp _ _).trans_le <|
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNorm_meshExtend_latticeDiffOp_volume_le
        hQ_bdd hΛ_symm (hε _) (hu _) (hΛ_basis r).1 hM (hH _))).trans_eq (ENNReal.toReal_ofReal hM)
    have hXi_n : ∀ r, ‖Xi_Lp (ψ₁ n) r‖ ≤ M_ξ := fun r ↦ (Lp.norm_toLp _ _).trans_le <|
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hξ_bd _ r)).trans_eq (ENNReal.toReal_ofReal hM_ξ)
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Real.sq_sqrt (by positivity)]
    simp only [X, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ r : Fin d, ‖D_Lp (ψ₁ n) r‖ ^ 2 ≤ (d : ℝ) * M ^ 2 :=
      (Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hD_n r) 2).trans_eq (by simp)
    have h2 : ∑ r : Fin d, ‖Xi_Lp (ψ₁ n) r‖ ^ 2 ≤ (d : ℝ) * M_ξ ^ 2 :=
      (Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hXi_n r) 2).trans_eq (by simp)
    linarith
  obtain ⟨X₀, φ₂, hφ₂_mono, hX_weak⟩ := exists_subseq_weak_tendsto_of_bdd hX_bdd
  let φ : ℕ → ℕ := ψ₁ ∘ φ₂
  have hφ_mono : StrictMono φ :=
    (show StrictMono ψ₁ from fun _ _ h ↦ Nat.add_lt_add_right (hφ₁_mono h) N₀).comp hφ₂_mono
  have hU_lim : Tendsto (fun n ↦ U_Lp (φ n)) atTop (𝓝 U_top) :=
    hU_lim₁.comp hφ₂_mono.tendsto_atTop
  let G_top : Fin d → Lp ℝ 2 volume := fun r ↦ X₀ (Sum.inl r)
  let P_top : Fin d → Lp ℝ 2 volume := fun r ↦ X₀ (Sum.inr r)
  have hci : ∀ (Z : PiLp 2 (fun _ : Fin d ⊕ Fin d ↦ Lp ℝ 2 (volume : Measure ℝᵈ)))
      (j : Fin d ⊕ Fin d) (W : Lp ℝ 2 volume), ⟪Z, WithLp.toLp 2 (Pi.single j W)⟫_ℝ = ⟪Z j, W⟫_ℝ :=
    fun Z j W ↦ by classical rw [PiLp.inner_apply, Finset.sum_eq_single j
      (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
  have hD_w : ∀ (r : Fin d) (W : Lp ℝ 2 volume),
      Tendsto (fun n ↦ ⟪D_Lp (φ n) r, W⟫_ℝ) atTop (𝓝 ⟪G_top r, W⟫_ℝ) := fun r W ↦ by
    simpa only [hci, X, G_top, φ, Function.comp_apply, Sum.elim_inl] using
      hX_weak (WithLp.toLp 2 (Pi.single (Sum.inl r) W))
  have hXi_w : ∀ (r : Fin d) (W : Lp ℝ 2 volume),
      Tendsto (fun n ↦ ⟪Xi_Lp (φ n) r, W⟫_ℝ) atTop (𝓝 ⟪P_top r, W⟫_ℝ) := fun r W ↦ by
    simpa only [hci, X, P_top, φ, Function.comp_apply, Sum.elim_inr] using
      hX_weak (WithLp.toLp 2 (Pi.single (Sum.inr r) W))
  have hvol_top : (volume : Measure ℝᵈ).restrict ((⊤ : Opens ℝᵈ) : Set ℝᵈ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  let U_top_top : Lp ℝ 2 (volume.restrict ((⊤ : Opens ℝᵈ) : Set ℝᵈ)) :=
    castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) hvol_top.symm U_top
  let g_vec : ℝᵈ → ℝᵈ := fun x ↦ ∑ r : Fin d, (G_top r x) • EuclideanSpace.single r (1 : ℝ)
  have hg_m : MemLp g_vec 2 volume := by
    have haux : ∀ s : Finset (Fin d),
        MemLp (fun x ↦ ∑ r ∈ s, G_top r x • EuclideanSpace.single r (1 : ℝ)) 2 volume := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s' ha ih =>
        have hm := ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (EuclideanSpace.single a (1 : ℝ))).comp_memLp (G_top a)
        convert hm.add ih using 1; ext x; simp [Finset.sum_insert ha]
    exact haux Finset.univ
  let g_Lp : Lp ℝᵈ 2 (volume.restrict ((⊤ : Opens ℝᵈ) : Set ℝᵈ)) :=
    castLpₗᵢ (𝕜 := ℝ) (E := ℝᵈ) (p := 2) hvol_top.symm (hg_m.toLp g_vec)
  have hg_ae : ∀ᵐ x ∂volume, g_Lp x = g_vec x :=
    hg_m.coeFn_toLp.mono fun x hx ↦ by rw [coeFn_castLpₗᵢ, hx]
  have hg_c : ∀ (x : ℝᵈ) (r : Fin d), g_vec x r = G_top r x := fun x r ↦ by
    change (EuclideanSpace.proj (𝕜 := ℝ) r) (g_vec x) = G_top r x; dsimp only [g_vec]
    rw [map_sum, Finset.sum_eq_single r (fun i _ hir ↦ by
      simp [EuclideanSpace.proj, EuclideanSpace.single, hir.symm])
      (fun h ↦ absurd (Finset.mem_univ r) h)]
    simp [EuclideanSpace.proj, EuclideanSpace.single]
  have hweak_top : HasWeakFDerivOn volume (⊤ : Opens ℝᵈ) (U_top_top : ℝᵈ → ℝ)
      (fun x ↦ innerSL ℝ (g_Lp x)) := by
    let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    refine b.hasWeakFDerivOn_of_forall (by
      rw [show (U_top_top : ℝᵈ → ℝ) = (U_top : ℝᵈ → ℝ) from
        funext fun x ↦ coeFn_castLpₗᵢ hvol_top.symm U_top x]
      exact ((Lp.memLp U_top).locallyIntegrable (by norm_num)).locallyIntegrableOn _) fun r ↦ ?_
    rw [show b r = EuclideanSpace.single r (1 : ℝ) by
      ext i; by_cases h : i = r <;> [subst h; skip] <;>
        simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, *]]
    refine ((hasWeakLineDerivOn_top_of_discrete_limits (fun n ↦ hε (φ n))
      (hε_lim.comp hφ_mono.tendsto_atTop) (fun n ↦ (hU_m (φ n)).coeFn_toLp) hU_lim r
      (fun n ↦ (hD_m (φ n) r).coeFn_toLp) (hD_w r)).congr_ae (Eventually.of_forall fun x ↦
        (coeFn_castLpₗᵢ hvol_top.symm U_top x).symm)).congr_ae_deriv ?_
    filter_upwards [ae_restrict_of_ae hg_ae] with x hxg
    change G_top r x = ⟪g_Lp x, EuclideanSpace.single r (1 : ℝ)⟫_ℝ
    rw [hxg, EuclideanSpace.inner_single_right, conj_trivial, one_mul, hg_c]
  let u_top : W1p volume (⊤ : Opens ℝᵈ) 2 := W1p.mk U_top_top g_Lp hweak_top
  let Ω : Opens ℝᵈ := ⟨Q, hQ.isOpen⟩
  let u₀ : W1p0 volume Ω 2 := ⟨W1p.restrictL (le_top : Ω ≤ ⊤) u_top,
    mem_w1p0Submodule_of_top_ae_eq_zero_compl hQ u_top <| by
      filter_upwards [ae_eq_zero_compl_of_tendsto_meshExtend hQ
        (fun n ↦ hε (φ n)) (hε_lim.comp hφ_mono.tendsto_atTop) (fun n ↦ hu (φ n))
        (fun n ↦ (hU_m (φ n)).coeFn_toLp) hU_lim] with x hx hxQ
      rw [W1p.value_mk, coeFn_castLpₗᵢ]; exact hx hxQ⟩
  let p : Fin d → Lp ℝ 2 (volume.restrict Q) := fun r ↦
    ((Lp.memLp (P_top r)).restrict Q).toLp (P_top r)
  refine ⟨u₀, p, φ, hφ_mono, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      have hs : Tendsto (fun n ↦ U_Lp (φ n) - U_top) atTop (𝓝 0) := by
        simpa using hU_lim.sub (tendsto_const_nhds (x := U_top))
      simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : Lp ℝ 2 volume)).comp hs)
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hae : (fun x ↦ meshExtend (ε (φ n)) (u (φ n)) x - W1p.value (u₀ : W1p volume Ω 2) x)
        =ᵐ[volume.restrict Q] ⇑(U_Lp (φ n) - U_top) := by
      filter_upwards [ae_restrict_of_ae (hU_m (φ n)).coeFn_toLp,
        W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) u_top,
        ae_restrict_of_ae (Lp.coeFn_sub (U_Lp (φ n)) U_top)] with x hxU hres hsub
      rw [hres, W1p.value_mk, coeFn_castLpₗᵢ, hsub, Pi.sub_apply, hxU]
    rw [eLpNorm_congr_ae hae]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq (Lp.eNorm_def _).symm
  · intro r g hg
    have hg_ae' : (G_top r : ℝᵈ → ℝ) =ᵐ[volume.restrict Q]
        fun x ↦ W1p.gradient (u₀ : W1p volume Ω 2) x r := by
      filter_upwards [W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) u_top, ae_restrict_of_ae hg_ae]
        with x hres hxg; rw [hres, W1p.gradient_mk, hxg, hg_c]
    simp_rw [setIntegral_mul_eq_inner_indicator hQ.isOpen.measurableSet
        (ae_restrict_of_ae (hD_m _ r).coeFn_toLp) hg,
      setIntegral_mul_eq_inner_indicator hQ.isOpen.measurableSet hg_ae' hg]
    exact hD_w r _
  · intro r g hg
    have hp_ae : (P_top r : ℝᵈ → ℝ) =ᵐ[volume.restrict Q] p r :=
      (((Lp.memLp (P_top r)).restrict Q).coeFn_toLp).symm
    simp_rw [setIntegral_mul_eq_inner_indicator hQ.isOpen.measurableSet
        (ae_restrict_of_ae (hXi_m _ r).coeFn_toLp) hg,
      setIntegral_mul_eq_inner_indicator hQ.isOpen.measurableSet hp_ae hg]
    exact hXi_w r _

end Helpers
end

end PaperLib.EllipticHomogenization
