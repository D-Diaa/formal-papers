module

public import PaperLib.Analysis.Sobolev.Anisotropic.LerayLions
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.DirichletAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
import PaperLib.Analysis.NonlinearPotentialPDE.SobolevSubsequence
import PaperLib.MeasureTheory.Function.VitaliConvergence
import PaperLib.Analysis.Sobolev.Anisotropic.Troisi
import PaperLib.Analysis.SpecificLimits.NonlinearIteration
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Bases

/-!
# Bounded Weak Solutions and Stampacchia $L^\infty$ Estimates for Anisotropic Leray–Lions Equations

This module proves existence of weak solutions in `AnisotropicSobolev.W1p0Aniso` to coercive
anisotropic Leray–Lions Dirichlet problems with bounded Carathéodory lower-order terms, together
with uniform Stampacchia $L^\infty$ a priori bounds in dimension `N ≥ 2` under standard Lean axioms.

## Main declarations

* `AnisotropicSobolev.exists_anisoLerayLionsWeakSol_bounded`: existence of a weak solution
  `u ∈ W1p0Aniso Omega p` obtained by passing to the limit along Galerkin approximations using
  separability of `W1p0Aniso`, Minty–Browder monotonicity, and pointwise `p_j`-Laplacian gradient
  convergence.
* `AnisotropicSobolev.exists_uniform_bound_of_isAnisoLerayLionsWeakSol`: uniform $L^\infty$ bound
  `|u(x)| ≤ C_inf` a.e. in `Omega` (`N ≥ 2`), where `C_inf` depends only on `N`, `Omega`, `p`,
  the coercivity constant `α`, and the bound `M_f` on `f` (independent of `Λ` and any `L^∞` bound
  on the lower-order term `B`).
* `AnisotropicSobolev.IsAnisoLerayLionsWeakSol.memLp_top_of_bounded_rhs`: `MemLp` membership in
  `L^∞(Omega)` for any weak solution with `f ∈ L^∞(Omega)` when `N ≥ 2` and `∀ j, 1 < p j`.

## References

* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier (Grenoble) **15** (1965), 189–258.
* M. Troisi, *Teoremi di inclusione per spazi di Sobolev non isotropi*, Ricerche Mat. **18**
  (1969), 3–24.
* A. Di Castro, *Existence and regularity results for anisotropic elliptic problems*, Adv.
  Nonlinear Stud. **9** (2009), 367–393.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace AnisotropicSobolev

open TauCeti
open PaperLib.AnisotropicSobolev

local instance instFactOneLeOfRealLLB {N : ℕ} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (j : Fin N) : Fact (1 ≤ ENNReal.ofReal (p j)) :=
  aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)

/-! ### Private flux, integrability, and functional helpers -/

section PrivateAux

private lemma tendsto_finset_sum' {ι κ : Type*} (s : Finset ι) {f : ι → κ → ℝ} {a : ι → ℝ}
    {l : Filter κ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private def pFlux (q ξ : ℝ) : ℝ := |ξ| ^ (q - 2) * ξ

private lemma pFlux_eq_pLaplaceVec (q ξ : ℝ) : pFlux q ξ = PDE.pLaplaceVec q ξ := by
  rw [pFlux, PDE.pLaplaceVec_def, Real.norm_eq_abs, smul_eq_mul]

private lemma continuous_pFlux {q : ℝ} (hq : 1 < q) : Continuous (pFlux q) := by
  simpa only [funext (pFlux_eq_pLaplaceVec q)] using PDE.continuous_pLaplaceVec (E := ℝ) hq

private lemma abs_pFlux {q : ℝ} (hq : 1 < q) (ξ : ℝ) : |pFlux q ξ| = |ξ| ^ (q - 1) := by
  simpa only [pFlux_eq_pLaplaceVec, Real.norm_eq_abs] using PDE.norm_pLaplaceVec hq ξ

private lemma pFlux_mul_self {q : ℝ} (hq : 1 < q) (ξ : ℝ) : pFlux q ξ * ξ = |ξ| ^ q := by
  simpa only [pFlux_eq_pLaplaceVec, RCLike.inner_apply, conj_trivial, mul_comm, Real.norm_eq_abs]
    using PDE.inner_pLaplaceVec_self hq ξ

private lemma pFlux_sub_pFlux_mul_sub_nonneg {q : ℝ} (hq : 1 < q) (ξ η : ℝ) :
    0 ≤ (pFlux q ξ - pFlux q η) * (ξ - η) := by
  simpa only [pFlux_eq_pLaplaceVec, RCLike.inner_apply, conj_trivial, mul_comm] using
    PDE.inner_pLaplaceVec_sub_nonneg hq ξ η

private lemma isFiniteMeasure_restrict_of_isBounded {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hOmega.measure_lt_top⟩

private lemma aestronglyMeasurable_caratheodory_val_grad {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {ξ : EuclideanSpace ℝ (Fin N) → Fin N → ℝ}
    (hξ : ∀ j, AEStronglyMeasurable (fun x ↦ ξ x j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    AEStronglyMeasurable (fun x ↦ B x (v x) (ξ x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨w, hw, hvw⟩ := hv.prodMk (aestronglyMeasurable_iff_aemeasurable.mpr
    (aemeasurable_pi_iff.mpr fun j ↦ (hξ j).aemeasurable))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n x ↦ B x (hw.approx n x).1 (hw.approx n x).2) (fun n ↦ ?_) ?_
  · have hcov :
        (⋃ q : (hw.approx n).range, hw.approx n ⁻¹' {(q : ℝ × (Fin N → ℝ))}) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨⟨_, (hw.approx n).mem_range_self x⟩, rfl⟩
    have : Countable (hw.approx n).range := Finset.countable_toSet _
    change AEStronglyMeasurable (fun x ↦ B x ((hw.approx n) x).1 ((hw.approx n) x).2) μ
    rw [← Measure.restrict_univ (μ := μ), ← hcov, aestronglyMeasurable_iUnion_iff]
    intro q
    refine (hB_meas q.1.1 q.1.2).aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem ((hw.approx n).measurableSet_fiber q)] with x (hx : _ = _)
    rw [hx]
  · filter_upwards [hvw] with x hx
    change Tendsto (fun n ↦ B x (hw.approx n x).1 (hw.approx n x).2) atTop
      (𝓝 (B x (v x, ξ x).1 (v x, ξ x).2))
    rw [show (v x, ξ x) = w x from hx]
    exact ((hB_cont x).tendsto (w x)).comp (hw.tendsto_approx x)

private lemma integrable_abs_rpow_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 0 < q) (g : Lp ℝ (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ |g x| ^ q) μ := by
  simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using
    (Lp.memLp g).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top

private lemma integral_abs_rpow_lp_eq_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 0 < q) (g : Lp ℝ (ENNReal.ofReal q) μ) :
    ‖g‖ ^ q = ∫ x, |g x| ^ q ∂μ := by
  rw [Lp.norm_def]
  simpa only [Real.norm_eq_abs] using
    PaperLib.MeasureTheory.eLpNorm_toReal_rpow_eq_integral hq (Lp.memLp g)

private lemma ennreal_holderConjugate_conj {q : ℝ} (hq : 1 < q) :
    (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (q / (q - 1))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  refine ENNReal.holderConjugate_iff.mpr ?_
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos (div_pos hq0 hq1),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show q⁻¹ + (q / (q - 1))⁻¹ = 1 by field_simp [hq0.ne', hq1.ne']; ring, ENNReal.ofReal_one]

private lemma norm_value_le_norm {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    ‖W1p0Aniso.value u‖ ≤ ‖u‖ := by
  have h1 : ‖W1p0Aniso.value u‖ ≤ ‖u.toW1pAniso.toW1p1‖ := by
    rw [W1p0Aniso.value_def, W1pAniso.value_def]; exact TauCeti.W1p.norm_value_le _
  rw [W1p0Aniso.norm_eq]
  linarith [Finset.sum_nonneg (s := Finset.univ)
    fun j _ ↦ norm_nonneg (W1p0Aniso.partialDerivLp u j)]

private lemma norm_partialDerivLp_le_norm {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) (j : Fin N) :
    ‖W1p0Aniso.partialDerivLp u j‖ ≤ ‖u‖ := by
  rw [W1p0Aniso.norm_eq]
  linarith [norm_nonneg u.toW1pAniso.toW1p1, Finset.single_le_sum
    (f := fun i : Fin N ↦ ‖W1p0Aniso.partialDerivLp u i‖)
    (fun i _ ↦ norm_nonneg _) (Finset.mem_univ j)]

private def llForm {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ) (u φ : W1p0Aniso Omega p) : ℝ :=
  (∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
    A j x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
      W1p0Aniso.partialDerivLp φ j x) +
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.value φ x

private lemma memLp_A_pFlux_of_grad {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] {Aj : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hA_meas : ∀ s, Measurable (fun x ↦ Aj x s)) (hA_cont : ∀ x, Continuous (Aj x))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hA_bdd : ∀ x s, |Aj x s| ≤ Λ)
    {j : Fin N} (hpj : 1 < p j) (u w : W1p0Aniso Omega p) :
    MemLp (fun x ↦ Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp w j x))
      (ENNReal.ofReal (p j / (p j - 1)))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (eLpNorm (fun x ↦ Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp w j x))
      (ENNReal.ofReal (p j / (p j - 1)))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal ≤
      Λ * ‖W1p0Aniso.partialDerivLp w j‖ ^ (p j - 1) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  set q := p j; set q' := q / (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hpj; have hqm1 : 0 < q - 1 := sub_pos.mpr hpj
  have hq'0 : 0 < q' := div_pos hq0 hqm1
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    Aj x (W1p0Aniso.value u x) * pFlux q (W1p0Aniso.partialDerivLp w j x)
  have haesm : AEStronglyMeasurable F μ :=
    (aestronglyMeasurable_caratheodory_val_grad (B := fun x s _ ↦ Aj x s) (ξ := fun _ _ ↦ 0)
      (fun s _ ↦ hA_meas s) (fun x ↦ (hA_cont x).comp continuous_fst)
      (Lp.aestronglyMeasurable _) (fun _ ↦ aestronglyMeasurable_const)).mul
      ((continuous_pFlux hpj).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
  have hdom_int : Integrable (fun x ↦ Λ ^ q' * |W1p0Aniso.partialDerivLp w j x| ^ q) μ :=
    (integrable_abs_rpow_lp hq0 _).const_mul (Λ ^ q')
  have hpt : ∀ x, ‖F x‖ ^ q' ≤ Λ ^ q' * |W1p0Aniso.partialDerivLp w j x| ^ q := fun x ↦ by
    dsimp only [F]
    rw [Real.norm_eq_abs, _root_.abs_mul, abs_pFlux hpj,
      Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hqm1.ne']
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hA_bdd x _) hq'0.le) (Real.rpow_nonneg (abs_nonneg _) _)
  have hint_norm : Integrable (fun x ↦ ‖F x‖ ^ q') μ :=
    hdom_int.mono' (haesm.norm.aemeasurable.pow_const q').aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt x)
  have hmem : MemLp F (ENNReal.ofReal q') μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hq'0).ne' ENNReal.ofReal_ne_top haesm, ENNReal.toReal_ofReal hq'0.le,
      lintegral_congr fun _ ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq'0.le],
      ← ofReal_integral_eq_lintegral_ofReal hint_norm
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨hmem, ?_⟩
  have hint_le : ∫ x, ‖F x‖ ^ q' ∂μ ≤ (Λ * ‖W1p0Aniso.partialDerivLp w j‖ ^ (q - 1)) ^ q' :=
    (integral_mono hint_norm hdom_int hpt).trans_eq (by
      rw [integral_const_mul, ← integral_abs_rpow_lp_eq_norm_rpow hq0,
        Real.mul_rpow hΛ (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hqm1.ne'])
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    ((PaperLib.MeasureTheory.eLpNorm_toReal_rpow_eq_integral hq'0 hmem).trans_le hint_le)
    (by positivity : 0 ≤ 1 / q')
  rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq'0.ne', Real.rpow_one,
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hq'0.ne', Real.rpow_one] at hpow

private lemma integrable_A_pFlux_mul {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] {Aj : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hA_meas : ∀ s, Measurable (fun x ↦ Aj x s)) (hA_cont : ∀ x, Continuous (Aj x))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hA_bdd : ∀ x s, |Aj x s| ≤ Λ)
    {j : Fin N} (hpj : 1 < p j) (u w φ : W1p0Aniso Omega p) :
    Integrable (fun x ↦
      Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp w j x) *
        W1p0Aniso.partialDerivLp φ j x)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp w j x) *
        W1p0Aniso.partialDerivLp φ j x| ≤
      Λ * ‖W1p0Aniso.partialDerivLp w j‖ ^ (p j - 1) * ‖W1p0Aniso.partialDerivLp φ j‖ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨hmem, hnorm⟩ := memLp_A_pFlux_of_grad hA_meas hA_cont hΛ hA_bdd hpj u w
  have hdφ : MemLp (W1p0Aniso.partialDerivLp φ j) (ENNReal.ofReal (p j)) μ := Lp.memLp _
  refine ⟨(PDE.integrable_inner_of_memLp hpj hdφ hmem).congr
    (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial]), ?_⟩
  change (eLpNorm _ _ μ).toReal ≤ _ at hnorm
  have hhol := PDE.abs_integral_mul_le_eLpNorm_mul hpj hdφ hmem
  rw [← Lp.norm_def, integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _),
    mul_comm] at hhol
  exact hhol.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

private lemma integrable_A_pFlux_mul_sub {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] {Aj : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hA_meas : ∀ s, Measurable (fun x ↦ Aj x s)) (hA_cont : ∀ x, Continuous (Aj x))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hA_bdd : ∀ x s, |Aj x s| ≤ Λ)
    {j : Fin N} (hpj : 1 < p j) (u w φ₁ φ₂ : W1p0Aniso Omega p) :
    Integrable (fun x ↦
      Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp w j x) *
        (W1p0Aniso.partialDerivLp φ₁ j x - W1p0Aniso.partialDerivLp φ₂ j x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  refine ((integrable_A_pFlux_mul hA_meas hA_cont hΛ hA_bdd hpj u w (φ₁ - φ₂)).1).congr ?_
  filter_upwards [Lp.coeFn_sub (W1p0Aniso.partialDerivLp φ₁ j)
    (W1p0Aniso.partialDerivLp φ₂ j)] with x hsub
  simp only [W1p0Aniso.partialDerivLp_sub, hsub, Pi.sub_apply]

private lemma integrable_bdd_mul_value {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_aesm : AEStronglyMeasurable g (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {M : ℝ} (hg_bdd : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), |g x| ≤ M)
    (φ : W1p0Aniso Omega p) :
    Integrable (fun x ↦ g x * W1p0Aniso.value φ x)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), g x * W1p0Aniso.value φ x| ≤
      M * ‖W1p0Aniso.value φ‖ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hφ_int : Integrable (W1p0Aniso.value φ) μ := memLp_one_iff_integrable.mp (Lp.memLp _)
  have hnorm_le : ∀ᵐ x ∂μ, ‖g x * W1p0Aniso.value φ x‖ ≤ M * ‖W1p0Aniso.value φ x‖ :=
    hg_bdd.mono fun x hx ↦ by
      simp only [Real.norm_eq_abs, _root_.abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hint := (hφ_int.norm.const_mul M).mono' (hg_aesm.mul (Lp.aestronglyMeasurable _)) hnorm_le
  refine ⟨hint, (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hint.norm (hφ_int.norm.const_mul M) hnorm_le).trans_eq ?_)⟩
  rw [integral_const_mul, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
    integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]

private lemma integrable_B_mul_of_bdd {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    {M : ℝ} (hB_bdd : ∀ x s ξ, |B x s ξ| ≤ M) (u φ : W1p0Aniso Omega p) :
    Integrable (fun x ↦
      B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
        W1p0Aniso.value φ x)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
        W1p0Aniso.value φ x| ≤ M * ‖W1p0Aniso.value φ‖ :=
  integrable_bdd_mul_value (aestronglyMeasurable_caratheodory_val_grad hB_meas hB_cont
    (Lp.aestronglyMeasurable _) (fun _ ↦ Lp.aestronglyMeasurable _))
    (Eventually.of_forall fun x ↦ hB_bdd x _ _) φ

end PrivateAux

/-! ### Existence of weak solutions on `W1p0Aniso` via Galerkin and Minty–Browder -/

section BoundedExistence

private lemma galerkin_norm_bound {N : ℕ} [NeZero N]
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j) (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {α Λ M_f : ℝ} (hα : 0 < α) (hΛ : α ≤ Λ) (hMf : 0 ≤ M_f)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s)) (hA_cont : ∀ j x, Continuous (A j x))
    (hA_bdd : ∀ j x s, α ≤ A j x s ∧ A j x s ≤ Λ) (hB_sign : ∀ x s ξ, 0 ≤ B x s ξ * s)
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M_f) :
    ∃ C_0 : ℝ, 0 < C_0 ∧ ∀ u : W1p0Aniso Omega p,
      llForm A B u u = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        f x * W1p0Aniso.value u x → ‖u‖ ≤ C_0 := by
  let j₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  obtain ⟨C_v, hCv_pos, hCv⟩ :=
    W1p0Aniso.exists_norm_value_le_mul_norm_partialDerivLp (p := p) hOmega j₀
  obtain ⟨C_n, hCn_pos, hCn⟩ := W1p0Aniso.exists_norm_le_mul_sum_norm_partialDerivLp
    (p := p) (Nat.pos_of_ne_zero (NeZero.ne N)) hOmega
  set K := M_f * C_v; have hK : 0 ≤ K := mul_nonneg hMf hCv_pos.le
  set B_j : Fin N → ℝ := fun j ↦ (2 * (K + 1) / α) ^ (1 / (p j - 1))
  set C_E : ℝ := (2 / α) * ∑ j : Fin N, K * B_j j
  have hCE : 0 ≤ C_E := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg hK (Real.rpow_nonneg (by positivity) _))
  set C_0 : ℝ := C_n * (∑ j : Fin N, (C_E + 1) ^ (1 / p j)) + 1
  refine ⟨C_0, by positivity, fun u heq ↦ ?_⟩
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hΛ_nn : 0 ≤ Λ := hα.le.trans hΛ
  have hA_abs : ∀ j x s, |A j x s| ≤ Λ := fun j x s ↦
    abs_le.mpr ⟨by linarith [(hA_bdd j x s).1], (hA_bdd j x s).2⟩
  have hA_ge : ∀ j : Fin N, α * ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j) ≤
      ∫ x, A j x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
        W1p0Aniso.partialDerivLp u j x ∂μ := fun j ↦ by
    have hp0 : 0 < p j := zero_lt_one.trans (hp j)
    rw [integral_abs_rpow_lp_eq_norm_rpow hp0, ← integral_const_mul]
    refine integral_mono_ae ((integrable_abs_rpow_lp hp0 _).const_mul α)
      (integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ_nn (hA_abs j) (hp j) u u u).1
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [mul_assoc (A j x _), pFlux_mul_self (hp j)]
    exact mul_le_mul_of_nonneg_right (hA_bdd j x _).1 (Real.rpow_nonneg (abs_nonneg _) _)
  have hB_ge : 0 ≤ ∫ x, B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
      W1p0Aniso.value u x ∂μ := integral_nonneg fun x ↦ hB_sign x _ _
  have hf_le : |∫ x, f x * W1p0Aniso.value u x ∂μ| ≤
      K * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ := by
    refine (integrable_bdd_mul_value hf_meas.aestronglyMeasurable
      (Eventually.of_forall hf_bdd) u).2.trans ((mul_le_mul_of_nonneg_left (hCv u) hMf).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun i : Fin N ↦ ‖W1p0Aniso.partialDerivLp u i‖)
      (fun i _ ↦ norm_nonneg _) (Finset.mem_univ j₀)) hK
  have hyoung : ∀ j : Fin N, K * ‖W1p0Aniso.partialDerivLp u j‖ ≤
      K * B_j j + (α / 2) * ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j) := fun j ↦ by
    set t := ‖W1p0Aniso.partialDerivLp u j‖; have ht : 0 ≤ t := norm_nonneg _
    have hqm1 : 0 < p j - 1 := sub_pos.mpr (hp j)
    rcases le_or_gt t (B_j j) with hle | hgt
    · linarith [mul_le_mul_of_nonneg_left hle hK,
        mul_nonneg (by positivity : 0 ≤ α / 2) (Real.rpow_nonneg ht (p j))]
    · have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hgt.le hqm1.le
      rw [show (B_j j) ^ (p j - 1) = 2 * (K + 1) / α by
        dsimp only [B_j]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqm1.ne', Real.rpow_one],
        div_le_iff₀ hα] at hpow
      have hmul : 2 * (K + 1) * t ≤ t ^ (p j) * α :=
        (mul_le_mul_of_nonneg_right hpow ht).trans_eq (by
          rw [mul_right_comm, ← Real.rpow_add_one
            (lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _) hgt).ne', sub_add_cancel])
      linarith [mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) ht,
        mul_nonneg hK (Real.rpow_nonneg (by positivity : 0 ≤ 2 * (K + 1) / α) (1 / (p j - 1))),
        mul_nonneg (by positivity : 0 ≤ α / 2) (Real.rpow_nonneg ht (p j))]
  have hsum_young : K * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ ≤
      (α / 2) * C_E + (α / 2) * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j) := by
    rw [Finset.mul_sum, Finset.mul_sum,
      show (α / 2) * C_E = ∑ j : Fin N, K * B_j j by dsimp only [C_E]; field_simp,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hyoung j
  have hll_ge : α * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j) ≤ llForm A B u u := by
    rw [llForm, Finset.mul_sum]; linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hA_ge j]
  have hsum_pow_le : ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j) ≤ C_E :=
    le_of_mul_le_mul_left (a := α / 2) (by
      have hf' := (le_abs_self (∫ x, f x * W1p0Aniso.value u x ∂μ)).trans hf_le
      linarith) (half_pos hα)
  have hsum_le : ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ ≤
      ∑ j : Fin N, (C_E + 1) ^ (1 / p j) := Finset.sum_le_sum fun j _ ↦ by
    have hp0 : 0 < p j := zero_lt_one.trans (hp j)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      ((Finset.single_le_sum (f := fun i : Fin N ↦ ‖W1p0Aniso.partialDerivLp u i‖ ^ (p i))
        (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j)).trans
        (hsum_pow_le.trans (le_add_of_nonneg_right zero_le_one))) (by positivity : 0 ≤ 1 / p j)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
  exact (hCn u).trans ((mul_le_mul_of_nonneg_left hsum_le hCn_pos.le).trans
    (by dsimp only [C_0]; linarith))

private lemma exists_strong_approx_in_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ → E) (hd : DenseRange d) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (u : E) :
    ∃ v : ℕ → E, (∀ k, v k ∈ Submodule.span ℝ (d '' Set.Iic (ψ k))) ∧ Tendsto v atTop (𝓝 u) := by
  classical
  have hi_ex : ∀ n : ℕ, ∃ i : ℕ, dist (d i) u < 1 / ((n : ℝ) + 1) := fun n ↦ by
    simpa only [dist_comm] using hd.exists_dist_lt u (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  choose idx hidx using hi_ex
  let S : ℕ → Finset ℕ := fun k ↦ (Finset.range (k + 1)).filter (fun n ↦ idx n ≤ ψ k)
  let v : ℕ → E := fun k ↦ if hS : (S k).Nonempty then d (idx ((S k).max' hS)) else 0
  refine ⟨v, fun k ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · dsimp only [v]
    split_ifs with hS
    · exact Submodule.subset_span ⟨idx ((S k).max' hS),
        (Finset.mem_filter.mp ((S k).max'_mem hS)).2, rfl⟩
    · exact Submodule.zero_mem _
  · obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨max N₀ (idx N₀), fun k hk ↦ ?_⟩
    have hmem : N₀ ∈ S k := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ((le_max_right _ _).trans hk).trans (hψ.id_le k)⟩
    have hne : (S k).Nonempty := ⟨N₀, hmem⟩
    have hrecip : (1 : ℝ) / (((S k).max' hne : ℕ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (Finset.le_max' _ _ hmem))
    have hv_eq : v k = d (idx ((S k).max' hne)) := by simp [v, hne]
    rw [hv_eq]
    exact (hidx _).trans_le (hrecip.trans hN₀.le)

private lemma exists_common_subseq_tendsto_ae {N : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : Fin N → ℕ → α → ℝ} {g₀ : Fin N → α → ℝ}
    (hg : ∀ j : Fin N, TendstoInMeasure μ (g j) atTop (g₀ j)) :
    ∃ η : ℕ → ℕ, StrictMono η ∧
      ∀ j : Fin N, ∀ᵐ x ∂μ, Tendsto (fun k ↦ g j (η k) x) atTop (𝓝 (g₀ j x)) := by
  induction N with
  | zero => exact ⟨id, strictMono_id, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨ns₁, hns₁, hae₁⟩ := ih (fun i ↦ hg i.castSucc)
    have hlast : TendstoInMeasure μ (fun k ↦ g (Fin.last m) (ns₁ k)) atTop (g₀ (Fin.last m)) :=
      fun ε hε ↦ (hg (Fin.last m) ε hε).comp hns₁.tendsto_atTop
    obtain ⟨ns₂, hns₂, hae₂⟩ := hlast.exists_seq_tendsto_ae
    refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, Fin.lastCases hae₂ fun i ↦ ?_⟩
    filter_upwards [hae₁ i] with x hx; exact hx.comp hns₂.tendsto_atTop

private lemma tendsto_flux_pairing_zero {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j)
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {Λ C_0 : ℝ} (hΛ : 0 ≤ Λ)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s)) (hA_cont : ∀ j x, Continuous (A j x))
    (hA_abs : ∀ j x s, |A j x s| ≤ Λ)
    {w : ℕ → W1p0Aniso Omega p} {u : W1p0Aniso Omega p}
    (hw_bdd : ∀ k, ‖w k‖ ≤ C_0)
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p0Aniso Omega p) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p0Aniso Omega p) u)))
    (hw_ae : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun k ↦ W1p0Aniso.value (w k) x) atTop (𝓝 (W1p0Aniso.value u x)))
    (j : Fin N) :
    Tendsto (fun k ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      A j x (W1p0Aniso.value (w k) x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
        (W1p0Aniso.partialDerivLp (w k) j x - W1p0Aniso.partialDerivLp u j x)) atTop (𝓝 0) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hpj : 1 < p j := hp j; have hp0 : 0 < p j := zero_lt_one.trans hpj
  have hqm1 : 0 < p j - 1 := sub_pos.mpr hpj
  set q' := p j / (p j - 1); have hq'0 : 0 < q' := div_pos hp0 hqm1
  have _ : (ENNReal.ofReal (p j)).HolderConjugate (ENNReal.ofReal q') :=
    ennreal_holderConjugate_conj hpj
  let g : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k x ↦
    A j x (W1p0Aniso.value (w k) x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x)
  let g₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    A j x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x)
  have hg_mem : ∀ k, MemLp (g k) (ENNReal.ofReal q') μ := fun k ↦
    (memLp_A_pFlux_of_grad (hA_meas j) (hA_cont j) hΛ (hA_abs j) hpj (w k) u).1
  have hg₀_mem : MemLp g₀ (ENNReal.ofReal q') μ :=
    (memLp_A_pFlux_of_grad (hA_meas j) (hA_cont j) hΛ (hA_abs j) hpj u u).1
  have hdiff_tail : Tendsto (fun k ↦ ∫ x, |g k x - g₀ x| ^ q' ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun k x ↦ |g k x - g₀ x| ^ q')
      (f := fun _ ↦ (0 : ℝ)) (fun x ↦ (2 * Λ) ^ q' * |W1p0Aniso.partialDerivLp u j x| ^ (p j))
      (fun k ↦ (Real.continuous_rpow_const hq'0.le).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable ((hg_mem k).sub hg₀_mem).aestronglyMeasurable))
      ((integrable_abs_rpow_lp hp0 _).const_mul ((2 * Λ) ^ q'))
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hle : |g k x - g₀ x| ≤ (2 * Λ) * |W1p0Aniso.partialDerivLp u j x| ^ (p j - 1) := by
          dsimp only [g, g₀]; rw [← sub_mul, _root_.abs_mul, abs_pFlux hpj]
          exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
            linarith [hA_abs j x (W1p0Aniso.value (w k) x), hA_abs j x (W1p0Aniso.value u x)]))
            (Real.rpow_nonneg (abs_nonneg _) _)
        calc |g k x - g₀ x| ^ q'
            ≤ ((2 * Λ) * |W1p0Aniso.partialDerivLp u j x| ^ (p j - 1)) ^ q' :=
              Real.rpow_le_rpow (abs_nonneg _) hle hq'0.le
          _ = (2 * Λ) ^ q' * |W1p0Aniso.partialDerivLp u j x| ^ (p j) := by
              rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (abs_nonneg _) _),
                ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hqm1.ne'])
      (hw_ae.mono fun x hx ↦ by
        have hgx : Tendsto (fun k ↦ g k x) atTop (𝓝 (g₀ x)) :=
          (((hA_cont j x).tendsto _).comp hx).mul tendsto_const_nhds
        have hsub : Tendsto (fun k ↦ |g k x - g₀ x|) atTop (𝓝 0) := by
          simpa only [sub_self, abs_zero] using (hgx.sub (tendsto_const_nhds (x := g₀ x))).abs
        simpa only [Real.zero_rpow hq'0.ne', Function.comp_def] using
          ((Real.continuous_rpow_const hq'0.le).tendsto 0).comp hsub)
  have hnorm_tail : Tendsto (fun k ↦ (eLpNorm (fun x ↦ g k x - g₀ x)
      (ENNReal.ofReal q') μ).toReal) atTop (𝓝 0) := by
    have hpow := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q')).tendsto 0).comp
      hdiff_tail
    rw [Real.zero_rpow (one_div_ne_zero hq'0.ne')] at hpow
    refine hpow.congr fun k ↦ ?_
    change (∫ x, |g k x - g₀ x| ^ q' ∂μ) ^ (1 / q') = _
    have heq := PaperLib.MeasureTheory.eLpNorm_toReal_rpow_eq_integral hq'0
      ((hg_mem k).sub hg₀_mem)
    simp only [Pi.sub_apply, Real.norm_eq_abs] at heq
    change (eLpNorm (fun x ↦ g k x - g₀ x) (ENNReal.ofReal q') μ).toReal ^ q' = _ at heq
    rw [← heq, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq'0.ne', Real.rpow_one]
  have hd_mem : ∀ k, MemLp (fun x ↦ W1p0Aniso.partialDerivLp (w k) j x -
      W1p0Aniso.partialDerivLp u j x) (ENNReal.ofReal (p j)) μ := fun k ↦
    (Lp.memLp _).sub (Lp.memLp _)
  have hT1 : Tendsto (fun k ↦ ∫ x, (g k x - g₀ x) *
      (W1p0Aniso.partialDerivLp (w k) j x - W1p0Aniso.partialDerivLp u j x) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa only [zero_mul] using hnorm_tail.mul_const (C_0 + ‖u‖))
    rw [Real.norm_eq_abs]
    have hhol := PDE.abs_integral_mul_le_eLpNorm_mul hpj (hd_mem k) ((hg_mem k).sub hg₀_mem)
    rw [integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _), mul_comm] at hhol
    refine hhol.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    have hsub_ae : (fun x ↦ W1p0Aniso.partialDerivLp (w k) j x -
        W1p0Aniso.partialDerivLp u j x) =ᵐ[μ]
        (W1p0Aniso.partialDerivLp (w k) j - W1p0Aniso.partialDerivLp u j : _ → ℝ) :=
      (Lp.coeFn_sub _ _).symm
    rw [eLpNorm_congr_ae hsub_ae, ← Lp.norm_def]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_partialDerivLp_le_norm (w k) j).trans (hw_bdd k)) (norm_partialDerivLp_le_norm u j))
  have hi : ∀ z : W1p0Aniso Omega p,
      Integrable (fun x ↦ W1p0Aniso.partialDerivLp z j x * g₀ x) μ := fun z ↦
    (PDE.integrable_inner_of_memLp hpj (Lp.memLp (W1p0Aniso.partialDerivLp z j)) hg₀_mem).congr
      (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, mul_comm])
  have hT2 : Tendsto (fun k ↦ ∫ x, g₀ x *
      (W1p0Aniso.partialDerivLp (w k) j x - W1p0Aniso.partialDerivLp u j x) ∂μ) atTop (𝓝 0) := by
    have hsub := (W1p0Aniso.tendsto_integral_partialDerivLp_mul_of_tendsto_toWeakSpace
      hw_weak j hg₀_mem).sub_const
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), W1p0Aniso.partialDerivLp u j x * g₀ x)
    rw [sub_self] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [← integral_sub (hi (w k)) (hi u)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have h_add := hT1.add hT2
  rw [add_zero] at h_add
  refine h_add.congr fun k ↦ ?_
  have hint1 : Integrable (fun x ↦ (g k x - g₀ x) *
      (W1p0Aniso.partialDerivLp (w k) j x - W1p0Aniso.partialDerivLp u j x)) μ :=
    (PDE.integrable_inner_of_memLp hpj (hd_mem k) ((hg_mem k).sub hg₀_mem)).congr
      (Eventually.of_forall fun _ ↦ by
        simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm])
  have hint2 : Integrable (fun x ↦ g₀ x *
      (W1p0Aniso.partialDerivLp (w k) j x - W1p0Aniso.partialDerivLp u j x)) μ :=
    ((hi (w k)).sub (hi u)).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
  rw [← integral_add hint1 hint2]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [g, g₀]; ring)

private lemma integrable_pFlux_sub_mul_sub {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {j : Fin N} (hpj : 1 < p j) (w u : W1p0Aniso Omega p) :
    Integrable (fun x ↦
      (pFlux (p j) (W1p0Aniso.partialDerivLp w j x) -
        pFlux (p j) (W1p0Aniso.partialDerivLp u j x)) *
        (W1p0Aniso.partialDerivLp w j x - W1p0Aniso.partialDerivLp u j x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  ((integrable_A_pFlux_mul_sub (Aj := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const)
      (fun _ ↦ continuous_const) zero_le_one (fun _ _ ↦ by norm_num) hpj u w w u).sub
    (integrable_A_pFlux_mul_sub (Aj := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const)
      (fun _ ↦ continuous_const) zero_le_one (fun _ _ ↦ by norm_num) hpj u u w u)).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply, one_mul]; ring)

private lemma exists_subseq_grad_ae_of_monotone_limit {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j)
    {w : ℕ → W1p0Aniso Omega p} {u : W1p0Aniso Omega p}
    (hlim : ∀ j : Fin N, Tendsto (fun k ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      (pFlux (p j) (W1p0Aniso.partialDerivLp (w k) j x) -
        pFlux (p j) (W1p0Aniso.partialDerivLp u j x)) *
        (W1p0Aniso.partialDerivLp (w k) j x - W1p0Aniso.partialDerivLp u j x)) atTop (𝓝 0)) :
    ∃ η : ℕ → ℕ, StrictMono η ∧
      ∀ j : Fin N, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
        Tendsto (fun k ↦ W1p0Aniso.partialDerivLp (w (η k)) j x) atTop
          (𝓝 (W1p0Aniso.partialDerivLp u j x)) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let F : Fin N → ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j k x ↦
    (pFlux (p j) (W1p0Aniso.partialDerivLp (w k) j x) -
      pFlux (p j) (W1p0Aniso.partialDerivLp u j x)) *
      (W1p0Aniso.partialDerivLp (w k) j x - W1p0Aniso.partialDerivLp u j x)
  have hF_meas : ∀ j k, AEStronglyMeasurable (F j k) μ := fun j k ↦
    (((continuous_pFlux (hp j)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).sub
      ((continuous_pFlux (hp j)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).mul
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
  have hF_inMeas : ∀ j : Fin N, TendstoInMeasure μ (F j) atTop 0 := fun j ↦ by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    have ht_enn : Tendsto (fun k ↦ ENNReal.ofReal (∫ x, F j k x ∂μ)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hlim j)
    refine ht_enn.congr fun k ↦ ?_
    have hint : Integrable (F j k) μ := integrable_pFlux_sub_mul_sub (hp j) (w k) u
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hF_meas j k),
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ pFlux_sub_pFlux_mul_sub_nonneg (hp j) _ _)]
    exact lintegral_congr fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pFlux_sub_pFlux_mul_sub_nonneg (hp j) _ _)]
  obtain ⟨η, hη, hae⟩ := exists_common_subseq_tendsto_ae hF_inMeas
  refine ⟨η, hη, fun j ↦ (hae j).mono fun x hx ↦ ?_⟩
  exact PDE.tendsto_of_inner_pLaplaceVec_sub_tendsto_zero (hp j) (hx.congr fun k ↦ by
    simp only [F, pFlux_eq_pLaplaceVec, RCLike.inner_apply, conj_trivial, mul_comm])

private lemma tendsto_llForm_of_bounded_of_ae {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j) (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {Λ M C_u : ℝ} (hΛ : 0 ≤ Λ) (hCu : 0 ≤ C_u)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s))
    (hA_cont : ∀ j x, Continuous (A j x))
    (hA_abs : ∀ j x s, |A j x s| ≤ Λ)
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    (hB_bdd : ∀ x s ξ, |B x s ξ| ≤ M)
    {uSeq : ℕ → W1p0Aniso Omega p} {w₀ : W1p0Aniso Omega p}
    (hbdd : ∀ n, ‖uSeq n‖ ≤ C_u)
    (hae_val : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun n ↦ W1p0Aniso.value (uSeq n) x) atTop (𝓝 (W1p0Aniso.value w₀ x)))
    (hae_der : ∀ j : Fin N, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun n ↦ W1p0Aniso.partialDerivLp (uSeq n) j x) atTop
        (𝓝 (W1p0Aniso.partialDerivLp w₀ j x)))
    (φ₀ : W1p0Aniso Omega p) :
    Tendsto (fun n ↦ llForm A B (uSeq n) φ₀) atTop (𝓝 (llForm A B w₀ φ₀)) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hfin := isFiniteMeasure_restrict_of_isBounded hOmega
  refine Tendsto.add (tendsto_finset_sum' Finset.univ fun j _ ↦ ?_) ?_
  · have hq1 := hp j; have hqm1 : 0 < p j - 1 := sub_pos.mpr hq1
    have hFbdd : ∀ n, (eLpNorm (fun x ↦ A j x (W1p0Aniso.value (uSeq n) x) *
        pFlux (p j) (W1p0Aniso.partialDerivLp (uSeq n) j x))
        (ENNReal.ofReal (p j / (p j - 1))) μ).toReal ≤ Λ * C_u ^ (p j - 1) := fun n ↦
      (memLp_A_pFlux_of_grad (hA_meas j) (hA_cont j) hΛ (hA_abs j) hq1 (uSeq n) (uSeq n)).2.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
          ((norm_partialDerivLp_le_norm (uSeq n) j).trans (hbdd n)) hqm1.le) hΛ)
    have hFae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ A j x (W1p0Aniso.value (uSeq n) x) *
        pFlux (p j) (W1p0Aniso.partialDerivLp (uSeq n) j x)) atTop
        (𝓝 (A j x (W1p0Aniso.value w₀ x) * pFlux (p j) (W1p0Aniso.partialDerivLp w₀ j x))) := by
      filter_upwards [hae_val, hae_der j] with x hxv hxd
      exact (((hA_cont j x).tendsto _).comp hxv).mul (((continuous_pFlux hq1).tendsto _).comp hxd)
    have hdφ_lp : MemLp (fun x ↦ W1p0Aniso.partialDerivLp φ₀ j x)
        (ENNReal.ofReal ((p j / (p j - 1)) / ((p j / (p j - 1)) - 1))) μ := by
      rw [show (p j / (p j - 1)) / ((p j / (p j - 1)) - 1) = p j by
        have := hqm1.ne'; field_simp; ring]; exact Lp.memLp _
    have _ := hfin
    have htend := PDE.tendsto_integral_inner_of_ae_of_bounded_eLpNorm (μ := μ)
      ((one_lt_div hqm1).mpr (by linarith))
      (fun n ↦ (memLp_A_pFlux_of_grad (hA_meas j) (hA_cont j) hΛ (hA_abs j) hq1
        (uSeq n) (uSeq n)).1)
      (memLp_A_pFlux_of_grad (hA_meas j) (hA_cont j) hΛ (hA_abs j) hq1 w₀ w₀).1
      (mul_nonneg hΛ (Real.rpow_nonneg hCu _)) hFbdd hFae hdφ_lp
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using htend
  · have hφ_int : Integrable (W1p0Aniso.value φ₀) μ := memLp_one_iff_integrable.mp (Lp.memLp _)
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M * ‖W1p0Aniso.value φ₀ x‖)
      (fun n ↦ (integrable_B_mul_of_bdd hB_meas hB_cont hB_bdd (uSeq n) φ₀).1.aestronglyMeasurable)
      (hφ_int.norm.const_mul M) (fun n ↦ Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, _root_.abs_mul]
        exact mul_le_mul_of_nonneg_right (hB_bdd x _ _) (abs_nonneg _)) ?_
    filter_upwards [hae_val, ae_all_iff.mpr hae_der] with x hxv hxd
    exact (((hB_cont x).tendsto _).comp
      (Tendsto.prodMk_nhds hxv (tendsto_pi_nhds.mpr hxd))).mul tendsto_const_nhds

private lemma continuous_llForm_sub_rhs {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j)
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {Λ M M_f : ℝ} (hΛ : 0 ≤ Λ)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s)) (hA_cont : ∀ j x, Continuous (A j x))
    (hA_abs : ∀ j x s, |A j x s| ≤ Λ)
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    (hB_bdd : ∀ x s ξ, |B x s ξ| ≤ M)
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M_f)
    (u : W1p0Aniso Omega p) :
    Continuous fun φ : W1p0Aniso Omega p ↦
      llForm A B u φ -
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), f x * W1p0Aniso.value φ x := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let C : ℝ := (∑ j : Fin N, Λ * ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j - 1)) + M + M_f
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hB_bdd 0 0 0)
  have hMf0 : 0 ≤ M_f := (abs_nonneg _).trans (hf_bdd 0)
  have hC : 0 ≤ C := by positivity
  refine continuous_iff_continuousAt.mpr fun φ₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (C + 1), by positivity, fun {φ} hdist ↦ ?_⟩
  have hlin_val : ∀ (g : EuclideanSpace ℝ (Fin N) → ℝ) (hg : AEStronglyMeasurable g μ)
      (M' : ℝ) (hb : ∀ᵐ x ∂μ, |g x| ≤ M'),
      (∫ x, g x * W1p0Aniso.value (φ - φ₀) x ∂μ) =
        (∫ x, g x * W1p0Aniso.value φ x ∂μ) - ∫ x, g x * W1p0Aniso.value φ₀ x ∂μ :=
      fun g hg _ hb ↦ by
    rw [← integral_sub (integrable_bdd_mul_value hg hb φ).1 (integrable_bdd_mul_value hg hb φ₀).1]
    refine integral_congr_ae ((Lp.coeFn_sub (W1p0Aniso.value φ)
      (W1p0Aniso.value φ₀)).mono fun x hx ↦ ?_)
    simp only [W1p0Aniso.value_sub, hx, Pi.sub_apply]; ring
  have hdiff : (llForm A B u φ - ∫ x, f x * W1p0Aniso.value φ x ∂μ) -
      (llForm A B u φ₀ - ∫ x, f x * W1p0Aniso.value φ₀ x ∂μ) =
      llForm A B u (φ - φ₀) - ∫ x, f x * W1p0Aniso.value (φ - φ₀) x ∂μ := by
    have hsum : (∑ j : Fin N, ∫ x, A j x (W1p0Aniso.value u x) *
        pFlux (p j) (W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.partialDerivLp (φ - φ₀) j x ∂μ) =
        (∑ j : Fin N, ∫ x, A j x (W1p0Aniso.value u x) *
          pFlux (p j) (W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.partialDerivLp φ j x ∂μ) -
        (∑ j : Fin N, ∫ x, A j x (W1p0Aniso.value u x) *
          pFlux (p j) (W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.partialDerivLp φ₀ j x ∂μ) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_sub
        (integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ (hA_abs j) (hp j) u u φ).1
        (integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ (hA_abs j) (hp j) u u φ₀).1]
      refine integral_congr_ae ((Lp.coeFn_sub (W1p0Aniso.partialDerivLp φ j)
        (W1p0Aniso.partialDerivLp φ₀ j)).mono fun x hsub ↦ ?_)
      simp only [W1p0Aniso.partialDerivLp_sub, hsub, Pi.sub_apply]; ring
    have hB_eq := hlin_val
      (fun x ↦ B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x))
      (aestronglyMeasurable_caratheodory_val_grad hB_meas hB_cont
        (Lp.aestronglyMeasurable (W1p0Aniso.value u))
        (fun j ↦ Lp.aestronglyMeasurable (W1p0Aniso.partialDerivLp u j))) M
      (Eventually.of_forall fun x ↦ hB_bdd x _ _)
    have hf_eq := hlin_val f hf_meas.aestronglyMeasurable M_f (Eventually.of_forall hf_bdd)
    simp only [llForm]; rw [hsum, hB_eq, hf_eq]; ring
  rw [Real.dist_eq, hdiff]
  have hA_bound : |∑ j : Fin N, ∫ x, A j x (W1p0Aniso.value u x) *
      pFlux (p j) (W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.partialDerivLp (φ - φ₀) j x ∂μ| ≤
      (∑ j : Fin N, Λ * ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j - 1)) * ‖φ - φ₀‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      (integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ (hA_abs j) (hp j)
        u u (φ - φ₀)).2.trans (mul_le_mul_of_nonneg_left (norm_partialDerivLp_le_norm (φ - φ₀) j)
          (mul_nonneg hΛ (Real.rpow_nonneg (norm_nonneg _) _)))
  have hB_bound := (integrable_B_mul_of_bdd hB_meas hB_cont hB_bdd u (φ - φ₀)).2.trans
    (mul_le_mul_of_nonneg_left (norm_value_le_norm (φ - φ₀)) hM0)
  have hf_bound := (integrable_bdd_mul_value hf_meas.aestronglyMeasurable
    (Eventually.of_forall hf_bdd) (φ - φ₀)).2.trans
    (mul_le_mul_of_nonneg_left (norm_value_le_norm (φ - φ₀)) hMf0)
  have htot : |llForm A B u (φ - φ₀) - ∫ x, f x * W1p0Aniso.value (φ - φ₀) x ∂μ| ≤
      C * ‖φ - φ₀‖ := by
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add hA_bound hB_bound)) hf_bound).trans_eq (by dsimp only [C]; ring))
  have hlt : ‖φ - φ₀‖ < ε / (C + 1) := by simpa only [dist_eq_norm] using hdist
  calc |llForm A B u (φ - φ₀) - ∫ x, f x * W1p0Aniso.value (φ - φ₀) x ∂μ|
      ≤ C * ‖φ - φ₀‖ := htot
    _ < (C + 1) * (ε / (C + 1)) := by nlinarith [norm_nonneg (φ - φ₀)]
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-- **Existence of weak solutions to coercive anisotropic Leray–Lions Dirichlet problems.**
Under Carathéodory conditions, uniform ellipticity `0 < α ≤ A_j(x, s) ≤ Λ`, bounded sign-preserving
lower-order term `|B(x, s, ξ)| ≤ M` with `B(x, s, ξ) s ≥ 0`, and bounded measurable right-hand
side `|f(x)| ≤ M_f` on a bounded open domain `Omega ⊆ ℝ^N` (`[NeZero N]`, `∀ j, 1 < p j`), there
exists `u ∈ W1p0Aniso Omega p` solving `IsAnisoLerayLionsWeakSol A B f u`. -/
theorem exists_anisoLerayLionsWeakSol_bounded {N : ℕ} [NeZero N]
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j) (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {α Λ M M_f : ℝ} (hα : 0 < α) (hΛ : α ≤ Λ) (hMf : 0 ≤ M_f)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s)) (hA_cont : ∀ j x, Continuous (A j x))
    (hA_bdd : ∀ j x s, α ≤ A j x s ∧ A j x s ≤ Λ)
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    (hB_bdd : ∀ x s ξ, |B x s ξ| ≤ M) (hB_sign : ∀ x s ξ, 0 ≤ B x s ξ * s)
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M_f) :
    ∃ u : W1p0Aniso Omega p, IsAnisoLerayLionsWeakSol A B f u := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hΛ_nn : 0 ≤ Λ := hα.le.trans hΛ
  have hA_abs : ∀ j x s, |A j x s| ≤ Λ := fun j x s ↦
    abs_le.mpr ⟨by linarith [(hA_bdd j x s).1], (hA_bdd j x s).2⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (W1p0Aniso Omega p)
  let V : ℕ → Submodule ℝ (W1p0Aniso Omega p) := fun m ↦ Submodule.span ℝ (d '' Set.Iic m)
  have hgal : ∀ m : ℕ, ∃ u : W1p0Aniso Omega p, u ∈ V m ∧
      ∀ φ ∈ V m, llForm A B u φ = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        f x * W1p0Aniso.value φ x := fun m ↦ by
    have _ : FiniteDimensional ℝ (V m) :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic m).image d)
    obtain ⟨u, hum, huq⟩ := exists_anisoLerayLionsGalerkinSol hp hOmega hα hΛ hMf
      hA_meas hA_cont hA_bdd hB_meas hB_cont hB_bdd hB_sign hf_meas hf_bdd (V m)
    exact ⟨u, hum, fun φ hφ ↦ by simpa only [llForm, pFlux, mul_assoc] using huq φ hφ⟩
  choose uSeq hu_mem hu_eq using hgal
  obtain ⟨C_0, hC0_pos, hC0⟩ := galerkin_norm_bound hp hOmega hα hΛ hMf hA_meas hA_cont hA_bdd
    hB_sign hf_meas hf_bdd
  have hu_bdd : ∀ m, ‖uSeq m‖ ≤ C_0 := fun m ↦ hC0 (uSeq m) (hu_eq m (uSeq m) (hu_mem m))
  obtain ⟨u, ψ, hψ_mono, hw_weak, hw_L1, hw_ae⟩ :=
    W1p0Aniso.exists_subseq_tendsto_weak_and_value_Lp_and_ae hOmega hp
      (isBounded_iff_forall_norm_le.mpr ⟨C_0, Set.forall_mem_range.mpr hu_bdd⟩)
  let w : ℕ → W1p0Aniso Omega p := fun k ↦ uSeq (ψ k)
  obtain ⟨v, hv_mem, hv_tend⟩ := exists_strong_approx_in_span d hd hψ_mono u
  have htest_zero : Tendsto (fun k ↦ ∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      A j x (W1p0Aniso.value (w k) x) * pFlux (p j) (W1p0Aniso.partialDerivLp (w k) j x) *
        W1p0Aniso.partialDerivLp (w k - v k) j x) atTop (𝓝 0) := by
    have hval_zero : Tendsto (fun k ↦ ‖W1p0Aniso.value (w k - v k)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ‖W1p0Aniso.value (w k) - W1p0Aniso.value u‖ + ‖u - v k‖)
          atTop (𝓝 (0 + 0)) := (tendsto_iff_norm_sub_tendsto_zero.mp hw_L1).add
            ((tendsto_iff_norm_sub_tendsto_zero.mp hv_tend).congr fun _ ↦ norm_sub_rev _ _)
      rw [add_zero] at h1; refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h1
      rw [W1p0Aniso.value_sub]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (W1p0Aniso.value u) _).trans
        (add_le_add le_rfl (by rw [← W1p0Aniso.value_sub]; exact norm_value_le_norm _))
    have hBf_zero : Tendsto (fun k ↦ (∫ x, f x * W1p0Aniso.value (w k - v k) x ∂μ) -
        ∫ x, B x (W1p0Aniso.value (w k) x) (fun j ↦ W1p0Aniso.partialDerivLp (w k) j x) *
          W1p0Aniso.value (w k - v k) x ∂μ) atTop (𝓝 0) := by
      simpa only [sub_zero] using Tendsto.sub
        (squeeze_zero_norm (fun k ↦ (Real.norm_eq_abs _).trans_le
          (integrable_bdd_mul_value hf_meas.aestronglyMeasurable
            (Eventually.of_forall hf_bdd) (w k - v k)).2)
          (by simpa only [mul_zero] using hval_zero.const_mul M_f))
        (squeeze_zero_norm (fun k ↦ (Real.norm_eq_abs _).trans_le
          (integrable_B_mul_of_bdd hB_meas hB_cont hB_bdd (w k) (w k - v k)).2)
          (by simpa only [mul_zero] using hval_zero.const_mul M))
    refine hBf_zero.congr fun k ↦ ?_
    have heq := hu_eq (ψ k) (w k - v k) ((V (ψ k)).sub_mem (hu_mem (ψ k)) (hv_mem k))
    dsimp only [llForm] at heq; linarith
  have hsplit_zero : Tendsto (fun k ↦ ∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      A j x (W1p0Aniso.value (w k) x) * pFlux (p j) (W1p0Aniso.partialDerivLp (w k) j x) *
        (W1p0Aniso.partialDerivLp (w k) j x - W1p0Aniso.partialDerivLp u j x)) atTop (𝓝 0) := by
    have hrem : Tendsto (fun k ↦ ∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        A j x (W1p0Aniso.value (w k) x) * pFlux (p j) (W1p0Aniso.partialDerivLp (w k) j x) *
          W1p0Aniso.partialDerivLp (u - v k) j x) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ (∑ j : Fin N, Λ * C_0 ^ (p j - 1)) * ‖u - v k‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ((tendsto_iff_norm_sub_tendsto_zero.mp hv_tend).congr fun _ ↦ norm_sub_rev _ _).const_mul
            (∑ j : Fin N, Λ * C_0 ^ (p j - 1))
      refine squeeze_zero_norm (fun k ↦ (Real.norm_eq_abs _).trans_le
        ((Finset.abs_sum_le_sum_abs _ _).trans (by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
          exact (integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ_nn (hA_abs j) (hp j)
            (w k) (w k) (u - v k)).2.trans (mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) ((norm_partialDerivLp_le_norm (w k) j).trans
                (hu_bdd (ψ k))) (sub_pos.mpr (hp j)).le) hΛ_nn)
              (norm_partialDerivLp_le_norm (u - v k) j) (norm_nonneg _)
              (mul_nonneg hΛ_nn (Real.rpow_nonneg hC0_pos.le _)))))) h0
    have hsub := htest_zero.sub hrem; rw [sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_sub
      (integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ_nn (hA_abs j) (hp j)
        (w k) (w k) (w k - v k)).1
      (integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ_nn (hA_abs j) (hp j)
        (w k) (w k) (u - v k)).1]
    refine integral_congr_ae ((Lp.coeFn_sub (W1p0Aniso.partialDerivLp (w k) j)
      (W1p0Aniso.partialDerivLp (v k) j)).and (Lp.coeFn_sub (W1p0Aniso.partialDerivLp u j)
        (W1p0Aniso.partialDerivLp (v k) j)) |>.mono fun x ⟨h1, h2⟩ ↦ ?_)
    simp only [Pi.sub_apply, W1p0Aniso.partialDerivLp_sub, h1, h2]; ring
  have hflux_u : Tendsto (fun k ↦ ∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      A j x (W1p0Aniso.value (w k) x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
        (W1p0Aniso.partialDerivLp (w k) j x - W1p0Aniso.partialDerivLp u j x)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum' Finset.univ fun j _ ↦
      tendsto_flux_pairing_zero hp hΛ_nn hA_meas hA_cont hA_abs
        (fun k ↦ hu_bdd (ψ k)) hw_weak hw_ae j
  let F : Fin N → ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j k x ↦
    (pFlux (p j) (W1p0Aniso.partialDerivLp (w k) j x) -
      pFlux (p j) (W1p0Aniso.partialDerivLp u j x)) *
      (W1p0Aniso.partialDerivLp (w k) j x - W1p0Aniso.partialDerivLp u j x)
  have hF_nn : ∀ j k x, 0 ≤ F j k x := fun j k x ↦ pFlux_sub_pFlux_mul_sub_nonneg (hp j) _ _
  have hmonotone_sum : Tendsto (fun k ↦ ∑ j : Fin N, ∫ x in (Omega : Set _),
      A j x (W1p0Aniso.value (w k) x) * F j k x) atTop (𝓝 0) := by
    have hsub := hsplit_zero.sub hflux_u; rw [sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_sub
      (integrable_A_pFlux_mul_sub (hA_meas j) (hA_cont j) hΛ_nn (hA_abs j) (hp j)
        (w k) (w k) (w k) u)
      (integrable_A_pFlux_mul_sub (hA_meas j) (hA_cont j) hΛ_nn (hA_abs j) (hp j)
        (w k) u (w k) u)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [F]; ring)
  have hmonotone_each : ∀ j : Fin N, Tendsto (fun k ↦ ∫ x in (Omega : Set _), F j k x)
      atTop (𝓝 0) := fun j ↦ by
    have hterm_zero : Tendsto (fun k ↦ ∫ x in (Omega : Set _),
        A j x (W1p0Aniso.value (w k) x) * F j k x) atTop (𝓝 0) :=
      squeeze_zero
        (fun k ↦ integral_nonneg fun x ↦ mul_nonneg (hα.le.trans (hA_bdd j x _).1) (hF_nn j k x))
        (fun k ↦ Finset.single_le_sum
          (f := fun i : Fin N ↦
            ∫ x in (Omega : Set _), A i x (W1p0Aniso.value (w k) x) * F i k x)
          (fun i _ ↦ integral_nonneg fun x ↦
            mul_nonneg (hα.le.trans (hA_bdd i x _).1) (hF_nn i k x)) (Finset.mem_univ j))
        hmonotone_sum
    refine squeeze_zero (fun k ↦ integral_nonneg fun x ↦ hF_nn j k x) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hterm_zero.const_mul α⁻¹)
    rw [le_inv_mul_iff₀ hα, ← integral_const_mul]
    have hint_j : Integrable (fun x ↦ A j x (W1p0Aniso.value (w k) x) * F j k x) μ :=
      ((integrable_A_pFlux_mul_sub (hA_meas j) (hA_cont j) hΛ_nn (hA_abs j) (hp j)
          (w k) (w k) (w k) u).sub
        (integrable_A_pFlux_mul_sub (hA_meas j) (hA_cont j) hΛ_nn (hA_abs j) (hp j)
          (w k) u (w k) u)).congr
        (Eventually.of_forall fun _ ↦ by simp only [F, Pi.sub_apply]; ring)
    have hint_lhs : Integrable (fun x ↦ α * F j k x) μ :=
      (integrable_pFlux_sub_mul_sub (hp j) (w k) u).const_mul α
    exact integral_mono hint_lhs hint_j fun x ↦
      mul_le_mul_of_nonneg_right (hA_bdd j x _).1 (hF_nn j k x)
  obtain ⟨η, hη, hae_der⟩ := exists_subseq_grad_ae_of_monotone_limit hp hmonotone_each
  have hdense_eq : ∀ i : ℕ, llForm A B u (d i) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), f x * W1p0Aniso.value (d i) x := fun i ↦ by
    have hlim_ll := tendsto_llForm_of_bounded_of_ae hp hOmega hΛ_nn hC0_pos.le hA_meas hA_cont
      hA_abs hB_meas hB_cont hB_bdd (fun k ↦ hu_bdd (ψ (η k)))
      (hw_ae.mono fun _ hx ↦ hx.comp hη.tendsto_atTop) hae_der (d i)
    have hev : ∀ᶠ k in atTop, llForm A B (w (η k)) (d i) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), f x * W1p0Aniso.value (d i) x :=
      eventually_atTop.mpr ⟨i, fun k hk ↦ hu_eq (ψ (η k)) (d i)
        (Submodule.subset_span ⟨i, hk.trans ((hψ_mono.comp hη).id_le k), rfl⟩)⟩
    exact tendsto_nhds_unique hlim_ll (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  let S : Set (W1p0Aniso Omega p) := {φ | llForm A B u φ -
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), f x * W1p0Aniso.value φ x = 0}
  have hclosed : IsClosed S := isClosed_singleton.preimage
    (continuous_llForm_sub_rhs hp hΛ_nn hA_meas hA_cont hA_abs hB_meas hB_cont hB_bdd
      hf_meas hf_bdd u)
  have hsub : Set.range d ⊆ S := by rintro _ ⟨i, rfl⟩; exact sub_eq_zero.mpr (hdense_eq i)
  refine ⟨u, isAnisoLerayLionsWeakSol_iff.mpr fun φ _ ↦ ?_⟩
  have heq := sub_eq_zero.mp
    ((hclosed.closure_subset_iff.mpr hsub) (hd.closure_range ▸ Set.mem_univ φ))
  dsimp only [llForm, pFlux] at heq
  simpa only [mul_assoc] using heq

end BoundedExistence

/-! ### Multi-exponent Stampacchia $L^\infty$ regularity and a priori bounds -/

section StampacchiaBounds

private lemma isAnisoLerayLionsWeakSol_neg {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p0Aniso Omega p}
    (hsol : IsAnisoLerayLionsWeakSol A B f u) :
    IsAnisoLerayLionsWeakSol (fun j x s ↦ A j x (-s)) (fun x s ξ ↦ -B x (-s) (-ξ)) (-f) (-u) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  rw [isAnisoLerayLionsWeakSol_iff] at hsol ⊢
  intro φ hφ
  have hval_neg : ∀ z : W1p0Aniso Omega p,
      (W1p0Aniso.value (-z) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] -W1p0Aniso.value z := fun z ↦
    by rw [W1p0Aniso.value_neg]; exact Lp.coeFn_neg _
  have hder_neg : ∀ (z : W1p0Aniso Omega p) (j : Fin N),
      (W1p0Aniso.partialDerivLp (-z) j : _ → ℝ) =ᵐ[μ] -W1p0Aniso.partialDerivLp z j := fun z j ↦
    by rw [W1p0Aniso.partialDerivLp_neg]; exact Lp.coeFn_neg _
  have heq := hsol (-φ) (hφ.neg.ae_eq (hval_neg φ).symm)
  have hA_eq : (∑ j : Fin N, ∫ x in (Omega : Set _),
      A j x (-W1p0Aniso.value (-u) x) * |W1p0Aniso.partialDerivLp (-u) j x| ^ (p j - 2) *
        W1p0Aniso.partialDerivLp (-u) j x * W1p0Aniso.partialDerivLp φ j x) =
      ∑ j : Fin N, ∫ x in (Omega : Set _),
        A j x (W1p0Aniso.value u x) * |W1p0Aniso.partialDerivLp u j x| ^ (p j - 2) *
          W1p0Aniso.partialDerivLp u j x * W1p0Aniso.partialDerivLp (-φ) j x := by
    refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
    filter_upwards [hval_neg u, hder_neg u j, hder_neg φ j] with x h1 h2 h3
    simp only [h1, h2, h3, Pi.neg_apply, neg_neg, abs_neg]; ring
  have hB_eq : (∫ x in (Omega : Set _),
      -B x (-W1p0Aniso.value (-u) x) (-(fun j ↦ W1p0Aniso.partialDerivLp (-u) j x)) *
        W1p0Aniso.value φ x) =
      ∫ x in (Omega : Set _), B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
        W1p0Aniso.value (-φ) x := by
    refine integral_congr_ae ?_
    filter_upwards [hval_neg u, hval_neg φ, ae_all_iff.mpr (hder_neg u)] with x h1 h2 h3
    have hgrad : -(fun j ↦ W1p0Aniso.partialDerivLp (-u) j x) =
        fun j ↦ W1p0Aniso.partialDerivLp u j x := by
      ext j; rw [Pi.neg_apply, h3 j, Pi.neg_apply, neg_neg]
    simp only [h1, h2, hgrad, Pi.neg_apply, neg_neg]; ring
  have hf_eq : (∫ x in (Omega : Set _), (-f) x * W1p0Aniso.value φ x) =
      ∫ x in (Omega : Set _), f x * W1p0Aniso.value (-φ) x :=
    integral_congr_ae ((hval_neg φ).mono fun x hx ↦ by simp only [hx, Pi.neg_apply]; ring)
  rw [hA_eq, hB_eq, hf_eq]; exact heq

private lemma energy_posPartAbove_le {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j)
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p0Aniso Omega p}
    (hsol : IsAnisoLerayLionsWeakSol A B f u)
    {α Λ M_f : ℝ} (hα : 0 < α) (hMf : 0 ≤ M_f)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s)) (hA_cont : ∀ j x, Continuous (A j x))
    (hA_bdd : ∀ j x s, α ≤ A j x s ∧ A j x s ≤ Λ) (hB_sign : ∀ x s ξ, 0 ≤ B x s ξ * s)
    (hf_aesm : AEStronglyMeasurable f (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), |f x| ≤ M_f)
    {k : ℝ} (hk : 0 ≤ k) :
    ∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      |W1p0Aniso.partialDerivLp (W1p0Aniso.posPartAbove hk u) j x| ^ (p j) ≤
      (M_f / α) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        W1p0Aniso.value (W1p0Aniso.posPartAbove hk u) x := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let v := W1p0Aniso.posPartAbove hk u
  have hv_nn : ∀ᵐ x ∂μ, 0 ≤ W1p0Aniso.value v x :=
    (W1p0Aniso.value_posPartAbove_ae hk u).mono fun _ h ↦ h.symm ▸ le_max_right _ _
  have hstep : ∀ m : ℕ,
      α * ∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ({y | W1p0Aniso.value v y < (m : ℝ) + 1}.indicator
          (fun y ↦ |W1p0Aniso.partialDerivLp v j y| ^ (p j)) x) ≤
      M_f * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), W1p0Aniso.value v x := fun m ↦ by
    let m' : ℝ := (m : ℝ) + 1; have hm' : 0 ≤ m' := by positivity
    let φ := W1p0Aniso.trunc hm' v
    have heq := isAnisoLerayLionsWeakSol_iff.mp hsol φ (W1p0Aniso.memLp_top_value_trunc hm' v)
    have hφ_val : ∀ᵐ x ∂μ, 0 ≤ W1p0Aniso.value φ x ∧ W1p0Aniso.value φ x ≤ W1p0Aniso.value v x := by
      filter_upwards [W1p0Aniso.value_trunc_ae hm' v, hv_nn] with x htr hvn
      rw [htr, max_eq_left (by linarith)]; exact ⟨le_min hvn hm', min_le_left _ _⟩
    have hB_ge : 0 ≤ ∫ x in (Omega : Set _),
        B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
          W1p0Aniso.value φ x := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [W1p0Aniso.value_trunc_ae hm' v, W1p0Aniso.value_posPartAbove_ae hk u]
        with x htr hvp
      rw [Pi.zero_apply, htr, hvp]
      rcases le_or_gt (W1p0Aniso.value u x) k with hle | hgt
      · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (by linarith), min_eq_left hm', mul_zero]
      · exact mul_nonneg (nonneg_of_mul_nonneg_left (hB_sign x _ _) (lt_of_le_of_lt hk hgt))
          (le_min (le_max_of_le_left (le_max_right _ _)) hm')
    have hf_le : ∫ x in (Omega : Set _), f x * W1p0Aniso.value φ x ≤
        M_f * ∫ x in (Omega : Set _), W1p0Aniso.value v x := by
      rw [← integral_const_mul]
      refine integral_mono_ae (integrable_bdd_mul_value hf_aesm hf_bdd φ).1
        ((memLp_one_iff_integrable.mp (Lp.memLp _)).const_mul M_f) ?_
      filter_upwards [hf_bdd, hφ_val] with x hfx ⟨hφ0, hφv⟩
      exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hfx) hφ0).trans
        (mul_le_mul_of_nonneg_left hφv hMf)
    have hA_abs : ∀ j x s, |A j x s| ≤ Λ := fun j x s ↦
      abs_le.mpr ⟨by linarith [hα, (hA_bdd j x s).1, (hA_bdd j x s).2], (hA_bdd j x s).2⟩
    have hA_ge : ∀ j : Fin N, α * ∫ x in (Omega : Set _),
        ({y | W1p0Aniso.value v y < m'}.indicator
          (fun y ↦ |W1p0Aniso.partialDerivLp v j y| ^ (p j)) x) ≤
        ∫ x in (Omega : Set _), A j x (W1p0Aniso.value u x) *
          |W1p0Aniso.partialDerivLp u j x| ^ (p j - 2) *
          W1p0Aniso.partialDerivLp u j x * W1p0Aniso.partialDerivLp φ j x := fun j ↦ by
      have hp0 : 0 < p j := zero_lt_one.trans (hp j)
      have hΛ_nn : 0 ≤ Λ := hα.le.trans ((hA_bdd j 0 0).1.trans (hA_bdd j 0 0).2)
      have hsm : MeasurableSet {y | W1p0Aniso.value v y < m'} :=
        measurableSet_lt (Lp.stronglyMeasurable _).measurable measurable_const
      rw [← integral_const_mul]
      refine integral_mono_ae
        (((integrable_abs_rpow_lp hp0 (W1p0Aniso.partialDerivLp v j)).indicator hsm).const_mul α)
        ((integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ_nn (hA_abs j) (hp j) u u φ).1.congr
          (Eventually.of_forall fun _ ↦ by simp only [pFlux, mul_assoc])) ?_
      filter_upwards [W1p0Aniso.partialDerivLp_trunc_ae hm' v j,
        W1p0Aniso.partialDerivLp_posPartAbove_ae hk u j, hv_nn] with x htr hvp hvn
      rw [htr]
      by_cases hlt_u : k < W1p0Aniso.value u x
      · by_cases hlt_v : W1p0Aniso.value v x < m'
        · have hm_mem : -m' < W1p0Aniso.value v x ∧ W1p0Aniso.value v x < m' := ⟨by linarith, hlt_v⟩
          rw [indicator_of_mem hlt_v, indicator_of_mem hm_mem, hvp, indicator_of_mem hlt_u]
          have heq_m : |W1p0Aniso.partialDerivLp u j x| ^ (p j - 2) *
              W1p0Aniso.partialDerivLp u j x * W1p0Aniso.partialDerivLp u j x =
              |W1p0Aniso.partialDerivLp u j x| ^ (p j) := by
            simpa only [pFlux, mul_assoc] using pFlux_mul_self (hp j) _
          rw [mul_assoc (A j x _), mul_assoc (A j x _), heq_m]
          exact mul_le_mul_of_nonneg_right (hA_bdd j x _).1 (Real.rpow_nonneg (abs_nonneg _) _)
        · have hm_nmem : ¬ (-m' < W1p0Aniso.value v x ∧ W1p0Aniso.value v x < m') :=
            fun h ↦ hlt_v h.2
          rw [indicator_of_notMem hlt_v, indicator_of_notMem hm_nmem, mul_zero, mul_zero]
      · have h0 : W1p0Aniso.partialDerivLp v j x = 0 := by rw [hvp, indicator_of_notMem hlt_u]
        simp only [indicator_apply, h0, abs_zero, Real.zero_rpow hp0.ne', ite_self, mul_zero,
          le_refl]
    rw [Finset.mul_sum]; linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hA_ge j]
  have hlim : Tendsto (fun m : ℕ ↦ α * ∑ j : Fin N, ∫ x in (Omega : Set _),
      ({y | W1p0Aniso.value v y < (m : ℝ) + 1}.indicator
        (fun y ↦ |W1p0Aniso.partialDerivLp v j y| ^ (p j)) x)) atTop
      (𝓝 (α * ∑ j : Fin N, ∫ x in (Omega : Set _), |W1p0Aniso.partialDerivLp v j x| ^ (p j))) := by
    refine Tendsto.const_mul α (tendsto_finset_sum' Finset.univ fun j _ ↦ ?_)
    have hp0 : 0 < p j := zero_lt_one.trans (hp j)
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |W1p0Aniso.partialDerivLp v j x| ^ (p j))
      (fun m ↦ ((integrable_abs_rpow_lp hp0 _).indicator
        (measurableSet_lt (Lp.stronglyMeasurable _).measurable
          measurable_const)).aestronglyMeasurable)
      (integrable_abs_rpow_lp hp0 _) (fun _ ↦ Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)]
        rw [indicator_apply]; split_ifs <;> [rfl; exact Real.rpow_nonneg (abs_nonneg _) _])
      (Eventually.of_forall fun x ↦ by
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (W1p0Aniso.value v x)
        exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦
          (indicator_of_mem (hm₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)) _).symm⟩))
  have hle_α := le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hstep
  rw [div_mul_eq_mul_div, le_div_iff₀' hα]; exact hle_α

private lemma eLpNorm_indicator_one_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) {q : ℝ} (hq : 1 ≤ q) :
    MemLp (s.indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal q) μ ∧
    (eLpNorm (s.indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal q) μ).toReal =
      (μ s).toReal ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hm : MemLp (s.indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal q) μ :=
    (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  refine ⟨hm, ?_⟩
  have heq : eLpNorm (s.indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal q) μ = (μ s) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    congr 1
    have hlin : (fun x ↦ ‖s.indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ q) =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, ENNReal.zero_rpow_of_pos hq0]
    rw [hlin, lintegral_indicator hs, setLIntegral_const, one_mul]
  rw [heq, ENNReal.toReal_rpow]

private lemma one_lt_anisoHarmonicMean {N : ℕ} (hN : 0 < N) {p : Fin N → ℝ}
    (hp : ∀ j, 1 < p j) : 1 < anisoHarmonicMean p := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne p
  exact (hj₀ ▸ hp j₀).trans_le (anisoHarmonicMean_ge_of_forall_ge hN
    (by linarith [hp j₀, hj₀, Finset.inf'_le p (Finset.mem_univ j₀)]) fun j ↦
      Finset.inf'_le p (Finset.mem_univ j))

private lemma prod_rpow_sum_eq {N : ℕ} {x : ℝ} (hx : 0 ≤ x) {f : Fin N → ℝ}
    (hf : ∀ j, 0 < f j) :
    ∏ j : Fin N, x ^ f j = x ^ ∑ j : Fin N, f j := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · cases N with
    | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, Real.rpow_zero]
    | succ n =>
      have hpos_sum : 0 < ∑ j : Fin (n + 1), f j :=
        Finset.sum_pos (fun j _ ↦ hf j) ⟨0, Finset.mem_univ _⟩
      rw [Finset.prod_eq_zero (i := (0 : Fin (n + 1))) (Finset.mem_univ _)
        (Real.zero_rpow (hf 0).ne'), Real.zero_rpow hpos_sum.ne']
  · induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty, Real.rpow_zero]
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, Real.rpow_add hx_pos, ih]

private lemma integral_posPartAbove_le_rpow_measure {N : ℕ} (hN : 2 ≤ N)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j)
    {α M_f : ℝ} (hα : 0 < α) (hMf : 0 < M_f) :
    ∃ C_3 : ℝ, 0 < C_3 ∧
      ∀ {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
        {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
        {f : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p0Aniso Omega p} {Λ : ℝ},
        IsAnisoLerayLionsWeakSol A B f u →
        (∀ j s, Measurable (fun x ↦ A j x s)) → (∀ j x, Continuous (A j x)) →
        (∀ j x s, α ≤ A j x s ∧ A j x s ≤ Λ) → (∀ x s ξ, 0 ≤ B x s ξ * s) →
        AEStronglyMeasurable f (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), |f x| ≤ M_f) →
        ∀ {k : ℝ} (hk : 0 ≤ k),
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            W1p0Aniso.value (W1p0Aniso.posPartAbove hk u) x ≤
            C_3 * ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
              {x | k < W1p0Aniso.value u x}).toReal) ^
              (1 + anisoHarmonicMean p / ((N : ℝ) * (anisoHarmonicMean p - 1))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hfin := isFiniteMeasure_restrict_of_isBounded hOmega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1pos : 0 < (N : ℝ) - 1 := by linarith
  let qOne : Fin N → ℝ := fun _ ↦ 1
  have _ : Fact (∀ j, 1 ≤ qOne j) := ⟨fun _ ↦ le_rfl⟩
  have hqOne_mean : anisoHarmonicMean qOne = 1 := anisoHarmonicMean_const (by omega) 1
  have hqOne_lt : anisoHarmonicMean qOne < N := by linarith
  let δ : ℝ := (N : ℝ) / ((N : ℝ) - 1)
  have hδ1 : 1 ≤ δ := (one_le_div hN1pos).mpr (by linarith)
  have hδ_gt1 : 1 < δ := (one_lt_div hN1pos).mpr (by linarith)
  have hδ_conj : δ / (δ - 1) = (N : ℝ) := by dsimp only [δ]; field_simp [hN1pos.ne']; ring
  obtain ⟨C₁, hC₁_pos, hTroisi⟩ := W1p0Aniso.exists_norm_valueLp_le_prod_norm_partialDerivLp
    hN hOmega (p := qOne) hqOne_lt hδ1 (by rw [anisoSobolevConj_def, hqOne_mean, mul_one])
  have hpbar_gt1 : 1 < anisoHarmonicMean p := one_lt_anisoHarmonicMean (by omega) hp
  have hpbar_pos : 0 < anisoHarmonicMean p := zero_lt_one.trans hpbar_gt1
  have hpbar_sub_pos : 0 < anisoHarmonicMean p - 1 := sub_pos.mpr hpbar_gt1
  set pBar := anisoHarmonicMean p; set β : ℝ := 1 + pBar / ((N : ℝ) * (pBar - 1))
  set C_3 : ℝ := (C₁ * (M_f / α) ^ (1 / pBar)) ^ (pBar / (pBar - 1))
  refine ⟨C_3, by positivity, ?_⟩
  intro A B f u Λ hsol hA_meas hA_cont hA_bdd hB_sign hf_aesm hf_bdd k hk
  let v := W1p0Aniso.posPartAbove hk u
  let A_k : Set (EuclideanSpace ℝ (Fin N)) := {x | k < W1p0Aniso.value u x}
  have hAk_meas : MeasurableSet A_k :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  let μ_k : ℝ := (μ A_k).toReal; have hμk_nn : 0 ≤ μ_k := ENNReal.toReal_nonneg
  let I : ℝ := ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), W1p0Aniso.value v x
  let E : ℝ := ∑ j : Fin N,
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), |W1p0Aniso.partialDerivLp v j x| ^ (p j)
  have hv_nn : ∀ᵐ x ∂μ, 0 ≤ W1p0Aniso.value v x :=
    (W1p0Aniso.value_posPartAbove_ae hk u).mono fun _ h ↦ h.symm ▸ le_max_right _ _
  have hI_nn : 0 ≤ I := integral_nonneg_of_ae hv_nn
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hE_le : E ≤ (M_f / α) * I :=
    energy_posPartAbove_le hp hsol hα hMf.le hA_meas hA_cont hA_bdd hB_sign hf_aesm hf_bdd hk
  let w : W1p0Aniso Omega qOne := W1p0Aniso.ofExponentLEL (p := p) (q := qOne)
    (fun j ↦ (hp j).le) hOmega.measure_lt_top.ne v
  have hgrad_1 : ∀ j : Fin N, ‖W1p0Aniso.partialDerivLp w j‖ ≤
      E ^ (1 / p j) * μ_k ^ (1 - 1 / p j) := fun j ↦ by
    have hpj := hp j; have hpj0 : 0 < p j := zero_lt_one.trans hpj
    obtain ⟨hg_mem, hg_norm⟩ := eLpNorm_indicator_one_toReal (μ := μ) hAk_meas
      ((one_lt_div (sub_pos.mpr hpj)).mpr (by linarith)).le
    have hnorm_eq : ‖W1p0Aniso.partialDerivLp w j‖ =
        ∫ x in (Omega : Set _), |W1p0Aniso.partialDerivLp v j x| * A_k.indicator (fun _ ↦ 1) x := by
      rw [Lp.norm_def, eLpNorm_congr_ae (W1p0Aniso.ofExponentLEL_partialDerivLp_ae
          (fun i ↦ (hp i).le) hOmega.measure_lt_top.ne v j), ENNReal.ofReal_one,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
        integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)]
      refine integral_congr_ae
        ((W1p0Aniso.partialDerivLp_posPartAbove_ae hk u j).mono fun x hx ↦ ?_)
      by_cases hmem : x ∈ A_k
      · simp only [indicator_of_mem hmem, mul_one]
      · dsimp only
        rw [show W1p0Aniso.partialDerivLp v j x = 0 from hx.trans (indicator_of_notMem hmem _),
          indicator_of_notMem hmem, abs_zero, zero_mul]
    have hhol := PDE.abs_integral_mul_le_eLpNorm_mul (μ := μ) hpj
      ((Lp.memLp (W1p0Aniso.partialDerivLp v j)).norm) hg_mem
    have hhol_nn : 0 ≤ ∫ x, |W1p0Aniso.partialDerivLp v j x| * A_k.indicator (fun _ ↦ 1) x ∂μ :=
      integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [hnorm_eq, ← abs_of_nonneg hhol_nn]
    refine hhol.trans ?_
    have hnorm_v : (eLpNorm (fun x ↦ |W1p0Aniso.partialDerivLp v j x|)
        (ENNReal.ofReal (p j)) μ).toReal ≤ E ^ (1 / p j) := by
      have heq : (eLpNorm (fun x ↦ |W1p0Aniso.partialDerivLp v j x|)
          (ENNReal.ofReal (p j)) μ).toReal = ‖W1p0Aniso.partialDerivLp v j‖ := by
        simp_rw [← Real.norm_eq_abs]; rw [Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (by
        rw [integral_abs_rpow_lp_eq_norm_rpow hpj0]
        exact Finset.single_le_sum (f := fun i : Fin N ↦
          ∫ x in (Omega : Set _), |W1p0Aniso.partialDerivLp v i x| ^ (p i))
          (fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Finset.mem_univ j) : ‖W1p0Aniso.partialDerivLp v j‖ ^ p j ≤ E)
        (by positivity : 0 ≤ 1 / p j)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpj0.ne',
        Real.rpow_one, ← heq] at hpow
    rw [hg_norm, show 1 / (p j / (p j - 1)) = 1 - 1 / p j by
      field_simp [hpj0.ne', (sub_pos.mpr hpj).ne']]
    exact mul_le_mul_of_nonneg_right hnorm_v (Real.rpow_nonneg hμk_nn _)
  have hTroisi_v : (eLpNorm (W1p0Aniso.value v : EuclideanSpace ℝ (Fin N) → ℝ)
      (ENNReal.ofReal δ) μ).toReal ≤ C₁ * E ^ (1 / pBar) * μ_k ^ (1 - 1 / pBar) := by
    have htr := (hTroisi w).2; rw [W1p0Aniso.ofExponentLEL_value] at htr
    refine htr.trans (by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
      calc ∏ j : Fin N, ‖W1p0Aniso.partialDerivLp w j‖ ^ (1 / (N : ℝ))
          ≤ ∏ j : Fin N, (E ^ (1 / p j) * μ_k ^ (1 - 1 / p j)) ^ (1 / (N : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun j _ ↦
              Real.rpow_le_rpow (norm_nonneg _) (hgrad_1 j) (by positivity : 0 ≤ 1 / (N : ℝ))
        _ = (∏ j : Fin N, E ^ (1 / p j * (1 / (N : ℝ)))) *
            ∏ j : Fin N, μ_k ^ ((1 - 1 / p j) * (1 / (N : ℝ))) := by
              rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
              rw [Real.mul_rpow (Real.rpow_nonneg hE_nn _) (Real.rpow_nonneg hμk_nn _),
                ← Real.rpow_mul hE_nn, ← Real.rpow_mul hμk_nn]
        _ = E ^ (1 / pBar) * μ_k ^ (1 - 1 / pBar) := by
            have hs1 : (∑ j : Fin N, 1 / p j * (1 / (N : ℝ))) = 1 / pBar := by
              dsimp only [pBar]; rw [← Finset.sum_mul]
              simp_rw [one_div]; rw [inv_anisoHarmonicMean p, div_eq_mul_inv]
            have hs2 : (∑ j : Fin N, (1 - 1 / p j) * (1 / (N : ℝ))) = 1 - 1 / pBar := by
              rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one, ← hs1, ← Finset.sum_mul]
              field_simp [hNpos.ne']
            rw [prod_rpow_sum_eq hE_nn (fun j ↦ mul_pos (one_div_pos.mpr (zero_lt_one.trans (hp j)))
                (one_div_pos.mpr hNpos)),
              prod_rpow_sum_eq hμk_nn (fun j ↦ mul_pos (sub_pos.mpr
                ((div_lt_one (zero_lt_one.trans (hp j))).mpr (hp j))) (one_div_pos.mpr hNpos)),
              hs1, hs2])
  have hv_mem_δ : MemLp (W1p0Aniso.value v : EuclideanSpace ℝ (Fin N) → ℝ)
      (ENNReal.ofReal δ) μ := by
    have htr := (hTroisi w).1; rwa [W1p0Aniso.ofExponentLEL_value] at htr
  obtain ⟨hgN_mem, hgN_norm⟩ :=
    eLpNorm_indicator_one_toReal (μ := μ) hAk_meas (by linarith : 1 ≤ (N : ℝ))
  have hI_hol : I ≤ C₁ * E ^ (1 / pBar) * μ_k ^ (1 - 1 / pBar + 1 / (N : ℝ)) := by
    have hI_eq : I = ∫ x in (Omega : Set _), W1p0Aniso.value v x * A_k.indicator (fun _ ↦ 1) x := by
      refine integral_congr_ae ?_
      filter_upwards [W1p0Aniso.value_posPartAbove_ae hk u] with x hx
      by_cases hmem : x ∈ A_k
      · simp only [indicator_of_mem hmem, mul_one]
      · rw [hx, max_eq_right (sub_nonpos.mpr (not_lt.mp hmem)), indicator_of_notMem hmem, mul_zero]
    have hhol := PDE.abs_integral_mul_le_eLpNorm_mul hδ_gt1 hv_mem_δ
      (by simpa only [hδ_conj] using hgN_mem)
    rw [← hI_eq, abs_of_nonneg hI_nn, hδ_conj, hgN_norm] at hhol
    refine hhol.trans
      ((mul_le_mul_of_nonneg_right hTroisi_v (Real.rpow_nonneg hμk_nn _)).trans_eq ?_)
    rcases hμk_nn.eq_or_lt with h0 | hpos
    · have h1 : 0 < 1 - 1 / pBar := sub_pos.mpr ((div_lt_one hpbar_pos).mpr hpbar_gt1)
      have h2 : 0 < 1 - 1 / pBar + 1 / (N : ℝ) := by positivity
      rw [← h0, Real.zero_rpow h1.ne', Real.zero_rpow h2.ne', mul_zero, zero_mul]
    · rw [mul_assoc, Real.rpow_add hpos]
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · change I ≤ _; rw [← hI0]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hμk_nn _)
  · have hI_pow : I ^ (1 - 1 / pBar) ≤
        C₁ * (M_f / α) ^ (1 / pBar) * μ_k ^ (1 - 1 / pBar + 1 / (N : ℝ)) := by
      have hEp := Real.rpow_le_rpow hE_nn hE_le (by positivity : 0 ≤ 1 / pBar)
      rw [Real.mul_rpow (by positivity) hI_nn] at hEp
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hI_pos (1 / pBar))
      rw [← Real.rpow_add hI_pos, sub_add_cancel, Real.rpow_one]
      exact hI_hol.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEp hC₁_pos.le)
        (Real.rpow_nonneg hμk_nn _)).trans_eq (by ring))
    have hraised := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hI_pow
      (by positivity : 0 ≤ pBar / (pBar - 1))
    rw [← Real.rpow_mul hI_nn, show (1 - 1 / pBar) * (pBar / (pBar - 1)) = 1 by
        field_simp [hpbar_pos.ne', hpbar_sub_pos.ne'], Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hμk_nn _), ← Real.rpow_mul hμk_nn,
      show (1 - 1 / pBar + 1 / (N : ℝ)) * (pBar / (pBar - 1)) = β by
        dsimp only [β]; field_simp [hpbar_pos.ne', hpbar_sub_pos.ne', hNpos.ne']] at hraised
    exact hraised

private lemma exists_stampacchiaConst_bound {N : ℕ} (hN : 2 ≤ N)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j)
    {α M_f : ℝ} (hα : 0 < α) (hMf : 0 ≤ M_f) :
    ∃ C_inf : ℝ, 0 ≤ C_inf ∧
      ∀ {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
        {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
        {f : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p0Aniso Omega p} {Λ : ℝ},
        IsAnisoLerayLionsWeakSol A B f u →
        (∀ j s, Measurable (fun x ↦ A j x s)) → (∀ j x, Continuous (A j x)) →
        (∀ j x s, α ≤ A j x s ∧ A j x s ≤ Λ) → (∀ x s ξ, 0 ≤ B x s ξ * s) →
        AEStronglyMeasurable f (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), |f x| ≤ M_f) →
        ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
          W1p0Aniso.value u x ≤ C_inf := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hfin := isFiniteMeasure_restrict_of_isBounded hOmega
  rcases hMf.eq_or_lt with rfl | hMf_pos
  · refine ⟨0, le_rfl, fun {A B f u Λ} hsol hA_meas hA_cont hA_bdd hB_sign hf_aesm hf_bdd ↦ ?_⟩
    let v := W1p0Aniso.posPartAbove (le_refl (0 : ℝ)) u
    have hE0 : ∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        |W1p0Aniso.partialDerivLp v j x| ^ (p j) ≤ 0 :=
      (energy_posPartAbove_le hp hsol hα le_rfl hA_meas hA_cont hA_bdd hB_sign
        hf_aesm hf_bdd le_rfl).trans_eq (by simp only [zero_div, zero_mul])
    have hj₀ : Fin N := ⟨0, by omega⟩
    have hv_d0 : W1p0Aniso.partialDerivLp v hj₀ = 0 := by
      have hp0 : 0 < p hj₀ := zero_lt_one.trans (hp hj₀)
      have hnorm0 : ‖W1p0Aniso.partialDerivLp v hj₀‖ ^ (p hj₀) = 0 := le_antisymm (by
        rw [integral_abs_rpow_lp_eq_norm_rpow hp0]
        exact (Finset.single_le_sum (fun i _ ↦ integral_nonneg fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ hj₀)).trans hE0)
        (Real.rpow_nonneg (norm_nonneg _) _)
      exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp hnorm0)
    obtain ⟨_, _, hCv⟩ := W1p0Aniso.exists_norm_value_le_mul_norm_partialDerivLp (p := p) hOmega hj₀
    have hv_val0 : W1p0Aniso.value v = 0 := norm_eq_zero.mp (le_antisymm
      ((hCv v).trans (by simp only [hv_d0, norm_zero, mul_zero, le_refl])) (norm_nonneg _))
    filter_upwards [W1p0Aniso.value_posPartAbove_ae (le_refl (0 : ℝ)) u,
      show (W1p0Aniso.value v : _ → ℝ) =ᵐ[μ] 0 by rw [hv_val0]; exact Lp.coeFn_zero ℝ 1 μ]
      with x hvp hv0
    rw [hv0, Pi.zero_apply, sub_zero] at hvp
    linarith [hvp.symm ▸ le_max_left (W1p0Aniso.value u x) (0 : ℝ)]
  · obtain ⟨C_3, hC3_pos, hrec_int⟩ :=
      integral_posPartAbove_le_rpow_measure hN hOmega hp hα hMf_pos
    have hpbar_gt1 : 1 < anisoHarmonicMean p := one_lt_anisoHarmonicMean (by omega) hp
    have hpbar_sub_pos : 0 < anisoHarmonicMean p - 1 := sub_pos.mpr hpbar_gt1
    set pBar := anisoHarmonicMean p; set β : ℝ := 1 + pBar / ((N : ℝ) * (pBar - 1))
    have hβ_gt1 : 1 < β := by
      have hpbar_pos : 0 < pBar := zero_lt_one.trans hpbar_gt1
      dsimp only [β]; linarith [show 0 < pBar / ((N : ℝ) * (pBar - 1)) by positivity]
    let V₀ : ℝ := (volume (Omega : Set (EuclideanSpace ℝ (Fin N)))).toReal
    set C_inf : ℝ := C_3 * V₀ ^ (β - 1) * (2 : ℝ) ^ (β / (β - 1))
    refine ⟨C_inf, by positivity, fun {A B f u Λ} hsol hAm hAc hAb hBs hfm hfb ↦ ?_⟩
    let φ : ℝ → ℝ := fun t ↦ (μ {x | t < W1p0Aniso.value u x}).toReal
    have hφ_nn : ∀ h, 0 ≤ h → 0 ≤ φ h := fun _ _ ↦ ENNReal.toReal_nonneg
    have hφ_anti : AntitoneOn φ (Set.Ici 0) := fun k _ h _ hkh ↦
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun x hx ↦ hkh.trans_lt hx)
    have hφ_rec : ∀ k h, 0 ≤ k → k < h →
        φ h ≤ ∑ _i : Fin 1, (C_3 / (h - k)) ^ (1 : ℝ) * φ k ^ β := fun k h hk hkh ↦ by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.rpow_one]
      let A_h : Set (EuclideanSpace ℝ (Fin N)) := {x | h < W1p0Aniso.value u x}
      have hAh_meas : MeasurableSet A_h :=
        measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
      have hval_int : Integrable (W1p0Aniso.value (W1p0Aniso.posPartAbove hk u)) μ :=
        memLp_one_iff_integrable.mp (Lp.memLp _)
      have hcheb : (h - k) * φ h ≤
          ∫ x in (Omega : Set _), W1p0Aniso.value (W1p0Aniso.posPartAbove hk u) x := by
        rw [show (h - k) * φ h = ∫ _ in A_h, (h - k) ∂μ by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]]
        have hle1 : ∫ _ in A_h, (h - k) ∂μ ≤
            ∫ x in A_h, W1p0Aniso.value (W1p0Aniso.posPartAbove hk u) x ∂μ := by
          refine integral_mono_ae (integrable_const _) hval_int.integrableOn ?_
          filter_upwards [ae_restrict_of_ae (W1p0Aniso.value_posPartAbove_ae hk u),
            ae_restrict_mem hAh_meas] with x hvp hx
          have hlt : h < W1p0Aniso.value u x := hx
          rw [hvp]; exact (by linarith : h - k ≤ W1p0Aniso.value u x - k).trans (le_max_left _ _)
        exact hle1.trans (setIntegral_le_integral hval_int
          ((W1p0Aniso.value_posPartAbove_ae hk u).mono fun _ hx ↦ hx ▸ le_max_right _ _))
      exact (le_div_iff₀' (sub_pos.mpr hkh)).mpr
        (hcheb.trans (hrec_int hsol hAm hAc hAb hBs hfm hfb hk)) |>.trans_eq (by ring)
    have hext := SpecificLimits.apply_add_multiStampacchiaShift_eq_zero
      (ι := Fin 1) (φ := φ) (k₀ := 0)
      (M := fun _ ↦ C_3) (α := fun _ ↦ 1) (β := fun _ ↦ β)
      (fun _ ↦ hC3_pos) (fun _ ↦ zero_lt_one) (fun _ ↦ hβ_gt1) hφ_nn hφ_anti hφ_rec
    rw [zero_add, SpecificLimits.multiStampacchiaShift_eq_of_unique (ι := Fin 1) (fun _ ↦ C_3)
      (fun _ ↦ 1) (fun _ ↦ β) one_ne_zero hβ_gt1.ne' (hφ_nn 0 le_rfl), div_one] at hext
    have hshift_le : C_3 * φ 0 ^ (β - 1) * (2 : ℝ) ^ (β / (β - 1)) ≤ C_inf := by
      have hφ0_le : φ 0 ≤ V₀ := ENNReal.toReal_mono hOmega.measure_lt_top.ne
        ((measure_mono (Set.subset_univ _)).trans_eq (Measure.restrict_apply_univ _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hφ_nn 0 le_rfl) hφ0_le (sub_pos.mpr hβ_gt1).le) hC3_pos.le)
        (by positivity)
    have hCinf_nn : 0 ≤ C_inf := by positivity
    have hφ_Cinf : φ C_inf = 0 := le_antisymm
      ((hφ_anti (mul_nonneg (mul_nonneg hC3_pos.le (Real.rpow_nonneg (hφ_nn 0 le_rfl) _))
        (by positivity)) hCinf_nn hshift_le).trans_eq hext)
      (hφ_nn C_inf hCinf_nn)
    have hmeas_zero : μ {x | ¬ W1p0Aniso.value u x ≤ C_inf} = 0 := by
      simpa only [not_le] using
        ((ENNReal.toReal_eq_zero_iff _).mp hφ_Cinf).resolve_right (measure_ne_top μ _)
    rwa [← ae_iff] at hmeas_zero

private lemma exists_stampacchiaConst_abs_bound {N : ℕ} (hN : 2 ≤ N)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j)
    {α M_f : ℝ} (hα : 0 < α) (hMf : 0 ≤ M_f) :
    ∃ C_inf : ℝ, 0 ≤ C_inf ∧
      ∀ {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
        {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
        {f : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p0Aniso Omega p} {Λ : ℝ},
        IsAnisoLerayLionsWeakSol A B f u →
        (∀ j s, Measurable (fun x ↦ A j x s)) → (∀ j x, Continuous (A j x)) →
        (∀ j x s, α ≤ A j x s ∧ A j x s ≤ Λ) → (∀ x s ξ, 0 ≤ B x s ξ * s) →
        AEStronglyMeasurable f (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), |f x| ≤ M_f) →
        ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
          |W1p0Aniso.value u x| ≤ C_inf := by
  obtain ⟨C_inf, hCinf, hbound⟩ := exists_stampacchiaConst_bound hN hOmega hp hα hMf
  refine ⟨C_inf, hCinf, fun {A B f u Λ} hsol hA_meas hA_cont hA_bdd hB_sign hf_aesm hf_bdd ↦ ?_⟩
  have hpos := hbound hsol hA_meas hA_cont hA_bdd hB_sign hf_aesm hf_bdd
  have hneg := hbound (isAnisoLerayLionsWeakSol_neg hsol)
    (fun j s ↦ hA_meas j (-s)) (fun j x ↦ (hA_cont j x).comp continuous_neg)
    (fun j x s ↦ hA_bdd j x (-s))
    (fun x s ξ ↦ by simpa only [neg_mul, mul_neg] using hB_sign x (-s) (-ξ))
    hf_aesm.neg (hf_bdd.mono fun x hx ↦ by simp only [Pi.neg_apply, abs_neg]; exact hx)
  filter_upwards [hpos, hneg, Lp.coeFn_neg (W1p0Aniso.value u)] with x hx1 hx2 hn
  rw [W1p0Aniso.value_neg, hn, Pi.neg_apply] at hx2; exact abs_le.mpr ⟨by linarith, hx1⟩

/-- **Uniform $L^\infty$ a priori bound for anisotropic Leray–Lions weak solutions.**
When `N ≥ 2`, `Omega ⊆ ℝ^N` is bounded open, and `∀ j, 1 < p j`, there exists a uniform constant
`C_inf ≥ 0` depending only on `N`, `Omega`, `p`, `α`, and `M_f` (and independent of `Λ` and any
`L^∞` bound on `B`) such that every weak solution `u` satisfies `|u(x)| ≤ C_inf` a.e. in `Omega`.
-/
theorem exists_uniform_bound_of_isAnisoLerayLionsWeakSol {N : ℕ} (hN : 2 ≤ N)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j)
    {α M_f : ℝ} (hα : 0 < α) (hMf : 0 ≤ M_f) :
    ∃ C_inf : ℝ, 0 ≤ C_inf ∧
      ∀ {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
        {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
        {f : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p0Aniso Omega p} {Λ : ℝ},
        IsAnisoLerayLionsWeakSol A B f u →
        (∀ j s, Measurable (fun x ↦ A j x s)) → (∀ j x, Continuous (A j x)) →
        (∀ j x s, α ≤ A j x s ∧ A j x s ≤ Λ) → (∀ x s ξ, 0 ≤ B x s ξ * s) →
        Measurable f → (∀ x, |f x| ≤ M_f) →
        ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
          |W1p0Aniso.value u x| ≤ C_inf := by
  obtain ⟨C_inf, hCinf, hbound⟩ := exists_stampacchiaConst_abs_bound hN hOmega hp hα hMf
  exact ⟨C_inf, hCinf, fun hsol hAm hAc hAb hBs hfm hfb ↦
    hbound hsol hAm hAc hAb hBs hfm.aestronglyMeasurable (Eventually.of_forall hfb)⟩

/-- **Essential boundedness of weak solutions with $L^\infty$ right-hand side.**
If `N ≥ 2`, `Omega` is bounded open, `∀ j, 1 < p j`, and `u` solves `IsAnisoLerayLionsWeakSol`
with elliptic `α ≤ A_j ≤ Λ`, sign-preserving `B`, and `f ∈ L^∞(Omega)`, then `u ∈ L^∞(Omega)`. -/
theorem IsAnisoLerayLionsWeakSol.memLp_top_of_bounded_rhs {N : ℕ} (hN : 2 ≤ N)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j)
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p0Aniso Omega p}
    (hsol : IsAnisoLerayLionsWeakSol A B f u)
    {α Λ : ℝ} (hα : 0 < α)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s))
    (hA_cont : ∀ j x, Continuous (A j x))
    (hA_bdd : ∀ j x s, α ≤ A j x s ∧ A j x s ≤ Λ)
    (hB_sign : ∀ x s ξ, 0 ≤ B x s ξ * s)
    (hf : MemLp f ∞ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    MemLp (W1p0Aniso.value u) ∞ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let M_f : ℝ := (eLpNormEssSup f μ).toReal
  have hf_top : eLpNormEssSup f μ ≠ ∞ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]; exact hf.eLpNorm_lt_top.ne
  obtain ⟨C_inf, _, hbound⟩ :=
    exists_stampacchiaConst_abs_bound hN hOmega hp hα (M_f := M_f) ENNReal.toReal_nonneg
  refine memLp_top_of_bound (Lp.aestronglyMeasurable _) C_inf ?_
  filter_upwards [hbound hsol hA_meas hA_cont hA_bdd hB_sign hf.aestronglyMeasurable
    ((ae_le_eLpNormEssSup (f := f) (μ := μ)).mono fun _ hx ↦ by
      simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
        ENNReal.toReal_mono hf_top hx)] with x hx
  rwa [Real.norm_eq_abs]

end StampacchiaBounds

end AnisotropicSobolev

end
