module

public import PaperLib.Analysis.Sobolev.Anisotropic.Basic
public import PaperLib.Analysis.Sobolev.Anisotropic.Reflexivity
public import PaperLib.Analysis.Sobolev.Anisotropic.Embedding
public import PaperLib.Analysis.Sobolev.Anisotropic.Truncation
public import PaperLib.Analysis.Sobolev.Anisotropic.BoundedProduct

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
import PaperLib.Analysis.NonlinearPotentialPDE.SobolevSubsequence
import PaperLib.MeasureTheory.Function.VitaliConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Existence and Nonnegativity for Coercive Anisotropic Leray–Lions Problems

This module establishes existence and nonnegativity of weak solutions in
`AnisotropicSobolev.W1p0Aniso` to homogeneous Dirichlet boundary value problems of Leray–Lions
type with anisotropic `p`-Laplace principal part and natural-growth lower-order terms on bounded
open subsets `Omega ⊆ EuclideanSpace ℝ (Fin N)` (`[NeZero N]`, `1 < p j`), proved under standard
Lean axioms.

## Main declarations

* `AnisotropicSobolev.IsAnisoLerayLionsWeakSol`,
  `AnisotropicSobolev.isAnisoLerayLionsWeakSol_iff`: weak solution predicate against bounded test
  functions `φ ∈ W_0^{1, p}(Omega) ∩ L^∞(Omega)`.
* `AnisotropicSobolev.IsAnisoLerayLionsWeakSol.ae_nonneg`: nonnegativity principle (`0 ≤ u` a.e.
  in `Omega`) for weak solutions under nonnegative right-hand side `f ≥ 0` a.e.
* `AnisotropicSobolev.exists_anisoLerayLionsGalerkinSol`: existence of a finite-dimensional
  Galerkin approximate solution in any finite-dimensional subspace `V ⊆ W1p0Aniso Omega p` via
  Brouwer's fixed-point theorem.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace AnisotropicSobolev

open TauCeti

local instance instFactOneLeOfRealLerayLions {N : ℕ} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (j : Fin N) : Fact (1 ≤ ENNReal.ofReal (p j)) :=
  aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)

/-! ### Weak formulation of anisotropic Leray–Lions Dirichlet problems -/

section WeakFormulation

/-- Weak solution predicate in `W1p0Aniso Omega p` for the anisotropic Leray–Lions Dirichlet
problem `-∑_j D_j (A_j(x, u) |D_j u|^{p_j - 2} D_j u) + B(x, u, Du) = f` in `Omega`, tested
against all `φ ∈ W_0^{1, p}(Omega) ∩ L^∞(Omega)`. -/
def IsAnisoLerayLionsWeakSol {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : W1p0Aniso Omega p) : Prop :=
  ∀ φ : W1p0Aniso Omega p,
    MemLp (W1p0Aniso.value φ) ∞ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →
    (∑ j : Fin N,
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        A j x (W1p0Aniso.value u x) *
          |W1p0Aniso.partialDerivLp u j x| ^ (p j - 2) *
          W1p0Aniso.partialDerivLp u j x *
          W1p0Aniso.partialDerivLp φ j x) +
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
          W1p0Aniso.value φ x =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), f x * W1p0Aniso.value φ x

/-- Definitional characterization of `IsAnisoLerayLionsWeakSol`. -/
theorem isAnisoLerayLionsWeakSol_iff {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p0Aniso Omega p} :
    IsAnisoLerayLionsWeakSol A B f u ↔
      ∀ φ : W1p0Aniso Omega p,
        MemLp (W1p0Aniso.value φ) ∞ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →
        (∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          A j x (W1p0Aniso.value u x) * |W1p0Aniso.partialDerivLp u j x| ^ (p j - 2) *
            W1p0Aniso.partialDerivLp u j x * W1p0Aniso.partialDerivLp φ j x) +
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
              W1p0Aniso.value φ x =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), f x * W1p0Aniso.value φ x :=
  Iff.rfl

end WeakFormulation

/-! ### Scalar flux and Boccardo–Murat exponential cutoffs -/

section ScalarAux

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

private lemma pFlux_mul_self_eq_decomp (q ξ η : ℝ) :
    pFlux q ξ * ξ =
      (pFlux q ξ - pFlux q η) * (ξ - η) + pFlux q ξ * η + pFlux q η * (ξ - η) := by
  ring

private def psiBM (lam s : ℝ) : ℝ := s * Real.exp (lam * s ^ 2)

private def psiBM' (lam s : ℝ) : ℝ := (1 + 2 * lam * s ^ 2) * Real.exp (lam * s ^ 2)

private lemma psiBM_zero (lam : ℝ) : psiBM lam 0 = 0 := by simp [psiBM]

private lemma continuous_psiBM (lam : ℝ) : Continuous (psiBM lam) :=
  continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))

private lemma continuous_psiBM' (lam : ℝ) : Continuous (psiBM' lam) :=
  (continuous_const.add (continuous_const.mul (continuous_pow 2))).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))

private lemma psiBM'_pos {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) : 0 < psiBM' lam s := by
  unfold psiBM'
  exact mul_pos (by nlinarith [sq_nonneg s]) (Real.exp_pos _)

private lemma abs_psiBM_mono {lam : ℝ} (hlam : 0 ≤ lam) {s t : ℝ} (hst : |s| ≤ |t|) :
    |psiBM lam s| ≤ |psiBM lam t| := by
  rw [psiBM, psiBM, _root_.abs_mul, _root_.abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith [abs_nonneg s, sq_abs s, sq_abs t]
  exact mul_le_mul hst (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hlam))
    (Real.exp_nonneg _) (abs_nonneg t)

private lemma psiBM'_mono_abs {lam : ℝ} (hlam : 0 ≤ lam) {s t : ℝ} (hst : |s| ≤ |t|) :
    psiBM' lam s ≤ psiBM' lam t := by
  unfold psiBM'
  have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith [abs_nonneg s, sq_abs s, sq_abs t]
  exact mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hlam))
    (Real.exp_nonneg _) (by nlinarith [sq_nonneg t])

private lemma hasDerivAt_psiBM (lam s : ℝ) : HasDerivAt (psiBM lam) (psiBM' lam s) s := by
  have h2 : HasDerivAt (fun t : ℝ ↦ lam * t ^ 2) (lam * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul lam
  convert (hasDerivAt_id s).mul h2.exp using 1
  · rfl
  · dsimp only [psiBM', id]; ring

private lemma psiBM_coercive {c₀ : ℝ} (s : ℝ) :
    (1 / 2 : ℝ) ≤ psiBM' (c₀ ^ 2 + 1) s - c₀ * |psiBM (c₀ ^ 2 + 1) s| := by
  set lam := c₀ ^ 2 + 1
  have hexp : 1 ≤ Real.exp (lam * s ^ 2) :=
    Real.one_le_exp (mul_nonneg (by positivity) (sq_nonneg s))
  have hpoly : (1 / 2 : ℝ) ≤ 1 + 2 * lam * s ^ 2 - c₀ * |s| := by
    dsimp only [lam]; rw [← sq_abs s]
    nlinarith [sq_nonneg (c₀ * |s| - 1 / 2), sq_nonneg |s|]
  rw [psiBM', psiBM, _root_.abs_mul, abs_of_pos (Real.exp_pos _),
    show (1 + 2 * lam * s ^ 2) * Real.exp (lam * s ^ 2) - c₀ * (|s| * Real.exp (lam * s ^ 2)) =
      (1 + 2 * lam * s ^ 2 - c₀ * |s|) * Real.exp (lam * s ^ 2) by ring]
  nlinarith

private def psiCut (lam R t : ℝ) : ℝ :=
  if t < -R then psiBM lam (-R) + psiBM' lam (-R) * (t + R)
  else if R < t then psiBM lam R + psiBM' lam R * (t - R)
  else psiBM lam t

private lemma psiCut_zero {lam R : ℝ} (hR : 0 ≤ R) : psiCut lam R 0 = 0 := by
  unfold psiCut; split_ifs <;> first | linarith | exact psiBM_zero lam

private lemma psiCut_eq_of_abs_le {lam R t : ℝ} (ht : |t| ≤ R) :
    psiCut lam R t = psiBM lam t := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht; unfold psiCut; split_ifs <;> linarith

private lemma psiCut_of_lt {lam R t : ℝ} (ht : t < -R) :
    psiCut lam R t = psiBM lam (-R) + psiBM' lam (-R) * (t + R) := by
  unfold psiCut; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private lemma psiCut_of_gt {lam R t : ℝ} (hR : 0 ≤ R) (ht : R < t) :
    psiCut lam R t = psiBM lam R + psiBM' lam R * (t - R) := by
  unfold psiCut
  rw [ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr (by linarith)),
    ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private lemma hasDerivAt_psiCut {lam R : ℝ} (hR : 0 ≤ R) (t₀ : ℝ) :
    HasDerivAt (psiCut lam R) (psiBM' lam (anisoTruncFun R t₀)) t₀ := by
  have hlin_l : ∀ x : ℝ, HasDerivAt (fun t ↦ psiBM lam (-R) + psiBM' lam (-R) * (t + R))
      (psiBM' lam (-R)) x := fun x ↦ by
    simpa using (((hasDerivAt_id x).add_const R).const_mul (psiBM' lam (-R))
      |>.const_add (psiBM lam (-R)))
  have hlin_r : ∀ x : ℝ, HasDerivAt (fun t ↦ psiBM lam R + psiBM' lam R * (t - R))
      (psiBM' lam R) x := fun x ↦ by
    simpa using (((hasDerivAt_id x).sub_const R).const_mul (psiBM' lam R)
      |>.const_add (psiBM lam R))
  have hcut_l : ∀ t ≤ -R, psiCut lam R t = psiBM lam (-R) + psiBM' lam (-R) * (t + R) := by
    intro t ht; rcases lt_or_eq_of_le ht with h | rfl
    · exact psiCut_of_lt h
    · rw [psiCut_eq_of_abs_le (by simp [abs_of_nonneg hR])]; ring
  have hcut_r : ∀ t, R ≤ t → psiCut lam R t = psiBM lam R + psiBM' lam R * (t - R) := by
    intro t ht; rcases lt_or_eq_of_le ht with h | rfl
    · exact psiCut_of_gt hR h
    · rw [psiCut_eq_of_abs_le (by simp [abs_of_nonneg hR])]; ring
  by_cases hlt : t₀ < -R
  · rw [anisoTruncFun_def, max_eq_right hlt.le, min_eq_left (by linarith)]
    exact (hlin_l t₀).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hlt) fun _ h ↦ psiCut_of_lt h)
  · by_cases hgt : R < t₀
    · rw [anisoTruncFun_def, max_eq_left (by linarith), min_eq_right hgt.le]
      exact (hlin_r t₀).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun _ h ↦ psiCut_of_gt hR h)
    · have hm : -R ≤ t₀ ∧ t₀ ≤ R := ⟨not_lt.mp hlt, not_lt.mp hgt⟩
      rw [anisoTruncFun_eq_self_of_abs_le (abs_le.mpr hm)]
      by_cases hR0 : R = 0
      · subst hR0
        have ht0 : t₀ = 0 := by linarith
        subst ht0; rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
        · simp only [neg_zero, add_zero] at hlin_l hcut_l
          have hleft := (hlin_l 0).hasDerivWithinAt.congr (s := Set.Iic 0)
            hcut_l (hcut_l 0 (le_refl 0))
          have hright := (hlin_r 0).hasDerivWithinAt.congr (s := Set.Ici 0)
            hcut_r (hcut_r 0 (le_refl 0))
          exact hleft.union hright
      · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
        rcases eq_or_lt_of_le hm.1 with rfl | hgtL
        · rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
          refine ((hlin_l (-R)).hasDerivWithinAt.congr hcut_l (hcut_l (-R) le_rfl)).union
            ((hasDerivAt_psiBM lam (-R)).hasDerivWithinAt.congr_of_eventuallyEq ?_
              (psiCut_eq_of_abs_le (by simp [abs_of_nonneg hR])))
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : -R < R)),
            self_mem_nhdsWithin] with t htR htL
          exact psiCut_eq_of_abs_le (abs_le.mpr ⟨htL, htR.le⟩)
        · rcases eq_or_lt_of_le hm.2 with htR | hltR
          · rw [htR, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
            refine ((hasDerivAt_psiBM lam R).hasDerivWithinAt.congr_of_eventuallyEq ?_
              (psiCut_eq_of_abs_le (by simp [abs_of_nonneg hR]))).union
              ((hlin_r R).hasDerivWithinAt.congr hcut_r (hcut_r R le_rfl))
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -R < R)),
              self_mem_nhdsWithin] with t htL htR'
            exact psiCut_eq_of_abs_le (abs_le.mpr ⟨htL.le, htR'⟩)
          · exact (hasDerivAt_psiBM lam t₀).congr_of_eventuallyEq
              (Filter.Eventually.mono (Ioo_mem_nhds hgtL hltR) fun _ h ↦
                psiCut_eq_of_abs_le (abs_le.mpr ⟨h.1.le, h.2.le⟩))

private lemma deriv_psiCut {lam R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    deriv (psiCut lam R) t = psiBM' lam (anisoTruncFun R t) :=
  (hasDerivAt_psiCut hR t).deriv

private lemma contDiff_psiCut {lam R : ℝ} (hR : 0 ≤ R) : ContDiff ℝ 1 (psiCut lam R) :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_psiCut hR t).differentiableAt, by
    rw [show deriv (psiCut lam R) =
      fun t ↦ psiBM' lam (anisoTruncFun R t) from funext (deriv_psiCut hR)]
    exact (continuous_psiBM' lam).comp (continuous_anisoTruncFun R)⟩

private lemma nnnorm_deriv_psiCut_le {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R) (t : ℝ) :
    ‖deriv (psiCut lam R) t‖₊ ≤ (psiBM' lam R).toNNReal := by
  have hpos := psiBM'_pos hlam (anisoTruncFun R t)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_psiCut hR, abs_of_pos hpos,
    Real.coe_toNNReal _ (psiBM'_pos hlam R).le]
  exact psiBM'_mono_abs hlam (by simpa only [abs_of_nonneg hR] using abs_anisoTruncFun_le hR t)

private lemma abs_psiCut_le {lam R t : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R) (ht : |t| ≤ R) :
    |psiCut lam R t| ≤ psiBM lam R := by
  rw [psiCut_eq_of_abs_le ht]
  refine (abs_psiBM_mono hlam (ht.trans (le_abs_self R))).trans_eq ?_
  dsimp only [psiBM]
  rw [_root_.abs_mul, abs_of_nonneg hR, abs_of_pos (Real.exp_pos _)]

end ScalarAux

/-! ### Carathéodory measurability and nonnegativity principle -/

section CaratheodoryAux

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
  have hpair : AEStronglyMeasurable (fun x ↦ (v x, ξ x)) μ :=
    hv.prodMk (aestronglyMeasurable_iff_aemeasurable.mpr
      (aemeasurable_pi_iff.mpr fun j ↦ (hξ j).aemeasurable))
  obtain ⟨w, hw, hvw⟩ := hpair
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
    have hx' : (v x, ξ x) = w x := hx
    change Tendsto (fun n ↦ B x (hw.approx n x).1 (hw.approx n x).2) atTop
      (𝓝 (B x (v x, ξ x).1 (v x, ξ x).2))
    rw [hx']
    exact ((hB_cont x).tendsto (w x)).comp (hw.tendsto_approx x)

private lemma aestronglyMeasurable_caratheodory_val {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hg_meas : ∀ s, Measurable (fun x ↦ g x s))
    (hg_cont : ∀ x, Continuous (g x))
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    AEStronglyMeasurable (fun x ↦ g x (v x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  aestronglyMeasurable_caratheodory_val_grad (B := fun x s _ ↦ g x s)
    (ξ := fun _ _ ↦ (0 : ℝ))
    (fun s _ ↦ hg_meas s) (fun x ↦ (hg_cont x).comp continuous_fst) hv
    (fun _ ↦ aestronglyMeasurable_const (b := (0 : ℝ)))

private lemma integrable_abs_rpow_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 0 < q) (g : Lp ℝ (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ |g x| ^ q) μ := by
  have hi := (Lp.memLp g).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using hi

private lemma integral_abs_rpow_lp_eq_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 0 < q) (g : Lp ℝ (ENNReal.ofReal q) μ) :
    ‖g‖ ^ q = ∫ x, |g x| ^ q ∂μ := by
  rw [Lp.norm_def]
  simpa only [Real.norm_eq_abs] using
    PaperLib.MeasureTheory.eLpNorm_toReal_rpow_eq_integral hq (Lp.memLp g)

end CaratheodoryAux

section Nonnegativity

private lemma eq_zero_of_forall_partialDerivLp_eq_zero {N : ℕ} [NeZero N]
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] {w : W1p0Aniso Omega p}
    (hw : ∀ j : Fin N, W1p0Aniso.partialDerivLp w j = 0) : w = 0 := by
  have hgrad0 : W1p.gradient (w.toW1p01 : W1p volume Omega 1) = 0 := by
    apply Lp.ext
    have hcoord : ∀ j : Fin N,
        ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
          (W1p.gradient (w.toW1p01 : W1p volume Omega 1) x) j = 0 := fun j ↦ by
      have h0j : (W1p0Aniso.partialDerivLp w j : EuclideanSpace ℝ (Fin N) → ℝ)
          =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))] 0 := by
        rw [hw j]; exact Lp.coeFn_zero ℝ (ENNReal.ofReal (p j)) _
      filter_upwards [W1p0Aniso.coeFn_partialDerivLp_ae w j, h0j] with x h1 h2
      rw [W1p0Aniso.coe_toW1p01]
      have h1' : (W1p0Aniso.partialDerivLp w j : EuclideanSpace ℝ (Fin N) → ℝ) x =
          (W1p.gradient w.toW1pAniso.toW1p1 x) j := by rw [h1, anisoPartialDerivFun_def]
      rw [← h1', h2]; rfl
    filter_upwards [ae_all_iff.mpr hcoord,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 1
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))] with x hx hz
    rw [hz]; ext j; exact hx j
  let wTop : W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 1 :=
    W1p0.extendByZeroL le_top w.toW1p01
  have hgradTop :
      W1p.gradient (wTop : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 1) = 0 := by
    rw [← norm_eq_zero, W1p0.norm_gradient_extendByZeroL, hgrad0, norm_zero]
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (E := EuclideanSpace ℝ (Fin N)) (mu := volume) (Omega := ⊤) (p := 1)
    isPreconnected_univ hgradTop
  have hc_ae : ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _),
      W1p.value (wTop : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 1) x = c := hc
  have hint_c : Integrable (fun _ : EuclideanSpace ℝ (Fin N) ↦ |c|)
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _)) := by
    have h1 := (Lp.memLp
      (W1p.value (wTop : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 1))).integrable_norm_rpow
      one_ne_zero ENNReal.one_ne_top
    rw [ENNReal.toReal_one] at h1
    refine h1.congr (hc_ae.mono fun _ hx ↦ by
      dsimp only; rw [hx, Real.rpow_one, Real.norm_eq_abs])
  have hc0 : c = 0 := by
    by_contra hne
    rw [Opens.coe_top, Measure.restrict_univ] at hint_c
    exact ((integrable_const_iff.mp hint_c).resolve_left
      (abs_ne_zero.mpr hne)).measure_univ_lt_top.ne (by simp)
  have hvalTop0 : W1p.value (wTop : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) 1) = 0 := by
    apply Lp.ext
    filter_upwards [hc_ae, Lp.coeFn_zero ℝ 1
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N))))]
      with x hx hz
    rw [hx, hc0]; exact hz.symm
  have hval0 : W1p0Aniso.value w = 0 := by
    have hnorm0 : ‖W1p.value (w.toW1p01 : W1p volume Omega 1)‖ = 0 := by
      rw [← W1p0.norm_value_extendByZeroL le_top, hvalTop0, norm_zero]
    rw [W1p0Aniso.value_def, W1pAniso.value_def, ← W1p0Aniso.coe_toW1p01]
    exact norm_eq_zero.mp hnorm0
  exact W1p0Aniso.ext_value (hval0.trans W1p0Aniso.value_zero.symm)

/-- **Nonnegativity principle for coercive anisotropic Leray–Lions weak solutions.** If `u`
solves the weak problem with Carathéodory bounded coercive coefficients `α ≤ A_j(x, s) ≤ Λ`,
sign-preserving `B(x, s, ξ) s ≥ 0`, and `f ≥ 0` a.e. in `Omega`, then `u ≥ 0` a.e. in `Omega`. -/
theorem IsAnisoLerayLionsWeakSol.ae_nonneg {N : ℕ} [NeZero N]
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p0Aniso Omega p}
    (hsol : IsAnisoLerayLionsWeakSol A B f u)
    {α Λ : ℝ} (hα : 0 < α)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s))
    (hA_cont : ∀ j x, Continuous (A j x))
    (hA : ∀ j x s, α ≤ A j x s ∧ A j x s ≤ Λ)
    (hB : ∀ x s ξ, 0 ≤ B x s ξ * s)
    (hf : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ f x) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ W1p0Aniso.value u x := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let w := W1p0Aniso.trunc zero_le_one (W1p0Aniso.negPart u)
  let φ := -w
  have hφ_top : MemLp (W1p0Aniso.value φ) ∞ μ := by
    have hneg : (W1p0Aniso.value φ : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] -W1p0Aniso.value w := by
      rw [show φ = -w from rfl, W1p0Aniso.value_neg]; exact Lp.coeFn_neg (W1p0Aniso.value w)
    exact (W1p0Aniso.memLp_top_value_trunc zero_le_one (W1p0Aniso.negPart u)).neg.ae_eq hneg.symm
  have heq := hsol φ hφ_top
  have hφ_val : ∀ᵐ x ∂μ, W1p0Aniso.value φ x = -min (max (-W1p0Aniso.value u x) 0) 1 := by
    filter_upwards [Lp.coeFn_neg (W1p0Aniso.value w),
      W1p0Aniso.value_trunc_ae zero_le_one (W1p0Aniso.negPart u),
      W1p0Aniso.value_negPart_ae u] with x hneg htr hnp
    rw [show φ = -w from rfl, W1p0Aniso.value_neg, hneg, Pi.neg_apply, htr, hnp,
      max_eq_left (by linarith [le_max_right (-W1p0Aniso.value u x) (0 : ℝ)])]
  have hw_deriv (j : Fin N) : ∀ᵐ x ∂μ, W1p0Aniso.partialDerivLp w j x =
      -({y | -1 < W1p0Aniso.value u y ∧ W1p0Aniso.value u y < 0}.indicator
        (W1p0Aniso.partialDerivLp u j) x) := by
    filter_upwards [W1p0Aniso.partialDerivLp_trunc_ae zero_le_one (W1p0Aniso.negPart u) j,
      W1p0Aniso.value_negPart_ae u, W1p0Aniso.partialDerivLp_negPart_ae u j] with x htr hv hnp
    rw [htr]; simp only [Set.indicator_apply, Set.mem_ofPred_eq] at hnp ⊢
    by_cases hneg : W1p0Aniso.value u x < 0
    · have hnp_val : W1p0Aniso.value (W1p0Aniso.negPart u) x = -W1p0Aniso.value u x := by
        rw [hv, max_eq_left (by linarith)]
      by_cases hgt : -1 < W1p0Aniso.value u x
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h, hnp,
          ite_eq_left_iff.mpr fun h ↦ absurd hneg h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hgt, hneg⟩ h]
      · rw [ite_eq_right_iff.mpr fun h ↦
            False.elim (by rw [hnp_val] at h; exact hgt (by linarith [h.2])),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hgt h.1), neg_zero]
    · have hge : 0 ≤ W1p0Aniso.value u x := not_lt.mp hneg
      have hnp_val : W1p0Aniso.value (W1p0Aniso.negPart u) x = 0 := by
        rw [hv, max_eq_right (by linarith)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h, hnp,
        ite_eq_right_iff.mpr fun h ↦ absurd h hneg,
        ite_eq_right_iff.mpr fun h : -1 < _ ∧ _ ↦ absurd h.2 hneg, neg_zero]
  have hφ_deriv (j : Fin N) : ∀ᵐ x ∂μ, W1p0Aniso.partialDerivLp φ j x =
      {y | -1 < W1p0Aniso.value u y ∧ W1p0Aniso.value u y < 0}.indicator
        (W1p0Aniso.partialDerivLp u j) x := by
    filter_upwards [Lp.coeFn_neg (W1p0Aniso.partialDerivLp w j), hw_deriv j] with x hneg hwd
    rw [show φ = -w from rfl, W1p0Aniso.partialDerivLp_neg, hneg, Pi.neg_apply, hwd, neg_neg]
  have hrhs_le : ∫ x in (Omega : Set _), f x * W1p0Aniso.value φ x ≤ 0 :=
    integral_nonpos_of_ae ((hf.and hφ_val).mono fun _ ⟨h1, h2⟩ ↦ by
      dsimp only; rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos h1
        (neg_nonpos.mpr (le_min (le_max_right _ _) zero_le_one)))
  have hB_ge : 0 ≤ ∫ x in (Omega : Set _),
      B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.value φ x := by
    refine integral_nonneg_of_ae (hφ_val.mono fun x hxv ↦ ?_)
    dsimp only; rw [hxv]
    rcases lt_or_ge (W1p0Aniso.value u x) 0 with hneg | hnonneg
    · rw [mul_neg]; exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (nonpos_of_mul_nonneg_left (hB x _ _) hneg) (le_min (le_max_right _ _) zero_le_one))
    · simp [max_eq_right (neg_nonpos.mpr hnonneg)]
  have hdiff_ge (j : Fin N) : α * ∫ x in (Omega : Set _), |W1p0Aniso.partialDerivLp w j x| ^ (p j) ≤
      ∫ x in (Omega : Set _), A j x (W1p0Aniso.value u x) *
        |W1p0Aniso.partialDerivLp u j x| ^ (p j - 2) *
        W1p0Aniso.partialDerivLp u j x * W1p0Aniso.partialDerivLp φ j x := by
    have hp0 : 0 < p j := zero_lt_one.trans_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    have hΛ_nn : 0 ≤ Λ := hα.le.trans ((hA j 0 0).1.trans (hA j 0 0).2)
    have hrhs_aesm : AEStronglyMeasurable (fun x ↦ A j x (W1p0Aniso.value u x) *
        |W1p0Aniso.partialDerivLp u j x| ^ (p j - 2) *
        W1p0Aniso.partialDerivLp u j x * W1p0Aniso.partialDerivLp φ j x) μ :=
      (((aestronglyMeasurable_caratheodory_val (hA_meas j) (hA_cont j)
          (Lp.aestronglyMeasurable _)).mul
        ((continuous_abs.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _)).aemeasurable.pow_const (p j - 2)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)
    have habs_eq (ξ : ℝ) : |ξ| ^ (p j - 2) * ξ * ξ = |ξ| ^ (p j) := by
      rcases eq_or_ne ξ 0 with h0 | hne
      · simp [h0, Real.zero_rpow hp0.ne']
      · calc |ξ| ^ (p j - 2) * ξ * ξ = |ξ| ^ (p j - 2) * |ξ| ^ (2 : ℝ) := by
              rw [mul_assoc, ← sq, ← sq_abs, Real.rpow_two]
          _ = |ξ| ^ ((p j - 2) + 2) := (Real.rpow_add (abs_pos.mpr hne) _ _).symm
          _ = |ξ| ^ (p j) := by ring_nf
    have hint_rhs : Integrable (fun x ↦ A j x (W1p0Aniso.value u x) *
        |W1p0Aniso.partialDerivLp u j x| ^ (p j - 2) *
        W1p0Aniso.partialDerivLp u j x * W1p0Aniso.partialDerivLp φ j x) μ := by
      refine ((integrable_abs_rpow_lp hp0 (W1p0Aniso.partialDerivLp u j)).const_mul Λ).mono'
        hrhs_aesm ((hφ_deriv j).mono fun x hφd ↦ ?_)
      rw [Real.norm_eq_abs, hφd]
      by_cases hx : x ∈ {y | -1 < W1p0Aniso.value u y ∧ W1p0Aniso.value u y < 0}
      · rw [indicator_of_mem hx, mul_assoc (A j x _), mul_assoc (A j x _), habs_eq,
          _root_.abs_mul, abs_of_nonneg (hα.le.trans (hA j x _).1),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact mul_le_mul_of_nonneg_right (hA j x _).2 (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [indicator_of_notMem hx, mul_zero, abs_zero]
        exact mul_nonneg hΛ_nn (Real.rpow_nonneg (abs_nonneg _) _)
    rw [← integral_const_mul]
    refine integral_mono_ae ((integrable_abs_rpow_lp hp0 _).const_mul α) hint_rhs ?_
    filter_upwards [hw_deriv j, hφ_deriv j] with x hwd hφd
    rw [hwd, hφd]
    by_cases hx : x ∈ {y | -1 < W1p0Aniso.value u y ∧ W1p0Aniso.value u y < 0}
    · rw [indicator_of_mem hx, abs_neg, mul_assoc (A j x _), mul_assoc (A j x _), habs_eq]
      exact mul_le_mul_of_nonneg_right (hA j x _).1 (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [indicator_of_notMem hx, abs_neg, abs_zero, Real.zero_rpow hp0.ne', mul_zero, mul_zero]
  have hsum_le :
      α * ∑ j : Fin N, ∫ x in (Omega : Set _), |W1p0Aniso.partialDerivLp w j x| ^ (p j) ≤ 0 := by
    rw [Finset.mul_sum]; linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hdiff_ge j]
  have hw_deriv0 : ∀ j : Fin N, W1p0Aniso.partialDerivLp w j = 0 := fun j ↦ by
    have hp0 : 0 < p j := zero_lt_one.trans_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    have hnn : ∀ i : Fin N,
        0 ≤ ∫ x in (Omega : Set _), |W1p0Aniso.partialDerivLp w i x| ^ (p i) :=
      fun i ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hsum0 :
        ∑ i : Fin N, ∫ x in (Omega : Set _), |W1p0Aniso.partialDerivLp w i x| ^ (p i) ≤ 0 := by
      by_contra hgt; push Not at hgt; linarith [mul_pos hα hgt]
    have hint0 : ∫ x in (Omega : Set _), |W1p0Aniso.partialDerivLp w j x| ^ (p j) = 0 :=
      le_antisymm ((Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)).trans hsum0) (hnn j)
    apply Lp.ext
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integrable_abs_rpow_lp hp0 (W1p0Aniso.partialDerivLp w j))).mp hint0,
      Lp.coeFn_zero ℝ (ENNReal.ofReal (p j)) μ] with x hx hz
    rw [hz]; simp only [Pi.zero_apply] at hx ⊢
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp hx)
  have hw0 : w = 0 := eq_zero_of_forall_partialDerivLp_eq_zero hw_deriv0
  filter_upwards [W1p0Aniso.value_trunc_ae zero_le_one (W1p0Aniso.negPart u),
    W1p0Aniso.value_negPart_ae u, Lp.coeFn_zero ℝ 1 μ] with x htr hnp hz
  have hwval : (W1p0Aniso.value w : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
    rw [show w = 0 from hw0, W1p0Aniso.value_zero, hz]; rfl
  rw [htr, hnp, max_eq_left (by linarith [le_max_right (-W1p0Aniso.value u x) (0 : ℝ)])] at hwval
  by_contra hlt; push Not at hlt
  rw [max_eq_left (by linarith)] at hwval
  linarith [lt_min (by linarith : 0 < -W1p0Aniso.value u x) zero_lt_one]

end Nonnegativity

/-! ### Finite-dimensional Galerkin approximations for bounded lower-order terms -/

section Existence

private lemma tendsto_of_forall_subseq_exists_subseq {α : Type*} [PseudoMetricSpace α]
    {x : ℕ → α} {a : α}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ η : ℕ → ℕ, StrictMono η ∧
      Tendsto (fun n ↦ x (ψ (η n))) atTop (𝓝 a)) :
    Tendsto x atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot; push Not at hnot
  let ψ : ℕ → ℕ := Nat.rec (hnot 0).choose fun _ prev ↦ (hnot (prev + 1)).choose
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ by
    have hge := (hnot (ψ n + 1)).choose_spec.1
    change ψ n < (hnot (ψ n + 1)).choose; omega
  have hψ_ge : ∀ n, ε ≤ dist (x (ψ n)) a := fun n ↦ by
    cases n with
    | zero => exact (hnot 0).choose_spec.2
    | succ n => exact (hnot (ψ n + 1)).choose_spec.2
  obtain ⟨η, hη, ht⟩ := h ψ hψ_mono
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht ε hε
  exact not_lt_of_ge (hψ_ge (η M)) (hM M le_rfl)

private lemma norm_value_le_norm {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    ‖W1p0Aniso.value u‖ ≤ ‖u‖ := by
  have h1 : ‖W1p0Aniso.value u‖ ≤ ‖u.toW1pAniso.toW1p1‖ := by
    rw [W1p0Aniso.value_def, W1pAniso.value_def]
    exact TauCeti.W1p.norm_value_le u.toW1pAniso.toW1p1
  rw [W1p0Aniso.norm_eq]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
    norm_nonneg (W1p0Aniso.partialDerivLp u j)]

private lemma norm_partialDerivLp_le_norm {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) (j : Fin N) :
    ‖W1p0Aniso.partialDerivLp u j‖ ≤ ‖u‖ := by
  rw [W1p0Aniso.norm_eq]
  linarith [norm_nonneg u.toW1pAniso.toW1p1,
    Finset.single_le_sum (f := fun i : Fin N ↦ ‖W1p0Aniso.partialDerivLp u i‖)
      (fun i _ ↦ norm_nonneg _) (Finset.mem_univ j)]

private lemma exists_subseq_forall_fin_tendsto_ae {N : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → Fin N → α → ℝ} {f₀ : Fin N → α → ℝ}
    (hf : ∀ j : Fin N, TendstoInMeasure μ (fun n ↦ f n j) atTop (f₀ j)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ j : Fin N, ∀ᵐ x ∂μ, Tendsto (fun n ↦ f (ψ n) j x) atTop (𝓝 (f₀ j x)) := by
  have hstep : ∀ (k : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      (∀ j : Fin N, j.1 < k → ∀ᵐ x ∂μ, Tendsto (fun n ↦ f (φ n) j x) atTop (𝓝 (f₀ j x))) →
      ∃ φ' : ℕ → ℕ, StrictMono φ' ∧
        ∀ j : Fin N, j.1 < k + 1 →
          ∀ᵐ x ∂μ, Tendsto (fun n ↦ f (φ (φ' n)) j x) atTop (𝓝 (f₀ j x)) := by
    intro k φ hφ_mono hφ
    by_cases hk : k < N
    · let j₀ : Fin N := ⟨k, hk⟩
      obtain ⟨φ', hφ', hae'⟩ := ((hf j₀).comp hφ_mono.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨φ', hφ', fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact (hφ j hlt).mono fun _ hx ↦ hx.comp hφ'.tendsto_atTop
      · rw [show j = j₀ from Fin.ext heq]; exact hae'
    · refine ⟨id, strictMono_id, fun j hj ↦ hφ j (lt_of_lt_of_le j.2 (not_lt.mp hk))⟩
  let rec recStep : (k : ℕ) → Σ' φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j : Fin N, j.1 < k → ∀ᵐ x ∂μ, Tendsto (fun n ↦ f (φ n) j x) atTop (𝓝 (f₀ j x))
    | 0 => ⟨id, strictMono_id, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | k + 1 =>
      let prev := recStep k
      let next := hstep k prev.1 prev.2.1 prev.2.2
      ⟨prev.1 ∘ next.choose, prev.2.1.comp next.choose_spec.1, next.choose_spec.2⟩
  exact ⟨(recStep N).1, (recStep N).2.1, fun j ↦ (recStep N).2.2 j j.2⟩

private lemma exists_subseq_ae_of_tendsto_W1p0Aniso {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {u : ℕ → W1p0Aniso Omega p} {u₀ : W1p0Aniso Omega p}
    (hu : Tendsto u atTop (𝓝 u₀)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
        Tendsto (fun n ↦ W1p0Aniso.value (u (ψ n)) x) atTop (𝓝 (W1p0Aniso.value u₀ x))) ∧
      (∀ j : Fin N, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
        Tendsto (fun n ↦ W1p0Aniso.partialDerivLp (u (ψ n)) j x) atTop
          (𝓝 (W1p0Aniso.partialDerivLp u₀ j x))) := by
  have hu0 : Tendsto (fun n ↦ ‖u n - u₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu
  have hval : Tendsto (fun n ↦ W1p0Aniso.value (u n)) atTop (𝓝 (W1p0Aniso.value u₀)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [← W1p0Aniso.value_sub]; exact norm_value_le_norm _) hu0)
  obtain ⟨ψ₀, hψ₀, hae₀⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  have hder : ∀ j : Fin N, Tendsto (fun n ↦ W1p0Aniso.partialDerivLp (u (ψ₀ n)) j) atTop
      (𝓝 (W1p0Aniso.partialDerivLp u₀ j)) := fun j ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [← W1p0Aniso.partialDerivLp_sub]; exact norm_partialDerivLp_le_norm _ j)
      (hu0.comp hψ₀.tendsto_atTop))
  obtain ⟨η, hη, hae_d⟩ := exists_subseq_forall_fin_tendsto_ae
    (f := fun n (j : Fin N) ↦ (W1p0Aniso.partialDerivLp (u (ψ₀ n)) j : _ → ℝ))
    (f₀ := fun j ↦ (W1p0Aniso.partialDerivLp u₀ j : _ → ℝ))
    fun j ↦ tendstoInMeasure_of_tendsto_Lp (hder j)
  exact ⟨ψ₀ ∘ η, hψ₀.comp hη, hae₀.mono fun _ hx ↦ hx.comp hη.tendsto_atTop, hae_d⟩

private lemma limsup_integral_le_of_ae_of_dom_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g D : ℕ → α → ℝ} {g₀ D₀ : α → ℝ}
    (hg_int : ∀ k, Integrable (g k) μ) (hg₀_int : Integrable g₀ μ)
    (hD_int : ∀ k, Integrable (D k) μ) (hD₀_int : Integrable D₀ μ)
    (hdom : ∀ k, ∀ᵐ x ∂μ, g k x ≤ D k x)
    (hg_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ g k x) atTop (𝓝 (g₀ x)))
    (hD_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ D k x) atTop (𝓝 (D₀ x)))
    (hD_tend : Tendsto (fun k ↦ ∫ x, D k x ∂μ) atTop (𝓝 (∫ x, D₀ x ∂μ))) :
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ k in atTop, ∫ x, g k x ∂μ < ∫ x, g₀ x ∂μ + ε := by
  intro ε hε
  have hh_int : ∀ k, Integrable (fun x ↦ D k x - g k x) μ := fun k ↦ (hD_int k).sub (hg_int k)
  have hh₀_int : Integrable (fun x ↦ D₀ x - g₀ x) μ := hD₀_int.sub hg₀_int
  have hh_nn : ∀ k, 0 ≤ᵐ[μ] fun x ↦ D k x - g k x := fun k ↦
    (hdom k).mono fun _ h ↦ sub_nonneg.mpr h
  have hh₀_nn : 0 ≤ᵐ[μ] fun x ↦ D₀ x - g₀ x := by
    filter_upwards [hg_ae, hD_ae, ae_all_iff.mpr hdom] with x hgx hDx hdx
    exact sub_nonneg.mpr (le_of_tendsto_of_tendsto' hgx hDx hdx)
  have hfatou : ENNReal.ofReal (∫ x, (D₀ x - g₀ x) ∂μ) ≤
      liminf (fun k ↦ ENNReal.ofReal (∫ x, (D k x - g k x) ∂μ)) atTop := by
    rw [ofReal_integral_eq_lintegral_ofReal hh₀_int hh₀_nn]
    calc ∫⁻ x, ENNReal.ofReal (D₀ x - g₀ x) ∂μ
        = ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (D k x - g k x)) atTop ∂μ :=
          lintegral_congr_ae (by
            filter_upwards [hg_ae, hD_ae] with x hgx hDx
            exact ((ENNReal.continuous_ofReal.tendsto _).comp (hDx.sub hgx)).liminf_eq.symm)
      _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (D k x - g k x) ∂μ) atTop :=
          lintegral_liminf_le' fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable
            (hh_int k).1.aemeasurable
      _ = liminf (fun k ↦ ENNReal.ofReal (∫ x, (D k x - g k x) ∂μ)) atTop := by
          simp_rw [← ofReal_integral_eq_lintegral_ofReal (hh_int _) (hh_nn _)]
  have hD_ev : ∀ᶠ k in atTop, ∫ x, D k x ∂μ < ∫ x, D₀ x ∂μ + ε / 2 :=
    (tendsto_order.mp hD_tend).2 _ (by linarith)
  rcases eq_or_lt_of_le (integral_nonneg_of_ae hh₀_nn) with hh₀_zero | hh₀_pos
  · filter_upwards [hD_ev] with k hDk
    have hhk_nn := integral_nonneg_of_ae (hh_nn k)
    rw [integral_sub (hD_int k) (hg_int k)] at hhk_nn
    rw [integral_sub hD₀_int hg₀_int] at hh₀_zero
    linarith
  · set δ := min (ε / 2) ((∫ x, (D₀ x - g₀ x) ∂μ) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hh₀_pos)
    have hsub_pos : 0 < ∫ x, (D₀ x - g₀ x) ∂μ - δ := by
      have : δ ≤ (∫ x, (D₀ x - g₀ x) ∂μ) / 2 := min_le_right _ _; linarith
    have hev_h : ∀ᶠ k in atTop,
        ENNReal.ofReal (∫ x, (D₀ x - g₀ x) ∂μ - δ) <
          ENNReal.ofReal (∫ x, (D k x - g k x) ∂μ) :=
      eventually_lt_of_lt_liminf
        ((ENNReal.ofReal_lt_ofReal_iff hh₀_pos).mpr (by linarith) |>.trans_le hfatou)
    filter_upwards [hD_ev, hev_h] with k hDk hhk
    have hpos_k : 0 < ∫ x, (D k x - g k x) ∂μ :=
      ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hsub_pos).trans hhk)
    have hhk' := (ENNReal.ofReal_lt_ofReal_iff hpos_k).mp hhk
    rw [integral_sub (hD_int k) (hg_int k), integral_sub hD₀_int hg₀_int] at hhk'
    have : δ ≤ ε / 2 := min_le_left _ _; linarith

private lemma tendsto_integral_of_ae_of_dom_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g D : ℕ → α → ℝ} {g₀ D₀ : α → ℝ}
    (hg_meas : ∀ k, AEStronglyMeasurable (g k) μ) (hg₀_meas : AEStronglyMeasurable g₀ μ)
    (hD_int : ∀ k, Integrable (D k) μ) (hD₀_int : Integrable D₀ μ)
    (hdom : ∀ k, ∀ᵐ x ∂μ, |g k x| ≤ D k x)
    (hg_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ g k x) atTop (𝓝 (g₀ x)))
    (hD_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ D k x) atTop (𝓝 (D₀ x)))
    (hD_tend : Tendsto (fun k ↦ ∫ x, D k x ∂μ) atTop (𝓝 (∫ x, D₀ x ∂μ))) :
    Tendsto (fun k ↦ ∫ x, g k x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ)) := by
  have hg_int : ∀ k, Integrable (g k) μ := fun k ↦
    (hD_int k).mono' (hg_meas k) ((hdom k).mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  have hg₀_dom : ∀ᵐ x ∂μ, |g₀ x| ≤ D₀ x := by
    filter_upwards [hg_ae, hD_ae, ae_all_iff.mpr hdom] with x hgx hDx hdx
    exact le_of_tendsto_of_tendsto' ((continuous_abs.tendsto _).comp hgx) hDx hdx
  have hg₀_int : Integrable g₀ μ :=
    hD₀_int.mono' hg₀_meas (hg₀_dom.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hupper := limsup_integral_le_of_ae_of_dom_tendsto hg_int hg₀_int hD_int hD₀_int
    (fun k ↦ (hdom k).mono fun _ h ↦ (le_abs_self _).trans h) hg_ae hD_ae hD_tend hε
  have hlower := limsup_integral_le_of_ae_of_dom_tendsto
    (fun k ↦ (hg_int k).neg) hg₀_int.neg hD_int hD₀_int
    (fun k ↦ (hdom k).mono fun _ h ↦ (neg_le_abs _).trans h)
    (hg_ae.mono fun _ h ↦ h.neg) hD_ae hD_tend hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hupper.and hlower)
  refine ⟨N₀, fun k hk ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ k hk
  change ∫ x, -(g k x) ∂μ < ∫ x, -(g₀ x) ∂μ + ε at h2
  rw [integral_neg, integral_neg] at h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma tendsto_finset_sum' {ι κ : Type*} (s : Finset ι) {f : ι → κ → ℝ} {a : ι → ℝ}
    {l : Filter κ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hint_s : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert i t hi ih =>
      intro ht; simp only [Finset.sum_insert hi]
      exact (ht i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (hint_s s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma value_finset_sum_smul_ae {N d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (c : Fin d → ℝ) (ψ : Fin d → W1p0Aniso Omega p) :
    (W1p0Aniso.value (∑ k : Fin d, c k • ψ k) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ ∑ k : Fin d, c k * W1p0Aniso.value (ψ k) x := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, W1p0Aniso.value_zero]; exact Lp.coeFn_zero ℝ 1 μ
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk, W1p0Aniso.value_add, W1p0Aniso.value_smul]
    filter_upwards [Lp.coeFn_add (c k • W1p0Aniso.value (ψ k))
        (W1p0Aniso.value (∑ i ∈ s, c i • ψ i)),
      Lp.coeFn_smul (c k) (W1p0Aniso.value (ψ k)), ih] with x hadd hsm hih
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hih]

private lemma partialDerivLp_finset_sum_smul_ae {N d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (c : Fin d → ℝ) (ψ : Fin d → W1p0Aniso Omega p) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (∑ k : Fin d, c k • ψ k) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ ∑ k : Fin d, c k * W1p0Aniso.partialDerivLp (ψ k) j x := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, W1p0Aniso.partialDerivLp_zero]
    exact Lp.coeFn_zero ℝ (ENNReal.ofReal (p j)) μ
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk, W1p0Aniso.partialDerivLp_add, W1p0Aniso.partialDerivLp_smul]
    filter_upwards [Lp.coeFn_add (c k • W1p0Aniso.partialDerivLp (ψ k) j)
        (W1p0Aniso.partialDerivLp (∑ i ∈ s, c i • ψ i) j),
      Lp.coeFn_smul (c k) (W1p0Aniso.partialDerivLp (ψ k) j), ih] with x hadd hsm hih
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hih]

private def llForm {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ)
    (u φ : W1p0Aniso Omega p) : ℝ :=
  (∑ j : Fin N,
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      A j x (W1p0Aniso.value u x) *
        pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
        W1p0Aniso.partialDerivLp φ j x) +
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
        W1p0Aniso.value φ x

private lemma memLp_A_pFlux {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] {Aj : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hA_meas : ∀ s, Measurable (fun x ↦ Aj x s)) (hA_cont : ∀ x, Continuous (Aj x))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hA_bdd : ∀ x s, |Aj x s| ≤ Λ)
    {j : Fin N} (hpj : 1 < p j) (u : W1p0Aniso Omega p) :
    MemLp (fun x ↦ Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x))
      (ENNReal.ofReal (p j / (p j - 1)))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (eLpNorm (fun x ↦ Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x))
      (ENNReal.ofReal (p j / (p j - 1)))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal ≤
      Λ * ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j - 1) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  set q := p j; set q' := q / (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hpj
  have hqm1 : 0 < q - 1 := sub_pos.mpr hpj
  have hq'0 : 0 < q' := div_pos hq0 hqm1
  have haesm : AEStronglyMeasurable
      (fun x ↦ Aj x (W1p0Aniso.value u x) * pFlux q (W1p0Aniso.partialDerivLp u j x)) μ :=
    (aestronglyMeasurable_caratheodory_val hA_meas hA_cont (Lp.aestronglyMeasurable _)).mul
      ((continuous_pFlux hpj).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
  have hdom_int : Integrable (fun x ↦ Λ ^ q' * |W1p0Aniso.partialDerivLp u j x| ^ q) μ :=
    (integrable_abs_rpow_lp hq0 _).const_mul (Λ ^ q')
  have hpt : ∀ x, ‖Aj x (W1p0Aniso.value u x) * pFlux q (W1p0Aniso.partialDerivLp u j x)‖ ^ q' ≤
      Λ ^ q' * |W1p0Aniso.partialDerivLp u j x| ^ q := fun x ↦ by
    rw [Real.norm_eq_abs, _root_.abs_mul, abs_pFlux hpj,
      Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hqm1.ne']
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hA_bdd x _) hq'0.le) (Real.rpow_nonneg (abs_nonneg _) _)
  have hint_norm : Integrable
      (fun x ↦ ‖Aj x (W1p0Aniso.value u x) * pFlux q (W1p0Aniso.partialDerivLp u j x)‖ ^ q') μ :=
    hdom_int.mono' (haesm.norm.aemeasurable.pow_const q').aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt x)
  have hmem : MemLp
      (fun x ↦ Aj x (W1p0Aniso.value u x) * pFlux q (W1p0Aniso.partialDerivLp u j x))
      (ENNReal.ofReal q') μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hq'0).ne' ENNReal.ofReal_ne_top haesm, ENNReal.toReal_ofReal hq'0.le]
    have hlin : ∫⁻ x, ‖Aj x (W1p0Aniso.value u x) *
        pFlux q (W1p0Aniso.partialDerivLp u j x)‖ₑ ^ q' ∂μ =
        ∫⁻ x, ENNReal.ofReal (‖Aj x (W1p0Aniso.value u x) *
          pFlux q (W1p0Aniso.partialDerivLp u j x)‖ ^ q') ∂μ :=
      lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq'0.le]
    rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hint_norm
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨hmem, ?_⟩
  have hint_le : ∫ x, ‖Aj x (W1p0Aniso.value u x) *
      pFlux q (W1p0Aniso.partialDerivLp u j x)‖ ^ q' ∂μ ≤
      (Λ * ‖W1p0Aniso.partialDerivLp u j‖ ^ (q - 1)) ^ q' := by
    calc ∫ x, ‖Aj x (W1p0Aniso.value u x) *
            pFlux q (W1p0Aniso.partialDerivLp u j x)‖ ^ q' ∂μ
        ≤ ∫ x, Λ ^ q' * |W1p0Aniso.partialDerivLp u j x| ^ q ∂μ :=
          integral_mono hint_norm hdom_int hpt
      _ = Λ ^ q' * ‖W1p0Aniso.partialDerivLp u j‖ ^ q := by
          rw [integral_const_mul, integral_abs_rpow_lp_eq_norm_rpow hq0]
      _ = (Λ * ‖W1p0Aniso.partialDerivLp u j‖ ^ (q - 1)) ^ q' := by
          rw [Real.mul_rpow hΛ (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hqm1.ne']
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    ((PaperLib.MeasureTheory.eLpNorm_toReal_rpow_eq_integral hq'0 hmem).trans_le hint_le)
    (by positivity : 0 ≤ 1 / q')
  rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq'0.ne', Real.rpow_one,
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hq'0.ne', Real.rpow_one] at hpow

private lemma integrable_A_pFlux_mul {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] {Aj : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hA_meas : ∀ s, Measurable (fun x ↦ Aj x s)) (hA_cont : ∀ x, Continuous (Aj x))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hA_bdd : ∀ x s, |Aj x s| ≤ Λ)
    {j : Fin N} (hpj : 1 < p j) (u φ : W1p0Aniso Omega p) :
    Integrable (fun x ↦
      Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
        W1p0Aniso.partialDerivLp φ j x)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
        W1p0Aniso.partialDerivLp φ j x| ≤
      Λ * ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j - 1) * ‖W1p0Aniso.partialDerivLp φ j‖ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨hmem, hnorm⟩ := memLp_A_pFlux hA_meas hA_cont hΛ hA_bdd hpj u
  have hdφ : MemLp (W1p0Aniso.partialDerivLp φ j) (ENNReal.ofReal (p j)) μ := Lp.memLp _
  refine ⟨(PDE.integrable_inner_of_memLp hpj hdφ hmem).congr
    (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial]), ?_⟩
  have hhol := PDE.abs_integral_mul_le_eLpNorm_mul hpj hdφ hmem
  rw [show (eLpNorm (W1p0Aniso.partialDerivLp φ j : _ → ℝ) (ENNReal.ofReal (p j)) μ).toReal =
    ‖W1p0Aniso.partialDerivLp φ j‖ by rw [Lp.norm_def]] at hhol
  rw [integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]
  calc |∫ x, W1p0Aniso.partialDerivLp φ j x *
          (Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x)) ∂μ|
      ≤ ‖W1p0Aniso.partialDerivLp φ j‖ *
          (eLpNorm (fun x ↦ Aj x (W1p0Aniso.value u x) *
            pFlux (p j) (W1p0Aniso.partialDerivLp u j x))
            (ENNReal.ofReal (p j / (p j - 1))) μ).toReal := hhol
    _ ≤ ‖W1p0Aniso.partialDerivLp φ j‖ * (Λ * ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j - 1)) :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = Λ * ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j - 1) * ‖W1p0Aniso.partialDerivLp φ j‖ := by ring

private lemma integrable_bdd_mul_value {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_aesm : AEStronglyMeasurable g (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {M : ℝ} (hg_bdd : ∀ x, |g x| ≤ M) (φ : W1p0Aniso Omega p) :
    Integrable (fun x ↦ g x * W1p0Aniso.value φ x)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), g x * W1p0Aniso.value φ x| ≤
      M * ‖W1p0Aniso.value φ‖ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hφ_int : Integrable (W1p0Aniso.value φ) μ := memLp_one_iff_integrable.mp (Lp.memLp _)
  have hint : Integrable (fun x ↦ g x * W1p0Aniso.value φ x) μ :=
    (hφ_int.norm.const_mul M).mono' (hg_aesm.mul (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, _root_.abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bdd x) (abs_nonneg _))
  refine ⟨hint, ?_⟩
  have hφ_norm : ∫ x, ‖W1p0Aniso.value φ x‖ ∂μ = ‖W1p0Aniso.value φ‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  calc |∫ x, g x * W1p0Aniso.value φ x ∂μ|
      = ‖∫ x, g x * W1p0Aniso.value φ x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖g x * W1p0Aniso.value φ x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * ‖W1p0Aniso.value φ x‖ ∂μ :=
        integral_mono hint.norm (hφ_int.norm.const_mul M) fun x ↦ by
          rw [Real.norm_eq_abs, _root_.abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hg_bdd x) (abs_nonneg _)
    _ = M * ‖W1p0Aniso.value φ‖ := by rw [integral_const_mul, hφ_norm]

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
    (Lp.aestronglyMeasurable _) (fun _ ↦ Lp.aestronglyMeasurable _)) (fun x ↦ hB_bdd x _ _) φ

private lemma integrable_f_mul {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_meas : Measurable f)
    {M_f : ℝ} (hf_bdd : ∀ x, |f x| ≤ M_f) (φ : W1p0Aniso Omega p) :
    Integrable (fun x ↦ f x * W1p0Aniso.value φ x)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), f x * W1p0Aniso.value φ x| ≤
      M_f * ‖W1p0Aniso.value φ‖ :=
  integrable_bdd_mul_value hf_meas.aestronglyMeasurable hf_bdd φ

private lemma llForm_sub_right {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j)
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {Λ M : ℝ} (hΛ : 0 ≤ Λ)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s)) (hA_cont : ∀ j x, Continuous (A j x))
    (hA_bdd : ∀ j x s, |A j x s| ≤ Λ)
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    (hB_bdd : ∀ x s ξ, |B x s ξ| ≤ M) (u φ₁ φ₂ : W1p0Aniso Omega p) :
    llForm A B u (φ₁ - φ₂) = llForm A B u φ₁ - llForm A B u φ₂ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  simp only [llForm]
  have hsum : (∑ j : Fin N, ∫ x, A j x (W1p0Aniso.value u x) *
      pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
      W1p0Aniso.partialDerivLp (φ₁ - φ₂) j x ∂μ) =
      (∑ j : Fin N, ∫ x, A j x (W1p0Aniso.value u x) *
        pFlux (p j) (W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.partialDerivLp φ₁ j x ∂μ) -
      (∑ j : Fin N, ∫ x, A j x (W1p0Aniso.value u x) *
        pFlux (p j) (W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.partialDerivLp φ₂ j x ∂μ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_sub
      (integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ (hA_bdd j) (hp j) u φ₁).1
      (integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ (hA_bdd j) (hp j) u φ₂).1]
    refine integral_congr_ae ((Lp.coeFn_sub (W1p0Aniso.partialDerivLp φ₁ j)
      (W1p0Aniso.partialDerivLp φ₂ j)).mono fun x hsub ↦ ?_)
    dsimp only; rw [W1p0Aniso.partialDerivLp_sub, hsub, Pi.sub_apply]; ring
  have hB_eq : (∫ x, B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
      W1p0Aniso.value (φ₁ - φ₂) x ∂μ) =
      (∫ x, B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
        W1p0Aniso.value φ₁ x ∂μ) -
      (∫ x, B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
        W1p0Aniso.value φ₂ x ∂μ) := by
    rw [← integral_sub (integrable_B_mul_of_bdd hB_meas hB_cont hB_bdd u φ₁).1
      (integrable_B_mul_of_bdd hB_meas hB_cont hB_bdd u φ₂).1]
    refine integral_congr_ae ((Lp.coeFn_sub (W1p0Aniso.value φ₁)
      (W1p0Aniso.value φ₂)).mono fun x hsub ↦ ?_)
    dsimp only; rw [W1p0Aniso.value_sub, hsub, Pi.sub_apply]; ring
  rw [hsum, hB_eq]; ring

private lemma llForm_sum_smul_right {N d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j)
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {Λ M : ℝ} (hΛ : 0 ≤ Λ)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s)) (hA_cont : ∀ j x, Continuous (A j x))
    (hA_bdd : ∀ j x s, |A j x s| ≤ Λ)
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    (hB_bdd : ∀ x s ξ, |B x s ξ| ≤ M)
    (u : W1p0Aniso Omega p) (c : Fin d → ℝ) (ψ : Fin d → W1p0Aniso Omega p) :
    llForm A B u (∑ k : Fin d, c k • ψ k) = ∑ k : Fin d, c k * llForm A B u (ψ k) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  simp only [llForm]
  have hsumA : (∑ j : Fin N, ∫ x, A j x (W1p0Aniso.value u x) *
      pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
      W1p0Aniso.partialDerivLp (∑ k : Fin d, c k • ψ k) j x ∂μ) =
      ∑ k : Fin d, c k * ∑ j : Fin N, ∫ x, A j x (W1p0Aniso.value u x) *
        pFlux (p j) (W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.partialDerivLp (ψ k) j x ∂μ := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∫ x, A j x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
          W1p0Aniso.partialDerivLp (∑ k : Fin d, c k • ψ k) j x ∂μ
        = ∫ x, ∑ k : Fin d, c k * (A j x (W1p0Aniso.value u x) *
            pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
            W1p0Aniso.partialDerivLp (ψ k) j x) ∂μ := by
          refine integral_congr_ae ((partialDerivLp_finset_sum_smul_ae c ψ j).mono fun x hx ↦ ?_)
          dsimp only; rw [hx, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin d, c k * ∫ x, A j x (W1p0Aniso.value u x) *
            pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
            W1p0Aniso.partialDerivLp (ψ k) j x ∂μ := by
          rw [integral_finset_sum' _ fun k _ ↦
            ((integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ (hA_bdd j) (hp j)
              u (ψ k)).1.const_mul _)]
          simp_rw [integral_const_mul]; dsimp only [μ]
  have hsumB : (∫ x, B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
      W1p0Aniso.value (∑ k : Fin d, c k • ψ k) x ∂μ) =
      ∑ k : Fin d, c k * ∫ x, B x (W1p0Aniso.value u x)
        (fun j ↦ W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.value (ψ k) x ∂μ := by
    calc ∫ x, B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
          W1p0Aniso.value (∑ k : Fin d, c k • ψ k) x ∂μ
        = ∫ x, ∑ k : Fin d, c k * (B x (W1p0Aniso.value u x)
            (fun j ↦ W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.value (ψ k) x) ∂μ := by
          refine integral_congr_ae ((value_finset_sum_smul_ae c ψ).mono fun x hx ↦ ?_)
          dsimp only; rw [hx, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin d, c k * ∫ x, B x (W1p0Aniso.value u x)
            (fun j ↦ W1p0Aniso.partialDerivLp u j x) * W1p0Aniso.value (ψ k) x ∂μ := by
          rw [integral_finset_sum' _ fun k _ ↦
            ((integrable_B_mul_of_bdd hB_meas hB_cont hB_bdd u (ψ k)).1.const_mul _)]
          simp_rw [integral_const_mul]; dsimp only [μ]
  rw [hsumA, hsumB, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma exists_coercive_constants {N : ℕ} [NeZero N]
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j) (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {α M_f : ℝ} (hα : 0 < α) (hMf : 0 ≤ M_f) :
    ∃ C_E C_0 : ℝ, 0 ≤ C_E ∧ 0 < C_0 ∧
      (∀ (A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
         (B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ)
         (f : EuclideanSpace ℝ (Fin N) → ℝ) {Λ M : ℝ},
        (∀ j s, Measurable (fun x ↦ A j x s)) →
        (∀ j x, Continuous (A j x)) →
        (∀ j x s, α ≤ A j x s ∧ A j x s ≤ Λ) →
        (∀ s ξ, Measurable (fun x ↦ B x s ξ)) →
        (∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2)) →
        (∀ x s ξ, |B x s ξ| ≤ M) →
        (∀ x s ξ, 0 ≤ B x s ξ * s) →
        Measurable f → (∀ x, |f x| ≤ M_f) →
        ∀ v : W1p0Aniso Omega p,
          (α / 2) * (∑ j : Fin N, ‖W1p0Aniso.partialDerivLp v j‖ ^ (p j)) - (α / 2) * C_E ≤
            llForm A B v v - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
              f x * W1p0Aniso.value v x) ∧
      (∀ u : W1p0Aniso Omega p,
        (∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j)) ≤ C_E → ‖u‖ ≤ C_0) := by
  let j₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  obtain ⟨C_v, hCv_pos, hCv⟩ := W1p0Aniso.exists_norm_value_le_mul_norm_partialDerivLp
    (p := p) hOmega j₀
  obtain ⟨C_n, hCn_pos, hCn⟩ := W1p0Aniso.exists_norm_le_mul_sum_norm_partialDerivLp
    (p := p) (Nat.pos_of_ne_zero (NeZero.ne N)) hOmega
  set K := M_f * C_v
  have hK : 0 ≤ K := mul_nonneg hMf hCv_pos.le
  set B_j : Fin N → ℝ := fun j ↦ (2 * (K + 1) / α) ^ (1 / (p j - 1))
  set C_E : ℝ := (2 / α) * ∑ j : Fin N, K * B_j j
  have hCE : 0 ≤ C_E := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg hK (Real.rpow_nonneg (by positivity) _))
  set C_0 : ℝ := C_n * (∑ j : Fin N, (C_E + 1) ^ (1 / p j)) + 1
  refine ⟨C_E, C_0, hCE, by positivity, ?_, ?_⟩
  · intro A B f Λ M hA_meas hA_cont hA_bdd hB_meas hB_cont hB_bdd hB_sign hf_meas hf_bdd v
    let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
    have hΛ : 0 ≤ Λ := hα.le.trans ((hA_bdd j₀ 0 0).1.trans (hA_bdd j₀ 0 0).2)
    have hA_abs : ∀ j x s, |A j x s| ≤ Λ := fun j x s ↦
      abs_le.mpr ⟨(by linarith [(hA_bdd j x s).1]), (hA_bdd j x s).2⟩
    have hA_ge : ∀ j : Fin N, α * ‖W1p0Aniso.partialDerivLp v j‖ ^ (p j) ≤
        ∫ x, A j x (W1p0Aniso.value v x) *
          pFlux (p j) (W1p0Aniso.partialDerivLp v j x) *
          W1p0Aniso.partialDerivLp v j x ∂μ := fun j ↦ by
      have hp0 : 0 < p j := zero_lt_one.trans (hp j)
      rw [integral_abs_rpow_lp_eq_norm_rpow hp0, ← integral_const_mul]
      refine integral_mono_ae ((integrable_abs_rpow_lp hp0 _).const_mul α)
        (integrable_A_pFlux_mul (hA_meas j) (hA_cont j) hΛ (hA_abs j) (hp j) v v).1
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [mul_assoc (A j x _), pFlux_mul_self (hp j)]
      exact mul_le_mul_of_nonneg_right (hA_bdd j x _).1 (Real.rpow_nonneg (abs_nonneg _) _)
    have hB_ge : 0 ≤ ∫ x, B x (W1p0Aniso.value v x) (fun j ↦ W1p0Aniso.partialDerivLp v j x) *
        W1p0Aniso.value v x ∂μ := integral_nonneg fun x ↦ hB_sign x _ _
    have hf_le : |∫ x, f x * W1p0Aniso.value v x ∂μ| ≤
        K * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp v j‖ := by
      calc |∫ x, f x * W1p0Aniso.value v x ∂μ|
          ≤ M_f * ‖W1p0Aniso.value v‖ := (integrable_f_mul hf_meas hf_bdd v).2
        _ ≤ M_f * (C_v * ‖W1p0Aniso.partialDerivLp v j₀‖) :=
            mul_le_mul_of_nonneg_left (hCv v) hMf
        _ ≤ K * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp v j‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun i _ ↦ norm_nonneg _) (Finset.mem_univ j₀)) hK
    have hyoung : ∀ j : Fin N, K * ‖W1p0Aniso.partialDerivLp v j‖ ≤
        K * B_j j + (α / 2) * ‖W1p0Aniso.partialDerivLp v j‖ ^ (p j) := fun j ↦ by
      set t := ‖W1p0Aniso.partialDerivLp v j‖
      have ht : 0 ≤ t := norm_nonneg _
      have hqm1 : 0 < p j - 1 := sub_pos.mpr (hp j)
      rcases le_or_gt t (B_j j) with hle | hgt
      · linarith [mul_le_mul_of_nonneg_left hle hK,
          mul_nonneg (by positivity : 0 ≤ α / 2) (Real.rpow_nonneg ht (p j))]
      · have hpow : (B_j j) ^ (p j - 1) ≤ t ^ (p j - 1) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hgt.le hqm1.le
        have hBj_pow : (B_j j) ^ (p j - 1) = 2 * (K + 1) / α := by
          dsimp only [B_j]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqm1.ne', Real.rpow_one]
        rw [hBj_pow, div_le_iff₀ hα] at hpow
        have htp : t ^ (p j) = t ^ (p j - 1) * t := by
          rw [← Real.rpow_add_one (lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _) hgt).ne',
            sub_add_cancel]
        have hmul : 2 * (K + 1) * t ≤ t ^ (p j) * α := by
          rw [htp]; calc 2 * (K + 1) * t ≤ (t ^ (p j - 1) * α) * t :=
                mul_le_mul_of_nonneg_right hpow ht
            _ = t ^ (p j - 1) * t * α := by ring
        have hKt : K * t ≤ (K + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht
        have hBj_nn : 0 ≤ K * B_j j := mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
        linarith [mul_nonneg (by positivity : 0 ≤ α / 2) (Real.rpow_nonneg ht (p j))]
    have hsum_young : K * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp v j‖ ≤
        (α / 2) * C_E + (α / 2) * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp v j‖ ^ (p j) := by
      rw [Finset.mul_sum, Finset.mul_sum,
        show (α / 2) * C_E = ∑ j : Fin N, K * B_j j by dsimp only [C_E]; field_simp,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hyoung j
    have hll_ge : α * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp v j‖ ^ (p j) ≤ llForm A B v v := by
      rw [llForm, Finset.mul_sum]
      linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hA_ge j]
    linarith [neg_le_neg ((le_abs_self (∫ x, f x * W1p0Aniso.value v x ∂μ)).trans hf_le)]
  · intro u hu
    have hsum_le : ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ ≤
        ∑ j : Fin N, (C_E + 1) ^ (1 / p j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hp0 : 0 < p j := zero_lt_one.trans (hp j)
      have hj_le : ‖W1p0Aniso.partialDerivLp u j‖ ^ (p j) ≤ C_E + 1 :=
        (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_univ j)).trans (by linarith)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hj_le
        (by positivity : 0 ≤ 1 / p j)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
    calc ‖u‖ ≤ C_n * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ := hCn u
      _ ≤ C_n * ∑ j : Fin N, (C_E + 1) ^ (1 / p j) := mul_le_mul_of_nonneg_left hsum_le hCn_pos.le
      _ ≤ C_0 := by dsimp only [C_0]; linarith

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
  have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hOmega.measure_lt_top⟩
  refine Tendsto.add (tendsto_finset_sum' Finset.univ fun j _ ↦ ?_) ?_
  · have hq1 := hp j; have hqm1 : 0 < p j - 1 := sub_pos.mpr hq1
    have hFbdd : ∀ n, (eLpNorm (fun x ↦ A j x (W1p0Aniso.value (uSeq n) x) *
        pFlux (p j) (W1p0Aniso.partialDerivLp (uSeq n) j x))
        (ENNReal.ofReal (p j / (p j - 1))) μ).toReal ≤ Λ * C_u ^ (p j - 1) := fun n ↦
      (memLp_A_pFlux (hA_meas j) (hA_cont j) hΛ (hA_abs j) hq1 (uSeq n)).2.trans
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
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      (@PDE.tendsto_integral_inner_of_ae_of_bounded_eLpNorm _ ℝ _ _ _ μ hfin
        (p j / (p j - 1)) ((one_lt_div hqm1).mpr (by linarith))
        (fun n x ↦ A j x (W1p0Aniso.value (uSeq n) x) *
          pFlux (p j) (W1p0Aniso.partialDerivLp (uSeq n) j x))
        (fun x ↦ A j x (W1p0Aniso.value w₀ x) * pFlux (p j) (W1p0Aniso.partialDerivLp w₀ j x))
        (fun n ↦ (memLp_A_pFlux (hA_meas j) (hA_cont j) hΛ (hA_abs j) hq1 (uSeq n)).1)
        (memLp_A_pFlux (hA_meas j) (hA_cont j) hΛ (hA_abs j) hq1 w₀).1
        (Λ * C_u ^ (p j - 1)) (mul_nonneg hΛ (Real.rpow_nonneg hCu _)) hFbdd hFae
        (fun x ↦ W1p0Aniso.partialDerivLp φ₀ j x) hdφ_lp)
  · have hφ_int : Integrable (W1p0Aniso.value φ₀) μ := memLp_one_iff_integrable.mp (Lp.memLp _)
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M * ‖W1p0Aniso.value φ₀ x‖)
      (fun n ↦ (integrable_B_mul_of_bdd hB_meas hB_cont hB_bdd (uSeq n) φ₀).1.aestronglyMeasurable)
      (hφ_int.norm.const_mul M) (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, _root_.abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB_bdd x _ _) (abs_nonneg _)) ?_
    filter_upwards [hae_val, ae_all_iff.mpr hae_der] with x hxv hxd
    exact (((hB_cont x).tendsto _).comp
      (Tendsto.prodMk_nhds hxv (tendsto_pi_nhds.mpr hxd))).mul tendsto_const_nhds

private lemma continuous_llForm_left {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j) (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {Λ M : ℝ} (hΛ : 0 ≤ Λ)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s)) (hA_cont : ∀ j x, Continuous (A j x))
    (hA_abs : ∀ j x s, |A j x s| ≤ Λ)
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    (hB_bdd : ∀ x s ξ, |B x s ξ| ≤ M) (φ₀ : W1p0Aniso Omega p) :
    Continuous fun u : W1p0Aniso Omega p ↦ llForm A B u φ₀ := by
  rw [continuous_iff_seqContinuous]; intro wSeq w₀ hwSeq
  refine tendsto_of_forall_subseq_exists_subseq fun ψ hψ ↦ ?_
  have hw_sub := hwSeq.comp hψ.tendsto_atTop
  obtain ⟨η, hη, hae_val, hae_der⟩ := exists_subseq_ae_of_tendsto_W1p0Aniso hw_sub
  obtain ⟨C_u, hCu⟩ :=
    (Metric.isBounded_range_of_tendsto _ (hw_sub.comp hη.tendsto_atTop)).subset_closedBall 0
  have hCu_nn : 0 ≤ C_u := (norm_nonneg (wSeq (ψ (η 0)))).trans (by simpa using hCu ⟨0, rfl⟩)
  exact ⟨η, hη, tendsto_llForm_of_bounded_of_ae hp hOmega hΛ hCu_nn hA_meas hA_cont hA_abs
    hB_meas hB_cont hB_bdd (fun n ↦ by simpa using hCu ⟨n, rfl⟩) hae_val hae_der φ₀⟩

/-- **Existence of finite-dimensional Galerkin approximations.** On a bounded open set `Omega`
with `[NeZero N]` and `1 < p j`, for Carathéodory coercive bounded coefficients `A`, bounded
lower-order term `B`, and bounded forcing `f`, any finite-dimensional subspace
`V ⊆ W1p0Aniso Omega p` admits a Galerkin solution `u ∈ V` tested against all `φ ∈ V`. -/
theorem exists_anisoLerayLionsGalerkinSol {N : ℕ} [NeZero N]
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
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M_f)
    (V : Submodule ℝ (W1p0Aniso Omega p)) [FiniteDimensional ℝ V] :
    ∃ u : W1p0Aniso Omega p, u ∈ V ∧
      ∀ φ ∈ V,
        (∑ j : Fin N,
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            A j x (W1p0Aniso.value u x) *
              |W1p0Aniso.partialDerivLp u j x| ^ (p j - 2) *
              W1p0Aniso.partialDerivLp u j x *
              W1p0Aniso.partialDerivLp φ j x) +
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x) *
              W1p0Aniso.value φ x =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), f x * W1p0Aniso.value φ x := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hA_abs : ∀ j x s, |A j x s| ≤ Λ := fun j x s ↦
    abs_le.mpr ⟨by linarith [(hA_bdd j x s).1], (hA_bdd j x s).2⟩
  by_cases hd0 : Module.finrank ℝ V = 0
  · refine ⟨0, V.zero_mem, fun φ hφ ↦ ?_⟩
    have h0 : (⟨φ, hφ⟩ : V) = 0 := by
      rw [← (Module.finBasis ℝ V).sum_repr (⟨φ, hφ⟩ : V)]
      exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hd0.symm ▸ i)
    have hφ0 : φ = 0 := congrArg Subtype.val h0
    have hval0 : ∀ᵐ x ∂μ, W1p0Aniso.value φ x = 0 := by
      rw [hφ0, W1p0Aniso.value_zero]; exact Lp.coeFn_zero ℝ 1 μ
    have hder0 : ∀ j : Fin N, ∀ᵐ x ∂μ, W1p0Aniso.partialDerivLp φ j x = 0 := fun j ↦ by
      rw [hφ0, W1p0Aniso.partialDerivLp_zero]; exact Lp.coeFn_zero ℝ (ENNReal.ofReal (p j)) μ
    rw [Finset.sum_eq_zero fun j _ ↦ integral_eq_zero_of_ae ((hder0 j).mono fun _ hx ↦ by
        rw [hx, mul_zero]; rfl),
      integral_eq_zero_of_ae (hval0.mono fun _ hx ↦ by rw [hx, mul_zero]; rfl),
      integral_eq_zero_of_ae (hval0.mono fun _ hx ↦ by rw [hx, mul_zero]; rfl), zero_add]
  · set d := Module.finrank ℝ V
    let eV : EuclideanSpace ℝ (Fin d) ≃L[ℝ] V :=
      ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
    let ιV : EuclideanSpace ℝ (Fin d) → W1p0Aniso Omega p := fun c ↦ (eV c : W1p0Aniso Omega p)
    let res : W1p0Aniso Omega p → W1p0Aniso Omega p → ℝ := fun u φ ↦
      llForm A B u φ - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), f x * W1p0Aniso.value φ x
    let P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun c ↦
      WithLp.toLp 2 fun k : Fin d ↦ res (ιV c) (ιV (EuclideanSpace.single k 1))
    have hres_pair : ∀ c b : EuclideanSpace ℝ (Fin d),
        res (ιV c) (ιV b) = ⟪P c, b⟫_ℝ := fun c b ↦ by
      have hb_sum : b = ∑ k : Fin d, b.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
        ext i; simp [EuclideanSpace.single, Pi.single_apply]
      have hι_sum : ιV b = ∑ k : Fin d, b.ofLp k • ιV (EuclideanSpace.single k 1) := by
        calc ιV b = ιV (∑ k : Fin d, b.ofLp k • EuclideanSpace.single k 1) := congrArg ιV hb_sum
          _ = ∑ k : Fin d, b.ofLp k • ιV (EuclideanSpace.single k 1) := by
              change ((eV (∑ k : Fin d, b.ofLp k • EuclideanSpace.single k 1) : V) :
                W1p0Aniso Omega p) = _
              rw [map_sum, Submodule.coe_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Submodule.coe_smul]
      have hlin : res (ιV c) (ιV b) =
          ∑ k : Fin d, b.ofLp k * res (ιV c) (ιV (EuclideanSpace.single k 1)) := by
        dsimp only [res]
        rw [hι_sum, llForm_sum_smul_right hp (hα.le.trans hΛ) hA_meas hA_cont hA_abs
          hB_meas hB_cont hB_bdd]
        have hfk : ∫ x, f x * W1p0Aniso.value (∑ i : Fin d, b.ofLp i •
            ιV (EuclideanSpace.single i 1)) x ∂μ =
            ∑ i : Fin d, b.ofLp i * ∫ x, f x *
              W1p0Aniso.value (ιV (EuclideanSpace.single i 1)) x ∂μ := by
          have hcongr : ∫ x, f x * W1p0Aniso.value (∑ i : Fin d, b.ofLp i •
              ιV (EuclideanSpace.single i 1)) x ∂μ =
              ∫ x, ∑ i : Fin d, b.ofLp i * (f x *
                W1p0Aniso.value (ιV (EuclideanSpace.single i 1)) x) ∂μ := by
            refine integral_congr_ae
              ((value_finset_sum_smul_ae b.ofLp fun i ↦ ιV (EuclideanSpace.single i 1)).mono
                fun x hx ↦ ?_)
            dsimp only; rw [hx]; dsimp only; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hcongr, integral_finset_sum' _ fun i _ ↦
            ((integrable_f_mul hf_meas hf_bdd _).1.const_mul (b.ofLp i))]
          simp_rw [integral_const_mul]; dsimp only [μ]
        rw [hfk, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlin, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [P, RCLike.inner_apply, conj_trivial]
    have hP_cont : Continuous P := by
      have hcoord : ∀ k : Fin d, Continuous fun c : EuclideanSpace ℝ (Fin d) ↦
          res (ιV c) (ιV (EuclideanSpace.single k 1)) := fun k ↦
        ((continuous_llForm_left hp hOmega (hα.le.trans hΛ) hA_meas hA_cont hA_abs
          hB_meas hB_cont hB_bdd _).comp (continuous_subtype_val.comp eV.continuous)).sub
          continuous_const
      rw [continuous_iff_seqContinuous]; intro cSeq c₀ hcSeq
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun n ↦ ∑ k : Fin d, ‖(P (cSeq n) - P c₀).ofLp k‖ ^ 2) atTop (𝓝 0) := by
        have hsum0 := tendsto_finset_sum' (Finset.univ : Finset (Fin d)) fun k _ ↦ by
          have hk := ((hcoord k).tendsto c₀).comp hcSeq
          have hsub : Tendsto (fun n ↦ ‖(P (cSeq n) - P c₀).ofLp k‖) atTop (𝓝 0) := by
            have hk0 : Tendsto (fun n ↦ (P (cSeq n)).ofLp k - (P c₀).ofLp k) atTop (𝓝 0) := by
              simpa [P, sub_self] using
                hk.sub (tendsto_const_nhds (x := res (ιV c₀) (ιV (EuclideanSpace.single k 1))))
            simpa [PiLp.sub_apply, Real.norm_eq_abs] using hk0.abs
          simpa using hsub.pow 2
        simpa using hsum0
      have hpow :=
        ((Real.continuous_rpow_const (by positivity : 0 ≤ (1 : ℝ) / 2)).tendsto 0).comp hsq
      rw [Real.zero_rpow (by norm_num)] at hpow
      refine hpow.congr fun n ↦ ?_
      change (∑ k : Fin d, ‖(P (cSeq n) - P c₀).ofLp k‖ ^ 2) ^ ((1 : ℝ) / 2) = ‖P (cSeq n) - P c₀‖
      rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_eq_rpow]
    obtain ⟨C_E, _, _, _, hcoerc, _⟩ := exists_coercive_constants hp hOmega hα hMf
    obtain ⟨C_n, hCn_pos, hCn⟩ := W1p0Aniso.exists_norm_le_mul_sum_norm_partialDerivLp
      (p := p) (Nat.pos_of_ne_zero (NeZero.ne N)) hOmega
    set p_min := Finset.inf' Finset.univ Finset.univ_nonempty p
    have hp_min_gt : 1 < p_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hp j
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    set eV_inv : V →L[ℝ] EuclideanSpace ℝ (Fin d) := eV.symm.toContinuousLinearMap
    set K_s := C_n * (‖eV_inv‖ + 1) * (N : ℝ)
    have hKs_pos : 0 < K_s := by positivity
    set R := K_s * ((C_E + 2) ^ (1 / p_min) + 1)
    have hR_pos : 0 < R := mul_pos hKs_pos (by positivity)
    have hsphere : ∀ c : EuclideanSpace ℝ (Fin d), ‖c‖ = R → 0 < ⟪P c, c⟫_ℝ := fun c hcR ↦ by
      rw [← hres_pair c c]
      have hc_le : ‖c‖ ≤ (‖eV_inv‖ + 1) * ‖ιV c‖ := by
        calc ‖c‖ = ‖eV_inv (eV c)‖ := by simp [eV_inv]
          _ ≤ ‖eV_inv‖ * ‖eV c‖ := eV_inv.le_opNorm _
          _ ≤ (‖eV_inv‖ + 1) * ‖ιV c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hsum_ge : R ≤ K_s * (∑ j : Fin N, ‖W1p0Aniso.partialDerivLp (ιV c) j‖) / (N : ℝ) := by
        rw [le_div_iff₀ hNpos]
        calc R * (N : ℝ) = ‖c‖ * (N : ℝ) := by rw [hcR]
          _ ≤ ((‖eV_inv‖ + 1) * ‖ιV c‖) * (N : ℝ) := mul_le_mul_of_nonneg_right hc_le hNpos.le
          _ ≤ ((‖eV_inv‖ + 1) * (C_n * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp (ιV c) j‖)) *
                (N : ℝ) := by gcongr; exact hCn (ιV c)
          _ = K_s * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp (ιV c) j‖ := by dsimp only [K_s]; ring
      have hex_j : ∃ j₀ : Fin N,
          (C_E + 2) ^ (1 / p_min) + 1 ≤ ‖W1p0Aniso.partialDerivLp (ιV c) j₀‖ := by
        by_contra hall; push Not at hall
        have hsum_lt : ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp (ιV c) j‖ <
            (N : ℝ) * ((C_E + 2) ^ (1 / p_min) + 1) :=
          (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hall j).trans_eq
            (by simp [mul_add])
        have h1 : K_s * (∑ j : Fin N, ‖W1p0Aniso.partialDerivLp (ιV c) j‖) / (N : ℝ) < R := by
          rw [div_lt_iff₀ hNpos]; dsimp only [R]; nlinarith
        linarith
      obtain ⟨j₀, hj₀⟩ := hex_j
      have hge1 : 1 ≤ (C_E + 2) ^ (1 / p_min) + 1 := by
        linarith [Real.rpow_nonneg (by linarith : 0 ≤ C_E + 2) (1 / p_min)]
      have hpow_ge : C_E + 2 ≤ ‖W1p0Aniso.partialDerivLp (ιV c) j₀‖ ^ (p j₀) := by
        calc C_E + 2 = ((C_E + 2) ^ (1 / p_min)) ^ p_min := by
              rw [← Real.rpow_mul (by linarith),
                one_div_mul_cancel (zero_lt_one.trans hp_min_gt).ne', Real.rpow_one]
          _ ≤ ((C_E + 2) ^ (1 / p_min) + 1) ^ p_min :=
              Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) (by linarith)
                (zero_lt_one.trans hp_min_gt).le
          _ ≤ ((C_E + 2) ^ (1 / p_min) + 1) ^ (p j₀) :=
              Real.rpow_le_rpow_of_exponent_le hge1 (Finset.inf'_le p (Finset.mem_univ j₀))
          _ ≤ ‖W1p0Aniso.partialDerivLp (ιV c) j₀‖ ^ (p j₀) :=
              Real.rpow_le_rpow (by linarith) hj₀ (zero_lt_one.trans (hp j₀)).le
      have hsum_pow := hpow_ge.trans (Finset.single_le_sum
        (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j₀))
      have hc_eq := hcoerc A B f hA_meas hA_cont hA_bdd hB_meas hB_cont hB_bdd hB_sign
        hf_meas hf_bdd (ιV c)
      nlinarith
    by_cases hzero : ∃ c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, P c = 0
    · obtain ⟨c₀, _, hc₀⟩ := hzero
      refine ⟨ιV c₀, (eV c₀).2, fun φ hφ ↦ ?_⟩
      have hφ_eq : φ = ιV (eV.symm ⟨φ, hφ⟩) := by
        change φ = ((eV (eV.symm ⟨φ, hφ⟩) : V) : W1p0Aniso Omega p); rw [eV.apply_symm_apply]
      have hres0 : res (ιV c₀) φ = 0 := by
        rw [hφ_eq, hres_pair c₀ (eV.symm ⟨φ, hφ⟩), hc₀, inner_zero_left]
      dsimp only [res, llForm, pFlux] at hres0
      simp only [← mul_assoc] at hres0
      exact sub_eq_zero.mp hres0
    · push Not at hzero
      let T : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun x ↦
        ⟨-((R / ‖P x.1‖) • P x.1), by
          rw [mem_closedBall, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hR_pos (norm_pos_iff.mpr (hzero x.1 x.2))),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hzero x.1 x.2))]⟩
      have hT_cont : Continuous T :=
        Continuous.subtype_mk (Continuous.neg (Continuous.smul
          (continuous_const.div (continuous_norm.comp (hP_cont.comp continuous_subtype_val))
            fun x ↦ norm_ne_zero_iff.mpr (hzero x.1 x.2))
          (hP_cont.comp continuous_subtype_val))) _
      obtain ⟨y, hy⟩ := TauCeti.brouwerFixedPoint_closedBall
        (0 : EuclideanSpace ℝ (Fin d)) hR_pos.le ⟨T, hT_cont⟩
      have hy_eq : -((R / ‖P y.1‖) • P y.1) = y.1 := congrArg Subtype.val hy
      have hy_norm : ‖y.1‖ = R := by
        rw [← hy_eq, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hR_pos (norm_pos_iff.mpr (hzero y.1 y.2))),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hzero y.1 y.2))]
      have hpos := hsphere y.1 hy_norm
      have hneg : ⟪P y.1, y.1⟫_ℝ < 0 := by
        calc ⟪P y.1, y.1⟫_ℝ = ⟪P y.1, -((R / ‖P y.1‖) • P y.1)⟫_ℝ := by rw [hy_eq]
          _ = -(R / ‖P y.1‖) * ‖P y.1‖ ^ 2 := by
              rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
          _ = -(R * ‖P y.1‖) := by
              have hne := norm_ne_zero_iff.mpr (hzero y.1 y.2); field_simp
          _ < 0 := neg_lt_zero.mpr (mul_pos hR_pos (norm_pos_iff.mpr (hzero y.1 y.2)))
      linarith

end Existence

end AnisotropicSobolev

end
