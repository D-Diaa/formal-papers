module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger

import PaperLib.Dynamics.IteratedFunctionSystem.AvilaHochmanCore.AubryDuality
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Real Cantor Set Characterization and Perfectness of Irrational Quasiperiodic Spectra

Foundations (under standard Lean axioms) for Cantor-set characterization in $\mathbb{R}$ and
absence of isolated points in the deterministic spectrum $\Sigma_{\alpha, v}$ of one-frequency
analytic quasiperiodic Schrödinger operators at irrational frequency.

## Main results

* `PaperLib.Dynamics.AvilaHochmanCore.isTotallyDisconnected_iff_interior_empty`,
  `PaperLib.Dynamics.AvilaHochmanCore.isCantorSet_iff_perfect_interior_empty`,
  `PaperLib.Dynamics.AvilaHochmanCore.perfect_of_no_isolated_points`:
  real Cantor-set characterizations.
* `PaperLib.Dynamics.AvilaHochmanCore.qpSchrodingerSpectrum_perfect`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieuSpectrum_perfect`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieuSpectrum_nonempty_isCompact_perfect`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieuSpectrum_isCantorSet_of_interior_empty`:
  perfectness of irrational analytic quasiperiodic Schrödinger spectra and Cantor criterion.
* `PaperLib.Dynamics.AvilaHochmanCore.interior_cantorSet_eq_empty`,
  `PaperLib.Dynamics.AvilaHochmanCore.not_interior_empty_almostMathieuSpectrum_zero`:
  empty interior of `cantorSet` and sharpness at $\lambda = 0$, $\alpha = \sqrt{2}$.

## References

* J. Avron and B. Simon, *Almost periodic Schrödinger operators. II. The integrated density of
states*, Duke Math. J. **50** (1983), 369–391.
* A. Avila and S. Jitomirskaya, *The Ten Martini Problem*, Ann. of Math. **170** (2009), 303–342.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open PaperLib.Dynamics
open scoped ENNReal InnerProductSpace Matrix

namespace PaperLib.Dynamics.AvilaHochmanCore

/-! ### 1. Characterization of Real Cantor Sets -/

/-- A subset $K \subseteq \mathbb{R}$ is totally disconnected if and only if it has empty
interior. -/
theorem isTotallyDisconnected_iff_interior_empty {K : Set ℝ} :
    IsTotallyDisconnected K ↔ interior K = ∅ := by
  constructor
  · intro htd
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hsub : Metric.ball x r ⊆ K := hball.trans interior_subset
    have hpre : IsPreconnected (Metric.ball x r) := (convex_ball x r).isPreconnected
    have hx0 : x ∈ Metric.ball x r := mem_ball_self hr
    have hx1 : x + r / 2 ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
      linarith
    have heq := htd (Metric.ball x r) hsub hpre hx0 hx1
    linarith
  · intro hint S hSK hS x hx y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · have hIcc : Icc x y ⊆ S := hS.Icc_subset hx hy
      have hIoo : Ioo x y ⊆ interior K :=
        interior_maximal (Ioo_subset_Icc_self.trans (hIcc.trans hSK)) isOpen_Ioo
      rw [hint] at hIoo
      exact hIoo (show (x + y) / 2 ∈ Ioo x y from ⟨by linarith, by linarith⟩)
    · have hIcc : Icc y x ⊆ S := hS.Icc_subset hy hx
      have hIoo : Ioo y x ⊆ interior K :=
        interior_maximal (Ioo_subset_Icc_self.trans (hIcc.trans hSK)) isOpen_Ioo
      rw [hint] at hIoo
      exact hIoo (show (y + x) / 2 ∈ Ioo y x from ⟨by linarith, by linarith⟩)

/-- A subset $K \subseteq \mathbb{R}$ is a Cantor set if and only if it is nonempty, compact,
perfect, and has empty interior. -/
theorem isCantorSet_iff_perfect_interior_empty {K : Set ℝ} :
    IsCantorSet K ↔ K.Nonempty ∧ IsCompact K ∧ Perfect K ∧ interior K = ∅ := by
  rw [isCantorSet_iff]
  constructor
  · rintro ⟨hne, hcomp, hperf, htd⟩
    exact ⟨hne, hcomp, hperf, isTotallyDisconnected_iff_interior_empty.mp htd⟩
  · rintro ⟨hne, hcomp, hperf, hint⟩
    exact ⟨hne, hcomp, hperf, isTotallyDisconnected_iff_interior_empty.mpr hint⟩

/-- A closed subset $K \subseteq \mathbb{R}$ with no isolated points is perfect. -/
theorem perfect_of_no_isolated_points {K : Set ℝ} (hK : IsClosed K)
    (hnoiso : ∀ x ∈ K, ∀ ε > 0, ∃ y ∈ K, y ≠ x ∧ |y - x| < ε) : Perfect K := by
  refine ⟨hK, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨y, hyK, hyne, hyball⟩ := hnoiso x hx ε hε
  exact ⟨y, ⟨hball (by simpa [Metric.mem_ball, Real.dist_eq] using hyball), hyK⟩, hyne⟩

/-! ### 2. Absence of Isolated Points in Irrational Quasiperiodic Spectra -/

private lemma nontrivial_seqL2_cantor : Nontrivial SeqL2 :=
  ⟨⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, fun h ↦ by
    have h0 := congrArg (fun u : SeqL2 ↦ u 0) h
    simp at h0⟩⟩

private lemma continuous_cfc_clm_cantor {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Set ℝ} (hs : IsCompact s) (f : ℝ → ℝ) {A : X → (E →L[ℂ] E)}
    (hA : Continuous A) (hspec : ∀ x, spectrum ℝ (A x) ⊆ s) (hf : ContinuousOn f s)
    (hsa : ∀ x, IsSelfAdjoint (A x)) :
    Continuous (fun x ↦ cfc f (A x)) := by
  let := InnerProductSpace.rclikeToReal ℂ E
  have hB_cont : Continuous (fun x ↦ (A x).restrictScalars ℝ) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).continuous.comp hA
  have hB_sa : ∀ x, IsSelfAdjoint ((A x).restrictScalars ℝ) :=
    fun x ↦ ContinuousLinearMap.isSelfAdjoint_restrictScalars_iff.mpr (hsa x)
  have hB_spec : ∀ x, spectrum ℝ ((A x).restrictScalars ℝ) ⊆ s := fun x ↦ by
    rw [ContinuousLinearMap.spectrum_restrictScalars (A x)]
    exact hspec x
  have hc_real : Continuous (fun x ↦ cfc f ((A x).restrictScalars ℝ)) :=
    Continuous.cfc' hs f hB_cont hB_spec hf hB_sa
  have heq : (fun x ↦ ContinuousLinearMap.restrictScalarsStarAlgHom ℂ E (cfc f (A x))) =
      fun x ↦ cfc f ((A x).restrictScalars ℝ) := funext fun x ↦ by
    rw [ContinuousLinearMap.restrictScalarsStarAlgHom_apply,
      ContinuousLinearMap.restrictScalars_cfc f (A x)]
  rw [← heq] at hc_real
  exact (ContinuousLinearMap.isClosedEmbedding_restrictScalarsStarAlgHom ℂ E).continuous_iff.mpr
    hc_real

private lemma cfc_conj_bilateralShift (φ : ℝ → ℝ) (hφ : Continuous φ)
    {T : SeqL2 →L[ℂ] SeqL2} (hT : IsSelfAdjoint T) :
    JacobiOperator.bilateralShift.conjStarAlgEquiv (cfc φ T) =
      cfc φ (JacobiOperator.bilateralShift.conjStarAlgEquiv T) := by
  let e : (SeqL2 →L[ℂ] SeqL2) ≃⋆ₐ[ℝ] (SeqL2 →L[ℂ] SeqL2) :=
    JacobiOperator.bilateralShift.conjStarAlgEquiv.restrictScalars ℝ
  have hcont : Continuous e.toStarAlgHom :=
    JacobiOperator.bilateralShift.continuous_conjStarAlgEquiv
  change e.toStarAlgHom (cfc φ T) = cfc φ (e.toStarAlgHom T)
  exact e.toStarAlgHom.map_cfc φ T hφ.continuousOn hcont hT (hT.map e)

private lemma conj_bilateralShift_qpSchrodingerOp_equiv {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α x : ℝ) :
    JacobiOperator.bilateralShift.conjStarAlgEquiv (qpSchrodingerOp α v x) =
      qpSchrodingerOp α v (x + α) := by
  ext ψ n
  change JacobiOperator.bilateralShift
      (qpSchrodingerOp α v x (JacobiOperator.bilateralShift.symm ψ)) n =
    qpSchrodingerOp α v (x + α) ψ n
  have h := congrArg (fun T : SeqL2 →L[ℂ] SeqL2 ↦ (T ψ) n)
    (conj_bilateralShift_qpSchrodingerOp hv α x)
  simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h

private lemma bilateralShift_symm_single (n : ℤ) :
    JacobiOperator.bilateralShift.symm (lp.single 2 n (1 : ℂ)) =
      lp.single 2 (n + 1) (1 : ℂ) := by
  ext k
  rw [JacobiOperator.bilateralShift_symm_apply]
  by_cases h : k = n + 1
  · subst h; simp [lp.single_apply]
  · simp [lp.single_apply, h, show k - 1 ≠ n by omega]

private lemma norm_cfc_qpSchrodingerOp_single {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (φ : ℝ → ℝ) (hφ : Continuous φ) (α x : ℝ) (n : ℤ) :
    ‖cfc φ (qpSchrodingerOp α v x) (lp.single 2 n (1 : ℂ))‖ =
      ‖cfc φ (qpSchrodingerOp α v (x + (n : ℝ) * α)) (lp.single 2 0 (1 : ℂ))‖ := by
  have hstep : ∀ (y : ℝ) (m : ℤ),
      ‖cfc φ (qpSchrodingerOp α v (y + α)) (lp.single 2 m (1 : ℂ))‖ =
        ‖cfc φ (qpSchrodingerOp α v y) (lp.single 2 (m + 1) (1 : ℂ))‖ := by
    intro y m
    have hconj := cfc_conj_bilateralShift φ hφ (isSelfAdjoint_qpSchrodingerOp α v y)
    rw [conj_bilateralShift_qpSchrodingerOp_equiv hv α y] at hconj
    rw [← hconj]
    change ‖JacobiOperator.bilateralShift
      (cfc φ (qpSchrodingerOp α v y) (JacobiOperator.bilateralShift.symm
        (lp.single 2 m (1 : ℂ))))‖ = _
    rw [JacobiOperator.bilateralShift.norm_map, bilateralShift_symm_single]
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    have hk := hstep x (k : ℤ)
    rw [← hk, ih (x + α),
      show x + α + ((k : ℤ) : ℝ) * α = x + (((k : ℤ) + 1 : ℤ) : ℝ) * α by push_cast; ring]
  | pred k ih =>
    have hk := hstep (x - α) (-((k : ℤ) + 1))
    rw [sub_add_cancel, show (-((k : ℤ) + 1) : ℤ) + 1 = -(k : ℤ) by omega] at hk
    have heq : x - α + ((-(k : ℤ) : ℤ) : ℝ) * α = x + ((-((k : ℤ) + 1) : ℤ) : ℝ) * α := by
      push_cast; ring
    rw [show (-(k : ℤ) - 1 : ℤ) = -((k : ℤ) + 1) by omega, hk, ih (x - α), heq]

private lemma qpSchrodingerOp_eigenvector_eq_zero_of_zero_one (v : ℂ → ℂ)
    (α x E : ℝ) {ψ : SeqL2}
    (hker : (qpSchrodingerOp α v x - algebraMap ℝ (SeqL2 →L[ℂ] SeqL2) E) ψ = 0)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 0) : ψ = 0 := by
  have heig : ∀ n : ℤ, ψ (n + 1) + (qpPotential α v x n : ℂ) * ψ n + ψ (n - 1) =
      (E : ℂ) * ψ n := by
    intro n
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      RCLike.real_smul_eq_coe_smul (K := ℂ), sub_eq_zero] at hker
    have hcoord := congrArg (fun f : SeqL2 ↦ f n) hker
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, qpSchrodingerOp_def,
      JacobiOperator.discreteSchrodinger_apply] at hcoord
    exact hcoord
  have hpos : ∀ k : ℕ, ψ (k : ℤ) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simpa using h0
      | 1 => simpa using h1
      | m + 2 =>
        have hn := heig (m + 1 : ℤ)
        have ihm1 : ψ (m + 1 : ℤ) = 0 := by simpa using ih (m + 1) (by omega)
        have ihm0 : ψ (m : ℤ) = 0 := ih m (by omega)
        rw [show ((m + 1 : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) by omega,
          show ((m + 1 : ℤ) - 1) = (m : ℤ) by omega, ihm1, ihm0] at hn
        simpa using hn
  have hneg : ∀ k : ℕ, ψ (-(k : ℤ)) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simpa using h0
      | 1 =>
        have hn := heig 0
        rw [zero_add, zero_sub, h0, h1] at hn
        simpa using hn
      | m + 2 =>
        have hn := heig (-((m + 1 : ℕ) : ℤ))
        have ihm1 : ψ (-((m + 1 : ℕ) : ℤ)) = 0 := ih (m + 1) (by omega)
        have ihm0 : ψ (-(m : ℤ)) = 0 := ih m (by omega)
        rw [show (-((m + 1 : ℕ) : ℤ) + 1) = -(m : ℤ) by omega,
          show (-((m + 1 : ℕ) : ℤ) - 1) = -((m + 2 : ℕ) : ℤ) by omega,
          ihm1, ihm0] at hn
        simpa using hn
  ext n
  rcases le_or_gt (0 : ℤ) n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact hpos k
  · have hnn : 0 ≤ -n := by omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
    rw [show n = -(k : ℤ) by omega]
    exact hneg k

private lemma qpSchrodingerOp_eigenspace_finrank_le_two (v : ℂ → ℂ) (α x E : ℝ) :
    let K : Submodule ℂ SeqL2 :=
      LinearMap.ker ((qpSchrodingerOp α v x - algebraMap ℝ (SeqL2 →L[ℂ] SeqL2) E).toLinearMap)
    FiniteDimensional ℂ K ∧ Module.finrank ℂ K ≤ 2 := by
  intro K
  let ev : K →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun ψ ↦ (ψ.1 0, ψ.1 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    ext1
    exact qpSchrodingerOp_eigenvector_eq_zero_of_zero_one v α x E (LinearMap.mem_ker.mp ψ.2)
      (congrArg Prod.fst hψ) (congrArg Prod.snd hψ)
  refine ⟨FiniteDimensional.of_injective ev hev, ?_⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hev

private lemma sum_norm_proj_single_le {P : SeqL2 →L[ℂ] SeqL2} (hP_sa : IsSelfAdjoint P)
    (hP_idem : P * P = P)
    (hP_dim : FiniteDimensional ℂ (LinearMap.range P.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range P.toLinearMap) ≤ 2) (s : Finset ℤ) :
    ∑ n ∈ s, ‖P (lp.single 2 n (1 : ℂ))‖ ^ 2 ≤ 2 := by
  let W : Submodule ℂ SeqL2 := LinearMap.range P.toLinearMap
  have : FiniteDimensional ℂ W := hP_dim.1
  let d : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin d) ℂ W := stdOrthonormalBasis ℂ W
  have hP_fix : ∀ i : Fin d, P (b i : SeqL2) = (b i : SeqL2) := fun i ↦ by
    obtain ⟨u, hu⟩ := (b i).2
    change P u = (b i : SeqL2) at hu
    rw [← hu, ← mul_apply_eq_comp, hP_idem]
  have hsingle_eq : ∀ n : ℤ,
      ‖P (lp.single 2 n (1 : ℂ))‖ ^ 2 = ∑ i : Fin d, ‖(b i : SeqL2) n‖ ^ 2 := fun n ↦ by
    let y : W := ⟨P (lp.single 2 n (1 : ℂ)), ⟨lp.single 2 n (1 : ℂ), rfl⟩⟩
    have hnorm : ‖P (lp.single 2 n (1 : ℂ))‖ ^ 2 = ‖y‖ ^ 2 := rfl
    rw [hnorm, ← b.sum_sq_norm_inner_right y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ⟪b i, y⟫_ℂ = ⟪(b i : SeqL2), lp.single 2 n (1 : ℂ)⟫_ℂ := by
      change ⟪(b i : SeqL2), P (lp.single 2 n (1 : ℂ))⟫_ℂ = _
      have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP_sa)
        (b i : SeqL2) (lp.single 2 n (1 : ℂ))
      change ⟪P (b i : SeqL2), lp.single 2 n (1 : ℂ)⟫_ℂ =
        ⟪(b i : SeqL2), P (lp.single 2 n (1 : ℂ))⟫_ℂ at hsym
      rw [← hsym, hP_fix i]
    rw [hinner, lp.inner_single_right]
    simp
  calc
    ∑ n ∈ s, ‖P (lp.single 2 n (1 : ℂ))‖ ^ 2
      = ∑ n ∈ s, ∑ i : Fin d, ‖(b i : SeqL2) n‖ ^ 2 := Finset.sum_congr rfl fun n _ ↦ hsingle_eq n
    _ = ∑ i : Fin d, ∑ n ∈ s, ‖(b i : SeqL2) n‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i : Fin d, ‖(b i : SeqL2)‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsum : Summable (fun n : ℤ ↦ ‖(b i : SeqL2) n‖ ^ 2) := by
        simpa using (lp.memℓp (b i : SeqL2)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have htsum : ∑' n : ℤ, ‖(b i : SeqL2) n‖ ^ 2 = ‖(b i : SeqL2)‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b i : SeqL2)
        simpa using h.symm
      rw [← htsum]
      exact hsum.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
    _ = ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖b i‖ ^ 2 = 1
      rw [b.orthonormal.norm_eq_one i, one_pow]
    _ = (d : ℝ) := by simp
    _ ≤ 2 := by exact_mod_cast hP_dim.2

private lemma sum_range_pair_eq (f : ℤ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (f (2 * (k : ℤ)) + f (2 * (k : ℤ) + 1)) =
      ∑ m ∈ Finset.range (2 * N), f (m : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    ring

/-- For any analytic $1$-periodic real potential $v$ and any irrational frequency $\alpha$,
the deterministic quasiperiodic Schrödinger spectrum $\Sigma_{\alpha, v}$ has no isolated points
and is therefore perfect. -/
theorem qpSchrodingerSpectrum_perfect {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    {α : ℝ} (hα : Irrational α) : Perfect (qpSchrodingerSpectrum α v) := by
  have : Nontrivial SeqL2 := nontrivial_seqL2_cantor
  refine perfect_of_no_isolated_points (isCompact_qpSchrodingerSpectrum α v).isClosed ?_
  intro E hE r hr
  by_contra hno
  push Not at hno
  have hspec_eq : ∀ t ∈ qpSchrodingerSpectrum α v, |t - E| < r → t = E := by
    intro t ht hlt
    by_contra hne
    exact absurd hlt (not_lt.mpr (hno t ht hne))
  let φ : ℝ → ℝ := fun t ↦ max 0 (1 - |t - E| / r)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_E : φ E = 1 := by simp [φ]
  have hφ_idem : ∀ t ∈ qpSchrodingerSpectrum α v, φ t * φ t = φ t := fun t ht ↦ by
    rcases lt_or_ge |t - E| r with hlt | hge
    · rw [hspec_eq t ht hlt, hφ_E, mul_one]
    · have hle : 1 - |t - E| / r ≤ 0 := by linarith [(one_le_div hr).mpr hge]
      have h0 : φ t = 0 := max_eq_left hle
      rw [h0, mul_zero]
  have hφ_ann : ∀ t ∈ qpSchrodingerSpectrum α v, (t - E) * φ t = 0 := fun t ht ↦ by
    rcases lt_or_ge |t - E| r with hlt | hge
    · rw [hspec_eq t ht hlt, sub_self, zero_mul]
    · have hle : 1 - |t - E| / r ≤ 0 := by linarith [(one_le_div hr).mpr hge]
      have h0 : φ t = 0 := max_eq_left hle
      rw [h0, mul_zero]
  let P : ℝ → SeqL2 →L[ℂ] SeqL2 := fun x ↦ cfc φ (qpSchrodingerOp α v x)
  have hsa : ∀ x : ℝ, IsSelfAdjoint (qpSchrodingerOp α v x) :=
    fun x ↦ isSelfAdjoint_qpSchrodingerOp α v x
  have hP_sa : ∀ x : ℝ, IsSelfAdjoint (P x) := fun x ↦ cfc_predicate φ (qpSchrodingerOp α v x)
  have hP_idem : ∀ x : ℝ, P x * P x = P x := fun x ↦ by
    have heq : Set.EqOn (fun t ↦ φ t * φ t) φ (spectrum ℝ (qpSchrodingerOp α v x)) := fun t ht ↦ by
      rw [spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum hv hα x] at ht
      exact hφ_idem t ht
    dsimp only [P]
    rw [← cfc_mul φ φ (qpSchrodingerOp α v x) hφ_cont.continuousOn hφ_cont.continuousOn,
      cfc_congr heq]
  have hP_ann : ∀ x : ℝ,
      (qpSchrodingerOp α v x - algebraMap ℝ (SeqL2 →L[ℂ] SeqL2) E) * P x = 0 := fun x ↦ by
    have hsub : qpSchrodingerOp α v x - algebraMap ℝ (SeqL2 →L[ℂ] SeqL2) E =
        cfc (fun t : ℝ ↦ t - E) (qpSchrodingerOp α v x) := by
      rw [← cfc_const E (qpSchrodingerOp α v x)]
      nth_rw 1 [← cfc_id ℝ (qpSchrodingerOp α v x)]
      rw [← cfc_sub ..]
      rfl
    have heq : Set.EqOn (fun t ↦ (t - E) * φ t) (0 : ℝ → ℝ)
        (spectrum ℝ (qpSchrodingerOp α v x)) := fun t ht ↦ by
      rw [spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum hv hα x] at ht
      exact hφ_ann t ht
    dsimp only [P]
    rw [hsub, ← cfc_mul (fun t : ℝ ↦ t - E) φ (qpSchrodingerOp α v x)
        (continuous_id.sub continuous_const).continuousOn hφ_cont.continuousOn,
      cfc_congr heq, cfc_zero]
  have hP_ne : ∀ x : ℝ, P x ≠ 0 := fun x hzero ↦ by
    have hEx : E ∈ spectrum ℝ (qpSchrodingerOp α v x) := by
      rwa [spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum hv hα x]
    have hmem : (1 : ℝ) ∈ spectrum ℝ (P x) := by
      dsimp only [P]
      rw [cfc_map_spectrum φ (qpSchrodingerOp α v x) (hsa x) hφ_cont.continuousOn]
      exact ⟨E, hEx, hφ_E⟩
    rw [hzero, spectrum.mem_iff, map_one, sub_zero] at hmem
    exact hmem isUnit_one
  have hP_cont : Continuous P :=
    continuous_cfc_clm_cantor (isCompact_qpSchrodingerSpectrum α v) φ
      (continuous_qpSchrodingerOp hv α)
      (fun x ↦ (spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum hv hα x).subset)
      hφ_cont.continuousOn hsa
  have hP_int : ∀ (x : ℝ) (m : ℤ), P (x + (m : ℝ)) = P x := fun x m ↦ by
    simp only [P, qpSchrodingerOp_add_int hv α x m]
  have hP_shift : ∀ (x : ℝ) (n : ℤ),
      ‖P x (lp.single 2 n (1 : ℂ))‖ = ‖P (x + (n : ℝ) * α) (lp.single 2 0 (1 : ℂ))‖ :=
    fun x n ↦ norm_cfc_qpSchrodingerOp_single hv φ hφ_cont α x n
  let e₀ : SeqL2 := lp.single 2 (0 : ℤ) (1 : ℂ)
  let g : ℝ → ℝ := fun x ↦ ‖P x e₀‖ ^ 2 + ‖P (x + α) e₀‖ ^ 2
  have hg_cont : Continuous g := by
    have h0 : Continuous (fun x : ℝ ↦ P x e₀) :=
      (ContinuousLinearMap.apply ℂ SeqL2 e₀).continuous.comp hP_cont
    have h1 : Continuous (fun x : ℝ ↦ P (x + α) e₀) :=
      h0.comp (continuous_id.add continuous_const)
    exact (h0.norm.pow 2).add (h1.norm.pow 2)
  have hg_int : ∀ (x : ℝ) (m : ℤ), g (x + (m : ℝ)) = g x := fun x m ↦ by
    dsimp [g]
    rw [hP_int x m, show x + (m : ℝ) + α = (x + α) + (m : ℝ) by ring, hP_int (x + α) m]
  have hg_pos : ∀ x : ℝ, 0 < g x := fun x ↦ by
    by_contra hle
    have hnonneg : 0 ≤ g x := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hzero : g x = 0 := le_antisymm (not_lt.mp hle) hnonneg
    have hnn0 : 0 ≤ ‖P x e₀‖ ^ 2 := sq_nonneg _
    have hnn1 : 0 ≤ ‖P (x + α) e₀‖ ^ 2 := sq_nonneg _
    have hz0 : ‖P x e₀‖ ^ 2 = 0 := by dsimp [g] at hzero; linarith
    have hz1 : ‖P (x + α) e₀‖ ^ 2 = 0 := by dsimp [g] at hzero; linarith
    have hP0 : P x (lp.single 2 (0 : ℤ) (1 : ℂ)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hz0)
    have hP1 : P x (lp.single 2 (1 : ℤ) (1 : ℂ)) = 0 := by
      rw [← norm_eq_zero, hP_shift x 1, Int.cast_one, one_mul]
      exact sq_eq_zero_iff.mp hz1
    have hall : ∀ ψ : SeqL2, P x ψ = 0 := fun ψ ↦ by
      have hker : (qpSchrodingerOp α v x - algebraMap ℝ (SeqL2 →L[ℂ] SeqL2) E) (P x ψ) = 0 := by
        rw [← mul_apply_eq_comp, hP_ann x, zero_apply]
      have hw0 : P x ψ 0 = 0 := by
        have hi : ⟪lp.single 2 (0 : ℤ) (1 : ℂ), P x ψ⟫_ℂ = 0 := by
          have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hP_sa x))
            (lp.single 2 (0 : ℤ) (1 : ℂ)) ψ
          change ⟪P x (lp.single 2 (0 : ℤ) (1 : ℂ)), ψ⟫_ℂ =
            ⟪lp.single 2 (0 : ℤ) (1 : ℂ), P x ψ⟫_ℂ at hsym
          rw [← hsym, hP0, inner_zero_left]
        simpa [lp.inner_single_left] using hi
      have hw1 : P x ψ 1 = 0 := by
        have hi : ⟪lp.single 2 (1 : ℤ) (1 : ℂ), P x ψ⟫_ℂ = 0 := by
          have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hP_sa x))
            (lp.single 2 (1 : ℤ) (1 : ℂ)) ψ
          change ⟪P x (lp.single 2 (1 : ℤ) (1 : ℂ)), ψ⟫_ℂ =
            ⟪lp.single 2 (1 : ℤ) (1 : ℂ), P x ψ⟫_ℂ at hsym
          rw [← hsym, hP1, inner_zero_left]
        simpa [lp.inner_single_left] using hi
      exact qpSchrodingerOp_eigenvector_eq_zero_of_zero_one v α x E hker hw0 hw1
    exact hP_ne x (ContinuousLinearMap.ext hall)
  obtain ⟨x₀, _hx₀, hmin⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hg_cont.continuousOn
  let c : ℝ := g x₀
  have hc : 0 < c := hg_pos x₀
  have hc_le : ∀ y : ℝ, c ≤ g y := fun y ↦ by
    have hmem : Int.fract y ∈ Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
    have hfr : y + ((-⌊y⌋ : ℤ) : ℝ) = Int.fract y := by
      rw [Int.fract]; push_cast; ring
    have hgy : g y = g (Int.fract y) := by
      rw [← hfr, hg_int]
    rw [hgy]
    exact hmin hmem
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
  have hNc : 2 < (N : ℝ) * c := (div_lt_iff₀ hc).mp hN
  have hsum_lb : (N : ℝ) * c ≤
      ∑ k ∈ Finset.range N,
        (‖P 0 (lp.single 2 (2 * (k : ℤ)) (1 : ℂ))‖ ^ 2 +
          ‖P 0 (lp.single 2 (2 * (k : ℤ) + 1) (1 : ℂ))‖ ^ 2) := by
    calc
      (N : ℝ) * c = ∑ _k ∈ Finset.range N, c := by simp
      _ ≤ ∑ k ∈ Finset.range N,
          (‖P 0 (lp.single 2 (2 * (k : ℤ)) (1 : ℂ))‖ ^ 2 +
            ‖P 0 (lp.single 2 (2 * (k : ℤ) + 1) (1 : ℂ))‖ ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := hc_le ((2 * (k : ℤ) : ℝ) * α)
        dsimp [g, e₀] at hk
        rw [hP_shift 0 (2 * (k : ℤ)), hP_shift 0 (2 * (k : ℤ) + 1), zero_add, zero_add]
        simpa [Int.cast_add, add_mul, add_assoc] using hk
  let K : Submodule ℂ SeqL2 :=
    LinearMap.ker ((qpSchrodingerOp α v 0 - algebraMap ℝ (SeqL2 →L[ℂ] SeqL2) E).toLinearMap)
  have hK_dim := qpSchrodingerOp_eigenspace_finrank_le_two v α 0 E
  have hWK : LinearMap.range (P 0).toLinearMap ≤ K := by
    rintro _ ⟨ψ, rfl⟩
    change (qpSchrodingerOp α v 0 - algebraMap ℝ (SeqL2 →L[ℂ] SeqL2) E) (P 0 ψ) = 0
    rw [← mul_apply_eq_comp, hP_ann 0, zero_apply]
  have : FiniteDimensional ℂ K := hK_dim.1
  have hW_fd : FiniteDimensional ℂ (LinearMap.range (P 0).toLinearMap) :=
    Submodule.finiteDimensional_of_le hWK
  have hW_fin : Module.finrank ℂ (LinearMap.range (P 0).toLinearMap) ≤ 2 :=
    (Submodule.finrank_mono hWK).trans hK_dim.2
  have hsum_ub :
      ∑ k ∈ Finset.range N,
        (‖P 0 (lp.single 2 (2 * (k : ℤ)) (1 : ℂ))‖ ^ 2 +
          ‖P 0 (lp.single 2 (2 * (k : ℤ) + 1) (1 : ℂ))‖ ^ 2) ≤ 2 := by
    rw [sum_range_pair_eq (fun n : ℤ ↦ ‖P 0 (lp.single 2 n (1 : ℂ))‖ ^ 2) N,
      ← Finset.sum_image (f := fun n : ℤ ↦ ‖P 0 (lp.single 2 n (1 : ℂ))‖ ^ 2)
        (g := fun m : ℕ ↦ (m : ℤ)) (s := Finset.range (2 * N))
        (fun _ _ _ _ h ↦ Nat.cast_injective h)]
    exact sum_norm_proj_single_le (hP_sa 0) (hP_idem 0) ⟨hW_fd, hW_fin⟩ _
  linarith

/-- For every coupling $\lambda \in \mathbb{R}$ and every irrational frequency $\alpha$,
the deterministic Almost Mathieu spectrum $\Sigma_{\lambda, \alpha}$ is a perfect set. -/
theorem almostMathieuSpectrum_perfect (lam : ℝ) {α : ℝ} (hα : Irrational α) :
    Perfect (almostMathieuSpectrum lam α) := by
  rw [almostMathieuSpectrum_def]
  exact qpSchrodingerSpectrum_perfect
    (isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) hα

/-- For every coupling $\lambda \in \mathbb{R}$ and every irrational frequency $\alpha$,
the Almost Mathieu spectrum $\Sigma_{\lambda, \alpha}$ is nonempty, compact, and perfect. -/
theorem almostMathieuSpectrum_nonempty_isCompact_perfect (lam : ℝ) {α : ℝ} (hα : Irrational α) :
    (almostMathieuSpectrum lam α).Nonempty ∧ IsCompact (almostMathieuSpectrum lam α) ∧
      Perfect (almostMathieuSpectrum lam α) :=
  ⟨by rw [almostMathieuSpectrum_def]; exact nonempty_qpSchrodingerSpectrum α _,
    by rw [almostMathieuSpectrum_def]; exact isCompact_qpSchrodingerSpectrum α _,
    almostMathieuSpectrum_perfect lam hα⟩

/-- For any coupling $\lambda \in \mathbb{R}$ and irrational frequency $\alpha$, if
$\Sigma_{\lambda, \alpha}$ has empty interior, then it is a Cantor set. -/
theorem almostMathieuSpectrum_isCantorSet_of_interior_empty {lam α : ℝ} (hα : Irrational α)
    (hint : interior (almostMathieuSpectrum lam α) = ∅) :
    IsCantorSet (almostMathieuSpectrum lam α) := by
  rw [isCantorSet_iff_perfect_interior_empty]
  obtain ⟨hne, hcomp, hperf⟩ := almostMathieuSpectrum_nonempty_isCompact_perfect lam hα
  exact ⟨hne, hcomp, hperf, hint⟩

/-! ### 3. Non-Degenerate Concrete Witnesses -/

/-- At $\lambda = 0$ and $\alpha = \sqrt{2}$, the Almost Mathieu spectrum is perfect. -/
example : Perfect (almostMathieuSpectrum 0 (Real.sqrt 2)) :=
  almostMathieuSpectrum_perfect 0 irrational_sqrt_two

/-- At $\lambda = 1/2$ and $\alpha = \sqrt{2}$, the Almost Mathieu spectrum is nonempty, compact,
and perfect. -/
example :
    (almostMathieuSpectrum (1 / 2) (Real.sqrt 2)).Nonempty ∧
      IsCompact (almostMathieuSpectrum (1 / 2) (Real.sqrt 2)) ∧
      Perfect (almostMathieuSpectrum (1 / 2) (Real.sqrt 2)) :=
  almostMathieuSpectrum_nonempty_isCompact_perfect (1 / 2) irrational_sqrt_two

/-- Positive characterization witness: the classical ternary Cantor set `cantorSet` has empty
interior. -/
theorem interior_cantorSet_eq_empty : interior (cantorSet : Set ℝ) = ∅ :=
  (isCantorSet_iff_perfect_interior_empty.mp isCantorSet_cantorSet).2.2.2

/-- Sharpness witness: at $\lambda = 0$ and $\alpha = \sqrt{2}$, the spectrum is perfect
yet has nonempty interior, so `interior K = ∅` cannot be omitted from
`almostMathieuSpectrum_isCantorSet_of_interior_empty`. -/
theorem not_interior_empty_almostMathieuSpectrum_zero :
    interior (almostMathieuSpectrum 0 (Real.sqrt 2)) ≠ ∅ := fun hint ↦
  not_isCantorSet_almostMathieuSpectrum_zero (Real.sqrt 2)
    (almostMathieuSpectrum_isCantorSet_of_interior_empty irrational_sqrt_two hint)

end PaperLib.Dynamics.AvilaHochmanCore
