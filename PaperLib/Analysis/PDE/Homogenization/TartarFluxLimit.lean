/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.PDE.Homogenization.DifferenceOperators
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.Analysis.PDE.Homogenization.DiscreteFluxDivergence
import PaperLib.Analysis.PDE.Homogenization.LipschitzDiscreteCompactness
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Tartar Oscillating-Test-Function Flux Identification

Dimension-general ($d \ge 1$) Tartar oscillating-test-function flux identification $p = A_0 \nabla
u_*$ almost everywhere and weak homogenized Dirichlet solvability on bounded Lipschitz domains from
divergence-free corrector fluxes and bounded approximate corrector potentials.

## Main results

* `PaperLib.EllipticHomogenization.tartar_flux_identification_of_correctors`: Tartar flux
  identification $p = A_0 \nabla u_*$ a.e. and weak homogenized Dirichlet solvability from
  approximate correctors.

## References

* S. M. Kozlov, *Averaging of difference schemes*, Math. USSR-Sb. 57(2), 351--369, 1987.
* A. Piatnitski and E. Remy, *Homogenization of elliptic difference operators*, SIAM J. Math.
  Anal. 33(1), 53--83, 2001.
* L. Tartar, *The General Theory of Homogenization*, Springer, 2009.

All results are proved under standard Lean axioms.
-/

public section

open EllipticHomogenization

namespace PaperLib.EllipticHomogenization

noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

section LocalHelpers

variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

private lemma dist_gridPoint_meshIndex_le {ε : ℝ} (hε : 0 < ε) (x : ℝᵈ) :
    dist (gridPoint ε (meshIndex ε x)) x ≤ Real.sqrt d * ε := by
  have hcell : x ∈ gridCell ε (meshIndex ε x) := (mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  refine (Finset.sum_le_sum (g := fun _ ↦ ε ^ 2) fun r _ ↦ ?_).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul])
  rcases (mem_gridCell.mp hcell) r with ⟨h1, h2⟩
  simp only [PiLp.sub_apply, gridPoint_apply, Real.norm_eq_abs, sq_abs]; nlinarith [h1, h2]

private lemma norm_gridPoint_le_closure {Q : Set ℝᵈ} {R : ℝ} (hR : Q ⊆ Metric.closedBall 0 R)
    {Λ : Finset ℤᵈ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℤᵈ} (hk : k ∈ discreteClosure Q Λ ε) :
    ‖gridPoint ε k‖ ≤ max R 0 + ∑ z ∈ Λ, ‖gridPoint 1 z‖ := by
  rcases hk with hkQ | ⟨⟨y, hyQ, z, hzΛ, rfl⟩, -⟩
  · exact ((mem_closedBall_zero_iff.mp (hR hkQ)).trans (le_max_left R 0)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  · have hz : ‖gridPoint ε z‖ ≤ ∑ w ∈ Λ, ‖gridPoint 1 w‖ := by
      rw [show gridPoint ε z = ε • gridPoint 1 z by ext r; simp, norm_smul, Real.norm_eq_abs,
        abs_of_pos hε]
      exact (mul_le_of_le_one_left (norm_nonneg _) hε1).trans
        (Finset.single_le_sum (fun w _ ↦ norm_nonneg (gridPoint 1 w)) hzΛ)
    rw [gridPoint_add]
    exact (norm_add_le _ _).trans
      (add_le_add ((mem_closedBall_zero_iff.mp (hR hyQ)).trans (le_max_left R 0)) hz)

private lemma scaled_sum_abs_mul_le {ι : Type*} (S : Finset ι) {w : ℝ} (hw : 0 ≤ w)
    (a b : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A) (ha : w * ∑ i ∈ S, (a i) ^ 2 ≤ A)
    (hb : w * ∑ i ∈ S, (b i) ^ 2 ≤ B) :
    w * ∑ i ∈ S, |a i| * |b i| ≤ Real.sqrt A * Real.sqrt B := by
  have hnn : 0 ≤ w * ∑ i ∈ S, |a i| * |b i| :=
    mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ |a i|) (fun i ↦ |b i|)
  simp_rw [sq_abs] at hcs
  have hsq : (w * ∑ i ∈ S, |a i| * |b i|) ^ 2 ≤ A * B :=
    ((by ring : (w * ∑ i ∈ S, |a i| * |b i|) ^ 2 = w ^ 2 * (∑ i ∈ S, |a i| * |b i|) ^ 2).trans_le
      ((mul_le_mul_of_nonneg_left hcs (sq_nonneg w)).trans_eq (by ring))).trans
        (mul_le_mul ha hb (mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hA)
  rw [← Real.sqrt_sq hnn]; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul hA B)

private lemma abs_sum₂_mul_le {ι κ : Type*} (S : Finset ι) (T : Finset κ) (a b c : ι → κ → ℝ)
    {M : ℝ} (hM : ∀ i ∈ S, ∀ j ∈ T, |c i j| ≤ M) :
    |∑ i ∈ S, ∑ j ∈ T, a i j * b i j * c i j| ≤ M * ∑ i ∈ S, ∑ j ∈ T, |a i j| * |b i j| :=
  calc _ ≤ ∑ i ∈ S, ∑ j ∈ T, |a i j| * |b i j| * M :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i hi ↦
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j hj ↦ by
            rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hM i hi j hj)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = M * ∑ i ∈ S, ∑ j ∈ T, |a i j| * |b i j| := by simp_rw [← Finset.sum_mul]; ring

private lemma mul_lt_of_div_two_add_one {δ K x : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hx : x ≤ δ / (2 * (K + 1)) * K) : x < δ := by
  have h1 : δ / (2 * (K + 1)) * K < δ / (2 * (K + 1)) * (K + 1) :=
    mul_lt_mul_of_pos_left (lt_add_one K) (div_pos hδ (by positivity))
  have h2 : δ / (2 * (K + 1)) * (K + 1) = δ / 2 := by
    field_simp [(show (0 : ℝ) < K + 1 by positivity).ne']
  linarith

private lemma discrete_sum_eq_setIntegral_meshExtend {Q : Set ℝᵈ} (hQm : MeasurableSet Q)
    {ε : ℝ} (hε : 0 < ε) (T : Finset ℤᵈ) {u v : ℤᵈ → ℝ} (huT : ∀ k ∉ T, u k = 0)
    (huQ : ∀ x ∉ Q, meshExtend ε u x = 0) :
    ε ^ d * ∑ k ∈ T, v k * u k = ∫ x in Q, meshExtend ε v x * meshExtend ε u x := by
  have hfull : ∫ x, meshExtend ε v x * meshExtend ε u x = ε ^ d * ∑ k ∈ T, v k * u k := by
    simpa only [mul_comm] using integral_meshExtend_mul hε (u := u) (v := v) huT
  rw [← hfull, ← integral_indicator hQm]
  exact congr_arg (integral volume) (funext fun x ↦ by by_cases hx : x ∈ Q <;> simp [hx, huQ])

private lemma setIntegral_mul_eq_inner' {Q : Set ℝᵈ} {f g : ℝᵈ → ℝ}
    (hf : MemLp f 2 (volume.restrict Q)) (hg : MemLp g 2 (volume.restrict Q)) :
    ∫ x in Q, f x * g x = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
  rw [L2.inner_def]; exact integral_congr_ae ((hf.coeFn_toLp.and hg.coeFn_toLp).mono
    fun x ⟨hfx, hgx⟩ ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm])

private lemma abs_setIntegral_sub_mul_le {Q : Set ℝᵈ} {f₁ f₂ g : ℝᵈ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict Q)) (hf₂ : MemLp f₂ 2 (volume.restrict Q))
    (hg : MemLp g 2 (volume.restrict Q)) :
    |(∫ x in Q, f₁ x * g x) - (∫ x in Q, f₂ x * g x)| ≤
      (eLpNorm (fun x ↦ f₁ x - f₂ x) 2 (volume.restrict Q)).toReal *
        (eLpNorm g 2 (volume.restrict Q)).toReal := by
  have heq : hf₁.toLp f₁ - hf₂.toLp f₂ = (hf₁.sub hf₂).toLp (f₁ - f₂) := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub (hf₁.toLp f₁) (hf₂.toLp f₂), hf₁.coeFn_toLp, hf₂.coeFn_toLp,
      (hf₁.sub hf₂).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
  rw [setIntegral_mul_eq_inner' hf₁ hg, setIntegral_mul_eq_inner' hf₂ hg, ← inner_sub_left, heq]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [Lp.norm_toLp, Lp.norm_toLp]; rfl)

private lemma eLpNorm_mul_le_of_bdd {μ : Measure ℝᵈ} {f g : ℝᵈ → ℝ}
    (hfg : AEStronglyMeasurable (fun x ↦ f x * g x) μ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x, |g x| ≤ M) : eLpNorm (fun x ↦ f x * g x) 2 μ ≤
      ENNReal.ofReal M * eLpNorm f 2 μ := by
  have hsm := eLpNorm_const_smul M f 2 μ; rw [Real.eNorm_eq_ofReal hM] at hsm; rw [← hsm]
  exact eLpNorm_mono hfg fun x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)

private lemma memLp_mul_of_bdd {μ : Measure ℝᵈ} {f g : ℝᵈ → ℝ} (hf : MemLp f 2 μ)
    (hg : Continuous g) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, |g x| ≤ M) :
    MemLp (fun x ↦ f x * g x) 2 μ :=
  (hf.const_mul M).mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _))

private lemma eventually_eLpNorm_le_of_tendsto {α : Type*} {l : Filter α} {Q : Set ℝᵈ}
    {ε : α → ℝ} {f : Lp ℝ 2 (volume.restrict Q)} {f_fam : α → ℤᵈ → ℝ}
    (hf : Tendsto (fun a ↦ eLpNorm (fun x ↦ meshExtend (ε a) (f_fam a) x - f x) 2
      (volume.restrict Q)) l (𝓝 0)) :
    ∀ᶠ a in l, eLpNorm (meshExtend (ε a) (f_fam a)) 2 (volume.restrict Q) ≤
      ENNReal.ofReal (1 + ‖f‖) := by
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hf) 1 one_pos] with a h1
  rw [show meshExtend (ε a) (f_fam a) = (fun x ↦ meshExtend (ε a) (f_fam a) x - f x) + f by
    ext x; simp]
  refine (eLpNorm_add_le one_le_two).trans ?_
  rw [ENNReal.ofReal_add zero_le_one (norm_nonneg f), ENNReal.ofReal_one,
    ← ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_lt_top.ne, ← Lp.norm_def]
  exact add_le_add h1 le_rfl

private lemma sum_flux_swap {Λ : Finset ℤᵈ} {A : ℤᵈ → Matrix Λ Λ ℝ} {ε : ℝ} {u : ℤᵈ → ℝ}
    (dψ : Fin d → ℤᵈ → ℝ) (k : ℤᵈ) :
    (∑ r : Fin d, discreteFluxVec ε Λ A u k r * dψ r k) =
      ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp ε j.1 u k *
        ∑ r : Fin d, (i.1 r : ℝ) * dψ r k := by
  simp_rw [discreteFluxVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma exists_discrete_sum_eq_setIntegral {Q : Set ℝᵈ} (hQo : IsOpen Q)
    (hQb : Bornology.IsBounded Q) {g : ℝᵈ → ℝ} (hg_cs : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ Q) :
    ∃ δ > 0, ∀ {ε : ℝ} (hε : 0 < ε), Real.sqrt d * ε < δ →
      (∀ x ∉ Q, meshExtend ε (fun k ↦ g (gridPoint ε k)) x = 0) ∧
      ∀ (h : ℤᵈ → ℝ) (T : Finset ℤᵈ), discreteGridFinset Q hQb hε ⊆ T →
        ε ^ d * ∑ k ∈ T, h k * g (gridPoint ε k) =
          ∫ x in Q, meshExtend ε h x * meshExtend ε (fun k ↦ g (gridPoint ε k)) x := by
  obtain ⟨δ, hδ, hthick⟩ := hg_cs.isCompact.exists_thickening_subset_open hQo hg_sub
  refine ⟨δ, hδ, fun {ε} hε hεδ ↦ ?_⟩
  have hzc : ∀ x ∉ Q, meshExtend ε (fun k ↦ g (gridPoint ε k)) x = 0 := fun x hxQ ↦ by
    rw [meshExtend_def]
    refine image_eq_zero_of_notMem_tsupport fun hk ↦ hxQ (hthick (Metric.mem_thickening_iff.mpr
      ⟨_, hk, by rw [dist_comm]; exact (dist_gridPoint_meshIndex_le hε x).trans_lt hεδ⟩))
  exact ⟨hzc, fun h T hST ↦ discrete_sum_eq_setIntegral_meshExtend hQo.measurableSet hε T
    (fun k hkT ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
      hkT (hST (mem_discreteGridFinset.mpr (hg_sub hm)))) hzc⟩

private lemma partialTest_props {Q : Set ℝᵈ} {hQo : IsOpen Q} (ψ : 𝓓(⟨Q, hQo⟩, ℝ)) (r : Fin d) :
    let dψ : ℝᵈ → ℝ := fun x ↦ fderiv ℝ (ψ : ℝᵈ → ℝ) x (EuclideanSpace.single r 1)
    Continuous dψ ∧ HasCompactSupport dψ ∧ tsupport dψ ⊆ Q := by
  refine ⟨(ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const,
    HasCompactSupport.intro ψ.hasCompactSupport.isCompact fun x hx ↦ by
      simp [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq],
    (closure_minimal (fun x hx ↦ by
      by_contra h; exact hx (by simp [(notMem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]))
      (isClosed_tsupport _)).trans ψ.tsupport_subset⟩

end LocalHelpers

section TartarHelpers

variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

private def mulCoordTest {Q : Set ℝᵈ} (hQ : IsOpen Q) (φ : 𝓓(⟨Q, hQ⟩, ℝ)) (s : Fin d) :
    𝓓(⟨Q, hQ⟩, ℝ) :=
  TestFunction.mk (fun x ↦ φ x * x s)
    (φ.contDiff.mul (EuclideanSpace.proj s : ℝᵈ →L[ℝ] ℝ).contDiff) φ.hasCompactSupport.mul_right
    ((tsupport_mul_subset_left (f := (φ : ℝᵈ → ℝ)) (g := fun x ↦ x s)).trans φ.tsupport_subset)

private lemma fderiv_mulCoordTest {Q : Set ℝᵈ} (hQ : IsOpen Q) (φ : 𝓓(⟨Q, hQ⟩, ℝ)) (s r : Fin d)
    (x : ℝᵈ) : fderiv ℝ (mulCoordTest hQ φ s : ℝᵈ → ℝ) x (EuclideanSpace.single r 1) =
      φ x * (if s = r then (1 : ℝ) else 0) +
        x s * fderiv ℝ (φ : ℝᵈ → ℝ) x (EuclideanSpace.single r 1) := by
  have h1 := ((φ.contDiff.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : ℝᵈ ↦ y s) (EuclideanSpace.proj s : ℝᵈ →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj s : ℝᵈ →L[ℝ] ℝ).hasFDerivAt
  change fderiv ℝ ((φ : ℝᵈ → ℝ) * fun y ↦ y s) x (EuclideanSpace.single r 1) = _
  rw [(h1.mul h2).fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change φ x * EuclideanSpace.single r (1 : ℝ) s +
      x s * fderiv ℝ (φ : ℝᵈ → ℝ) x (EuclideanSpace.single r 1) = _
  simp [EuclideanSpace.single]

private lemma tendsto_tartar_oscillating {Q : Set ℝᵈ} (hQ : IsBoundedLipschitzDomain Q)
    {Λ : Finset ℤᵈ} (hΛs : IsSymmetricStencil Λ) {A : ℤᵈ → Matrix Λ Λ ℝ} {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hAbd : ∀ k (i j : Λ), |A k i j| ≤ c₁) {Φ : Fin d → ℕ → ℤᵈ → ℝ} {M_Φ : Fin d → ℕ → ℝ}
    (hΦ : ∀ s m k, |Φ s m k| ≤ M_Φ s m) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hεl : Tendsto ε atTop (𝓝 0)) {f : Lp ℝ 2 (volume.restrict Q)} {f_n u_n : ℕ → ℤᵈ → ℝ}
    (hfc : Tendsto (fun n ↦ eLpNorm (fun x ↦ meshExtend (ε n) (f_n n) x - f x) 2
      (volume.restrict Q)) atTop (𝓝 0)) (hus : ∀ n, IsSupportedOnGrid Q (ε n) (u_n n))
    (hue : ∀ n, ∀ k ∈ discreteGrid Q (ε n), discreteDivOp (ε n) Λ A (u_n n) k = f_n n k)
    {M_H : ℝ} (hM : 0 ≤ M_H) (hH : ∀ n, discreteH10NormSq Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1
      (ε n) (hε n) (u_n n) ≤ M_H ^ 2) {p : Fin d → Lp ℝ 2 (volume.restrict Q)}
    (hpw : ∀ (r : Fin d) (g : ℝᵈ → ℝ), MemLp g 2 (volume.restrict Q) → Tendsto (fun n ↦
      ∫ x in Q, meshExtend (ε n) (fun k ↦ discreteFluxVec (ε n) Λ A (u_n n) k r) x * g x)
      atTop (𝓝 (∫ x in Q, p r x * g x))) (s : Fin d) (m : ℕ) (φ : 𝓓(⟨Q, hQ.isOpen⟩, ℝ)) :
    Tendsto (fun n ↦ (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ
      (isBoundedLipschitzDomain_iff.mp hQ).1 (hε n),
        ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp (ε n) j.1 (u_n n) k *
          (φ (gridPoint (ε n) k) * ((i.1 s : ℝ) + (Φ s m (k + i.1) - Φ s m k))))
      atTop (𝓝 (∫ x in Q, p s x * φ x)) := by
  have hQb := (isBoundedLipschitzDomain_iff.mp hQ).1; let φs := mulCoordTest hQ.isOpen φ s
  let dφ : Fin d → ℝᵈ → ℝ := fun r x ↦ fderiv ℝ (φ : ℝᵈ → ℝ) x (EuclideanSpace.single r 1)
  have hlhs_main := tendsto_discrete_forcing hQ.isOpen hQb hε hεl hfc φs
  have hlhs_rem : Tendsto (fun n ↦ ε n * ((ε n) ^ d * ∑ k ∈ discreteGridFinset Q hQb (hε n),
      f_n n k * (φ (gridPoint (ε n) k) * Φ s m k))) atTop (𝓝 0) := by
    obtain ⟨M_φ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    obtain ⟨δ, hδ, hsum_eq⟩ := exists_discrete_sum_eq_setIntegral hQ.isOpen hQb
      φ.hasCompactSupport φ.tsupport_subset
    let M_p := max M_φ 0 * max (M_Φ s m) 0
    let V_Q : ℝ≥0∞ := volume.restrict Q Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹
    have hVf : V_Q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (by simp [hQb.measure_lt_top.ne])
    refine squeeze_zero_norm' ?_
      (by simpa only [zero_mul] using hεl.mul_const ((1 + ‖f‖) * (V_Q.toReal * M_p)))
    filter_upwards [eventually_eLpNorm_le_of_tendsto hfc,
      (tendsto_order.mp (by simpa using hεl.const_mul (Real.sqrt d))).2 δ hδ] with n hnb hns
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hε n)]
    have hint_eq : (ε n) ^ d * ∑ k ∈ discreteGridFinset Q hQb (hε n),
        f_n n k * (φ (gridPoint (ε n) k) * Φ s m k) =
        ∫ x in Q, meshExtend (ε n) (f_n n) x *
          meshExtend (ε n) (fun k ↦ φ (gridPoint (ε n) k) * Φ s m k) x :=
      discrete_sum_eq_setIntegral_meshExtend hQ.isOpen.measurableSet (hε n)
        (discreteGridFinset Q hQb (hε n))
        (fun k hk ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦
            hk (mem_discreteGridFinset.mpr (φ.tsupport_subset hm)), zero_mul])
        fun x hxQ ↦ by
          have h0 : φ (gridPoint (ε n) (meshIndex (ε n) x)) = 0 := by
            simpa [meshExtend_def] using (hsum_eq (hε n) hns).1 x hxQ
          simp [meshExtend_def, h0]
    have hgn_bd : eLpNorm (meshExtend (ε n) (fun k ↦ φ (gridPoint (ε n) k) * Φ s m k)) 2
        (volume.restrict Q) ≤ V_Q * ENNReal.ofReal M_p :=
      eLpNorm_le_of_ae_bound (measurable_meshExtend _ _).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [meshExtend_def, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hMφ _).trans (le_max_left _ _)) ((hΦ s m _).trans (le_max_left _ _))
            (abs_nonneg _) (le_max_right _ _))
    have hsub := abs_setIntegral_sub_mul_le (memLp_meshExtend_bdd hQb hQ.isOpen.measurableSet (hε n)
      (f_n n)) (MemLp.zero) (memLp_meshExtend_bdd hQb hQ.isOpen.measurableSet (hε n)
        (fun k ↦ φ (gridPoint (ε n) k) * Φ s m k))
    simp only [Pi.zero_apply, zero_mul, integral_zero, sub_zero] at hsub
    refine mul_le_mul_of_nonneg_left (hint_eq ▸ hsub.trans (mul_le_mul
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hnb).trans_eq
        (ENNReal.toReal_ofReal (by positivity)))
      ((ENNReal.toReal_mono (ENNReal.mul_ne_top hVf ENNReal.ofReal_ne_top) hgn_bd).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]))
      ENNReal.toReal_nonneg (by positivity))) (hε n).le
  let g_B : Fin d → ℝᵈ → ℝ := fun r x ↦ x s * dφ r x
  have hB_main : Tendsto (fun n ↦ ∑ r : Fin d, (ε n) ^ d *
      ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
        discreteFluxVec (ε n) Λ A (u_n n) k r * g_B r (gridPoint (ε n) k))
      atTop (𝓝 (∑ r : Fin d, ∫ x in Q, p r x * g_B r x)) := by
    refine tendsto_finsetSum Finset.univ fun r _ ↦ ?_
    obtain ⟨hdc, hdcs, hdsub⟩ := partialTest_props φ r
    have hc : Continuous (g_B r) := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) s).mul hdc
    exact tendsto_discrete_sum_of_weak hQ.isOpen hQb hc hdcs.mul_left
      ((tsupport_mul_subset_right (f := fun x : ℝᵈ ↦ x s) (g := dφ r)).trans hdsub) hε hεl
      (fun n k hk ↦ mem_discreteClosureFinset.mpr (Or.inl (mem_discreteGridFinset.mp hk)))
      (by positivity) (Eventually.of_forall fun n ↦
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (eLpNorm_discreteFluxVec_le hQb hΛs hc₁ hAbd (hε n) (hus n) hM (hH n) r))
      (hpw r (g_B r) ((hc.memLp_of_hasCompactSupport hdcs.mul_left).restrict Q))
  let w_n : ℕ → ℤᵈ → ℝ := fun n k ↦ gridPoint (ε n) k s + ε n * Φ s m k
  let err_B : ℕ → Λ → ℤᵈ → ℝ := fun n i k ↦
    latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k * w_n n (k + i.1) -
      (∑ r : Fin d, (i.1 r : ℝ) * dφ r (gridPoint (ε n) k)) * gridPoint (ε n) k s
  have hB_err : Tendsto (fun n ↦ (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
      ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp (ε n) j.1 (u_n n) k * err_B n i k)
      atTop (𝓝 0) := by
    obtain ⟨M_g, hMg, hDg⟩ := (latticeDiffOp_test_taylor φ Λ).1
    obtain ⟨R₀, hR₀⟩ := hQb.subset_closedBall (0 : ℝᵈ)
    let R_cl := max R₀ 0 + (∑ z ∈ Λ, ‖gridPoint 1 z‖) + 1
    let C_w := (∑ z ∈ Λ, |(z s : ℝ)|) + max (M_Φ s m) 0 + 1
    have hRcl : 0 < R_cl := by positivity
    have hCw : 0 < C_w := by positivity
    refine tendsto_zero_of_err_H10 hQb hc₁ hAbd hε hεl hM hH fun η hη ↦ ?_
    obtain ⟨δ_t, hδt, hdt⟩ := (latticeDiffOp_test_taylor φ Λ).2 (η / (2 * R_cl)) (by positivity)
    filter_upwards [(tendsto_order.mp hεl).2 (min (min δ_t 1) (η / (2 * (M_g + 1) * C_w)))
      (lt_min (lt_min hδt one_pos) (by positivity))] with n hn i k hkT
    have hks : |gridPoint (ε n) k s| ≤ R_cl :=
      ((show |gridPoint (ε n) k s| ≤ ‖gridPoint (ε n) k‖ by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gridPoint (ε n) k) s).trans
        (norm_gridPoint_le_closure hR₀ (hε n)
          (hn.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
          (mem_discreteClosureFinset.mp hkT))).trans (by dsimp [R_cl]; linarith)
    have hwd : |w_n n (k + i.1) - gridPoint (ε n) k s| ≤ ε n * C_w := by
      rw [show w_n n (k + i.1) - gridPoint (ε n) k s = ε n * ((i.1 s : ℝ) + Φ s m (k + i.1)) by
        dsimp only [w_n]; simp [gridPoint_add]; ring, abs_mul, abs_of_pos (hε n)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (hε n).le
      have h1 := Finset.single_le_sum (fun z _ ↦ abs_nonneg (z s : ℝ)) i.2
      have h2 := (hΦ s m (k + i.1)).trans (le_max_left (M_Φ s m) 0); dsimp only [C_w]; linarith
    rw [show err_B n i k = latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k *
        (w_n n (k + i.1) - gridPoint (ε n) k s) +
        (latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k -
          ∑ r : Fin d, (i.1 r : ℝ) * dφ r (gridPoint (ε n) k)) * gridPoint (ε n) k s by
      dsimp only [err_B]; ring]
    have h1 : |latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k *
        (w_n n (k + i.1) - gridPoint (ε n) k s)| ≤ η / 2 := by
      rw [abs_mul]; exact (mul_le_mul ((hDg (hε n) i k).trans (le_add_of_nonneg_right zero_le_one))
        (hwd.trans (mul_le_mul_of_nonneg_right (hn.trans_le (min_le_right _ _)).le hCw.le))
        (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [(show (0 : ℝ) < M_g + 1 by positivity).ne', hCw.ne'])
    have h2 : |(latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k -
        ∑ r : Fin d, (i.1 r : ℝ) * dφ r (gridPoint (ε n) k)) * gridPoint (ε n) k s| ≤ η / 2 := by
      rw [abs_mul]; exact (mul_le_mul (hdt (hε n) (hn.trans_le ((min_le_left _ _).trans
        (min_le_left _ _))) i k) hks (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hRcl.ne'])
    exact (abs_add_le _ _).trans (by linarith)
  have hdiv_split : ∫ x in Q, f x * φs x =
      (∫ x in Q, p s x * φ x) + ∑ r : Fin d, ∫ x in Q, p r x * g_B r x := by
    rw [← limit_flux_weak_div_eq hQ hΛs hc₁ hAbd hε hεl hfc hus hue hM hH hpw φs]
    have hterm : ∀ r : Fin d, ∫ x in Q, p r x *
        fderiv ℝ (φs : ℝᵈ → ℝ) x (EuclideanSpace.single r 1) =
        (if s = r then ∫ x in Q, p r x * φ x else 0) + (∫ x in Q, p r x * g_B r x) := fun r ↦ by
      obtain ⟨hdc, hdcs, -⟩ := partialTest_props φ r
      have hi2 : Integrable (fun x ↦ p r x * g_B r x) (volume.restrict Q) :=
        (Lp.memLp (p r)).integrable_mul
          ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) s).mul
            hdc).memLp_of_hasCompactSupport (p := 2) hdcs.mul_left).restrict Q)
      by_cases hsr : s = r
      · subst hsr
        have hi1 : Integrable (fun x ↦ p s x * φ x) (volume.restrict Q) :=
          (Lp.memLp (p s)).integrable_mul
            ((φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).restrict Q)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← integral_add hi1 hi2]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [φs]; rw [fderiv_mulCoordTest hQ.isOpen φ s s x]
          simp only [↓reduceIte, mul_one]; dsimp only [g_B, dφ]; ring)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsr, zero_add]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [φs]; rw [fderiv_mulCoordTest hQ.isOpen φ s r x]
          simp only [hsr, ↓reduceIte, mul_zero, zero_add]; rfl)
    simp_rw [hterm, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single s (fun r _ hrs ↦ by simp [Ne.symm hrs])
      (fun hs ↦ absurd (Finset.mem_univ s) hs)]; simp
  have hcomb : Tendsto (fun n ↦
      ((ε n) ^ d * ∑ k ∈ discreteGridFinset Q hQb (hε n), f_n n k * φs (gridPoint (ε n) k) +
        ε n * ((ε n) ^ d * ∑ k ∈ discreteGridFinset Q hQb (hε n),
          f_n n k * (φ (gridPoint (ε n) k) * Φ s m k))) -
      ((∑ r : Fin d, (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
          discreteFluxVec (ε n) Λ A (u_n n) k r * g_B r (gridPoint (ε n) k)) +
        (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
          ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp (ε n) j.1 (u_n n) k * err_B n i k))
      atTop (𝓝 (∫ x in Q, p s x * φ x)) := by
    simpa only [add_zero, hdiv_split, add_sub_cancel_right] using
      (hlhs_main.add hlhs_rem).sub (hB_main.add hB_err)
  refine hcomb.congr fun n ↦ ?_
  let v_n : ℤᵈ → ℝ := fun k ↦ φ (gridPoint (ε n) k) * w_n n k
  have hvs : IsSupportedOnGrid Q (ε n) v_n := fun k hk ↦ by
    dsimp only [v_n]
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hk (φ.tsupport_subset hm), zero_mul]
  have hlhs_eq : (ε n) ^ d * ∑ k ∈ discreteGridFinset Q hQb (hε n), f_n n k * φs (gridPoint (ε n) k)
      + ε n * ((ε n) ^ d * ∑ k ∈ discreteGridFinset Q hQb (hε n),
        f_n n k * (φ (gridPoint (ε n) k) * Φ s m k)) =
      (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n), ∑ i : Λ, ∑ j : Λ,
        A k i j * latticeDiffOp (ε n) j.1 (u_n n) k * latticeDiffOp (ε n) i.1 v_n k := by
    rw [← sum_discreteDivOp_mul_eq hΛs hQb (hε n) A (u_n n) hvs,
      show ∑ k ∈ discreteGridFinset Q hQb (hε n), discreteDivOp (ε n) Λ A (u_n n) k * v_n k =
        ∑ k ∈ discreteGridFinset Q hQb (hε n), f_n n k * v_n k from
        Finset.sum_congr rfl fun k hk ↦ by rw [hue n k (mem_discreteGridFinset.mp hk)],
      mul_left_comm (ε n), ← mul_add]; congr 1; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      change f_n n k * (φ (gridPoint (ε n) k) * gridPoint (ε n) k s) +
          ε n * (f_n n k * (φ (gridPoint (ε n) k) * Φ s m k)) =
        f_n n k * (φ (gridPoint (ε n) k) * (gridPoint (ε n) k s + ε n * Φ s m k)); ring
  have hB_eq : (∑ r : Fin d, (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
        discreteFluxVec (ε n) Λ A (u_n n) k r * g_B r (gridPoint (ε n) k)) +
      (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
        ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp (ε n) j.1 (u_n n) k * err_B n i k =
      (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n), ∑ i : Λ, ∑ j : Λ,
        A k i j * latticeDiffOp (ε n) j.1 (u_n n) k *
          (latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k * w_n n (k + i.1)) := by
    rw [← Finset.mul_sum, ← mul_add]; congr 1; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_flux_swap (fun r y ↦ g_B r (gridPoint (ε n) y)) k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ∑ r : Fin d, (i.1 r : ℝ) * g_B r (gridPoint (ε n) k) =
        (∑ r : Fin d, (i.1 r : ℝ) * dφ r (gridPoint (ε n) k)) * gridPoint (ε n) k s by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [g_B]; ring]
    dsimp only [err_B]; ring
  rw [hlhs_eq, hB_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub, show latticeDiffOp (ε n) i.1 v_n k -
      latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k * w_n n (k + i.1) =
      φ (gridPoint (ε n) k) * ((i.1 s : ℝ) + (Φ s m (k + i.1) - Φ s m k)) by
    have hεne := (hε n).ne'; dsimp only [v_n, w_n, latticeDiffOp_def]
    rw [show gridPoint (ε n) (k + i.1) s = gridPoint (ε n) k s + ε n * (i.1 s : ℝ) by
      rw [gridPoint_add, PiLp.add_apply, gridPoint_apply, gridPoint_apply]]
    field_simp [hεne]; ring]

private lemma tendsto_tartar_corrector [NeZero d] {Q : Set ℝᵈ} (hQ : IsBoundedLipschitzDomain Q)
    {Λ : Finset ℤᵈ} (hΛs : IsSymmetricStencil Λ) {A₀ : Matrix (Fin d) (Fin d) ℝ}
    {q : Fin d → Λ → ℤᵈ → ℝ} (hq_div : ∀ s k, ∑ i : Λ, (q s i (k - i.1) - q s i k) = 0)
    {C_q : ℝ} (hCq : 0 ≤ C_q) (hq_l2 : ∀ s (i : Λ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε),
      ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 hε,
        (q s i k) ^ 2 ≤ C_q)
    (hFw : ∀ (r s : Fin d) (g : ℝᵈ → ℝ), MemLp g 2 (volume.restrict Q) →
      Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (fun k ↦ ∑ i : Λ, (i.1 r : ℝ) * q s i k) x * g x)
        (𝓝[>] 0) (𝓝 (A₀ r s * ∫ x in Q, g x)))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεl : Tendsto ε atTop (𝓝 0)) {u_n : ℕ → ℤᵈ → ℝ}
    (hus : ∀ n, IsSupportedOnGrid Q (ε n) (u_n n)) {M_H : ℝ} (hM : 0 ≤ M_H)
    (hH : ∀ n, discreteH10NormSq Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 (ε n) (hε n) (u_n n) ≤
      M_H ^ 2) {u_star : W1p0 volume ⟨Q, hQ.isOpen⟩ 2}
    (hust : Tendsto (fun n ↦ eLpNorm (fun x ↦ meshExtend (ε n) (u_n n) x -
      W1p.value (u_star : W1p volume ⟨Q, hQ.isOpen⟩ 2) x) 2 (volume.restrict Q)) atTop (𝓝 0))
    (s : Fin d) (φ : 𝓓(⟨Q, hQ.isOpen⟩, ℝ)) :
    Tendsto (fun n ↦ (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ
      (isBoundedLipschitzDomain_iff.mp hQ).1 (hε n),
        ∑ i : Λ, q s i k * (latticeDiffOp (ε n) i.1 (u_n n) k * φ (gridPoint (ε n) k)))
      atTop (𝓝 (-∑ r : Fin d, A₀ r s * ∫ x in Q,
        W1p.value (u_star : W1p volume ⟨Q, hQ.isOpen⟩ 2) x *
          fderiv ℝ (φ : ℝᵈ → ℝ) x (EuclideanSpace.single r 1))) := by
  have hQb := (isBoundedLipschitzDomain_iff.mp hQ).1
  have hεgt : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hεl, Eventually.of_forall hε⟩
  let dφ : Fin d → ℝᵈ → ℝ := fun r x ↦ fderiv ℝ (φ : ℝᵈ → ℝ) x (EuclideanSpace.single r 1)
  have hq_ev : ∀ᶠ n in atTop, ∀ i : Λ,
      (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n), (q s i k) ^ 2 ≤ C_q := by
    rw [eventually_all]; exact fun i ↦ (hεgt.eventually (hq_l2 s i)).mono fun n hn ↦ hn (hε n)
  have hQ_id : ∀ n, (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
      ∑ i : Λ, q s i k * (latticeDiffOp (ε n) i.1 (u_n n) k * φ (gridPoint (ε n) k)) =
      -(ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
        ∑ i : Λ, q s i k * u_n n k * latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k -
      ε n * ((ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
        ∑ i : Λ, q s i k * latticeDiffOp (ε n) i.1 (u_n n) k *
          latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k) := fun n ↦ by
    let S := discreteGridFinset Q hQb (hε n); let T := discreteClosureFinset Q Λ hQb (hε n)
    let v : ℤᵈ → ℝ := fun k ↦ u_n n k * φ (gridPoint (ε n) k)
    have hzero : ∑ k ∈ T, ∑ i : Λ, q s i k * latticeDiffOp (ε n) i.1 v k = 0 := by
      rw [Finset.sum_comm]
      have hts : ∀ i : Λ, ∑ k ∈ T, q s i k * latticeDiffOp (ε n) i.1 v k =
          ∑ k ∈ T, latticeDiffOp (ε n) (-i.1) (q s i) k * v k := fun i ↦
        (sum_latticeDiffOp_neg_mul_eq (S := S) (ε n) i.1 (q s i) v
          (fun k hk ↦ by
            dsimp only [v]; rw [hus n k fun hc ↦ hk (mem_discreteGridFinset.mpr hc), zero_mul])
          (fun _ hk ↦ mem_discreteClosureFinset.mpr (Or.inl (mem_discreteGridFinset.mp hk)))
          fun k hk ↦ mem_discreteClosureFinset.mpr <| by
            by_cases hki : k - i.1 ∈ discreteGrid Q (ε n)
            · exact Or.inl hki
            · exact Or.inr ⟨⟨k, mem_discreteGridFinset.mp hk, -i.1, hΛs i.1 i.2,
                sub_eq_add_neg k i.1⟩, hki⟩).symm
      simp_rw [hts]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Finset.sum_mul, show ∑ i : Λ, latticeDiffOp (ε n) (-i.1) (q s i) k = 0 by
        simp_rw [latticeDiffOp_def, ← sub_eq_add_neg, ← Finset.sum_div, hq_div s k, zero_div],
        zero_mul]
    have hpt : ∀ k i, q s i k * (latticeDiffOp (ε n) i.1 (u_n n) k * φ (gridPoint (ε n) k)) =
        q s i k * latticeDiffOp (ε n) i.1 v k -
        q s i k * u_n n k * latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k -
        ε n * (q s i k * latticeDiffOp (ε n) i.1 (u_n n) k *
          latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k) := fun k i ↦ by
      have hεne := (hε n).ne'; simp only [v, latticeDiffOp_def]; field_simp [hεne]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hzero]; ring
  have hrem1 : Tendsto (fun n ↦ ε n * ((ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
      ∑ i : Λ, q s i k * latticeDiffOp (ε n) i.1 (u_n n) k *
        latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k)) atTop (𝓝 0) := by
    obtain ⟨M_g, hMg, hDg⟩ := (latticeDiffOp_test_taylor φ Λ).1
    refine squeeze_zero_norm' ?_
      (by simpa only [zero_mul] using hεl.mul_const (M_g * (Real.sqrt ((Λ.card : ℝ) * C_q) * M_H)))
    filter_upwards [hq_ev] with n hnq
    let T := discreteClosureFinset Q Λ hQb (hε n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hε n), abs_mul,
      abs_of_nonneg (pow_nonneg (hε n).le d)]
    refine mul_le_mul_of_nonneg_left ?_ (hε n).le
    have htri := abs_sum₂_mul_le T (Finset.univ : Finset Λ)
      (fun k i ↦ q s i k) (fun k i ↦ latticeDiffOp (ε n) i.1 (u_n n) k)
      (fun k i ↦ latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k)
      fun k _ i _ ↦ hDg (hε n) i k
    have hcs := scaled_sum_abs_mul_le (T ×ˢ (Finset.univ : Finset Λ)) (pow_nonneg (hε n).le d)
      (fun p ↦ q s p.2 p.1) (fun p ↦ latticeDiffOp (ε n) p.2.1 (u_n n) p.1)
      (mul_nonneg (Nat.cast_nonneg _) hCq) (by
        rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
        exact (Finset.sum_le_sum fun i _ ↦ hnq i).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]))
      (by simpa only [Finset.sum_product, discreteH10NormSq_def] using hH n)
    rw [Finset.sum_product, Real.sqrt_sq hM] at hcs
    exact (mul_le_mul_of_nonneg_left htri (pow_nonneg (hε n).le d)).trans <|
      (by ring : (ε n) ^ d * (M_g * _) = M_g * ((ε n) ^ d * _)).trans_le
        (mul_le_mul_of_nonneg_left hcs hMg)
  obtain ⟨C_L, ε₀, hCL, hε₀, hL2⟩ :=
    exists_discreteL2NormSq_le_mul_setIntegral_of_isBoundedLipschitzDomain hQ
  let u₀_val : Lp ℝ 2 (volume.restrict Q) := W1p.value (u_star : W1p volume ⟨Q, hQ.isOpen⟩ 2)
  have hu_l2 : ∀ᶠ n in atTop,
      discreteL2NormSq Q hQb (ε n) (hε n) (u_n n) ≤ C_L * (1 + ‖u₀_val‖) ^ 2 := by
    filter_upwards [eventually_eLpNorm_le_of_tendsto (f := u₀_val) hust,
      (tendsto_order.mp hεl).2 ε₀ hε₀] with n hnb hnε
    exact discreteL2NormSq_le_of_eLpNorm hQ hCL.le hL2 (hε n) hnε (by positivity) hnb
  let err_φ : ℕ → Λ → ℤᵈ → ℝ := fun n i k ↦
    latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k -
      ∑ r : Fin d, (i.1 r : ℝ) * dφ r (gridPoint (ε n) k)
  have hrem2 : Tendsto (fun n ↦ (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
      ∑ i : Λ, q s i k * u_n n k * err_φ n i k) atTop (𝓝 0) := by
    let M_u := Real.sqrt C_L * (1 + ‖u₀_val‖); let K₂ := (Λ.card : ℝ) * Real.sqrt C_q * M_u
    have hMu : 0 ≤ M_u := by positivity
    rw [Metric.tendsto_nhds]; intro δ hδ
    let η := δ / (2 * (K₂ + 1)); have hη : 0 < η := div_pos hδ (by positivity)
    obtain ⟨δ_t, hδt, hdt⟩ := (latticeDiffOp_test_taylor φ Λ).2 η hη
    filter_upwards [hq_ev, hu_l2, (tendsto_order.mp hεl).2 δ_t hδt] with n hnq hnu hndt
    let T := discreteClosureFinset Q Λ hQb (hε n)
    have huT : (ε n) ^ d * ∑ k ∈ T, (u_n n k) ^ 2 ≤ M_u ^ 2 := by
      rw [show ∑ k ∈ T, (u_n n k) ^ 2 = ∑ k ∈ discreteGridFinset Q hQb (hε n), (u_n n k) ^ 2 from
        (Finset.sum_subset (fun _ hk ↦ mem_discreteClosureFinset.mpr
          (Or.inl (mem_discreteGridFinset.mp hk))) fun k _ hk ↦ by
            rw [hus n k fun hc ↦ hk (mem_discreteGridFinset.mpr hc), zero_pow two_ne_zero]).symm,
        ← discreteL2NormSq_def]
      exact hnu.trans_eq (by dsimp only [M_u]; rw [mul_pow, Real.sq_sqrt hCL.le])
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hε n).le d)]
    have h1 : |∑ k ∈ T, ∑ i : Λ, q s i k * u_n n k * err_φ n i k| ≤
        η * ∑ i : Λ, ∑ k ∈ T, |q s i k| * |u_n n k| := by
      rw [Finset.sum_comm (s := T)]
      exact abs_sum₂_mul_le Finset.univ T (fun i k ↦ q s i k) (fun _ k ↦ u_n n k)
        (fun i k ↦ err_φ n i k) fun i _ k _ ↦ hdt (hε n) hndt i k
    refine mul_lt_of_div_two_add_one (K := K₂) hδ (by positivity) ?_
    calc (ε n) ^ d * |∑ k ∈ T, ∑ i : Λ, q s i k * u_n n k * err_φ n i k|
        ≤ η * ∑ i : Λ, (ε n) ^ d * ∑ k ∈ T, |q s i k| * |u_n n k| := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg (hε n).le d)).trans_eq (by ring)
      _ ≤ η * ∑ _i : Λ, (Real.sqrt C_q * M_u) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ by
            simpa only [Real.sqrt_sq hMu] using
              scaled_sum_abs_mul_le T (pow_nonneg (hε n).le d) (q s i) (u_n n) hCq (hnq i) huT)
          hη.le
      _ = η * K₂ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          dsimp only [K₂]; ring
  let F : Fin d → ℤᵈ → ℝ := fun r k ↦ ∑ i : Λ, (i.1 r : ℝ) * q s i k
  have hmain_r : ∀ r : Fin d, Tendsto (fun n ↦ (ε n) ^ d *
      ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n), F r k * u_n n k * dφ r (gridPoint (ε n) k))
      atTop (𝓝 (A₀ r s * ∫ x in Q, u₀_val x * dφ r x)) := fun r ↦ by
    obtain ⟨hdc, hdcs, -⟩ := partialTest_props φ r
    obtain ⟨δ, hδ, hthick⟩ :=
      φ.hasCompactSupport.isCompact.exists_thickening_subset_open hQ.isOpen φ.tsupport_subset
    let K₁ := Metric.thickening (δ / 2) (tsupport (φ : ℝᵈ → ℝ))
    have hK₁m : MeasurableSet K₁ := Metric.isOpen_thickening.measurableSet
    have hK₁s : K₁ ⊆ Q := (Metric.thickening_mono (half_le_self hδ.le) _).trans hthick
    obtain ⟨M_d, hMd⟩ := hdc.bounded_above_of_compact_support hdcs
    have hgd := memLp_mul_of_bdd (Lp.memLp u₀_val) hdc (le_max_right M_d 0)
      fun x ↦ (hMd x).trans (le_max_left _ _)
    let B_F := Real.sqrt ((Λ.card : ℝ) * (∑ i : Λ, (i.1 r : ℝ) ^ 2) * C_q)
    have hεsm : ∀ᶠ n in atTop, Real.sqrt d * ε n < δ / 2 :=
      (tendsto_order.mp (by simpa using hεl.const_mul (Real.sqrt d))).2 (δ / 2) (half_pos hδ)
    have hF_bd : ∀ᶠ n in atTop,
        eLpNorm (meshExtend (ε n) (F r)) 2 (volume.restrict K₁) ≤ ENNReal.ofReal B_F := by
      filter_upwards [hq_ev, hεsm] with n hnq hns
      let T := discreteClosureFinset Q Λ hQb (hε n)
      let FT : ℤᵈ → ℝ := fun k ↦ if k ∈ T then F r k else 0
      have hae_F : meshExtend (ε n) (F r) =ᵐ[volume.restrict K₁] meshExtend (ε n) FT :=
        ae_restrict_of_forall_mem hK₁m fun x hxK ↦ by
          have hm : meshIndex (ε n) x ∈ T := mem_discreteClosureFinset.mpr (Or.inl (hthick (by
            rcases Metric.mem_thickening_iff.mp hxK with ⟨y, hy, hxy⟩
            exact Metric.mem_thickening_iff.mpr ⟨y, hy, (dist_triangle _ x y).trans_lt
              (by linarith [dist_gridPoint_meshIndex_le (hε n) x])⟩)))
          simp [meshExtend_def, FT, hm]
      rw [eLpNorm_congr_ae hae_F]
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans <|
        eLpNorm_meshExtend_le_finset (hε n) T (w := FT) (fun k hk ↦ by simp [FT, hk])
          (Real.sqrt_nonneg _) ?_
      rw [Real.sq_sqrt (by positivity)]
      calc (ε n) ^ d * ∑ k ∈ T, (FT k) ^ 2
          ≤ (ε n) ^ d * ∑ k ∈ T, (∑ i : Λ, (i.1 r : ℝ) ^ 2) * ∑ i : Λ, (q s i k) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ by
              simp only [FT, hk, ↓reduceIte, F]
              exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
              (pow_nonneg (hε n).le d)
        _ = (∑ i : Λ, (i.1 r : ℝ) ^ 2) * ∑ i : Λ, ((ε n) ^ d * ∑ k ∈ T, (q s i k) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]; simp_rw [Finset.mul_sum]
            ring_nf
        _ ≤ (∑ i : Λ, (i.1 r : ℝ) ^ 2) * ∑ _i : Λ, C_q :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hnq i)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (Λ.card : ℝ) * (∑ i : Λ, (i.1 r : ℝ) ^ 2) * C_q := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    have hprod : Tendsto (fun n ↦ (eLpNorm (fun x ↦ meshExtend (ε n) (u_n n) x *
        meshExtend (ε n) (fun k ↦ dφ r (gridPoint (ε n) k)) x - u₀_val x * dφ r x)
        2 (volume.restrict Q)).toReal) atTop (𝓝 0) := by
      have huR : Tendsto (fun n ↦ (eLpNorm (fun x ↦ meshExtend (ε n) (u_n n) x - u₀_val x) 2
          (volume.restrict Q)).toReal) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hust
      rw [Metric.tendsto_nhds]; intro η hη
      let η₁ := η / (2 * (‖u₀_val‖ + 1))
      obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp
        (hdcs.uniformContinuous_of_continuous hdc) η₁ (by positivity)
      filter_upwards [(tendsto_order.mp (by simpa using hεl.const_mul (Real.sqrt d))).2 δ₁ hδ₁,
        (tendsto_order.mp huR).2 _ (div_pos hη (by positivity : (0 : ℝ) < 2 * (max M_d 0 + 1)))]
        with n hnd hnu
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have h1 := eLpNorm_mul_le_of_bdd (μ := volume.restrict Q)
        (((measurable_meshExtend (ε n) (u_n n)).aestronglyMeasurable.sub
          (Lp.memLp u₀_val).aestronglyMeasurable).mul
          (measurable_meshExtend (ε n) (fun k ↦ dφ r (gridPoint (ε n) k))).aestronglyMeasurable)
        (le_max_right M_d 0) fun x ↦ (hMd _).trans (le_max_left _ _)
      have h2 := eLpNorm_mul_le_of_bdd (μ := volume.restrict Q)
        ((Lp.memLp u₀_val).aestronglyMeasurable.mul
          ((measurable_meshExtend (ε n) (fun k ↦ dφ r (gridPoint (ε n) k))).aestronglyMeasurable.sub
            hdc.aestronglyMeasurable))
        (by positivity : 0 ≤ η₁) fun x ↦ by
          dsimp only [Pi.sub_apply]; rw [meshExtend_def, ← Real.dist_eq]
          exact (huc ((dist_gridPoint_meshIndex_le (hε n) x).trans_lt hnd)).le
      have hf1 : eLpNorm (fun x ↦ meshExtend (ε n) (u_n n) x - u₀_val x) 2
          (volume.restrict Q) ≠ ⊤ :=
        ((memLp_meshExtend_bdd hQb hQ.isOpen.measurableSet (hε n) (u_n n)).sub
          (Lp.memLp u₀_val)).eLpNorm_lt_top.ne
      have hf2 : eLpNorm u₀_val 2 (volume.restrict Q) ≠ ⊤ := (Lp.memLp u₀_val).eLpNorm_lt_top.ne
      have htoR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
          ENNReal.ofReal_ne_top hf1, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf2⟩)
        (((show (fun x ↦ meshExtend (ε n) (u_n n) x *
              meshExtend (ε n) (fun k ↦ dφ r (gridPoint (ε n) k)) x - u₀_val x * dφ r x) =
            (fun x ↦ (meshExtend (ε n) (u_n n) x - u₀_val x) *
              meshExtend (ε n) (fun k ↦ dφ r (gridPoint (ε n) k)) x) +
            (fun x ↦ u₀_val x * (meshExtend (ε n) (fun k ↦ dφ r (gridPoint (ε n) k)) x - dφ r x))
            by ext x; simp; ring) ▸ eLpNorm_add_le one_le_two).trans (add_le_add h1 h2))
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf1)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf2), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (le_max_right M_d 0), ENNReal.toReal_ofReal (by positivity),
        ← Lp.norm_def] at htoR
      have hA : max M_d 0 * (eLpNorm (fun x ↦ meshExtend (ε n) (u_n n) x - u₀_val x) 2
          (volume.restrict Q)).toReal < η / 2 :=
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          ENNReal.toReal_nonneg).trans_lt (mul_lt_mul_of_pos_left hnu (by positivity))).trans_eq
          (by field_simp [(show (0 : ℝ) < max M_d 0 + 1 by positivity).ne'])
      have hB : η₁ * ‖u₀_val‖ < η / 2 :=
        (mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)).trans_eq
          (by dsimp only [η₁]; field_simp [(show (0 : ℝ) < ‖u₀_val‖ + 1 by positivity).ne'])
      linarith
    have hdiff_int : Tendsto (fun n ↦
        ((ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
          F r k * u_n n k * dφ r (gridPoint (ε n) k)) -
        (∫ x in Q, meshExtend (ε n) (F r) x * (u₀_val x * dφ r x))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hprod.mul_const B_F)
      filter_upwards [hF_bd, hεsm] with n hnF hns
      let T := discreteClosureFinset Q Λ hQb (hε n)
      have hzc : ∀ x ∉ K₁, dφ r x = 0 ∧
          meshExtend (ε n) (fun k ↦ dφ r (gridPoint (ε n) k)) x = 0 := fun x hxK ↦
        ⟨by simp [dφ, (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
            hxK (Metric.self_subset_thickening (half_pos hδ) _ hm)).fderiv_eq],
         by simp [meshExtend_def, dφ, (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
            hxK (Metric.mem_thickening_iff.mpr ⟨_, hm, by
              rw [dist_comm]
              exact (dist_gridPoint_meshIndex_le (hε n) x).trans_lt hns⟩)).fderiv_eq]⟩
      have hdisc : (ε n) ^ d * ∑ k ∈ T, F r k * u_n n k * dφ r (gridPoint (ε n) k) =
          ∫ x in K₁, (meshExtend (ε n) (u_n n) x *
            meshExtend (ε n) (fun k ↦ dφ r (gridPoint (ε n) k)) x) * meshExtend (ε n) (F r) x := by
        rw [discrete_sum_eq_setIntegral_meshExtend hK₁m (hε n) T
          (v := fun k ↦ F r k * u_n n k) (u := fun k ↦ dφ r (gridPoint (ε n) k))
          (fun k hkT ↦ by simp [dφ, (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
            hkT (mem_discreteClosureFinset.mpr (Or.inl (φ.tsupport_subset hm)))).fderiv_eq])
          fun x hxK ↦ (hzc x hxK).2]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [meshExtend_def]; ring)
      have hQ_K₁ : ∫ x in Q, meshExtend (ε n) (F r) x * (u₀_val x * dφ r x) =
          ∫ x in K₁, (u₀_val x * dφ r x) * meshExtend (ε n) (F r) x := by
        rw [← integral_indicator hQ.isOpen.measurableSet, ← integral_indicator hK₁m]
        refine congr_arg (integral volume) (funext fun x ↦ ?_)
        by_cases hxK : x ∈ K₁
        · rw [indicator_of_mem hxK, indicator_of_mem (hK₁s hxK), mul_comm]
        · by_cases hxQ : x ∈ Q <;> simp [hxQ, hxK, (hzc x hxK).1]
      rw [hdisc, hQ_K₁, Real.norm_eq_abs]
      have hfinQ : eLpNorm (fun x ↦ meshExtend (ε n) (u_n n) x *
          meshExtend (ε n) (fun k ↦ dφ r (gridPoint (ε n) k)) x - u₀_val x * dφ r x)
          2 (volume.restrict Q) ≠ ⊤ :=
        ((memLp_meshExtend_bdd hQb hQ.isOpen.measurableSet (hε n)
          (fun k ↦ u_n n k * dφ r (gridPoint (ε n) k))).sub hgd).eLpNorm_lt_top.ne
      exact (abs_setIntegral_sub_mul_le
        (memLp_meshExtend_bdd (hQb.subset hK₁s) hK₁m (hε n)
          (fun k ↦ u_n n k * dφ r (gridPoint (ε n) k)))
        (hgd.mono_measure (Measure.restrict_mono hK₁s le_rfl))
        (memLp_meshExtend_bdd (hQb.subset hK₁s) hK₁m (hε n) (F r))).trans <| mul_le_mul
        (ENNReal.toReal_mono hfinQ (eLpNorm_mono_measure _ (Measure.restrict_mono hK₁s le_rfl)))
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hnF).trans_eq
          (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    simpa only [zero_add] using
      (hdiff_int.add ((hFw r s (fun x ↦ u₀_val x * dφ r x) hgd).comp hεgt)).congr
        fun n ↦ sub_add_cancel _ _
  have htot : Tendsto (fun n ↦
      -(∑ r : Fin d, (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
          F r k * u_n n k * dφ r (gridPoint (ε n) k)) -
      ((ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
        ∑ i : Λ, q s i k * u_n n k * err_φ n i k) -
      (ε n * ((ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
        ∑ i : Λ, q s i k * latticeDiffOp (ε n) i.1 (u_n n) k *
          latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k)))
      atTop (𝓝 (-∑ r : Fin d, A₀ r s * ∫ x in Q, u₀_val x * dφ r x)) := by
    simpa only [sub_zero] using ((tendsto_finsetSum Finset.univ fun r _ ↦
      hmain_r r).neg.sub hrem2).sub hrem1
  refine htot.congr fun n ↦ ?_
  rw [hQ_id n]; congr 1
  have hsum_eq : (∑ r : Fin d, ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
        F r k * u_n n k * dφ r (gridPoint (ε n) k)) +
      ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n), ∑ i : Λ, q s i k * u_n n k * err_φ n i k =
      ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
        ∑ i : Λ, q s i k * u_n n k * latticeDiffOp (ε n) i.1 (fun y ↦ φ (gridPoint (ε n) y)) k := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [F, Finset.sum_mul, err_φ]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, Finset.mul_sum, show ∑ r : Fin d, (i.1 r : ℝ) * q s i k * u_n n k *
        dφ r (gridPoint (ε n) k) = ∑ r : Fin d, q s i k * u_n n k *
          ((i.1 r : ℝ) * dφ r (gridPoint (ε n) k)) from Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring
  rw [← Finset.mul_sum]; have h2 := congr_arg (-(ε n) ^ d * ·) hsum_eq; linarith

end TartarHelpers

/-- Tartar oscillating-test-function flux identification: given symmetric lattice conductivities
$A$, a symmetric uniformly elliptic homogenized matrix $A_0$, divergence-free corrector fluxes
$q_s$ whose macroscopic averages converge weakly to $A_0 e_s$, and bounded approximate corrector
potentials $\Phi_{s,m}$ achieving $O((m+1)^{-1})$ $L^2$ flux residual, any strong-$L^2$ limit
$u_* \in W^{1,2}_0(Q)$ and weak-$L^2$ flux limit $p$ of discrete Dirichlet solutions satisfy
$p = A_0 \nabla u_*$ almost everywhere on $Q$ and $u_*$ is a weak solution of the homogenized
Dirichlet problem $-\nabla \cdot (A_0 \nabla u_*) = f$ on $Q$. -/
theorem tartar_flux_identification_of_correctors {d : ℕ} [NeZero d]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBoundedLipschitzDomain Q)
    {Λ : Finset (Fin d → ℤ)} (hΛ_symm : IsSymmetricStencil Λ)
    {A : (Fin d → ℤ) → Matrix Λ Λ ℝ} {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hA_symm : ∀ k, (A k).IsSymm)
    (hA_bd : ∀ k (i j : Λ), |A k i j| ≤ c₁)
    {A₀ : Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hA₀_symm : A₀.IsSymm)
    (hA₀_ell : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₀) lam Lam)
    {q : Fin d → Λ → (Fin d → ℤ) → ℝ}
    (hq_div : ∀ s k, ∑ i : Λ, (q s i (k - i.1) - q s i k) = 0)
    {C_q : ℝ} (hC_q : 0 ≤ C_q)
    (hq_l2 : ∀ s (i : Λ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε),
      ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 hε,
        (q s i k) ^ 2 ≤ C_q)
    (hF_weak : ∀ (r s : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ), MemLp g 2 (volume.restrict Q) →
      Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (fun k ↦ ∑ i : Λ, (i.1 r : ℝ) * q s i k) x * g x)
        (𝓝[>] 0) (𝓝 (A₀ r s * ∫ x in Q, g x)))
    {Φ : Fin d → ℕ → (Fin d → ℤ) → ℝ} {M_Φ : Fin d → ℕ → ℝ}
    (hΦ_bd : ∀ s m k, |Φ s m k| ≤ M_Φ s m)
    {C_R : ℝ} (hC_R : 0 ≤ C_R)
    (hR_l2 : ∀ (s : Fin d) (m : ℕ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε),
      ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 hε,
        ∑ i : Λ,
          ((∑ j : Λ, A k i j * ((j.1 s : ℝ) + (Φ s m (k + j.1) - Φ s m k))) - q s i k) ^ 2 ≤
        C_R / ((m : ℝ) + 1) ^ 2)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {f : Lp ℝ 2 (volume.restrict Q)} {f_n u_n : ℕ → (Fin d → ℤ) → ℝ}
    (hf_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ meshExtend (ε n) (f_n n) x - f x) 2
      (volume.restrict Q)) atTop (𝓝 0))
    (hu_supp : ∀ n, IsSupportedOnGrid Q (ε n) (u_n n))
    (hu_eq : ∀ n, ∀ k ∈ discreteGrid Q (ε n), discreteDivOp (ε n) Λ A (u_n n) k = f_n n k)
    {M_H : ℝ} (hM_H : 0 ≤ M_H)
    (hH : ∀ n, discreteH10NormSq Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 (ε n) (hε n) (u_n n) ≤
      M_H ^ 2)
    {u_star : W1p0 volume ⟨Q, hQ.isOpen⟩ 2}
    (hu_strong : Tendsto (fun n ↦ eLpNorm
      (fun x ↦ meshExtend (ε n) (u_n n) x - W1p.value (u_star : W1p volume ⟨Q, hQ.isOpen⟩ 2) x)
      2 (volume.restrict Q)) atTop (𝓝 0))
    {p : Fin d → Lp ℝ 2 (volume.restrict Q)}
    (hp_weak : ∀ (r : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ), MemLp g 2 (volume.restrict Q) →
      Tendsto (fun n ↦ ∫ x in Q, meshExtend (ε n)
        (fun k ↦ discreteFluxVec (ε n) Λ A (u_n n) k r) x * g x)
        atTop (𝓝 (∫ x in Q, p r x * g x))) :
    (∀ s : Fin d, (p s : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Q]
      fun x ↦ (A₀ *ᵥ W1p.gradient (u_star : W1p volume ⟨Q, hQ.isOpen⟩ 2) x) s) ∧
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ A₀) 0 0 f u_star := by
  have hQb := (isBoundedLipschitzDomain_iff.mp hQ).1
  have hεgt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Q, hQ.isOpen⟩
  let u₀ : W1p volume Ω 2 := (u_star : W1p volume Ω 2)
  have hp_ae : ∀ s : Fin d, (p s : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Q]
      fun x ↦ (A₀ *ᵥ W1p.gradient u₀ x) s := fun s ↦ by
    have htest_eq : ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in Q, p s x * φ x = ∫ x in Q, (A₀ *ᵥ W1p.gradient u₀ x) s * φ x := fun φ ↦ by
      obtain ⟨M_φ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
      let M_φ₀ := max M_φ 0; let L₁ := ∫ x in Q, p s x * φ x
      let L₂ := -∑ r : Fin d, A₀ r s * ∫ x in Q, W1p.value u₀ x *
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single r 1)
      have hQ_lim := tendsto_tartar_corrector hQ hΛ_symm hq_div hC_q hq_l2 hF_weak hε hε_lim
        hu_supp hM_H hH hu_strong s φ
      have hdiff_m : ∀ m : ℕ, |L₁ - L₂| ≤ M_φ₀ * Real.sqrt C_R * M_H / ((m : ℝ) + 1) := fun m ↦ by
        have hE_lim := tendsto_tartar_oscillating hQ hΛ_symm hc₁ hA_bd hΦ_bd hε hε_lim hf_conv
          hu_supp hu_eq hM_H hH hp_weak s m φ
        refine le_of_tendsto (hE_lim.sub hQ_lim).abs ?_
        filter_upwards [hεgt.eventually (hR_l2 s m)] with n hnR
        let T := discreteClosureFinset Q Λ hQb (hε n)
        let R_fn : Λ → (Fin d → ℤ) → ℝ := fun i k ↦
          (∑ j : Λ, A k i j * ((j.1 s : ℝ) + (Φ s m (k + j.1) - Φ s m k))) - q s i k
        have hsymm_eq : (ε n) ^ d * ∑ k ∈ T, ∑ i : Λ, ∑ j : Λ,
              A k i j * latticeDiffOp (ε n) j.1 (u_n n) k *
                (φ (gridPoint (ε n) k) * ((i.1 s : ℝ) + (Φ s m (k + i.1) - Φ s m k))) -
            (ε n) ^ d * ∑ k ∈ T, ∑ i : Λ,
              q s i k * (latticeDiffOp (ε n) i.1 (u_n n) k * φ (gridPoint (ε n) k)) =
            (ε n) ^ d * ∑ k ∈ T, ∑ i : Λ,
              R_fn i k * (latticeDiffOp (ε n) i.1 (u_n n) k * φ (gridPoint (ε n) k)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp (ε n) j.1 (u_n n) k *
                (φ (gridPoint (ε n) k) * ((i.1 s : ℝ) + (Φ s m (k + i.1) - Φ s m k))) =
              ∑ i : Λ, (∑ j : Λ, A k i j * ((j.1 s : ℝ) + (Φ s m (k + j.1) - Φ s m k))) *
                (latticeDiffOp (ε n) i.1 (u_n n) k * φ (gridPoint (ε n) k)) by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show A k j i = A k i j from congr_fun (congr_fun (hA_symm k) i) j]; ring,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [R_fn]; ring
        rw [hsymm_eq, abs_mul, abs_of_nonneg (pow_nonneg (hε n).le d)]
        have htri : |∑ k ∈ T, ∑ i : Λ,
            R_fn i k * (latticeDiffOp (ε n) i.1 (u_n n) k * φ (gridPoint (ε n) k))| ≤
            M_φ₀ * ∑ k ∈ T, ∑ i : Λ, |R_fn i k| * |latticeDiffOp (ε n) i.1 (u_n n) k| := by
          simp_rw [← mul_assoc]
          exact abs_sum₂_mul_le T (Finset.univ : Finset Λ) (fun k i ↦ R_fn i k)
            (fun k i ↦ latticeDiffOp (ε n) i.1 (u_n n) k) (fun k _ ↦ φ (gridPoint (ε n) k))
            fun k _ _ _ ↦ (hMφ _).trans (le_max_left _ _)
        have hcs := scaled_sum_abs_mul_le (T ×ˢ (Finset.univ : Finset Λ)) (pow_nonneg (hε n).le d)
          (fun p ↦ R_fn p.2 p.1) (fun p ↦ latticeDiffOp (ε n) p.2.1 (u_n n) p.1)
          (div_nonneg hC_R (sq_nonneg _)) (by simpa only [Finset.sum_product] using hnR (hε n))
          (by simpa only [Finset.sum_product, discreteH10NormSq_def] using hH n)
        rw [Finset.sum_product, Real.sqrt_div hC_R,
          Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), Real.sqrt_sq hM_H] at hcs
        exact (mul_le_mul_of_nonneg_left htri (pow_nonneg (hε n).le d)).trans <|
          (by ring : (ε n) ^ d * (M_φ₀ * _) = M_φ₀ * ((ε n) ^ d * _)).trans_le <|
            (mul_le_mul_of_nonneg_left hcs (le_max_right M_φ 0)).trans_eq (by ring)
      have hL12 : L₁ = L₂ := sub_eq_zero.mp <| abs_nonpos_iff.mp <| ge_of_tendsto (by
        simpa [div_eq_mul_inv] using
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M_φ₀ * Real.sqrt C_R * M_H))
        (Eventually.of_forall hdiff_m)
      have hibp : ∀ r : Fin d, -∫ x in Q, W1p.value u₀ x *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single r 1) =
          ∫ x in Q, W1p.gradient u₀ x r * φ x := fun r ↦ by
        have hw := (hasWeakFDerivOn_iff.mp (W1p.hasWeakFDerivOn u₀) (EuclideanSpace.single r 1))
          |>.integral_lineDeriv_smul_eq_neg_integral_smul φ
        rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
          ← setIntegral_smul_eq_integral_smul] at hw
        have h1 : ∫ x in Q, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
              (EuclideanSpace.single r 1) • W1p.value u₀ x = ∫ x in Q, W1p.value u₀ x *
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single r 1) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only
            rw [(φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
              smul_eq_mul, mul_comm])
        have h2 : ∫ x in Q, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
              innerSL ℝ (W1p.gradient u₀ x) (EuclideanSpace.single r 1) =
            ∫ x in Q, W1p.gradient u₀ x r * φ x :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            change (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
              ⟪W1p.gradient u₀ x, EuclideanSpace.single r (1 : ℝ)⟫_ℝ = W1p.gradient u₀ x r * φ x
            rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul, mul_comm])
        change ∫ x in Q, _ = -∫ x in Q, _ at hw; linarith
      have hφ_lp : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict Q) :=
        (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict Q
      rw [show ∫ x in Q, p s x * φ x = L₁ from rfl, hL12]; dsimp only [L₂]
      rw [← Finset.sum_neg_distrib]
      calc ∑ r : Fin d, -(A₀ r s * ∫ x in Q, W1p.value u₀ x *
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single r 1))
          = ∑ r : Fin d, ∫ x in Q, A₀ s r * (W1p.gradient u₀ x r * φ x) :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [show A₀ r s = A₀ s r from congr_fun (congr_fun hA₀_symm s) r,
                ← mul_neg, hibp r, integral_const_mul]
        _ = ∫ x in Q, ∑ r : Fin d, A₀ s r * (W1p.gradient u₀ x r * φ x) :=
            (integral_finsetSum Finset.univ fun r _ ↦
              (((EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp (W1p.gradient u₀)).integrable_mul
                hφ_lp).const_mul (A₀ s r)).symm
        _ = ∫ x in Q, (A₀ *ᵥ W1p.gradient u₀ x) s * φ x :=
            integral_congr_ae (Eventually.of_forall fun x ↦ by
              simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc])
    have hq_lp : MemLp (fun x ↦ (A₀ *ᵥ W1p.gradient u₀ x) s) 2 (volume.restrict Q) := by
      have hsum : ∀ S : Finset (Fin d), MemLp (fun x ↦ ∑ r ∈ S, A₀ s r * W1p.gradient u₀ x r) 2
          (volume.restrict Q) := fun S ↦ by
        classical
        induction S using Finset.induction_on with
        | empty => simp [MemLp.zero']
        | insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp (W1p.gradient u₀)).const_mul
            (A₀ s a)).add ih
      exact (hsum Finset.univ).ae_eq (Eventually.of_forall fun x ↦ by
        simp [Matrix.mulVec, dotProduct])
    let Q_s : Lp ℝ 2 (volume.restrict Q) := hq_lp.toLp _
    have hdense : DenseRange (testFunctionLp (mu := volume) (Omega := Ω) 2) := by
      have hι : DenseRange (fun φ : 𝓓(Ω, ℝ) ↦
          (⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
            W1p0 volume Ω 2)) :=
        Metric.denseRange_iff.mpr fun v η hη ↦ by
          obtain ⟨_, ⟨φ, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp
            (show (v : W1p volume Ω 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) by
              rw [← coe_w1p0Submodule]; exact v.2) η hη
          exact ⟨φ, hd⟩
      convert (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).comp hι
        W1p0.valueL.continuous using 1
      ext φ; simp
    have hinner_zero : ∀ y : Lp ℝ 2 (volume.restrict Q), ⟪p s - Q_s, y⟫_ℝ = 0 := fun y ↦
      congr_fun (hdense.equalizer (continuous_const.inner continuous_id) continuous_const
        (funext fun φ ↦ by
          dsimp only [Function.comp_apply, id_eq]
          rw [inner_sub_left, show ⟪p s, testFunctionLp (mu := volume) (Omega := Ω) 2 φ⟫_ℝ =
                ∫ x in Q, p s x * φ x by
              rw [L2.inner_def]; exact integral_congr_ae
                ((testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ).mono fun x hx ↦ by
                  dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]),
            show ⟪Q_s, testFunctionLp (mu := volume) (Omega := Ω) 2 φ⟫_ℝ =
                ∫ x in Q, (A₀ *ᵥ W1p.gradient u₀ x) s * φ x by
              rw [L2.inner_def]; exact integral_congr_ae ((hq_lp.coeFn_toLp.and
                (testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ)).mono
                  fun x ⟨hqx, hφx⟩ ↦ by
                    dsimp only; rw [RCLike.inner_apply, conj_trivial, hqx, hφx, mul_comm]),
            htest_eq φ, sub_self])) y
    rw [sub_eq_zero.mp (inner_self_eq_zero.mp (hinner_zero (p s - Q_s)))]; exact hq_lp.coeFn_toLp
  refine ⟨hp_ae, ?_⟩
  obtain ⟨hlam, hlamLam, hA₀_bd⟩ := TauCeti.PDE.uniformlyEllipticOn_iff.mp hA₀_ell
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Ω)
    (a := fun _ ↦ A₀) (b := 0) (c := 0) (beta := 0) (gamma := 0) (hlam.le.trans hlamLam)
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x hx ↦ (hA₀_bd hx).2) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction hcoeff]
  intro ψ; rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  have hae : ∀ᵐ x ∂volume.restrict Q,
      TauCeti.PDE.matrixBilinearForm A₀
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ) x) (W1p.gradient u₀ x) =
      ∑ r : Fin d, p r x *
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single r 1) := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ,
      ae_all_iff.mpr hp_ae] with x hxψ hpx
    rw [W1p.gradient_ofTestFunctionₗ ψ, hxψ, TauCeti.PDE.matrixBilinearForm_apply, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h := EuclideanSpace.inner_single_right (𝕜 := ℝ) r 1
      (gradient (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x)
    rw [conj_trivial, one_mul, inner_gradient_left] at h; rw [← h, ← hpx r, mul_comm]
  have hint_r : ∀ r : Fin d, Integrable (fun x ↦ p r x * fderiv ℝ
      (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single r 1)) (volume.restrict Q) :=
    fun r ↦ (Lp.memLp (p r)).integrable_mul
      (((partialTest_props ψ r).1.memLp_of_hasCompactSupport (p := 2)
        (partialTest_props ψ r).2.1).restrict Q)
  change ∫ x in Q, TauCeti.PDE.matrixBilinearForm A₀
      (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ) x) (W1p.gradient u₀ x) = ∫ x in Q, f x * ψ x
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun r _ ↦ hint_r r]
  exact limit_flux_weak_div_eq hQ hΛ_symm hc₁ hA_bd hε hε_lim hf_conv hu_supp hu_eq hM_H hH
    hp_weak ψ

end

end PaperLib.EllipticHomogenization
