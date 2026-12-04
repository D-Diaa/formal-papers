module

public import PaperLib.Analysis.PDE.BiharmonicMorawetzIdentity
public import PaperLib.Analysis.PDE.BiharmonicVirialCutoff
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Fourth-Order Biharmonic Morawetz Commutator Identity

This module computes the Laplacian of the differential Morawetz action operator
`morawetzAction N φ u` and establishes the fourth-order biharmonic Morawetz commutator identity
expressing $2\,\mathrm{Re} \int \overline{\Delta^2 u}\, D_\phi u$ as a real quadratic form in
$\nabla u$, $u$, $D^2 u$, and $\Delta^2 \phi$, together with a concrete non-vacuity witness
instantiating `virialCutoff 5 1` against a Gaussian on `EuclideanSpace ℝ (Fin 5)`.

## Main declarations

- `BiharmonicSchrodinger.laplacian_morawetzAction`: exact commutator formula for
  $\Delta (D_\phi u)$.
- `BiharmonicSchrodinger.biharmonic_morawetz_commutator_re_eq`: fourth-order biharmonic Morawetz
  commutator identity.
- `BiharmonicSchrodinger.biharmonic_morawetz_commutator_re_eq_virialCutoff_witness`: concrete
  non-vacuity witness on `EuclideanSpace ℝ (Fin 5)` using `virialCutoff 5 1` and
  $x \mapsto \exp(-\|x\|^2)$.
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter Function InnerProductSpace MeasureTheory Metric PaperLib.Analysis.PDE Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

private lemma continuous_finset_sum {ι α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma hasCompactSupport_finset_sum {ι α M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (HasCompactSupport.zero : HasCompactSupport (0 : α → M))
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma hasCompactSupport_ofReal {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ Complex.ofReal (f x)) :=
  hf.comp_left Complex.ofReal_zero

private lemma hasCompactSupport_conj {α : Type*} [TopologicalSpace α] {f : α → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ starRingEnd ℂ (f x)) :=
  hf.comp_left (map_zero _)

/-! ### Laplacian of the Morawetz Action Operator -/

/-- Exact commutator formula for the Laplacian of the differential Morawetz action:
$\Delta (D_\phi u) = D_\phi (\Delta u) + 4 \nabla (\Delta\phi) \cdot \nabla u +
4 \sum_{j,k} (\partial_{jk}\phi)\, \partial_{jk} u + (\Delta^2 \phi) u$. -/
theorem laplacian_morawetzAction {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hφ : ContDiff ℝ 4 φ) (hu : ContDiff ℝ 3 u)
    (x : EuclideanSpace ℝ (Fin N)) :
    Δ (morawetzAction N φ u) x =
      morawetzAction N φ (Δ u) x +
        4 * ∑ j : Fin N, Complex.ofReal (partialDeriv j (Δ φ) x) * partialDeriv j u x +
        4 * ∑ j : Fin N, ∑ k : Fin N,
          Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            partialDeriv j (partialDeriv k u) x +
        Complex.ofReal (Δ (Δ φ) x) * u x := by
  have hφ1 : ∀ k : Fin N, ContDiff ℝ 3 (partialDeriv k φ) := fun k ↦
    ContDiff.partialDeriv hφ (m := 3) (by norm_num) k
  have hu1 : ∀ k : Fin N, ContDiff ℝ 2 (partialDeriv k u) := fun k ↦
    ContDiff.partialDeriv hu (m := 2) (by norm_num) k
  have hΔφ : ContDiff ℝ 2 (Δ φ) := hφ.laplacian (m := 2) (by norm_num)
  have hprod1 : ContDiff ℝ 2 (fun y ↦
      2 * ∑ k : Fin N, Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) :=
    contDiff_const.mul (ContDiff.sum fun k _ ↦
      (Complex.ofRealCLM.contDiff.comp ((hφ1 k).of_le (by norm_num))).mul (hu1 k))
  have hprod2 : ContDiff ℝ 2 (fun y ↦ Complex.ofReal (Δ φ y) * u y) :=
    (Complex.ofRealCLM.contDiff.comp hΔφ).mul (hu.of_le (by norm_num))
  have hsum_add : Δ (morawetzAction N φ u) x =
      Δ (fun y ↦ 2 * ∑ k : Fin N, Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) x +
        Δ (fun y ↦ Complex.ofReal (Δ φ y) * u y) x := by
    have heq : morawetzAction N φ u =
        (fun y ↦ 2 * ∑ k : Fin N, Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) +
          (fun y ↦ Complex.ofReal (Δ φ y) * u y) := by
      funext y; simp [morawetzAction_apply, partialDeriv_apply]
    rw [heq]
    exact hprod1.contDiffAt.laplacian_add hprod2.contDiffAt
  have hterm1 :
      Δ (fun y ↦ 2 * ∑ k : Fin N, Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) x =
        2 * ∑ k : Fin N, (Complex.ofReal (Δ (partialDeriv k φ) x) * partialDeriv k u x +
          2 * ∑ j : Fin N, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            partialDeriv j (partialDeriv k u) x +
          Complex.ofReal (partialDeriv k φ x) * Δ (partialDeriv k u) x) := by
    have hsum_cd : ContDiff ℝ 2
        (fun y ↦ ∑ k : Fin N, Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) :=
      ContDiff.sum fun k _ ↦
        (Complex.ofRealCLM.contDiff.comp ((hφ1 k).of_le (by norm_num))).mul (hu1 k)
    have hsm :
        Δ (fun y ↦ 2 * ∑ k : Fin N, Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) x =
          (2 : ℂ) • Δ (fun y ↦
            ∑ k : Fin N, Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) x := by
      have hsm_eq :
          (fun y ↦ 2 * ∑ k : Fin N, Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) =
            (2 : ℂ) • fun y ↦
              ∑ k : Fin N, Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y := by
        funext y; simp [smul_eq_mul]
      rw [hsm_eq]
      exact laplacian_smul (2 : ℂ) hsum_cd.contDiffAt
    rw [hsm, smul_eq_mul]
    congr 1
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hsum_cd.contDiffAt]
    have hswap : ∀ j : Fin N,
        partialDeriv j (partialDeriv j fun y ↦ ∑ k : Fin N,
            Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) x =
          ∑ k : Fin N, partialDeriv j (partialDeriv j fun y ↦
            Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) x := fun j ↦ by
      have hev : partialDeriv j (fun y ↦ ∑ k : Fin N,
          Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) =ᶠ[𝓝 x]
          fun y ↦ ∑ k : Fin N, partialDeriv j (fun z ↦
            Complex.ofReal (partialDeriv k φ z) * partialDeriv k u z) y := by
        filter_upwards with y
        exact partialDeriv_sum Finset.univ j fun k _ ↦
          ((Complex.ofRealCLM.contDiff.comp ((hφ1 k).of_le (by norm_num))).mul
            (hu1 k)).differentiable (by norm_num) y
      rw [partialDeriv_congr_nhds j hev]
      exact partialDeriv_sum Finset.univ j fun k _ ↦
        (ContDiff.partialDeriv ((Complex.ofRealCLM.contDiff.comp ((hφ1 k).of_le (by norm_num))).mul
          (hu1 k)) (m := 1) (by norm_num) j).differentiable one_ne_zero x
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk : ContDiff ℝ 2
        (fun y ↦ Complex.ofReal (partialDeriv k φ y) * partialDeriv k u y) :=
      (Complex.ofRealCLM.contDiff.comp ((hφ1 k).of_le (by norm_num))).mul (hu1 k)
    rw [← laplacian_eq_sum_partialDeriv_of_contDiffAt hfk.contDiffAt,
      laplacian_ofReal_mul ((hφ1 k).contDiffAt.of_le (by norm_num)) (hu1 k).contDiffAt]
    ac_rfl
  have hterm2 : Δ (fun y ↦ Complex.ofReal (Δ φ y) * u y) x =
      Complex.ofReal (Δ φ x) * Δ u x +
        2 * ∑ j : Fin N, Complex.ofReal (partialDeriv j (Δ φ) x) * partialDeriv j u x +
        Complex.ofReal (Δ (Δ φ) x) * u x :=
    laplacian_ofReal_mul hΔφ.contDiffAt (hu.contDiffAt.of_le (by norm_num))
  rw [hsum_add, hterm1, hterm2]
  have hcomm_φ : ∀ k : Fin N, Δ (partialDeriv k φ) x = partialDeriv k (Δ φ) x := fun k ↦
    (partialDeriv_laplacian_eq_laplacian_partialDeriv (hφ.contDiffAt.of_le (by norm_num)) k).symm
  have hcomm_u : ∀ k : Fin N, Δ (partialDeriv k u) x = partialDeriv k (Δ u) x := fun k ↦
    (partialDeriv_laplacian_eq_laplacian_partialDeriv hu.contDiffAt k).symm
  simp_rw [hcomm_φ, hcomm_u]
  rw [morawetzAction_apply]
  simp_rw [← partialDeriv_apply]
  simp only [mul_add, Finset.sum_add_distrib]
  have hswap_jk :
      2 * (∑ k : Fin N, 2 * ∑ j : Fin N,
        Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          partialDeriv j (partialDeriv k u) x) =
      4 * ∑ j : Fin N, ∑ k : Fin N,
        Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          partialDeriv j (partialDeriv k u) x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hswap_jk]
  ring

/-! ### Private Commutator Integration-by-Parts Term Lemmas -/

private lemma biharmonic_commutator_termA {N : ℕ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 2 u) :
    2 * (∫ x, Complex.ofReal (ψ x) * starRingEnd ℂ (Δ u x) * u x).re =
      (∫ x, Δ ψ x * ‖u x‖ ^ 2) -
        2 * ∫ x, ψ x * ∑ j : Fin N, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2 := by
  have hu_conj : ContDiff ℝ 2 (fun y ↦ starRingEnd ℂ (u y)) := Complex.conjCLE.contDiff.comp hu
  have hψc' : ContDiff ℝ 2 (fun y ↦ Complex.ofReal (ψ y)) := Complex.ofRealCLM.contDiff.comp hψ
  have hterm1 : ∀ j : Fin N,
      ∫ x, Complex.ofReal (ψ x) *
          partialDeriv j (partialDeriv j (fun y ↦ starRingEnd ℂ (u y))) x * u x =
        -∫ x, partialDeriv j (fun y ↦ Complex.ofReal (ψ y) * u y) x *
          partialDeriv j (fun y ↦ starRingEnd ℂ (u y)) x := fun j ↦ by
    have heq : (fun x ↦ Complex.ofReal (ψ x) *
        partialDeriv j (partialDeriv j (fun y ↦ starRingEnd ℂ (u y))) x * u x) =
        fun x ↦ partialDeriv j (partialDeriv j (fun y ↦ starRingEnd ℂ (u y))) x *
          (Complex.ofReal (ψ x) * u x) := by funext x; ring
    rw [heq, integral_partialDeriv_mul_eq_neg_of_hasCompactSupport j
      (ContDiff.partialDeriv hu_conj (m := 1) (by norm_num) j)
      ((hψc'.of_le (by norm_num)).mul (hu.of_le (by norm_num)))
      ((hasCompactSupport_ofReal hψc).mul_right).mul_left]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hint_lhs : ∀ j : Fin N, Integrable (fun x ↦
      Complex.ofReal (ψ x) *
        partialDeriv j (partialDeriv j (fun y ↦ starRingEnd ℂ (u y))) x * u x) volume :=
    fun j ↦
      (((Complex.continuous_ofReal.comp hψ.continuous).mul
        (ContDiff.partialDeriv (ContDiff.partialDeriv hu_conj (m := 1) (by norm_num) j)
          (m := 0) (by norm_num) j).continuous).mul hu.continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_ofReal hψc).mul_right.mul_right)
  have hA1 : ∫ x, Complex.ofReal (ψ x) * starRingEnd ℂ (Δ u x) * u x =
      -∑ j : Fin N, ∫ x, partialDeriv j (fun y ↦ Complex.ofReal (ψ y) * u y) x *
        partialDeriv j (fun y ↦ starRingEnd ℂ (u y)) x := by
    have hfun : (fun x ↦ Complex.ofReal (ψ x) * starRingEnd ℂ (Δ u x) * u x) =
        fun x ↦ ∑ j : Fin N, Complex.ofReal (ψ x) *
          partialDeriv j (partialDeriv j (fun y ↦ starRingEnd ℂ (u y))) x * u x := by
      funext x
      rw [← laplacian_conj hu.contDiffAt, laplacian_eq_sum_partialDeriv_of_contDiffAt
        hu_conj.contDiffAt, Finset.mul_sum, Finset.sum_mul]
    rw [hfun, integral_finsetSum Finset.univ (fun j _ ↦ hint_lhs j)]
    simp_rw [hterm1, Finset.sum_neg_distrib]
  have hA2 : ∀ j : Fin N,
      2 * (∫ x, partialDeriv j (fun y ↦ Complex.ofReal (ψ y) * u y) x *
          partialDeriv j (fun y ↦ starRingEnd ℂ (u y)) x).re =
        (∫ x, partialDeriv j ψ x * partialDeriv j (fun y ↦ ‖u y‖ ^ 2) x) +
          2 * ∫ x, ψ x * ‖partialDeriv j u x‖ ^ 2 := fun j ↦ by
    have hψj := ContDiff.partialDeriv hψ (m := 1) (by norm_num) j
    have huj := ContDiff.partialDeriv hu (m := 1) (by norm_num) j
    have hint_a : Integrable (fun x ↦
        Complex.ofReal (partialDeriv j ψ x) * u x * starRingEnd ℂ (partialDeriv j u x))
        volume :=
      (((Complex.continuous_ofReal.comp hψj.continuous).mul hu.continuous).mul
        (Complex.conjCLE.continuous.comp huj.continuous)).integrable_of_hasCompactSupport
        ((hasCompactSupport_ofReal (hasCompactSupport_partialDeriv j hψc)).mul_right.mul_right)
    have hint_b : Integrable (fun x ↦
        Complex.ofReal (ψ x) * (partialDeriv j u x * starRingEnd ℂ (partialDeriv j u x)))
        volume :=
      ((Complex.continuous_ofReal.comp hψ.continuous).mul
        (huj.continuous.mul
          (Complex.conjCLE.continuous.comp huj.continuous))).integrable_of_hasCompactSupport
        (hasCompactSupport_ofReal hψc).mul_right
    have hsplit : (fun x ↦ partialDeriv j (fun y ↦ Complex.ofReal (ψ y) * u y) x *
        partialDeriv j (fun y ↦ starRingEnd ℂ (u y)) x) =
        fun x ↦ Complex.ofReal (partialDeriv j ψ x) * u x * starRingEnd ℂ (partialDeriv j u x) +
          Complex.ofReal (ψ x) * (partialDeriv j u x * starRingEnd ℂ (partialDeriv j u x)) := by
      funext x
      rw [partialDeriv_ofReal_mul j (hψ.differentiable (by norm_num) x)
        (hu.differentiable (by norm_num) x),
        partialDeriv_conj j (hu.differentiable (by norm_num) x)]
      ring
    have heq_ab :
        ∫ x, partialDeriv j (fun y ↦ Complex.ofReal (ψ y) * u y) x *
            partialDeriv j (fun y ↦ starRingEnd ℂ (u y)) x =
          (∫ x, Complex.ofReal (partialDeriv j ψ x) * u x *
              starRingEnd ℂ (partialDeriv j u x)) +
            ∫ x, Complex.ofReal (ψ x) *
              (partialDeriv j u x * starRingEnd ℂ (partialDeriv j u x)) := by
      rw [← integral_add hint_a hint_b]
      exact integral_congr_ae (.of_forall fun x ↦ congrFun hsplit x)
    rw [heq_ab, Complex.add_re, mul_add, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_a, ← Complex.reCLM.integral_comp_comm hint_b,
      ← integral_const_mul]
    congr 1
    · refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [Complex.reCLM_apply]
      have hre : (Complex.ofReal (partialDeriv j ψ x) * u x *
          starRingEnd ℂ (partialDeriv j u x)).re =
          partialDeriv j ψ x * (starRingEnd ℂ (u x) * partialDeriv j u x).re := by
        have hz : Complex.ofReal (partialDeriv j ψ x) * u x * starRingEnd ℂ (partialDeriv j u x) =
            Complex.ofReal (partialDeriv j ψ x) *
              starRingEnd ℂ (starRingEnd ℂ (u x) * partialDeriv j u x) := by
          simp; ring
        rw [hz, Complex.re_ofReal_mul, Complex.conj_re]
      rw [hre, partialDeriv_norm_sq_complex j (hu.differentiable (by norm_num) x)]
      ring
    · congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [Complex.reCLM_apply, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
  have hIBP : ∀ j : Fin N,
      ∫ x, partialDeriv j ψ x * partialDeriv j (fun y ↦ ‖u y‖ ^ 2) x =
        -∫ x, partialDeriv j (partialDeriv j ψ) x * ‖u x‖ ^ 2 := fun j ↦ by
    have h0 := integral_partialDeriv_eq_zero j
      ((ContDiff.partialDeriv hψ (m := 1) (by norm_num) j).mul ((hu.norm_sq ℝ).of_le (by norm_num)))
      (hasCompactSupport_partialDeriv j hψc).mul_right
    have hpt : (fun x ↦ partialDeriv j (fun y ↦ partialDeriv j ψ y * ‖u y‖ ^ 2) x) =
        fun x ↦ partialDeriv j (partialDeriv j ψ) x * ‖u x‖ ^ 2 +
          partialDeriv j ψ x * partialDeriv j (fun y ↦ ‖u y‖ ^ 2) x := funext fun x ↦
      partialDeriv_fun_mul j
        ((ContDiff.partialDeriv hψ (m := 1) (by norm_num) j).differentiable one_ne_zero x)
        ((hu.norm_sq ℝ).differentiable (by norm_num) x)
    have hint_1 : Integrable (fun x ↦ partialDeriv j (partialDeriv j ψ) x * ‖u x‖ ^ 2) volume :=
      ((ContDiff.partialDeriv (ContDiff.partialDeriv hψ (m := 1) (by norm_num) j) (m := 0)
        (by norm_num) j).continuous.mul (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv j (hasCompactSupport_partialDeriv j hψc)).mul_right
    have hint_2 : Integrable (fun x ↦ partialDeriv j ψ x * partialDeriv j (fun y ↦ ‖u y‖ ^ 2) x)
        volume :=
      ((ContDiff.partialDeriv hψ (m := 1) (by norm_num) j).continuous.mul
        (((hu.norm_sq ℝ).continuous_fderiv (by norm_num)).clm_apply
          continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv j hψc).mul_right
    have heq12 : ∫ x, partialDeriv j (fun y ↦ partialDeriv j ψ y * ‖u y‖ ^ 2) x =
        (∫ x, partialDeriv j (partialDeriv j ψ) x * ‖u x‖ ^ 2) +
          ∫ x, partialDeriv j ψ x * partialDeriv j (fun y ↦ ‖u y‖ ^ 2) x := by
      rw [← integral_add hint_1 hint_2]
      exact integral_congr_ae (.of_forall fun x ↦ congrFun hpt x)
    rw [heq12] at h0
    linarith
  have hint_Δψ : ∀ j : Fin N,
      Integrable (fun x ↦ partialDeriv j (partialDeriv j ψ) x * ‖u x‖ ^ 2) volume := fun j ↦
    ((ContDiff.partialDeriv (ContDiff.partialDeriv hψ (m := 1) (by norm_num) j) (m := 0)
      (by norm_num) j).continuous.mul
      (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv j (hasCompactSupport_partialDeriv j hψc)).mul_right
  have hint_du : ∀ j : Fin N,
      Integrable (fun x ↦ ψ x * ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2) volume :=
    fun j ↦
      (hψ.continuous.mul ((ContDiff.partialDeriv hu (m := 0)
        (by norm_num) j).continuous.norm.pow 2)).integrable_of_hasCompactSupport hψc.mul_right
  rw [hA1, Complex.neg_re, Complex.re_sum, mul_neg, Finset.mul_sum]
  simp_rw [hA2, hIBP, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ (fun j _ ↦ hint_Δψ j)]
  have hint_du' : ∀ j : Fin N, Integrable (fun x ↦ ψ x * ‖partialDeriv j u x‖ ^ 2) volume :=
    fun j ↦ by simpa only [partialDeriv_apply] using hint_du j
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_du' j)]
  have hlhs_eq : ∫ x, ∑ j : Fin N, partialDeriv j (partialDeriv j ψ) x * ‖u x‖ ^ 2 =
      ∫ x, Δ ψ x * ‖u x‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hψ.contDiffAt, Finset.sum_mul]
  have hrhs_eq : ∫ x, ∑ j : Fin N, ψ x * ‖partialDeriv j u x‖ ^ 2 =
      ∫ x, ψ x * ∑ j : Fin N, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    simp_rw [partialDeriv_apply, Finset.mul_sum]
  rw [hlhs_eq, hrhs_eq]
  ring

private lemma biharmonic_commutator_termB {N : ℕ} {η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 3 u) :
    8 * (∑ j : Fin N, ∫ x, Complex.ofReal (partialDeriv j η x) * starRingEnd ℂ (Δ u x) *
        partialDeriv j u x).re =
      -8 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            fderiv ℝ u x (EuclideanSpace.single j 1) *
            starRingEnd ℂ (fderiv ℝ u x (EuclideanSpace.single k 1))).re +
        4 * ∫ x, Δ η x * ∑ i : Fin N, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 := by
  have hu_conj : ContDiff ℝ 2 (fun y ↦ starRingEnd ℂ (u y)) :=
    Complex.conjCLE.contDiff.comp (hu.of_le (by norm_num))
  have hη1 : ∀ j : Fin N, ContDiff ℝ 1 (partialDeriv j η) := fun j ↦
    ContDiff.partialDeriv hη (m := 1) (by norm_num) j
  have hη1c : ∀ j : Fin N, HasCompactSupport (partialDeriv j η) := fun j ↦
    hasCompactSupport_partialDeriv j hηc
  have hu1 : ∀ j : Fin N, ContDiff ℝ 2 (partialDeriv j u) := fun j ↦
    ContDiff.partialDeriv hu (m := 2) (by norm_num) j
  have hstep1 : ∀ i j : Fin N,
      ∫ x, Complex.ofReal (partialDeriv j η x) *
          partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x * partialDeriv j u x =
        (-∫ x, Complex.ofReal (partialDeriv i (partialDeriv j η) x) *
            partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x * partialDeriv j u x) -
          ∫ x, Complex.ofReal (partialDeriv j η x) *
            partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
              partialDeriv i (partialDeriv j u) x := fun i j ↦ by
    have hprod_cd : ContDiff ℝ 1
        (fun y ↦ Complex.ofReal (partialDeriv j η y) * partialDeriv j u y) :=
      (Complex.ofRealCLM.contDiff.comp (hη1 j)).mul ((hu1 j).of_le (by norm_num))
    have hprod_cs : HasCompactSupport
        (fun y ↦ Complex.ofReal (partialDeriv j η y) * partialDeriv j u y) :=
      (hasCompactSupport_ofReal (hη1c j)).mul_right
    have heq : (fun x ↦ Complex.ofReal (partialDeriv j η x) *
        partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x * partialDeriv j u x) =
        fun x ↦ partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
          (Complex.ofReal (partialDeriv j η x) * partialDeriv j u x) := by funext x; ring
    rw [heq, integral_partialDeriv_mul_eq_neg_of_hasCompactSupport i
      (ContDiff.partialDeriv hu_conj (m := 1) (by norm_num) i) hprod_cd hprod_cs.mul_left]
    have hderiv_prod : (fun x ↦ partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
        partialDeriv i (fun y ↦ Complex.ofReal (partialDeriv j η y) * partialDeriv j u y) x) =
        fun x ↦ Complex.ofReal (partialDeriv i (partialDeriv j η) x) *
            partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x * partialDeriv j u x +
          Complex.ofReal (partialDeriv j η x) *
            partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
              partialDeriv i (partialDeriv j u) x := by
      funext x
      rw [partialDeriv_ofReal_mul i ((hη1 j).differentiable one_ne_zero x)
        ((hu1 j).differentiable (by norm_num) x)]
      ring
    have hintA : Integrable (fun x ↦ Complex.ofReal (partialDeriv i (partialDeriv j η) x) *
        partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x * partialDeriv j u x) volume :=
      (((Complex.continuous_ofReal.comp
        (ContDiff.partialDeriv (hη1 j) (m := 0) (by norm_num) i).continuous).mul
          ((ContDiff.partialDeriv hu_conj (m := 1) (by norm_num) i).continuous)).mul
            (hu1 j).continuous).integrable_of_hasCompactSupport
              ((hasCompactSupport_ofReal (hasCompactSupport_partialDeriv i
                (hη1c j))).mul_right.mul_right)
    have hintB : Integrable (fun x ↦ Complex.ofReal (partialDeriv j η x) *
        partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
          partialDeriv i (partialDeriv j u) x) volume :=
      (((Complex.continuous_ofReal.comp (hη1 j).continuous).mul
        ((ContDiff.partialDeriv hu_conj (m := 1) (by norm_num) i).continuous)).mul
        (ContDiff.partialDeriv (hu1 j) (m := 1) (by norm_num) i).continuous
        ).integrable_of_hasCompactSupport
          ((hasCompactSupport_ofReal (hη1c j)).mul_right.mul_right)
    have heqAB : ∫ x, partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
        partialDeriv i (fun y ↦ Complex.ofReal (partialDeriv j η y) * partialDeriv j u y) x =
        (∫ x, Complex.ofReal (partialDeriv i (partialDeriv j η) x) *
            partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x * partialDeriv j u x) +
          ∫ x, Complex.ofReal (partialDeriv j η x) *
            partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
              partialDeriv i (partialDeriv j u) x := by
      rw [← integral_add hintA hintB]
      exact integral_congr_ae (.of_forall fun x ↦ congrFun hderiv_prod x)
    rw [heqAB]
    ring
  have hstep2 : ∀ i j : Fin N,
      2 * (∫ x, Complex.ofReal (partialDeriv j η x) *
          partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
          partialDeriv i (partialDeriv j u) x).re =
        -∫ x, partialDeriv j (partialDeriv j η) x * ‖partialDeriv i u x‖ ^ 2 := fun i j ↦ by
    have h0 := integral_partialDeriv_eq_zero j
      ((hη1 j).mul ((hu1 i).norm_sq ℝ |>.of_le (by norm_num))) (hη1c j).mul_right
    have hpt : (fun x ↦ partialDeriv j (fun y ↦ partialDeriv j η y * ‖partialDeriv i u y‖ ^ 2) x) =
        fun x ↦ partialDeriv j (partialDeriv j η) x * ‖partialDeriv i u x‖ ^ 2 +
          partialDeriv j η x * partialDeriv j (fun y ↦ ‖partialDeriv i u y‖ ^ 2) x :=
      funext fun x ↦ partialDeriv_fun_mul j ((hη1 j).differentiable one_ne_zero x)
        (((hu1 i).norm_sq ℝ).differentiable (by norm_num) x)
    have hint_1 : Integrable (fun x ↦
        partialDeriv j (partialDeriv j η) x * ‖partialDeriv i u x‖ ^ 2) volume :=
      ((ContDiff.partialDeriv (hη1 j) (m := 0) (by norm_num) j).continuous.mul
        ((hu1 i).continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv j (hη1c j)).mul_right
    have hint_2 : Integrable (fun x ↦
        partialDeriv j η x * partialDeriv j (fun y ↦ ‖partialDeriv i u y‖ ^ 2) x) volume :=
      ((hη1 j).continuous.mul ((((hu1 i).norm_sq ℝ).continuous_fderiv
        (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hη1c j).mul_right
    have heq12 : ∫ x, partialDeriv j (fun y ↦ partialDeriv j η y * ‖partialDeriv i u y‖ ^ 2) x =
        (∫ x, partialDeriv j (partialDeriv j η) x * ‖partialDeriv i u x‖ ^ 2) +
          ∫ x, partialDeriv j η x * partialDeriv j (fun y ↦ ‖partialDeriv i u y‖ ^ 2) x := by
      rw [← integral_add hint_1 hint_2]
      exact integral_congr_ae (.of_forall fun x ↦ congrFun hpt x)
    rw [heq12] at h0
    have hint_c : Integrable (fun x ↦ Complex.ofReal (partialDeriv j η x) *
        partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
          partialDeriv i (partialDeriv j u) x) volume :=
      (((Complex.continuous_ofReal.comp (hη1 j).continuous).mul
        ((ContDiff.partialDeriv hu_conj (m := 1) (by norm_num) i).continuous)).mul
        (ContDiff.partialDeriv (hu1 j) (m := 1) (by norm_num) i).continuous
        ).integrable_of_hasCompactSupport ((hasCompactSupport_ofReal (hη1c j)).mul_right.mul_right)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c, ← integral_const_mul]
    have hintegrand : (fun x ↦ 2 * (Complex.ofReal (partialDeriv j η x) *
        partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
          partialDeriv i (partialDeriv j u) x).re) =
        fun x ↦ partialDeriv j η x * partialDeriv j (fun y ↦ ‖partialDeriv i u y‖ ^ 2) x := by
      funext x
      rw [partialDeriv_norm_sq_complex j ((hu1 i).differentiable (by norm_num) x),
        partialDeriv_conj i (hu.differentiable (by norm_num) x),
        partialDeriv_comm (hu.contDiffAt.of_le (by norm_num)) i j]
      have hre : (Complex.ofReal (partialDeriv j η x) * starRingEnd ℂ (partialDeriv i u x) *
          partialDeriv j (partialDeriv i u) x).re =
          partialDeriv j η x *
            (starRingEnd ℂ (partialDeriv i u x) * partialDeriv j (partialDeriv i u) x).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      rw [hre]; ring
    simp_rw [Complex.reCLM_apply]
    rw [hintegrand]
    linarith
  have hint_lhs : ∀ j i : Fin N, Integrable (fun x ↦ Complex.ofReal (partialDeriv j η x) *
      partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
        partialDeriv j u x) volume := fun j i ↦
    (((Complex.continuous_ofReal.comp (hη1 j).continuous).mul
      (ContDiff.partialDeriv (ContDiff.partialDeriv hu_conj (m := 1) (by norm_num) i) (m := 0)
        (by norm_num) i).continuous).mul (hu1 j).continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_ofReal (hη1c j)).mul_right.mul_right)
  have hsum_eq : ∑ j : Fin N,
      ∫ x, Complex.ofReal (partialDeriv j η x) * starRingEnd ℂ (Δ u x) * partialDeriv j u x =
      ∑ j : Fin N, ∑ i : Fin N, ∫ x, Complex.ofReal (partialDeriv j η x) *
        partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
          partialDeriv j u x := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : (fun x ↦ Complex.ofReal (partialDeriv j η x) * starRingEnd ℂ (Δ u x) *
          partialDeriv j u x) =
        fun x ↦ ∑ i : Fin N, Complex.ofReal (partialDeriv j η x) *
          partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
            partialDeriv j u x := by
      funext x
      rw [← laplacian_conj (hu.contDiffAt.of_le (by norm_num)),
        laplacian_eq_sum_partialDeriv_of_contDiffAt hu_conj.contDiffAt,
        Finset.mul_sum, Finset.sum_mul]
    rw [hfun, integral_finsetSum Finset.univ (fun i _ ↦ hint_lhs j i)]
  have hLHS :
      8 * (∑ j : Fin N, ∫ x, Complex.ofReal (partialDeriv j η x) * starRingEnd ℂ (Δ u x) *
          partialDeriv j u x).re =
        -(∑ j : Fin N, ∑ i : Fin N, 8 * (∫ x,
          Complex.ofReal (partialDeriv i (partialDeriv j η) x) *
            partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x * partialDeriv j u x).re) -
        ∑ j : Fin N, ∑ i : Fin N, 8 * (∫ x, Complex.ofReal (partialDeriv j η x) *
          partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
            partialDeriv i (partialDeriv j u) x).re := by
    rw [hsum_eq]
    simp_rw [hstep1, Complex.re_sum, Complex.sub_re, Complex.neg_re, Finset.mul_sum, mul_sub,
      mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hpart1 : (∑ j : Fin N, ∑ i : Fin N, 8 * (∫ x,
      Complex.ofReal (partialDeriv i (partialDeriv j η) x) *
      partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x * partialDeriv j u x).re) =
      8 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
        Complex.ofReal (fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) *
          fderiv ℝ u x (EuclideanSpace.single j 1) *
          starRingEnd ℂ (fderiv ℝ u x (EuclideanSpace.single k 1))).re := by
    rw [Complex.re_sum, Finset.mul_sum]
    simp_rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hdu : DifferentiableAt ℝ (fderiv ℝ η) x :=
      (hη.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hhess : partialDeriv k (partialDeriv j η) x =
        fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
      rw [partialDeriv_comm hη.contDiffAt k j, partialDeriv_apply, partialDeriv_def,
        fderiv_clm_apply hdu (differentiableAt_const _)]
      simp
    rw [← hhess, partialDeriv_conj k (hu.differentiable (by norm_num) x)]
    simp only [partialDeriv_apply]
    ring
  have hpart2 : (∑ j : Fin N, ∑ i : Fin N, 8 * (∫ x, Complex.ofReal (partialDeriv j η x) *
      partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
        partialDeriv i (partialDeriv j u) x).re) =
      -4 * ∫ x, Δ η x * ∑ i : Fin N, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 := by
    have h8 : ∀ j i : Fin N,
        8 * (∫ x, Complex.ofReal (partialDeriv j η x) *
          partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
          partialDeriv i (partialDeriv j u) x).re =
          -4 * ∫ x, partialDeriv j (partialDeriv j η) x * ‖partialDeriv i u x‖ ^ 2 := fun j i ↦ by
      have h2 := hstep2 i j
      linarith
    simp_rw [h8, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hint_3 : ∀ j i : Fin N,
        Integrable (fun x ↦ partialDeriv j (partialDeriv j η) x * ‖partialDeriv i u x‖ ^ 2)
          volume := fun j i ↦
      ((ContDiff.partialDeriv (hη1 j) (m := 0) (by norm_num) j).continuous.mul
        ((hu1 i).continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv j (hη1c j)).mul_right
    have hsum_j : ∀ i : Fin N,
        (∑ j : Fin N, ∫ x, partialDeriv j (partialDeriv j η) x * ‖partialDeriv i u x‖ ^ 2) =
          ∫ x, ∑ j : Fin N, partialDeriv j (partialDeriv j η) x * ‖partialDeriv i u x‖ ^ 2 :=
      fun i ↦ (integral_finsetSum Finset.univ (fun j _ ↦ hint_3 j i)).symm
    congr 1
    simp_rw [hsum_j]
    rw [← integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_3 j i)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    simp_rw [← Finset.sum_mul, ← laplacian_eq_sum_partialDeriv_of_contDiffAt hη.contDiffAt,
      partialDeriv_apply, ← Finset.mul_sum]
  rw [hLHS, hpart1, hpart2]
  ring

private lemma biharmonic_commutator_termC_aux {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 4 u) :
    -8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        ∫ x, Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
          starRingEnd ℂ (partialDeriv i u x) * partialDeriv j (partialDeriv k u) x).re =
      4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            fderiv ℝ u x (EuclideanSpace.single j 1) *
            starRingEnd ℂ (fderiv ℝ u x (EuclideanSpace.single k 1))).re := by
  have hφ1 : ∀ a : Fin N, ContDiff ℝ 5 (partialDeriv a φ) := fun a ↦
    ContDiff.partialDeriv hφ (m := 5) (by norm_num) a
  have hφ2 : ∀ a b : Fin N, ContDiff ℝ 4 (partialDeriv a (partialDeriv b φ)) := fun a b ↦
    ContDiff.partialDeriv (hφ1 b) (m := 4) (by norm_num) a
  have hφ3 : ∀ a b c : Fin N,
      ContDiff ℝ 3 (partialDeriv a (partialDeriv b (partialDeriv c φ))) := fun a b c ↦
    ContDiff.partialDeriv (hφ2 b c) (m := 3) (by norm_num) a
  have hφ3c : ∀ a b c : Fin N,
      HasCompactSupport (partialDeriv a (partialDeriv b (partialDeriv c φ))) := fun a b c ↦
    hasCompactSupport_partialDeriv a
      (hasCompactSupport_partialDeriv b (hasCompactSupport_partialDeriv_of_gradient hsupp c))
  have hu1 : ∀ a : Fin N, ContDiff ℝ 3 (partialDeriv a u) := fun a ↦
    ContDiff.partialDeriv hu (m := 3) (by norm_num) a
  have hu_conj1 : ∀ a : Fin N,
      ContDiff ℝ 3 (fun y ↦ starRingEnd ℂ (partialDeriv a u y)) := fun a ↦
    Complex.conjCLE.contDiff.comp (hu1 a)
  have hIBP : ∀ i j k : Fin N,
      ∫ x, Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
          starRingEnd ℂ (partialDeriv i u x) * partialDeriv j (partialDeriv k u) x =
        (-∫ x, Complex.ofReal
            (partialDeriv j (partialDeriv i (partialDeriv j (partialDeriv k φ))) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv k u x) -
          ∫ x, Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv j (partialDeriv i u) x) * partialDeriv k u x :=
    fun i j k ↦ by
      have hf_cd : ContDiff ℝ 1 (fun y ↦
          Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) y) *
            starRingEnd ℂ (partialDeriv i u y)) :=
        (Complex.ofRealCLM.contDiff.comp ((hφ3 i j k).of_le (by norm_num))).mul
          ((hu_conj1 i).of_le (by norm_num))
      have hcs : HasCompactSupport (fun y ↦
          partialDeriv k u y *
            (Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) y) *
              starRingEnd ℂ (partialDeriv i u y))) :=
        ((hasCompactSupport_ofReal (hφ3c i j k)).mul_right).mul_left
      have hneg := integral_partialDeriv_mul_eq_neg_of_hasCompactSupport j
        ((hu1 k).of_le (by norm_num)) hf_cd hcs
      have hleft : (fun x ↦ partialDeriv j (partialDeriv k u) x *
          (Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv i u x))) =
          fun x ↦ Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv j (partialDeriv k u) x := by
        funext x; ring
      have hright : (fun x ↦ partialDeriv k u x *
          partialDeriv j (fun y ↦
            Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) y) *
              starRingEnd ℂ (partialDeriv i u y)) x) =
          fun x ↦
            Complex.ofReal (partialDeriv j (partialDeriv i (partialDeriv j (partialDeriv k φ))) x) *
              starRingEnd ℂ (partialDeriv i u x) * partialDeriv k u x +
            Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
              starRingEnd ℂ (partialDeriv j (partialDeriv i u) x) * partialDeriv k u x := by
        funext x
        rw [partialDeriv_ofReal_mul j ((hφ3 i j k).differentiable (by norm_num) x)
          ((hu_conj1 i).differentiable (by norm_num) x),
          partialDeriv_conj j ((hu1 i).differentiable (by norm_num) x)]
        ring
      have hint1 : Integrable (fun x ↦
          Complex.ofReal (partialDeriv j (partialDeriv i (partialDeriv j (partialDeriv k φ))) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv k u x) volume :=
        (((Complex.continuous_ofReal.comp
          (ContDiff.partialDeriv (hφ3 i j k) (m := 0) (by norm_num) j).continuous).mul
            (hu_conj1 i).continuous).mul (hu1 k).continuous).integrable_of_hasCompactSupport
              ((hasCompactSupport_ofReal
                (hasCompactSupport_partialDeriv j (hφ3c i j k))).mul_right.mul_right)
      have hint2 : Integrable (fun x ↦
          Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv j (partialDeriv i u) x) * partialDeriv k u x) volume :=
        (((Complex.continuous_ofReal.comp (hφ3 i j k).continuous).mul
          (Complex.conjCLE.continuous.comp
            (ContDiff.partialDeriv (hu1 i) (m := 0) (by norm_num) j).continuous)).mul
              (hu1 k).continuous).integrable_of_hasCompactSupport
                ((hasCompactSupport_ofReal (hφ3c i j k)).mul_right.mul_right)
      have heq_r : ∫ x, partialDeriv k u x *
          partialDeriv j (fun y ↦
            Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) y) *
              starRingEnd ℂ (partialDeriv i u y)) x =
          (∫ x, Complex.ofReal
              (partialDeriv j (partialDeriv i (partialDeriv j (partialDeriv k φ))) x) *
              starRingEnd ℂ (partialDeriv i u x) * partialDeriv k u x) +
            ∫ x, Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
              starRingEnd ℂ (partialDeriv j (partialDeriv i u) x) * partialDeriv k u x := by
        rw [← integral_add hint1 hint2]
        exact integral_congr_ae (.of_forall fun x ↦ congrFun hright x)
      rw [← hleft, hneg, heq_r]
      ring
  set S : ℝ := (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      ∫ x, Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
        starRingEnd ℂ (partialDeriv i u x) * partialDeriv j (partialDeriv k u) x).re
  have hS_swap : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (∫ x, Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
        starRingEnd ℂ (partialDeriv j (partialDeriv i u) x) * partialDeriv k u x).re) = S := by
    dsimp [S]
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum]
    rw [Finset.sum_comm]
    have hcomm_inner : ∀ j : Fin N,
        (∑ i : Fin N, ∑ k : Fin N,
          (∫ x, Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv j (partialDeriv i u) x) * partialDeriv k u x).re) =
        ∑ k : Fin N, ∑ i : Fin N,
          (∫ x, Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv i φ)) x) *
            starRingEnd ℂ (partialDeriv k u x) * partialDeriv j (partialDeriv i u) x).re :=
      fun j ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hint_a : Integrable (fun x ↦
            Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
              starRingEnd ℂ (partialDeriv j (partialDeriv i u) x) * partialDeriv k u x) volume :=
          (((Complex.continuous_ofReal.comp (hφ3 i j k).continuous).mul
            (Complex.conjCLE.continuous.comp
              (ContDiff.partialDeriv (hu1 i) (m := 0) (by norm_num) j).continuous)).mul
                (hu1 k).continuous).integrable_of_hasCompactSupport
                  ((hasCompactSupport_ofReal (hφ3c i j k)).mul_right.mul_right)
        have hint_b : Integrable (fun x ↦
            Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv i φ)) x) *
              starRingEnd ℂ (partialDeriv k u x) * partialDeriv j (partialDeriv i u) x) volume :=
          (((Complex.continuous_ofReal.comp (hφ3 k j i).continuous).mul
            (hu_conj1 k).continuous).mul
            (ContDiff.partialDeriv (hu1 i) (m := 0) (by norm_num) j).continuous
            ).integrable_of_hasCompactSupport
              ((hasCompactSupport_ofReal (hφ3c k j i)).mul_right.mul_right)
        rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm hint_a, ← Complex.reCLM.integral_comp_comm hint_b]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [Complex.reCLM_apply]
        have hφ_sym : partialDeriv i (partialDeriv j (partialDeriv k φ)) x =
            partialDeriv k (partialDeriv j (partialDeriv i φ)) x := by
          calc partialDeriv i (partialDeriv j (partialDeriv k φ)) x
              = partialDeriv j (partialDeriv i (partialDeriv k φ)) x :=
                partialDeriv_three_comm (hφ.of_le (by norm_num)) i j k x
            _ = partialDeriv j (partialDeriv k (partialDeriv i φ)) x :=
                partialDeriv_three_comm_right (hφ.of_le (by norm_num)) j i k x
            _ = partialDeriv k (partialDeriv j (partialDeriv i φ)) x :=
                partialDeriv_three_comm (hφ.of_le (by norm_num)) j k i x
        rw [hφ_sym]
        have hc : starRingEnd ℂ
            (Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv i φ)) x) *
              starRingEnd ℂ (partialDeriv j (partialDeriv i u) x) * partialDeriv k u x) =
            Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv i φ)) x) *
              starRingEnd ℂ (partialDeriv k u x) * partialDeriv j (partialDeriv i u) x := by
          simp; ring
        rw [← Complex.conj_re, hc]
    simp_rw [hcomm_inner]
    rw [Finset.sum_comm]
  have hΔφ_term : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (∫ x, Complex.ofReal (partialDeriv j (partialDeriv i (partialDeriv j (partialDeriv k φ))) x) *
        starRingEnd ℂ (partialDeriv i u x) * partialDeriv k u x).re) =
      (∑ j : Fin N, ∑ k : Fin N, ∫ x,
        Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) *
          fderiv ℝ u x (EuclideanSpace.single j 1) *
          starRingEnd ℂ (fderiv ℝ u x (EuclideanSpace.single k 1))).re := by
    have hswap1 : ∀ i k : Fin N,
        (∑ j : Fin N, ∫ x,
          Complex.ofReal (partialDeriv j (partialDeriv i (partialDeriv j (partialDeriv k φ))) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv k u x) =
        ∫ x, Complex.ofReal (partialDeriv i (partialDeriv k (Δ φ)) x) *
          starRingEnd ℂ (partialDeriv i u x) * partialDeriv k u x := fun i k ↦ by
      have hint_j : ∀ j : Fin N, Integrable (fun x ↦
          Complex.ofReal (partialDeriv j (partialDeriv i (partialDeriv j (partialDeriv k φ))) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv k u x) volume := fun j ↦
        (((Complex.continuous_ofReal.comp
          (ContDiff.partialDeriv (hφ3 i j k) (m := 0) (by norm_num) j).continuous).mul
            (hu_conj1 i).continuous).mul (hu1 k).continuous).integrable_of_hasCompactSupport
              ((hasCompactSupport_ofReal
                (hasCompactSupport_partialDeriv j (hφ3c i j k))).mul_right.mul_right)
      rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_j j)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      have hcomm_4 : ∀ j : Fin N,
          partialDeriv j (partialDeriv i (partialDeriv j (partialDeriv k φ))) x =
            partialDeriv i (partialDeriv k (partialDeriv j (partialDeriv j φ))) x := fun j ↦ by
        have h1 := partialDeriv_three_comm ((hφ1 k).of_le (by norm_num)) j i j x
        have h2 : partialDeriv i (partialDeriv j (partialDeriv j (partialDeriv k φ))) x =
            partialDeriv i (partialDeriv j (partialDeriv k (partialDeriv j φ))) x :=
          partialDeriv_congr_nhds i (Filter.Eventually.of_forall fun y ↦
            partialDeriv_three_comm_right (hφ.of_le (by norm_num)) j j k y)
        have h3 : partialDeriv i (partialDeriv j (partialDeriv k (partialDeriv j φ))) x =
            partialDeriv i (partialDeriv k (partialDeriv j (partialDeriv j φ))) x :=
          partialDeriv_congr_nhds i (Filter.Eventually.of_forall fun y ↦
            partialDeriv_comm ((hφ1 j).contDiffAt.of_le (by norm_num)) j k)
        rw [h1, h2, h3]
      simp_rw [hcomm_4, ← Complex.ofReal_sum]
      congr 1
      have hΔ_fun : Δ φ = fun y ↦ ∑ j : Fin N, partialDeriv j (partialDeriv j φ) y :=
        funext fun y ↦
          laplacian_eq_sum_partialDeriv_of_contDiffAt (hφ.contDiffAt.of_le (by norm_num))
      have hstep_k : partialDeriv k (Δ φ) = fun y ↦
          ∑ j : Fin N, partialDeriv k (partialDeriv j (partialDeriv j φ)) y := by
        funext y
        rw [hΔ_fun]
        exact partialDeriv_sum Finset.univ k fun j _ ↦
          (hφ2 j j).differentiable (by norm_num) y
      rw [hstep_k]
      exact (partialDeriv_sum Finset.univ i fun j _ ↦
        (ContDiff.partialDeriv (hφ2 j j) (m := 1) (by norm_num) k).differentiable
          one_ne_zero x).symm
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum]
    have hswap2 : ∀ i : Fin N,
        (∑ j : Fin N, ∑ k : Fin N,
          (∫ x, Complex.ofReal
              (partialDeriv j (partialDeriv i (partialDeriv j (partialDeriv k φ))) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv k u x).re) =
        ∑ k : Fin N, (∫ x, Complex.ofReal (partialDeriv i (partialDeriv k (Δ φ)) x) *
          starRingEnd ℂ (partialDeriv i u x) * partialDeriv k u x).re := fun i ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.re_sum, hswap1 i k]
    simp_rw [hswap2]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.conj_re, ← integral_conj]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hΔφ_cd : ContDiff ℝ 4 (Δ φ) := hφ.laplacian (m := 4) (by norm_num)
    have hdu : DifferentiableAt ℝ (fderiv ℝ (Δ φ)) x :=
      (hΔφ_cd.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hhess : partialDeriv j (partialDeriv k (Δ φ)) x =
        fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
      rw [partialDeriv_apply, partialDeriv_def, fderiv_clm_apply hdu (differentiableAt_const _)]
      simp
    rw [← hhess]
    simp only [partialDeriv_apply]
    simp
  have hS_eq : S = -((∑ j : Fin N, ∑ k : Fin N, ∫ x,
      Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) *
        fderiv ℝ u x (EuclideanSpace.single j 1) *
        starRingEnd ℂ (fderiv ℝ u x (EuclideanSpace.single k 1))).re) - S := by
    have hLHS : S = -(∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (∫ x, Complex.ofReal
            (partialDeriv j (partialDeriv i (partialDeriv j (partialDeriv k φ))) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv k u x).re) -
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (∫ x, Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv j (partialDeriv i u) x) * partialDeriv k u x).re := by
      dsimp [S]
      simp only [Complex.re_sum, hIBP, Complex.sub_re, Complex.neg_re,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    exact hLHS.trans (by rw [hΔφ_term, hS_swap])
  linarith

private lemma biharmonic_commutator_termC {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 4 u) :
    8 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
        Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          starRingEnd ℂ (Δ u x) * partialDeriv j (partialDeriv k u) x).re =
      4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            fderiv ℝ u x (EuclideanSpace.single j 1) *
            starRingEnd ℂ (fderiv ℝ u x (EuclideanSpace.single k 1))).re +
        8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
            Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single k 1)) *
              fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1)) x
                (EuclideanSpace.single i 1) *
              starRingEnd ℂ (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
                (EuclideanSpace.single i 1))).re -
        4 * ∫ x, Δ (Δ φ) x * ∑ i : Fin N, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 := by
  have hφ1 : ∀ a : Fin N, ContDiff ℝ 5 (partialDeriv a φ) := fun a ↦
    ContDiff.partialDeriv hφ (m := 5) (by norm_num) a
  have hφ2 : ∀ a b : Fin N, ContDiff ℝ 4 (partialDeriv a (partialDeriv b φ)) := fun a b ↦
    ContDiff.partialDeriv (hφ1 b) (m := 4) (by norm_num) a
  have hφ2c : ∀ a b : Fin N, HasCompactSupport (partialDeriv a (partialDeriv b φ)) := fun a b ↦
    hasCompactSupport_partialDeriv a (hasCompactSupport_partialDeriv_of_gradient hsupp b)
  have hu1 : ∀ a : Fin N, ContDiff ℝ 3 (partialDeriv a u) := fun a ↦
    ContDiff.partialDeriv hu (m := 3) (by norm_num) a
  have hu2 : ∀ a b : Fin N, ContDiff ℝ 2 (partialDeriv a (partialDeriv b u)) := fun a b ↦
    ContDiff.partialDeriv (hu1 b) (m := 2) (by norm_num) a
  have hu_conj : ContDiff ℝ 4 (fun y ↦ starRingEnd ℂ (u y)) := Complex.conjCLE.contDiff.comp hu
  have hu_conj1 : ∀ a : Fin N, ContDiff ℝ 3 (fun y ↦ starRingEnd ℂ (partialDeriv a u y)) :=
    fun a ↦ Complex.conjCLE.contDiff.comp (hu1 a)
  have hstep1 : ∀ i j k : Fin N,
      ∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
          partialDeriv j (partialDeriv k u) x =
        (-∫ x, Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv j (partialDeriv k u) x) -
          ∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            starRingEnd ℂ (partialDeriv i u x) *
              partialDeriv i (partialDeriv j (partialDeriv k u)) x := fun i j k ↦ by
    have hprod_cd : ContDiff ℝ 1 (fun y ↦
        Complex.ofReal (partialDeriv j (partialDeriv k φ) y) *
          partialDeriv j (partialDeriv k u) y) :=
      (Complex.ofRealCLM.contDiff.comp ((hφ2 j k).of_le (by norm_num))).mul
        ((hu2 j k).of_le (by norm_num))
    have hprod_cs : HasCompactSupport (fun y ↦
        Complex.ofReal (partialDeriv j (partialDeriv k φ) y) *
          partialDeriv j (partialDeriv k u) y) :=
      (hasCompactSupport_ofReal (hφ2c j k)).mul_right
    have heq : (fun x ↦ Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
        partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
        partialDeriv j (partialDeriv k u) x) =
        fun x ↦ partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
          (Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            partialDeriv j (partialDeriv k u) x) := by funext x; ring
    rw [heq, integral_partialDeriv_mul_eq_neg_of_hasCompactSupport i
      ((ContDiff.partialDeriv hu_conj (m := 3) (by norm_num) i).of_le (by norm_num)) hprod_cd
      hprod_cs.mul_left]
    have hderiv_prod : (fun x ↦ partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
        partialDeriv i (fun y ↦
          Complex.ofReal (partialDeriv j (partialDeriv k φ) y) *
            partialDeriv j (partialDeriv k u) y) x) =
        fun x ↦ Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv j (partialDeriv k u) x +
          Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            starRingEnd ℂ (partialDeriv i u x) *
              partialDeriv i (partialDeriv j (partialDeriv k u)) x := by
      funext x
      rw [partialDeriv_ofReal_mul i ((hφ2 j k).differentiable (by norm_num) x)
        ((hu2 j k).differentiable (by norm_num) x),
        partialDeriv_conj i (hu.differentiable (by norm_num) x)]
      ring
    have hint1 : Integrable (fun x ↦
        Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
          starRingEnd ℂ (partialDeriv i u x) * partialDeriv j (partialDeriv k u) x) volume :=
      (((Complex.continuous_ofReal.comp
        (ContDiff.partialDeriv (hφ2 j k) (m := 0) (by norm_num) i).continuous).mul
          (hu_conj1 i).continuous).mul (hu2 j k).continuous).integrable_of_hasCompactSupport
            ((hasCompactSupport_ofReal
              (hasCompactSupport_partialDeriv i (hφ2c j k))).mul_right.mul_right)
    have hint2 : Integrable (fun x ↦
        Complex.ofReal (partialDeriv j (partialDeriv k φ) x) * starRingEnd ℂ (partialDeriv i u x) *
          partialDeriv i (partialDeriv j (partialDeriv k u)) x) volume :=
      (((Complex.continuous_ofReal.comp (hφ2 j k).continuous).mul (hu_conj1 i).continuous).mul
        (ContDiff.partialDeriv (hu2 j k) (m := 1) (by norm_num) i).continuous
        ).integrable_of_hasCompactSupport
          ((hasCompactSupport_ofReal (hφ2c j k)).mul_right.mul_right)
    have heq12 : ∫ x, partialDeriv i (fun y ↦ starRingEnd ℂ (u y)) x *
        partialDeriv i (fun y ↦ Complex.ofReal (partialDeriv j (partialDeriv k φ) y) *
          partialDeriv j (partialDeriv k u) y) x =
        (∫ x, Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv j (partialDeriv k u) x) +
          ∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            starRingEnd ℂ (partialDeriv i u x) *
              partialDeriv i (partialDeriv j (partialDeriv k u)) x := by
      rw [← integral_add hint1 hint2]
      exact integral_congr_ae (.of_forall fun x ↦ congrFun hderiv_prod x)
    rw [heq12]
    ring
  have hstep2 : ∀ i j k : Fin N,
      ∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          starRingEnd ℂ (partialDeriv i u x) *
            partialDeriv i (partialDeriv j (partialDeriv k u)) x =
        (-∫ x, Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x) -
          ∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            starRingEnd ℂ (partialDeriv k (partialDeriv i u) x) *
              partialDeriv i (partialDeriv j u) x := fun i j k ↦ by
    have hf_cd : ContDiff ℝ 1 (fun y ↦
        Complex.ofReal (partialDeriv j (partialDeriv k φ) y) *
          starRingEnd ℂ (partialDeriv i u y)) :=
      (Complex.ofRealCLM.contDiff.comp ((hφ2 j k).of_le (by norm_num))).mul
        ((hu_conj1 i).of_le (by norm_num))
    have hcs : HasCompactSupport (fun y ↦
        partialDeriv i (partialDeriv j u) y *
          (Complex.ofReal (partialDeriv j (partialDeriv k φ) y) *
            starRingEnd ℂ (partialDeriv i u y))) :=
      ((hasCompactSupport_ofReal (hφ2c j k)).mul_right).mul_left
    have hneg := integral_partialDeriv_mul_eq_neg_of_hasCompactSupport k
      ((hu2 i j).of_le (by norm_num)) hf_cd hcs
    have hleft : (fun x ↦ partialDeriv k (partialDeriv i (partialDeriv j u)) x *
        (Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          starRingEnd ℂ (partialDeriv i u x))) =
        fun x ↦ Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          starRingEnd ℂ (partialDeriv i u x) *
            partialDeriv i (partialDeriv j (partialDeriv k u)) x := by
      funext x
      have hcomm : partialDeriv k (partialDeriv i (partialDeriv j u)) x =
          partialDeriv i (partialDeriv j (partialDeriv k u)) x := by
        calc partialDeriv k (partialDeriv i (partialDeriv j u)) x
            = partialDeriv i (partialDeriv k (partialDeriv j u)) x :=
              partialDeriv_three_comm (hu.of_le (by norm_num)) k i j x
          _ = partialDeriv i (partialDeriv j (partialDeriv k u)) x :=
              partialDeriv_three_comm_right (hu.of_le (by norm_num)) i k j x
      rw [hcomm]; ring
    have hright : (fun x ↦ partialDeriv i (partialDeriv j u) x *
        partialDeriv k (fun y ↦
          Complex.ofReal (partialDeriv j (partialDeriv k φ) y) *
            starRingEnd ℂ (partialDeriv i u y)) x) =
        fun x ↦ Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x +
          Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            starRingEnd ℂ (partialDeriv k (partialDeriv i u) x) *
              partialDeriv i (partialDeriv j u) x := by
      funext x
      rw [partialDeriv_ofReal_mul k ((hφ2 j k).differentiable (by norm_num) x)
        ((hu_conj1 i).differentiable (by norm_num) x),
        partialDeriv_conj k ((hu1 i).differentiable (by norm_num) x)]
      ring
    have hint1 : Integrable (fun x ↦
        Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv k φ)) x) *
          starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x) volume :=
      (((Complex.continuous_ofReal.comp
        (ContDiff.partialDeriv (hφ2 j k) (m := 0) (by norm_num) k).continuous).mul
          (hu_conj1 i).continuous).mul (hu2 i j).continuous).integrable_of_hasCompactSupport
            ((hasCompactSupport_ofReal
              (hasCompactSupport_partialDeriv k (hφ2c j k))).mul_right.mul_right)
    have hint2 : Integrable (fun x ↦
        Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          starRingEnd ℂ (partialDeriv k (partialDeriv i u) x) *
            partialDeriv i (partialDeriv j u) x) volume :=
      (((Complex.continuous_ofReal.comp (hφ2 j k).continuous).mul
        (Complex.conjCLE.continuous.comp (hu2 k i).continuous)).mul
          (hu2 i j).continuous).integrable_of_hasCompactSupport
            ((hasCompactSupport_ofReal (hφ2c j k)).mul_right.mul_right)
    have heq12 : ∫ x, partialDeriv i (partialDeriv j u) x *
        partialDeriv k (fun y ↦
          Complex.ofReal (partialDeriv j (partialDeriv k φ) y) *
            starRingEnd ℂ (partialDeriv i u y)) x =
        (∫ x, Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x) +
          ∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            starRingEnd ℂ (partialDeriv k (partialDeriv i u) x) *
              partialDeriv i (partialDeriv j u) x := by
      rw [← integral_add hint1 hint2]
      exact integral_congr_ae (.of_forall fun x ↦ congrFun hright x)
    rw [← hleft, hneg, heq12]
    ring
  have hint_lhs : ∀ j k i : Fin N, Integrable (fun x ↦
      Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
        partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
          partialDeriv j (partialDeriv k u) x) volume := fun j k i ↦
    (((Complex.continuous_ofReal.comp (hφ2 j k).continuous).mul
      (ContDiff.partialDeriv (ContDiff.partialDeriv hu_conj (m := 3) (by norm_num) i) (m := 2)
        (by norm_num) i).continuous).mul (hu2 j k).continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_ofReal (hφ2c j k)).mul_right.mul_right)
  have hsum_eq : ∑ j : Fin N, ∑ k : Fin N,
      ∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
        starRingEnd ℂ (Δ u x) * partialDeriv j (partialDeriv k u) x =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        ∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
            partialDeriv j (partialDeriv k u) x := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ ∑ k : Fin N, ∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
        partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
          partialDeriv j (partialDeriv k u) x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfun : (fun x ↦ Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
        starRingEnd ℂ (Δ u x) * partialDeriv j (partialDeriv k u) x) =
        fun x ↦ ∑ i : Fin N, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
            partialDeriv j (partialDeriv k u) x := by
      funext x
      rw [← laplacian_conj (hu.contDiffAt.of_le (by norm_num)),
        laplacian_eq_sum_partialDeriv_of_contDiffAt (hu_conj.contDiffAt.of_le (by norm_num)),
        Finset.mul_sum, Finset.sum_mul]
    rw [hfun, integral_finsetSum Finset.univ (fun i _ ↦ hint_lhs j k i)]
  have hmid :
      8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (∫ x, Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv k φ)) x) *
              starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x).re) =
        -4 * ∫ x, Δ (Δ φ) x * ∑ i : Fin N, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 := by
    have hΔφ_term : ∀ i j : Fin N,
        (∑ k : Fin N,
          ∫ x, Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x) =
          ∫ x, Complex.ofReal (partialDeriv j (Δ φ) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x :=
      fun i j ↦ by
        have hint_k : ∀ k : Fin N, Integrable (fun x ↦
            Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv k φ)) x) *
              starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x) volume :=
          fun k ↦ (((Complex.continuous_ofReal.comp
            (ContDiff.partialDeriv (hφ2 j k) (m := 0) (by norm_num) k).continuous).mul
              (hu_conj1 i).continuous).mul (hu2 i j).continuous).integrable_of_hasCompactSupport
                ((hasCompactSupport_ofReal
                  (hasCompactSupport_partialDeriv k (hφ2c j k))).mul_right.mul_right)
        rw [← integral_finsetSum Finset.univ (fun k _ ↦ hint_k k)]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum]
        congr 3
        have hcomm : ∀ k : Fin N, partialDeriv k (partialDeriv j (partialDeriv k φ)) x =
            partialDeriv j (partialDeriv k (partialDeriv k φ)) x := fun k ↦
          partialDeriv_three_comm (hφ.of_le (by norm_num)) k j k x
        simp_rw [hcomm]
        exact (partialDeriv_sum Finset.univ j fun k _ ↦
          ((hφ2 k k).differentiable (by norm_num) x)).symm.trans (by
            refine partialDeriv_congr_nhds j (Filter.Eventually.of_forall fun y ↦ ?_)
            exact (laplacian_eq_sum_partialDeriv_of_contDiffAt
              (hφ.contDiffAt.of_le (by norm_num))).symm)
    have hIBP_Δ : ∀ i j : Fin N,
        2 * (∫ x, Complex.ofReal (partialDeriv j (Δ φ) x) * starRingEnd ℂ (partialDeriv i u x) *
            partialDeriv i (partialDeriv j u) x).re =
          -∫ x, partialDeriv j (partialDeriv j (Δ φ)) x * ‖partialDeriv i u x‖ ^ 2 := fun i j ↦ by
      have hΔφ1 : ContDiff ℝ 1 (partialDeriv j (Δ φ)) :=
        ContDiff.partialDeriv (hφ.laplacian (m := 4) (by norm_num)) (m := 1) (by norm_num) j
      have hΔφ1c : HasCompactSupport (partialDeriv j (Δ φ)) :=
        hasCompactSupport_partialDeriv j (hasCompactSupport_laplacian_of_gradient hsupp)
      have h0 := integral_partialDeriv_eq_zero j
        (hΔφ1.mul ((hu1 i).norm_sq ℝ |>.of_le (by norm_num))) hΔφ1c.mul_right
      have hpt : (fun x ↦ partialDeriv j (fun y ↦
          partialDeriv j (Δ φ) y * ‖partialDeriv i u y‖ ^ 2) x) =
          fun x ↦ partialDeriv j (partialDeriv j (Δ φ)) x * ‖partialDeriv i u x‖ ^ 2 +
            partialDeriv j (Δ φ) x * partialDeriv j (fun y ↦ ‖partialDeriv i u y‖ ^ 2) x :=
        funext fun x ↦ partialDeriv_fun_mul j (hΔφ1.differentiable one_ne_zero x)
          (((hu1 i).norm_sq ℝ).differentiable (by norm_num) x)
      have hint_1 : Integrable (fun x ↦
          partialDeriv j (partialDeriv j (Δ φ)) x * ‖partialDeriv i u x‖ ^ 2) volume :=
        ((ContDiff.partialDeriv hΔφ1 (m := 0) (by norm_num) j).continuous.mul
          ((hu1 i).continuous.norm.pow 2)).integrable_of_hasCompactSupport
          (hasCompactSupport_partialDeriv j hΔφ1c).mul_right
      have hint_2 : Integrable (fun x ↦
          partialDeriv j (Δ φ) x * partialDeriv j (fun y ↦ ‖partialDeriv i u y‖ ^ 2) x) volume :=
        (hΔφ1.continuous.mul ((((hu1 i).norm_sq ℝ).continuous_fderiv
          (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
          hΔφ1c.mul_right
      have heq12 : ∫ x, partialDeriv j (fun y ↦
          partialDeriv j (Δ φ) y * ‖partialDeriv i u y‖ ^ 2) x =
          (∫ x, partialDeriv j (partialDeriv j (Δ φ)) x * ‖partialDeriv i u x‖ ^ 2) +
            ∫ x, partialDeriv j (Δ φ) x * partialDeriv j (fun y ↦ ‖partialDeriv i u y‖ ^ 2) x := by
        rw [← integral_add hint_1 hint_2]
        exact integral_congr_ae (.of_forall fun x ↦ congrFun hpt x)
      rw [heq12] at h0
      have hint_c : Integrable (fun x ↦ Complex.ofReal (partialDeriv j (Δ φ) x) *
          starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x) volume :=
        (((Complex.continuous_ofReal.comp hΔφ1.continuous).mul (hu_conj1 i).continuous).mul
          (hu2 i j).continuous).integrable_of_hasCompactSupport
            ((hasCompactSupport_ofReal hΔφ1c).mul_right.mul_right)
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c, ← integral_const_mul]
      have hint_eq : (fun x ↦ 2 * (Complex.ofReal (partialDeriv j (Δ φ) x) *
          starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x).re) =
          fun x ↦ partialDeriv j (Δ φ) x * partialDeriv j (fun y ↦ ‖partialDeriv i u y‖ ^ 2) x := by
        funext x
        rw [partialDeriv_norm_sq_complex j ((hu1 i).differentiable (by norm_num) x),
          partialDeriv_comm (hu.contDiffAt.of_le (by norm_num)) i j]
        have hre : (Complex.ofReal (partialDeriv j (Δ φ) x) * starRingEnd ℂ (partialDeriv i u x) *
            partialDeriv j (partialDeriv i u) x).re =
            partialDeriv j (Δ φ) x *
              (starRingEnd ℂ (partialDeriv i u x) * partialDeriv j (partialDeriv i u) x).re := by
          rw [mul_assoc, Complex.re_ofReal_mul]
        rw [hre]; ring
      simp_rw [Complex.reCLM_apply]
      rw [hint_eq]
      linarith
    have hinner : ∀ i j : Fin N,
        8 * ∑ k : Fin N,
          (∫ x, Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x).re =
          -4 * ∫ x, partialDeriv j (partialDeriv j (Δ φ)) x * ‖partialDeriv i u x‖ ^ 2 := by
      intro i j
      rw [← Complex.re_sum, hΔφ_term i j]
      have h2 := hIBP_Δ i j
      linarith
    have hmid_lhs :
        8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (∫ x, Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv k φ)) x) *
            starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x).re) =
        -4 * ∑ i : Fin N, ∑ j : Fin N,
          ∫ x, partialDeriv j (partialDeriv j (Δ φ)) x * ‖partialDeriv i u x‖ ^ 2 := by
      have h1 : ∀ i : Fin N,
          8 * (∑ j : Fin N, ∑ k : Fin N,
            (∫ x, Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv k φ)) x) *
              starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x).re) =
            -4 * ∑ j : Fin N,
              ∫ x, partialDeriv j (partialDeriv j (Δ φ)) x * ‖partialDeriv i u x‖ ^ 2 := fun i ↦ by
        rw [Finset.mul_sum]
        simp_rw [hinner i]
        rw [← Finset.mul_sum]
      rw [Finset.mul_sum]
      simp_rw [h1]
      rw [← Finset.mul_sum]
    rw [hmid_lhs]
    have hΔφ1c : ∀ j : Fin N, HasCompactSupport (partialDeriv j (Δ φ)) := fun j ↦
      hasCompactSupport_partialDeriv j (hasCompactSupport_laplacian_of_gradient hsupp)
    have hΔφ2 : ContDiff ℝ 4 (Δ φ) := hφ.laplacian (m := 4) (by norm_num)
    have hint_3 : ∀ i j : Fin N,
        Integrable (fun x ↦ partialDeriv j (partialDeriv j (Δ φ)) x * ‖partialDeriv i u x‖ ^ 2)
          volume := fun i j ↦
      ((ContDiff.partialDeriv (ContDiff.partialDeriv hΔφ2 (m := 3) (by norm_num) j) (m := 2)
        (by norm_num) j).continuous.mul
          ((hu1 i).continuous.norm.pow 2)).integrable_of_hasCompactSupport
            (hasCompactSupport_partialDeriv j (hΔφ1c j)).mul_right
    have hsum_j : ∀ i : Fin N,
        (∑ j : Fin N, ∫ x, partialDeriv j (partialDeriv j (Δ φ)) x * ‖partialDeriv i u x‖ ^ 2) =
          ∫ x, ∑ j : Fin N, partialDeriv j (partialDeriv j (Δ φ)) x * ‖partialDeriv i u x‖ ^ 2 :=
      fun i ↦ (integral_finsetSum Finset.univ (fun j _ ↦ hint_3 i j)).symm
    congr 1
    simp_rw [hsum_j]
    rw [← integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_3 i j)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    simp_rw [← Finset.sum_mul,
      ← laplacian_eq_sum_partialDeriv_of_contDiffAt (hΔφ2.contDiffAt.of_le (by norm_num)),
      partialDeriv_apply, ← Finset.mul_sum]
  have hquad :
      8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            starRingEnd ℂ (partialDeriv k (partialDeriv i u) x) *
              partialDeriv i (partialDeriv j u) x).re) =
        8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1)) x
              (EuclideanSpace.single i 1) *
            starRingEnd ℂ (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
              (EuclideanSpace.single i 1))).re := by
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.conj_re, ← integral_conj]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hhess : partialDeriv j (partialDeriv k φ) x =
        fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
      rw [partialDeriv_apply, partialDeriv_def, fderiv_clm_apply hdφ (differentiableAt_const _)]
      simp
    rw [hhess, partialDeriv_comm (hu.contDiffAt.of_le (by norm_num)) k i]
    simp_rw [partialDeriv_apply, partialDeriv_def]
    simp
  rw [hsum_eq]
  have hcombine :
      8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          ∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            partialDeriv i (partialDeriv i (fun y ↦ starRingEnd ℂ (u y))) x *
              partialDeriv j (partialDeriv k u) x).re =
        -8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            ∫ x, Complex.ofReal (partialDeriv i (partialDeriv j (partialDeriv k φ)) x) *
              starRingEnd ℂ (partialDeriv i u x) * partialDeriv j (partialDeriv k u) x).re +
          8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (∫ x, Complex.ofReal (partialDeriv k (partialDeriv j (partialDeriv k φ)) x) *
              starRingEnd ℂ (partialDeriv i u x) * partialDeriv i (partialDeriv j u) x).re) +
          8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (∫ x, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
              starRingEnd ℂ (partialDeriv k (partialDeriv i u) x) *
                partialDeriv i (partialDeriv j u) x).re) := by
    simp_rw [hstep1, hstep2]
    rw [Complex.re_sum, Complex.re_sum]
    simp_rw [Complex.re_sum, Complex.sub_re, Complex.neg_re, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    ring
  rw [hcombine, biharmonic_commutator_termC_aux hφ hsupp hu, hmid, hquad]
  ring

/-! ### Fourth-Order Biharmonic Morawetz Commutator Identity -/

/-- **Fourth-order biharmonic Morawetz commutator identity**: for $C^6$ weight $\phi$ with
compactly supported gradient and $C^4$ function $u : \mathbb{R}^N \to \mathbb{C}$,
$2\,\mathrm{Re} \int \overline{\Delta^2 u}\, D_\phi u$ equals the exact quadratic commutator
form in $\nabla u$, $u$, $D^2 u$, and $\Delta^2 \phi$. -/
theorem biharmonic_morawetz_commutator_re_eq {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 6 φ) (hsupp : HasCompactSupport (∇ φ))
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : ContDiff ℝ 4 u) :
    2 * (∫ x, starRingEnd ℂ (Δ (Δ u) x) * morawetzAction N φ u x).re =
      -4 * (∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ φ)) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            fderiv ℝ u x (EuclideanSpace.single j 1) *
            starRingEnd ℂ (fderiv ℝ u x (EuclideanSpace.single k 1))).re +
      (∫ x, Δ (Δ (Δ φ)) x * ‖u x‖ ^ 2) +
      8 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∫ x,
          Complex.ofReal (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k 1)) *
            fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1)) x
              (EuclideanSpace.single i 1) *
            starRingEnd ℂ (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
              (EuclideanSpace.single i 1))).re -
      2 * ∫ x, Δ (Δ φ) x * ∑ j : Fin N, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2 := by
  have hΔu : ContDiff ℝ 2 (Δ u) := hu.laplacian (m := 2) (by norm_num)
  have hφ4 : ContDiff ℝ 4 φ := hφ.of_le (by norm_num)
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  have hDu_cd : ContDiff ℝ 2 (morawetzAction N φ u) := by
    rw [morawetzAction_def]
    simp_rw [← partialDeriv_apply]
    exact (contDiff_const.mul (ContDiff.sum fun j _ ↦
      (Complex.ofRealCLM.contDiff.comp (ContDiff.partialDeriv hφ4 (m := 2) (by norm_num) j)).mul
        (ContDiff.partialDeriv hu3 (m := 2) (by norm_num) j))).add
      ((Complex.ofRealCLM.contDiff.comp (hφ4.laplacian (m := 2) (by norm_num))).mul
        (hu.of_le (by norm_num)))
  have hIBP0 : ∫ x, starRingEnd ℂ (Δ (Δ u) x) * morawetzAction N φ u x =
      ∫ x, starRingEnd ℂ (Δ u x) * Δ (morawetzAction N φ u) x :=
    integral_conj_laplacian_mul_hasCompactSupport hΔu hDu_cd
      (hasCompactSupport_morawetzAction hsupp u)
  have hΔφ : ContDiff ℝ 4 (Δ φ) := hφ.laplacian (m := 4) (by norm_num)
  have hΔ2φ : ContDiff ℝ 2 (Δ (Δ φ)) := hΔφ.laplacian (m := 2) (by norm_num)
  have hΔφ_cs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian_of_gradient hsupp
  have hΔ2φ_cs : HasCompactSupport (Δ (Δ φ)) := hΔφ_cs.laplacian
  have hΔu_conj : ContDiff ℝ 2 (fun x ↦ starRingEnd ℂ (Δ u x)) := Complex.conjCLE.contDiff.comp hΔu
  have hI0 : Integrable (fun x ↦ starRingEnd ℂ (Δ u x) * morawetzAction N φ (Δ u) x) volume := by
    have hDu_cont : Continuous (morawetzAction N φ (Δ u)) := by
      rw [morawetzAction_def]
      simp_rw [← partialDeriv_apply]
      exact (continuous_const.mul (continuous_finset_sum Finset.univ fun j _ ↦
        (Complex.continuous_ofReal.comp
          (ContDiff.partialDeriv hφ4 (m := 1) (by norm_num) j).continuous).mul
          (ContDiff.partialDeriv hΔu (m := 1) (by norm_num) j).continuous)).add
        ((Complex.continuous_ofReal.comp hΔφ.continuous).mul hΔu.continuous)
    exact (hΔu_conj.continuous.mul hDu_cont).integrable_of_hasCompactSupport
      (hasCompactSupport_morawetzAction hsupp (Δ u)).mul_left
  have hI1 : Integrable (fun x ↦
      4 * ∑ j : Fin N, Complex.ofReal (partialDeriv j (Δ φ) x) * starRingEnd ℂ (Δ u x) *
        partialDeriv j u x) volume :=
    (continuous_const.mul (continuous_finset_sum Finset.univ fun j _ ↦
      ((Complex.continuous_ofReal.comp
        (ContDiff.partialDeriv hΔφ (m := 0) (by norm_num) j).continuous).mul
          hΔu_conj.continuous).mul
            (ContDiff.partialDeriv hu (m := 0) (by norm_num) j).continuous)
      ).integrable_of_hasCompactSupport
      (hasCompactSupport_finset_sum Finset.univ fun j _ ↦
        (hasCompactSupport_ofReal
          (hasCompactSupport_partialDeriv j hΔφ_cs)).mul_right.mul_right).mul_left
  have hI2 : Integrable (fun x ↦
      4 * ∑ j : Fin N, ∑ k : Fin N, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
        starRingEnd ℂ (Δ u x) * partialDeriv j (partialDeriv k u) x) volume :=
    (continuous_const.mul (continuous_finset_sum Finset.univ fun j _ ↦
      continuous_finset_sum Finset.univ fun k _ ↦
        ((Complex.continuous_ofReal.comp
          (ContDiff.partialDeriv (ContDiff.partialDeriv hφ4 (m := 3) (by norm_num) k) (m := 0)
            (by norm_num) j).continuous).mul
          hΔu_conj.continuous).mul
            (ContDiff.partialDeriv (ContDiff.partialDeriv hu (m := 3) (by norm_num) k) (m := 0)
              (by norm_num) j).continuous)).integrable_of_hasCompactSupport
      (hasCompactSupport_finset_sum Finset.univ fun j _ ↦
        hasCompactSupport_finset_sum Finset.univ fun k _ ↦
          (hasCompactSupport_ofReal (hasCompactSupport_partialDeriv j
            (hasCompactSupport_partialDeriv_of_gradient hsupp k))).mul_right.mul_right).mul_left
  have hI3 : Integrable
      (fun x ↦ Complex.ofReal (Δ (Δ φ) x) * starRingEnd ℂ (Δ u x) * u x) volume :=
    (((Complex.continuous_ofReal.comp hΔ2φ.continuous).mul hΔu_conj.continuous).mul
      hu.continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_ofReal hΔ2φ_cs).mul_right.mul_right)
  have hsplit : (fun x ↦ starRingEnd ℂ (Δ u x) * Δ (morawetzAction N φ u) x) =
      fun x ↦ (starRingEnd ℂ (Δ u x) * morawetzAction N φ (Δ u) x +
          4 * ∑ j : Fin N, Complex.ofReal (partialDeriv j (Δ φ) x) * starRingEnd ℂ (Δ u x) *
            partialDeriv j u x) +
        (4 * ∑ j : Fin N, ∑ k : Fin N, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            starRingEnd ℂ (Δ u x) * partialDeriv j (partialDeriv k u) x +
          Complex.ofReal (Δ (Δ φ) x) * starRingEnd ℂ (Δ u x) * u x) := by
    funext x
    have hB : (∑ j : Fin N, starRingEnd ℂ (Δ u x) *
        (4 * (Complex.ofReal (partialDeriv j (Δ φ) x) * partialDeriv j u x))) =
        4 * ∑ j : Fin N, Complex.ofReal (partialDeriv j (Δ φ) x) * starRingEnd ℂ (Δ u x) *
          partialDeriv j u x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hC : (∑ j : Fin N, ∑ k : Fin N, starRingEnd ℂ (Δ u x) *
        (4 * (Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          partialDeriv j (partialDeriv k u) x))) =
        4 * ∑ j : Fin N, ∑ k : Fin N, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          starRingEnd ℂ (Δ u x) * partialDeriv j (partialDeriv k u) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    conv_lhs =>
      rw [laplacian_morawetzAction hφ4 hu3 x]
      simp only [mul_add, Finset.mul_sum]
      rw [hB, hC]
    ring
  have hint_split : ∫ x, starRingEnd ℂ (Δ u x) * Δ (morawetzAction N φ u) x =
      (∫ x, starRingEnd ℂ (Δ u x) * morawetzAction N φ (Δ u) x) +
        (∫ x, 4 * ∑ j : Fin N, Complex.ofReal (partialDeriv j (Δ φ) x) *
          starRingEnd ℂ (Δ u x) * partialDeriv j u x) +
        ((∫ x, 4 * ∑ j : Fin N, ∑ k : Fin N,
            Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
              starRingEnd ℂ (Δ u x) * partialDeriv j (partialDeriv k u) x) +
          ∫ x, Complex.ofReal (Δ (Δ φ) x) * starRingEnd ℂ (Δ u x) * u x) := by
    rw [← integral_add hI0 hI1, ← integral_add hI2 hI3]
    have hI01 : Integrable (fun x ↦
        starRingEnd ℂ (Δ u x) * morawetzAction N φ (Δ u) x +
          4 * ∑ j : Fin N, Complex.ofReal (partialDeriv j (Δ φ) x) * starRingEnd ℂ (Δ u x) *
            partialDeriv j u x) volume := hI0.add hI1
    have hI23 : Integrable (fun x ↦
        4 * ∑ j : Fin N, ∑ k : Fin N, Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
            starRingEnd ℂ (Δ u x) * partialDeriv j (partialDeriv k u) x +
          Complex.ofReal (Δ (Δ φ) x) * starRingEnd ℂ (Δ u x) * u x) volume := hI2.add hI3
    rw [← integral_add hI01 hI23]
    exact integral_congr_ae (.of_forall fun x ↦ congrFun hsplit x)
  rw [hIBP0, hint_split]
  have hskew : (∫ x, starRingEnd ℂ (Δ u x) * morawetzAction N φ (Δ u) x).re = 0 :=
    re_integral_conj_mul_morawetzAction_eq_zero (hφ.of_le (by norm_num)) hsupp
      (hΔu.of_le (by norm_num))
  have hsum_B : ∫ x, 4 * ∑ j : Fin N, Complex.ofReal (partialDeriv j (Δ φ) x) *
      starRingEnd ℂ (Δ u x) * partialDeriv j u x =
      4 * ∑ j : Fin N, ∫ x, Complex.ofReal (partialDeriv j (Δ φ) x) *
        starRingEnd ℂ (Δ u x) * partialDeriv j u x := by
    have hint_j : ∀ j : Fin N, Integrable (fun x ↦
        Complex.ofReal (partialDeriv j (Δ φ) x) * starRingEnd ℂ (Δ u x) *
          partialDeriv j u x) volume :=
      fun j ↦
        (((Complex.continuous_ofReal.comp
          (ContDiff.partialDeriv hΔφ (m := 0) (by norm_num) j).continuous).mul
            hΔu_conj.continuous).mul
              (ContDiff.partialDeriv hu (m := 0) (by norm_num) j).continuous
          ).integrable_of_hasCompactSupport
                ((hasCompactSupport_ofReal
                  (hasCompactSupport_partialDeriv j hΔφ_cs)).mul_right.mul_right)
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ ↦ hint_j j)]
  have hsum_C : ∫ x, 4 * ∑ j : Fin N, ∑ k : Fin N,
      Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
        starRingEnd ℂ (Δ u x) * partialDeriv j (partialDeriv k u) x =
      4 * ∑ j : Fin N, ∑ k : Fin N, ∫ x,
        Complex.ofReal (partialDeriv j (partialDeriv k φ) x) *
          starRingEnd ℂ (Δ u x) * partialDeriv j (partialDeriv k u) x := by
    have hint_jk : ∀ j k : Fin N, Integrable (fun x ↦
        Complex.ofReal (partialDeriv j (partialDeriv k φ) x) * starRingEnd ℂ (Δ u x) *
          partialDeriv j (partialDeriv k u) x) volume := fun j k ↦
      (((Complex.continuous_ofReal.comp
        (ContDiff.partialDeriv (ContDiff.partialDeriv hφ4 (m := 3) (by norm_num) k) (m := 0)
          (by norm_num) j).continuous).mul hΔu_conj.continuous).mul
          (ContDiff.partialDeriv (ContDiff.partialDeriv hu (m := 3) (by norm_num) k) (m := 0)
            (by norm_num) j).continuous).integrable_of_hasCompactSupport
              ((hasCompactSupport_ofReal (hasCompactSupport_partialDeriv j
                (hasCompactSupport_partialDeriv_of_gradient hsupp k))).mul_right.mul_right)
    rw [integral_const_mul,
      integral_finsetSum Finset.univ (fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k)]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum Finset.univ (fun k _ ↦ hint_jk j k)
  have hA := biharmonic_commutator_termA hΔ2φ hΔ2φ_cs (hu.of_le (by norm_num))
  have hB := biharmonic_commutator_termB (hΔφ.of_le (by norm_num)) hΔφ_cs hu3
  have hC := biharmonic_commutator_termC hφ hsupp hu
  simp only [Complex.add_re]
  rw [hskew, zero_add, hsum_B, hsum_C]
  have hre4 : ∀ z : ℂ, (4 * z).re = 4 * z.re := fun z ↦ by
    change (Complex.ofReal 4 * z).re = 4 * z.re; exact Complex.re_ofReal_mul 4 z
  rw [hre4, hre4]
  linarith

/-! ### Concrete Virial-Cutoff and Gaussian Witness -/

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 5)` instantiating
`biharmonic_morawetz_commutator_re_eq` with the smooth radial cutoff `virialCutoff 5 1`
and the complex Gaussian `fun x ↦ Complex.exp (-(‖x‖ : ℂ) ^ 2)` (`SchwartzMap.gaussian`). -/
theorem biharmonic_morawetz_commutator_re_eq_virialCutoff_witness :
    ContDiff ℝ 6 (virialCutoff 5 1) ∧
      HasCompactSupport (∇ (virialCutoff 5 1)) ∧
      ContDiff ℝ 4 (fun x : EuclideanSpace ℝ (Fin 5) ↦ Complex.exp (-(‖x‖ : ℂ) ^ 2)) ∧
      Complex.exp (-(‖(0 : EuclideanSpace ℝ (Fin 5))‖ : ℂ) ^ 2) = 1 ∧
      2 * (∫ x : EuclideanSpace ℝ (Fin 5),
        starRingEnd ℂ
            (Δ (Δ (fun y : EuclideanSpace ℝ (Fin 5) ↦ Complex.exp (-(‖y‖ : ℂ) ^ 2))) x) *
          morawetzAction 5 (virialCutoff 5 1)
            (fun y ↦ Complex.exp (-(‖y‖ : ℂ) ^ 2)) x).re =
        -4 * (∑ j : Fin 5, ∑ k : Fin 5, ∫ x : EuclideanSpace ℝ (Fin 5),
            Complex.ofReal (fderiv ℝ (fderiv ℝ (Δ (virialCutoff 5 1))) x
              (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) *
              fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 5) ↦ Complex.exp (-(‖y‖ : ℂ) ^ 2)) x
                (EuclideanSpace.single j 1) *
              starRingEnd ℂ (fderiv ℝ
                (fun y : EuclideanSpace ℝ (Fin 5) ↦ Complex.exp (-(‖y‖ : ℂ) ^ 2)) x
                (EuclideanSpace.single k 1))).re +
        (∫ x : EuclideanSpace ℝ (Fin 5),
          Δ (Δ (Δ (virialCutoff 5 1))) x *
            ‖Complex.exp (-(‖x‖ : ℂ) ^ 2)‖ ^ 2) +
        8 * (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∫ x : EuclideanSpace ℝ (Fin 5),
            Complex.ofReal (fderiv ℝ (fderiv ℝ (virialCutoff 5 1)) x
              (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) *
              fderiv ℝ (fun y ↦
                fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 5) ↦ Complex.exp (-(‖z‖ : ℂ) ^ 2)) y
                  (EuclideanSpace.single k 1)) x (EuclideanSpace.single i 1) *
              starRingEnd ℂ (fderiv ℝ (fun y ↦
                fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 5) ↦ Complex.exp (-(‖z‖ : ℂ) ^ 2)) y
                  (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1))).re -
        2 * ∫ x : EuclideanSpace ℝ (Fin 5),
          Δ (Δ (virialCutoff 5 1)) x *
            ∑ j : Fin 5,
              ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 5) ↦ Complex.exp (-(‖y‖ : ℂ) ^ 2)) x
                (EuclideanSpace.single j 1)‖ ^ 2 := by
  have hφ : ContDiff ℝ 6 (virialCutoff 5 1) := (contDiff_virialCutoff zero_lt_one).of_le (by simp)
  have hsupp : HasCompactSupport (∇ (virialCutoff 5 1)) :=
    hasCompactSupport_gradient_virialCutoff zero_lt_one
  let g : SchwartzMap (EuclideanSpace ℝ (Fin 5)) ℂ :=
    SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
  have hu_eq : (g : EuclideanSpace ℝ (Fin 5) → ℂ) = fun x ↦ Complex.exp (-(‖x‖ : ℂ) ^ 2) := by
    funext x; simp [g, SchwartzMap.gaussian_apply]
  have hu : ContDiff ℝ 4 (fun x : EuclideanSpace ℝ (Fin 5) ↦ Complex.exp (-(‖x‖ : ℂ) ^ 2)) := by
    rw [← hu_eq]
    exact (g.smooth (⊤ : ℕ∞)).of_le (by simp)
  exact ⟨hφ, hsupp, hu, by simp, biharmonic_morawetz_commutator_re_eq hφ hsupp hu⟩

end BiharmonicSchrodinger
