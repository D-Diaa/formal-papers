module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.SteinEpigraph
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Derivative Expansion and Homogeneous Taylor Bounds for Stein's Epigraph Operator

This module develops differentiation under the integral sign on `hypograph3 φ`, the inductive
derivative expansion `SteinDerivTerm` of `u (steinReflectMap φ M t x)`, and the `t₀ = 1` Taylor
remainder estimate yielding purely homogeneous exact-order pointwise derivative bounds for
`steinEpigraphExt φ M N u` whenever `|α| ≤ N + 1`.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace MeasureTheory

section SteinTaylorBounds

private abbrev Euclid2 := EuclideanSpace ℝ (Fin 2)

private theorem lipschitzWith_of_profile {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) : LipschitzWith M.toNNReal φ :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM]
    exact hφ a b

private theorem tangentialCoord_eq (y : Euclid3) :
    PaperLib.Analysis.Sobolev.tangentialCoord y = tangentialCoord y := by
  ext i
  rw [tangentialCoord_apply]
  rfl

private theorem hypograph_eq (φ : Euclid2 → ℝ) :
    PaperLib.Analysis.Sobolev.hypograph φ = hypograph3 φ := by
  ext y
  rw [mem_hypograph3, ← tangentialCoord_eq y]
  rfl

private theorem partialDerivReal_fn_eq (j : Fin 3) :
    partialDerivReal j = PaperLib.Analysis.Sobolev.coordPartialDeriv j := by
  ext f x
  rw [partialDerivReal_apply]
  rfl

private theorem multiIndexPartialDeriv_eq (α : Fin 3 → ℕ) (f : Euclid3 → ℝ) :
    multiIndexPartialDeriv α f = PaperLib.Analysis.Sobolev.multiIndexPartialDeriv α f := by
  rw [multiIndexPartialDeriv_def, partialDerivReal_fn_eq 0, partialDerivReal_fn_eq 1,
    partialDerivReal_fn_eq 2]
  rfl

private abbrev steinRegDist' (φ : Euclid2 → ℝ) (M : ℝ) (y : Euclid3) : ℝ :=
  PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal y

private theorem steinRegDist'_pos {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {y : Euclid3} (hy : y ∈ hypograph3 φ) :
    0 < steinRegDist' φ M y :=
  PaperLib.Analysis.Sobolev.steinRegDist_pos (lipschitzWith_of_profile hM.le hφ)
    ((hypograph_eq φ).symm ▸ hy)

private theorem contDiffOn_steinRegDist' {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) :
    ContDiffOn ℝ ∞ (steinRegDist' φ M) (hypograph3 φ) := by
  rw [← hypograph_eq φ]
  exact PaperLib.Analysis.Sobolev.contDiffOn_steinRegDist (lipschitzWith_of_profile hM.le hφ)

private theorem exists_steinRegDist'_deriv_bound {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (α : Fin 3 → ℕ) :
    ∃ C ≥ 0, ∀ y ∈ hypograph3 φ,
      |multiIndexPartialDeriv α (steinRegDist' φ M) y| ≤
        C * (steinRegDist' φ M y) ^ (1 - (multiIndexAbs α : ℤ)) := by
  obtain ⟨C, hC, hbd⟩ := PaperLib.Analysis.Sobolev.exists_steinRegDist_deriv_bound 2 M.toNNReal α
  refine ⟨C, hC, fun y hy ↦ ?_⟩
  have h := hbd (lipschitzWith_of_profile hM.le hφ) y ((hypograph_eq φ).symm ▸ hy)
  rw [← Nat.cast_sum] at h
  have hsum : (∑ i : Fin 3, α i) = multiIndexAbs α := rfl
  have hfn : (PaperLib.Analysis.Sobolev.multiIndexPartialDeriv α
      (PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal) y) =
      multiIndexPartialDeriv α (steinRegDist' φ M) y :=
    (congrFun (multiIndexPartialDeriv_eq α (steinRegDist' φ M)) y).symm
  simpa [steinRegDist', hsum, hfn] using h

private theorem contDiffOn_steinReflectMap_prod {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) :
    ContDiffOn ℝ ∞ (fun p : Euclid3 × ℝ ↦ steinReflectMap φ M p.2 p.1)
      (hypograph3 φ ×ˢ univ) := by
  have heq : (fun p : Euclid3 × ℝ ↦ steinReflectMap φ M p.2 p.1) =
      fun p ↦ p.1 + (p.2 * steinRegDist' φ M p.1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    funext fun p ↦ steinReflectMap_def φ M p.2 p.1
  rw [heq]
  have hδ : ContDiffOn ℝ ∞ (fun p : Euclid3 × ℝ ↦ steinRegDist' φ M p.1)
      (hypograph3 φ ×ˢ univ) :=
    (contDiffOn_steinRegDist' hM hφ).comp contDiffOn_fst (fun _ hp ↦ hp.1)
  exact contDiffOn_fst.add ((contDiffOn_snd.mul hδ).smul contDiffOn_const)

private theorem contDiffOn_steinReflectMap_x {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (t : ℝ) :
    ContDiffOn ℝ ∞ (steinReflectMap φ M t) (hypograph3 φ) := by
  have heq : steinReflectMap φ M t =
      fun y : Euclid3 ↦
        y + (t * steinRegDist' φ M y) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    funext fun y ↦ steinReflectMap_def φ M t y
  rw [heq]
  exact contDiffOn_id.add
    ((contDiffOn_const.mul (contDiffOn_steinRegDist' hM hφ)).smul contDiffOn_const)

/-- For fixed `x`, the reflection curve `s ↦ steinReflectMap φ M s x` is globally `C^∞`. -/
theorem contDiff_steinReflectMap_t {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (x : Euclid3) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ steinReflectMap φ M s x) := by
  have heq : (fun s : ℝ ↦ steinReflectMap φ M s x) =
      fun s ↦ x + (s * steinRegDist' φ M x) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    funext fun s ↦ steinReflectMap_def φ M s x
  rw [heq]
  exact contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)

/-! ### Differentiation under the integral sign on `hypograph3 φ` -/

private theorem contDiffOn_and_partialDerivReal_integral_Icc {φ : Euclid2 → ℝ}
    (hφc : Continuous φ) {g : Euclid3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (hypograph3 φ ×ˢ univ))
    {w : ℝ → ℝ} (hwc : Continuous w) (hwsupp : tsupport w ⊆ Icc (1 : ℝ) 2) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t : ℝ, g (x, t) * w t) (hypograph3 φ) ∧
      ∀ (j : Fin 3) {x : Euclid3}, x ∈ hypograph3 φ →
        partialDerivReal j (fun y ↦ ∫ t : ℝ, g (y, t) * w t) x =
          ∫ t : ℝ, partialDerivReal j (fun y ↦ g (y, t)) x * w t := by
  let K : Set ℝ := Icc (1 : ℝ) 2
  have hKmeas : MeasurableSet K := measurableSet_Icc
  have hKcomp : IsCompact K := isCompact_Icc
  let μK : Measure K := volume.comap ((↑) : K → ℝ)
  have hfin : IsFiniteMeasure μK :=
    ⟨by rw [(MeasurableEmbedding.subtype_coe hKmeas).comap_apply, image_univ, Subtype.range_coe]
        exact measure_Icc_lt_top⟩
  have hcompSp : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
  have hwint : Integrable (fun t : K ↦ w t.1) μK :=
    integrableOn_univ.1 ((hwc.comp continuous_subtype_val).continuousOn.integrableOn_compact
      isCompact_univ)
  have hWopen : IsOpen (hypograph3 φ ×ˢ (univ : Set ℝ)) :=
    (isOpen_hypograph3 hφc).prod isOpen_univ
  have heq_int : ∀ x : Euclid3, (∫ t : ℝ, g (x, t) * w t) =
      ∫ t : K, w t.1 • g (x, t.1) ∂μK := by
    intro x
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun t ht ↦ by
        have h0 : w t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hwsupp hm)
        simp [h0],
      ← integral_subtype_comap hKmeas]
    congr 1; ext t; simp [smul_eq_mul, mul_comm]
  have hcd : ContDiffOn ℝ ∞ (fun x ↦ ∫ t : K, w t.1 • g (x, t.1) ∂μK) (hypograph3 φ) :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μK) (ι := ((↑) : K → ℝ))
      (W := hypograph3 φ ×ˢ univ) hwint continuous_subtype_val hWopen hg
      fun x hx _ ↦ ⟨hx, mem_univ _⟩
  refine ⟨by simpa [heq_int] using hcd, fun j x hx ↦ ?_⟩
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := μK) (ι := ((↑) : K → ℝ))
    (W := hypograph3 φ ×ˢ univ) hwint continuous_subtype_val hWopen (hg.of_le (by simp))
    (x₀ := x) fun _ ↦ ⟨hx, mem_univ _⟩
  have hDcont : ContinuousOn (fun p : Euclid3 × ℝ ↦ fderiv ℝ (fun y ↦ g (y, p.2)) p.1)
      (hypograph3 φ ×ˢ univ) :=
    ((hg.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).fderiv_partial_of_isOpen (m := 0)
      hWopen).continuousOn
  have hintD : Integrable (fun t : K ↦ w t.1 • fderiv ℝ (fun y ↦ g (y, t.1)) x) μK :=
    TauCeti.integrable_smul_of_continuousOn hwint continuous_subtype_val hDcont
      fun _ ↦ ⟨hx, mem_univ _⟩
  have hfn_eq : (fun y ↦ ∫ t : ℝ, g (y, t) * w t) =
      fun y ↦ ∫ t : K, w t.1 • g (y, t.1) ∂μK := funext heq_int
  rw [hfn_eq, partialDerivReal_apply, hfd.fderiv,
    ContinuousLinearMap.integral_apply hintD (EuclideanSpace.single j 1)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun t ht ↦ by
      have h0 : w t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hwsupp hm)
      simp [h0],
    ← integral_subtype_comap hKmeas]
  congr 1; ext t
  simp [_root_.smul_apply, smul_eq_mul, partialDerivReal_apply, mul_comm]

private theorem contDiffOn_partialDerivReal_fst {φ : Euclid2 → ℝ} (hφc : Continuous φ)
    {g : Euclid3 × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (hypograph3 φ ×ˢ univ)) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : Euclid3 × ℝ ↦ partialDerivReal j (fun y ↦ g (y, p.2)) p.1)
      (hypograph3 φ ×ˢ univ) := by
  have hWopen : IsOpen (hypograph3 φ ×ˢ (univ : Set ℝ)) :=
    (isOpen_hypograph3 hφc).prod isOpen_univ
  have heq : EqOn (fun p : Euclid3 × ℝ ↦ partialDerivReal j (fun y ↦ g (y, p.2)) p.1)
      (fun p : Euclid3 × ℝ ↦ fderiv ℝ g p (EuclideanSpace.single j 1, (0 : ℝ)))
      (hypograph3 φ ×ˢ univ) := by
    intro p hp
    have hfd_g : HasFDerivAt g (fderiv ℝ g p) p :=
      ((hg.contDiffAt (hWopen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hpair : HasFDerivAt (fun y : Euclid3 ↦ (y, p.2))
        ((ContinuousLinearMap.id ℝ Euclid3).prod 0) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hcomp : HasFDerivAt (fun y : Euclid3 ↦ g (y, p.2))
        ((fderiv ℝ g p).comp ((ContinuousLinearMap.id ℝ Euclid3).prod 0)) p.1 :=
      hfd_g.comp p.1 hpair
    dsimp only
    rw [partialDerivReal_apply, hcomp.fderiv]
    simp
  let ev : ((Euclid3 × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1, (0 : ℝ))
  exact (ev.contDiff.comp_contDiffOn (hg.fderiv_of_isOpen hWopen (by simp))).congr heq

private theorem iterate_partialDerivReal_integral_Icc (j : Fin 3) {φ : Euclid2 → ℝ}
    (hφc : Continuous φ) {w : ℝ → ℝ} (hwc : Continuous w) (hwsupp : tsupport w ⊆ Icc (1 : ℝ) 2) :
    ∀ (n : ℕ) {g : Euclid3 × ℝ → ℝ}, ContDiffOn ℝ ∞ g (hypograph3 φ ×ˢ univ) →
      ContDiffOn ℝ ∞ (fun p : Euclid3 × ℝ ↦ (partialDerivReal j)^[n] (fun y ↦ g (y, p.2)) p.1)
        (hypograph3 φ ×ˢ univ) ∧
      EqOn ((partialDerivReal j)^[n] (fun y ↦ ∫ t : ℝ, g (y, t) * w t))
        (fun x ↦ ∫ t : ℝ, (partialDerivReal j)^[n] (fun y ↦ g (y, t)) x * w t)
        (hypograph3 φ)
  | 0, _, hg => ⟨hg, fun _ _ ↦ rfl⟩
  | n + 1, g, hg => by
      obtain ⟨hcd_n, heq_n⟩ := iterate_partialDerivReal_integral_Icc j hφc hwc hwsupp n hg
      have hcd_s := contDiffOn_partialDerivReal_fst hφc hcd_n j
      refine ⟨?_, fun x hx ↦ ?_⟩
      · refine hcd_s.congr fun p _ ↦ ?_
        rw [Function.iterate_succ_apply']
      · rw [Function.iterate_succ_apply']
        have hloc : (partialDerivReal j)^[n] (fun y ↦ ∫ t : ℝ, g (y, t) * w t) =ᶠ[𝓝 x]
            fun y ↦ ∫ t : ℝ, (partialDerivReal j)^[n] (fun z ↦ g (z, t)) y * w t :=
          eventuallyEq_iff_exists_mem.mpr ⟨hypograph3 φ, (isOpen_hypograph3 hφc).mem_nhds hx, heq_n⟩
        rw [partialDerivReal_congr_of_eventuallyEq hloc j,
          (contDiffOn_and_partialDerivReal_integral_Icc hφc hcd_n hwc hwsupp).2 j hx]
        congr 1; ext t; rw [Function.iterate_succ_apply']

/-- Smoothness of `steinEpigraphExt φ M N u` on `hypograph3 φ` and differentiation under
the integral sign. -/
theorem contDiffOn_steinEpigraphExt_hypograph {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (N : ℕ) {u : Euclid3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞ (steinEpigraphExt φ M N u) (hypograph3 φ) ∧
      ∀ (α : Fin 3 → ℕ) {x : Euclid3}, x ∈ hypograph3 φ →
        multiIndexPartialDeriv α (steinEpigraphExt φ M N u) x =
          ∫ t : ℝ, multiIndexPartialDeriv α (fun y ↦ u (steinReflectMap φ M t y)) x *
            steinMomentKernel N t := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hsupp : tsupport (steinMomentKernel N) ⊆ Icc (1 : ℝ) 2 :=
    (tsupport_steinMomentKernel_subset N).trans Ioo_subset_Icc_self
  have hΦ : ContDiffOn ℝ ∞ (fun p : Euclid3 × ℝ ↦ steinReflectMap φ M p.2 p.1)
      (hypograph3 φ ×ˢ univ) := contDiffOn_steinReflectMap_prod hM hφ
  have hg : ContDiffOn ℝ ∞ (fun p : Euclid3 × ℝ ↦ u (steinReflectMap φ M p.2 p.1))
      (hypograph3 φ ×ˢ univ) := hu.comp_contDiffOn hΦ
  have hcd_int := (contDiffOn_and_partialDerivReal_integral_Icc hφc hg
    (contDiff_steinMomentKernel N).continuous hsupp).1
  have heq_ext : EqOn (steinEpigraphExt φ M N u)
      (fun x ↦ ∫ t : ℝ, u (steinReflectMap φ M t x) * steinMomentKernel N t) (hypograph3 φ) :=
    fun _ hx ↦ steinEpigraphExt_of_mem_hypograph3 φ M N u hx
  refine ⟨hcd_int.congr heq_ext, fun α x hx ↦ ?_⟩
  rw [multiIndexPartialDeriv_eqOn_of_eqOn (isOpen_hypograph3 hφc) α heq_ext hx]
  obtain ⟨hg2, heq2⟩ := iterate_partialDerivReal_integral_Icc 2 hφc
    (contDiff_steinMomentKernel N).continuous hsupp (α 2) hg
  obtain ⟨hg1, heq1⟩ := iterate_partialDerivReal_integral_Icc 1 hφc
    (contDiff_steinMomentKernel N).continuous hsupp (α 1) hg2
  obtain ⟨_, heq0⟩ := iterate_partialDerivReal_integral_Icc 0 hφc
    (contDiff_steinMomentKernel N).continuous hsupp (α 0) hg1
  have h21 : EqOn ((partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2]
      (fun y ↦ ∫ t : ℝ, u (steinReflectMap φ M t y) * steinMomentKernel N t)))
      (fun y ↦ ∫ t : ℝ, (partialDerivReal 1)^[α 1]
        ((partialDerivReal 2)^[α 2] (fun z ↦ u (steinReflectMap φ M t z))) y *
          steinMomentKernel N t) (hypograph3 φ) := by
    intro y hy
    have h1 := multiIndexPartialDeriv_eqOn_of_eqOn (isOpen_hypograph3 hφc) ![0, α 1, 0] heq2 hy
    simpa [multiIndexPartialDeriv_def] using h1.trans (heq1 hy)
  have h012 : EqOn ((partialDerivReal 0)^[α 0] ((partialDerivReal 1)^[α 1]
      ((partialDerivReal 2)^[α 2]
        (fun y ↦ ∫ t : ℝ, u (steinReflectMap φ M t y) * steinMomentKernel N t))))
      (fun y ↦ ∫ t : ℝ, (partialDerivReal 0)^[α 0] ((partialDerivReal 1)^[α 1]
        ((partialDerivReal 2)^[α 2] (fun z ↦ u (steinReflectMap φ M t z)))) y *
          steinMomentKernel N t) (hypograph3 φ) := by
    intro y hy
    have h0 := multiIndexPartialDeriv_eqOn_of_eqOn (isOpen_hypograph3 hφc) ![α 0, 0, 0] h21 hy
    simpa [multiIndexPartialDeriv_def] using h0.trans (heq0 hy)
  exact h012 hx

/-! ### Inductive derivative expansion of `u(T_t x)` -/

/-- Combinatorial term `t^r · ∂^β u(T_t x) · ∏_{γ ∈ γs} ∂^γ δ*(x)` appearing in the
inductive expansion of `∂^α (u ∘ T_t)`. -/
structure SteinDerivTerm where
  /-- Power of the reflection parameter `t`. -/
  r : ℕ
  /-- Multi-index derivative order applied to `u`. -/
  β : Fin 3 → ℕ
  /-- List of multi-index derivative orders applied to `δ*`. -/
  γs : List (Fin 3 → ℕ)

/-- Pointwise evaluation of a `SteinDerivTerm`. -/
def SteinDerivTerm.eval (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ) (u : Euclid3 → ℝ)
    (t : ℝ) (x : Euclid3) (τ : SteinDerivTerm) : ℝ :=
  t ^ τ.r * multiIndexPartialDeriv τ.β u (steinReflectMap φ M t x) *
    (τ.γs.map fun γ ↦
      multiIndexPartialDeriv γ (PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal) x).prod

/-- Unfolding of `SteinDerivTerm.eval`. -/
theorem SteinDerivTerm.eval_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ) (u : Euclid3 → ℝ)
    (t : ℝ) (x : Euclid3) (τ : SteinDerivTerm) :
    τ.eval φ M u t x =
      t ^ τ.r * multiIndexPartialDeriv τ.β u (steinReflectMap φ M t x) *
        (τ.γs.map fun γ ↦
          multiIndexPartialDeriv γ (PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal) x).prod :=
  by rfl

/-- Total excess order `∑_{γ ∈ γs} (|γ| - 1)` of a `SteinDerivTerm`. -/
def SteinDerivTerm.excess (τ : SteinDerivTerm) : ℕ :=
  (τ.γs.map fun γ ↦ multiIndexAbs γ - 1).sum

/-- Unfolding of `SteinDerivTerm.excess`. -/
theorem SteinDerivTerm.excess_def (τ : SteinDerivTerm) :
    τ.excess = (τ.γs.map fun γ ↦ multiIndexAbs γ - 1).sum := by rfl

/-- Excess order of a term with no `δ*` derivative factors vanishes. -/
@[simp] theorem SteinDerivTerm.excess_nil (r : ℕ) (β : Fin 3 → ℕ) :
    SteinDerivTerm.excess ⟨r, β, []⟩ = 0 := by rfl

/-- Inductive invariants satisfied by every non-leading term in `∂^α (u ∘ T_t)`. -/
def SteinDerivTerm.ValidFor (α : Fin 3 → ℕ) (τ : SteinDerivTerm) : Prop :=
  1 ≤ τ.r ∧
  τ.r = τ.γs.length ∧
  (∀ γ ∈ τ.γs, 1 ≤ multiIndexAbs γ) ∧
  multiIndexAbs τ.β + τ.excess = multiIndexAbs α ∧
  τ.r ≤ multiIndexAbs τ.β

/-- Characterization of `SteinDerivTerm.ValidFor`. -/
theorem SteinDerivTerm.validFor_iff {α : Fin 3 → ℕ} {τ : SteinDerivTerm} :
    τ.ValidFor α ↔
      1 ≤ τ.r ∧
      τ.r = τ.γs.length ∧
      (∀ γ ∈ τ.γs, 1 ≤ multiIndexAbs γ) ∧
      multiIndexAbs τ.β + τ.excess = multiIndexAbs α ∧
      τ.r ≤ multiIndexAbs τ.β := Iff.rfl

private def stepListAux (j : Fin 3) : List (Fin 3 → ℕ) → List (List (Fin 3 → ℕ))
  | [] => []
  | γ :: rest =>
      ((γ + unitMultiIndex j) :: rest) :: (stepListAux j rest).map (γ :: ·)

private def stepTerm (j : Fin 3) (τ : SteinDerivTerm) : List SteinDerivTerm :=
  ⟨τ.r, τ.β + unitMultiIndex j, τ.γs⟩ ::
  ⟨τ.r + 1, τ.β + unitMultiIndex 2, unitMultiIndex j :: τ.γs⟩ ::
  (stepListAux j τ.γs).map (fun γs' ↦ ⟨τ.r, τ.β, γs'⟩)

private theorem partialDerivReal_comp_steinReflectMap {φ : Euclid2 → ℝ} {M t : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {v : Euclid3 → ℝ} (hv : ContDiff ℝ ∞ v)
    (j : Fin 3) {x : Euclid3} (hx : x ∈ hypograph3 φ) :
    partialDerivReal j (fun y ↦ v (steinReflectMap φ M t y)) x =
      partialDerivReal j v (steinReflectMap φ M t x) +
        t * partialDerivReal 2 v (steinReflectMap φ M t x) *
          partialDerivReal j (steinRegDist' φ M) x := by
  have hT := hasFDerivAt_steinReflectMap (t := t) hM hφ hx
  have hv' := (hv.differentiable (by simp) (steinReflectMap φ M t x)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ v (steinReflectMap φ M t y))
      ((fderiv ℝ v (steinReflectMap φ M t x)).comp
        (ContinuousLinearMap.id ℝ Euclid3 +
          (t • fderiv ℝ (steinRegDist' φ M) x).smulRight (EuclideanSpace.single 2 1))) x :=
    hv'.comp x hT
  rw [partialDerivReal_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, map_add, map_smul,
    partialDerivReal_apply]
  ring

private theorem partialDerivReal_listProd_steinRegDist {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (j : Fin 3) :
    ∀ (γs : List (Fin 3 → ℕ)) {x : Euclid3}, x ∈ hypograph3 φ →
      partialDerivReal j
        (fun y ↦ (γs.map fun γ ↦ multiIndexPartialDeriv γ (steinRegDist' φ M) y).prod) x =
        ((stepListAux j γs).map fun γs' ↦
          (γs'.map fun γ ↦ multiIndexPartialDeriv γ (steinRegDist' φ M) x).prod).sum
  | [], x, _ => by simp [stepListAux]
  | γ :: rest, x, hx => by
      have hφc := continuous_of_lipschitz_profile hM.le hφ
      have hopen := isOpen_hypograph3 hφc
      have hcd_δ := contDiffOn_steinRegDist' hM hφ
      have hcd_γ : ContDiffOn ℝ ∞ (multiIndexPartialDeriv γ (steinRegDist' φ M)) (hypograph3 φ) :=
        contDiffOn_multiIndexPartialDeriv hopen γ hcd_δ
      have hcd_rest : ContDiffOn ℝ ∞
          (fun y ↦ (rest.map fun η ↦ multiIndexPartialDeriv η (steinRegDist' φ M) y).prod)
          (hypograph3 φ) := by
        clear hcd_γ
        induction rest with
        | nil => simpa using (contDiffOn_const (c := (1 : ℝ)))
        | cons η rs ih =>
            simpa using (contDiffOn_multiIndexPartialDeriv hopen η hcd_δ).mul ih
      have hmul := partialDerivReal_mul_on hopen hcd_γ hcd_rest j hx
      have hadd : partialDerivReal j (multiIndexPartialDeriv γ (steinRegDist' φ M)) x =
          multiIndexPartialDeriv (γ + unitMultiIndex j) (steinRegDist' φ M) x := by
        rw [add_comm, multiIndexPartialDeriv_add_on hopen (unitMultiIndex j) γ hcd_δ hx,
          multiIndexPartialDeriv_unitMultiIndex]
      have ih := partialDerivReal_listProd_steinRegDist hM hφ j rest hx
      have hmap_sum : ((stepListAux j rest).map (fun γs' ↦
          multiIndexPartialDeriv γ (steinRegDist' φ M) x *
            (γs'.map fun η ↦ multiIndexPartialDeriv η (steinRegDist' φ M) x).prod)).sum =
          multiIndexPartialDeriv γ (steinRegDist' φ M) x *
            ((stepListAux j rest).map fun γs' ↦
              (γs'.map fun η ↦ multiIndexPartialDeriv η (steinRegDist' φ M) x).prod).sum := by
        induction (stepListAux j rest) with
        | nil => simp
        | cons a l ihl => simp [ihl, mul_add]
      change partialDerivReal j (fun y ↦ multiIndexPartialDeriv γ (steinRegDist' φ M) y *
        (rest.map fun η ↦ multiIndexPartialDeriv η (steinRegDist' φ M) y).prod) x = _
      rw [hmul, hadd, ih]
      simp [stepListAux, List.map_map, Function.comp_def, hmap_sum]

private theorem stepListAux_spec (j : Fin 3) :
    ∀ (γs : List (Fin 3 → ℕ)),
      ∀ γs' ∈ stepListAux j γs,
        γs'.length = γs.length ∧
        ((∀ γ ∈ γs, 1 ≤ multiIndexAbs γ) →
          (∀ γ ∈ γs', 1 ≤ multiIndexAbs γ) ∧
          (γs'.map fun γ ↦ multiIndexAbs γ - 1).sum =
            (γs.map fun γ ↦ multiIndexAbs γ - 1).sum + 1) := by
  intro γs
  induction γs with
  | nil => simp [stepListAux]
  | cons γ rest ih =>
      intro γs' hmem
      simp only [stepListAux, List.mem_cons, List.mem_map] at hmem
      rcases hmem with rfl | ⟨rs', hrs', rfl⟩
      · refine ⟨by simp, fun hge ↦ ⟨?_, ?_⟩⟩
        · intro η hη
          simp only [List.mem_cons] at hη
          rcases hη with rfl | hη
          · rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega
          · exact hge η (List.mem_cons_of_mem _ hη)
        · have h1 := hge γ List.mem_cons_self
          simp only [List.map_cons, List.sum_cons, multiIndexAbs_add, multiIndexAbs_unitMultiIndex]
          omega
      · obtain ⟨hlen, himp⟩ := ih rs' hrs'
        refine ⟨by simp [hlen], fun hge ↦ ?_⟩
        obtain ⟨hge', hsum'⟩ := himp (fun η hη ↦ hge η (List.mem_cons_of_mem _ hη))
        refine ⟨?_, ?_⟩
        · intro η hη
          simp only [List.mem_cons] at hη
          rcases hη with rfl | hη
          · exact hge η List.mem_cons_self
          · exact hge' η hη
        · simp only [List.map_cons, List.sum_cons, hsum']; omega

private theorem stepTerm_valid (j : Fin 3) {α : Fin 3 → ℕ} {τ : SteinDerivTerm}
    (hτ : τ.ValidFor α) :
    ∀ τ' ∈ stepTerm j τ, τ'.ValidFor (α + unitMultiIndex j) := by
  rcases hτ with ⟨hr1, hrlen, hge, hsum, hrle⟩
  intro τ' hmem
  simp only [stepTerm, List.mem_cons, List.mem_map] at hmem
  rcases hmem with rfl | rfl | ⟨γs', hγs', rfl⟩
  · refine ⟨hr1, hrlen, hge, ?_, ?_⟩
    · simp only [SteinDerivTerm.excess, multiIndexAbs_add, multiIndexAbs_unitMultiIndex] at hsum ⊢
      omega
    · simp only [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega
  · refine ⟨by dsimp; omega, by simp [hrlen], ?_, ?_, ?_⟩
    · intro γ hγ
      simp only [List.mem_cons] at hγ
      rcases hγ with rfl | hγ
      · simp
      · exact hge γ hγ
    · simp only [SteinDerivTerm.excess, List.map_cons, List.sum_cons,
        multiIndexAbs_add, multiIndexAbs_unitMultiIndex] at hsum ⊢
      omega
    · simp only [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega
  · obtain ⟨hlen, himp⟩ := stepListAux_spec j τ.γs γs' hγs'
    obtain ⟨hge', hsum'⟩ := himp hge
    refine ⟨hr1, by dsimp; omega, hge', ?_, hrle⟩
    simp only [SteinDerivTerm.excess, multiIndexAbs_add, multiIndexAbs_unitMultiIndex] at hsum ⊢
    omega

private theorem contDiffOn_steinDerivTerm_eval {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {u : Euclid3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (t : ℝ) (τ : SteinDerivTerm) :
    ContDiffOn ℝ ∞ (fun y ↦ τ.eval φ M u t y) (hypograph3 φ) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hopen := isOpen_hypograph3 hφc
  have hT := contDiffOn_steinReflectMap_x hM hφ t
  have h1 : ContDiffOn ℝ ∞ (fun y ↦ multiIndexPartialDeriv τ.β u (steinReflectMap φ M t y))
      (hypograph3 φ) :=
    (contDiff_multiIndexPartialDeriv τ.β hu).comp_contDiffOn hT
  have h2 : ContDiffOn ℝ ∞
      (fun y ↦ (τ.γs.map fun γ ↦ multiIndexPartialDeriv γ (steinRegDist' φ M) y).prod)
      (hypograph3 φ) := by
    have hcd_δ := contDiffOn_steinRegDist' hM hφ
    induction τ.γs with
    | nil => simpa using (contDiffOn_const (c := (1 : ℝ)))
    | cons γ rest ih =>
        simpa using (contDiffOn_multiIndexPartialDeriv hopen γ hcd_δ).mul ih
  exact (contDiffOn_const.mul h1).mul h2

private theorem partialDerivReal_steinDerivTerm_eval {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {u : Euclid3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (t : ℝ) (j : Fin 3) (τ : SteinDerivTerm) {x : Euclid3} (hx : x ∈ hypograph3 φ) :
    partialDerivReal j (fun y ↦ τ.eval φ M u t y) x =
      ((stepTerm j τ).map fun τ' ↦ τ'.eval φ M u t x).sum := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hopen := isOpen_hypograph3 hφc
  have hT := contDiffOn_steinReflectMap_x hM hφ t
  have huβ := contDiff_multiIndexPartialDeriv τ.β hu
  have h1 : ContDiffOn ℝ ∞ (fun y ↦ multiIndexPartialDeriv τ.β u (steinReflectMap φ M t y))
      (hypograph3 φ) := huβ.comp_contDiffOn hT
  have h2 : ContDiffOn ℝ ∞
      (fun y ↦ (τ.γs.map fun γ ↦ multiIndexPartialDeriv γ (steinRegDist' φ M) y).prod)
      (hypograph3 φ) := by
    have hcd_δ := contDiffOn_steinRegDist' hM hφ
    induction τ.γs with
    | nil => simpa using (contDiffOn_const (c := (1 : ℝ)))
    | cons γ rest ih =>
        simpa using (contDiffOn_multiIndexPartialDeriv hopen γ hcd_δ).mul ih
  have hmul := partialDerivReal_mul_on hopen ((contDiffOn_const (c := t ^ τ.r)).mul h1) h2 j hx
  have hcmul := partialDerivReal_const_mul_on hopen h1 (t ^ τ.r) j hx
  have hcomp := partialDerivReal_comp_steinReflectMap (t := t) hM hφ huβ j hx
  have hprod := partialDerivReal_listProd_steinRegDist hM hφ j τ.γs hx
  have hβj : partialDerivReal j (multiIndexPartialDeriv τ.β u) =
      multiIndexPartialDeriv (τ.β + unitMultiIndex j) u := by
    ext z
    rw [add_comm, multiIndexPartialDeriv_add_on isOpen_univ (unitMultiIndex j) τ.β hu.contDiffOn
      (mem_univ z), multiIndexPartialDeriv_unitMultiIndex]
  have hβ2 : partialDerivReal 2 (multiIndexPartialDeriv τ.β u) =
      multiIndexPartialDeriv (τ.β + unitMultiIndex 2) u := by
    ext z
    rw [add_comm, multiIndexPartialDeriv_add_on isOpen_univ (unitMultiIndex 2) τ.β hu.contDiffOn
      (mem_univ z), multiIndexPartialDeriv_unitMultiIndex]
  have hsum_c : ∀ (c : ℝ) (ls : List (List (Fin 3 → ℕ))),
      c * (ls.map fun γs' ↦
        (γs'.map fun γ ↦ multiIndexPartialDeriv γ (steinRegDist' φ M) x).prod).sum =
      (ls.map fun γs' ↦
        c * (γs'.map fun γ ↦ multiIndexPartialDeriv γ (steinRegDist' φ M) x).prod).sum := by
    intro c ls
    induction ls with
    | nil => simp
    | cons a l ih => simp [ih, mul_add]
  change partialDerivReal j (fun y ↦
      (t ^ τ.r * multiIndexPartialDeriv τ.β u (steinReflectMap φ M t y)) *
        (τ.γs.map fun γ ↦ multiIndexPartialDeriv γ (steinRegDist' φ M) y).prod) x = _
  rw [hmul, hcmul, hcomp, hprod, hβj, hβ2]
  simp only [stepTerm, SteinDerivTerm.eval, List.map_cons, List.map_map, List.sum_cons,
    Function.comp_def, List.prod_cons, multiIndexPartialDeriv_unitMultiIndex]
  rw [hsum_c]
  rw [pow_succ]
  ring

/-- Inductive derivative expansion of `∂^α (u ∘ T_t)` on `hypograph3 φ`. -/
theorem exists_steinDerivTerms (α : Fin 3 → ℕ) :
    ∃ L : List SteinDerivTerm,
      (∀ τ ∈ L, τ.ValidFor α) ∧
      ∀ {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}, 0 < M → (∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) →
        ∀ {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ (t : ℝ) {x : Euclid3}, x ∈ hypograph3 φ →
          multiIndexPartialDeriv α (fun y ↦ u (steinReflectMap φ M t y)) x =
            multiIndexPartialDeriv α u (steinReflectMap φ M t x) +
              (L.map fun τ ↦ τ.eval φ M u t x).sum := by
  have hstep : ∀ (β : Fin 3 → ℕ) (L : List SteinDerivTerm),
      (∀ τ ∈ L, τ.ValidFor β) →
      (∀ {φ : Euclid2 → ℝ} {M : ℝ}, 0 < M → (∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) →
        ∀ {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ (t : ℝ) {x : Euclid3}, x ∈ hypograph3 φ →
          multiIndexPartialDeriv β (fun y ↦ u (steinReflectMap φ M t y)) x =
            multiIndexPartialDeriv β u (steinReflectMap φ M t x) +
              (L.map fun τ ↦ τ.eval φ M u t x).sum) →
      ∀ j : Fin 3,
      ∃ L' : List SteinDerivTerm,
        (∀ τ ∈ L', τ.ValidFor (β + unitMultiIndex j)) ∧
        ∀ {φ : Euclid2 → ℝ} {M : ℝ}, 0 < M → (∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) →
          ∀ {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ (t : ℝ) {x : Euclid3}, x ∈ hypograph3 φ →
            multiIndexPartialDeriv (β + unitMultiIndex j) (fun y ↦ u (steinReflectMap φ M t y)) x =
              multiIndexPartialDeriv (β + unitMultiIndex j) u (steinReflectMap φ M t x) +
                (L'.map fun τ ↦ τ.eval φ M u t x).sum := by
    intro β L hLv hLeq j
    let τ₀ : SteinDerivTerm := ⟨1, β + unitMultiIndex 2, [unitMultiIndex j]⟩
    refine ⟨τ₀ :: L.flatMap (stepTerm j), ?_, ?_⟩
    · intro τ hτ
      simp only [List.mem_cons, List.mem_flatMap] at hτ
      rcases hτ with rfl | ⟨τ₁, hτ₁, hτ'⟩
      · refine ⟨le_rfl, rfl, fun γ hγ ↦ ?_, ?_, ?_⟩
        · simp only [τ₀, List.mem_singleton] at hγ; subst hγ; simp
        · simp [τ₀, SteinDerivTerm.excess, multiIndexAbs_add]
        · simp [τ₀, multiIndexAbs_add]
      · exact stepTerm_valid j (hLv τ₁ hτ₁) τ hτ'
    · intro φ M hM hφ u hu t x hx
      have hφc := continuous_of_lipschitz_profile hM.le hφ
      have hopen := isOpen_hypograph3 hφc
      have hT := contDiffOn_steinReflectMap_x hM hφ t
      have hcomp_cd : ContDiffOn ℝ ∞ (fun y ↦ u (steinReflectMap φ M t y)) (hypograph3 φ) :=
        hu.comp_contDiffOn hT
      rw [add_comm β (unitMultiIndex j),
        multiIndexPartialDeriv_add_on hopen (unitMultiIndex j) β hcomp_cd hx,
        multiIndexPartialDeriv_unitMultiIndex, add_comm (unitMultiIndex j) β]
      have hloc : multiIndexPartialDeriv β (fun y ↦ u (steinReflectMap φ M t y)) =ᶠ[𝓝 x]
          fun y ↦ multiIndexPartialDeriv β u (steinReflectMap φ M t y) +
            (L.map fun τ ↦ τ.eval φ M u t y).sum :=
        eventuallyEq_iff_exists_mem.mpr ⟨hypograph3 φ, hopen.mem_nhds hx,
          fun y hy ↦ hLeq hM hφ hu t hy⟩
      rw [partialDerivReal_congr_of_eventuallyEq hloc j]
      have hcd_lead : ContDiffOn ℝ ∞
          (fun y ↦ multiIndexPartialDeriv β u (steinReflectMap φ M t y)) (hypograph3 φ) :=
        (contDiff_multiIndexPartialDeriv β hu).comp_contDiffOn hT
      have hcd_list : ∀ (Ls : List SteinDerivTerm),
          ContDiffOn ℝ ∞ (fun y ↦ (Ls.map fun τ ↦ τ.eval φ M u t y).sum) (hypograph3 φ) ∧
          partialDerivReal j (fun y ↦ (Ls.map fun τ ↦ τ.eval φ M u t y).sum) x =
            ((Ls.flatMap (stepTerm j)).map fun τ ↦ τ.eval φ M u t x).sum := by
        intro Ls
        induction Ls with
        | nil => exact ⟨by simpa using (contDiffOn_const (c := (0 : ℝ))), by simp⟩
        | cons a l ihl =>
            have ha := contDiffOn_steinDerivTerm_eval hM hφ hu t a
            refine ⟨by simpa using ha.add ihl.1, ?_⟩
            have hadd := partialDerivReal_add_on hopen ha ihl.1 j hx
            have hpa := partialDerivReal_steinDerivTerm_eval hM hφ hu t j a hx
            change partialDerivReal j
              (fun y ↦ a.eval φ M u t y + (l.map fun τ ↦ τ.eval φ M u t y).sum) x = _
            rw [hadd, hpa, ihl.2]
            simp [List.flatMap_cons, List.map_append, List.sum_append]
      obtain ⟨hcd_L, hderiv_L⟩ := hcd_list L
      rw [partialDerivReal_add_on hopen hcd_lead hcd_L j hx,
        partialDerivReal_comp_steinReflectMap (t := t) hM hφ
          (contDiff_multiIndexPartialDeriv β hu) j hx, hderiv_L]
      have hβj : partialDerivReal j (multiIndexPartialDeriv β u) =
          multiIndexPartialDeriv (β + unitMultiIndex j) u := by
        ext z
        rw [add_comm, multiIndexPartialDeriv_add_on isOpen_univ (unitMultiIndex j) β hu.contDiffOn
          (mem_univ z), multiIndexPartialDeriv_unitMultiIndex]
      have hβ2 : partialDerivReal 2 (multiIndexPartialDeriv β u) =
          multiIndexPartialDeriv (β + unitMultiIndex 2) u := by
        ext z
        rw [add_comm, multiIndexPartialDeriv_add_on isOpen_univ (unitMultiIndex 2) β hu.contDiffOn
          (mem_univ z), multiIndexPartialDeriv_unitMultiIndex]
      rw [hβj, hβ2]
      simp only [τ₀, SteinDerivTerm.eval, List.map_cons, List.map_nil, List.sum_cons,
        List.prod_cons, List.prod_nil, mul_one, pow_one, multiIndexPartialDeriv_unitMultiIndex]
      ring
  have hbuild : ∀ (k : ℕ) (β : Fin 3 → ℕ), multiIndexAbs β = k →
      ∃ L : List SteinDerivTerm,
        (∀ τ ∈ L, τ.ValidFor β) ∧
        ∀ {φ : Euclid2 → ℝ} {M : ℝ}, 0 < M → (∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) →
          ∀ {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ (t : ℝ) {x : Euclid3}, x ∈ hypograph3 φ →
            multiIndexPartialDeriv β (fun y ↦ u (steinReflectMap φ M t y)) x =
              multiIndexPartialDeriv β u (steinReflectMap φ M t x) +
                (L.map fun τ ↦ τ.eval φ M u t x).sum := by
    intro k
    induction k with
    | zero =>
        intro β hβ
        have hβ0 : β = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hβ.le)
        subst hβ0
        exact ⟨[], by simp, fun _ _ _ _ _ _ ↦ by simp⟩
    | succ k ih =>
        intro β hβ
        have hex : ∃ j : Fin 3, 1 ≤ β j := by
          by_contra hall; push Not at hall
          have h0 : multiIndexAbs β = 0 := by
            rw [multiIndexAbs_apply]
            exact Finset.sum_eq_zero fun j _ ↦ Nat.lt_one_iff.mp (hall j)
          omega
        obtain ⟨j, hj⟩ := hex
        let β₀ : Fin 3 → ℕ := fun i ↦ if i = j then β j - 1 else β i
        have hβ_eq : β₀ + unitMultiIndex j = β := by
          ext i; by_cases hi : i = j
          · subst hi; simp [β₀]; omega
          · simp [β₀, hi]
        have hβ₀_abs : multiIndexAbs β₀ = k := by
          have := congrArg multiIndexAbs hβ_eq
          rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex, hβ] at this
          omega
        obtain ⟨L₀, hLv₀, hLeq₀⟩ := ih β₀ hβ₀_abs
        rw [← hβ_eq]
        exact hstep β₀ L₀ hLv₀ hLeq₀ j
  exact hbuild (multiIndexAbs α) α rfl

/-! ### Taylor remainder bounds at `t₀ = 1` (homogeneous $L^2$) and `t₀ = 0` (boundary matching) -/

/-- Iterated `t`-derivatives of `s ↦ v (steinReflectMap φ M s x)`. -/
theorem iteratedDeriv_comp_steinReflectMap {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (x : Euclid3)
    {v : Euclid3 → ℝ} (hv : ContDiff ℝ ∞ v) :
    ∀ (n : ℕ) (t : ℝ),
      iteratedDeriv n (fun s : ℝ ↦ v (steinReflectMap φ M s x)) t =
        (PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal x) ^ n *
          multiIndexPartialDeriv (n • unitMultiIndex 2) v (steinReflectMap φ M t x)
  | 0, t => by simp
  | n + 1, t => by
      rw [iteratedDeriv_succ]
      have ih : iteratedDeriv n (fun s : ℝ ↦ v (steinReflectMap φ M s x)) =
          fun s ↦ (steinRegDist' φ M x) ^ n *
            multiIndexPartialDeriv (n • unitMultiIndex 2) v (steinReflectMap φ M s x) :=
        funext (iteratedDeriv_comp_steinReflectMap x hv n)
      rw [ih]
      have hline : HasDerivAt (fun s : ℝ ↦ steinReflectMap φ M s x)
          ((steinRegDist' φ M x) • EuclideanSpace.single (2 : Fin 3) 1) t := by
        have heq : (fun s : ℝ ↦ steinReflectMap φ M s x) =
            fun s ↦ x + s • ((steinRegDist' φ M x) • EuclideanSpace.single (2 : Fin 3) 1) := by
          ext s i; simp [steinReflectMap_def, steinRegDist', mul_smul]
        rw [heq]
        simpa using ((hasDerivAt_id t).smul_const
          ((steinRegDist' φ M x) • EuclideanSpace.single (2 : Fin 3) 1)).const_add x
      let w := multiIndexPartialDeriv (n • unitMultiIndex 2) v
      have hw := contDiff_multiIndexPartialDeriv (n • unitMultiIndex 2) hv
      have hcomp : HasDerivAt (fun s : ℝ ↦ w (steinReflectMap φ M s x))
          (fderiv ℝ w (steinReflectMap φ M t x)
            ((steinRegDist' φ M x) • EuclideanSpace.single (2 : Fin 3) 1)) t :=
        ((hw.differentiable (by simp) (steinReflectMap φ M t x)).hasFDerivAt).comp_hasDerivAt
          t hline
      have hmul := hcomp.const_mul ((steinRegDist' φ M x) ^ n)
      rw [hmul.deriv]
      have hstep : partialDerivReal 2 w =
          multiIndexPartialDeriv ((n + 1) • unitMultiIndex 2) v := by
        ext z
        have hidx : (n + 1) • unitMultiIndex (2 : Fin 3) =
            unitMultiIndex 2 + n • unitMultiIndex 2 := by
          rw [add_smul, one_smul, add_comm]
        rw [hidx, multiIndexPartialDeriv_add_on isOpen_univ (unitMultiIndex 2)
          (n • unitMultiIndex 2) hv.contDiffOn (mem_univ z), multiIndexPartialDeriv_unitMultiIndex]
      rw [map_smul, smul_eq_mul, ← partialDerivReal_apply, hstep, pow_succ]
      change (steinRegDist' φ M x) ^ n * (steinRegDist' φ M x * _) =
        (steinRegDist' φ M x) ^ n * steinRegDist' φ M x * _
      ring

/-- Integral Taylor remainder formula on `[x₀, x]` for globally `C^∞` functions `g : ℝ → ℝ`. -/
theorem taylor_integral_remainder_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {x₀ x : ℝ} (h : x₀ ≤ x) (n : ℕ) :
    g x = (∑ j ∈ Finset.range (n + 1),
        (iteratedDeriv j g x₀ / (Nat.factorial j : ℝ)) * (x - x₀) ^ j) +
      ∫ s in Icc x₀ x, ((x - s) ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv (n + 1) g s := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp [Finset.sum_range_succ']
  have hu : uIcc x₀ x = Icc x₀ x := uIcc_of_le hlt.le
  have huniq : UniqueDiffOn ℝ (Icc x₀ x) := uniqueDiffOn_Icc hlt
  have hrem := taylor_integral_remainder (f := g) (x := x) (x₀ := x₀) (n := n)
    ((hg.of_le (by simp)).contDiffOn)
  rw [hu, taylor_within_apply] at hrem
  have hsum_eq : (∑ j ∈ Finset.range (n + 1),
      ((Nat.factorial j : ℝ)⁻¹ * (x - x₀) ^ j) • iteratedDerivWithin j g (Icc x₀ x) x₀) =
      ∑ j ∈ Finset.range (n + 1),
        (iteratedDeriv j g x₀ / (Nat.factorial j : ℝ)) * (x - x₀) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq ((hg.of_le (by simp)).contDiffAt)
      (left_mem_Icc.mpr hlt.le), smul_eq_mul, div_eq_mul_inv]
    ring
  have hint_eq : (∫ s in x₀..x,
      ((x - s) ^ n / (Nat.factorial n : ℝ)) • iteratedDerivWithin (n + 1) g (Icc x₀ x) s) =
      ∫ s in Icc x₀ x, ((x - s) ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv (n + 1) g s := by
    rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq ((hg.of_le (by simp)).contDiffAt) hs,
      smul_eq_mul]
  rw [hsum_eq, hint_eq] at hrem
  linarith

/-- Weighted bound `δ*(x)^d * |∏_{γ ∈ γs} ∂^γ δ*(x)| ≤ C` on `hypograph3 φ`. -/
theorem exists_steinRegDist_listProd_bound {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) :
    ∀ (γs : List (Fin 3 → ℕ)), (∀ γ ∈ γs, 1 ≤ multiIndexAbs γ) →
      ∃ C ≥ 0, ∀ x ∈ hypograph3 φ,
        (PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal x) ^
            ((γs.map fun γ ↦ multiIndexAbs γ - 1).sum) *
          |(γs.map fun γ ↦
            multiIndexPartialDeriv γ (PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal) x).prod|
          ≤ C
  | [], _ => ⟨1, zero_le_one, fun _ _ ↦ by simp⟩
  | γ :: rest, hge => by
      obtain ⟨C₁, hC₁, hbd₁⟩ := exists_steinRegDist'_deriv_bound hM hφ γ
      obtain ⟨C₂, hC₂, hbd₂⟩ := exists_steinRegDist_listProd_bound hM hφ rest
        (fun η hη ↦ hge η (List.mem_cons_of_mem _ hη))
      refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun x hx ↦ ?_⟩
      have hδpos := steinRegDist'_pos hM hφ hx
      have hγ1 := hge γ List.mem_cons_self
      have h1 : (steinRegDist' φ M x) ^ (multiIndexAbs γ - 1) *
          |multiIndexPartialDeriv γ (steinRegDist' φ M) x| ≤ C₁ := by
        have hmul := mul_le_mul_of_nonneg_left (hbd₁ x hx)
          (pow_nonneg hδpos.le (multiIndexAbs γ - 1))
        have hexp : ((multiIndexAbs γ - 1 : ℕ) : ℤ) + (1 - (multiIndexAbs γ : ℤ)) = 0 := by
          omega
        calc (steinRegDist' φ M x) ^ (multiIndexAbs γ - 1) *
              |multiIndexPartialDeriv γ (steinRegDist' φ M) x|
            ≤ (steinRegDist' φ M x) ^ (multiIndexAbs γ - 1) *
                (C₁ * (steinRegDist' φ M x) ^ (1 - (multiIndexAbs γ : ℤ))) := hmul
          _ = C₁ * ((steinRegDist' φ M x) ^ ((multiIndexAbs γ - 1 : ℕ) : ℤ) *
                (steinRegDist' φ M x) ^ (1 - (multiIndexAbs γ : ℤ))) := by
              rw [zpow_natCast]; ring
          _ = C₁ := by rw [← zpow_add₀ hδpos.ne', hexp, zpow_zero, mul_one]
      have h2 := hbd₂ x hx
      simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add, abs_mul]
      change (steinRegDist' φ M x) ^ (multiIndexAbs γ - 1) *
            (steinRegDist' φ M x) ^ ((rest.map fun η ↦ multiIndexAbs η - 1).sum) *
            (|multiIndexPartialDeriv γ (steinRegDist' φ M) x| *
              |(rest.map fun η ↦ multiIndexPartialDeriv η (steinRegDist' φ M) x).prod|) ≤
          C₁ * C₂
      calc (steinRegDist' φ M x) ^ (multiIndexAbs γ - 1) *
            (steinRegDist' φ M x) ^ ((rest.map fun η ↦ multiIndexAbs η - 1).sum) *
            (|multiIndexPartialDeriv γ (steinRegDist' φ M) x| *
              |(rest.map fun η ↦ multiIndexPartialDeriv η (steinRegDist' φ M) x).prod|)
          = ((steinRegDist' φ M x) ^ (multiIndexAbs γ - 1) *
              |multiIndexPartialDeriv γ (steinRegDist' φ M) x|) *
            ((steinRegDist' φ M x) ^ ((rest.map fun η ↦ multiIndexAbs η - 1).sum) *
              |(rest.map fun η ↦ multiIndexPartialDeriv η (steinRegDist' φ M) x).prod|) := by
              ring
        _ ≤ C₁ * C₂ := mul_le_mul h1 h2 (by positivity) hC₁

/-- Homogeneous exact-order pointwise derivative bound on `hypograph3 φ` via Taylor
expansion at `t₀ = 1`. -/
theorem exists_pointwise_deriv_bound_hypograph {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (N : ℕ) (α : Fin 3 → ℕ)
    (hαN : multiIndexAbs α ≤ N + 1) :
    ∃ C ≥ 0, ∀ {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ x ∈ hypograph3 φ,
      |multiIndexPartialDeriv α (steinEpigraphExt φ M N u) x| ≤
        C * ∑ γ : multiIndicesEq 3 (multiIndexAbs α),
          ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| := by
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_bound_steinMomentKernel N
  obtain ⟨L, hLv, hLeq⟩ := exists_steinDerivTerms α
  have hterm_bd : ∀ τ ∈ L, ∃ Cτ ≥ 0, ∀ {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ x ∈ hypograph3 φ,
      |∫ t : ℝ, τ.eval φ M u t x * steinMomentKernel N t| ≤
        Cτ * ∑ γ : multiIndicesEq 3 (multiIndexAbs α),
          ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| := by
    intro τ hτ
    rcases hLv τ hτ with ⟨hr1, _, hge, hsum, hrle⟩
    obtain ⟨Cδ, hCδ, hbdδ⟩ := exists_steinRegDist_listProd_bound hM hφ τ.γs hge
    let d : ℕ := τ.excess
    let η : Fin 3 → ℕ := τ.β + d • unitMultiIndex 2
    have hη_abs : multiIndexAbs η = multiIndexAbs α := by
      have hd : multiIndexAbs (d • unitMultiIndex (2 : Fin 3)) = d := by
        rw [multiIndexAbs_apply]
        simp [unitMultiIndex_def, Fin.sum_univ_three]
      rw [multiIndexAbs_add, hd]; exact hsum
    have hη_mem : η ∈ multiIndicesEq 3 (multiIndexAbs α) := mem_multiIndicesEq.mpr hη_abs
    refine ⟨Cδ * (2 : ℝ) ^ τ.r * Mψ, by positivity, fun {u} hu x hx ↦ ?_⟩
    have hδpos := steinRegDist'_pos hM hφ hx
    let P : ℝ := (τ.γs.map fun γ ↦ multiIndexPartialDeriv γ (steinRegDist' φ M) x).prod
    have hPd : (steinRegDist' φ M x) ^ d * |P| ≤ Cδ := hbdδ x hx
    have hsing : ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| ≤
        ∑ γ : multiIndicesEq 3 (multiIndexAbs α),
          ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| :=
      Finset.single_le_sum (f := fun γ : multiIndicesEq 3 (multiIndexAbs α) ↦
          ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)|)
        (fun _ _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ ⟨η, hη_mem⟩)
    have hint_η_cont : Continuous (fun s : ℝ ↦
        |multiIndexPartialDeriv η u (steinReflectMap φ M s x)|) :=
      ((contDiff_multiIndexPartialDeriv η hu).continuous.comp
        (contDiff_steinReflectMap_t x).continuous).abs
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hη_eq : η = τ.β := by simp [η, hd0]
      have hP_le : |P| ≤ Cδ := by simpa [hd0] using hPd
      have hsupp : ∀ t ∉ Icc (1 : ℝ) 2, τ.eval φ M u t x * steinMomentKernel N t = 0 := by
        intro t ht
        have h0 : steinMomentKernel N t = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm))
        simp [h0]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      have hcont_ev : Continuous (fun t : ℝ ↦ τ.eval φ M u t x * steinMomentKernel N t) := by
        simp only [SteinDerivTerm.eval]
        exact (((continuous_pow τ.r).mul ((contDiff_multiIndexPartialDeriv τ.β hu).continuous.comp
          (contDiff_steinReflectMap_t x).continuous)).mul continuous_const).mul
          (contDiff_steinMomentKernel N).continuous
      calc |∫ t in Icc (1 : ℝ) 2, τ.eval φ M u t x * steinMomentKernel N t|
          ≤ ∫ t in Icc (1 : ℝ) 2, |τ.eval φ M u t x * steinMomentKernel N t| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t in Icc (1 : ℝ) 2,
              (Cδ * (2 : ℝ) ^ τ.r * Mψ) *
                |multiIndexPartialDeriv η u (steinReflectMap φ M t x)| := by
            refine setIntegral_mono_on
              (hcont_ev.abs.continuousOn.integrableOn_compact isCompact_Icc)
              ((hint_η_cont.continuousOn.integrableOn_compact isCompact_Icc).const_mul _)
              measurableSet_Icc fun t ht ↦ ?_
            rw [SteinDerivTerm.eval, abs_mul, abs_mul, abs_mul, hη_eq]
            have ht_pow : |t ^ τ.r| ≤ (2 : ℝ) ^ τ.r := by
              rw [abs_of_nonneg (pow_nonneg (by linarith [ht.1]) _)]
              exact pow_le_pow_left₀ (by linarith [ht.1]) ht.2 τ.r
            have h1 := mul_le_mul
              (mul_le_mul ht_pow
                (le_refl |multiIndexPartialDeriv τ.β u (steinReflectMap φ M t x)|)
                (abs_nonneg _) (by positivity))
              hP_le (abs_nonneg _) (by positivity)
            have h2 := mul_le_mul h1 (hMψ t) (abs_nonneg _) (by positivity)
            linarith
        _ = (Cδ * (2 : ℝ) ^ τ.r * Mψ) *
              ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| :=
            integral_const_mul _ _
        _ ≤ (Cδ * (2 : ℝ) ^ τ.r * Mψ) *
              ∑ γ : multiIndicesEq 3 (multiIndexAbs α),
                ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| :=
            mul_le_mul_of_nonneg_left hsing (by positivity)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
      let g : ℝ → ℝ := fun s ↦ multiIndexPartialDeriv τ.β u (steinReflectMap φ M s x)
      have hg : ContDiff ℝ ∞ g :=
        (contDiff_multiIndexPartialDeriv τ.β hu).comp (contDiff_steinReflectMap_t x)
      let R : ℝ → ℝ := fun t ↦
        ∫ s in Icc (1 : ℝ) t, ((t - s) ^ m / (Nat.factorial m : ℝ)) * iteratedDeriv (m + 1) g s
      have hdecomp : ∀ t ∈ Icc (1 : ℝ) 2,
          t ^ τ.r * g t * steinMomentKernel N t =
            (∑ j ∈ Finset.range (m + 1),
              (iteratedDeriv j g 1 / (Nat.factorial j : ℝ)) *
                (t ^ τ.r * (t - 1) ^ j * steinMomentKernel N t)) +
            t ^ τ.r * R t * steinMomentKernel N t := by
        intro t ht
        have htay := taylor_integral_remainder_smooth hg ht.1 m
        rw [htay, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hpoly_zero : ∀ j ∈ Finset.range (m + 1),
          ∫ t in Icc (1 : ℝ) 2,
            (iteratedDeriv j g 1 / (Nat.factorial j : ℝ)) *
              (t ^ τ.r * (t - 1) ^ j * steinMomentKernel N t) =
            0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [integral_const_mul,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
            have h0 : steinMomentKernel N t = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm' ↦
                ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm'))
            simp [h0],
          integral_pow_mul_sub_one_pow_mul_steinMomentKernel N τ.r j hr1 (by omega), mul_zero]
      have hR_int : IntegrableOn (fun t : ℝ ↦ t ^ τ.r * R t * steinMomentKernel N t)
          (Icc (1 : ℝ) 2) volume := by
        have hLHS : IntegrableOn (fun t : ℝ ↦ t ^ τ.r * g t * steinMomentKernel N t)
            (Icc (1 : ℝ) 2) volume :=
          (((continuous_pow τ.r).mul hg.continuous).mul
            (contDiff_steinMomentKernel N).continuous).continuousOn.integrableOn_compact
              isCompact_Icc
        have hPoly : IntegrableOn (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
            (iteratedDeriv j g 1 / (Nat.factorial j : ℝ)) *
              (t ^ τ.r * (t - 1) ^ j * steinMomentKernel N t))
            (Icc (1 : ℝ) 2) volume :=
          integrable_finsetSum _ fun j _ ↦
            (continuous_const.mul (((continuous_pow τ.r).mul
              ((continuous_id.sub continuous_const).pow j)).mul
              (contDiff_steinMomentKernel N).continuous)).continuousOn.integrableOn_compact
                isCompact_Icc
        refine (hLHS.sub hPoly).congr_fun (fun t ht ↦ ?_) measurableSet_Icc
        simp only [Pi.sub_apply]
        linarith [hdecomp t ht]
      have hcancel : ∫ t : ℝ, τ.eval φ M u t x * steinMomentKernel N t =
          P * ∫ t in Icc (1 : ℝ) 2, t ^ τ.r * R t * steinMomentKernel N t := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1 : ℝ) 2) fun t ht ↦ by
            have h0 : steinMomentKernel N t = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm' ↦
                ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm'))
            simp [h0]]
        have hfac : ∀ t : ℝ, τ.eval φ M u t x * steinMomentKernel N t =
            P * (t ^ τ.r * g t * steinMomentKernel N t) := fun t ↦ by
          simp only [SteinDerivTerm.eval, P, g]; ring
        simp_rw [hfac]
        rw [integral_const_mul]
        congr 1
        rw [setIntegral_congr_fun measurableSet_Icc hdecomp]
        have hPoly_int : ∀ j ∈ Finset.range (m + 1),
            IntegrableOn (fun t : ℝ ↦ (iteratedDeriv j g 1 / (Nat.factorial j : ℝ)) *
              (t ^ τ.r * (t - 1) ^ j * steinMomentKernel N t)) (Icc (1 : ℝ) 2) volume :=
          fun j _ ↦ (continuous_const.mul (((continuous_pow τ.r).mul
            ((continuous_id.sub continuous_const).pow j)).mul
            (contDiff_steinMomentKernel N).continuous)).continuousOn.integrableOn_compact
              isCompact_Icc
        rw [integral_add (integrable_finsetSum _ hPoly_int) hR_int,
          integral_finsetSum _ hPoly_int, Finset.sum_eq_zero hpoly_zero, zero_add]
      have hderiv_g : ∀ s : ℝ, iteratedDeriv (m + 1) g s =
          (steinRegDist' φ M x) ^ d * multiIndexPartialDeriv η u (steinReflectMap φ M s x) := by
        intro s
        have hmd : m + 1 = d := hm.symm
        rw [hmd, iteratedDeriv_comp_steinReflectMap x (contDiff_multiIndexPartialDeriv τ.β hu) d s]
        change (steinRegDist' φ M x) ^ d * _ = (steinRegDist' φ M x) ^ d * _
        congr 1
        rw [← multiIndexPartialDeriv_add_on isOpen_univ (d • unitMultiIndex 2) τ.β hu.contDiffOn
          (mem_univ _), add_comm]
      have hR_bd : ∀ t ∈ Icc (1 : ℝ) 2,
          |P * (t ^ τ.r * R t * steinMomentKernel N t)| ≤
            (Cδ * (2 : ℝ) ^ τ.r * Mψ) *
              ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| := by
        intro t ht
        have hR_est : |P| * |R t| ≤
            Cδ * ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| := by
          have hsub : Icc (1 : ℝ) t ⊆ Icc (1 : ℝ) 2 := Icc_subset_Icc_right ht.2
          have hint_abs : IntegrableOn
              (fun s : ℝ ↦ |((t - s) ^ m / (Nat.factorial m : ℝ)) * iteratedDeriv (m + 1) g s|)
              (Icc (1 : ℝ) t) volume :=
            ((((continuous_const.sub continuous_id).pow m).div_const _).mul
              (hg.continuous_iteratedDeriv (m + 1) (by simp))).abs.continuousOn
              |>.integrableOn_compact isCompact_Icc
          have hpt : |R t| ≤ (steinRegDist' φ M x) ^ d *
              ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| := by
            calc |R t|
                ≤ ∫ s in Icc (1 : ℝ) t,
                    |((t - s) ^ m / (Nat.factorial m : ℝ)) * iteratedDeriv (m + 1) g s| :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ s in Icc (1 : ℝ) t,
                    (steinRegDist' φ M x) ^ d *
                      |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| := by
                  refine setIntegral_mono_on hint_abs
                    ((hint_η_cont.continuousOn.integrableOn_compact isCompact_Icc).const_mul _)
                    measurableSet_Icc fun s hs ↦ ?_
                  rw [hderiv_g s, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hδpos.le d)]
                  have hfac1 : |(t - s) ^ m / (Nat.factorial m : ℝ)| ≤ 1 := by
                    have hts_nn : 0 ≤ t - s := by linarith [hs.2]
                    have hts_le : t - s ≤ 1 := by linarith [ht.2, hs.1]
                    have hfac_ge : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by
                      exact_mod_cast Nat.factorial_pos m
                    rw [abs_of_nonneg (div_nonneg (pow_nonneg hts_nn m) (by positivity)),
                      div_le_one (by positivity)]
                    exact (pow_le_one₀ hts_nn hts_le).trans hfac_ge
                  have hnonneg : 0 ≤ (steinRegDist' φ M x) ^ d *
                      |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| := by positivity
                  simpa [one_mul] using mul_le_mul_of_nonneg_right hfac1 hnonneg
              _ = (steinRegDist' φ M x) ^ d *
                    ∫ s in Icc (1 : ℝ) t,
                      |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| :=
                  integral_const_mul _ _
              _ ≤ (steinRegDist' φ M x) ^ d *
                    ∫ s in Icc (1 : ℝ) 2,
                      |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| :=
                  mul_le_mul_of_nonneg_left
                    (setIntegral_mono_set
                      (hint_η_cont.continuousOn.integrableOn_compact isCompact_Icc)
                      (Eventually.of_forall fun _ ↦ abs_nonneg _)
                      (Eventually.of_forall hsub))
                    (pow_nonneg hδpos.le d)
          calc |P| * |R t|
              ≤ |P| * ((steinRegDist' φ M x) ^ d *
                  ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv η u (steinReflectMap φ M s x)|) :=
                mul_le_mul_of_nonneg_left hpt (abs_nonneg P)
            _ = ((steinRegDist' φ M x) ^ d * |P|) *
                  ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| := by
                ring
            _ ≤ Cδ * ∫ s in Icc (1 : ℝ) 2,
                  |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| :=
                mul_le_mul_of_nonneg_right hPd
                  (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
        have ht_pow : |t ^ τ.r| ≤ (2 : ℝ) ^ τ.r := by
          rw [abs_of_nonneg (pow_nonneg (by linarith [ht.1]) _)]
          exact pow_le_pow_left₀ (by linarith [ht.1]) ht.2 τ.r
        rw [abs_mul, abs_mul, abs_mul]
        calc |P| * (|t ^ τ.r| * |R t| * |steinMomentKernel N t|)
            = (|P| * |R t|) * (|t ^ τ.r| * |steinMomentKernel N t|) := by ring
          _ ≤ (Cδ * ∫ s in Icc (1 : ℝ) 2,
                |multiIndexPartialDeriv η u (steinReflectMap φ M s x)|) *
                ((2 : ℝ) ^ τ.r * Mψ) :=
              mul_le_mul hR_est (mul_le_mul ht_pow (hMψ t) (abs_nonneg _) (by positivity))
                (by positivity) (mul_nonneg hCδ (setIntegral_nonneg measurableSet_Icc
                  fun _ _ ↦ abs_nonneg _))
          _ = (Cδ * (2 : ℝ) ^ τ.r * Mψ) *
                ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| := by
              ring
      rw [hcancel, ← integral_const_mul]
      have hvol : (volume (Icc (1 : ℝ) 2)).toReal = 1 := by rw [Real.volume_Icc]; norm_num
      calc |∫ t in Icc (1 : ℝ) 2, P * (t ^ τ.r * R t * steinMomentKernel N t)|
          ≤ ∫ t in Icc (1 : ℝ) 2, |P * (t ^ τ.r * R t * steinMomentKernel N t)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _t in Icc (1 : ℝ) 2,
              (Cδ * (2 : ℝ) ^ τ.r * Mψ) *
                ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| :=
            setIntegral_mono_on (hR_int.const_mul P).abs
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc hR_bd
        _ = (Cδ * (2 : ℝ) ^ τ.r * Mψ) *
              ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv η u (steinReflectMap φ M s x)| := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol, one_mul]
        _ ≤ (Cδ * (2 : ℝ) ^ τ.r * Mψ) *
              ∑ γ : multiIndicesEq 3 (multiIndexAbs α),
                ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| :=
            mul_le_mul_of_nonneg_left hsing (by positivity)
  have hint_term : ∀ {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ (x : Euclid3) (τ : SteinDerivTerm),
      Integrable (fun t : ℝ ↦ τ.eval φ M u t x * steinMomentKernel N t) volume := by
    intro u hu x τ
    have hcont : Continuous (fun t : ℝ ↦ τ.eval φ M u t x * steinMomentKernel N t) := by
      simp only [SteinDerivTerm.eval]
      exact (((continuous_pow τ.r).mul ((contDiff_multiIndexPartialDeriv τ.β hu).continuous.comp
        (contDiff_steinReflectMap_t x).continuous)).mul continuous_const).mul
        (contDiff_steinMomentKernel N).continuous
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_steinMomentKernel N).mul_left
  have hint_list : ∀ {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ (x : Euclid3)
      (Ls : List SteinDerivTerm),
      Integrable (fun t : ℝ ↦ (Ls.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t)
        volume := by
    intro u hu x Ls
    induction Ls with
    | nil => simp
    | cons a l ihl =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        exact (hint_term hu x a).add ihl
  have hsum_L : ∃ CL ≥ 0, ∀ {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ x ∈ hypograph3 φ,
      |∫ t : ℝ, (L.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t| ≤
        CL * ∑ γ : multiIndicesEq 3 (multiIndexAbs α),
          ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| := by
    have hall : ∀ Ls : List SteinDerivTerm, (∀ τ ∈ Ls, τ ∈ L) →
        ∃ C ≥ 0, ∀ {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ x ∈ hypograph3 φ,
          |∫ t : ℝ, (Ls.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t| ≤
            C * ∑ γ : multiIndicesEq 3 (multiIndexAbs α),
              ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| := by
      intro Ls
      induction Ls with
      | nil => intro _; exact ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
      | cons a l ih =>
          intro hsub
          obtain ⟨Ca, hCa, hbda⟩ := hterm_bd a (hsub a List.mem_cons_self)
          obtain ⟨Cl, hCl, hbdl⟩ := ih fun τ hτ ↦ hsub τ (List.mem_cons_of_mem _ hτ)
          refine ⟨Ca + Cl, add_nonneg hCa hCl, fun {u} hu x hx ↦ ?_⟩
          simp only [List.map_cons, List.sum_cons, add_mul]
          rw [integral_add (hint_term hu x a) (hint_list hu x l)]
          calc |(∫ t, a.eval φ M u t x * steinMomentKernel N t) +
                  ∫ t, (l.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t|
              ≤ |∫ t, a.eval φ M u t x * steinMomentKernel N t| +
                  |∫ t, (l.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t| :=
                abs_add_le _ _
            _ ≤ Ca * (∑ γ : multiIndicesEq 3 (multiIndexAbs α),
                  ∫ s in Icc (1 : ℝ) 2,
                    |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)|) +
                Cl * (∑ γ : multiIndicesEq 3 (multiIndexAbs α),
                  ∫ s in Icc (1 : ℝ) 2,
                    |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)|) :=
                add_le_add (hbda hu x hx) (hbdl hu x hx)
    exact hall L fun _ h ↦ h
  obtain ⟨CL, hCL, hbdL⟩ := hsum_L
  refine ⟨Mψ + CL, add_nonneg hMψ_nn hCL, fun {u} hu x hx ↦ ?_⟩
  rw [(contDiffOn_steinEpigraphExt_hypograph hM hφ N hu).2 α hx]
  have hcongr : (fun t : ℝ ↦
      multiIndexPartialDeriv α (fun y ↦ u (steinReflectMap φ M t y)) x * steinMomentKernel N t) =
      fun t ↦ multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t +
        (L.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t := by
    ext t; rw [hLeq hM hφ hu t hx, add_mul]
  rw [hcongr]
  have hint1 : Integrable (fun t : ℝ ↦
      multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t) volume := by
    have hcont : Continuous (fun t : ℝ ↦
        multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t) :=
      ((contDiff_multiIndexPartialDeriv α hu).continuous.comp
        (contDiff_steinReflectMap_t x).continuous).mul (contDiff_steinMomentKernel N).continuous
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_steinMomentKernel N).mul_left
  have hint2 := hint_list hu x L
  rw [integral_add hint1 hint2]
  have hlead : |∫ t : ℝ, multiIndexPartialDeriv α u (steinReflectMap φ M t x) *
      steinMomentKernel N t| ≤ Mψ * ∑ γ : multiIndicesEq 3 (multiIndexAbs α),
        ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1 : ℝ) 2) fun t ht ↦ by
        have h0 : steinMomentKernel N t = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm))
        simp [h0]]
    have hcont_α : Continuous (fun s : ℝ ↦
        |multiIndexPartialDeriv α u (steinReflectMap φ M s x)|) :=
      ((contDiff_multiIndexPartialDeriv α hu).continuous.comp
        (contDiff_steinReflectMap_t x).continuous).abs
    have hsing : ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv α u (steinReflectMap φ M s x)| ≤
        ∑ γ : multiIndicesEq 3 (multiIndexAbs α),
          ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| :=
      Finset.single_le_sum (f := fun γ : multiIndicesEq 3 (multiIndexAbs α) ↦
          ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)|)
        (fun _ _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ ⟨α, mem_multiIndicesEq.mpr rfl⟩)
    calc |∫ t in Icc (1 : ℝ) 2,
            multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t|
        ≤ ∫ t in Icc (1 : ℝ) 2,
            |multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Icc (1 : ℝ) 2,
            Mψ * |multiIndexPartialDeriv α u (steinReflectMap φ M t x)| := by
          refine setIntegral_mono_on (hint1.integrableOn.abs)
            ((hcont_α.continuousOn.integrableOn_compact isCompact_Icc).const_mul Mψ)
            measurableSet_Icc fun t _ ↦ ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hMψ t) (abs_nonneg _)
      _ = Mψ * ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv α u (steinReflectMap φ M s x)| :=
          integral_const_mul _ _
      _ ≤ Mψ * ∑ γ : multiIndicesEq 3 (multiIndexAbs α),
            ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| :=
          mul_le_mul_of_nonneg_left hsing hMψ_nn
  calc |(∫ t, multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t) +
          ∫ t, (L.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t|
      ≤ |∫ t, multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t| +
          |∫ t, (L.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t| :=
        abs_add_le _ _
    _ ≤ (Mψ + CL) * ∑ γ : multiIndicesEq 3 (multiIndexAbs α),
          ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| := by
        linarith [hlead, hbdL hu x hx]


end SteinTaylorBounds

end MeasureTheory
