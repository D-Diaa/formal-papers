module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import PaperLib.Analysis.Sobolev.ConvexPoincare.PayneWeinberger
import PaperLib.Analysis.Spectral.NeumannSpectrum.Geometry
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Payne–Weinberger Inequality and One-Dimensional Neumann Eigenvalues

Proves under standard Lean axioms the Payne–Weinberger optimal lower bound
`π^2 / (diam Ω)^2 ≤ μ_1(Ω)` for the first nontrivial variational Neumann eigenvalue of the
Laplacian on nonempty bounded convex open domains `Ω ⊆ ℝ^n` (`1 ≤ n`), derives its spectral gap
and diameter corollaries, and establishes both the exact 1D open-interval Neumann spectrum
`μ_k((a, b)) = (k π / (b - a))^2` (attaining equality in the Payne–Weinberger bound at `k = 1`)
and the disconnected non-convex hypothesis-sharpness counterexample.

## Main declarations

* `Spectral.diam_pos_of_nonempty_isBounded`: every nonempty bounded open subset of `ℝ^n` (`1 ≤ n`)
  has strictly positive Euclidean diameter.
* `Spectral.payne_weinberger_neumannEigenvalue_one_ge`: the Payne–Weinberger inequality
  `π^2 / (diam Ω)^2 ≤ μ_1(Ω)` on nonempty bounded convex open domains in `ℝ^n` (`1 ≤ n`), proved
  under standard Lean axioms.
* `Spectral.neumannEigenvalue_one_pos_of_convex`, `Spectral.payne_weinberger_mul_diam_sq_ge`,
  `Spectral.payne_weinberger_diam_ge`: positivity of `μ_1(Ω)` and sharp Euclidean diameter lower
  bound `π / √(μ_1(Ω)) ≤ diam Ω` on convex domains.
* `Spectral.intervalOpen1D`, `Spectral.neumannEigenvalue_intervalOpen1D`,
  `Spectral.payne_weinberger_intervalOpen1D_eq`, `Spectral.payne_weinberger_intervalOpen1D_le`:
  the 1D open interval `(a, b) ⊆ ℝ^1`, its complete variational Neumann spectrum
  `μ_k((a, b)) = (k π / (b - a))^2`, and unconditional equality in the 1D Payne–Weinberger bound
  under standard Lean axioms.
* `Spectral.neumannEigenvalue_one_sup_eq_zero_of_disjoint`,
  `Spectral.exists_nonconvex_lt_payne_weinberger`: vanishing of `μ_1(U ⊔ V)` on disjoint nonempty
  finite-volume open sets and failure of the Payne–Weinberger bound without convexity under
  standard Lean axioms.
-/

public section

noncomputable section

namespace Spectral

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Positive Diameter Guard and the Payne–Weinberger Inequality -/

/-- Every nonempty bounded open subset `Ω` of `ℝ^n` (`1 ≤ n`) has strictly positive Euclidean
diameter. -/
theorem diam_pos_of_nonempty_isBounded {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  let y₀ : EuclideanSpace ℝ (Fin n) := x₀ + (r / 2) • e₀
  have hdist : dist y₀ x₀ = r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hy₀ : y₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    apply hball
    rw [Metric.mem_ball, hdist]
    linarith
  have hle : dist y₀ x₀ ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    Metric.dist_le_diam_of_mem hb hy₀ hx₀
  linarith

/-- **Payne–Weinberger inequality** (Payne–Weinberger, 1960): for every nonempty bounded convex
open domain `Ω` in `ℝ^n` (`1 ≤ n`), the first nontrivial variational Neumann eigenvalue of the
Laplacian satisfies `π^2 / (diam Ω)^2 ≤ μ_1(Ω)`. -/
theorem payne_weinberger_neumannEigenvalue_one_ge {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.pi ^ 2 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      neumannEigenvalue Ω 1 := by
  have hd : 0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    diam_pos_of_nonempty_isBounded hn hne hb
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤ := hb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hinf : ¬ FiniteDimensional ℝ (W1p volume Ω 2) :=
    W1p.not_finiteDimensional (mu := volume) (Omega := Ω) (p := 2) hne
  have hne_top : ∀ (S : Submodule ℝ (W1p volume Ω 2)) [Module.Finite ℝ S], S ≠ ⊤ :=
    fun S _ h ↦ hinf (Module.Finite.of_surjective S.subtype fun x ↦ ⟨⟨x, h.symm ▸ trivial⟩, rfl⟩)
  rw [neumannEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  have hex2 : ((neumannDirichletBilin Ω).courantFischerSet (neumannL2Bilin Ω) ⊤ 1).Nonempty := by
    obtain ⟨v₁, -, hv₁_bot⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr (hne_top ⊥))
    have hv₁ : v₁ ≠ 0 := by rwa [Submodule.mem_bot] at hv₁_bot
    let S₁ : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ {v₁}
    have : Module.Finite ℝ S₁ := Module.Finite.span_of_finite ℝ (Set.finite_singleton v₁)
    obtain ⟨v₂, -, hv₂_mem⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr (hne_top S₁))
    let b : Fin 2 → W1p volume Ω 2 := ![v₁, v₂]
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two, b] using hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        have hv2_eq : v₂ = -(((c 1)⁻¹ * c 0) • v₁) := by
          calc v₂ = (c 1)⁻¹ • (c 1 • v₂) := (inv_smul_smul₀ h1 v₂).symm
            _ = (c 1)⁻¹ • (-(c 0 • v₁)) := by rw [eq_neg_of_add_eq_zero_right hsum]
            _ = -(((c 1)⁻¹ * c 0) • v₁) := by rw [smul_neg, smul_smul]
        exact hv₂_mem (hv2_eq ▸ Submodule.neg_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      rw [hc1, zero_smul, add_zero] at hsum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv₁
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
    let W₀ : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range b)
    have hfin₀ : Module.Finite ℝ W₀ := Module.Finite.span_of_finite ℝ (Set.finite_range b)
    have hdim₀ : Module.finrank ℝ W₀ = 1 + 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact ⟨_, W₀, ⟨le_top, hfin₀, hdim₀⟩, rfl⟩
  refine le_csInf hex2 ?_
  rintro r ⟨W, ⟨hW_top, hFinW, hDimW⟩, rfl⟩
  let c₁ : W1p volume Ω 2 := W1p.const 1
  obtain ⟨v, hvW, hvne, hvOrtho⟩ := LinearMap.BilinForm.exists_nonzero_ortho_of_lt_finrank
    (neumannL2Bilin Ω) (by omega : 1 < Module.finrank ℝ W) (fun _ : Fin 1 ↦ c₁)
  have hint : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value v x = 0 := by
    have h0 : neumannL2Bilin Ω c₁ v = 0 := hvOrtho 0
    rw [neumannL2Bilin_apply, L2.inner_def] at h0
    have hc1 := Lp.coeFn_const (2 : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (1 : ℝ)
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.value c₁ x, W1p.value v x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value v x := by
      refine integral_congr_ae ?_
      filter_upwards [hc1] with x hx
      dsimp only [c₁]
      rw [W1p.value_const (mu := volume) (Omega := Ω) (p := 2), hx]
      simp
    linarith
  have hpw := ConvexPoincare.payne_weinberger_w1p_of_integral_eq_zero hb hconv
    (D := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (fun x hx y hy ↦ dist_eq_norm x y ▸ Metric.dist_le_diam_of_mem hb hx hy) hint
  have hval_sq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (W1p.value v x) ^ 2 =
      neumannL2Bilin Ω v v := by
    rw [neumannL2Bilin_apply, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hgrad_sq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient v x‖ ^ 2 =
      neumannDirichletBilin Ω v v := by
    rw [neumannDirichletBilin_self, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  rw [hval_sq, hgrad_sq] at hpw
  have hbound : (Real.pi ^ 2 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2) *
      neumannL2Bilin Ω v v ≤ neumannDirichletBilin Ω v v := by
    have hmul := mul_le_mul_of_nonneg_left hpw
      (by positivity : 0 ≤ Real.pi ^ 2 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2)
    have hcancel : (Real.pi ^ 2 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2) *
        ((Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) / Real.pi) ^ 2 *
          neumannDirichletBilin Ω v v) = neumannDirichletBilin Ω v v := by
      field_simp [hd.ne', Real.pi_pos.ne']
    rwa [hcancel] at hmul
  have hpos_v : 0 < neumannL2Bilin Ω v v := neumannL2Bilin_isPosDefOn_top Ω v trivial hvne
  have hle_ray := (LinearMap.BilinForm.le_rayleighQuotient_iff hpos_v).mpr hbound
  have hbddW := @LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _
    (neumannDirichletBilin Ω) (neumannL2Bilin Ω) W hFinW
    ((neumannL2Bilin_isPosDefOn_top Ω).mono hW_top)
  exact le_trans hle_ray (le_csSup hbddW ⟨v, ⟨hvW, hvne⟩, rfl⟩)

/-- On every nonempty bounded convex open domain `Ω` in `ℝ^n` (`1 ≤ n`), the first nontrivial
variational Neumann eigenvalue `μ_1(Ω)` is strictly positive. -/
theorem neumannEigenvalue_one_pos_of_convex {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < neumannEigenvalue Ω 1 := by
  have hd : 0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    diam_pos_of_nonempty_isBounded hn hne hb
  have hpw := payne_weinberger_neumannEigenvalue_one_ge hn hne hconv hb
  exact lt_of_lt_of_le (by positivity) hpw

/-- Multiplicative form of the Payne–Weinberger inequality: `π^2 ≤ μ_1(Ω) * (diam Ω)^2` for every
nonempty bounded convex open domain `Ω` in `ℝ^n` (`1 ≤ n`). -/
theorem payne_weinberger_mul_diam_sq_ge {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.pi ^ 2 ≤
      neumannEigenvalue Ω 1 * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  have hd : 0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 :=
    pow_pos (diam_pos_of_nonempty_isBounded hn hne hb) 2
  exact (div_le_iff₀ hd).mp (payne_weinberger_neumannEigenvalue_one_ge hn hne hconv hb)

/-- Diameter lower bound from the Payne–Weinberger inequality: `π / √(μ_1(Ω)) ≤ diam Ω` for every
nonempty bounded convex open domain `Ω` in `ℝ^n` (`1 ≤ n`). -/
theorem payne_weinberger_diam_ge {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.pi / Real.sqrt (neumannEigenvalue Ω 1) ≤
      Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hpos : 0 < neumannEigenvalue Ω 1 :=
    neumannEigenvalue_one_pos_of_convex hn hne hconv hb
  have hd : 0 ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := Metric.diam_nonneg
  have hmul := payne_weinberger_mul_diam_sq_ge hn hne hconv hb
  have hsq : (Real.pi / Real.sqrt (neumannEigenvalue Ω 1)) ^ 2 ≤
      Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hpos.le, div_le_iff₀ hpos, mul_comm]
    exact hmul
  exact le_of_sq_le_sq hsq hd

/-! ### Section 2: One-Dimensional Open Intervals and Their Exact Neumann Spectrum -/

/-- Canonical linear isometric equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
private noncomputable def realToEuclid1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
      invFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i; rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i; rfl }
    (fun t ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp)
    (fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp)

private theorem realToEuclid1_apply_zero (t : ℝ) : realToEuclid1 t 0 = t := rfl

private theorem realToEuclid1_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    realToEuclid1.symm x = x 0 := rfl

/-- The one-dimensional open interval `(a, b)` inside `EuclideanSpace ℝ (Fin 1)`. -/
def intervalOpen1D (a b : ℝ) : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | a < x 0 ∧ x 0 < b},
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)⟩

theorem intervalOpen1D_def (a b : ℝ) :
    (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) = {x | a < x 0 ∧ x 0 < b} := by
  rfl

@[simp, grind =]
theorem mem_intervalOpen1D_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ intervalOpen1D a b ↔ a < x 0 ∧ x 0 < b := by
  exact Iff.rfl

private theorem image_realToEuclid1_Ioo (a b : ℝ) :
    realToEuclid1 '' Set.Ioo a b = (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) := by
  ext x
  simp only [Set.mem_image, Set.mem_Ioo, SetLike.mem_coe, mem_intervalOpen1D_iff]
  refine ⟨fun ⟨t, ht, htx⟩ ↦ ?_, fun hx ↦ ⟨x 0, hx, ?_⟩⟩
  · subst htx
    exact ht
  · ext i
    fin_cases i
    rfl

private theorem preimage_realToEuclid1_intervalOpen1D (a b : ℝ) :
    realToEuclid1 ⁻¹' (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) = Set.Ioo a b := by
  ext t
  exact Iff.rfl

/-- `intervalOpen1D a b` is nonempty whenever `a < b`. -/
theorem nonempty_intervalOpen1D {a b : ℝ} (hab : a < b) :
    (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
  ⟨realToEuclid1 ((a + b) / 2), by simp [realToEuclid1_apply_zero]; constructor <;> linarith⟩

/-- `intervalOpen1D a b` is convex in `EuclideanSpace ℝ (Fin 1)` for all `a, b : ℝ`. -/
theorem convex_intervalOpen1D (a b : ℝ) :
    Convex ℝ (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [← image_realToEuclid1_Ioo]
  exact (convex_Ioo a b).linear_image realToEuclid1.toLinearMap

/-- `intervalOpen1D a b` is bounded in `EuclideanSpace ℝ (Fin 1)` for all `a, b : ℝ`. -/
theorem isBounded_intervalOpen1D (a b : ℝ) :
    IsBounded (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [← image_realToEuclid1_Ioo]
  exact realToEuclid1.lipschitzWith.isBounded_image (Metric.isBounded_Ioo a b)

/-- The Euclidean diameter of `intervalOpen1D a b` equals `b - a` whenever `a < b`. -/
theorem diam_intervalOpen1D {a b : ℝ} (hab : a < b) :
    Metric.diam (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) = b - a := by
  rw [← image_realToEuclid1_Ioo, realToEuclid1.isometry.diam_image, Real.diam_Ioo hab.le]

private theorem volume_intervalOpen1D (a b : ℝ) :
    volume (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) = ENNReal.ofReal (b - a) := by
  have hmp : MeasurePreserving realToEuclid1 volume volume := realToEuclid1.measurePreserving
  have hmeas : MeasurableSet (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) :=
    (intervalOpen1D a b).isOpen.measurableSet
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet, preimage_realToEuclid1_intervalOpen1D,
    Real.volume_Ioo]

/-! #### Completeness and weak Neumann eigenbasis on `(0, 1)` -/

private noncomputable def evenExtUnit (g : ℝ → ℝ) : ℝ → ℂ :=
  fun x ↦ if 0 < x then (g x : ℂ) else (g (-x) : ℂ)

private theorem fourier_add_fourier_neg_unit (n : ℤ) (y : ℝ) :
    fourier (-n) (y : AddCircle ((1 : ℝ) - (-1))) +
        fourier (-n) ((-y : ℝ) : AddCircle ((1 : ℝ) - (-1))) =
      2 * (Real.cos (n * Real.pi * y) : ℂ) := by
  set Y : ℂ := ((n * Real.pi * y : ℝ) : ℂ)
  rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_cos, Complex.cos]
  have h1 : 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑y / ↑((1 : ℝ) - -1) = -Y * Complex.I := by
    simp only [Y]; push_cast; ring
  have h2 : 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑(-y) / ↑((1 : ℝ) - -1) = Y * Complex.I := by
    simp only [Y]; push_cast; ring
  rw [h1, h2]
  ring

private theorem memLp_evenExtUnit {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    MemLp (evenExtUnit g) 2 (volume.restrict (Ioc (-1 : ℝ) 1)) := by
  classical
  have hset1 : Ioi (0 : ℝ) ∩ Ioc (-1) 1 = Ioc 0 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, by linarith [hx.1], hx.2⟩⟩
  have hset2 : (Ioi (0 : ℝ))ᶜ ∩ Ioc (-1) 1 = Ioc (-1) 0 := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, not_lt, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, by linarith [hx.2]⟩⟩
  have heq : evenExtUnit g =
      (Ioi (0 : ℝ)).piecewise (fun x ↦ (g x : ℂ)) (fun x ↦ (g (-x) : ℂ)) := by
    ext x; by_cases hx : 0 < x <;> simp [evenExtUnit, Set.piecewise, hx]
  rw [heq]
  refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Ioi, hset1]
    exact hg.ofReal
  · rw [Measure.restrict_restrict measurableSet_Ioi.compl, hset2]
    have hmp : MeasurePreserving (fun x : ℝ ↦ -x) (volume.restrict (Ioc (-1 : ℝ) 0))
        (volume.restrict (Ico (0 : ℝ) 1)) := by
      have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ico (0 : ℝ) 1 = Ioc (-1 : ℝ) 0 := by
        ext x; simp only [mem_preimage, mem_Ico, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      rw [← hpre]
      exact hneg.restrict_preimage measurableSet_Ico
    have hg' : MemLp g 2 (volume.restrict (Ico (0 : ℝ) 1)) := by
      rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact hg'.ofReal.comp_measurePreserving hmp

private theorem ae_eq_zero_of_forall_integral_mul_cos_unit {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (h : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, g x * Real.cos (k * Real.pi * x) = 0) :
    g =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
  have hZ : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, g x * Real.cos (n * Real.pi * x) = 0 := by
    intro n
    rcases n with k | k
    · simpa using h k
    · have hk := h (k + 1)
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_mul, Real.cos_neg]
      simpa using hk
  have hcoeff : ∀ n : ℤ,
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (evenExtUnit g) n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    simp only [smul_eq_mul]
    set F : ℝ → ℂ := fun x ↦ fourier (-n) (x : AddCircle ((1 : ℝ) - (-1)))
    have hFc : Continuous F := (fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
    have hgi : IntervalIntegrable (fun x ↦ (g x : ℂ)) volume 0 1 := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
        isFiniteMeasure_restrict.mpr (by simp)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hg.ofReal.integrable one_le_two)
    have hgi' : IntervalIntegrable (fun x ↦ (g (-x) : ℂ)) volume (-1) 0 := by
      have h0 := (hgi.comp_sub_left 0).symm
      simpa only [zero_sub, neg_zero] using h0
    have hleft : ∫ x in (-1 : ℝ)..0, F x * evenExtUnit g x =
        ∫ y in (0 : ℝ)..1, F (-y) * (g y : ℂ) := by
      have hsub := intervalIntegral.integral_comp_neg (a := -1) (b := 0)
        (f := fun x ↦ F (-x) * (g x : ℂ))
      simp only [neg_zero, neg_neg] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp [evenExtUnit, not_lt.mpr hx.2]
    have hright : ∫ x in (0 : ℝ)..1, F x * evenExtUnit g x =
        ∫ y in (0 : ℝ)..1, F y * (g y : ℂ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hx
      simp [evenExtUnit, hx.1]
    have hint1 : IntervalIntegrable (fun y ↦ F y * (g y : ℂ)) volume 0 1 :=
      hgi.continuousOn_mul hFc.continuousOn
    have hint2 : IntervalIntegrable (fun y ↦ F (-y) * (g y : ℂ)) volume 0 1 :=
      hgi.continuousOn_mul (hFc.comp continuous_neg).continuousOn
    have hintL : IntervalIntegrable (fun x ↦ F x * evenExtUnit g x) volume (-1) 0 := by
      refine (hgi'.continuousOn_mul hFc.continuousOn).congr_ae ?_
      rw [Set.uIoc_of_le (by norm_num)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp [evenExtUnit, not_lt.mpr hx.2]
    have hintR : IntervalIntegrable (fun x ↦ F x * evenExtUnit g x) volume 0 1 := by
      refine hint1.congr_ae ?_
      rw [Set.uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp [evenExtUnit, hx.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft, hright,
      ← intervalIntegral.integral_add hint2 hint1]
    have hpt : ∀ y : ℝ, F (-y) * (g y : ℂ) + F y * (g y : ℂ) =
        2 * ((g y * Real.cos (n * Real.pi * y) : ℝ) : ℂ) := fun y ↦ by
      have hf := fourier_add_fourier_neg_unit n y
      dsimp only [F]
      rw [Complex.ofReal_mul]
      linear_combination (g y : ℂ) * hf
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hZ n]
    simp
  have hzero := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_left (by norm_num : (-1 : ℝ) ≤ 0))
    (IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero (by norm_num : (-1 : ℝ) < 1)
      ((memLp_evenExtUnit hg).integrable one_le_two) hcoeff)
  filter_upwards [hzero, ae_restrict_mem measurableSet_Ioc] with x hx hxm
  simp only [Pi.zero_apply, evenExtUnit, hxm.1, ite_true] at hx
  exact_mod_cast hx

private noncomputable def unitCosNorm (k : ℕ) : ℝ :=
  if k = 0 then 1 else Real.sqrt 2

private noncomputable def unitCosFun (k : ℕ) (t : ℝ) : ℝ :=
  unitCosNorm k * Real.cos (k * Real.pi * t)

private theorem abs_unitCosFun_le (k : ℕ) (t : ℝ) :
    |unitCosFun k t| ≤ Real.sqrt 2 := by
  dsimp only [unitCosFun, unitCosNorm]
  split_ifs with hk
  · subst hk
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, abs_one]
    rw [Real.le_sqrt zero_le_one zero_le_two]
    norm_num
  · rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

private theorem integral_unitCosFun_mul (j k : ℕ) :
    ∫ t in (0 : ℝ)..1, unitCosFun j t * unitCosFun k t = if j = k then 1 else 0 := by
  have hcos_int : ∀ m : ℕ, m ≠ 0 →
      ∫ t in (0 : ℝ)..1, Real.cos (m * Real.pi * t) = 0 := by
    intro m hm
    set c : ℝ := m * Real.pi
    have hc : c ≠ 0 := by
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      positivity
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Real.sin (c * s) / c) (Real.cos (c * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
      have h2 := ((Real.hasDerivAt_sin (c * t)).comp t h1).div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp [c, Real.sin_nat_mul_pi]
  have hprod : ∀ t : ℝ, Real.cos (j * Real.pi * t) * Real.cos (k * Real.pi * t) =
      (Real.cos ((j + k : ℕ) * Real.pi * t) +
        Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi * t)) / 2 := by
    intro t
    have h := Real.two_mul_cos_mul_cos (j * Real.pi * t) (k * Real.pi * t)
    have hadd : j * Real.pi * t + k * Real.pi * t = (j + k : ℕ) * Real.pi * t := by
      push_cast; ring
    have hsub : j * Real.pi * t - k * Real.pi * t = ((j : ℝ) - (k : ℝ)) * Real.pi * t := by ring
    rw [hadd, hsub] at h
    linarith
  have hcos_intable : ∀ m : ℕ,
      IntervalIntegrable (fun t : ℝ ↦ Real.cos (m * Real.pi * t)) volume 0 1 := fun m ↦
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    by_cases hj : j = 0
    · subst hj
      simp [unitCosFun, unitCosNorm]
    · have hnorm_j : unitCosNorm j = Real.sqrt 2 := by simp [unitCosNorm, hj]
      have hrew : ∀ t : ℝ, unitCosFun j t * unitCosFun j t =
          Real.cos ((j + j : ℕ) * Real.pi * t) + 1 := by
        intro t
        dsimp only [unitCosFun]
        rw [hnorm_j]
        have h1 := hprod t
        have hzero : ((j : ℝ) - (j : ℝ)) * Real.pi * t = 0 := by ring
        rw [hzero, Real.cos_zero] at h1
        calc Real.sqrt 2 * Real.cos (j * Real.pi * t) *
              (Real.sqrt 2 * Real.cos (j * Real.pi * t))
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.cos (j * Real.pi * t) * Real.cos (j * Real.pi * t)) := by ring
          _ = Real.cos ((j + j : ℕ) * Real.pi * t) + 1 := by
                rw [Real.mul_self_sqrt zero_le_two, h1]; ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_add (hcos_intable (j + j)) intervalIntegrable_const,
        hcos_int (j + j) (by omega)]
      simp
  · simp only [hjk, ite_false]
    set d : ℕ := if j ≤ k then k - j else j - k
    have hd_ne : d ≠ 0 := by dsimp only [d]; split_ifs <;> omega
    have hrew : ∀ t : ℝ, unitCosFun j t * unitCosFun k t =
        (unitCosNorm j * unitCosNorm k) *
          ((Real.cos ((j + k : ℕ) * Real.pi * t) + Real.cos ((d : ℕ) * Real.pi * t)) / 2) := by
      intro t
      dsimp only [unitCosFun]
      have h1 := hprod t
      have hdist : Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi * t) =
          Real.cos ((d : ℕ) * Real.pi * t) := by
        dsimp only [d]
        split_ifs with hle
        · rw [← Real.cos_neg]; congr 1; rw [Nat.cast_sub hle]; ring
        · have hle' : k ≤ j := by omega
          congr 1; rw [Nat.cast_sub hle']
      rw [hdist] at h1
      linear_combination (unitCosNorm j * unitCosNorm k) * h1
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_add (hcos_intable (j + k)) (hcos_intable d),
      hcos_int (j + k) (by omega), hcos_int d hd_ne]
    simp

private theorem memLp_unitCosFun_euclid (k : ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ unitCosFun k (x 0)) 2
      (volume.restrict (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have hfin : volume (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ := by
    rw [volume_intervalOpen1D]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure
      (volume.restrict (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ unitCosFun k (x 0)) :=
    continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous))
  exact MemLp.of_bound hc.aestronglyMeasurable (Real.sqrt 2)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_unitCosFun_le k (x 0))

private theorem memLp_unitCosGrad_euclid (k : ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (-unitCosNorm k * (k * Real.pi) * Real.sin (k * Real.pi * x 0)) • realToEuclid1 1) 2
      (volume.restrict (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have hfin : volume (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ := by
    rw [volume_intervalOpen1D]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure
      (volume.restrict (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (-unitCosNorm k * (k * Real.pi) * Real.sin (k * Real.pi * x 0)) • realToEuclid1 1) :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous))).smul continuous_const
  exact MemLp.of_bound hc.aestronglyMeasurable (|unitCosNorm k| * (k * Real.pi))
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_smul, realToEuclid1.norm_map, norm_one, mul_one, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * Real.pi)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))

private noncomputable def unitCosW1p (k : ℕ) : W1p volume (intervalOpen1D 0 1) 2 :=
  W1p.mk
    ((memLp_unitCosFun_euclid k).toLp _)
    ((memLp_unitCosGrad_euclid k).toLp _)
    (by
      let Ω := intervalOpen1D 0 1
      let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ unitCosFun k (x 0)
      let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
        fun x ↦ (-unitCosNorm k * (k * Real.pi) * Real.sin (k * Real.pi * x 0)) • realToEuclid1 1
      have hg_cont : Continuous g :=
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous))).smul
          continuous_const
      have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt f (innerSL ℝ (g x)) x := by
        intro x
        have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
            (innerSL ℝ (realToEuclid1 1)) x := by
          have hlin : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
              fun y ↦ ⟪realToEuclid1 1, y⟫_ℝ := by
            ext y
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            simp [realToEuclid1_apply_zero]
          rw [hlin]
          exact (innerSL ℝ (realToEuclid1 1)).hasFDerivAt
        have hd1 : HasDerivAt (unitCosFun k)
            (-unitCosNorm k * (k * Real.pi) * Real.sin (k * Real.pi * x 0)) (x 0) := by
          have hlin : HasDerivAt (fun t : ℝ ↦ k * Real.pi * t) (k * Real.pi) (x 0) := by
            simpa [mul_one] using (hasDerivAt_id (x 0)).const_mul (k * Real.pi)
          have hmul := ((Real.hasDerivAt_cos _).comp (x 0) hlin).const_mul (unitCosNorm k)
          have hval_eq : unitCosNorm k * (-Real.sin (k * Real.pi * x 0) * (k * Real.pi)) =
              -unitCosNorm k * (k * Real.pi) * Real.sin (k * Real.pi * x 0) := by ring
          rw [← hval_eq]
          exact hmul
        have hcomp := hd1.comp_hasFDerivAt x hproj
        dsimp only [g]
        rw [map_smul]
        exact hcomp
      have hloc : LocallyIntegrableOn (fderiv ℝ f) (Ω : Set _) volume := by
        have heq : fderiv ℝ f = fun x ↦ innerSL ℝ (g x) := by
          ext x v; exact (hfderiv x).fderiv ▸ rfl
        rw [heq]
        exact ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 1))).continuous.comp
          hg_cont).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
      have hw := hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := Ω) hloc
        (fun x _ ↦ (hfderiv x).differentiableAt)
      refine (hw.congr_ae (memLp_unitCosFun_euclid k).coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [(memLp_unitCosGrad_euclid k).coeFn_toLp] with x hx
      rw [hx, (hfderiv x).fderiv])

private theorem value_unitCosW1p_ae (k : ℕ) :
    W1p.value (unitCosW1p k) =ᵐ[volume.restrict
        (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ unitCosFun k (x 0) := by
  rw [unitCosW1p, W1p.value_mk]
  exact (memLp_unitCosFun_euclid k).coeFn_toLp

private theorem gradient_unitCosW1p_ae (k : ℕ) :
    W1p.gradient (unitCosW1p k) =ᵐ[volume.restrict
        (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ (-unitCosNorm k * (k * Real.pi) * Real.sin (k * Real.pi * x 0)) •
        realToEuclid1 1 := by
  rw [unitCosW1p, W1p.gradient_mk]
  exact (memLp_unitCosGrad_euclid k).coeFn_toLp

private theorem neumannDirichletBilin_unitCosW1p (k : ℕ)
    (v : W1p volume (intervalOpen1D 0 1) 2) :
    neumannDirichletBilin (intervalOpen1D 0 1) (unitCosW1p k) v =
      ((k : ℝ) * Real.pi) ^ 2 * neumannL2Bilin (intervalOpen1D 0 1) (unitCosW1p k) v := by
  let I : Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
  have hpre : (I : Set ℝ) = realToEuclid1.toAffineIsometryEquiv ⁻¹'
      (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1))) :=
    (preimage_realToEuclid1_intervalOpen1D 0 1).symm
  let v1 : W1p volume I 2 :=
    W1p.compAffineIsometryEquivL realToEuclid1.toAffineIsometryEquiv hpre v
  have hmp : MeasurePreserving realToEuclid1 (volume.restrict (I : Set ℝ))
      (volume.restrict (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) := by
    have h1 := realToEuclid1.measurePreserving.restrict_preimage
      (intervalOpen1D 0 1).isOpen.measurableSet
    rwa [preimage_realToEuclid1_intervalOpen1D] at h1
  have hv1_val : W1p.value v1 =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ W1p.value v (realToEuclid1 t) :=
    W1p.value_compAffineIsometryEquivL_ae realToEuclid1.toAffineIsometryEquiv hpre v
  have hv1_grad : W1p.gradient v1 =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ realToEuclid1.symm (W1p.gradient v (realToEuclid1 t)) :=
    W1p.gradient_compAffineIsometryEquivL_ae realToEuclid1.toAffineIsometryEquiv hpre v
  have hLHS : neumannDirichletBilin (intervalOpen1D 0 1) (unitCosW1p k) v =
      ∫ t in (0 : ℝ)..1,
        (-unitCosNorm k * (k * Real.pi) * Real.sin (k * Real.pi * t)) * W1p.gradient v1 t := by
    rw [neumannDirichletBilin_apply, L2.inner_def]
    have h1 : ∫ x in (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
        ⟪W1p.gradient (unitCosW1p k) x, W1p.gradient v x⟫_ℝ =
        ∫ t in (I : Set ℝ),
          ⟪W1p.gradient (unitCosW1p k) (realToEuclid1 t),
            W1p.gradient v (realToEuclid1 t)⟫_ℝ :=
      (hmp.integral_comp' (f := realToEuclid1.toHomeomorph.toMeasurableEquiv)
        (g := fun x ↦ ⟪W1p.gradient (unitCosW1p k) x, W1p.gradient v x⟫_ℝ)).symm
    rw [h1, intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hmp.quasiMeasurePreserving.ae (gradient_unitCosW1p_ae k), hv1_grad]
      with t hgt hvt
    rw [hgt, realToEuclid1_apply_zero, real_inner_smul_left]
    have hsymm : ⟪realToEuclid1 1, W1p.gradient v (realToEuclid1 t)⟫_ℝ =
        realToEuclid1.symm (W1p.gradient v (realToEuclid1 t)) := by
      have := realToEuclid1.symm.inner_map_map (realToEuclid1 1) (W1p.gradient v (realToEuclid1 t))
      rw [LinearIsometryEquiv.symm_apply_apply] at this
      simpa using this.symm
    rw [hsymm, hvt]
  have hRHS : neumannL2Bilin (intervalOpen1D 0 1) (unitCosW1p k) v =
      ∫ t in (0 : ℝ)..1, unitCosFun k t * W1p.value v1 t := by
    rw [neumannL2Bilin_apply, L2.inner_def]
    have h1 : ∫ x in (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
        ⟪W1p.value (unitCosW1p k) x, W1p.value v x⟫_ℝ =
        ∫ t in (I : Set ℝ),
          ⟪W1p.value (unitCosW1p k) (realToEuclid1 t),
            W1p.value v (realToEuclid1 t)⟫_ℝ :=
      (hmp.integral_comp' (f := realToEuclid1.toHomeomorph.toMeasurableEquiv)
        (g := fun x ↦ ⟪W1p.value (unitCosW1p k) x, W1p.value v x⟫_ℝ)).symm
    rw [h1, intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hmp.quasiMeasurePreserving.ae (value_unitCosW1p_ae k), hv1_val]
      with t hvt1 hvt2
    rw [hvt1, hvt2, realToEuclid1_apply_zero]
    simp [mul_comm]
  rw [hLHS, hRHS]
  let u1f : ℝ → ℝ := fun t ↦ -unitCosNorm k * (k * Real.pi) * Real.sin (k * Real.pi * t)
  let u1g : ℝ → ℝ := fun t ↦ -unitCosNorm k * (k * Real.pi) ^ 2 * Real.cos (k * Real.pi * t)
  have hu1_deriv : ∀ t : ℝ, HasDerivAt u1f (u1g t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ k * Real.pi * s) (k * Real.pi) t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul (k * Real.pi)
    have hmul := ((Real.hasDerivAt_sin _).comp t hlin).const_mul (-unitCosNorm k * (k * Real.pi))
    have hval_eq :
        (-unitCosNorm k * (k * Real.pi)) * (Real.cos (k * Real.pi * t) * (k * Real.pi)) =
          u1g t := by
      dsimp only [u1g]; ring
    rw [← hval_eq]
    exact hmul
  have : IsFiniteMeasure (volume.restrict (I : Set ℝ)) :=
    isFiniteMeasure_restrict.mpr (by simp [I])
  have hu1f_cont : Continuous u1f :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hu1g_cont : Continuous u1g :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hu1f_lp : MemLp u1f 2 (volume.restrict (I : Set ℝ)) :=
    MemLp.of_bound hu1f_cont.aestronglyMeasurable (|unitCosNorm k| * (k * Real.pi))
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [u1f]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * Real.pi)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
  have hu1g_lp : MemLp u1g 2 (volume.restrict (I : Set ℝ)) :=
    MemLp.of_bound hu1g_cont.aestronglyMeasurable (|unitCosNorm k| * (k * Real.pi) ^ 2)
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [u1g]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (sq_nonneg ((k : ℝ) * Real.pi))]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  let u1 : W1p volume I 2 := W1p.mk (hu1f_lp.toLp u1f) (hu1g_lp.toLp u1g) (by
    have hloc : LocallyIntegrableOn (fderiv ℝ u1f) (I : Set ℝ) volume := by
      have heq : fderiv ℝ u1f = fun t ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (u1g t) := by
        ext t; simp [(hu1_deriv t).hasFDerivAt.fderiv, smul_eq_mul]
      rw [heq]
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) |>.continuous.comp
        hu1g_cont).continuousOn.locallyIntegrableOn I.isOpen.measurableSet
    have hw := hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := I) hloc
      (fun t _ ↦ (hu1_deriv t).differentiableAt)
    refine (hw.congr_ae hu1f_lp.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hu1g_lp.coeFn_toLp] with t ht
    rw [ht]
    ext
    simp [(hu1_deriv t).hasFDerivAt.fderiv, innerSL_apply_apply])
  have hu1_val_ae : W1p.value u1 =ᵐ[volume.restrict (I : Set ℝ)] u1f := by
    rw [W1p.value_mk]; exact hu1f_lp.coeFn_toLp
  have hu1_grad_ae : W1p.gradient u1 =ᵐ[volume.restrict (I : Set ℝ)] u1g := by
    rw [W1p.gradient_mk]; exact hu1g_lp.coeFn_toLp
  let u1c : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ u1f t.val, hu1f_cont.comp continuous_subtype_val⟩
  have hu1_rep : W1p.intervalRepresentativeL zero_lt_one u1 = u1c := by
    apply (W1p.intervalRepresentativeL_eq_iff zero_lt_one u1 u1c).mpr
    filter_upwards [hu1_val_ae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    exact ht
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one u1 v1
  have htrace0 : (W1p.intervalTraceL zero_lt_one u1).1 = 0 := by
    rw [W1p.intervalTraceL_apply, hu1_rep]; simp [u1c, u1f]
  have htrace1 : (W1p.intervalTraceL zero_lt_one u1).2 = 0 := by
    rw [W1p.intervalTraceL_apply, hu1_rep]; simp [u1c, u1f, Real.sin_nat_mul_pi]
  rw [htrace0, htrace1, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have hL_congr : ∫ t in (0 : ℝ)..1, u1f t * W1p.gradient v1 t =
      ∫ t in (0 : ℝ)..1,
        W1p.intervalRepresentativeL zero_lt_one u1 (projIcc 0 1 zero_le_one t) *
          W1p.gradient v1 t := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hu1_rep]
    change u1f t * W1p.gradient v1 t = u1f (projIcc 0 1 zero_le_one t).val * W1p.gradient v1 t
    rw [projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]
  have hR_congr : -∫ t in (0 : ℝ)..1,
      W1p.gradient u1 t * W1p.intervalRepresentativeL zero_lt_one v1 (projIcc 0 1 zero_le_one t) =
      ((k : ℝ) * Real.pi) ^ 2 * ∫ t in (0 : ℝ)..1, unitCosFun k t * W1p.value v1 t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hu1_grad_ae, W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v1]
      with t hgt hvt
    rw [hgt, ← hvt]
    dsimp only [u1g, unitCosFun]
    ring
  rw [hL_congr, hibp, hR_congr]

private theorem neumannEigenvalue_intervalOpen1D_unit (k : ℕ) :
    neumannEigenvalue (intervalOpen1D 0 1) k = ((k : ℝ) * Real.pi) ^ 2 := by
  let H := Lp ℝ 2 (volume.restrict (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1))))
  let I : Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
  have hmp : MeasurePreserving realToEuclid1 (volume.restrict (I : Set ℝ))
      (volume.restrict (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) := by
    have h1 := realToEuclid1.measurePreserving.restrict_preimage
      (intervalOpen1D 0 1).isOpen.measurableSet
    rwa [preimage_realToEuclid1_intervalOpen1D] at h1
  let v : ℕ → H := fun j ↦ W1p.value (unitCosW1p j)
  have hortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    have h1 : ∫ x in (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1))), ⟪v i x, v j x⟫_ℝ =
        ∫ t in (I : Set ℝ), ⟪v i (realToEuclid1 t), v j (realToEuclid1 t)⟫_ℝ :=
      (hmp.integral_comp' (f := realToEuclid1.toHomeomorph.toMeasurableEquiv)
        (g := fun x ↦ ⟪v i x, v j x⟫_ℝ)).symm
    rw [h1]
    change ∫ t in Set.Ioo (0 : ℝ) 1, ⟪v i (realToEuclid1 t), v j (realToEuclid1 t)⟫_ℝ =
      if i = j then 1 else 0
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ t in (0 : ℝ)..1, ⟪v i (realToEuclid1 t), v j (realToEuclid1 t)⟫_ℝ =
        ∫ t in (0 : ℝ)..1, unitCosFun i t * unitCosFun j t := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        ← restrict_Ioo_eq_restrict_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [hmp.quasiMeasurePreserving.ae (value_unitCosW1p_ae i),
        hmp.quasiMeasurePreserving.ae (value_unitCosW1p_ae j)] with t hit hjt
      rw [hit, hjt, realToEuclid1_apply_zero]
      simp [mul_comm]
    rw [hcongr, integral_unitCosFun_mul i j]
  have hcomplete : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have h0 : ∀ j : ℕ, ⟪v j, f⟫_ℝ = 0 := fun j ↦ hf (v j) (Submodule.subset_span ⟨j, rfl⟩)
    let g : ℝ → ℝ := fun t ↦ f (realToEuclid1 t)
    have hg_lp : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact (Lp.memLp f).comp_measurePreserving hmp
    have hg_ortho : ∀ j : ℕ, ∫ t in (0 : ℝ)..1, g t * Real.cos (j * Real.pi * t) = 0 := by
      intro j
      have hj := h0 j
      rw [L2.inner_def] at hj
      have h1 : ∫ x in (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1))), ⟪v j x, f x⟫_ℝ =
          ∫ t in (I : Set ℝ), ⟪v j (realToEuclid1 t), g t⟫_ℝ :=
        (hmp.integral_comp' (f := realToEuclid1.toHomeomorph.toMeasurableEquiv)
          (g := fun x ↦ ⟪v j x, f x⟫_ℝ)).symm
      rw [h1] at hj
      have h2 : ∫ t in (I : Set ℝ), ⟪v j (realToEuclid1 t), g t⟫_ℝ =
          unitCosNorm j * ∫ t in (0 : ℝ)..1, g t * Real.cos (j * Real.pi * t) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc,
          ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hmp.quasiMeasurePreserving.ae (value_unitCosW1p_ae j)] with t ht
        rw [ht, realToEuclid1_apply_zero]
        simp only [RCLike.inner_apply, conj_trivial, unitCosFun]
        ring
      rw [h2] at hj
      have hnorm_pos : 0 < unitCosNorm j := by
        dsimp only [unitCosNorm]; split_ifs <;> positivity
      exact (mul_eq_zero.mp hj).resolve_left hnorm_pos.ne'
    have hg0 : g =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
      ae_eq_zero_of_forall_integral_mul_cos_unit hg_lp hg_ortho
    rw [← restrict_Ioo_eq_restrict_Ioc] at hg0
    have hmp_symm : MeasurePreserving realToEuclid1.symm
        (volume.restrict (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1))))
        (volume.restrict (I : Set ℝ)) := by
      have h1 := realToEuclid1.symm.measurePreserving.restrict_preimage I.isOpen.measurableSet
      have hpre' : realToEuclid1.symm ⁻¹' (I : Set ℝ) =
          (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
        ext x; exact Iff.rfl
      rwa [hpre'] at h1
    have hf0 : (f : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict
        (intervalOpen1D 0 1 : Set (EuclideanSpace ℝ (Fin 1)))] 0 := by
      filter_upwards [hmp_symm.quasiMeasurePreserving.ae hg0] with x hx
      have hxeq : realToEuclid1 (realToEuclid1.symm x) = x := realToEuclid1.apply_symm_apply x
      change f x = 0
      rw [← hxeq]
      exact hx
    exact Lp.ext (hf0.trans (Lp.coeFn_zero ℝ 2 _).symm)
  let basis : HilbertBasis ℕ ℝ H := HilbertBasis.mkOfOrthogonalEqBot hortho hcomplete
  have hval : ∀ j, W1p.value (unitCosW1p j) = basis j := fun j ↦ by simp [basis, v]
  let ν : ℕ → ℝ := fun j ↦ ((j : ℝ) * Real.pi) ^ 2
  have hν_mono : Monotone ν := fun i j hij ↦ by
    dsimp only [ν]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) Real.pi_pos.le) 2
  have hν_tend : Tendsto ν atTop atTop := by
    have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ) * Real.pi) atTop atTop :=
      Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  exact (neumannEigenvalue_and_counting_of_hilbertBasis hν_mono hν_tend hval
    neumannDirichletBilin_unitCosW1p).1 k

/-- Exact variational Neumann Laplacian eigenvalues on any nonempty bounded open interval
`(a, b) ⊆ ℝ^1` (`a < b`): `μ_k((a, b)) = (k π / (b - a))^2` for all `k : ℕ`, proved
unconditionally under standard Lean axioms. -/
theorem neumannEigenvalue_intervalOpen1D {a b : ℝ} (hab : a < b) (k : ℕ) :
    neumannEigenvalue (intervalOpen1D a b) k = ((k : ℝ) * Real.pi / (b - a)) ^ 2 := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 1)) (realToEuclid1 a)
  have heq : intervalOpen1D a b = mapOpen e (scaleOpen (b - a) hlen (intervalOpen1D 0 1)) := by
    apply Opens.ext
    ext x
    simp only [coe_mapOpen, coe_scaleOpen, Set.mem_image, SetLike.mem_coe, mem_intervalOpen1D_iff]
    constructor
    · intro hx
      let z := realToEuclid1 ((x 0 - a) / (b - a))
      have hz : 0 < z 0 ∧ z 0 < 1 := by
        simp only [z, realToEuclid1_apply_zero]
        exact ⟨div_pos (sub_pos.mpr hx.1) hlen, (div_lt_one hlen).mpr (by linarith [hx.2])⟩
      refine ⟨(b - a) • z, ⟨z, hz, rfl⟩, ?_⟩
      ext i
      rw [Subsingleton.elim i 0]
      simp only [e, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, z, realToEuclid1_apply_zero]
      field_simp [hlen.ne']
      ring
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simp only [e, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, realToEuclid1_apply_zero]
      exact ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  rw [heq, neumannEigenvalue_mapOpen, neumannEigenvalue_scaleOpen,
    neumannEigenvalue_intervalOpen1D_unit, div_pow]

/-- Exact equality in the one-dimensional Payne–Weinberger bound on `(a, b)` (`a < b`), proved
unconditionally under standard Lean axioms: `μ_1((a, b)) = π^2 / (diam (a, b))^2`. -/
theorem payne_weinberger_intervalOpen1D_eq {a b : ℝ} (hab : a < b) :
    neumannEigenvalue (intervalOpen1D a b) 1 =
      Real.pi ^ 2 / Metric.diam (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 := by
  rw [neumannEigenvalue_intervalOpen1D hab 1, diam_intervalOpen1D hab]
  simp [div_pow]

/-- Unconditional one-dimensional Payne–Weinberger inequality on `(a, b)` (`a < b`) under standard
Lean axioms. -/
theorem payne_weinberger_intervalOpen1D_le {a b : ℝ} (hab : a < b) :
    Real.pi ^ 2 / Metric.diam (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 ≤
      neumannEigenvalue (intervalOpen1D a b) 1 :=
  (payne_weinberger_intervalOpen1D_eq hab).symm.le

/-! ### Section 3: Disconnected Non-Convex Sharpness Counterexample -/

private theorem memLp_openIndicator {n : ℕ} {Ω A : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] :
    MemLp ((A : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ (1 : ℝ))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  exact MemLp.of_bound
    (measurable_const.indicator A.isOpen.measurableSet).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (A : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hx])

private noncomputable def openIndicatorW1p {n : ℕ}
    {Ω A B : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ (A : Set _) ∪ (B : Set _))
    (hdisj : Disjoint (A : Set (EuclideanSpace ℝ (Fin n))) (B : Set (EuclideanSpace ℝ (Fin n)))) :
    W1p volume Ω 2 :=
  W1p.mk (memLp_openIndicator.toLp _) 0 (by
    let f : EuclideanSpace ℝ (Fin n) → ℝ :=
      (A : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ 1)
    have hfderiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
      intro x hx
      rcases hcov hx with hxA | hxB
      · refine (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [A.isOpen.mem_nhds hxA] with y hy
        simp [f, hy]
      · refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [B.isOpen.mem_nhds hxB] with y hy
        have hyA : y ∉ (A : Set _) := Set.disjoint_right.mp hdisj hy
        simp [f, hyA]
    have hloc : LocallyIntegrableOn (fderiv ℝ f) (Ω : Set _) volume :=
      ((continuousOn_const :
        ContinuousOn (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) (Ω : Set _)).congr
        fun x hx ↦ (hfderiv x hx).fderiv).locallyIntegrableOn Ω.isOpen.measurableSet
    have hw := hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := Ω) hloc
      (fun x hx ↦ (hfderiv x hx).differentiableAt)
    refine (hw.congr_ae memLp_openIndicator.coeFn_toLp.symm).congr_ae_deriv ?_
    have hz := Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    filter_upwards [hz, ae_restrict_mem Ω.isOpen.measurableSet] with x hx0 hxΩ
    rw [hx0, Pi.zero_apply, map_zero, (hfderiv x hxΩ).fderiv])

private theorem value_openIndicatorW1p_ae {n : ℕ}
    {Ω A B : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ (A : Set _) ∪ (B : Set _))
    (hdisj : Disjoint (A : Set (EuclideanSpace ℝ (Fin n))) (B : Set (EuclideanSpace ℝ (Fin n)))) :
    W1p.value (openIndicatorW1p hcov hdisj) =ᵐ[volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      (A : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ 1) := by
  rw [openIndicatorW1p, W1p.value_mk]
  exact memLp_openIndicator.coeFn_toLp

private theorem gradient_openIndicatorW1p {n : ℕ}
    {Ω A B : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ (A : Set _) ∪ (B : Set _))
    (hdisj : Disjoint (A : Set (EuclideanSpace ℝ (Fin n))) (B : Set (EuclideanSpace ℝ (Fin n)))) :
    W1p.gradient (openIndicatorW1p hcov hdisj) = 0 := by
  rw [openIndicatorW1p, W1p.gradient_mk]

private theorem neumannEigenvalue_one_eq_zero_of_disjoint_cover {n : ℕ}
    {Ω U V : Opens (EuclideanSpace ℝ (Fin n))}
    (hU : U ≤ Ω) (hV : V ≤ Ω)
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ (U : Set _) ∪ (V : Set _))
    (hdisj : Disjoint (U : Set (EuclideanSpace ℝ (Fin n))) (V : Set (EuclideanSpace ℝ (Fin n))))
    (hneU : (U : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hneV : (V : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] :
    neumannEigenvalue Ω 1 = 0 := by
  classical
  have hcov' : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin n))) ∪ (U : Set (EuclideanSpace ℝ (Fin n))) :=
    hcov.trans (Set.union_comm (U : Set (EuclideanSpace ℝ (Fin n)))
      (V : Set (EuclideanSpace ℝ (Fin n)))).subset
  let u₁ : W1p volume Ω 2 := openIndicatorW1p hcov hdisj
  let u₂ : W1p volume Ω 2 := openIndicatorW1p hcov' hdisj.symm
  have hu₁_val := value_openIndicatorW1p_ae hcov hdisj
  have hu₂_val := value_openIndicatorW1p_ae hcov' hdisj.symm
  have hu₁_grad : W1p.gradient u₁ = 0 := gradient_openIndicatorW1p _ _
  have hu₂_grad : W1p.gradient u₂ = 0 := gradient_openIndicatorW1p _ _
  let b : Fin 2 → W1p volume Ω 2 := ![u₁, u₂]
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval0 : W1p.value (∑ i : Fin 2, c i • b i) = 0 := by
      rw [hc, ← W1p.valueL_apply, map_zero]
    have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        c 0 * (U : Set _).indicator (fun _ ↦ (1 : ℝ)) x +
          c 1 * (V : Set _).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
      have hsum : W1p.value (c 0 • u₁ + c 1 • u₂) = 0 := by
        simpa [Fin.sum_univ_two, b] using hval0
      have h1 := W1p.value_add_ae (c 0 • u₁) (c 1 • u₂)
      have h2 := W1p.value_smul_ae (c 0) u₁
      have h3 := W1p.value_smul_ae (c 1) u₂
      have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      filter_upwards [h1, h2, h3, hu₁_val, hu₂_val, hz] with x hx1 hx2 hx3 hxu1 hxu2 hxz
      have hxeq : W1p.value (c 0 • u₁ + c 1 • u₂) x = 0 := by rw [hsum]; exact hxz
      rw [hx1, Pi.add_apply, hx2, hx3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hxu1, hxu2] at hxeq
      exact hxeq
    have haeU := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU) hae
    have haeV := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hV) hae
    have hne_aeU : (ae (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))).NeBot :=
      ae_neBot.mpr (Measure.restrict_eq_zero.not.mpr (U.isOpen.measure_pos volume hneU).ne')
    have hne_aeV : (ae (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))))).NeBot :=
      ae_neBot.mpr (Measure.restrict_eq_zero.not.mpr (V.isOpen.measure_pos volume hneV).ne')
    obtain ⟨xU, hxU_eq, hxU_mem⟩ :=
      (haeU.and (ae_restrict_mem U.isOpen.measurableSet)).exists
    obtain ⟨xV, hxV_eq, hxV_mem⟩ :=
      (haeV.and (ae_restrict_mem V.isOpen.measurableSet)).exists
    have hxU_notV : xU ∉ (V : Set _) := Set.disjoint_left.mp hdisj hxU_mem
    have hxV_notU : xV ∉ (U : Set _) := Set.disjoint_right.mp hdisj hxV_mem
    simp only [Set.indicator_of_mem hxU_mem, Set.indicator_of_notMem hxU_notV,
      mul_one, mul_zero, add_zero] at hxU_eq
    simp only [Set.indicator_of_notMem hxV_notU, Set.indicator_of_mem hxV_mem,
      mul_zero, mul_one, zero_add] at hxV_eq
    intro i
    fin_cases i
    · exact hxU_eq
    · exact hxV_eq
  let W : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range b)
  have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range b)
  have hdim : Module.finrank ℝ W = 1 + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hgradW :
      W ≤ LinearMap.ker (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [b, LinearMap.mem_ker, W1p.gradientL_apply, hu₁_grad, hu₂_grad]
  have hle : neumannEigenvalue Ω 1 ≤ 0 := by
    refine neumannEigenvalue_le_of_finrank hdim (C := 0) fun w hw _ ↦ ?_
    have hgw : W1p.gradient w = 0 := by
      simpa [LinearMap.mem_ker, W1p.gradientL_apply] using hgradW hw
    simp [hgw]
  exact le_antisymm hle (neumannEigenvalue_nonneg Ω 1)

/-- On the union `U ⊔ V` of any two disjoint nonempty finite-volume open subsets of `ℝ^n`, the
first nontrivial variational Neumann eigenvalue vanishes: `μ_1(U ⊔ V) = 0`. -/
theorem neumannEigenvalue_one_sup_eq_zero_of_disjoint {n : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (hdisj : Disjoint (U : Set (EuclideanSpace ℝ (Fin n))) (V : Set (EuclideanSpace ℝ (Fin n))))
    (hneU : (U : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hneV : (V : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfinU : volume (U : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (hfinV : volume (V : Set (EuclideanSpace ℝ (Fin n))) < ⊤) :
    neumannEigenvalue (U ⊔ V) 1 = 0 := by
  have hfinΩ : volume ((U ⊔ V : Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
    (measure_union_le (U : Set (EuclideanSpace ℝ (Fin n)))
      (V : Set (EuclideanSpace ℝ (Fin n)))).trans_lt (ENNReal.add_lt_top.mpr ⟨hfinU, hfinV⟩)
  have : IsFiniteMeasure (volume.restrict
      ((U ⊔ V : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfinΩ.ne
  exact neumannEigenvalue_one_eq_zero_of_disjoint_cover le_sup_left le_sup_right
    Subset.rfl hdisj hneU hneV

/-- Hypothesis-sharpness of convexity in the Payne–Weinberger inequality: there exists a nonempty
bounded non-convex open subset `Ω ⊆ ℝ^1` for which `μ_1(Ω) < π^2 / (diam Ω)^2`. -/
theorem exists_nonconvex_lt_payne_weinberger :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin 1)),
      (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ¬ Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      neumannEigenvalue Ω 1 <
        Real.pi ^ 2 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 := by
  let U := intervalOpen1D (-2) (-1)
  let V := intervalOpen1D 1 2
  let Ω := U ⊔ V
  have hneU : (U : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_intervalOpen1D (by norm_num)
  have hneV : (V : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_intervalOpen1D (by norm_num)
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := hneU.mono Set.subset_union_left
  have hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    (isBounded_intervalOpen1D (-2) (-1)).union (isBounded_intervalOpen1D 1 2)
  have hnotconv : ¬ Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro hconv
    let x := realToEuclid1 (-3 / 2)
    let y := realToEuclid1 (3 / 2)
    have hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
      Or.inl (by simp [U, x, realToEuclid1_apply_zero]; norm_num)
    have hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
      Or.inr (by simp [V, y, realToEuclid1_apply_zero]; norm_num)
    have hmid := hconv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h0 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 = 0 := by
      change (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * y 0 = 0
      simp [x, y, realToEuclid1_apply_zero]
      ring
    rcases hmid with hU | hV
    · rw [SetLike.mem_coe, mem_intervalOpen1D_iff, h0] at hU; linarith
    · rw [SetLike.mem_coe, mem_intervalOpen1D_iff, h0] at hV; linarith
  have hdisj : Disjoint (U : Set (EuclideanSpace ℝ (Fin 1)))
      (V : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    rw [SetLike.mem_coe, mem_intervalOpen1D_iff] at hxU hxV
    linarith
  have hfinU : volume (U : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ := by
    rw [volume_intervalOpen1D]; exact ENNReal.ofReal_lt_top
  have hfinV : volume (V : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ := by
    rw [volume_intervalOpen1D]; exact ENNReal.ofReal_lt_top
  have hmu0 : neumannEigenvalue Ω 1 = 0 :=
    neumannEigenvalue_one_sup_eq_zero_of_disjoint hdisj hneU hneV hfinU hfinV
  have hd : 0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    diam_pos_of_nonempty_isBounded (le_refl 1) hne hb
  refine ⟨Ω, hne, hb, hnotconv, ?_⟩
  rw [hmu0]
  positivity

end Spectral
