/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedTesting

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import PaperLib.MeasureTheory.Function.VitaliConvergence

/-!
# Localized Truncation Energy Bounds Near Singular Supports

Under standard Lean axioms, this module establishes localized truncation energy estimates near
singular supports for renormalized $p$-Laplace solutions: shared $L^{p'}$ energy and flux bounds,
an eventual $L^q$ norm bound for strongly convergent sequences in arbitrary measure spaces, a
deterministic single-solution localized truncation energy inequality obtained by testing with
`(1 - r (T_{2M}(u))) (k - T_k(u)) ψ`, and the asymptotic small-energy cutoff bound near a
zero-capacity compact support of `μsPos` disjoint from a cutoff capturing `μsNeg`.

## Main declarations

* `PaperLib.Analysis.NonlinearPotentialPDE.eLpNorm_pLaplaceVec_le_of_energy`: $L^{p'}$ norm bound
  for the $p$-Laplace flux `pLaplaceVec p v` from the $p$-energy `∫_Ω ‖v‖^p ≤ M`.
* `PaperLib.Analysis.NonlinearPotentialPDE.eventually_eLpNorm_le_add_of_tendsto`: eventual $L^q$
  norm and $q$-th power integral bounds for a family converging strongly in $L^q(\mu)$
  ($1 \le q < \infty$) within tolerance $\varepsilon > 0$.
* `PaperLib.Analysis.NonlinearPotentialPDE.energy_near_cutoff_pos_single`: deterministic localized
  $W_0^{1,p}$ truncation energy bound for a single signed renormalized $p$-Laplace solution near a
  smooth cutoff `ψ` and a $C^1$ ramp `r`.
* `PaperLib.Analysis.NonlinearPotentialPDE.exists_cutoff_energy_le`: asymptotic small-energy cutoff
  bound near a zero-capacity compact support `K` of `μsPos`, disjoint from an existing cutoff
  `ψOther` capturing `μsNeg`.

## References

* G. Dal Maso, F. Murat, L. Orsina, and A. Prignet, *Definition and existence of renormalized
  solutions of elliptic equations with general measure data*, C. R. Acad. Sci. Paris Sér. I Math.
  325 (1997), 481–486, DOI: 10.1016/s0764-4442(97)88893-3.
* L. Boccardo, T. Gallouët, and L. Orsina, *Existence and uniqueness of entropy solutions for
  nonlinear elliptic equations with measure data*, Ann. Inst. H. Poincaré C Anal. Non Linéaire
  13 (1996), 539–551, DOI: 10.1016/s0294-1449(16)30113-5.
* P. Lindqvist, *Notes on the Stationary p-Laplace Equation*, Springer, 2019,
  DOI: 10.1007/978-3-030-14501-9.
* V. Maz'ya, *Sobolev Spaces*, Springer, 2011, DOI: 10.1007/978-3-642-15564-2.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.NonlinearPotentialPDE

open TauCeti.PDE PaperLib.MeasureTheory

/-! ### 1. Shared Energy and Flux Helpers -/

section Helpers

variable {N : ℕ}

private lemma integrable_norm_rpow_of_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {r : ℝ} (hr : 0 < r) {v : α → E}
    (hv : MemLp v (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ ‖v x‖ ^ r) μ := by
  have h := memLp_one_iff_integrable.mp
    (hv.norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal hr.le] using h

private lemma integrable_mul_unit_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {r : ℝ} (hr : 0 < r)
    {a : α → ℝ} {v : α → E} (ha_m : AEStronglyMeasurable a μ)
    (ha_rng : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hv : MemLp v (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ a x * ‖v x‖ ^ r) μ := by
  have hnorm := integrable_norm_rpow_of_memLp hr hv
  refine hnorm.mono (ha_m.mul hnorm.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_rng x).1,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (ha_rng x).2

private lemma add_rpow_le_two_rpow {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ 2 ^ (r - 1) * (a ^ r + b ^ r) := by
  have hconv := (convexOn_rpow hr).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h1 : (a + b) ^ r = 2 ^ r * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ r := by
    rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 1; ring
  rw [h1]
  calc 2 ^ r * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ r
      ≤ 2 ^ r * ((1 / 2 : ℝ) * a ^ r + (1 / 2 : ℝ) * b ^ r) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = 2 ^ (r - 1) * (a ^ r + b ^ r) := by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring

private lemma exists_gradient_bound_of_hasCompactSupport
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x, ‖gradient ψ x‖ ≤ G := by
  obtain ⟨G₀, hG₀⟩ := hψ_cs.exists_bound_of_continuousOn
    (hψ_cd.continuous_gradient one_ne_zero).continuousOn
  refine ⟨max G₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · exact (hG₀ x hx).trans (le_max_left _ _)
  · rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero, norm_zero]
    exact le_max_right _ _

private lemma conj_conj_eq {p : ℝ} (hp1 : 1 < p) : (p / (p - 1)) / (p / (p - 1) - 1) = p := by
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
  field_simp; ring

private lemma isSignedCapacityDecomp_integrableOn_f {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g) :
    IntegrableOn f Ω volume := by
  rcases isSignedCapacityDecomp_iff.mp h with ⟨_, _, _, _, _, _, _, _, _, hf_int, _, _⟩
  exact hf_int

private lemma isSignedCapacityDecomp_memLp_g {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g) :
    MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := by
  rcases isSignedCapacityDecomp_iff.mp h with ⟨_, _, _, _, _, _, _, _, _, _, hg_lp, _⟩
  exact hg_lp

/-- The `L^{p'}` norm of the `p`-Laplace flux `pLaplaceVec p v` is bounded by `M^((p-1)/p)`
whenever `∫_Ω ‖v‖^p ≤ M`. -/
theorem eLpNorm_pLaplaceVec_le_of_energy {p M : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hv : MemLp v (ENNReal.ofReal p) (volume.restrict Ω))
    (hen : ∫ x in Ω, ‖v x‖ ^ p ∂volume ≤ M) :
    (eLpNorm (fun x ↦ pLaplaceVec p (v x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict Ω)).toReal ≤ M ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp1)
  have hJv := memLp_pLaplaceVec_of_memLp hp1 hv
  have heq := eLpNorm_toReal_rpow_eq_integral hq0 hJv
  have hint : ∫ x in Ω, ‖pLaplaceVec p (v x)‖ ^ (p / (p - 1)) ∂volume =
      ∫ x in Ω, ‖v x‖ ^ p ∂volume :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [norm_pLaplaceVec hp1, ← Real.rpow_mul (norm_nonneg _),
        mul_div_cancel₀ _ (sub_ne_zero.mpr hp1.ne')])
  rw [hint] at heq
  have hpow := Real.rpow_le_rpow (by positivity) (heq ▸ hen) (by positivity : 0 ≤ (p - 1) / p)
  rwa [← Real.rpow_mul ENNReal.toReal_nonneg,
    div_mul_div_cancel₀ (sub_ne_zero.mpr hp1.ne'), div_self hp0.ne', Real.rpow_one] at hpow

/-- Eventual `L^q` norm and `q`-th power integral bounds for a family converging strongly in
`L^q(μ)` (`1 ≤ q < ∞`) within tolerance `ε > 0`. -/
theorem eventually_eLpNorm_le_add_of_tendsto {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {l : Filter ι} {q ε : ℝ}
    (hq : 1 ≤ q) (hε : 0 < ε) {u : ι → α → E} {v : α → E}
    (hu : ∀ i, MemLp (u i) (ENNReal.ofReal q) μ) (hv : MemLp v (ENNReal.ofReal q) μ)
    (hconv : Tendsto (fun i ↦ eLpNorm (fun x ↦ u i x - v x) (ENNReal.ofReal q) μ) l (𝓝 0)) :
    ∀ᶠ i in l,
      (eLpNorm (u i) (ENNReal.ofReal q) μ).toReal ≤ (eLpNorm v (ENNReal.ofReal q) μ).toReal + ε ∧
      ∫ x, ‖u i x‖ ^ q ∂μ ≤ ((eLpNorm v (ENNReal.ofReal q) μ).toReal + ε) ^ q := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have h1 : ∀ᶠ i in l, eLpNorm (fun x ↦ u i x - v x) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal ε :=
    (hconv.eventually (Iio_mem_nhds hε_pos)).mono fun _ h ↦ h.le
  filter_upwards [h1] with i hi
  have htri : eLpNorm (u i) (ENNReal.ofReal q) μ ≤
      eLpNorm (fun x ↦ u i x - v x) (ENNReal.ofReal q) μ + eLpNorm v (ENNReal.ofReal q) μ := by
    have heq : u i = (fun x ↦ u i x - v x) + v := funext fun x ↦ by simp
    conv_lhs => rw [heq]
    exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq)
  have hne : eLpNorm (fun x ↦ u i x - v x) (ENNReal.ofReal q) μ ≠ ⊤ :=
    (hi.trans_lt ENNReal.ofReal_lt_top).ne
  have htr : (eLpNorm (u i) (ENNReal.ofReal q) μ).toReal ≤
      (eLpNorm v (ENNReal.ofReal q) μ).toReal + ε := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne, hv.eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add hne hv.eLpNorm_ne_top] at hle
    have hir : (eLpNorm (fun x ↦ u i x - v x) (ENNReal.ofReal q) μ).toReal ≤ ε := by
      simpa [ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
    linarith
  refine ⟨htr, ?_⟩
  rw [← eLpNorm_toReal_rpow_eq_integral hq0 (hu i)]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg htr hq0.le

end Helpers

/-! ### 2. Near-Singular-Support Localized Truncation Energy Bounds -/

section NearSingularSupport

variable {N : ℕ}

/-- **Deterministic single-solution localized truncation energy bound**: testing the renormalized
identity at height `2 * M` (`M > k`) with `(1 - r (T_{2M}(u))) (k - T_k(u)) ψ` (`ψ ∈ C_c^1(Ω)`,
`0 ≤ ψ ≤ 1`, `r ∈ C^1(ℝ, [0, 1])` with `r = 0` on `[-k, ∞)`, `r(-(2M)) = 1`, and `0 ≤ -r' ≤ B`)
annihilates both `renormLamPos hu (2 * M)` and `renormLamNeg hu (2 * M)` and bounds
`∫_Ω ψ ‖∇T_k(u)‖^p` by the transition-layer energy, gradient-of-`ψ` errors, and data integrals on
`ψ`. -/
theorem energy_near_cutoff_pos_single {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k M : ℝ} (hk : 0 < k) (hkM : k < M)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_cs : HasCompactSupport ψ) (hψ_ts : tsupport ψ ⊆ Ω)
    (hψ_rng : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    {r : ℝ → ℝ} (hr_cd : ContDiff ℝ 1 r) (hr_rng : ∀ t, 0 ≤ r t ∧ r t ≤ 1)
    (hr_zero : ∀ t, -k ≤ t → r t = 0) (hr_one : r (-(2 * M)) = 1)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ t : ℝ, 0 ≤ -deriv r t ∧ -deriv r t ≤ B) :
    ∫ x in Ω, ψ x * ‖renormGradTrunc hu k x‖ ^ p ∂volume ≤
      8 * k * (∫ x in Ω, (-deriv r (symmTruncEReal (2 * M) (u x))) * ψ x *
        ‖renormGradTrunc hu (2 * M) x‖ ^ p ∂volume) +
      4 * k * (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc hu (2 * M) x))
        (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal *
        (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal -
      2 * (∫ x in Ω, f x * ((1 - r (symmTruncEReal (2 * M) (u x))) *
        (k - symmTruncEReal k (u x)) * ψ x) ∂volume) +
      4 * k * B * (∫ x in Ω, ‖g x‖ ^ (p / (p - 1)) ∂volume) +
      4 * k * (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal *
        (eLpNorm g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal +
      (p - 1) * (2 / p) ^ (p / (p - 1)) *
        (∫ x in Ω, ψ x * ‖g x‖ ^ (p / (p - 1)) ∂volume) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set q := p / (p - 1)
  have hq1 : 1 < q := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hpq : p.HolderConjugate q := real_holderConjugate_conj hp1
  have hq_conj : q / (q - 1) = p := conj_conj_eq hp1
  have hM : 0 < M := hk.trans hkM
  have h2M : 0 < 2 * M := by linarith
  have hψ_abs : ∀ x, |ψ x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hψ_rng x).1]; exact (hψ_rng x).2
  obtain ⟨Gψ, hGψ, hψ_g⟩ := exists_gradient_bound_of_hasCompactSupport hψ_cd hψ_cs
  have hg_lp : MemLp g (ENNReal.ofReal q) (volume.restrict Ω) :=
    isSignedCapacityDecomp_memLp_g hu.2.1
  have hψ_hw : HasWeakDirichletGrad p Ω ψ (gradient ψ) :=
    hasWeakDirichletGrad_of_contDiff_one hp1 hψ_cd hψ_cs hψ_ts
  have hψ_glp : MemLp (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp hψ_hw).2.2.1
  have hgk_lp : MemLp (renormGradTrunc hu k) (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp (hasWeakDirichletGrad_renormGradTrunc hu hk)).2.2.1
  have hg2M_lp : MemLp (renormGradTrunc hu (2 * M)) (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp (hasWeakDirichletGrad_renormGradTrunc hu h2M)).2.2.1
  have hJ2M_lp : MemLp (fun x ↦ pLaplaceVec p (renormGradTrunc hu (2 * M) x)) (ENNReal.ofReal q)
      (volume.restrict Ω) := memLp_pLaplaceVec_of_memLp hp1 hg2M_lp
  let hN : ℝ → ℝ := fun t ↦ 1 - r t
  have hhN_cd : ContDiff ℝ 1 hN := contDiff_const.sub hr_cd
  have hhN_rng : ∀ t, 0 ≤ hN t ∧ hN t ≤ 1 := fun t ↦ by
    dsimp only [hN]; constructor <;> linarith [(hr_rng t).1, (hr_rng t).2]
  have hhN_deriv : ∀ t, deriv hN t = -deriv r t := fun t ↦ by
    have hd : HasDerivAt hN (0 - deriv r t) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hr_cd.differentiable one_ne_zero t).hasDerivAt
    rw [hd.deriv, zero_sub]
  have hk_sub_rng : ∀ z : EReal, 0 ≤ k - symmTruncEReal k z ∧ k - symmTruncEReal k z ≤ 2 * k :=
    fun z ↦ by
      have hb := abs_le.mp (abs_symmTruncEReal_le hk.le z)
      constructor <;> linarith
  let φ₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (k - symmTruncEReal k (u x)) * ψ x
  have hφ₁_hw : HasWeakDirichletGrad p Ω φ₁
      (Ω.indicator fun x ↦ (k - symmTruncEReal k (u x)) • gradient ψ x -
        ψ x • renormGradTrunc hu k x) := by
    have h1 := hψ_hw.smul' hp1 hΩ k
    have h2 := (hasWeakDirichletGrad_renormGradTrunc hu hk).mul_contDiff_bounded hp1 hΩ hψ_cd
      zero_le_one hGψ hψ_abs hψ_g
    have hsub := h1.sub hp1 hΩ h2
    have hfeq : (k • ψ) - (fun x ↦ symmTruncEReal k (u x) * ψ x) = φ₁ := funext fun x ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, φ₁]; ring
    rw [hfeq] at hsub
    refine hsub.congr_grad hp1 hΩ ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
    simp only [indicator_of_mem hxΩ, Pi.sub_apply, Pi.smul_apply, sub_smul]
    abel
  have hφ₁_b : ∀ x, |φ₁ x| ≤ 2 * k := fun x ↦ by
    dsimp only [φ₁]
    rw [abs_mul, abs_of_nonneg (hk_sub_rng _).1, abs_of_nonneg (hψ_rng x).1]
    exact (mul_le_mul (hk_sub_rng _).2 (hψ_rng x).2 (hψ_rng x).1 (by linarith)).trans_eq (mul_one _)
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ hN (symmTruncEReal (2 * M) (u x)) * φ₁ x
  let T₁ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
    ((-deriv r (symmTruncEReal (2 * M) (u x))) * (k - symmTruncEReal k (u x)) * ψ x) •
      renormGradTrunc hu (2 * M) x
  let T₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
    (hN (symmTruncEReal (2 * M) (u x)) * (k - symmTruncEReal k (u x))) • gradient ψ x
  let T₃ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
    (hN (symmTruncEReal (2 * M) (u x)) * ψ x) • renormGradTrunc hu k x
  let gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ T₁ x + T₂ x - T₃ x
  have hφ_hw : HasWeakDirichletGrad p Ω φ gφ := by
    have hmul := hasWeakDirichletGrad_mul_comp_contDiff hp1 hΩ hΩb
      (hasWeakDirichletGrad_renormGradTrunc hu h2M) hφ₁_hw hhN_cd zero_le_one hB_nn (by linarith)
      (fun t ↦ by rw [abs_of_nonneg (hhN_rng t).1]; exact (hhN_rng t).2)
      (fun t ↦ by rw [hhN_deriv, abs_of_nonneg (hB t).1]; exact (hB t).2) hφ₁_b
    refine hmul.congr_grad hp1 hΩ ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
    simp only [T₁, T₂, T₃, φ₁, indicator_of_mem hxΩ, hhN_deriv, smul_sub, smul_smul]
    rw [mul_assoc, add_sub_assoc]
  have hφ_b : ∀ x, |φ x| ≤ 2 * k := fun x ↦ by
    dsimp only [φ]
    rw [abs_mul, abs_of_nonneg (hhN_rng _).1]
    exact (mul_le_mul (hhN_rng _).2 (hφ₁_b x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hreq := renorm_eq_of_isSignedRenormalizedPLaplaceSol hu h2M hφ_hw ⟨2 * k, hφ_b⟩
  have hlamP : ∫ x in Ω, φ x ∂(renormLamPos hu (2 * M)) = 0 := by
    rw [setIntegral_eq_const_mul_toReal_of_concentrated
      (concentrated_renormLamPos hu h2M) (c := 0) (fun x _ hux ↦ by
        dsimp only [φ, φ₁]
        rw [hux, symmTruncEReal_coe (k := k), symmTrunc_def, min_eq_left (by linarith),
          max_eq_right (by linarith), sub_self, zero_mul, mul_zero]), zero_mul]
  have hlamN : ∫ x in Ω, φ x ∂(renormLamNeg hu (2 * M)) = 0 := by
    rw [setIntegral_eq_const_mul_toReal_of_concentrated
      (concentrated_renormLamNeg hu h2M) (c := 0) (fun x _ hux ↦ by
        dsimp only [φ, hN]
        rw [hux, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith), max_self,
          hr_one, sub_self, zero_mul]), zero_mul]
  set S2M := {y | y ∈ Ω ∧ ((-(2 * M) : ℝ) : EReal) < u y ∧ u y < ((2 * M : ℝ) : EReal)}
  have hS2M_m : MeasurableSet S2M :=
    hΩ.measurableSet.inter ((measurableSet_lt measurable_const hu.1).inter
      (measurableSet_lt hu.1 measurable_const))
  have hS2M_sub : S2M ⊆ Ω := fun _ hx ↦ hx.1
  have hφ_zero_out : ∀ x ∈ Ω, x ∉ S2M → φ x = 0 := fun x hxΩ hxS ↦ by
    dsimp only [φ, φ₁, hN]
    cases hux : u x with
    | bot =>
      rw [symmTruncEReal_bot, hr_one, sub_self, zero_mul]
    | top =>
      rw [symmTruncEReal_top (k := k), sub_self, zero_mul, mul_zero]
    | coe t =>
      have hnot : ¬(-(2 * M) < t ∧ t < 2 * M) := fun ⟨h1, h2⟩ ↦
        hxS ⟨hxΩ, hux ▸ EReal.coe_lt_coe_iff.mpr h1, hux ▸ EReal.coe_lt_coe_iff.mpr h2⟩
      by_cases h1 : t ≤ -(2 * M)
      · rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith), max_eq_left h1,
          hr_one, sub_self, zero_mul]
      · push Not at h1
        have h2 : 2 * M ≤ t := by by_contra hlt; push Not at hlt; exact hnot ⟨h1, hlt⟩
        rw [symmTruncEReal_coe (k := k), symmTrunc_def, min_eq_left (by linarith),
          max_eq_right (by linarith), sub_self, zero_mul, mul_zero]
  have hmu_eq : ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))),
      ∫ x in S2M, φ x ∂μ = ∫ x in Ω, φ x ∂μ := fun μ ↦ by
    conv_lhs => rw [← inter_eq_right.mpr hS2M_sub, ← setIntegral_indicator hS2M_m]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
    by_cases hxS : x ∈ S2M
    · rw [indicator_of_mem hxS]
    · rw [indicator_of_notMem hxS, hφ_zero_out x hxΩ hxS]
  have hpair := signedCapacityDecomp_pairing_of_hasWeakDirichletGrad hp1 hu.2.1 hφ_hw
    (by linarith) hφ_b
  rw [hlamP, hlamN, sub_zero, add_zero, hmu_eq μ₀Pos, hmu_eq μ₀Neg, hpair] at hreq
  have hT1_lp : MemLp T₁ (ENNReal.ofReal p) (volume.restrict Ω) := by
    have hm : AEStronglyMeasurable
        (fun x ↦ (-deriv r (symmTruncEReal (2 * M) (u x))) *
          (k - symmTruncEReal k (u x)) * ψ x) (volume.restrict Ω) :=
      ((((hr_cd.continuous_deriv le_rfl).measurable.comp
        ((continuous_symmTruncEReal h2M.le).measurable.comp hu.1)).neg.mul
        (measurable_const.sub ((continuous_symmTruncEReal hk.le).measurable.comp hu.1))).mul
        hψ_cd.continuous.measurable).aestronglyMeasurable
    refine (hg2M_lp.const_smul (B * (2 * k))).mono
      (hm.smul hg2M_lp.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    have hd := hB (symmTruncEReal (2 * M) (u x))
    simp only [T₁, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd.1,
      abs_of_nonneg (hk_sub_rng _).1, abs_of_nonneg (hψ_rng x).1,
      abs_of_nonneg hB_nn, abs_of_nonneg (show 0 ≤ 2 * k by linarith)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc (-deriv r (symmTruncEReal (2 * M) (u x))) *
            (k - symmTruncEReal k (u x)) * ψ x
        ≤ B * (2 * k) * 1 :=
          mul_le_mul (mul_le_mul hd.2 (hk_sub_rng _).2 (hk_sub_rng _).1 hB_nn)
            (hψ_rng x).2 (hψ_rng x).1 (by positivity)
      _ = B * (2 * k) := by ring
  have hT2_lp : MemLp T₂ (ENNReal.ofReal p) (volume.restrict Ω) := by
    have hm : AEStronglyMeasurable
        (fun x ↦ hN (symmTruncEReal (2 * M) (u x)) * (k - symmTruncEReal k (u x)))
        (volume.restrict Ω) :=
      ((hhN_cd.continuous.measurable.comp
        ((continuous_symmTruncEReal h2M.le).measurable.comp hu.1)).mul
        (measurable_const.sub
          ((continuous_symmTruncEReal hk.le).measurable.comp hu.1))).aestronglyMeasurable
    refine (hψ_glp.const_smul (2 * k)).mono (hm.smul hψ_glp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [T₂, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hhN_rng _).1, abs_of_nonneg (hk_sub_rng _).1,
      abs_of_nonneg (show 0 ≤ 2 * k by linarith)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul (hhN_rng _).2 (hk_sub_rng _).2 (hk_sub_rng _).1 zero_le_one).trans_eq
        (one_mul _)) (norm_nonneg _)
  have hT2_norm : (eLpNorm T₂ (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
      2 * k * (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by
    have hm : eLpNorm T₂ (ENNReal.ofReal p) (volume.restrict Ω) ≤
        eLpNorm ((2 * k) • gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω) :=
      eLpNorm_mono hT2_lp.aestronglyMeasurable fun x ↦ by
        simp only [T₂, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hhN_rng _).1, abs_of_nonneg (hk_sub_rng _).1,
          abs_of_nonneg (show 0 ≤ 2 * k by linarith)]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul (hhN_rng _).2 (hk_sub_rng _).2 (hk_sub_rng _).1 zero_le_one).trans_eq
            (one_mul _)) (norm_nonneg _)
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by linarith)] at hm
    have hne := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2 * k)) hψ_glp.eLpNorm_ne_top
    have htr := ENNReal.toReal_mono hne hm
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at htr
  have hT3_ae : T₃ =ᵐ[volume.restrict Ω] fun x ↦ ψ x • renormGradTrunc hu k x := by
    filter_upwards [gradTrunc_ae_strict hu hp1 hΩ hΩb hk] with x hgk
    dsimp only [T₃, hN]
    by_cases hlt : ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal)
    · cases hux : u x with
      | bot => simp [hux] at hlt
      | top => simp [hux] at hlt
      | coe t =>
        rw [hux] at hlt
        have ht1 : -k < t := EReal.coe_lt_coe_iff.mp hlt.1
        have ht2 : t < k := EReal.coe_lt_coe_iff.mp hlt.2
        have htr : symmTruncEReal (2 * M) (t : EReal) = t := by
          rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
            max_eq_right (by linarith)]
        rw [htr, hr_zero t (by linarith), sub_zero, one_mul]
    · simp only [hgk, hlt, ↓reduceIte, smul_zero]
  have hT3_lp : MemLp T₃ (ENNReal.ofReal p) (volume.restrict Ω) := by
    refine (hgk_lp.mono
      (hψ_cd.continuous.aestronglyMeasurable.smul hgk_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        change ‖ψ x • renormGradTrunc hu k x‖ ≤ ‖renormGradTrunc hu k x‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_rng x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψ_rng x).2)).ae_eq hT3_ae.symm
  have hLHS_split : ∫ x in S2M, ⟪pLaplaceVec p (renormGradU hu x), gφ x⟫_ℝ ∂volume =
      (∫ x in Ω, (-deriv r (symmTruncEReal (2 * M) (u x))) *
        (k - symmTruncEReal k (u x)) * ψ x * ‖renormGradTrunc hu (2 * M) x‖ ^ p ∂volume) +
      (∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₂ x⟫_ℝ ∂volume) -
      (∫ x in Ω, ψ x * ‖renormGradTrunc hu k x‖ ^ p ∂volume) := by
    conv_lhs => rw [← inter_eq_right.mpr hS2M_sub, ← setIntegral_indicator hS2M_m]
    have hi1 : Integrable (fun x ↦ ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₁ x⟫_ℝ)
        (volume.restrict Ω) := integrable_inner_of_memLp hq1 hJ2M_lp (hq_conj.symm ▸ hT1_lp)
    have hi2 : Integrable (fun x ↦ ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₂ x⟫_ℝ)
        (volume.restrict Ω) := integrable_inner_of_memLp hq1 hJ2M_lp (hq_conj.symm ▸ hT2_lp)
    have hi3 : Integrable (fun x ↦ ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₃ x⟫_ℝ)
        (volume.restrict Ω) := integrable_inner_of_memLp hq1 hJ2M_lp (hq_conj.symm ▸ hT3_lp)
    have hi12 : Integrable (fun x ↦ ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₁ x⟫_ℝ +
        ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₂ x⟫_ℝ) (volume.restrict Ω) := hi1.add hi2
    have h1eq : ∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₁ x⟫_ℝ ∂volume =
        ∫ x in Ω, (-deriv r (symmTruncEReal (2 * M) (u x))) *
          (k - symmTruncEReal k (u x)) * ψ x * ‖renormGradTrunc hu (2 * M) x‖ ^ p ∂volume :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [T₁]; rw [inner_smul_right, inner_pLaplaceVec_self hp1])
    have h3eq : ∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₃ x⟫_ℝ ∂volume =
        ∫ x in Ω, ψ x * ‖renormGradTrunc hu k x‖ ^ p ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hT3_ae, gradTrunc_ae_strict hu hp1 hΩ hΩb hk,
        gradTrunc_ae_strict hu hp1 hΩ hΩb h2M] with x ht3 hgk hg2M
      rw [ht3, inner_smul_right]
      by_cases hlt : ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal)
      · have hlt2M : ((-(2 * M) : ℝ) : EReal) < u x ∧ u x < ((2 * M : ℝ) : EReal) :=
          ⟨lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith)) hlt.1,
           lt_trans hlt.2 (EReal.coe_lt_coe_iff.mpr (by linarith))⟩
        rw [hgk, hg2M]
        simp only [hlt, hlt2M, and_self, ↓reduceIte, inner_pLaplaceVec_self hp1]
      · rw [hgk]
        simp only [hlt, ↓reduceIte, inner_zero_right, norm_zero, Real.zero_rpow hp0.ne', mul_zero]
    rw [← h1eq, ← h3eq, ← integral_add hi1 hi2, ← integral_sub hi12 hi3]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet,
      gradTrunc_ae_strict hu hp1 hΩ hΩb h2M] with x hxΩ hg2M
    by_cases hxS : x ∈ S2M
    · rw [indicator_of_mem hxS]
      have hgt : renormGradTrunc hu (2 * M) x = renormGradU hu x := by
        rw [hg2M]; simp only [hxS.2.1, hxS.2.2, and_self, ↓reduceIte]
      dsimp only [gφ]
      rw [indicator_of_mem hxΩ, hgt, inner_sub_right, inner_add_right]
    · rw [indicator_of_notMem hxS]
      have hnot : ¬(((-(2 * M) : ℝ) : EReal) < u x ∧ u x < ((2 * M : ℝ) : EReal)) :=
        fun h ↦ hxS ⟨hxΩ, h.1, h.2⟩
      have hgt : renormGradTrunc hu (2 * M) x = 0 := by
        rw [hg2M]; simp only [hnot, ↓reduceIte]
      simp [hgt]
  have hRHS_g_split : ∫ x in Ω, ⟪gφ x, g x⟫_ℝ ∂volume =
      (∫ x in Ω, ⟪T₁ x, g x⟫_ℝ ∂volume) + (∫ x in Ω, ⟪T₂ x, g x⟫_ℝ ∂volume) -
      (∫ x in Ω, ⟪T₃ x, g x⟫_ℝ ∂volume) := by
    have hi1 := integrable_inner_of_memLp hp1 hT1_lp hg_lp
    have hi2 := integrable_inner_of_memLp hp1 hT2_lp hg_lp
    have hi3 := integrable_inner_of_memLp hp1 hT3_lp hg_lp
    have hi12 : Integrable (fun x ↦ ⟪T₁ x, g x⟫_ℝ + ⟪T₂ x, g x⟫_ℝ) (volume.restrict Ω) :=
      hi1.add hi2
    rw [← integral_add hi1 hi2, ← integral_sub hi12 hi3]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
    dsimp only [gφ]
    rw [indicator_of_mem hxΩ, inner_sub_left, inner_add_left]
  have hnorm2M_int := integrable_norm_rpow_of_memLp hp0 hg2M_lp
  have hgq_int := integrable_norm_rpow_of_memLp hq0 hg_lp
  have hder_m : AEStronglyMeasurable
      (fun x ↦ (-deriv r (symmTruncEReal (2 * M) (u x))) * ψ x)
      (volume.restrict Ω) :=
    (((hr_cd.continuous_deriv le_rfl).measurable.comp
      ((continuous_symmTruncEReal h2M.le).measurable.comp hu.1)).neg.mul
      hψ_cd.continuous.measurable).aestronglyMeasurable
  have hR_int : Integrable
      (fun x ↦ (-deriv r (symmTruncEReal (2 * M) (u x))) * ψ x *
        ‖renormGradTrunc hu (2 * M) x‖ ^ p) (volume.restrict Ω) :=
    (hnorm2M_int.const_mul B).mono (hder_m.mul hnorm2M_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        have hd := hB (symmTruncEReal (2 * M) (u x))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hd.1, abs_of_nonneg (hψ_rng x).1,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hB_nn (Real.rpow_nonneg (norm_nonneg _) _))]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hd.2 (hψ_rng x).2 (hψ_rng x).1 hB_nn).trans_eq
            (mul_one _)) (Real.rpow_nonneg (norm_nonneg _) _))
  have hψk_int : Integrable (fun x ↦ ψ x * ‖renormGradTrunc hu k x‖ ^ p) (volume.restrict Ω) :=
    integrable_mul_unit_rpow hp0 hψ_cd.continuous.aestronglyMeasurable hψ_rng hgk_lp
  have hψgq_int : Integrable (fun x ↦ ψ x * ‖g x‖ ^ q) (volume.restrict Ω) :=
    integrable_mul_unit_rpow hq0 hψ_cd.continuous.aestronglyMeasurable hψ_rng hg_lp
  have hB1 : ∫ x in Ω, (-deriv r (symmTruncEReal (2 * M) (u x))) *
      (k - symmTruncEReal k (u x)) * ψ x * ‖renormGradTrunc hu (2 * M) x‖ ^ p ∂volume ≤
      2 * k * ∫ x in Ω, (-deriv r (symmTruncEReal (2 * M) (u x))) * ψ x *
        ‖renormGradTrunc hu (2 * M) x‖ ^ p ∂volume := by
    rw [← integral_const_mul]
    have hi_lhs : Integrable (fun x ↦ (-deriv r (symmTruncEReal (2 * M) (u x))) *
        (k - symmTruncEReal k (u x)) * ψ x * ‖renormGradTrunc hu (2 * M) x‖ ^ p)
        (volume.restrict Ω) :=
      (integrable_inner_of_memLp hq1 hJ2M_lp (hq_conj.symm ▸ hT1_lp)).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only [T₁]; rw [inner_smul_right, inner_pLaplaceVec_self hp1])
    refine integral_mono hi_lhs (hR_int.const_mul (2 * k)) fun x ↦ ?_
    have hd := hB (symmTruncEReal (2 * M) (u x))
    calc (-deriv r (symmTruncEReal (2 * M) (u x))) *
            (k - symmTruncEReal k (u x)) * ψ x * ‖renormGradTrunc hu (2 * M) x‖ ^ p
        = (k - symmTruncEReal k (u x)) *
            ((-deriv r (symmTruncEReal (2 * M) (u x))) * ψ x *
              ‖renormGradTrunc hu (2 * M) x‖ ^ p) := by ring
      _ ≤ (2 * k) * ((-deriv r (symmTruncEReal (2 * M) (u x))) * ψ x *
            ‖renormGradTrunc hu (2 * M) x‖ ^ p) :=
          mul_le_mul_of_nonneg_right (hk_sub_rng _).2
            (mul_nonneg (mul_nonneg hd.1 (hψ_rng x).1) (Real.rpow_nonneg (norm_nonneg _) _))
  have hB2 : ∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₂ x⟫_ℝ ∂volume ≤
      2 * k * (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc hu (2 * M) x))
        (ENNReal.ofReal q) (volume.restrict Ω)).toReal *
        (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by
    have hcs := abs_integral_inner_le_eLpNorm_mul hq1 hJ2M_lp (hq_conj.symm ▸ hT2_lp)
    rw [hq_conj] at hcs
    calc ∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₂ x⟫_ℝ ∂volume
        ≤ |∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₂ x⟫_ℝ ∂volume| :=
          le_abs_self _
      _ ≤ (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc hu (2 * M) x))
            (ENNReal.ofReal q) (volume.restrict Ω)).toReal *
          (eLpNorm T₂ (ENNReal.ofReal p) (volume.restrict Ω)).toReal := hcs
      _ ≤ (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc hu (2 * M) x))
            (ENNReal.ofReal q) (volume.restrict Ω)).toReal *
          (2 * k * (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) :=
          mul_le_mul_of_nonneg_left hT2_norm ENNReal.toReal_nonneg
      _ = 2 * k * (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc hu (2 * M) x))
            (ENNReal.ofReal q) (volume.restrict Ω)).toReal *
          (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by ring
  have hB4 : -(∫ x in Ω, ⟪T₁ x, g x⟫_ℝ ∂volume) ≤
      2 * k * (∫ x in Ω, (-deriv r (symmTruncEReal (2 * M) (u x))) * ψ x *
        ‖renormGradTrunc hu (2 * M) x‖ ^ p ∂volume) +
      2 * k * B * (∫ x in Ω, ‖g x‖ ^ q ∂volume) := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hR_int.const_mul _) (hgq_int.const_mul _)]
    refine integral_mono (integrable_inner_of_memLp hp1 hT1_lp hg_lp).neg
      ((hR_int.const_mul _).add (hgq_int.const_mul _)) fun x ↦ ?_
    have hd := hB (symmTruncEReal (2 * M) (u x))
    have hy := Real.young_inequality_of_nonneg (norm_nonneg (renormGradTrunc hu (2 * M) x))
      (norm_nonneg (g x)) hpq
    have hy2 : ‖renormGradTrunc hu (2 * M) x‖ * ‖g x‖ ≤
        ‖renormGradTrunc hu (2 * M) x‖ ^ p + ‖g x‖ ^ q := by
      have h1 : ‖renormGradTrunc hu (2 * M) x‖ ^ p / p ≤ ‖renormGradTrunc hu (2 * M) x‖ ^ p :=
        div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hp1.le
      have h2 : ‖g x‖ ^ q / q ≤ ‖g x‖ ^ q :=
        div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hq1.le
      linarith
    have hw_nn : 0 ≤ (-deriv r (symmTruncEReal (2 * M) (u x))) *
        (k - symmTruncEReal k (u x)) * ψ x :=
      mul_nonneg (mul_nonneg hd.1 (hk_sub_rng _).1) (hψ_rng x).1
    have hcoeff_le : (-deriv r (symmTruncEReal (2 * M) (u x))) *
        (k - symmTruncEReal k (u x)) * ψ x ≤ 2 * k * B := by
      calc (-deriv r (symmTruncEReal (2 * M) (u x))) *
              (k - symmTruncEReal k (u x)) * ψ x
          ≤ B * (2 * k) * 1 :=
            mul_le_mul (mul_le_mul hd.2 (hk_sub_rng _).2 (hk_sub_rng _).1 hB_nn)
              (hψ_rng x).2 (hψ_rng x).1 (by positivity)
        _ = 2 * k * B := by ring
    have h1_le : (-deriv r (symmTruncEReal (2 * M) (u x))) *
        (k - symmTruncEReal k (u x)) * ψ x * ‖renormGradTrunc hu (2 * M) x‖ ^ p ≤
        2 * k * ((-deriv r (symmTruncEReal (2 * M) (u x))) * ψ x *
          ‖renormGradTrunc hu (2 * M) x‖ ^ p) := by
      calc (-deriv r (symmTruncEReal (2 * M) (u x))) *
              (k - symmTruncEReal k (u x)) * ψ x * ‖renormGradTrunc hu (2 * M) x‖ ^ p
          = (k - symmTruncEReal k (u x)) *
              ((-deriv r (symmTruncEReal (2 * M) (u x))) * ψ x *
                ‖renormGradTrunc hu (2 * M) x‖ ^ p) := by ring
        _ ≤ (2 * k) * ((-deriv r (symmTruncEReal (2 * M) (u x))) * ψ x *
              ‖renormGradTrunc hu (2 * M) x‖ ^ p) :=
            mul_le_mul_of_nonneg_right (hk_sub_rng _).2
              (mul_nonneg (mul_nonneg hd.1 (hψ_rng x).1) (Real.rpow_nonneg (norm_nonneg _) _))
    calc -⟪T₁ x, g x⟫_ℝ ≤ |⟪T₁ x, g x⟫_ℝ| := neg_le_abs _
      _ = (-deriv r (symmTruncEReal (2 * M) (u x))) *
            (k - symmTruncEReal k (u x)) * ψ x * |⟪renormGradTrunc hu (2 * M) x, g x⟫_ℝ| := by
          dsimp only [T₁]
          rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg hw_nn]
      _ ≤ (-deriv r (symmTruncEReal (2 * M) (u x))) *
            (k - symmTruncEReal k (u x)) * ψ x * (‖renormGradTrunc hu (2 * M) x‖ * ‖g x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hw_nn
      _ ≤ (-deriv r (symmTruncEReal (2 * M) (u x))) *
            (k - symmTruncEReal k (u x)) * ψ x *
            (‖renormGradTrunc hu (2 * M) x‖ ^ p + ‖g x‖ ^ q) :=
          mul_le_mul_of_nonneg_left hy2 hw_nn
      _ ≤ 2 * k * ((-deriv r (symmTruncEReal (2 * M) (u x))) * ψ x *
            ‖renormGradTrunc hu (2 * M) x‖ ^ p) + 2 * k * B * ‖g x‖ ^ q := by
          have h2 := mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg (norm_nonneg (g x)) q)
          linarith
  have hB5 : -(∫ x in Ω, ⟪T₂ x, g x⟫_ℝ ∂volume) ≤
      2 * k * (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal *
        (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal := by
    have hcs := abs_integral_inner_le_eLpNorm_mul hp1 hT2_lp hg_lp
    calc -(∫ x in Ω, ⟪T₂ x, g x⟫_ℝ ∂volume)
        ≤ |∫ x in Ω, ⟪T₂ x, g x⟫_ℝ ∂volume| := neg_le_abs _
      _ ≤ (eLpNorm T₂ (ENNReal.ofReal p) (volume.restrict Ω)).toReal *
          (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal := hcs
      _ ≤ (2 * k * (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) *
          (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal :=
          mul_le_mul_of_nonneg_right hT2_norm ENNReal.toReal_nonneg
      _ = 2 * k * (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal *
          (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal := by ring
  set c_p : ℝ := (p / 2) ^ (1 / p)
  have hcp_pos : 0 < c_p := Real.rpow_pos_of_pos (by positivity) _
  set C_p : ℝ := (c_p⁻¹) ^ q / q
  have hCp_eq : 2 * C_p = (p - 1) * (2 / p) ^ q := by
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    have hpow_inv : (c_p⁻¹) ^ q = (2 / p) ^ (1 / (p - 1)) := by
      dsimp only [c_p]
      rw [← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity),
        show -(1 / p) * q = -(1 / (p - 1)) by dsimp only [q]; field_simp [hp0.ne', hp_sub.ne'],
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have hq_exp : q = 1 + 1 / (p - 1) := by
      dsimp only [q]; field_simp [hp_sub.ne']; ring
    calc 2 * C_p
        = 2 * ((c_p⁻¹) ^ q / q) := rfl
      _ = (p - 1) * (2 / p) * (2 / p) ^ (1 / (p - 1)) := by
          rw [hpow_inv]; dsimp only [q]; field_simp [hp0.ne', hp_sub.ne']
      _ = (p - 1) * ((2 / p) ^ (1 : ℝ) * (2 / p) ^ (1 / (p - 1))) := by
          rw [Real.rpow_one]; ring
      _ = (p - 1) * (2 / p) ^ (1 + 1 / (p - 1)) := by
          rw [← Real.rpow_add (by positivity)]
      _ = (p - 1) * (2 / p) ^ q := by rw [hq_exp]
  have hB6 : ∫ x in Ω, ⟪T₃ x, g x⟫_ℝ ∂volume ≤
      (1 / 2 : ℝ) * (∫ x in Ω, ψ x * ‖renormGradTrunc hu k x‖ ^ p ∂volume) +
      C_p * (∫ x in Ω, ψ x * ‖g x‖ ^ q ∂volume) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hψk_int.const_mul _) (hψgq_int.const_mul _)]
    refine integral_mono_ae (integrable_inner_of_memLp hp1 hT3_lp hg_lp)
      ((hψk_int.const_mul _).add (hψgq_int.const_mul _)) ?_
    filter_upwards [hT3_ae] with x ht3
    have hya : 0 ≤ c_p * ‖renormGradTrunc hu k x‖ := mul_nonneg hcp_pos.le (norm_nonneg _)
    have hyb : 0 ≤ c_p⁻¹ * ‖g x‖ := mul_nonneg (inv_nonneg.mpr hcp_pos.le) (norm_nonneg _)
    have hy := Real.young_inequality_of_nonneg hya hyb hpq
    have hcp_pow : c_p ^ p = p / 2 := by
      dsimp only [c_p]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hy_simp : ‖renormGradTrunc hu k x‖ * ‖g x‖ ≤
        (1 / 2 : ℝ) * ‖renormGradTrunc hu k x‖ ^ p + C_p * ‖g x‖ ^ q := by
      have hlhs : (c_p * ‖renormGradTrunc hu k x‖) * (c_p⁻¹ * ‖g x‖) =
          ‖renormGradTrunc hu k x‖ * ‖g x‖ := by field_simp [hcp_pos.ne']
      have hrhs1 : (c_p * ‖renormGradTrunc hu k x‖) ^ p / p =
          (1 / 2 : ℝ) * ‖renormGradTrunc hu k x‖ ^ p := by
        rw [Real.mul_rpow hcp_pos.le (norm_nonneg _), hcp_pow]; field_simp [hp0.ne']
      have hrhs2 : (c_p⁻¹ * ‖g x‖) ^ q / q = C_p * ‖g x‖ ^ q := by
        rw [Real.mul_rpow (inv_nonneg.mpr hcp_pos.le) (norm_nonneg _)]; dsimp only [C_p]; ring
      linarith
    calc ⟪T₃ x, g x⟫_ℝ = ψ x * ⟪renormGradTrunc hu k x, g x⟫_ℝ := by
          rw [ht3, inner_smul_left, RCLike.conj_to_real]
      _ ≤ ψ x * (‖renormGradTrunc hu k x‖ * ‖g x‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hψ_rng x).1
      _ ≤ ψ x * ((1 / 2 : ℝ) * ‖renormGradTrunc hu k x‖ ^ p + C_p * ‖g x‖ ^ q) :=
          mul_le_mul_of_nonneg_left hy_simp (hψ_rng x).1
      _ = (1 / 2 : ℝ) * (ψ x * ‖renormGradTrunc hu k x‖ ^ p) + C_p * (ψ x * ‖g x‖ ^ q) := by ring
  rw [hLHS_split, hRHS_g_split] at hreq
  dsimp only [φ, φ₁, hN] at hreq
  simp_rw [← mul_assoc] at hreq
  have hreq' : (∫ x in Ω, (-deriv r (symmTruncEReal (2 * M) (u x))) *
        (k - symmTruncEReal k (u x)) * ψ x * ‖renormGradTrunc hu (2 * M) x‖ ^ p ∂volume) +
      (∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc hu (2 * M) x), T₂ x⟫_ℝ ∂volume) -
      (∫ x in Ω, ψ x * ‖renormGradTrunc hu k x‖ ^ p ∂volume) =
      (∫ x in Ω, f x * ((1 - r (symmTruncEReal (2 * M) (u x))) *
        (k - symmTruncEReal k (u x)) * ψ x) ∂volume) +
      ((∫ x in Ω, ⟪T₁ x, g x⟫_ℝ ∂volume) + (∫ x in Ω, ⟪T₂ x, g x⟫_ℝ ∂volume) -
        (∫ x in Ω, ⟪T₃ x, g x⟫_ℝ ∂volume)) := by
    convert hreq using 2
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hB6' : ∫ x in Ω, ⟪T₃ x, g x⟫_ℝ ∂volume ≤
      (1 / 2 : ℝ) * (∫ x in Ω, ψ x * ‖renormGradTrunc hu k x‖ ^ p ∂volume) +
      ((p - 1) * (2 / p) ^ q / 2) * (∫ x in Ω, ψ x * ‖g x‖ ^ q ∂volume) := by
    have hC' : C_p = (p - 1) * (2 / p) ^ q / 2 := by linarith [hCp_eq]
    rwa [← hC']
  dsimp only [q] at hB2 hB4 hB5 hB6' ⊢
  linarith

/-- **Asymptotic localized energy bound near a singular compact support**: given a compact set
`K ⊆ U ⊆ Ω` of zero relative Sobolev `p`-capacity disjoint from the support of a cutoff `ψOther`
capturing `μsNeg` up to `< δ`, produces a smooth cutoff `ψ ∈ C_c^∞(U \ tsupport ψOther)` equal to
`1` on `K` such that eventually `∫_Ω ψ ‖∇T_k(u_n)‖^p ≤ (24 * k + 12) * δ`. -/
theorem exists_cutoff_energy_le [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    {M_data : ℝ} (hM_data : 0 ≤ M_data)
    (hEn : ∀ n {m : ℝ}, 0 < m →
      ∫ x in Ω, ‖renormGradTrunc (huSeq n) m x‖ ^ p ∂volume ≤ m * (3 * M_data))
    {μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : IntegrableOn f Ω volume)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_lp : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hμsNeg : TendstoNarrowOn Ω atTop μsNegSeq μsNeg)
    {uLim : EuclideanSpace ℝ (Fin N) → EReal}
    {gradULim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu_fin : ∀ᵐ x ∂(volume.restrict Ω), uLim x ≠ ⊥ ∧ uLim x ≠ ⊤)
    (hu_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ uSeq n x) atTop (𝓝 (uLim x)))
    (hJ_int : Integrable (fun x ↦ pLaplaceVec p (gradULim x)) (volume.restrict Ω))
    (hJ_L1 : Tendsto (fun n ↦ eLpNorm
      (fun x ↦ pLaplaceVec p (renormGradU (huSeq n) x) - pLaplaceVec p (gradULim x))
      1 (volume.restrict Ω)) atTop (𝓝 0))
    {K U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hK_cap : MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩ = 0)
    {ψOther : EuclideanSpace ℝ (Fin N) → ℝ} (hψO_cd : ContDiff ℝ 1 ψOther)
    (hψO_cs : HasCompactSupport ψOther)
    (hψO_rng : ∀ x, 0 ≤ ψOther x ∧ ψOther x ≤ 1)
    (hψO_disj : Disjoint (tsupport ψOther) K)
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (hψO_mass : ∫ x in Ω, (1 - ψOther x) ∂μsNeg < δ) :
    ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U \ tsupport ψOther ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ K, ψ x = 1) ∧
      ∀ᶠ n in atTop,
        ∫ x in Ω, ψ x * ‖renormGradTrunc (huSeq n) k x‖ ^ p ∂volume ≤ (24 * k + 12) * δ := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set q := p / (p - 1)
  have hq1 : 1 < q := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hfSeq_int : ∀ n, IntegrableOn (fSeq n) Ω volume :=
    fun n ↦ isSignedCapacityDecomp_integrableOn_f (huSeq n).2.1
  have hgSeq_lp : ∀ n, MemLp (gSeq n) (ENNReal.ofReal q) (volume.restrict Ω) :=
    fun n ↦ isSignedCapacityDecomp_memLp_g (huSeq n).2.1
  obtain ⟨GψO, hGψO, hψO_g⟩ := exists_gradient_bound_of_hasCompactSupport hψO_cd hψO_cs
  have h1m_cd : ContDiff ℝ 1 (fun x ↦ 1 - ψOther x) := contDiff_const.sub hψO_cd
  have h1m_g : ∀ x, ‖gradient (fun y ↦ 1 - ψOther y) x‖ ≤ GψO := fun x ↦ by
    have heq : gradient (fun y ↦ 1 - ψOther y) x = -gradient ψOther x := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
      ext v
      simp only [gradient, LinearIsometryEquiv.apply_symm_apply, map_neg, neg_apply]
      have hd : HasFDerivAt (fun y ↦ 1 - ψOther y) (0 - fderiv ℝ ψOther x) x :=
        (hasFDerivAt_const (1 : ℝ) x).sub (hψO_cd.differentiable one_ne_zero x).hasFDerivAt
      rw [hd.fderiv]
      simp
    rw [heq, norm_neg]; exact hψO_g x
  obtain ⟨M₁, hM₁_pos, hMT1B⟩ := eventually_integral_deriv_rampNeg_le hp1 hpN hΩ hΩb huSeq hf
    hf_weak hg_lp hg_conv hμsNeg hu_fin hu_ae hJ_int hJ_L1 h1m_cd zero_le_one hGψO
    (fun x ↦ sub_nonneg.mpr (hψO_rng x).2) (fun x ↦ by linarith [(hψO_rng x).1]) h1m_g hδ
  obtain ⟨C_st, hCst_pos, hCst_b⟩ := exists_deriv_rampPos_bound
  set G_b : ℝ := (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal + 1
  have hGb_pos : 0 < G_b := by positivity
  set Cg : ℝ := G_b ^ q
  have hCg_pos : 0 < Cg := Real.rpow_pos_of_pos hGb_pos q
  set M : ℝ := max (max M₁ (k + 1)) (4 * k * C_st * Cg / δ + 1)
  have hM_ge1 : M₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hkM : k < M := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  have hM_pos : 0 < M := hk.trans hkM
  have h2M_pos : 0 < 2 * M := by linarith
  have hM_g_le : 4 * k * (C_st / M) * Cg ≤ δ := by
    have hM_ge : 4 * k * C_st * Cg / δ ≤ M := by
      have := le_max_right (max M₁ (k + 1)) (4 * k * C_st * Cg / δ + 1)
      linarith
    have h1 : 4 * k * (C_st / M) * Cg = (4 * k * C_st * Cg) / M := by ring
    rw [h1, div_le_iff₀ hM_pos]
    exact (div_le_iff₀ hδ).mp hM_ge |>.trans_eq (mul_comm _ _)
  set C_p : ℝ := (p - 1) / 2 * (2 / p) ^ q
  have hCp_nn : 0 ≤ C_p :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hp1.le) zero_le_two) (by positivity)
  set J_b : ℝ := (2 * M * (3 * M_data)) ^ ((p - 1) / p) + 1
  have hJb_pos : 0 < J_b := by positivity
  set A₁ : ℝ := 4 * k * J_b
  set A₂ : ℝ := 4 * k * G_b
  set A₃ : ℝ := 2 * C_p * (2 : ℝ) ^ q + 4 * k + 1
  have hA1_pos : 0 < A₁ := by positivity
  have hA2_pos : 0 < A₂ := by positivity
  have hA3_pos : 0 < A₃ := by positivity
  set η : ℝ := min (min ((δ / A₁) ^ p) ((δ / A₂) ^ p)) (δ / A₃)
  have hη_pos : 0 < η := lt_min (lt_min (Real.rpow_pos_of_pos (div_pos hδ hA1_pos) p)
    (Real.rpow_pos_of_pos (div_pos hδ hA2_pos) p)) (div_pos hδ hA3_pos)
  set U' := U \ tsupport ψOther
  have hU'_open : IsOpen U' := hU.sdiff isClosed_closure
  have hU'Ω : U' ⊆ Ω := sdiff_subset.trans hUΩ
  have hKU' : K ⊆ U' := fun x hxK ↦ ⟨hKU hxK, fun hxO ↦ Set.disjoint_left.mp hψO_disj hxO hxK⟩
  obtain ⟨ψ, hψ_top, hψ_cs, hψ_ts_U', hψ_rng, hψ_K, hψ_grad, hψ_f, hψ_g⟩ :=
    exists_smoothCutoff_of_compact_cap_zero hp1 hΩ hΩb hU'_open hU'Ω hK hKU' hK_cap hf hg_lp hη_pos
  have hψ_cd : ContDiff ℝ 1 ψ := hψ_top.of_le (by simp)
  have hψ_ts_Ω : tsupport ψ ⊆ Ω := hψ_ts_U'.trans hU'Ω
  have hψ_le_1m : ∀ x, ψ x ≤ 1 - ψOther x := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · have hnot : x ∉ tsupport ψOther := (hψ_ts_U' hx).2
      rw [image_eq_zero_of_notMem_tsupport hnot, sub_zero]
      exact (hψ_rng x).2
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact sub_nonneg.mpr (hψO_rng x).2
  have hψ_glp : MemLp (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp
      (hasWeakDirichletGrad_of_contDiff_one hp1 hψ_cd hψ_cs hψ_ts_Ω)).2.2.1
  have hgradψ_le : (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
      η ^ (1 / p) := by
    have heq := eLpNorm_toReal_rpow_eq_integral hp0 hψ_glp
    have hpow := Real.rpow_le_rpow (by positivity) (heq ▸ hψ_grad.le) (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
  have hη_p1 : η ^ (1 / p) ≤ δ / A₁ := by
    have hle : η ≤ (δ / A₁) ^ p := (min_le_left _ _).trans (min_le_left _ _)
    have hpow := Real.rpow_le_rpow hη_pos.le hle (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul (div_nonneg hδ.le hA1_pos.le), mul_one_div_cancel hp0.ne',
      Real.rpow_one] at hpow
  have hη_p2 : η ^ (1 / p) ≤ δ / A₂ := by
    have hle : η ≤ (δ / A₂) ^ p := (min_le_left _ _).trans (min_le_right _ _)
    have hpow := Real.rpow_le_rpow hη_pos.le hle (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul (div_nonneg hδ.le hA2_pos.le), mul_one_div_cancel hp0.ne',
      Real.rpow_one] at hpow
  have hη_3 : η ≤ δ / A₃ := min_le_right _ _
  refine ⟨ψ, hψ_top, hψ_cs, hψ_ts_U', hψ_rng, hψ_K, ?_⟩
  rcases rampNeg_props hM_pos with ⟨hrN_cd, hrN_rng, hrN_z, hrN_o, hrN_der⟩
  have hCst_neg : ∀ t : ℝ, 0 ≤ -deriv (rampNeg M) t ∧ -deriv (rampNeg M) t ≤ C_st / M :=
    fun t ↦ by
      rw [hrN_der t, neg_neg]
      exact ⟨(hCst_b hM_pos (-t)).1, (hCst_b hM_pos (-t)).2.1⟩
  let φSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    (1 - rampNeg M (symmTruncEReal (2 * M) (uSeq n x))) *
      (k - symmTruncEReal k (uSeq n x)) * ψ x
  let φLim : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    (1 - rampNeg M (symmTruncEReal (2 * M) (uLim x))) *
      (k - symmTruncEReal k (uLim x)) * ψ x
  have hφ_b_gen : ∀ z : EReal, ∀ x,
      |(1 - rampNeg M (symmTruncEReal (2 * M) z)) * (k - symmTruncEReal k z) * ψ x| ≤
        2 * k * ψ x := fun z x ↦ by
    have h1 : 0 ≤ 1 - rampNeg M (symmTruncEReal (2 * M) z) ∧
        1 - rampNeg M (symmTruncEReal (2 * M) z) ≤ 1 := by
      have hr := hrN_rng (symmTruncEReal (2 * M) z)
      constructor <;> linarith [hr.1, hr.2]
    have h2 : 0 ≤ k - symmTruncEReal k z ∧ k - symmTruncEReal k z ≤ 2 * k := by
      have hb := abs_le.mp (abs_symmTruncEReal_le hk.le z)
      constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1, abs_of_nonneg (hψ_rng x).1]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul _)) (hψ_rng x).1
  have hcont_φ : Continuous (fun z : EReal ↦
      (1 - rampNeg M (symmTruncEReal (2 * M) z)) * (k - symmTruncEReal k z)) :=
    (continuous_const.sub (hrN_cd.continuous.comp (continuous_symmTruncEReal h2M_pos.le))).mul
      (continuous_const.sub (continuous_symmTruncEReal hk.le))
  have hf_tend : Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * φSeq n x ∂volume) atTop
      (𝓝 (∫ x in Ω, f x * φLim x ∂volume)) :=
    tendsto_integral_mul_of_weakL1_ae hfSeq_int hf hf_weak
      (fun n ↦ ((hcont_φ.measurable.comp (huSeq n).1).mul
        hψ_cd.continuous.measurable).aestronglyMeasurable)
      ((hcont_φ.comp_aestronglyMeasurable (aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (huSeq n).1.aestronglyMeasurable) hu_ae)).mul
        hψ_cd.continuous.aestronglyMeasurable)
      (by linarith : 0 ≤ 2 * k)
      (fun n ↦ Eventually.of_forall fun x ↦
        (hφ_b_gen _ x).trans (mul_le_of_le_one_right (by linarith) (hψ_rng x).2))
      (Eventually.of_forall fun x ↦
        (hφ_b_gen _ x).trans (mul_le_of_le_one_right (by linarith) (hψ_rng x).2))
      (hu_ae.mono fun x hx ↦ (hcont_φ.continuousAt.tendsto.comp hx).mul_const (ψ x))
  have hfLim_le : -(2 * ∫ x in Ω, f x * φLim x ∂volume) ≤ 4 * k * η := by
    have habs : |∫ x in Ω, f x * φLim x ∂volume| ≤ 2 * k * ∫ x in Ω, |f x| * ψ x ∂volume := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      calc ‖∫ x in Ω, f x * φLim x ∂volume‖
          ≤ ∫ x in Ω, ‖f x * φLim x‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, 2 * k * (|f x| * ψ x) ∂volume := by
            have hfl_int : Integrable (fun x ↦ f x * φLim x) (volume.restrict Ω) :=
              (hf.norm.const_mul (2 * k)).mono
                (hf.aestronglyMeasurable.mul
                  ((hcont_φ.comp_aestronglyMeasurable (aestronglyMeasurable_of_tendsto_ae atTop
                    (fun n ↦ (huSeq n).1.aestronglyMeasurable) hu_ae)).mul
                    hψ_cd.continuous.aestronglyMeasurable))
                (Eventually.of_forall fun x ↦ by
                  simp only [Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg (mul_nonneg (show 0 ≤ 2 * k by linarith) (abs_nonneg _))]
                  rw [mul_comm (2 * k)]
                  exact mul_le_mul_of_nonneg_left
                    ((hφ_b_gen _ x).trans (mul_le_of_le_one_right (by linarith) (hψ_rng x).2))
                    (abs_nonneg _))
            have hψf_int : Integrable (fun x ↦ |f x| * ψ x) (volume.restrict Ω) :=
              hf.norm.mono (hf.norm.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
                (Eventually.of_forall fun x ↦ by
                  simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hψ_rng x).1]
                  exact mul_le_of_le_one_right (abs_nonneg _) (hψ_rng x).2)
            refine integral_mono hfl_int.norm (hψf_int.const_mul (2 * k)) fun x ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            calc |f x| * |φLim x| ≤ |f x| * (2 * k * ψ x) :=
                  mul_le_mul_of_nonneg_left (hφ_b_gen _ x) (abs_nonneg _)
              _ = 2 * k * (|f x| * ψ x) := by ring
    have h1 := neg_le_abs (∫ x in Ω, f x * φLim x ∂volume)
    nlinarith
  have hev_f : ∀ᶠ n in atTop, -(2 * ∫ x in Ω, fSeq n x * φSeq n x ∂volume) ≤ 4 * k * η + δ := by
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul hf_tend).neg
    refine (ht.eventually (Iio_mem_nhds (by linarith :
      -(2 * ∫ x in Ω, f x * φLim x ∂volume) < 4 * k * η + δ))).mono fun n hn ↦ hn.le
  have hgd_lp_all : ∀ n, MemLp (fun x ↦ gSeq n x - g x) (ENNReal.ofReal q)
      (volume.restrict Ω) := fun n ↦ (hgSeq_lp n).sub hg_lp
  have hev_gdiff : ∀ᶠ n in atTop, ∫ x in Ω, ‖gSeq n x - g x‖ ^ q ∂volume ≤ η := by
    have ht : Tendsto (fun n ↦
        (eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ q)
        atTop (𝓝 0) := by
      have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg_conv).rpow_const
        (p := q) (Or.inr hq0.le)
      simpa [Real.zero_rpow hq0.ne'] using h1
    refine (ht.eventually (Iio_mem_nhds hη_pos)).mono fun n hn ↦ ?_
    rw [← eLpNorm_toReal_rpow_eq_integral hq0 (hgd_lp_all n)]
    exact hn.le
  filter_upwards [hMT1B M hM_ge1,
    eventually_eLpNorm_le_add_of_tendsto hq1.le zero_lt_one hgSeq_lp hg_lp hg_conv,
    hev_f, hev_gdiff] with n hn_mt ⟨hn_gnorm, hn_gq⟩ hn_f hn_gdiff
  have hdet := energy_near_cutoff_pos_single hp1 hΩ hΩb (huSeq n) hk hkM hψ_cd hψ_cs hψ_ts_Ω
    hψ_rng hrN_cd hrN_rng (fun t ht ↦ hrN_z t (by linarith)) (hrN_o (-(2 * M)) le_rfl)
    (div_nonneg hCst_pos.le hM_pos.le) hCst_neg
  have hT1_le : ∫ x in Ω, (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq n x))) * ψ x *
      ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p ∂volume ≤ 3 * δ := by
    have hg2M_lp : MemLp (renormGradTrunc (huSeq n) (2 * M)) (ENNReal.ofReal p)
        (volume.restrict Ω) :=
      (hasWeakDirichletGrad_iff.mp
        (hasWeakDirichletGrad_renormGradTrunc (huSeq n) h2M_pos)).2.2.1
    have hnorm2M_int := integrable_norm_rpow_of_memLp hp0 hg2M_lp
    have hint_f : ∀ {a : EuclideanSpace ℝ (Fin N) → ℝ},
        AEStronglyMeasurable a (volume.restrict Ω) → (∀ x, 0 ≤ a x ∧ a x ≤ 1) →
        Integrable (fun x ↦ (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq n x))) * a x *
          ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p) (volume.restrict Ω) := fun {a} ham hab ↦
      (hnorm2M_int.const_mul (C_st / M)).mono
        ((((hrN_cd.continuous_deriv le_rfl).measurable.comp
          ((continuous_symmTruncEReal h2M_pos.le).measurable.comp
            (huSeq n).1)).neg.aestronglyMeasurable.mul
          ham).mul hnorm2M_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          have hd := hCst_neg (symmTruncEReal (2 * M) (uSeq n x))
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hd.1, abs_of_nonneg (hab x).1,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (div_nonneg hCst_pos.le hM_pos.le)
              (Real.rpow_nonneg (norm_nonneg _) _))]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul hd.2 (hab x).2 (hab x).1 (div_nonneg hCst_pos.le hM_pos.le)).trans_eq
              (mul_one _)) (Real.rpow_nonneg (norm_nonneg _) _))
    have hmono : ∫ x in Ω, (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq n x))) * ψ x *
        ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p ∂volume ≤
        ∫ x in Ω, (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq n x))) * (1 - ψOther x) *
          ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p ∂volume :=
      integral_mono (hint_f hψ_cd.continuous.aestronglyMeasurable hψ_rng)
        (hint_f h1m_cd.continuous.aestronglyMeasurable
          (fun x ↦ ⟨sub_nonneg.mpr (hψO_rng x).2, by linarith [(hψO_rng x).1]⟩))
        fun x ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hψ_le_1m x) (hCst_neg _).1)
          (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  have hT2_le : 4 * k * (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) (2 * M) x))
      (ENNReal.ofReal q) (volume.restrict Ω)).toReal *
      (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ δ := by
    have hg2M_lp : MemLp (renormGradTrunc (huSeq n) (2 * M)) (ENNReal.ofReal p)
        (volume.restrict Ω) :=
      (hasWeakDirichletGrad_iff.mp
        (hasWeakDirichletGrad_renormGradTrunc (huSeq n) h2M_pos)).2.2.1
    have hJn := eLpNorm_pLaplaceVec_le_of_energy hp1 hg2M_lp (hEn n h2M_pos)
    calc 4 * k * (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) (2 * M) x))
            (ENNReal.ofReal q) (volume.restrict Ω)).toReal *
          (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal
        ≤ (4 * k * J_b) * (δ / A₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hJn.trans (by dsimp only [J_b]; linarith))
            (by positivity)) (hgradψ_le.trans hη_p1) ENNReal.toReal_nonneg (by positivity)
      _ = δ := by dsimp only [A₁]; field_simp [hA1_pos.ne']
  have hT4_le : 4 * k * (C_st / M) * (∫ x in Ω, ‖gSeq n x‖ ^ q ∂volume) ≤ δ :=
    (mul_le_mul_of_nonneg_left hn_gq (by positivity)).trans hM_g_le
  have hT5_le : 4 * k * (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal *
      (eLpNorm (gSeq n) (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤ δ := by
    calc 4 * k * (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal *
          (eLpNorm (gSeq n) (ENNReal.ofReal q) (volume.restrict Ω)).toReal
        = (4 * k * (eLpNorm (gSeq n) (ENNReal.ofReal q) (volume.restrict Ω)).toReal) *
          (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by ring
      _ ≤ (4 * k * G_b) * (δ / A₂) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn_gnorm (by positivity))
            (hgradψ_le.trans hη_p2) ENNReal.toReal_nonneg (by positivity)
      _ = δ := by dsimp only [A₂]; field_simp [hA2_pos.ne']
  have hT6_le : 2 * C_p * (∫ x in Ω, ψ x * ‖gSeq n x‖ ^ q ∂volume) ≤
      2 * C_p * (2 : ℝ) ^ q * η := by
    have hgd_int := integrable_norm_rpow_of_memLp hq0 (hgd_lp_all n)
    have hψgn_int := integrable_mul_unit_rpow hq0 hψ_cd.continuous.aestronglyMeasurable
      hψ_rng (hgSeq_lp n)
    have hψg_int : Integrable (fun x ↦ ‖g x‖ ^ q * ψ x) (volume.restrict Ω) :=
      (integrable_mul_unit_rpow hq0 hψ_cd.continuous.aestronglyMeasurable hψ_rng hg_lp).congr
        (Eventually.of_forall fun x ↦ mul_comm _ _)
    have hsplit : ∫ x in Ω, ψ x * ‖gSeq n x‖ ^ q ∂volume ≤
        (2 : ℝ) ^ (q - 1) * (∫ x in Ω, ‖gSeq n x - g x‖ ^ q ∂volume) +
        (2 : ℝ) ^ (q - 1) * (∫ x in Ω, ‖g x‖ ^ q * ψ x ∂volume) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hgd_int.const_mul _) (hψg_int.const_mul _)]
      refine integral_mono hψgn_int ((hgd_int.const_mul _).add (hψg_int.const_mul _)) fun x ↦ ?_
      have htri : ‖gSeq n x‖ ^ q ≤ (2 : ℝ) ^ (q - 1) * (‖gSeq n x - g x‖ ^ q + ‖g x‖ ^ q) :=
        (Real.rpow_le_rpow (norm_nonneg _) (by simpa using norm_add_le (gSeq n x - g x) (g x))
          hq0.le).trans (add_rpow_le_two_rpow hq1.le (norm_nonneg _) (norm_nonneg _))
      have h1 := mul_le_mul_of_nonneg_left htri (hψ_rng x).1
      have h2 : ψ x * ((2 : ℝ) ^ (q - 1) * ‖gSeq n x - g x‖ ^ q) ≤
          (2 : ℝ) ^ (q - 1) * ‖gSeq n x - g x‖ ^ q :=
        mul_le_of_le_one_left (by positivity) (hψ_rng x).2
      linarith
    have h2q : (2 : ℝ) ^ (q - 1) * η + (2 : ℝ) ^ (q - 1) * η = (2 : ℝ) ^ q * η := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
    have hle_sum : ∫ x in Ω, ψ x * ‖gSeq n x‖ ^ q ∂volume ≤ (2 : ℝ) ^ q * η := by
      have h1 : (2 : ℝ) ^ (q - 1) * (∫ x in Ω, ‖gSeq n x - g x‖ ^ q ∂volume) ≤
          (2 : ℝ) ^ (q - 1) * η := mul_le_mul_of_nonneg_left hn_gdiff (by positivity)
      have h2 : (2 : ℝ) ^ (q - 1) * (∫ x in Ω, ‖g x‖ ^ q * ψ x ∂volume) ≤
          (2 : ℝ) ^ (q - 1) * η := mul_le_mul_of_nonneg_left hψ_g.le (by positivity)
      linarith
    calc 2 * C_p * (∫ x in Ω, ψ x * ‖gSeq n x‖ ^ q ∂volume)
        ≤ 2 * C_p * ((2 : ℝ) ^ q * η) := mul_le_mul_of_nonneg_left hle_sum (by positivity)
      _ = 2 * C_p * (2 : ℝ) ^ q * η := by ring
  have hη_sum : 2 * C_p * (2 : ℝ) ^ q * η + 4 * k * η ≤ δ := by
    calc 2 * C_p * (2 : ℝ) ^ q * η + 4 * k * η
        = (2 * C_p * (2 : ℝ) ^ q + 4 * k) * η := by ring
      _ ≤ A₃ * (δ / A₃) := mul_le_mul (by dsimp only [A₃]; linarith) hη_3 hη_pos.le hA3_pos.le
      _ = δ := mul_div_cancel₀ δ hA3_pos.ne'
  have hT1_mul : 8 * k * (∫ x in Ω, (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq n x))) *
      ψ x * ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p ∂volume) ≤ 24 * k * δ := by
    calc 8 * k * (∫ x in Ω, (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq n x))) *
            ψ x * ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p ∂volume)
        ≤ 8 * k * (3 * δ) := mul_le_mul_of_nonneg_left hT1_le (by positivity)
      _ = 24 * k * δ := by ring
  dsimp only [φSeq] at hn_f
  dsimp only [q, C_p] at hT2_le hT4_le hT5_le hT6_le hη_sum
  have hT6_le' : (p - 1) * (2 / p) ^ (p / (p - 1)) *
      (∫ x in Ω, ψ x * ‖gSeq n x‖ ^ (p / (p - 1)) ∂volume) ≤
      2 * ((p - 1) / 2 * (2 / p) ^ (p / (p - 1))) * (2 : ℝ) ^ (p / (p - 1)) * η := by
    convert hT6_le using 2; ring
  linarith

end NearSingularSupport

end PaperLib.Analysis.NonlinearPotentialPDE

end
