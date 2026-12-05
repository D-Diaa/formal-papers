module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceStokes
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.BentNeumann
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.ChartDiffeo
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-! # Localized Stokes Operators and Interior Whole-Space Extension

Localization of a strong Dirichlet Stokes resolvent solution on a bounded open set $D \subseteq
\mathbb{R}^3$ by a smooth compactly supported cutoff $\eta \in C_c^\infty(\mathbb{R}^3)$:
- `locVec`, `locGrad`, `locHess`, `locPres`, `locPresGrad`, `locDiv`, `locDivGrad`, `locRhs`:
  explicit Leibniz-rule formulas for localized velocity, gradient, Hessian, pressure, divergence,
  and lower-order momentum right-hand side;
- `ae_stokes_equations_of_isDirichletStokesResolventOn`: pointwise a.e. momentum and divergence
  equations on $D$;
- `localized_stokes_on_domain`: weak derivatives, zero Dirichlet trace, shifted Stokes equations
  with $\lambda = \lambda_0 + i s$, and zero mean of the localized divergence $\nabla \eta \cdot u$;
- `localized_data_bounds_on_domain`: $L^q$ bounds for the localized data valid at any $q > 1$
  without requiring $D^2 u$ or $D\pi$;
- `interior_localized_stokes_wholeSpace`: zero-extension to $\mathbb{R}^3$ when
  $\mathrm{tsupport}\,\eta \subseteq D$;
- `loc_memLp_of_wholeSpace` and `lpNorm_smul_eta_le_of_loc`: recovery of $\eta \cdot (u, Du, D^2 u,
  D\pi)$ from the localized tensors for both Part A a priori estimates and Part B regularity
  bootstrapping.
-/

@[expose] public section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Distributions ENNReal NNReal InnerProductSpace

section LocDefs

private abbrev pQI (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private noncomputable abbrev e3I (k : Fin 3) : Euclid3 := EuclideanSpace.single k 1

/-- Localized velocity field $\eta u$. -/
noncomputable def locVec (η : Euclid3 → ℝ) (u : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  (η x : ℂ) • u x

/-- Localized velocity gradient $D(\eta u) = \eta Du + u \otimes \nabla \eta$. -/
noncomputable def locGrad (η : Euclid3 → ℝ) (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
    (x : Euclid3) : Mat3C :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    (η x : ℂ) * Du x p + (partialDerivReal p.2 η x : ℂ) * u x p.1

/-- Localized velocity Hessian $D^2(\eta u)$. -/
noncomputable def locHess (η : Euclid3 → ℝ) (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
    (D2u : Euclid3 → Hess3C) (x : Euclid3) : Hess3C :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 3 × Fin 3 ↦
    (η x : ℂ) * D2u x p + (partialDerivReal p.2.1 η x : ℂ) * Du x (p.1, p.2.2) +
      (partialDerivReal p.2.2 η x : ℂ) * Du x (p.1, p.2.1) +
      (multiIndexPartialDeriv (unitMultiIndex p.2.1 + unitMultiIndex p.2.2) η x : ℂ) * u x p.1

/-- Localized scalar pressure $\eta \pi$. -/
noncomputable def locPres (η : Euclid3 → ℝ) (pi : Euclid3 → ℂ) (x : Euclid3) : ℂ :=
  (η x : ℂ) * pi x

/-- Localized pressure gradient $\nabla(\eta \pi) = \eta \nabla \pi + \pi \nabla \eta$. -/
noncomputable def locPresGrad (η : Euclid3 → ℝ) (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C)
    (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun k : Fin 3 ↦
    (η x : ℂ) * Dpi x k + (partialDerivReal k η x : ℂ) * pi x

/-- Localized divergence $\mathrm{div}(\eta u) = \nabla \eta \cdot u$ for divergence-free $u$. -/
noncomputable def locDiv (η : Euclid3 → ℝ) (u : Euclid3 → Vec3C) (x : Euclid3) : ℂ :=
  ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * u x k

/-- Spatial gradient $\nabla(\nabla \eta \cdot u)$ of the localized divergence. -/
noncomputable def locDivGrad (η : Euclid3 → ℝ) (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
    (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun k : Fin 3 ↦
    ∑ j : Fin 3, ((partialDerivReal j η x : ℂ) * Du x (j, k) +
      (multiIndexPartialDeriv (unitMultiIndex j + unitMultiIndex k) η x : ℂ) * u x j)

/-- Shifted localized momentum right-hand side for $(\lambda_0 + i s - \Delta)(\eta u) +
\nabla(\eta \pi)$, involving only $F, u, Du, \pi$. -/
noncomputable def locRhs (η : Euclid3 → ℝ) (lam₀ : ℝ) (F u : Euclid3 → Vec3C)
    (Du : Euclid3 → Mat3C) (pi : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    (η x : ℂ) * F x j + (lam₀ : ℂ) * (η x : ℂ) * u x j -
      2 * (∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Du x (j, k)) -
      (∑ k : Fin 3,
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η x : ℂ)) * u x j +
      (partialDerivReal j η x : ℂ) * pi x

@[simp] lemma locVec_apply (η : Euclid3 → ℝ) (u : Euclid3 → Vec3C) (x : Euclid3) (j : Fin 3) :
    locVec η u x j = (η x : ℂ) * u x j := by rfl

@[simp] lemma locGrad_apply (η : Euclid3 → ℝ) (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
    (x : Euclid3) (p : Fin 3 × Fin 3) :
    locGrad η u Du x p =
      (η x : ℂ) * Du x p + (partialDerivReal p.2 η x : ℂ) * u x p.1 := by rfl

@[simp] lemma locHess_apply (η : Euclid3 → ℝ) (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
    (D2u : Euclid3 → Hess3C) (x : Euclid3) (p : Fin 3 × Fin 3 × Fin 3) :
    locHess η u Du D2u x p =
      (η x : ℂ) * D2u x p + (partialDerivReal p.2.1 η x : ℂ) * Du x (p.1, p.2.2) +
        (partialDerivReal p.2.2 η x : ℂ) * Du x (p.1, p.2.1) +
        (multiIndexPartialDeriv (unitMultiIndex p.2.1 + unitMultiIndex p.2.2) η x : ℂ) *
          u x p.1 := by rfl

@[simp] lemma locPres_apply (η : Euclid3 → ℝ) (pi : Euclid3 → ℂ) (x : Euclid3) :
    locPres η pi x = (η x : ℂ) * pi x := by rfl

@[simp] lemma locPresGrad_apply (η : Euclid3 → ℝ) (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C)
    (x : Euclid3) (k : Fin 3) :
    locPresGrad η pi Dpi x k =
      (η x : ℂ) * Dpi x k + (partialDerivReal k η x : ℂ) * pi x := by rfl

@[simp] lemma locDiv_apply (η : Euclid3 → ℝ) (u : Euclid3 → Vec3C) (x : Euclid3) :
    locDiv η u x = ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * u x k := by rfl

@[simp] lemma locDivGrad_apply (η : Euclid3 → ℝ) (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
    (x : Euclid3) (k : Fin 3) :
    locDivGrad η u Du x k =
      ∑ j : Fin 3, ((partialDerivReal j η x : ℂ) * Du x (j, k) +
        (multiIndexPartialDeriv (unitMultiIndex j + unitMultiIndex k) η x : ℂ) * u x j) := by rfl

@[simp] lemma locRhs_apply (η : Euclid3 → ℝ) (lam₀ : ℝ) (F u : Euclid3 → Vec3C)
    (Du : Euclid3 → Mat3C) (pi : Euclid3 → ℂ) (x : Euclid3) (j : Fin 3) :
    locRhs η lam₀ F u Du pi x j =
      (η x : ℂ) * F x j + (lam₀ : ℂ) * (η x : ℂ) * u x j -
        2 * (∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Du x (j, k)) -
        (∑ k : Fin 3,
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η x : ℂ)) * u x j +
        (partialDerivReal j η x : ℂ) * pi x := by rfl

end LocDefs

section LocHelpers

private lemma ofReal_q_gt_one_is {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQI q := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

private lemma lpNorm_add_le_is {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {μ : Measure Euclid3} {f g : Euclid3 → E}
    (hf : MemLp f (pQI q) μ) (hg : MemLp g (pQI q) μ) :
    lpNorm (fun x ↦ f x + g x) (pQI q) μ ≤ lpNorm f (pQI q) μ + lpNorm g (pQI q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQI q := (ofReal_q_gt_one_is hq).le
  rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_add_le hp1)

private lemma lpNorm_sub_le_is {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {μ : Measure Euclid3} {f g : Euclid3 → E}
    (hf : MemLp f (pQI q) μ) (hg : MemLp g (pQI q) μ) :
    lpNorm (fun x ↦ f x - g x) (pQI q) μ ≤ lpNorm f (pQI q) μ + lpNorm g (pQI q) μ := by
  have h1 := lpNorm_add_le_is hq hf hg.neg
  have hneg : lpNorm (fun x ↦ -g x) (pQI q) μ = lpNorm g (pQI q) μ := by
    rw [lpNorm, lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_neg g (pQI q) μ)
  have heq : (fun x ↦ f x - g x) = fun x ↦ f x + -g x := by ext x; abel
  rw [heq, ← hneg]; exact h1

private lemma lpNorm_sum_le_is {ι E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {μ : Measure Euclid3} (s : Finset ι) (f : ι → Euclid3 → E)
    (hf : ∀ i ∈ s, MemLp (f i) (pQI q) μ) :
    lpNorm (fun x ↦ ∑ i ∈ s, f i x) (pQI q) μ ≤ ∑ i ∈ s, lpNorm (f i) (pQI q) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change (eLpNorm (0 : Euclid3 → E) (pQI q) μ).toReal ≤ 0
      rw [eLpNorm_zero, ENNReal.toReal_zero]
  | insert a t ha ih =>
      have hfa := hf a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, MemLp (f i) (pQI q) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum_m : MemLp (fun x ↦ ∑ i ∈ t, f i x) (pQI q) μ :=
        memLp_finsetSum t fun i hi ↦ hft i hi
      have hrew : (fun x ↦ ∑ i ∈ insert a t, f i x) =
          fun x ↦ f a x + ∑ i ∈ t, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hrew, Finset.sum_insert ha]
      exact (lpNorm_add_le_is hq hfa hsum_m).trans (add_le_add le_rfl (ih hft))

private lemma memLp_coord_is {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  hf.norm.mono' ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using PiLp.norm_apply_le (f x) i)

private lemma lpNorm_coord_le_is {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ := by
  rw [lpNorm, lpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
    (eLpNorm_mono (memLp_coord_is hf i).aestronglyMeasurable fun x ↦ PiLp.norm_apply_le (f x) i)

private lemma euclid_norm_le_sum_is {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i : ι ↦ ‖v i‖) (fun _ _ ↦ norm_nonneg _)

private lemma memLp_toLp_is {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : ι → Euclid3 → ℂ} (hf : ∀ i, MemLp (f i) p μ) :
    MemLp (fun x ↦ WithLp.toLp 2 fun i ↦ f i x) p μ := by
  classical
  let b (i : ι) : EuclideanSpace ℂ ι := PiLp.single (p := 2) (β := fun _ : ι ↦ ℂ) i (1 : ℂ)
  refine (memLp_finsetSum Finset.univ fun i _ ↦ (hf i).norm).mono'
    ((Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (hf i).aestronglyMeasurable.smul_const (b i)).congr (Eventually.of_forall fun x ↦ by
        ext j; simp [b, Pi.single_apply]))
    (Eventually.of_forall fun x ↦ euclid_norm_le_sum_is (WithLp.toLp 2 fun i ↦ f i x))

private lemma lpNorm_toLp_le_is {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1 < q)
    {μ : Measure Euclid3} {f : ι → Euclid3 → ℂ} (hf : ∀ i, MemLp (f i) (pQI q) μ) :
    lpNorm (fun x ↦ WithLp.toLp 2 fun i ↦ f i x) (pQI q) μ ≤
      ∑ i : ι, lpNorm (f i) (pQI q) μ := by
  have hm := memLp_toLp_is hf
  have hsum_m : MemLp (fun x ↦ ∑ i : ι, ‖f i x‖) (pQI q) μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hf i).norm
  have hmono : lpNorm (fun x ↦ WithLp.toLp 2 fun i ↦ f i x) (pQI q) μ ≤
      lpNorm (fun x ↦ ∑ i : ι, ‖f i x‖) (pQI q) μ := by
    rw [lpNorm, lpNorm]
    refine ENNReal.toReal_mono hsum_m.eLpNorm_lt_top.ne
      (eLpNorm_mono hm.aestronglyMeasurable fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact euclid_norm_le_sum_is (WithLp.toLp 2 fun i ↦ f i x)
  refine hmono.trans ((lpNorm_sum_le_is hq Finset.univ (fun i x ↦ ‖f i x‖)
    (fun i _ ↦ (hf i).norm)).trans_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lpNorm, lpNorm, eLpNorm_norm (f i) (hf i).aestronglyMeasurable]

private lemma memLp_real_mul_is {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℝ≥0∞} {μ : Measure Euclid3} {a : Euclid3 → ℝ} {C : ℝ} {f : Euclid3 → E}
    (ha_cont : Continuous a) (ha_bd : ∀ x, |a x| ≤ C) (hf : MemLp f p μ) :
    MemLp (fun x ↦ (a x : ℂ) • f x) p μ :=
  (hf.norm.const_smul C).mono'
    ((Complex.continuous_ofReal.comp ha_cont).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (ha_bd x) (norm_nonneg _))

private lemma lpNorm_real_mul_le_is {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℝ≥0∞} {μ : Measure Euclid3} {a : Euclid3 → ℝ} {C : ℝ} (hC : 0 ≤ C) {f : Euclid3 → E}
    (ha_cont : Continuous a) (ha_bd : ∀ x, |a x| ≤ C) (hf : MemLp f p μ) :
    lpNorm (fun x ↦ (a x : ℂ) • f x) p μ ≤ C * lpNorm f p μ := by
  have hm := memLp_real_mul_is ha_cont ha_bd hf
  have hle : eLpNorm (fun x ↦ (a x : ℂ) • f x) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ := by
    calc eLpNorm (fun x ↦ (a x : ℂ) • f x) p μ
        ≤ eLpNorm (fun x ↦ C • f x) p μ := eLpNorm_mono hm.aestronglyMeasurable fun x ↦ by
          rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hC]
          exact mul_le_mul_of_nonneg_right (ha_bd x) (norm_nonneg _)
      _ = ‖C‖ₑ * eLpNorm f p μ := eLpNorm_const_smul C f p μ
      _ = ENNReal.ofReal C * eLpNorm f p μ := by
          rw [Real.eNorm_eq_ofReal hC]
  have hfin : ENNReal.ofReal C * eLpNorm f p μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne
  rw [lpNorm, lpNorm]
  exact (ENNReal.toReal_mono hfin hle).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

private lemma lpNorm_const_mul_le_is {q : ℝ} {μ : Measure Euclid3} (c : ℂ) {f : Euclid3 → ℂ} :
    lpNorm (fun x ↦ c * f x) (pQI q) μ ≤ ‖c‖ * lpNorm f (pQI q) μ := by
  have heq : (fun x ↦ c * f x) = c • f := rfl
  rw [heq, lpNorm, lpNorm, eLpNorm_const_smul c f (pQI q) μ, ENNReal.toReal_mul,
    ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

private lemma smooth_second_bounds {η : Euclid3 → ℝ}
    (hη : IsSmoothCompactSupportedOn Set.univ η) :
    ∃ B : ℝ, 0 < B ∧
      (∀ x, |η x| ≤ B) ∧
      (∀ k : Fin 3, ∀ x, |partialDerivReal k η x| ≤ B) ∧
      (∀ k l : Fin 3, ∀ x,
        |multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) η x| ≤ B) := by
  obtain ⟨B0, hB0_pos, h0, h1, _⟩ := smooth_lipschitz_bound hη
  have h2_ex (p : Fin 3 × Fin 3) :
      ∃ M : ℝ, ∀ x, |multiIndexPartialDeriv (unitMultiIndex p.1 + unitMultiIndex p.2) η x| ≤ M := by
    have hcd := hη.multiIndexPartialDeriv (unitMultiIndex p.1 + unitMultiIndex p.2)
    obtain ⟨M, hM⟩ := hcd.1.exists_bound_of_continuous hcd.2.1.continuous
    exact ⟨M, fun x ↦ Real.norm_eq_abs _ ▸ hM x⟩
  choose B2 hB2 using h2_ex
  let B : ℝ := max B0 (∑ p : Fin 3 × Fin 3, max (B2 p) 0)
  have hB_pos : 0 < B := lt_of_lt_of_le hB0_pos (le_max_left _ _)
  refine ⟨B, hB_pos, fun x ↦ (h0 x).trans (le_max_left _ _),
    fun k x ↦ (h1 k x).trans (le_max_left _ _), fun k l x ↦ ?_⟩
  exact (hB2 (k, l) x).trans ((le_max_left _ _).trans <|
    (Finset.single_le_sum (f := fun p : Fin 3 × Fin 3 ↦ max (B2 p) 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ (k, l))).trans (le_max_right _ _))

private lemma hasWeakDeriv_smooth_mul {D : Set Euclid3} (hD : IsOpen D)
    {a : Euclid3 → ℝ} (ha : IsSmoothCompactSupportedOn Set.univ a)
    {u g : Euclid3 → ℂ} {k : Fin 3}
    (hw : HasComplexMultiIndexWeakDeriv D (unitMultiIndex k) u g) :
    HasComplexMultiIndexWeakDeriv D (unitMultiIndex k)
      (fun x ↦ (a x : ℂ) * u x)
      (fun x ↦ (a x : ℂ) * g x + (partialDerivReal k a x : ℂ) * u x) := by
  obtain ⟨_, _, _, _, K, hlip⟩ := smooth_lipschitz_bound ha
  have hp := hasComplexWeakDeriv_lipschitz_mul_on hD hlip hw
  have hld (x : Euclid3) : lineDeriv ℝ a x (e3I k) = partialDerivReal k a x := by
    rw [partialDerivReal_apply, (ha.2.1.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hcongr (x : Euclid3) :
      (a x : ℂ) * g x + ((lineDeriv ℝ a x (e3I k) : ℝ) : ℂ) * u x =
        (a x : ℂ) * g x + (partialDerivReal k a x : ℂ) * u x := by
    rw [hld x]
  exact hp.congr_ae EventuallyEq.rfl (Eventually.of_forall hcongr)

private lemma multiIndex_partialDeriv_pair {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    (k l : Fin 3) (x : Euclid3) :
    partialDerivReal l (partialDerivReal k η) x =
      multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) η x := by
  rw [add_comm, multiIndexPartialDeriv_add (unitMultiIndex l) (unitMultiIndex k) hη,
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex]

private lemma integrable_mul_smooth_on {D : Set Euclid3} {f : Euclid3 → ℂ}
    (hf : LocallyIntegrableOn f D volume) {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn D φ) :
    Integrable (fun x ↦ f x * (φ x : ℂ)) (volume.restrict D) := by
  obtain ⟨M, hM⟩ := hφ.1.exists_bound_of_continuous hφ.2.1.continuous
  have hintK : IntegrableOn f (tsupport φ) volume :=
    hf.integrableOn_compact_subset hφ.2.2 hφ.1.isCompact
  have hind : Integrable ((tsupport φ).indicator f) (volume.restrict D) :=
    ((integrable_indicator_iff hφ.1.isCompact.measurableSet).mpr hintK).mono_measure
      Measure.restrict_le_self
  have hsm : AEStronglyMeasurable (fun x ↦ f x * (φ x : ℂ)) (volume.restrict D) :=
    hf.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hφ.2.1.continuous).aestronglyMeasurable
  refine (hind.norm.const_mul M).mono' hsm (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport φ
  · rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_real]
    calc ‖f x‖ * ‖φ x‖ ≤ ‖f x‖ * M := mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
      _ = M * ‖f x‖ := mul_comm _ _
  · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero,
      mul_zero, norm_zero, mul_zero]

private lemma ae_eq_zero_of_setIntegral_mul_test {D : Set Euclid3} (hD : IsOpen D)
    {f : Euclid3 → ℂ} (hf : LocallyIntegrableOn f D volume)
    (h : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn D φ →
      ∫ x in D, f x * (φ x : ℂ) = 0) :
    f =ᵐ[volume.restrict D] 0 := by
  have hae := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf fun φ hcd hcpt hts ↦ by
    have hsm : (fun x ↦ φ x • f x) = fun x ↦ f x * (φ x : ℂ) := by
      ext x; rw [Complex.real_smul, mul_comm]
    rw [hsm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hts hmem), Complex.ofReal_zero,
        mul_zero]]
    exact h φ ⟨hcpt, hcd, hts⟩
  exact (ae_restrict_iff' hD.measurableSet).mpr hae

private lemma isSmoothCompactSupportedOn_zero_is (D : Set Euclid3) :
    IsSmoothCompactSupportedOn D (fun _ : Euclid3 ↦ (0 : ℝ)) :=
  ⟨HasCompactSupport.zero, contDiff_const, by simp [tsupport]⟩

private lemma hasWeakDeriv_univ_of_support_subset {D : Set Euclid3} (hD : IsOpen D)
    {K : Set Euclid3} (hK_cpt : IsCompact K) (hK_sub : K ⊆ D)
    {f g : Euclid3 → ℂ} {k : Fin 3}
    (hw : HasComplexMultiIndexWeakDeriv D (unitMultiIndex k) f g)
    (hf0 : ∀ x, x ∉ K → f x = 0) (hg0 : ∀ x, x ∉ K → g x = 0) :
    HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k) f g := by
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_ts⟩ := hK_cpt.exists_contDiff_cutoff hD hK_sub
  have hloc {h : Euclid3 → ℝ} (hh : LocallyIntegrableOn h D volume) (hh0 : ∀ x, x ∉ K → h x = 0) :
      LocallyIntegrableOn h Set.univ volume := by
    have hintK : IntegrableOn h K volume := hh.integrableOn_compact_subset hK_sub hK_cpt
    have hint_ind : Integrable (K.indicator h) volume :=
      (integrable_indicator_iff hK_cpt.measurableSet).mpr hintK
    have hint : Integrable h volume := hint_ind.congr (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ K
      · simp [hx]
      · rw [Set.indicator_of_notMem hx, hh0 x hx])
    exact hint.integrableOn.locallyIntegrableOn
  have hpart {fr gr : Euclid3 → ℝ}
      (hwr : HasMultiIndexWeakDeriv D (unitMultiIndex k) fr gr)
      (hfr0 : ∀ x, x ∉ K → fr x = 0) (hgr0 : ∀ x, x ∉ K → gr x = 0) :
      HasMultiIndexWeakDeriv Set.univ (unitMultiIndex k) fr gr := by
    refine ⟨hloc hwr.1 hfr0, hloc hwr.2.1 hgr0, fun φ hφ ↦ ?_⟩
    let ψ : Euclid3 → ℝ := fun x ↦ χ x * φ x
    have hψ : IsSmoothCompactSupportedOn D ψ :=
      ⟨hχ_cpt.mul_right, hχ_cd.mul hφ.2.1, tsupport_mul_subset_left.trans hχ_ts⟩
    have hχ_eq_one_nhds (x : Euclid3) (hx : x ∈ K) : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds (hχ_one hx)) fun y hy ↦ interior_subset hy
    have hψ_on_K (x : Euclid3) (hx : x ∈ K) : ψ x = φ x := by
      dsimp only [ψ]; rw [(hχ_eq_one_nhds x hx).eq_of_nhds, one_mul]
    have hdψ_on_K (x : Euclid3) (hx : x ∈ K) :
        partialDerivReal k ψ x = partialDerivReal k φ x := by
      have hev : ψ =ᶠ[𝓝 x] φ := (hχ_eq_one_nhds x hx).mono fun y hy ↦ by
        dsimp only [ψ]; rw [hy, one_mul]
      rw [partialDerivReal_apply, partialDerivReal_apply, hev.fderiv_eq]
    have hL : ∫ x in Set.univ, fr x * multiIndexPartialDeriv (unitMultiIndex k) φ x =
        ∫ x in D, fr x * multiIndexPartialDeriv (unitMultiIndex k) ψ x := by
      rw [Measure.restrict_univ,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hfr0 x fun hK ↦ hx (hK_sub hK), zero_mul]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ K
      · rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
          hdψ_on_K x hx]
      · rw [hfr0 x hx, zero_mul, zero_mul]
    have hR : ∫ x in Set.univ, gr x * φ x = ∫ x in D, gr x * ψ x := by
      rw [Measure.restrict_univ,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hgr0 x fun hK ↦ hx (hK_sub hK), zero_mul]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ K
      · rw [hψ_on_K x hx]
      · rw [hgr0 x hx, zero_mul, zero_mul]
    rw [hL, hR]; exact hwr.2.2 ψ hψ
  exact ⟨hpart hw.1 (fun x hx ↦ by simp [hf0 x hx]) (fun x hx ↦ by simp [hg0 x hx]),
    hpart hw.2 (fun x hx ↦ by simp [hf0 x hx]) (fun x hx ↦ by simp [hg0 x hx])⟩

private lemma memLp_univ_of_support_subset {E : Type*} [NormedAddCommGroup E]
    {D : Set Euclid3} (hD : IsOpen D) {K : Set Euclid3} (hK_sub : K ⊆ D)
    {p : ℝ≥0∞} {f : Euclid3 → E}
    (hf : MemLp f p (volume.restrict D)) (hf0 : ∀ x, x ∉ K → f x = 0) :
    MemLp f p (volume : Measure Euclid3) ∧
      lpNorm f p (volume : Measure Euclid3) = lpNorm f p (volume.restrict D) := by
  have hind : D.indicator f = f := by
    ext x
    by_cases hx : x ∈ D
    · simp [hx]
    · rw [Set.indicator_of_notMem hx, hf0 x fun hK ↦ hx (hK_sub hK)]
  have hm_ind : MemLp (D.indicator f) p (volume : Measure Euclid3) :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr hf
  rw [hind] at hm_ind
  refine ⟨hm_ind, ?_⟩
  rw [lpNorm, lpNorm, ← eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet.nullMeasurableSet,
    hind]

end LocHelpers

section MainTheorems

/-- Pointwise a.e. momentum and divergence equations for a strong Dirichlet Stokes resolvent
solution on an open bounded domain $D \subseteq \mathbb{R}^3$. -/
theorem ae_stokes_equations_of_isDirichletStokesResolventOn {D : Set Euclid3} (hD : IsOpen D)
    {q s : ℝ} (hq : 1 < q) [IsFiniteMeasure (volume.restrict D)]
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hsol : IsDirichletStokesResolventOn D q s F u Du D2u pi Dpi)
    (hF : MemLp F (ENNReal.ofReal q) (volume.restrict D))
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict D))
    (hD2u : MemLp D2u (ENNReal.ofReal q) (volume.restrict D))
    (hpi : MemLp pi (ENNReal.ofReal q) (volume.restrict D))
    (hDpi : MemLp Dpi (ENNReal.ofReal q) (volume.restrict D)) :
    (fun x ↦ (Complex.I * (s : ℂ)) • u x - laplacianOfHess (D2u x) + Dpi x)
      =ᵐ[volume.restrict D] F ∧
    (fun x ↦ divOfGrad (Du x)) =ᵐ[volume.restrict D] 0 := by
  set μ := volume.restrict D
  have hp1 : (1 : ℝ≥0∞) ≤ pQI q := (ofReal_q_gt_one_is hq).le
  rcases hsol with ⟨hdist, _, hhess, hpgrad⟩
  have hloc_u (j : Fin 3) : LocallyIntegrableOn (fun x ↦ u x j) D volume :=
    IntegrableOn.locallyIntegrableOn ((memLp_coord_is hu j).integrable hp1)
  have hloc_Du (j k : Fin 3) : LocallyIntegrableOn (fun x ↦ Du x (j, k)) D volume :=
    IntegrableOn.locallyIntegrableOn ((memLp_coord_is hDu (j, k)).integrable hp1)
  have hloc_D2u (j k l : Fin 3) : LocallyIntegrableOn (fun x ↦ D2u x (j, k, l)) D volume :=
    IntegrableOn.locallyIntegrableOn ((memLp_coord_is hD2u (j, k, l)).integrable hp1)
  have hloc_pi : LocallyIntegrableOn pi D volume :=
    IntegrableOn.locallyIntegrableOn (hpi.integrable hp1)
  have hloc_Dpi (j : Fin 3) : LocallyIntegrableOn (fun x ↦ Dpi x j) D volume :=
    IntegrableOn.locallyIntegrableOn ((memLp_coord_is hDpi j).integrable hp1)
  have hloc_F (j : Fin 3) : LocallyIntegrableOn (fun x ↦ F x j) D volume :=
    IntegrableOn.locallyIntegrableOn ((memLp_coord_is hF j).integrable hp1)
  have hdiv : (fun x ↦ divOfGrad (Du x)) =ᵐ[μ] 0 := by
    have hloc_div : LocallyIntegrableOn (fun x ↦ divOfGrad (Du x)) D volume :=
      IntegrableOn.locallyIntegrableOn (integrable_finsetSum Finset.univ fun k _ ↦
        (memLp_coord_is hDu (k, k)).integrable hp1)
    refine ae_eq_zero_of_setIntegral_mul_test hD hloc_div fun φ hφ ↦ ?_
    have hi_u (k : Fin 3) := integrable_mul_smooth_on (hloc_u k) (hφ.partialDerivReal k)
    have hi_Du (k : Fin 3) := integrable_mul_smooth_on (hloc_Du k k) hφ
    have hd := hdist.2.2.2.1 φ hφ
    rw [integral_finsetSum Finset.univ fun k _ ↦ hi_u k] at hd
    have hsum : ∫ x in D, divOfGrad (Du x) * (φ x : ℂ) =
        ∑ k : Fin 3, ∫ x in D, Du x (k, k) * (φ x : ℂ) := by
      simp_rw [divOfGrad_def, Finset.sum_mul]
      exact integral_finsetSum Finset.univ fun k _ ↦ hi_Du k
    rw [hsum]
    have hneg : ∑ k : Fin 3, ∫ x in D, Du x (k, k) * (φ x : ℂ) =
        -∑ k : Fin 3, ∫ x in D, u x k * (partialDerivReal k φ x : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hibp := (hhess.1 k k).setIntegral_mul_eq hφ
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
        neg_one_mul] at hibp
      rw [hibp, neg_neg]
    rw [hneg, hd, neg_zero]
  have hmom_j (j : Fin 3) :
      (fun x ↦ (Complex.I * (s : ℂ)) * u x j - laplacianOfHess (D2u x) j + Dpi x j - F x j)
        =ᵐ[μ] 0 := by
    have hloc_diff : LocallyIntegrableOn
        (fun x ↦ (Complex.I * (s : ℂ)) * u x j - laplacianOfHess (D2u x) j + Dpi x j - F x j)
        D volume := by
      have hm : MemLp
          (fun x ↦ (Complex.I * (s : ℂ)) * u x j - laplacianOfHess (D2u x) j + Dpi x j - F x j)
          (pQI q) μ :=
        ((((memLp_coord_is hu j).const_mul (Complex.I * (s : ℂ))).sub
          (memLp_finsetSum Finset.univ fun k _ ↦ memLp_coord_is hD2u (j, k, k))).add
          (memLp_coord_is hDpi j)).sub (memLp_coord_is hF j)
      exact IntegrableOn.locallyIntegrableOn (hm.integrable hp1)
    refine ae_eq_zero_of_setIntegral_mul_test hD hloc_diff fun φ hφ ↦ ?_
    let Φ : Euclid3 → Fin 3 → ℝ := fun x j' ↦ if j' = j then φ x else 0
    have hΦ (j' : Fin 3) : IsSmoothCompactSupportedOn D (fun x ↦ Φ x j') := by
      by_cases hjj : j' = j
      · simpa [Φ, hjj] using hφ
      · simpa [Φ, hjj] using isSmoothCompactSupportedOn_zero_is D
    have hd := hdist.2.2.2.2 Φ hΦ
    have hΦ_eq : (fun y ↦ Φ y j) = φ := by ext y; simp [Φ]
    have hΦ_ne {j' : Fin 3} (hj' : j' ≠ j) : (fun y ↦ Φ y j') = fun _ ↦ (0 : ℝ) := by
      ext y; simp [Φ, hj']
    have hmd0 (k : Fin 3) (x : Euclid3) :
        multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun _ ↦ (0 : ℝ)) x = 0 := by
      rw [multiIndexPartialDeriv_add _ _ contDiff_const, multiIndexPartialDeriv_unitMultiIndex,
        multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const]
      exact congrFun (partialDerivReal_const k 0) x
    have hi_u : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ)) μ :=
      ((integrable_mul_smooth_on (hloc_u j) hφ).const_mul (Complex.I * (s : ℂ))).congr
        (Eventually.of_forall fun x ↦ by ring)
    have hi_lap (k : Fin 3) : Integrable (fun x ↦ u x j *
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) μ :=
      integrable_mul_smooth_on (hloc_u j) (hφ.multiIndexPartialDeriv _)
    have hi_d2u (k : Fin 3) := integrable_mul_smooth_on (hloc_D2u j k k) hφ
    have hi_pi := integrable_mul_smooth_on hloc_pi (hφ.partialDerivReal j)
    have hi_Dpi := integrable_mul_smooth_on (hloc_Dpi j) hφ
    have hi_F := integrable_mul_smooth_on (hloc_F j) hφ
    have hrhs : ∫ x in D, (∑ j' : Fin 3, F x j' * (Φ x j' : ℂ)) =
        ∫ x in D, F x j * (φ x : ℂ) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Finset.sum_eq_single j]
      · simp [Φ]
      · intro j' _ hj'; simp [Φ, hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hlhs : ∫ x in D, ((∑ j' : Fin 3, u x j' *
          ((Complex.I * (s : ℂ)) * (Φ x j' : ℂ) -
            ((0 : ℝ) : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j' : ℝ) : ℂ) +
            ((0 : ℝ) : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j') x : ℂ)) -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j') x : ℂ)) +
            ((0 : ℝ) : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j') x : ℂ))) -
          pi x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        (∫ x in D, (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ)) -
        (∑ k : Fin 3, ∫ x in D, u x j *
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) -
        (∫ x in D, pi x * (partialDerivReal j φ x : ℂ)) := by
      have hi12 : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) -
          ∑ k : Fin 3, u x j *
            (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) μ :=
        hi_u.sub (integrable_finsetSum Finset.univ fun k _ ↦ hi_lap k)
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hi_lap k,
        ← integral_sub hi_u (integrable_finsetSum Finset.univ fun k _ ↦ hi_lap k),
        ← integral_sub hi12 hi_pi]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hs1 : ∑ j' : Fin 3, u x j' *
          ((Complex.I * (s : ℂ)) * (Φ x j' : ℂ) - 0 + 0 -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j') x : ℂ)) + 0) =
          (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) -
          ∑ k : Fin 3, u x j *
            (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) := by
        rw [Finset.sum_eq_single j]
        · rw [hΦ_eq]; simp only [Φ, ite_true, sub_zero, add_zero, mul_sub, Finset.mul_sum]; ring
        · intro j' _ hj'
          rw [hΦ_ne hj']; simp only [Φ, hj', ite_false, Complex.ofReal_zero, mul_zero,
            sub_zero, add_zero, hmd0, Finset.sum_const_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hs2 : ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ) =
          (partialDerivReal j φ x : ℂ) := by
        rw [Finset.sum_eq_single j]
        · rw [hΦ_eq]
        · intro k _ hk
          rw [hΦ_ne hk, partialDerivReal_const]; simp
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp only [Complex.ofReal_zero, zero_mul]
      rw [hs1, hs2]
    have hlap_ibp (k : Fin 3) :
        ∫ x in D, u x j * (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) =
          ∫ x in D, D2u x (j, k, k) * (φ x : ℂ) := by
      have hm := (hhess.2 j k k).1.setIntegral_mul_eq hφ
      rw [show multiIndexAbs (unitMultiIndex k + unitMultiIndex k) = 2 by
        rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]] at hm
      simpa using hm
    have hpi_ibp : ∫ x in D, pi x * (partialDerivReal j φ x : ℂ) =
        -∫ x in D, Dpi x j * (φ x : ℂ) := by
      have hm := (hpgrad j).setIntegral_mul_eq hφ
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
        neg_one_mul] at hm
      exact hm
    have hcomb : ∫ x in D,
        ((Complex.I * (s : ℂ)) * u x j - laplacianOfHess (D2u x) j + Dpi x j - F x j) *
          (φ x : ℂ) =
        (∫ x in D, (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ)) -
        (∑ k : Fin 3, ∫ x in D, D2u x (j, k, k) * (φ x : ℂ)) +
        (∫ x in D, Dpi x j * (φ x : ℂ)) -
        (∫ x in D, F x j * (φ x : ℂ)) := by
      have hsub1 : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) -
          ∑ k : Fin 3, D2u x (j, k, k) * (φ x : ℂ)) μ :=
        hi_u.sub (integrable_finsetSum Finset.univ fun k _ ↦ hi_d2u k)
      have hsub2 : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) -
          (∑ k : Fin 3, D2u x (j, k, k) * (φ x : ℂ)) + Dpi x j * (φ x : ℂ)) μ :=
        hsub1.add hi_Dpi
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hi_d2u k,
        ← integral_sub hi_u (integrable_finsetSum Finset.univ fun k _ ↦ hi_d2u k),
        ← integral_add hsub1 hi_Dpi, ← integral_sub hsub2 hi_F]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [laplacianOfHess_apply, add_mul, sub_mul, Finset.sum_mul]
    rw [hcomb]
    rw [hlhs, hrhs] at hd
    simp_rw [hlap_ibp] at hd
    rw [hpi_ibp] at hd
    linear_combination hd
  refine ⟨?_, hdiv⟩
  filter_upwards [hmom_j 0, hmom_j 1, hmom_j 2] with x h0 h1 h2
  ext j
  fin_cases j
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
  · exact sub_eq_zero.mp h2

/-- Zero integral of the divergence of any $W^{1,q}_0(D)$ field on a bounded open set $D$. -/
theorem integral_divOfGrad_eq_zero_of_zeroTrace {D : Set Euclid3} {R q : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 < q)
    {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn D q w Dw) :
    ∫ x in D, divOfGrad (Dw x) = 0 := by
  set μ := volume.restrict D
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono hD_sub).trans_lt measure_ball_lt_top).ne
  have hp1 : (1 : ℝ≥0∞) ≤ pQI q := (ofReal_q_gt_one_is hq).le
  obtain ⟨_, hDw, Φseq, hΦ, htend⟩ :=
    hasZeroDirichletTraceOn_approx_on_bounded hD hR hD_sub htrace
  have hΦ_int (n : ℕ) : ∫ x in D, divOfGrad (classicalGradVec3C (Φseq n) x) = 0 := by
    have hcomp (k : Fin 3) :
        ∫ x in D, classicalGradVec3C (Φseq n) x (k, k) = 0 := by
      have hval (x : Euclid3) : classicalGradVec3C (Φseq n) x (k, k) =
          ((partialDerivReal k (fun y ↦ (Φseq n y k).re) x : ℝ) : ℂ) +
            Complex.I * ((partialDerivReal k (fun y ↦ (Φseq n y k).im) x : ℝ) : ℂ) := rfl
      have hwk : HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k)
          (fun x ↦ Φseq n x k) (fun x ↦ classicalGradVec3C (Φseq n) x (k, k)) := by
        have hre : HasMultiIndexWeakDeriv Set.univ (unitMultiIndex k)
            (fun x ↦ (Φseq n x k).re) (partialDerivReal k (fun x ↦ (Φseq n x k).re)) :=
          (hasMultiIndexWeakDeriv_of_contDiff (Ω := Set.univ) (α := unitMultiIndex k)
            (hΦ n k).1.2.1).congr_ae EventuallyEq.rfl
              (Eventually.of_forall fun x ↦ by rw [multiIndexPartialDeriv_unitMultiIndex])
        have him : HasMultiIndexWeakDeriv Set.univ (unitMultiIndex k)
            (fun x ↦ (Φseq n x k).im) (partialDerivReal k (fun x ↦ (Φseq n x k).im)) :=
          (hasMultiIndexWeakDeriv_of_contDiff (Ω := Set.univ) (α := unitMultiIndex k)
            (hΦ n k).2.2.1).congr_ae EventuallyEq.rfl
              (Eventually.of_forall fun x ↦ by rw [multiIndexPartialDeriv_unitMultiIndex])
        refine ⟨hre.congr_ae EventuallyEq.rfl (Eventually.of_forall fun x ↦ by
            dsimp only; rw [hval]; simp),
          him.congr_ae EventuallyEq.rfl (Eventually.of_forall fun x ↦ by
            dsimp only; rw [hval]; simp)⟩
      let bump : ContDiffBump (0 : Euclid3) := ⟨R, R + 1, hR, by linarith⟩
      have hψ : IsSmoothCompactSupportedOn Set.univ (bump : Euclid3 → ℝ) :=
        ⟨bump.hasCompactSupport, bump.contDiff, subset_univ _⟩
      have hibp := hwk.setIntegral_mul_eq hψ
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
        neg_one_mul] at hibp
      have hsupp : tsupport (fun x ↦ Φseq n x k) ⊆ ball 0 R := by
        have hcl : IsClosed (tsupport (fun x ↦ (Φseq n x k).re) ∪
            tsupport (fun x ↦ (Φseq n x k).im)) :=
          (isClosed_tsupport _).union (isClosed_tsupport _)
        refine (closure_minimal (fun x hx ↦ ?_) hcl).trans ?_
        · have hre_im : (Φseq n x k).re ≠ 0 ∨ (Φseq n x k).im ≠ 0 := by
            by_contra h
            push Not at h
            exact hx (Complex.ext h.1 h.2)
          exact hre_im.elim (fun h ↦ Or.inl (subset_tsupport _ h))
            (fun h ↦ Or.inr (subset_tsupport _ h))
        · exact (union_subset (hΦ n k).1.2.2 (hΦ n k).2.2.2).trans hD_sub
      have hL0 : ∫ x in Set.univ, Φseq n x k * (partialDerivReal k (bump : Euclid3 → ℝ) x : ℂ) =
          0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ ball (0 : Euclid3) R
        · have hev : (bump : Euclid3 → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
            Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy ↦
              bump.one_of_mem_closedBall (ball_subset_closedBall hy)
          dsimp only; rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]
          simp
        · have hz : Φseq n x k = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun y ↦ Φseq n y k) fun hm ↦ hx (hsupp hm)
          dsimp only; rw [hz, zero_mul]; rfl
      have hR_eq : ∫ x in Set.univ, classicalGradVec3C (Φseq n) x (k, k) * (bump x : ℂ) =
          ∫ x in D, classicalGradVec3C (Φseq n) x (k, k) := by
        rw [Measure.restrict_univ,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
        · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          by_cases hx : x ∈ D
          · rw [bump.one_of_mem_closedBall (ball_subset_closedBall (hD_sub hx)),
              Complex.ofReal_one, mul_one]
          · have hre0 : partialDerivReal k (fun y ↦ (Φseq n y k).re) x = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦
                hx ((hΦ n k).1.2.2 (tsupport_partialDerivReal_subset k _ hm))
            have him0 : partialDerivReal k (fun y ↦ (Φseq n y k).im) x = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦
                hx ((hΦ n k).2.2.2 (tsupport_partialDerivReal_subset k _ hm))
            rw [hval x, hre0, him0]; simp
        · have hre0 : partialDerivReal k (fun y ↦ (Φseq n y k).re) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              hx ((hΦ n k).1.2.2 (tsupport_partialDerivReal_subset k _ hm))
          have him0 : partialDerivReal k (fun y ↦ (Φseq n y k).im) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              hx ((hΦ n k).2.2.2 (tsupport_partialDerivReal_subset k _ hm))
          rw [hval x, hre0, him0]; simp
      rw [hL0, hR_eq] at hibp
      exact neg_eq_zero.mp hibp.symm
    have hi (k : Fin 3) : Integrable (fun x ↦ classicalGradVec3C (Φseq n) x (k, k)) μ := by
      have hre : IntegrableOn (partialDerivReal k (fun x ↦ (Φseq n x k).re)) D volume :=
        (((hΦ n k).1.partialDerivReal k).2.1.continuous.integrable_of_hasCompactSupport
          (μ := volume) ((hΦ n k).1.partialDerivReal k).1).integrableOn
      have him : IntegrableOn (partialDerivReal k (fun x ↦ (Φseq n x k).im)) D volume :=
        (((hΦ n k).2.partialDerivReal k).2.1.continuous.integrable_of_hasCompactSupport
          (μ := volume) ((hΦ n k).2.partialDerivReal k).1).integrableOn
      exact (Complex.ofRealCLM.integrable_comp hre).add
        ((Complex.ofRealCLM.integrable_comp him).const_mul Complex.I)
    simp_rw [divOfGrad_def]
    rw [integral_finsetSum Finset.univ fun k _ ↦ hi k]
    exact Finset.sum_eq_zero fun k _ ↦ hcomp k
  have hnorm_tend : Tendsto (fun _ : ℕ ↦ ‖∫ x in D, divOfGrad (Dw x)‖) atTop (𝓝 0) := by
    let C : ℝ := Real.sqrt 3 * (volume D).toReal ^ (1 - 1 / q)
    have hC_nn : 0 ≤ C := by positivity
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using htend.const_mul C)
    have hdiff_m : MemLp (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQI q) μ := by
      have hΦ_m : MemLp (classicalGradVec3C (Φseq n)) (pQI q) μ := by
        refine memLp_toLp_is fun jk ↦ ?_
        have hre := (((hΦ n jk.1).1.partialDerivReal jk.2).2.1.continuous.memLp_of_hasCompactSupport
          (μ := volume) ((hΦ n jk.1).1.partialDerivReal jk.2).1 (p := pQI q)).restrict D
        have him := (((hΦ n jk.1).2.partialDerivReal jk.2).2.1.continuous.memLp_of_hasCompactSupport
          (μ := volume) ((hΦ n jk.1).2.partialDerivReal jk.2).1 (p := pQI q)).restrict D
        exact (Complex.ofRealCLM.comp_memLp' hre).add
          ((Complex.ofRealCLM.comp_memLp' him).const_mul Complex.I)
      exact hDw.sub hΦ_m
    have hint1 : Integrable (fun x ↦ divOfGrad (Dw x)) μ :=
      (continuous_divOfGrad.comp_aestronglyMeasurable hDw.aestronglyMeasurable |> fun hsm ↦
        (hDw.norm.const_smul (Real.sqrt 3)).mono' hsm
          (Eventually.of_forall fun x ↦ norm_divOfGrad_le (Dw x))).integrable hp1
    have hint2 : Integrable (fun x ↦ divOfGrad (classicalGradVec3C (Φseq n) x)) μ :=
      integrable_finsetSum Finset.univ fun k _ ↦ by
        have hre : IntegrableOn (partialDerivReal k (fun x ↦ (Φseq n x k).re)) D volume :=
          (((hΦ n k).1.partialDerivReal k).2.1.continuous.integrable_of_hasCompactSupport
            (μ := volume) ((hΦ n k).1.partialDerivReal k).1).integrableOn
        have him : IntegrableOn (partialDerivReal k (fun x ↦ (Φseq n x k).im)) D volume :=
          (((hΦ n k).2.partialDerivReal k).2.1.continuous.integrable_of_hasCompactSupport
            (μ := volume) ((hΦ n k).2.partialDerivReal k).1).integrableOn
        exact (Complex.ofRealCLM.integrable_comp hre).add
          ((Complex.ofRealCLM.integrable_comp him).const_mul Complex.I)
    have heq : ∫ x in D, divOfGrad (Dw x) =
        ∫ x in D, divOfGrad (Dw x - classicalGradVec3C (Φseq n) x) := by
      rw [← sub_zero (∫ x in D, divOfGrad (Dw x)), ← hΦ_int n, ← integral_sub hint1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ (divOfGrad_sub _ _).symm)
    rw [heq]
    have hdiff_d : MemLp (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQI q) μ := hdiff_m
    have h1_le : ∫ x in D, ‖divOfGrad (Dw x - classicalGradVec3C (Φseq n) x)‖ ≤
        Real.sqrt 3 * ∫ x in D, ‖Dw x - classicalGradVec3C (Φseq n) x‖ := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hdiff_d.integrable hp1).norm.const_mul _)
        (Eventually.of_forall fun x ↦ norm_divOfGrad_le _)
    have h_l1 : ∫ x in D, ‖Dw x - classicalGradVec3C (Φseq n) x‖ ≤
        (volume D).toReal ^ (1 - 1 / q) *
          lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQI q) μ := by
      have h_le := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hdiff_d.aestronglyMeasurable
      have hvol_eq : μ Set.univ = volume D := by simp [μ]
      have hfin_rhs : eLpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQI q) μ *
          μ Set.univ ^ (1 / (1 : ℝ) - 1 / (pQI q).toReal) ≠ ⊤ := by
        refine ENNReal.mul_ne_top hdiff_d.eLpNorm_lt_top.ne ?_
        exact ENNReal.rpow_ne_top_of_nonneg (by
          rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
          have : 1 / q ≤ 1 := (div_le_one (by linarith)).mpr hq.le
          linarith) (measure_ne_top μ Set.univ)
      have htr := ENNReal.toReal_mono hfin_rhs h_le
      rw [eLpNorm_one_eq_lintegral_eNorm,
        ← integral_norm_eq_lintegral_eNorm hdiff_d.aestronglyMeasurable,
        ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hvol_eq,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ q), div_one] at htr
      · calc ∫ x in D, ‖Dw x - classicalGradVec3C (Φseq n) x‖
            ≤ lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQI q) μ *
                (volume D).toReal ^ (1 - 1 / q) := htr
          _ = (volume D).toReal ^ (1 - 1 / q) *
                lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQI q) μ := mul_comm _ _
      · exact hdiff_d.aestronglyMeasurable
    have hgrad_le : lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQI q) μ ≤
        sobolevW1qNormOn q D (fun x ↦ w x - Φseq n x)
          (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) := by
      have hnn : 0 ≤ lpNorm (fun x ↦ w x - Φseq n x) (pQI q) μ := ENNReal.toReal_nonneg
      change lpNorm _ _ _ ≤ lpNorm (fun x ↦ w x - Φseq n x) (pQI q) μ +
        lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQI q) μ
      linarith
    calc ‖∫ x in D, divOfGrad (Dw x - classicalGradVec3C (Φseq n) x)‖
        ≤ ∫ x in D, ‖divOfGrad (Dw x - classicalGradVec3C (Φseq n) x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ Real.sqrt 3 * ∫ x in D, ‖Dw x - classicalGradVec3C (Φseq n) x‖ := h1_le
      _ ≤ C * lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQI q) μ := by
          dsimp only [C]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h_l1 (Real.sqrt_nonneg 3)
      _ ≤ C * sobolevW1qNormOn q D (fun x ↦ w x - Φseq n x)
            (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) :=
          mul_le_mul_of_nonneg_left hgrad_le hC_nn
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hnorm_tend)

/-- Localization of a strong Dirichlet Stokes resolvent solution on a bounded open set $D \subseteq
B(0, R)$ by any smooth compactly supported cutoff $\eta \in C_c^\infty(\mathbb{R}^3)$. -/
theorem localized_stokes_on_domain {D : Set Euclid3} {R q s lam₀ : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 < q)
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn Set.univ η)
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hsol : IsDirichletStokesResolventOn D q s F u Du D2u pi Dpi)
    (hF : MemLp F (ENNReal.ofReal q) (volume.restrict D))
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict D))
    (hD2u : MemLp D2u (ENNReal.ofReal q) (volume.restrict D))
    (hpi : MemLp pi (ENNReal.ofReal q) (volume.restrict D))
    (hDpi : MemLp Dpi (ENNReal.ofReal q) (volume.restrict D)) :
    let μ := volume.restrict D
    let p := ENNReal.ofReal q
    let lam : ℂ := (lam₀ : ℂ) + Complex.I * (s : ℂ)
    HasWeakSpatialHessVec D (locVec η u) (locGrad η u Du) (locHess η u Du D2u) ∧
    HasZeroDirichletTraceOn D q (locVec η u) (locGrad η u Du) ∧
    HasWeakGradScalarOn D (locPres η pi) (locPresGrad η pi Dpi) ∧
    HasWeakGradScalarOn D (locDiv η u) (locDivGrad η u Du) ∧
    MemLp (locVec η u) p μ ∧ MemLp (locGrad η u Du) p μ ∧
    MemLp (locHess η u Du D2u) p μ ∧ MemLp (locPres η pi) p μ ∧
    MemLp (locPresGrad η pi Dpi) p μ ∧ MemLp (locDiv η u) p μ ∧
    MemLp (locDivGrad η u Du) p μ ∧ MemLp (locRhs η lam₀ F u Du pi) p μ ∧
    (fun x ↦ lam • locVec η u x - laplacianOfHess (locHess η u Du D2u x) +
      locPresGrad η pi Dpi x) =ᵐ[μ] locRhs η lam₀ F u Du pi ∧
    (fun x ↦ divOfGrad (locGrad η u Du x)) =ᵐ[μ] locDiv η u ∧
    ∫ x in D, locDiv η u x = 0 := by
  intro μ p lam
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono hD_sub).trans_lt measure_ball_lt_top).ne
  obtain ⟨B, _, hB0, hB1, hB2⟩ := smooth_second_bounds hη
  obtain ⟨hmom, hdiv0⟩ := ae_stokes_equations_of_isDirichletStokesResolventOn hD hq hsol
    hF hu hDu hD2u hpi hDpi
  rcases hsol with ⟨_, htrace, hhess, hpgrad⟩
  have hη_c : Continuous η := hη.2.1.continuous
  have hdη_c (k : Fin 3) : Continuous (partialDerivReal k η) :=
    (hη.partialDerivReal k).2.1.continuous
  have hddη_c (k l : Fin 3) :
      Continuous (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) η) :=
    (hη.multiIndexPartialDeriv _).2.1.continuous
  have hgrad_w : HasWeakSpatialGradVec D (locVec η u) (locGrad η u Du) := fun j k ↦
    hasWeakDeriv_smooth_mul hD hη (hhess.1 j k)
  have hhess_w : HasWeakSpatialHessVec D (locVec η u) (locGrad η u Du) (locHess η u Du D2u) := by
    have hstep (j k l : Fin 3) : HasComplexMultiIndexWeakDeriv D (unitMultiIndex l)
        (fun x ↦ locGrad η u Du x (j, k)) (fun x ↦ locHess η u Du D2u x (j, k, l)) := by
      have h1 := hasWeakDeriv_smooth_mul hD hη (hhess.2 j k l).2
      have h2 := hasWeakDeriv_smooth_mul hD (hη.partialDerivReal k) (hhess.1 j l)
      exact (h1.add h2).congr_ae EventuallyEq.rfl (Eventually.of_forall fun x ↦ by
        simp only [locHess_apply, Pi.add_apply, multiIndex_partialDeriv_pair hη.2.1 k l x]
        ring)
    refine ⟨hgrad_w, fun j k l ↦ ?_⟩
    have h2nd := hasSecondOrderWeakDeriv_of_grad_hess
      (u := fun x ↦ locVec η u x j)
      (Du := fun x ↦ WithLp.toLp 2 fun k' ↦ locGrad η u Du x (j, k'))
      (D2u := fun x ↦ WithLp.toLp 2 fun kl : Fin 3 × Fin 3 ↦ locHess η u Du D2u x (j, kl.1, kl.2))
      (fun k' ↦ hgrad_w j k') (fun k' l' ↦ hstep j k' l') k l
    exact ⟨h2nd, hstep j k l⟩
  have htrace_w : HasZeroDirichletTraceOn D q (locVec η u) (locGrad η u Du) := by
    have ht := hasZeroDirichletTraceOn_smul_smooth_of_subset_ball hD hR hD_sub hq.le hη.2.1 htrace
    have heq : (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
        u x p.1 * (partialDerivReal p.2 η x : ℂ) + (η x : ℂ) * Du x p) = locGrad η u Du := by
      ext x p; simp only [locGrad_apply]; ring
    rwa [heq] at ht
  have hpres_w : HasWeakGradScalarOn D (locPres η pi) (locPresGrad η pi Dpi) := fun k ↦
    hasWeakDeriv_smooth_mul hD hη (hpgrad k)
  have hdiv_w : HasWeakGradScalarOn D (locDiv η u) (locDivGrad η u Du) := fun k ↦ by
    have hterm (j : Fin 3) : HasComplexMultiIndexWeakDeriv D (unitMultiIndex k)
        (fun x ↦ (partialDerivReal j η x : ℂ) * u x j)
        (fun x ↦ (partialDerivReal j η x : ℂ) * Du x (j, k) +
          (multiIndexPartialDeriv (unitMultiIndex j + unitMultiIndex k) η x : ℂ) * u x j) :=
      (hasWeakDeriv_smooth_mul hD (hη.partialDerivReal j) (hhess.1 j k)).congr_ae
        EventuallyEq.rfl (Eventually.of_forall fun x ↦ by
          dsimp only; rw [multiIndex_partialDeriv_pair hη.2.1 j k x])
    have hsum := ((hterm 0).add (hterm 1)).add (hterm 2)
    refine hsum.congr_ae (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · simp only [locDiv_apply, Pi.add_apply, Fin.sum_univ_three]
    · simp only [locDivGrad_apply, Pi.add_apply, Fin.sum_univ_three]
  have hm_u : MemLp (locVec η u) p μ := memLp_real_mul_is hη_c hB0 hu
  have hm_Du : MemLp (locGrad η u Du) p μ := memLp_toLp_is fun qk ↦
    (memLp_real_mul_is hη_c hB0 (memLp_coord_is hDu qk)).add
      (memLp_real_mul_is (hdη_c qk.2) (hB1 qk.2) (memLp_coord_is hu qk.1))
  have hm_D2u : MemLp (locHess η u Du D2u) p μ := memLp_toLp_is fun qkl ↦
    (((memLp_real_mul_is hη_c hB0 (memLp_coord_is hD2u qkl)).add
      (memLp_real_mul_is (hdη_c qkl.2.1) (hB1 qkl.2.1) (memLp_coord_is hDu (qkl.1, qkl.2.2)))).add
      (memLp_real_mul_is (hdη_c qkl.2.2) (hB1 qkl.2.2) (memLp_coord_is hDu (qkl.1, qkl.2.1)))).add
      (memLp_real_mul_is (hddη_c qkl.2.1 qkl.2.2) (hB2 qkl.2.1 qkl.2.2)
        (memLp_coord_is hu qkl.1))
  have hm_pi : MemLp (locPres η pi) p μ := memLp_real_mul_is hη_c hB0 hpi
  have hm_Dpi : MemLp (locPresGrad η pi Dpi) p μ := memLp_toLp_is fun k ↦
    (memLp_real_mul_is hη_c hB0 (memLp_coord_is hDpi k)).add
      (memLp_real_mul_is (hdη_c k) (hB1 k) hpi)
  have hm_div : MemLp (locDiv η u) p μ := memLp_finsetSum Finset.univ fun k _ ↦
    memLp_real_mul_is (hdη_c k) (hB1 k) (memLp_coord_is hu k)
  have hm_divGrad : MemLp (locDivGrad η u Du) p μ := memLp_toLp_is fun k ↦
    memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_real_mul_is (hdη_c j) (hB1 j) (memLp_coord_is hDu (j, k))).add
        (memLp_real_mul_is (hddη_c j k) (hB2 j k) (memLp_coord_is hu j))
  have hm_rhs : MemLp (locRhs η lam₀ F u Du pi) p μ := memLp_toLp_is fun j ↦
    ((((memLp_real_mul_is hη_c hB0 (memLp_coord_is hF j)).add
      ((memLp_real_mul_is hη_c hB0 (memLp_coord_is hu j)).const_mul (lam₀ : ℂ))).sub
      ((memLp_finsetSum Finset.univ fun k _ ↦
        memLp_real_mul_is (hdη_c k) (hB1 k) (memLp_coord_is hDu (j, k))).const_mul 2)).sub
      (memLp_finsetSum Finset.univ fun k _ ↦
        memLp_real_mul_is (hddη_c k k) (hB2 k k) (memLp_coord_is hu j) |> fun h ↦
          h)).add
      (memLp_real_mul_is (hdη_c j) (hB1 j) hpi) |>.ae_eq (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_mul, smul_eq_mul]; ring)
  have hae_mom : (fun x ↦ lam • locVec η u x - laplacianOfHess (locHess η u Du D2u x) +
      locPresGrad η pi Dpi x) =ᵐ[μ] locRhs η lam₀ F u Du pi := by
    filter_upwards [hmom] with x hx
    ext j
    have hxj : (Complex.I * (s : ℂ)) * u x j - laplacianOfHess (D2u x) j + Dpi x j = F x j :=
      congrArg (fun v : Vec3C ↦ v j) hx
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      locVec_apply, laplacianOfHess_apply, locHess_apply, locPresGrad_apply, locRhs_apply, lam,
      Fin.sum_univ_three] at hxj ⊢
    linear_combination (η x : ℂ) * hxj
  have hae_div : (fun x ↦ divOfGrad (locGrad η u Du x)) =ᵐ[μ] locDiv η u := by
    filter_upwards [hdiv0] with x hx
    simp only [divOfGrad_def, locGrad_apply, locDiv_apply, Pi.zero_apply,
      Fin.sum_univ_three] at hx ⊢
    linear_combination (η x : ℂ) * hx
  have hint_div : ∫ x in D, locDiv η u x = 0 := by
    rw [← integral_congr_ae hae_div]
    exact integral_divOfGrad_eq_zero_of_zeroTrace hD hR hD_sub hq htrace_w
  exact ⟨hhess_w, htrace_w, hpres_w, hdiv_w, hm_u, hm_Du, hm_D2u, hm_pi, hm_Dpi,
    hm_div, hm_divGrad, hm_rhs, hae_mom, hae_div, hint_div⟩

/-- Uniform $L^q(D)$ bounds for the localized Stokes data $(F_\eta, g_\eta, \nabla g_\eta)$,
requiring only $F, u, Du, \pi \in L^q(D)$ (no $D^2 u$ or $D\pi$ needed). -/
theorem localized_data_bounds_on_domain {D : Set Euclid3} {q : ℝ} (hq : 1 < q)
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn Set.univ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam₀ : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
      (pi : Euclid3 → ℂ),
      MemLp F (ENNReal.ofReal q) (volume.restrict D) →
      MemLp u (ENNReal.ofReal q) (volume.restrict D) →
      MemLp Du (ENNReal.ofReal q) (volume.restrict D) →
      MemLp pi (ENNReal.ofReal q) (volume.restrict D) →
      let μ := volume.restrict D
      let p := ENNReal.ofReal q
      MemLp (locRhs η lam₀ F u Du pi) p μ ∧
      MemLp (locDiv η u) p μ ∧
      MemLp (locDivGrad η u Du) p μ ∧
      lpNorm (locRhs η lam₀ F u Du pi) p μ ≤
        C * (lpNorm F p μ + (1 + |lam₀|) * lpNorm u p μ + lpNorm Du p μ + lpNorm pi p μ) ∧
      lpNorm (locDiv η u) p μ ≤ C * lpNorm u p μ ∧
      lpNorm (locDivGrad η u Du) p μ ≤ C * (lpNorm u p μ + lpNorm Du p μ) := by
  obtain ⟨B, hB_pos, hB0, hB1, hB2⟩ := smooth_second_bounds hη
  have hη_c := hη.2.1.continuous
  have hdη_c (k : Fin 3) := (hη.partialDerivReal k).2.1.continuous
  have hddη_c (k l : Fin 3) :=
    (hη.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l)).2.1.continuous
  refine ⟨36 * B, by positivity, fun lam₀ F u Du pi hF hu hDu hpi ↦ ?_⟩
  set μ := volume.restrict D
  set p := pQI q
  have hdiv_m : MemLp (locDiv η u) p μ := memLp_finsetSum Finset.univ fun k _ ↦
    memLp_real_mul_is (hdη_c k) (hB1 k) (memLp_coord_is hu k)
  have hdivGrad_m : MemLp (locDivGrad η u Du) p μ := memLp_toLp_is fun k ↦
    memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_real_mul_is (hdη_c j) (hB1 j) (memLp_coord_is hDu (j, k))).add
        (memLp_real_mul_is (hddη_c j k) (hB2 j k) (memLp_coord_is hu j))
  have hrhs_c (j : Fin 3) : MemLp (fun x ↦ locRhs η lam₀ F u Du pi x j) p μ := by
    have h1 := memLp_real_mul_is hη_c hB0 (memLp_coord_is hF j)
    have h2 := (memLp_real_mul_is hη_c hB0 (memLp_coord_is hu j)).const_mul (lam₀ : ℂ)
    have h3 := (memLp_finsetSum Finset.univ fun k _ ↦
      memLp_real_mul_is (hdη_c k) (hB1 k) (memLp_coord_is hDu (j, k))).const_mul (2 : ℂ)
    have h4 := memLp_finsetSum Finset.univ fun k _ ↦
      memLp_real_mul_is (hddη_c k k) (hB2 k k) (memLp_coord_is hu j)
    have h5 := memLp_real_mul_is (hdη_c j) (hB1 j) hpi
    exact ((((h1.add h2).sub h3).sub h4).add h5).ae_eq (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, locRhs_apply, Finset.sum_mul, smul_eq_mul]; ring)
  have hrhs_m : MemLp (locRhs η lam₀ F u Du pi) p μ := memLp_toLp_is hrhs_c
  have hdiv_bd : lpNorm (locDiv η u) p μ ≤ 36 * B * lpNorm u p μ := by
    have h1 := lpNorm_sum_le_is hq Finset.univ
      (fun k x ↦ (partialDerivReal k η x : ℂ) * u x k)
      (fun k _ ↦ memLp_real_mul_is (hdη_c k) (hB1 k) (memLp_coord_is hu k))
    have h2 (k : Fin 3) :
        lpNorm (fun x ↦ (partialDerivReal k η x : ℂ) * u x k) p μ ≤ B * lpNorm u p μ :=
      (lpNorm_real_mul_le_is hB_pos.le (hdη_c k) (hB1 k) (memLp_coord_is hu k)).trans
        (mul_le_mul_of_nonneg_left (lpNorm_coord_le_is hu k) hB_pos.le)
    calc lpNorm (locDiv η u) p μ
        ≤ ∑ _k : Fin 3, (B * lpNorm u p μ) := h1.trans (Finset.sum_le_sum fun k _ ↦ h2 k)
      _ = 3 * B * lpNorm u p μ := by simp; ring
      _ ≤ 36 * B * lpNorm u p μ := by
          have hnn : 0 ≤ lpNorm u p μ := ENNReal.toReal_nonneg; nlinarith
  have hdivGrad_bd : lpNorm (locDivGrad η u Du) p μ ≤
      36 * B * (lpNorm u p μ + lpNorm Du p μ) := by
    have hcomp (k : Fin 3) :
        lpNorm (fun x ↦ locDivGrad η u Du x k) p μ ≤ 3 * B * (lpNorm u p μ + lpNorm Du p μ) := by
      have hterm (j : Fin 3) :
          lpNorm (fun x ↦ (partialDerivReal j η x : ℂ) * Du x (j, k) +
            (multiIndexPartialDeriv (unitMultiIndex j + unitMultiIndex k) η x : ℂ) * u x j) p μ ≤
            B * lpNorm Du p μ + B * lpNorm u p μ :=
        (lpNorm_add_le_is hq
          (memLp_real_mul_is (hdη_c j) (hB1 j) (memLp_coord_is hDu (j, k)))
          (memLp_real_mul_is (hddη_c j k) (hB2 j k) (memLp_coord_is hu j))).trans
          (add_le_add
            ((lpNorm_real_mul_le_is hB_pos.le (hdη_c j) (hB1 j) (memLp_coord_is hDu (j, k))).trans
              (mul_le_mul_of_nonneg_left (lpNorm_coord_le_is hDu (j, k)) hB_pos.le))
            ((lpNorm_real_mul_le_is hB_pos.le (hddη_c j k) (hB2 j k) (memLp_coord_is hu j)).trans
              (mul_le_mul_of_nonneg_left (lpNorm_coord_le_is hu j) hB_pos.le)))
      have hs := lpNorm_sum_le_is hq Finset.univ
        (fun j x ↦ (partialDerivReal j η x : ℂ) * Du x (j, k) +
          (multiIndexPartialDeriv (unitMultiIndex j + unitMultiIndex k) η x : ℂ) * u x j)
        (fun j _ ↦ (memLp_real_mul_is (hdη_c j) (hB1 j) (memLp_coord_is hDu (j, k))).add
          (memLp_real_mul_is (hddη_c j k) (hB2 j k) (memLp_coord_is hu j)))
      calc lpNorm (fun x ↦ locDivGrad η u Du x k) p μ
          ≤ ∑ _j : Fin 3, (B * lpNorm Du p μ + B * lpNorm u p μ) :=
            hs.trans (Finset.sum_le_sum fun j _ ↦ hterm j)
        _ = 3 * B * (lpNorm u p μ + lpNorm Du p μ) := by simp; ring
    have hto := lpNorm_toLp_le_is hq (fun k ↦ memLp_coord_is hdivGrad_m k)
    calc lpNorm (locDivGrad η u Du) p μ
        ≤ ∑ _k : Fin 3, (3 * B * (lpNorm u p μ + lpNorm Du p μ)) :=
          hto.trans (Finset.sum_le_sum fun k _ ↦ hcomp k)
      _ = 9 * B * (lpNorm u p μ + lpNorm Du p μ) := by simp; ring
      _ ≤ 36 * B * (lpNorm u p μ + lpNorm Du p μ) := by
          have hnn1 : 0 ≤ lpNorm u p μ := ENNReal.toReal_nonneg
          have hnn2 : 0 ≤ lpNorm Du p μ := ENNReal.toReal_nonneg
          nlinarith
  have hrhs_bd : lpNorm (locRhs η lam₀ F u Du pi) p μ ≤
      36 * B * (lpNorm F p μ + (1 + |lam₀|) * lpNorm u p μ + lpNorm Du p μ + lpNorm pi p μ) := by
    have hcomp (j : Fin 3) : lpNorm (fun x ↦ locRhs η lam₀ F u Du pi x j) p μ ≤
        B * lpNorm F p μ + (3 + |lam₀|) * B * lpNorm u p μ +
          6 * B * lpNorm Du p μ + B * lpNorm pi p μ := by
      have hm1 : MemLp (fun x ↦ (η x : ℂ) * F x j) p μ :=
        memLp_real_mul_is hη_c hB0 (memLp_coord_is hF j)
      have hm2 : MemLp (fun x ↦ (lam₀ : ℂ) * ((η x : ℂ) * u x j)) p μ :=
        (memLp_real_mul_is hη_c hB0 (memLp_coord_is hu j)).const_mul (lam₀ : ℂ)
      have hm3 : MemLp (fun x ↦ (2 : ℂ) *
          ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Du x (j, k)) p μ :=
        (memLp_finsetSum Finset.univ fun k _ ↦
          memLp_real_mul_is (hdη_c k) (hB1 k) (memLp_coord_is hDu (j, k))).const_mul (2 : ℂ)
      have hm4 : MemLp (fun x ↦ ∑ k : Fin 3,
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η x : ℂ) * u x j) p μ :=
        memLp_finsetSum Finset.univ fun k _ ↦
          memLp_real_mul_is (hddη_c k k) (hB2 k k) (memLp_coord_is hu j)
      have hm5 : MemLp (fun x ↦ (partialDerivReal j η x : ℂ) * pi x) p μ :=
        memLp_real_mul_is (hdη_c j) (hB1 j) hpi
      have heq : (fun x ↦ locRhs η lam₀ F u Du pi x j) =
          fun x ↦ (((η x : ℂ) * F x j + (lam₀ : ℂ) * ((η x : ℂ) * u x j) -
            (2 : ℂ) * ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Du x (j, k)) -
            ∑ k : Fin 3,
              (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η x : ℂ) * u x j) +
            (partialDerivReal j η x : ℂ) * pi x := by
        ext x; simp only [locRhs_apply, Finset.sum_mul]; ring
      rw [heq]
      have h1 : lpNorm (fun x ↦ (η x : ℂ) * F x j) p μ ≤ B * lpNorm F p μ :=
        (lpNorm_real_mul_le_is hB_pos.le hη_c hB0 (memLp_coord_is hF j)).trans
          (mul_le_mul_of_nonneg_left (lpNorm_coord_le_is hF j) hB_pos.le)
      have h2 : lpNorm (fun x ↦ (lam₀ : ℂ) * ((η x : ℂ) * u x j)) p μ ≤
          |lam₀| * B * lpNorm u p μ := by
        refine (lpNorm_const_mul_le_is (lam₀ : ℂ)).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((lpNorm_real_mul_le_is hB_pos.le hη_c hB0 (memLp_coord_is hu j)).trans
            (mul_le_mul_of_nonneg_left (lpNorm_coord_le_is hu j) hB_pos.le)) (abs_nonneg _)
      have h3 : lpNorm (fun x ↦ (2 : ℂ) *
            ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Du x (j, k)) p μ ≤
          6 * B * lpNorm Du p μ := by
        refine (lpNorm_const_mul_le_is (2 : ℂ)).trans ?_
        rw [Complex.norm_ofNat]
        have hs := (lpNorm_sum_le_is hq Finset.univ
          (fun k x ↦ (partialDerivReal k η x : ℂ) * Du x (j, k))
          (fun k _ ↦ memLp_real_mul_is (hdη_c k) (hB1 k) (memLp_coord_is hDu (j, k)))).trans
          (Finset.sum_le_sum fun k _ ↦
            (lpNorm_real_mul_le_is hB_pos.le (hdη_c k) (hB1 k) (memLp_coord_is hDu (j, k))).trans
              (mul_le_mul_of_nonneg_left (lpNorm_coord_le_is hDu (j, k)) hB_pos.le))
        calc (2 : ℝ) * lpNorm (fun x ↦ ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Du x (j, k)) p μ
            ≤ 2 * ∑ _k : Fin 3, (B * lpNorm Du p μ) :=
              mul_le_mul_of_nonneg_left hs (by norm_num)
          _ = 6 * B * lpNorm Du p μ := by simp; ring
      have h4 : lpNorm (fun x ↦ ∑ k : Fin 3,
            (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η x : ℂ) * u x j) p μ ≤
          3 * B * lpNorm u p μ := by
        have hs := (lpNorm_sum_le_is hq Finset.univ
          (fun k x ↦ (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η x : ℂ) * u x j)
          (fun k _ ↦ memLp_real_mul_is (hddη_c k k) (hB2 k k) (memLp_coord_is hu j))).trans
          (Finset.sum_le_sum fun k _ ↦
            (lpNorm_real_mul_le_is hB_pos.le (hddη_c k k) (hB2 k k) (memLp_coord_is hu j)).trans
              (mul_le_mul_of_nonneg_left (lpNorm_coord_le_is hu j) hB_pos.le))
        exact hs.trans_eq (by simp; ring)
      have h5 : lpNorm (fun x ↦ (partialDerivReal j η x : ℂ) * pi x) p μ ≤ B * lpNorm pi p μ :=
        lpNorm_real_mul_le_is hB_pos.le (hdη_c j) (hB1 j) hpi
      have hm12 : MemLp (fun x ↦ (η x : ℂ) * F x j + (lam₀ : ℂ) * ((η x : ℂ) * u x j)) p μ :=
        hm1.add hm2
      have hm123 : MemLp (fun x ↦ (η x : ℂ) * F x j + (lam₀ : ℂ) * ((η x : ℂ) * u x j) -
          (2 : ℂ) * ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Du x (j, k)) p μ :=
        hm12.sub hm3
      have hm1234 : MemLp (fun x ↦ ((η x : ℂ) * F x j + (lam₀ : ℂ) * ((η x : ℂ) * u x j) -
          (2 : ℂ) * ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Du x (j, k)) -
          ∑ k : Fin 3,
            (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) η x : ℂ) * u x j)
          p μ := hm123.sub hm4
      have hstep1 := lpNorm_add_le_is hq hm1234 hm5
      have hstep2 := lpNorm_sub_le_is hq hm123 hm4
      have hstep3 := lpNorm_sub_le_is hq hm12 hm3
      have hstep4 := lpNorm_add_le_is hq hm1 hm2
      linarith
    have hto := lpNorm_toLp_le_is hq hrhs_c
    calc lpNorm (locRhs η lam₀ F u Du pi) p μ
        ≤ ∑ _j : Fin 3, (B * lpNorm F p μ + (3 + |lam₀|) * B * lpNorm u p μ +
            6 * B * lpNorm Du p μ + B * lpNorm pi p μ) :=
          hto.trans (Finset.sum_le_sum fun j _ ↦ hcomp j)
      _ = 3 * B * lpNorm F p μ + (9 + 3 * |lam₀|) * B * lpNorm u p μ +
            18 * B * lpNorm Du p μ + 3 * B * lpNorm pi p μ := by simp; ring
      _ ≤ 36 * B * (lpNorm F p μ + (1 + |lam₀|) * lpNorm u p μ +
            lpNorm Du p μ + lpNorm pi p μ) := by
          have hnnF : 0 ≤ lpNorm F p μ := ENNReal.toReal_nonneg
          have hnnU : 0 ≤ lpNorm u p μ := ENNReal.toReal_nonneg
          have hnnDu : 0 ≤ lpNorm Du p μ := ENNReal.toReal_nonneg
          have hnnP : 0 ≤ lpNorm pi p μ := ENNReal.toReal_nonneg
          have hnnL : 0 ≤ |lam₀| := abs_nonneg _
          have hBnn : 0 ≤ B := hB_pos.le
          have hlu : 0 ≤ |lam₀| * lpNorm u p μ := mul_nonneg hnnL hnnU
          nlinarith
  exact ⟨hrhs_m, hdiv_m, hdivGrad_m, hrhs_bd, hdiv_bd, hdivGrad_bd⟩

/-- Interior localization: when $\mathrm{tsupport}\,\eta \subseteq D$, all localized tensors vanish
outside $\mathrm{tsupport}\,\eta$ and solve the shifted whole-space Stokes system on $\mathbb{R}^3$
with exact $L^q(\mathbb{R}^3) = L^q(D)$ norms. -/
theorem interior_localized_stokes_wholeSpace {D : Set Euclid3} {R q s lam₀ : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 < q)
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn D η)
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hsol : IsDirichletStokesResolventOn D q s F u Du D2u pi Dpi)
    (hF : MemLp F (ENNReal.ofReal q) (volume.restrict D))
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict D))
    (hD2u : MemLp D2u (ENNReal.ofReal q) (volume.restrict D))
    (hpi : MemLp pi (ENNReal.ofReal q) (volume.restrict D))
    (hDpi : MemLp Dpi (ENNReal.ofReal q) (volume.restrict D)) :
    let p := ENNReal.ofReal q
    let lam : ℂ := (lam₀ : ℂ) + Complex.I * (s : ℂ)
    HasWeakSpatialHessVec Set.univ (locVec η u) (locGrad η u Du) (locHess η u Du D2u) ∧
    IsCurlFreeOn Set.univ (locPresGrad η pi Dpi) ∧
    HasWeakGradScalarOn Set.univ (locDiv η u) (locDivGrad η u Du) ∧
    MemLp (locVec η u) p volume ∧ MemLp (locGrad η u Du) p volume ∧
    MemLp (locHess η u Du D2u) p volume ∧ MemLp (locPresGrad η pi Dpi) p volume ∧
    MemLp (locDiv η u) p volume ∧ MemLp (locDivGrad η u Du) p volume ∧
    MemLp (locRhs η lam₀ F u Du pi) p volume ∧
    lpNorm (locVec η u) p volume = lpNorm (locVec η u) p (volume.restrict D) ∧
    lpNorm (locGrad η u Du) p volume = lpNorm (locGrad η u Du) p (volume.restrict D) ∧
    lpNorm (locHess η u Du D2u) p volume = lpNorm (locHess η u Du D2u) p (volume.restrict D) ∧
    lpNorm (locPresGrad η pi Dpi) p volume = lpNorm (locPresGrad η pi Dpi) p (volume.restrict D) ∧
    lpNorm (locDiv η u) p volume = lpNorm (locDiv η u) p (volume.restrict D) ∧
    lpNorm (locDivGrad η u Du) p volume = lpNorm (locDivGrad η u Du) p (volume.restrict D) ∧
    lpNorm (locRhs η lam₀ F u Du pi) p volume =
      lpNorm (locRhs η lam₀ F u Du pi) p (volume.restrict D) ∧
    (fun x ↦ lam • locVec η u x - laplacianOfHess (locHess η u Du D2u x) +
      locPresGrad η pi Dpi x) =ᵐ[volume] locRhs η lam₀ F u Du pi ∧
    (fun x ↦ divOfGrad (locGrad η u Du x)) =ᵐ[volume] locDiv η u ∧
    (∀ x, x ∉ tsupport η → locDiv η u x = 0) ∧
    ∫ x : Euclid3, locDiv η u x = 0 := by
  intro p lam
  have hη_u : IsSmoothCompactSupportedOn Set.univ η := ⟨hη.1, hη.2.1, subset_univ _⟩
  obtain ⟨hhess_D, _, hpres_D, hdiv_D, hm_uD, hm_DuD, hm_D2uD, _, hm_DpiD,
      hm_divD, hm_divGD, hm_rhsD, hae_momD, hae_divD, hint_divD⟩ :=
    localized_stokes_on_domain hD hR hD_sub hq hη_u hsol hF hu hDu hD2u hpi hDpi
  set K := tsupport η
  have hK_cpt : IsCompact K := hη.1.isCompact
  have hK_sub : K ⊆ D := hη.2.2
  have h0_η {x : Euclid3} (hx : x ∉ K) : η x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h0_dη {x : Euclid3} (hx : x ∉ K) (k : Fin 3) : partialDerivReal k η x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_partialDerivReal_subset k η hm)
  have h0_ddη {x : Euclid3} (hx : x ∉ K) (k l : Fin 3) :
      multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) η x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (tsupport_multiIndexPartialDeriv_subset _ η hm)
  have hz_u (x : Euclid3) (hx : x ∉ K) : locVec η u x = 0 := by
    ext j; simp [locVec_apply, h0_η hx]
  have hz_Du (x : Euclid3) (hx : x ∉ K) : locGrad η u Du x = 0 := by
    ext qk; simp only [locGrad_apply, h0_η hx, h0_dη hx, PiLp.zero_apply, Complex.ofReal_zero,
      zero_mul, add_zero]
  have hz_D2u (x : Euclid3) (hx : x ∉ K) : locHess η u Du D2u x = 0 := by
    ext qkl; simp only [locHess_apply, h0_η hx, h0_dη hx, h0_ddη hx, PiLp.zero_apply,
      Complex.ofReal_zero, zero_mul, add_zero]
  have hz_pi (x : Euclid3) (hx : x ∉ K) : locPres η pi x = 0 := by
    simp only [locPres_apply, h0_η hx, Complex.ofReal_zero, zero_mul]
  have hz_Dpi (x : Euclid3) (hx : x ∉ K) : locPresGrad η pi Dpi x = 0 := by
    ext k; simp only [locPresGrad_apply, h0_η hx, h0_dη hx, PiLp.zero_apply, Complex.ofReal_zero,
      zero_mul, add_zero]
  have hz_div (x : Euclid3) (hx : x ∉ K) : locDiv η u x = 0 := by
    simp only [locDiv_apply, h0_dη hx, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
  have hz_divG (x : Euclid3) (hx : x ∉ K) : locDivGrad η u Du x = 0 := by
    ext k; simp only [locDivGrad_apply, h0_dη hx, h0_ddη hx, PiLp.zero_apply, Complex.ofReal_zero,
      zero_mul, add_zero, Finset.sum_const_zero]
  have hz_rhs (x : Euclid3) (hx : x ∉ K) : locRhs η lam₀ F u Du pi x = 0 := by
    ext j; simp only [locRhs_apply, h0_η hx, h0_dη hx, h0_ddη hx, PiLp.zero_apply,
      Complex.ofReal_zero, zero_mul, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]
  have hgrad_U : HasWeakSpatialGradVec Set.univ (locVec η u) (locGrad η u Du) := fun j k ↦
    hasWeakDeriv_univ_of_support_subset hD hK_cpt hK_sub (hhess_D.1 j k)
      (fun x hx ↦ by simp [hz_u x hx]) (fun x hx ↦ by simp [hz_Du x hx])
  have hhess_U : HasWeakSpatialHessVec Set.univ (locVec η u) (locGrad η u Du)
      (locHess η u Du D2u) := by
    have hstep (j k l : Fin 3) : HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex l)
        (fun x ↦ locGrad η u Du x (j, k)) (fun x ↦ locHess η u Du D2u x (j, k, l)) :=
      hasWeakDeriv_univ_of_support_subset hD hK_cpt hK_sub (hhess_D.2 j k l).2
        (fun x hx ↦ by simp [hz_Du x hx]) (fun x hx ↦ by simp [hz_D2u x hx])
    refine ⟨hgrad_U, fun j k l ↦ ?_⟩
    have h2nd := hasSecondOrderWeakDeriv_of_grad_hess
      (u := fun x ↦ locVec η u x j)
      (Du := fun x ↦ WithLp.toLp 2 fun k' ↦ locGrad η u Du x (j, k'))
      (D2u := fun x ↦ WithLp.toLp 2 fun kl : Fin 3 × Fin 3 ↦ locHess η u Du D2u x (j, kl.1, kl.2))
      (fun k' ↦ hgrad_U j k') (fun k' l' ↦ hstep j k' l') k l
    exact ⟨h2nd, hstep j k l⟩
  have hpres_U : HasWeakGradScalarOn Set.univ (locPres η pi) (locPresGrad η pi Dpi) := fun k ↦
    hasWeakDeriv_univ_of_support_subset hD hK_cpt hK_sub (hpres_D k)
      hz_pi (fun x hx ↦ by simp [hz_Dpi x hx])
  have hcurl_U : IsCurlFreeOn Set.univ (locPresGrad η pi Dpi) :=
    isCurlFreeOn_of_hasWeakGradScalarOn hpres_U
  have hdiv_U : HasWeakGradScalarOn Set.univ (locDiv η u) (locDivGrad η u Du) := fun k ↦
    hasWeakDeriv_univ_of_support_subset hD hK_cpt hK_sub (hdiv_D k)
      hz_div (fun x hx ↦ by simp [hz_divG x hx])
  obtain ⟨hm_uU, hn_u⟩ := memLp_univ_of_support_subset hD hK_sub hm_uD hz_u
  obtain ⟨hm_DuU, hn_Du⟩ := memLp_univ_of_support_subset hD hK_sub hm_DuD hz_Du
  obtain ⟨hm_D2uU, hn_D2u⟩ := memLp_univ_of_support_subset hD hK_sub hm_D2uD hz_D2u
  obtain ⟨hm_DpiU, hn_Dpi⟩ := memLp_univ_of_support_subset hD hK_sub hm_DpiD hz_Dpi
  obtain ⟨hm_divU, hn_div⟩ := memLp_univ_of_support_subset hD hK_sub hm_divD hz_div
  obtain ⟨hm_divGU, hn_divG⟩ := memLp_univ_of_support_subset hD hK_sub hm_divGD hz_divG
  obtain ⟨hm_rhsU, hn_rhs⟩ := memLp_univ_of_support_subset hD hK_sub hm_rhsD hz_rhs
  have hae_momU : (fun x ↦ lam • locVec η u x - laplacianOfHess (locHess η u Du D2u x) +
      locPresGrad η pi Dpi x) =ᵐ[volume] locRhs η lam₀ F u Du pi := by
    have hD_ae := (ae_restrict_iff' hD.measurableSet).mp hae_momD
    filter_upwards [hD_ae] with x hx
    by_cases hxD : x ∈ D
    · exact hx hxD
    · have hxK : x ∉ K := fun hm ↦ hxD (hK_sub hm)
      rw [hz_u x hxK, hz_D2u x hxK, hz_Dpi x hxK, hz_rhs x hxK]
      simp
  have hae_divU : (fun x ↦ divOfGrad (locGrad η u Du x)) =ᵐ[volume] locDiv η u := by
    have hD_ae := (ae_restrict_iff' hD.measurableSet).mp hae_divD
    filter_upwards [hD_ae] with x hx
    by_cases hxD : x ∈ D
    · exact hx hxD
    · have hxK : x ∉ K := fun hm ↦ hxD (hK_sub hm)
      rw [hz_Du x hxK, hz_div x hxK, divOfGrad_zero]
  have hint_divU : ∫ x : Euclid3, locDiv η u x = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      (fun x hx ↦ hz_div x fun hm ↦ hx (hK_sub hm))]
    exact hint_divD
  exact ⟨hhess_U, hcurl_U, hdiv_U, hm_uU, hm_DuU, hm_D2uU, hm_DpiU, hm_divU, hm_divGU, hm_rhsU,
    hn_u, hn_Du, hn_D2u, hn_Dpi, hn_div, hn_divG, hn_rhs, hae_momU, hae_divU, hz_div, hint_divU⟩

/-- Recovery of $L^q(D)$ norms of $\eta u, \eta Du, \eta D^2 u, \eta D\pi$ from the localized
tensors `locVec`, `locGrad`, `locHess`, `locPresGrad` plus lower-order terms. -/
theorem lpNorm_smul_eta_le_of_loc {D : Set Euclid3} {q : ℝ} (hq : 1 < q)
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn Set.univ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
      (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
      MemLp u (ENNReal.ofReal q) (volume.restrict D) →
      MemLp Du (ENNReal.ofReal q) (volume.restrict D) →
      MemLp D2u (ENNReal.ofReal q) (volume.restrict D) →
      MemLp pi (ENNReal.ofReal q) (volume.restrict D) →
      MemLp Dpi (ENNReal.ofReal q) (volume.restrict D) →
      let μ := volume.restrict D
      let p := ENNReal.ofReal q
      lpNorm (fun x ↦ (η x : ℂ) • u x) p μ = lpNorm (locVec η u) p μ ∧
      lpNorm (fun x ↦ (η x : ℂ) • Du x) p μ ≤
        lpNorm (locGrad η u Du) p μ + C * lpNorm u p μ ∧
      lpNorm (fun x ↦ (η x : ℂ) • D2u x) p μ ≤
        lpNorm (locHess η u Du D2u) p μ + C * (lpNorm Du p μ + lpNorm u p μ) ∧
      lpNorm (fun x ↦ (η x : ℂ) • Dpi x) p μ ≤
        lpNorm (locPresGrad η pi Dpi) p μ + C * lpNorm pi p μ := by
  obtain ⟨B, hB_pos, hB0, hB1, hB2⟩ := smooth_second_bounds hη
  have hη_c := hη.2.1.continuous
  have hdη_c (k : Fin 3) := (hη.partialDerivReal k).2.1.continuous
  have hddη_c (k l : Fin 3) :=
    (hη.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l)).2.1.continuous
  refine ⟨81 * B, by positivity, fun u Du D2u pi Dpi hu hDu hD2u hpi hDpi ↦ ?_⟩
  set μ := volume.restrict D
  set p := pQI q
  have hm_grad : MemLp (locGrad η u Du) p μ := memLp_toLp_is fun qk ↦
    (memLp_real_mul_is hη_c hB0 (memLp_coord_is hDu qk)).add
      (memLp_real_mul_is (hdη_c qk.2) (hB1 qk.2) (memLp_coord_is hu qk.1))
  have hm_hess : MemLp (locHess η u Du D2u) p μ := memLp_toLp_is fun qkl ↦
    (((memLp_real_mul_is hη_c hB0 (memLp_coord_is hD2u qkl)).add
      (memLp_real_mul_is (hdη_c qkl.2.1) (hB1 qkl.2.1) (memLp_coord_is hDu (qkl.1, qkl.2.2)))).add
      (memLp_real_mul_is (hdη_c qkl.2.2) (hB1 qkl.2.2) (memLp_coord_is hDu (qkl.1, qkl.2.1)))).add
      (memLp_real_mul_is (hddη_c qkl.2.1 qkl.2.2) (hB2 qkl.2.1 qkl.2.2)
        (memLp_coord_is hu qkl.1))
  have hm_pg : MemLp (locPresGrad η pi Dpi) p μ := memLp_toLp_is fun k ↦
    (memLp_real_mul_is hη_c hB0 (memLp_coord_is hDpi k)).add
      (memLp_real_mul_is (hdη_c k) (hB1 k) hpi)
  have hDu_bd : lpNorm (fun x ↦ (η x : ℂ) • Du x) p μ ≤
      lpNorm (locGrad η u Du) p μ + 81 * B * lpNorm u p μ := by
    let err : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun qk : Fin 3 × Fin 3 ↦
      (partialDerivReal qk.2 η x : ℂ) * u x qk.1
    have herr_c (qk : Fin 3 × Fin 3) : MemLp (fun x ↦ err x qk) p μ :=
      memLp_real_mul_is (hdη_c qk.2) (hB1 qk.2) (memLp_coord_is hu qk.1)
    have hm_err : MemLp err p μ := memLp_toLp_is herr_c
    have hsplit : (fun x ↦ (η x : ℂ) • Du x) = fun x ↦ locGrad η u Du x - err x := by
      ext x qk; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, locGrad_apply, err]; ring
    rw [hsplit]
    refine (lpNorm_sub_le_is hq hm_grad hm_err).trans (add_le_add le_rfl ?_)
    have herr_bd : lpNorm err p μ ≤ 9 * B * lpNorm u p μ :=
      (lpNorm_toLp_le_is hq herr_c).trans <|
        (Finset.sum_le_sum fun qk _ ↦
          (lpNorm_real_mul_le_is hB_pos.le (hdη_c qk.2) (hB1 qk.2) (memLp_coord_is hu qk.1)).trans
            (mul_le_mul_of_nonneg_left (lpNorm_coord_le_is hu qk.1) hB_pos.le)).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]; norm_num; ring)
    have hnn : 0 ≤ lpNorm u p μ := ENNReal.toReal_nonneg
    nlinarith
  have hD2u_bd : lpNorm (fun x ↦ (η x : ℂ) • D2u x) p μ ≤
      lpNorm (locHess η u Du D2u) p μ + 81 * B * (lpNorm Du p μ + lpNorm u p μ) := by
    let err : Euclid3 → Hess3C := fun x ↦ WithLp.toLp 2 fun qkl : Fin 3 × Fin 3 × Fin 3 ↦
      (partialDerivReal qkl.2.1 η x : ℂ) * Du x (qkl.1, qkl.2.2) +
        (partialDerivReal qkl.2.2 η x : ℂ) * Du x (qkl.1, qkl.2.1) +
        (multiIndexPartialDeriv (unitMultiIndex qkl.2.1 + unitMultiIndex qkl.2.2) η x : ℂ) *
          u x qkl.1
    have herr_c (qkl : Fin 3 × Fin 3 × Fin 3) : MemLp (fun x ↦ err x qkl) p μ := by
      have h1 : MemLp (fun x ↦ (partialDerivReal qkl.2.1 η x : ℂ) * Du x (qkl.1, qkl.2.2)) p μ :=
        memLp_real_mul_is (hdη_c qkl.2.1) (hB1 qkl.2.1) (memLp_coord_is hDu (qkl.1, qkl.2.2))
      have h2 : MemLp (fun x ↦ (partialDerivReal qkl.2.2 η x : ℂ) * Du x (qkl.1, qkl.2.1)) p μ :=
        memLp_real_mul_is (hdη_c qkl.2.2) (hB1 qkl.2.2) (memLp_coord_is hDu (qkl.1, qkl.2.1))
      have h3 : MemLp (fun x ↦
          (multiIndexPartialDeriv (unitMultiIndex qkl.2.1 + unitMultiIndex qkl.2.2) η x : ℂ) *
            u x qkl.1) p μ :=
        memLp_real_mul_is (hddη_c qkl.2.1 qkl.2.2) (hB2 qkl.2.1 qkl.2.2)
          (memLp_coord_is hu qkl.1)
      exact (h1.add h2).add h3
    have hm_err : MemLp err p μ := memLp_toLp_is herr_c
    have hsplit : (fun x ↦ (η x : ℂ) • D2u x) = fun x ↦ locHess η u Du D2u x - err x := by
      ext x qkl; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, locHess_apply, err]; ring
    rw [hsplit]
    refine (lpNorm_sub_le_is hq hm_hess hm_err).trans (add_le_add le_rfl ?_)
    have hc_bd (qkl : Fin 3 × Fin 3 × Fin 3) :
        lpNorm (fun x ↦ err x qkl) p μ ≤ 2 * B * lpNorm Du p μ + B * lpNorm u p μ := by
      have hm1 : MemLp (fun x ↦ (partialDerivReal qkl.2.1 η x : ℂ) * Du x (qkl.1, qkl.2.2)) p μ :=
        memLp_real_mul_is (hdη_c qkl.2.1) (hB1 qkl.2.1) (memLp_coord_is hDu (qkl.1, qkl.2.2))
      have hm2 : MemLp (fun x ↦ (partialDerivReal qkl.2.2 η x : ℂ) * Du x (qkl.1, qkl.2.1)) p μ :=
        memLp_real_mul_is (hdη_c qkl.2.2) (hB1 qkl.2.2) (memLp_coord_is hDu (qkl.1, qkl.2.1))
      have hm3 : MemLp (fun x ↦
          (multiIndexPartialDeriv (unitMultiIndex qkl.2.1 + unitMultiIndex qkl.2.2) η x : ℂ) *
            u x qkl.1) p μ :=
        memLp_real_mul_is (hddη_c qkl.2.1 qkl.2.2) (hB2 qkl.2.1 qkl.2.2)
          (memLp_coord_is hu qkl.1)
      have hm12 : MemLp (fun x ↦ (partialDerivReal qkl.2.1 η x : ℂ) * Du x (qkl.1, qkl.2.2) +
          (partialDerivReal qkl.2.2 η x : ℂ) * Du x (qkl.1, qkl.2.1)) p μ := hm1.add hm2
      have h1 : lpNorm (fun x ↦ (partialDerivReal qkl.2.1 η x : ℂ) * Du x (qkl.1, qkl.2.2)) p μ ≤
          B * lpNorm Du p μ :=
        (lpNorm_real_mul_le_is hB_pos.le (hdη_c qkl.2.1) (hB1 qkl.2.1)
          (memLp_coord_is hDu (qkl.1, qkl.2.2))).trans
          (mul_le_mul_of_nonneg_left (lpNorm_coord_le_is hDu (qkl.1, qkl.2.2)) hB_pos.le)
      have h2 : lpNorm (fun x ↦ (partialDerivReal qkl.2.2 η x : ℂ) * Du x (qkl.1, qkl.2.1)) p μ ≤
          B * lpNorm Du p μ :=
        (lpNorm_real_mul_le_is hB_pos.le (hdη_c qkl.2.2) (hB1 qkl.2.2)
          (memLp_coord_is hDu (qkl.1, qkl.2.1))).trans
          (mul_le_mul_of_nonneg_left (lpNorm_coord_le_is hDu (qkl.1, qkl.2.1)) hB_pos.le)
      have h3 : lpNorm (fun x ↦
          (multiIndexPartialDeriv (unitMultiIndex qkl.2.1 + unitMultiIndex qkl.2.2) η x : ℂ) *
            u x qkl.1) p μ ≤ B * lpNorm u p μ :=
        (lpNorm_real_mul_le_is hB_pos.le (hddη_c qkl.2.1 qkl.2.2) (hB2 qkl.2.1 qkl.2.2)
          (memLp_coord_is hu qkl.1)).trans
          (mul_le_mul_of_nonneg_left (lpNorm_coord_le_is hu qkl.1) hB_pos.le)
      have hs1 := lpNorm_add_le_is hq hm12 hm3
      have hs2 := lpNorm_add_le_is hq hm1 hm2
      change lpNorm (fun x ↦ ((partialDerivReal qkl.2.1 η x : ℂ) * Du x (qkl.1, qkl.2.2) +
        (partialDerivReal qkl.2.2 η x : ℂ) * Du x (qkl.1, qkl.2.1)) +
        (multiIndexPartialDeriv (unitMultiIndex qkl.2.1 + unitMultiIndex qkl.2.2) η x : ℂ) *
          u x qkl.1) p μ ≤ _
      linarith
    have herr_bd : lpNorm err p μ ≤ 54 * B * lpNorm Du p μ + 27 * B * lpNorm u p μ :=
      (lpNorm_toLp_le_is hq herr_c).trans <|
        (Finset.sum_le_sum fun qkl _ ↦ hc_bd qkl).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul]; norm_num; ring)
    have hnn1 : 0 ≤ lpNorm Du p μ := ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ lpNorm u p μ := ENNReal.toReal_nonneg
    nlinarith
  have hDpi_bd : lpNorm (fun x ↦ (η x : ℂ) • Dpi x) p μ ≤
      lpNorm (locPresGrad η pi Dpi) p μ + 81 * B * lpNorm pi p μ := by
    let err : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
      (partialDerivReal k η x : ℂ) * pi x
    have hm_err : MemLp err p μ := memLp_toLp_is fun k ↦
      memLp_real_mul_is (hdη_c k) (hB1 k) hpi
    have hsplit : (fun x ↦ (η x : ℂ) • Dpi x) = fun x ↦ locPresGrad η pi Dpi x - err x := by
      ext x k
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, locPresGrad_apply, err]; ring
    rw [hsplit]
    refine (lpNorm_sub_le_is hq hm_pg hm_err).trans (add_le_add le_rfl ?_)
    have herr_bd : lpNorm err p μ ≤ 3 * B * lpNorm pi p μ :=
      (lpNorm_toLp_le_is hq fun k ↦ memLp_real_mul_is (hdη_c k) (hB1 k) hpi).trans <|
        (Finset.sum_le_sum fun k _ ↦
          lpNorm_real_mul_le_is hB_pos.le (hdη_c k) (hB1 k) hpi).trans_eq (by simp; ring)
    have hnn : 0 ≤ lpNorm pi p μ := ENNReal.toReal_nonneg
    nlinarith
  exact ⟨rfl, hDu_bd, hD2u_bd, hDpi_bd⟩

/-- Regularity lift (Part B interior step): if the localized tensors agree a.e. on $\mathbb{R}^3$
with $L^r(\mathbb{R}^3)$ fields and $u, Du, \pi \in L^r(D)$, then $\eta u, \eta Du, \eta D^2 u,
\eta D\pi \in L^r(D)$. -/
theorem loc_memLp_of_wholeSpace {D : Set Euclid3} {r : ℝ}
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn Set.univ η)
    {u v : Euclid3 → Vec3C} {Du Dv : Euclid3 → Mat3C}
    {D2u D2v : Euclid3 → Hess3C} {pi : Euclid3 → ℂ} {Dpi Dp : Euclid3 → Vec3C}
    (hu : MemLp u (ENNReal.ofReal r) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal r) (volume.restrict D))
    (hpi : MemLp pi (ENNReal.ofReal r) (volume.restrict D))
    (hv : MemLp v (ENNReal.ofReal r) volume)
    (hDv : MemLp Dv (ENNReal.ofReal r) volume)
    (hD2v : MemLp D2v (ENNReal.ofReal r) volume)
    (hDp : MemLp Dp (ENNReal.ofReal r) volume)
    (heu : locVec η u =ᵐ[volume] v) (heDu : locGrad η u Du =ᵐ[volume] Dv)
    (heD2u : locHess η u Du D2u =ᵐ[volume] D2v) (heDpi : locPresGrad η pi Dpi =ᵐ[volume] Dp) :
    let μ := volume.restrict D
    let p := ENNReal.ofReal r
    MemLp (fun x ↦ (η x : ℂ) • u x) p μ ∧
    MemLp (fun x ↦ (η x : ℂ) • Du x) p μ ∧
    MemLp (fun x ↦ (η x : ℂ) • D2u x) p μ ∧
    MemLp (fun x ↦ (η x : ℂ) • Dpi x) p μ := by
  intro μ p
  obtain ⟨B, _, _, hB1, hB2⟩ := smooth_second_bounds hη
  have hdη_c (k : Fin 3) := (hη.partialDerivReal k).2.1.continuous
  have hddη_c (k l : Fin 3) :=
    (hη.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l)).2.1.continuous
  have hres : μ ≤ volume := Measure.restrict_le_self
  have hm_u : MemLp (locVec η u) p μ := (hv.ae_eq heu.symm).mono_measure hres
  have hm_Du_loc : MemLp (locGrad η u Du) p μ := (hDv.ae_eq heDu.symm).mono_measure hres
  have hm_D2u_loc : MemLp (locHess η u Du D2u) p μ := (hD2v.ae_eq heD2u.symm).mono_measure hres
  have hm_Dpi_loc : MemLp (locPresGrad η pi Dpi) p μ := (hDp.ae_eq heDpi.symm).mono_measure hres
  have hm_Du : MemLp (fun x ↦ (η x : ℂ) • Du x) p μ := by
    let err : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun qk : Fin 3 × Fin 3 ↦
      (partialDerivReal qk.2 η x : ℂ) * u x qk.1
    have hsplit : (fun x ↦ (η x : ℂ) • Du x) = fun x ↦ locGrad η u Du x - err x := by
      ext x qk; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, locGrad_apply, err]; ring
    rw [hsplit]
    exact hm_Du_loc.sub (memLp_toLp_is fun qk ↦
      memLp_real_mul_is (hdη_c qk.2) (hB1 qk.2) (memLp_coord_is hu qk.1))
  have hm_D2u : MemLp (fun x ↦ (η x : ℂ) • D2u x) p μ := by
    let err : Euclid3 → Hess3C := fun x ↦ WithLp.toLp 2 fun qkl : Fin 3 × Fin 3 × Fin 3 ↦
      (partialDerivReal qkl.2.1 η x : ℂ) * Du x (qkl.1, qkl.2.2) +
        (partialDerivReal qkl.2.2 η x : ℂ) * Du x (qkl.1, qkl.2.1) +
        (multiIndexPartialDeriv (unitMultiIndex qkl.2.1 + unitMultiIndex qkl.2.2) η x : ℂ) *
          u x qkl.1
    have hsplit : (fun x ↦ (η x : ℂ) • D2u x) = fun x ↦ locHess η u Du D2u x - err x := by
      ext x qkl; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, locHess_apply, err]; ring
    rw [hsplit]
    exact hm_D2u_loc.sub (memLp_toLp_is fun qkl ↦
      ((memLp_real_mul_is (hdη_c qkl.2.1) (hB1 qkl.2.1) (memLp_coord_is hDu (qkl.1, qkl.2.2))).add
        (memLp_real_mul_is (hdη_c qkl.2.2) (hB1 qkl.2.2) (memLp_coord_is hDu (qkl.1, qkl.2.1)))).add
        (memLp_real_mul_is (hddη_c qkl.2.1 qkl.2.2) (hB2 qkl.2.1 qkl.2.2)
          (memLp_coord_is hu qkl.1)))
  have hm_Dpi : MemLp (fun x ↦ (η x : ℂ) • Dpi x) p μ := by
    let err : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
      (partialDerivReal k η x : ℂ) * pi x
    have hsplit : (fun x ↦ (η x : ℂ) • Dpi x) = fun x ↦ locPresGrad η pi Dpi x - err x := by
      ext x k
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, locPresGrad_apply, err]; ring
    rw [hsplit]
    exact hm_Dpi_loc.sub (memLp_toLp_is fun k ↦ memLp_real_mul_is (hdη_c k) (hB1 k) hpi)
  exact ⟨hm_u, hm_Du, hm_D2u, hm_Dpi⟩

end MainTheorems

end TauCeti.PDE
