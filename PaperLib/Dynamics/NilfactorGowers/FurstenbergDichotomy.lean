/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.NilfactorGowers.FurstenbergCompact
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Order.Disjointed

/-!
# Relative Weak-Mixing vs. Compact Extension Dichotomy

Given an ergodic invertible probability-preserving system $(\Omega, m_0, \mu, T)$ on a standard
Borel space and a $T$-invariant sub-$\sigma$-algebra $m \le m_0$, we prove the Furstenberg–Zimmer
dichotomy: if $(T \times T, \mu \times_m \mu)$ is not ergodic, then there exists a nontrivial
finite-rank $T$-invariant $L^\infty(m)$-submodule of $L^2(\mu)$ admitted by a uniformly bounded
$m$-orthonormal basis $(\psi_i)_{i < d}$ with zero conditional expectation onto $m$ and a
pointwise unitary $m$-measurable cocycle $U : \Omega \to U(d)$ satisfying
$\psi_i(T x) = \sum_j U_{ij}(x) \psi_j(x)$ almost everywhere.
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal

local notation "conj" => starRingEnd ℂ

namespace MeasureTheory

public section

/-- A finite-rank $T$-invariant $L^\infty(m)$-submodule of $L^2(\mu)$ presented by a uniformly
bounded $m$-orthonormal basis $(\psi_i)_{i < d}$ with zero conditional expectation onto $m$ and a
pointwise unitary $m$-measurable cocycle $U_{ij}$. -/
structure CompactModuleBasis {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω ≃ᵐ Ω) where
  /-- Rank (number of basis functions over the factor `m`). -/
  rank : ℕ
  /-- The rank is strictly positive. -/
  rank_pos : 0 < rank
  /-- Uniform pointwise bound on the basis functions. -/
  bound : ℝ
  /-- Nonnegativity of the bound. -/
  bound_nonneg : 0 ≤ bound
  /-- The basis functions $\psi_i : \Omega \to \mathbb{C}$. -/
  basis : Fin rank → Ω → ℂ
  /-- Each basis function is measurable in the ambient $\sigma$-algebra. -/
  measurable_basis : ∀ i, Measurable (basis i)
  /-- Each basis function is uniformly bounded pointwise by `bound`. -/
  norm_basis_le : ∀ i x, ‖basis i x‖ ≤ bound
  /-- Each basis function has zero conditional expectation onto `m`. -/
  condExp_basis_zero : ∀ i, μ[basis i | m] =ᵐ[μ] 0
  /-- Relative orthonormality: $\mathbb{E}[\psi_i \overline{\psi_j} \mid m] = \delta_{ij}$ a.e. -/
  condExp_mul_conj_eq : ∀ i j,
    μ[fun x ↦ basis i x * conj (basis j x) | m] =ᵐ[μ]
      if i = j then (fun _ ↦ (1 : ℂ)) else 0
  /-- The `m`-measurable unitary cocycle $U_{ij} : \Omega \to \mathbb{C}$. -/
  cocycle : Fin rank → Fin rank → Ω → ℂ
  /-- Each entry of the cocycle is `m`-strongly measurable. -/
  stronglyMeasurable_cocycle : ∀ i j, StronglyMeasurable[m] (cocycle i j)
  /-- Row unitarity: $\sum_k U_{ik}(x) \overline{U_{jk}(x)} = \delta_{ij}$ everywhere. -/
  cocycle_unitary : ∀ i j x,
    ∑ k : Fin rank, cocycle i k x * conj (cocycle j k x) = if i = j then 1 else 0
  /-- Action of $T$ on the basis: $\psi_i(T x) = \sum_j U_{ij}(x) \psi_j(x)$ a.e. -/
  basis_comp_T : ∀ i,
    (fun x ↦ basis i (T x)) =ᵐ[μ] fun x ↦ ∑ j : Fin rank, cocycle i j x * basis j x

namespace CompactModuleBasis

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} {T : Ω ≃ᵐ Ω}

/-- Column unitarity of the cocycle: $\sum_k \overline{U_{ki}(x)} U_{kj}(x) = \delta_{ij}$. -/
@[simp]
theorem cocycle_col_unitary (B : CompactModuleBasis m μ T) (i j : Fin B.rank) (x : Ω) :
    ∑ k : Fin B.rank, conj (B.cocycle k i x) * B.cocycle k j x = if i = j then 1 else 0 := by
  let U : Matrix (Fin B.rank) (Fin B.rank) ℂ := Matrix.of fun a b ↦ B.cocycle a b x
  let V : Matrix (Fin B.rank) (Fin B.rank) ℂ := Matrix.of fun a b ↦ conj (B.cocycle b a x)
  have hUV : U * V = 1 := by
    ext a b
    simpa [U, V, Matrix.mul_apply, Matrix.one_apply] using B.cocycle_unitary a b x
  have hVU : V * U = 1 := mul_eq_one_comm.mp hUV
  have h := congrArg (fun M : Matrix (Fin B.rank) (Fin B.rank) ℂ ↦ M i j) hVU
  simpa [U, V, Matrix.mul_apply, Matrix.one_apply] using h

/-- Every entry of the unitary cocycle has modulus at most $1$. -/
theorem norm_cocycle_le_one (B : CompactModuleBasis m μ T) (i j : Fin B.rank) (x : Ω) :
    ‖B.cocycle i j x‖ ≤ 1 := by
  have hsum : ∑ k : Fin B.rank, ‖B.cocycle i k x‖ ^ 2 = 1 := by
    have h := congrArg Complex.re (B.cocycle_unitary i i x)
    simp only [↓reduceIte, Complex.one_re, Complex.re_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsq : ‖B.cocycle i j x‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k : Fin B.rank ↦ ‖B.cocycle i k x‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  nlinarith [norm_nonneg (B.cocycle i j x)]

/-- Pointwise $\ell^2$-isometry of the unitary cocycle matrix. -/
theorem cocycle_isometry (B : CompactModuleBasis m μ T) (x : Ω) (v : Fin B.rank → ℂ) :
    ∑ i : Fin B.rank, ‖∑ j : Fin B.rank, B.cocycle i j x * v j‖ ^ 2 =
      ∑ j : Fin B.rank, ‖v j‖ ^ 2 := by
  have hnorm_eq : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.re (z * conj z) := fun z ↦ by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hnorm_eq, ← Complex.re_sum]
  congr 1
  calc ∑ i : Fin B.rank,
        (∑ j : Fin B.rank, B.cocycle i j x * v j) *
          conj (∑ l : Fin B.rank, B.cocycle i l x * v l)
      = ∑ i : Fin B.rank, ∑ j : Fin B.rank, ∑ l : Fin B.rank,
          (conj (B.cocycle i l x) * B.cocycle i j x) * (v j * conj (v l)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [map_mul]; ring
    _ = ∑ j : Fin B.rank, ∑ l : Fin B.rank,
          (∑ i : Fin B.rank, conj (B.cocycle i l x) * B.cocycle i j x) * (v j * conj (v l)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin B.rank, v j * conj (v j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [B.cocycle_col_unitary]
        simp

/-- Action of $T^{-1}$ on the basis:
$\psi_i(T^{-1} x) = \sum_j \overline{U_{ji}(T^{-1} x)} \psi_j(x)$ a.e. -/
theorem basis_comp_symm (B : CompactModuleBasis m μ T) (hT : MeasurePreserving T μ μ)
    (i : Fin B.rank) :
    (fun x ↦ B.basis i (T.symm x)) =ᵐ[μ]
      fun x ↦ ∑ j : Fin B.rank, conj (B.cocycle j i (T.symm x)) * B.basis j x := by
  have hTinv : MeasurePreserving (T.symm : Ω → Ω) μ μ := hT.symm T
  have hall : ∀ᵐ x ∂μ, ∀ j : Fin B.rank,
      B.basis j x = ∑ k : Fin B.rank, B.cocycle j k (T.symm x) * B.basis k (T.symm x) := by
    rw [ae_all_iff]
    intro j
    filter_upwards [hTinv.quasiMeasurePreserving.ae_eq_comp (B.basis_comp_T j)] with x hx
    simpa [Function.comp_apply] using hx
  filter_upwards [hall] with x hx
  calc B.basis i (T.symm x)
      = ∑ k : Fin B.rank, (if i = k then (1 : ℂ) else 0) * B.basis k (T.symm x) := by simp
    _ = ∑ k : Fin B.rank,
          (∑ j : Fin B.rank, conj (B.cocycle j i (T.symm x)) * B.cocycle j k (T.symm x)) *
            B.basis k (T.symm x) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [B.cocycle_col_unitary]
    _ = ∑ j : Fin B.rank, conj (B.cocycle j i (T.symm x)) *
          (∑ k : Fin B.rank, B.cocycle j k (T.symm x) * B.basis k (T.symm x)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : Fin B.rank, conj (B.cocycle j i (T.symm x)) * B.basis j x :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← hx j]

/-- Each basis function lies in $L^p(\mu)$ for every $p \in [0, \infty]$. -/
theorem memLp_basis (B : CompactModuleBasis m μ T) [IsFiniteMeasure μ] (i : Fin B.rank)
    (p : ℝ≥0∞) : MemLp (B.basis i) p μ :=
  MemLp.of_bound (B.measurable_basis i).aestronglyMeasurable B.bound
    (Eventually.of_forall (B.norm_basis_le i))

end CompactModuleBasis

end

/-! ### Private Helpers for the Dichotomy Theorem -/

section DichotomyHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]

private lemma condExp_mul_complex_left {μ : Measure Ω} {f g : Ω → ℂ}
    (hf : StronglyMeasurable[m] f) (hfg : Integrable (fun x ↦ f x * g x) μ)
    (hg : Integrable g μ) :
    μ[fun x ↦ f x * g x | m] =ᵐ[μ] fun x ↦ f x * μ[g | m] x :=
  condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hf hfg hg

private lemma norm_sq_L2_eq_integral {μ : Measure Ω} (w : Lp ℂ 2 μ) :
    ‖w‖ ^ 2 = ∫ x, ‖(w : Ω → ℂ) x‖ ^ 2 ∂μ := by
  have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w)
  rw [L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) w w)] at h
  have hre : ∫ x, Complex.reCLM ⟪(w : Ω → ℂ) x, (w : Ω → ℂ) x⟫_ℂ ∂μ =
      ∫ x, ‖(w : Ω → ℂ) x‖ ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [hre] at h
  simpa [Complex.coe_algebraMap, ← Complex.ofReal_pow] using h.symm

private lemma indicator_one_bdd {μ : Measure Ω} (S : Set Ω) :
    ∀ᵐ x ∂μ, ‖S.indicator (1 : Ω → ℂ) x‖ ≤ 1 :=
  Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, Pi.one_apply, norm_one]
    · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one

private lemma coeFn_finsetSum_lp {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℂ 2 μ) : Ω → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : Ω → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma integrable_norm_sq_lp {μ : Measure Ω} (w : Lp ℂ 2 μ) :
    Integrable (fun x ↦ ‖(w : Ω → ℂ) x‖ ^ 2) μ :=
  ((Lp.memLp w).norm.integrable_mul (Lp.memLp w).norm).congr
    (Eventually.of_forall fun _ ↦ (sq _).symm)

private lemma condExp_norm_sq_eq_of_condExp_mul_conj {μ : Measure Ω}
    {u : Lp ℂ 2 μ} {S : Set Ω}
    (h : μ[fun x ↦ (u : Ω → ℂ) x * conj ((u : Ω → ℂ) x) | m] =ᵐ[μ] S.indicator (1 : Ω → ℂ)) :
    μ[fun x ↦ ‖(u : Ω → ℂ) x‖ ^ 2 | m] =ᵐ[μ] S.indicator (fun _ ↦ (1 : ℝ)) := by
  have hint : Integrable (fun x ↦ (u : Ω → ℂ) x * conj ((u : Ω → ℂ) x)) μ :=
    (Lp.memLp u).integrable_mul
      ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' (Lp.memLp u))
  have hre := Complex.reCLM.comp_condExp_comm (m := m) hint
  have hfun : (⇑Complex.reCLM ∘ fun x ↦ (u : Ω → ℂ) x * conj ((u : Ω → ℂ) x)) =
      fun x ↦ ‖(u : Ω → ℂ) x‖ ^ 2 := by
    ext x
    rw [Function.comp_apply, Complex.mul_conj', Complex.reCLM_apply, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [hfun] at hre
  filter_upwards [hre, h] with x hx1 hx2
  rw [← hx1]
  simp only [Function.comp_apply, hx2]
  by_cases hx : x ∈ S <;> simp [hx]

/-- Extract a nontrivial bounded Hermitian $(T \times T)$-invariant mean-zero kernel from the
failure of ergodicity of $(T \times T, \mu \times_m \mu)$. -/
private lemma exists_hermitian_kernel_of_not_ergodic [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω ≃ᵐ Ω}
    (hT : MeasurePreserving T μ μ) (hm : IsInvSubSigma m T)
    (hnot : ¬ Ergodic (Prod.map T T) (relProdMeasure μ hm.le)) :
    ∃ K : Ω × Ω → ℂ,
      AEStronglyMeasurable K (relProdMeasure μ hm.le) ∧
      (∀ᵐ p ∂relProdMeasure μ hm.le, ‖K p‖ ≤ 1) ∧
      ((fun p : Ω × Ω ↦ K p.swap) =ᵐ[relProdMeasure μ hm.le] fun p ↦ conj (K p)) ∧
      ((fun p : Ω × Ω ↦ K (Prod.map T T p)) =ᵐ[relProdMeasure μ hm.le] K) ∧
      (∫ p, K p ∂relProdMeasure μ hm.le = 0) ∧
      ¬ (K =ᵐ[relProdMeasure μ hm.le] 0) := by
  set μ₂ := relProdMeasure μ hm.le
  have hprob : IsProbabilityMeasure μ₂ := isProbabilityMeasure_relProdMeasure μ hm.le
  have hmp : MeasurePreserving (Prod.map T T) μ₂ μ₂ :=
    measurePreserving_prodMap_relProdMeasure μ hT hm
  have hswap : MeasurePreserving Prod.swap μ₂ μ₂ := measurePreserving_swap_relProdMeasure μ hm.le
  have hex : ∃ E : Set (Ω × Ω), MeasurableSet E ∧
      (Prod.map T T) ⁻¹' E = E ∧ μ₂ E ≠ 0 ∧ μ₂ Eᶜ ≠ 0 := by
    by_contra h
    push Not at h
    apply hnot
    refine Ergodic.of_preimage_eq hmp fun E hE hinv ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    by_cases h0 : μ₂ E = 0
    · exact Or.inl (ae_eq_empty.mpr h0)
    · exact Or.inr (ae_eq_univ.mpr (h E hE hinv h0))
  obtain ⟨E, hE_meas, hE_inv, hE_ne0, hEc_ne0⟩ := hex
  set c : ℝ := μ₂.real E
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [Measure.real_def, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr hE_ne0, measure_lt_top μ₂ E⟩
  have hc_lt_one : c < 1 := by
    have hsum : μ₂ E + μ₂ Eᶜ = 1 := by
      rw [measure_add_measure_compl hE_meas, measure_univ]
    have hlt : μ₂ E < 1 := by
      have hle : μ₂ E < μ₂ E + μ₂ Eᶜ := ENNReal.lt_add_right (measure_ne_top μ₂ E) hEc_ne0
      rwa [hsum] at hle
    exact (ENNReal.toReal_lt_toReal (measure_ne_top μ₂ E) ENNReal.one_ne_top).mpr hlt
  let K₀ : Ω × Ω → ℂ := fun p ↦ E.indicator (1 : Ω × Ω → ℂ) p - (c : ℂ)
  have hE_ind_meas : AEStronglyMeasurable (E.indicator (1 : Ω × Ω → ℂ)) μ₂ :=
    (stronglyMeasurable_const.indicator hE_meas).aestronglyMeasurable
  have hK₀_meas : AEStronglyMeasurable K₀ μ₂ := hE_ind_meas.sub aestronglyMeasurable_const
  have hK₀_bdd : ∀ p, ‖K₀ p‖ ≤ 1 := fun p ↦ by
    dsimp only [K₀]
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp, Pi.one_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    · rw [indicator_of_notMem hp, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hc_pos.le]
      exact hc_lt_one.le
  have hK₀_int : ∫ p, K₀ p ∂μ₂ = 0 := by
    have h1 : Integrable (E.indicator (1 : Ω × Ω → ℂ)) μ₂ :=
      (memLp_top_of_bound hE_ind_meas 1 (indicator_one_bdd E)).integrable le_top
    rw [integral_sub h1 (integrable_const _), integral_indicator hE_meas]
    simp [c]
  have hK₀_inv : ∀ p, K₀ (Prod.map T T p) = K₀ p := fun p ↦ by
    have hiff : Prod.map T T p ∈ E ↔ p ∈ E := by
      change p ∈ (Prod.map T T) ⁻¹' E ↔ p ∈ E; rw [hE_inv]
    dsimp only [K₀]
    by_cases h : p ∈ E
    · simp [indicator_of_mem (hiff.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt hiff.mp h), indicator_of_notMem h]
  have hK₀_ne : ¬ (K₀ =ᵐ[μ₂] 0) := fun h0 ↦ by
    have hne : ∀ p, K₀ p ≠ 0 := fun p hzero ↦ by
      dsimp only [K₀] at hzero
      by_cases hp : p ∈ E
      · rw [indicator_of_mem hp, Pi.one_apply, sub_eq_zero] at hzero
        have := congrArg Complex.re hzero
        simp only [Complex.one_re, Complex.ofReal_re] at this
        linarith
      · rw [indicator_of_notMem hp, zero_sub, neg_eq_zero] at hzero
        have := congrArg Complex.re hzero
        simp only [Complex.ofReal_re, Complex.zero_re] at this
        linarith
    have h0' : μ₂ Set.univ = 0 := ae_eq_empty.mp (h0.mono fun p hp ↦ False.elim (hne p hp))
    exact one_ne_zero (measure_univ (μ := μ₂) ▸ h0')
  let K₁ : Ω × Ω → ℂ := fun p ↦ (K₀ p + conj (K₀ p.swap)) / 2
  let K₂ : Ω × Ω → ℂ := fun p ↦ (K₀ p - conj (K₀ p.swap)) / (2 * Complex.I)
  have hK₀_swap_meas : AEStronglyMeasurable (fun p : Ω × Ω ↦ conj (K₀ p.swap)) μ₂ :=
    (RCLike.conjCLE (K := ℂ)).continuous.comp_aestronglyMeasurable
      (hK₀_meas.comp_measurePreserving hswap)
  have hK₀_swap_int : ∫ p, conj (K₀ p.swap) ∂μ₂ = 0 := by
    have h1 : ∫ p, conj (K₀ p.swap) ∂μ₂ = conj (∫ p, K₀ p.swap ∂μ₂) := by
      simpa [Function.comp_def] using
        ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integral_comp_comm
          ((memLp_top_of_bound (hK₀_meas.comp_measurePreserving hswap) 1
            (Eventually.of_forall fun p ↦ hK₀_bdd p.swap)).integrable le_top))
    rw [h1, hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding K₀, hK₀_int, map_zero]
  have hK₀_int' : Integrable K₀ μ₂ :=
    (memLp_top_of_bound hK₀_meas 1 (Eventually.of_forall hK₀_bdd)).integrable le_top
  have hK₀_swap_int' : Integrable (fun p : Ω × Ω ↦ conj (K₀ p.swap)) μ₂ :=
    (memLp_top_of_bound hK₀_swap_meas 1 (Eventually.of_forall fun p ↦ by
      rw [RCLike.norm_conj]; exact hK₀_bdd p.swap)).integrable le_top
  by_cases h1 : K₁ =ᵐ[μ₂] 0
  · refine ⟨K₂,
      (continuous_id.div_const (2 * Complex.I)).comp_aestronglyMeasurable
        (hK₀_meas.sub hK₀_swap_meas),
      Eventually.of_forall fun p ↦ ?_, Eventually.of_forall fun p ↦ ?_,
      Eventually.of_forall fun p ↦ ?_, ?_, fun h2 ↦ hK₀_ne ?_⟩
    · dsimp only [K₂]
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have hcb : ‖conj (K₀ p.swap)‖ ≤ 1 := by rw [RCLike.norm_conj]; exact hK₀_bdd p.swap
      have htri : ‖K₀ p - conj (K₀ p.swap)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [hK₀_bdd p, hcb])
      linarith
    · dsimp only [K₂]
      rw [Prod.swap_swap]
      conv_rhs => rw [map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_I, Complex.conj_conj]
      field_simp; ring
    · dsimp only [K₂]
      have hcomm : (Prod.map T T p).swap = Prod.map T T p.swap := rfl
      rw [hK₀_inv p, hcomm, hK₀_inv p.swap]
    · dsimp only [K₂]
      rw [integral_div, integral_sub hK₀_int' hK₀_swap_int', hK₀_int, hK₀_swap_int, sub_self,
        zero_div]
    · filter_upwards [h1, h2] with p hp1 hp2
      have hdecomp : K₀ p = K₁ p + Complex.I * K₂ p := by
        dsimp only [K₁, K₂]
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        field_simp; ring
      have hp1' : K₁ p = 0 := hp1
      have hp2' : K₂ p = 0 := hp2
      rw [hdecomp, hp1', hp2', mul_zero, add_zero]; rfl
  · refine ⟨K₁,
      (continuous_id.div_const (2 : ℂ)).comp_aestronglyMeasurable (hK₀_meas.add hK₀_swap_meas),
      Eventually.of_forall fun p ↦ ?_, Eventually.of_forall fun p ↦ ?_,
      Eventually.of_forall fun p ↦ ?_, ?_, h1⟩
    · dsimp only [K₁]
      rw [norm_div, Complex.norm_ofNat]
      have hcb : ‖conj (K₀ p.swap)‖ ≤ 1 := by rw [RCLike.norm_conj]; exact hK₀_bdd p.swap
      have htri : ‖K₀ p + conj (K₀ p.swap)‖ ≤ 2 :=
        (norm_add_le _ _).trans (by linarith [hK₀_bdd p, hcb])
      linarith
    · dsimp only [K₁]
      rw [Prod.swap_swap, map_div₀, map_add, map_ofNat, Complex.conj_conj, add_comm]
    · dsimp only [K₁]
      have hcomm : (Prod.map T T p).swap = Prod.map T T p.swap := rfl
      rw [hK₀_inv p, hcomm, hK₀_inv p.swap]
    · dsimp only [K₁]
      rw [integral_div, integral_add hK₀_int' hK₀_swap_int', hK₀_int, hK₀_swap_int, add_zero,
        zero_div]

/-- Relative orthonormality of rank `r` inside a closed submodule `ℳ` supported on an
`m`-measurable set `S` of positive measure. -/
private def HasRelONBOn {μ : Measure Ω} (ℳ : Submodule ℂ (Lp ℂ 2 μ)) (S : Set Ω) (r : ℕ) : Prop :=
  MeasurableSet[m] S ∧ 0 < μ S ∧
    ∃ φ : Fin r → Lp ℂ 2 μ, (∀ i, φ i ∈ ℳ) ∧
      ∀ i j : Fin r,
        μ[fun x ↦ (φ i : Ω → ℂ) x * conj ((φ j : Ω → ℂ) x) | m] =ᵐ[μ]
          if i = j then S.indicator (1 : Ω → ℂ) else 0

/-- Given a nonzero vector $w \in \mathcal{M}$, extract an `m`-measurable set $S$ of positive
measure and a bounded `m`-measurable scaling factor normalizing $w$ to relative norm $1_S$. -/
private lemma exists_relUnit_of_ne_zero {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {ℳ : Submodule ℂ (Lp ℂ 2 μ)}
    (hℳ_mul : ∀ {g : Ω → ℂ} {M : ℝ} (hM : 0 ≤ M) (hgm : StronglyMeasurable[m] g)
      (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) {u : Lp ℂ 2 μ}, u ∈ ℳ →
        mulLpOp hM (hgm.mono hm).aestronglyMeasurable hg_bdd u ∈ ℳ)
    {w : Lp ℂ 2 μ} (hw_mem : w ∈ ℳ) (hw_ne : w ≠ 0) :
    ∃ (S : Set Ω) (φ : Lp ℂ 2 μ),
      MeasurableSet[m] S ∧ 0 < μ S ∧ φ ∈ ℳ ∧
      (∃ (g : Ω → ℂ) (M : ℝ) (hM : 0 ≤ M) (hgm : StronglyMeasurable[m] g)
        (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M),
        φ = mulLpOp hM (hgm.mono hm).aestronglyMeasurable hg_bdd w) ∧
      μ[fun x ↦ (φ : Ω → ℂ) x * conj ((φ : Ω → ℂ) x) | m] =ᵐ[μ] S.indicator (1 : Ω → ℂ) := by
  set q : Ω → ℝ := μ[fun x ↦ ‖(w : Ω → ℂ) x‖ ^ 2 | m]
  have hq_sm : StronglyMeasurable[m] q := stronglyMeasurable_condExp
  have hq_nonneg : 0 ≤ᵐ[μ] q := condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hq_int : ∫ x, q x ∂μ = ‖w‖ ^ 2 := by
    rw [integral_condExp hm, ← norm_sq_L2_eq_integral w]
  have hS0_pos : 0 < μ {x | 0 < q x} := by
    by_contra hle
    have h0 : μ {x | 0 < q x} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hle)
    have hq0 : q =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      have hle0 : ∀ᵐ x ∂μ, q x ≤ 0 := by rw [ae_iff]; simpa [not_le] using h0
      filter_upwards [hq_nonneg, hle0] with x hx1 hx2
      exact le_antisymm hx2 hx1
    have hnorm0 : ‖w‖ ^ 2 = 0 := by rw [← hq_int, integral_congr_ae hq0, integral_zero]
    exact hw_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  have hunion : {x | 0 < q x} = ⋃ n : ℕ, {x | ((n + 1 : ℝ)⁻¹) < q x} := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      have hx' : 0 < q x := hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx'
      exact ⟨n, by simpa [one_div] using hn⟩
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < ((n + 1 : ℝ)⁻¹) := by positivity
      exact lt_trans hpos hn
  have hex_n : ∃ n : ℕ, 0 < μ {x | ((n + 1 : ℝ)⁻¹) < q x} := by
    by_contra hall
    push Not at hall
    have h0 : μ {x | 0 < q x} = 0 := by
      rw [hunion]
      exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n)
    exact hS0_pos.ne' h0
  obtain ⟨n, hS_pos⟩ := hex_n
  set ε : ℝ := ((n + 1 : ℝ)⁻¹)
  have hε_pos : 0 < ε := by positivity
  set S : Set Ω := {x | ε < q x}
  have hS_m : MeasurableSet[m] S := measurableSet_lt measurable_const hq_sm.measurable
  let g : Ω → ℂ := S.indicator (fun x ↦ (((Real.sqrt (q x))⁻¹ : ℝ) : ℂ))
  have hg_sm : StronglyMeasurable[m] g := by
    have h1 : Measurable[m] (fun x ↦ (Real.sqrt (q x))⁻¹) := (hq_sm.measurable.sqrt).inv
    exact (Complex.ofRealCLM.continuous.comp_stronglyMeasurable
      h1.stronglyMeasurable).indicator hS_m
  set M : ℝ := (Real.sqrt ε)⁻¹
  have hM : 0 ≤ M := by positivity
  have hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M := Eventually.of_forall fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos.mpr hε_pos) (Real.sqrt_le_sqrt hx.le)
    · rw [indicator_of_notMem hx, norm_zero]; exact hM
  set φ : Lp ℂ 2 μ := mulLpOp hM (hg_sm.mono hm).aestronglyMeasurable hg_bdd w
  refine ⟨S, φ, hS_m, hS_pos, hℳ_mul hM hg_sm hg_bdd hw_mem, ⟨g, M, hM, hg_sm, hg_bdd, rfl⟩, ?_⟩
  have hprod_ae : (fun x ↦ (φ : Ω → ℂ) x * conj ((φ : Ω → ℂ) x)) =ᵐ[μ]
      fun x ↦ (g x * conj (g x)) * ((w : Ω → ℂ) x * conj ((w : Ω → ℂ) x)) := by
    filter_upwards [coeFn_mulLpOp hM (hg_sm.mono hm).aestronglyMeasurable hg_bdd w] with x hx
    rw [hx, map_mul]; ring
  have hgg_sm : StronglyMeasurable[m] (fun x ↦ g x * conj (g x)) :=
    hg_sm.mul ((RCLike.conjCLE (K := ℂ)).continuous.comp_stronglyMeasurable hg_sm)
  have hww_int : Integrable (fun x ↦ (w : Ω → ℂ) x * conj ((w : Ω → ℂ) x)) μ :=
    (Lp.memLp w).integrable_mul
      ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' (Lp.memLp w))
  have hprod_int : Integrable
      (fun x ↦ (g x * conj (g x)) * ((w : Ω → ℂ) x * conj ((w : Ω → ℂ) x))) μ := by
    have htop : MemLp (fun x ↦ g x * conj (g x)) ∞ μ :=
      memLp_top_of_bound (hgg_sm.mono hm).aestronglyMeasurable (M * M)
        (hg_bdd.mono fun x hx ↦ by
          rw [norm_mul, RCLike.norm_conj]
          exact mul_le_mul hx hx (norm_nonneg _) hM)
    exact (hww_int.mul_of_top_left htop).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hce_ww : μ[fun x ↦ (w : Ω → ℂ) x * conj ((w : Ω → ℂ) x) | m] =ᵐ[μ]
      fun x ↦ (q x : ℂ) := by
    have hcomm := Complex.ofRealCLM.comp_condExp_comm (m := m) (integrable_norm_sq_lp w)
    have hfun : (⇑Complex.ofRealCLM ∘ fun x ↦ ‖(w : Ω → ℂ) x‖ ^ 2) =
        fun x ↦ (w : Ω → ℂ) x * conj ((w : Ω → ℂ) x) := by
      ext x
      rw [Function.comp_apply, Complex.ofRealCLM_apply, Complex.mul_conj', Complex.ofReal_pow]
    rw [hfun] at hcomm
    exact hcomm.symm
  refine (condExp_congr_ae hprod_ae).trans ?_
  refine (condExp_mul_complex_left hgg_sm hprod_int hww_int).trans ?_
  filter_upwards [hce_ww] with x hx
  rw [hx]
  dsimp only [g]
  by_cases hxS : x ∈ S
  · have hq_pos : 0 < q x := hε_pos.trans hxS
    rw [indicator_of_mem hxS, indicator_of_mem hxS, Pi.one_apply, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hq_pos.le,
      inv_mul_cancel₀ hq_pos.ne', Complex.ofReal_one]
  · simp [indicator_of_notMem hxS]

/-- Pointwise a.e. bound for vectors in the spectral cut-off submodule with relative norm
$\le 1$. -/
private lemma ae_norm_le_of_spectral_cutoff [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1)
    {R_op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hR_comm : ∀ {g : Ω → ℂ} {M : ℝ} (hM : 0 ≤ M) (hgm : StronglyMeasurable[m] g)
      (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M),
      Commute R_op (mulLpOp hM (hgm.mono hm).aestronglyMeasurable hg_bdd))
    {v : Lp ℂ 2 μ}
    (hv_eq : v = relKernelOp μ hm hK_meas hK_bdd
      (relKernelOp μ hm hK_meas hK_bdd (R_op v)))
    (hv_norm : μ[fun x ↦ ‖(v : Ω → ℂ) x‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ (1 : ℝ)) :
    ∀ᵐ x ∂μ, ‖(v : Ω → ℂ) x‖ ≤ (1 + ‖R_op‖ ^ 2) / 2 := by
  set A := relKernelOp μ hm hK_meas hK_bdd
  set C₀ : ℝ := (1 + ‖R_op‖ ^ 2) / 2
  have hRv_sq_le : μ[fun x ↦ ‖(R_op v : Ω → ℂ) x‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ ‖R_op‖ ^ 2 := by
    set qR : Ω → ℝ := μ[fun x ↦ ‖(R_op v : Ω → ℂ) x‖ ^ 2 | m]
    set E : Set Ω := {x | ‖R_op‖ ^ 2 < qR x}
    have hE_m : MeasurableSet[m] E :=
      measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
    have hE_sm : StronglyMeasurable[m] (E.indicator (1 : Ω → ℂ)) :=
      stronglyMeasurable_const.indicator hE_m
    have hE_aesm : AEStronglyMeasurable (E.indicator (1 : Ω → ℂ)) μ :=
      (hE_sm.mono hm).aestronglyMeasurable
    set ME := mulLpOp zero_le_one hE_aesm (indicator_one_bdd E)
    have hME_norm_sq : ∀ w : Lp ℂ 2 μ, ‖ME w‖ ^ 2 = ∫ x in E, ‖(w : Ω → ℂ) x‖ ^ 2 ∂μ := fun w ↦ by
      rw [norm_sq_L2_eq_integral (ME w), ← integral_indicator (hm E hE_m)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_mulLpOp zero_le_one hE_aesm (indicator_one_bdd E) w] with x hx
      rw [hx]
      by_cases hxE : x ∈ E <;> simp [hxE]
    have hcomm := congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ L v)
      (hR_comm zero_le_one hE_sm (indicator_one_bdd E)).eq
    change R_op (ME v) = ME (R_op v) at hcomm
    have hnorm_ineq : ‖ME (R_op v)‖ ^ 2 ≤ ‖R_op‖ ^ 2 * ‖ME v‖ ^ 2 := by
      rw [← hcomm, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (R_op.le_opNorm (ME v)) 2
    have hLHS : ‖ME (R_op v)‖ ^ 2 = ∫ x in E, qR x ∂μ := by
      rw [hME_norm_sq, ← setIntegral_condExp hm (integrable_norm_sq_lp (R_op v)) hE_m]
    have hRHS : ‖ME v‖ ^ 2 ≤ μ.real E := by
      rw [hME_norm_sq, ← setIntegral_condExp hm (integrable_norm_sq_lp v) hE_m]
      calc ∫ x in E, μ[fun y ↦ ‖(v : Ω → ℂ) y‖ ^ 2 | m] x ∂μ
          ≤ ∫ _ in E, (1 : ℝ) ∂μ :=
            setIntegral_mono_ae_restrict integrable_condExp.integrableOn integrableOn_const
              (ae_restrict_of_ae hv_norm)
        _ = μ.real E := by simp
    have hdiff_le : ∫ x in E, (qR x - ‖R_op‖ ^ 2) ∂μ ≤ 0 := by
      rw [integral_sub integrable_condExp.integrableOn integrableOn_const, setIntegral_const,
        smul_eq_mul, mul_comm (μ.real E)]
      have h1 : ∫ x in E, qR x ∂μ ≤ ‖R_op‖ ^ 2 * μ.real E :=
        hLHS ▸ hnorm_ineq.trans (mul_le_mul_of_nonneg_left hRHS (sq_nonneg _))
      linarith
    have hdiff_nonneg : ∀ᵐ x ∂μ.restrict E, 0 ≤ qR x - ‖R_op‖ ^ 2 :=
      (ae_restrict_iff' (hm E hE_m)).mpr (Eventually.of_forall fun x hx ↦ sub_nonneg.mpr hx.le)
    have hdiff_zero : (fun x ↦ qR x - ‖R_op‖ ^ 2) =ᵐ[μ.restrict E] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg
        (integrable_condExp.integrableOn.sub integrableOn_const)).mp
        (le_antisymm hdiff_le (integral_nonneg_of_ae hdiff_nonneg))
    have hE_zero : μ E = 0 := by
      have hcontra : ∀ᵐ x ∂μ.restrict E, False := by
        filter_upwards [hdiff_zero, ae_restrict_mem (hm E hE_m)] with x hx0 hxE
        have hlt : ‖R_op‖ ^ 2 < qR x := hxE
        have heq : qR x - ‖R_op‖ ^ 2 = 0 := hx0
        linarith
      have h0 : μ.restrict E Set.univ = 0 :=
        ae_eq_empty.mp (hcontra.mono fun _ hf ↦ False.elim hf)
      simpa using h0
    rw [EventuallyLE, ae_iff]
    simpa [E, not_le] using hE_zero
  have hARv_le : ∀ᵐ x ∂μ, ‖(A (R_op v) : Ω → ℂ) x‖ ≤ C₀ := by
    have h1 := ae_norm_relKernelOp_le_condExp μ hm hK_meas hK_bdd (R_op v)
    have hsq_int := integrable_norm_sq_lp (R_op v)
    have h2 : μ[fun x ↦ ‖(R_op v : Ω → ℂ) x‖ | m] ≤ᵐ[μ]
        μ[fun x ↦ (1 + ‖(R_op v : Ω → ℂ) x‖ ^ 2) / 2 | m] :=
      condExp_mono (m := m) ((Lp.memLp (R_op v)).norm.integrable one_le_two)
        (((integrable_const (1 : ℝ)).add hsq_int).div_const 2)
        (Eventually.of_forall fun x ↦ by nlinarith [sq_nonneg (‖(R_op v : Ω → ℂ) x‖ - 1)])
    have h3 : μ[fun x ↦ (1 + ‖(R_op v : Ω → ℂ) x‖ ^ 2) / 2 | m] =ᵐ[μ]
        fun x ↦ (1 + μ[fun y ↦ ‖(R_op v : Ω → ℂ) y‖ ^ 2 | m] x) / 2 := by
      have hdiv : (fun x ↦ (1 + ‖(R_op v : Ω → ℂ) x‖ ^ 2) / 2) =
          fun x ↦ (2⁻¹ : ℝ) • ((1 : ℝ) + ‖(R_op v : Ω → ℂ) x‖ ^ 2) := by
        ext x; simp [div_eq_inv_mul]
      rw [hdiv]
      refine (condExp_smul (2⁻¹ : ℝ) _ m).trans ?_
      have hadd : μ[fun x ↦ (1 : ℝ) + ‖(R_op v : Ω → ℂ) x‖ ^ 2 | m] =ᵐ[μ]
          fun x ↦ μ[fun _ ↦ (1 : ℝ) | m] x + μ[fun y ↦ ‖(R_op v : Ω → ℂ) y‖ ^ 2 | m] x :=
        condExp_add (integrable_const (1 : ℝ)) hsq_int m
      filter_upwards [hadd] with x ha
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [ha, condExp_const hm (1 : ℝ)]; ring
    filter_upwards [h1, h2, h3, hRv_sq_le] with x hx1 hx2 hx3 hx4
    calc ‖(A (R_op v) : Ω → ℂ) x‖
        ≤ μ[fun y ↦ ‖(R_op v : Ω → ℂ) y‖ | m] x := hx1
      _ ≤ (1 + μ[fun y ↦ ‖(R_op v : Ω → ℂ) y‖ ^ 2 | m] x) / 2 := hx2.trans_eq hx3
      _ ≤ C₀ := by dsimp only [C₀]; linarith
  have hAARv_le : ∀ᵐ x ∂μ, ‖(A (A (R_op v)) : Ω → ℂ) x‖ ≤ C₀ := by
    have h1 := ae_norm_relKernelOp_le_condExp μ hm hK_meas hK_bdd (A (R_op v))
    have h2 : μ[fun x ↦ ‖(A (R_op v) : Ω → ℂ) x‖ | m] ≤ᵐ[μ] μ[fun _ ↦ C₀ | m] :=
      condExp_mono (m := m) ((Lp.memLp (A (R_op v))).norm.integrable one_le_two)
        (integrable_const C₀) hARv_le
    filter_upwards [h1, h2] with x hx1 hx2
    have h3 : μ[fun _ ↦ C₀ | m] x = C₀ := congrFun (condExp_const hm C₀) x
    exact (hx1.trans hx2).trans_eq h3
  rw [hv_eq]
  exact hAARv_le

/-- Ergodic spreading of a bounded relative orthonormal basis on a positive-measure `m`-measurable
set `S` to a globally bounded, globally `m`-orthonormal basis inside a closed `T`- and
$L^\infty(m)$-invariant submodule `ℳ`. -/
private lemma spread_relONB_to_univ {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω ≃ᵐ Ω} (hT : Ergodic T μ) (hm : IsInvSubSigma m T)
    {ℳ : Submodule ℂ (Lp ℂ 2 μ)} (hℳ_closed : IsClosed (ℳ : Set (Lp ℂ 2 μ)))
    (hℳ_T : ∀ {u : Lp ℂ 2 μ}, u ∈ ℳ →
      (Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT.toMeasurePreserving) u ∈ ℳ)
    (hℳ_mul : ∀ {g : Ω → ℂ} {M : ℝ} (hM : 0 ≤ M) (hgm : StronglyMeasurable[m] g)
      (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) {u : Lp ℂ 2 μ}, u ∈ ℳ →
        mulLpOp hM (hgm.mono hm.le).aestronglyMeasurable hg_bdd u ∈ ℳ)
    {S : Set Ω} (hS_m : MeasurableSet[m] S) (hS_pos : 0 < μ S)
    {d : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {φ : Fin d → Lp ℂ 2 μ} (hφ_mem : ∀ i, φ i ∈ ℳ)
    (hφ_bdd : ∀ i, ∀ᵐ x ∂μ, ‖(φ i : Ω → ℂ) x‖ ≤ C₀)
    (hφ_orth : ∀ i j : Fin d,
      μ[fun x ↦ (φ i : Ω → ℂ) x * conj ((φ j : Ω → ℂ) x) | m] =ᵐ[μ]
        if i = j then S.indicator (1 : Ω → ℂ) else 0) :
    ∃ (ψ_fn : Fin d → Ω → ℂ) (ψ : Fin d → Lp ℂ 2 μ),
      (∀ i, Measurable (ψ_fn i)) ∧
      (∀ i x, ‖ψ_fn i x‖ ≤ C₀) ∧
      (∀ i, (ψ i : Ω → ℂ) =ᵐ[μ] ψ_fn i) ∧
      (∀ i, ψ i ∈ ℳ) ∧
      (∀ i j : Fin d,
        μ[fun x ↦ ψ_fn i x * conj (ψ_fn j x) | m] =ᵐ[μ]
          if i = j then (fun _ ↦ (1 : ℂ)) else 0) := by
  let φ_rep : Fin d → Ω → ℂ := fun i ↦
    let f0 := (Lp.aestronglyMeasurable (φ i)).mk (φ i)
    {x | ‖f0 x‖ ≤ C₀}.indicator f0
  have hφ_rep_sm : ∀ i, StronglyMeasurable (φ_rep i) := fun i ↦ by
    have hsm0 : StronglyMeasurable ((Lp.aestronglyMeasurable (φ i)).mk (φ i)) :=
      (Lp.aestronglyMeasurable (φ i)).stronglyMeasurable_mk
    exact hsm0.indicator (measurableSet_le hsm0.norm.measurable measurable_const)
  have hφ_rep_bdd : ∀ i x, ‖φ_rep i x‖ ≤ C₀ := fun i x ↦ by
    dsimp only [φ_rep]
    by_cases hx : ‖(Lp.aestronglyMeasurable (φ i)).mk (φ i) x‖ ≤ C₀
    · rw [indicator_of_mem hx]; exact hx
    · rw [indicator_of_notMem hx, norm_zero]; exact hC₀
  have hφ_rep_ae : ∀ i, (φ i : Ω → ℂ) =ᵐ[μ] φ_rep i := fun i ↦ by
    filter_upwards [(Lp.aestronglyMeasurable (φ i)).ae_eq_mk, hφ_bdd i] with x hmk hle
    dsimp only [φ_rep]
    have hx : ‖(Lp.aestronglyMeasurable (φ i)).mk (φ i) x‖ ≤ C₀ := hmk ▸ hle
    rw [indicator_of_mem hx, hmk]
  let E : ℕ → Set Ω := disjointed fun n : ℕ ↦ (T^[n]) ⁻¹' S
  have hE_m : ∀ n, MeasurableSet[m] (E n) := fun n ↦
    MeasurableSet.disjointed (fun k ↦ hm.measurable_iterate k hS_m) n
  have hE_disj : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed _
  have hE_sub : ∀ n, E n ⊆ (T^[n]) ⁻¹' S := disjointed_subset _
  have hE_univ : (⋃ n, E n) =ᵐ[μ] Set.univ := by
    rw [iUnion_disjointed]
    set U : Set Ω := ⋃ n : ℕ, (T^[n]) ⁻¹' S
    have hU_meas : MeasurableSet U :=
      MeasurableSet.iUnion fun n ↦ hm.le _ (hm.measurable_iterate n hS_m)
    have hTU : T ⁻¹' U ⊆ U := fun x hx ↦ by
      simp only [U, mem_preimage, mem_iUnion] at hx ⊢
      obtain ⟨n, hn⟩ := hx
      exact ⟨n + 1, by simpa [Function.iterate_succ_apply] using hn⟩
    rcases hT.ae_empty_or_univ_of_preimage_ae_le hU_meas.nullMeasurableSet
      (Eventually.of_forall fun _ hx ↦ hTU hx) with h0 | huniv
    · exfalso
      exact hS_pos.ne' (measure_mono_null (subset_iUnion (fun n : ℕ ↦ (T^[n]) ⁻¹' S) 0)
        (ae_eq_empty.mp h0))
    · exact huniv
  let ψ_fn : Fin d → Ω → ℂ := fun i x ↦ ∑' n : ℕ, (E n).indicator (fun y ↦ φ_rep i (T^[n] y)) x
  have hψ_on_E : ∀ i n x, x ∈ E n → ψ_fn i x = φ_rep i (T^[n] x) := fun i n x hx ↦ by
    dsimp only [ψ_fn]
    rw [tsum_eq_single n]
    · exact indicator_of_mem hx _
    · intro k hkn
      exact indicator_of_notMem (Set.disjoint_left.mp (hE_disj hkn.symm) hx) _
  have hψ_off_E : ∀ i x, x ∉ ⋃ n, E n → ψ_fn i x = 0 := fun i x hx ↦ by
    dsimp only [ψ_fn]
    have h0 : ∀ n, (E n).indicator (fun y ↦ φ_rep i (T^[n] y)) x = 0 := fun n ↦
      indicator_of_notMem (fun hxn ↦ hx (mem_iUnion.mpr ⟨n, hxn⟩)) _
    simp_rw [h0]
    exact tsum_zero
  have hψ_bdd : ∀ i x, ‖ψ_fn i x‖ ≤ C₀ := fun i x ↦ by
    by_cases hx : x ∈ ⋃ n, E n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      rw [hψ_on_E i n x hn]; exact hφ_rep_bdd i _
    · rw [hψ_off_E i x hx, norm_zero]; exact hC₀
  let F : Fin d → ℕ → Ω → ℂ := fun i N x ↦
    ∑ n ∈ Finset.range N, (E n).indicator (fun y ↦ φ_rep i (T^[n] y)) x
  have hF_tendsto : ∀ i x, Tendsto (fun N ↦ F i N x) atTop (nhds (ψ_fn i x)) := fun i x ↦ by
    by_cases hx : x ∈ ⋃ n, E n
    · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx
      rw [hψ_on_E i n₀ x hn₀]
      refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN ↦ ?_
      dsimp only [F]
      rw [Finset.sum_eq_single n₀]
      · exact indicator_of_mem hn₀ _
      · intro k _ hkn
        exact indicator_of_notMem (Set.disjoint_left.mp (hE_disj hkn.symm) hn₀) _
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_of_succ_le hN)) hnot
    · rw [hψ_off_E i x hx]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      exact Finset.sum_eq_zero fun n _ ↦
        indicator_of_notMem (fun hxn ↦ hx (mem_iUnion.mpr ⟨n, hxn⟩)) _
  have hF_sm : ∀ i N, StronglyMeasurable (F i N) := fun i N ↦ by
    have h := Finset.stronglyMeasurable_sum (Finset.range N) fun n _ ↦
      ((hφ_rep_sm i).comp_measurable (T.measurable.iterate n)).indicator (hm.le _ (hE_m n))
    rwa [show (∑ n ∈ Finset.range N, (E n).indicator (φ_rep i ∘ T^[n])) = F i N by
      ext x; simp [F, Function.comp_def]] at h
  have hψ_sm : ∀ i, StronglyMeasurable (ψ_fn i) := fun i ↦
    stronglyMeasurable_of_tendsto atTop (hF_sm i) (tendsto_pi_nhds.mpr (hF_tendsto i))
  have hψ_lp : ∀ i, MemLp (ψ_fn i) 2 μ := fun i ↦
    MemLp.of_bound (hψ_sm i).aestronglyMeasurable C₀ (Eventually.of_forall (hψ_bdd i))
  let ψ : Fin d → Lp ℂ 2 μ := fun i ↦ (hψ_lp i).toLp (ψ_fn i)
  have hψ_mem : ∀ i, ψ i ∈ ℳ := fun i ↦ by
    set U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
      Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT.toMeasurePreserving
    have hUn_mem : ∀ n, U^[n] (φ i) ∈ ℳ := fun n ↦ by
      induction n with
      | zero => exact hφ_mem i
      | succ k ih => simpa [Function.iterate_succ_apply'] using hℳ_T ih
    have hUn_ae : ∀ n, ((U^[n] (φ i) : Lp ℂ 2 μ) : Ω → ℂ) =ᵐ[μ] fun x ↦ φ_rep i (T^[n] x) := by
      intro n
      induction n with
      | zero => simpa using hφ_rep_ae i
      | succ k ih =>
        have hstep : ((U (U^[k] (φ i)) : Lp ℂ 2 μ) : Ω → ℂ) =ᵐ[μ]
            fun x ↦ ((U^[k] (φ i) : Lp ℂ 2 μ) : Ω → ℂ) (T x) :=
          Lp.coeFn_compMeasurePreserving (U^[k] (φ i)) hT.toMeasurePreserving
        have hcomp := hT.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp ih
        rw [Function.iterate_succ_apply' U k (φ i)]
        filter_upwards [hstep, hcomp] with x hx1 hx2
        rw [hx1]
        simpa [Function.comp_apply, Function.iterate_succ_apply] using hx2
    have hEn_sm : ∀ n, StronglyMeasurable[m] ((E n).indicator (1 : Ω → ℂ)) := fun n ↦
      stronglyMeasurable_const.indicator (hE_m n)
    let P : ℕ → Lp ℂ 2 μ := fun N ↦
      ∑ n ∈ Finset.range N, mulLpOp zero_le_one
        ((hEn_sm n).mono hm.le).aestronglyMeasurable (indicator_one_bdd (E n)) (U^[n] (φ i))
    have hP_mem : ∀ N, P N ∈ ℳ := fun N ↦
      Submodule.sum_mem ℳ fun n _ ↦
        hℳ_mul zero_le_one (hEn_sm n) (indicator_one_bdd (E n)) (hUn_mem n)
    have hP_ae : ∀ N, (P N : Ω → ℂ) =ᵐ[μ] F i N := fun N ↦ by
      have hterm_ae : ∀ n ∈ Finset.range N,
          ((mulLpOp zero_le_one ((hEn_sm n).mono hm.le).aestronglyMeasurable
            (indicator_one_bdd (E n)) (U^[n] (φ i)) : Lp ℂ 2 μ) : Ω → ℂ) =ᵐ[μ]
            (E n).indicator (fun y ↦ φ_rep i (T^[n] y)) := fun n _ ↦ by
        filter_upwards [coeFn_mulLpOp zero_le_one ((hEn_sm n).mono hm.le).aestronglyMeasurable
          (indicator_one_bdd (E n)) (U^[n] (φ i)), hUn_ae n] with x hx1 hx2
        rw [hx1, hx2]
        by_cases hx : x ∈ E n <;> simp [hx]
      filter_upwards [coeFn_finsetSum_lp (Finset.range N) _,
        (ae_ball_iff (Finset.countable_toSet _)).mpr hterm_ae] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun n hn ↦ hx2 n hn
    have hF_bdd : ∀ N x, ‖F i N x‖ ≤ C₀ := fun N x ↦ by
      by_cases hx : ∃ n ∈ Finset.range N, x ∈ E n
      · obtain ⟨n₀, hn₀_mem, hxE⟩ := hx
        dsimp only [F]
        rw [Finset.sum_eq_single n₀]
        · rw [indicator_of_mem hxE]; exact hφ_rep_bdd i _
        · intro k _ hkn
          exact indicator_of_notMem (Set.disjoint_left.mp (hE_disj hkn.symm) hxE) _
        · intro hnot; exact absurd hn₀_mem hnot
      · push Not at hx
        dsimp only [F]
        rw [Finset.sum_eq_zero fun n hn ↦ indicator_of_notMem (hx n hn) _, norm_zero]
        exact hC₀
    have hP_tendsto : Tendsto P atTop (nhds (ψ i)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hdom : Tendsto (fun N ↦ ∫ x, ‖F i N x - ψ_fn i x‖ ^ 2 ∂μ) atTop (nhds 0) := by
        have hzero : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂μ := by simp
        rw [hzero]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * C₀) ^ 2)
          (fun N ↦ (((hF_sm i N).sub (hψ_sm i)).norm.pow 2).aestronglyMeasurable)
          (integrable_const _) (fun N ↦ Eventually.of_forall fun x ↦ ?_)
          (Eventually.of_forall fun x ↦ ?_)
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hle : ‖F i N x - ψ_fn i x‖ ≤ 2 * C₀ :=
            (norm_sub_le _ _).trans (by linarith [hF_bdd N x, hψ_bdd i x])
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        · simpa using (((hF_tendsto i x).sub_const (ψ_fn i x)).norm.pow 2)
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hdom) (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hsq_eq : ‖P N - ψ i‖ ^ 2 = ∫ x, ‖F i N x - ψ_fn i x‖ ^ 2 ∂μ := by
        rw [norm_sq_L2_eq_integral (P N - ψ i)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (P N) (ψ i), hP_ae N, (hψ_lp i).coeFn_toLp] with x hsub hP hψ
        rw [hsub, Pi.sub_apply, hP, hψ]
      have hlt : ‖P N - ψ i‖ ^ 2 < ε ^ 2 := by
        rw [hsq_eq]
        have hd := hN₀ N hN
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hd
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (P N - ψ i)]
    exact hℳ_closed.mem_of_tendsto hP_tendsto (Eventually.of_forall hP_mem)
  have hψ_orth : ∀ i j : Fin d,
      μ[fun x ↦ ψ_fn i x * conj (ψ_fn j x) | m] =ᵐ[μ]
        if i = j then (fun _ ↦ (1 : ℂ)) else 0 := fun i j ↦ by
    have hψ_prod_int : Integrable (fun x ↦ ψ_fn i x * conj (ψ_fn j x)) μ :=
      (hψ_lp i).integrable_mul
        ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' (hψ_lp j))
    have hstep : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ E n →
        μ[fun y ↦ ψ_fn i y * conj (ψ_fn j y) | m] x = if i = j then 1 else 0 := fun n ↦ by
      have hEn_sm : StronglyMeasurable[m] ((E n).indicator (1 : Ω → ℂ)) :=
        stronglyMeasurable_const.indicator (hE_m n)
      have hEn_top : MemLp ((E n).indicator (1 : Ω → ℂ)) ∞ μ :=
        memLp_top_of_bound (hEn_sm.mono hm.le).aestronglyMeasurable 1 (indicator_one_bdd (E n))
      have hφ_prod_int : Integrable (fun x ↦ φ_rep i x * conj (φ_rep j x)) μ :=
        (MemLp.of_bound
          ((hφ_rep_sm i).mul ((RCLike.conjCLE (K := ℂ)).continuous.comp_stronglyMeasurable
            (hφ_rep_sm j))).aestronglyMeasurable (C₀ * C₀)
          (Eventually.of_forall fun x ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [norm_mul, RCLike.conjCLE_apply, RCLike.norm_conj]
            exact mul_le_mul (hφ_rep_bdd i _) (hφ_rep_bdd j _) (norm_nonneg _) hC₀)).integrable
          one_le_two
      have hcomp_prod_int : Integrable (fun x ↦ φ_rep i (T^[n] x) * conj (φ_rep j (T^[n] x))) μ :=
        (hT.toMeasurePreserving.iterate n).integrable_comp_of_integrable hφ_prod_int
      have hmul_eq : (fun x ↦ (E n).indicator (1 : Ω → ℂ) x * (ψ_fn i x * conj (ψ_fn j x))) =
          fun x ↦
            (E n).indicator (1 : Ω → ℂ) x * (φ_rep i (T^[n] x) * conj (φ_rep j (T^[n] x))) := by
        ext x
        by_cases hx : x ∈ E n
        · rw [indicator_of_mem hx, hψ_on_E i n x hx, hψ_on_E j n x hx]
        · simp [indicator_of_notMem hx]
      have hL := condExp_mul_complex_left hEn_sm
        ((hψ_prod_int.mul_of_top_left hEn_top).congr (Eventually.of_forall fun _ ↦ mul_comm _ _))
        hψ_prod_int
      have hR := condExp_mul_complex_left hEn_sm
        ((hcomp_prod_int.mul_of_top_left hEn_top).congr (Eventually.of_forall fun _ ↦ mul_comm _ _))
        hcomp_prod_int
      have hφ_ce : μ[fun x ↦ φ_rep i x * conj (φ_rep j x) | m] =ᵐ[μ]
          if i = j then S.indicator (1 : Ω → ℂ) else 0 :=
        (condExp_congr_ae (by
          filter_upwards [hφ_rep_ae i, hφ_rep_ae j] with x h1 h2; rw [h1, h2])).trans (hφ_orth i j)
      filter_upwards [hL, hR, condExp_comp_iterate_ae_eq hT.toMeasurePreserving hm hφ_prod_int n,
        (hT.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae_eq_comp hφ_ce]
        with x hxL hxR hxit hxφ hxE
      have h1 : (E n).indicator (1 : Ω → ℂ) x * μ[fun y ↦ ψ_fn i y * conj (ψ_fn j y) | m] x =
          (E n).indicator (1 : Ω → ℂ) x *
            μ[fun y ↦ φ_rep i (T^[n] y) * conj (φ_rep j (T^[n] y)) | m] x := by
        rw [← hxL, hmul_eq, hxR]
      rw [indicator_of_mem hxE, Pi.one_apply, one_mul, one_mul] at h1
      rw [h1, ← hxit]
      have h3 : μ[fun y ↦ φ_rep i y * conj (φ_rep j y) | m] (T^[n] x) =
          (if i = j then S.indicator (1 : Ω → ℂ) else 0) (T^[n] x) := hxφ
      rw [h3]
      by_cases hij : i = j
      · have hS : T^[n] x ∈ S := hE_sub n hxE
        simp [hij, indicator_of_mem hS]
      · simp [hij]
    have hmem_univ : ∀ᵐ x ∂μ, x ∈ ⋃ n, E n := by
      filter_upwards [hE_univ] with x hx
      exact hx.mpr (mem_univ x)
    filter_upwards [ae_all_iff.mpr hstep, hmem_univ] with x hxall hxU
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxU
    by_cases hij : i = j <;> simpa [hij] using hxall n hn
  exact ⟨ψ_fn, ψ, fun i ↦ (hψ_sm i).measurable, hψ_bdd, fun i ↦ (hψ_lp i).coeFn_toLp,
    hψ_mem, hψ_orth⟩

/-- Spanning of a maximal global relative orthonormal basis: every $u \in \mathcal{M}$ expands
almost everywhere as $\sum_j \mathbb{E}[u \overline{\psi_j} \mid m]\, \psi_j$. -/
private lemma ae_eq_sum_condExp_mul_of_maximal_relONB {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {ℳ : Submodule ℂ (Lp ℂ 2 μ)}
    (hℳ_mul : ∀ {g : Ω → ℂ} {M : ℝ} (hM : 0 ≤ M) (hgm : StronglyMeasurable[m] g)
      (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) {u : Lp ℂ 2 μ}, u ∈ ℳ →
        mulLpOp hM (hgm.mono hm).aestronglyMeasurable hg_bdd u ∈ ℳ)
    {d : ℕ} (hmax : ∀ S' : Set Ω, ¬ HasRelONBOn (m := m) ℳ S' (d + 1))
    {ψ_fn : Fin d → Ω → ℂ} {ψ : Fin d → Lp ℂ 2 μ}
    (hψ_ae : ∀ i, (ψ i : Ω → ℂ) =ᵐ[μ] ψ_fn i)
    (hψ_mem : ∀ i, ψ i ∈ ℳ)
    (hψ_orth : ∀ i j : Fin d,
      μ[fun x ↦ ψ_fn i x * conj (ψ_fn j x) | m] =ᵐ[μ]
        if i = j then (fun _ ↦ (1 : ℂ)) else 0)
    {u : Lp ℂ 2 μ} (hu_mem : u ∈ ℳ) :
    (u : Ω → ℂ) =ᵐ[μ] fun x ↦
      ∑ j : Fin d, μ[fun y ↦ (u : Ω → ℂ) y * conj (ψ_fn j y) | m] x * ψ_fn j x := by
  let a : Fin d → Ω → ℂ := fun j ↦ μ[fun y ↦ (u : Ω → ℂ) y * conj (ψ_fn j y) | m]
  have ha_sm : ∀ j, StronglyMeasurable[m] (a j) := fun _ ↦ stronglyMeasurable_condExp
  let B : ℕ → Set Ω := fun M ↦ ⋂ j : Fin d, {x | ‖a j x‖ ≤ (M : ℝ)}
  have hB_m : ∀ M, MeasurableSet[m] (B M) := fun M ↦
    MeasurableSet.iInter fun j ↦ measurableSet_le (ha_sm j).norm.measurable measurable_const
  have hB_univ : ∀ x, ∃ M : ℕ, x ∈ B M := fun x ↦ by
    obtain ⟨M, hM⟩ := exists_nat_gt (∑ j : Fin d, ‖a j x‖)
    refine ⟨M, mem_iInter.mpr fun j ↦ ?_⟩
    exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (a k x)) (Finset.mem_univ j)).trans hM.le
  have hψ_lp : ∀ i, MemLp (ψ_fn i) 2 μ := fun i ↦ (Lp.memLp (ψ i)).ae_eq (hψ_ae i)
  have hψ_conj_lp : ∀ i, MemLp (fun x ↦ conj (ψ_fn i x)) 2 μ := fun i ↦
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' (hψ_lp i)
  have hstep : ∀ M : ℕ, ∀ᵐ x ∂μ, x ∈ B M →
      (u : Ω → ℂ) x = ∑ j : Fin d, a j x * ψ_fn j x := fun M ↦ by
    have hBM_sm : StronglyMeasurable[m] ((B M).indicator (1 : Ω → ℂ)) :=
      stronglyMeasurable_const.indicator (hB_m M)
    have haM_sm : ∀ j, StronglyMeasurable[m] ((B M).indicator (a j)) := fun j ↦
      (ha_sm j).indicator (hB_m M)
    have haM_bdd : ∀ j, ∀ᵐ x ∂μ, ‖(B M).indicator (a j) x‖ ≤ (M : ℝ) := fun j ↦
      Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ B M
        · rw [indicator_of_mem hx]; exact mem_iInter.mp hx j
        · rw [indicator_of_notMem hx, norm_zero]; exact Nat.cast_nonneg M
    set v : Lp ℂ 2 μ :=
      mulLpOp zero_le_one (hBM_sm.mono hm).aestronglyMeasurable (indicator_one_bdd (B M)) u -
        ∑ j : Fin d,
          mulLpOp (Nat.cast_nonneg M) ((haM_sm j).mono hm).aestronglyMeasurable (haM_bdd j) (ψ j)
    have hv_mem : v ∈ ℳ :=
      ℳ.sub_mem (hℳ_mul zero_le_one hBM_sm (indicator_one_bdd (B M)) hu_mem)
        (Submodule.sum_mem ℳ fun j _ ↦
          hℳ_mul (Nat.cast_nonneg M) (haM_sm j) (haM_bdd j) (hψ_mem j))
    have hv_ae : (v : Ω → ℂ) =ᵐ[μ] fun x ↦
        (B M).indicator (1 : Ω → ℂ) x * (u : Ω → ℂ) x -
          ∑ j : Fin d, (B M).indicator (a j) x * ψ_fn j x := by
      have h2 : ∀ᵐ x ∂μ, ∀ j : Fin d,
          ((mulLpOp (Nat.cast_nonneg M) ((haM_sm j).mono hm).aestronglyMeasurable
            (haM_bdd j) (ψ j) : Lp ℂ 2 μ) : Ω → ℂ) x =
            (B M).indicator (a j) x * ψ_fn j x := by
        rw [ae_all_iff]
        intro j
        filter_upwards [coeFn_mulLpOp (Nat.cast_nonneg M)
          ((haM_sm j).mono hm).aestronglyMeasurable (haM_bdd j) (ψ j), hψ_ae j] with x hx1 hx2
        rw [hx1, hx2]
      filter_upwards [Lp.coeFn_sub
          (mulLpOp zero_le_one (hBM_sm.mono hm).aestronglyMeasurable (indicator_one_bdd (B M)) u)
          (∑ j : Fin d, mulLpOp (Nat.cast_nonneg M)
            ((haM_sm j).mono hm).aestronglyMeasurable (haM_bdd j) (ψ j)),
        coeFn_mulLpOp zero_le_one (hBM_sm.mono hm).aestronglyMeasurable (indicator_one_bdd (B M)) u,
        coeFn_finsetSum_lp (Finset.univ : Finset (Fin d)) _, h2] with x hsub h1 hsum hterm
      rw [hsub, Pi.sub_apply, h1, hsum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ hterm j
    have hv_zero : v = 0 := by
      by_contra hv_ne
      obtain ⟨S', φ_new, hS'_m, hS'_pos, hφn_mem, ⟨g_s, Ms, hMs, hgs_sm, hgs_bdd, hφn_eq⟩,
        hφn_orth⟩ := exists_relUnit_of_ne_zero hm hℳ_mul hv_mem hv_ne
      have hS'_sm : StronglyMeasurable[m] (S'.indicator (1 : Ω → ℂ)) :=
        stronglyMeasurable_const.indicator hS'_m
      let φ_old : Fin d → Lp ℂ 2 μ := fun j ↦
        mulLpOp zero_le_one (hS'_sm.mono hm).aestronglyMeasurable (indicator_one_bdd S') (ψ j)
      have hv_orth_ψ : ∀ k : Fin d,
          μ[fun x ↦ (v : Ω → ℂ) x * conj (ψ_fn k x) | m] =ᵐ[μ] 0 := fun k ↦ by
        have hu_k_int : Integrable (fun x ↦ (u : Ω → ℂ) x * conj (ψ_fn k x)) μ :=
          (Lp.memLp u).integrable_mul (hψ_conj_lp k)
        have hBM_top : MemLp ((B M).indicator (1 : Ω → ℂ)) ∞ μ :=
          memLp_top_of_bound (hBM_sm.mono hm).aestronglyMeasurable 1 (indicator_one_bdd (B M))
        have h1_int : Integrable
            (fun x ↦ (B M).indicator (1 : Ω → ℂ) x * ((u : Ω → ℂ) x * conj (ψ_fn k x))) μ :=
          (hu_k_int.mul_of_top_left hBM_top).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
        have h2_int : ∀ j : Fin d, Integrable
            (fun x ↦ (B M).indicator (a j) x * (ψ_fn j x * conj (ψ_fn k x))) μ := fun j ↦ by
          have haM_top : MemLp ((B M).indicator (a j)) ∞ μ :=
            memLp_top_of_bound ((haM_sm j).mono hm).aestronglyMeasurable M (haM_bdd j)
          exact (((hψ_lp j).integrable_mul (hψ_conj_lp k)).mul_of_top_left haM_top).congr
            (Eventually.of_forall fun _ ↦ mul_comm _ _)
        have hrew : (fun x ↦ (v : Ω → ℂ) x * conj (ψ_fn k x)) =ᵐ[μ] fun x ↦
            (B M).indicator (1 : Ω → ℂ) x * ((u : Ω → ℂ) x * conj (ψ_fn k x)) -
              (∑ j : Fin d, fun y ↦ (B M).indicator (a j) y * (ψ_fn j y * conj (ψ_fn k y))) x := by
          filter_upwards [hv_ae] with x hx
          rw [hx, sub_mul, Finset.sum_apply, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
        refine (condExp_congr_ae hrew).trans ?_
        refine (condExp_sub h1_int
          (integrable_finsetSum' Finset.univ fun j _ ↦ h2_int j) m).trans ?_
        have hsum_ce := condExp_finsetSum (s := Finset.univ)
          (f := fun j x ↦ (B M).indicator (a j) x * (ψ_fn j x * conj (ψ_fn k x)))
          (fun j _ ↦ h2_int j) m
        have hL := condExp_mul_complex_left hBM_sm h1_int hu_k_int
        have hR : ∀ j : Fin d,
            μ[fun x ↦ (B M).indicator (a j) x * (ψ_fn j x * conj (ψ_fn k x)) | m] =ᵐ[μ]
              fun x ↦ (B M).indicator (a j) x * (if j = k then (1 : ℂ) else 0) := fun j ↦ by
          refine (condExp_mul_complex_left (haM_sm j) (h2_int j)
            ((hψ_lp j).integrable_mul (hψ_conj_lp k))).trans ?_
          filter_upwards [hψ_orth j k] with x hx
          by_cases hjk : j = k
          · subst hjk; simp only [↓reduceIte] at hx ⊢; rw [hx, mul_one]
          · simp only [hjk, ↓reduceIte, Pi.zero_apply] at hx ⊢; rw [hx, mul_zero]
        filter_upwards [hL, hsum_ce, ae_all_iff.mpr hR] with x hxL hxs hxR
        simp only [Pi.sub_apply, hxL, hxs, Finset.sum_apply, Pi.zero_apply]
        have hsum_val : (∑ j : Fin d,
            μ[fun y ↦ (B M).indicator (a j) y * (ψ_fn j y * conj (ψ_fn k y)) | m] x) =
            (B M).indicator (a k) x := by
          trans ∑ j : Fin d, (B M).indicator (a j) x * (if j = k then (1 : ℂ) else 0)
          · exact Finset.sum_congr rfl fun j _ ↦ hxR j
          · simp
        rw [hsum_val]
        by_cases hxB : x ∈ B M <;> simp [a, hxB]
      have hφn_orth_old : ∀ k : Fin d,
          μ[fun x ↦ (φ_new : Ω → ℂ) x * conj ((φ_old k : Ω → ℂ) x) | m] =ᵐ[μ] 0 := fun k ↦ by
        have hgS_sm : StronglyMeasurable[m] (fun x ↦ g_s x * conj (S'.indicator (1 : Ω → ℂ) x)) :=
          hgs_sm.mul ((RCLike.conjCLE (K := ℂ)).continuous.comp_stronglyMeasurable hS'_sm)
        have hgS_top : MemLp (fun x ↦ g_s x * conj (S'.indicator (1 : Ω → ℂ) x)) ∞ μ :=
          memLp_top_of_bound (hgS_sm.mono hm).aestronglyMeasurable Ms (by
            filter_upwards [hgs_bdd, indicator_one_bdd S'] with x h1 h2
            rw [norm_mul, RCLike.norm_conj]
            exact (mul_le_mul h1 h2 (norm_nonneg _) hMs).trans_eq (mul_one Ms))
        have hvk_int : Integrable (fun x ↦ (v : Ω → ℂ) x * conj (ψ_fn k x)) μ :=
          (Lp.memLp v).integrable_mul (hψ_conj_lp k)
        have hprod_int : Integrable
            (fun x ↦ (g_s x * conj (S'.indicator (1 : Ω → ℂ) x)) *
              ((v : Ω → ℂ) x * conj (ψ_fn k x))) μ :=
          (hvk_int.mul_of_top_left hgS_top).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
        have hrew : (fun x ↦ (φ_new : Ω → ℂ) x * conj ((φ_old k : Ω → ℂ) x)) =ᵐ[μ]
            fun x ↦ (g_s x * conj (S'.indicator (1 : Ω → ℂ) x)) *
              ((v : Ω → ℂ) x * conj (ψ_fn k x)) := by
          rw [hφn_eq]
          filter_upwards [coeFn_mulLpOp hMs (hgs_sm.mono hm).aestronglyMeasurable hgs_bdd v,
            coeFn_mulLpOp zero_le_one (hS'_sm.mono hm).aestronglyMeasurable
              (indicator_one_bdd S') (ψ k), hψ_ae k] with x h1 h2 h3
          rw [h1, h2, h3, map_mul]; ring
        refine (condExp_congr_ae hrew).trans ?_
        refine (condExp_mul_complex_left hgS_sm hprod_int hvk_int).trans ?_
        filter_upwards [hv_orth_ψ k] with x hx
        simp [hx]
      have hφold_orth : ∀ i j : Fin d,
          μ[fun x ↦ (φ_old i : Ω → ℂ) x * conj ((φ_old j : Ω → ℂ) x) | m] =ᵐ[μ]
            if i = j then S'.indicator (1 : Ω → ℂ) else 0 := fun i j ↦ by
        have hS'_top : MemLp (S'.indicator (1 : Ω → ℂ)) ∞ μ :=
          memLp_top_of_bound (hS'_sm.mono hm).aestronglyMeasurable 1 (indicator_one_bdd S')
        have hij_int : Integrable (fun x ↦ ψ_fn i x * conj (ψ_fn j x)) μ :=
          (hψ_lp i).integrable_mul (hψ_conj_lp j)
        have hprod_int : Integrable
            (fun x ↦ S'.indicator (1 : Ω → ℂ) x * (ψ_fn i x * conj (ψ_fn j x))) μ :=
          (hij_int.mul_of_top_left hS'_top).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
        have hrew : (fun x ↦ (φ_old i : Ω → ℂ) x * conj ((φ_old j : Ω → ℂ) x)) =ᵐ[μ]
            fun x ↦ S'.indicator (1 : Ω → ℂ) x * (ψ_fn i x * conj (ψ_fn j x)) := by
          filter_upwards [coeFn_mulLpOp zero_le_one (hS'_sm.mono hm).aestronglyMeasurable
            (indicator_one_bdd S') (ψ i), coeFn_mulLpOp zero_le_one
            (hS'_sm.mono hm).aestronglyMeasurable (indicator_one_bdd S') (ψ j),
            hψ_ae i, hψ_ae j] with x h1 h2 h3 h4
          rw [h1, h2, h3, h4, map_mul]
          by_cases hx : x ∈ S' <;> simp [hx]
        refine (condExp_congr_ae hrew).trans ?_
        refine (condExp_mul_complex_left hS'_sm hprod_int hij_int).trans ?_
        filter_upwards [hψ_orth i j] with x hx
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at hx ⊢; rw [hx, mul_one]
        · simp only [hij, ↓reduceIte, Pi.zero_apply] at hx ⊢; rw [hx, mul_zero]
      let φ_ext : Fin (d + 1) → Lp ℂ 2 μ := Fin.snoc φ_old φ_new
      apply hmax S'
      refine ⟨hS'_m, hS'_pos, φ_ext, fun i ↦ ?_, fun i j ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · simpa [φ_ext] using hφn_mem
        · simpa [φ_ext, φ_old] using hℳ_mul zero_le_one hS'_sm (indicator_one_bdd S') (hψ_mem k)
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simpa [φ_ext] using hφn_orth
        · have hne : (Fin.last d : Fin (d + 1)) ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
          simpa [φ_ext, hne] using hφn_orth_old j'
        · have hne : i'.castSucc ≠ Fin.last d := (Fin.castSucc_lt_last i').ne
          have hconj_int : Integrable (fun x ↦ (φ_new : Ω → ℂ) x * conj ((φ_old i' : Ω → ℂ) x)) μ :=
            (Lp.memLp φ_new).integrable_mul
              ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' (Lp.memLp (φ_old i')))
          have hcc : (fun x ↦ (φ_old i' : Ω → ℂ) x * conj ((φ_new : Ω → ℂ) x)) =
              (⇑(RCLike.conjCLE (K := ℂ)).toContinuousLinearMap ∘
                fun x ↦ (φ_new : Ω → ℂ) x * conj ((φ_old i' : Ω → ℂ) x)) := by
            ext x; simp [Function.comp_apply, map_mul, mul_comm]
          have hcomm := (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_condExp_comm
            (m := m) hconj_int
          simp only [φ_ext, Fin.snoc_castSucc, Fin.snoc_last, hne, ↓reduceIte]
          rw [hcc]
          filter_upwards [hcomm.symm, hφn_orth_old i'] with x hx1 hx2
          rw [hx1]
          simp [Function.comp_apply, hx2]
        · have hiff : i'.castSucc = j'.castSucc ↔ i' = j' := Fin.castSucc_inj
          simpa [φ_ext, hiff] using hφold_orth i' j'
    have hv_ae0 : (v : Ω → ℂ) =ᵐ[μ] 0 := by rw [hv_zero]; exact Lp.coeFn_zero ℂ 2 μ
    filter_upwards [hv_ae, hv_ae0] with x hx1 hx2 hxB
    have h0 : (B M).indicator (1 : Ω → ℂ) x * (u : Ω → ℂ) x -
        ∑ j : Fin d, (B M).indicator (a j) x * ψ_fn j x = 0 := hx1.symm.trans hx2
    rw [indicator_of_mem hxB, Pi.one_apply, one_mul, sub_eq_zero] at h0
    rw [h0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [indicator_of_mem hxB]
  filter_upwards [ae_all_iff.mpr hstep] with x hx
  obtain ⟨M, hM⟩ := hB_univ x
  exact hx M hM

private lemma exists_max_of_bdd_nat {P : ℕ → Prop} {N : ℕ} (h1 : P 1)
    (hbdd : ∀ r, P r → r ≤ N) : ∃ d, 0 < d ∧ P d ∧ ∀ r, P r → r ≤ d := by
  suffices ∀ k : ℕ, (∀ r, P r → r ≤ k) → ∃ d, 0 < d ∧ P d ∧ ∀ r, P r → r ≤ d from this N hbdd
  intro k
  induction k with
  | zero => intro h; exfalso; have := h 1 h1; omega
  | succ k ih =>
    intro h
    by_cases hk : P (k + 1)
    · exact ⟨k + 1, Nat.succ_pos k, hk, h⟩
    · refine ih fun r hr ↦ ?_
      have hle := h r hr
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd hr hk
      · exact Nat.lt_succ_iff.mp hlt

end DichotomyHelpers

/-! ### Main Dichotomy Theorem -/

public section

/-- **Furstenberg–Zimmer dichotomy**: if $(\Omega, m_0, \mu, T)$ is an ergodic invertible
probability-preserving system on a standard Borel space and $m \le m_0$ is a $T$-invariant
sub-$\sigma$-algebra such that $(T \times T, \mu \times_m \mu)$ is not ergodic, then there exists
a nontrivial `CompactModuleBasis` over $m$. -/
theorem exists_compactModuleBasis_of_not_ergodic_relProdMeasure
    {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω ≃ᵐ Ω} (hT : Ergodic T μ) (hm : IsInvSubSigma m T)
    (hnot : ¬ Ergodic (Prod.map T T) (relProdMeasure μ hm.le)) :
    Nonempty (CompactModuleBasis m μ T) := by
  obtain ⟨K, hK_meas, hK_bdd, hK_symm, hK_inv, hK_int, hK_ne⟩ :=
    exists_hermitian_kernel_of_not_ergodic hT.toMeasurePreserving hm hnot
  set A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := relKernelOp μ hm.le hK_meas hK_bdd
  have hA_sa : IsSelfAdjoint A := isSelfAdjoint_relKernelOp μ hm.le hK_meas hK_bdd hK_symm
  have hA_ne : A ≠ 0 := relKernelOp_ne_zero_of_ae_ne_zero μ hm.le hK_meas hK_bdd hK_ne
  have hnt : Nontrivial (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := ⟨⟨A, 0, hA_ne⟩⟩
  set B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := A * A
  have hB_pos : B.IsPositive := by
    have hstar : A.adjoint = A := hA_sa.star_eq
    have hcomp : B = A.adjoint.comp A := by rw [hstar]; rfl
    rw [hcomp]
    exact ContinuousLinearMap.isPositive_adjoint_comp_self A
  have hB_nonneg : (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ≤ B :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr hB_pos
  have hB_sa : IsSelfAdjoint B := hB_pos.isSelfAdjoint
  have hB_norm : ‖B‖ = ‖A‖ ^ 2 := by
    calc ‖B‖ = ‖star A * A‖ := by rw [hA_sa.star_eq]
      _ = ‖A‖ * ‖A‖ := CStarRing.norm_star_mul_self
      _ = ‖A‖ ^ 2 := (sq ‖A‖).symm
  have hc_pos : 0 < ‖B‖ / 2 := half_pos (hB_norm ▸ sq_pos_of_pos (norm_pos_iff.mpr hA_ne))
  set c : ℝ := ‖B‖ / 2
  let f : ℝ → ℝ := fun t ↦ max 0 (t - c)
  let g : ℝ → ℝ := fun t ↦ (max c t)⁻¹
  have hf_cont : Continuous f := continuous_const.max (continuous_id.sub continuous_const)
  have hg_cont : Continuous g :=
    (continuous_const.max continuous_id).inv₀ fun t ↦ (lt_of_lt_of_le hc_pos (le_max_left c t)).ne'
  have hcfc : ContinuousFunctionalCalculus ℝ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus.toContinuousFunctionalCalculus
  set S_op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := cfc f B
  set R_op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := cfc g B
  have hS_sa : IsSelfAdjoint S_op := by
    rw [IsSelfAdjoint, ← cfc_star f B]
    exact cfc_congr fun t _ ↦ star_trivial (f t)
  have hS_ne : S_op ≠ 0 := by
    intro hS0
    have hmem : ‖B‖ ∈ spectrum ℝ B := CStarAlgebra.norm_mem_spectrum_of_nonneg B hB_nonneg
    have hmap : f ‖B‖ ∈ spectrum ℝ S_op := by
      rw [cfc_map_spectrum f B]
      exact ⟨‖B‖, hmem, rfl⟩
    rw [hS0, spectrum.zero_eq, mem_singleton_iff] at hmap
    have hfval : f ‖B‖ = c := by
      dsimp only [f, c]
      rw [max_eq_right (by linarith [norm_nonneg B])]
      ring
    linarith
  have hBRS : B * R_op * S_op = S_op := by
    have h1 : B * R_op = cfc (fun t : ℝ ↦ t * g t) B := by
      conv_lhs => rw [← cfc_id' ℝ B]
      exact (cfc_mul (fun t : ℝ ↦ t) g B continuous_id.continuousOn hg_cont.continuousOn).symm
    rw [h1, ← cfc_mul (fun t : ℝ ↦ t * g t) f B
      (continuous_id.mul hg_cont).continuousOn hf_cont.continuousOn]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : t ≤ c
    · simp [f, max_eq_left (sub_nonpos.mpr ht)]
    · have hlt : c < t := lt_of_not_ge ht
      simp [g, max_eq_right hlt.le, mul_inv_cancel₀ (hc_pos.trans hlt).ne']
  have hS_lower : ∀ w : Lp ℂ 2 μ, c * ‖S_op w‖ ^ 2 ≤ ‖A (S_op w)‖ ^ 2 := fun w ↦ by
    let hfun : ℝ → ℝ := fun t ↦ (t - c) * (f t * f t)
    have hh_nonneg : (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ≤ cfc hfun B := by
      refine cfc_nonneg fun t _ ↦ ?_
      dsimp only [hfun, f]
      by_cases ht : t ≤ c
      · simp [max_eq_left (sub_nonpos.mpr ht)]
      · exact mul_nonneg (sub_nonneg.mpr (lt_of_not_ge ht).le) (mul_self_nonneg _)
    have hh_eq : cfc hfun B = S_op * B * S_op - c • (S_op * S_op) := by
      have hff : S_op * S_op = cfc (fun t ↦ f t * f t) B :=
        (cfc_mul f f B hf_cont.continuousOn hf_cont.continuousOn).symm
      have hBff : B * (S_op * S_op) = cfc (fun t ↦ t * (f t * f t)) B := by
        calc B * (S_op * S_op)
            = cfc (fun t : ℝ ↦ t) B * cfc (fun t ↦ f t * f t) B := by rw [cfc_id' ℝ B, hff]
          _ = cfc (fun t ↦ t * (f t * f t)) B :=
              (cfc_mul (fun t : ℝ ↦ t) (fun t ↦ f t * f t) B
                continuous_id.continuousOn (hf_cont.mul hf_cont).continuousOn).symm
      have hcommBS : Commute S_op B := (Commute.refl B).cfc_real f
      have hSBS : S_op * B * S_op = B * (S_op * S_op) := by
        rw [hcommBS.eq, mul_assoc]
      have hsub : cfc (fun t ↦ t * (f t * f t) - c * (f t * f t)) B =
          B * (S_op * S_op) - c • (S_op * S_op) := by
        rw [cfc_sub (fun t ↦ t * (f t * f t)) (fun t ↦ c * (f t * f t)) B
            (continuous_id.mul (hf_cont.mul hf_cont)).continuousOn
            (continuous_const.mul (hf_cont.mul hf_cont)).continuousOn,
          hBff, cfc_const_mul c (fun t ↦ f t * f t) B, hff]
      rw [hSBS, ← hsub]
      exact cfc_congr fun t _ ↦ by dsimp only [hfun]; ring
    rw [hh_eq] at hh_nonneg
    have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp hh_nonneg).re_inner_nonneg_right w
    have hAsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA_sa
    have hSsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS_sa
    have h1 : ⟪w, (S_op * B * S_op) w⟫_ℂ = ((‖A (S_op w)‖ ^ 2 : ℝ) : ℂ) := by
      calc ⟪w, (S_op * B * S_op) w⟫_ℂ
          = ⟪w, S_op (A (A (S_op w)))⟫_ℂ := rfl
        _ = ⟪S_op w, A (A (S_op w))⟫_ℂ := (hSsym w _).symm
        _ = ⟪A (S_op w), A (S_op w)⟫_ℂ := (hAsym (S_op w) _).symm
        _ = ((‖A (S_op w)‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
    have h2 : ⟪w, (c • (S_op * S_op)) w⟫_ℂ = ((c * ‖S_op w‖ ^ 2 : ℝ) : ℂ) := by
      have hsm : (c • (S_op * S_op)) w = c • S_op (S_op w) := rfl
      calc ⟪w, (c • (S_op * S_op)) w⟫_ℂ
          = (c : ℂ) * ⟪w, S_op (S_op w)⟫_ℂ := by
            rw [hsm, inner_smul_right_eq_smul, Complex.real_smul]
        _ = (c : ℂ) * ⟪S_op w, S_op w⟫_ℂ := by congr 1; exact (hSsym w (S_op w)).symm
        _ = ((c * ‖S_op w‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
    rw [sub_apply, inner_sub_right, h1, h2, map_sub] at hre
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre
    linarith
  have hS_comm_of_A : ∀ L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, Commute A L →
      Commute S_op L ∧ Commute R_op L := fun L hL ↦
    ⟨(hL.mul_left hL).cfc_real f, (hL.mul_left hL).cfc_real g⟩
  set ℳ : Submodule ℂ (Lp ℂ 2 μ) := (LinearMap.range S_op.toLinearMap).topologicalClosure
  have hℳ_closed : IsClosed (ℳ : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have hℳ_inv : ∀ L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, Commute A L → ∀ {u : Lp ℂ 2 μ}, u ∈ ℳ → L u ∈ ℳ := by
    intro L hL u hu
    have hcomm := (hS_comm_of_A L hL).1
    have himg : L '' (LinearMap.range S_op.toLinearMap : Set (Lp ℂ 2 μ)) ⊆
        (LinearMap.range S_op.toLinearMap : Set (Lp ℂ 2 μ)) := by
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨L w, congrArg (fun M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ M w) hcomm.eq⟩
    exact closure_mono himg ((image_closure_subset_closure_image L.continuous) ⟨u, hu, rfl⟩)
  have hℳ_T : ∀ {u : Lp ℂ 2 μ}, u ∈ ℳ →
      (Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT.toMeasurePreserving) u ∈ ℳ :=
    hℳ_inv _ (commute_relKernelOp_compMeasurePreserving μ hT.toMeasurePreserving hm
      hK_meas hK_bdd hK_inv)
  have hℳ_mul : ∀ {h : Ω → ℂ} {M : ℝ} (hM : 0 ≤ M) (hhm : StronglyMeasurable[m] h)
      (hh_bdd : ∀ᵐ x ∂μ, ‖h x‖ ≤ M) {u : Lp ℂ 2 μ}, u ∈ ℳ →
        mulLpOp hM (hhm.mono hm.le).aestronglyMeasurable hh_bdd u ∈ ℳ :=
    fun hM hhm hh_bdd ↦ hℳ_inv _ (commute_relKernelOp_mulLpOp μ hm.le hK_meas hK_bdd hM hhm hh_bdd)
  have hℳ_eq : ∀ {v : Lp ℂ 2 μ}, v ∈ ℳ → v = A (A (R_op v)) := by
    intro v hv
    refine closure_minimal ?_ (isClosed_eq continuous_id
      (A.continuous.comp (A.continuous.comp R_op.continuous))) hv
    rintro _ ⟨w, rfl⟩
    exact (congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ L w) hBRS).symm
  have hℳ_lower : ∀ {v : Lp ℂ 2 μ}, v ∈ ℳ → c * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 := by
    intro v hv
    refine closure_minimal ?_
      (isClosed_le (continuous_const.mul (continuous_norm.pow 2)) ((A.continuous.norm).pow 2)) hv
    rintro _ ⟨w, rfl⟩
    exact hS_lower w
  -- Step 4: Existence of rank 1, upper bound on rank, and maximal rank `d`.
  have hrank1 : ∃ S : Set Ω, HasRelONBOn (m := m) ℳ S 1 := by
    have hex_w : ∃ w : Lp ℂ 2 μ, S_op w ≠ 0 := by
      by_contra hall; push Not at hall; exact hS_ne (ContinuousLinearMap.ext hall)
    obtain ⟨w, hw_ne⟩ := hex_w
    obtain ⟨S, φ₀, hS_m, hS_pos, hφ₀_mem, _, hφ₀_orth⟩ :=
      exists_relUnit_of_ne_zero hm.le hℳ_mul (subset_closure ⟨w, rfl⟩) hw_ne
    refine ⟨S, hS_m, hS_pos, fun _ ↦ φ₀, fun _ ↦ hφ₀_mem, fun i j ↦ ?_⟩
    simpa [Subsingleton.elim i j] using hφ₀_orth
  have hrank_le : ∀ {S : Set Ω} {r : ℕ}, HasRelONBOn (m := m) ℳ S r → (r : ℝ) * c ≤ 1 := by
    intro S r ⟨hS_m, hS_pos, φ, hφ_mem, hφ_orth⟩
    have hμS_pos : 0 < μ.real S := by
      rw [Measure.real_def, ENNReal.toReal_pos_iff]
      exact ⟨hS_pos, measure_lt_top μ S⟩
    have hnorm_eq : ∀ i : Fin r, ‖φ i‖ ^ 2 = μ.real S := fun i ↦ by
      have hce := condExp_norm_sq_eq_of_condExp_mul_conj (by simpa using hφ_orth i i)
      rw [norm_sq_L2_eq_integral (φ i), ← integral_condExp hm.le, integral_congr_ae hce,
        integral_indicator (hm.le S hS_m)]
      simp
    have hsum_le : (r : ℝ) * (c * μ.real S) ≤ μ.real S := by
      calc (r : ℝ) * (c * μ.real S)
          = ∑ _i : Fin r, c * μ.real S := by simp
        _ ≤ ∑ i : Fin r, ‖A (φ i)‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← hnorm_eq i]; exact hℳ_lower (hφ_mem i)
        _ ≤ μ.real S := sum_norm_sq_relKernelOp_le μ hm.le hK_meas hK_bdd hS_m φ hφ_orth
    nlinarith
  have hbound_N : ∀ r : ℕ, (∃ S, HasRelONBOn (m := m) ℳ S r) → r ≤ Nat.ceil (1 / c) + 1 := by
    intro r ⟨S, hS⟩
    have hrc : (r : ℝ) ≤ (Nat.ceil (1 / c) : ℝ) :=
      ((le_div_iff₀ hc_pos).mpr (hrank_le hS)).trans (Nat.le_ceil (1 / c))
    exact (Nat.cast_le.mp hrc).trans (Nat.le_succ _)
  obtain ⟨d, hd_pos, ⟨S, hS_m, hS_pos, φ, hφ_mem, hφ_orth⟩, hd_max'⟩ :=
    exists_max_of_bdd_nat hrank1 hbound_N
  have hd_max : ∀ S' : Set Ω, ¬ HasRelONBOn (m := m) ℳ S' (d + 1) := fun S' hS' ↦ by
    have := hd_max' (d + 1) ⟨S', hS'⟩; omega
  -- Step 5: Uniform pointwise bound and ergodic spreading to Set.univ.
  set C₀ : ℝ := (1 + ‖R_op‖ ^ 2) / 2
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hφ_bdd : ∀ i : Fin d, ∀ᵐ x ∂μ, ‖(φ i : Ω → ℂ) x‖ ≤ C₀ := fun i ↦ by
    refine ae_norm_le_of_spectral_cutoff hm.le hK_meas hK_bdd
      (fun hM hgm hg_bdd ↦ (hS_comm_of_A _
        (commute_relKernelOp_mulLpOp μ hm.le hK_meas hK_bdd hM hgm hg_bdd)).2)
      (hℳ_eq (hφ_mem i)) ?_
    filter_upwards [condExp_norm_sq_eq_of_condExp_mul_conj (by simpa using hφ_orth i i)] with x hx
    rw [hx]
    by_cases hxS : x ∈ S <;> simp [hxS]
  obtain ⟨ψ_fn, ψ, hψ_meas, hψ_bdd, hψ_ae, hψ_mem, hψ_orth⟩ :=
    spread_relONB_to_univ hT hm hℳ_closed hℳ_T hℳ_mul hS_m hS_pos hC₀_nonneg hφ_mem hφ_bdd hφ_orth
  -- Step 6: Spanning on Set.univ and extraction of the pointwise unitary cocycle.
  have hψ_ce0 : ∀ i : Fin d, μ[ψ_fn i | m] =ᵐ[μ] 0 := fun i ↦ by
    refine (condExp_congr_ae (hψ_ae i).symm).trans ?_
    rw [hℳ_eq (hψ_mem i)]
    exact condExp_relKernelOp_eq_zero μ hT hm hK_meas hK_bdd hK_symm hK_inv hK_int _
  let u₀ : Fin d → Fin d → Ω → ℂ := fun i j ↦ μ[fun x ↦ ψ_fn i (T x) * conj (ψ_fn j x) | m]
  have hu₀_sm : ∀ i j, StronglyMeasurable[m] (u₀ i j) := fun _ _ ↦ stronglyMeasurable_condExp
  have hψ_T_ae : ∀ i : Fin d,
      (fun x ↦ ψ_fn i (T x)) =ᵐ[μ] fun x ↦ ∑ j : Fin d, u₀ i j x * ψ_fn j x := fun i ↦ by
    set U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
      Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT.toMeasurePreserving
    have hUψ_ae : (U (ψ i) : Ω → ℂ) =ᵐ[μ] fun x ↦ ψ_fn i (T x) := by
      filter_upwards [Lp.coeFn_compMeasurePreserving (ψ i) hT.toMeasurePreserving,
        hT.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp (hψ_ae i)] with x hx1 hx2
      exact hx1.trans hx2
    have hspan := ae_eq_sum_condExp_mul_of_maximal_relONB hm.le hℳ_mul hd_max hψ_ae
      hψ_mem hψ_orth (hℳ_T (hψ_mem i))
    have hcoeff : ∀ j : Fin d,
        μ[fun y ↦ (U (ψ i) : Ω → ℂ) y * conj (ψ_fn j y) | m] =ᵐ[μ] u₀ i j := fun j ↦
      condExp_congr_ae (hUψ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    filter_upwards [hUψ_ae, hspan, ae_all_iff.mpr hcoeff] with x hx1 hx2 hx3
    rw [← hx1, hx2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hx3 j]
  have hu₀_bdd : ∀ i j, ∀ᵐ x ∂μ, ‖u₀ i j x‖ ≤ C₀ ^ 2 := fun i j ↦ by
    have h1 := norm_condExp_le (m := m) (μ := μ) (fun x ↦ ψ_fn i (T x) * conj (ψ_fn j x))
    have hprod_int : Integrable (fun x ↦ ‖ψ_fn i (T x) * conj (ψ_fn j x)‖) μ :=
      (MemLp.of_bound
        ((((hψ_meas i).comp T.measurable).mul
          ((RCLike.conjCLE (K := ℂ)).continuous.measurable.comp
            (hψ_meas j))).norm).aestronglyMeasurable
        (C₀ ^ 2) (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, RCLike.conjCLE_apply,
            RCLike.norm_conj, sq]
          exact mul_le_mul (hψ_bdd i _) (hψ_bdd j _) (norm_nonneg _) hC₀_nonneg)).integrable
        one_le_two
    have h2 : μ[fun x ↦ ‖ψ_fn i (T x) * conj (ψ_fn j x)‖ | m] ≤ᵐ[μ] μ[fun _ ↦ C₀ ^ 2 | m] :=
      condExp_mono (m := m) hprod_int (integrable_const (C₀ ^ 2))
        (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [norm_mul, RCLike.norm_conj, sq]
          exact mul_le_mul (hψ_bdd i _) (hψ_bdd j _) (norm_nonneg _) hC₀_nonneg)
    filter_upwards [h1, h2] with x hx1 hx2
    exact (hx1.trans hx2).trans_eq (congrFun (condExp_const hm.le (C₀ ^ 2)) x)
  let u₁ : Fin d → Fin d → Ω → ℂ := fun i j ↦ {x | ‖u₀ i j x‖ ≤ C₀ ^ 2}.indicator (u₀ i j)
  have hu₁_sm : ∀ i j, StronglyMeasurable[m] (u₁ i j) := fun i j ↦
    (hu₀_sm i j).indicator (measurableSet_le (hu₀_sm i j).norm.measurable measurable_const)
  have hu₁_bdd : ∀ i j x, ‖u₁ i j x‖ ≤ C₀ ^ 2 := fun i j x ↦ by
    dsimp only [u₁]
    by_cases hx : ‖u₀ i j x‖ ≤ C₀ ^ 2
    · rw [indicator_of_mem hx]; exact hx
    · rw [indicator_of_notMem hx, norm_zero]; exact sq_nonneg C₀
  have hu₁_ae : ∀ i j, u₁ i j =ᵐ[μ] u₀ i j := fun i j ↦
    (hu₀_bdd i j).mono fun _ hx ↦ indicator_of_mem hx _
  have hu₁_unitary_ae : ∀ i j : Fin d,
      (fun x ↦ ∑ k : Fin d, u₁ i k x * conj (u₁ j k x)) =ᵐ[μ]
        fun _ ↦ if i = j then (1 : ℂ) else 0 := fun i j ↦ by
    have hψ_prod_int : ∀ a b : Fin d, Integrable (fun x ↦ ψ_fn a x * conj (ψ_fn b x)) μ :=
      fun a b ↦
        (MemLp.of_bound
          ((hψ_meas a).mul ((RCLike.conjCLE (K := ℂ)).continuous.measurable.comp
            (hψ_meas b))).aestronglyMeasurable (C₀ ^ 2)
          (Eventually.of_forall fun x ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [norm_mul, RCLike.conjCLE_apply, RCLike.norm_conj, sq]
            exact mul_le_mul (hψ_bdd a _) (hψ_bdd b _) (norm_nonneg _) hC₀_nonneg)).integrable
          one_le_two
    have hway1 : μ[fun x ↦ ψ_fn i (T x) * conj (ψ_fn j (T x)) | m] =ᵐ[μ]
        fun _ ↦ if i = j then (1 : ℂ) else 0 := by
      filter_upwards [condExp_comp_iterate_ae_eq hT.toMeasurePreserving hm (hψ_prod_int i j) 1,
        hT.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp (hψ_orth i j)] with x hx1 hx2
      have hx1' : μ[fun y ↦ ψ_fn i (T y) * conj (ψ_fn j (T y)) | m] x =
          μ[fun y ↦ ψ_fn i y * conj (ψ_fn j y) | m] (T x) := by
        simpa [Function.iterate_one] using hx1.symm
      rw [hx1']
      by_cases hij : i = j <;> simpa [hij, Function.comp_apply] using hx2
    have hterm_int : ∀ k l : Fin d, Integrable
        (fun x ↦ (u₁ i k x * conj (u₁ j l x)) * (ψ_fn k x * conj (ψ_fn l x))) μ := fun k l ↦ by
      have htop : MemLp (fun x ↦ u₁ i k x * conj (u₁ j l x)) ∞ μ :=
        memLp_top_of_bound
          (((hu₁_sm i k).mul ((RCLike.conjCLE (K := ℂ)).continuous.comp_stronglyMeasurable
            (hu₁_sm j l))).mono hm.le).aestronglyMeasurable (C₀ ^ 4)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, RCLike.norm_conj]
            calc ‖u₁ i k x‖ * ‖u₁ j l x‖
                ≤ C₀ ^ 2 * C₀ ^ 2 := mul_le_mul (hu₁_bdd i k x) (hu₁_bdd j l x)
                  (norm_nonneg _) (sq_nonneg _)
              _ = C₀ ^ 4 := by ring)
      exact ((hψ_prod_int k l).mul_of_top_left htop).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hexpand : (fun x ↦ ψ_fn i (T x) * conj (ψ_fn j (T x))) =ᵐ[μ]
        ∑ k : Fin d, ∑ l : Fin d,
          fun x ↦ (u₁ i k x * conj (u₁ j l x)) * (ψ_fn k x * conj (ψ_fn l x)) := by
      filter_upwards [hψ_T_ae i, hψ_T_ae j, ae_all_iff.mpr fun k ↦ hu₁_ae i k,
        ae_all_iff.mpr fun l ↦ hu₁_ae j l] with x hTi hTj h1 h2
      rw [hTi, hTj, map_sum, Finset.sum_mul, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, h1 k, h2 l]; ring
    have hway2 : μ[fun x ↦ ψ_fn i (T x) * conj (ψ_fn j (T x)) | m] =ᵐ[μ]
        fun x ↦ ∑ k : Fin d, u₁ i k x * conj (u₁ j k x) := by
      refine (condExp_congr_ae hexpand).trans ?_
      have hsum1 := condExp_finsetSum (s := Finset.univ)
        (f := fun k ↦ ∑ l : Fin d,
          fun x ↦ (u₁ i k x * conj (u₁ j l x)) * (ψ_fn k x * conj (ψ_fn l x)))
        (fun k _ ↦ integrable_finsetSum' Finset.univ fun l _ ↦ hterm_int k l) m
      have hinner : ∀ k : Fin d,
          μ[∑ l : Fin d, fun x ↦ (u₁ i k x * conj (u₁ j l x)) * (ψ_fn k x * conj (ψ_fn l x)) | m]
            =ᵐ[μ] fun x ↦ u₁ i k x * conj (u₁ j k x) := fun k ↦ by
        have hsum2 := condExp_finsetSum (s := Finset.univ)
          (f := fun l x ↦ (u₁ i k x * conj (u₁ j l x)) * (ψ_fn k x * conj (ψ_fn l x)))
          (fun l _ ↦ hterm_int k l) m
        have hpull : ∀ l : Fin d,
            μ[fun x ↦ (u₁ i k x * conj (u₁ j l x)) * (ψ_fn k x * conj (ψ_fn l x)) | m] =ᵐ[μ]
              fun x ↦ (u₁ i k x * conj (u₁ j l x)) * (if k = l then (1 : ℂ) else 0) := fun l ↦ by
          have hkl_sm : StronglyMeasurable[m] (fun x ↦ u₁ i k x * conj (u₁ j l x)) :=
            (hu₁_sm i k).mul ((RCLike.conjCLE (K := ℂ)).continuous.comp_stronglyMeasurable
              (hu₁_sm j l))
          refine (condExp_mul_complex_left hkl_sm (hterm_int k l) (hψ_prod_int k l)).trans ?_
          filter_upwards [hψ_orth k l] with x hx
          by_cases hkl : k = l
          · subst hkl; simp only [↓reduceIte] at hx ⊢; rw [hx, mul_one]
          · simp only [hkl, ↓reduceIte, Pi.zero_apply] at hx ⊢; rw [hx, mul_zero]
        filter_upwards [hsum2, ae_all_iff.mpr hpull] with x hx1 hx2
        rw [hx1, Finset.sum_apply]
        trans ∑ l : Fin d, (u₁ i k x * conj (u₁ j l x)) * (if k = l then (1 : ℂ) else 0)
        · exact Finset.sum_congr rfl fun l _ ↦ hx2 l
        · simp
      filter_upwards [hsum1, ae_all_iff.mpr hinner] with x hx1 hx2
      rw [hx1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hx2 k
    exact hway2.symm.trans hway1
  let G : Set Ω := ⋂ i : Fin d, ⋂ j : Fin d,
    {x | ∑ k : Fin d, u₁ i k x * conj (u₁ j k x) = if i = j then (1 : ℂ) else 0}
  have hG_m : MeasurableSet[m] G := by
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    have hsm : StronglyMeasurable[m] (fun x ↦ ∑ k : Fin d, u₁ i k x * conj (u₁ j k x)) := by
      have h := Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin d)) fun k _ ↦
        (hu₁_sm i k).mul ((RCLike.conjCLE (K := ℂ)).continuous.comp_stronglyMeasurable (hu₁_sm j k))
      rwa [show (∑ k : Fin d, u₁ i k * fun x ↦ RCLike.conjCLE (u₁ j k x)) =
          fun x ↦ ∑ k : Fin d, u₁ i k x * conj (u₁ j k x) by ext x; simp] at h
    exact measurableSet_eq_fun hsm.measurable measurable_const
  have hG_ae : ∀ᵐ x ∂μ, x ∈ G := by
    have hall : ∀ᵐ x ∂μ, ∀ i j : Fin d,
        ∑ k : Fin d, u₁ i k x * conj (u₁ j k x) = if i = j then (1 : ℂ) else 0 := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact fun j ↦ hu₁_unitary_ae i j
    filter_upwards [hall] with x hx
    exact mem_iInter.mpr fun i ↦ mem_iInter.mpr fun j ↦ hx i j
  let cocycle : Fin d → Fin d → Ω → ℂ := fun i j x ↦
    G.indicator (u₁ i j) x + Gᶜ.indicator (fun _ ↦ if i = j then (1 : ℂ) else 0) x
  have hcoc_sm : ∀ i j, StronglyMeasurable[m] (cocycle i j) := fun i j ↦
    ((hu₁_sm i j).indicator hG_m).add (stronglyMeasurable_const.indicator hG_m.compl)
  have hcoc_unitary : ∀ i j x,
      ∑ k : Fin d, cocycle i k x * conj (cocycle j k x) = if i = j then 1 else 0 := fun i j x ↦ by
    by_cases hx : x ∈ G
    · have hval : ∀ a b, cocycle a b x = u₁ a b x := fun a b ↦ by
        simp [cocycle, indicator_of_mem hx, indicator_of_notMem (notMem_compl_iff.mpr hx)]
      simp_rw [hval]
      exact mem_iInter.mp (mem_iInter.mp hx i) j
    · have hval : ∀ a b, cocycle a b x = if a = b then (1 : ℂ) else 0 := fun a b ↦ by
        simp [cocycle, indicator_of_notMem hx, indicator_of_mem (mem_compl hx)]
      simp_rw [hval]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : i = k
        · subst hik; simp [Ne.symm hij]
        · simp [hik]
  have hcoc_basis_T : ∀ i : Fin d,
      (fun x ↦ ψ_fn i (T x)) =ᵐ[μ] fun x ↦ ∑ j : Fin d, cocycle i j x * ψ_fn j x := fun i ↦ by
    filter_upwards [hψ_T_ae i, hG_ae, ae_all_iff.mpr fun j ↦ hu₁_ae i j] with x hT_eq hxG h1
    rw [hT_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [cocycle, indicator_of_mem hxG, indicator_of_notMem (notMem_compl_iff.mpr hxG), h1 j]
  exact ⟨{ rank := d, rank_pos := hd_pos, bound := C₀, bound_nonneg := hC₀_nonneg
           basis := ψ_fn, measurable_basis := hψ_meas, norm_basis_le := hψ_bdd
           condExp_basis_zero := hψ_ce0, condExp_mul_conj_eq := hψ_orth, cocycle := cocycle
           stronglyMeasurable_cocycle := hcoc_sm, cocycle_unitary := hcoc_unitary
           basis_comp_T := hcoc_basis_T }⟩

end

end MeasureTheory
