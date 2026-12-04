module

public import PaperLib.Dynamics.Nonarchimedean.FormalLinearization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Siegel–Diophantine Small-Divisor Bounds and Ultrametric Convergence

Over a normed field `K` and a finite coordinate index type `ι`, formal existence of the normalized
power series linearizer `Dynamics.formalLinearizer` does not automatically yield analytic
convergence because homological resonance denominators `∏ i, eig i ^ m i - eig j` can become
arbitrarily small. Siegel's polynomial small-divisor bound `C * |m| ^ (-α) < ‖Δ_{m, j}(eig)‖`
controls the inverse denominators `‖Δ_{m, j}(eig)⁻¹‖ < C⁻¹ * |m| ^ α` and yields conditional
single-step coefficient-transfer bounds and open-polydisc summability whenever an a priori
polynomial-loss Cauchy bound is known for the composed nonlinear remainder `(f_j - λ_j X_j) ∘ h`.

Over an ultrametric normed field (`IsUltrametricDist K`), the strong triangle inequality
`‖x + y‖ ≤ max ‖x‖ ‖y‖` eliminates combinatorial convolution multiplicities completely. Whenever
the resonance denominators admit a uniform positive lower bound `c ≤ ‖Δ_{m, j}(eig)‖` (for
instance on any non-unit ultrametric sphere `‖eig i‖ = ρ ∉ {0, 1}`, including the `p`-adic
contracting tuple `(p, …, p)` over `ℚ_[p]`), geometric Cauchy bounds on the input map `f` alone
unconditionally yield geometric coefficient bounds and open-polydisc convergence of
`formalLinearizer eig f`, both for arbitrary analytic perturbations and for the canonical
quadratic map `Xⱼ ↦ eig j • Xⱼ + Xⱼ ^ 2`.

## Main declarations

- `Dynamics.SatisfiesSiegelBoundWith`, `Dynamics.SatisfiesSiegelCondition`: quantitative
  `(C, α)`-Siegel bound and existential Siegel–Diophantine small-divisor condition on `eig : ι → K`,
  together with index-equivalence invariance.
- `Dynamics.SatisfiesSiegelBoundWith.isNonResonant`,
  `Dynamics.SatisfiesSiegelBoundWith.hasUnitResonanceDenoms`,
  `Dynamics.SatisfiesSiegelBoundWith.norm_inv_resonanceDenom_lt`,
  `Dynamics.SatisfiesSiegelBoundWith.norm_formalLinearizerStep_le`,
  `Dynamics.SatisfiesSiegelBoundWith.isFormalLinearizer_formalLinearizer`: non-resonance, unit
  denominators, inverse small-divisor bounds, and single-step Cauchy estimates.
- `Dynamics.SatisfiesSiegelBoundWith.norm_coeff_formalLinearizer_le_of_two_le`,
  `Dynamics.SatisfiesSiegelBoundWith.norm_coeff_formalLinearizer_le`,
  `Dynamics.SatisfiesSiegelBoundWith.summable_norm_coeff_formalLinearizer_mul_pow`,
  `Dynamics.SatisfiesSiegelBoundWith.summable_norm_coeff_formalLinearizer_mul_prod`,
  `Dynamics.SatisfiesSiegelBoundWith.summable_eval_formalLinearizer`: conditional single-step
  coefficient-transfer bounds and radial / open-polydisc summability given an a priori bound on
  the composed nonlinear remainder `(f_j - λ_j X_j) ∘ h`.
- `Dynamics.satisfiesSiegelBoundWith_const_of_two_le_norm`,
  `Dynamics.satisfiesSiegelCondition_const_two_real`,
  `Dynamics.not_satisfiesSiegelBoundWith_const_one_real`,
  `Dynamics.not_satisfiesSiegelCondition_const_one_real`: uniform expanding positive witnesses and
  resonant negative witnesses.
- `Dynamics.norm_coeff_sq_le_of_ultrametric`,
  `Dynamics.norm_coeff_quadraticFormalLinearizer_le_pow_sub_one_of_ultrametric`,
  `Dynamics.norm_coeff_quadraticFormalLinearizer_le_pow_of_ultrametric`,
  `Dynamics.summable_norm_coeff_quadraticFormalLinearizer_mul_pow_of_ultrametric`,
  `Dynamics.summable_norm_coeff_quadraticFormalLinearizer_mul_prod_of_ultrametric`,
  `Dynamics.summable_eval_quadraticFormalLinearizer_of_ultrametric`,
  `Dynamics.norm_coeff_formalLinearizer_le_of_ultrametric`,
  `Dynamics.summable_eval_formalLinearizer_of_ultrametric`,
  `Dynamics.summable_eval_formalLinearizer_of_ultrametric_sphere`: combinatorial-factor-free
  ultrametric square bound and unconditional quadratic and general linearization convergence.
- `Dynamics.le_norm_resonanceDenom_of_ultrametric_sphere`,
  `Dynamics.satisfiesSiegelBoundWith_of_ultrametric_sphere`,
  `Dynamics.satisfiesSiegelBoundWith_padic_prime`,
  `Dynamics.isFormalLinearizer_quadraticSeries_padic`,
  `Dynamics.summable_quadraticFormalLinearizer_padic`,
  `Dynamics.summable_eval_quadraticFormalLinearizer_padic`: ultrametric non-unit sphere bounds and
  `p`-adic quadratic linearization over `ℚ_[p]`.
-/

public section

namespace Dynamics

section SiegelDiophantineCondition

variable {ι ι' K : Type*} [Fintype ι] [Fintype ι'] [NormedField K]

/-- An eigenvalue tuple $\lambda : \iota \to K$ over a normed field $K$ satisfies the
$(C, \alpha)$-Siegel small-divisor bound if $C > 0$, $\alpha > 0$, and
$C |m|^{-\alpha} < \|\Delta_{m, j}(\lambda)\|$ for every multi-index $m : \iota \to \mathbb{N}$ of
total degree $|m| \ge 2$ and every target coordinate $j \in \iota$. -/
@[expose]
def SatisfiesSiegelBoundWith (eig : ι → K) (C α : ℝ) : Prop :=
  0 < C ∧ 0 < α ∧
    ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι,
      C * (multiIndexDegree m : ℝ) ^ (-α) < ‖resonanceDenom eig m j‖

/-- Definitional expansion of `Dynamics.SatisfiesSiegelBoundWith`. -/
lemma satisfiesSiegelBoundWith_def (eig : ι → K) (C α : ℝ) :
    SatisfiesSiegelBoundWith eig C α =
      (0 < C ∧ 0 < α ∧
        ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι,
          C * (multiIndexDegree m : ℝ) ^ (-α) < ‖resonanceDenom eig m j‖) :=
  rfl

/-- Characterization of `Dynamics.SatisfiesSiegelBoundWith`: $C > 0$, $\alpha > 0$, and
$C |m|^{-\alpha} < \|\Delta_{m, j}(\lambda)\|$ for all $|m| \ge 2$ and $j \in \iota$. -/
lemma satisfiesSiegelBoundWith_iff {eig : ι → K} {C α : ℝ} :
    SatisfiesSiegelBoundWith eig C α ↔
      0 < C ∧ 0 < α ∧
        ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι,
          C * (multiIndexDegree m : ℝ) ^ (-α) < ‖resonanceDenom eig m j‖ :=
  Iff.rfl

/-- The constant $C$ in a $(C, \alpha)$-Siegel bound is strictly positive. -/
lemma SatisfiesSiegelBoundWith.C_pos {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) : 0 < C :=
  h.1

/-- The exponent $\alpha$ in a $(C, \alpha)$-Siegel bound is strictly positive. -/
lemma SatisfiesSiegelBoundWith.alpha_pos {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) : 0 < α :=
  h.2.1

/-- The quantitative lower bound $C |m|^{-\alpha} < \|\Delta_{m, j}(\lambda)\|$ extracted from a
$(C, \alpha)$-Siegel bound at $|m| \ge 2$ and $j \in \iota$. -/
lemma SatisfiesSiegelBoundWith.bound {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) {m : ι → ℕ} (hm : 2 ≤ multiIndexDegree m) (j : ι) :
    C * (multiIndexDegree m : ℝ) ^ (-α) < ‖resonanceDenom eig m j‖ :=
  h.2.2 m hm j

/-- Invariance of `Dynamics.SatisfiesSiegelBoundWith` under an equivalence of finite coordinate
index types. -/
lemma satisfiesSiegelBoundWith_comp_equiv_iff (e : ι' ≃ ι) (eig : ι → K) (C α : ℝ) :
    SatisfiesSiegelBoundWith (eig ∘ e) C α ↔ SatisfiesSiegelBoundWith eig C α := by
  rw [satisfiesSiegelBoundWith_iff, satisfiesSiegelBoundWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h m hm j ↦ ?_, fun h m' hm' j' ↦ ?_⟩
  · have hdeg : 2 ≤ multiIndexDegree (m ∘ e) := by simpa using hm
    simpa [multiIndexDegree_comp_equiv, resonanceDenom_comp_equiv] using h (m ∘ e) hdeg (e.symm j)
  · have hcomp : (m' ∘ e.symm) ∘ e = m' := by ext x; simp
    have hdeg : 2 ≤ multiIndexDegree (m' ∘ e.symm) := by
      simpa [← multiIndexDegree_comp_equiv e (m' ∘ e.symm), hcomp] using hm'
    simpa [← multiIndexDegree_comp_equiv e (m' ∘ e.symm),
      ← resonanceDenom_comp_equiv e eig (m' ∘ e.symm) j', hcomp] using
      h (m' ∘ e.symm) hdeg (e j')

/-- An eigenvalue tuple $\lambda : \iota \to K$ over a normed field $K$ satisfies the
Siegel–Diophantine condition if there exist $C > 0$ and $\alpha > 0$ such that $\lambda$ satisfies
the $(C, \alpha)$-Siegel bound. -/
@[expose]
def SatisfiesSiegelCondition (eig : ι → K) : Prop :=
  ∃ C α : ℝ, SatisfiesSiegelBoundWith eig C α

/-- Definitional expansion of `Dynamics.SatisfiesSiegelCondition`. -/
lemma satisfiesSiegelCondition_def (eig : ι → K) :
    SatisfiesSiegelCondition eig = ∃ C α : ℝ, SatisfiesSiegelBoundWith eig C α :=
  rfl

/-- Characterization of `Dynamics.SatisfiesSiegelCondition` as the existence of parameters $C$ and
$\alpha$ witnessing `Dynamics.SatisfiesSiegelBoundWith`. -/
lemma satisfiesSiegelCondition_iff {eig : ι → K} :
    SatisfiesSiegelCondition eig ↔ ∃ C α : ℝ, SatisfiesSiegelBoundWith eig C α :=
  Iff.rfl

/-- Invariance of `Dynamics.SatisfiesSiegelCondition` under an equivalence of finite coordinate
index types. -/
lemma satisfiesSiegelCondition_comp_equiv_iff (e : ι' ≃ ι) (eig : ι → K) :
    SatisfiesSiegelCondition (eig ∘ e) ↔ SatisfiesSiegelCondition eig := by
  simp_rw [satisfiesSiegelCondition_iff, satisfiesSiegelBoundWith_comp_equiv_iff]

/-- Under a $(C, \alpha)$-Siegel bound, every resonance denominator of total degree $|m| \ge 2$ has
strictly positive norm. -/
theorem SatisfiesSiegelBoundWith.norm_resonanceDenom_pos {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) {m : ι → ℕ} (hm : 2 ≤ multiIndexDegree m) (j : ι) :
    0 < ‖resonanceDenom eig m j‖ := by
  have hm_pos : (0 : ℝ) < (multiIndexDegree m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hm
  exact lt_trans (mul_pos h.C_pos (Real.rpow_pos_of_pos hm_pos (-α))) (h.bound hm j)

/-- Under a $(C, \alpha)$-Siegel bound, every resonance denominator of total degree $|m| \ge 2$ is
nonzero. -/
theorem SatisfiesSiegelBoundWith.resonanceDenom_ne_zero {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) {m : ι → ℕ} (hm : 2 ≤ multiIndexDegree m) (j : ι) :
    resonanceDenom eig m j ≠ 0 :=
  norm_pos_iff.mp (h.norm_resonanceDenom_pos hm j)

/-- Any eigenvalue tuple satisfying a $(C, \alpha)$-Siegel bound is non-resonant. -/
theorem SatisfiesSiegelBoundWith.isNonResonant {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) : IsNonResonant eig :=
  isNonResonant_iff.mpr fun _ hm j ↦ h.resonanceDenom_ne_zero hm j

/-- Any eigenvalue tuple satisfying a $(C, \alpha)$-Siegel bound has unit resonance denominators in
all degrees $|m| \ge 2$. -/
theorem SatisfiesSiegelBoundWith.hasUnitResonanceDenoms {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) : HasUnitResonanceDenoms eig :=
  h.isNonResonant.hasUnitResonanceDenoms

/-- Any eigenvalue tuple satisfying the Siegel–Diophantine condition is non-resonant. -/
theorem SatisfiesSiegelCondition.isNonResonant {eig : ι → K}
    (h : SatisfiesSiegelCondition eig) : IsNonResonant eig :=
  let ⟨_, _, hCα⟩ := h
  hCα.isNonResonant

/-- Any eigenvalue tuple satisfying the Siegel–Diophantine condition has unit resonance
denominators in all degrees $|m| \ge 2$. -/
theorem SatisfiesSiegelCondition.hasUnitResonanceDenoms {eig : ι → K}
    (h : SatisfiesSiegelCondition eig) : HasUnitResonanceDenoms eig :=
  h.isNonResonant.hasUnitResonanceDenoms

/-- Inverse small-divisor bound: if $\lambda : \iota \to K$ satisfies the $(C, \alpha)$-Siegel
bound, then $\|\Delta_{m, j}(\lambda)^{-1}\| < C^{-1} |m|^\alpha$ for all $|m| \ge 2$ and all
$j \in \iota$. -/
theorem SatisfiesSiegelBoundWith.norm_inv_resonanceDenom_lt {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) {m : ι → ℕ} (hm : 2 ≤ multiIndexDegree m) (j : ι) :
    ‖(resonanceDenom eig m j)⁻¹‖ < C⁻¹ * (multiIndexDegree m : ℝ) ^ α := by
  have hm_pos : (0 : ℝ) < (multiIndexDegree m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hm
  have hpos : 0 < C * (multiIndexDegree m : ℝ) ^ (-α) :=
    mul_pos h.C_pos (Real.rpow_pos_of_pos hm_pos (-α))
  rw [norm_inv]
  calc ‖resonanceDenom eig m j‖⁻¹
      < (C * (multiIndexDegree m : ℝ) ^ (-α))⁻¹ := inv_strictAnti₀ hpos (h.bound hm j)
    _ = C⁻¹ * (multiIndexDegree m : ℝ) ^ α := by
      rw [mul_inv, ← Real.rpow_neg (le_of_lt hm_pos), neg_neg]

/-- Single-step Cauchy coefficient estimate: if $\lambda : \iota \to K$ satisfies the
$(C, \alpha)$-Siegel bound, $u \in K^\times$ represents $\Delta_{m, j}(\lambda)$ at $|m| \ge 2$,
and $\|b\| \le A B^{|m|} |m|^{-\alpha}$, then $\|u^{-1} b\| \le C^{-1} A B^{|m|}$. -/
theorem SatisfiesSiegelBoundWith.norm_formalLinearizerStep_le {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) {m : ι → ℕ} (hm : 2 ≤ multiIndexDegree m) (j : ι)
    (u : Kˣ) (hu : (u : K) = resonanceDenom eig m j) (rhs : K) {A B : ℝ}
    (hrhs : ‖rhs‖ ≤ A * B ^ multiIndexDegree m * (multiIndexDegree m : ℝ) ^ (-α)) :
    ‖formalLinearizerStep u rhs‖ ≤ C⁻¹ * A * B ^ multiIndexDegree m := by
  have hm_pos : (0 : ℝ) < (multiIndexDegree m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hm
  have hinv_le : ‖(↑u⁻¹ : K)‖ ≤ C⁻¹ * (multiIndexDegree m : ℝ) ^ α := by
    rw [Units.val_inv_eq_inv_val, hu]
    exact le_of_lt (h.norm_inv_resonanceDenom_lt hm j)
  have hrpow_cancel : (multiIndexDegree m : ℝ) ^ α * (multiIndexDegree m : ℝ) ^ (-α) = 1 := by
    rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero]
  rw [formalLinearizerStep_apply, norm_mul]
  calc ‖(↑u⁻¹ : K)‖ * ‖rhs‖
      ≤ (C⁻¹ * (multiIndexDegree m : ℝ) ^ α) *
          (A * B ^ multiIndexDegree m * (multiIndexDegree m : ℝ) ^ (-α)) :=
        mul_le_mul hinv_le hrhs (norm_nonneg rhs)
          (mul_nonneg (inv_nonneg.mpr (le_of_lt h.C_pos)) (Real.rpow_nonneg (le_of_lt hm_pos) α))
    _ = C⁻¹ * A * B ^ multiIndexDegree m *
          ((multiIndexDegree m : ℝ) ^ α * (multiIndexDegree m : ℝ) ^ (-α)) := by ring
    _ = C⁻¹ * A * B ^ multiIndexDegree m := by rw [hrpow_cancel, mul_one]

/-- Under a $(C, \alpha)$-Siegel bound, for any formal power series map $f$ fixing the origin with
diagonal linear part $\lambda$, `formalLinearizer eig f` is a normalized formal linearizer solving
$h_j(\lambda X) = f_j(h(X))$ in `MvPowerSeries ι K`. -/
theorem SatisfiesSiegelBoundWith.isFormalLinearizer_formalLinearizer {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) (f : ι → MvPowerSeries ι K) [IsTangentToDiagonal eig f] :
    IsFormalLinearizer eig f (formalLinearizer eig f) :=
  h.isNonResonant.isFormalLinearizer_formalLinearizer f

/-- Every coefficient of `formalLinearizer eig f j` in total degree $< 2$ has norm at most $1$. -/
lemma norm_coeff_formalLinearizer_of_lt_two_le_one (eig : ι → K) (f : ι → MvPowerSeries ι K)
    (j : ι) {d : ι →₀ ℕ} (hd : d.degree < 2) :
    ‖MvPowerSeries.coeff d (formalLinearizer eig f j)‖ ≤ 1 := by
  rw [coeff_formalLinearizer_of_lt_two eig f j hd]
  classical
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · exact le_of_eq norm_one
  · simp

/-- Siegel–Herman–Yoccoz coefficient bound in degree $\deg(d) \ge 2$: if $\lambda : \iota \to K$
satisfies the $(C, \alpha)$-Siegel bound, $f$ has diagonal linear part $\lambda$, and the degree-$d$
coefficient of $(f_j - \lambda_j X_j) \circ h$ has norm at most $A B^{\deg(d)} \deg(d)^{-\alpha}$,
then the degree-$d$ coefficient of $h_j$ has norm at most $C^{-1} A B^{\deg(d)}$. -/
theorem SatisfiesSiegelBoundWith.norm_coeff_formalLinearizer_le_of_two_le {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) (f : ι → MvPowerSeries ι K)
    [IsTangentToDiagonal eig f] (j : ι) {d : ι →₀ ℕ} (hd : 2 ≤ d.degree) {A B : ℝ}
    (hobs : ‖MvPowerSeries.coeff d
        (MvPowerSeries.subst (formalLinearizer eig f) (nonlinearPart eig f j))‖ ≤
      A * B ^ d.degree * (d.degree : ℝ) ^ (-α)) :
    ‖MvPowerSeries.coeff d (formalLinearizer eig f j)‖ ≤ C⁻¹ * A * B ^ d.degree := by
  have hm2 : 2 ≤ multiIndexDegree (fun i ↦ d i) := by
    rwa [multiIndexDegree_finsupp_eq_degree]
  have hne : resonanceDenom eig (fun i ↦ d i) j ≠ 0 := h.resonanceDenom_ne_zero hm2 j
  rw [Dynamics.coeff_formalLinearizer_of_two_le eig f j hd (Units.mk0 _ hne) rfl]
  have hrhs : ‖MvPowerSeries.coeff d
        (MvPowerSeries.subst (formalLinearizer eig f) (nonlinearPart eig f j))‖ ≤
      A * B ^ multiIndexDegree (fun i ↦ d i) *
        (multiIndexDegree (fun i ↦ d i) : ℝ) ^ (-α) := by
    rwa [multiIndexDegree_finsupp_eq_degree]
  simpa only [multiIndexDegree_finsupp_eq_degree] using
    h.norm_formalLinearizerStep_le hm2 j (Units.mk0 _ hne) rfl _ hrhs

/-- All-degree Siegel–Herman–Yoccoz Cauchy coefficient bound: if $\lambda : \iota \to K$ satisfies
the $(C, \alpha)$-Siegel bound, $f$ has diagonal linear part $\lambda$, $C^{-1} A \ge 1$, $B \ge 1$,
and $\|\mathrm{coeff}_d((f_j - \lambda_j X_j) \circ h)\| \le A B^{\deg(d)} \deg(d)^{-\alpha}$ for
all $\deg(d) \ge 2$, then $\|\mathrm{coeff}_d(h_j)\| \le C^{-1} A B^{\deg(d)}$ holds for every
multi-index $d : \iota \to_0 \mathbb{N}$. -/
theorem SatisfiesSiegelBoundWith.norm_coeff_formalLinearizer_le {eig : ι → K} {C α : ℝ}
    (h : SatisfiesSiegelBoundWith eig C α) (f : ι → MvPowerSeries ι K)
    [IsTangentToDiagonal eig f] (j : ι) {A B : ℝ} (hCA : 1 ≤ C⁻¹ * A) (hB : 1 ≤ B)
    (hobs : ∀ d : ι →₀ ℕ, 2 ≤ d.degree →
      ‖MvPowerSeries.coeff d
          (MvPowerSeries.subst (formalLinearizer eig f) (nonlinearPart eig f j))‖ ≤
        A * B ^ d.degree * (d.degree : ℝ) ^ (-α))
    (d : ι →₀ ℕ) :
    ‖MvPowerSeries.coeff d (formalLinearizer eig f j)‖ ≤ C⁻¹ * A * B ^ d.degree := by
  by_cases hlt : d.degree < 2
  · calc ‖MvPowerSeries.coeff d (formalLinearizer eig f j)‖
        ≤ 1 * 1 := by
          rw [mul_one]
          exact norm_coeff_formalLinearizer_of_lt_two_le_one eig f j hlt
      _ ≤ (C⁻¹ * A) * B ^ d.degree :=
        mul_le_mul hCA (one_le_pow₀ hB) zero_le_one (le_trans zero_le_one hCA)
  · exact h.norm_coeff_formalLinearizer_le_of_two_le f j (not_lt.mp hlt) (hobs d (not_lt.mp hlt))

/-- Multiplicativity of the norm on `Dynamics.multiIndexMonomial`:
$\|\prod_i x_i^{m_i}\| = \prod_i \|x_i\|^{m_i}$. -/
@[simp, grind =]
lemma norm_multiIndexMonomial (x : ι → K) (m : ι → ℕ) :
    ‖multiIndexMonomial x m‖ = multiIndexMonomial (fun i ↦ ‖x i‖) m := by
  simp [multiIndexMonomial_def, norm_prod]

private lemma pow_multiIndexDegree_mul_norm_multiIndexMonomial (B : ℝ) (x : ι → K) (m : ι → ℕ) :
    B ^ multiIndexDegree m * ‖multiIndexMonomial x m‖ = ∏ i : ι, (B * ‖x i‖) ^ m i := by
  rw [norm_multiIndexMonomial, multiIndexMonomial_def, multiIndexDegree_def,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (mul_pow B ‖x i‖ (m i)).symm

private lemma summable_prod_pow_fin_of_lt_one :
    ∀ {n : ℕ} {q : Fin n → ℝ}, (∀ i, 0 ≤ q i) → (∀ i, q i < 1) →
      Summable (fun m : Fin n → ℕ ↦ ∏ i : Fin n, q i ^ m i)
  | 0, _, _, _ => (hasSum_fintype _).summable
  | n + 1, q, hq0, hq1 => by
    have hprod := Summable.mul_of_nonneg (summable_geometric_of_lt_one (hq0 0) (hq1 0))
      (summable_prod_pow_fin_of_lt_one (fun i ↦ hq0 i.succ) (fun i ↦ hq1 i.succ))
      (fun k ↦ pow_nonneg (hq0 0) k)
      (fun m ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hq0 i.succ) (m i))
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) := (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)).symm
    refine ((Equiv.summable_iff e).mpr hprod).congr fun m ↦ ?_
    simp only [Function.comp_apply, e, Fin.consEquiv_symm_apply, Fin.prod_univ_succ]
    rfl

private lemma summable_prod_pow_of_lt_one {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i < 1) :
    Summable (fun m : ι → ℕ ↦ ∏ i : ι, q i ^ m i) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hfin : Summable (fun m' : Fin (Fintype.card ι) → ℕ ↦
      ∏ j : Fin (Fintype.card ι), (q (e.symm j)) ^ m' j) :=
    summable_prod_pow_fin_of_lt_one (fun j ↦ hq0 (e.symm j)) (fun j ↦ hq1 (e.symm j))
  let em : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  refine ((Equiv.summable_iff em).mpr hfin).congr fun m ↦ ?_
  simp only [Function.comp_apply, em, Equiv.arrowCongr_apply, Equiv.refl_apply]
  exact Equiv.prod_comp e.symm fun i ↦ q i ^ m i

private lemma summable_finsupp_of_bounded_above_two (M : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i < 1) (g : (ι →₀ ℕ) → ℝ)
    (hg_nonneg : ∀ d, 0 ≤ g d)
    (hg : ∀ d : ι →₀ ℕ, 2 ≤ d.degree → g d ≤ max M 0 * ∏ i : ι, q i ^ d i) :
    Summable g := by
  have hmaj : Summable (fun d : ι →₀ ℕ ↦ max M 0 * ∏ i : ι, q i ^ d i) := by
    let e : (ι →₀ ℕ) ≃ (ι → ℕ) := Finsupp.equivFunOnFinite
    have hpi := (summable_prod_pow_of_lt_one hq0 hq1).mul_left (max M 0)
    refine ((Equiv.summable_iff e).mpr hpi).congr fun d ↦ ?_
    simp [e]
  refine Summable.of_norm_bounded_eventually hmaj ?_
  rw [Filter.eventually_cofinite]
  refine (Finsupp.finite_of_degree_lt 2).subset fun d hd ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hd ⊢
  by_contra hge
  refine not_le_of_gt hd ?_
  rw [Real.norm_of_nonneg (hg_nonneg d)]
  exact hg d (not_lt.mp hge)

end SiegelDiophantineCondition

section PolydiscMajorantSummability

variable {ι K : Type*} [Finite ι] [NormedField K]

/-- Radial majorant summability for any multivariate formal power series on a finite index type
$\iota$ whose coefficients in total degree $\ge 2$ satisfy a geometric bound
$\|\mathrm{coeff}_d(\varphi)\| \le M B^{\deg(d)}$ ($B > 0$):
$\sum_d \|\mathrm{coeff}_d(\varphi)\| r^{\deg(d)}$ is summable whenever $0 \le r < B^{-1}$. -/
lemma summable_norm_series_mul_pow_of_coeff_bound (φ : MvPowerSeries ι K) {M B : ℝ} (hB : 0 < B)
    (hφ : ∀ d : ι →₀ ℕ, 2 ≤ d.degree → ‖MvPowerSeries.coeff d φ‖ ≤ M * B ^ d.degree)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < B⁻¹) :
    Summable (fun d : ι →₀ ℕ ↦ ‖MvPowerSeries.coeff d φ‖ * r ^ d.degree) := by
  cases nonempty_fintype ι
  have hq0 : ∀ _ : ι, 0 ≤ B * r := fun _ ↦ mul_nonneg (le_of_lt hB) hr0
  have hq1 : ∀ _ : ι, B * r < 1 := fun _ ↦ by
    simpa [mul_inv_cancel₀ (ne_of_gt hB)] using mul_lt_mul_of_pos_left hr hB
  refine summable_finsupp_of_bounded_above_two M hq0 hq1 _
    (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)) fun d hd ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_trans (hφ d hd)
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (pow_nonneg (le_of_lt hB) _)))
    (pow_nonneg hr0 _)

/-- Open-polydisc monomial norm summability for any multivariate formal power series on a finite
index type $\iota$ whose coefficients in total degree $\ge 2$ satisfy
$\|\mathrm{coeff}_d(\varphi)\| \le M B^{\deg(d)}$ ($B > 0$):
$\sum_d \|\mathrm{coeff}_d(\varphi) x^d\|$ is summable whenever $\|x_i\| < B^{-1}$ for all
$i \in \iota$. -/
lemma summable_norm_series_mul_prod_of_coeff_bound (φ : MvPowerSeries ι K) {M B : ℝ} (hB : 0 < B)
    (hφ : ∀ d : ι →₀ ℕ, 2 ≤ d.degree → ‖MvPowerSeries.coeff d φ‖ ≤ M * B ^ d.degree)
    {x : ι → K} (hx : ∀ i : ι, ‖x i‖ < B⁻¹) :
    Summable (fun d : ι →₀ ℕ ↦
      ‖MvPowerSeries.coeff d φ * d.prod (fun i k ↦ x i ^ k)‖) := by
  cases nonempty_fintype ι
  have hq0 : ∀ i : ι, 0 ≤ B * ‖x i‖ := fun i ↦ mul_nonneg (le_of_lt hB) (norm_nonneg _)
  have hq1 : ∀ i : ι, B * ‖x i‖ < 1 := fun i ↦ by
    simpa [mul_inv_cancel₀ (ne_of_gt hB)] using mul_lt_mul_of_pos_left (hx i) hB
  refine summable_finsupp_of_bounded_above_two M hq0 hq1 _
    (fun _ ↦ norm_nonneg _) fun d hd ↦ ?_
  rw [norm_mul, ← multiIndexMonomial_finsupp,
    ← pow_multiIndexDegree_mul_norm_multiIndexMonomial B x (fun i ↦ d i),
    multiIndexDegree_finsupp_eq_degree, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_trans (hφ d hd)
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (pow_nonneg (le_of_lt hB) _)))
    (norm_nonneg _)

end PolydiscMajorantSummability

section SiegelPolydiscSummability

variable {ι K : Type*} [Fintype ι] [NormedField K]

/-- Real radial majorant summability of `formalLinearizer eig f` under a $(C, \alpha)$-Siegel
bound: when $B > 0$ and
$\|\mathrm{coeff}_d((f_j - \lambda_j X_j) \circ h)\| \le A B^{\deg(d)} \deg(d)^{-\alpha}$ for all
$\deg(d) \ge 2$, the radial series $\sum_d \|\mathrm{coeff}_d(h_j)\| r^{\deg(d)}$ is summable for
every $0 \le r < B^{-1}$. -/
theorem SatisfiesSiegelBoundWith.summable_norm_coeff_formalLinearizer_mul_pow {eig : ι → K}
    {C α : ℝ} (h : SatisfiesSiegelBoundWith eig C α) (f : ι → MvPowerSeries ι K)
    [IsTangentToDiagonal eig f] (j : ι) {A B : ℝ} (hB : 0 < B)
    (hobs : ∀ d : ι →₀ ℕ, 2 ≤ d.degree →
      ‖MvPowerSeries.coeff d
          (MvPowerSeries.subst (formalLinearizer eig f) (nonlinearPart eig f j))‖ ≤
        A * B ^ d.degree * (d.degree : ℝ) ^ (-α))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < B⁻¹) :
    Summable (fun d : ι →₀ ℕ ↦
      ‖MvPowerSeries.coeff d (formalLinearizer eig f j)‖ * r ^ d.degree) :=
  summable_norm_series_mul_pow_of_coeff_bound (formalLinearizer eig f j) hB
    (fun d hd ↦ h.norm_coeff_formalLinearizer_le_of_two_le f j hd (hobs d hd)) hr0 hr

/-- Positive-radius polydisc monomial norm summability of `formalLinearizer eig f` under a
$(C, \alpha)$-Siegel bound: when $B > 0$ and
$\|\mathrm{coeff}_d((f_j - \lambda_j X_j) \circ h)\| \le A B^{\deg(d)} \deg(d)^{-\alpha}$ for all
$\deg(d) \ge 2$, the monomial norm series $\sum_d \|\mathrm{coeff}_d(h_j) x^d\|$ is summable
whenever $\|x_i\| < B^{-1}$ for all $i \in \iota$. -/
theorem SatisfiesSiegelBoundWith.summable_norm_coeff_formalLinearizer_mul_prod {eig : ι → K}
    {C α : ℝ} (h : SatisfiesSiegelBoundWith eig C α) (f : ι → MvPowerSeries ι K)
    [IsTangentToDiagonal eig f] (j : ι) {A B : ℝ} (hB : 0 < B)
    (hobs : ∀ d : ι →₀ ℕ, 2 ≤ d.degree →
      ‖MvPowerSeries.coeff d
          (MvPowerSeries.subst (formalLinearizer eig f) (nonlinearPart eig f j))‖ ≤
        A * B ^ d.degree * (d.degree : ℝ) ^ (-α))
    {x : ι → K} (hx : ∀ i : ι, ‖x i‖ < B⁻¹) :
    Summable (fun d : ι →₀ ℕ ↦
      ‖MvPowerSeries.coeff d (formalLinearizer eig f j) * d.prod (fun i k ↦ x i ^ k)‖) :=
  summable_norm_series_mul_prod_of_coeff_bound (formalLinearizer eig f j) hB
    (fun d hd ↦ h.norm_coeff_formalLinearizer_le_of_two_le f j hd (hobs d hd)) hx

/-- Over a complete normed field $K$, under a $(C, \alpha)$-Siegel bound with $B > 0$ and
$\|\mathrm{coeff}_d((f_j - \lambda_j X_j) \circ h)\| \le A B^{\deg(d)} \deg(d)^{-\alpha}$ for all
$\deg(d) \ge 2$, the evaluated monomial series $\sum_d \mathrm{coeff}_d(h_j) x^d$ converges in $K$
on the open polydisc $\|x_i\| < B^{-1}$ ($\forall i \in \iota$). -/
theorem SatisfiesSiegelBoundWith.summable_eval_formalLinearizer [CompleteSpace K] {eig : ι → K}
    {C α : ℝ} (h : SatisfiesSiegelBoundWith eig C α) (f : ι → MvPowerSeries ι K)
    [IsTangentToDiagonal eig f] (j : ι) {A B : ℝ} (hB : 0 < B)
    (hobs : ∀ d : ι →₀ ℕ, 2 ≤ d.degree →
      ‖MvPowerSeries.coeff d
          (MvPowerSeries.subst (formalLinearizer eig f) (nonlinearPart eig f j))‖ ≤
        A * B ^ d.degree * (d.degree : ℝ) ^ (-α))
    {x : ι → K} (hx : ∀ i : ι, ‖x i‖ < B⁻¹) :
    Summable (fun d : ι →₀ ℕ ↦
      MvPowerSeries.coeff d (formalLinearizer eig f j) * d.prod (fun i k ↦ x i ^ k)) :=
  Summable.of_norm (h.summable_norm_coeff_formalLinearizer_mul_prod f j hB hobs hx)

/-- Any eigenvalue tuple $\lambda : \iota \to K$ whose resonance denominators in total degrees
$|m| \ge 2$ are bounded below in norm by $C > 0$ is non-resonant. -/
lemma isNonResonant_of_le_norm_resonanceDenom {eig : ι → K} {C : ℝ} (hC : 0 < C)
    (hdenom : ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, C ≤ ‖resonanceDenom eig m j‖) :
    IsNonResonant eig :=
  isNonResonant_iff.mpr fun m hm j ↦
    norm_pos_iff.mp (lt_of_lt_of_le hC (hdenom m hm j))

end SiegelPolydiscSummability

section SiegelExpandingAndWitnesses

/-- Every uniform expanding eigenvalue tuple $\lambda_i = \mu$ with $\|\mu\| \ge 2$ over a normed
field $K$ on a finite index type $\iota$ satisfies the $(1, 1)$-Siegel bound. -/
theorem satisfiesSiegelBoundWith_const_of_two_le_norm (ι : Type*) [Fintype ι] {K : Type*}
    [NormedField K] {μ : K} (hμ : 2 ≤ ‖μ‖) :
    SatisfiesSiegelBoundWith (fun _ : ι ↦ μ) 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, fun m hm j ↦ ?_⟩
  rw [resonanceDenom_const]
  have hd_ge_one : (1 : ℝ) ≤ (multiIndexDegree m : ℝ) := by
    exact_mod_cast le_trans (by decide : 1 ≤ 2) hm
  have hrpow_le : (multiIndexDegree m : ℝ) ^ (-1 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd_ge_one (by norm_num)
  have hμ_nonneg : 0 ≤ ‖μ‖ := le_trans (by norm_num) hμ
  have hpow_ge : 2 * ‖μ‖ ≤ ‖μ‖ ^ multiIndexDegree m := by
    rcases Nat.exists_eq_add_of_le hm with ⟨k, hk⟩
    rw [hk]
    calc 2 * ‖μ‖ = 1 * (2 * ‖μ‖) := by ring
      _ ≤ ‖μ‖ ^ k * (‖μ‖ * ‖μ‖) := mul_le_mul (one_le_pow₀ (le_trans (by norm_num) hμ))
          (mul_le_mul_of_nonneg_right hμ hμ_nonneg) (by linarith) (pow_nonneg hμ_nonneg k)
      _ = ‖μ‖ ^ (2 + k) := by ring
  have hnorm_sub : ‖μ‖ ^ multiIndexDegree m - ‖μ‖ ≤ ‖μ ^ multiIndexDegree m - μ‖ := by
    rw [← norm_pow]
    exact norm_sub_norm_le (μ ^ multiIndexDegree m) μ
  linarith

/-- On any finite index type $\iota$, the constant expanding tuple
$\lambda = (2, \dots, 2) : \iota \to \mathbb{R}$ satisfies the Siegel–Diophantine condition. -/
theorem satisfiesSiegelCondition_const_two_real (ι : Type*) [Fintype ι] :
    SatisfiesSiegelCondition (fun _ : ι ↦ (2 : ℝ)) :=
  ⟨1, 1, satisfiesSiegelBoundWith_const_of_two_le_norm ι (by norm_num)⟩

/-- On any nonempty finite index type $\iota$, the constant unit tuple
$\lambda = (1, \dots, 1) : \iota \to \mathbb{R}$ fails every $(C, \alpha)$-Siegel bound. -/
theorem not_satisfiesSiegelBoundWith_const_one_real {ι : Type*} [Fintype ι] [Nonempty ι]
    (C α : ℝ) :
    ¬ SatisfiesSiegelBoundWith (fun _ : ι ↦ (1 : ℝ)) C α :=
  fun h ↦ not_isNonResonant_const_one h.isNonResonant

/-- On any nonempty finite index type $\iota$, the constant unit tuple
$\lambda = (1, \dots, 1) : \iota \to \mathbb{R}$ fails the Siegel–Diophantine condition. -/
theorem not_satisfiesSiegelCondition_const_one_real {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ SatisfiesSiegelCondition (fun _ : ι ↦ (1 : ℝ)) :=
  fun h ↦ not_isNonResonant_const_one h.isNonResonant

end SiegelExpandingAndWitnesses

section UltrametricSquareBound

variable {ι K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Combinatorial-factor-free ultrametric square bound: over an ultrametric normed field $K$ and
any index type $\iota$, for any constant-free formal power series
$\varphi \in K[[X_i : i \in \iota]]$, $M \ge 0$, and $d : \iota \to_0 \mathbb{N}$ with
$\deg(d) \ge 2$, if $\|\mathrm{coeff}_{d'}(\varphi)\| \le M^{\deg(d') - 1}$ for all
$1 \le \deg(d') < \deg(d)$, then $\|\mathrm{coeff}_d(\varphi^2)\| \le M^{\deg(d) - 2}$. -/
theorem norm_coeff_sq_le_of_ultrametric (φ : MvPowerSeries ι K)
    (hφ0 : MvPowerSeries.constantCoeff φ = 0) {d : ι →₀ ℕ} (hd : 2 ≤ d.degree)
    {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ d' : ι →₀ ℕ, 1 ≤ d'.degree → d'.degree < d.degree →
      ‖MvPowerSeries.coeff d' φ‖ ≤ M ^ (d'.degree - 1)) :
    ‖MvPowerSeries.coeff d (φ ^ 2)‖ ≤ M ^ (d.degree - 2) := by
  classical
  rw [sq, MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM _) fun p hp ↦ ?_
  have hdeg : p.1.degree + p.2.degree = d.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hp]
  by_cases hp1 : p.1 = 0
  · rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hφ0, zero_mul, norm_zero]
    exact pow_nonneg hM _
  · by_cases hp2 : p.2 = 0
    · rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hφ0, mul_zero, norm_zero]
      exact pow_nonneg hM _
    · have hp1_pos : 1 ≤ p.1.degree :=
        Nat.pos_of_ne_zero fun h0 ↦ hp1 ((Finsupp.degree_eq_zero_iff p.1).mp h0)
      have hp2_pos : 1 ≤ p.2.degree :=
        Nat.pos_of_ne_zero fun h0 ↦ hp2 ((Finsupp.degree_eq_zero_iff p.2).mp h0)
      have hexp : (p.1.degree - 1) + (p.2.degree - 1) = d.degree - 2 := by omega
      rw [norm_mul, ← hexp, pow_add]
      exact mul_le_mul (hφ p.1 hp1_pos (by omega)) (hφ p.2 hp2_pos (by omega))
        (norm_nonneg _) (pow_nonneg hM _)

end UltrametricSquareBound

section UltrametricLinearization

variable {ι K : Type*} [Fintype ι] [NormedField K] [IsUltrametricDist K]

/-- Unconditional ultrametric small-divisor bound for quadratic formal power series linearization:
over an ultrametric normed field $K$, if $\|\Delta_{m, j}(\lambda)\| \ge C > 0$ for all $|m| \ge 2$
and all $j \in \iota$, then the canonical formal linearizer $h$ of
$f_j(X) = \lambda_j X_j + X_j^2$ satisfies
$\|\mathrm{coeff}_d(h_j)\| \le (\max(1, C^{-1}))^{\deg(d) - 1}$ for every $d : \iota \to_0
\mathbb{N}$ with $\deg(d) \ge 1$. -/
theorem norm_coeff_quadraticFormalLinearizer_le_pow_sub_one_of_ultrametric
    {eig : ι → K} {C : ℝ} (hC : 0 < C)
    (hdenom : ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, C ≤ ‖resonanceDenom eig m j‖)
    (j : ι) {d : ι →₀ ℕ} (hd : 1 ≤ d.degree) :
    ‖MvPowerSeries.coeff d (formalLinearizer eig (quadraticSeries eig) j)‖ ≤
      (max 1 C⁻¹) ^ (d.degree - 1) := by
  have heig : IsNonResonant eig := isNonResonant_of_le_norm_resonanceDenom hC hdenom
  have hM_nonneg : 0 ≤ max 1 C⁻¹ := le_trans zero_le_one (le_max_left 1 C⁻¹)
  suffices hind : ∀ k : ℕ, 1 ≤ k → ∀ d' : ι →₀ ℕ, d'.degree = k →
      ‖MvPowerSeries.coeff d' (formalLinearizer eig (quadraticSeries eig) j)‖ ≤
        (max 1 C⁻¹) ^ (k - 1) from
    hind d.degree hd d rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 d' hd'
    by_cases hk2 : k < 2
    · have hk_eq : k = 1 := by omega
      rw [hk_eq, Nat.sub_self, pow_zero]
      exact norm_coeff_formalLinearizer_of_lt_two_le_one eig (quadraticSeries eig) j (by omega)
    · have hd2 : 2 ≤ d'.degree := by omega
      have hm2 : 2 ≤ multiIndexDegree (fun i ↦ d' i) := by
        rwa [multiIndexDegree_finsupp_eq_degree]
      have hinv : ‖(resonanceDenom eig (fun i ↦ d' i) j)⁻¹‖ ≤ max 1 C⁻¹ := by
        rw [norm_inv]
        exact le_trans (inv_anti₀ hC (hdenom _ hm2 j)) (le_max_right 1 C⁻¹)
      have hsq : ‖MvPowerSeries.coeff d'
          ((formalLinearizer eig (quadraticSeries eig) j) ^ 2)‖ ≤
            (max 1 C⁻¹) ^ (d'.degree - 2) :=
        norm_coeff_sq_le_of_ultrametric (formalLinearizer eig (quadraticSeries eig) j)
          (IsTangentToIdentity.constantCoeff_eq_zero j) hd2 hM_nonneg
          fun d₁ hd₁_pos hd₁_lt ↦ ih d₁.degree (hd' ▸ hd₁_lt) hd₁_pos d₁ rfl
      rw [← hd']
      rw [heig.coeff_formalLinearizer_of_two_le (quadraticSeries eig) j hd2,
        subst_nonlinearPart_quadraticSeries IsTangentToIdentity.hasSubst, norm_mul]
      calc ‖(resonanceDenom eig (fun i ↦ d' i) j)⁻¹‖ *
            ‖MvPowerSeries.coeff d' ((formalLinearizer eig (quadraticSeries eig) j) ^ 2)‖
          ≤ (max 1 C⁻¹) * (max 1 C⁻¹) ^ (d'.degree - 2) :=
            mul_le_mul hinv hsq (norm_nonneg _) hM_nonneg
        _ = (max 1 C⁻¹) ^ (d'.degree - 1) := by
          have hexp : (d'.degree - 2) + 1 = d'.degree - 1 := by omega
          rw [mul_comm, ← pow_succ, hexp]

/-- Unconditional all-degree ultrametric bound for quadratic formal linearization: for every
multi-index $d : \iota \to_0 \mathbb{N}$,
$\|\mathrm{coeff}_d(h_j)\| \le (\max(1, C^{-1}))^{\deg(d)}$. -/
theorem norm_coeff_quadraticFormalLinearizer_le_pow_of_ultrametric
    {eig : ι → K} {C : ℝ} (hC : 0 < C)
    (hdenom : ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, C ≤ ‖resonanceDenom eig m j‖)
    (j : ι) (d : ι →₀ ℕ) :
    ‖MvPowerSeries.coeff d (formalLinearizer eig (quadraticSeries eig) j)‖ ≤
      (max 1 C⁻¹) ^ d.degree := by
  rcases Nat.eq_zero_or_pos d.degree with hd0 | hd1
  · have hzero : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hd0
    rw [hzero, IsTangentToIdentity.coeff_zero_eq_zero j, map_zero, norm_zero, pow_zero]
    exact zero_le_one
  · exact le_trans
      (norm_coeff_quadraticFormalLinearizer_le_pow_sub_one_of_ultrametric hC hdenom j hd1)
      (pow_le_pow_right₀ (le_max_left 1 C⁻¹) (Nat.sub_le _ 1))

/-- Unconditional radial majorant summability of the quadratic formal linearizer over an
ultrametric normed field $K$: whenever $\|\Delta_{m, j}(\lambda)\| \ge C > 0$ for all $|m| \ge 2$
and $0 \le r < (\max(1, C^{-1}))^{-1}$, the series
$\sum_d \|\mathrm{coeff}_d(h_j)\| r^{\deg(d)}$ is summable. -/
theorem summable_norm_coeff_quadraticFormalLinearizer_mul_pow_of_ultrametric
    {eig : ι → K} {C : ℝ} (hC : 0 < C)
    (hdenom : ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, C ≤ ‖resonanceDenom eig m j‖)
    (j : ι) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < (max 1 C⁻¹)⁻¹) :
    Summable (fun d : ι →₀ ℕ ↦
      ‖MvPowerSeries.coeff d (formalLinearizer eig (quadraticSeries eig) j)‖ * r ^ d.degree) := by
  have hM_pos : 0 < max 1 C⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C⁻¹)
  refine summable_norm_series_mul_pow_of_coeff_bound (M := 1)
    (formalLinearizer eig (quadraticSeries eig) j) hM_pos (fun d _ ↦ ?_) hr0 hr
  rw [one_mul]
  exact norm_coeff_quadraticFormalLinearizer_le_pow_of_ultrametric hC hdenom j d

/-- Unconditional open-polydisc monomial majorant summability of the quadratic formal linearizer
over an ultrametric normed field $K$: whenever $\|\Delta_{m, j}(\lambda)\| \ge C > 0$ for all
$|m| \ge 2$ and $\|x_i\| < (\max(1, C^{-1}))^{-1}$ for all $i \in \iota$, the series
$\sum_d \|\mathrm{coeff}_d(h_j) x^d\|$ is summable. -/
theorem summable_norm_coeff_quadraticFormalLinearizer_mul_prod_of_ultrametric
    {eig : ι → K} {C : ℝ} (hC : 0 < C)
    (hdenom : ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, C ≤ ‖resonanceDenom eig m j‖)
    (j : ι) {x : ι → K} (hx : ∀ i : ι, ‖x i‖ < (max 1 C⁻¹)⁻¹) :
    Summable (fun d : ι →₀ ℕ ↦
      ‖MvPowerSeries.coeff d (formalLinearizer eig (quadraticSeries eig) j) *
        d.prod (fun i k ↦ x i ^ k)‖) := by
  have hM_pos : 0 < max 1 C⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C⁻¹)
  refine summable_norm_series_mul_prod_of_coeff_bound (M := 1)
    (formalLinearizer eig (quadraticSeries eig) j) hM_pos (fun d _ ↦ ?_) hx
  rw [one_mul]
  exact norm_coeff_quadraticFormalLinearizer_le_pow_of_ultrametric hC hdenom j d

/-- Over a complete ultrametric normed field $K$, whenever $\|\Delta_{m, j}(\lambda)\| \ge C > 0$
for all $|m| \ge 2$ and $\|x_i\| < (\max(1, C^{-1}))^{-1}$ for all $i \in \iota$, the evaluated
monomial series $\sum_d \mathrm{coeff}_d(h_j) x^d$ of the quadratic formal linearizer converges in
$K$. -/
theorem summable_eval_quadraticFormalLinearizer_of_ultrametric [CompleteSpace K]
    {eig : ι → K} {C : ℝ} (hC : 0 < C)
    (hdenom : ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, C ≤ ‖resonanceDenom eig m j‖)
    (j : ι) {x : ι → K} (hx : ∀ i : ι, ‖x i‖ < (max 1 C⁻¹)⁻¹) :
    Summable (fun d : ι →₀ ℕ ↦
      MvPowerSeries.coeff d (formalLinearizer eig (quadraticSeries eig) j) *
        d.prod (fun i k ↦ x i ^ k)) :=
  Summable.of_norm
    (summable_norm_coeff_quadraticFormalLinearizer_mul_prod_of_ultrametric hC hdenom j hx)

end UltrametricLinearization

section UltrametricProductHelpers

variable {ι K : Type*} [NormedField K] [IsUltrametricDist K]

private lemma norm_coeff_mul_le_of_ultrametric {a b : MvPowerSeries ι K} {R : ℝ} (hR : 0 ≤ R)
    {pa pb m : ℕ}
    (ha : ∀ d', d'.degree ≤ m + pa - 1 →
      ‖MvPowerSeries.coeff d' a‖ ≤ if pa ≤ d'.degree then R ^ (d'.degree - pa) else 0)
    (hb : ∀ d', d'.degree ≤ m + pb - 1 →
      ‖MvPowerSeries.coeff d' b‖ ≤ if pb ≤ d'.degree then R ^ (d'.degree - pb) else 0)
    (hpa : 1 ≤ pa) (hpb : 1 ≤ pb) {d : ι →₀ ℕ} (hd : d.degree ≤ m + (pa + pb) - 1) :
    ‖MvPowerSeries.coeff d (a * b)‖ ≤
      if pa + pb ≤ d.degree then R ^ (d.degree - (pa + pb)) else 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by split_ifs <;> positivity)
    fun p hp ↦ ?_
  have hdeg : p.1.degree + p.2.degree = d.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hp]
  by_cases h1 : p.1.degree < pa
  · have h0 := ha p.1 (by omega)
    rw [ite_eq_right (not_le.mpr h1)] at h0
    rw [norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)), zero_mul, norm_zero]
    split_ifs <;> positivity
  · by_cases h2 : p.2.degree < pb
    · have h0 := hb p.2 (by omega)
      rw [ite_eq_right (not_le.mpr h2)] at h0
      rw [norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)), mul_zero, norm_zero]
      split_ifs <;> positivity
    · have h1' : pa ≤ p.1.degree := not_lt.mp h1
      have h2' : pb ≤ p.2.degree := not_lt.mp h2
      have hna := ha p.1 (by omega); rw [ite_eq_left h1'] at hna
      have hnb := hb p.2 (by omega); rw [ite_eq_left h2'] at hnb
      rw [ite_eq_left (by omega : pa + pb ≤ d.degree), norm_mul,
        ← show (p.1.degree - pa) + (p.2.degree - pb) = d.degree - (pa + pb) by omega, pow_add]
      exact mul_le_mul hna hnb (norm_nonneg _) (pow_nonneg hR _)

private lemma norm_coeff_pow_le_of_ultrametric {h : MvPowerSeries ι K}
    (hh0 : MvPowerSeries.constantCoeff h = 0) {R : ℝ} (hR : 0 ≤ R) {k m : ℕ} (hk : 1 ≤ k)
    (hh : ∀ d' : ι →₀ ℕ, 1 ≤ d'.degree → d'.degree ≤ m →
      ‖MvPowerSeries.coeff d' h‖ ≤ R ^ (d'.degree - 1)) :
    ∀ d : ι →₀ ℕ, d.degree ≤ m + k - 1 →
      ‖MvPowerSeries.coeff d (h ^ k)‖ ≤ if k ≤ d.degree then R ^ (d.degree - k) else 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · intro d hd; rw [pow_one]; split_ifs with h1
      · exact hh d h1 (by omega)
      · rw [(Finsupp.degree_eq_zero_iff d).mp (by omega),
          MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hh0, norm_zero]
    · intro d hd; rw [pow_succ]
      exact norm_coeff_mul_le_of_ultrametric hR (ih hkpos) (fun d' hd' ↦ by
        split_ifs with h1
        · exact hh d' h1 (by omega)
        · rw [(Finsupp.degree_eq_zero_iff d').mp (by omega),
            MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hh0, norm_zero]) hkpos le_rfl hd

private lemma norm_coeff_prod_pow_le_of_ultrametric {h : ι → MvPowerSeries ι K}
    (hh0 : ∀ i, MvPowerSeries.constantCoeff (h i) = 0) {R : ℝ} (hR : 0 ≤ R) {m : ℕ}
    (hh : ∀ i (d' : ι →₀ ℕ), 1 ≤ d'.degree → d'.degree ≤ m →
      ‖MvPowerSeries.coeff d' (h i)‖ ≤ R ^ (d'.degree - 1)) :
    ∀ (s : Finset ι) (e : ι →₀ ℕ), 1 ≤ ∑ i ∈ s, e i →
      ∀ d : ι →₀ ℕ, d.degree ≤ m + (∑ i ∈ s, e i) - 1 →
        ‖MvPowerSeries.coeff d (∏ i ∈ s, h i ^ e i)‖ ≤
          if ∑ i ∈ s, e i ≤ d.degree then R ^ (d.degree - ∑ i ∈ s, e i) else 0 := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty => intro _ h1; simp at h1
  | @insert a s ha ih =>
    intro e he d hd
    rw [Finset.prod_insert ha]; rw [Finset.sum_insert ha] at he hd ⊢
    rcases Nat.eq_zero_or_pos (e a) with hea | hea
    · rw [hea, zero_add] at hd ⊢; rw [pow_zero, one_mul]; exact ih e (by omega) d hd
    · rcases Nat.eq_zero_or_pos (∑ i ∈ s, e i) with hs0 | hspos
      · have hprod1 : (∏ i ∈ s, h i ^ e i) = 1 := Finset.prod_eq_one fun i hi ↦ by
          rw [Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            hi).trans hs0.le), pow_zero]
        rw [hs0, add_zero] at hd ⊢; rw [hprod1, mul_one]
        exact norm_coeff_pow_le_of_ultrametric (hh0 a) hR hea (hh a) d hd
      · exact norm_coeff_mul_le_of_ultrametric hR (pa := e a) (pb := ∑ i ∈ s, e i)
          (norm_coeff_pow_le_of_ultrametric (hh0 a) hR hea (hh a)) (ih e hspos) hea hspos hd

end UltrametricProductHelpers

section UltrametricGeneralLinearization

variable {ι K : Type*} [Fintype ι] [NormedField K] [IsUltrametricDist K]

/-- Unconditional ultrametric coefficient bound for arbitrary formal power series linearization:
over an ultrametric normed field $K$, if $\|\Delta_{m, j}(\lambda)\| \ge c > 0$ for all $|m| \ge 2$
and $\|\mathrm{coeff}_e(f_j - \lambda_j X_j)\| \le M B^{\deg(e)}$ for all $\deg(e) \ge 2$
($M \ge 1$, $B > 0$), then the canonical formal linearizer $h$ of $f$ satisfies
$\|\mathrm{coeff}_d(h_j)\| \le (\max(1, \max(B, M B^2 / c)))^{\deg(d) - 1}$ for all
$\deg(d) \ge 1$. -/
theorem norm_coeff_formalLinearizer_le_of_ultrametric {eig : ι → K} {c M B : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hB : 0 < B)
    (hdenom : ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, c ≤ ‖resonanceDenom eig m j‖)
    (f : ι → MvPowerSeries ι K) [IsTangentToDiagonal eig f]
    (hf : ∀ (j : ι) (e : ι →₀ ℕ), 2 ≤ e.degree →
      ‖MvPowerSeries.coeff e (nonlinearPart eig f j)‖ ≤ M * B ^ e.degree) :
    ∀ (j : ι) (d : ι →₀ ℕ), 1 ≤ d.degree →
      ‖MvPowerSeries.coeff d (formalLinearizer eig f j)‖ ≤
        (max 1 (max B (M * B ^ 2 / c))) ^ (d.degree - 1) := by
  classical
  have hnonres : IsNonResonant eig := isNonResonant_of_le_norm_resonanceDenom hc hdenom
  set R : ℝ := max 1 (max B (M * B ^ 2 / c))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hBR : B ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hMBR : M * B ^ 2 / c ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  suffices hind : ∀ k : ℕ, 1 ≤ k → ∀ (j : ι) (d : ι →₀ ℕ), d.degree = k →
      ‖MvPowerSeries.coeff d (formalLinearizer eig f j)‖ ≤ R ^ (k - 1) from
    fun j d hd ↦ hind d.degree hd j d rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 j d hd
    by_cases hk2 : k < 2
    · rw [show k = 1 by omega, Nat.sub_self, pow_zero]
      exact norm_coeff_formalLinearizer_of_lt_two_le_one eig f j (by omega)
    · have hd2 : 2 ≤ d.degree := by omega
      have hres_inv : ‖(resonanceDenom eig (fun i ↦ d i) j)⁻¹‖ ≤ c⁻¹ := by
        rw [norm_inv]; exact inv_anti₀ hc (hdenom _ (by rwa [multiIndexDegree_finsupp_eq_degree]) j)
      have hh_lt : ∀ i (d' : ι →₀ ℕ), 1 ≤ d'.degree → d'.degree ≤ d.degree - 1 →
          ‖MvPowerSeries.coeff d' (formalLinearizer eig f i)‖ ≤ R ^ (d'.degree - 1) :=
        fun i d' h1 hle ↦ ih d'.degree (by omega) h1 i d' rfl
      have hsubst : ‖MvPowerSeries.coeff d (MvPowerSeries.subst (formalLinearizer eig f)
          (nonlinearPart eig f j))‖ ≤ c * R ^ (d.degree - 1) := by
        let S : Finset (ι →₀ ℕ) :=
          ((Finset.univ : Finset ι).pi fun _ : ι ↦ Finset.Iic d.degree).image
            (fun g ↦ Finsupp.equivFunOnFinite.symm fun i ↦ g i (Finset.mem_univ i))
        rw [MvPowerSeries.coeff_subst IsTangentToIdentity.hasSubst,
          finsum_eq_sum_of_support_subset (s := S)]
        · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun e _ ↦ ?_
          by_cases he2 : e.degree < 2
          · rw [IsTangentToDiagonal.coeff_nonlinearPart_eq_zero eig f j he2, zero_smul, norm_zero]
            positivity
          · have he_ge2 : 2 ≤ e.degree := not_lt.mp he2
            have he_sum : ∑ i : ι, e i = e.degree := by
              rw [← multiIndexDegree_finsupp_eq_degree, multiIndexDegree_def]
            rw [Finsupp.prod_fintype e _ (fun _ ↦ pow_zero _), smul_eq_mul, norm_mul]
            by_cases hed : e.degree ≤ d.degree
            · have hprod_le : ‖MvPowerSeries.coeff d (∏ i : ι,
                  formalLinearizer eig f i ^ e i)‖ ≤ R ^ (d.degree - e.degree) := by
                simpa [he_sum, hed] using norm_coeff_prod_pow_le_of_ultrametric
                  (IsTangentToIdentity.constantCoeff_eq_zero (h := formalLinearizer eig f))
                  hR0 hh_lt Finset.univ e (by omega) d (by omega)
              have hMB : M * B ^ e.degree ≤ c * R ^ (e.degree - 1) := by
                have hBe : B ^ e.degree = B ^ 2 * B ^ (e.degree - 2) := by
                  rw [← pow_add, show 2 + (e.degree - 2) = e.degree by omega]
                have hRe : R ^ (e.degree - 1) = R * R ^ (e.degree - 2) := by
                  rw [← pow_succ', show e.degree - 2 + 1 = e.degree - 1 by omega]
                have hMBc : M * B ^ 2 ≤ c * R := (div_le_iff₀ hc).mp hMBR |>.trans_eq (mul_comm _ _)
                rw [hBe, hRe, ← mul_assoc, ← mul_assoc c]
                exact mul_le_mul hMBc (pow_le_pow_left₀ hB.le hBR _) (pow_nonneg hB.le _)
                  (mul_nonneg hc.le hR0)
              calc ‖MvPowerSeries.coeff e (nonlinearPart eig f j)‖ *
                    ‖MvPowerSeries.coeff d (∏ i : ι, formalLinearizer eig f i ^ e i)‖
                _ ≤ (M * B ^ e.degree) * R ^ (d.degree - e.degree) :=
                    mul_le_mul (hf j e he_ge2) hprod_le (norm_nonneg _) (by positivity)
                _ ≤ (c * R ^ (e.degree - 1)) * R ^ (d.degree - e.degree) :=
                    mul_le_mul_of_nonneg_right hMB (pow_nonneg hR0 _)
                _ = c * R ^ (d.degree - 1) := by
                    rw [mul_assoc, ← pow_add, show e.degree - 1 + (d.degree - e.degree) =
                      d.degree - 1 by omega]
            · have h0 := norm_coeff_prod_pow_le_of_ultrametric
                (IsTangentToIdentity.constantCoeff_eq_zero (h := formalLinearizer eig f))
                hR0 hh_lt Finset.univ e (by omega) d (by omega)
              rw [he_sum, ite_eq_right hed] at h0
              rw [norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)), norm_zero, mul_zero]; positivity
        · intro e he
          have he_sum : ∑ i : ι, e i = e.degree := by
            rw [← multiIndexDegree_finsupp_eq_degree, multiIndexDegree_def]
          have hed : e.degree ≤ d.degree := by
            by_contra hlt; apply he
            have h0 := norm_coeff_prod_pow_le_of_ultrametric
              (IsTangentToIdentity.constantCoeff_eq_zero (h := formalLinearizer eig f))
              hR0 hh_lt Finset.univ e (by omega) d (by omega)
            rw [he_sum, ite_eq_right hlt] at h0
            dsimp only
            rw [Finsupp.prod_fintype e _ (fun _ ↦ pow_zero _),
              norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)), smul_zero]
          refine Finset.mem_image.mpr ⟨fun i _ ↦ e i, Finset.mem_pi.mpr fun i _ ↦
            Finset.mem_Iic.mpr (le_trans (by
              rw [← he_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i)) hed),
            Finsupp.ext fun i ↦ rfl⟩
      rw [← hd, hnonres.coeff_formalLinearizer_of_two_le f j hd2, norm_mul]
      calc ‖(resonanceDenom eig (fun i ↦ d i) j)⁻¹‖ *
            ‖MvPowerSeries.coeff d (MvPowerSeries.subst (formalLinearizer eig f)
              (nonlinearPart eig f j))‖
        _ ≤ c⁻¹ * (c * R ^ (d.degree - 1)) :=
            mul_le_mul hres_inv hsubst (norm_nonneg _) (inv_nonneg.mpr hc.le)
        _ = R ^ (d.degree - 1) := by field_simp [hc.ne']

/-- Unconditional open-polydisc summability of arbitrary formal power series linearization over a
complete ultrametric normed field $K$: if $\|\Delta_{m, j}(\lambda)\| \ge c > 0$ for all $|m| \ge 2$
and $\|\mathrm{coeff}_e(f_j - \lambda_j X_j)\| \le M B^{\deg(e)}$ for all $\deg(e) \ge 2$
($M \ge 1$, $B > 0$), then the evaluated monomial series of the canonical formal linearizer
converges on the open polydisc $\|x_i\| < (\max(1, \max(B, M B^2 / c)))^{-1}$. -/
theorem summable_eval_formalLinearizer_of_ultrametric [CompleteSpace K] {eig : ι → K} {c M B : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hB : 0 < B)
    (hdenom : ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, c ≤ ‖resonanceDenom eig m j‖)
    (f : ι → MvPowerSeries ι K) [IsTangentToDiagonal eig f]
    (hf : ∀ (j : ι) (e : ι →₀ ℕ), 2 ≤ e.degree →
      ‖MvPowerSeries.coeff e (nonlinearPart eig f j)‖ ≤ M * B ^ e.degree)
    (j : ι) {x : ι → K} (hx : ∀ i : ι, ‖x i‖ < (max 1 (max B (M * B ^ 2 / c)))⁻¹) :
    Summable (fun d : ι →₀ ℕ ↦
      MvPowerSeries.coeff d (formalLinearizer eig f j) * d.prod (fun i k ↦ x i ^ k)) := by
  set R : ℝ := max 1 (max B (M * B ^ 2 / c))
  have hR1 : 1 ≤ R := le_max_left _ _
  refine Summable.of_norm (summable_norm_series_mul_prod_of_coeff_bound (M := 1)
    (formalLinearizer eig f j) (lt_of_lt_of_le zero_lt_one hR1) (fun d hd ↦ ?_) hx)
  rw [one_mul]
  exact (norm_coeff_formalLinearizer_le_of_ultrametric hc hM hB hdenom f hf j d
    (by omega)).trans (pow_le_pow_right₀ hR1 (Nat.sub_le _ 1))

/-- Ultrametric non-unit sphere small-divisor bound: if $\|\lambda_i\| = \rho$ for all $i \in \iota$
with $\rho > 0$ and $\rho \ne 1$, then $\|\Delta_{m, j}(\lambda)\| \ge \rho$ for all $|m| \ge 2$ and
all $j \in \iota$. -/
theorem le_norm_resonanceDenom_of_ultrametric_sphere {eig : ι → K} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_ne : ρ ≠ 1) (heig : ∀ i : ι, ‖eig i‖ = ρ) {m : ι → ℕ}
    (hm : 2 ≤ multiIndexDegree m) (j : ι) :
    ρ ≤ ‖resonanceDenom eig m j‖ := by
  have hmon : ‖multiIndexMonomial eig m‖ = ρ ^ multiIndexDegree m := by
    simp only [multiIndexMonomial_def, norm_prod, norm_pow, heig]
    rw [Finset.prod_pow_eq_pow_sum, ← multiIndexDegree_def]
  have hne : ‖multiIndexMonomial eig m‖ ≠ ‖-eig j‖ := by
    rw [hmon, norm_neg, heig]
    rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
    · have hpow : ρ ^ multiIndexDegree m < ρ ^ 1 :=
        pow_lt_pow_right_of_lt_one₀ hρ_pos hlt (by omega)
      rw [pow_one] at hpow
      exact ne_of_lt hpow
    · have hpow : ρ ^ 1 < ρ ^ multiIndexDegree m :=
        pow_lt_pow_right₀ hgt (by omega)
      rw [pow_one] at hpow
      exact ne_of_gt hpow
  rw [resonanceDenom_def, sub_eq_add_neg,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg, heig]
  exact le_max_right _ _

/-- Any eigenvalue tuple on a non-unit ultrametric sphere $\|\lambda_i\| = \rho$ ($\rho > 0$,
$\rho \ne 1$) satisfies the $(\rho, 1)$-Siegel bound. -/
theorem satisfiesSiegelBoundWith_of_ultrametric_sphere {eig : ι → K} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_ne : ρ ≠ 1) (heig : ∀ i : ι, ‖eig i‖ = ρ) :
    SatisfiesSiegelBoundWith eig ρ 1 := by
  refine ⟨hρ_pos, zero_lt_one, fun m hm j ↦ ?_⟩
  have hd_ge_two : (2 : ℝ) ≤ (multiIndexDegree m : ℝ) := by exact_mod_cast hm
  have hrpow_lt : (multiIndexDegree m : ℝ) ^ (-1 : ℝ) < 1 := by
    rw [Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  exact lt_of_lt_of_le (mul_lt_of_lt_one_right hρ_pos hrpow_lt)
    (le_norm_resonanceDenom_of_ultrametric_sphere hρ_pos hρ_ne heig hm j)

end UltrametricGeneralLinearization

section PadicQuadraticLinearization

/-- Over the $p$-adic field $\mathbb{Q}_p$ ($p$ prime), the uniform contracting tuple
$\lambda = (p, \dots, p) : \iota \to \mathbb{Q}_p$ on any finite index type $\iota$ satisfies the
$(p^{-1}, 1)$-Siegel bound. -/
theorem satisfiesSiegelBoundWith_padic_prime (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] :
    SatisfiesSiegelBoundWith (fun _ : ι ↦ (p : ℚ_[p])) (p : ℝ)⁻¹ 1 := by
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact satisfiesSiegelBoundWith_of_ultrametric_sphere
    (inv_pos.mpr (lt_trans zero_lt_one hp_gt_one))
    (ne_of_lt (inv_lt_one_of_one_lt₀ hp_gt_one))
    fun _ ↦ Padic.norm_p

/-- Over $\mathbb{Q}_p$ ($p$ prime) and any finite index type $\iota$, `formalLinearizer` solves the
normalized formal conjugacy equation $h_j(p X) = f_j(h(X))$ for $f_j(X) = p X_j + X_j^2$ in
`MvPowerSeries ι ℚ_[p]`. -/
theorem isFormalLinearizer_quadraticSeries_padic (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] :
    IsFormalLinearizer (fun _ : ι ↦ (p : ℚ_[p]))
      (quadraticSeries (fun _ : ι ↦ (p : ℚ_[p])))
      (formalLinearizer (fun _ : ι ↦ (p : ℚ_[p]))
        (quadraticSeries (fun _ : ι ↦ (p : ℚ_[p])))) :=
  (satisfiesSiegelBoundWith_padic_prime p ι).isFormalLinearizer_formalLinearizer _

/-- Over $\mathbb{Q}_p$ ($p$ prime) and any finite index type $\iota$, the canonical formal
linearizer of $f_j(X) = p X_j + X_j^2$ has radially summable majorant series
$\sum_d \|\mathrm{coeff}_d(h_j)\|_p r^{\deg(d)}$ for every $0 \le r < p^{-1}$. -/
theorem summable_quadraticFormalLinearizer_padic (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι]
    (j : ι) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < (p : ℝ)⁻¹) :
    Summable (fun d : ι →₀ ℕ ↦
      ‖MvPowerSeries.coeff d
          (formalLinearizer (fun _ : ι ↦ (p : ℚ_[p]))
            (quadraticSeries (fun _ : ι ↦ (p : ℚ_[p]))) j)‖ * r ^ d.degree) := by
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hρ_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hp_gt_one)
  have hρ_ne : (p : ℝ)⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ hp_gt_one)
  have hmax : (max 1 ((p : ℝ)⁻¹)⁻¹)⁻¹ = (p : ℝ)⁻¹ := by
    rw [inv_inv, max_eq_right (le_of_lt hp_gt_one)]
  exact summable_norm_coeff_quadraticFormalLinearizer_mul_pow_of_ultrametric hρ_pos
    (fun m hm j' ↦ le_norm_resonanceDenom_of_ultrametric_sphere hρ_pos hρ_ne
      (fun _ ↦ Padic.norm_p) hm j')
    j hr0 (hmax.symm ▸ hr)

/-- Over $\mathbb{Q}_p$ ($p$ prime) and any finite index type $\iota$, the evaluated monomial series
$\sum_d \mathrm{coeff}_d(h_j) x^d$ of the canonical formal linearizer of $f_j(X) = p X_j + X_j^2$
converges in $\mathbb{Q}_p$ on the open polydisc $\|x_i\|_p < p^{-1}$ ($\forall i \in \iota$). -/
theorem summable_eval_quadraticFormalLinearizer_padic (p : ℕ) [Fact p.Prime] (ι : Type*)
    [Fintype ι] (j : ι) {x : ι → ℚ_[p]} (hx : ∀ i : ι, ‖x i‖ < (p : ℝ)⁻¹) :
    Summable (fun d : ι →₀ ℕ ↦
      MvPowerSeries.coeff d
        (formalLinearizer (fun _ : ι ↦ (p : ℚ_[p]))
          (quadraticSeries (fun _ : ι ↦ (p : ℚ_[p]))) j) *
        d.prod (fun i k ↦ x i ^ k)) := by
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hρ_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hp_gt_one)
  have hρ_ne : (p : ℝ)⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ hp_gt_one)
  have hmax : (max 1 ((p : ℝ)⁻¹)⁻¹)⁻¹ = (p : ℝ)⁻¹ := by
    rw [inv_inv, max_eq_right (le_of_lt hp_gt_one)]
  exact summable_eval_quadraticFormalLinearizer_of_ultrametric hρ_pos
    (fun m hm j' ↦ le_norm_resonanceDenom_of_ultrametric_sphere hρ_pos hρ_ne
      (fun _ ↦ Padic.norm_p) hm j')
    j fun i ↦ hmax.symm ▸ hx i

end PadicQuadraticLinearization

end Dynamics
