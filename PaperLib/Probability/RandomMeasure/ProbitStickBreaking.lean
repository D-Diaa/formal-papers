module

public import PaperLib.Probability.RandomMeasure.StickBreaking
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Probability.Independence.Integration

/-!
# Probit Stick-Breaking Processes and Shared-Atom Coincidence Probabilities

This module develops the probit stick-breaking construction of Rodríguez and Dunson (2011) and the
exact second-moment formulas for shared-atom coincidence probabilities in stick-breaking random
measures:

1. **Probit stick-breaking proportions and weights**: transformation of a real-valued latent
   sequence $(\alpha_k)_{k \in \mathbb{N}}$ through the standard normal cumulative distribution
   function $\Phi(x) = \mathrm{cdf}(\mathcal{N}(0, 1))(x)$ into stick-breaking proportions
   $V_k = \Phi(\alpha_k) \in (0, 1)$, infinite Sethuraman weights $w_l(\alpha)$, and finite-$L$
   truncated stick-breaking weights obtained by setting the terminal proportion $V_{L-1} = 1$.
2. **Expected squared stick-breaking weights and shared-atom coincidence probabilities**: for any
   sequence $(V_k)_{k \in \mathbb{N}}$ of mutually independent random variables with finite first
   and second moments, the product-of-expectations formula
   $\mathbb{E}[w_l^2] = \mathbb{E}[V_l^2] \prod_{r < l} (1 + \mathbb{E}[V_r^2] - 2\mathbb{E}[V_r])$,
   its identically distributed geometric specialization with ratio
   $q = 1 + \rho_2 - 2\rho_1 \in (0, 1)$, the finite-$L$ coincidence probability
   $\sum_{l < L} \mathbb{E}[w_l^2] \in (0, 1)$, the infinite series limit
   $\sum_{l=0}^\infty \mathbb{E}[w_l^2] = \rho_2 / (2\rho_1 - \rho_2)$, and the boundary-truncated
   finite-$L$ formula incorporating the terminal remainder mass
   $\prod_{r < L - 1} (1 - V_r)^2$.
3. **Standard-Gaussian probit stick-breaking**: symmetry $\Phi(-x) = 1 - \Phi(x)$ yields
   $\rho_1 = \mathbb{E}[\Phi(Z)] = 1/2$ and $\rho_2 = \mathbb{E}[\Phi(Z)^2] \in (0, 1/2)$ for
   $Z \sim \mathcal{N}(0, 1)$, giving explicit positive shared-atom coincidence probabilities
   for every truncation level $L \ge 1$ and in the infinite-component limit.

## Main declarations

- `ProbabilityTheory.probitStickProp`, `ProbabilityTheory.probitStickProp_zero`,
  `ProbabilityTheory.probitStickProp_neg`, `ProbabilityTheory.strictMono_probitStickProp`,
  `ProbabilityTheory.measurable_probitStickProp`
- `ProbabilityTheory.probitStickWeight`, `ProbabilityTheory.probitStickWeight_pos`,
  `ProbabilityTheory.probitStickWeight_lt_one`, `ProbabilityTheory.measurable_probitStickWeight`
- `ProbabilityTheory.truncatedStickWeight`, `ProbabilityTheory.truncatedStickWeight_nonneg`,
  `ProbabilityTheory.truncatedStickWeight_pos`,
  `ProbabilityTheory.sum_truncatedStickWeight_eq_one`,
  `ProbabilityTheory.probitTruncatedStickWeight`
- `ProbabilityTheory.integral_sethuramanWeight_sq`,
  `ProbabilityTheory.integral_sethuramanWeight_sq_of_ident`,
  `ProbabilityTheory.sum_integral_sethuramanWeight_sq_of_ident`,
  `ProbabilityTheory.hasSum_integral_sethuramanWeight_sq_of_ident`,
  `ProbabilityTheory.sum_integral_truncatedStickWeight_sq_of_ident`
- `ProbabilityTheory.integral_probitStickProp_gaussianReal_zero_one`,
  `ProbabilityTheory.integral_probitStickProp_sq_gaussianReal_pos`,
  `ProbabilityTheory.integral_probitStickProp_sq_gaussianReal_lt_half`,
  `ProbabilityTheory.sum_integral_probitStickWeight_sq`,
  `ProbabilityTheory.sum_integral_probitStickWeight_sq_pos`,
  `ProbabilityTheory.sum_integral_probitTruncatedStickWeight_sq_pos`
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Probit stick-breaking proportions, weights, and finite truncations -/

section ProbitWeights

/-- The probit stick-breaking proportion `Φ(x) = cdf (gaussianReal 0 1) x` mapping a real latent
variable `x` into `(0, 1)`. -/
def probitStickProp (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Defining equation for `probitStickProp`. -/
theorem probitStickProp_def (x : ℝ) : probitStickProp x = cdf (gaussianReal 0 1) x := (rfl)

/-- Every probit stick-breaking proportion is strictly positive. -/
theorem probitStickProp_pos (x : ℝ) : 0 < probitStickProp x :=
  cdf_gaussianReal_pos 0 one_ne_zero x

/-- Every probit stick-breaking proportion is strictly less than `1`. -/
theorem probitStickProp_lt_one (x : ℝ) : probitStickProp x < 1 :=
  cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Every probit stick-breaking proportion lies in the open unit interval `(0, 1)`. -/
theorem probitStickProp_mem_Ioo (x : ℝ) : probitStickProp x ∈ Ioo (0 : ℝ) 1 :=
  ⟨probitStickProp_pos x, probitStickProp_lt_one x⟩

/-- Every probit stick-breaking proportion is nonnegative. -/
theorem probitStickProp_nonneg (x : ℝ) : 0 ≤ probitStickProp x :=
  (probitStickProp_pos x).le

/-- Every probit stick-breaking proportion is at most `1`. -/
theorem probitStickProp_le_one (x : ℝ) : probitStickProp x ≤ 1 :=
  (probitStickProp_lt_one x).le

/-- At `x = 0`, the probit stick-breaking proportion equals `1 / 2`. -/
@[simp, grind =]
theorem probitStickProp_zero : probitStickProp 0 = 1 / 2 :=
  cdf_gaussianReal_self 0 one_ne_zero

/-- Reflection symmetry of the probit stick-breaking proportion: `Φ(-x) = 1 - Φ(x)`. -/
theorem probitStickProp_neg (x : ℝ) : probitStickProp (-x) = 1 - probitStickProp x :=
  cdf_gaussianReal_zero_one_neg x

/-- The probit stick-breaking proportion function `Φ` is strictly increasing on `ℝ`. -/
theorem strictMono_probitStickProp : StrictMono probitStickProp :=
  strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The probit stick-breaking proportion function `Φ` is Borel measurable. -/
@[fun_prop]
theorem measurable_probitStickProp : Measurable probitStickProp :=
  strictMono_probitStickProp.monotone.measurable

/-- The `l`-th probit stick-breaking weight
`Φ(α l) * ∏ j ∈ Finset.range l, (1 - Φ(α j))` associated with a latent sequence `α : ℕ → ℝ`. -/
def probitStickWeight (α : ℕ → ℝ) (l : ℕ) : ℝ :=
  sethuramanWeight (fun k ↦ probitStickProp (α k)) l

/-- Defining equation for `probitStickWeight`. -/
theorem probitStickWeight_def (α : ℕ → ℝ) (l : ℕ) :
    probitStickWeight α l = sethuramanWeight (fun k ↦ probitStickProp (α k)) l := (rfl)

/-- The initial probit stick-breaking weight equals `probitStickProp (α 0)`. -/
@[simp, grind =]
theorem probitStickWeight_zero (α : ℕ → ℝ) : probitStickWeight α 0 = probitStickProp (α 0) :=
  sethuramanWeight_zero _

/-- Shift recursion for probit stick-breaking weights. -/
theorem probitStickWeight_succ (α : ℕ → ℝ) (l : ℕ) :
    probitStickWeight α (l + 1) =
      (1 - probitStickProp (α 0)) * probitStickWeight (fun k ↦ α (k + 1)) l :=
  sethuramanWeight_succ _ l

/-- Every probit stick-breaking weight is strictly positive. -/
theorem probitStickWeight_pos (α : ℕ → ℝ) (l : ℕ) : 0 < probitStickWeight α l := by
  rw [probitStickWeight_def, sethuramanWeight_def]
  exact mul_pos (probitStickProp_pos (α l))
    (Finset.prod_pos fun j _ ↦ sub_pos.mpr (probitStickProp_lt_one (α j)))

/-- Every probit stick-breaking weight is strictly less than `1`. -/
theorem probitStickWeight_lt_one (α : ℕ → ℝ) (l : ℕ) : probitStickWeight α l < 1 := by
  have hprod : ∏ j ∈ Finset.range l, (1 - probitStickProp (α j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (probitStickProp_le_one (α j)))
      fun j _ ↦ sub_le_self 1 (probitStickProp_nonneg (α j))
  calc
    probitStickWeight α l =
        probitStickProp (α l) * ∏ j ∈ Finset.range l, (1 - probitStickProp (α j)) := by
      rw [probitStickWeight_def, sethuramanWeight_def]
    _ ≤ probitStickProp (α l) * 1 :=
        mul_le_mul_of_nonneg_left hprod (probitStickProp_nonneg (α l))
    _ = probitStickProp (α l) := mul_one _
    _ < 1 := probitStickProp_lt_one (α l)

/-- Every probit stick-breaking weight lies in `(0, 1)`. -/
theorem probitStickWeight_mem_Ioo (α : ℕ → ℝ) (l : ℕ) : probitStickWeight α l ∈ Ioo (0 : ℝ) 1 :=
  ⟨probitStickWeight_pos α l, probitStickWeight_lt_one α l⟩

/-- The `l`-th probit stick-breaking weight functional `α ↦ probitStickWeight α l` is measurable. -/
@[fun_prop]
theorem measurable_probitStickWeight (l : ℕ) :
    Measurable fun α : ℕ → ℝ ↦ probitStickWeight α l := by
  have h : (fun α : ℕ → ℝ ↦ probitStickWeight α l) =
      fun α ↦ sethuramanWeight (fun k ↦ probitStickProp (α k)) l := rfl
  rw [h]
  exact (measurable_sethuramanWeight l).comp
    (Measurable.of_eval fun k ↦ measurable_probitStickProp.comp (measurable_pi_apply k))

/-- Finite-`L` truncated stick-breaking weights (`0`-indexed `l = 0, ..., L - 1`), where the final
component `l = L - 1` absorbs all remaining stick mass `∏ r ∈ Finset.range (L - 1), (1 - v r)`,
corresponding to setting the terminal break proportion `v (L - 1) = 1`. -/
def truncatedStickWeight (v : ℕ → ℝ) (L l : ℕ) : ℝ :=
  if l + 1 < L then sethuramanWeight v l
  else if l + 1 = L then ∏ r ∈ Finset.range (L - 1), (1 - v r)
  else 0

/-- Defining equation for `truncatedStickWeight`. -/
theorem truncatedStickWeight_def (v : ℕ → ℝ) (L l : ℕ) :
    truncatedStickWeight v L l =
      if l + 1 < L then sethuramanWeight v l
      else if l + 1 = L then ∏ r ∈ Finset.range (L - 1), (1 - v r)
      else 0 := (rfl)

/-- Before the terminal component `l = L - 1`, `truncatedStickWeight v L l` agrees with
`sethuramanWeight v l`. -/
theorem truncatedStickWeight_of_lt {L l : ℕ} (hl : l + 1 < L) (v : ℕ → ℝ) :
    truncatedStickWeight v L l = sethuramanWeight v l := by
  rw [truncatedStickWeight_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hl).elim

/-- At the terminal index `l = L - 1` (for `1 ≤ L`), `truncatedStickWeight v L (L - 1)` equals the
remaining stick length `∏ r ∈ Finset.range (L - 1), (1 - v r)`. -/
@[simp, grind =]
theorem truncatedStickWeight_last {L : ℕ} (hL : 1 ≤ L) (v : ℕ → ℝ) :
    truncatedStickWeight v L (L - 1) = ∏ r ∈ Finset.range (L - 1), (1 - v r) := by
  rw [truncatedStickWeight_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega)]

/-- Beyond index `L - 1`, `truncatedStickWeight v L l` vanishes. -/
theorem truncatedStickWeight_of_ge {L l : ℕ} (hl : L ≤ l) (v : ℕ → ℝ) :
    truncatedStickWeight v L l = 0 := by
  rw [truncatedStickWeight_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega)]

/-- When every proportion `v k` lies in `[0, 1]`, every truncated weight is nonnegative. -/
theorem truncatedStickWeight_nonneg {v : ℕ → ℝ} (hv : ∀ k, v k ∈ Icc (0 : ℝ) 1) (L l : ℕ) :
    0 ≤ truncatedStickWeight v L l := by
  rw [truncatedStickWeight_def]
  split_ifs
  · exact sethuramanWeight_nonneg hv l
  · exact Finset.prod_nonneg fun r _ ↦ sub_nonneg.mpr (hv r).2
  · exact le_rfl

/-- When every proportion `v k` lies in `(0, 1)` and `l < L`, `truncatedStickWeight v L l` is
strictly positive. -/
theorem truncatedStickWeight_pos {v : ℕ → ℝ} (hv : ∀ k, v k ∈ Ioo (0 : ℝ) 1) {L l : ℕ}
    (hl : l < L) : 0 < truncatedStickWeight v L l := by
  rw [truncatedStickWeight_def]
  split_ifs with hlt heq
  · rw [sethuramanWeight_def]
    exact mul_pos (hv l).1 (Finset.prod_pos fun r _ ↦ sub_pos.mpr (hv r).2)
  · exact Finset.prod_pos fun r _ ↦ sub_pos.mpr (hv r).2
  · omega

/-- **Exact unit-sum normalization of truncated stick-breaking weights.** For any `1 ≤ L` and
any sequence `v : ℕ → ℝ`, the first `L` truncated stick-breaking weights sum to `1`. -/
theorem sum_truncatedStickWeight_eq_one {L : ℕ} (hL : 1 ≤ L) (v : ℕ → ℝ) :
    ∑ l ∈ Finset.range L, truncatedStickWeight v L l = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.sub_add_cancel hL).symm⟩
  rw [Finset.sum_range_succ]
  have hlast : truncatedStickWeight v (m + 1) m = ∏ r ∈ Finset.range m, (1 - v r) := by
    simpa using truncatedStickWeight_last (by omega : 1 ≤ m + 1) v
  have hinit :
      ∑ l ∈ Finset.range m, truncatedStickWeight v (m + 1) l =
        ∑ l ∈ Finset.range m, sethuramanWeight v l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    exact truncatedStickWeight_of_lt (by omega) v
  rw [hlast, hinit, sum_sethuramanWeight_range]
  ring

/-- Finite-`L` truncated probit stick-breaking weights associated with `α : ℕ → ℝ`. -/
def probitTruncatedStickWeight (α : ℕ → ℝ) (L l : ℕ) : ℝ :=
  truncatedStickWeight (fun k ↦ probitStickProp (α k)) L l

/-- Defining equation for `probitTruncatedStickWeight`. -/
theorem probitTruncatedStickWeight_def (α : ℕ → ℝ) (L l : ℕ) :
    probitTruncatedStickWeight α L l =
      truncatedStickWeight (fun k ↦ probitStickProp (α k)) L l := (rfl)

/-- For `l < L`, `probitTruncatedStickWeight α L l` is strictly positive. -/
theorem probitTruncatedStickWeight_pos (α : ℕ → ℝ) {L l : ℕ} (hl : l < L) :
    0 < probitTruncatedStickWeight α L l := by
  rw [probitTruncatedStickWeight_def]
  exact truncatedStickWeight_pos (fun k ↦ probitStickProp_mem_Ioo (α k)) hl

/-- For any `1 ≤ L`, the first `L` truncated probit stick-breaking weights sum to `1`. -/
theorem sum_probitTruncatedStickWeight_eq_one {L : ℕ} (hL : 1 ≤ L) (α : ℕ → ℝ) :
    ∑ l ∈ Finset.range L, probitTruncatedStickWeight α L l = 1 := by
  simp_rw [probitTruncatedStickWeight_def]
  exact sum_truncatedStickWeight_eq_one hL _

end ProbitWeights

/-! ### Expected squared stick-breaking weights and shared-atom coincidence probabilities -/

section SecondMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem ae_pos_integral_pos [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hfi : Integrable f P) (hf : ∀ᵐ ω ∂P, 0 < f ω) : 0 < ∫ ω, f ω ∂P := by
  rw [integral_pos_iff_support_of_nonneg_ae (hf.mono fun _ h ↦ h.le) hfi]
  have hsupp : ∀ᵐ ω ∂P, ω ∈ Function.support f := hf.mono fun _ h ↦ h.ne'
  have hcompl : P (Function.support f)ᶜ = 0 := ae_iff.mp hsupp
  have huniv : P univ ≤ P (Function.support f) + P (Function.support f)ᶜ := by
    simpa using measure_union_le (μ := P) (Function.support f) (Function.support f)ᶜ
  rw [measure_univ, hcompl, add_zero] at huniv
  exact pos_of_gt (lt_of_lt_of_le zero_lt_one huniv)

private theorem integral_one_sub_sq [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (hX2 : Integrable (fun ω ↦ (X ω) ^ 2) P) :
    ∫ ω, (1 - X ω) ^ 2 ∂P = 1 + ∫ ω, (X ω) ^ 2 ∂P - 2 * ∫ ω, X ω ∂P := by
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
  have h12 : Integrable (fun ω ↦ 1 + (X ω) ^ 2) P := h1.add hX2
  have h2 : Integrable (fun ω ↦ 2 * X ω) P := hX.const_mul 2
  have heq : ∫ ω, (1 - X ω) ^ 2 ∂P = ∫ ω, (1 + (X ω) ^ 2 - 2 * X ω) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
  rw [heq, integral_sub h12 h2, integral_add h1 hX2, integral_const,
    probReal_univ, one_smul, integral_const_mul]

/-- A measurable random variable almost surely taking values in `[0, 1]` on a probability space
is integrable. -/
theorem integrable_of_ae_mem_Icc [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, X ω ∈ Icc (0 : ℝ) 1) : Integrable X P :=
  Integrable.of_mem_Icc 0 1 hXm hX

/-- The square of a measurable random variable almost surely taking values in `[0, 1]` on a
probability space is integrable. -/
theorem integrable_sq_of_ae_mem_Icc [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, X ω ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ (X ω) ^ 2) P := by
  refine Integrable.of_mem_Icc 0 1 (hXm.pow_const 2) ?_
  filter_upwards [hX] with ω hω
  exact ⟨sq_nonneg _, pow_le_one₀ hω.1 hω.2⟩

/-- **Expected squared stick-breaking weight under independent proportions.** If
$(V_k)_{k \in \mathbb{N}}$ are mutually independent real-valued random variables with finite
first and second moments, then
$\mathbb{E}[w_l(V)^2] = \mathbb{E}[V_l^2] \prod_{r < l} (1 + \mathbb{E}[V_r^2] - 2\mathbb{E}[V_r])$.
-/
theorem integral_sethuramanWeight_sq [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ}
    (hVi : iIndepFun V P) (hV_int : ∀ k, Integrable (V k) P)
    (hV2_int : ∀ k, Integrable (fun ω ↦ (V k ω) ^ 2) P) (l : ℕ) :
    ∫ ω, (sethuramanWeight (fun k ↦ V k ω) l) ^ 2 ∂P =
      (∫ ω, (V l ω) ^ 2 ∂P) *
        ∏ r ∈ Finset.range l, (1 + ∫ ω, (V r ω) ^ 2 ∂P - 2 * ∫ ω, V r ω ∂P) := by
  let g : ℕ → ℝ → ℝ := fun k x ↦ if k = l then x ^ 2 else (1 - x) ^ 2
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ by
    dsimp [g]
    split_ifs <;> fun_prop
  let Y : ℕ → Ω → ℝ := fun k ω ↦ g k (V k ω)
  have hY_ind : iIndepFun Y P := hVi.comp g hg_meas
  have hY_int : ∀ k, Integrable (Y k) P := by
    intro k
    by_cases hk : k = l
    · subst hk
      simpa [Y, g] using hV2_int k
    · have heq : Y k = fun ω ↦ (1 + (V k ω) ^ 2) - 2 * V k ω := funext fun ω ↦ by
        dsimp [Y, g]
        rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
        ring
      rw [heq]
      exact ((integrable_const (1 : ℝ)).add (hV2_int k)).sub ((hV_int k).const_mul 2)
  have hY_prod : ∀ ω, (sethuramanWeight (fun k ↦ V k ω) l) ^ 2 =
      ∏ k ∈ Finset.range (l + 1), Y k ω := by
    intro ω
    rw [Finset.prod_range_succ, sethuramanWeight_def, mul_pow, ← Finset.prod_pow, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      dsimp [Y, g]
      rw [ite_eq_right_iff.mpr (by omega)]
    · dsimp [Y, g]
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hY_int_r : ∀ r ≠ l,
      ∫ ω, Y r ω ∂P = 1 + ∫ ω, (V r ω) ^ 2 ∂P - 2 * ∫ ω, V r ω ∂P := by
    intro r hr
    have heq : Y r = fun ω ↦ (1 - V r ω) ^ 2 := funext fun ω ↦ by
      dsimp [Y, g]
      rw [ite_eq_right_iff.mpr fun h ↦ (hr h).elim]
    rw [heq, integral_one_sub_sq (hV_int r) (hV2_int r)]
  calc
    ∫ ω, (sethuramanWeight (fun k ↦ V k ω) l) ^ 2 ∂P
        = ∫ ω, ∏ k ∈ Finset.range (l + 1), Y k ω ∂P := by simp_rw [hY_prod]
    _ = ∫ ω, ∏ k : Finset.range (l + 1), Y k ω ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact (Finset.prod_coe_sort (Finset.range (l + 1)) fun k ↦ Y k ω).symm
    _ = ∏ k : Finset.range (l + 1), ∫ ω, Y k ω ∂P :=
        (hY_ind.precomp Subtype.val_injective).integral_fun_prod_eq_prod_integral
          fun k ↦ (hY_int k).aestronglyMeasurable
    _ = ∏ k ∈ Finset.range (l + 1), ∫ ω, Y k ω ∂P :=
        Finset.prod_coe_sort (Finset.range (l + 1)) fun k ↦ ∫ ω, Y k ω ∂P
    _ = (∏ r ∈ Finset.range l, ∫ ω, Y r ω ∂P) * ∫ ω, Y l ω ∂P :=
        Finset.prod_range_succ _ l
    _ = (∫ ω, (V l ω) ^ 2 ∂P) *
          ∏ r ∈ Finset.range l, (1 + ∫ ω, (V r ω) ^ 2 ∂P - 2 * ∫ ω, V r ω ∂P) := by
        rw [mul_comm]
        congr 1
        · simp [Y, g]
        · refine Finset.prod_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          exact hY_int_r r (by omega)

/-- **Expected squared stick remainder under independent proportions.** For every `m : ℕ`,
$\mathbb{E}\bigl[\prod_{r < m} (1 - V_r)^2\bigr]` equals
$\prod_{r < m} (1 + \mathbb{E}[V_r^2] - 2\mathbb{E}[V_r])$. -/
theorem integral_prod_one_sub_sq [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ}
    (hVi : iIndepFun V P) (hV_int : ∀ k, Integrable (V k) P)
    (hV2_int : ∀ k, Integrable (fun ω ↦ (V k ω) ^ 2) P) (m : ℕ) :
    ∫ ω, (∏ r ∈ Finset.range m, (1 - V r ω)) ^ 2 ∂P =
      ∏ r ∈ Finset.range m, (1 + ∫ ω, (V r ω) ^ 2 ∂P - 2 * ∫ ω, V r ω ∂P) := by
  let Z : ℕ → Ω → ℝ := fun r ω ↦ (1 - V r ω) ^ 2
  have hZ_ind : iIndepFun Z P := hVi.comp (fun _ x ↦ (1 - x) ^ 2) (fun _ ↦ by fun_prop)
  have hZ_int : ∀ r, Integrable (Z r) P := fun r ↦ by
    have heq : Z r = fun ω ↦ (1 + (V r ω) ^ 2) - 2 * V r ω := funext fun ω ↦ by dsimp [Z]; ring
    rw [heq]
    exact ((integrable_const (1 : ℝ)).add (hV2_int r)).sub ((hV_int r).const_mul 2)
  have hZ_exp : ∀ r, ∫ ω, Z r ω ∂P = 1 + ∫ ω, (V r ω) ^ 2 ∂P - 2 * ∫ ω, V r ω ∂P := fun r ↦
    integral_one_sub_sq (hV_int r) (hV2_int r)
  calc
    ∫ ω, (∏ r ∈ Finset.range m, (1 - V r ω)) ^ 2 ∂P
        = ∫ ω, ∏ r ∈ Finset.range m, Z r ω ∂P := by simp_rw [← Finset.prod_pow]; rfl
    _ = ∫ ω, ∏ r : Finset.range m, Z r ω ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact (Finset.prod_coe_sort (Finset.range m) fun r ↦ Z r ω).symm
    _ = ∏ r : Finset.range m, ∫ ω, Z r ω ∂P :=
        (hZ_ind.precomp Subtype.val_injective).integral_fun_prod_eq_prod_integral
          fun r ↦ (hZ_int r).aestronglyMeasurable
    _ = ∏ r ∈ Finset.range m, ∫ ω, Z r ω ∂P :=
        Finset.prod_coe_sort (Finset.range m) fun r ↦ ∫ ω, Z r ω ∂P
    _ = ∏ r ∈ Finset.range m, (1 + ∫ ω, (V r ω) ^ 2 ∂P - 2 * ∫ ω, V r ω ∂P) :=
        Finset.prod_congr rfl fun r _ ↦ hZ_exp r

/-- **Geometric decay of expected squared stick-breaking weights.** When the independent
proportions $(V_k)_{k \in \mathbb{N}}$ share common first moment $\rho_1$ and second moment
$\rho_2$, $\mathbb{E}[w_l(V)^2] = \rho_2 (1 + \rho_2 - 2\rho_1)^l$. -/
theorem integral_sethuramanWeight_sq_of_ident [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ}
    (hVi : iIndepFun V P) (hV_int : ∀ k, Integrable (V k) P)
    (hV2_int : ∀ k, Integrable (fun ω ↦ (V k ω) ^ 2) P) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : ∀ k, ∫ ω, V k ω ∂P = ρ₁) (hρ₂ : ∀ k, ∫ ω, (V k ω) ^ 2 ∂P = ρ₂) (l : ℕ) :
    ∫ ω, (sethuramanWeight (fun k ↦ V k ω) l) ^ 2 ∂P =
      ρ₂ * (1 + ρ₂ - 2 * ρ₁) ^ l := by
  rw [integral_sethuramanWeight_sq hVi hV_int hV2_int l, hρ₂ l]
  simp [hρ₁, hρ₂]

/-- **Finite-`L` shared-atom coincidence probability formula.** For independent proportions with
identical moments $\rho_1, \rho_2$ satisfying $\rho_2 \ne 2\rho_1$,
$\sum_{l < L} \mathbb{E}[w_l(V)^2] = \rho_2 ((1 + \rho_2 - 2\rho_1)^L - 1) / (\rho_2 - 2\rho_1)$. -/
theorem sum_integral_sethuramanWeight_sq_of_ident [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ}
    (hVi : iIndepFun V P) (hV_int : ∀ k, Integrable (V k) P)
    (hV2_int : ∀ k, Integrable (fun ω ↦ (V k ω) ^ 2) P) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : ∀ k, ∫ ω, V k ω ∂P = ρ₁) (hρ₂ : ∀ k, ∫ ω, (V k ω) ^ 2 ∂P = ρ₂)
    (hne : ρ₂ ≠ 2 * ρ₁) (L : ℕ) :
    ∑ l ∈ Finset.range L, ∫ ω, (sethuramanWeight (fun k ↦ V k ω) l) ^ 2 ∂P =
      ρ₂ * ((1 + ρ₂ - 2 * ρ₁) ^ L - 1) / (ρ₂ - 2 * ρ₁) := by
  have hq : 1 + ρ₂ - 2 * ρ₁ ≠ 1 := by
    intro h
    apply hne
    linarith
  simp_rw [integral_sethuramanWeight_sq_of_ident hVi hV_int hV2_int hρ₁ hρ₂]
  rw [← Finset.mul_sum, geom_sum_eq hq L, ← mul_div_assoc]
  have hden : (1 + ρ₂ - 2 * ρ₁) - 1 = ρ₂ - 2 * ρ₁ := by ring
  rw [hden]

/-- **Moment inequalities for random variables almost surely in `(0, 1)`.** If $V_0 \in (0, 1)$
almost surely on a probability space, then $0 < \rho_2 < \rho_1$ and
$1 + \rho_2 - 2\rho_1 \in (0, 1)$, where $\rho_1 = \mathbb{E}[V_0]$ and
$\rho_2 = \mathbb{E}[V_0^2]$. -/
theorem second_moment_ratio_mem_Ioo [IsProbabilityMeasure P] {V₀ : Ω → ℝ}
    (hV₀_int : Integrable V₀ P) (hV₀2_int : Integrable (fun ω ↦ (V₀ ω) ^ 2) P)
    (hV₀ : ∀ᵐ ω ∂P, V₀ ω ∈ Ioo (0 : ℝ) 1) :
    let ρ₁ := ∫ ω, V₀ ω ∂P
    let ρ₂ := ∫ ω, (V₀ ω) ^ 2 ∂P
    0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ 0 < 1 + ρ₂ - 2 * ρ₁ ∧ 1 + ρ₂ - 2 * ρ₁ < 1 := by
  dsimp only
  have hρ₂_pos : 0 < ∫ ω, (V₀ ω) ^ 2 ∂P :=
    ae_pos_integral_pos hV₀2_int (hV₀.mono fun _ h ↦ sq_pos_of_pos h.1)
  have hdiff_pos : 0 < ∫ ω, (V₀ ω - (V₀ ω) ^ 2) ∂P := by
    refine ae_pos_integral_pos (hV₀_int.sub hV₀2_int) ?_
    filter_upwards [hV₀] with ω hω
    have hsq : (V₀ ω) ^ 2 < V₀ ω := by
      simpa [sq] using mul_lt_of_lt_one_left hω.1 hω.2
    linarith
  rw [integral_sub hV₀_int hV₀2_int] at hdiff_pos
  have hρ₂_lt_ρ₁ : ∫ ω, (V₀ ω) ^ 2 ∂P < ∫ ω, V₀ ω ∂P := by linarith
  have hrem_int : Integrable (fun ω ↦ (1 - V₀ ω) ^ 2) P :=
    integrable_sq_of_ae_mem_Icc ((integrable_const (1 : ℝ)).sub hV₀_int).aemeasurable
      (hV₀.mono fun _ h ↦ ⟨sub_nonneg.mpr h.2.le, sub_le_self 1 h.1.le⟩)
  have hrem_pos : 0 < ∫ ω, (1 - V₀ ω) ^ 2 ∂P :=
    ae_pos_integral_pos hrem_int (hV₀.mono fun _ h ↦ sq_pos_of_pos (sub_pos.mpr h.2))
  rw [integral_one_sub_sq hV₀_int hV₀2_int] at hrem_pos
  refine ⟨hρ₂_pos, hρ₂_lt_ρ₁, hrem_pos, by linarith⟩

/-- Strict positivity of the finite-`L` coincidence probability ratio for `1 ≤ L` when
`0 < ρ₂ < ρ₁` and `0 < 1 + ρ₂ - 2 * ρ₁`. -/
theorem sum_integral_sethuramanWeight_sq_pos {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ₂₁ : ρ₂ < ρ₁)
    (hq₀ : 0 < 1 + ρ₂ - 2 * ρ₁) {L : ℕ} (hL : 1 ≤ L) :
    0 < ρ₂ * ((1 + ρ₂ - 2 * ρ₁) ^ L - 1) / (ρ₂ - 2 * ρ₁) := by
  have hq₁ : 1 + ρ₂ - 2 * ρ₁ < 1 := by linarith
  have hpow : (1 + ρ₂ - 2 * ρ₁) ^ L < 1 :=
    pow_lt_one₀ hq₀.le hq₁ (by omega)
  have hrew : ρ₂ * ((1 + ρ₂ - 2 * ρ₁) ^ L - 1) / (ρ₂ - 2 * ρ₁) =
      ρ₂ * (1 - (1 + ρ₂ - 2 * ρ₁) ^ L) / (2 * ρ₁ - ρ₂) := by
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [hrew]
  exact div_pos (mul_pos hρ₂ (sub_pos.mpr hpow)) (by linarith)

/-- Strict upper bound `< 1` on the finite-`L` coincidence probability ratio when
`0 < ρ₂ < ρ₁` and `0 < 1 + ρ₂ - 2 * ρ₁`. -/
theorem sum_integral_sethuramanWeight_sq_lt_one {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ₂₁ : ρ₂ < ρ₁)
    (hq₀ : 0 < 1 + ρ₂ - 2 * ρ₁) (L : ℕ) :
    ρ₂ * ((1 + ρ₂ - 2 * ρ₁) ^ L - 1) / (ρ₂ - 2 * ρ₁) < 1 := by
  have hpow_pos : 0 < (1 + ρ₂ - 2 * ρ₁) ^ L := pow_pos hq₀ L
  have hrew : ρ₂ * ((1 + ρ₂ - 2 * ρ₁) ^ L - 1) / (ρ₂ - 2 * ρ₁) =
      ρ₂ * (1 - (1 + ρ₂ - 2 * ρ₁) ^ L) / (2 * ρ₁ - ρ₂) := by
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [hrew, div_lt_one (by linarith)]
  have hmul : ρ₂ * (1 - (1 + ρ₂ - 2 * ρ₁) ^ L) < ρ₂ * 1 :=
    mul_lt_mul_of_pos_left (by linarith) hρ₂
  linarith

/-- **Infinite-series limit ($L \to \infty$) for shared-atom coincidence probabilities.** Under
independent identically distributed stick proportions in `(0, 1)` almost surely,
$\sum_{l=0}^\infty \mathbb{E}[w_l(V)^2] = \rho_2 / (2\rho_1 - \rho_2)$. -/
theorem hasSum_integral_sethuramanWeight_sq_of_ident [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ}
    (hVi : iIndepFun V P) (hV_int : ∀ k, Integrable (V k) P)
    (hV2_int : ∀ k, Integrable (fun ω ↦ (V k ω) ^ 2) P) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : ∀ k, ∫ ω, V k ω ∂P = ρ₁) (hρ₂ : ∀ k, ∫ ω, (V k ω) ^ 2 ∂P = ρ₂)
    (hV₀ : ∀ᵐ ω ∂P, V 0 ω ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun l ↦ ∫ ω, (sethuramanWeight (fun k ↦ V k ω) l) ^ 2 ∂P)
      (ρ₂ / (2 * ρ₁ - ρ₂)) := by
  have hm := second_moment_ratio_mem_Ioo (hV_int 0) (hV2_int 0) hV₀
  dsimp only at hm
  rw [hρ₁ 0, hρ₂ 0] at hm
  obtain ⟨_, _, hq₀, hq₁⟩ := hm
  have hgeom := (hasSum_geometric_of_lt_one hq₀.le hq₁).mul_left ρ₂
  have hlim : ρ₂ * (1 - (1 + ρ₂ - 2 * ρ₁))⁻¹ = ρ₂ / (2 * ρ₁ - ρ₂) := by
    rw [div_eq_mul_inv]
    congr 2
    ring
  rw [hlim] at hgeom
  have hterm :
      (fun l ↦ ∫ ω, (sethuramanWeight (fun k ↦ V k ω) l) ^ 2 ∂P) =
        fun l ↦ ρ₂ * (1 + ρ₂ - 2 * ρ₁) ^ l :=
    funext (integral_sethuramanWeight_sq_of_ident hVi hV_int hV2_int hρ₁ hρ₂)
  rwa [hterm]

/-- **Boundary-truncated ($V_{L-1} = 1$) finite-`L` shared-atom coincidence probability.** For
`1 ≤ L` and independent identically distributed proportions with moments $\rho_1, \rho_2$
($\rho_2 \ne 2\rho_1$),
$\sum_{l < L} \mathbb{E}[w_l^{(L)}(V)^2]` equals
$\rho_2 ((1 + \rho_2 - 2\rho_1)^{L-1} - 1) / (\rho_2 - 2\rho_1) + (1 + \rho_2 - 2\rho_1)^{L-1}$. -/
theorem sum_integral_truncatedStickWeight_sq_of_ident [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ}
    (hVi : iIndepFun V P) (hV_int : ∀ k, Integrable (V k) P)
    (hV2_int : ∀ k, Integrable (fun ω ↦ (V k ω) ^ 2) P) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : ∀ k, ∫ ω, V k ω ∂P = ρ₁) (hρ₂ : ∀ k, ∫ ω, (V k ω) ^ 2 ∂P = ρ₂)
    (hne : ρ₂ ≠ 2 * ρ₁) {L : ℕ} (hL : 1 ≤ L) :
    ∑ l ∈ Finset.range L, ∫ ω, (truncatedStickWeight (fun k ↦ V k ω) L l) ^ 2 ∂P =
      ρ₂ * ((1 + ρ₂ - 2 * ρ₁) ^ (L - 1) - 1) / (ρ₂ - 2 * ρ₁) +
        (1 + ρ₂ - 2 * ρ₁) ^ (L - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.sub_add_cancel hL).symm⟩
  rw [Finset.sum_range_succ, Nat.add_sub_cancel_right]
  have hinit :
      ∑ l ∈ Finset.range m, ∫ ω, (truncatedStickWeight (fun k ↦ V k ω) (m + 1) l) ^ 2 ∂P =
        ∑ l ∈ Finset.range m, ∫ ω, (sethuramanWeight (fun k ↦ V k ω) l) ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    simp_rw [truncatedStickWeight_of_lt (by omega : l + 1 < m + 1)]
  have hlast : ∀ ω, truncatedStickWeight (fun k ↦ V k ω) (m + 1) m =
      ∏ r ∈ Finset.range m, (1 - V r ω) := fun ω ↦ by
    simpa using truncatedStickWeight_last (by omega : 1 ≤ m + 1) (fun k ↦ V k ω)
  rw [hinit, sum_integral_sethuramanWeight_sq_of_ident hVi hV_int hV2_int hρ₁ hρ₂ hne m]
  simp_rw [hlast]
  rw [integral_prod_one_sub_sq hVi hV_int hV2_int m]
  have hprod :
      (∏ r ∈ Finset.range m, (1 + ∫ ω, (V r ω) ^ 2 ∂P - 2 * ∫ ω, V r ω ∂P)) =
        (1 + ρ₂ - 2 * ρ₁) ^ m := by
    calc
      (∏ r ∈ Finset.range m, (1 + ∫ ω, (V r ω) ^ 2 ∂P - 2 * ∫ ω, V r ω ∂P))
          = ∏ _r ∈ Finset.range m, (1 + ρ₂ - 2 * ρ₁) :=
            Finset.prod_congr rfl fun r _ ↦ by rw [hρ₁ r, hρ₂ r]
      _ = (1 + ρ₂ - 2 * ρ₁) ^ m := by rw [Finset.prod_const, Finset.card_range]
  rw [hprod]

/-- Strict positivity of the boundary-truncated finite-`L` coincidence probability for every
`1 ≤ L`. -/
theorem sum_integral_truncatedStickWeight_sq_pos {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ₂₁ : ρ₂ < ρ₁)
    (hq₀ : 0 < 1 + ρ₂ - 2 * ρ₁) {L : ℕ} (hL : 1 ≤ L) :
    0 < ρ₂ * ((1 + ρ₂ - 2 * ρ₁) ^ (L - 1) - 1) / (ρ₂ - 2 * ρ₁) +
      (1 + ρ₂ - 2 * ρ₁) ^ (L - 1) := by
  have hpow : 0 < (1 + ρ₂ - 2 * ρ₁) ^ (L - 1) := pow_pos hq₀ (L - 1)
  by_cases hL1 : L = 1
  · subst hL1
    simp
  · have hsum := sum_integral_sethuramanWeight_sq_pos hρ₂ hρ₂₁ hq₀ (by omega : 1 ≤ L - 1)
    linarith

/-- Upper bound `≤ 1` on the boundary-truncated finite-`L` coincidence probability for every
`L` (with equality at `L ≤ 1` and strict inequality for `2 ≤ L`). -/
theorem sum_integral_truncatedStickWeight_sq_le_one {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ₂₁ : ρ₂ < ρ₁)
    (hq₀ : 0 < 1 + ρ₂ - 2 * ρ₁) (L : ℕ) :
    ρ₂ * ((1 + ρ₂ - 2 * ρ₁) ^ (L - 1) - 1) / (ρ₂ - 2 * ρ₁) +
      (1 + ρ₂ - 2 * ρ₁) ^ (L - 1) ≤ 1 := by
  have hq₁ : 1 + ρ₂ - 2 * ρ₁ < 1 := by linarith
  have hpow_le : (1 + ρ₂ - 2 * ρ₁) ^ (L - 1) ≤ 1 := pow_le_one₀ hq₀.le hq₁.le
  have hrew : ρ₂ * ((1 + ρ₂ - 2 * ρ₁) ^ (L - 1) - 1) / (ρ₂ - 2 * ρ₁) =
      ρ₂ * (1 - (1 + ρ₂ - 2 * ρ₁) ^ (L - 1)) / (2 * ρ₁ - ρ₂) := by
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [hrew]
  have hfrac : ρ₂ * (1 - (1 + ρ₂ - 2 * ρ₁) ^ (L - 1)) / (2 * ρ₁ - ρ₂) ≤
      1 - (1 + ρ₂ - 2 * ρ₁) ^ (L - 1) := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : ρ₂ * (1 - (1 + ρ₂ - 2 * ρ₁) ^ (L - 1)) ≤
        (2 * ρ₁ - ρ₂) * (1 - (1 + ρ₂ - 2 * ρ₁) ^ (L - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hpow_le)
    linarith [mul_comm (2 * ρ₁ - ρ₂) (1 - (1 + ρ₂ - 2 * ρ₁) ^ (L - 1))]
  linarith

end SecondMoments

/-! ### Standard-Gaussian probit stick-breaking witness -/

section GaussianWitness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Mean of standard-normal probit proportion.** Under the standard Gaussian measure
$\mathcal{N}(0, 1)$, $\mathbb{E}[\Phi(Z)] = 1 / 2$. -/
theorem integral_probitStickProp_gaussianReal_zero_one :
    ∫ x, probitStickProp x ∂gaussianReal 0 1 = 1 / 2 := by
  have hmap : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1))
  have hsymm : ∫ x, probitStickProp x ∂gaussianReal 0 1 =
      ∫ x, probitStickProp (-x) ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hmap]
    exact integral_map measurable_neg.aemeasurable measurable_probitStickProp.aestronglyMeasurable
  have hint : Integrable probitStickProp (gaussianReal 0 1) :=
    integrable_of_ae_mem_Icc measurable_probitStickProp.aemeasurable
      (Filter.Eventually.of_forall fun x ↦ Ioo_subset_Icc_self (probitStickProp_mem_Ioo x))
  have hneg : ∫ x, probitStickProp (-x) ∂gaussianReal 0 1 =
      1 - ∫ x, probitStickProp x ∂gaussianReal 0 1 := by
    simp_rw [probitStickProp_neg]
    rw [integral_sub (integrable_const (1 : ℝ)) hint, integral_const, probReal_univ, one_smul]
  linarith

/-- For any random variable `Z ~ gaussianReal 0 1`, `∫ ω, probitStickProp (Z ω) ∂P = 1 / 2`. -/
theorem integral_probitStickProp_of_hasLaw_gaussianReal {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    ∫ ω, probitStickProp (Z ω) ∂P = 1 / 2 := by
  have hcomp : ∫ ω, probitStickProp (Z ω) ∂P = ∫ x, probitStickProp x ∂gaussianReal 0 1 := by
    simpa [Function.comp_def] using
      hZ.integral_comp measurable_probitStickProp.aestronglyMeasurable
  rw [hcomp, integral_probitStickProp_gaussianReal_zero_one]

/-- Strict positivity of the standard-normal probit second moment
$\rho_2 = \mathbb{E}[\Phi(Z)^2] > 0$. -/
theorem integral_probitStickProp_sq_gaussianReal_pos :
    0 < ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1 := by
  have hint1 : Integrable probitStickProp (gaussianReal 0 1) :=
    integrable_of_ae_mem_Icc measurable_probitStickProp.aemeasurable
      (Filter.Eventually.of_forall fun x ↦ Ioo_subset_Icc_self (probitStickProp_mem_Ioo x))
  have hint2 : Integrable (fun x ↦ (probitStickProp x) ^ 2) (gaussianReal 0 1) :=
    integrable_sq_of_ae_mem_Icc measurable_probitStickProp.aemeasurable
      (Filter.Eventually.of_forall fun x ↦ Ioo_subset_Icc_self (probitStickProp_mem_Ioo x))
  exact (second_moment_ratio_mem_Ioo hint1 hint2
    (Filter.Eventually.of_forall probitStickProp_mem_Ioo)).1

/-- Strict upper bound $\rho_2 = \mathbb{E}[\Phi(Z)^2] < 1 / 2$ for $Z \sim \mathcal{N}(0, 1)$. -/
theorem integral_probitStickProp_sq_gaussianReal_lt_half :
    ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1 < 1 / 2 := by
  have hint1 : Integrable probitStickProp (gaussianReal 0 1) :=
    integrable_of_ae_mem_Icc measurable_probitStickProp.aemeasurable
      (Filter.Eventually.of_forall fun x ↦ Ioo_subset_Icc_self (probitStickProp_mem_Ioo x))
  have hint2 : Integrable (fun x ↦ (probitStickProp x) ^ 2) (gaussianReal 0 1) :=
    integrable_sq_of_ae_mem_Icc measurable_probitStickProp.aemeasurable
      (Filter.Eventually.of_forall fun x ↦ Ioo_subset_Icc_self (probitStickProp_mem_Ioo x))
  have hlt := (second_moment_ratio_mem_Ioo hint1 hint2
    (Filter.Eventually.of_forall probitStickProp_mem_Ioo)).2.1
  rwa [integral_probitStickProp_gaussianReal_zero_one] at hlt

/-- **Expected squared standard-Gaussian probit stick-breaking weight.** For i.i.d.
$\alpha_k \sim \mathcal{N}(0, 1)$, $\mathbb{E}[w_l(\alpha)^2] = \rho_2^{l+1}$, where
$\rho_2 = \mathbb{E}[\Phi(Z)^2]$. -/
theorem integral_probitStickWeight_sq_gaussianReal [IsProbabilityMeasure P] {α : ℕ → Ω → ℝ}
    (hαi : iIndepFun α P) (hαl : ∀ k, HasLaw (α k) (gaussianReal 0 1) P) (l : ℕ) :
    let ρ₂ := ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1
    ∫ ω, (probitStickWeight (fun k ↦ α k ω) l) ^ 2 ∂P = ρ₂ ^ (l + 1) := by
  dsimp only
  let V : ℕ → Ω → ℝ := fun k ω ↦ probitStickProp (α k ω)
  have hVi : iIndepFun V P :=
    hαi.comp (fun _ ↦ probitStickProp) (fun _ ↦ measurable_probitStickProp)
  have hVaem : ∀ k, AEMeasurable (V k) P := fun k ↦
    measurable_probitStickProp.comp_aemeasurable (hαl k).aemeasurable
  have hV_int : ∀ k, Integrable (V k) P := fun k ↦
    integrable_of_ae_mem_Icc (hVaem k)
      (Filter.Eventually.of_forall fun ω ↦ Ioo_subset_Icc_self (probitStickProp_mem_Ioo (α k ω)))
  have hV2_int : ∀ k, Integrable (fun ω ↦ (V k ω) ^ 2) P := fun k ↦
    integrable_sq_of_ae_mem_Icc (hVaem k)
      (Filter.Eventually.of_forall fun ω ↦ Ioo_subset_Icc_self (probitStickProp_mem_Ioo (α k ω)))
  have hρ₁ : ∀ k, ∫ ω, V k ω ∂P = 1 / 2 := fun k ↦
    integral_probitStickProp_of_hasLaw_gaussianReal (hαl k)
  have hρ₂ : ∀ k, ∫ ω, (V k ω) ^ 2 ∂P = ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1 := by
    intro k
    simpa [V, Function.comp_def] using
      (hαl k).integral_comp (measurable_probitStickProp.pow_const 2).aestronglyMeasurable
  have hmain := integral_sethuramanWeight_sq_of_ident hVi hV_int hV2_int hρ₁ hρ₂ l
  have hq : 1 + (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) - 2 * (1 / 2 : ℝ) =
      ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1 := by ring
  rw [hq, ← pow_succ'] at hmain
  simpa only [probitStickWeight_def] using hmain

/-- **Finite-`L` shared-atom coincidence probability for standard-Gaussian probit weights.**
For i.i.d. $\alpha_k \sim \mathcal{N}(0, 1)$,
$\sum_{l < L} \mathbb{E}[w_l(\alpha)^2] = \rho_2 (1 - \rho_2^L) / (1 - \rho_2)$. -/
theorem sum_integral_probitStickWeight_sq [IsProbabilityMeasure P] {α : ℕ → Ω → ℝ}
    (hαi : iIndepFun α P) (hαl : ∀ k, HasLaw (α k) (gaussianReal 0 1) P) (L : ℕ) :
    let ρ₂ := ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1
    ∑ l ∈ Finset.range L, ∫ ω, (probitStickWeight (fun k ↦ α k ω) l) ^ 2 ∂P =
      ρ₂ * (1 - ρ₂ ^ L) / (1 - ρ₂) := by
  dsimp only
  have hρ₂_lt : ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1 < 1 / 2 :=
    integral_probitStickProp_sq_gaussianReal_lt_half
  have hne : ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1 ≠ 1 := by linarith
  have hsum :
      ∑ l ∈ Finset.range L, ∫ ω, (probitStickWeight (fun k ↦ α k ω) l) ^ 2 ∂P =
        (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) *
          ∑ l ∈ Finset.range L, (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_probitStickWeight_sq_gaussianReal hαi hαl l, pow_succ']
  rw [hsum, geom_sum_eq hne L, ← mul_div_assoc, ← neg_div_neg_eq]
  congr 1 <;> ring

/-- Strict positivity of the `L`-component standard-Gaussian probit shared-atom coincidence
probability for every `1 ≤ L`. -/
theorem sum_integral_probitStickWeight_sq_pos [IsProbabilityMeasure P] {α : ℕ → Ω → ℝ}
    (hαi : iIndepFun α P) (hαl : ∀ k, HasLaw (α k) (gaussianReal 0 1) P)
    {L : ℕ} (hL : 1 ≤ L) :
    0 < ∑ l ∈ Finset.range L, ∫ ω, (probitStickWeight (fun k ↦ α k ω) l) ^ 2 ∂P := by
  rw [sum_integral_probitStickWeight_sq hαi hαl L]
  have hρ₂_pos := integral_probitStickProp_sq_gaussianReal_pos
  have hρ₂_lt := integral_probitStickProp_sq_gaussianReal_lt_half
  have hpow : (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ L < 1 :=
    pow_lt_one₀ hρ₂_pos.le (by linarith) (by omega)
  exact div_pos (mul_pos hρ₂_pos (sub_pos.mpr hpow)) (by linarith)

/-- Strict upper bound `< 1` on the `L`-component standard-Gaussian probit shared-atom
coincidence probability for every `L`. -/
theorem sum_integral_probitStickWeight_sq_lt_one [IsProbabilityMeasure P] {α : ℕ → Ω → ℝ}
    (hαi : iIndepFun α P) (hαl : ∀ k, HasLaw (α k) (gaussianReal 0 1) P) (L : ℕ) :
    ∑ l ∈ Finset.range L, ∫ ω, (probitStickWeight (fun k ↦ α k ω) l) ^ 2 ∂P < 1 := by
  rw [sum_integral_probitStickWeight_sq hαi hαl L]
  have hρ₂_pos := integral_probitStickProp_sq_gaussianReal_pos
  have hρ₂_lt := integral_probitStickProp_sq_gaussianReal_lt_half
  have hpow_pos : 0 < (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ L :=
    pow_pos hρ₂_pos L
  rw [div_lt_one (by linarith)]
  have hmul :
      (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) *
        (1 - (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ L) <
      (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) * 1 :=
    mul_lt_mul_of_pos_left (by linarith) hρ₂_pos
  linarith

/-- Infinite-series limit of the standard-Gaussian probit shared-atom coincidence probability:
$\sum_{l=0}^\infty \mathbb{E}[w_l(\alpha)^2] = \rho_2 / (1 - \rho_2) \in (0, 1)$. -/
theorem hasSum_integral_probitStickWeight_sq [IsProbabilityMeasure P] {α : ℕ → Ω → ℝ}
    (hαi : iIndepFun α P) (hαl : ∀ k, HasLaw (α k) (gaussianReal 0 1) P) :
    let ρ₂ := ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1
    HasSum (fun l ↦ ∫ ω, (probitStickWeight (fun k ↦ α k ω) l) ^ 2 ∂P) (ρ₂ / (1 - ρ₂)) := by
  dsimp only
  have hρ₂_pos := integral_probitStickProp_sq_gaussianReal_pos
  have hρ₂_lt := integral_probitStickProp_sq_gaussianReal_lt_half
  have hgeom := (hasSum_geometric_of_lt_one hρ₂_pos.le (by linarith :
    ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1 < 1)).mul_left
    (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1)
  rw [← div_eq_mul_inv] at hgeom
  have hterm :
      (fun l ↦ ∫ ω, (probitStickWeight (fun k ↦ α k ω) l) ^ 2 ∂P) =
        fun l ↦ (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) *
          (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ l :=
    funext fun l ↦ by rw [integral_probitStickWeight_sq_gaussianReal hαi hαl l, pow_succ']
  rwa [hterm]

/-- **Boundary-truncated finite-`L` coincidence probability for standard-Gaussian probit weights.**
For `1 ≤ L`, $\sum_{l < L} \mathbb{E}[w_l^{(L)}(\alpha)^2]$ equals
$\rho_2 (1 - \rho_2^{L-1}) / (1 - \rho_2) + \rho_2^{L-1}$. -/
theorem sum_integral_probitTruncatedStickWeight_sq [IsProbabilityMeasure P] {α : ℕ → Ω → ℝ}
    (hαi : iIndepFun α P) (hαl : ∀ k, HasLaw (α k) (gaussianReal 0 1) P)
    {L : ℕ} (hL : 1 ≤ L) :
    let ρ₂ := ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1
    ∑ l ∈ Finset.range L, ∫ ω, (probitTruncatedStickWeight (fun k ↦ α k ω) L l) ^ 2 ∂P =
      ρ₂ * (1 - ρ₂ ^ (L - 1)) / (1 - ρ₂) + ρ₂ ^ (L - 1) := by
  dsimp only
  let V : ℕ → Ω → ℝ := fun k ω ↦ probitStickProp (α k ω)
  have hVi : iIndepFun V P :=
    hαi.comp (fun _ ↦ probitStickProp) (fun _ ↦ measurable_probitStickProp)
  have hVaem : ∀ k, AEMeasurable (V k) P := fun k ↦
    measurable_probitStickProp.comp_aemeasurable (hαl k).aemeasurable
  have hV_int : ∀ k, Integrable (V k) P := fun k ↦
    integrable_of_ae_mem_Icc (hVaem k)
      (Filter.Eventually.of_forall fun ω ↦ Ioo_subset_Icc_self (probitStickProp_mem_Ioo (α k ω)))
  have hV2_int : ∀ k, Integrable (fun ω ↦ (V k ω) ^ 2) P := fun k ↦
    integrable_sq_of_ae_mem_Icc (hVaem k)
      (Filter.Eventually.of_forall fun ω ↦ Ioo_subset_Icc_self (probitStickProp_mem_Ioo (α k ω)))
  have hρ₁ : ∀ k, ∫ ω, V k ω ∂P = 1 / 2 := fun k ↦
    integral_probitStickProp_of_hasLaw_gaussianReal (hαl k)
  have hρ₂ : ∀ k, ∫ ω, (V k ω) ^ 2 ∂P = ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1 := by
    intro k
    simpa [V, Function.comp_def] using
      (hαl k).integral_comp (measurable_probitStickProp.pow_const 2).aestronglyMeasurable
  have hρ₂_lt := integral_probitStickProp_sq_gaussianReal_lt_half
  have hne : ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1 ≠ 2 * (1 / 2 : ℝ) := by linarith
  have hmain := sum_integral_truncatedStickWeight_sq_of_ident hVi hV_int hV2_int hρ₁ hρ₂ hne hL
  have hq : 1 + (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) - 2 * (1 / 2 : ℝ) =
      ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1 := by ring
  rw [hq] at hmain
  have hrew :
      (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) *
          ((∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ (L - 1) - 1) /
        ((∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) - 2 * (1 / 2 : ℝ)) =
      (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) *
          (1 - (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ (L - 1)) /
        (1 - ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) := by
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [hrew] at hmain
  simpa only [probitTruncatedStickWeight_def] using hmain

/-- Strict positivity of the boundary-truncated `L`-component standard-Gaussian probit
shared-atom coincidence probability for every `1 ≤ L`. -/
theorem sum_integral_probitTruncatedStickWeight_sq_pos [IsProbabilityMeasure P] {α : ℕ → Ω → ℝ}
    (hαi : iIndepFun α P) (hαl : ∀ k, HasLaw (α k) (gaussianReal 0 1) P)
    {L : ℕ} (hL : 1 ≤ L) :
    0 < ∑ l ∈ Finset.range L, ∫ ω, (probitTruncatedStickWeight (fun k ↦ α k ω) L l) ^ 2 ∂P := by
  rw [sum_integral_probitTruncatedStickWeight_sq hαi hαl hL]
  have hρ₂_pos := integral_probitStickProp_sq_gaussianReal_pos
  have hρ₂_lt := integral_probitStickProp_sq_gaussianReal_lt_half
  have hpow_pos : 0 < (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ (L - 1) :=
    pow_pos hρ₂_pos (L - 1)
  have hpow_le : (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ (L - 1) ≤ 1 :=
    pow_le_one₀ hρ₂_pos.le (by linarith)
  have hterm1 : 0 ≤ (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) *
      (1 - (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ (L - 1)) /
      (1 - ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) :=
    div_nonneg (mul_nonneg hρ₂_pos.le (sub_nonneg.mpr hpow_le)) (by linarith)
  linarith

/-- Upper bound `≤ 1` on the boundary-truncated `L`-component standard-Gaussian probit
shared-atom coincidence probability for every `1 ≤ L`. -/
theorem sum_integral_probitTruncatedStickWeight_sq_le_one [IsProbabilityMeasure P] {α : ℕ → Ω → ℝ}
    (hαi : iIndepFun α P) (hαl : ∀ k, HasLaw (α k) (gaussianReal 0 1) P)
    {L : ℕ} (hL : 1 ≤ L) :
    ∑ l ∈ Finset.range L, ∫ ω, (probitTruncatedStickWeight (fun k ↦ α k ω) L l) ^ 2 ∂P ≤ 1 := by
  rw [sum_integral_probitTruncatedStickWeight_sq hαi hαl hL]
  have hρ₂_pos := integral_probitStickProp_sq_gaussianReal_pos
  have hρ₂_lt := integral_probitStickProp_sq_gaussianReal_lt_half
  have hpow_le : (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ (L - 1) ≤ 1 :=
    pow_le_one₀ hρ₂_pos.le (by linarith)
  have hfrac :
      (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) *
        (1 - (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ (L - 1)) /
        (1 - ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ≤
      1 - (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ (L - 1) := by
    rw [div_le_iff₀ (by linarith)]
    have hmul :
        (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) *
          (1 - (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ (L - 1)) ≤
        (1 - ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) *
          (1 - (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ (L - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hpow_le)
    linarith [mul_comm (1 - ∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1)
      (1 - (∫ x, (probitStickProp x) ^ 2 ∂gaussianReal 0 1) ^ (L - 1))]
  linarith

end GaussianWitness

end ProbabilityTheory
