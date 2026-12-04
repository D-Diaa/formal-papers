module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Mumford Good Metrics and Pre-Log-Log Hermitian Line Bundles

This module develops the local analytic and Picard-group foundations of Mumford good and
Burgos Gil--Kramer--Kühn pre-log-log singular Hermitian line bundles along normal-crossing
boundary divisors in logarithmic Arakelov geometry:

1. **Punctured log-log polydisks and Lelong slope decomposition**: on $(0, e^{-e}]^r$, we study
   potentials $\Phi(t) = \sum_j \alpha_j \log(1/t_j) + \psi_{\mathrm{ll}}(t)$ with pre-log-log
   remainder $|\psi_{\mathrm{ll}}(t)| \le C \prod_j (\log\log(1/t_j))^N$, proving asymptotic
   recovery and uniqueness of the boundary Lelong slope vector $\alpha$.
2. **Poincaré radial differential operators and good Hermitian metrics**: we formalize complex
   radial derivatives, the radial Laplacian, Poincaré-scaled operators, $C^2$-bounded smoothness
   criteria, Picard group closure ($\overline{\mathcal{O}}$, $\otimes$, $\vee$, $(-)^{\otimes m}$,
   rescaling $\overline{\mathcal{L}}(c)$), and Mumford's Poincaré curvature bound.
3. **Boundary-defect-free Poincaré--Lelong, Petersson metrics, and sharpness**: we prove exact
   algebraic Lelong divisor multiplicities with zero metric defect, formalize weight-$k$ Petersson
   modular metrics ($k \in \mathbb{Z}$) and Ramanujan's weight-$12$ cusp asymptotics, and prove
   sharpness via polynomial-growth metrics $\|e(z)\|^2 = |z_{j_0}|^{2\alpha_0}$.

## Main declarations

* `IsPolydiskPoint`, `logLogEnvelope`, `IsPreLogLogBounded`, `lelongLinearPart`, `HasLelongSlope`
* `lelongSlopeVec`, `lelongSlopeVec_unique`, `poincareDeriv1`, `poincareDeriv2`
* `smoothCurvatureDensity`, `IsRadialSliceSmooth`, `IsPreLogLogHermitianMetric`
* `PreLogLogHermitianSheaf`, `BoundaryMeromorphicSection`, `sectionNormSq`
* `poincare_lelong_preLogLog_defect_free`, `smoothCurvatureDensity_neg_log_sectionNormSq`
* `peterssonPotential`, `peterssonBundle`, `ramanujan_delta_petersson_decomposition`
* `not_isPreLogLogHermitianMetric_logSingularPotential`
* `anomalous_lelong_residue_of_logSingularPotential`

## Source correspondence

* D. Mumford, *Hirzebruch's proportionality theorem in the non-compact case*, Invent. Math. **42**
  (1977), 239--272.
* J. I. Burgos Gil, J. Kramer, and U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu **6** (2007), 1--172.
* G. Freixas i Montplet, *An arithmetic Riemann--Roch theorem for pointed stable curves*, Ann. Sci.
  Éc. Norm. Supér. (4) **42** (2009), 335--369.
* Companion labels: `def:ghb-polydisk-envelope`, `lem:ghb-loglog-asymptotics`,
  `def:ghb-preloglog-and-lelong-slope`, `lem:ghb-preloglog-ring-closure`,
  `thm:ghb-lelong-slope-unique`, `def:ghb-poincare-operators-good-metric`,
  `prop:ghb-c2-bounded-is-good`, `def:ghb-bundle-and-picard-ops`,
  `thm:ghb-picard-group-and-curvature`, `def:ghb-meromorphic-section`,
  `thm:ghb-poincare-lelong-defect-free`, `thm:ghb-petersson-automorphic-realization`,
  `thm:ghb-sharpness-log-blowup`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.ToroidalHeight.GoodHermitianBundle

open Filter
open scoped Topology

/-! ### Section 1: Punctured Log-Log Polydisks and Iterated Logarithmic Envelopes -/

/-- Canonical inner log-log polydisk cutoff radius $e^{-e} \in (0, 1)$. -/
noncomputable def polydiskCutoff : ℝ := Real.exp (-Real.exp 1)

/-- Strict positivity of the canonical polydisk cutoff radius $e^{-e}$. -/
theorem polydiskCutoff_pos : 0 < polydiskCutoff := Real.exp_pos (-Real.exp 1)

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
  linarith [two_le_exp_one]

/-- The inner polydisk cutoff $e^{-e}$ lies strictly inside $(0, e^{-1})$. -/
theorem polydiskCutoff_lt_exp_neg_one : polydiskCutoff < Real.exp (-1) :=
  Real.exp_lt_exp.mpr (by linarith [Real.one_lt_exp_iff.mpr one_pos])

/-- The inner polydisk cutoff $e^{-e}$ is strictly less than $1/2$. -/
theorem polydiskCutoff_lt_half : polydiskCutoff < 1 / 2 :=
  lt_of_lt_of_le polydiskCutoff_lt_exp_neg_one exp_neg_one_le_half

/-- Membership of $t : \mathrm{Fin}\,r \to \mathbb{R}$ in $\Delta_r^{\mathrm{ll}}$. -/
def IsPolydiskPoint (r : ℕ) (t : Fin r → ℝ) : Prop :=
  ∀ j : Fin r, 0 < t j ∧ t j ≤ polydiskCutoff

/-- Canonical polydisk basepoint $(e^{-e}, \dots, e^{-e}) \in \Delta_r^{\mathrm{ll}}$. -/
noncomputable def basePolydiskPoint (r : ℕ) : Fin r → ℝ := fun _ ↦ polydiskCutoff

/-- The canonical basepoint $(e^{-e}, \dots, e^{-e})$ inhabits $\Delta_r^{\mathrm{ll}}$. -/
theorem isPolydiskPoint_basePolydiskPoint (r : ℕ) : IsPolydiskPoint r (basePolydiskPoint r) :=
  fun _ ↦ ⟨polydiskCutoff_pos, le_rfl⟩

/-- Updating branch $j$ of a polydisk point by $s \in (0, e^{-e}]$ preserves polydisk bounds. -/
theorem IsPolydiskPoint.update {r : ℕ} {t : Fin r → ℝ} (ht : IsPolydiskPoint r t)
    (j : Fin r) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ polydiskCutoff) :
    IsPolydiskPoint r (Function.update t j s) := fun i ↦ by
  by_cases hij : i = j
  · subst hij
    simpa using ⟨hs0, hs1⟩
  · simpa [Function.update_of_ne hij] using ht i

/-- Every coordinate of a polydisk point lies in the open interval $(0, e^{-1})$. -/
theorem IsPolydiskPoint.mem_Ioo_exp_neg_one {r : ℕ} {t : Fin r → ℝ}
    (ht : IsPolydiskPoint r t) (j : Fin r) : t j ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) :=
  ⟨(ht j).1, lt_of_le_of_lt (ht j).2 polydiskCutoff_lt_exp_neg_one⟩

/-- Logarithmic radial coordinate $\ell(s) = \log(1/s)$. -/
noncomputable def logInv (s : ℝ) : ℝ := Real.log (1 / s)

/-- Iterated logarithmic radial coordinate $\ell\ell(s) = \log\log(1/s)$. -/
noncomputable def logLogInv (s : ℝ) : ℝ := Real.log (logInv s)

/-- Algebraic identity $\log(1/s) = -\log s$ for all $s \in \mathbb{R}$. -/
theorem logInv_eq_neg_log (s : ℝ) : logInv s = -Real.log s := by rw [logInv, one_div, Real.log_inv]

/-- On $(0, e^{-1})$, $\log(1/s) > 1$. -/
theorem one_lt_logInv_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    1 < logInv s := by
  have hlt := Real.log_lt_log hs.1 hs.2
  rw [Real.log_exp] at hlt
  linarith [logInv_eq_neg_log s]

/-- On $(0, e^{-1})$, $\log(1/s) > 0$. -/
theorem logInv_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    0 < logInv s := lt_trans zero_lt_one (one_lt_logInv_of_mem_Ioo hs)

/-- On $(0, e^{-e}]$, $\log(1/s) \ge e$. -/
theorem exp_one_le_logInv {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ polydiskCutoff) :
    Real.exp 1 ≤ logInv s := by
  have hle := Real.log_le_log hs0 hs1
  rw [polydiskCutoff, Real.log_exp] at hle
  linarith [logInv_eq_neg_log s]

/-- On $(0, e^{-e}]$, $\log\log(1/s) \ge 1$. -/
theorem one_le_logLogInv {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ polydiskCutoff) :
    1 ≤ logLogInv s := by
  simpa [logLogInv, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (exp_one_le_logInv hs0 hs1)

/-- Normal-crossing log-log envelope $\mathcal{E}_{r, N}(t) = \prod_j (\log\log(1/t_j))^N$. -/
noncomputable def logLogEnvelope (r N : ℕ) (t : Fin r → ℝ) : ℝ :=
  ∏ j : Fin r, (logLogInv (t j)) ^ N

@[scoped simp] theorem logLogEnvelope_zero_order (r : ℕ) (t : Fin r → ℝ) :
    logLogEnvelope r 0 t = 1 := by simp [logLogEnvelope]

/-- On $\Delta_r^{\mathrm{ll}}$, $\mathcal{E}_{r, N}(t) \ge 1$ for every $N \in \mathbb{N}$. -/
theorem one_le_logLogEnvelope {r : ℕ} (N : ℕ) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    1 ≤ logLogEnvelope r N t :=
  Finset.one_le_prod₀ fun j _ ↦ one_le_pow₀ (one_le_logLogInv (ht j).1 (ht j).2)

/-- Positivity of $\mathcal{E}_{r, N}(t)$ on $\Delta_r^{\mathrm{ll}}$. -/
theorem logLogEnvelope_pos {r : ℕ} (N : ℕ) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    0 < logLogEnvelope r N t := lt_of_lt_of_le zero_lt_one (one_le_logLogEnvelope N ht)

/-- Monotonicity of $\mathcal{E}_{r, N}(t)$ in $N$ on $\Delta_r^{\mathrm{ll}}$. -/
theorem logLogEnvelope_mono_order {r : ℕ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    logLogEnvelope r N₁ t ≤ logLogEnvelope r N₂ t :=
  Finset.prod_le_prod₀
    (fun j _ ↦ pow_nonneg (le_trans zero_le_one (one_le_logLogInv (ht j).1 (ht j).2)) N₁)
    (fun j _ ↦ pow_le_pow_right₀ (one_le_logLogInv (ht j).1 (ht j).2) hN)

/-- Multiplicativity of log-log envelopes in the order $N$. -/
theorem logLogEnvelope_mul (r N₁ N₂ : ℕ) (t : Fin r → ℝ) :
    logLogEnvelope r N₁ t * logLogEnvelope r N₂ t = logLogEnvelope r (N₁ + N₂) t := by
  rw [logLogEnvelope, logLogEnvelope, logLogEnvelope, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ (pow_add _ N₁ N₂).symm

/-- Right-hand limit $\lim_{s \to 0^+} \log(1/s) = +\infty$. -/
theorem tendsto_logInv_nhdsGT_zero : Tendsto logInv (𝓝[>] (0 : ℝ)) atTop :=
  (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun s ↦
    (logInv_eq_neg_log s).symm

/-- Sub-logarithmic vanishing $\lim_{s \to 0^+} (\log\log(1/s))^N / \log(1/s) = 0$. -/
theorem tendsto_pow_logLogInv_div_logInv_nhdsGT_zero (N : ℕ) :
    Tendsto (fun s : ℝ ↦ (logLogInv s) ^ N / logInv s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 N one_ne_zero).comp
    tendsto_logInv_nhdsGT_zero).congr fun _ ↦ by simp [logLogInv]

/-! ### Section 2: Pre-Log-Log Bounds and Uniqueness of the Boundary Lelong Slope Vector -/

/-- Fixed-order pre-log-log bound $|\psi(t)| \le C\,\mathcal{E}_{r,N}(t)$ on polydisks. -/
def IsPreLogLogBoundedOfOrder (r N : ℕ) (ψ : (Fin r → ℝ) → ℝ) : Prop :=
  ∃ C ≥ 0, ∀ t : Fin r → ℝ, IsPolydiskPoint r t → |ψ t| ≤ C * logLogEnvelope r N t

/-- Pre-log-log growth bound of some finite order $N \in \mathbb{N}$ on $\Delta_r^{\mathrm{ll}}$. -/
def IsPreLogLogBounded (r : ℕ) (ψ : (Fin r → ℝ) → ℝ) : Prop :=
  ∃ N : ℕ, IsPreLogLogBoundedOfOrder r N ψ

/-- Any fixed-order pre-log-log bound implies `IsPreLogLogBounded`. -/
theorem IsPreLogLogBoundedOfOrder.isPreLogLogBounded {r N : ℕ} {ψ : (Fin r → ℝ) → ℝ}
    (h : IsPreLogLogBoundedOfOrder r N ψ) : IsPreLogLogBounded r ψ := ⟨N, h⟩

/-- Uniformly bounded functions on $\Delta_r^{\mathrm{ll}}$ have pre-log-log order $0$. -/
theorem isPreLogLogBoundedOfOrder_zero_of_bdd {r : ℕ} {ψ : (Fin r → ℝ) → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ t, IsPolydiskPoint r t → |ψ t| ≤ C) :
    IsPreLogLogBoundedOfOrder r 0 ψ :=
  ⟨C, hC, fun t ht ↦ by simpa using hψ t ht⟩

/-- Constant functions on $\Delta_r^{\mathrm{ll}}$ are pre-log-log bounded. -/
theorem isPreLogLogBounded_const (r : ℕ) (c : ℝ) : IsPreLogLogBounded r (fun _ ↦ c) :=
  (isPreLogLogBoundedOfOrder_zero_of_bdd (abs_nonneg c) fun _ _ ↦ le_rfl).isPreLogLogBounded

/-- The zero function on $\Delta_r^{\mathrm{ll}}$ is pre-log-log bounded. -/
theorem isPreLogLogBounded_zero (r : ℕ) : IsPreLogLogBounded r 0 := isPreLogLogBounded_const r 0

/-- Sum closure of pre-log-log bounded functions on $\Delta_r^{\mathrm{ll}}$. -/
theorem IsPreLogLogBounded.add {r : ℕ} {ψ₁ ψ₂ : (Fin r → ℝ) → ℝ}
    (h₁ : IsPreLogLogBounded r ψ₁) (h₂ : IsPreLogLogBounded r ψ₂) :
    IsPreLogLogBounded r (fun t ↦ ψ₁ t + ψ₂ t) := by
  rcases h₁, h₂ with ⟨⟨N₁, C₁, hC₁, hb₁⟩, ⟨N₂, C₂, hC₂, hb₂⟩⟩
  refine ⟨max N₁ N₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun t ht ↦ ?_⟩
  have hm₁ := mul_le_mul_of_nonneg_left (logLogEnvelope_mono_order (le_max_left N₁ N₂) ht) hC₁
  have hm₂ := mul_le_mul_of_nonneg_left (logLogEnvelope_mono_order (le_max_right N₁ N₂) ht) hC₂
  linarith [abs_add_le (ψ₁ t) (ψ₂ t), hb₁ t ht, hb₂ t ht]

/-- Negation closure of pre-log-log bounded functions on $\Delta_r^{\mathrm{ll}}$. -/
theorem IsPreLogLogBounded.neg {r : ℕ} {ψ : (Fin r → ℝ) → ℝ} :
    IsPreLogLogBounded r ψ → IsPreLogLogBounded r (fun t ↦ -ψ t) :=
  fun ⟨N, C, hC, hb⟩ ↦ ⟨N, C, hC, fun t ht ↦ by simpa using hb t ht⟩

/-- Scalar-multiplication closure of pre-log-log bounded functions on $\Delta_r^{\mathrm{ll}}$. -/
theorem IsPreLogLogBounded.smul {r : ℕ} (c : ℝ) {ψ : (Fin r → ℝ) → ℝ} :
    IsPreLogLogBounded r ψ → IsPreLogLogBounded r (fun t ↦ c * ψ t) :=
  fun ⟨N, C, hC, hb⟩ ↦ ⟨N, |c| * C, mul_nonneg (abs_nonneg c) hC, fun t ht ↦ by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg c)⟩

/-- Product closure of pre-log-log bounded functions on $\Delta_r^{\mathrm{ll}}$. -/
theorem IsPreLogLogBounded.mul {r : ℕ} {ψ₁ ψ₂ : (Fin r → ℝ) → ℝ}
    (h₁ : IsPreLogLogBounded r ψ₁) (h₂ : IsPreLogLogBounded r ψ₂) :
    IsPreLogLogBounded r (fun t ↦ ψ₁ t * ψ₂ t) := by
  rcases h₁, h₂ with ⟨⟨N₁, C₁, hC₁, hb₁⟩, ⟨N₂, C₂, hC₂, hb₂⟩⟩
  refine ⟨N₁ + N₂, C₁ * C₂, mul_nonneg hC₁ hC₂, fun t ht ↦ ?_⟩
  rw [abs_mul, ← logLogEnvelope_mul]
  linarith [mul_le_mul (hb₁ t ht) (hb₂ t ht) (abs_nonneg _)
    (mul_nonneg hC₁ (logLogEnvelope_pos N₁ ht).le)]

/-- Normal-crossing logarithmic linear form $L_\alpha(t) = \sum_j \alpha_j \log(1/t_j)$. -/
noncomputable def lelongLinearPart (r : ℕ) (α : Fin r → ℝ) (t : Fin r → ℝ) : ℝ :=
  ∑ j : Fin r, α j * logInv (t j)

@[scoped simp] theorem lelongLinearPart_zero (r : ℕ) (t : Fin r → ℝ) :
    lelongLinearPart r 0 t = 0 := by simp [lelongLinearPart]

/-- Additivity of `lelongLinearPart` in the slope vector $\alpha$. -/
theorem lelongLinearPart_add (r : ℕ) (α₁ α₂ : Fin r → ℝ) (t : Fin r → ℝ) :
    lelongLinearPart r (α₁ + α₂) t = lelongLinearPart r α₁ t + lelongLinearPart r α₂ t := by
  simp [lelongLinearPart, add_mul, Finset.sum_add_distrib]

/-- Evaluation of `lelongLinearPart` on a single-branch slope vector `Pi.single j₀ c`. -/
theorem lelongLinearPart_single (r : ℕ) (j₀ : Fin r) (c : ℝ) (t : Fin r → ℝ) :
    lelongLinearPart r (Pi.single j₀ c) t = c * logInv (t j₀) := by
  rw [lelongLinearPart, Fintype.sum_eq_single j₀ (fun i hi ↦ by simp [Pi.single_eq_of_ne hi])]
  simp

private lemma lelongLinearPart_update {r : ℕ} (α : Fin r → ℝ) (t : Fin r → ℝ) (j : Fin r) (s : ℝ) :
    lelongLinearPart r α (Function.update t j s) =
      (∑ i ∈ Finset.univ.erase j, α i * logInv (t i)) + α j * logInv s := by
  unfold lelongLinearPart
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- A potential $\Phi$ has Lelong slope $\alpha$ if $\Phi - L_\alpha$ is pre-log-log bounded. -/
def HasLelongSlope (r : ℕ) (Φ : (Fin r → ℝ) → ℝ) (α : Fin r → ℝ) : Prop :=
  IsPreLogLogBounded r (fun t ↦ Φ t - lelongLinearPart r α t)

/-- Equivalence between `HasLelongSlope r Φ α` and $\Phi = L_\alpha + \psi_{\mathrm{ll}}$. -/
theorem hasLelongSlope_iff_exists_decomposition (r : ℕ) (Φ : (Fin r → ℝ) → ℝ) (α : Fin r → ℝ) :
    HasLelongSlope r Φ α ↔ ∃ ψ : (Fin r → ℝ) → ℝ,
      IsPreLogLogBounded r ψ ∧ ∀ t, IsPolydiskPoint r t → Φ t = lelongLinearPart r α t + ψ t := by
  refine ⟨fun h ↦ ⟨fun t ↦ Φ t - lelongLinearPart r α t, h, fun _ _ ↦ by ring⟩, ?_⟩
  rintro ⟨ψ, ⟨N, C, hC, hb⟩, heq⟩
  refine ⟨N, C, hC, fun t ht ↦ ?_⟩
  simpa [heq t ht] using hb t ht

/-- Vanishing Lelong slope (`α = 0`) is equivalent to `IsPreLogLogBounded r Φ`. -/
theorem hasLelongSlope_zero_iff (r : ℕ) (Φ : (Fin r → ℝ) → ℝ) :
    HasLelongSlope r Φ 0 ↔ IsPreLogLogBounded r Φ := by simp [HasLelongSlope]

/-- Pure Lelong linear potentials $L_\alpha$ have exact Lelong slope vector $\alpha$. -/
theorem hasLelongSlope_lelongLinearPart (r : ℕ) (α : Fin r → ℝ) :
    HasLelongSlope r (lelongLinearPart r α) α := by
  simpa [HasLelongSlope, sub_self] using isPreLogLogBounded_const r 0

/-- Additivity of Lelong slope decompositions under sum of potentials. -/
theorem HasLelongSlope.add {r : ℕ} {Φ₁ Φ₂ : (Fin r → ℝ) → ℝ} {α₁ α₂ : Fin r → ℝ}
    (h₁ : HasLelongSlope r Φ₁ α₁) (h₂ : HasLelongSlope r Φ₂ α₂) :
    HasLelongSlope r (fun t ↦ Φ₁ t + Φ₂ t) (α₁ + α₂) := by
  rcases IsPreLogLogBounded.add h₁ h₂ with ⟨N, C, hC, hb⟩
  refine ⟨N, C, hC, fun t ht ↦ ?_⟩
  have hrew : (Φ₁ t + Φ₂ t) - lelongLinearPart r (α₁ + α₂) t =
      (Φ₁ t - lelongLinearPart r α₁ t) + (Φ₂ t - lelongLinearPart r α₂ t) := by
    rw [lelongLinearPart_add]
    ring
  simpa [hrew] using hb t ht

/-- Asymptotic boundary Lelong slope vector $\mathrm{slope}(\Phi) : \mathrm{Fin}\,r \to \mathbb{R}$
defined along branch $j$ by $\lim_{s \to 0^+} \Phi(t^\star[j \mapsto s]) / \log(1/s)$. -/
noncomputable def lelongSlopeVec (r : ℕ) (Φ : (Fin r → ℝ) → ℝ) : Fin r → ℝ :=
  fun j ↦ limUnder (𝓝[>] (0 : ℝ))
    (fun s ↦ Φ (Function.update (basePolydiskPoint r) j s) / logInv s)

/-- Pre-log-log bounded remainders vanish when divided by $\log(1/s)$ as $s \to 0^+$. -/
theorem tendsto_div_logInv_zero_of_isPreLogLogBounded {r : ℕ} {ψ : (Fin r → ℝ) → ℝ}
    (hψ : IsPreLogLogBounded r ψ) {t₀ : Fin r → ℝ} (ht₀ : IsPolydiskPoint r t₀) (j : Fin r) :
    Tendsto (fun s : ℝ ↦ ψ (Function.update t₀ j s) / logInv s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rcases hψ with ⟨N, C, hC, hbound⟩
  let K : ℝ := C * ∏ i ∈ Finset.univ.erase j, (logLogInv (t₀ i)) ^ N
  have hK : Tendsto (fun s : ℝ ↦ K * ((logLogInv s) ^ N / logInv s)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_pow_logLogInv_div_logInv_nhdsGT_zero N).const_mul K
  have hneg : Tendsto (fun s : ℝ ↦ -(K * ((logLogInv s) ^ N / logInv s))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hK.neg
  have habs : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      |ψ (Function.update t₀ j s) / logInv s| ≤ K * ((logLogInv s) ^ N / logInv s) := by
    filter_upwards [Ioc_mem_nhdsGT polydiskCutoff_pos] with s hs
    have hlog_pos : 0 < logInv s := lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_logInv hs.1 hs.2)
    rw [abs_div, abs_of_pos hlog_pos]
    have hb := hbound (Function.update t₀ j s) (ht₀.update j hs.1 hs.2)
    have henv : logLogEnvelope r N (Function.update t₀ j s) =
        (∏ i ∈ Finset.univ.erase j, (logLogInv (t₀ i)) ^ N) * (logLogInv s) ^ N := by
      unfold logLogEnvelope
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [henv] at hb
    exact (div_le_div_of_nonneg_right hb hlog_pos.le).trans_eq (by
      dsimp [K]
      ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hK
    (habs.mono fun _ ↦ neg_le_of_abs_le) (habs.mono fun _ ↦ le_of_abs_le)

/-- **Asymptotic Lelong Slope Recovery**: if $\Phi$ has Lelong slope $\alpha$, then along every
branch $j$ from any $t_0 \in \Delta_r^{\mathrm{ll}}$,
$\lim_{s \to 0^+} \Phi(t_0[j \mapsto s]) / \log(1/s) = \alpha_j$. -/
theorem tendsto_div_logInv_of_hasLelongSlope {r : ℕ} {Φ : (Fin r → ℝ) → ℝ}
    {α : Fin r → ℝ} (hΦ : HasLelongSlope r Φ α)
    {t₀ : Fin r → ℝ} (ht₀ : IsPolydiskPoint r t₀) (j : Fin r) :
    Tendsto (fun s : ℝ ↦ Φ (Function.update t₀ j s) / logInv s) (𝓝[>] (0 : ℝ)) (𝓝 (α j)) := by
  let C_other : ℝ := ∑ i ∈ Finset.univ.erase j, α i * logInv (t₀ i)
  have hother : Tendsto (fun s : ℝ ↦ C_other / logInv s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_logInv_nhdsGT_zero
  have hsum : Tendsto (fun s : ℝ ↦ α j + C_other / logInv s +
      (Φ (Function.update t₀ j s) - lelongLinearPart r α (Function.update t₀ j s)) / logInv s)
      (𝓝[>] (0 : ℝ)) (𝓝 (α j)) := by
    simpa using (tendsto_const_nhds.add hother).add
      (tendsto_div_logInv_zero_of_isPreLogLogBounded hΦ ht₀ j)
  refine hsum.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT polydiskCutoff_pos] with s hs
  have hlog_ne : logInv s ≠ 0 :=
    (lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_logInv hs.1 hs.2)).ne'
  rw [lelongLinearPart_update α t₀ j s]
  dsimp [C_other]
  field_simp [hlog_ne]
  ring

/-- Functional recovery `lelongSlopeVec r Φ = α` from `HasLelongSlope r Φ α`. -/
theorem lelongSlopeVec_eq_of_hasLelongSlope {r : ℕ} {Φ : (Fin r → ℝ) → ℝ}
    {α : Fin r → ℝ} (hΦ : HasLelongSlope r Φ α) : lelongSlopeVec r Φ = α :=
  funext fun j ↦ (tendsto_div_logInv_of_hasLelongSlope hΦ
    (isPolydiskPoint_basePolydiskPoint r) j).limUnder_eq

/-- **Uniqueness of the Boundary Lelong Slope Vector** (Mumford 1977 and Burgos Gil--Kramer--Kühn
2007): any two boundary Lelong slope vectors of $\Phi$ modulo pre-log-log remainders coincide. -/
theorem lelongSlopeVec_unique {r : ℕ} {Φ : (Fin r → ℝ) → ℝ}
    {α₁ α₂ : Fin r → ℝ} (h₁ : HasLelongSlope r Φ α₁) (h₂ : HasLelongSlope r Φ α₂) : α₁ = α₂ := by
  rw [← lelongSlopeVec_eq_of_hasLelongSlope h₁, lelongSlopeVec_eq_of_hasLelongSlope h₂]

/-! ### Section 3: Poincaré Radial Differential Operators and Good Hermitian Metrics -/

/-- First radial partial derivative $\partial_j \Phi(t)$. -/
noncomputable def radialPartial {r : ℕ} (j : Fin r) (Φ : (Fin r → ℝ) → ℝ) (t : Fin r → ℝ) : ℝ :=
  deriv (fun s ↦ Φ (Function.update t j s)) (t j)

/-- Second radial partial derivative $\partial_j^2 \Phi(t)$. -/
noncomputable def radialPartial2 {r : ℕ} (j : Fin r) (Φ : (Fin r → ℝ) → ℝ) (t : Fin r → ℝ) : ℝ :=
  deriv (deriv (fun s ↦ Φ (Function.update t j s))) (t j)

/-- Complex radial Laplacian $\Delta_j^{\mathrm{rad}}\Phi(t) = \partial_j^2\Phi(t) +
t_j^{-1}\partial_j\Phi(t) = 4\partial_{z_j}\partial_{\bar z_j}\Phi(t)$. -/
noncomputable def radialLaplacian {r : ℕ} (j : Fin r) (Φ : (Fin r → ℝ) → ℝ) (t : Fin r → ℝ) : ℝ :=
  radialPartial2 j Φ t + radialPartial j Φ t / t j

/-- First Poincaré-scaled radial operator $\mathcal{D}_j^{(1)}\Phi(t) =
t_j\log(1/t_j)\,\partial_j\Phi(t)$. -/
noncomputable def poincareDeriv1 {r : ℕ} (j : Fin r) (Φ : (Fin r → ℝ) → ℝ) (t : Fin r → ℝ) : ℝ :=
  t j * logInv (t j) * radialPartial j Φ t

/-- Second Poincaré-scaled complex-radial operator $\mathcal{D}_j^{(2)}\Phi(t) =
t_j^2(\log(1/t_j))^2 \Delta_j^{\mathrm{rad}}\Phi(t)$. -/
noncomputable def poincareDeriv2 {r : ℕ} (j : Fin r) (Φ : (Fin r → ℝ) → ℝ) (t : Fin r → ℝ) : ℝ :=
  (t j) ^ 2 * (logInv (t j)) ^ 2 * radialLaplacian j Φ t

/-- Smooth Chern curvature density $\omega_{\mathrm{curv}}(\Phi)(t) =
\frac{1}{4\pi}\sum_j \Delta_j^{\mathrm{rad}}\Phi(t)$ on $\Delta_r^{\mathrm{ll}}$. -/
noncomputable def smoothCurvatureDensity {r : ℕ} (Φ : (Fin r → ℝ) → ℝ) (t : Fin r → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∑ j : Fin r, radialLaplacian j Φ t

/-- Radial $C^2$ slice differentiability on the open polydisk neighborhood $(0, e^{-1})$. -/
def IsRadialSliceSmooth (r : ℕ) (Φ : (Fin r → ℝ) → ℝ) : Prop :=
  ∀ t : Fin r → ℝ, IsPolydiskPoint r t → ∀ j : Fin r,
    (∀ s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      DifferentiableAt ℝ (fun u ↦ Φ (Function.update t j u)) s) ∧
      DifferentiableAt ℝ (deriv (fun u ↦ Φ (Function.update t j u))) (t j)

/-- **Mumford Good / Burgos--Kramer--Kühn Pre-Log-Log Hermitian Metric Potential**:
vanishing Lelong slope (`α = 0`), radial slice smoothness on $(0, e^{-1})$, and pre-log-log
bounds on $\mathcal{D}_j^{(1)}\Phi$ and $\mathcal{D}_j^{(2)}\Phi$ along every branch $j$. -/
def IsPreLogLogHermitianMetric (r : ℕ) (Φ : (Fin r → ℝ) → ℝ) : Prop :=
  HasLelongSlope r Φ 0 ∧
    IsRadialSliceSmooth r Φ ∧
    (∀ j : Fin r, IsPreLogLogBounded r (poincareDeriv1 j Φ)) ∧
    (∀ j : Fin r, IsPreLogLogBounded r (poincareDeriv2 j Φ))

/-- Every pre-log-log Hermitian metric potential is pre-log-log bounded. -/
theorem IsPreLogLogHermitianMetric.isPreLogLogBounded {r : ℕ} {Φ : (Fin r → ℝ) → ℝ}
    (hΦ : IsPreLogLogHermitianMetric r Φ) : IsPreLogLogBounded r Φ :=
  (hasLelongSlope_zero_iff r Φ).mp hΦ.1

/-- Every pre-log-log Hermitian metric potential has vanishing Lelong slope vector. -/
theorem lelongSlopeVec_eq_zero_of_isPreLogLogHermitianMetric {r : ℕ}
    {Φ : (Fin r → ℝ) → ℝ} (hΦ : IsPreLogLogHermitianMetric r Φ) : lelongSlopeVec r Φ = 0 :=
  lelongSlopeVec_eq_of_hasLelongSlope hΦ.1

/-- Constant functions on $\Delta_r^{\mathrm{ll}}$ are radially slice-smooth. -/
theorem isRadialSliceSmooth_const (r : ℕ) (c : ℝ) : IsRadialSliceSmooth r (fun _ ↦ c) :=
  fun _ _ _ ↦ ⟨fun _ _ ↦ differentiableAt_const c, by simp⟩

/-- Additivity of `radialPartial`, `radialPartial2`, and `radialLaplacian` on polydisks. -/
theorem radialLaplacian_add {r : ℕ} {Φ₁ Φ₂ : (Fin r → ℝ) → ℝ}
    (h₁ : IsRadialSliceSmooth r Φ₁) (h₂ : IsRadialSliceSmooth r Φ₂)
    {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r) :
    radialPartial j (fun x ↦ Φ₁ x + Φ₂ x) t = radialPartial j Φ₁ t + radialPartial j Φ₂ t ∧
      radialPartial2 j (fun x ↦ Φ₁ x + Φ₂ x) t = radialPartial2 j Φ₁ t + radialPartial2 j Φ₂ t ∧
      radialLaplacian j (fun x ↦ Φ₁ x + Φ₂ x) t =
        radialLaplacian j Φ₁ t + radialLaplacian j Φ₂ t := by
  have hmem := ht.mem_Ioo_exp_neg_one j
  have hp1 : radialPartial j (fun x ↦ Φ₁ x + Φ₂ x) t =
      radialPartial j Φ₁ t + radialPartial j Φ₂ t :=
    deriv_add ((h₁ t ht j).1 (t j) hmem) ((h₂ t ht j).1 (t j) hmem)
  have hev : deriv (fun u ↦ Φ₁ (Function.update t j u) + Φ₂ (Function.update t j u)) =ᶠ[𝓝 (t j)]
      fun u ↦ deriv (fun v ↦ Φ₁ (Function.update t j v)) u +
        deriv (fun v ↦ Φ₂ (Function.update t j v)) u := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
    exact deriv_add ((h₁ t ht j).1 s hs) ((h₂ t ht j).1 s hs)
  have hp2 : radialPartial2 j (fun x ↦ Φ₁ x + Φ₂ x) t =
      radialPartial2 j Φ₁ t + radialPartial2 j Φ₂ t := by
    rw [radialPartial2, hev.deriv_eq]
    exact deriv_add (h₁ t ht j).2 (h₂ t ht j).2
  refine ⟨hp1, hp2, ?_⟩
  rw [radialLaplacian, radialLaplacian, radialLaplacian, hp1, hp2]
  ring

/-- Scalar linearity of `radialPartial`, `radialPartial2`, and `radialLaplacian`. -/
theorem radialLaplacian_smul {r : ℕ} (c : ℝ) {Φ : (Fin r → ℝ) → ℝ}
    (hΦ : IsRadialSliceSmooth r Φ) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r) :
    radialPartial j (fun x ↦ c * Φ x) t = c * radialPartial j Φ t ∧
      radialPartial2 j (fun x ↦ c * Φ x) t = c * radialPartial2 j Φ t ∧
      radialLaplacian j (fun x ↦ c * Φ x) t = c * radialLaplacian j Φ t := by
  have hmem := ht.mem_Ioo_exp_neg_one j
  have hp1 : radialPartial j (fun x ↦ c * Φ x) t = c * radialPartial j Φ t :=
    deriv_const_mul c ((hΦ t ht j).1 (t j) hmem)
  have hev : deriv (fun u ↦ c * Φ (Function.update t j u)) =ᶠ[𝓝 (t j)]
      fun u ↦ c * deriv (fun v ↦ Φ (Function.update t j v)) u := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
    exact deriv_const_mul c ((hΦ t ht j).1 s hs)
  have hp2 : radialPartial2 j (fun x ↦ c * Φ x) t = c * radialPartial2 j Φ t := by
    rw [radialPartial2, hev.deriv_eq]
    exact deriv_const_mul c (hΦ t ht j).2
  refine ⟨hp1, hp2, ?_⟩
  rw [radialLaplacian, radialLaplacian, hp1, hp2]
  ring

/-- Additivity of `IsRadialSliceSmooth`. -/
theorem IsRadialSliceSmooth.add {r : ℕ} {Φ₁ Φ₂ : (Fin r → ℝ) → ℝ}
    (h₁ : IsRadialSliceSmooth r Φ₁) (h₂ : IsRadialSliceSmooth r Φ₂) :
    IsRadialSliceSmooth r (fun t ↦ Φ₁ t + Φ₂ t) := fun t ht j ↦ by
  refine ⟨fun s hs ↦ ((h₁ t ht j).1 s hs).add ((h₂ t ht j).1 s hs), ?_⟩
  have hev : deriv (fun u ↦ Φ₁ (Function.update t j u) + Φ₂ (Function.update t j u)) =ᶠ[𝓝 (t j)]
      fun u ↦ deriv (fun v ↦ Φ₁ (Function.update t j v)) u +
        deriv (fun v ↦ Φ₂ (Function.update t j v)) u := by
    filter_upwards [isOpen_Ioo.mem_nhds (ht.mem_Ioo_exp_neg_one j)] with s hs
    exact deriv_add ((h₁ t ht j).1 s hs) ((h₂ t ht j).1 s hs)
  exact hev.differentiableAt_iff.mpr (((h₁ t ht j).2).add ((h₂ t ht j).2))

/-- Scalar-multiplication closure of `IsRadialSliceSmooth`. -/
theorem IsRadialSliceSmooth.smul {r : ℕ} (c : ℝ) {Φ : (Fin r → ℝ) → ℝ}
    (hΦ : IsRadialSliceSmooth r Φ) : IsRadialSliceSmooth r (fun t ↦ c * Φ t) := fun t ht j ↦ by
  refine ⟨fun s hs ↦ ((hΦ t ht j).1 s hs).const_mul c, ?_⟩
  have hev : deriv (fun u ↦ c * Φ (Function.update t j u)) =ᶠ[𝓝 (t j)]
      fun u ↦ c * deriv (fun v ↦ Φ (Function.update t j v)) u := by
    filter_upwards [isOpen_Ioo.mem_nhds (ht.mem_Ioo_exp_neg_one j)] with s hs
    exact deriv_const_mul c ((hΦ t ht j).1 s hs)
  exact hev.differentiableAt_iff.mpr (((hΦ t ht j).2).const_mul c)

private lemma mul_logInv_sq_le_four {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ polydiskCutoff) :
    s * (logInv s) ^ 2 ≤ 4 := by
  have hu_pos : 0 < logInv s := lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_logInv hs0 hs1)
  have hsq : (logInv s / 2) ^ 2 ≤ (Real.exp (logInv s / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (logInv s / 2)]) 2
  have hexp_sq : (Real.exp (logInv s / 2)) ^ 2 = s⁻¹ := by
    rw [← Real.exp_nat_mul, logInv_eq_neg_log]
    have harg : (2 : ℝ) * (-Real.log s / 2) = -Real.log s := by ring
    rw [Nat.cast_ofNat, harg, Real.exp_neg, Real.exp_log hs0]
  rw [hexp_sq] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq hs0.le
  rw [mul_inv_cancel₀ hs0.ne'] at hmul
  linarith

private lemma mul_logInv_le_four {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ polydiskCutoff) :
    s * logInv s ≤ 4 := by
  have hu1 : 1 ≤ logInv s :=
    le_trans (Real.one_lt_exp_iff.mpr one_pos).le (exp_one_le_logInv hs0 hs1)
  exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hs0.le) (mul_logInv_sq_le_four hs0 hs1)

private lemma sq_mul_logInv_sq_le_four {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ polydiskCutoff) :
    s ^ 2 * (logInv s) ^ 2 ≤ 4 := by
  have hs_le_one : s ≤ 1 := le_trans hs1 (lt_trans polydiskCutoff_lt_half (by norm_num)).le
  have hle := mul_le_mul_of_nonneg_right hs_le_one (by positivity : 0 ≤ s * (logInv s) ^ 2)
  have hring : s ^ 2 * (logInv s) ^ 2 = s * (s * (logInv s) ^ 2) := by ring
  linarith [mul_logInv_sq_le_four hs0 hs1]

/-- **Smooth $C^2$-Bounded Criterion**: every radially slice-smooth function $\Phi$ with
uniformly bounded value and first/second radial derivatives on $\Delta_r^{\mathrm{ll}}$ defines
a pre-log-log Hermitian metric potential of order $N = 0$. -/
theorem isPreLogLogHermitianMetric_of_c2Bounded {r : ℕ} {Φ : (Fin r → ℝ) → ℝ}
    (hsmooth : IsRadialSliceSmooth r Φ)
    {M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb0 : ∀ t, IsPolydiskPoint r t → |Φ t| ≤ M₀)
    (hb1 : ∀ t, IsPolydiskPoint r t → ∀ j, |radialPartial j Φ t| ≤ M₁)
    (hb2 : ∀ t, IsPolydiskPoint r t → ∀ j, |radialPartial2 j Φ t| ≤ M₂) :
    IsPreLogLogHermitianMetric r Φ := by
  refine ⟨(hasLelongSlope_zero_iff r Φ).mpr
    (isPreLogLogBoundedOfOrder_zero_of_bdd hM₀ hb0).isPreLogLogBounded, hsmooth, ?_, ?_⟩
  · refine fun j ↦ (isPreLogLogBoundedOfOrder_zero_of_bdd (by positivity : 0 ≤ 4 * M₁)
      fun t ht ↦ ?_).isPreLogLogBounded
    have hlog := lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_logInv (ht j).1 (ht j).2)
    rw [poincareDeriv1, abs_mul, abs_mul, abs_of_pos (ht j).1, abs_of_pos hlog]
    exact mul_le_mul (mul_logInv_le_four (ht j).1 (ht j).2) (hb1 t ht j)
      (abs_nonneg _) (by positivity)
  · refine fun j ↦ (isPreLogLogBoundedOfOrder_zero_of_bdd (by positivity : 0 ≤ 4 * M₂ + 4 * M₁)
      fun t ht ↦ ?_).isPreLogLogBounded
    unfold poincareDeriv2 radialLaplacian
    have hs0 : 0 < t j := (ht j).1
    have hexpand :
        (t j) ^ 2 * (logInv (t j)) ^ 2 * (radialPartial2 j Φ t + radialPartial j Φ t / t j) =
          ((t j) ^ 2 * (logInv (t j)) ^ 2) * radialPartial2 j Φ t +
            (t j * (logInv (t j)) ^ 2) * radialPartial j Φ t := by field_simp [hs0.ne']
    rw [hexpand]
    have ht1 : |((t j) ^ 2 * (logInv (t j)) ^ 2) * radialPartial2 j Φ t| ≤ 4 * M₂ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (sq_mul_logInv_sq_le_four hs0 (ht j).2) (hb2 t ht j)
        (abs_nonneg _) (by positivity)
    have ht2 : |(t j * (logInv (t j)) ^ 2) * radialPartial j Φ t| ≤ 4 * M₁ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_logInv_sq_le_four hs0 (ht j).2) (hb1 t ht j)
        (abs_nonneg _) (by positivity)
    exact le_trans (abs_add_le _ _) (add_le_add ht1 ht2)

/-- Constant potentials $\Phi \equiv c$ define pre-log-log Hermitian metrics. -/
theorem isPreLogLogHermitianMetric_const (r : ℕ) (c : ℝ) :
    IsPreLogLogHermitianMetric r (fun _ ↦ c) :=
  isPreLogLogHermitianMetric_of_c2Bounded (isRadialSliceSmooth_const r c) (abs_nonneg c)
    le_rfl le_rfl (fun _ _ ↦ le_rfl)
    (fun _ _ _ ↦ by simp [radialPartial]) (fun _ _ _ ↦ by simp [radialPartial2])

/-- Sum closure of pre-log-log Hermitian metric potentials. -/
theorem IsPreLogLogHermitianMetric.add {r : ℕ} {Φ₁ Φ₂ : (Fin r → ℝ) → ℝ}
    (h₁ : IsPreLogLogHermitianMetric r Φ₁) (h₂ : IsPreLogLogHermitianMetric r Φ₂) :
    IsPreLogLogHermitianMetric r (fun t ↦ Φ₁ t + Φ₂ t) := by
  refine ⟨(hasLelongSlope_zero_iff r _).mpr
    (h₁.isPreLogLogBounded.add h₂.isPreLogLogBounded), h₁.2.1.add h₂.2.1, fun j ↦ ?_, fun j ↦ ?_⟩
  · rcases (h₁.2.2.1 j).add (h₂.2.2.1 j) with ⟨N, C, hC, hb⟩
    refine ⟨N, C, hC, fun t ht ↦ ?_⟩
    simpa [poincareDeriv1, (radialLaplacian_add h₁.2.1 h₂.2.1 ht j).1, mul_add] using hb t ht
  · rcases (h₁.2.2.2 j).add (h₂.2.2.2 j) with ⟨N, C, hC, hb⟩
    refine ⟨N, C, hC, fun t ht ↦ ?_⟩
    simpa [poincareDeriv2, (radialLaplacian_add h₁.2.1 h₂.2.1 ht j).2.2, mul_add] using hb t ht

/-- Scalar-multiplication closure of pre-log-log Hermitian metric potentials. -/
theorem IsPreLogLogHermitianMetric.smul {r : ℕ} (c : ℝ) {Φ : (Fin r → ℝ) → ℝ}
    (hΦ : IsPreLogLogHermitianMetric r Φ) : IsPreLogLogHermitianMetric r (fun t ↦ c * Φ t) := by
  refine ⟨(hasLelongSlope_zero_iff r _).mpr (hΦ.isPreLogLogBounded.smul c),
    hΦ.2.1.smul c, fun j ↦ ?_, fun j ↦ ?_⟩
  · rcases (hΦ.2.2.1 j).smul c with ⟨N, C, hC, hb⟩
    refine ⟨N, C, hC, fun t ht ↦ ?_⟩
    have heq : poincareDeriv1 j (fun x ↦ c * Φ x) t = c * poincareDeriv1 j Φ t := by
      rw [poincareDeriv1, poincareDeriv1, (radialLaplacian_smul c hΦ.2.1 ht j).1]
      ring
    simpa [heq] using hb t ht
  · rcases (hΦ.2.2.2 j).smul c with ⟨N, C, hC, hb⟩
    refine ⟨N, C, hC, fun t ht ↦ ?_⟩
    have heq : poincareDeriv2 j (fun x ↦ c * Φ x) t = c * poincareDeriv2 j Φ t := by
      rw [poincareDeriv2, poincareDeriv2, (radialLaplacian_smul c hΦ.2.1 ht j).2.2]
      ring
    simpa [heq] using hb t ht

/-- Negation closure of pre-log-log Hermitian metric potentials. -/
theorem IsPreLogLogHermitianMetric.neg {r : ℕ} {Φ : (Fin r → ℝ) → ℝ}
    (hΦ : IsPreLogLogHermitianMetric r Φ) : IsPreLogLogHermitianMetric r (fun t ↦ -Φ t) := by
  simpa using hΦ.smul (-1 : ℝ)

/-! ### Section 4: Pre-Log-Log Hermitian Line Bundles and Picard Group Operations -/

/-- A **Mumford good / Burgos--Kramer--Kühn pre-log-log Hermitian line bundle** along $r$
normal-crossing boundary branches. Curvature and boundary Lelong residue are computed directly
from `potential`. -/
@[ext]
structure PreLogLogHermitianSheaf (r : ℕ) where
  /-- Local holomorphic-frame potential $\psi(t) = -\log\|e(t)\|^2$ on $\Delta_r^{\mathrm{ll}}$. -/
  potential : (Fin r → ℝ) → ℝ
  /-- Algebraic interior Chern degree $\deg(\mathcal{L}) \in \mathbb{Z}$. -/
  interiorChernDeg : ℤ
  /-- Certificate that `potential` is a Mumford good / pre-log-log Hermitian metric potential. -/
  isGood : IsPreLogLogHermitianMetric r potential

namespace PreLogLogHermitianSheaf

/-- Smooth Chern curvature density $c_1(\overline{\mathcal{L}}) =
\omega_{\mathrm{curv}}(\psi_{\overline{\mathcal{L}}})$ computed from `potential`. -/
noncomputable def chernCurvatureDensity {r : ℕ}
    (L : PreLogLogHermitianSheaf r) (t : Fin r → ℝ) : ℝ :=
  smoothCurvatureDensity L.potential t

/-- Normalized boundary Lelong residue $\mathrm{res}_D(\overline{\mathcal{L}}) =
\frac{1}{2}\,\mathrm{slope}(\psi_{\overline{\mathcal{L}}})$ computed from `potential`. -/
noncomputable def boundaryLelongResidue {r : ℕ} (L : PreLogLogHermitianSheaf r) : Fin r → ℝ :=
  fun j ↦ (1 / 2 : ℝ) * lelongSlopeVec r L.potential j

/-- Every pre-log-log Hermitian line bundle has identically zero boundary Lelong residue. -/
@[scoped simp] theorem boundaryLelongResidue_eq_zero {r : ℕ} (L : PreLogLogHermitianSheaf r) :
    L.boundaryLelongResidue = 0 :=
  funext fun _ ↦ by
    simp [boundaryLelongResidue, lelongSlopeVec_eq_zero_of_isPreLogLogHermitianMetric L.isGood]

/-- The trivial Hermitian line bundle $\overline{\mathcal{O}}$ with potential $0$ and degree $0$. -/
noncomputable def trivial (r : ℕ) : PreLogLogHermitianSheaf r :=
  ⟨fun _ ↦ 0, 0, isPreLogLogHermitianMetric_const r 0⟩

@[scoped simp] theorem trivial_potential (r : ℕ) (t : Fin r → ℝ) :
    (trivial r).potential t = 0 := rfl
@[scoped simp] theorem trivial_interiorChernDeg (r : ℕ) : (trivial r).interiorChernDeg = 0 := rfl

/-- Tensor product $\overline{\mathcal{L}}_1 \otimes \overline{\mathcal{L}}_2$ of bundles. -/
noncomputable def tensorProduct {r : ℕ}
    (L₁ L₂ : PreLogLogHermitianSheaf r) : PreLogLogHermitianSheaf r :=
  ⟨fun t ↦ L₁.potential t + L₂.potential t, L₁.interiorChernDeg + L₂.interiorChernDeg,
    L₁.isGood.add L₂.isGood⟩

@[scoped simp] theorem tensorProduct_potential {r : ℕ}
    (L₁ L₂ : PreLogLogHermitianSheaf r) (t : Fin r → ℝ) :
    (tensorProduct L₁ L₂).potential t = L₁.potential t + L₂.potential t := rfl
@[scoped simp] theorem tensorProduct_interiorChernDeg {r : ℕ}
    (L₁ L₂ : PreLogLogHermitianSheaf r) :
    (tensorProduct L₁ L₂).interiorChernDeg = L₁.interiorChernDeg + L₂.interiorChernDeg := rfl

/-- Dual bundle $\overline{\mathcal{L}}^\vee$ of a pre-log-log Hermitian line bundle. -/
noncomputable def dual {r : ℕ} (L : PreLogLogHermitianSheaf r) : PreLogLogHermitianSheaf r :=
  ⟨fun t ↦ -L.potential t, -L.interiorChernDeg, L.isGood.neg⟩

@[scoped simp] theorem dual_potential {r : ℕ} (L : PreLogLogHermitianSheaf r) (t : Fin r → ℝ) :
    (dual L).potential t = -L.potential t := rfl
@[scoped simp] theorem dual_interiorChernDeg {r : ℕ} (L : PreLogLogHermitianSheaf r) :
    (dual L).interiorChernDeg = -L.interiorChernDeg := rfl

/-- Integer tensor power $\overline{\mathcal{L}}^{\otimes m}$ ($m \in \mathbb{Z}$). -/
noncomputable def tensorPower {r : ℕ} (m : ℤ)
    (L : PreLogLogHermitianSheaf r) : PreLogLogHermitianSheaf r :=
  ⟨fun t ↦ (m : ℝ) * L.potential t, m * L.interiorChernDeg, L.isGood.smul (m : ℝ)⟩

@[scoped simp] theorem tensorPower_potential {r : ℕ} (m : ℤ)
    (L : PreLogLogHermitianSheaf r) (t : Fin r → ℝ) :
    (tensorPower m L).potential t = (m : ℝ) * L.potential t := rfl
@[scoped simp] theorem tensorPower_interiorChernDeg {r : ℕ} (m : ℤ)
    (L : PreLogLogHermitianSheaf r) :
    (tensorPower m L).interiorChernDeg = m * L.interiorChernDeg := rfl

/-- Constant metric rescaling $\overline{\mathcal{L}}(c)$ shifting $-\log\|\cdot\|^2$ by $+c$. -/
noncomputable def rescaleMetric {r : ℕ} (c : ℝ)
    (L : PreLogLogHermitianSheaf r) : PreLogLogHermitianSheaf r :=
  ⟨fun t ↦ L.potential t + c, L.interiorChernDeg,
    L.isGood.add (isPreLogLogHermitianMetric_const r c)⟩

@[scoped simp] theorem rescaleMetric_potential {r : ℕ} (c : ℝ)
    (L : PreLogLogHermitianSheaf r) (t : Fin r → ℝ) :
    (rescaleMetric c L).potential t = L.potential t + c := rfl
@[scoped simp] theorem rescaleMetric_interiorChernDeg {r : ℕ} (c : ℝ)
    (L : PreLogLogHermitianSheaf r) :
    (rescaleMetric c L).interiorChernDeg = L.interiorChernDeg := rfl

/-- Canonical `Zero` instance on `PreLogLogHermitianSheaf r` via the trivial bundle. -/
noncomputable instance instZeroPreLogLogHermitianSheaf (r : ℕ) :
    Zero (PreLogLogHermitianSheaf r) := ⟨trivial r⟩
/-- Canonical `Add` instance on `PreLogLogHermitianSheaf r` via tensor product. -/
noncomputable instance instAddPreLogLogHermitianSheaf (r : ℕ) :
    Add (PreLogLogHermitianSheaf r) := ⟨tensorProduct⟩
/-- Canonical `Neg` instance on `PreLogLogHermitianSheaf r` via dual bundle. -/
noncomputable instance instNegPreLogLogHermitianSheaf (r : ℕ) :
    Neg (PreLogLogHermitianSheaf r) := ⟨dual⟩
/-- Canonical `Inhabited` instance on `PreLogLogHermitianSheaf r` via the trivial bundle. -/
noncomputable instance instInhabitedPreLogLogHermitianSheaf (r : ℕ) :
    Inhabited (PreLogLogHermitianSheaf r) := ⟨trivial r⟩

/-- Abelian Picard group structure $\widehat{\mathrm{Pic}}_{\mathrm{ll}}(r)$ on
`PreLogLogHermitianSheaf r` ($0 = \overline{\mathcal{O}}$, $+ = \otimes$, $- = (-)^\vee$). -/
noncomputable instance instAddCommGroupPreLogLogHermitianSheaf (r : ℕ) :
    AddCommGroup (PreLogLogHermitianSheaf r) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := PreLogLogHermitianSheaf.ext (funext fun _ ↦ add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := PreLogLogHermitianSheaf.ext (funext fun _ ↦ zero_add _) (zero_add _)
  add_zero _ := PreLogLogHermitianSheaf.ext (funext fun _ ↦ add_zero _) (add_zero _)
  add_comm _ _ := PreLogLogHermitianSheaf.ext (funext fun _ ↦ add_comm _ _) (add_comm _ _)
  neg_add_cancel _ :=
    PreLogLogHermitianSheaf.ext (funext fun _ ↦ neg_add_cancel _) (neg_add_cancel _)

/-- Vanishing of the Chern curvature density of the trivial bundle $\overline{\mathcal{O}}$. -/
theorem chernCurvatureDensity_trivial (r : ℕ) (t : Fin r → ℝ) :
    (trivial r).chernCurvatureDensity t = 0 := by
  simp [chernCurvatureDensity, smoothCurvatureDensity, radialLaplacian, radialPartial,
    radialPartial2, trivial]

/-- Additivity of smooth Chern curvature density under tensor product on polydisks. -/
theorem chernCurvatureDensity_tensorProduct {r : ℕ}
    (L₁ L₂ : PreLogLogHermitianSheaf r) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    (L₁.tensorProduct L₂).chernCurvatureDensity t =
      L₁.chernCurvatureDensity t + L₂.chernCurvatureDensity t := by
  unfold chernCurvatureDensity smoothCurvatureDensity
  have hsum : (∑ j : Fin r, radialLaplacian j (L₁.tensorProduct L₂).potential t) =
      (∑ j : Fin r, radialLaplacian j L₁.potential t) +
        (∑ j : Fin r, radialLaplacian j L₂.potential t) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (radialLaplacian_add L₁.isGood.2.1 L₂.isGood.2.1 ht j).2.2
  rw [hsum]
  ring

/-- Negation of smooth Chern curvature density under duality on $\Delta_r^{\mathrm{ll}}$. -/
theorem chernCurvatureDensity_dual {r : ℕ}
    (L : PreLogLogHermitianSheaf r) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    L.dual.chernCurvatureDensity t = -L.chernCurvatureDensity t := by
  unfold chernCurvatureDensity smoothCurvatureDensity
  have hsum : (∑ j : Fin r, radialLaplacian j L.dual.potential t) =
      -(∑ j : Fin r, radialLaplacian j L.potential t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpot : L.dual.potential = fun x ↦ (-1 : ℝ) * L.potential x := funext fun _ ↦ by simp [dual]
    rw [hpot, (radialLaplacian_smul (-1 : ℝ) L.isGood.2.1 ht j).2.2]
    ring
  rw [hsum]
  ring

/-- $\mathbb{Z}$-linearity of smooth Chern curvature density under `tensorPower`:
$c_1(\overline{\mathcal{L}}^{\otimes m})(t) = m\,c_1(\overline{\mathcal{L}})(t)$. -/
theorem chernCurvatureDensity_tensorPower {r : ℕ} (m : ℤ)
    (L : PreLogLogHermitianSheaf r) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    (L.tensorPower m).chernCurvatureDensity t = (m : ℝ) * L.chernCurvatureDensity t := by
  unfold chernCurvatureDensity smoothCurvatureDensity
  have hsum : (∑ j : Fin r, radialLaplacian j (L.tensorPower m).potential t) =
      (m : ℝ) * (∑ j : Fin r, radialLaplacian j L.potential t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (radialLaplacian_smul (m : ℝ) L.isGood.2.1 ht j).2.2
  rw [hsum]
  ring

/-- **Strict Chern Curvature Invariance under Constant Metric Rescaling**:
$c_1(\overline{\mathcal{L}}(c))(t) = c_1(\overline{\mathcal{L}})(t)$ on $\Delta_r^{\mathrm{ll}}$. -/
theorem chernCurvatureDensity_rescaleMetric {r : ℕ} (c : ℝ)
    (L : PreLogLogHermitianSheaf r) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    (L.rescaleMetric c).chernCurvatureDensity t = L.chernCurvatureDensity t := by
  let Lc : PreLogLogHermitianSheaf r := ⟨fun _ ↦ c, 0, isPreLogLogHermitianMetric_const r c⟩
  change (L.tensorProduct Lc).chernCurvatureDensity t = L.chernCurvatureDensity t
  rw [chernCurvatureDensity_tensorProduct L Lc ht]
  simp [Lc, chernCurvatureDensity, smoothCurvatureDensity, radialLaplacian, radialPartial,
    radialPartial2]

/-- **Strict Lelong Residue Invariance under Constant Metric Rescaling**. -/
theorem boundaryLelongResidue_rescaleMetric {r : ℕ} (c : ℝ) (L : PreLogLogHermitianSheaf r) :
    (L.rescaleMetric c).boundaryLelongResidue = L.boundaryLelongResidue := by
  rw [boundaryLelongResidue_eq_zero, boundaryLelongResidue_eq_zero]

/-- Group law `(L.rescaleMetric c₁).rescaleMetric c₂ = L.rescaleMetric (c₁ + c₂)`. -/
theorem rescaleMetric_rescaleMetric {r : ℕ} (c₁ c₂ : ℝ) (L : PreLogLogHermitianSheaf r) :
    (L.rescaleMetric c₁).rescaleMetric c₂ = L.rescaleMetric (c₁ + c₂) :=
  PreLogLogHermitianSheaf.ext (funext fun _ ↦ by simp [rescaleMetric, add_assoc]) rfl

/-- **Mumford's Poincaré-Growth Curvature Bound**: for every pre-log-log bundle
$\overline{\mathcal{L}}$, $|c_1(\overline{\mathcal{L}})(t)| \le \frac{C}{4\pi}\mathcal{E}_{r,N}(t)
\sum_j \frac{1}{t_j^2 (\log(1/t_j))^2}$ on $\Delta_r^{\mathrm{ll}}$. -/
theorem abs_chernCurvatureDensity_le_poincare {r : ℕ} (L : PreLogLogHermitianSheaf r) :
    ∃ C ≥ 0, ∃ N : ℕ, ∀ t : Fin r → ℝ, IsPolydiskPoint r t →
      |L.chernCurvatureDensity t| ≤
        (C / (4 * Real.pi)) * logLogEnvelope r N t *
          ∑ j : Fin r, 1 / ((t j) ^ 2 * (logInv (t j)) ^ 2) := by
  classical
  choose Nj hNj using L.isGood.2.2.2
  choose Cj hCj_nonneg hCj_bound using hNj
  let N : ℕ := Finset.univ.sup Nj
  let C : ℝ := ∑ k : Fin r, Cj k
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ hCj_nonneg k
  refine ⟨C, hC_nonneg, N, fun t ht ↦ ?_⟩
  unfold chernCurvatureDensity smoothCurvatureDensity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr (by positivity : 0 < 4 * Real.pi))]
  have hsum_abs : |∑ j : Fin r, radialLaplacian j L.potential t| ≤
      ∑ j : Fin r, C * logLogEnvelope r N t * (1 / ((t j) ^ 2 * (logInv (t j)) ^ 2)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
    have ht_pos : 0 < t j := (ht j).1
    have hlog_pos : 0 < logInv (t j) :=
      lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_logInv ht_pos (ht j).2)
    have hden_pos : 0 < (t j) ^ 2 * (logInv (t j)) ^ 2 := by positivity
    have hlap_eq : radialLaplacian j L.potential t =
        poincareDeriv2 j L.potential t * (1 / ((t j) ^ 2 * (logInv (t j)) ^ 2)) := by
      unfold poincareDeriv2
      field_simp [hden_pos.ne']
    rw [hlap_eq, abs_mul, abs_of_pos (one_div_pos.mpr hden_pos)]
    have hp2_le : |poincareDeriv2 j L.potential t| ≤ C * logLogEnvelope r N t :=
      le_trans (hCj_bound j t ht) (mul_le_mul
        (Finset.single_le_sum (fun k _ ↦ hCj_nonneg k) (Finset.mem_univ j))
        (logLogEnvelope_mono_order (Finset.le_sup (f := Nj) (Finset.mem_univ j)) ht)
        (logLogEnvelope_pos (Nj j) ht).le hC_nonneg)
    exact mul_le_mul_of_nonneg_right hp2_le (by positivity)
  rw [← Finset.mul_sum] at hsum_abs
  calc
    (1 / (4 * Real.pi)) * |∑ j : Fin r, radialLaplacian j L.potential t|
      ≤ (1 / (4 * Real.pi)) *
          (C * logLogEnvelope r N t * ∑ j : Fin r, 1 / ((t j) ^ 2 * (logInv (t j)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = (C / (4 * Real.pi)) * logLogEnvelope r N t *
          ∑ j : Fin r, 1 / ((t j) ^ 2 * (logInv (t j)) ^ 2) := by ring

end PreLogLogHermitianSheaf

/-! ### Section 5: Boundary Meromorphic Sections and Defect-Free Poincaré--Lelong -/

/-- A meromorphic section $s(z) = u(z) \prod_{j < r} z_j^{m_j} e(z)$ along $r$ normal-crossing
boundary branches. -/
structure BoundaryMeromorphicSection (r : ℕ) where
  /-- Vanishing/pole multiplicity $m_j \in \mathbb{Z}$ along boundary branch $D_j$. -/
  sectionBoundaryOrder : Fin r → ℤ
  /-- Local potential $\psi_u(t) = -\log|u(t)|^2$ of the nonvanishing unit factor $u$. -/
  unitLogPotential : (Fin r → ℝ) → ℝ
  /-- Certificate that $\psi_u$ is a pre-log-log good potential. -/
  unitIsGood : IsPreLogLogHermitianMetric r unitLogPotential

/-- Pure monomial-frame meromorphic section $s(z) = \prod_{j < r} z_j^{m_j} e(z)$ ($u \equiv 1$). -/
noncomputable def monomialFrameSection {r : ℕ} (m : Fin r → ℤ) : BoundaryMeromorphicSection r where
  sectionBoundaryOrder := m
  unitLogPotential := fun _ ↦ 0
  unitIsGood := isPreLogLogHermitianMetric_const r 0

/-- Multiplicative Hermitian squared norm
$\|s(t)\|_{\overline{\mathcal{L}}}^2 = e^{-\psi_u(t)} (\prod_j t_j^{2 m_j})
e^{-\psi_{\overline{\mathcal{L}}}(t)}$ on $\Delta_r^{\mathrm{ll}}$. -/
noncomputable def sectionNormSq {r : ℕ}
    (L : PreLogLogHermitianSheaf r) (s : BoundaryMeromorphicSection r) (t : Fin r → ℝ) : ℝ :=
  Real.exp (-s.unitLogPotential t) *
    (∏ j : Fin r, (t j) ^ (2 * s.sectionBoundaryOrder j)) * Real.exp (-L.potential t)

/-- Normalized boundary Lelong divisor multiplicity $\mathrm{ord}_D(\Phi)_j =
\frac{1}{2}\,\mathrm{slope}(\Phi)_j$. -/
noncomputable def lelongDivisorOrder (r : ℕ) (Φ : (Fin r → ℝ) → ℝ) : Fin r → ℝ :=
  fun j ↦ (1 / 2 : ℝ) * lelongSlopeVec r Φ j

/-- Strict positivity of $\|s(t)\|_{\overline{\mathcal{L}}}^2$ on $\Delta_r^{\mathrm{ll}}$. -/
theorem sectionNormSq_pos {r : ℕ}
    (L : PreLogLogHermitianSheaf r) (s : BoundaryMeromorphicSection r)
    {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) : 0 < sectionNormSq L s t := by
  unfold sectionNormSq
  have hprod : 0 < ∏ j : Fin r, (t j) ^ (2 * s.sectionBoundaryOrder j) :=
    Finset.prod_pos fun j _ ↦ zpow_pos (ht j).1 _
  positivity

/-- **Exact Negative-Log Norm Decomposition**: on $\Delta_r^{\mathrm{ll}}$,
$-\log\|s(t)\|_{\overline{\mathcal{L}}}^2 = \sum_j 2 m_j \log(1/t_j) +
(\psi_{\overline{\mathcal{L}}}(t) + \psi_u(t))$. -/
theorem neg_log_sectionNormSq_decomposition {r : ℕ}
    (L : PreLogLogHermitianSheaf r) (s : BoundaryMeromorphicSection r)
    {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    -Real.log (sectionNormSq L s t) =
      lelongLinearPart r (fun j ↦ (2 * s.sectionBoundaryOrder j : ℝ)) t +
        (L.potential t + s.unitLogPotential t) := by
  unfold sectionNormSq
  have hexp_u : Real.exp (-s.unitLogPotential t) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_L : Real.exp (-L.potential t) ≠ 0 := (Real.exp_pos _).ne'
  have hprod_pos : 0 < ∏ j : Fin r, (t j) ^ (2 * s.sectionBoundaryOrder j) :=
    Finset.prod_pos fun j _ ↦ zpow_pos (ht j).1 _
  rw [Real.log_mul (mul_ne_zero hexp_u hprod_pos.ne') hexp_L, Real.log_mul hexp_u hprod_pos.ne',
    Real.log_exp, Real.log_exp, Real.log_prod fun j _ ↦ (zpow_pos (ht j).1 _).ne']
  have hsum : -(∑ j : Fin r, Real.log ((t j) ^ (2 * s.sectionBoundaryOrder j))) =
      lelongLinearPart r (fun j ↦ (2 * s.sectionBoundaryOrder j : ℝ)) t := by
    unfold lelongLinearPart
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_zpow, logInv_eq_neg_log]
    push_cast
    ring
  linarith [hsum]

private lemma hasDerivAt_logInv {s : ℝ} (hs : s ≠ 0) : HasDerivAt logInv (-s⁻¹) s :=
  (Real.hasDerivAt_log hs).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [logInv_eq_neg_log])

private lemma hasDerivAt_lelongLinearPart_slice {r : ℕ} (α : Fin r → ℝ)
    (t : Fin r → ℝ) (k : Fin r) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun u ↦ lelongLinearPart r α (Function.update t k u)) (-(α k) * s⁻¹) s := by
  let Ck : ℝ := ∑ i ∈ Finset.univ.erase k, α i * logInv (t i)
  have hfun : (fun u ↦ lelongLinearPart r α (Function.update t k u)) =
      fun u ↦ Ck + α k * logInv u := funext fun u ↦ lelongLinearPart_update α t k u
  rw [hfun]
  simpa [mul_neg] using ((hasDerivAt_logInv hs).const_mul (α k)).const_add Ck

/-- Every normal-crossing Lelong linear potential $L_\alpha$ is radially slice-smooth. -/
theorem isRadialSliceSmooth_lelongLinearPart (r : ℕ) (α : Fin r → ℝ) :
    IsRadialSliceSmooth r (lelongLinearPart r α) := fun t ht k ↦ by
  refine ⟨fun s hs ↦ (hasDerivAt_lelongLinearPart_slice α t k hs.1.ne').differentiableAt, ?_⟩
  have hev : deriv (fun u ↦ lelongLinearPart r α (Function.update t k u)) =ᶠ[𝓝 (t k)]
      fun s ↦ -(α k) * s⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds (ht.mem_Ioo_exp_neg_one k)] with s hs
    exact (hasDerivAt_lelongLinearPart_slice α t k hs.1.ne').deriv
  exact hev.differentiableAt_iff.mpr
    ((hasDerivAt_inv (ht k).1.ne').const_mul (-(α k))).differentiableAt

private lemma radialLaplacian_lelongLinearPart_eq_zero {r : ℕ} (α : Fin r → ℝ)
    {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r) :
    radialLaplacian j (lelongLinearPart r α) t = 0 := by
  have htj_ne : t j ≠ 0 := (ht j).1.ne'
  have hp1 : radialPartial j (lelongLinearPart r α) t = -(α j) * (t j)⁻¹ :=
    (hasDerivAt_lelongLinearPart_slice α t j htj_ne).deriv
  have hev : deriv (fun u ↦ lelongLinearPart r α (Function.update t j u)) =ᶠ[𝓝 (t j)]
      fun s ↦ -(α j) * s⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds (ht.mem_Ioo_exp_neg_one j)] with s hs
    exact (hasDerivAt_lelongLinearPart_slice α t j hs.1.ne').deriv
  have hd2 : HasDerivAt (fun s ↦ -(α j) * s⁻¹) (α j / (t j) ^ 2) (t j) :=
    ((hasDerivAt_inv htj_ne).const_mul (-(α j))).congr_deriv (by field_simp [htj_ne])
  have hp2 : radialPartial2 j (lelongLinearPart r α) t = α j / (t j) ^ 2 := by
    rw [radialPartial2, hev.deriv_eq, hd2.deriv]
  rw [radialLaplacian, hp1, hp2]
  field_simp [htj_ne]
  ring

/-- **Boundary-Defect-Free Poincaré--Lelong Theorem** (Burgos Gil--Kramer--Kühn 2007):
for every pre-log-log bundle $\overline{\mathcal{L}}$ and boundary meromorphic section $s$,
$\psi_{\mathrm{sec}} = \psi_{\overline{\mathcal{L}}} + \psi_u$ is pre-log-log good and
$-\log\|s\|_{\overline{\mathcal{L}}}^2$ has exact normalized Lelong divisor multiplicity $m_j$
along every branch $D_j$ with zero metric boundary defect. -/
theorem poincare_lelong_preLogLog_defect_free {r : ℕ}
    (L : PreLogLogHermitianSheaf r) (s : BoundaryMeromorphicSection r) :
    IsPreLogLogHermitianMetric r (fun t ↦ L.potential t + s.unitLogPotential t) ∧
      HasLelongSlope r (fun t ↦ -Real.log (sectionNormSq L s t))
        (fun j ↦ (2 * s.sectionBoundaryOrder j : ℝ)) ∧
      (∀ j : Fin r,
        lelongDivisorOrder r (fun t ↦ -Real.log (sectionNormSq L s t)) j =
          (s.sectionBoundaryOrder j : ℝ)) := by
  have hgood := L.isGood.add s.unitIsGood
  have hslope : HasLelongSlope r (fun t ↦ -Real.log (sectionNormSq L s t))
      (fun j ↦ (2 * s.sectionBoundaryOrder j : ℝ)) :=
    (hasLelongSlope_iff_exists_decomposition _ _ _).mpr
      ⟨fun t ↦ L.potential t + s.unitLogPotential t, hgood.isPreLogLogBounded,
        fun _ ht ↦ neg_log_sectionNormSq_decomposition L s ht⟩
  refine ⟨hgood, hslope, fun j ↦ ?_⟩
  rw [lelongDivisorOrder, lelongSlopeVec_eq_of_hasLelongSlope hslope]
  ring

/-- **Punctured-Polydisk Smooth Curvature Identity**: harmonicity of $\sum_j 2m_j\log(1/t_j)$
on $\Delta_r^{\mathrm{ll}}$ yields $\omega_{\mathrm{curv}}(-\log\|s\|_{\overline{\mathcal{L}}}^2)
= c_1(\overline{\mathcal{L}}) + \omega_{\mathrm{curv}}(\psi_u)$. -/
theorem smoothCurvatureDensity_neg_log_sectionNormSq {r : ℕ}
    (L : PreLogLogHermitianSheaf r) (s : BoundaryMeromorphicSection r)
    {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    smoothCurvatureDensity
        (fun x ↦ lelongLinearPart r (fun j ↦ (2 * s.sectionBoundaryOrder j : ℝ)) x +
          (L.potential x + s.unitLogPotential x)) t =
      L.chernCurvatureDensity t + smoothCurvatureDensity s.unitLogPotential t := by
  let α : Fin r → ℝ := fun j ↦ (2 * s.sectionBoundaryOrder j : ℝ)
  have hsec_good := L.isGood.add s.unitIsGood
  unfold PreLogLogHermitianSheaf.chernCurvatureDensity smoothCurvatureDensity
  have hsum :
      (∑ j : Fin r, radialLaplacian j
        (fun x ↦ lelongLinearPart r α x + (L.potential x + s.unitLogPotential x)) t) =
        (∑ j : Fin r, radialLaplacian j L.potential t) +
          (∑ j : Fin r, radialLaplacian j s.unitLogPotential t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(radialLaplacian_add (isRadialSliceSmooth_lelongLinearPart r α) hsec_good.2.1 ht j).2.2,
      radialLaplacian_lelongLinearPart_eq_zero α ht j, zero_add,
      (radialLaplacian_add L.isGood.2.1 s.unitIsGood.2.1 ht j).2.2]
  dsimp [α] at hsum
  rw [hsum]
  ring

/-- For a pure monomial-frame section ($u \equiv 1$), the punctured-polydisk smooth curvature of
$-\log\|s\|_{\overline{\mathcal{L}}}^2$ equals $c_1(\overline{\mathcal{L}})$ identically. -/
theorem smoothCurvatureDensity_monomialFrameSection {r : ℕ}
    (L : PreLogLogHermitianSheaf r) (m : Fin r → ℤ) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    smoothCurvatureDensity
        (fun x ↦ lelongLinearPart r (fun j ↦ (2 * m j : ℝ)) x +
          (L.potential x + (monomialFrameSection m).unitLogPotential x)) t =
      L.chernCurvatureDensity t := by
  have h := smoothCurvatureDensity_neg_log_sectionNormSq L (monomialFrameSection m) ht
  simpa [monomialFrameSection, smoothCurvatureDensity, radialLaplacian, radialPartial,
    radialPartial2] using h

/-! ### Section 6: Automorphic Petersson Metrics and Ramanujan's Discriminant $\Delta$ -/

/-- Weight-$k$ Petersson cusp frame potential $\psi_{\mathrm{Pet}, k}(t) =
-k \log(2\log(1/t_0))$ on modular forms ($r = 1$, $t_0 = |q| = e^{-2\pi y}$). -/
noncomputable def peterssonPotential (k : ℤ) (t : Fin 1 → ℝ) : ℝ :=
  -(k : ℝ) * Real.log (2 * logInv (t 0))

/-- Exact pre-log-log order $N = 1$ bound for `peterssonPotential k` ($k \in \mathbb{Z}$). -/
theorem isPreLogLogBoundedOfOrder_one_peterssonPotential (k : ℤ) :
    IsPreLogLogBoundedOfOrder 1 1 (peterssonPotential k) := by
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨|(k : ℝ)| * (Real.log 2 + 1), by positivity, fun t ht ↦ ?_⟩
  unfold peterssonPotential logLogEnvelope
  rw [Fin.prod_univ_one, pow_one, abs_mul, abs_neg]
  have hlinv_pos : 0 < logInv (t 0) :=
    lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_logInv (ht 0).1 (ht 0).2)
  have hll_ge_one : 1 ≤ logLogInv (t 0) := one_le_logLogInv (ht 0).1 (ht 0).2
  have hlog_eq : Real.log (2 * logInv (t 0)) = Real.log 2 + logLogInv (t 0) :=
    Real.log_mul two_ne_zero hlinv_pos.ne'
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.log (2 * logInv (t 0))), hlog_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg (k : ℝ))

private lemma hasDerivAt_petersson_slice (k : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    HasDerivAt (fun u ↦ -(k : ℝ) * Real.log (2 * logInv u))
      ((k : ℝ) / (s * logInv s)) s := by
  have hs_ne : s ≠ 0 := hs.1.ne'
  have hlinv_ne : logInv s ≠ 0 := (logInv_pos_of_mem_Ioo hs).ne'
  have hd_log := ((hasDerivAt_logInv hs_ne).const_mul 2).log (mul_ne_zero two_ne_zero hlinv_ne)
  refine (hd_log.const_mul (-(k : ℝ))).congr_deriv ?_
  field_simp [hs_ne, hlinv_ne]

private lemma hasDerivAt_petersson_first_deriv (k : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    HasDerivAt (fun u ↦ (k : ℝ) / (u * logInv u))
      (-(k : ℝ) * (logInv s - 1) / (s * logInv s) ^ 2) s := by
  have hs_ne : s ≠ 0 := hs.1.ne'
  have hlinv_ne : logInv s ≠ 0 := (logInv_pos_of_mem_Ioo hs).ne'
  have hd_prod : HasDerivAt (fun u ↦ u * logInv u) (1 * logInv s + s * (-s⁻¹)) s :=
    (hasDerivAt_id s).mul (hasDerivAt_logInv hs_ne)
  refine ((hasDerivAt_const s (k : ℝ)).div hd_prod (mul_ne_zero hs_ne hlinv_ne)).congr_deriv ?_
  field_simp [hs_ne, hlinv_ne]
  ring

/-- Exact Poincaré radial derivatives and radial Laplacian of `peterssonPotential k` on
$\Delta_1^{\mathrm{ll}}$: $\mathcal{D}_0^{(1)}\psi_{\mathrm{Pet}, k} = k$,
$\Delta_0^{\mathrm{rad}}\psi_{\mathrm{Pet}, k} = \frac{k}{t_0^2 (\log(1/t_0))^2}$, and
$\mathcal{D}_0^{(2)}\psi_{\mathrm{Pet}, k} = k$. -/
theorem peterssonPotential_poincare_identities (k : ℤ) {t : Fin 1 → ℝ}
    (ht : IsPolydiskPoint 1 t) :
    poincareDeriv1 0 (peterssonPotential k) t = (k : ℝ) ∧
      radialLaplacian 0 (peterssonPotential k) t =
        (k : ℝ) / ((t 0) ^ 2 * (logInv (t 0)) ^ 2) ∧
      poincareDeriv2 0 (peterssonPotential k) t = (k : ℝ) := by
  have hslice : (fun u ↦ peterssonPotential k (Function.update t 0 u)) =
      fun u ↦ -(k : ℝ) * Real.log (2 * logInv u) := funext fun _ ↦ by simp [peterssonPotential]
  have hmem := ht.mem_Ioo_exp_neg_one 0
  have hp1 : radialPartial 0 (peterssonPotential k) t = (k : ℝ) / (t 0 * logInv (t 0)) := by
    rw [radialPartial, hslice, (hasDerivAt_petersson_slice k hmem).deriv]
  have hev : deriv (fun u ↦ -(k : ℝ) * Real.log (2 * logInv u)) =ᶠ[𝓝 (t 0)]
      fun u ↦ (k : ℝ) / (u * logInv u) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
    exact (hasDerivAt_petersson_slice k hs).deriv
  have hp2 : radialPartial2 0 (peterssonPotential k) t =
      -(k : ℝ) * (logInv (t 0) - 1) / (t 0 * logInv (t 0)) ^ 2 := by
    rw [radialPartial2, hslice, hev.deriv_eq, (hasDerivAt_petersson_first_deriv k hmem).deriv]
  have ht0_ne : t 0 ≠ 0 := (ht 0).1.ne'
  have hlinv_ne : logInv (t 0) ≠ 0 := (logInv_pos_of_mem_Ioo hmem).ne'
  have hpd1 : poincareDeriv1 0 (peterssonPotential k) t = (k : ℝ) := by
    rw [poincareDeriv1, hp1]
    field_simp [ht0_ne, hlinv_ne]
  have hlap : radialLaplacian 0 (peterssonPotential k) t =
      (k : ℝ) / ((t 0) ^ 2 * (logInv (t 0)) ^ 2) := by
    rw [radialLaplacian, hp1, hp2]
    field_simp [ht0_ne, hlinv_ne]
    ring
  refine ⟨hpd1, hlap, ?_⟩
  rw [poincareDeriv2, hlap]
  field_simp [ht0_ne, hlinv_ne]

/-- **Petersson Good Metric Theorem**: `peterssonPotential k` defines a pre-log-log Hermitian
metric for every modular weight $k \in \mathbb{Z}$. -/
theorem isPreLogLogHermitianMetric_peterssonPotential (k : ℤ) :
    IsPreLogLogHermitianMetric 1 (peterssonPotential k) := by
  refine ⟨(hasLelongSlope_zero_iff 1 _).mpr
    (isPreLogLogBoundedOfOrder_one_peterssonPotential k).isPreLogLogBounded, ?_,
    fun j ↦ ?_, fun j ↦ ?_⟩
  · intro t ht j
    rw [Subsingleton.elim j 0]
    have hslice : (fun u ↦ peterssonPotential k (Function.update t 0 u)) =
        fun u ↦ -(k : ℝ) * Real.log (2 * logInv u) := funext fun _ ↦ by simp [peterssonPotential]
    rw [hslice]
    have hmem := ht.mem_Ioo_exp_neg_one 0
    refine ⟨fun s hs ↦ (hasDerivAt_petersson_slice k hs).differentiableAt, ?_⟩
    have hev : deriv (fun u ↦ -(k : ℝ) * Real.log (2 * logInv u)) =ᶠ[𝓝 (t 0)]
        fun u ↦ (k : ℝ) / (u * logInv u) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
      exact (hasDerivAt_petersson_slice k hs).deriv
    exact hev.differentiableAt_iff.mpr (hasDerivAt_petersson_first_deriv k hmem).differentiableAt
  · rw [Subsingleton.elim j 0]
    exact (isPreLogLogBoundedOfOrder_zero_of_bdd (abs_nonneg (k : ℝ)) fun t ht ↦ by
      rw [(peterssonPotential_poincare_identities k ht).1]).isPreLogLogBounded
  · rw [Subsingleton.elim j 0]
    exact (isPreLogLogBoundedOfOrder_zero_of_bdd (abs_nonneg (k : ℝ)) fun t ht ↦ by
      rw [(peterssonPotential_poincare_identities k ht).2.2]).isPreLogLogBounded

/-- Vanishing boundary Lelong slope of `peterssonPotential k` for all $k \in \mathbb{Z}$. -/
theorem lelongSlopeVec_peterssonPotential (k : ℤ) :
    lelongSlopeVec 1 (peterssonPotential k) = 0 :=
  lelongSlopeVec_eq_zero_of_isPreLogLogHermitianMetric
    (isPreLogLogHermitianMetric_peterssonPotential k)

/-- Pre-log-log Hermitian modular line bundle $\overline{\mathcal{M}}_k$ of weight $k$
and interior algebraic degree `deg` equipped with the Petersson metric. -/
noncomputable def peterssonBundle (k deg : ℤ) : PreLogLogHermitianSheaf 1 :=
  ⟨peterssonPotential k, deg, isPreLogLogHermitianMetric_peterssonPotential k⟩

/-- Compatibility of `peterssonBundle` with tensor products of modular weights. -/
theorem peterssonBundle_add (k₁ k₂ deg₁ deg₂ : ℤ) :
    peterssonBundle (k₁ + k₂) (deg₁ + deg₂) =
      peterssonBundle k₁ deg₁ + peterssonBundle k₂ deg₂ :=
  PreLogLogHermitianSheaf.ext
    (funext fun t ↦ by
      change peterssonPotential (k₁ + k₂) t = peterssonPotential k₁ t + peterssonPotential k₂ t
      unfold peterssonPotential
      push_cast
      ring)
    rfl

/-- **Exact Hyperbolic Poincaré Curvature Formula**: on $\Delta_1^{\mathrm{ll}}$,
$c_1(\overline{\mathcal{M}}_k)(t) = \frac{k}{4\pi\,t_0^2 (\log(1/t_0))^2}$. -/
theorem chernCurvatureDensity_peterssonBundle (k deg : ℤ) {t : Fin 1 → ℝ}
    (ht : IsPolydiskPoint 1 t) :
    (peterssonBundle k deg).chernCurvatureDensity t =
      (k : ℝ) / (4 * Real.pi * (t 0) ^ 2 * (logInv (t 0)) ^ 2) := by
  unfold PreLogLogHermitianSheaf.chernCurvatureDensity smoothCurvatureDensity peterssonBundle
  dsimp
  rw [Fin.sum_univ_one, (peterssonPotential_poincare_identities k ht).2.1]
  ring

private lemma hasDerivAt_cuspUnitLog {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun u ↦ -2 * Real.log (1 - u)) (2 / (1 - s)) s ∧
      HasDerivAt (fun u ↦ 2 / (1 - u)) (2 / (1 - s) ^ 2) s := by
  have hsub_pos : 0 < 1 - s := sub_pos.mpr hs
  have hd_sub : HasDerivAt (fun u ↦ 1 - u) (-1) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun u ↦ -2 * Real.log (1 - u)) (2 / (1 - s)) s := by
    refine ((hd_sub.log hsub_pos.ne').const_mul (-2 : ℝ)).congr_deriv ?_
    field_simp [hsub_pos.ne']
  refine ⟨hd1, ((hasDerivAt_const s (2 : ℝ)).div hd_sub hsub_pos.ne').congr_deriv ?_⟩
  field_simp [hsub_pos.ne']
  ring

private lemma cuspUnitLog_abs_le_four_mul {s : ℝ} (hs0 : 0 < s) (hs_half : s ≤ 1 / 2) :
    |-2 * Real.log (1 - s)| ≤ 4 * s := by
  have h1s_pos : 0 < 1 - s := by linarith
  have hlog_neg : Real.log (1 - s) < 0 := Real.log_neg h1s_pos (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ -2 * Real.log (1 - s))]
  have hlog_inv : -Real.log (1 - s) = Real.log ((1 - s)⁻¹) := (Real.log_inv (1 - s)).symm
  have hub := Real.log_le_sub_one_of_pos (inv_pos.mpr h1s_pos)
  have hfrac : (1 - s)⁻¹ - 1 ≤ 2 * s := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1s_pos]
    nlinarith
  linarith

/-- Pre-log-log good-metric property of the real-analytic cusp unit potential $-2\log(1 - t_0)$. -/
theorem isPreLogLogHermitianMetric_cuspUnitLog :
    IsPreLogLogHermitianMetric 1 (fun t : Fin 1 → ℝ ↦ -2 * Real.log (1 - t 0)) := by
  let ψu : (Fin 1 → ℝ) → ℝ := fun t ↦ -2 * Real.log (1 - t 0)
  change IsPreLogLogHermitianMetric 1 ψu
  have hslice : ∀ t : Fin 1 → ℝ,
      (fun u ↦ ψu (Function.update t 0 u)) = fun u ↦ -2 * Real.log (1 - u) :=
    fun _ ↦ funext fun _ ↦ by simp [ψu]
  have hlt1 : ∀ s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), s < 1 := fun s hs ↦
    lt_trans hs.2 (lt_of_le_of_lt exp_neg_one_le_half (by norm_num))
  have hev_at : ∀ t : Fin 1 → ℝ, IsPolydiskPoint 1 t →
      deriv (fun u ↦ -2 * Real.log (1 - u)) =ᶠ[𝓝 (t 0)] fun u ↦ 2 / (1 - u) := fun t ht ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds (ht.mem_Ioo_exp_neg_one 0)] with s hs
    exact (hasDerivAt_cuspUnitLog (hlt1 s hs)).1.deriv
  refine isPreLogLogHermitianMetric_of_c2Bounded ?_
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 8) ?_ ?_ ?_
  · intro t ht j
    rw [Subsingleton.elim j 0, hslice t]
    exact ⟨fun s hs ↦ (hasDerivAt_cuspUnitLog (hlt1 s hs)).1.differentiableAt,
      (hev_at t ht).differentiableAt_iff.mpr
        (hasDerivAt_cuspUnitLog (hlt1 (t 0) (ht.mem_Ioo_exp_neg_one 0))).2.differentiableAt⟩
  · exact fun t ht ↦ le_trans
      (cuspUnitLog_abs_le_four_mul (ht 0).1 (le_trans (ht 0).2 polydiskCutoff_lt_half.le))
      (by linarith [le_trans (ht 0).2 polydiskCutoff_lt_half.le])
  · intro t ht j
    rw [Subsingleton.elim j 0]
    have hs_half : t 0 ≤ 1 / 2 := le_trans (ht 0).2 polydiskCutoff_lt_half.le
    have hpos : 0 < 1 - t 0 := by linarith
    rw [radialPartial, hslice t, (hasDerivAt_cuspUnitLog (by linarith)).1.deriv,
      abs_of_pos (div_pos two_pos hpos), div_le_iff₀ hpos]
    linarith
  · intro t ht j
    rw [Subsingleton.elim j 0]
    have hs_half : t 0 ≤ 1 / 2 := le_trans (ht 0).2 polydiskCutoff_lt_half.le
    have hden_pos : 0 < (1 - t 0) ^ 2 := sq_pos_of_pos (by linarith)
    rw [radialPartial2, hslice t, (hev_at t ht).deriv_eq,
      (hasDerivAt_cuspUnitLog (by linarith)).2.deriv, abs_of_pos (div_pos two_pos hden_pos),
      div_le_iff₀ hden_pos]
    nlinarith

/-- Concrete real-analytic cusp model section $q(1 - q)$ with simple cusp vanishing order
$m_0 = 1$ and $O(|q|)$ unit log potential $\psi_u(t) = -2\log(1 - t_0)$, modeling Ramanujan's
discriminant cusp form $\Delta(q) = q \prod_{n \ge 1}(1 - q^n)^{24}$. -/
noncomputable def ramanujanCuspModelSection : BoundaryMeromorphicSection 1 where
  sectionBoundaryOrder := fun _ ↦ 1
  unitLogPotential := fun t ↦ -2 * Real.log (1 - t 0)
  unitIsGood := isPreLogLogHermitianMetric_cuspUnitLog

/-- **Ramanujan Weight-$12$ Cusp Discriminant Petersson Asymptotics**: in weight $12$,
`ramanujanCuspModelSection` satisfies
$-\log\|\Delta(t)\|_{\mathrm{Pet}}^2 = 2\log(1/t_0) - 12\log(2\log(1/t_0)) + \psi_u(t)$
with $|\psi_u(t)| \le 4\,t_0 = O(|q|)$ and exact cusp Lelong divisor order $1$. -/
theorem ramanujan_delta_petersson_decomposition :
    (∀ t : Fin 1 → ℝ, IsPolydiskPoint 1 t →
      -Real.log (sectionNormSq (peterssonBundle 12 1) ramanujanCuspModelSection t) =
        2 * logInv (t 0) - 12 * Real.log (2 * logInv (t 0)) +
          ramanujanCuspModelSection.unitLogPotential t ∧
        |ramanujanCuspModelSection.unitLogPotential t| ≤ 4 * t 0) ∧
      lelongDivisorOrder 1
        (fun t ↦ -Real.log (sectionNormSq (peterssonBundle 12 1) ramanujanCuspModelSection t)) 0 =
        1 := by
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [neg_log_sectionNormSq_decomposition (peterssonBundle 12 1) ramanujanCuspModelSection ht]
    unfold lelongLinearPart peterssonBundle peterssonPotential ramanujanCuspModelSection
    simp
    ring
  · exact cuspUnitLog_abs_le_four_mul (ht 0).1 (le_trans (ht 0).2 polydiskCutoff_lt_half.le)
  · simpa [ramanujanCuspModelSection] using
      (poincare_lelong_preLogLog_defect_free (peterssonBundle 12 1) ramanujanCuspModelSection).2.2 0

/-! ### Section 7: Sharpness Counterexample (Anomalous Lelong Residue of Non-Good Metrics) -/

/-- Non-good polynomial/logarithmic blow-up frame potential $\Phi_{j_0, \alpha_0}(t) =
2\alpha_0 \log(1/t_{j_0})$ for $\|e(z)\|^2 = |z_{j_0}|^{2\alpha_0}$. -/
noncomputable def logSingularPotential (r : ℕ) (j₀ : Fin r) (α₀ : ℝ) (t : Fin r → ℝ) : ℝ :=
  2 * α₀ * logInv (t j₀)

/-- Exact Lelong slope vector `Pi.single j₀ (2 * α₀)` of `logSingularPotential`. -/
theorem hasLelongSlope_logSingularPotential (r : ℕ) (j₀ : Fin r) (α₀ : ℝ) :
    HasLelongSlope r (logSingularPotential r j₀ α₀) (Pi.single j₀ (2 * α₀)) := by
  have heq : logSingularPotential r j₀ α₀ = lelongLinearPart r (Pi.single j₀ (2 * α₀)) :=
    funext fun t ↦ (lelongLinearPart_single r j₀ (2 * α₀) t).symm
  simpa [heq] using hasLelongSlope_lelongLinearPart r (Pi.single j₀ (2 * α₀))

/-- **Sharpness Counterexample**: for $\alpha_0 \neq 0$, $\Phi_{j_0, \alpha_0}$ fails both
`IsPreLogLogBounded` and `IsPreLogLogHermitianMetric`, yet has identically zero smooth interior
curvature density on $\Delta_r^{\mathrm{ll}}$. -/
theorem not_isPreLogLogHermitianMetric_logSingularPotential {r : ℕ}
    (j₀ : Fin r) {α₀ : ℝ} (hα₀ : α₀ ≠ 0) :
    lelongSlopeVec r (logSingularPotential r j₀ α₀) j₀ = 2 * α₀ ∧
      ¬ IsPreLogLogBounded r (logSingularPotential r j₀ α₀) ∧
      ¬ IsPreLogLogHermitianMetric r (logSingularPotential r j₀ α₀) ∧
      (∀ t : Fin r → ℝ, IsPolydiskPoint r t →
        smoothCurvatureDensity (logSingularPotential r j₀ α₀) t = 0) := by
  have hslope := hasLelongSlope_logSingularPotential r j₀ α₀
  have hvec : lelongSlopeVec r (logSingularPotential r j₀ α₀) j₀ = 2 * α₀ := by
    rw [lelongSlopeVec_eq_of_hasLelongSlope hslope]
    simp
  have hnot_bdd : ¬ IsPreLogLogBounded r (logSingularPotential r j₀ α₀) := by
    intro hbdd
    have heq_vec := lelongSlopeVec_unique hslope ((hasLelongSlope_zero_iff r _).mpr hbdd)
    have heval := congr_fun heq_vec j₀
    simp at heval
    exact hα₀ (by linarith)
  refine ⟨hvec, hnot_bdd, fun hgood ↦ hnot_bdd hgood.isPreLogLogBounded, fun t ht ↦ ?_⟩
  have heq : logSingularPotential r j₀ α₀ = lelongLinearPart r (Pi.single j₀ (2 * α₀)) :=
    funext fun x ↦ (lelongLinearPart_single r j₀ (2 * α₀) x).symm
  rw [heq]
  unfold smoothCurvatureDensity
  have hsum : (∑ j : Fin r, radialLaplacian j
      (lelongLinearPart r (Pi.single j₀ (2 * α₀))) t) = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      radialLaplacian_lelongLinearPart_eq_zero (Pi.single j₀ (2 * α₀)) ht j
  rw [hsum, mul_zero]

/-- **Anomalous Boundary Lelong Residue Shift**: under $\|e(z)\|^2 = |z_{j_0}|^{2\alpha_0}$
($\alpha_0 \neq 0$), a monomial section $z_{j_0}^m e$ has normalized Lelong divisor multiplicity
$m + \alpha_0 \neq m$ along $D_{j_0}$, shifting the residue by the anomalous defect $\alpha_0$. -/
theorem anomalous_lelong_residue_of_logSingularPotential {r : ℕ}
    (j₀ : Fin r) {α₀ : ℝ} (hα₀ : α₀ ≠ 0) (m : ℤ) :
    let Φ_sec : (Fin r → ℝ) → ℝ :=
      fun t ↦ -Real.log ((t j₀) ^ (2 * m) * Real.exp (-logSingularPotential r j₀ α₀ t))
    lelongDivisorOrder r Φ_sec j₀ = (m : ℝ) + α₀ ∧
      lelongDivisorOrder r Φ_sec j₀ - (m : ℝ) = α₀ ∧
      lelongDivisorOrder r Φ_sec j₀ ≠ (m : ℝ) := by
  intro Φ_sec
  have hslope_sec : HasLelongSlope r Φ_sec (Pi.single j₀ (2 * ((m : ℝ) + α₀))) := by
    rw [hasLelongSlope_iff_exists_decomposition]
    refine ⟨0, isPreLogLogBounded_zero r, fun t ht ↦ ?_⟩
    dsimp [Φ_sec]
    have hpow_pos : 0 < (t j₀) ^ (2 * m) := zpow_pos (ht j₀).1 _
    rw [Real.log_mul hpow_pos.ne' (Real.exp_pos _).ne', Real.log_zpow, Real.log_exp]
    rw [lelongLinearPart_single, logSingularPotential, logInv_eq_neg_log]
    simp only [add_zero]
    push_cast
    ring
  have hord : lelongDivisorOrder r Φ_sec j₀ = (m : ℝ) + α₀ := by
    unfold lelongDivisorOrder
    rw [lelongSlopeVec_eq_of_hasLelongSlope hslope_sec]
    simp
  exact ⟨hord, by linarith, fun heq ↦ hα₀ (by linarith)⟩

/-- Ground polydisk point in complex dimension $1$. -/
theorem isPolydiskPoint_unitDiscBase : IsPolydiskPoint 1 (basePolydiskPoint 1) :=
  isPolydiskPoint_basePolydiskPoint 1
/-- Ground polydisk point in complex dimension $2$. -/
theorem isPolydiskPoint_bidiscBase : IsPolydiskPoint 2 (basePolydiskPoint 2) :=
  isPolydiskPoint_basePolydiskPoint 2
/-- Ground order-$1$ pre-log-log bound for weight-$2$ Petersson potential. -/
theorem isPreLogLogBoundedOfOrder_peterssonTwo :
    IsPreLogLogBoundedOfOrder 1 1 (peterssonPotential 2) :=
  isPreLogLogBoundedOfOrder_one_peterssonPotential 2
/-- Ground order-$1$ pre-log-log bound for weight-$12$ Petersson potential. -/
theorem isPreLogLogBoundedOfOrder_peterssonTwelve :
    IsPreLogLogBoundedOfOrder 1 1 (peterssonPotential 12) :=
  isPreLogLogBoundedOfOrder_one_peterssonPotential 12
/-- Ground pre-log-log boundedness witness for weight-$2$ Petersson potential. -/
theorem isPreLogLogBounded_peterssonTwo : IsPreLogLogBounded 1 (peterssonPotential 2) :=
  isPreLogLogBoundedOfOrder_peterssonTwo.isPreLogLogBounded
/-- Ground pre-log-log boundedness witness for weight-$12$ Petersson potential. -/
theorem isPreLogLogBounded_peterssonTwelve : IsPreLogLogBounded 1 (peterssonPotential 12) :=
  isPreLogLogBoundedOfOrder_peterssonTwelve.isPreLogLogBounded
/-- Ground Lelong slope witness for a simple cusp divisor. -/
theorem hasLelongSlope_cuspSimpleDivisor : HasLelongSlope 1 (lelongLinearPart 1 ![2]) ![2] :=
  hasLelongSlope_lelongLinearPart 1 ![2]
/-- Ground Lelong slope witness for a double cusp divisor. -/
theorem hasLelongSlope_cuspDoubleDivisor : HasLelongSlope 1 (lelongLinearPart 1 ![4]) ![4] :=
  hasLelongSlope_lelongLinearPart 1 ![4]
/-- Ground radial-slice smoothness witness for a simple cusp divisor potential. -/
theorem isRadialSliceSmooth_cuspSimpleDivisor : IsRadialSliceSmooth 1 (lelongLinearPart 1 ![2]) :=
  isRadialSliceSmooth_lelongLinearPart 1 ![2]
/-- Ground radial-slice smoothness witness for the weight-$2$ Petersson potential. -/
theorem isRadialSliceSmooth_peterssonTwo : IsRadialSliceSmooth 1 (peterssonPotential 2) :=
  (isPreLogLogHermitianMetric_peterssonPotential 2).2.1
/-- Ground pre-log-log Hermitian metric witness for the weight-$12$ Petersson potential. -/
theorem isPreLogLogHermitianMetric_peterssonTwelve :
    IsPreLogLogHermitianMetric 1 (peterssonPotential 12) :=
  isPreLogLogHermitianMetric_peterssonPotential 12
/-- Ground weight-$2$ Petersson pre-log-log Hermitian sheaf. -/
noncomputable def peterssonWeightTwoSheaf : PreLogLogHermitianSheaf 1 := peterssonBundle 2 1
/-- Ground weight-$12$ Petersson pre-log-log Hermitian sheaf. -/
noncomputable def peterssonWeightTwelveSheaf : PreLogLogHermitianSheaf 1 := peterssonBundle 12 1
/-- Ground monomial cusp uniformizer section $q^1$. -/
noncomputable def cuspUniformizerSection : BoundaryMeromorphicSection 1 :=
  monomialFrameSection ![1]

end AlgebraicGeometry.Arakelov.ToroidalHeight.GoodHermitianBundle
