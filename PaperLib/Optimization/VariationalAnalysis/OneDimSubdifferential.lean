module

public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Data.EReal.Inv
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# One-Dimensional Convex Subdifferentials, Directional Derivatives, and Domain Regularity

Order-theoretic one-sided directional derivatives, subdifferential interval characterizations,
endpoint ray geometry, effective-domain continuity, and punctured-infimum invariance for
extended-real convex functions $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$, proved under
standard Lean axioms:

- For any proper convex $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ and
  $x \in \mathrm{dom}\,\varphi$, the extended-real difference quotient
  $\varepsilon \mapsto (\varphi(x + \varepsilon) - \varphi(x)) / \varepsilon$ is nondecreasing on
  $(-\infty, 0)$ and on $(0, +\infty)$, so the left and right limits $\partial_- \varphi(x)$ and
  $\partial_+ \varphi(x)$ exist in $\overline{\mathbb{R}}$, satisfy
  $\partial_- \varphi(x) \le \partial_+ \varphi(x)$ (with finiteness on
  $\mathrm{int}(\mathrm{dom}\,\varphi)$ and $\partial_+ \varphi(x) \le \partial_- \varphi(x')$ for
  $x < x'$), and characterize the subdifferential across the entire effective domain via
  $\partial \varphi(x) = \{v \in \mathbb{R} :
  \partial_- \varphi(x) \le v \le \partial_+ \varphi(x)\}$.
- At interior points of $\mathrm{dom}\,\varphi$, $\partial \varphi(x)$ coincides with the compact
  interval $[\varphi'_{-}(x), \varphi'_{+}(x)]$ of the finite real restriction; at domain
  endpoints, subgradients generate unbounded rays, so nonempty boundedness of $\partial \varphi(x)$
  characterizes $\mathrm{int}(\mathrm{dom}\,\varphi)$.
- Every $\varphi \in \Gamma_0(\mathbb{R})$ is continuous on its entire effective domain (both in
  $\overline{\mathbb{R}}$ and after real projection), and single-point puncturing preserves the
  global infimum whenever $|\mathrm{dom}\,\varphi| \ge 2$.

## Main declarations

- `VariationalAnalysis.diffQuotientEReal`, `VariationalAnalysis.leftDerivEReal`,
  `VariationalAnalysis.rightDerivEReal`: extended-real difference quotient and one-sided
  derivatives on $\mathbb{R}$.
- `VariationalAnalysis.monotoneOn_diffQuotientEReal_Iio`,
  `VariationalAnalysis.monotoneOn_diffQuotientEReal_Ioi`,
  `VariationalAnalysis.leftDerivEReal_eq_iSup`, `VariationalAnalysis.rightDerivEReal_eq_iInf`,
  `VariationalAnalysis.tendsto_diffQuotientEReal_leftDerivEReal`,
  `VariationalAnalysis.tendsto_diffQuotientEReal_rightDerivEReal`,
  `VariationalAnalysis.leftDerivEReal_le_rightDerivEReal`,
  `VariationalAnalysis.leftDerivEReal_gt_bot_of_mem_interior`,
  `VariationalAnalysis.rightDerivEReal_lt_top_of_mem_interior`,
  `VariationalAnalysis.rightDerivEReal_le_leftDerivEReal_of_lt`: existence, ordering, interior
  finiteness, and monotonicity of one-sided derivatives.
- `VariationalAnalysis.subdifferential_innerₗ_eq_setOf_leftDerivEReal_rightDerivEReal`,
  `VariationalAnalysis.subdifferential_innerₗ_eq_Icc_of_mem_interior`,
  `VariationalAnalysis.nonempty_subdifferential_innerₗ_of_mem_interior`,
  `VariationalAnalysis.isBounded_subdifferential_innerₗ_of_mem_interior`: full-domain and interior
  interval characterizations of $\partial \varphi(x)$.
- `VariationalAnalysis.Ici_subset_subdifferential_of_rightEndpoint`,
  `VariationalAnalysis.not_bddAbove_subdifferential_of_rightEndpoint`,
  `VariationalAnalysis.Iic_subset_subdifferential_of_leftEndpoint`,
  `VariationalAnalysis.not_bddBelow_subdifferential_of_leftEndpoint`,
  `VariationalAnalysis.mem_interior_effectiveDomain_of_bdd_subdifferential`,
  `VariationalAnalysis.iSup_subdifferential_le_iInf_subdifferential`: endpoint rays, interior
  boundedness criterion, and subgradient monotonicity.
- `VariationalAnalysis.continuousOn_toReal_effectiveDomain`,
  `VariationalAnalysis.continuousOn_effectiveDomain`,
  `VariationalAnalysis.iInf_punctured_eq_iInf`: effective-domain continuity and punctured infima.
-/

public section

open Bornology Filter Set Topology

namespace VariationalAnalysis

/-! ### Extended-Real Difference Quotients and One-Sided Derivatives -/

/-- Extended-real difference quotient $(\varphi(x + \varepsilon) - \varphi(x)) / \varepsilon$ of
$\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ at $x \in \mathbb{R}$ with step $\varepsilon$. -/
noncomputable def diffQuotientEReal (φ : ℝ → EReal) (x ε : ℝ) : EReal :=
  (φ (x + ε) - φ x) / (ε : EReal)

theorem diffQuotientEReal_def (φ : ℝ → EReal) (x ε : ℝ) :
    diffQuotientEReal φ x ε = (φ (x + ε) - φ x) / (ε : EReal) := by rfl

@[simp]
theorem diffQuotientEReal_zero (φ : ℝ → EReal) (x : ℝ) :
    diffQuotientEReal φ x 0 = 0 := by
  simp [diffQuotientEReal_def]

@[simp]
theorem diffQuotientEReal_const (c : ℝ) (x ε : ℝ) :
    diffQuotientEReal (fun _ ↦ (c : EReal)) x ε = 0 := by
  simp [diffQuotientEReal_def]

/-- Left directional derivative $\partial_- \varphi(x) = \lim_{\varepsilon \to 0^-}
(\varphi(x + \varepsilon) - \varphi(x)) / \varepsilon$ in $\overline{\mathbb{R}}$. -/
noncomputable def leftDerivEReal (φ : ℝ → EReal) (x : ℝ) : EReal :=
  limUnder (nhdsWithin (0 : ℝ) (Set.Iio 0)) (diffQuotientEReal φ x)

theorem leftDerivEReal_def (φ : ℝ → EReal) (x : ℝ) :
    leftDerivEReal φ x = limUnder (nhdsWithin (0 : ℝ) (Set.Iio 0)) (diffQuotientEReal φ x) := by
  rfl

@[simp]
theorem leftDerivEReal_const (c : ℝ) (x : ℝ) :
    leftDerivEReal (fun _ ↦ (c : EReal)) x = 0 := by
  rw [leftDerivEReal_def, funext (diffQuotientEReal_const c x)]
  exact (tendsto_const_nhds (x := (0 : EReal)) (f := nhdsWithin (0 : ℝ) (Set.Iio 0))).limUnder_eq

/-- Right directional derivative $\partial_+ \varphi(x) = \lim_{\varepsilon \to 0^+}
(\varphi(x + \varepsilon) - \varphi(x)) / \varepsilon$ in $\overline{\mathbb{R}}$. -/
noncomputable def rightDerivEReal (φ : ℝ → EReal) (x : ℝ) : EReal :=
  limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (diffQuotientEReal φ x)

theorem rightDerivEReal_def (φ : ℝ → EReal) (x : ℝ) :
    rightDerivEReal φ x = limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (diffQuotientEReal φ x) := by
  rfl

@[simp]
theorem rightDerivEReal_const (c : ℝ) (x : ℝ) :
    rightDerivEReal (fun _ ↦ (c : EReal)) x = 0 := by
  rw [rightDerivEReal_def, funext (diffQuotientEReal_const c x)]
  exact (tendsto_const_nhds (x := (0 : EReal)) (f := nhdsWithin (0 : ℝ) (Set.Ioi 0))).limUnder_eq

private lemma diffQuotientEReal_eq_coe {φ : ℝ → EReal} {x ε : ℝ}
    (hx : φ x ≠ ⊤) (hx_bot : φ x ≠ ⊥) (hy : φ (x + ε) ≠ ⊤) (hy_bot : φ (x + ε) ≠ ⊥) :
    diffQuotientEReal φ x ε = ((((φ (x + ε)).toReal - (φ x).toReal) / ε : ℝ) : EReal) := by
  conv_lhs =>
    rw [diffQuotientEReal_def, ← EReal.coe_toReal hx hx_bot, ← EReal.coe_toReal hy hy_bot,
      ← EReal.coe_sub, ← EReal.coe_div]

private lemma diffQuotientEReal_sub_eq_coe {φ : ℝ → EReal} {x y : ℝ}
    (hx : φ x ≠ ⊤) (hx_bot : φ x ≠ ⊥) (hy : φ y ≠ ⊤) (hy_bot : φ y ≠ ⊥) :
    diffQuotientEReal φ x (y - x) = ((((φ y).toReal - (φ x).toReal) / (y - x) : ℝ) : EReal) := by
  have hy' : φ (x + (y - x)) ≠ ⊤ := by rwa [add_sub_cancel]
  have hy_bot' : φ (x + (y - x)) ≠ ⊥ := by rwa [add_sub_cancel]
  simpa [add_sub_cancel] using diffQuotientEReal_eq_coe hx hx_bot hy' hy_bot'

private lemma diffQuotientEReal_eq_bot_of_top_of_neg {φ : ℝ → EReal} {x ε : ℝ}
    (hx : φ x ≠ ⊤) (hx_bot : φ x ≠ ⊥) (hy : φ (x + ε) = ⊤) (hε : ε < 0) :
    diffQuotientEReal φ x ε = ⊥ := by
  rw [diffQuotientEReal_def, hy, ← EReal.coe_toReal hx hx_bot]
  have htop : (⊤ : EReal) - ((φ x).toReal : EReal) = ⊤ := by simp
  rw [htop]
  exact EReal.top_div_of_neg_ne_bot (by exact_mod_cast hε) (EReal.coe_ne_bot ε)

private lemma diffQuotientEReal_eq_top_of_top_of_pos {φ : ℝ → EReal} {x ε : ℝ}
    (hx : φ x ≠ ⊤) (hx_bot : φ x ≠ ⊥) (hy : φ (x + ε) = ⊤) (hε : 0 < ε) :
    diffQuotientEReal φ x ε = ⊤ := by
  rw [diffQuotientEReal_def, hy, ← EReal.coe_toReal hx hx_bot]
  have htop : (⊤ : EReal) - ((φ x).toReal : EReal) = ⊤ := by simp
  rw [htop]
  exact EReal.top_div_of_pos_ne_top (EReal.coe_pos.2 hε) (EReal.coe_ne_top ε)

/-- For a convex function $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ never taking $-\infty$
and $x \in \mathrm{dom}\,\varphi$, the difference quotient $\varepsilon \mapsto
(\varphi(x + \varepsilon) - \varphi(x)) / \varepsilon$ is nondecreasing on $(-\infty, 0)$. -/
theorem monotoneOn_diffQuotientEReal_Iio {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ} (hx : φ x ≠ ⊤) :
    MonotoneOn (diffQuotientEReal φ x) (Set.Iio 0) := by
  intro ε₁ hε₁ ε₂ hε₂ h12
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  rcases eq_or_ne (φ (x + ε₁)) ⊤ with hy₁ | hy₁
  · rw [diffQuotientEReal_eq_bot_of_top_of_neg hx (hbot x) hy₁ hε₁]
    exact bot_le
  have hθ_pos : 0 < ε₂ / ε₁ := div_pos_of_neg_of_neg hε₂ hε₁
  have hθ_lt : ε₂ / ε₁ < 1 := (div_lt_one_of_neg hε₁).2 hlt
  have hcomb : (1 - ε₂ / ε₁) • x + (ε₂ / ε₁) • (x + ε₁) = x + ε₂ := by
    simp only [smul_eq_mul]
    have hmul : ε₂ / ε₁ * ε₁ = ε₂ := div_mul_cancel₀ ε₂ hε₁.ne
    linarith
  have hle := TauCeti.le_coe_of_convex_epigraph hconv hx hy₁ (sub_nonneg.2 hθ_lt.le) hθ_pos.le
    (sub_add_cancel 1 (ε₂ / ε₁))
  rw [hcomb] at hle
  have hy₂ : φ (x + ε₂) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hreal : (φ (x + ε₂)).toReal ≤
      (1 - ε₂ / ε₁) * (φ x).toReal + (ε₂ / ε₁) * (φ (x + ε₁)).toReal := by
    rwa [← EReal.coe_toReal hy₂ (hbot (x + ε₂)), EReal.coe_le_coe_iff] at hle
  rw [diffQuotientEReal_eq_coe hx (hbot x) hy₁ (hbot (x + ε₁)),
    diffQuotientEReal_eq_coe hx (hbot x) hy₂ (hbot (x + ε₂)), EReal.coe_le_coe_iff,
    ← neg_div_neg_eq, ← neg_div_neg_eq (b := ε₂),
    div_le_div_iff₀ (neg_pos.2 hε₁) (neg_pos.2 hε₂)]
  have hsub : (φ (x + ε₂)).toReal - (φ x).toReal ≤
      (ε₂ / ε₁) * ((φ (x + ε₁)).toReal - (φ x).toReal) := by linarith
  have hmul := mul_le_mul_of_nonpos_left hsub hε₁.le
  have hcancel : ε₁ * (ε₂ / ε₁ * ((φ (x + ε₁)).toReal - (φ x).toReal)) =
      ε₂ * ((φ (x + ε₁)).toReal - (φ x).toReal) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hε₁.ne]
  linarith

/-- For a convex function $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ never taking $-\infty$
and $x \in \mathrm{dom}\,\varphi$, the difference quotient $\varepsilon \mapsto
(\varphi(x + \varepsilon) - \varphi(x)) / \varepsilon$ is nondecreasing on $(0, +\infty)$. -/
theorem monotoneOn_diffQuotientEReal_Ioi {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ} (hx : φ x ≠ ⊤) :
    MonotoneOn (diffQuotientEReal φ x) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ h12
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  rcases eq_or_ne (φ (x + ε₂)) ⊤ with hy₂ | hy₂
  · rw [diffQuotientEReal_eq_top_of_top_of_pos hx (hbot x) hy₂ hε₂]
    exact le_top
  have hθ_pos : 0 < ε₁ / ε₂ := div_pos hε₁ hε₂
  have hθ_lt : ε₁ / ε₂ < 1 := (div_lt_one hε₂).2 hlt
  have hcomb : (1 - ε₁ / ε₂) • x + (ε₁ / ε₂) • (x + ε₂) = x + ε₁ := by
    simp only [smul_eq_mul]
    have hmul : ε₁ / ε₂ * ε₂ = ε₁ := div_mul_cancel₀ ε₁ hε₂.ne'
    linarith
  have hle := TauCeti.le_coe_of_convex_epigraph hconv hx hy₂ (sub_nonneg.2 hθ_lt.le) hθ_pos.le
    (sub_add_cancel 1 (ε₁ / ε₂))
  rw [hcomb] at hle
  have hy₁ : φ (x + ε₁) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hreal : (φ (x + ε₁)).toReal ≤
      (1 - ε₁ / ε₂) * (φ x).toReal + (ε₁ / ε₂) * (φ (x + ε₂)).toReal := by
    rwa [← EReal.coe_toReal hy₁ (hbot (x + ε₁)), EReal.coe_le_coe_iff] at hle
  rw [diffQuotientEReal_eq_coe hx (hbot x) hy₁ (hbot (x + ε₁)),
    diffQuotientEReal_eq_coe hx (hbot x) hy₂ (hbot (x + ε₂)), EReal.coe_le_coe_iff,
    div_le_div_iff₀ hε₁ hε₂]
  have hsub : (φ (x + ε₁)).toReal - (φ x).toReal ≤
      (ε₁ / ε₂) * ((φ (x + ε₂)).toReal - (φ x).toReal) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsub hε₂.le
  have hcancel : ε₂ * (ε₁ / ε₂ * ((φ (x + ε₂)).toReal - (φ x).toReal)) =
      ε₁ * ((φ (x + ε₂)).toReal - (φ x).toReal) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hε₂.ne']
  linarith

private lemma tendsto_diffQuotientEReal_iSup {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ} (hx : φ x ≠ ⊤) :
    Filter.Tendsto (diffQuotientEReal φ x) (nhdsWithin (0 : ℝ) (Set.Iio 0))
      (nhds (⨆ (ε : ℝ) (_ : ε < 0), diffQuotientEReal φ x ε)) := by
  have hmono := monotoneOn_diffQuotientEReal_Iio hconv hbot hx
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨ε₀, hlt⟩ := lt_iSup_iff.1 ha
    obtain ⟨hε₀, ha₀⟩ := lt_iSup_iff.1 hlt
    filter_upwards [Ioo_mem_nhdsLT hε₀] with ε hε
    exact ha₀.trans_le (hmono hε₀ hε.2 hε.1.le)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε < 0)
    exact (le_iSup₂ (f := fun (ε : ℝ) (_ : ε < 0) ↦ diffQuotientEReal φ x ε) ε hε).trans_lt hb

private lemma tendsto_diffQuotientEReal_iInf {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ} (hx : φ x ≠ ⊤) :
    Filter.Tendsto (diffQuotientEReal φ x) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (⨅ (ε : ℝ) (_ : ε > 0), diffQuotientEReal φ x ε)) := by
  have hmono := monotoneOn_diffQuotientEReal_Ioi hconv hbot hx
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha.trans_le (iInf₂_le (f := fun (ε : ℝ) (_ : ε > 0) ↦ diffQuotientEReal φ x ε) ε hε)
  · obtain ⟨ε₀, hlt⟩ := iInf_lt_iff.1 hb
    obtain ⟨hε₀, hb₀⟩ := iInf_lt_iff.1 hlt
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact (hmono hε.1 hε₀ hε.2.le).trans_lt hb₀

/-- For convex $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ never taking $-\infty$ and
$x \in \mathrm{dom}\,\varphi$, the left derivative equals the supremum of negative-step difference
quotients: $\partial_- \varphi(x) = \sup_{\varepsilon < 0}
(\varphi(x + \varepsilon) - \varphi(x)) / \varepsilon$. -/
theorem leftDerivEReal_eq_iSup {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ} (hx : φ x ≠ ⊤) :
    leftDerivEReal φ x = ⨆ (ε : ℝ) (_ : ε < 0), diffQuotientEReal φ x ε :=
  (tendsto_diffQuotientEReal_iSup hconv hbot hx).limUnder_eq

/-- For convex $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ never taking $-\infty$ and
$x \in \mathrm{dom}\,\varphi$, the right derivative equals the infimum of positive-step difference
quotients: $\partial_+ \varphi(x) = \inf_{\varepsilon > 0}
(\varphi(x + \varepsilon) - \varphi(x)) / \varepsilon$. -/
theorem rightDerivEReal_eq_iInf {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ} (hx : φ x ≠ ⊤) :
    rightDerivEReal φ x = ⨅ (ε : ℝ) (_ : ε > 0), diffQuotientEReal φ x ε :=
  (tendsto_diffQuotientEReal_iInf hconv hbot hx).limUnder_eq

/-- Existence of the left directional derivative in $\overline{\mathbb{R}}$: for convex $\varphi$
never taking $-\infty$ and $x \in \mathrm{dom}\,\varphi$, the difference quotient converges to
`leftDerivEReal φ x` as $\varepsilon \to 0^-$. -/
theorem tendsto_diffQuotientEReal_leftDerivEReal {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ} (hx : φ x ≠ ⊤) :
    Filter.Tendsto (diffQuotientEReal φ x) (nhdsWithin (0 : ℝ) (Set.Iio 0))
      (nhds (leftDerivEReal φ x)) := by
  rw [leftDerivEReal_eq_iSup hconv hbot hx]
  exact tendsto_diffQuotientEReal_iSup hconv hbot hx

/-- Existence of the right directional derivative in $\overline{\mathbb{R}}$: for convex $\varphi$
never taking $-\infty$ and $x \in \mathrm{dom}\,\varphi$, the difference quotient converges to
`rightDerivEReal φ x` as $\varepsilon \to 0^+$. -/
theorem tendsto_diffQuotientEReal_rightDerivEReal {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ} (hx : φ x ≠ ⊤) :
    Filter.Tendsto (diffQuotientEReal φ x) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (rightDerivEReal φ x)) := by
  rw [rightDerivEReal_eq_iInf hconv hbot hx]
  exact tendsto_diffQuotientEReal_iInf hconv hbot hx

/-- Ordering of one-sided derivatives: for convex $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$
never taking $-\infty$ and $x \in \mathrm{dom}\,\varphi$,
$\partial_- \varphi(x) \le \partial_+ \varphi(x)$. -/
theorem leftDerivEReal_le_rightDerivEReal {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ} (hx : φ x ≠ ⊤) :
    leftDerivEReal φ x ≤ rightDerivEReal φ x := by
  rw [leftDerivEReal_eq_iSup hconv hbot hx, rightDerivEReal_eq_iInf hconv hbot hx]
  refine iSup₂_le fun ε₁ hε₁ ↦ le_iInf₂ fun ε₂ hε₂ ↦ ?_
  rcases eq_or_ne (φ (x + ε₁)) ⊤ with hy₁ | hy₁
  · rw [diffQuotientEReal_eq_bot_of_top_of_neg hx (hbot x) hy₁ hε₁]
    exact bot_le
  rcases eq_or_ne (φ (x + ε₂)) ⊤ with hy₂ | hy₂
  · rw [diffQuotientEReal_eq_top_of_top_of_pos hx (hbot x) hy₂ hε₂]
    exact le_top
  have hden : 0 < ε₂ - ε₁ := by linarith
  have ha : 0 ≤ ε₂ / (ε₂ - ε₁) := div_nonneg hε₂.le hden.le
  have hb : 0 ≤ (-ε₁) / (ε₂ - ε₁) := div_nonneg (neg_nonneg.2 hε₁.le) hden.le
  have hab : ε₂ / (ε₂ - ε₁) + (-ε₁) / (ε₂ - ε₁) = 1 := by
    rw [← add_div, div_eq_iff hden.ne']
    ring
  have hcomb : (ε₂ / (ε₂ - ε₁)) • (x + ε₁) + ((-ε₁) / (ε₂ - ε₁)) • (x + ε₂) = x := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden.ne']
    ring
  have hle := TauCeti.le_coe_of_convex_epigraph hconv hy₁ hy₂ ha hb hab
  rw [hcomb, ← EReal.coe_toReal hx (hbot x), EReal.coe_le_coe_iff] at hle
  rw [diffQuotientEReal_eq_coe hx (hbot x) hy₁ (hbot (x + ε₁)),
    diffQuotientEReal_eq_coe hx (hbot x) hy₂ (hbot (x + ε₂)), EReal.coe_le_coe_iff,
    ← neg_div_neg_eq, div_le_div_iff₀ (neg_pos.2 hε₁) hε₂]
  have hmul := mul_le_mul_of_nonneg_left hle hden.le
  have hcancel : (ε₂ - ε₁) *
      (ε₂ / (ε₂ - ε₁) * (φ (x + ε₁)).toReal + (-ε₁) / (ε₂ - ε₁) * (φ (x + ε₂)).toReal) =
      ε₂ * (φ (x + ε₁)).toReal - ε₁ * (φ (x + ε₂)).toReal := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden.ne', ← mul_assoc, mul_div_cancel₀ _ hden.ne']
    ring
  nlinarith

/-- At an interior point $x \in \mathrm{int}(\mathrm{dom}\,\varphi)$ of a convex function never
taking $-\infty$, the left derivative satisfies $-\infty < \partial_- \varphi(x)$. -/
theorem leftDerivEReal_gt_bot_of_mem_interior {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ}
    (hx : x ∈ interior {y | φ y ≠ ⊤}) :
    ⊥ < leftDerivEReal φ x := by
  have hxD : φ x ≠ ⊤ := interior_subset hx
  obtain ⟨a, b, hxab, habD⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨z, haz, hzx⟩ := exists_between hxab.1
  have hzD : φ z ≠ ⊤ := habD ⟨haz, hzx.trans hxab.2⟩
  have hε : z - x < 0 := sub_neg.2 hzx
  have hcoe := diffQuotientEReal_sub_eq_coe hxD (hbot x) hzD (hbot z)
  rw [leftDerivEReal_eq_iSup hconv hbot hxD]
  exact (EReal.bot_lt_coe _).trans_le
    (hcoe ▸ le_iSup₂ (f := fun (ε : ℝ) (_ : ε < 0) ↦ diffQuotientEReal φ x ε) (z - x) hε)

/-- At an interior point $x \in \mathrm{int}(\mathrm{dom}\,\varphi)$ of a convex function never
taking $-\infty$, the right derivative satisfies $\partial_+ \varphi(x) < +\infty$. -/
theorem rightDerivEReal_lt_top_of_mem_interior {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ}
    (hx : x ∈ interior {y | φ y ≠ ⊤}) :
    rightDerivEReal φ x < ⊤ := by
  have hxD : φ x ≠ ⊤ := interior_subset hx
  obtain ⟨a, b, hxab, habD⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨z, hxz, hzb⟩ := exists_between hxab.2
  have hzD : φ z ≠ ⊤ := habD ⟨hxab.1.trans hxz, hzb⟩
  have hε : 0 < z - x := sub_pos.2 hxz
  have hcoe := diffQuotientEReal_sub_eq_coe hxD (hbot x) hzD (hbot z)
  rw [rightDerivEReal_eq_iInf hconv hbot hxD]
  exact (iInf₂_le (f := fun (ε : ℝ) (_ : ε > 0) ↦ diffQuotientEReal φ x ε) (z - x) hε).trans_lt
    (hcoe ▸ EReal.coe_lt_top _)

/-- Monotonicity between right and left derivatives: for convex
$\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ never taking $-\infty$ and
$x, x' \in \mathrm{dom}\,\varphi$ with $x < x'$,
$\partial_+ \varphi(x) \le \partial_- \varphi(x')$. -/
theorem rightDerivEReal_le_leftDerivEReal_of_lt {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x x' : ℝ}
    (hx : φ x ≠ ⊤) (hx' : φ x' ≠ ⊤) (hlt : x < x') :
    rightDerivEReal φ x ≤ leftDerivEReal φ x' := by
  rw [rightDerivEReal_eq_iInf hconv hbot hx, leftDerivEReal_eq_iSup hconv hbot hx']
  have hpos : 0 < x' - x := sub_pos.2 hlt
  have hneg : x - x' < 0 := sub_neg.2 hlt
  have h1 := diffQuotientEReal_sub_eq_coe hx (hbot x) hx' (hbot x')
  have h2 : diffQuotientEReal φ x' (x - x') =
      ((((φ x').toReal - (φ x).toReal) / (x' - x) : ℝ) : EReal) := by
    have hdiv : ((φ x).toReal - (φ x').toReal) / (x - x') =
        ((φ x').toReal - (φ x).toReal) / (x' - x) := by
      rw [div_eq_div_iff (sub_ne_zero.2 hlt.ne) (sub_ne_zero.2 hlt.ne')]
      ring
    simpa [hdiv] using diffQuotientEReal_sub_eq_coe hx' (hbot x') hx (hbot x)
  exact (iInf₂_le (f := fun (ε : ℝ) (_ : ε > 0) ↦ diffQuotientEReal φ x ε) (x' - x) hpos).trans
    (h1.trans_le (h2.symm ▸
      le_iSup₂ (f := fun (ε : ℝ) (_ : ε < 0) ↦ diffQuotientEReal φ x' ε) (x - x') hneg))

/-! ### Full-Domain and Interior Subdifferential Characterizations -/

/-- Full-domain one-dimensional subdifferential characterization: for convex
$\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ never taking $-\infty$ and
$x \in \mathrm{dom}\,\varphi$, $\partial \varphi(x) =
\{v \in \mathbb{R} : \partial_- \varphi(x) \le v \le \partial_+ \varphi(x)\}$. -/
theorem subdifferential_innerₗ_eq_setOf_leftDerivEReal_rightDerivEReal {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥) {x : ℝ} (hx : φ x ≠ ⊤) :
    TauCeti.subdifferential (innerₗ ℝ) φ x =
      {v : ℝ | leftDerivEReal φ x ≤ (v : EReal) ∧ (v : EReal) ≤ rightDerivEReal φ x} := by
  ext v
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hbot hx, mem_ofPred_eq,
    leftDerivEReal_eq_iSup hconv hbot hx, rightDerivEReal_eq_iInf hconv hbot hx,
    iSup₂_le_iff, le_iInf₂_iff]
  constructor
  · intro hv
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · rcases eq_or_ne (φ (x + ε)) ⊤ with hy | hy
      · rw [diffQuotientEReal_eq_bot_of_top_of_neg hx (hbot x) hy hε]
        exact bot_le
      · rw [diffQuotientEReal_eq_coe hx (hbot x) hy (hbot (x + ε)), EReal.coe_le_coe_iff,
          div_le_iff_of_neg hε]
        have h := hv (x + ε) hy
        simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, add_sub_cancel_left] at h
        linarith
    · rcases eq_or_ne (φ (x + ε)) ⊤ with hy | hy
      · rw [diffQuotientEReal_eq_top_of_top_of_pos hx (hbot x) hy hε]
        exact le_top
      · rw [diffQuotientEReal_eq_coe hx (hbot x) hy (hbot (x + ε)), EReal.coe_le_coe_iff,
          le_div_iff₀ hε]
        have h := hv (x + ε) hy
        simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, add_sub_cancel_left] at h
        linarith
  · rintro ⟨hleft, hright⟩ y hy
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hε : y - x < 0 := sub_neg.2 hyx
      have h := hleft (y - x) hε
      rw [diffQuotientEReal_sub_eq_coe hx (hbot x) hy (hbot y), EReal.coe_le_coe_iff,
        div_le_iff_of_neg hε] at h
      linarith
    · simp
    · have hε : 0 < y - x := sub_pos.2 hxy
      have h := hright (y - x) hε
      rw [diffQuotientEReal_sub_eq_coe hx (hbot x) hy (hbot y), EReal.coe_le_coe_iff,
        le_div_iff₀ hε] at h
      linarith

/-- At an interior point `x` of the effective domain `{y | φ y ≠ ⊤}` of a convex function
`φ : ℝ → EReal` never taking `⊥`, the subdifferential `∂φ(x)` equals the closed interval between
the left and right derivatives of `y ↦ (φ y).toReal` at `x`. -/
theorem subdifferential_innerₗ_eq_Icc_of_mem_interior {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ x, φ x ≠ ⊥) {x : ℝ}
    (hx : x ∈ interior {y | φ y ≠ ⊤}) :
    TauCeti.subdifferential (innerₗ ℝ) φ x =
      Set.Icc (derivWithin (fun y ↦ (φ y).toReal) (Set.Iio x) x)
        (derivWithin (fun y ↦ (φ y).toReal) (Set.Ioi x) x) := by
  set D : Set ℝ := {y | φ y ≠ ⊤}
  set f : ℝ → ℝ := fun y ↦ (φ y).toReal
  have hf : ConvexOn ℝ D f := TauCeti.convexOn_toReal hconv hbot
  have hxD : x ∈ D := interior_subset hx
  obtain ⟨a, b, hxab, habD⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
  ext v
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hbot hxD, mem_Icc]
  constructor
  · intro hv
    have hslope : ∀ y ∈ D, v * (y - x) ≤ f y - f x := fun y hy ↦ by
      have h := hv y hy
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at h
      linarith
    refine ⟨?_, ?_⟩
    · rw [hf.leftDeriv_eq_sSup_slope_of_mem_interior hx]
      refine csSup_le ?_ ?_
      · obtain ⟨z, haz, hzx⟩ := exists_between hxab.1
        exact ⟨slope f x z, ⟨z, ⟨habD ⟨haz, hzx.trans hxab.2⟩, hzx⟩, rfl⟩⟩
      · rintro _ ⟨y, ⟨hyD, hyx : y < x⟩, rfl⟩
        rw [slope_def_field, div_le_iff_of_neg (sub_neg.2 hyx)]
        exact hslope y hyD
    · rw [hf.rightDeriv_eq_sInf_slope_of_mem_interior hx]
      refine le_csInf ?_ ?_
      · obtain ⟨z, hxz, hzb⟩ := exists_between hxab.2
        exact ⟨slope f x z, ⟨z, ⟨habD ⟨hxab.1.trans hxz, hzb⟩, hxz⟩, rfl⟩⟩
      · rintro _ ⟨y, ⟨hyD, hxy : x < y⟩, rfl⟩
        rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)]
        linarith [hslope y hyD]
  · rintro ⟨hle, hge⟩ y hyD
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hs := (hf.slope_le_leftDeriv_of_mem_interior hyD hx hyx).trans hle
      rw [slope_comm, slope_def_field, div_le_iff_of_neg (sub_neg.2 hyx)] at hs
      linarith
    · simp
    · have hs := hge.trans (hf.rightDeriv_le_slope_of_mem_interior hx hyD hxy)
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at hs
      linarith

/-- At an interior point `x` of the effective domain of a convex function `φ : ℝ → EReal` never
taking `⊥`, the subdifferential `∂φ(x)` is nonempty. -/
theorem nonempty_subdifferential_innerₗ_of_mem_interior {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ x, φ x ≠ ⊥) {x : ℝ}
    (hx : x ∈ interior {y | φ y ≠ ⊤}) :
    (TauCeti.subdifferential (innerₗ ℝ) φ x).Nonempty := by
  rw [subdifferential_innerₗ_eq_Icc_of_mem_interior hconv hbot hx]
  exact nonempty_Icc.2
    ((TauCeti.convexOn_toReal hconv hbot).leftDeriv_le_rightDeriv_of_mem_interior hx)

/-- At an interior point `x` of the effective domain of a convex function `φ : ℝ → EReal` never
taking `⊥`, the subdifferential `∂φ(x)` is bounded. -/
theorem isBounded_subdifferential_innerₗ_of_mem_interior {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ x, φ x ≠ ⊥) {x : ℝ}
    (hx : x ∈ interior {y | φ y ≠ ⊤}) :
    Bornology.IsBounded (TauCeti.subdifferential (innerₗ ℝ) φ x) := by
  rw [subdifferential_innerₗ_eq_Icc_of_mem_interior hconv hbot hx]
  exact Metric.isBounded_Icc _ _

/-! ### Endpoint Rays, Interior Criterion, and Subgradient Monotonicity -/

/-- If `φ : ℝ → EReal` is finite at `x` and equals `⊤` everywhere strictly to the right of `x`,
then any subgradient `v ∈ ∂φ(x)` generates an upward ray `[v, ∞) ⊆ ∂φ(x)`. -/
theorem Ici_subset_subdifferential_of_rightEndpoint {φ : ℝ → EReal} {x v : ℝ}
    (hx : φ x ≠ ⊤) (hbot : φ x ≠ ⊥) (hright : ∀ y, x < y → φ y = ⊤)
    (hv : v ∈ TauCeti.subdifferential (innerₗ ℝ) φ x) :
    Set.Ici v ⊆ TauCeti.subdifferential (innerₗ ℝ) φ x := by
  intro w hw
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hbot, hx, fun y ↦ ?_⟩
  rcases lt_or_ge x y with hxy | hyx
  · rw [hright y hxy]
    exact le_top
  · have hle : innerₗ ℝ (y - x) w ≤ innerₗ ℝ (y - x) v := by
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      exact mul_le_mul_of_nonpos_right hw (sub_nonpos.2 hyx)
    exact (add_le_add (le_rfl : φ x ≤ φ x) (EReal.coe_le_coe_iff.2 hle)).trans
      (TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hv y)

/-- If `φ : ℝ → EReal` is finite at `x`, equals `⊤` everywhere strictly to the right of `x`, and
has a subgradient at `x`, then `∂φ(x)` is not bounded above. -/
theorem not_bddAbove_subdifferential_of_rightEndpoint {φ : ℝ → EReal} {x v : ℝ}
    (hx : φ x ≠ ⊤) (hbot : φ x ≠ ⊥) (hright : ∀ y, x < y → φ y = ⊤)
    (hv : v ∈ TauCeti.subdifferential (innerₗ ℝ) φ x) :
    ¬ BddAbove (TauCeti.subdifferential (innerₗ ℝ) φ x) :=
  fun hbdd ↦ not_bddAbove_Ici v (hbdd.mono
    (Ici_subset_subdifferential_of_rightEndpoint hx hbot hright hv))

/-- If `φ : ℝ → EReal` is finite at `x` and equals `⊤` everywhere strictly to the left of `x`,
then any subgradient `v ∈ ∂φ(x)` generates a downward ray `(-∞, v] ⊆ ∂φ(x)`. -/
theorem Iic_subset_subdifferential_of_leftEndpoint {φ : ℝ → EReal} {x v : ℝ}
    (hx : φ x ≠ ⊤) (hbot : φ x ≠ ⊥) (hleft : ∀ y, y < x → φ y = ⊤)
    (hv : v ∈ TauCeti.subdifferential (innerₗ ℝ) φ x) :
    Set.Iic v ⊆ TauCeti.subdifferential (innerₗ ℝ) φ x := by
  intro w hw
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hbot, hx, fun y ↦ ?_⟩
  rcases lt_or_ge y x with hyx | hxy
  · rw [hleft y hyx]
    exact le_top
  · have hle : innerₗ ℝ (y - x) w ≤ innerₗ ℝ (y - x) v := by
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      exact mul_le_mul_of_nonneg_right hw (sub_nonneg.2 hxy)
    exact (add_le_add (le_rfl : φ x ≤ φ x) (EReal.coe_le_coe_iff.2 hle)).trans
      (TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hv y)

/-- If `φ : ℝ → EReal` is finite at `x`, equals `⊤` everywhere strictly to the left of `x`, and
has a subgradient at `x`, then `∂φ(x)` is not bounded below. -/
theorem not_bddBelow_subdifferential_of_leftEndpoint {φ : ℝ → EReal} {x v : ℝ}
    (hx : φ x ≠ ⊤) (hbot : φ x ≠ ⊥) (hleft : ∀ y, y < x → φ y = ⊤)
    (hv : v ∈ TauCeti.subdifferential (innerₗ ℝ) φ x) :
    ¬ BddBelow (TauCeti.subdifferential (innerₗ ℝ) φ x) :=
  fun hbdd ↦ not_bddBelow_Iic v (hbdd.mono
    (Iic_subset_subdifferential_of_leftEndpoint hx hbot hleft hv))

/-- If a convex function `φ : ℝ → EReal` never taking `⊥` has a nonempty bounded subdifferential
at `x`, then `x` lies in the interior of the effective domain `{y | φ y ≠ ⊤}`. -/
theorem mem_interior_effectiveDomain_of_bdd_subdifferential {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ y, φ y ≠ ⊥)
    (hne_int : (interior {y | φ y ≠ ⊤}).Nonempty) {x : ℝ}
    (hne_sub : (TauCeti.subdifferential (innerₗ ℝ) φ x).Nonempty)
    (hbdd : Bornology.IsBounded (TauCeti.subdifferential (innerₗ ℝ) φ x)) :
    x ∈ interior {y | φ y ≠ ⊤} := by
  obtain ⟨v, hv⟩ := hne_sub
  have hx : φ x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hv
  obtain ⟨z, hz⟩ := hne_int
  have hzD : φ z ≠ ⊤ := interior_subset hz
  obtain ⟨y₁, hy₁x, hy₁⟩ : ∃ y₁, y₁ < x ∧ φ y₁ ≠ ⊤ := by
    rcases lt_or_ge z x with hzx | hxz
    · exact ⟨z, hzx, hzD⟩
    · by_contra! h
      exact not_bddBelow_subdifferential_of_leftEndpoint hx (hbot x) h hv hbdd.bddBelow
  obtain ⟨y₂, hxy₂, hy₂⟩ : ∃ y₂, x < y₂ ∧ φ y₂ ≠ ⊤ := by
    rcases lt_or_ge x z with hxz | hzx
    · exact ⟨z, hxz, hzD⟩
    · by_contra! h
      exact not_bddAbove_subdifferential_of_rightEndpoint hx (hbot x) h hv hbdd.bddAbove
  have hsub : Ioo y₁ y₂ ⊆ {y | φ y ≠ ⊤} :=
    Ioo_subset_Icc_self.trans ((TauCeti.convex_setOf_ne_top hconv).ordConnected.out hy₁ hy₂)
  exact mem_interior.2 ⟨Ioo y₁ y₂, hsub, isOpen_Ioo, ⟨hy₁x, hxy₂⟩⟩

/-- For `x < x'`, every subgradient of `φ` at `x` is bounded above by every subgradient of `φ`
at `x'`, expressed in `EReal` as `⨆ u ∈ ∂φ(x), u ≤ ⨅ v ∈ ∂φ(x'), v`. -/
theorem iSup_subdifferential_le_iInf_subdifferential {φ : ℝ → EReal} {x x' : ℝ}
    (hxx' : x < x') :
    (⨆ (u : ℝ) (_ : u ∈ TauCeti.subdifferential (innerₗ ℝ) φ x), (u : EReal)) ≤
      ⨅ (v : ℝ) (_ : v ∈ TauCeti.subdifferential (innerₗ ℝ) φ x'), (v : EReal) := by
  refine iSup₂_le fun u hu ↦ le_iInf₂ fun v hv ↦ EReal.coe_le_coe_iff.2 ?_
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ ℝ) hu hv
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hmono
  exact le_of_mul_le_mul_right hmono (sub_pos.2 hxx')

/-! ### Continuity on the Effective Domain and Punctured Infima -/

private lemma subset_Iic_or_Ici_of_mem_diff_interior {D : Set ℝ} (hD : Convex ℝ D) {x : ℝ}
    (hx_int : x ∉ interior D) : D ⊆ Iic x ∨ D ⊆ Ici x := by
  by_contra h
  rw [not_or, not_subset, not_subset] at h
  obtain ⟨⟨y₂, hy₂, hxy₂⟩, ⟨y₁, hy₁, hy₁x⟩⟩ := h
  rw [mem_Iic, not_le] at hxy₂
  rw [mem_Ici, not_le] at hy₁x
  exact hx_int (mem_interior.2
    ⟨Ioo y₁ y₂, Ioo_subset_Icc_self.trans (hD.ordConnected.out hy₁ hy₂), isOpen_Ioo, ⟨hy₁x, hxy₂⟩⟩)

private lemma continuousWithinAt_of_subset_Iic {φ : ℝ → EReal} (hφ : InGamma0 φ)
    {x : ℝ} (hx : φ x ≠ ⊤) (hsub : {y | φ y ≠ ⊤} ⊆ Iic x) :
    ContinuousWithinAt (fun y ↦ (φ y).toReal) {y | φ y ≠ ⊤} x := by
  set D : Set ℝ := {y | φ y ≠ ⊤}
  set f : ℝ → ℝ := fun y ↦ (φ y).toReal
  have hf : ConvexOn ℝ D f := TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hopen : IsOpen {t | (a : EReal) < φ t} :=
      hφ.lowerSemicontinuous.isOpen_preimage (a : EReal)
    have hxU : x ∈ {t | (a : EReal) < φ t} := by
      rw [mem_ofPred_eq, ← EReal.coe_toReal hx (hφ.ne_bot x), EReal.coe_lt_coe_iff]
      exact ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hxU), self_mem_nhdsWithin]
      with t htU htD
    rw [← EReal.coe_toReal htD (hφ.ne_bot t), EReal.coe_lt_coe_iff] at htU
    exact htU
  · by_cases hlt : ∃ y₀ ∈ D, y₀ < x
    · obtain ⟨y₀, hy₀, hy₀x⟩ := hlt
      let g : ℝ → ℝ := fun t ↦ f x + (x - t) / (x - y₀) * (f y₀ - f x)
      have hg_cont : ContinuousAt g x := by fun_prop
      have hgx : g x < b := by simpa [g] using hb
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hg_cont.eventually (Iio_mem_nhds hgx)),
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hy₀x), self_mem_nhdsWithin]
        with t htb hty₀ htD
      have htx : t ≤ x := hsub htD
      have hy₀t : y₀ < t := hty₀
      have hne : x - y₀ ≠ 0 := sub_ne_zero.2 hy₀x.ne'
      have hu : 0 ≤ (x - t) / (x - y₀) := div_nonneg (sub_nonneg.2 htx) (sub_nonneg.2 hy₀x.le)
      have hv : 0 ≤ (t - y₀) / (x - y₀) := div_nonneg (sub_nonneg.2 hy₀t.le) (sub_nonneg.2 hy₀x.le)
      have huv : (x - t) / (x - y₀) + (t - y₀) / (x - y₀) = 1 := by
        rw [← add_div, div_eq_iff hne]
        ring
      have hcomb : ((x - t) / (x - y₀)) • y₀ + ((t - y₀) / (x - y₀)) • x = t := by
        rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          div_eq_iff hne]
        ring
      have hcv := hf.2 hy₀ hx hu hv huv
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
      have hgt : ((x - t) / (x - y₀)) * f y₀ + ((t - y₀) / (x - y₀)) * f x = g t := by
        simp only [g]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          eq_comm, add_div' _ _ _ hne, div_eq_div_iff hne hne]
        ring
      rw [hgt] at hcv
      exact hcv.trans_lt htb
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htx : t = x := le_antisymm (hsub ht) (not_lt.1 fun h ↦ hlt ⟨t, ht, h⟩)
      simpa [f, htx] using hb

private lemma inGamma0_comp_neg {φ : ℝ → EReal} (hφ : InGamma0 φ) :
    InGamma0 (fun y ↦ φ (-y)) := by
  refine ⟨⟨fun y ↦ hφ.ne_bot (-y), let ⟨x₀, hx₀⟩ := hφ.exists_ne_top; ⟨-x₀, by simpa using hx₀⟩⟩,
    hφ.lowerSemicontinuous.comp continuous_neg, fun ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hc := hφ.convex_epigraph (x := (-x₁, t₁)) (y := (-x₂, t₂)) h₁ h₂ ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  rwa [show -(a * x₁ + b * x₂) = a * -x₁ + b * -x₂ by ring]

/-- For every `φ ∈ Γ₀(ℝ)`, the real restriction `x ↦ (φ x).toReal` is continuous on the entire
effective domain `{x | φ x ≠ ⊤}`, including any finite boundary points. -/
theorem continuousOn_toReal_effectiveDomain {φ : ℝ → EReal} (hφ : InGamma0 φ) :
    ContinuousOn (fun x ↦ (φ x).toReal) {x | φ x ≠ ⊤} := by
  set D : Set ℝ := {x | φ x ≠ ⊤}
  set f : ℝ → ℝ := fun x ↦ (φ x).toReal
  have hf : ConvexOn ℝ D f := TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot
  intro x hx
  by_cases hx_int : x ∈ interior D
  · exact (continuousWithinAt_iff_continuousAt (isOpen_interior.mem_nhds hx_int)).1
      (hf.continuousOn_interior x hx_int) |>.continuousWithinAt
  · rcases subset_Iic_or_Ici_of_mem_diff_interior hf.1 hx_int with hsub | hsub
    · exact continuousWithinAt_of_subset_Iic hφ hx hsub
    · have hx' : φ x ≠ ⊤ := hx
      have hcont := continuousWithinAt_of_subset_Iic (inGamma0_comp_neg hφ)
        (x := -x) (by simpa using hx')
        (fun y (hy : φ (-y) ≠ ⊤) ↦ mem_Iic.2 (le_neg.2 (hsub (show -y ∈ D from hy))))
      have hcomp : ContinuousWithinAt ((fun y ↦ (φ (-y)).toReal) ∘ Neg.neg) D x :=
        hcont.comp continuous_neg.continuousWithinAt
          fun y (hy : φ y ≠ ⊤) ↦ show φ (- -y) ≠ ⊤ by simpa using hy
      simpa [Function.comp_def] using hcomp

/-- For every `φ ∈ Γ₀(ℝ)`, `φ : ℝ → EReal` is continuous on its effective domain `{x | φ x ≠ ⊤}`
in the subspace topology. -/
theorem continuousOn_effectiveDomain {φ : ℝ → EReal} (hφ : InGamma0 φ) :
    ContinuousOn φ {x | φ x ≠ ⊤} := by
  have hcont := continuousOn_toReal_effectiveDomain hφ
  intro x hx
  rw [ContinuousWithinAt, tendsto_order]
  have hfx : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal hx (hφ.ne_bot x)).symm
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · induction a with
    | bot =>
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← EReal.coe_toReal hy (hφ.ne_bot y)]
      exact EReal.bot_lt_coe _
    | top => exact absurd ha (not_lt_of_ge le_top)
    | coe r =>
      have ha' : r < (φ x).toReal := EReal.coe_lt_coe_iff.1 (hfx ▸ ha)
      filter_upwards [(hcont x hx).eventually (Ioi_mem_nhds ha'), self_mem_nhdsWithin] with y hy hyD
      rw [← EReal.coe_toReal hyD (hφ.ne_bot y), EReal.coe_lt_coe_iff]
      exact hy
  · induction b with
    | bot => exact absurd hb (not_lt_of_ge bot_le)
    | top =>
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← EReal.coe_toReal hy (hφ.ne_bot y)]
      exact EReal.coe_lt_top _
    | coe r =>
      have hb' : (φ x).toReal < r := EReal.coe_lt_coe_iff.1 (hfx ▸ hb)
      filter_upwards [(hcont x hx).eventually (Iio_mem_nhds hb'), self_mem_nhdsWithin] with y hy hyD
      rw [← EReal.coe_toReal hyD (hφ.ne_bot y), EReal.coe_lt_coe_iff]
      exact hy

/-- For a proper convex function `φ : ℝ → EReal` whose effective domain contains at least two
distinct points, puncturing any point `x₀ : ℝ` does not change the global infimum:
`⨅ x ≠ x₀, φ x = ⨅ x, φ x`. -/
theorem iInf_punctured_eq_iInf {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ x, φ x ≠ ⊥)
    (hne_two : ∃ a b : ℝ, a ≠ b ∧ φ a ≠ ⊤ ∧ φ b ≠ ⊤) (x₀ : ℝ) :
    (⨅ (x : ℝ) (_ : x ≠ x₀), φ x) = ⨅ x, φ x := by
  refine le_antisymm (le_iInf fun x ↦ ?_) (le_iInf₂ fun x _ ↦ iInf_le φ x)
  by_cases hx_eq : x = x₀
  · rw [hx_eq]
    rcases eq_or_ne (φ x₀) ⊤ with hx₀ | hx₀
    · rw [hx₀]
      exact le_top
    obtain ⟨a, b, hab, ha, hb⟩ := hne_two
    obtain ⟨y, hy_ne, hy_top⟩ : ∃ y : ℝ, y ≠ x₀ ∧ φ y ≠ ⊤ := by
      rcases ne_or_eq a x₀ with h | rfl
      · exact ⟨a, h, ha⟩
      · exact ⟨b, hab.symm, hb⟩
    set r₀ : ℝ := (φ x₀).toReal
    set r₁ : ℝ := (φ y).toReal
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        (⨅ (z : ℝ) (_ : z ≠ x₀), φ z) ≤ ((r₀ + ε : ℝ) : EReal) := by
      intro ε hε
      set d : ℝ := |r₁ - r₀| + 1
      have hd : 0 < d := by positivity
      set t : ℝ := min (1 / 2) (ε / d)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hd)
      have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht_lt.le
      set z : ℝ := (1 - t) • x₀ + t • y
      have hz_ne : z ≠ x₀ := by
        simp only [z, smul_eq_mul, ne_eq]
        intro hzx
        have hmul : t * (y - x₀) = 0 := by linear_combination hzx
        rcases mul_eq_zero.1 hmul with ht0 | hyx0
        · exact ht_pos.ne' ht0
        · exact hy_ne (sub_eq_zero.1 hyx0)
      have hconv_z := TauCeti.le_coe_of_convex_epigraph hconv hx₀ hy_top h1t ht_pos.le
        (sub_add_cancel 1 t)
      have hval : (1 - t) * r₀ + t * r₁ ≤ r₀ + ε := by
        have h1 : t * (r₁ - r₀) ≤ t * d :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
            ht_pos.le
        have h2 : t * d ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le).trans_eq
          (div_mul_cancel₀ ε hd.ne')
        linarith
      exact (iInf₂_le z hz_ne).trans (hconv_z.trans (EReal.coe_le_coe_iff.2 hval))
    rw [← EReal.coe_toReal hx₀ (hbot x₀)]
    rcases eq_or_ne (⨅ (z : ℝ) (_ : z ≠ x₀), φ z) ⊥ with hm_bot | hm_bot
    · rw [hm_bot]
      exact bot_le
    rcases eq_or_ne (⨅ (z : ℝ) (_ : z ≠ x₀), φ z) ⊤ with hm_top | hm_top
    · exfalso
      have h1 := hle_eps 1 zero_lt_one
      rw [hm_top, top_le_iff] at h1
      exact EReal.coe_ne_top _ h1
    · rw [← EReal.coe_toReal hm_top hm_bot, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 ?_
      simpa only [EReal.coe_toReal hm_top hm_bot] using hle_eps ε hε
  · exact iInf₂_le x hx_eq

end VariationalAnalysis
