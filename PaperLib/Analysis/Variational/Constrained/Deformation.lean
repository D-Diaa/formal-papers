module

public import PaperLib.Analysis.Variational.Constrained.Defs
public import PaperLib.Analysis.ODE.BoundedLipschitzFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quantitative Deformation on Hilbert Constraint Manifolds

Quantitative deformation theory for $C^1$ functionals $\phi : E \to \mathbb{R}$ constrained to the
Hilbert sphere $S_\mu = \{u \in E \mid \|\iota u\|_H^2 = \mu\}$ induced by $\iota : E \to_L H$:

1. **Quantitative deformation lemma**
   (`ConstrainedVariational.exists_quantitative_deformation_constraintManifold`):
   given a nonempty compact subset $S \subseteq S_\mu$ and constants $c \in \mathbb{R}$,
   $\varepsilon, \mu_0 > 0$ such that $\|\phi'|_{S_\mu}(u)\| \ge 8\varepsilon / \mu_0$ on the
   energy strip $\{u \in S_\mu \cap N_{2\mu_0}(S) \mid c - 2\varepsilon \le \phi(u) \le
   c + 2\varepsilon\}$, there exists a continuous map $\eta : E \to E$ preserving $S_\mu$, fixing
   points outside $N_{2\mu_0}(S)$ as well as $\{\phi \le c - 2\varepsilon\}$ and
   $\{\phi \ge c + 2\varepsilon\}$, moving points by at most $\mu_0$, decreasing $\phi$ everywhere,
   and mapping $S \cap \{\phi \le c + \varepsilon\}$ into $\{\phi \le c - \varepsilon\}$.
2. **Parametric deformation** (`ConstrainedVariational.parametricDeformation`):
   canonical deformed map $\hat{f} : D \to S_\mu$ associated with a continuous map $f : D \to S_\mu$
   on a closed domain $D$ and a compact subset $K_3 \subseteq D$, lowering $\phi$ to
   $\le \tilde{c} - \tilde{\varepsilon}$ on $K_3$ while preserving
   $\{\phi \le \tilde{c} - 2\tilde{\varepsilon}\}$ and $S_\mu$.
3. **Non-vacuity witness**
   (`ConstrainedVariational.exists_euclideanSpace_fin_two_deformation_witness`):
   concrete verification on the circle $S_1 \subseteq \mathbb{R}^2$ and a compact arc in
   $\mathbb{R}^1$.

## Main declarations

- `ConstrainedVariational.exists_quantitative_deformation_constraintManifold`
- `ConstrainedVariational.exists_parametric_deformation`
- `ConstrainedVariational.parametricDeformation`
- `ConstrainedVariational.parametricDeformation_def`
- `ConstrainedVariational.parametricDeformation_spec`
- `ConstrainedVariational.continuous_parametricDeformation`
- `ConstrainedVariational.parametricDeformation_mem_constraintManifold`
- `ConstrainedVariational.parametricDeformation_eq_self_of_le`
- `ConstrainedVariational.parametricDeformation_eq_self_of_ge`
- `ConstrainedVariational.parametricDeformation_eq_self_of_dist`
- `ConstrainedVariational.norm_parametricDeformation_sub_le`
- `ConstrainedVariational.phi_parametricDeformation_le`
- `ConstrainedVariational.phi_parametricDeformation_le_of_mem`
- `ConstrainedVariational.exists_euclideanSpace_fin_two_deformation_witness`
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped InnerProductSpace NNReal Topology

namespace ConstrainedVariational

/-! ### Local Lipschitz calculus and tangential projection estimates -/

section LocalLipschitzHelpers

private lemma lipschitzOnWith_smul_of_bounded
    {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set X} {α : X → ℝ} {f : X → E} {Lα Lf : ℝ≥0} {Mα Mf : ℝ}
    (hα_lip : LipschitzOnWith Lα α s) (hf_lip : LipschitzOnWith Lf f s)
    (hα_bdd : ∀ x ∈ s, |α x| ≤ Mα) (hf_bdd : ∀ x ∈ s, ‖f x‖ ≤ Mf)
    (hMα : 0 ≤ Mα) (hMf : 0 ≤ Mf) :
    LipschitzOnWith (Lα * ⟨Mf, hMf⟩ + ⟨Mα, hMα⟩ * Lf) (fun x ↦ α x • f x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have hsplit : α a • f a - α b • f b = (α a - α b) • f a + α b • (f a - f b) := by
    rw [sub_smul, smul_sub]; abel
  rw [dist_eq_norm, hsplit]
  calc ‖(α a - α b) • f a + α b • (f a - f b)‖
      ≤ ‖(α a - α b) • f a‖ + ‖α b • (f a - f b)‖ := norm_add_le _ _
    _ = |α a - α b| * ‖f a‖ + |α b| * ‖f a - f b‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ((Lα : ℝ) * dist a b) * Mf + Mα * ((Lf : ℝ) * dist a b) := by
        gcongr
        · simpa only [Real.dist_eq] using hα_lip.dist_le_mul a ha b hb
        · exact hf_bdd a ha
        · exact hα_bdd b hb
        · simpa only [dist_eq_norm] using hf_lip.dist_le_mul a ha b hb
    _ = ((Lα * ⟨Mf, hMf⟩ + ⟨Mα, hMα⟩ * Lf : ℝ≥0) : ℝ) * dist a b := by
        change (Lα : ℝ) * dist a b * Mf + Mα * ((Lf : ℝ) * dist a b) =
          ((Lα : ℝ) * Mf + Mα * (Lf : ℝ)) * dist a b; ring

private lemma lipschitzOnWith_finset_sum
    {X E ι : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {s : Set X} (t : Finset ι) {f : ι → X → E} {L : ι → ℝ≥0}
    (hf : ∀ i ∈ t, LipschitzOnWith (L i) (f i) s) :
    LipschitzOnWith (∑ i ∈ t, L i) (fun x ↦ ∑ i ∈ t, f i x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ i ∈ t, (f i a - f i b)‖ ≤ ∑ i ∈ t, ‖f i a - f i b‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ t, (L i : ℝ) * dist a b := Finset.sum_le_sum fun i hi ↦ by
        simpa only [dist_eq_norm] using (hf i hi).dist_le_mul a ha b hb
    _ = ((∑ i ∈ t, L i : ℝ≥0) : ℝ) * dist a b := by rw [← Finset.sum_mul]; push_cast; rfl

private lemma abs_clamp_sub_clamp_le (x y : ℝ) :
    |max (0 : ℝ) (min (1 : ℝ) x) - max (0 : ℝ) (min (1 : ℝ) y)| ≤ |x - y| := by
  have hle : ∀ a b : ℝ,
      max (0 : ℝ) (min (1 : ℝ) a) - max (0 : ℝ) (min (1 : ℝ) b) ≤ |a - b| := fun a b ↦ by
    have h1 : min (1 : ℝ) a ≤ min (1 : ℝ) b + |a - b| := by
      rw [← min_add_add_right]
      exact le_min (by linarith [min_le_left (1 : ℝ) a, abs_nonneg (a - b)])
        (by linarith [min_le_right (1 : ℝ) a, le_abs_self (a - b)])
    have h2 : max (0 : ℝ) (min (1 : ℝ) a) ≤ max (0 : ℝ) (min (1 : ℝ) b) + |a - b| :=
      max_le (by linarith [le_max_left (0 : ℝ) (min (1 : ℝ) b), abs_nonneg (a - b)])
        (h1.trans (add_le_add_left (le_max_right (0 : ℝ) (min (1 : ℝ) b)) _))
    linarith
  exact abs_le.2 ⟨by linarith [hle y x, abs_sub_comm x y], hle x y⟩

private lemma abs_min_sub_min_le (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have hle : ∀ x₁ y₁ x₂ y₂ : ℝ,
      min x₁ y₁ - min x₂ y₂ ≤ max |x₁ - x₂| |y₁ - y₂| := fun x₁ y₁ x₂ y₂ ↦ by
    have hx : x₁ ≤ x₂ + max |x₁ - x₂| |y₁ - y₂| := by
      linarith [le_abs_self (x₁ - x₂), le_max_left |x₁ - x₂| |y₁ - y₂|]
    have hy : y₁ ≤ y₂ + max |x₁ - x₂| |y₁ - y₂| := by
      linarith [le_abs_self (y₁ - y₂), le_max_right |x₁ - x₂| |y₁ - y₂|]
    have hm := min_le_min hx hy
    rw [min_add_add_right] at hm
    linarith
  exact abs_le.2 ⟨by rw [abs_sub_comm a₁ a₂, abs_sub_comm b₁ b₂]; linarith [hle a₂ b₂ a₁ b₁],
    hle a₁ b₁ a₂ b₂⟩

private lemma exists_ball_lipschitzOnWith_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E) :
    ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L φ (Metric.ball x r) := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.continuousAt_iff.1 (hφ.continuous_fderiv one_ne_zero).continuousAt 1 zero_lt_one
  refine ⟨r, hr, ‖fderiv ℝ φ x‖₊ + 1,
    (convex_ball x r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun y _ ↦ (hφ.differentiable_one y).hasFDerivAt.hasFDerivWithinAt) fun y hy ↦ ?_⟩
  have hdist : ‖fderiv ℝ φ y - fderiv ℝ φ x‖ < 1 := by simpa only [dist_eq_norm] using hball hy
  have hnorm : ‖fderiv ℝ φ y‖ ≤ ‖fderiv ℝ φ x‖ + 1 := by
    calc ‖fderiv ℝ φ y‖ = ‖fderiv ℝ φ x + (fderiv ℝ φ y - fderiv ℝ φ x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖fderiv ℝ φ x‖ + ‖fderiv ℝ φ y - fderiv ℝ φ x‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ φ x‖ + 1 := by linarith
  exact_mod_cast hnorm

private lemma exists_ball_lipschitzOnWith_tangentialProj
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) {u : E} (hGu : riemannianOperator ι u ≠ 0) (v : E) :
    ∃ r > 0, (∀ z ∈ Metric.ball u r, riemannianOperator ι z ≠ 0) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fun z ↦ tangentialProj ι z v) (Metric.ball u r) := by
  let G := riemannianOperator ι
  let c : ℝ := ‖G u‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.2 hGu)
  let r : ℝ := c / (‖G‖ + 1)
  have hr_pos : 0 < r := by positivity
  have hG_ball : ∀ z ∈ Metric.ball u r, c ≤ ‖G z‖ ∧ ‖G z‖ ≤ 3 * c := fun z hz ↦ by
    have hzu : ‖z - u‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hdiff : ‖G z - G u‖ < c := calc
      ‖G z - G u‖ = ‖G (z - u)‖ := by rw [map_sub]
      _ ≤ ‖G‖ * ‖z - u‖ := G.le_opNorm _
      _ ≤ ‖G‖ * r := mul_le_mul_of_nonneg_left hzu.le (norm_nonneg G)
      _ < (‖G‖ + 1) * r := mul_lt_mul_of_pos_right (lt_add_one ‖G‖) hr_pos
      _ = c := by dsimp [r]; field_simp
    have h1 : ‖G u‖ - ‖G z‖ ≤ ‖G z - G u‖ := by
      simpa only [norm_sub_rev] using norm_sub_norm_le (G u) (G z)
    have h2 : ‖G z‖ ≤ ‖G u‖ + ‖G z - G u‖ :=
      (congrArg norm (add_sub_cancel (G u) (G z)).symm).le.trans (norm_add_le _ _)
    exact ⟨by dsimp [c] at *; linarith, by dsimp [c] at *; linarith⟩
  let M_G : ℝ := 3 * c
  let L_Q : ℝ := (‖v‖ * ‖G‖ * M_G ^ 2 + ‖v‖ * M_G * (2 * M_G * ‖G‖)) / c ^ 4
  let M_Q : ℝ := (‖v‖ * M_G) / c ^ 2
  let L : ℝ≥0 := ⟨L_Q * M_G + M_Q * ‖G‖, by positivity⟩
  refine ⟨r, hr_pos, fun z hz ↦ norm_pos_iff.1 (hc_pos.trans_le (hG_ball z hz).1), L,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  obtain ⟨ha_lb, ha_ub⟩ := hG_ball a ha; obtain ⟨hb_lb, hb_ub⟩ := hG_ball b hb
  let A : E → ℝ := fun z ↦ ⟪v, G z⟫_ℝ
  let B : E → ℝ := fun z ↦ ‖G z‖ ^ 2
  let Q : E → ℝ := fun z ↦ A z / B z
  have hBa_lb : c ^ 2 ≤ B a := sq_le_sq' (by linarith) ha_lb
  have hBb_lb : c ^ 2 ≤ B b := sq_le_sq' (by linarith) hb_lb
  have hBb_ub : B b ≤ M_G ^ 2 := sq_le_sq' (by linarith [norm_nonneg (G b)]) hb_ub
  have hBa_pos : 0 < B a := lt_of_lt_of_le (sq_pos_of_pos hc_pos) hBa_lb
  have hBb_pos : 0 < B b := lt_of_lt_of_le (sq_pos_of_pos hc_pos) hBb_lb
  have hG_lip : ‖G a - G b‖ ≤ ‖G‖ * dist a b := by
    rw [← map_sub, dist_eq_norm]; exact G.le_opNorm (a - b)
  have hA_lip : |A a - A b| ≤ ‖v‖ * ‖G‖ * dist a b := by
    calc |A a - A b| = |⟪v, G a - G b⟫_ℝ| := by dsimp [A]; rw [inner_sub_right]
      _ ≤ ‖v‖ * ‖G a - G b‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖G‖ * dist a b) := mul_le_mul_of_nonneg_left hG_lip (norm_nonneg v)
      _ = ‖v‖ * ‖G‖ * dist a b := by ring
  have hAb_ub : |A b| ≤ ‖v‖ * M_G :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb_ub (norm_nonneg v))
  have hB_lip : |B b - B a| ≤ 2 * M_G * ‖G‖ * dist a b := by
    have hfac : B b - B a = (‖G b‖ + ‖G a‖) * (‖G b‖ - ‖G a‖) := by dsimp [B]; ring
    calc |B b - B a| = (‖G b‖ + ‖G a‖) * |‖G b‖ - ‖G a‖| := by
          rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      _ ≤ (M_G + M_G) * ‖G a - G b‖ := by
          gcongr; rw [abs_sub_comm]; exact abs_norm_sub_norm_le (G a) (G b)
      _ ≤ 2 * M_G * ‖G‖ * dist a b := by nlinarith [norm_nonneg (G a - G b)]
  have hQ_lip : |Q a - Q b| ≤ L_Q * dist a b := by
    have hsplit : Q a - Q b = ((A a - A b) * B b + A b * (B b - B a)) / (B a * B b) := by
      dsimp [Q]; field_simp [hBa_pos.ne', hBb_pos.ne']; ring
    have hden : c ^ 4 ≤ B a * B b := by
      rw [show c ^ 4 = c ^ 2 * c ^ 2 by ring]
      exact mul_le_mul hBa_lb hBb_lb (sq_nonneg c) ((sq_nonneg c).trans hBa_lb)
    rw [hsplit, abs_div, abs_of_pos (mul_pos hBa_pos hBb_pos)]
    calc |(A a - A b) * B b + A b * (B b - B a)| / (B a * B b)
        ≤ (|A a - A b| * B b + |A b| * |B b - B a|) / (B a * B b) := by
            gcongr; exact (abs_add_le _ _).trans_eq (by
              rw [abs_mul, abs_mul, abs_of_pos hBb_pos])
      _ ≤ ((‖v‖ * ‖G‖ * dist a b) * M_G ^ 2 +
            (‖v‖ * M_G) * (2 * M_G * ‖G‖ * dist a b)) / (B a * B b) := by gcongr
      _ ≤ ((‖v‖ * ‖G‖ * dist a b) * M_G ^ 2 +
            (‖v‖ * M_G) * (2 * M_G * ‖G‖ * dist a b)) / c ^ 4 := by gcongr
      _ = L_Q * dist a b := by dsimp [L_Q]; ring
  have hQb_ub : |Q b| ≤ M_Q := by
    dsimp [Q, M_Q]; rw [abs_div, abs_of_pos hBb_pos]
    exact div_le_div₀ (by positivity) hAb_ub (sq_pos_of_pos hc_pos) hBb_lb
  have hproj_diff : tangentialProj ι a v - tangentialProj ι b v =
      -((Q a - Q b) • G a + Q b • (G a - G b)) := by
    simp only [tangentialProj_apply, G, Q, A, B]; rw [sub_smul, smul_sub]; abel
  rw [dist_eq_norm, hproj_diff, norm_neg]
  exact (norm_add_le _ _).trans <| by
    simp only [norm_smul, Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul hQ_lip ha_ub (norm_nonneg _) (by positivity))
      (mul_le_mul hQb_ub hG_lip (norm_nonneg _) (by positivity))).trans_eq (by
        change (L_Q * dist a b) * M_G + M_Q * (‖G‖ * dist a b) = (L_Q * M_G + M_Q * ‖G‖) * dist a b
        ring)

end LocalLipschitzHelpers

/-! ### Locally Lipschitz tangential descent vector fields -/

section DescentVectorField

private lemma exists_finset_support_partition
    {X E ι : Type*} [TopologicalSpace X] [AddCommMonoid E] [Module ℝ E]
    {χ : ι → X → ℝ} (hχ_lf : LocallyFinite (fun i ↦ Function.support (χ i)))
    (hχ_sum : ∀ z, ∑ᶠ i, χ i z = 1) (w : ι → X → E) (z : X) :
    ∃ s : Finset ι,
      Function.support (fun i ↦ χ i z) ⊆ (s : Set ι) ∧
      ∑ i ∈ s, χ i z = 1 ∧
      ∑ᶠ i, χ i z • w i z = ∑ i ∈ s, χ i z • w i z := by
  classical
  obtain ⟨W, hW_nhds, hW_fin⟩ := hχ_lf z
  let s : Finset ι := hW_fin.toFinset
  have hsup_χ : Function.support (fun i ↦ χ i z) ⊆ (s : Set ι) := fun i hi ↦
    (Set.Finite.mem_toFinset hW_fin).2 ⟨z, hi, mem_of_mem_nhds hW_nhds⟩
  exact ⟨s, hsup_χ, by rw [← finsum_eq_sum_of_support_subset _ hsup_χ]; exact hχ_sum z,
    finsum_eq_sum_of_support_subset _ fun i hi ↦ hsup_χ fun h0 ↦ hi (by simp [h0])⟩

private lemma exists_local_tangential_descent_field
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {F₀ : Set E} (hF₀_closed : IsClosed F₀) (hF₀_sub : F₀ ⊆ constraintManifold ι μ)
    {κ : ℝ} (hκ : 0 < κ)
    (hF₀_grad : ∀ u ∈ F₀, 2 * κ ≤ ‖constrainedGrad ι φ u‖) :
    ∃ V₀ : E → E,
      (∀ z : E, ∃ ρ > 0, ∃ L : ℝ≥0, LipschitzOnWith L V₀ (Metric.ball z ρ)) ∧
      (∀ z : E, ‖V₀ z‖ ≤ 1) ∧
      (∀ z : E, ⟪ι z, ι (V₀ z)⟫_ℝ = 0) ∧
      (∀ z : E, fderiv ℝ φ z (V₀ z) ≤ 0) ∧
      (∀ z ∈ F₀, fderiv ℝ φ z (V₀ z) ≤ -κ) := by
  classical
  let v_u : F₀ → E := fun u ↦ -(‖constrainedGrad ι φ u.1‖⁻¹ • constrainedGrad ι φ u.1)
  have hv_u_norm : ∀ u : F₀, ‖v_u u‖ = 1 := fun u ↦ by
    have hg_pos : 0 < ‖constrainedGrad ι φ u.1‖ := lt_of_lt_of_le (by positivity) (hF₀_grad u.1 u.2)
    dsimp [v_u]; rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg_pos),
      inv_mul_cancel₀ hg_pos.ne']
  have hv_u_deriv : ∀ u : F₀, fderiv ℝ φ u.1 (tangentialProj ι u.1 (v_u u)) ≤ -(2 * κ) := fun u ↦ by
    have hg_mem := constrainedGrad_mem_tangentSubspace hμ φ (hF₀_sub u.2)
    rw [tangentialProj_of_mem_tangentSubspace (Submodule.neg_mem _ (Submodule.smul_mem _ _ hg_mem)),
      map_neg, map_smul, smul_eq_mul, ← inner_constrainedGrad_eq_fderiv ι φ hg_mem,
      real_inner_self_eq_norm_sq]
    have hg_pos : 0 < ‖constrainedGrad ι φ u.1‖ := lt_of_lt_of_le (by positivity) (hF₀_grad u.1 u.2)
    rw [show -(‖constrainedGrad ι φ u.1‖⁻¹ * ‖constrainedGrad ι φ u.1‖ ^ 2) =
      -‖constrainedGrad ι φ u.1‖ by field_simp [hg_pos.ne']]
    linarith [hF₀_grad u.1 u.2]
  have hlocal_u : ∀ u : F₀, ∃ r > 0, ∃ L : ℝ≥0,
      (∀ z ∈ Metric.ball u.1 (2 * r), riemannianOperator ι z ≠ 0) ∧
      LipschitzOnWith L (fun z ↦ tangentialProj ι z (v_u u)) (Metric.ball u.1 (2 * r)) ∧
      (∀ z ∈ Metric.ball u.1 (2 * r), fderiv ℝ φ z (tangentialProj ι z (v_u u)) ≤ -κ) := fun u ↦ by
    have hGu := riemannianOperator_ne_zero_of_mem hμ (hF₀_sub u.2)
    obtain ⟨r₁, hr₁, hG_ne, L, hL⟩ := exists_ball_lipschitzOnWith_tangentialProj ι hGu (v_u u)
    have hcont_proj : ContinuousAt (fun z ↦ tangentialProj ι z (v_u u)) u.1 :=
      ((continuousOn_tangentialProj ι).continuousAt
        ((isOpen_ne.preimage (riemannianOperator ι).continuous).mem_nhds hGu)).clm_apply
        continuousAt_const
    have hcont_val : ContinuousAt (fun z ↦ fderiv ℝ φ z (tangentialProj ι z (v_u u))) u.1 :=
      (hφ.continuous_fderiv one_ne_zero).continuousAt.clm_apply hcont_proj
    have hlt : fderiv ℝ φ u.1 (tangentialProj ι u.1 (v_u u)) < -κ := by linarith [hv_u_deriv u]
    obtain ⟨r₂, hr₂, hr₂_ball⟩ :=
      Metric.eventually_nhds_iff_ball.1 (hcont_val.eventually (gt_mem_nhds hlt))
    let r : ℝ := min r₁ r₂ / 2
    have hsub1 : Metric.ball u.1 (2 * r) ⊆ Metric.ball u.1 r₁ :=
      Metric.ball_subset_ball (by dsimp [r]; linarith [min_le_left r₁ r₂])
    have hsub2 : Metric.ball u.1 (2 * r) ⊆ Metric.ball u.1 r₂ :=
      Metric.ball_subset_ball (by dsimp [r]; linarith [min_le_right r₁ r₂])
    exact ⟨r, half_pos (lt_min hr₁ hr₂), L, fun z hz ↦ hG_ne z (hsub1 hz), hL.mono hsub1,
      fun z hz ↦ (hr₂_ball z (hsub2 hz)).le⟩
  choose r_u hr_u_pos L_u hG_ne_u hLip_u hDeriv_u using hlocal_u
  let U : Option F₀ → Set E | some u => Metric.ball u.1 (r_u u) | none => F₀ᶜ
  have hU_open : ∀ i : Option F₀, IsOpen (U i) := fun i ↦ by
    cases i with | none => exact hF₀_closed.isOpen_compl | some _ => exact Metric.isOpen_ball
  have hU_cover : ⋃ i : Option F₀, U i = Set.univ := by
    ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hz : z ∈ F₀
    · exact ⟨some ⟨z, hz⟩, Metric.mem_ball_self (hr_u_pos ⟨z, hz⟩)⟩
    · exact ⟨none, hz⟩
  obtain ⟨χ, hχ_nonneg, hχ_lf, hχ_sub, hχ_sum, hχ_lip⟩ :=
    Metric.exists_locallyLipschitz_partitionOfUnity hU_open hU_cover
  let w : Option F₀ → E → E
    | some u => fun z ↦ if riemannianOperator ι z = 0 then 0 else tangentialProj ι z (v_u u)
    | none => fun _ ↦ 0
  have hχ_le_one : ∀ i z, χ i z ≤ 1 := fun i z ↦ by
    obtain ⟨s, hsup, hsum_s, _⟩ := exists_finset_support_partition hχ_lf hχ_sum w z
    by_cases his : i ∈ s
    · exact (Finset.single_le_sum (fun j _ ↦ hχ_nonneg j z) his).trans_eq hsum_s
    · have hzero : χ i z = 0 := by by_contra hne; exact his (hsup hne)
      rw [hzero]; exact zero_le_one
  have hw_norm : ∀ i z, ‖w i z‖ ≤ 1 := fun i z ↦ by
    cases i with | none => simp [w] | some u =>
      dsimp [w]; split_ifs
      · simp
      · exact (norm_tangentialProj_apply_le ι z (v_u u)).trans (le_of_eq (hv_u_norm u))
  have hw_tan : ∀ i z, ⟪ι z, ι (w i z)⟫_ℝ = 0 := fun i z ↦ by
    cases i with | none => simp [w] | some u =>
      dsimp [w]; split_ifs with hGz
      · simp
      · exact (mem_tangentSubspace_iff ι z _).1 (tangentialProj_mem_tangentSubspace hGz (v_u u))
  have hw_eq_of_mem : ∀ (u : F₀) (z : E), z ∈ Metric.ball u.1 (2 * r_u u) →
      w (some u) z = tangentialProj ι z (v_u u) := fun u z hz ↦ by
    dsimp [w]; split_ifs with hGz
    · exact absurd hGz (hG_ne_u u z hz)
    · rfl
  let V₀ : E → E := fun z ↦ ∑ᶠ i : Option F₀, χ i z • w i z
  refine ⟨V₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨W, hW_nhds, hW_fin⟩ := hχ_lf z
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.1 hW_nhds
    let s : Finset (Option F₀) := hW_fin.toFinset
    have hV₀_eq : ∀ y ∈ Metric.ball z ρ₀, V₀ y = ∑ i ∈ s, χ i y • w i y := fun y hy ↦
      finsum_eq_sum_of_support_subset _ fun i hi ↦
        (Set.Finite.mem_toFinset hW_fin).2 ⟨y, fun h0 ↦ hi (by simp [h0]), hρ₀_sub hy⟩
    have hterm_lip : ∀ i : Option F₀, ∃ ρ_i > 0, ∃ L_i : ℝ≥0,
        LipschitzOnWith L_i (fun y ↦ χ i y • w i y) (Metric.ball z ρ_i) := fun i ↦ by
      obtain ⟨r₁, hr₁_pos, L₁, hL₁⟩ := hχ_lip i z
      by_cases hz_cl : z ∈ closure (Function.support (χ i))
      · cases i with
        | none =>
          exact ⟨1, zero_lt_one, 0, LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ by simp [w]⟩
        | some u =>
          have hdist_zu : dist z u.1 ≤ r_u u := Metric.mem_closedBall.1
            (Metric.closure_ball_subset_closedBall (closure_mono (hχ_sub (some u)) hz_cl))
          let ρ_i : ℝ := min r₁ (r_u u / 2)
          have hball_u : Metric.ball z ρ_i ⊆ Metric.ball u.1 (2 * r_u u) := fun y hy ↦ by
            rw [Metric.mem_ball] at hy ⊢
            linarith [dist_triangle y z u.1, hy.trans_le (min_le_right _ _), hdist_zu, hr_u_pos u]
          have hw_lip : LipschitzOnWith (L_u u) (w (some u)) (Metric.ball z ρ_i) :=
            LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
              rw [hw_eq_of_mem u a (hball_u ha), hw_eq_of_mem u b (hball_u hb)]
              exact (hLip_u u).dist_le_mul a (hball_u ha) b (hball_u hb)
          exact ⟨ρ_i, lt_min hr₁_pos (half_pos (hr_u_pos u)), _, lipschitzOnWith_smul_of_bounded
            (hL₁.mono (Metric.ball_subset_ball (min_le_left _ _))) hw_lip
            (fun y _ ↦ by rw [abs_of_nonneg (hχ_nonneg (some u) y)]; exact hχ_le_one (some u) y)
            (fun y _ ↦ hw_norm (some u) y) zero_le_one zero_le_one⟩
      · obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
          Metric.isOpen_iff.1 isClosed_closure.isOpen_compl z hz_cl
        refine ⟨r₂, hr₂_pos, 0, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
        have ha0 : χ i a = 0 := by by_contra hne; exact hr₂_sub ha (subset_closure hne)
        have hb0 : χ i b = 0 := by by_contra hne; exact hr₂_sub hb (subset_closure hne)
        simp [ha0, hb0]
    choose ρ_i hρ_i_pos L_i hL_i using hterm_lip
    have hρ_def : ∃ ρ_fin > 0, ρ_fin ≤ ρ₀ ∧ ∀ i ∈ s, ρ_fin ≤ ρ_i i := by
      rcases s.eq_empty_or_nonempty with hs_empty | hs_ne
      · exact ⟨ρ₀, hρ₀_pos, le_rfl, fun i hi ↦ by simp [hs_empty] at hi⟩
      · exact ⟨min ρ₀ (s.inf' hs_ne ρ_i),
          lt_min hρ₀_pos ((Finset.lt_inf'_iff hs_ne).2 fun i _ ↦ hρ_i_pos i),
          min_le_left _ _, fun i hi ↦ (min_le_right _ _).trans (Finset.inf'_le ρ_i hi)⟩
    obtain ⟨ρ_fin, hρ_fin_pos, hρ_fin_le₀, hρ_fin_le⟩ := hρ_def
    have hsum_lip := lipschitzOnWith_finset_sum s fun i hi ↦
      (hL_i i).mono (Metric.ball_subset_ball (hρ_fin_le i hi))
    refine ⟨ρ_fin, hρ_fin_pos, ∑ i ∈ s, L_i i, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [hV₀_eq a (Metric.ball_subset_ball hρ_fin_le₀ ha),
      hV₀_eq b (Metric.ball_subset_ball hρ_fin_le₀ hb)]
    exact hsum_lip.dist_le_mul a ha b hb
  · intro z; obtain ⟨s, _, hsum_s, hV₀_sum⟩ := exists_finset_support_partition hχ_lf hχ_sum w z
    rw [show V₀ z = ∑ i ∈ s, χ i z • w i z from hV₀_sum]
    calc ‖∑ i ∈ s, χ i z • w i z‖ ≤ ∑ i ∈ s, ‖χ i z • w i z‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, χ i z * ‖w i z‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg i z)]
      _ ≤ ∑ i ∈ s, χ i z * 1 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hw_norm i z) (hχ_nonneg i z)
      _ = 1 := by simpa using hsum_s
  · intro z; obtain ⟨s, _, _, hV₀_sum⟩ := exists_finset_support_partition hχ_lf hχ_sum w z
    rw [show V₀ z = ∑ i ∈ s, χ i z • w i z from hV₀_sum, map_sum, inner_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, inner_smul_right, hw_tan i z, mul_zero]
  · intro z; obtain ⟨s, _, _, hV₀_sum⟩ := exists_finset_support_partition hχ_lf hχ_sum w z
    rw [show V₀ z = ∑ i ∈ s, χ i z • w i z from hV₀_sum, map_sum]
    refine Finset.sum_nonpos fun i _ ↦ ?_; rw [map_smul, smul_eq_mul]
    by_cases hχ0 : χ i z = 0
    · simp [hχ0]
    · cases i with | none => simp [w] | some u =>
        have hz_ball : z ∈ Metric.ball u.1 (2 * r_u u) :=
          Metric.ball_subset_ball (by linarith [hr_u_pos u]) (hχ_sub (some u) hχ0)
        rw [hw_eq_of_mem u z hz_ball]
        exact mul_nonpos_of_nonneg_of_nonpos (hχ_nonneg (some u) z)
          ((hDeriv_u u z hz_ball).trans (neg_nonpos.2 hκ.le))
  · intro z hz; obtain ⟨s, _, hsum_s, hV₀_sum⟩ := exists_finset_support_partition hχ_lf hχ_sum w z
    rw [show V₀ z = ∑ i ∈ s, χ i z • w i z from hV₀_sum, map_sum]
    have hterm_le : ∀ i ∈ s, fderiv ℝ φ z (χ i z • w i z) ≤ χ i z * (-κ) := fun i _ ↦ by
      rw [map_smul, smul_eq_mul]
      by_cases hχ0 : χ i z = 0
      · simp [hχ0]
      · cases i with
        | none => exact absurd hz (hχ_sub none hχ0)
        | some u =>
          have hz_ball : z ∈ Metric.ball u.1 (2 * r_u u) :=
            Metric.ball_subset_ball (by linarith [hr_u_pos u]) (hχ_sub (some u) hχ0)
          rw [hw_eq_of_mem u z hz_ball]
          exact mul_le_mul_of_nonneg_left (hDeriv_u u z hz_ball) (hχ_nonneg (some u) z)
    exact (Finset.sum_le_sum hterm_le).trans_eq (by rw [← Finset.sum_mul, hsum_s, one_mul])

private lemma exists_cutoff_descent_field
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {S : Set E} (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    {c ε μ₀ : ℝ} (hε : 0 < ε) (hμ₀ : 0 < μ₀)
    (hgrad : ∀ u ∈ (⋃ y ∈ S, Metric.ball y (2 * μ₀)) ∩ constraintManifold ι μ,
      c - 2 * ε ≤ φ u → φ u ≤ c + 2 * ε → 8 * ε / μ₀ ≤ constrainedFDerivNorm ι φ u) :
    ∃ V : E → E,
      (∀ z : E, ∃ ρ > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball z ρ)) ∧
      (∀ z : E, ‖V z‖ ≤ 1) ∧
      (∀ z : E, ⟪ι z, ι (V z)⟫_ℝ = 0) ∧
      (∀ z : E, fderiv ℝ φ z (V z) ≤ 0) ∧
      (∀ z : E, z ∉ ⋃ y ∈ S, Metric.ball y (2 * μ₀) → V z = 0) ∧
      (∀ z : E, φ z ≤ c - 2 * ε → V z = 0) ∧
      (∀ z : E, c + 2 * ε ≤ φ z → V z = 0) ∧
      (∀ z ∈ constraintManifold ι μ, Metric.infDist z S ≤ μ₀ →
        c - ε ≤ φ z → φ z ≤ c + ε → fderiv ℝ φ z (V z) ≤ -(4 * ε / μ₀)) := by
  let F₀ : Set E :=
    {u ∈ constraintManifold ι μ |
      Metric.infDist u S ≤ 3 / 2 * μ₀ ∧ c - 2 * ε ≤ φ u ∧ φ u ≤ c + 2 * ε}
  have hF₀_closed : IsClosed F₀ := (isClosed_constraintManifold ι μ).inter
    ((isClosed_le (Metric.continuous_infDist_pt S) continuous_const).inter
      ((isClosed_le continuous_const hφ.continuous).inter
        (isClosed_le hφ.continuous continuous_const)))
  have hF₀_grad : ∀ u ∈ F₀, 2 * (4 * ε / μ₀) ≤ ‖constrainedGrad ι φ u‖ := by
    rintro u ⟨hu_mem, hu_dist, hu_lo, hu_hi⟩
    obtain ⟨y, hyS, hy_dist⟩ := hS_comp.exists_infDist_eq_dist hS_ne u
    have hu_union : u ∈ (⋃ y ∈ S, Metric.ball y (2 * μ₀)) ∩ constraintManifold ι μ :=
      ⟨Set.mem_biUnion hyS (by rw [Metric.mem_ball, ← hy_dist]; linarith), hu_mem⟩
    rw [norm_constrainedGrad_eq_constrainedFDerivNorm hμ φ hu_mem,
      show 2 * (4 * ε / μ₀) = 8 * ε / μ₀ by ring]
    exact hgrad u hu_union hu_lo hu_hi
  obtain ⟨V₀, hV₀_lip, hV₀_norm, hV₀_tan, hV₀_nonpos, hV₀_F₀⟩ :=
    exists_local_tangential_descent_field ι hμ hφ hF₀_closed (fun _ hu ↦ hu.1)
      (by positivity) hF₀_grad
  let ψ₁ : E → ℝ := fun z ↦ max (0 : ℝ) (min (1 : ℝ) (3 - 2 * Metric.infDist z S / μ₀))
  let ψ₂ : E → ℝ := fun z ↦
    max (0 : ℝ) (min (1 : ℝ) (min ((φ z - (c - 2 * ε)) / ε) (((c + 2 * ε) - φ z) / ε)))
  have hψ₁_range : ∀ z, 0 ≤ ψ₁ z ∧ ψ₁ z ≤ 1 := fun _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ₂_range : ∀ z, 0 ≤ ψ₂ z ∧ ψ₂ z ≤ 1 := fun _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ₁_lip : LipschitzWith ⟨2 / μ₀, by positivity⟩ ψ₁ :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq]
      refine (abs_clamp_sub_clamp_le _ _).trans ?_
      rw [show (3 - 2 * Metric.infDist a S / μ₀) - (3 - 2 * Metric.infDist b S / μ₀) =
        -(2 / μ₀) * (Metric.infDist a S - Metric.infDist b S) by ring,
        abs_mul, abs_neg, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
          (Metric.lipschitz_infDist_pt S).dist_le_mul a b) (by positivity)
  have hψ₂_lip : ∀ z : E, ∃ ρ > 0, ∃ L : ℝ≥0, LipschitzOnWith L ψ₂ (Metric.ball z ρ) := fun z ↦ by
    obtain ⟨ρ, hρ_pos, Lφ, hLφ⟩ := exists_ball_lipschitzOnWith_of_contDiff hφ z
    refine ⟨ρ, hρ_pos, ⟨ε⁻¹, by positivity⟩ * Lφ, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [Real.dist_eq]
    have ha_eq : (φ a - (c - 2 * ε)) / ε - (φ b - (c - 2 * ε)) / ε = ε⁻¹ * (φ a - φ b) := by ring
    have hb_eq : (c + 2 * ε - φ a) / ε - (c + 2 * ε - φ b) / ε = -(ε⁻¹ * (φ a - φ b)) := by ring
    refine (abs_clamp_sub_clamp_le _ _).trans ((abs_min_sub_min_le _ _ _ _).trans ?_)
    rw [ha_eq, hb_eq, abs_neg, max_self, abs_mul, abs_of_pos (inv_pos.2 hε)]
    refine (mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hLφ.dist_le_mul a ha b hb)
      (by positivity)).trans_eq (by
        change ε⁻¹ * ((Lφ : ℝ) * dist a b) = (ε⁻¹ * (Lφ : ℝ)) * dist a b; ring)
  let V : E → E := fun z ↦ (ψ₁ z * ψ₂ z) • V₀ z
  have hV_zero_of_min : ∀ z, min ((φ z - (c - 2 * ε)) / ε) ((c + 2 * ε - φ z) / ε) ≤ 0 →
      V z = 0 := fun z hmin ↦ by
    have hψ₂_zero : ψ₂ z = 0 := by
      dsimp [ψ₂]; rw [min_eq_right (hmin.trans zero_le_one), max_eq_left hmin]
    simp [V, hψ₂_zero]
  refine ⟨V, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨ρ₁, hρ₁_pos, L₁, hL₁⟩ := hV₀_lip z
    obtain ⟨ρ₂, hρ₂_pos, L₂, hL₂⟩ := hψ₂_lip z
    let ρ : ℝ := min ρ₁ ρ₂
    have hψ₁₂_lip : LipschitzOnWith (⟨2 / μ₀, by positivity⟩ * ⟨1, zero_le_one⟩ +
        ⟨1, zero_le_one⟩ * L₂) (fun y ↦ ψ₁ y * ψ₂ y) (Metric.ball z ρ) :=
      lipschitzOnWith_smul_of_bounded
        hψ₁_lip.lipschitzOnWith (hL₂.mono (Metric.ball_subset_ball (min_le_right _ _)))
        (fun y _ ↦ by rw [abs_of_nonneg (hψ₁_range y).1]; exact (hψ₁_range y).2)
        (fun y _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hψ₂_range y).1]; exact (hψ₂_range y).2)
        zero_le_one zero_le_one
    exact ⟨ρ, lt_min hρ₁_pos hρ₂_pos, _, lipschitzOnWith_smul_of_bounded
      hψ₁₂_lip (hL₁.mono (Metric.ball_subset_ball (min_le_left _ _)))
      (fun y _ ↦ by
        rw [abs_of_nonneg (mul_nonneg (hψ₁_range y).1 (hψ₂_range y).1)]
        nlinarith [(hψ₁_range y).1, (hψ₁_range y).2, (hψ₂_range y).1, (hψ₂_range y).2])
      (fun y _ ↦ hV₀_norm y) zero_le_one zero_le_one⟩
  · intro z; dsimp [V]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψ₁_range z).1 (hψ₂_range z).1)]
    have h12 : ψ₁ z * ψ₂ z ≤ 1 := (mul_le_mul (hψ₁_range z).2 (hψ₂_range z).2
      (hψ₂_range z).1 zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul h12 (hV₀_norm z) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro z; dsimp [V]; rw [map_smul, inner_smul_right, hV₀_tan z, mul_zero]
  · intro z; dsimp [V]; rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hψ₁_range z).1 (hψ₂_range z).1) (hV₀_nonpos z)
  · intro z hz_out
    have hdist_ge : 2 * μ₀ ≤ Metric.infDist z S := (Metric.le_infDist hS_ne).2 fun y hyS ↦ by
      by_contra hlt
      exact hz_out (Set.mem_biUnion hyS (by simpa [Metric.mem_ball] using not_le.1 hlt))
    have hle : 3 - 2 * Metric.infDist z S / μ₀ ≤ 0 := by
      have h1 : 4 ≤ 2 * Metric.infDist z S / μ₀ := (le_div_iff₀ hμ₀).2 (by linarith)
      linarith
    have hψ₁_zero : ψ₁ z = 0 := by
      dsimp [ψ₁]; rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
    simp [V, hψ₁_zero]
  · exact fun z hz ↦ hV_zero_of_min z
      ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
  · exact fun z hz ↦ hV_zero_of_min z
      ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
  · intro z hz_mem hz_dist hz_lo hz_hi
    have hle : 1 ≤ 3 - 2 * Metric.infDist z S / μ₀ := by
      have h1 : 2 * Metric.infDist z S / μ₀ ≤ 2 := (div_le_iff₀ hμ₀).2 (by linarith)
      linarith
    have hψ₁_eq : ψ₁ z = 1 := by dsimp [ψ₁]; rw [min_eq_left hle, max_eq_right zero_le_one]
    have hψ₂_eq : ψ₂ z = 1 := by
      dsimp [ψ₂]
      rw [min_eq_left (le_min (by rw [one_le_div hε]; linarith) (by rw [one_le_div hε]; linarith)),
        max_eq_right zero_le_one]
    have hVz : V z = V₀ z := by simp [V, hψ₁_eq, hψ₂_eq]
    rw [hVz]; exact hV₀_F₀ z ⟨hz_mem, by linarith, by linarith, by linarith⟩

end DescentVectorField

/-! ### Quantitative and parametric deformation theorems -/

section QuantitativeDeformation

/-- Quantitative deformation lemma on the constraint manifold $S_\mu$: given a nonempty compact
subset $S \subseteq S_\mu$ and constants $c \in \mathbb{R}$, $\varepsilon, \mu_0 > 0$ such that
$\|\phi'|_{S_\mu}(u)\| \ge 8\varepsilon / \mu_0$ for all
$u \in (\bigcup_{y \in S} B(y, 2\mu_0)) \cap S_\mu$ with
$c - 2\varepsilon \le \phi(u) \le c + 2\varepsilon$, there exists a continuous map
$\eta : E \to E$ preserving $S_\mu$, fixing $E \setminus \bigcup_{y \in S} B(y, 2\mu_0)$,
$\{\phi \le c - 2\varepsilon\}$, and $\{\phi \ge c + 2\varepsilon\}$, displacing every point by at
most $\mu_0$, decreasing $\phi$ everywhere, and satisfying $\phi(\eta(u)) \le c - \varepsilon$ on
$S \cap \{\phi \le c + \varepsilon\}$. -/
theorem exists_quantitative_deformation_constraintManifold
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {S : Set E} (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    (hS_sub : S ⊆ constraintManifold ι μ)
    {c ε μ₀ : ℝ} (hε : 0 < ε) (hμ₀ : 0 < μ₀)
    (hgrad : ∀ u ∈ (⋃ y ∈ S, Metric.ball y (2 * μ₀)) ∩ constraintManifold ι μ,
      c - 2 * ε ≤ φ u → φ u ≤ c + 2 * ε → 8 * ε / μ₀ ≤ constrainedFDerivNorm ι φ u) :
    ∃ η : E → E,
      Continuous η ∧
      (∀ u ∈ constraintManifold ι μ, η u ∈ constraintManifold ι μ) ∧
      (∀ u, u ∉ ⋃ y ∈ S, Metric.ball y (2 * μ₀) → η u = u) ∧
      (∀ u, φ u ≤ c - 2 * ε → η u = u) ∧
      (∀ u, c + 2 * ε ≤ φ u → η u = u) ∧
      (∀ u, ‖η u - u‖ ≤ μ₀) ∧
      (∀ u, φ (η u) ≤ φ u) ∧
      (∀ u ∈ S, φ u ≤ c + ε → φ (η u) ≤ c - ε) := by
  obtain ⟨V, hV_lip, hV_norm, hV_tan, hV_nonpos, hV_out, hV_lo, hV_hi, hV_good⟩ :=
    exists_cutoff_descent_field ι hμ hφ hS_ne hS_comp hε hμ₀ hgrad
  have hV_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖V z‖ ≤ M := ⟨1, zero_le_one, hV_norm⟩
  have hnorm_sq_eq : (fun z : E ↦ ‖ι z‖ ^ 2) = fun z ↦ ⟪ι z, ι z⟫_ℝ :=
    funext fun z ↦ (real_inner_self_eq_norm_sq (ι z)).symm
  have hnorm_diff : Differentiable ℝ (fun z : E ↦ ‖ι z‖ ^ 2) := by
    rw [hnorm_sq_eq]; exact ι.differentiable.inner ℝ ι.differentiable
  have hnorm_deriv : ∀ y, fderiv ℝ (fun z : E ↦ ‖ι z‖ ^ 2) y (V y) = 0 := fun y ↦ by
    rw [hnorm_sq_eq, fderiv_inner_apply ℝ ι.differentiableAt ι.differentiableAt, ι.fderiv,
      hV_tan y, real_inner_comm, hV_tan y, zero_add]
  let Φ := ODE.boundedLipschitzFlow V hV_lip hV_bdd
  refine ⟨fun u ↦ Φ u μ₀,
    (ODE.continuous_boundedLipschitzFlow V hV_lip hV_bdd).comp
      (continuous_id.prodMk continuous_const),
    fun u hu ↦ ?_,
    fun u hu ↦ ODE.boundedLipschitzFlow_eq_self_of_zero V hV_lip hV_bdd (hV_out u hu) μ₀,
    fun u hu ↦ ODE.boundedLipschitzFlow_eq_self_of_zero V hV_lip hV_bdd (hV_lo u hu) μ₀,
    fun u hu ↦ ODE.boundedLipschitzFlow_eq_self_of_zero V hV_lip hV_bdd (hV_hi u hu) μ₀,
    fun u ↦ ?_, fun u ↦ ?_, fun u huS hu_le ↦ ?_⟩
  · rw [mem_constraintManifold_iff] at hu ⊢
    rw [ODE.boundedLipschitzFlow_invariant_of_deriv_zero V hV_lip hV_bdd
      hnorm_diff hnorm_deriv u μ₀]; exact hu
  · calc ‖Φ u μ₀ - u‖ = ‖Φ u μ₀ - Φ u 0‖ := by dsimp [Φ]; rw [ODE.boundedLipschitzFlow_zero]
      _ ≤ 1 * |μ₀ - 0| := ODE.norm_boundedLipschitzFlow_sub_le V hV_lip hV_bdd hV_norm u 0 μ₀
      _ = μ₀ := by rw [sub_zero, abs_of_pos hμ₀, one_mul]
  · simpa only [ODE.boundedLipschitzFlow_zero] using
      ODE.boundedLipschitzFlow_le_of_deriv_nonpos V hV_lip hV_bdd hφ.differentiable_one
        hV_nonpos u hμ₀.le
  · by_contra hgt; push Not at hgt
    let g : ℝ → ℝ := fun t ↦ φ (Φ u t) + (4 * ε / μ₀) * t
    have hg_deriv : ∀ t ∈ Set.Icc 0 μ₀,
        HasDerivWithinAt g (fderiv ℝ φ (Φ u t) (V (Φ u t)) + 4 * ε / μ₀)
          (Set.Icc 0 μ₀) t := fun t _ ↦
      (((hφ.differentiable_one (Φ u t)).hasFDerivAt.comp_hasDerivAt t
        (ODE.hasDerivAt_boundedLipschitzFlow V hV_lip hV_bdd u t)).add
          (by simpa only [mul_one] using
            (hasDerivAt_id' t).const_mul (4 * ε / μ₀))).hasDerivWithinAt
    have hg_nonpos : ∀ t ∈ Set.Icc 0 μ₀, fderiv ℝ φ (Φ u t) (V (Φ u t)) + 4 * ε / μ₀ ≤ 0 := by
      intro t ht
      have hΦ_mem : Φ u t ∈ constraintManifold ι μ := by
        rw [mem_constraintManifold_iff, ODE.boundedLipschitzFlow_invariant_of_deriv_zero
          V hV_lip hV_bdd hnorm_diff hnorm_deriv u t]
        exact (mem_constraintManifold_iff ι μ u).1 (hS_sub huS)
      have hΦ_dist : Metric.infDist (Φ u t) S ≤ μ₀ := by
        refine (Metric.infDist_le_dist_of_mem huS).trans ?_; rw [dist_eq_norm]
        calc ‖Φ u t - u‖ = ‖Φ u t - Φ u 0‖ := by dsimp [Φ]; rw [ODE.boundedLipschitzFlow_zero]
          _ ≤ 1 * |t - 0| := ODE.norm_boundedLipschitzFlow_sub_le V hV_lip hV_bdd hV_norm u 0 t
          _ ≤ μ₀ := by rw [sub_zero, abs_of_nonneg ht.1, one_mul]; exact ht.2
      have hΦ_lo : c - ε ≤ φ (Φ u t) := by
        linarith [ODE.boundedLipschitzFlow_le_of_deriv_nonpos V hV_lip hV_bdd
          hφ.differentiable_one hV_nonpos u ht.2]
      have hΦ_hi : φ (Φ u t) ≤ c + ε := by
        have hanti := ODE.boundedLipschitzFlow_le_of_deriv_nonpos V hV_lip hV_bdd
          hφ.differentiable_one hV_nonpos u ht.1
        rw [ODE.boundedLipschitzFlow_zero] at hanti; linarith
      linarith [hV_good (Φ u t) hΦ_mem hΦ_dist hΦ_lo hΦ_hi]
    have hg_anti : AntitoneOn g (Set.Icc 0 μ₀) := antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_Icc 0 μ₀) (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hg_nonpos t (interior_subset ht))
    have hdrop : g μ₀ ≤ g 0 := hg_anti ⟨le_rfl, hμ₀.le⟩ ⟨hμ₀.le, le_rfl⟩ hμ₀.le
    dsimp [g, Φ] at hdrop
    rw [ODE.boundedLipschitzFlow_zero, mul_zero, add_zero, div_mul_cancel₀ _ hμ₀.ne'] at hdrop
    linarith

/-- Parametric deformation existence for a continuous map $f : D \to S_\mu$ defined on a closed
subset $D \subseteq X$: if $\phi(f(x)) \le \tilde{c} + \tilde{\varepsilon}$ on a compact subset
$K_3 \subseteq D$ and $\|\phi'|_{S_\mu}(u)\| \ge 8\tilde{\varepsilon}/\tilde{\mu}$ on every
$B(f(x), 2\tilde{\mu}) \cap S_\mu \cap \phi^{-1}([\tilde{c} - 2\tilde{\varepsilon}, \tilde{c} +
2\tilde{\varepsilon}])$ for $x \in K_3$, then there exists a continuous map $\hat{f} : D \to S_\mu$
equal to $f$ where $\phi(f(x)) \le \tilde{c} - 2\tilde{\varepsilon}$,
$\phi(f(x)) \ge \tilde{c} + 2\tilde{\varepsilon}$, or $f(x)$ lies outside the
$2\tilde{\mu}$-neighborhood of $f(K_3)$, displacing points by at most $\tilde{\mu}$, decreasing
$\phi$ everywhere on $D$, and satisfying $\phi(\hat{f}(x)) \le \tilde{c} - \tilde{\varepsilon}$ on
$K_3$. -/
theorem exists_parametric_deformation
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {X : Type*} [TopologicalSpace X] {D K₃ : Set X}
    (hD : IsClosed D) (hK₃_sub : K₃ ⊆ D) (hK₃ : IsCompact K₃)
    {f : D → E} (hf_cont : Continuous f) (hf_mem : ∀ x : D, f x ∈ constraintManifold ι μ)
    {c_tilde ε_tilde μ_tilde : ℝ} (hε : 0 < ε_tilde) (hμ_tilde : 0 < μ_tilde)
    (hK₃_val : ∀ x : D, x.1 ∈ K₃ → φ (f x) ≤ c_tilde + ε_tilde)
    (hgrad : ∀ x : D, x.1 ∈ K₃ →
      ∀ u ∈ Metric.ball (f x) (2 * μ_tilde) ∩ constraintManifold ι μ,
        c_tilde - 2 * ε_tilde ≤ φ u → φ u ≤ c_tilde + 2 * ε_tilde →
        8 * ε_tilde / μ_tilde ≤ constrainedFDerivNorm ι φ u) :
    ∃ f_hat : D → E,
      Continuous f_hat ∧
      (∀ x : D, f_hat x ∈ constraintManifold ι μ) ∧
      (∀ x : D, φ (f x) ≤ c_tilde - 2 * ε_tilde → f_hat x = f x) ∧
      (∀ x : D, c_tilde + 2 * ε_tilde ≤ φ (f x) → f_hat x = f x) ∧
      (∀ x : D, (∀ y : D, y.1 ∈ K₃ → 2 * μ_tilde ≤ dist (f x) (f y)) → f_hat x = f x) ∧
      (∀ x : D, ‖f_hat x - f x‖ ≤ μ_tilde) ∧
      (∀ x : D, φ (f_hat x) ≤ φ (f x)) ∧
      (∀ x : D, x.1 ∈ K₃ → φ (f_hat x) ≤ c_tilde - ε_tilde) := by
  by_cases hK₃_empty : K₃ = ∅
  · refine ⟨f, hf_cont, hf_mem, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun x ↦ by simp [hμ_tilde.le], fun _ ↦ le_rfl, fun x hx ↦ by simp [hK₃_empty] at hx⟩
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hK₃_empty
    let S : Set E := f '' (Subtype.val ⁻¹' K₃)
    have hS_ne : S.Nonempty := ⟨f ⟨x₀, hK₃_sub hx₀⟩, ⟨x₀, hK₃_sub hx₀⟩, hx₀, rfl⟩
    have hS_comp : IsCompact S :=
      (hD.isClosedEmbedding_subtypeVal.isCompact_preimage hK₃).image hf_cont
    have hS_grad : ∀ u ∈ (⋃ y ∈ S, Metric.ball y (2 * μ_tilde)) ∩ constraintManifold ι μ,
        c_tilde - 2 * ε_tilde ≤ φ u → φ u ≤ c_tilde + 2 * ε_tilde →
        8 * ε_tilde / μ_tilde ≤ constrainedFDerivNorm ι φ u := by
      rintro u ⟨hu_union, hu_mem⟩ hc_lo hc_hi
      obtain ⟨_, ⟨x, hx, rfl⟩, huy⟩ := Set.mem_iUnion₂.1 hu_union
      exact hgrad x hx u ⟨huy, hu_mem⟩ hc_lo hc_hi
    obtain ⟨η, hη_cont, hη_mem, hη_out, hη_lo, hη_hi, hη_disp, hη_decr, hη_drop⟩ :=
      exists_quantitative_deformation_constraintManifold ι hμ hφ hS_ne hS_comp
        (by rintro _ ⟨x, _, rfl⟩; exact hf_mem x) hε hμ_tilde hS_grad
    refine ⟨fun x ↦ η (f x), hη_cont.comp hf_cont, fun x ↦ hη_mem (f x) (hf_mem x),
      fun x hx ↦ hη_lo (f x) hx, fun x hx ↦ hη_hi (f x) hx, fun x hx ↦ ?_,
      fun x ↦ hη_disp (f x), fun x ↦ hη_decr (f x),
      fun x hx ↦ hη_drop (f x) ⟨x, hx, rfl⟩ (hK₃_val x hx)⟩
    refine hη_out (f x) fun hmem ↦ ?_
    obtain ⟨_, ⟨y, hy, rfl⟩, hball⟩ := Set.mem_iUnion₂.1 hmem
    rw [Metric.mem_ball] at hball; linarith [hx y hy]

/-- Canonical parametric deformation map $\hat{f} : D \to S_\mu$ associated with a continuous map
$f : D \to S_\mu$ on a closed domain $D$ and compact subset $K_3 \subseteq D$. -/
noncomputable def parametricDeformation
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {X : Type*} [TopologicalSpace X] {D K₃ : Set X}
    (hD : IsClosed D) (hK₃_sub : K₃ ⊆ D) (hK₃ : IsCompact K₃)
    {f : D → E} (hf_cont : Continuous f) (hf_mem : ∀ x : D, f x ∈ constraintManifold ι μ)
    {c_tilde ε_tilde μ_tilde : ℝ} (hε : 0 < ε_tilde) (hμ_tilde : 0 < μ_tilde)
    (hK₃_val : ∀ x : D, x.1 ∈ K₃ → φ (f x) ≤ c_tilde + ε_tilde)
    (hgrad : ∀ x : D, x.1 ∈ K₃ →
      ∀ u ∈ Metric.ball (f x) (2 * μ_tilde) ∩ constraintManifold ι μ,
        c_tilde - 2 * ε_tilde ≤ φ u → φ u ≤ c_tilde + 2 * ε_tilde →
        8 * ε_tilde / μ_tilde ≤ constrainedFDerivNorm ι φ u) : D → E :=
  (exists_parametric_deformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde
    hK₃_val hgrad).choose

section ParametricAPI

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : E →L[ℝ] H} {μ : ℝ} {hμ : 0 < μ} {φ : E → ℝ} {hφ : ContDiff ℝ 1 φ}
  {X : Type*} [TopologicalSpace X] {D K₃ : Set X}
  {hD : IsClosed D} {hK₃_sub : K₃ ⊆ D} {hK₃ : IsCompact K₃}
  {f : D → E} {hf_cont : Continuous f} {hf_mem : ∀ x : D, f x ∈ constraintManifold ι μ}
  {c_tilde ε_tilde μ_tilde : ℝ} {hε : 0 < ε_tilde} {hμ_tilde : 0 < μ_tilde}
  {hK₃_val : ∀ x : D, x.1 ∈ K₃ → φ (f x) ≤ c_tilde + ε_tilde}
  {hgrad : ∀ x : D, x.1 ∈ K₃ →
    ∀ u ∈ Metric.ball (f x) (2 * μ_tilde) ∩ constraintManifold ι μ,
      c_tilde - 2 * ε_tilde ≤ φ u → φ u ≤ c_tilde + 2 * ε_tilde →
      8 * ε_tilde / μ_tilde ≤ constrainedFDerivNorm ι φ u}

/-- Definitional equality expanding `ConstrainedVariational.parametricDeformation`. -/
theorem parametricDeformation_def :
    parametricDeformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde hK₃_val hgrad =
      (exists_parametric_deformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde
        hK₃_val hgrad).choose := rfl

/-- Full specification of `ConstrainedVariational.parametricDeformation`. -/
theorem parametricDeformation_spec :
    let f_hat :=
      parametricDeformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde hK₃_val hgrad
    Continuous f_hat ∧
    (∀ x : D, f_hat x ∈ constraintManifold ι μ) ∧
    (∀ x : D, φ (f x) ≤ c_tilde - 2 * ε_tilde → f_hat x = f x) ∧
    (∀ x : D, c_tilde + 2 * ε_tilde ≤ φ (f x) → f_hat x = f x) ∧
    (∀ x : D, (∀ y : D, y.1 ∈ K₃ → 2 * μ_tilde ≤ dist (f x) (f y)) → f_hat x = f x) ∧
    (∀ x : D, ‖f_hat x - f x‖ ≤ μ_tilde) ∧
    (∀ x : D, φ (f_hat x) ≤ φ (f x)) ∧
    (∀ x : D, x.1 ∈ K₃ → φ (f_hat x) ≤ c_tilde - ε_tilde) :=
  (exists_parametric_deformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde
    hK₃_val hgrad).choose_spec

/-- Continuity of `ConstrainedVariational.parametricDeformation`. -/
theorem continuous_parametricDeformation : Continuous
    (parametricDeformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde hK₃_val hgrad) :=
  parametricDeformation_spec.1

/-- `ConstrainedVariational.parametricDeformation` preserves `constraintManifold ι μ`. -/
theorem parametricDeformation_mem_constraintManifold (x : D) :
    parametricDeformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde hK₃_val hgrad x ∈
      constraintManifold ι μ := parametricDeformation_spec.2.1 x

/-- Fixation on $\{\phi \circ f \le \tilde{c} - 2\tilde{\varepsilon}\}$. -/
theorem parametricDeformation_eq_self_of_le {x : D} (hx : φ (f x) ≤ c_tilde - 2 * ε_tilde) :
    parametricDeformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde hK₃_val hgrad x = f x :=
  parametricDeformation_spec.2.2.1 x hx

/-- Fixation on $\{\phi \circ f \ge \tilde{c} + 2\tilde{\varepsilon}\}$. -/
theorem parametricDeformation_eq_self_of_ge {x : D} (hx : c_tilde + 2 * ε_tilde ≤ φ (f x)) :
    parametricDeformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde hK₃_val hgrad x = f x :=
  parametricDeformation_spec.2.2.2.1 x hx

/-- Fixation off the $2\tilde{\mu}$-neighborhood of $f(K_3)$. -/
theorem parametricDeformation_eq_self_of_dist {x : D}
    (hx : ∀ y : D, y.1 ∈ K₃ → 2 * μ_tilde ≤ dist (f x) (f y)) :
    parametricDeformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde hK₃_val hgrad x = f x :=
  parametricDeformation_spec.2.2.2.2.1 x hx

/-- Uniform displacement bound `‖f_hat x - f x‖ ≤ μ_tilde`. -/
theorem norm_parametricDeformation_sub_le (x : D) :
    ‖parametricDeformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde hK₃_val hgrad x -
      f x‖ ≤ μ_tilde := parametricDeformation_spec.2.2.2.2.2.1 x

/-- Monotone energy decrease `φ (f_hat x) ≤ φ (f x)`. -/
theorem phi_parametricDeformation_le (x : D) :
    φ (parametricDeformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde hK₃_val hgrad x) ≤
      φ (f x) := parametricDeformation_spec.2.2.2.2.2.2.1 x

/-- Sublevel descent `φ (f_hat x) ≤ c_tilde - ε_tilde` on $K_3$. -/
theorem phi_parametricDeformation_le_of_mem {x : D} (hx : x.1 ∈ K₃) :
    φ (parametricDeformation ι hμ hφ hD hK₃_sub hK₃ hf_cont hf_mem hε hμ_tilde hK₃_val hgrad x) ≤
      c_tilde - ε_tilde := parametricDeformation_spec.2.2.2.2.2.2.2 x hx

end ParametricAPI

end QuantitativeDeformation

/-! ### Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanWitness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with $\iota = \mathrm{id}$, unit
circle $S_1$, linear functional $\phi(x) = x_0$, and compact arc $D = K_3 \subseteq \mathbb{R}^1$:
verifies all hypotheses and conclusions of both
`ConstrainedVariational.exists_quantitative_deformation_constraintManifold` (including fixation of
the antipodal point $-e_1$ outside the $2\mu_0$-neighborhood) and
`ConstrainedVariational.parametricDeformation`. -/
theorem exists_euclideanSpace_fin_two_deformation_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let ι : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let φ : E → ℝ := fun x ↦ x 0
    let e₀ : E := EuclideanSpace.single 0 1
    let e₁ : E := EuclideanSpace.single 1 1
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {t | |t 0| ≤ 1 / 256}
    let f : D → E := fun t ↦ (t.1 0) • e₀ + Real.sqrt (1 - (t.1 0) ^ 2) • e₁
    (∃ η : E → E,
      Continuous η ∧
      (∀ u ∈ constraintManifold ι 1, η u ∈ constraintManifold ι 1) ∧
      η (-e₁) = -e₁ ∧
      ‖η e₁ - e₁‖ ≤ 1 / 8 ∧
      φ (η e₁) ≤ -(1 / 128)) ∧
    (∃ f_hat : D → E,
      Continuous f_hat ∧
      (∀ t : D, f_hat t ∈ constraintManifold ι 1) ∧
      (∀ t : D, ‖f_hat t - f t‖ ≤ 1 / 8) ∧
      (∀ t : D, φ (f_hat t) ≤ -(1 / 128))) := by
  intro E ι φ e₀ e₁ D f
  let p₀ : E →L[ℝ] ℝ :=
    { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0 }
  have hφ_c1 : ContDiff ℝ 1 φ := p₀.contDiff
  have hp₀_fderiv : ∀ u : E, fderiv ℝ φ u = p₀ := fun _ ↦ p₀.hasFDerivAt.fderiv
  have he₀ : e₀ 0 = 1 ∧ e₀ 1 = 0 := by simp [e₀]
  have he₁ : e₁ 0 = 0 ∧ e₁ 1 = 1 := by simp [e₁]
  have hinner_eval : ∀ v w : E, ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := fun v w ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have hnorm_sq_eval : ∀ v : E, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hcomb : ∀ (a b : ℝ), (a • e₀ + b • e₁) 0 = a ∧ (a • e₀ + b • e₁) 1 = b := fun a b ↦ by
    change a * e₀ 0 + b * e₁ 0 = a ∧ a * e₀ 1 + b * e₁ 1 = b
    rw [he₀.1, he₀.2, he₁.1, he₁.2]; constructor <;> ring
  have hgrad_lb : ∀ u ∈ constraintManifold ι 1, 1 / 2 ≤ u 1 →
      1 / 2 ≤ constrainedFDerivNorm ι φ u := fun u hu hu1 ↦ by
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      rw [← hnorm_sq_eval u]; simpa [mem_constraintManifold_iff, ι] using hu
    let v : E := (-u 1) • e₀ + (u 0) • e₁
    have hv0 : v 0 = -u 1 := (hcomb (-u 1) (u 0)).1
    have hv1 : v 1 = u 0 := (hcomb (-u 1) (u 0)).2
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hnorm_sq_eval, hv0, hv1]; linarith
      nlinarith [norm_nonneg v]
    have hv_tan : v ∈ tangentSubspace ι u := by
      rw [mem_tangentSubspace_iff]
      simp only [ι, ContinuousLinearMap.id_apply, hinner_eval, hv0, hv1]; ring
    rw [constrainedFDerivNorm_def]
    calc 1 / 2 ≤ |-u 1| := by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hu1
      _ = ‖((fderiv ℝ φ u).comp (tangentSubspace ι u).subtypeL) ⟨v, hv_tan⟩‖ := by
          change _ = |fderiv ℝ φ u v|; rw [hp₀_fderiv, show p₀ v = v 0 from rfl, hv0]
      _ ≤ ‖(fderiv ℝ φ u).comp (tangentSubspace ι u).subtypeL‖ *
            ‖(⟨v, hv_tan⟩ : tangentSubspace ι u)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖(fderiv ℝ φ u).comp (tangentSubspace ι u).subtypeL‖ := by
          change _ * ‖v‖ = _; rw [hv_norm, mul_one]
  have he₁_mem : e₁ ∈ constraintManifold ι 1 := by
    rw [mem_constraintManifold_iff]; simp [ι, hnorm_sq_eval, he₁.1, he₁.2]
  have hcoord_le : ∀ (u w : E), |u 1 - w 1| ≤ ‖u - w‖ := fun u w ↦ by
    simpa only [Real.norm_eq_abs] using
      show ‖u 1 - w 1‖ ≤ ‖u - w‖ from PiLp.norm_apply_le (u - w) 1
  have hball_lb : ∀ w : E, 7 / 8 ≤ w 1 →
      ∀ u ∈ Metric.ball w (2 * (1 / 8)) ∩ constraintManifold ι 1,
        8 * (1 / 128) / (1 / 8) ≤ constrainedFDerivNorm ι φ u := by
    rintro w hw1 u ⟨hu_ball, hu_mem⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu_ball
    rw [show (8 * (1 / 128) / (1 / 8) : ℝ) = 1 / 2 by norm_num]
    exact hgrad_lb u hu_mem (by linarith [(abs_le.1 ((hcoord_le u w).trans hu_ball.le)).1])
  obtain ⟨η, hη_cont, hη_mem, hη_out, _, _, hη_disp, _, hη_drop⟩ :=
    exists_quantitative_deformation_constraintManifold ι zero_lt_one hφ_c1
      (Set.singleton_nonempty e₁) isCompact_singleton (Set.singleton_subset_iff.2 he₁_mem)
      (c := 0) (ε := 1 / 128) (μ₀ := 1 / 8) (by norm_num) (by norm_num)
      fun u ⟨hu_ball, hu_mem⟩ _ _ ↦ by
        obtain ⟨y, hy, huy⟩ := Set.mem_iUnion₂.1 hu_ball
        rw [Set.mem_singleton_iff] at hy; subst hy
        exact hball_lb e₁ (by linarith [he₁.2]) u ⟨huy, hu_mem⟩
  have hanti_out : (-e₁ : E) ∉ ⋃ y ∈ ({e₁} : Set E), Metric.ball y (2 * (1 / 8)) := fun hmem ↦ by
    obtain ⟨y, hy, hball⟩ := Set.mem_iUnion₂.1 hmem
    rw [Set.mem_singleton_iff] at hy; subst hy
    rw [Metric.mem_ball, dist_eq_norm, show (-e₁ : E) - e₁ = (-2 : ℝ) • e₁ by module,
      norm_smul, Real.norm_eq_abs] at hball
    have he₁_norm : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by rw [hnorm_sq_eval, he₁.1, he₁.2]; norm_num
      nlinarith [norm_nonneg e₁]
    rw [he₁_norm] at hball; norm_num at hball
  have hD_closed : IsClosed D := isClosed_le
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).abs continuous_const
  have hD_comp : IsCompact D := (isCompact_closedBall _ (1 / 256)).of_isClosed_subset hD_closed
    fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using show |t 0| ≤ 1 / 256 from ht
  have hf_cont : Continuous f := by
    have h0 : Continuous (fun t : D ↦ t.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val
    exact (h0.smul continuous_const).add
      (((continuous_const.sub (h0.pow 2)).sqrt).smul continuous_const)
  have hf_mem : ∀ t : D, f t ∈ constraintManifold ι 1 := fun t ↦ by
    rw [mem_constraintManifold_iff]
    obtain ⟨h0, h1⟩ := hcomb (t.1 0) (Real.sqrt (1 - (t.1 0) ^ 2))
    have hsq : 0 ≤ 1 - (t.1 0) ^ 2 := by nlinarith [abs_le.1 (show |t.1 0| ≤ 1 / 256 from t.2)]
    simp only [ι, ContinuousLinearMap.id_apply, hnorm_sq_eval, f, h0, h1, Real.sq_sqrt hsq]; ring
  have hD_val : ∀ t : D, t.1 ∈ D → φ (f t) ≤ 0 + 1 / 128 := fun t ht ↦ by
    change f t 0 ≤ 0 + 1 / 128
    rw [show f t 0 = t.1 0 from (hcomb (t.1 0) (Real.sqrt (1 - (t.1 0) ^ 2))).1]
    linarith [(abs_le.1 (show |t.1 0| ≤ 1 / 256 from ht)).2]
  have hD_grad : ∀ t : D, t.1 ∈ D →
      ∀ u ∈ Metric.ball (f t) (2 * (1 / 8)) ∩ constraintManifold ι 1,
        0 - 2 * (1 / 128) ≤ φ u → φ u ≤ 0 + 2 * (1 / 128) →
        8 * (1 / 128) / (1 / 8) ≤ constrainedFDerivNorm ι φ u := fun t ht u hu _ _ ↦ by
    refine hball_lb (f t) ?_ u hu
    rw [show f t 1 = Real.sqrt (1 - (t.1 0) ^ 2) from
      (hcomb (t.1 0) (Real.sqrt (1 - (t.1 0) ^ 2))).2]
    exact Real.le_sqrt_of_sq_le (by nlinarith [abs_le.1 (show |t.1 0| ≤ 1 / 256 from ht)])
  refine ⟨⟨η, hη_cont, hη_mem, hη_out (-e₁) hanti_out, hη_disp e₁,
      by simpa using hη_drop e₁ rfl (by simp [φ, he₁.1])⟩,
    ⟨parametricDeformation ι zero_lt_one hφ_c1 hD_closed Subset.rfl hD_comp hf_cont hf_mem
      (c_tilde := 0) (ε_tilde := 1 / 128) (μ_tilde := 1 / 8) (by norm_num) (by norm_num)
      hD_val hD_grad,
      continuous_parametricDeformation, parametricDeformation_mem_constraintManifold,
      norm_parametricDeformation_sub_le,
      fun t ↦ (phi_parametricDeformation_le_of_mem t.2).trans (by norm_num)⟩⟩

end EuclideanWitness

end ConstrainedVariational
