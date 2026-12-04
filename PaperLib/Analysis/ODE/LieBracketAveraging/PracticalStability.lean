module

public import PaperLib.Analysis.ODE.LieBracketAveraging.FiniteHorizon
public import TauCeti.Analysis.Normed.Operator.Exponential

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Solutions and Infinite-Horizon Practical Exponential Stability

Global existence and uniqueness for bounded $C^1$ nonautonomous differential equations and
infinite-horizon $\mathcal{O}(\sqrt{\varepsilon})$ practical exponential stability for driftless
Lie-bracket averaging systems on real Banach spaces:

1. **Global existence and uniqueness via space-time suspension**:
   `PaperLib.ODE.existsUnique_globalSolution_nonautonomous` establishes existence and uniqueness of
   global trajectories on $\mathbb{R}$ through arbitrary $(t_0, x_0) \in \mathbb{R} \times E$ for
   any $C^1$ vector field $F \colon \mathbb{R} \times E \to E$ that is uniformly bounded in norm
   across $\mathbb{R} \times E$, together with $C^1$ regularity of any solution
   (`PaperLib.ODE.contDiff_one_of_hasDerivAt_nonautonomous`).
2. **Variation-of-constants identity and practical exponential stability**:
   `PaperLib.ODE.homLieBracket_infiniteHorizon_practicalExp` upgrades finite-horizon
   $\mathcal{O}(\sqrt{\varepsilon})$ tracking to uniform infinite-horizon tracking and practical
   exponential stability on $[0, \infty)$ whenever $F_{\mathrm{LB}}(z) = A(z - x^\ast)$ for an
   exponentially stable bounded linear operator $A \in \mathcal{L}(E)$ and vector fields bounded
   on closed balls, with finite-dimensional specialization
   `PaperLib.ODE.homLieBracket_infiniteHorizon_practicalExp_finiteDimensional` where closed-ball
   boundedness follows automatically from compactness.

## Main declarations

- `PaperLib.ODE.existsUnique_globalSolution_nonautonomous`,
  `PaperLib.ODE.contDiff_one_of_hasDerivAt_nonautonomous`.
- `PaperLib.ODE.homLieBracket_infiniteHorizon_practicalExp`,
  `PaperLib.ODE.homLieBracket_infiniteHorizon_practicalExp_finiteDimensional`.

## References

- J. A. Sanders, F. Verhulst, and J. Murdock,
  *Averaging Methods in Nonlinear Dynamical Systems* (2007), Springer,
  doi:10.1007/978-0-387-48918-6.
- J.-M. Coron, *Control and Nonlinearity* (2009), American Mathematical Society,
  ISBN 9780821849187, doi:10.1090/surv/136.
- G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (2012),
  American Mathematical Society, doi:10.1090/gsm/140.
- L. Moreau and D. Aeyels, *Practical stability and stabilization* (2000),
  IEEE Transactions on Automatic Control 45(8), 1554--1558, doi:10.1109/9.871771.
- H.-B. Dürr, M. S. Stanković, C. Ebenbauer, and K. H. Johansson,
  *Lie bracket approximation of extremum seeking systems* (2013), Automatica 49(6),
  1538--1552, doi:10.1016/j.automatica.2013.02.016.
- V. Grushkovskaya, A. Zuyev, and C. Ebenbauer, *On a class of generating vector fields for
  the extremum seeking problem: Lie bracket approximation and stability properties* (2018),
  Automatica 94, 151--160, doi:10.1016/j.automatica.2018.04.024.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ContDiff NNReal

open ODE (existsUnique_globalSolution_of_locallyLipschitz_bounded)

namespace PaperLib.ODE

section GlobalNonautonomousFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any curve $x \colon \mathbb{R} \to E$ satisfying $\dot{x}(t) = F(t, x(t))$ everywhere for a
continuous vector field $F \colon \mathbb{R} \times E \to E$ is $C^1$ on $\mathbb{R}$. -/
theorem contDiff_one_of_hasDerivAt_nonautonomous {F : ℝ → E → E}
    (hF_cont : Continuous (Function.uncurry F)) {x : ℝ → E}
    (hx : ∀ t : ℝ, HasDerivAt x (F t (x t)) t) :
    ContDiff ℝ 1 x := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
  have hderiv_eq : deriv x = fun t ↦ F t (x t) := funext fun t ↦ (hx t).deriv
  have hderiv_cont : Continuous (deriv x) := by
    rw [hderiv_eq]
    exact hF_cont.comp (continuous_id.prodMk hx_cont)
  exact contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hx t).differentiableAt, hderiv_cont⟩

/-- Global existence and uniqueness via space-time suspension: if $F \colon \mathbb{R} \times E \to
E$ is $C^1$ on a real Banach space $E$ and uniformly bounded in norm on $\mathbb{R} \times E$, then
for every $(t_0, x_0) \in \mathbb{R} \times E$ there exists a unique global trajectory
$x \colon \mathbb{R} \to E$ solving $\dot{x}(t) = F(t, x(t))$ on $\mathbb{R}$ with
$x(t_0) = x_0$. -/
theorem existsUnique_globalSolution_nonautonomous [CompleteSpace E] {F : ℝ → E → E}
    (hF_c1 : ContDiff ℝ 1 (Function.uncurry F)) (hF_bdd : ∃ B : ℝ, ∀ t x, ‖F t x‖ ≤ B)
    (t₀ : ℝ) (x₀ : E) :
    ∃! x : ℝ → E, x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (F t (x t)) t := by
  let V : ℝ × E → ℝ × E := fun p ↦ (1, F p.1 p.2)
  have hV_c1 : ContDiff ℝ 1 V := contDiff_const.prodMk hF_c1
  have hV_lip : ∀ p : ℝ × E, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball p r) := by
    intro p
    obtain ⟨L, s, hs_nhds, hL⟩ := (hV_c1.contDiffAt (x := p)).exists_lipschitzOnWith
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
    exact ⟨r, hr_pos, L, hL.mono hr_sub⟩
  obtain ⟨B, hB⟩ := hF_bdd
  have hV_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × E, ‖V p‖ ≤ M := by
    refine ⟨max 1 B, zero_le_one.trans (le_max_left 1 B), fun p ↦ ?_⟩
    rw [Prod.norm_def, norm_one]
    exact max_le (le_max_left 1 B) ((hB p.1 p.2).trans (le_max_right 1 B))
  obtain ⟨γ, ⟨hγ0, hγd⟩, hγ_uniq⟩ :=
    existsUnique_globalSolution_of_locallyLipschitz_bounded hV_lip hV_bdd (t₀, x₀)
  have hγ_fst : ∀ s : ℝ, (γ s).1 = t₀ + s := by
    have hdiff_zero : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (γ u).1 - (t₀ + u)) 0 s := fun s ↦ by
      have hfst : HasDerivAt (fun u : ℝ ↦ (γ u).1) 1 s :=
        ((hγd s).hasFDerivAt.fst.hasDerivAt).congr_deriv (by simp [V])
      have hlin : HasDerivAt (fun u : ℝ ↦ t₀ + u) 1 s :=
        (hasDerivAt_id' s).const_add t₀
      simpa only [sub_self] using hfst.fun_sub hlin
    intro s
    have hconst : (γ s).1 - (t₀ + s) = (γ 0).1 - (t₀ + 0) :=
      is_const_of_deriv_eq_zero (fun u ↦ (hdiff_zero u).differentiableAt)
        (fun u ↦ (hdiff_zero u).deriv) s 0
    have h0 : (γ 0).1 = t₀ := congrArg Prod.fst hγ0
    linarith
  let x : ℝ → E := fun t ↦ (γ (t - t₀)).2
  refine ⟨x, ⟨?_, fun t ↦ ?_⟩, ?_⟩
  · simp only [x, sub_self, congrArg Prod.snd hγ0]
  · have hshift : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 t :=
      (hasDerivAt_id' t).sub_const t₀
    have hsnd : HasDerivAt (fun s : ℝ ↦ (γ s).2) (F (γ (t - t₀)).1 (γ (t - t₀)).2) (t - t₀) :=
      ((hγd (t - t₀)).hasFDerivAt.snd.hasDerivAt).congr_deriv (by simp [V])
    have hcomp := hsnd.scomp t hshift
    rw [hγ_fst (t - t₀), add_sub_cancel] at hcomp
    simpa only [x, Function.comp_def, one_smul] using hcomp
  · rintro y ⟨hy0, hyd⟩
    let γ' : ℝ → ℝ × E := fun s ↦ (t₀ + s, y (t₀ + s))
    have hγ' : γ' = γ := by
      refine hγ_uniq γ' ⟨?_, fun s ↦ ?_⟩
      · simp [γ', hy0]
      · have hlin : HasDerivAt (fun u : ℝ ↦ t₀ + u) 1 s :=
          (hasDerivAt_id' s).const_add t₀
        have hcomp_y : HasDerivAt (fun u : ℝ ↦ y (t₀ + u)) (F (t₀ + s) (y (t₀ + s))) s := by
          simpa only [Function.comp_def, one_smul] using (hyd (t₀ + s)).scomp s hlin
        exact hlin.prodMk hcomp_y
    funext t
    have ht := congrArg Prod.snd (congrFun hγ' (t - t₀))
    simpa only [γ', x, add_sub_cancel] using ht

end GlobalNonautonomousFlow

section InfiniteHorizonPracticalStability

private lemma continuousOn_finset_sum' {ι F : Type*} [NormedAddCommGroup F] (s : Finset ι)
    (f : ι → ℝ → F) (t : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | @insert a s has ih =>
    have hrest : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha : ContinuousOn (f a) t := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert has]
    exact ha.add hrest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma exists_hom_fast_bounds {m : ℕ} {T : ℝ} (hT : 0 < T) (uTilde : Fin m → ℝ → ℝ)
    (hu_cont : ∀ i, Continuous (uTilde i)) (hu_per : ∀ i, Function.Periodic (uTilde i) T)
    (hu_mean : ∀ i, ∫ τ in (0 : ℝ)..T, uTilde i τ = 0) :
    ∃ Mu : ℝ, 0 ≤ Mu ∧ ∀ θ : ℝ, ∀ i j : Fin m,
      |uTilde i θ| ≤ Mu ∧
      |anchoredAntideriv (uTilde i) θ| ≤ Mu ∧
      |secondFastAntideriv T (uTilde i) (uTilde j) θ| ≤ Mu := by
  have hK_ne : (Set.Icc 0 T).Nonempty := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
  let φ : ℝ → ℝ := fun θ ↦
    ∑ i : Fin m, |uTilde i θ| + ∑ i : Fin m, |anchoredAntideriv (uTilde i) θ| +
      ∑ i : Fin m, ∑ j : Fin m, |secondFastAntideriv T (uTilde i) (uTilde j) θ|
  have hφ_cont : Continuous φ := by
    have hU : ∀ i : Fin m, Continuous (anchoredAntideriv (uTilde i)) := fun i ↦
      continuous_iff_continuousAt.mpr fun θ ↦
        (hasDerivAt_anchoredAntideriv (hu_cont i) θ).continuousAt
    have hV : ∀ i j : Fin m, Continuous (secondFastAntideriv T (uTilde i) (uTilde j)) :=
      fun i j ↦ continuous_iff_continuousAt.mpr fun θ ↦
        (hasDerivAt_secondFastAntideriv T (hu_cont i) (hu_cont j) θ).continuousAt
    dsimp only [φ]
    fun_prop
  obtain ⟨θMax, _, hθMax⟩ := isCompact_Icc.exists_isMaxOn hK_ne hφ_cont.continuousOn
  let Mu : ℝ := φ θMax
  have hMu_nn : 0 ≤ Mu :=
    (by dsimp only [φ]; positivity : 0 ≤ φ 0).trans (hθMax (Set.left_mem_Icc.mpr hT.le))
  refine ⟨Mu, hMu_nn, fun θ i j ↦ ?_⟩
  let q : ℤ := ⌊θ / T⌋
  let ξ : ℝ := θ - (q : ℝ) * T
  have hξ_mem : ξ ∈ Set.Icc 0 T := by
    have hle : (q : ℝ) ≤ θ / T := Int.floor_le (θ / T)
    have hlt : θ / T < (q : ℝ) + 1 := Int.lt_floor_add_one (θ / T)
    exact ⟨by have := (le_div_iff₀ hT).mp hle; dsimp only [ξ]; linarith,
      by have := (div_lt_iff₀ hT).mp hlt; dsimp only [ξ]; linarith⟩
  have hφ_le : φ ξ ≤ Mu := hθMax hξ_mem
  have hnn1 : 0 ≤ ∑ a : Fin m, |uTilde a ξ| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnn2 : 0 ≤ ∑ a : Fin m, |anchoredAntideriv (uTilde a) ξ| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnn3 : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, |secondFastAntideriv T (uTilde a) (uTilde b) ξ| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsub_u : |uTilde i ξ| ≤ φ ξ := by
    have hk := Finset.single_le_sum (f := fun a : Fin m ↦ |uTilde a ξ|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    dsimp only [φ]; linarith
  have hsub_U : |anchoredAntideriv (uTilde i) ξ| ≤ φ ξ := by
    have hk := Finset.single_le_sum (f := fun a : Fin m ↦ |anchoredAntideriv (uTilde a) ξ|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    dsimp only [φ]; linarith
  have hsub_V : |secondFastAntideriv T (uTilde i) (uTilde j) ξ| ≤ φ ξ := by
    have hij := (Finset.single_le_sum
      (f := fun b : Fin m ↦ |secondFastAntideriv T (uTilde i) (uTilde b) ξ|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a : Fin m ↦ ∑ b : Fin m,
        |secondFastAntideriv T (uTilde a) (uTilde b) ξ|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    dsimp only [φ]; linarith
  have hper_u : uTilde i ξ = uTilde i θ := by
    simpa [ξ, zsmul_eq_mul] using (hu_per i).sub_zsmul_eq (x := θ) q
  have hper_U : anchoredAntideriv (uTilde i) ξ = anchoredAntideriv (uTilde i) θ := by
    simpa [ξ, zsmul_eq_mul] using
      (periodic_anchoredAntideriv (hu_cont i) (hu_per i) (hu_mean i)).sub_zsmul_eq (x := θ) q
  have hper_V : secondFastAntideriv T (uTilde i) (uTilde j) ξ =
      secondFastAntideriv T (uTilde i) (uTilde j) θ := by
    simpa [ξ, zsmul_eq_mul] using
      (periodic_secondFastAntideriv hT.ne' (hu_cont i) (hu_cont j) (hu_per i) (hu_per j)
        (hu_mean i) (hu_mean j)).sub_zsmul_eq (x := θ) q
  exact ⟨(hper_u ▸ hsub_u).trans hφ_le, (hper_U ▸ hsub_U).trans hφ_le,
    (hper_V ▸ hsub_V).trans hφ_le⟩

private lemma integral_exp_decay_const_le {M r K₂ t : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hK₂ : 0 ≤ K₂) :
    (∫ s in (0 : ℝ)..t, M * Real.exp (-r * (t - s)) * K₂) ≤ (M / r) * K₂ := by
  let F : ℝ → ℝ := fun s ↦ (M / r) * Real.exp (-r * (t - s)) * K₂
  have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt F (M * Real.exp (-r * (t - s)) * K₂) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ ↦ -r * (t - u)) r s := by
      have hd : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s :=
        (hasDerivAt_id' s).const_sub t
      simpa only [mul_neg, mul_one, neg_neg] using hd.const_mul (-r)
    refine ((hlin.exp.const_mul (M / r)).mul_const K₂).congr_deriv ?_
    field_simp [hr.ne']
  have hcont : Continuous (fun s : ℝ ↦ M * Real.exp (-r * (t - s)) * K₂) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 t)]
  dsimp only [F]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hnn : 0 ≤ (M / r) * Real.exp (-r * (t - 0)) * K₂ := by positivity
  linarith

omit [CompleteSpace E] in
private lemma norm_sum_smul_le' {m : ℕ} (c : Fin m → ℝ) (v : Fin m → E) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hc : ∀ i, |c i| ≤ C₁) (hv : ∀ i, ‖v i‖ ≤ C₂) :
    ‖∑ i : Fin m, c i • v i‖ ≤ (m : ℝ) * C₁ * C₂ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i : Fin m, ‖c i • v i‖ = ∑ i : Fin m, |c i| * ‖v i‖ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin m, C₁ * C₂ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul (hc i) (hv i) (norm_nonneg _) hC₁
    _ = (m : ℝ) * C₁ * C₂ := by simp [mul_assoc]

omit [CompleteSpace E] in
private lemma norm_sum₂_smul_le' {m : ℕ} (c : Fin m → Fin m → ℝ) (v : Fin m → Fin m → E)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hc : ∀ i j, |c i j| ≤ C₁) (hv : ∀ i j, ‖v i j‖ ≤ C₂) :
    ‖∑ i : Fin m, ∑ j : Fin m, c i j • v i j‖ ≤ (m : ℝ) ^ 2 * C₁ * C₂ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i : Fin m, ‖∑ j : Fin m, c i j • v i j‖
        ≤ ∑ _i : Fin m, (m : ℝ) * C₁ * C₂ :=
      Finset.sum_le_sum fun i _ ↦ norm_sum_smul_le' (c i) (v i) hC₁ (hc i) (hv i)
    _ = (m : ℝ) ^ 2 * C₁ * C₂ := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sq]; ring

omit [CompleteSpace E] in
private lemma norm_sum₃_smul_le' {m : ℕ} (c : Fin m → Fin m → Fin m → ℝ)
    (v : Fin m → Fin m → Fin m → E) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hc : ∀ i j k, |c i j k| ≤ C₁) (hv : ∀ i j k, ‖v i j k‖ ≤ C₂) :
    ‖∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, c i j k • v i j k‖ ≤ (m : ℝ) ^ 3 * C₁ * C₂ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i : Fin m, ‖∑ j : Fin m, ∑ k : Fin m, c i j k • v i j k‖
        ≤ ∑ _i : Fin m, (m : ℝ) ^ 2 * C₁ * C₂ :=
      Finset.sum_le_sum fun i _ ↦ norm_sum₂_smul_le' (c i) (v i) hC₁ (hc i) (hv i)
    _ = (m : ℝ) ^ 3 * C₁ * C₂ := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pow_succ]; ring

/-- Infinite-horizon $\mathcal{O}(\sqrt{\varepsilon})$ practical exponential stability for
driftless time-homogeneous Lie-bracket averaging on a real Banach space $E$: if $b_i$, $Db_i$, and
$D^2 b_i$ are bounded on every closed ball of $E$, $F_{\mathrm{LB}}(z) = A(z - x^\ast)$ with
$\|\exp(t A)\| \le M e^{-r t}$ ($t \ge 0$, $M, r > 0$), then for every initial radius $r_0 > 0$,
there exist $\varepsilon_0 > 0$ and $C > 0$ such that for every $\varepsilon \in (0, \varepsilon_0)$
and initial state $x_0 \in \overline{B}(x^\ast, r_0)$, every global forward trajectory $x$ of
$\dot{x} = F_\varepsilon^{\mathrm{hom}}(t, x)$ and averaged trajectory $z$ satisfy
$\|x(t) - z(t)\| \le C \sqrt{\varepsilon}$ and
$\|x(t) - x^\ast\| \le M e^{-r t}\|x_0 - x^\ast\| + C \sqrt{\varepsilon}$ for all $t \ge 0$. -/
theorem homLieBracket_infiniteHorizon_practicalExp {m : ℕ} {T : ℝ} (hT : 0 < T)
    (b : Fin m → E → E) (hb : ∀ i, ContDiff ℝ 2 (b i))
    (hb_bdd : ∀ (c : E) (R : ℝ), ∃ B₀ B₁ B₂ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ w ∈ Metric.closedBall c R, ∀ i : Fin m,
        ‖b i w‖ ≤ B₀ ∧ ‖fderiv ℝ (b i) w‖ ≤ B₁ ∧ ‖fderiv ℝ (fderiv ℝ (b i)) w‖ ≤ B₂)
    (uTilde : Fin m → ℝ → ℝ) (hu_cont : ∀ i, Continuous (uTilde i))
    (hu_per : ∀ i, Function.Periodic (uTilde i) T)
    (hu_mean : ∀ i, ∫ τ in (0 : ℝ)..T, uTilde i τ = 0)
    (xStar : E) (A : E →L[ℝ] E) {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hFLB : ∀ z : E, homLieBracketAvgField b uTilde T z = A (z - xStar))
    (hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (-r * t))
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x₀ ∈ Metric.closedBall xStar r₀,
      ∀ z x : ℝ → E, z 0 = x₀ →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt z (homLieBracketAvgField b uTilde T (z t)) (Set.Ici 0) t) →
      x 0 = x₀ →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (homOscillatoryAffineField b uTilde ε t (x t)) (Set.Ici 0) t) →
      ∀ t ≥ 0,
        ‖x t - z t‖ ≤ C * Real.sqrt ε ∧
          ‖x t - xStar‖ ≤ M * Real.exp (-r * t) * ‖x₀ - xStar‖ + C * Real.sqrt ε := by
  let R : ℝ := max 1 M * r₀ + 1
  obtain ⟨B₀, B₁, B₂, hB₀_nn, hB₁_nn, hB₂_nn, hball_bnd⟩ := hb_bdd xStar R
  obtain ⟨Mu, hMu_nn, hu_bnd⟩ := exists_hom_fast_bounds hT uTilde hu_cont hu_per hu_mean
  let K₁ : ℝ := (m : ℝ) * Mu * B₀ + (m : ℝ) ^ 2 * Mu * (B₁ * B₀)
  let K₂ : ℝ := ‖A‖ * K₁ + (m : ℝ) ^ 3 * Mu ^ 2 * ((B₂ * B₀ + B₁ ^ 2) * B₀)
  have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂]; positivity
  let C : ℝ := K₁ + (M / r) * K₂ + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let ε₀ : ℝ := min 1 (1 / (4 * C ^ 2))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (div_pos one_pos (by positivity))
  refine ⟨ε₀, hε₀_pos, C, hC_pos, fun ε hε x₀ hx₀ z x hz0 hz hx0 hx ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := (hε.2.trans_le (min_le_left _ _)).le
  have hε_le_sqrt : ε ≤ Real.sqrt ε := by
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
    have hsqrt_le1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε_le1
    nlinarith [Real.sqrt_nonneg ε]
  have hCsqrt_lt : C * Real.sqrt ε < 1 / 2 := by
    have hlt_sq : ε < 1 / (4 * C ^ 2) := hε.2.trans_le (min_le_right _ _)
    have hsqrt_lt : Real.sqrt ε < 1 / (2 * C) := by
      have hr_eq : Real.sqrt (1 / (4 * C ^ 2)) = 1 / (2 * C) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
          show 4 * C ^ 2 = (2 * C) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [← hr_eq]
      exact Real.sqrt_lt_sqrt hε_pos.le hlt_sq
    calc
      C * Real.sqrt ε < C * (1 / (2 * C)) := mul_lt_mul_of_pos_left hsqrt_lt hC_pos
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  have hz_cont : ContinuousOn z (Set.Ici 0) := fun t ht ↦ (hz t ht).continuousWithinAt
  have hx_cont : ContinuousOn x (Set.Ici 0) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hz_eq : ∀ t ≥ 0, z t = xStar + NormedSpace.exp (t • A) (x₀ - xStar) := by
    intro t ht
    let w : ℝ → E := fun s ↦ z s - xStar
    have hw_cont : ContinuousOn w (Set.Ici 0) := hz_cont.sub continuousOn_const
    have hw_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w (A (w s)) (Set.Ici s) s :=
      fun s hs ↦ by
        have hz' := (hz s hs).mono (Set.Ici_subset_Ici.mpr hs)
        simpa only [w, hFLB (z s)] using hz'.sub_const xStar
    have hw_eq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hw_cont hw_deriv ht
    have h0 : w 0 = x₀ - xStar := by simp [w, hz0]
    rw [h0] at hw_eq
    exact eq_add_of_sub_eq' hw_eq
  have hz_bound : ∀ t ≥ 0, ‖z t - xStar‖ ≤ M * Real.exp (-r * t) * ‖x₀ - xStar‖ := fun t ht ↦ by
    rw [hz_eq t ht, add_sub_cancel_left]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hexp t ht) (norm_nonneg _))
  have hz_R : ∀ t ≥ 0, ‖z t - xStar‖ ≤ R - 1 := fun t ht ↦ by
    have hexp_le1 : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hx₀_le : ‖x₀ - xStar‖ ≤ r₀ := by
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hx₀
    calc
      ‖z t - xStar‖ ≤ M * Real.exp (-r * t) * ‖x₀ - xStar‖ := hz_bound t ht
      _ ≤ M * 1 * r₀ := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le1 hM.le) hx₀_le
        (norm_nonneg _) (by positivity)
      _ = M * r₀ := by ring
      _ ≤ max 1 M * r₀ := mul_le_mul_of_nonneg_right (le_max_right 1 M) hr₀.le
      _ = R - 1 := by dsimp [R]; ring
  let y₂ : ℝ → E := fun s ↦ nearIdentityTransform b (fun i _ θ ↦ uTilde i θ) T ε s (x s)
  let e₂ : ℝ → E := fun s ↦ y₂ s - z s
  let ρ : ℝ → E := fun s ↦
    A (x s - y₂ s) +
      nearIdentityResidual b (fun _ _ ↦ 0) (fun i _ θ ↦ uTilde i θ) T ε s (x s)
  have he₂_0 : e₂ 0 = 0 := by simp [e₂, y₂, hx0, hz0]
  have hU_cont : ∀ i : Fin m, Continuous (anchoredAntideriv (uTilde i)) := fun i ↦
    continuous_iff_continuousAt.mpr fun θ ↦
      (hasDerivAt_anchoredAntideriv (hu_cont i) θ).continuousAt
  have hV_cont : ∀ i j : Fin m, Continuous (secondFastAntideriv T (uTilde i) (uTilde j)) :=
    fun i j ↦ continuous_iff_continuousAt.mpr fun θ ↦
      (hasDerivAt_secondFastAntideriv T (hu_cont i) (hu_cont j) θ).continuousAt
  have hb_cont : ∀ i : Fin m, Continuous (b i) := fun i ↦ (hb i).continuous
  have hDb_cont : ∀ i j : Fin m, Continuous (fun w : E ↦ fderiv ℝ (b i) w (b j w)) := fun i j ↦
    ((hb i).continuous_fderiv (by simp)).clm_apply (hb_cont j)
  have hD2_cont : ∀ i j : Fin m, Continuous (fderiv ℝ (fun w : E ↦ fderiv ℝ (b i) w (b j w))) :=
    fun i j ↦
      (((hb i).fderiv_right (m := 1) le_rfl).clm_apply
        ((hb j).of_le one_le_two)).continuous_fderiv one_ne_zero
  have hy₂_cont : ContinuousOn y₂ (Set.Ici 0) := by
    have hs1 : ContinuousOn
        (fun s ↦ ∑ i : Fin m, anchoredAntideriv (uTilde i) (s / ε) • b i (x s)) (Set.Ici 0) :=
      continuousOn_finset_sum' Finset.univ _ _ fun i _ ↦
        ((hU_cont i).comp (continuous_id.div_const ε)).continuousOn.smul
          ((hb_cont i).comp_continuousOn hx_cont)
    have hs2 : ContinuousOn
        (fun s ↦ ∑ i : Fin m, ∑ j : Fin m,
          secondFastAntideriv T (uTilde i) (uTilde j) (s / ε) •
            fderiv ℝ (b i) (x s) (b j (x s))) (Set.Ici 0) :=
      continuousOn_finset_sum' Finset.univ _ _ fun i _ ↦
        continuousOn_finset_sum' Finset.univ _ _ fun j _ ↦
          ((hV_cont i j).comp (continuous_id.div_const ε)).continuousOn.smul
            ((hDb_cont i j).comp_continuousOn hx_cont)
    have heq : y₂ = fun s ↦
        x s - Real.sqrt ε • ∑ i : Fin m, anchoredAntideriv (uTilde i) (s / ε) • b i (x s) -
          ε • ∑ i : Fin m, ∑ j : Fin m,
            secondFastAntideriv T (uTilde i) (uTilde j) (s / ε) •
              fderiv ℝ (b i) (x s) (b j (x s)) := by
      ext s
      exact nearIdentityTransform_apply b (fun i _ θ ↦ uTilde i θ) T ε s (x s)
    rw [heq]
    exact (hx_cont.sub (hs1.const_smul _)).sub (hs2.const_smul _)
  have he₂_cont : ContinuousOn e₂ (Set.Ici 0) := hy₂_cont.sub hz_cont
  have hρ_cont : ContinuousOn ρ (Set.Ici 0) := by
    have hR_eq : (fun s ↦
        nearIdentityResidual b (fun _ _ ↦ 0) (fun i _ θ ↦ uTilde i θ) T ε s (x s)) =
        fun s ↦ -(Real.sqrt ε • ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          (secondFastAntideriv T (uTilde i) (uTilde j) (s / ε) * uTilde k (s / ε)) •
            fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x s) (b k (x s))) := by
      ext s
      exact nearIdentityResidual_hom_driftless b uTilde T ε s (x s)
    have hR_cont : ContinuousOn (fun s ↦
        nearIdentityResidual b (fun _ _ ↦ 0) (fun i _ θ ↦ uTilde i θ) T ε s (x s))
        (Set.Ici 0) := by
      rw [hR_eq]
      refine ContinuousOn.neg (ContinuousOn.const_smul ?_ _)
      refine continuousOn_finset_sum' Finset.univ _ _ fun i _ ↦
        continuousOn_finset_sum' Finset.univ _ _ fun j _ ↦
          continuousOn_finset_sum' Finset.univ _ _ fun k _ ↦ ?_
      have hc : ContinuousOn
          (fun s ↦ secondFastAntideriv T (uTilde i) (uTilde j) (s / ε) * uTilde k (s / ε))
          (Set.Ici 0) :=
        (((hV_cont i j).comp (continuous_id.div_const ε)).mul
          ((hu_cont k).comp (continuous_id.div_const ε))).continuousOn
      have hv : ContinuousOn
          (fun s ↦ fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x s) (b k (x s)))
          (Set.Ici 0) :=
        ((hD2_cont i j).clm_apply (hb_cont k)).comp_continuousOn hx_cont
      exact hc.smul hv
    exact (A.continuous.comp_continuousOn (hx_cont.sub hy₂_cont)).add hR_cont
  have he₂_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt e₂ (A (e₂ s) + ρ s) (Set.Ici 0) s :=
    fun s hs ↦ by
      have hx_s : HasDerivWithinAt x
          (oscillatoryAffineField b (fun _ _ ↦ 0) (fun i _ θ ↦ uTilde i θ) ε s (x s))
          (Set.Ici 0) s := by
        simpa only [oscillatoryAffineField_driftless_eq_homOscillatoryAffineField] using hx s hs
      have hy_s := hasDerivWithinAt_nearIdentityTransform_hom hε_pos b hb (fun _ _ ↦ 0) uTilde
        hu_cont hu_mean hx_s
      rw [lieBracketAvgField_driftless_eq_homLieBracketAvgField, hFLB (x s)] at hy_s
      have hz_s : HasDerivWithinAt z (A (z s - xStar)) (Set.Ici 0) s := by
        simpa only [hFLB (z s)] using hz s hs
      refine (hy_s.sub hz_s).congr_deriv ?_
      have hA_diff : A (x s - xStar) - A (z s - xStar) = A (e₂ s) + A (x s - y₂ s) := by
        rw [← map_sub, ← map_add]
        congr 1
        dsimp only [e₂]
        abel
      dsimp only [ρ]
      rw [add_sub_right_comm, hA_diff, add_assoc]
  have he₂_voc : ∀ t ≥ 0,
      e₂ t = ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (ρ s) := fun t ht ↦ by
    let φ : ℝ → E := fun s ↦ NormedSpace.exp ((t - s) • A) (e₂ s)
    have hExp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • A) :=
      (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
      hExp_cont.continuousOn.clm_apply (he₂_cont.mono Set.Icc_subset_Ici_self)
    have hφ_deriv : ∀ s ∈ Set.Ioo 0 t,
        HasDerivWithinAt φ (NormedSpace.exp ((t - s) • A) (ρ s)) (Set.Ioi s) s := fun s hs ↦ by
      have ht_sub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s :=
        (hasDerivAt_id' s).const_sub t
      have hexp_d : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A))
          (-(NormedSpace.exp ((t - s) • A) * A)) s := by
        have hcomp := (hasDerivAt_exp_smul_const A (t - s)).scomp s ht_sub
        refine hcomp.congr_deriv ?_
        simp
      have he₂_s : HasDerivWithinAt e₂ (A (e₂ s) + ρ s) (Set.Ioi s) s :=
        (he₂_deriv s hs.1.le).mono (Set.Ioi_subset_Ici hs.1.le)
      refine (hexp_d.hasDerivWithinAt.clm_apply he₂_s).congr_deriv ?_
      simp only [neg_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_add]
      abel
    have hφ'_int :
        IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • A) (ρ s)) volume 0 t :=
      (hExp_cont.continuousOn.clm_apply
        (hρ_cont.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hφ_cont hφ_deriv hφ'_int
    have hφt : φ t = e₂ t := by simp [φ]
    have hφ0 : φ 0 = 0 := by simp [φ, he₂_0]
    rw [hφt, hφ0, sub_zero] at hftc
    exact hftc.symm
  have hstep : ∀ τ ≥ 0, (∀ s ∈ Set.Icc 0 τ, x s ∈ Metric.closedBall xStar R) →
      ∀ t ∈ Set.Icc 0 τ, ‖x t - z t‖ ≤ (C - 1) * Real.sqrt ε := by
    intro τ _hτ hball
    have hfg : ∀ s ∈ Set.Icc 0 τ, ∀ i j : Fin m,
        ‖b i (x s)‖ ≤ B₀ ∧ ‖fderiv ℝ (b i) (x s) (b j (x s))‖ ≤ B₁ * B₀ := fun s hs i j ↦ by
      have hbi := hball_bnd (x s) (hball s hs) i
      have hbj := hball_bnd (x s) (hball s hs) j
      exact ⟨hbi.1, (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hbi.2.1 hbj.1 (norm_nonneg _) hB₁_nn)⟩
    have hxy₂ : ∀ s ∈ Set.Icc 0 τ, ‖x s - y₂ s‖ ≤ K₁ * Real.sqrt ε := fun s hs ↦ by
      have hdiff : x s - y₂ s =
          Real.sqrt ε • ∑ i : Fin m, anchoredAntideriv (uTilde i) (s / ε) • b i (x s) +
            ε • ∑ i : Fin m, ∑ j : Fin m,
              secondFastAntideriv T (uTilde i) (uTilde j) (s / ε) •
                fderiv ℝ (b i) (x s) (b j (x s)) := by
        dsimp only [y₂]
        rw [nearIdentityTransform_apply]
        abel
      have hb1 : ‖Real.sqrt ε • ∑ i : Fin m, anchoredAntideriv (uTilde i) (s / ε) •
          b i (x s)‖ ≤ (m : ℝ) * Mu * B₀ * Real.sqrt ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_comm (Real.sqrt ε)]
        exact mul_le_mul_of_nonneg_right
          (norm_sum_smul_le' _ _ hMu_nn (fun i ↦ (hu_bnd (s / ε) i i).2.1)
            fun i ↦ (hfg s hs i i).1)
          (Real.sqrt_nonneg _)
      have hb2 : ‖ε • ∑ i : Fin m, ∑ j : Fin m,
          secondFastAntideriv T (uTilde i) (uTilde j) (s / ε) •
            fderiv ℝ (b i) (x s) (b j (x s))‖ ≤
          (m : ℝ) ^ 2 * Mu * (B₁ * B₀) * Real.sqrt ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, mul_comm ε]
        exact mul_le_mul
          (norm_sum₂_smul_le' _ _ hMu_nn (fun i j ↦ (hu_bnd (s / ε) i j).2.2)
            fun i j ↦ (hfg s hs i j).2)
          hε_le_sqrt hε_pos.le (by positivity)
      rw [hdiff]
      calc
        ‖_‖ ≤ _ := norm_add_le _ _
        _ ≤ (m : ℝ) * Mu * B₀ * Real.sqrt ε + (m : ℝ) ^ 2 * Mu * (B₁ * B₀) * Real.sqrt ε :=
          add_le_add hb1 hb2
        _ = K₁ * Real.sqrt ε := by dsimp [K₁]; ring
    have hρ_bnd : ∀ s ∈ Set.Icc 0 τ, ‖ρ s‖ ≤ K₂ * Real.sqrt ε := fun s hs ↦ by
      have hDgb : ∀ i j k : Fin m,
          ‖fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x s) (b k (x s))‖ ≤
            (B₂ * B₀ + B₁ ^ 2) * B₀ := fun i j k ↦ by
        have hg_op : ‖fderiv ℝ (fun w ↦ fderiv ℝ (b i) w (b j w)) (x s)‖ ≤ B₂ * B₀ + B₁ ^ 2 := by
          refine (norm_fderiv_fderiv_apply_le (hb i) ((hb j).of_le one_le_two) (x s)).trans ?_
          have hbi := hball_bnd (x s) (hball s hs) i
          have hbj := hball_bnd (x s) (hball s hs) j
          have h1 : ‖fderiv ℝ (b i) (x s)‖ * ‖fderiv ℝ (b j) (x s)‖ ≤ B₁ ^ 2 := by
            rw [sq]
            exact mul_le_mul hbi.2.1 hbj.2.1 (norm_nonneg _) hB₁_nn
          have h2 : ‖fderiv ℝ (fderiv ℝ (b i)) (x s)‖ * ‖b j (x s)‖ ≤ B₂ * B₀ :=
            mul_le_mul hbi.2.2 hbj.1 (norm_nonneg _) hB₂_nn
          linarith
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hg_op (hfg s hs k k).1 (norm_nonneg _) (by positivity))
      have hR_norm : ‖nearIdentityResidual b (fun _ _ ↦ 0) (fun i _ θ ↦ uTilde i θ)
          T ε s (x s)‖ ≤ (m : ℝ) ^ 3 * Mu ^ 2 * ((B₂ * B₀ + B₁ ^ 2) * B₀) * Real.sqrt ε := by
        rw [nearIdentityResidual_hom_driftless, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (Real.sqrt ε)]
        exact mul_le_mul_of_nonneg_right
          (norm_sum₃_smul_le' _ _ (sq_nonneg Mu)
            (fun i j k ↦ by
              rw [abs_mul, sq]
              exact mul_le_mul (hu_bnd (s / ε) i j).2.2 (hu_bnd (s / ε) k k).1
                (abs_nonneg _) hMu_nn)
            hDgb)
          (Real.sqrt_nonneg _)
      have hA_norm : ‖A (x s - y₂ s)‖ ≤ ‖A‖ * K₁ * Real.sqrt ε := by
        calc
          ‖A (x s - y₂ s)‖ ≤ ‖A‖ * ‖x s - y₂ s‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖A‖ * (K₁ * Real.sqrt ε) := mul_le_mul_of_nonneg_left (hxy₂ s hs) (norm_nonneg A)
          _ = ‖A‖ * K₁ * Real.sqrt ε := by ring
      dsimp only [ρ]
      calc
        ‖A (x s - y₂ s) + _‖ ≤ _ := norm_add_le _ _
        _ ≤ ‖A‖ * K₁ * Real.sqrt ε +
              (m : ℝ) ^ 3 * Mu ^ 2 * ((B₂ * B₀ + B₁ ^ 2) * B₀) * Real.sqrt ε :=
          add_le_add hA_norm hR_norm
        _ = K₂ * Real.sqrt ε := by dsimp [K₂]; ring
    intro t ht
    have he₂_norm : ‖e₂ t‖ ≤ (M / r) * K₂ * Real.sqrt ε := by
      rw [he₂_voc t ht.1]
      have hdom_cont : Continuous fun s : ℝ ↦ M * Real.exp (-r * (t - s)) * (K₂ * Real.sqrt ε) := by
        fun_prop
      have hle_pt : ∀ s ∈ Set.Ioc 0 t,
          ‖NormedSpace.exp ((t - s) • A) (ρ s)‖ ≤
            M * Real.exp (-r * (t - s)) * (K₂ * Real.sqrt ε) := fun s hs ↦ by
        have hs_icc : s ∈ Set.Icc 0 τ := ⟨hs.1.le, hs.2.trans ht.2⟩
        calc
          ‖NormedSpace.exp ((t - s) • A) (ρ s)‖ ≤ ‖NormedSpace.exp ((t - s) • A)‖ * ‖ρ s‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * Real.exp (-r * (t - s)) * (K₂ * Real.sqrt ε) :=
            mul_le_mul (hexp (t - s) (sub_nonneg.mpr hs.2)) (hρ_bnd s hs_icc)
              (norm_nonneg _) (by positivity)
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1
        (Eventually.of_forall hle_pt) (hdom_cont.intervalIntegrable 0 t)
      have hint_dec := integral_exp_decay_const_le (M := M) (r := r)
        (K₂ := K₂ * Real.sqrt ε) (t := t) hM.le hr (mul_nonneg hK₂_nn (Real.sqrt_nonneg _))
      calc
        ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (ρ s)‖ ≤
            ∫ s in (0 : ℝ)..t, M * Real.exp (-r * (t - s)) * (K₂ * Real.sqrt ε) := hint_norm
        _ ≤ (M / r) * (K₂ * Real.sqrt ε) := hint_dec
        _ = (M / r) * K₂ * Real.sqrt ε := by ring
    have hxt_sub : x t - z t = e₂ t + (x t - y₂ t) := by dsimp only [e₂]; abel
    calc
      ‖x t - z t‖ ≤ ‖e₂ t‖ + ‖x t - y₂ t‖ := by rw [hxt_sub]; exact norm_add_le _ _
      _ ≤ (M / r) * K₂ * Real.sqrt ε + K₁ * Real.sqrt ε := add_le_add he₂_norm (hxy₂ t ht)
      _ = (C - 1) * Real.sqrt ε := by dsimp [C]; ring
  have hstay : ∀ t ≥ 0, x t ∈ Metric.closedBall xStar R := by
    intro t₁ ht₁
    by_contra hnot
    have hgt : R < ‖x t₁ - xStar‖ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hnot
    let Tset : Set ℝ := {s ∈ Set.Icc 0 t₁ | R ≤ ‖x s - xStar‖}
    have hTset_ne : Tset.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hgt.le⟩
    have hnorm_cont : ContinuousOn (fun s ↦ ‖x s - xStar‖) (Set.Icc 0 t₁) :=
      ((hx_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_const).norm
    have hTset_closed : IsClosed Tset :=
      hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tStar : ℝ := sInf Tset
    have htStar_mem : tStar ∈ Tset := hTset_closed.csInf_mem hTset_ne ⟨0, fun _ h ↦ h.1.1⟩
    have htStar_pos : 0 < tStar := by
      refine lt_of_le_of_ne htStar_mem.1.1 (fun h0 ↦ ?_)
      have hx0_le : ‖x 0 - xStar‖ ≤ r₀ := by
        rw [hx0]
        simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hx₀
      have hr0_lt : r₀ ≤ R - 1 := by
        calc
          r₀ = 1 * r₀ := (one_mul r₀).symm
          _ ≤ max 1 M * r₀ := mul_le_mul_of_nonneg_right (le_max_left 1 M) hr₀.le
          _ = R - 1 := by dsimp [R]; ring
      linarith [h0 ▸ htStar_mem.2]
    have hlt_before : ∀ s ∈ Set.Ico 0 tStar, ‖x s - xStar‖ < R := fun s hs ↦ by
      by_contra hge
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, not_lt.mp hge⟩)
    have hball_star : ∀ s ∈ Set.Icc 0 tStar, x s ∈ Metric.closedBall xStar R := by
      intro s hs
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · have hc_ico : ContinuousWithinAt (fun u ↦ ‖x u - xStar‖) (Set.Ico 0 tStar) tStar :=
          (hnorm_cont tStar htStar_mem.1).mono
            (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right htStar_mem.1.2))
        have hne : (𝓝[Set.Ico 0 tStar] tStar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT htStar_pos]; infer_instance
        exact le_of_tendsto hc_ico
          (eventually_nhdsWithin_of_forall fun u hu ↦ (hlt_before u hu).le)
      · exact (hlt_before s ⟨hs.1, hslt⟩).le
    have hxz := hstep tStar htStar_mem.1.1 hball_star tStar ⟨htStar_mem.1.1, le_rfl⟩
    have hz_s := hz_R tStar htStar_mem.1.1
    have htri : ‖x tStar - xStar‖ ≤ ‖x tStar - z tStar‖ + ‖z tStar - xStar‖ := by
      have heq : x tStar - xStar = (x tStar - z tStar) + (z tStar - xStar) := by abel
      rw [heq]
      exact norm_add_le _ _
    linarith [htStar_mem.2]
  intro t ht
  have hxz_t := (hstep t ht (fun s hs ↦ hstay s hs.1) t ⟨ht, le_rfl⟩).trans
    (mul_le_mul_of_nonneg_right (sub_le_self C zero_le_one) (Real.sqrt_nonneg _))
  refine ⟨hxz_t, ?_⟩
  have heq : x t - xStar = (z t - xStar) + (x t - z t) := by abel
  calc
    ‖x t - xStar‖ ≤ ‖z t - xStar‖ + ‖x t - z t‖ := by rw [heq]; exact norm_add_le _ _
    _ ≤ M * Real.exp (-r * t) * ‖x₀ - xStar‖ + C * Real.sqrt ε :=
      add_le_add (hz_bound t ht) hxz_t

end InfiniteHorizonPracticalStability

section FiniteDimensionalPracticalStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite-dimensional specialization of
`PaperLib.ODE.homLieBracket_infiniteHorizon_practicalExp`: on any finite-dimensional real normed
space $E$, continuity of $b_i$, $Db_i$, and $D^2 b_i$ automatically yields closed-ball bounds by
compactness, so the explicit boundedness hypothesis is omitted. -/
theorem homLieBracket_infiniteHorizon_practicalExp_finiteDimensional {m : ℕ} {T : ℝ} (hT : 0 < T)
    (b : Fin m → E → E) (hb : ∀ i, ContDiff ℝ 2 (b i))
    (uTilde : Fin m → ℝ → ℝ) (hu_cont : ∀ i, Continuous (uTilde i))
    (hu_per : ∀ i, Function.Periodic (uTilde i) T)
    (hu_mean : ∀ i, ∫ τ in (0 : ℝ)..T, uTilde i τ = 0)
    (xStar : E) (A : E →L[ℝ] E) {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hFLB : ∀ z : E, homLieBracketAvgField b uTilde T z = A (z - xStar))
    (hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (-r * t))
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x₀ ∈ Metric.closedBall xStar r₀,
      ∀ z x : ℝ → E, z 0 = x₀ →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt z (homLieBracketAvgField b uTilde T (z t)) (Set.Ici 0) t) →
      x 0 = x₀ →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (homOscillatoryAffineField b uTilde ε t (x t)) (Set.Ici 0) t) →
      ∀ t ≥ 0,
        ‖x t - z t‖ ≤ C * Real.sqrt ε ∧
          ‖x t - xStar‖ ≤ M * Real.exp (-r * t) * ‖x₀ - xStar‖ + C * Real.sqrt ε := by
  have hb_bdd : ∀ (c : E) (R : ℝ), ∃ B₀ B₁ B₂ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ w ∈ Metric.closedBall c R, ∀ i : Fin m,
        ‖b i w‖ ≤ B₀ ∧ ‖fderiv ℝ (b i) w‖ ≤ B₁ ∧ ‖fderiv ℝ (fderiv ℝ (b i)) w‖ ≤ B₂ := by
    intro c R
    rcases lt_or_ge R 0 with hR | hR
    · refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun w hw _ ↦ ?_⟩
      have h0 : 0 ≤ dist w c := dist_nonneg
      have hw' : dist w c ≤ R := Metric.mem_closedBall.mp hw
      linarith
    · have hcomp : IsCompact (Metric.closedBall c R) := isCompact_closedBall c R
      let ψ : E → ℝ := fun w ↦
        ∑ i : Fin m, (‖b i w‖ + ‖fderiv ℝ (b i) w‖ + ‖fderiv ℝ (fderiv ℝ (b i)) w‖)
      have hψ_cont : Continuous ψ := by
        have h1 : ∀ i : Fin m, Continuous (fun w ↦ ‖fderiv ℝ (b i) w‖) := fun i ↦
          ((hb i).continuous_fderiv (by simp)).norm
        dsimp only [ψ]
        fun_prop
      obtain ⟨wMax, _, hwMax⟩ :=
        hcomp.exists_isMaxOn ⟨c, Metric.mem_closedBall_self hR⟩ hψ_cont.continuousOn
      let B : ℝ := ψ wMax
      have hB_nn : 0 ≤ B := by
        have hc0 : 0 ≤ ψ c := by
          dsimp only [ψ]
          exact Finset.sum_nonneg fun _ _ ↦ by positivity
        exact hc0.trans (hwMax (Metric.mem_closedBall_self hR))
      refine ⟨B, B, B, hB_nn, hB_nn, hB_nn, fun w hw i ↦ ?_⟩
      have hle := Finset.single_le_sum
        (f := fun j : Fin m ↦ ‖b j w‖ + ‖fderiv ℝ (b j) w‖ + ‖fderiv ℝ (fderiv ℝ (b j)) w‖)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)
      have hψ_le : ψ w ≤ B := hwMax hw
      refine ⟨by linarith [norm_nonneg (fderiv ℝ (b i) w),
          norm_nonneg (fderiv ℝ (fderiv ℝ (b i)) w)],
        by linarith [norm_nonneg (b i w), norm_nonneg (fderiv ℝ (fderiv ℝ (b i)) w)],
        by linarith [norm_nonneg (b i w), norm_nonneg (fderiv ℝ (b i) w)]⟩
  exact homLieBracket_infiniteHorizon_practicalExp hT b hb hb_bdd uTilde hu_cont hu_per hu_mean
    xStar A hM hr hFLB hexp hr₀

end FiniteDimensionalPracticalStability

end PaperLib.ODE
