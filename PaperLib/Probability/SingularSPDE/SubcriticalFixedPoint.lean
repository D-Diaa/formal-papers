module

public import PaperLib.Probability.SingularSPDE.SingularModelled
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Hairer's Subcritical Singular SPDE Mild Solutions, Base Cases, and Sharpness

Mild solutions on parabolic space-time slabs $(0, T_{\max}] \times \mathbb{R}^d$, base cases under
standard Lean axioms (zero nonlinearity and classical Volterra contraction), and sharpness
counterexamples under standard Lean axioms (finite-time quadratic Riccati blowup, critical
initial-time blowup $\bar{\eta} \le -\mathfrak{s}_0$, and failure without regularizing gain
$\beta = 0$).

Foundational parabolic space-time geometry, singular modelled spaces
$\mathcal{D}^{\gamma, \eta}_P(\Gamma)$, $\beta$-regularizing kernels, abstract integration,
kernel-admissible models, and strongly locally Lipschitz nonlinearities live in
`PaperLib.Probability.SingularSPDE.SingularModelled`.

## Main declarations

* Mild solutions: `ProbabilityTheory.IsMildSolutionOn`, `ProbabilityTheory.isMildSolutionOn_iff`,
  `ProbabilityTheory.exists_not_isMildSolutionOn_nontrivial`.
* Base cases (under standard Lean axioms):
  `ProbabilityTheory.exists_global_zeroNonlinearity_mildSolution_pure`,
  `ProbabilityTheory.volterraOp`, `ProbabilityTheory.volterraOp_def`,
  `ProbabilityTheory.volterraOp_apply`, `ProbabilityTheory.contractingWith_volterraOp`,
  `ProbabilityTheory.existsUnique_volterra_contraction_pure`.
* Sharpness (under standard Lean axioms):
  `ProbabilityTheory.exists_finiteTimeBlowup_quadratic_volterra`,
  `ProbabilityTheory.not_integrableOn_critical_initial_blowup`,
  `ProbabilityTheory.not_exists_fixedPoint_without_regularizing_gain`.
-/

@[expose] public section

open Finset MeasureTheory TopologicalSpace Filter
open PaperLib.ProbabilityTheory
open scoped Distributions Topology Convolution

namespace ProbabilityTheory

/-! ### Hairer mild solutions on parabolic time slabs -/

section MildSolutions

variable {d : ℕ} {I : Type*} {T : I → Type*}
  [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]

/-- **Hairer mild solution** $u \in \mathcal{D}^{\gamma, \eta}_P(\Gamma)$ on
$(0, T_{\max}] \times \mathbb{R}^d$ solving the $\gamma$-truncated lifting relation and the
reconstructed mild equation $\mathcal{R} u = \mathcal{R} v_0 + \sum_{n \ge 0} K_n *
(\mathbf{1}_+ \mathcal{R}(F u))$, where $R_{\mathrm{src}} = \mathbf{1}_+ \mathcal{R}(F u)$
vanishes on $\{z_0 < 0\}$ and obeys Hairer's Proposition 6.9 boundary scaling bound
$\lambda^{\min(\bar{\eta}, \alpha)}$ on $\{z_0 = 0\}$. -/
def IsMildSolutionOn (s : Fin (d + 1) → ℕ) (deg : I → ℝ) (r : ℕ)
    (P : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)))
    (Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a)))
    (α γ η γBar ηBar Tmax : ℝ) (K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ))
    (Iop : (∀ a, T a) →L[ℝ] (∀ a, T a)) (poly : (Fin (d + 1) → ℕ) → ∀ a, T a)
    (F : ((Fin (d + 1) → ℝ) → ∀ a, T a) → ((Fin (d + 1) → ℝ) → ∀ a, T a))
    (v₀ u : (Fin (d + 1) → ℝ) → ∀ a, T a) : Prop :=
  IsSingularModelledOn s deg Γ γ η Tmax u ∧ IsTruncatedAtOn deg (timeSlab Tmax) γ u ∧
  (∀ z ∈ timeSlab Tmax, ∃ c : (Fin (d + 1) → ℕ) → ℝ, ∀ b : I, deg b < γ →
    u z b - v₀ z b - Iop (F u z) b = (∑ k ∈ polyIndexFinset s γ, c k • poly k) b) ∧
  ∃ Ru Rsrc Rv₀ : 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ),
    HasReconstructionBoundOn s r P (openTimeSlab Tmax) γ u Ru ∧
    HasReconstructionBoundOn s r P (openTimeSlab Tmax) γBar (F u) Rsrc ∧
    (∀ φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ),
      tsupport (φ : (Fin (d + 1) → ℝ) → ℝ) ⊆ { z | z 0 < 0 } → Rsrc φ = 0) ∧
    (∀ Kset : Set (Fin (d + 1) → ℝ), IsCompact Kset → Kset ⊆ { z | z 0 = 0 } →
      ∃ C ≥ (0 : ℝ), ∀ x ∈ Kset, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 →
        ∀ φ, IsUnitBallTestFunction r φ →
          |Rsrc (scaledTestFunction s x hlam φ)| ≤ C * lam ^ (min ηBar α)) ∧
    HasReconstructionBoundOn s r P (openTimeSlab Tmax) γ v₀ Rv₀ ∧
    ∀ φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ),
      tsupport (φ : (Fin (d + 1) → ℝ) → ℝ) ⊆ openTimeSlab Tmax →
      Summable (fun n ↦ Rsrc (adjointKernelTestFunction (K n) φ)) ∧
      Ru φ = Rv₀ φ + ∑' n : ℕ, Rsrc (adjointKernelTestFunction (K n) φ)

/-- Characterization of `IsMildSolutionOn` by singular modelled regularity, truncation,
polynomial-modulo lifting, and the reconstructed mild Duhamel equation. -/
@[grind =] theorem isMildSolutionOn_iff {s : Fin (d + 1) → ℕ} {deg : I → ℝ} {r : ℕ}
    {P : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ))}
    {Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    {α γ η γBar ηBar Tmax : ℝ} {K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)}
    {Iop : (∀ a, T a) →L[ℝ] (∀ a, T a)} {poly : (Fin (d + 1) → ℕ) → ∀ a, T a}
    {F : ((Fin (d + 1) → ℝ) → ∀ a, T a) → ((Fin (d + 1) → ℝ) → ∀ a, T a)}
    {v₀ u : (Fin (d + 1) → ℝ) → ∀ a, T a} :
    IsMildSolutionOn s deg r P Γ α γ η γBar ηBar Tmax K Iop poly F v₀ u ↔
      IsSingularModelledOn s deg Γ γ η Tmax u ∧ IsTruncatedAtOn deg (timeSlab Tmax) γ u ∧
      (∀ z ∈ timeSlab Tmax, ∃ c : (Fin (d + 1) → ℕ) → ℝ, ∀ b : I, deg b < γ →
        u z b - v₀ z b - Iop (F u z) b = (∑ k ∈ polyIndexFinset s γ, c k • poly k) b) ∧
      ∃ Ru Rsrc Rv₀ : 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ),
        HasReconstructionBoundOn s r P (openTimeSlab Tmax) γ u Ru ∧
        HasReconstructionBoundOn s r P (openTimeSlab Tmax) γBar (F u) Rsrc ∧
        (∀ φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ),
          tsupport (φ : (Fin (d + 1) → ℝ) → ℝ) ⊆ { z | z 0 < 0 } → Rsrc φ = 0) ∧
        (∀ Kset : Set (Fin (d + 1) → ℝ), IsCompact Kset → Kset ⊆ { z | z 0 = 0 } →
          ∃ C ≥ (0 : ℝ), ∀ x ∈ Kset, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 →
            ∀ φ, IsUnitBallTestFunction r φ →
              |Rsrc (scaledTestFunction s x hlam φ)| ≤ C * lam ^ (min ηBar α)) ∧
        HasReconstructionBoundOn s r P (openTimeSlab Tmax) γ v₀ Rv₀ ∧
        ∀ φ : 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ),
          tsupport (φ : (Fin (d + 1) → ℝ) → ℝ) ⊆ openTimeSlab Tmax →
          Summable (fun n ↦ Rsrc (adjointKernelTestFunction (K n) φ)) ∧
          Ru φ = Rv₀ φ + ∑' n : ℕ, Rsrc (adjointKernelTestFunction (K n) φ) := Iff.rfl

/-- Negative `[Nontrivial]` witness for `IsMildSolutionOn`: an untruncated nonzero section fails
`IsMildSolutionOn` on the slab $(0, 1] \times \mathbb{R}$. -/
theorem exists_not_isMildSolutionOn_nontrivial :
    ∃ u : (Fin 2 → ℝ) → (Fin 1 → ℝ),
      ¬ IsMildSolutionOn (d := 1) (I := Fin 1) (T := fun _ ↦ ℝ)
        (fun _ ↦ 1) (fun _ ↦ (1 : ℝ)) 0 (fun _ ↦ 0) (fun _ _ ↦ 0)
        0 1 0 0 0 1 (fun _ ↦ 0) 0 (fun _ ↦ 0) (fun _ ↦ 0) 0 u := by
  refine ⟨fun _ _ ↦ 1, fun h ↦ ?_⟩
  have hz : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ timeSlab (1 : ℝ) := ⟨zero_lt_one, le_rfl⟩
  have h0 := h.2.1 _ hz 0 le_rfl
  norm_num at h0

end MildSolutions

/-! ### Base cases (under standard Lean axioms) -/

section StandardAxiomsBaseCases

/-- **Base Case (under standard Lean axioms) 1 (zero nonlinearity)**: when $F \equiv 0$, any
  singular
modelled
initial datum $v_0 \in \mathcal{D}^{\gamma, \eta}_P(\Gamma)$ truncated below $\gamma$ that admits
a local reconstruction $\mathcal{R} v_0$ on every open slab $(0, T_{\max}) \times \mathbb{R}^d$ is
itself a global mild solution ($T_* = \infty$) for every $T_{\max} > 0$. -/
theorem exists_global_zeroNonlinearity_mildSolution_pure {d : ℕ} {I : Type*} {T : I → Type*}
    [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {s : Fin (d + 1) → ℕ} {deg : I → ℝ} {r : ℕ} {α γ η γBar ηBar : ℝ}
    {P : (Fin (d + 1) → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ))}
    {Γ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    {K : ℕ → 𝓓((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ)}
    {Iop : (∀ a, T a) →L[ℝ] (∀ a, T a)} {poly : (Fin (d + 1) → ℕ) → ∀ a, T a}
    {v₀ : (Fin (d + 1) → ℝ) → ∀ a, T a}
    (hv₀ : ∀ Tmax : ℝ, 0 < Tmax →
      IsSingularModelledOn s deg Γ γ η Tmax v₀ ∧
      IsTruncatedAtOn deg (timeSlab Tmax) γ v₀ ∧
      ∃ Rv₀ : 𝓓'((⊤ : Opens (Fin (d + 1) → ℝ)), ℝ),
        HasReconstructionBoundOn s r P (openTimeSlab Tmax) γ v₀ Rv₀) :
    ∀ Tmax : ℝ, 0 < Tmax →
      IsMildSolutionOn s deg r P Γ α γ η γBar ηBar Tmax K Iop poly (fun _ ↦ 0) v₀ v₀ := by
  intro Tmax hT
  obtain ⟨hmod, htrunc, Rv₀, hRv₀⟩ := hv₀ Tmax hT
  refine ⟨hmod, htrunc, fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩, Rv₀, 0, Rv₀, hRv₀,
    hasReconstructionBoundOn_zero s r P (openTimeSlab Tmax) γBar, fun _ _ ↦ rfl,
    fun _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ ↦ by simp⟩, hRv₀,
    fun _ _ ↦ ⟨summable_zero, by simp⟩⟩

/-- The **classical scalar Volterra integral operator**
$(\mathcal{P} u)(t) = v_0(t) + \int_0^t K(t - s) F(u(s))\,ds$ on $C([0, T], \mathbb{R})$ for
continuous $K, F : \mathbb{R} \to \mathbb{R}$ and $T > 0$. -/
noncomputable def volterraOp {T : ℝ} (hT : 0 < T) (K F : ℝ → ℝ)
    (hK : Continuous K) (hF : Continuous F)
    (v₀ u : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t := v₀ t + ∫ s in (0 : ℝ)..(t : ℝ),
    K ((t : ℝ) - s) * F (u ⟨max 0 (min s T), le_max_left _ _, max_le hT.le (min_le_right _ _)⟩)
  continuous_toFun := by
    refine v₀.continuous.add ?_
    let cl : ℝ → Set.Icc (0 : ℝ) T :=
      fun s ↦ ⟨max 0 (min s T), le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
    have hcl : Continuous cl :=
      Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
    let g : ℝ → ℝ := fun s ↦ F (u (cl s))
    have hg_cont : Continuous g := hF.comp (u.continuous.comp hcl)
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hg_cont.continuousOn
    obtain ⟨MK, hMK⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
      hK.continuousOn
    let M : ℝ := max (max Mg 0) (max MK 0)
    have hM0 : 0 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hg_bd : ∀ s ∈ Set.Icc (0 : ℝ) T, |g s| ≤ M := fun s hs ↦
      (by simpa [Real.norm_eq_abs] using hMg s hs : |g s| ≤ Mg).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    have hK_bd : ∀ r ∈ Set.Icc (-T) T, |K r| ≤ M := fun r hr ↦
      (by simpa [Real.norm_eq_abs] using hMK r hr : |K r| ≤ MK).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hK_unif : UniformContinuousOn K (Set.Icc (-T) T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hK.continuousOn
    rw [Metric.continuous_iff]; intro t₁ ε hε
    have hdenom_pos : 0 < 2 * (T * M + 1) := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hK_unif
      (ε / (2 * (T * M + 1))) (div_pos hε hdenom_pos)
    let δ₂ : ℝ := ε / (2 * (M * M + 1))
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos (by positivity), fun t₂ ht₂ ↦ ?_⟩
    have hdist_val : |(t₂ : ℝ) - (t₁ : ℝ)| < min δ₁ δ₂ := by
      simpa [Subtype.dist_eq, Real.dist_eq] using ht₂
    have hint : ∀ (r a b : ℝ), IntervalIntegrable (fun s ↦ K (r - s) * g s) volume a b :=
      fun r a b ↦
        ((hK.comp (continuous_const.sub continuous_id)).mul hg_cont).intervalIntegrable a b
    have hsplit : (∫ s in (0 : ℝ)..(t₂ : ℝ), K ((t₂ : ℝ) - s) * g s) -
        (∫ s in (0 : ℝ)..(t₁ : ℝ), K ((t₁ : ℝ) - s) * g s) =
        (∫ s in (0 : ℝ)..(t₁ : ℝ), (K ((t₂ : ℝ) - s) - K ((t₁ : ℝ) - s)) * g s) +
        (∫ s in (t₁ : ℝ)..(t₂ : ℝ), K ((t₂ : ℝ) - s) * g s) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ 0 t₁) (hint _ t₁ t₂)]
      have hsub : (∫ s in (0 : ℝ)..(t₁ : ℝ), K ((t₂ : ℝ) - s) * g s) -
          (∫ s in (0 : ℝ)..(t₁ : ℝ), K ((t₁ : ℝ) - s) * g s) =
          ∫ s in (0 : ℝ)..(t₁ : ℝ), (K ((t₂ : ℝ) - s) - K ((t₁ : ℝ) - s)) * g s := by
        rw [← intervalIntegral.integral_sub (hint _ 0 t₁) (hint _ 0 t₁)]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      linarith
    have hterm1 : |∫ s in (0 : ℝ)..(t₁ : ℝ), (K ((t₂ : ℝ) - s) - K ((t₁ : ℝ) - s)) * g s| ≤
        (ε / (2 * (T * M + 1))) * M * T := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ (K ((t₂ : ℝ) - s) - K ((t₁ : ℝ) - s)) * g s)
        (C := (ε / (2 * (T * M + 1))) * M) (a := (0 : ℝ)) (b := (t₁ : ℝ)) fun s hs ↦ ?_
      · rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t₁.2.1] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left t₁.2.2 (by positivity))
      · rw [Set.uIoc_of_le t₁.2.1] at hs
        have hr₁ : (t₁ : ℝ) - s ∈ Set.Icc (-T) T :=
          ⟨by linarith [t₁.2.1, hs.2, t₁.2.2], by linarith [t₁.2.2, hs.1]⟩
        have hr₂ : (t₂ : ℝ) - s ∈ Set.Icc (-T) T :=
          ⟨by linarith [t₂.2.1, hs.2, t₁.2.2], by linarith [t₂.2.2, hs.1]⟩
        have hd : dist ((t₂ : ℝ) - s) ((t₁ : ℝ) - s) < δ₁ := by
          rw [Real.dist_eq]; simpa [sub_sub_sub_cancel_right] using
            lt_of_lt_of_le hdist_val (min_le_left _ _)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by simpa [Real.dist_eq] using (hδ₁ _ hr₂ _ hr₁ hd).le)
          (hg_bd s ⟨hs.1.le, hs.2.trans t₁.2.2⟩) (abs_nonneg _) (by positivity)
    have hterm2 : |∫ s in (t₁ : ℝ)..(t₂ : ℝ), K ((t₂ : ℝ) - s) * g s| ≤
        M * M * |(t₂ : ℝ) - (t₁ : ℝ)| := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ K ((t₂ : ℝ) - s) * g s) (C := M * M) (a := (t₁ : ℝ)) (b := (t₂ : ℝ))
        fun s hs ↦ ?_
      · rwa [Real.norm_eq_abs] at hle
      · have hs_mem : s ∈ Set.Icc (0 : ℝ) T := by
          rcases le_total (t₁ : ℝ) (t₂ : ℝ) with h12 | h21
          · rw [Set.uIoc_of_le h12] at hs; exact ⟨t₁.2.1.trans hs.1.le, hs.2.trans t₂.2.2⟩
          · rw [Set.uIoc_of_ge h21] at hs; exact ⟨t₂.2.1.trans hs.1.le, hs.2.trans t₁.2.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hK_bd _ ⟨by linarith [t₂.2.1, hs_mem.2], by linarith [t₂.2.2, hs_mem.1]⟩)
          (hg_bd s hs_mem) (abs_nonneg _) hM0
    have h1_lt : (ε / (2 * (T * M + 1))) * M * T < ε / 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ hdenom_pos two_pos]; nlinarith
    have h2_lt : M * M * |(t₂ : ℝ) - (t₁ : ℝ)| < ε / 2 := by
      have hd2 : |(t₂ : ℝ) - (t₁ : ℝ)| ≤ δ₂ := (lt_of_lt_of_le hdist_val (min_le_right _ _)).le
      calc M * M * |(t₂ : ℝ) - (t₁ : ℝ)| ≤ M * M * δ₂ :=
            mul_le_mul_of_nonneg_left hd2 (mul_nonneg hM0 hM0)
        _ < ε / 2 := by
            dsimp only [δ₂]
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M * M + 1)) two_pos]
            nlinarith
    rw [Real.dist_eq, hsplit]; exact (abs_add_le _ _).trans_lt (by linarith)

/-- Definitional unfolding of `volterraOp`. -/
lemma volterraOp_def {T : ℝ} (hT : 0 < T) (K F : ℝ → ℝ) (hK : Continuous K) (hF : Continuous F)
    (v₀ u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    volterraOp hT K F hK hF v₀ u t = v₀ t + ∫ s in (0 : ℝ)..(t : ℝ), K ((t : ℝ) - s) *
      F (u ⟨max 0 (min s T), le_max_left _ _, max_le hT.le (min_le_right _ _)⟩) := rfl

/-- Evaluation of `volterraOp` at time $t \in [0, T]$. -/
@[simp, grind =] theorem volterraOp_apply {T : ℝ} (hT : 0 < T) (K F : ℝ → ℝ) (hK : Continuous K)
    (hF : Continuous F) (v₀ u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    volterraOp hT K F hK hF v₀ u t = v₀ t + ∫ s in (0 : ℝ)..(t : ℝ), K ((t : ℝ) - s) *
      F (u ⟨max 0 (min s T), le_max_left _ _, max_le hT.le (min_le_right _ _)⟩) := rfl

/-- The Volterra operator `volterraOp` is a strict contraction on $C([0, T], \mathbb{R})$ with
factor $M_K L T < 1$. -/
theorem contractingWith_volterraOp {T M_K L : ℝ} (hT : 0 < T) (hMK : 0 ≤ M_K) (hL : 0 ≤ L)
    {K F : ℝ → ℝ} (hK : Continuous K) (hK_bd : ∀ r, |K r| ≤ M_K)
    (hF_lip : ∀ x y, |F x - F y| ≤ L * |x - y|) (hF_cont : Continuous F)
    (hcontract : M_K * L * T < 1) (v₀ : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ContractingWith ⟨M_K * L * T, mul_nonneg (mul_nonneg hMK hL) hT.le⟩
      (volterraOp hT K F hK hF_cont v₀) := by
  refine ⟨by exact_mod_cast hcontract, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  change dist (volterraOp hT K F hK hF_cont v₀ u₁) (volterraOp hT K F hK hF_cont v₀ u₂) ≤
    M_K * L * T * dist u₁ u₂
  rw [ContinuousMap.dist_le (mul_nonneg (mul_nonneg (mul_nonneg hMK hL) hT.le) dist_nonneg)]
  intro t
  let cl : ℝ → Set.Icc (0 : ℝ) T :=
    fun s ↦ ⟨max 0 (min s T), le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hcl : Continuous cl :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  rw [Real.dist_eq, volterraOp_apply, volterraOp_apply, add_sub_add_left_eq_sub]
  have hint : ∀ u : C(Set.Icc (0 : ℝ) T, ℝ),
      IntervalIntegrable (fun s ↦ K ((t : ℝ) - s) * F (u (cl s))) volume 0 (t : ℝ) := fun u ↦
    ((hK.comp (continuous_const.sub continuous_id)).mul
      (hF_cont.comp (u.continuous.comp hcl))).intervalIntegrable _ _
  change |(∫ s in (0 : ℝ)..(t : ℝ), K ((t : ℝ) - s) * F (u₁ (cl s))) -
      (∫ s in (0 : ℝ)..(t : ℝ), K ((t : ℝ) - s) * F (u₂ (cl s)))| ≤ _
  rw [← intervalIntegral.integral_sub (hint u₁) (hint u₂)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s ↦ K ((t : ℝ) - s) * F (u₁ (cl s)) - K ((t : ℝ) - s) * F (u₂ (cl s)))
    (C := M_K * L * dist u₁ u₂) (a := (0 : ℝ)) (b := (t : ℝ)) fun s _ ↦ ?_
  · rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.2.1] at hle
    exact hle.trans (by
      calc M_K * L * dist u₁ u₂ * (t : ℝ) ≤ M_K * L * dist u₁ u₂ * T :=
            mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg (mul_nonneg hMK hL) dist_nonneg)
        _ = M_K * L * T * dist u₁ u₂ := by ring)
  · rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    have hFdist : |F (u₁ (cl s)) - F (u₂ (cl s))| ≤ L * dist u₁ u₂ :=
      (hF_lip _ _).trans (mul_le_mul_of_nonneg_left (by
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := u₁) (g := u₂) (cl s)) hL)
    exact (mul_le_mul (hK_bd _) hFdist (abs_nonneg _) hMK).trans (by ring_nf; rfl)

/-- **Base Case (under standard Lean axioms) 2 (classical Volterra contraction & Lipschitz
stability)**: on
$C([0, T], \mathbb{R})$ with $M_K L T < 1$, the Volterra fixed-point equation admits a unique
solution $u_*$, with $\|u_1 - u_2\|_\infty \le (1 - M_K L T)^{-1} \|v_1 - v_2\|_\infty$. -/
theorem existsUnique_volterra_contraction_pure {T M_K L : ℝ} (hT : 0 < T) (hMK : 0 ≤ M_K)
    (hL : 0 ≤ L) {K F : ℝ → ℝ} (hK : Continuous K) (hK_bd : ∀ r, |K r| ≤ M_K)
    (hF_lip : ∀ x y, |F x - F y| ≤ L * |x - y|) (hcontract : M_K * L * T < 1) :
    have hF_cont : Continuous F :=
      (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
        simp only [Real.dist_eq]; exact hF_lip x y).continuous
    (∀ v₀ : C(Set.Icc (0 : ℝ) T, ℝ), ∃! u : C(Set.Icc (0 : ℝ) T, ℝ),
      volterraOp hT K F hK hF_cont v₀ u = u) ∧
    (∀ v₁ v₂ u₁ u₂ : C(Set.Icc (0 : ℝ) T, ℝ),
      volterraOp hT K F hK hF_cont v₁ u₁ = u₁ → volterraOp hT K F hK hF_cont v₂ u₂ = u₂ →
      dist u₁ u₂ ≤ (1 - M_K * L * T)⁻¹ * dist v₁ v₂) := by
  have hF_cont : Continuous F :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
      simp only [Real.dist_eq]; exact hF_lip x y).continuous
  refine ⟨fun v₀ ↦ ?_, fun v₁ v₂ u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  · have hcw := contractingWith_volterraOp hT hMK hL hK hK_bd hF_lip hF_cont hcontract v₀
    exact ⟨hcw.fixedPoint _, hcw.fixedPoint_isFixedPt, fun u hu ↦ hcw.fixedPoint_unique hu⟩
  · have hcw₁ := contractingWith_volterraOp hT hMK hL hK hK_bd hF_lip hF_cont hcontract v₁
    have hstep1 : dist (volterraOp hT K F hK hF_cont v₁ u₂) (volterraOp hT K F hK hF_cont v₂ u₂) ≤
        dist v₁ v₂ := by
      rw [ContinuousMap.dist_le dist_nonneg]; intro t
      rw [Real.dist_eq, volterraOp_apply, volterraOp_apply, add_sub_add_right_eq_sub]
      simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := v₁) (g := v₂) t
    have hstep2 : dist u₁ u₂ ≤ dist v₁ v₂ + M_K * L * T * dist u₁ u₂ := by
      have htri := dist_triangle (volterraOp hT K F hK hF_cont v₁ u₁)
        (volterraOp hT K F hK hF_cont v₁ u₂) (volterraOp hT K F hK hF_cont v₂ u₂)
      have h1 : dist (volterraOp hT K F hK hF_cont v₁ u₁) (volterraOp hT K F hK hF_cont v₁ u₂) ≤
          M_K * L * T * dist u₁ u₂ := hcw₁.2.dist_le_mul u₁ u₂
      rw [hu₁] at htri h1; rw [hu₂] at htri hstep1; linarith
    have hpos : 0 < 1 - M_K * L * T := sub_pos.mpr hcontract
    have hmul : (1 - M_K * L * T) * dist u₁ u₂ ≤ dist v₁ v₂ := by linarith
    calc dist u₁ u₂ = (1 - M_K * L * T)⁻¹ * ((1 - M_K * L * T) * dist u₁ u₂) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (1 - M_K * L * T)⁻¹ * dist v₁ v₂ :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)

end StandardAxiomsBaseCases

/-! ### Sharpness counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

/-- **Sharpness (under standard Lean axioms) 1 (finite-time blowup)**: for every $c > 0$, the
quadratic Volterra
equation $u(t) = c + \int_0^t u(s)^2\,ds$ is solved explicitly on $[0, c^{-1})$ by
$u(t) = c / (1 - ct)$, blows up to $+\infty$ as $t \to (c^{-1})^-$, and admits **no** continuous
solution on $[0, c^{-1}]$. -/
theorem exists_finiteTimeBlowup_quadratic_volterra {c : ℝ} (hc : 0 < c) :
    (∀ T : ℝ, 0 ≤ T → T < c⁻¹ → ∀ t ∈ Set.Icc 0 T,
      c / (1 - c * t) = c + ∫ s in (0 : ℝ)..t, (c / (1 - c * s)) ^ 2) ∧
    Tendsto (fun t : ℝ ↦ c / (1 - c * t)) (𝓝[<] c⁻¹) atTop ∧
    ¬ ∃ u : ℝ → ℝ, ContinuousOn u (Set.Icc 0 c⁻¹) ∧
      ∀ t ∈ Set.Icc 0 c⁻¹, u t = c + ∫ s in (0 : ℝ)..t, (u s) ^ 2 := by
  refine ⟨fun T _ hT t ht ↦ ?_, ?_, ?_⟩
  · have hden_pos : ∀ s ∈ Set.uIcc (0 : ℝ) t, 0 < 1 - c * s := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      have : c * s < 1 := (mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hc.le).trans_lt
        (by simpa [mul_inv_cancel₀ hc.ne'] using mul_lt_mul_of_pos_left hT hc)
      linarith
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ c / (1 - c * r)) ((c / (1 - c * s)) ^ 2) s := fun s hs ↦ by
      have hne : 1 - c * s ≠ 0 := (hden_pos s hs).ne'
      have hlin : HasDerivAt (fun r : ℝ ↦ 1 - c * r) (-c) s := by
        simpa using ((hasDerivAt_id s).const_mul c).const_sub (1 : ℝ)
      convert (hasDerivAt_const s c).div hlin hne using 1; field_simp [hne]; ring
    have hcont : ContinuousOn (fun s : ℝ ↦ (c / (1 - c * s)) ^ 2) (Set.uIcc 0 t) :=
      ((continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun s hs ↦ (hden_pos s hs).ne').pow 2)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simp only [mul_zero, sub_zero, div_one] at hint; linarith
  · have hlin : Tendsto (fun t : ℝ ↦ 1 - c * t) (𝓝[<] c⁻¹) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Tendsto (fun t : ℝ ↦ 1 - c * t) (𝓝 c⁻¹) (𝓝 (1 - c * c⁻¹)) :=
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.tendsto
        rw [mul_inv_cancel₀ hc.ne', sub_self] at hcont; exact hcont.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t < c⁻¹)
        have : c * t < 1 := by simpa [mul_inv_cancel₀ hc.ne'] using mul_lt_mul_of_pos_left ht hc
        change 0 < 1 - c * t; linarith
    exact (Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hlin)).congr
      fun t ↦ by simp [div_eq_mul_inv]
  · rintro ⟨u, hu_cont, hu_eq⟩
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc
    have hu_pos : ∀ t ∈ Set.Icc (0 : ℝ) c⁻¹, 0 < u t := fun t ht ↦ by
      rw [hu_eq t ht]
      linarith [intervalIntegral.integral_nonneg (μ := volume) ht.1 fun s _ ↦ sq_nonneg (u s)]
    let g : ℝ → ℝ := fun t ↦ (u t)⁻¹ + t
    have hg_cont : ContinuousOn g (Set.Icc 0 c⁻¹) :=
      (hu_cont.inv₀ fun t ht ↦ (hu_pos t ht).ne').add continuousOn_id
    have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) c⁻¹, HasDerivAt g 0 t := fun t ht ↦ by
      have ht_mem : t ∈ Set.Icc (0 : ℝ) c⁻¹ := ⟨ht.1.le, ht.2.le⟩
      have hint : IntervalIntegrable (fun s ↦ (u s) ^ 2) volume 0 t :=
        ((hu_cont.pow 2).mono (by
          rw [Set.uIcc_of_le ht.1.le]; exact Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable
      have hu_at := (hu_cont.pow 2).continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hsm : StronglyMeasurableAtFilter (fun s ↦ (u s) ^ 2) (𝓝 t) volume :=
        ((hu_cont.pow 2).mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
      have hu_deriv : HasDerivAt u ((u t) ^ 2) t :=
        ((intervalIntegral.integral_hasDerivAt_right hint hsm hu_at).const_add
          c).congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hu_eq)
      have hsum := (hu_deriv.inv (hu_pos t ht_mem).ne').add (hasDerivAt_id t)
      rwa [neg_div, div_self (pow_ne_zero 2 (hu_pos t ht_mem).ne'), neg_add_cancel] at hsum
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hc_inv_pos hg_cont hg_deriv
    have h0 : (g c⁻¹ - g 0) / (c⁻¹ - 0) = 0 := hslope.symm
    rw [sub_zero, div_eq_zero_iff] at h0
    have hg_eq : g c⁻¹ = g 0 := sub_eq_zero.mp (h0.resolve_right hc_inv_pos.ne')
    have hu0 : u 0 = c := by simpa using hu_eq 0 ⟨le_rfl, hc_inv_pos.le⟩
    dsimp only [g] at hg_eq; rw [hu0, add_zero] at hg_eq
    exact (inv_pos.mpr (hu_pos c⁻¹ ⟨hc_inv_pos.le, le_rfl⟩)).ne' (by linarith)

/-- **Sharpness (under standard Lean axioms) 2 (critical initial-time blowup)**: at or below
  Hairer's
integrability
threshold $\bar{\eta} \le -\mathfrak{s}_0$ (with $\mathfrak{s}_0 > 0$), the singular initial-time
profile $t \mapsto t^{\bar{\eta} / \mathfrak{s}_0}$ is **not** integrable on $(0, 1]$. -/
theorem not_integrableOn_critical_initial_blowup {s₀ : ℕ} (hs₀ : 0 < s₀) {ηBar : ℝ}
    (hη : ηBar ≤ -(s₀ : ℝ)) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (ηBar / (s₀ : ℝ))) (Set.Ioc 0 1) volume := by
  intro hint
  have hexp : ηBar / (s₀ : ℝ) ≤ -1 := by rw [div_le_iff₀ (Nat.cast_pos.mpr hs₀)]; linarith
  have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc (0 : ℝ) 1) volume := by
    refine hint.mono' (measurable_id.inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1), ← Real.rpow_neg_one t]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hexp
  have hII := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_int
  rcases (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)).mp hII with h01 | h0mem
  · exact zero_ne_one h01
  · exact h0mem (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)

/-- **Sharpness (under standard Lean axioms) 3 (failure without regularizing gain $\beta = 0$)**:
  the
$1$-Lipschitz
affine map $F(u) = u + 1$ is locally Lipschitz on $\mathcal{D}^{\gamma, \eta}_P(\Gamma^0)$ at
$\bar{\gamma} = \gamma$, $\bar{\eta} = \eta$ (corresponding to $\beta = 0$), yet $u = F(u) + 0$
has **no** solution. -/
theorem not_exists_fixedPoint_without_regularizing_gain (d : ℕ) (s : Fin (d + 1) → ℕ)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η) :
    let F : ((Fin (d + 1) → ℝ) → Fin 1 → ℝ) → ((Fin (d + 1) → ℝ) → Fin 1 → ℝ) :=
      fun u z a ↦ u z a + 1
    IsLocallyLipschitzOnSingularModelled s (fun _ : Fin 1 ↦ (0 : ℝ))
      (zeroOrderModelGamma (d + 1)) γ η γ η F ∧
    ¬ ∃ u : (Fin (d + 1) → ℝ) → Fin 1 → ℝ, u = F u + 0 := by
  intro F
  refine ⟨fun _ _ R _ ↦ ⟨max (R + 1) 1, le_trans zero_le_one (le_max_right _ _),
    fun Tmax _ _ ↦ ⟨fun u hu _ ↦ ⟨?_, fun _ _ _ ha ↦ (not_le_of_gt hγ ha).elim⟩,
      fun u v δ _ _ _ _ hdiff ↦ ?_⟩⟩, ?_⟩
  · have h1 : HasSingularModelledBoundOn s (fun _ : Fin 1 ↦ (0 : ℝ))
        (zeroOrderModelGamma (d + 1)) γ η Tmax 1 (fun _ _ ↦ (1 : ℝ)) := by
      refine ⟨zero_le_one, fun z _ _ _ ↦ by simp [min_eq_right hη], fun z _ w _ _ _ _ ↦ ?_⟩
      simp only [zeroOrderModelGamma_apply, sub_self, norm_zero, one_mul]
      exact mul_nonneg (Real.rpow_nonneg (scaledDist_nonneg s z w) _)
        (Real.rpow_nonneg (le_min (hyperplaneDist_nonneg s z) (hyperplaneDist_nonneg s w)) _)
    exact (hu.add h1).mono_const (le_max_left _ _)
  · have heq : F u - F v = u - v := by ext z a; simp [F]
    rw [heq]
    exact hdiff.mono_const (by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (le_max_right (R + 1) 1) hdiff.1)
  · rintro ⟨u, hu⟩
    have h0 := congrFun (congrFun hu 0) 0
    simp only [F, Pi.add_apply, Pi.zero_apply, add_zero] at h0; linarith

end SharpnessCounterexamples

end ProbabilityTheory
