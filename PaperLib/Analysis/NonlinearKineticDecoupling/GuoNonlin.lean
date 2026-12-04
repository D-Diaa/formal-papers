module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoCoercive

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Regularized Bilinear Collision Operators and Finite-Order Differentiation

1. Radial relative-velocity cutoff $\theta_R(z) = (1 + \lVert z \rVert^2 / R^2)^{-\gamma/2}$,
   generalized bilinear collision operators `guoGammaRawWith`, `guoGammaWith`, and the
   translation-shifted operator `guoGammaPhaseShiftOp`.
2. Finite-order phase-space bounded derivative predicate `HasPhaseBoundedDerivs d k g` and
   its derivation from `IsPhaseSmooth d (k + d + 2) g` with finite $H^{k + d + 2}$ norm.
3. Exact `(u, v)` differentiation under the integral, `IsPhaseSmooth d k` propagation, and
   multi-index Leibniz expansion of `phasePartialDeriv α β (guoGammaWith d γ b θ g h)`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Cutoff Multiplier $\theta_R$ and Generalized Bilinear Operators -/

section CutoffAndBilinear

/-- Radial relative-velocity cutoff multiplier $\theta_R(z) = (1 + \|z\|^2 / R^2)^{-\gamma / 2}$
used to make $\Gamma_R$ bounded on unweighted $H^k$ while keeping estimates uniform in $R \ge 1$. -/
noncomputable def thetaR {d : ℕ} (γ R : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖z‖ ^ 2 / R ^ 2) ^ (-γ / 2)

@[simp]
lemma thetaR_def {d : ℕ} (γ R : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    thetaR γ R z = (1 + ‖z‖ ^ 2 / R ^ 2) ^ (-γ / 2) := rfl

lemma thetaR_pos {d : ℕ} (γ R : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 < thetaR γ R z := by
  dsimp only [thetaR]
  exact Real.rpow_pos_of_pos (by positivity) _

lemma thetaR_nonneg {d : ℕ} (γ R : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ thetaR γ R z :=
  (thetaR_pos γ R z).le

lemma thetaR_le_one {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (R : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    thetaR γ R z ≤ 1 := by
  dsimp only [thetaR]
  refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
  have : 0 ≤ ‖z‖ ^ 2 / R ^ 2 := by positivity
  linarith

lemma thetaR_neg {d : ℕ} (γ R : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    thetaR γ R (-z) = thetaR γ R z := by
  simp only [thetaR, norm_neg]

lemma measurable_thetaR {d : ℕ} (γ R : ℝ) :
    Measurable (thetaR (d := d) γ R) := by
  have hc : Continuous (thetaR (d := d) γ R) := by
    refine Continuous.rpow_const ?_ fun z ↦ Or.inl (by positivity)
    exact continuous_const.add ((continuous_norm.pow 2).div_const _)
  exact hc.measurable

lemma norm_rpow_mul_thetaR_le {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) {R : ℝ} (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ^ γ * thetaR γ R z ≤ R ^ γ := by
  by_cases hz : z = 0
  · subst hz
    simp only [norm_zero, thetaR, zero_pow two_ne_zero, zero_div, add_zero, Real.one_rpow, mul_one]
    by_cases hγz : γ = 0
    · subst hγz; simp
    · rw [Real.zero_rpow hγz]
      exact Real.rpow_nonneg hR.le γ
  · have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hbase : ‖z‖ ^ 2 ≤ R ^ 2 * (1 + ‖z‖ ^ 2 / R ^ 2) := by
      have hR2 : R ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
      calc ‖z‖ ^ 2 = R ^ 2 * (‖z‖ ^ 2 / R ^ 2) := by field_simp [hR2]
        _ ≤ R ^ 2 * (1 + ‖z‖ ^ 2 / R ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg R)
    have hr := Real.rpow_le_rpow (sq_nonneg _) hbase (by linarith : 0 ≤ γ / 2)
    have h1 : (‖z‖ ^ (2 : ℕ)) ^ (γ / 2) = ‖z‖ ^ γ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hzp.le, Nat.cast_ofNat,
        show (2 : ℝ) * (γ / 2) = γ by ring]
    have h2 : (R ^ (2 : ℕ)) ^ (γ / 2) = R ^ γ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, Nat.cast_ofNat,
        show (2 : ℝ) * (γ / 2) = γ by ring]
    rw [h1, Real.mul_rpow (sq_nonneg R) (by positivity), h2] at hr
    have hpos_th : 0 < (1 + ‖z‖ ^ 2 / R ^ 2) ^ (γ / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hinv : thetaR γ R z = ((1 + ‖z‖ ^ 2 / R ^ 2) ^ (γ / 2))⁻¹ := by
      dsimp only [thetaR]
      rw [show (-γ / 2 : ℝ) = -(γ / 2) by ring, Real.rpow_neg (by positivity)]
    rw [hinv]
    calc ‖z‖ ^ γ * ((1 + ‖z‖ ^ 2 / R ^ 2) ^ (γ / 2))⁻¹
        ≤ (R ^ γ * (1 + ‖z‖ ^ 2 / R ^ 2) ^ (γ / 2)) * ((1 + ‖z‖ ^ 2 / R ^ 2) ^ (γ / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hr (inv_nonneg.mpr hpos_th.le)
      _ = R ^ γ := by field_simp [hpos_th.ne']

/-- Unsymmetrized quadratic Boltzmann perturbation operator with radial relative-velocity
weight $\theta(v - v_*)$. When $\theta \equiv 1$, this equals `guoGammaRaw`. -/
noncomputable def guoGammaRawWith (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ vStar : EuclideanSpace ℝ (Fin d),
    ∫ uω : EuclideanSpace ℝ (Fin d),
      gradCutoffKernel γ (symCutoffProfile b) (v - vStar) uω * θ (v - vStar) *
        Real.sqrt (standardMaxwellian d vStar) *
        (g (elasticPostVel v vStar uω) * h (elasticPostVelStar v vStar uω) -
          g v * h vStar) ∂sphereSurfaceMeasure d

/-- Symmetrized quadratic Boltzmann perturbation operator with radial relative-velocity
weight $\theta(v - v_*)$. When $\theta \equiv 1$, this equals `guoGamma`. -/
noncomputable def guoGammaWith (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (guoGammaRawWith d γ b θ g h v + guoGammaRawWith d γ b θ h g v) / 2

@[simp]
lemma guoGammaRawWith_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaRawWith d γ b θ g h v =
      ∫ vStar : EuclideanSpace ℝ (Fin d),
        ∫ uω : EuclideanSpace ℝ (Fin d),
          gradCutoffKernel γ (symCutoffProfile b) (v - vStar) uω * θ (v - vStar) *
            Real.sqrt (standardMaxwellian d vStar) *
            (g (elasticPostVel v vStar uω) * h (elasticPostVelStar v vStar uω) -
              g v * h vStar) ∂sphereSurfaceMeasure d := rfl

@[simp]
lemma guoGammaWith_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaWith d γ b θ g h v =
      (guoGammaRawWith d γ b θ g h v + guoGammaRawWith d γ b θ h g v) / 2 := rfl

lemma guoGammaRawWith_one (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaRawWith d γ b (fun _ ↦ 1) g h v = guoGammaRaw d γ b g h v := by
  simp_rw [guoGammaRawWith_def, mul_one]
  rfl

lemma guoGammaWith_one (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaWith d γ b (fun _ ↦ 1) g h v = guoGamma d γ b g h v := by
  rw [guoGammaWith_def, guoGammaRawWith_one, guoGammaRawWith_one]
  rfl

lemma guoGammaWith_symm (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaWith d γ b θ g h v = guoGammaWith d γ b θ h g v := by
  simp only [guoGammaWith]; ring

lemma guoGammaWith_self (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaWith d γ b θ h h v = guoGammaRawWith d γ b θ h h v := by
  simp only [guoGammaWith]; ring

/-- Phase-space translation-shifted trilinear collision operator with radial cutoff $\theta$:
$(x, v) \mapsto \iint \lVert w \rVert^\gamma \varphi(\langle w, \omega \rangle / \lVert w \rVert)
\theta(w) f_1(v - w) A(x, v - a(w, \omega)) B(x, v - b_0(w, \omega))\, dw\, d\omega$. -/
noncomputable def guoGammaPhaseShiftOp (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
      (f₁ (v - p.1) * A x (v - a p.1 p.2) * B x (v - b₀ p.1 p.2))
    ∂(volume.prod (sphereSurfaceMeasure d))

@[simp]
lemma guoGammaPhaseShiftOp_def (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B x v =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
          (f₁ (v - p.1) * A x (v - a p.1 p.2) * B x (v - b₀ p.1 p.2))
        ∂(volume.prod (sphereSurfaceMeasure d)) := rfl

/-- Canonical gain shift displacement
$a_{\mathrm{gain}}(w, \omega) = \langle w, \omega \rangle \omega$. -/
noncomputable def gainShiftA (d : ℕ) (w uω : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (inner ℝ w uω) • uω

@[simp]
lemma gainShiftA_def (d : ℕ) (w uω : EuclideanSpace ℝ (Fin d)) :
    gainShiftA d w uω = (inner ℝ w uω) • uω := rfl

/-- Canonical gain shift displacement
$b_{\mathrm{gain}}(w, \omega) = w - \langle w, \omega \rangle \omega$. -/
noncomputable def gainShiftB (d : ℕ) (w uω : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  w - (inner ℝ w uω) • uω

@[simp]
lemma gainShiftB_def (d : ℕ) (w uω : EuclideanSpace ℝ (Fin d)) :
    gainShiftB d w uω = w - (inner ℝ w uω) • uω := rfl

lemma continuous_gainShiftA (d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gainShiftA d p.1 p.2) :=
  (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul continuous_snd

lemma continuous_gainShiftB (d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gainShiftB d p.1 p.2) :=
  continuous_fst.sub (continuous_gainShiftA d)

end CutoffAndBilinear

/-! ### Section 2: Finite-Order Phase-Space Bounded Derivatives -/

section PhaseBoundedDerivs

lemma phasePartialDeriv_comp_phasePartialDeriv {d : ℕ}
    (α' β' α β : Fin d → ℕ)
    {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d (∑ i, α' i + ∑ i, β' i + (∑ i, α i + ∑ i, β i) + 1 : ℕ) f) :
    phasePartialDeriv α' β' (phasePartialDeriv α β f) =
      phasePartialDeriv (α' + α) (β' + β) f := by
  suffices hs : ∀ (m : ℕ) (γ δ : Fin d → ℕ), ∑ i, γ i + ∑ i, δ i = m →
      ∀ {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d (m + (∑ i, α i + ∑ i, β i) + 1 : ℕ) g →
        phasePartialDeriv γ δ (phasePartialDeriv α β g) =
          phasePartialDeriv (γ + α) (δ + β) g from
    hs (∑ i, α' i + ∑ i, β' i) α' β' rfl hf
  intro m
  induction m with
  | zero =>
    intro γ δ hm g _
    have hγ : γ = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, γ i = 0)) i (Finset.mem_univ i)
    have hδ : δ = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, δ i = 0)) i (Finset.mem_univ i)
    subst hγ; subst hδ
    simp only [zero_add, phasePartialDeriv_zero_zero]
  | succ m ihm =>
    intro γ δ hm g hg
    by_cases hδ_pos : 0 < ∑ i, δ i
    · obtain ⟨j, δ', hδ_eq, hsum_δ⟩ := exists_split_multiIndex
        (by omega : ∑ i, δ i = (∑ i, δ i - 1) + 1)
      have hsum_rem : ∑ i, γ i + ∑ i, δ' i = m := by omega
      have hg' : IsPhaseSmooth d (m + (∑ i, α i + ∑ i, β i) + 1 : ℕ) g :=
        hg.of_le (by exact_mod_cast (by omega : m + (∑ i, α i + ∑ i, β i) + 1 ≤
          m + 1 + (∑ i, α i + ∑ i, β i) + 1))
      have ih_eq := ihm γ δ' hsum_rem hg'
      have hcd1 : IsPhaseSmooth d (∑ i, γ i + ∑ i, δ' i + 2 : ℕ) (phasePartialDeriv α β g) :=
        IsPhaseSmooth.phasePartialDeriv_smooth α β
          (hg.of_le (by exact_mod_cast (by omega :
            (∑ i, γ i + ∑ i, δ' i + 2) + ∑ i, α i + ∑ i, β i ≤
              m + 1 + (∑ i, α i + ∑ i, β i) + 1)))
      have hcd2 : IsPhaseSmooth d (∑ i, (γ + α) i + ∑ i, (δ' + β) i + 2 : ℕ) g :=
        hg.of_le (by exact_mod_cast (show
          ∑ i, (γ + α) i + ∑ i, (δ' + β) i + 2 ≤ m + 1 + (∑ i, α i + ∑ i, β i) + 1 by
            simp only [Pi.add_apply, Finset.sum_add_distrib]; omega))
      rw [hδ_eq, phasePartialDeriv_add_single_right γ δ' j hcd1, ih_eq]
      have hsum_r : (δ' + Pi.single j 1) + β = (δ' + β) + Pi.single j 1 := by
        ext i; dsimp only [Pi.add_apply]; ring
      rw [hsum_r, ← phasePartialDeriv_add_single_right (γ + α) (δ' + β) j hcd2]
    · have hγ_pos : ∑ i, γ i = m + 1 := by omega
      obtain ⟨i, γ', hγ_eq, hsum_γ⟩ := exists_split_multiIndex hγ_pos
      have hδ0 : δ = 0 := by
        ext r; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ r, δ r = 0)) r (Finset.mem_univ r)
      subst hδ0
      have hsum_rem : ∑ r, γ' r + ∑ r, (0 : Fin d → ℕ) r = m := by simp [hsum_γ]
      have hg' : IsPhaseSmooth d (m + (∑ r, α r + ∑ r, β r) + 1 : ℕ) g :=
        hg.of_le (by exact_mod_cast (by omega : m + (∑ r, α r + ∑ r, β r) + 1 ≤
          m + 1 + (∑ r, α r + ∑ r, β r) + 1))
      have ih_eq := ihm γ' 0 hsum_rem hg'
      have hcd1 : IsPhaseSmooth d (∑ r, γ' r + ∑ r, (0 : Fin d → ℕ) r + 2 : ℕ)
          (phasePartialDeriv α β g) :=
        IsPhaseSmooth.phasePartialDeriv_smooth α β
          (hg.of_le (by exact_mod_cast (by
            simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
            omega)))
      have hcd2 : IsPhaseSmooth d (∑ r, (γ' + α) r + ∑ r, β r + 2 : ℕ) g :=
        hg.of_le (by exact_mod_cast (show
          ∑ r, (γ' + α) r + ∑ r, β r + 2 ≤ m + 1 + (∑ i, α i + ∑ i, β i) + 1 by
            simp only [Pi.add_apply, Finset.sum_add_distrib]; omega))
      rw [hγ_eq, phasePartialDeriv_add_single_left γ' 0 i hcd1, ih_eq]
      have hsum_l : (γ' + Pi.single i 1) + α = (γ' + α) + Pi.single i 1 := by
        ext r; dsimp only [Pi.add_apply]; ring
      rw [hsum_l, zero_add, ← phasePartialDeriv_add_single_left (γ' + α) β i hcd2]

/-- Finite-order phase-space smoothness together with global $L^\infty$ bounds on all
derivatives `phasePartialDeriv α β g` of order $\lvert \alpha \rvert + \lvert \beta \rvert \le k$.
-/
def HasPhaseBoundedDerivs (d k : ℕ)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsPhaseSmooth d k g ∧
    ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ k →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x v, |phasePartialDeriv α β g x v| ≤ C

@[simp]
lemma hasPhaseBoundedDerivs_iff (d k : ℕ)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPhaseBoundedDerivs d k g ↔
      IsPhaseSmooth d k g ∧
        ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ k →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ x v, |phasePartialDeriv α β g x v| ≤ C := Iff.rfl

lemma HasPhaseBoundedDerivs.of_le {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPhaseBoundedDerivs d k₂ g) : HasPhaseBoundedDerivs d k₁ g :=
  ⟨hg.1.of_le (by exact_mod_cast hk), fun α β h ↦ hg.2 α β (h.trans hk)⟩

private lemma foldr_zero_eq {A : Type*} :
    ∀ (n : ℕ) (D : Fin n → A → A) (g : A),
      Fin.foldr n (fun k r ↦ (D k)^[(0 : Fin n → ℕ) k] r) g = g
  | 0, _, g => rfl
  | n + 1, D, g => by
    rw [Fin.foldr_succ, Pi.zero_apply, Function.iterate_zero, id_eq]
    exact foldr_zero_eq n (fun k ↦ D k.succ) g

private lemma foldr_single_one {A : Type*} :
    ∀ (n : ℕ) (D : Fin n → A → A) (i : Fin n) (g : A),
      Fin.foldr n (fun k r ↦ (D k)^[(Pi.single i 1 : Fin n → ℕ) k] r) g = D i g
  | 0, _, i, _ => i.elim0
  | n + 1, D, i, g => by
    rw [Fin.foldr_succ]
    refine Fin.cases ?_ ?_ i
    · have h0 : Fin.foldr n
          (fun k r ↦ (D k.succ)^[(Pi.single (0 : Fin (n + 1)) 1 : Fin (n + 1) → ℕ) k.succ] r) g =
          g := by
        have h1 : ∀ {m : ℕ} (F : Fin m → A → A), (∀ k r, F k r = r) → Fin.foldr m F g = g := by
          intro m F hF
          induction m with
          | zero => rfl
          | succ p ihp => rw [Fin.foldr_succ, hF 0 _, ihp (fun k ↦ F k.succ) (fun k ↦ hF k.succ)]
        exact h1 _ fun k r ↦ by simp [Fin.succ_ne_zero]
      rw [h0]
      simp
    · intro i'
      have hz0 : (Pi.single i'.succ (1 : ℕ) : Fin (n + 1) → ℕ) 0 = 0 := by
        simp [(Fin.succ_ne_zero i').symm]
      rw [hz0, Function.iterate_zero, id_eq]
      have hsucc : (fun k : Fin n ↦ fun r : A ↦
            (D k.succ)^[(Pi.single i'.succ (1 : ℕ) : Fin (n + 1) → ℕ) k.succ] r) =
          fun k : Fin n ↦ fun r : A ↦
            (D k.succ)^[(Pi.single i' (1 : ℕ) : Fin n → ℕ) k] r := by
        ext k r; simp [Pi.single_apply, Fin.succ_inj]
      rw [hsucc]
      exact foldr_single_one n (fun k ↦ D k.succ) i' g

lemma phasePartialDeriv_single_left {d : ℕ} (i : Fin d)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phasePartialDeriv (Pi.single i 1) 0 g = torusDeriv i g := by
  rw [phasePartialDeriv_eq_foldr, foldr_zero_eq, foldr_single_one]

lemma phasePartialDeriv_single_right {d : ℕ} (j : Fin d)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phasePartialDeriv 0 (Pi.single j 1) g = velDeriv j g := by
  rw [phasePartialDeriv_eq_foldr, foldr_single_one, foldr_zero_eq]

lemma HasPhaseBoundedDerivs.torusDeriv_zero_bdd {d : ℕ}
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPhaseBoundedDerivs d 1 g) (i : Fin d) :
    HasPhaseBoundedDerivs d 0 (torusDeriv i g) := by
  refine ⟨hg.1.torusDeriv_smooth i, fun α β hsum ↦ ?_⟩
  have hle : ∑ r, (Pi.single i (1 : ℕ) : Fin d → ℕ) r + ∑ r, (0 : Fin d → ℕ) r ≤ 1 := by
    simp
  obtain ⟨C, hC, hbd⟩ := hg.2 (Pi.single i 1) 0 hle
  refine ⟨C, hC, fun x v ↦ ?_⟩
  have hα : α = 0 := by
    ext r; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ r, α r = 0)) r (Finset.mem_univ r)
  have hβ : β = 0 := by
    ext r; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ r, β r = 0)) r (Finset.mem_univ r)
  subst hα; subst hβ
  rw [phasePartialDeriv_zero_zero, ← phasePartialDeriv_single_left i g]
  exact hbd x v

lemma HasPhaseBoundedDerivs.velDeriv_zero_bdd {d : ℕ}
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPhaseBoundedDerivs d 1 g) (j : Fin d) :
    HasPhaseBoundedDerivs d 0 (velDeriv j g) := by
  refine ⟨hg.1.velDeriv_smooth j, fun α β hsum ↦ ?_⟩
  have hle : ∑ r, (0 : Fin d → ℕ) r + ∑ r, (Pi.single j (1 : ℕ) : Fin d → ℕ) r ≤ 1 := by
    simp
  obtain ⟨C, hC, hbd⟩ := hg.2 0 (Pi.single j 1) hle
  refine ⟨C, hC, fun x v ↦ ?_⟩
  have hα : α = 0 := by
    ext r; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ r, α r = 0)) r (Finset.mem_univ r)
  have hβ : β = 0 := by
    ext r; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ r, β r = 0)) r (Finset.mem_univ r)
  subst hα; subst hβ
  rw [phasePartialDeriv_zero_zero, ← phasePartialDeriv_single_right j g]
  exact hbd x v

lemma HasPhaseBoundedDerivs.torusDeriv_bdd {d k : ℕ}
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPhaseBoundedDerivs d (k + 2) g) (i : Fin d) :
    HasPhaseBoundedDerivs d k (torusDeriv i g) := by
  refine ⟨(hg.1.of_le (by exact_mod_cast Nat.le_succ (k + 1))).torusDeriv_smooth i,
    fun α β hsum ↦ ?_⟩
  have hle : ∑ r, (α + (Pi.single i 1 : Fin d → ℕ)) r + ∑ r, β r ≤ k + 2 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
    omega
  obtain ⟨C, hC, hbd⟩ := hg.2 (α + Pi.single i 1) β hle
  refine ⟨C, hC, fun x v ↦ ?_⟩
  have hsm : IsPhaseSmooth d
      (∑ r, α r + ∑ r, β r + (∑ r, (Pi.single i (1 : ℕ)) r + ∑ r, (0 : Fin d → ℕ) r) + 1 : ℕ) g :=
    hg.1.of_le (by exact_mod_cast (by simp; omega :
      ∑ r, α r + ∑ r, β r + (∑ r, (Pi.single i (1 : ℕ)) r + ∑ r, (0 : Fin d → ℕ) r) + 1 ≤ k + 2))
  have hcomp := phasePartialDeriv_comp_phasePartialDeriv α β (Pi.single i 1) 0 hsm
  rw [phasePartialDeriv_single_left, add_zero] at hcomp
  rw [hcomp]
  exact hbd x v

lemma HasPhaseBoundedDerivs.velDeriv_bdd {d k : ℕ}
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPhaseBoundedDerivs d (k + 2) g) (j : Fin d) :
    HasPhaseBoundedDerivs d k (velDeriv j g) := by
  refine ⟨(hg.1.of_le (by exact_mod_cast Nat.le_succ (k + 1))).velDeriv_smooth j, fun α β hsum ↦ ?_⟩
  have hle : ∑ r, α r + ∑ r, (β + (Pi.single j 1 : Fin d → ℕ)) r ≤ k + 2 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
    omega
  obtain ⟨C, hC, hbd⟩ := hg.2 α (β + Pi.single j 1) hle
  refine ⟨C, hC, fun x v ↦ ?_⟩
  have hsm : IsPhaseSmooth d
      (∑ r, α r + ∑ r, β r + (∑ r, (0 : Fin d → ℕ) r + ∑ r, (Pi.single j (1 : ℕ)) r) + 1 : ℕ) g :=
    hg.1.of_le (by exact_mod_cast (by simp; omega :
      ∑ r, α r + ∑ r, β r + (∑ r, (0 : Fin d → ℕ) r + ∑ r, (Pi.single j (1 : ℕ)) r) + 1 ≤ k + 2))
  have hcomp := phasePartialDeriv_comp_phasePartialDeriv α β 0 (Pi.single j 1) hsm
  rw [phasePartialDeriv_single_right, add_zero] at hcomp
  rw [hcomp]
  exact hbd x v

lemma HasPhaseBoundedDerivs.phasePartialDeriv_bdd {d k : ℕ}
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (α β : Fin d → ℕ)
    (hg : HasPhaseBoundedDerivs d (k + (∑ i, α i + ∑ i, β i) + 1) g) :
    HasPhaseBoundedDerivs d k (phasePartialDeriv α β g) := by
  have hsm : IsPhaseSmooth d k (phasePartialDeriv α β g) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β
      (hg.1.of_le (by exact_mod_cast (by omega :
        k + ∑ i, α i + ∑ i, β i ≤ k + (∑ i, α i + ∑ i, β i) + 1)))
  refine ⟨hsm, fun α' β' hsum ↦ ?_⟩
  have hle : ∑ r, (α' + α) r + ∑ r, (β' + β) r ≤ k + (∑ i, α i + ∑ i, β i) + 1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    omega
  obtain ⟨C, hC, hbd⟩ := hg.2 (α' + α) (β' + β) hle
  refine ⟨C, hC, fun x v ↦ ?_⟩
  have hsm_comp : IsPhaseSmooth d (∑ i, α' i + ∑ i, β' i + (∑ i, α i + ∑ i, β i) + 1 : ℕ) g :=
    hg.1.of_le (by exact_mod_cast (by omega :
      ∑ i, α' i + ∑ i, β' i + (∑ i, α i + ∑ i, β i) + 1 ≤ k + (∑ i, α i + ∑ i, β i) + 1))
  rw [phasePartialDeriv_comp_phasePartialDeriv α' β' α β hsm_comp]
  exact hbd x v

lemma HasPhaseBoundedDerivs.of_phaseSobolevENorm_lt_top_zero {d N : ℕ}
    (hN : d + 2 ≤ N)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPhaseSmooth d N g) (hfin : phaseSobolevENorm N g < ⊤) :
    HasPhaseBoundedDerivs d 0 g := by
  refine ⟨hg.of_le (by exact_mod_cast (by omega : 0 ≤ N)), fun α β hsum ↦ ?_⟩
  have hα : α = 0 := by
    ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
  have hβ : β = 0 := by
    ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
  subst hα; subst hβ
  refine ⟨phaseSobolevLinfConst d * phaseSobolevNorm N g,
    mul_nonneg (phaseSobolevLinfConst_nonneg d) (phaseSobolevNorm_nonneg _ _), fun x v ↦ ?_⟩
  rw [phasePartialDeriv_zero_zero]
  exact abs_le_phaseSobolevNorm hN hg hfin.ne x v

lemma HasPhaseBoundedDerivs.of_phaseSobolevENorm_lt_top {d N k : ℕ}
    (hNk : k + (d + 3) ≤ N)
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPhaseSmooth d N g) (hfin : phaseSobolevENorm N g < ⊤) :
    HasPhaseBoundedDerivs d k g := by
  refine ⟨hg.of_le (by exact_mod_cast (by omega : k ≤ N)), fun α β hsum ↦ ?_⟩
  let Dg := phasePartialDeriv α β g
  have hsm_Dg : IsPhaseSmooth d (d + 2) Dg :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β
      (hg.of_le (by exact_mod_cast (by omega :
        d + 2 + ∑ i, α i + ∑ i, β i ≤ N)))
  have hfin_Dg : phaseSobolevENorm (d + 2) Dg ≠ ⊤ := by
    have hlt : phaseSobolevENorm (d + 2) Dg < ⊤ := by
      rw [phaseSobolevENorm_def]
      refine ENNReal.sum_lt_top.mpr fun q hq ↦ ?_
      have hq_deg : ∑ i, q.1 i + ∑ i, q.2 i ≤ d + 2 := mem_phaseMultiIndices.mp hq
      have hsm_q : IsPhaseSmooth d
          (∑ i, q.1 i + ∑ i, q.2 i + (∑ i, α i + ∑ i, β i) + 1 : ℕ) g :=
        hg.of_le (by exact_mod_cast (by omega :
          ∑ i, q.1 i + ∑ i, q.2 i + (∑ i, α i + ∑ i, β i) + 1 ≤ N))
      have hcomp_q : phasePartialDeriv q.1 q.2 Dg =
          phasePartialDeriv (q.1 + α) (q.2 + β) g :=
        phasePartialDeriv_comp_phasePartialDeriv q.1 q.2 α β hsm_q
      have hmem_N : (q.1 + α, q.2 + β) ∈ phaseMultiIndices d N := by
        rw [mem_phaseMultiIndices]
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        omega
      have hle_sum : eLpNorm (Function.uncurry (phasePartialDeriv q.1 q.2 Dg)) 2
            (volume.prod volume) ≤ phaseSobolevENorm N g := by
        rw [hcomp_q, phaseSobolevENorm_def]
        exact Finset.single_le_sum (f := fun r : (Fin d → ℕ) × (Fin d → ℕ) ↦
          eLpNorm (Function.uncurry (phasePartialDeriv r.1 r.2 g)) 2 (volume.prod volume))
          (fun _ _ ↦ zero_le) hmem_N
      exact hle_sum.trans_lt hfin
    exact hlt.ne
  refine ⟨phaseSobolevLinfConst d * phaseSobolevNorm (d + 2) Dg,
    mul_nonneg (phaseSobolevLinfConst_nonneg d) (phaseSobolevNorm_nonneg _ _), fun x v ↦ ?_⟩
  exact abs_le_phaseSobolevNorm (le_refl (d + 2)) hsm_Dg hfin_Dg x v

lemma HasPhaseBoundedDerivs.exists_fderiv_lift_bound {d : ℕ}
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPhaseBoundedDerivs d 1 g) (x₀ : UnitAddTorus (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g (x₀ + toUnitAddTorus q.1) q.2) (u, v)‖ ≤ C := by
  have hi : ∀ i : Fin d, ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ x v, |torusDeriv i g x v| ≤ Ci := fun i ↦ by
    have h0 := (hg.torusDeriv_zero_bdd i).2 0 0 (by simp)
    refine h0.imp fun C ⟨hC, hbd⟩ ↦ ⟨hC, fun x v ↦ ?_⟩
    simpa [phasePartialDeriv_zero_zero] using hbd x v
  have hj : ∀ j : Fin d, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ x v, |velDeriv j g x v| ≤ Cj := fun j ↦ by
    have h0 := (hg.velDeriv_zero_bdd j).2 0 0 (by simp)
    refine h0.imp fun C ⟨hC, hbd⟩ ↦ ⟨hC, fun x v ↦ ?_⟩
    simpa [phasePartialDeriv_zero_zero] using hbd x v
  choose Ci hCi hbd_i using hi
  choose Cj hCj hbd_j using hj
  let C : ℝ := ∑ i : Fin d, Ci i + ∑ j : Fin d, Cj j
  have hC : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun i _ ↦ hCi i)
    (Finset.sum_nonneg fun j _ ↦ hCj j)
  refine ⟨C, hC, fun u v ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ⟨du, dv⟩ ↦ ?_
  have hdecomp : (du, dv) =
      (∑ i : Fin d, du i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) +
      (∑ j : Fin d, dv j • ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ))) := by
    ext k
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
        zero_add]
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
  let L := fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    g (x₀ + toUnitAddTorus q.1) q.2) (u, v)
  have hL_eq : L (du, dv) =
      ∑ i : Fin d, du i * torusDeriv i g (x₀ + toUnitAddTorus u) v +
      ∑ j : Fin d, dv j * velDeriv j g (x₀ + toUnitAddTorus u) v := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, torusDeriv_eq_fderiv (hg.1.of_le (by simp)) i x₀ u v]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, velDeriv_eq_fderiv (hg.1.of_le (by simp)) j x₀ u v]
  rw [Real.norm_eq_abs, hL_eq]
  have h1 : |∑ i : Fin d, du i * torusDeriv i g (x₀ + toUnitAddTorus u) v| ≤
      (∑ i : Fin d, Ci i) * ‖(du, dv)‖ := by
    calc |∑ i : Fin d, du i * torusDeriv i g (x₀ + toUnitAddTorus u) v|
        ≤ ∑ i : Fin d, |du i| * |torusDeriv i g (x₀ + toUnitAddTorus u) v| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
      _ ≤ ∑ i : Fin d, ‖(du, dv)‖ * Ci i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul
            ((PiLp.norm_apply_le du i).trans (norm_fst_le (du, dv)))
            (hbd_i i _ _) (abs_nonneg _) (norm_nonneg _)
      _ = (∑ i : Fin d, Ci i) * ‖(du, dv)‖ := by rw [← Finset.mul_sum]; ring
  have h2 : |∑ j : Fin d, dv j * velDeriv j g (x₀ + toUnitAddTorus u) v| ≤
      (∑ j : Fin d, Cj j) * ‖(du, dv)‖ := by
    calc |∑ j : Fin d, dv j * velDeriv j g (x₀ + toUnitAddTorus u) v|
        ≤ ∑ j : Fin d, |dv j| * |velDeriv j g (x₀ + toUnitAddTorus u) v| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
      _ ≤ ∑ j : Fin d, ‖(du, dv)‖ * Cj j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul
            ((PiLp.norm_apply_le dv j).trans (norm_snd_le (du, dv)))
            (hbd_j j _ _) (abs_nonneg _) (norm_nonneg _)
      _ = (∑ j : Fin d, Cj j) * ‖(du, dv)‖ := by rw [← Finset.mul_sum]; ring
  exact (abs_add_le _ _).trans (by dsimp only [C]; linarith)

end PhaseBoundedDerivs

/-! ### Section 3: Parametric Differentiation and Multi-Index Leibniz for `guoGammaPhaseShiftOp` -/

section ParametricPhaseShift

private lemma measurable_phaseShiftKernel {d : ℕ} (γ : ℝ) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1) :=
  (((continuous_norm.comp continuous_fst).measurable.pow_const γ).mul
    (hφ_meas.comp (continuous_inner.measurable.div
      (continuous_norm.comp continuous_fst).measurable))).mul
    (hθ_meas.comp measurable_fst)

private lemma aestronglyMeasurable_phaseShiftIntegrand {d : ℕ} (γ : ℝ) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2))
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : HasQMDecay d f₁)
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : HasPhaseBoundedDerivs d 0 A) (hB : HasPhaseBoundedDerivs d 0 B)
    (x : UnitAddTorus (Fin d)) (v₀ : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
        (f₁ (v₀ - p.1) * A x (v₀ - a p.1 p.2) * B x (v₀ - b₀ p.1 p.2)))
      (volume.prod (sphereSurfaceMeasure d)) := by
  have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f₁ (v₀ - p.1) * A x (v₀ - a p.1 p.2) * B x (v₀ - b₀ p.1 p.2)) :=
    ((hf₁.1.continuous.comp (continuous_const.sub continuous_fst)).mul
      (hA.1.continuous.comp (continuous_const.prodMk (continuous_const.sub ha_cont)))).mul
      (hB.1.continuous.comp (continuous_const.prodMk (continuous_const.sub hb_cont)))
  exact ((measurable_phaseShiftKernel γ hφ_meas hθ_meas).mul hc.measurable).aestronglyMeasurable

lemma integrable_guoGammaPhaseShiftOp_integrand {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2))
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : HasQMDecay d f₁)
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : HasPhaseBoundedDerivs d 0 A) (hB : HasPhaseBoundedDerivs d 0 B)
    (x : UnitAddTorus (Fin d)) (v₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
        (f₁ (v₀ - p.1) * A x (v₀ - a p.1 p.2) * B x (v₀ - b₀ p.1 p.2)))
      (volume.prod (sphereSurfaceMeasure d)) := by
  obtain ⟨C1, hC1_nn, hC1⟩ := hf₁.2 0
  obtain ⟨MA, hMA_nn, hMA⟩ := hA.2 0 0 (by simp)
  obtain ⟨MB, hMB_nn, hMB⟩ := hB.2 0 0 (by simp)
  have hMθ_nn : 0 ≤ Mθ := (abs_nonneg _).trans (hθ_bd 0)
  refine ((integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁ hφ_meas hφ_int v₀).const_mul
    (Mθ * Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) * (C1 * MA * MB))).mono'
    (aestronglyMeasurable_phaseShiftIntegrand γ hφ_meas hθ_meas ha_cont hb_cont hf₁ hA hB x v₀)
    (.of_forall fun p ↦ ?_)
  have hq := qM_ball_le v₀ (w := p.1) (Metric.mem_ball_self zero_lt_one)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have ha1 := hC1 (v₀ - p.1); simp only [velOnlyMultiDeriv_zero] at ha1
  have haA := hMA x (v₀ - a p.1 p.2); simp only [phasePartialDeriv_zero_zero] at haA
  have haB := hMB x (v₀ - b₀ p.1 p.2); simp only [phasePartialDeriv_zero_zero] at haB
  calc ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * |θ p.1| *
        (|f₁ (v₀ - p.1)| * |A x (v₀ - a p.1 p.2)| * |B x (v₀ - b₀ p.1 p.2)|)
      ≤ ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * Mθ *
          (C1 * (Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) *
            Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) * MA * MB) := by
        gcongr
        · exact hθ_bd p.1
        · exact ha1.trans (mul_le_mul_of_nonneg_left hq hC1_nn)
    _ = _ := by ring

/-- Pointwise Fréchet derivative of the phase-shift collision integrand with respect to $(u, v)$. -/
noncomputable def phaseShiftFDeriv {d : ℕ} (γ : ℝ) (φ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : UnitAddTorus (Fin d)) (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  let sndCLM : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  let df1 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (fderiv ℝ f₁ (q.2 - p.1)).comp sndCLM
  let dA : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      A (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - a p.1 p.2)
  let dB : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      B (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - b₀ p.1 p.2)
  let c : ℝ := ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1
  let valA : ℝ := A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)
  let valB : ℝ := B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)
  c • ((valA * valB) • df1 + (f₁ (q.2 - p.1) * valB) • dA + (f₁ (q.2 - p.1) * valA) • dB)

private lemma aestronglyMeasurable_phaseShiftFDeriv {d : ℕ} (γ : ℝ) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2))
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : HasQMDecay d f₁)
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : HasPhaseBoundedDerivs d 1 A) (hB : HasPhaseBoundedDerivs d 1 B)
    (x₀ : UnitAddTorus (Fin d)) (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (phaseShiftFDeriv γ φ θ a b₀ f₁ A B x₀ q)
      (volume.prod (sphereSurfaceMeasure d)) := by
  let sndCLM : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have hfst := (continuous_fst : Continuous (fun p :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1))
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f₁ (q.2 - p.1)) := hf₁.1.continuous.comp (continuous_const.sub hfst)
  have hA_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)) :=
    hA.1.continuous.comp (continuous_const.prodMk (continuous_const.sub ha_cont))
  have hB_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)) :=
    hB.1.continuous.comp (continuous_const.prodMk (continuous_const.sub hb_cont))
  have hdf1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (fderiv ℝ f₁ (q.2 - p.1)).comp sndCLM) :=
    ((hf₁.1.continuous_fderiv (by simp)).comp (continuous_const.sub hfst)).clm_comp
      continuous_const
  have hdA : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        A (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - a p.1 p.2)) :=
    ((hA.1 x₀).continuous_fderiv (by simp)).comp
      (continuous_const.prodMk (continuous_const.sub ha_cont))
  have hdB : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - b₀ p.1 p.2)) :=
    ((hB.1 x₀).continuous_fderiv (by simp)).comp
      (continuous_const.prodMk (continuous_const.sub hb_cont))
  have hsum : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2) *
          B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)) •
        ((fderiv ℝ f₁ (q.2 - p.1)).comp sndCLM) +
      (f₁ (q.2 - p.1) * B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)) •
        fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          A (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - a p.1 p.2) +
      (f₁ (q.2 - p.1) * A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)) •
        fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - b₀ p.1 p.2)) :=
    (((hA_cont.mul hB_cont).smul hdf1).add ((h1.mul hB_cont).smul hdA)).add
      ((h1.mul hA_cont).smul hdB)
  exact (measurable_phaseShiftKernel γ hφ_meas hθ_meas).aestronglyMeasurable.smul
    hsum.aestronglyMeasurable

lemma hasFDerivAt_guoGammaPhaseShiftOp_lift {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2))
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : HasQMDecay d f₁)
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : HasPhaseBoundedDerivs d 1 A) (hB : HasPhaseBoundedDerivs d 1 B)
    (x₀ : UnitAddTorus (Fin d))
    (q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B (x₀ + toUnitAddTorus q.1) q.2)
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        phaseShiftFDeriv γ φ θ a b₀ f₁ A B x₀ q₀ p
        ∂(volume.prod (sphereSurfaceMeasure d))) q₀ := by
  let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    volume.prod (sphereSurfaceMeasure d)
  let sndCLM : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  let idCLM : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q p ↦ ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
      (f₁ (q.2 - p.1) * A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2) *
        B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2))
  let F' : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    fun q p ↦ phaseShiftFDeriv γ φ θ a b₀ f₁ A B x₀ q p
  obtain ⟨C1, hC1_nn, hC1⟩ := hf₁.2 0
  obtain ⟨C1', hC1'_nn, hC1'⟩ := exists_fderiv_bound_of_hasQMDecay hf₁
  obtain ⟨MA, hMA_nn, hMA⟩ := hA.2 0 0 (by simp)
  obtain ⟨MA', hMA'_nn, hMA'⟩ := hA.exists_fderiv_lift_bound x₀
  obtain ⟨MB, hMB_nn, hMB⟩ := hB.2 0 0 (by simp)
  obtain ⟨MB', hMB'_nn, hMB'⟩ := hB.exists_fderiv_lift_bound x₀
  have hMθ_nn : 0 ≤ Mθ := (abs_nonneg _).trans (hθ_bd 0)
  let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
  let C_tot : ℝ := Mθ * C_exp * (C1' * MA * MB + C1 * MA' * MB + C1 * MA * MB')
  let bound : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    C_tot * (‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16))
  have hF_meas : ∀ᶠ q in 𝓝 q₀, AEStronglyMeasurable (F q) μ := by
    filter_upwards with q
    exact aestronglyMeasurable_phaseShiftIntegrand γ hφ_meas hθ_meas ha_cont hb_cont
      hf₁ (hA.of_le (Nat.zero_le 1)) (hB.of_le (Nat.zero_le 1)) (x₀ + toUnitAddTorus q.1) q.2
  have hF_int : Integrable (F q₀) μ :=
    integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
      ha_cont hb_cont hf₁ (hA.of_le (Nat.zero_le 1)) (hB.of_le (Nat.zero_le 1))
      (x₀ + toUnitAddTorus q₀.1) q₀.2
  have hF'_meas : AEStronglyMeasurable (F' q₀) μ :=
    aestronglyMeasurable_phaseShiftFDeriv γ hφ_meas hθ_meas ha_cont hb_cont hf₁ hA hB x₀ q₀
  have hbound_int : Integrable bound μ :=
    (integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁ hφ_meas hφ_int q₀.2).const_mul C_tot
  have hbound_le : ∀ᵐ p ∂μ, ∀ q ∈ Metric.ball q₀ 1, ‖F' q p‖ ≤ bound p := by
    refine .of_forall fun p q hq ↦ ?_
    have hq2 : q.2 ∈ Metric.ball q₀.2 1 := by
      have hdist : ‖q - q₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
      simpa [Metric.mem_ball, dist_eq_norm] using (norm_snd_le (q - q₀)).trans_lt hdist
    have hqM := qM_ball_le q₀.2 (w := p.1) hq2
    have hfa : |f₁ (q.2 - p.1)| ≤ C1 * (C_exp * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16)) := by
      have h := hC1 (q.2 - p.1); simp only [velOnlyMultiDeriv_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hqM hC1_nn)
    have hfd1 : ‖(fderiv ℝ f₁ (q.2 - p.1)).comp sndCLM‖ ≤
        C1' * (C_exp * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16)) := by
      have hn : ‖(fderiv ℝ f₁ (q.2 - p.1)).comp sndCLM‖ ≤
          ‖fderiv ℝ f₁ (q.2 - p.1)‖ * ‖sndCLM‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have hsnd : ‖sndCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simpa [sndCLM] using norm_snd_le v
      calc ‖(fderiv ℝ f₁ (q.2 - p.1)).comp sndCLM‖
          ≤ ‖fderiv ℝ f₁ (q.2 - p.1)‖ * 1 :=
            hn.trans (mul_le_mul_of_nonneg_left hsnd (norm_nonneg _))
        _ = ‖fderiv ℝ f₁ (q.2 - p.1)‖ := mul_one _
        _ ≤ C1' * qM d (q.2 - p.1) := hC1' _
        _ ≤ C1' * (C_exp * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16)) :=
            mul_le_mul_of_nonneg_left hqM hC1'_nn
    have haA : |A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)| ≤ MA := by
      have h := hMA (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)
      simpa [phasePartialDeriv_zero_zero] using h
    have haB : |B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)| ≤ MB := by
      have h := hMB (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)
      simpa [phasePartialDeriv_zero_zero] using h
    dsimp only [F', phaseShiftFDeriv]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h1 : ‖(A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2) *
          B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)) •
          ((fderiv ℝ f₁ (q.2 - p.1)).comp sndCLM)‖ ≤
        MA * MB * (C1' * C_exp * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)| *
            |B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)| *
            ‖(fderiv ℝ f₁ (q.2 - p.1)).comp sndCLM‖
          ≤ (MA * MB) * (C1' * (C_exp * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16))) :=
            mul_le_mul (mul_le_mul haA haB (abs_nonneg _) hMA_nn) hfd1
              (norm_nonneg _) (mul_nonneg hMA_nn hMB_nn)
        _ = _ := by ring
    have h2 : ‖(f₁ (q.2 - p.1) * B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)) •
          fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            A (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - a p.1 p.2)‖ ≤
        (C1 * C_exp * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16)) * MB * MA' := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have h2a := mul_le_mul hfa haB (abs_nonneg _) (mul_nonneg hC1_nn (by positivity))
      calc |f₁ (q.2 - p.1)| * |B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)| *
            ‖fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              A (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - a p.1 p.2)‖
          ≤ ((C1 * (C_exp * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16))) * MB) * MA' :=
            mul_le_mul h2a (hMA' _ _) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hC1_nn (by positivity)) hMB_nn)
        _ = _ := by ring
    have h3 : ‖(f₁ (q.2 - p.1) * A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)) •
          fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            B (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - b₀ p.1 p.2)‖ ≤
        (C1 * C_exp * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16)) * MA * MB' := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have h3a := mul_le_mul hfa haA (abs_nonneg _) (mul_nonneg hC1_nn (by positivity))
      calc |f₁ (q.2 - p.1)| * |A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)| *
            ‖fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              B (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - b₀ p.1 p.2)‖
          ≤ ((C1 * (C_exp * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16))) * MA) * MB' :=
            mul_le_mul h3a (hMB' _ _) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hC1_nn (by positivity)) hMA_nn)
        _ = _ := by ring
    have hsum_le : ‖(A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2) *
            B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)) •
            ((fderiv ℝ f₁ (q.2 - p.1)).comp sndCLM) +
          (f₁ (q.2 - p.1) * B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)) •
            fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              A (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - a p.1 p.2) +
          (f₁ (q.2 - p.1) * A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)) •
            fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              B (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - b₀ p.1 p.2)‖ ≤
        C_exp * (C1' * MA * MB + C1 * MA' * MB + C1 * MA * MB') *
          Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16) :=
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
        h3)).trans_eq (by ring)
    calc ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * |θ p.1| *
          ‖(A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2) *
              B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)) •
              ((fderiv ℝ f₁ (q.2 - p.1)).comp sndCLM) +
            (f₁ (q.2 - p.1) * B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)) •
              fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                A (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - a p.1 p.2) +
            (f₁ (q.2 - p.1) * A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)) •
              fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                B (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - b₀ p.1 p.2)‖
        ≤ ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * Mθ *
            (C_exp * (C1' * MA * MB + C1 * MA' * MB + C1 * MA * MB') *
              Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hθ_bd p.1)
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)))
            hsum_le (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (abs_nonneg _)) hMθ_nn)
      _ = bound p := by dsimp only [bound, C_tot]; ring
  have hdiff_pt : ∀ᵐ p ∂μ, ∀ q ∈ Metric.ball q₀ 1, HasFDerivAt (fun r ↦ F r p) (F' q p) q := by
    refine .of_forall fun p q _ ↦ ?_
    let g₁ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦ f₁ (r.2 - p.1)
    let g₂ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
      A (x₀ + toUnitAddTorus r.1) (r.2 - a p.1 p.2)
    let g₃ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
      B (x₀ + toUnitAddTorus r.1) (r.2 - b₀ p.1 p.2)
    have hd1 : HasFDerivAt g₁
        ((fderiv ℝ f₁ (q.2 - p.1)).comp sndCLM) q := by
      have hf1 : HasFDerivAt f₁ (fderiv ℝ f₁ (q.2 - p.1)) (q.2 - p.1) :=
        (hf₁.1.differentiable (by simp) _).hasFDerivAt
      have hsub : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          r.2 - p.1) sndCLM q :=
        sndCLM.hasFDerivAt.sub_const p.1
      exact hf1.comp q hsub
    have hd2 : HasFDerivAt g₂
        (fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          A (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - a p.1 p.2)) q := by
      have hA_diff := ((hA.1 x₀).differentiable one_ne_zero (q.1, q.2 - a p.1 p.2)).hasFDerivAt
      have hshift : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (r.1, r.2 - a p.1 p.2)) idCLM q :=
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))).hasFDerivAt.prodMk
          (sndCLM.hasFDerivAt.sub_const (a p.1 p.2))).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
      exact (hA_diff.comp q hshift).congr_fderiv (ContinuousLinearMap.comp_id _)
    have hd3 : HasFDerivAt g₃
        (fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B (x₀ + toUnitAddTorus r.1) r.2) (q.1, q.2 - b₀ p.1 p.2)) q := by
      have hB_diff := ((hB.1 x₀).differentiable one_ne_zero (q.1, q.2 - b₀ p.1 p.2)).hasFDerivAt
      have hshift : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (r.1, r.2 - b₀ p.1 p.2)) idCLM q :=
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))).hasFDerivAt.prodMk
          (sndCLM.hasFDerivAt.sub_const (b₀ p.1 p.2))).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
      exact (hB_diff.comp q hshift).congr_fderiv (ContinuousLinearMap.comp_id _)
    have hprod := (hd1.mul hd2).mul hd3
    have hsm := hprod.const_smul (‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1)
    have hsm_f : (fun r ↦ F r p) =
        ((‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1) • (g₁ * g₂ * g₃)) := by
      ext r; simp only [F, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, g₁, g₂, g₃]
    rw [hsm_f]
    refine hsm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    dsimp only [F', phaseShiftFDeriv, g₁, g₂, g₃]
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
      Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds q₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound_le hbound_int hdiff_pt

lemma continuous_guoGammaPhaseShiftOp_lift {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2))
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : HasQMDecay d f₁)
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : HasPhaseBoundedDerivs d 0 A) (hB : HasPhaseBoundedDerivs d 0 B)
    (x₀ : UnitAddTorus (Fin d)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B (x₀ + toUnitAddTorus q.1) q.2) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    volume.prod (sphereSurfaceMeasure d)
  let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q p ↦ ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
      (f₁ (q.2 - p.1) * A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2) *
        B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2))
  refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
  obtain ⟨C1, hC1_nn, hC1⟩ := hf₁.2 0
  obtain ⟨MA, hMA_nn, hMA⟩ := hA.2 0 0 (by simp)
  obtain ⟨MB, hMB_nn, hMB⟩ := hB.2 0 0 (by simp)
  have hMθ_nn : 0 ≤ Mθ := (abs_nonneg _).trans (hθ_bd 0)
  let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
  let bound : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    (Mθ * C_exp * C1 * MA * MB) *
      (‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16))
  refine continuousAt_of_dominated (μ := μ) (F := F) (x₀ := q₀) (bound := bound) ?_ ?_ ?_ ?_
  · filter_upwards with q
    exact aestronglyMeasurable_phaseShiftIntegrand γ hφ_meas hθ_meas ha_cont hb_cont hf₁ hA hB
      (x₀ + toUnitAddTorus q.1) q.2
  · refine Eventually.mono (Metric.ball_mem_nhds q₀ zero_lt_one) fun q hq ↦ .of_forall fun p ↦ ?_
    have hq2 : q.2 ∈ Metric.ball q₀.2 1 := by
      have hdist : ‖q - q₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
      simpa [Metric.mem_ball, dist_eq_norm] using (norm_snd_le (q - q₀)).trans_lt hdist
    have hqM := qM_ball_le q₀.2 (w := p.1) hq2
    have hfa : |f₁ (q.2 - p.1)| ≤ C1 * (C_exp * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16)) := by
      have h := hC1 (q.2 - p.1); simp only [velOnlyMultiDeriv_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hqM hC1_nn)
    have haA : |A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)| ≤ MA := by
      have h := hMA (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)
      simpa [phasePartialDeriv_zero_zero] using h
    have haB : |B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)| ≤ MB := by
      have h := hMB (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)
      simpa [phasePartialDeriv_zero_zero] using h
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * |θ p.1| *
          (|f₁ (q.2 - p.1)| * |A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)| *
            |B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)|)
        ≤ ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * Mθ *
            (C1 * (C_exp * Real.exp (-‖q₀.2 - p.1‖ ^ 2 / 16)) * MA * MB) := by
          gcongr; exact hθ_bd p.1
      _ = bound p := by dsimp only [bound]; ring
  · exact (integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁ hφ_meas hφ_int q₀.2).const_mul _
  · refine .of_forall fun p ↦ ?_
    refine Continuous.continuousAt ?_
    refine continuous_const.mul ?_
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f₁ (q.2 - p.1)) := hf₁.1.continuous.comp (continuous_snd.sub continuous_const)
    have hcA : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        A (x₀ + toUnitAddTorus q.1) (q.2 - a p.1 p.2)) :=
      (hA.1 x₀).continuous.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    have hcB : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B (x₀ + toUnitAddTorus q.1) (q.2 - b₀ p.1 p.2)) :=
      (hB.1 x₀).continuous.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    exact (hc1.mul hcA).mul hcB

lemma torusDeriv_guoGammaPhaseShiftOp {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2))
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : HasQMDecay d f₁)
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : HasPhaseBoundedDerivs d 1 A) (hB : HasPhaseBoundedDerivs d 1 B)
    (i : Fin d) :
    torusDeriv i (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B) =
      fun x v ↦
        guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ (torusDeriv i A) B x v +
        guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A (torusDeriv i B) x v := by
  ext x v
  let dir : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.single i 1, 0)
  let sndCLM : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have hfd := hasFDerivAt_guoGammaPhaseShiftOp_lift hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
    ha_cont hb_cont hf₁ hA hB x (0, v)
  have hfd0 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B (x + toUnitAddTorus q.1) q.2)
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        phaseShiftFDeriv γ φ θ a b₀ f₁ A B x (0, v) p
        ∂(volume.prod (sphereSurfaceMeasure d)))
      ((0 : ℝ) • EuclideanSpace.single i (1 : ℝ), v) := by
    simpa only [zero_smul] using hfd
  have hline : HasFDerivAt (fun s : ℝ ↦ (s • EuclideanSpace.single i (1 : ℝ), v))
      (ContinuousLinearMap.toSpanSingleton ℝ dir) 0 := by
    have h1 : HasFDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single i (1 : ℝ))
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))) 0 :=
      by simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
    have h2 : HasFDerivAt (fun _ : ℝ ↦ v) (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 :=
      hasFDerivAt_const v 0
    refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun s ↦ ?_)
    ext <;> simp [dir]
  have hd_line : HasDerivAt
      (fun s : ℝ ↦ guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B
        (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v)
      ((∫ p, phaseShiftFDeriv γ φ θ a b₀ f₁ A B x (0, v) p
        ∂(volume.prod (sphereSurfaceMeasure d))) dir) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_toSpanSingleton,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hfd0.comp (0 : ℝ) hline).hasDerivAt
  have hint_fd : Integrable (fun p ↦ phaseShiftFDeriv γ φ θ a b₀ f₁ A B x (0, v) p)
      (volume.prod (sphereSurfaceMeasure d)) := by
    obtain ⟨C1, hC1_nn, hC1⟩ := hf₁.2 0
    obtain ⟨C1', hC1'_nn, hC1'⟩ := exists_fderiv_bound_of_hasQMDecay hf₁
    obtain ⟨MA, hMA_nn, hMA⟩ := hA.2 0 0 (by simp)
    obtain ⟨MA', hMA'_nn, hMA'⟩ := hA.exists_fderiv_lift_bound x
    obtain ⟨MB, hMB_nn, hMB⟩ := hB.2 0 0 (by simp)
    obtain ⟨MB', hMB'_nn, hMB'⟩ := hB.exists_fderiv_lift_bound x
    have hMθ_nn : 0 ≤ Mθ := (abs_nonneg _).trans (hθ_bd 0)
    let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
    let C_tot : ℝ := Mθ * C_exp * (C1' * MA * MB + C1 * MA' * MB + C1 * MA * MB')
    have hm_fd : AEStronglyMeasurable
        (fun p ↦ phaseShiftFDeriv γ φ θ a b₀ f₁ A B x (0, v) p)
        (volume.prod (sphereSurfaceMeasure d)) :=
      aestronglyMeasurable_phaseShiftFDeriv γ hφ_meas hθ_meas ha_cont hb_cont hf₁ hA hB x (0, v)
    refine ((integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁ hφ_meas hφ_int v).const_mul C_tot).mono'
      hm_fd (.of_forall fun p ↦ ?_)
    have hqM := qM_ball_le v (w := p.1) (Metric.mem_ball_self zero_lt_one)
    have hfa : |f₁ (v - p.1)| ≤ C1 * (C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) := by
      have h := hC1 (v - p.1); simp only [velOnlyMultiDeriv_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hqM hC1_nn)
    have hfd1 : ‖(fderiv ℝ f₁ (v - p.1)).comp sndCLM‖ ≤
        C1' * (C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) := by
      have hn : ‖(fderiv ℝ f₁ (v - p.1)).comp sndCLM‖ ≤
          ‖fderiv ℝ f₁ (v - p.1)‖ * ‖sndCLM‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have hsnd : ‖sndCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
          simpa [sndCLM] using norm_snd_le w
      exact (hn.trans (mul_le_mul_of_nonneg_left hsnd (norm_nonneg _))).trans
        (by simpa only [mul_one] using (hC1' _).trans (mul_le_mul_of_nonneg_left hqM hC1'_nn))
    have haA : |A (x + toUnitAddTorus 0) (v - a p.1 p.2)| ≤ MA := by
      simpa [phasePartialDeriv_zero_zero] using hMA x (v - a p.1 p.2)
    have haB : |B (x + toUnitAddTorus 0) (v - b₀ p.1 p.2)| ≤ MB := by
      simpa [phasePartialDeriv_zero_zero] using hMB x (v - b₀ p.1 p.2)
    dsimp only [phaseShiftFDeriv]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h1 : ‖(A (x + toUnitAddTorus 0) (v - a p.1 p.2) *
          B (x + toUnitAddTorus 0) (v - b₀ p.1 p.2)) •
          ((fderiv ℝ f₁ (v - p.1)).comp sndCLM)‖ ≤
        MA * MB * (C1' * C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |A (x + toUnitAddTorus 0) (v - a p.1 p.2)| *
            |B (x + toUnitAddTorus 0) (v - b₀ p.1 p.2)| *
            ‖(fderiv ℝ f₁ (v - p.1)).comp sndCLM‖
          ≤ (MA * MB) * (C1' * (C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16))) :=
            mul_le_mul (mul_le_mul haA haB (abs_nonneg _) hMA_nn) hfd1
              (norm_nonneg _) (mul_nonneg hMA_nn hMB_nn)
        _ = _ := by ring
    have h2 : ‖(f₁ (v - p.1) * B (x + toUnitAddTorus 0) (v - b₀ p.1 p.2)) •
          fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            A (x + toUnitAddTorus r.1) r.2) (0, v - a p.1 p.2)‖ ≤
        (C1 * C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) * MB * MA' := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul hfa haB (abs_nonneg _) (mul_nonneg hC1_nn (by positivity)))
        (hMA' _ _) (norm_nonneg _) (mul_nonneg (mul_nonneg hC1_nn (by positivity)) hMB_nn)).trans_eq
        (by ring)
    have h3 : ‖(f₁ (v - p.1) * A (x + toUnitAddTorus 0) (v - a p.1 p.2)) •
          fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            B (x + toUnitAddTorus r.1) r.2) (0, v - b₀ p.1 p.2)‖ ≤
        (C1 * C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) * MA * MB' := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul hfa haA (abs_nonneg _) (mul_nonneg hC1_nn (by positivity)))
        (hMB' _ _) (norm_nonneg _) (mul_nonneg (mul_nonneg hC1_nn (by positivity)) hMA_nn)).trans_eq
        (by ring)
    have hsum_le : ‖(A (x + toUnitAddTorus 0) (v - a p.1 p.2) *
            B (x + toUnitAddTorus 0) (v - b₀ p.1 p.2)) •
            ((fderiv ℝ f₁ (v - p.1)).comp sndCLM) +
          (f₁ (v - p.1) * B (x + toUnitAddTorus 0) (v - b₀ p.1 p.2)) •
            fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              A (x + toUnitAddTorus r.1) r.2) (0, v - a p.1 p.2) +
          (f₁ (v - p.1) * A (x + toUnitAddTorus 0) (v - a p.1 p.2)) •
            fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              B (x + toUnitAddTorus r.1) r.2) (0, v - b₀ p.1 p.2)‖ ≤
        C_exp * (C1' * MA * MB + C1 * MA' * MB + C1 * MA * MB') *
          Real.exp (-‖v - p.1‖ ^ 2 / 16) :=
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
        h3)).trans_eq (by ring)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hθ_bd p.1)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)))
      hsum_le (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (abs_nonneg _)) hMθ_nn)).trans_eq (by dsimp only [C_tot]; ring)
  rw [torusDeriv_def, hd_line.deriv,
    ContinuousLinearMap.integral_apply hint_fd dir]
  have heval : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phaseShiftFDeriv γ φ θ a b₀ f₁ A B x (0, v) p dir) =
      fun p ↦ ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
          (f₁ (v - p.1) * torusDeriv i A x (v - a p.1 p.2) * B x (v - b₀ p.1 p.2)) +
        ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
          (f₁ (v - p.1) * A x (v - a p.1 p.2) * torusDeriv i B x (v - b₀ p.1 p.2)) := by
    ext p
    have hA_eq : fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          A (x + toUnitAddTorus r.1) r.2) (0, v - a p.1 p.2) dir =
        torusDeriv i A x (v - a p.1 p.2) := by
      have h := torusDeriv_eq_fderiv (hA.1.of_le (by simp)) i x 0 (v - a p.1 p.2)
      simpa only [toUnitAddTorus_zero, add_zero] using h.symm
    have hB_eq : fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B (x + toUnitAddTorus r.1) r.2) (0, v - b₀ p.1 p.2) dir =
        torusDeriv i B x (v - b₀ p.1 p.2) := by
      have h := torusDeriv_eq_fderiv (hB.1.of_le (by simp)) i x 0 (v - b₀ p.1 p.2)
      simpa only [toUnitAddTorus_zero, add_zero] using h.symm
    dsimp only [phaseShiftFDeriv, dir]
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, toUnitAddTorus_zero, add_zero]
    rw [show sndCLM (EuclideanSpace.single i (1 : ℝ), 0) = 0 from rfl, map_zero, mul_zero,
      zero_add]
    rw [show fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        A (x + toUnitAddTorus r.1) r.2) (0, v - a p.1 p.2) (EuclideanSpace.single i 1, 0) =
      torusDeriv i A x (v - a p.1 p.2) from hA_eq]
    rw [show fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B (x + toUnitAddTorus r.1) r.2) (0, v - b₀ p.1 p.2) (EuclideanSpace.single i 1, 0) =
      torusDeriv i B x (v - b₀ p.1 p.2) from hB_eq]
    ring
  have hi1 := integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
    ha_cont hb_cont hf₁ (hA.torusDeriv_zero_bdd i) (hB.of_le (Nat.zero_le 1)) x v
  have hi2 := integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
    ha_cont hb_cont hf₁ (hA.of_le (Nat.zero_le 1)) (hB.torusDeriv_zero_bdd i) x v
  rw [heval, integral_add hi1 hi2]
  rfl

lemma velDeriv_guoGammaPhaseShiftOp {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2))
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : HasQMDecay d f₁)
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : HasPhaseBoundedDerivs d 1 A) (hB : HasPhaseBoundedDerivs d 1 B)
    (j : Fin d) :
    velDeriv j (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B) =
      fun x v ↦
        guoGammaPhaseShiftOp d γ φ θ a b₀ (velOnlyDeriv j f₁) A B x v +
        guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ (velDeriv j A) B x v +
        guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A (velDeriv j B) x v := by
  ext x v
  let dir : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (0, EuclideanSpace.single j 1)
  let sndCLM : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have hfd := hasFDerivAt_guoGammaPhaseShiftOp_lift hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
    ha_cont hb_cont hf₁ hA hB x (0, v)
  have hfd0 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B (x + toUnitAddTorus q.1) q.2)
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        phaseShiftFDeriv γ φ θ a b₀ f₁ A B x (0, v) p
        ∂(volume.prod (sphereSurfaceMeasure d)))
      ((0 : EuclideanSpace ℝ (Fin d)), v + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hfd
  have hline : HasFDerivAt (fun s : ℝ ↦
      ((0 : EuclideanSpace ℝ (Fin d)), v + s • EuclideanSpace.single j (1 : ℝ)))
      (ContinuousLinearMap.toSpanSingleton ℝ dir) 0 := by
    have h1 : HasFDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d)))
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 :=
      hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d)) 0
    have h2 : HasFDerivAt (fun s : ℝ ↦ v + s • EuclideanSpace.single j (1 : ℝ))
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))) 0 := by
      convert ((hasDerivAt_const (0 : ℝ) v).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)))).hasFDerivAt
      · ext s; simp
      · simp
    refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun s ↦ ?_)
    ext <;> simp [dir]
  have hd_line : HasDerivAt
      (fun s : ℝ ↦ guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B
        x (v + s • EuclideanSpace.single j 1))
      ((∫ p, phaseShiftFDeriv γ φ θ a b₀ f₁ A B x (0, v) p
        ∂(volume.prod (sphereSurfaceMeasure d))) dir) 0 := by
    refine ((hfd0.comp (0 : ℝ) hline).hasDerivAt.congr_of_eventuallyEq
      (.of_forall fun s ↦ by
        simp only [Function.comp_apply, toUnitAddTorus_zero, add_zero])).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_toSpanSingleton,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hint_fd : Integrable (fun p ↦ phaseShiftFDeriv γ φ θ a b₀ f₁ A B x (0, v) p)
      (volume.prod (sphereSurfaceMeasure d)) := by
    obtain ⟨C1, hC1_nn, hC1⟩ := hf₁.2 0
    obtain ⟨C1', hC1'_nn, hC1'⟩ := exists_fderiv_bound_of_hasQMDecay hf₁
    obtain ⟨MA, hMA_nn, hMA⟩ := hA.2 0 0 (by simp)
    obtain ⟨MA', hMA'_nn, hMA'⟩ := hA.exists_fderiv_lift_bound x
    obtain ⟨MB, hMB_nn, hMB⟩ := hB.2 0 0 (by simp)
    obtain ⟨MB', hMB'_nn, hMB'⟩ := hB.exists_fderiv_lift_bound x
    have hMθ_nn : 0 ≤ Mθ := (abs_nonneg _).trans (hθ_bd 0)
    let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
    let C_tot : ℝ := Mθ * C_exp * (C1' * MA * MB + C1 * MA' * MB + C1 * MA * MB')
    have hm_fd : AEStronglyMeasurable
        (fun p ↦ phaseShiftFDeriv γ φ θ a b₀ f₁ A B x (0, v) p)
        (volume.prod (sphereSurfaceMeasure d)) :=
      aestronglyMeasurable_phaseShiftFDeriv γ hφ_meas hθ_meas ha_cont hb_cont hf₁ hA hB x (0, v)
    refine ((integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁ hφ_meas hφ_int v).const_mul C_tot).mono'
      hm_fd (.of_forall fun p ↦ ?_)
    have hqM := qM_ball_le v (w := p.1) (Metric.mem_ball_self zero_lt_one)
    have hfa : |f₁ (v - p.1)| ≤ C1 * (C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) := by
      have h := hC1 (v - p.1); simp only [velOnlyMultiDeriv_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hqM hC1_nn)
    have hfd1 : ‖(fderiv ℝ f₁ (v - p.1)).comp sndCLM‖ ≤
        C1' * (C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) := by
      have hn : ‖(fderiv ℝ f₁ (v - p.1)).comp sndCLM‖ ≤
          ‖fderiv ℝ f₁ (v - p.1)‖ * ‖sndCLM‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have hsnd : ‖sndCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
          simpa [sndCLM] using norm_snd_le w
      exact (hn.trans (mul_le_mul_of_nonneg_left hsnd (norm_nonneg _))).trans
        (by simpa only [mul_one] using (hC1' _).trans (mul_le_mul_of_nonneg_left hqM hC1'_nn))
    have haA : |A (x + toUnitAddTorus 0) (v - a p.1 p.2)| ≤ MA := by
      simpa [phasePartialDeriv_zero_zero] using hMA x (v - a p.1 p.2)
    have haB : |B (x + toUnitAddTorus 0) (v - b₀ p.1 p.2)| ≤ MB := by
      simpa [phasePartialDeriv_zero_zero] using hMB x (v - b₀ p.1 p.2)
    dsimp only [phaseShiftFDeriv]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h1 : ‖(A (x + toUnitAddTorus 0) (v - a p.1 p.2) *
          B (x + toUnitAddTorus 0) (v - b₀ p.1 p.2)) •
          ((fderiv ℝ f₁ (v - p.1)).comp sndCLM)‖ ≤
        MA * MB * (C1' * C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul haA haB (abs_nonneg _) hMA_nn) hfd1
        (norm_nonneg _) (mul_nonneg hMA_nn hMB_nn)).trans_eq (by ring)
    have h2 : ‖(f₁ (v - p.1) * B (x + toUnitAddTorus 0) (v - b₀ p.1 p.2)) •
          fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            A (x + toUnitAddTorus r.1) r.2) (0, v - a p.1 p.2)‖ ≤
        (C1 * C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) * MB * MA' := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul hfa haB (abs_nonneg _) (mul_nonneg hC1_nn (by positivity)))
        (hMA' _ _) (norm_nonneg _) (mul_nonneg (mul_nonneg hC1_nn (by positivity)) hMB_nn)).trans_eq
        (by ring)
    have h3 : ‖(f₁ (v - p.1) * A (x + toUnitAddTorus 0) (v - a p.1 p.2)) •
          fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            B (x + toUnitAddTorus r.1) r.2) (0, v - b₀ p.1 p.2)‖ ≤
        (C1 * C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) * MA * MB' := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul hfa haA (abs_nonneg _) (mul_nonneg hC1_nn (by positivity)))
        (hMB' _ _) (norm_nonneg _) (mul_nonneg (mul_nonneg hC1_nn (by positivity)) hMA_nn)).trans_eq
        (by ring)
    have hsum_le : ‖(A (x + toUnitAddTorus 0) (v - a p.1 p.2) *
            B (x + toUnitAddTorus 0) (v - b₀ p.1 p.2)) •
            ((fderiv ℝ f₁ (v - p.1)).comp sndCLM) +
          (f₁ (v - p.1) * B (x + toUnitAddTorus 0) (v - b₀ p.1 p.2)) •
            fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              A (x + toUnitAddTorus r.1) r.2) (0, v - a p.1 p.2) +
          (f₁ (v - p.1) * A (x + toUnitAddTorus 0) (v - a p.1 p.2)) •
            fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              B (x + toUnitAddTorus r.1) r.2) (0, v - b₀ p.1 p.2)‖ ≤
        C_exp * (C1' * MA * MB + C1 * MA' * MB + C1 * MA * MB') *
          Real.exp (-‖v - p.1‖ ^ 2 / 16) :=
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
        h3)).trans_eq (by ring)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hθ_bd p.1)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)))
      hsum_le (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (abs_nonneg _)) hMθ_nn)).trans_eq (by dsimp only [C_tot]; ring)
  rw [velDeriv_def, hd_line.deriv,
    ContinuousLinearMap.integral_apply hint_fd dir]
  have heval : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phaseShiftFDeriv γ φ θ a b₀ f₁ A B x (0, v) p dir) =
      fun p ↦ ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
          (velOnlyDeriv j f₁ (v - p.1) * A x (v - a p.1 p.2) * B x (v - b₀ p.1 p.2)) +
        ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
          (f₁ (v - p.1) * velDeriv j A x (v - a p.1 p.2) * B x (v - b₀ p.1 p.2)) +
        ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
          (f₁ (v - p.1) * A x (v - a p.1 p.2) * velDeriv j B x (v - b₀ p.1 p.2)) := by
    ext p
    have hf1_eq : fderiv ℝ f₁ (v - p.1) (EuclideanSpace.single j 1) =
        velOnlyDeriv j f₁ (v - p.1) :=
      (velOnlyDeriv_eq_fderiv j (hf₁.1.of_le (by simp)) (v - p.1)).symm
    have hA_eq : fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          A (x + toUnitAddTorus r.1) r.2) (0, v - a p.1 p.2) dir =
        velDeriv j A x (v - a p.1 p.2) := by
      have h := velDeriv_eq_fderiv (hA.1.of_le (by simp)) j x 0 (v - a p.1 p.2)
      simpa only [toUnitAddTorus_zero, add_zero] using h.symm
    have hB_eq : fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B (x + toUnitAddTorus r.1) r.2) (0, v - b₀ p.1 p.2) dir =
        velDeriv j B x (v - b₀ p.1 p.2) := by
      have h := velDeriv_eq_fderiv (hB.1.of_le (by simp)) j x 0 (v - b₀ p.1 p.2)
      simpa only [toUnitAddTorus_zero, add_zero] using h.symm
    dsimp only [phaseShiftFDeriv, dir]
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, toUnitAddTorus_zero, add_zero]
    rw [show sndCLM (0, EuclideanSpace.single j (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) from rfl]
    rw [hf1_eq]
    rw [show fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        A (x + toUnitAddTorus r.1) r.2) (0, v - a p.1 p.2) (0, EuclideanSpace.single j 1) =
      velDeriv j A x (v - a p.1 p.2) from hA_eq]
    rw [show fderiv ℝ (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B (x + toUnitAddTorus r.1) r.2) (0, v - b₀ p.1 p.2) (0, EuclideanSpace.single j 1) =
      velDeriv j B x (v - b₀ p.1 p.2) from hB_eq]
    ring
  have hi1 := integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
    ha_cont hb_cont (hf₁.velOnlyDeriv j) (hA.of_le (Nat.zero_le 1)) (hB.of_le (Nat.zero_le 1)) x v
  have hi2 := integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
    ha_cont hb_cont hf₁ (hA.velDeriv_zero_bdd j) (hB.of_le (Nat.zero_le 1)) x v
  have hi3 := integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
    ha_cont hb_cont hf₁ (hA.of_le (Nat.zero_le 1)) (hB.velDeriv_zero_bdd j) x v
  have hi12 : Integrable (fun p ↦
      ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
        (velOnlyDeriv j f₁ (v - p.1) * A x (v - a p.1 p.2) * B x (v - b₀ p.1 p.2)) +
      ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
        (f₁ (v - p.1) * velDeriv j A x (v - a p.1 p.2) * B x (v - b₀ p.1 p.2)))
      (volume.prod (sphereSurfaceMeasure d)) := hi1.add hi2
  rw [heval, integral_add hi12 hi3, integral_add hi1 hi2]
  rfl

end ParametricPhaseShift

end MeasureTheory
