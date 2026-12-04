module

public import PaperLib.Analysis.Matrix.UnreducedTridiagonal
public import PaperLib.Analysis.ODE.SubwavelengthGauge

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Transfer Operators, Gauge Symmetrization, and Damped Helmholtz Fundamental Solutions

This module develops paper-independent analytical and matrix-theoretic tools supporting the
subwavelength transmission problem of `PaperLib.Analysis.ODE.SubwavelengthGauge`:

1. **Scaling and symmetrizing gauge weights**: scalar homogeneity
   `ODE.IsSubwavelengthResonance.smul`, exponential symmetrizing weights
   `ODE.gaugeWeight γ ℓ i = exp (i γ ℓ)` rendering `ODE.gaugeCapMat N γ ℓ s` self-adjoint and
   positive semidefinite (`ODE.gaugeWeight_mul_gaugeCapMat_symm`,
   `ODE.gaugeCapMat_eigenvalue_nonneg`), and uniqueness of the constant zero eigenspace
   (`ODE.gaugeCapMat_zero_eigenvector_const`).
2. **Damped Helmholtz fundamental solutions**: explicit complex-analytic fundamental pair
   `ODE.dampedHelmholtzFundOne` and `ODE.dampedHelmholtzFundTwo` solving
   `u'' + γ u' + w u = 0` on `ℝ` uniformly across the low-frequency disk `‖w‖ ≤ γ ^ 2 / 8`,
   together with exact `w = 0` evaluations, initial values at `t = 0`, uniform bounds on `[0, ℓ]`,
   and explicit Lipschitz estimates in `w`.

## Main declarations

- `ODE.IsSubwavelengthResonance.smul`.
- `ODE.gaugeWeight`, `ODE.gaugeWeight_pos`, `ODE.gaugeWeight_mul_gaugeCapMat_symm`,
  `ODE.gaugeWeight_mulVec_gaugeCapMat_eq`, `ODE.gaugeCapMat_zero_eigenvector_const`,
  `ODE.gaugeCapMat_eigenvalue_nonneg`.
- `ODE.dampedHelmholtzFundOne`, `ODE.dampedHelmholtzFundTwo`, `ODE.dampedHelmholtzFundTwoDeriv`,
  `ODE.dampedHelmholtzFundTwo_zero_left`, `ODE.dampedHelmholtzFundTwoDeriv_zero_left`,
  `ODE.dampedHelmholtzFundOne_zero_left`, `ODE.dampedHelmholtzFund_zero_right`,
  `ODE.hasDerivAt_dampedHelmholtzFund`, `ODE.norm_dampedHelmholtzFund_le`,
  `ODE.exists_lipschitz_dampedHelmholtzFund`.
-/

public section

open scoped BigOperators Matrix NNReal

namespace ODE

/-! ### 1. Scaling Invariance and Gauge Capacitance Symmetrization -/

section GaugeSymmetrization

/-- Scaling invariance of `ODE.IsSubwavelengthResonance`: if `(ω, u)` is a solution, then
`(ω, fun x ↦ α * u x)` is also a solution for every `α : ℂ`. -/
theorem IsSubwavelengthResonance.smul {N : ℕ} {c : SubwavelengthChain N}
    {m : SubwavelengthMedium} {ω : ℂ} {u : ℝ → ℂ}
    (h : IsSubwavelengthResonance c m ω u) (α : ℂ) :
    IsSubwavelengthResonance c m ω (fun x ↦ α * u x) := by
  rw [isSubwavelengthResonance_def] at h ⊢
  rcases h with ⟨hcont, du, hres, hgap, hsom, hflux⟩
  refine ⟨continuous_const.mul hcont, fun x ↦ α * du x, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    rcases hres i x hx with ⟨hd1, hd2⟩
    refine ⟨hd1.const_mul α, ?_⟩
    convert hd2.const_mul α using 1
    ring
  · intro i x hx
    rcases hgap i x hx with ⟨hd1, hd2⟩
    refine ⟨hd1.const_mul α, ?_⟩
    convert hd2.const_mul α using 1
    ring
  · intro h0
    rcases hsom h0 with ⟨hL, hR⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hL x hx with ⟨hd1, hd2, hsomL⟩
      refine ⟨hd1.const_mul α, ?_, ?_⟩
      · convert hd2.const_mul α using 1
        ring
      · linear_combination α * hsomL
    · rcases hR x hx with ⟨hd1, hd2, hsomR⟩
      refine ⟨hd1.const_mul α, ?_, ?_⟩
      · convert hd2.const_mul α using 1
        ring
      · linear_combination α * hsomR
  · intro i
    rcases hflux i with ⟨lL, rL, lR, rR, hlL, hrL, hfluxL, hlR, hrR, hfluxR⟩
    refine ⟨α * lL, α * rL, α * lR, α * rR, hlL.const_mul α, hrL.const_mul α, ?_,
      hlR.const_mul α, hrR.const_mul α, ?_⟩
    · calc α * rL / (m.ρb : ℂ) = α * (rL / (m.ρb : ℂ)) := by ring
        _ = α * (lL / (m.ρ : ℂ)) := by rw [hfluxL]
        _ = α * lL / (m.ρ : ℂ) := by ring
    · calc α * lR / (m.ρb : ℂ) = α * (lR / (m.ρb : ℂ)) := by ring
        _ = α * (rR / (m.ρ : ℂ)) := by rw [hfluxR]
        _ = α * rR / (m.ρ : ℂ) := by ring

/-- Exponential symmetrizing weight `W_i = exp (i γ ℓ)` for `ODE.gaugeCapMat N γ ℓ s`. -/
noncomputable def gaugeWeight (γ ℓ : ℝ) {N : ℕ} (i : Fin N) : ℝ :=
  Real.exp ((i.1 : ℝ) * (γ * ℓ))

/-- Unfolding lemma for `ODE.gaugeWeight`. -/
theorem gaugeWeight_def (γ ℓ : ℝ) {N : ℕ} (i : Fin N) :
    gaugeWeight γ ℓ i = Real.exp ((i.1 : ℝ) * (γ * ℓ)) := by rfl

/-- Strict positivity of `ODE.gaugeWeight`. -/
theorem gaugeWeight_pos (γ ℓ : ℝ) {N : ℕ} (i : Fin N) : 0 < gaugeWeight γ ℓ i :=
  Real.exp_pos _

private lemma exp_gauge_ratio (x : ℝ) (hx : x ≠ 0) :
    Real.exp x * (1 / (1 - Real.exp x)) = -(1 / (1 - Real.exp (-x))) := by
  have hexp_ne0 : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have hexp_ne1 : Real.exp x ≠ 1 :=
    fun h ↦ hx (Real.exp_injective (h.trans Real.exp_zero.symm))
  have h1 : 1 - Real.exp x ≠ 0 := sub_ne_zero.mpr hexp_ne1.symm
  have h2 : 1 - (Real.exp x)⁻¹ ≠ 0 := by
    intro h0; exact hexp_ne1 (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
  rw [Real.exp_neg]
  field_simp [h1, h2]
  ring

/-- Symmetrization of `ODE.gaugeCapMat`: the weighted matrix `S i j = gaugeWeight γ ℓ i * C i j`
is symmetric whenever `2 ≤ N`, `γ ≠ 0`, and `ℓ ≠ 0`. -/
theorem gaugeWeight_mul_gaugeCapMat_symm {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ}
    (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) (i j : Fin N) :
    gaugeWeight γ ℓ i * gaugeCapMat N γ ℓ s i j =
      gaugeWeight γ ℓ j * gaugeCapMat N γ ℓ s j i := by
  rw [gaugeCapMat_apply hN hγ hℓ, gaugeCapMat_apply hN hγ hℓ]
  have hgl : γ * ℓ ≠ 0 := mul_ne_zero hγ hℓ
  have hrat := exp_gauge_ratio (γ * ℓ) hgl
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    split_ifs <;> try (exfalso; omega)
    · rw [gaugeWeight_def, gaugeWeight_def, show i.1 = j.1 + 1 by omega]
      push_cast
      rw [add_mul, one_mul, Real.exp_add]
      calc Real.exp ((j.1 : ℝ) * (γ * ℓ)) * Real.exp (γ * ℓ) *
            ((γ / s) * (1 / (1 - Real.exp (γ * ℓ))))
          = Real.exp ((j.1 : ℝ) * (γ * ℓ)) * (γ / s) *
              (Real.exp (γ * ℓ) * (1 / (1 - Real.exp (γ * ℓ)))) := by ring
        _ = Real.exp ((j.1 : ℝ) * (γ * ℓ)) * (γ / s) *
              (-(1 / (1 - Real.exp (-(γ * ℓ))))) := by rw [hrat]
        _ = Real.exp ((j.1 : ℝ) * (γ * ℓ)) *
              (-(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))) := by
            rw [show -γ * ℓ = -(γ * ℓ) by ring]; ring
    · rw [gaugeWeight_def, gaugeWeight_def, show j.1 = i.1 + 1 by omega]
      push_cast
      rw [add_mul, one_mul, Real.exp_add]
      calc Real.exp ((i.1 : ℝ) * (γ * ℓ)) *
            (-(γ / s) * (1 / (1 - Real.exp (-γ * ℓ))))
          = Real.exp ((i.1 : ℝ) * (γ * ℓ)) * (γ / s) *
              (-(1 / (1 - Real.exp (-(γ * ℓ))))) := by
            rw [show -γ * ℓ = -(γ * ℓ) by ring]; ring
        _ = Real.exp ((i.1 : ℝ) * (γ * ℓ)) * (γ / s) *
              (Real.exp (γ * ℓ) * (1 / (1 - Real.exp (γ * ℓ)))) := by rw [← hrat]
        _ = Real.exp ((i.1 : ℝ) * (γ * ℓ)) * Real.exp (γ * ℓ) *
              ((γ / s) * (1 / (1 - Real.exp (γ * ℓ)))) := by ring
    · ring

/-- Self-adjointness of `ODE.gaugeCapMat` over `ℂ` with respect to the weighted pairing
`∑ i, gaugeWeight γ ℓ i * x i * y i`. -/
theorem gaugeWeight_mulVec_gaugeCapMat_eq {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ}
    (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) (x y : Fin N → ℂ) :
    ∑ i : Fin N, (gaugeWeight γ ℓ i : ℂ) * x i *
        ((gaugeCapMat N γ ℓ s).map Complex.ofRealHom *ᵥ y) i =
      ∑ i : Fin N, (gaugeWeight γ ℓ i : ℂ) *
        ((gaugeCapMat N γ ℓ s).map Complex.ofRealHom *ᵥ x) i * y i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsymm : (gaugeWeight γ ℓ i : ℂ) * (gaugeCapMat N γ ℓ s i j : ℂ) =
      (gaugeWeight γ ℓ j : ℂ) * (gaugeCapMat N γ ℓ s j i : ℂ) := by
    exact_mod_cast gaugeWeight_mul_gaugeCapMat_symm (s := s) hN hγ hℓ i j
  dsimp [Complex.ofRealHom]
  calc (gaugeWeight γ ℓ i : ℂ) * x i * ((gaugeCapMat N γ ℓ s i j : ℂ) * y j)
      = ((gaugeWeight γ ℓ i : ℂ) * (gaugeCapMat N γ ℓ s i j : ℂ)) * x i * y j := by ring
    _ = ((gaugeWeight γ ℓ j : ℂ) * (gaugeCapMat N γ ℓ s j i : ℂ)) * x i * y j := by rw [hsymm]
    _ = (gaugeWeight γ ℓ j : ℂ) * ((gaugeCapMat N γ ℓ s j i : ℂ) * x i) * y j := by ring

/-- Every zero-eigenvalue vector of `ODE.gaugeCapMat N γ ℓ s` is a scalar multiple of the
all-ones vector `1` when `2 ≤ N` and `γ, ℓ, s ≠ 0`. -/
theorem gaugeCapMat_zero_eigenvector_const {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ}
    (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) (hs : s ≠ 0) {a : Fin N → ℝ}
    (ha : gaugeCapMat N γ ℓ s *ᵥ a = 0) :
    ∃ c : ℝ, a = c • (fun _ : Fin N ↦ (1 : ℝ)) := by
  have hband : ∀ i j : Fin N, i.1 + 1 < j.1 → gaugeCapMat N γ ℓ s i j = 0 := by
    intro i j hij
    rw [gaugeCapMat_apply hN hγ hℓ]
    have h1 : i ≠ j := Fin.ne_of_val_ne (by omega)
    have h2 : i.1 ≠ j.1 + 1 := by omega
    have h3 : i.1 + 1 ≠ j.1 := by omega
    simp [h1, h2, h3]
  have hsuper : ∀ i : Fin (N - 1),
      gaugeCapMat N γ ℓ s ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0 := by
    intro i
    rw [gaugeCapMat_apply hN hγ hℓ]
    have h1 : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨i.1 + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have h2 : ¬ (i.1 = i.1 + 1 + 1) := by omega
    simp only [h1, h2, ↓reduceIte]
    have hgl : -γ * ℓ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hγ) hℓ
    have hden : 1 - Real.exp (-γ * ℓ) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hgl (Real.exp_injective (h.symm.trans Real.exp_zero.symm)))
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hγ hs)) (one_div_ne_zero hden)
  have ha0 : gaugeCapMat N γ ℓ s *ᵥ a = (0 : ℝ) • a := by simpa using ha
  have h10 : gaugeCapMat N γ ℓ s *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) =
      (0 : ℝ) • (fun _ : Fin N ↦ (1 : ℝ)) := by
    rw [zero_smul]
    exact gaugeCapMat_mulVec_ones hN hγ hℓ
  exact Matrix.exists_smul_eq_of_upperHessenberg_mulVec_eq_smul hband hsuper ha0 h10
    fun h ↦ one_ne_zero (congrFun h ⟨0, by omega⟩)

private lemma gaugeCapMat_offDiag_nonpos {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ}
    (hγ : γ ≠ 0) (hℓ : 0 < ℓ) (hs : 0 < s) {i j : Fin N} (hij : i ≠ j) :
    gaugeCapMat N γ ℓ s i j ≤ 0 := by
  rw [gaugeCapMat_apply hN hγ (ne_of_gt hℓ)]
  simp only [hij, ↓reduceIte]
  split_ifs with h1 h2
  · rcases lt_or_gt_of_ne hγ with hγn | hγp
    · have hexp : Real.exp (γ * ℓ) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hγn hℓ)
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hγn.le hs.le)
        (one_div_nonneg.mpr (by linarith))
    · have hexp : 1 < Real.exp (γ * ℓ) := Real.one_lt_exp_iff.mpr (mul_pos hγp hℓ)
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hγp.le hs.le)
        (one_div_nonpos.mpr (by linarith))
  · rcases lt_or_gt_of_ne hγ with hγn | hγp
    · have hexp : 1 < Real.exp (-γ * ℓ) := Real.one_lt_exp_iff.mpr (by nlinarith)
      exact mul_nonpos_of_nonneg_of_nonpos
        (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hγn.le hs.le))
        (one_div_nonpos.mpr (by linarith))
    · have hexp : Real.exp (-γ * ℓ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg hγp.le hs.le))
        (one_div_nonneg.mpr (by linarith))
  · exact le_rfl

/-- Nonnegativity of every real eigenvalue of `ODE.gaugeCapMat N γ ℓ s` when `2 ≤ N`, `γ ≠ 0`,
`0 < ℓ`, and `0 < s`. -/
theorem gaugeCapMat_eigenvalue_nonneg {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ}
    (hγ : γ ≠ 0) (hℓ : 0 < ℓ) (hs : 0 < s) {lam : ℝ} {a : Fin N → ℝ}
    (ha_ne : a ≠ 0) (ha_mv : gaugeCapMat N γ ℓ s *ᵥ a = lam • a) :
    0 ≤ lam := by
  let C := gaugeCapMat N γ ℓ s
  let W : Fin N → ℝ := gaugeWeight γ ℓ
  let S : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ W i * C i j
  have hS_symm : ∀ i j, S i j = S j i := fun i j ↦
    gaugeWeight_mul_gaugeCapMat_symm hN hγ (ne_of_gt hℓ) i j
  have hS_row : ∀ i : Fin N, ∑ j : Fin N, S i j = 0 := fun i ↦ by
    have hrow := congrFun (gaugeCapMat_mulVec_ones (s := s) hN hγ (ne_of_gt hℓ)) i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hrow
    calc ∑ j : Fin N, S i j = ∑ j : Fin N, W i * C i j := rfl
      _ = W i * ∑ j : Fin N, C i j := (Finset.mul_sum _ _ _).symm
      _ = W i * 0 := by rw [hrow]
      _ = 0 := mul_zero _
  have hS_col : ∀ j : Fin N, ∑ i : Fin N, S i j = 0 := fun j ↦ by
    calc ∑ i : Fin N, S i j = ∑ i : Fin N, S j i :=
          Finset.sum_congr rfl fun i _ ↦ hS_symm i j
      _ = 0 := hS_row j
  have hquad :
      ∑ i : Fin N, ∑ j : Fin N, (-S i j) * (a i - a j) ^ 2 =
        2 * lam * ∑ i : Fin N, W i * a i ^ 2 := by
    have hexp :
        ∑ i : Fin N, ∑ j : Fin N, (-S i j) * (a i - a j) ^ 2 =
          -(∑ i : Fin N, ∑ j : Fin N, S i j * a i ^ 2) +
            2 * (∑ i : Fin N, ∑ j : Fin N, S i j * a i * a j) -
            (∑ i : Fin N, ∑ j : Fin N, S i j * a j ^ 2) := by
      have hterm : ∀ i j : Fin N, (-S i j) * (a i - a j) ^ 2 =
          -(S i j * a i ^ 2) + 2 * (S i j * a i * a j) - S i j * a j ^ 2 := fun i j ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.mul_sum]
    have h1 : ∑ i : Fin N, ∑ j : Fin N, S i j * a i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      calc ∑ j : Fin N, S i j * a i ^ 2 = (∑ j : Fin N, S i j) * a i ^ 2 :=
            (Finset.sum_mul _ _ _).symm
        _ = 0 * a i ^ 2 := by rw [hS_row i]
        _ = 0 := zero_mul _
    have h2 : ∑ i : Fin N, ∑ j : Fin N, S i j * a j ^ 2 = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      calc ∑ i : Fin N, S i j * a j ^ 2 = (∑ i : Fin N, S i j) * a j ^ 2 :=
            (Finset.sum_mul _ _ _).symm
        _ = 0 * a j ^ 2 := by rw [hS_col j]
        _ = 0 := zero_mul _
    have h3 : ∑ i : Fin N, ∑ j : Fin N, S i j * a i * a j =
        lam * ∑ i : Fin N, W i * a i ^ 2 := by
      calc ∑ i : Fin N, ∑ j : Fin N, S i j * a i * a j
          = ∑ i : Fin N, W i * a i * (C *ᵥ a) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, S, Matrix.of_apply]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : Fin N, W i * a i * (lam * a i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [congrFun ha_mv i, Pi.smul_apply, smul_eq_mul]
        _ = lam * ∑ i : Fin N, W i * a i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, h1, h2, h3]
    ring
  have hnonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (-S i j) * (a i - a j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · refine mul_nonneg ?_ (sq_nonneg _)
      have hW : 0 ≤ W i := (gaugeWeight_pos γ ℓ i).le
      have hC : C i j ≤ 0 := gaugeCapMat_offDiag_nonpos hN hγ hℓ hs hij
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hW hC)
  have hnorm_pos : 0 < ∑ i : Fin N, W i * a i ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp ha_ne
    have hterm_pos : 0 < W k * a k ^ 2 :=
      mul_pos (gaugeWeight_pos γ ℓ k) (sq_pos_of_ne_zero hk)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (gaugeWeight_pos γ ℓ i).le (sq_nonneg (a i)))
        (Finset.mem_univ k))
  rw [hquad] at hnonneg
  nlinarith

end GaugeSymmetrization

/-! ### 2. Damped Helmholtz Fundamental Solutions -/

section DampedHelmholtz

private noncomputable def dampedDiscSqrt (γ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - 4 * w / (γ : ℂ) ^ 2))

private noncomputable def dampedRootPlus (γ : ℝ) (w : ℂ) : ℂ :=
  (-(γ : ℂ) + (γ : ℂ) * dampedDiscSqrt γ w) / 2

private noncomputable def dampedRootMinus (γ : ℝ) (w : ℂ) : ℂ :=
  (-(γ : ℂ) - (γ : ℂ) * dampedDiscSqrt γ w) / 2

/-- Second fundamental solution `φ₂(t)` of the damped Helmholtz equation
`u'' + γ u' + w u = 0` normalized by `φ₂(0) = 0`, `φ₂'(0) = 1`, defined analytically for
`‖w‖ ≤ γ ^ 2 / 8` via the characteristic roots of `r ^ 2 + γ r + w = 0`. -/
noncomputable def dampedHelmholtzFundTwo (γ : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  (Complex.exp (dampedRootPlus γ w * t) - Complex.exp (dampedRootMinus γ w * t)) /
    (dampedRootPlus γ w - dampedRootMinus γ w)

/-- First derivative `φ₂'(t)` of `ODE.dampedHelmholtzFundTwo`. -/
noncomputable def dampedHelmholtzFundTwoDeriv (γ : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  (dampedRootPlus γ w * Complex.exp (dampedRootPlus γ w * t) -
      dampedRootMinus γ w * Complex.exp (dampedRootMinus γ w * t)) /
    (dampedRootPlus γ w - dampedRootMinus γ w)

/-- First fundamental solution `φ₁(t)` of the damped Helmholtz equation
`u'' + γ u' + w u = 0` normalized by `φ₁(0) = 1`, `φ₁'(0) = 0`. -/
noncomputable def dampedHelmholtzFundOne (γ : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (dampedRootPlus γ w * t) - dampedRootPlus γ w * dampedHelmholtzFundTwo γ w t

private lemma one_sub_disc_bounds {γ : ℝ} (hγ : γ ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ γ ^ 2 / 8) :
    let ζ : ℂ := 4 * w / (γ : ℂ) ^ 2
    ‖ζ‖ ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ (1 - ζ).re ∧ ‖1 - ζ‖ ≤ 3 / 2 ∧
      1 - ζ ∈ Complex.slitPlane ∧ 1 - ζ ≠ 0 := by
  intro ζ
  have hγ2 : (0 : ℝ) < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hnorm_γ2 : ‖(γ : ℂ) ^ 2‖ = γ ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hζ : ‖ζ‖ ≤ 1 / 2 := by
    dsimp [ζ]
    rw [norm_div, norm_mul, Complex.norm_ofNat, hnorm_γ2]
    rw [div_le_iff₀ hγ2]
    linarith
  have hre_abs : |ζ.re| ≤ 1 / 2 := (Complex.abs_re_le_norm ζ).trans hζ
  have hre : (1 / 2 : ℝ) ≤ (1 - ζ).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [(abs_le.mp hre_abs).2]
  have hnorm_ub : ‖1 - ζ‖ ≤ 3 / 2 := by
    calc ‖1 - ζ‖ ≤ ‖(1 : ℂ)‖ + ‖ζ‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith
      _ = 3 / 2 := by norm_num
  have hslit : 1 - ζ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hne : 1 - ζ ≠ 0 := Complex.slitPlane_ne_zero hslit
  exact ⟨hζ, hre, hnorm_ub, hslit, hne⟩

private lemma dampedDiscSqrt_sq {γ : ℝ} (hγ : γ ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ γ ^ 2 / 8) :
    dampedDiscSqrt γ w ^ 2 = 1 - 4 * w / (γ : ℂ) ^ 2 := by
  have hb := one_sub_disc_bounds hγ hw
  dsimp [dampedDiscSqrt]
  rw [← Complex.exp_nat_mul]
  have h2 : (2 : ℕ) * ((1 / 2 : ℂ) * Complex.log (1 - 4 * w / (γ : ℂ) ^ 2)) =
      Complex.log (1 - 4 * w / (γ : ℂ) ^ 2) := by
    push_cast; ring
  rw [h2, Complex.exp_log hb.2.2.2.2]

private lemma dampedDiscSqrt_norm_bounds {γ : ℝ} (hγ : γ ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ γ ^ 2 / 8) :
    (1 / 2 : ℝ) ≤ ‖dampedDiscSqrt γ w‖ ∧ ‖dampedDiscSqrt γ w‖ ≤ 2 := by
  have hsq : ‖dampedDiscSqrt γ w‖ ^ 2 = ‖1 - 4 * w / (γ : ℂ) ^ 2‖ := by
    rw [← norm_pow, dampedDiscSqrt_sq hγ hw]
  have hb := one_sub_disc_bounds hγ hw
  have hlb_norm : (1 / 2 : ℝ) ≤ ‖1 - 4 * w / (γ : ℂ) ^ 2‖ :=
    hb.2.1.trans (Complex.re_le_norm _)
  have hub_norm : ‖1 - 4 * w / (γ : ℂ) ^ 2‖ ≤ 3 / 2 := hb.2.2.1
  constructor
  · nlinarith [norm_nonneg (dampedDiscSqrt γ w)]
  · nlinarith [norm_nonneg (dampedDiscSqrt γ w)]

private lemma dampedRoots_relations {γ : ℝ} (hγ : γ ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ γ ^ 2 / 8) :
    dampedRootPlus γ w + dampedRootMinus γ w = -(γ : ℂ) ∧
    dampedRootPlus γ w * dampedRootMinus γ w = w ∧
    dampedRootPlus γ w - dampedRootMinus γ w = (γ : ℂ) * dampedDiscSqrt γ w ∧
    dampedRootPlus γ w - dampedRootMinus γ w ≠ 0 ∧
    dampedRootPlus γ w ^ 2 + (γ : ℂ) * dampedRootPlus γ w + w = 0 ∧
    dampedRootMinus γ w ^ 2 + (γ : ℂ) * dampedRootMinus γ w + w = 0 := by
  have hsq := dampedDiscSqrt_sq hγ hw
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hdiff : dampedRootPlus γ w - dampedRootMinus γ w = (γ : ℂ) * dampedDiscSqrt γ w := by
    dsimp [dampedRootPlus, dampedRootMinus]; ring
  have hne : dampedRootPlus γ w - dampedRootMinus γ w ≠ 0 := by
    rw [hdiff]
    exact mul_ne_zero hγc (Complex.exp_ne_zero _)
  have hsum : dampedRootPlus γ w + dampedRootMinus γ w = -(γ : ℂ) := by
    dsimp [dampedRootPlus, dampedRootMinus]; ring
  have hprod : dampedRootPlus γ w * dampedRootMinus γ w = w := by
    dsimp [dampedRootPlus, dampedRootMinus]
    calc (-(γ : ℂ) + (γ : ℂ) * dampedDiscSqrt γ w) / 2 *
          ((-(γ : ℂ) - (γ : ℂ) * dampedDiscSqrt γ w) / 2)
        = (γ : ℂ) ^ 2 * (1 - dampedDiscSqrt γ w ^ 2) / 4 := by ring
      _ = (γ : ℂ) ^ 2 * (4 * w / (γ : ℂ) ^ 2) / 4 := by rw [hsq]; ring_nf
      _ = w := by field_simp [hγc]
  refine ⟨hsum, hprod, hdiff, hne, ?_, ?_⟩
  · linear_combination dampedRootPlus γ w * hsum - hprod
  · linear_combination dampedRootMinus γ w * hsum - hprod

/-- Exact evaluation `ODE.dampedHelmholtzFundTwo γ 0 t = (1 - exp (-γ t)) / γ`. -/
@[simp]
theorem dampedHelmholtzFundTwo_zero_left {γ : ℝ} (_hγ : γ ≠ 0) (t : ℝ) :
    dampedHelmholtzFundTwo γ 0 t = (1 - Complex.exp (-(γ : ℂ) * t)) / (γ : ℂ) := by
  have hq : dampedDiscSqrt γ 0 = 1 := by simp [dampedDiscSqrt]
  have hr1 : dampedRootPlus γ 0 = 0 := by simp [dampedRootPlus, hq]
  have hr2 : dampedRootMinus γ 0 = -(γ : ℂ) := by simp only [dampedRootMinus, hq]; ring
  rw [dampedHelmholtzFundTwo, hr1, hr2]
  simp

/-- Exact evaluation `ODE.dampedHelmholtzFundTwoDeriv γ 0 t = exp (-γ t)`. -/
@[simp]
theorem dampedHelmholtzFundTwoDeriv_zero_left {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    dampedHelmholtzFundTwoDeriv γ 0 t = Complex.exp (-(γ : ℂ) * t) := by
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hq : dampedDiscSqrt γ 0 = 1 := by simp [dampedDiscSqrt]
  have hr1 : dampedRootPlus γ 0 = 0 := by simp [dampedRootPlus, hq]
  have hr2 : dampedRootMinus γ 0 = -(γ : ℂ) := by simp only [dampedRootMinus, hq]; ring
  rw [dampedHelmholtzFundTwoDeriv, hr1, hr2]
  simp only [zero_mul, Complex.exp_zero, mul_one, sub_neg_eq_add, neg_mul, zero_add]
  rw [mul_div_cancel_left₀ _ hγc]

/-- Exact evaluation `ODE.dampedHelmholtzFundOne γ 0 t = 1`. -/
@[simp]
theorem dampedHelmholtzFundOne_zero_left {γ : ℝ} (t : ℝ) :
    dampedHelmholtzFundOne γ 0 t = 1 := by
  have hq : dampedDiscSqrt γ 0 = 1 := by simp [dampedDiscSqrt]
  have hr1 : dampedRootPlus γ 0 = 0 := by simp [dampedRootPlus, hq]
  simp [dampedHelmholtzFundOne, hr1]

/-- Initial values of `ODE.dampedHelmholtzFundTwo`, `ODE.dampedHelmholtzFundTwoDeriv`, and
`ODE.dampedHelmholtzFundOne` at `t = 0`. -/
@[simp]
theorem dampedHelmholtzFund_zero_right {γ : ℝ} (hγ : γ ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ γ ^ 2 / 8) :
    dampedHelmholtzFundTwo γ w 0 = 0 ∧
    dampedHelmholtzFundTwoDeriv γ w 0 = 1 ∧
    dampedHelmholtzFundOne γ w 0 = 1 := by
  have hne := (dampedRoots_relations hγ hw).2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · simp [dampedHelmholtzFundTwo]
  · simp [dampedHelmholtzFundTwoDeriv, div_self hne]
  · simp [dampedHelmholtzFundOne, dampedHelmholtzFundTwo]

/-- Exact derivative identities in `t` showing that `ODE.dampedHelmholtzFundOne` and
`ODE.dampedHelmholtzFundTwo` solve `u'' + γ u' + w u = 0` on `ℝ` whenever `γ ≠ 0` and
`‖w‖ ≤ γ ^ 2 / 8`. -/
theorem hasDerivAt_dampedHelmholtzFund {γ : ℝ} (hγ : γ ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ γ ^ 2 / 8)
    (t : ℝ) :
    HasDerivAt (dampedHelmholtzFundTwo γ w) (dampedHelmholtzFundTwoDeriv γ w t) t ∧
    HasDerivAt (dampedHelmholtzFundTwoDeriv γ w)
      (-(w * dampedHelmholtzFundTwo γ w t + (γ : ℂ) * dampedHelmholtzFundTwoDeriv γ w t)) t ∧
    HasDerivAt (dampedHelmholtzFundOne γ w) (-w * dampedHelmholtzFundTwo γ w t) t ∧
    HasDerivAt (fun x : ℝ ↦ -w * dampedHelmholtzFundTwo γ w x)
      (-(w * dampedHelmholtzFundOne γ w t + (γ : ℂ) * (-w * dampedHelmholtzFundTwo γ w t))) t := by
  obtain ⟨hsum, hprod, _, hne, hquad1, hquad2⟩ := dampedRoots_relations hγ hw
  let r1 := dampedRootPlus γ w
  let r2 := dampedRootMinus γ w
  have hexp1 : HasDerivAt (fun x : ℝ ↦ Complex.exp (r1 * (x : ℂ)))
      (r1 * Complex.exp (r1 * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ r1 * (x : ℂ)) r1 t := by
      convert (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul r1 using 1
      · funext x; rfl
      · simp
    convert hlin.cexp using 1
    ring
  have hexp2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (r2 * (x : ℂ)))
      (r2 * Complex.exp (r2 * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ r2 * (x : ℂ)) r2 t := by
      convert (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul r2 using 1
      · funext x; rfl
      · simp
    convert hlin.cexp using 1
    ring
  have hd2 : HasDerivAt (dampedHelmholtzFundTwo γ w) (dampedHelmholtzFundTwoDeriv γ w t) t := by
    change HasDerivAt (fun x : ℝ ↦ (Complex.exp (r1 * (x : ℂ)) - Complex.exp (r2 * (x : ℂ))) /
      (r1 - r2)) _ t
    exact (hexp1.sub hexp2).div_const (r1 - r2)
  have hd2' : HasDerivAt (dampedHelmholtzFundTwoDeriv γ w)
      (-(w * dampedHelmholtzFundTwo γ w t + (γ : ℂ) * dampedHelmholtzFundTwoDeriv γ w t)) t := by
    have hraw : HasDerivAt (dampedHelmholtzFundTwoDeriv γ w)
        ((r1 * (r1 * Complex.exp (r1 * t)) - r2 * (r2 * Complex.exp (r2 * t))) / (r1 - r2)) t :=
      ((hexp1.const_mul r1).sub (hexp2.const_mul r2)).div_const (r1 - r2)
    convert hraw using 1
    dsimp only [dampedHelmholtzFundTwo, dampedHelmholtzFundTwoDeriv, r1, r2]
    apply mul_right_cancel₀ hne
    simp only [neg_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hne]
    linear_combination -Complex.exp (dampedRootPlus γ w * t) * hquad1 +
      Complex.exp (dampedRootMinus γ w * t) * hquad2
  have hd1 : HasDerivAt (dampedHelmholtzFundOne γ w) (-w * dampedHelmholtzFundTwo γ w t) t := by
    have hraw : HasDerivAt (dampedHelmholtzFundOne γ w)
        (r1 * Complex.exp (r1 * t) - r1 * dampedHelmholtzFundTwoDeriv γ w t) t :=
      hexp1.sub (hd2.const_mul r1)
    convert hraw using 1
    dsimp only [dampedHelmholtzFundTwo, dampedHelmholtzFundTwoDeriv, r1, r2]
    apply mul_right_cancel₀ hne
    simp only [sub_mul, mul_assoc, div_mul_cancel₀ _ hne]
    linear_combination (Complex.exp (dampedRootPlus γ w * t) -
      Complex.exp (dampedRootMinus γ w * t)) * hprod
  have hd1' : HasDerivAt (fun x : ℝ ↦ -w * dampedHelmholtzFundTwo γ w x)
      (-(w * dampedHelmholtzFundOne γ w t + (γ : ℂ) * (-w * dampedHelmholtzFundTwo γ w t))) t := by
    have hraw := hd2.const_mul (-w)
    convert hraw using 1
    dsimp only [dampedHelmholtzFundOne, dampedHelmholtzFundTwo, dampedHelmholtzFundTwoDeriv, r1, r2]
    apply mul_right_cancel₀ hne
    simp only [neg_mul, add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hne]
    linear_combination w * (Complex.exp (dampedRootPlus γ w * t) -
      Complex.exp (dampedRootMinus γ w * t)) * hsum
  exact ⟨hd2, hd2', hd1, hd1'⟩

private lemma lipschitzOnWith_mul_closedBall {E : Type*} [NormedAddCommGroup E]
    {s : Set E} {f g : E → ℂ} {Kf Kg Bf Bg : ℝ≥0}
    (hfL : LipschitzOnWith Kf f s) (hgL : LipschitzOnWith Kg g s)
    (hfB : ∀ x ∈ s, ‖f x‖ ≤ (Bf : ℝ)) (hgB : ∀ x ∈ s, ‖g x‖ ≤ (Bg : ℝ)) :
    LipschitzOnWith (Bf * Kg + Kf * Bg) (fun x ↦ f x * g x) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := lipschitzOnWith_iff_dist_le_mul.mp hfL x hx y hy
  have h2 := lipschitzOnWith_iff_dist_le_mul.mp hgL x hx y hy
  rw [dist_eq_norm, dist_eq_norm] at h1 h2
  calc ‖f x * g x - f y * g y‖
      = ‖f x * (g x - g y) + (f x - f y) * g y‖ := by ring_nf
    _ ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ (Bf : ℝ) * (Kg * ‖x - y‖) + (Kf * ‖x - y‖) * (Bg : ℝ) := by
        gcongr
        · exact hfB x hx
        · exact hgB y hy
    _ = ((Bf * Kg + Kf * Bg : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring

private lemma lipschitzOnWith_dampedDiscSqrt {γ : ℝ} (hγ : γ ≠ 0) :
    LipschitzOnWith ⟨8 / γ ^ 2, by positivity⟩ (dampedDiscSqrt γ)
      (Metric.closedBall (0 : ℂ) (γ ^ 2 / 8)) := by
  let s : Set ℂ := Metric.closedBall (0 : ℂ) (γ ^ 2 / 8)
  have hderiv : ∀ w ∈ s, HasDerivAt (dampedDiscSqrt γ)
      (-2 / ((γ : ℂ) ^ 2 * (1 - 4 * w / (γ : ℂ) ^ 2)) * dampedDiscSqrt γ w) w := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hb := one_sub_disc_bounds hγ hw
    have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
    have harg : HasDerivAt (fun z : ℂ ↦ 1 - 4 * z / (γ : ℂ) ^ 2) (-4 / (γ : ℂ) ^ 2) w := by
      have hlin := (hasDerivAt_const w (1 : ℂ)).sub
        (((hasDerivAt_id' w).const_mul (4 : ℂ)).div_const ((γ : ℂ) ^ 2))
      convert hlin using 1
      ring
    have hlog := (Complex.hasDerivAt_log hb.2.2.2.1).comp w harg
    have hexp := (hlog.const_mul (1 / 2 : ℂ)).cexp
    change HasDerivAt (dampedDiscSqrt γ) _ w at hexp
    convert hexp using 1
    dsimp [dampedDiscSqrt]
    field_simp [hγc, hb.2.2.2.2]
    ring
  refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun w hw ↦ (hderiv w hw).differentiableAt)
    (fun w hw ↦ ?_) (convex_closedBall _ _)
  rw [(hderiv w hw).deriv]
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have hb := one_sub_disc_bounds hγ hw
  have hq := dampedDiscSqrt_norm_bounds hγ hw
  have hden_lb : (1 / 2 : ℝ) ≤ ‖1 - 4 * w / (γ : ℂ) ^ 2‖ :=
    hb.2.1.trans (Complex.re_le_norm _)
  have hγ2 : (0 : ℝ) < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hnorm_γ2 : ‖(γ : ℂ) ^ 2‖ = γ ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change ‖-2 / ((γ : ℂ) ^ 2 * (1 - 4 * w / (γ : ℂ) ^ 2)) * dampedDiscSqrt γ w‖ ≤ 8 / γ ^ 2
  rw [norm_mul, norm_div, norm_neg, Complex.norm_ofNat, norm_mul, hnorm_γ2]
  have hdiv : 2 / (γ ^ 2 * ‖1 - 4 * w / (γ : ℂ) ^ 2‖) ≤ 4 / γ ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hγ2 (by linarith)) hγ2]
    nlinarith
  calc 2 / (γ ^ 2 * ‖1 - 4 * w / (γ : ℂ) ^ 2‖) * ‖dampedDiscSqrt γ w‖
      ≤ (4 / γ ^ 2) * 2 := mul_le_mul hdiv hq.2 (norm_nonneg _) (by positivity)
    _ = 8 / γ ^ 2 := by ring

private lemma lipschitzOnWith_cexp_mul (t R : ℝ) (_hR : 0 ≤ R) :
    LipschitzOnWith ⟨|t| * Real.exp (R * |t|), by positivity⟩
      (fun z : ℂ ↦ Complex.exp (z * (t : ℂ))) (Metric.closedBall (0 : ℂ) R) := by
  have hderiv : ∀ z : ℂ, HasDerivAt (fun u : ℂ ↦ Complex.exp (u * (t : ℂ)))
      ((t : ℂ) * Complex.exp (z * (t : ℂ))) z := fun z ↦ by
    convert ((hasDerivAt_id' z).mul_const (t : ℂ)).cexp using 1
    ring
  refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun z _ ↦ (hderiv z).differentiableAt)
    (fun z hz ↦ ?_) (convex_closedBall _ _)
  rw [(hderiv z).deriv]
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  change ‖(t : ℂ) * Complex.exp (z * (t : ℂ))‖ ≤ |t| * Real.exp (R * |t|)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (z * (t : ℂ)).re ≤ R * |t| := by
    calc (z * (t : ℂ)).re ≤ ‖z * (t : ℂ)‖ := Complex.re_le_norm _
      _ = ‖z‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R * |t| := by gcongr
  gcongr

/-- Uniform norm bounds for `ODE.dampedHelmholtzFundTwo`, `ODE.dampedHelmholtzFundTwoDeriv`, and
`ODE.dampedHelmholtzFundOne` when `γ ≠ 0`, `‖w‖ ≤ γ ^ 2 / 8`, and `|t| ≤ L`. -/
theorem norm_dampedHelmholtzFund_le {γ : ℝ} (hγ : γ ≠ 0) {L : ℝ} (_hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : ℂ}, ‖w‖ ≤ γ ^ 2 / 8 → ∀ {t : ℝ}, |t| ≤ L →
      ‖dampedHelmholtzFundTwo γ w t‖ ≤ B ∧
      ‖dampedHelmholtzFundTwoDeriv γ w t‖ ≤ B ∧
      ‖dampedHelmholtzFundOne γ w t‖ ≤ B := by
  let Rr : ℝ := 3 * |γ| / 2
  let E : ℝ := Real.exp (Rr * L)
  let B : ℝ := max ((4 * E) / |γ|) (max (6 * E) (E + (3 * |γ| / 2) * ((4 * E) / |γ|)))
  refine ⟨B, ?_, fun {w} hw {t} ht ↦ ?_⟩
  · exact le_max_of_le_left (by positivity)
  · have hq := dampedDiscSqrt_norm_bounds hγ hw
    have hr1 : ‖dampedRootPlus γ w‖ ≤ Rr := by
      dsimp [dampedRootPlus, Rr]
      rw [norm_div, Complex.norm_ofNat]
      have htri : ‖-(γ : ℂ) + (γ : ℂ) * dampedDiscSqrt γ w‖ ≤ 3 * |γ| := by
        calc ‖-(γ : ℂ) + (γ : ℂ) * dampedDiscSqrt γ w‖
            ≤ ‖-(γ : ℂ)‖ + ‖(γ : ℂ) * dampedDiscSqrt γ w‖ := norm_add_le _ _
          _ = |γ| + |γ| * ‖dampedDiscSqrt γ w‖ := by
              rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |γ| + |γ| * 2 := by gcongr; exact hq.2
          _ = 3 * |γ| := by ring
      linarith
    have hr2 : ‖dampedRootMinus γ w‖ ≤ Rr := by
      dsimp [dampedRootMinus, Rr]
      rw [norm_div, Complex.norm_ofNat]
      have htri : ‖-(γ : ℂ) - (γ : ℂ) * dampedDiscSqrt γ w‖ ≤ 3 * |γ| := by
        calc ‖-(γ : ℂ) - (γ : ℂ) * dampedDiscSqrt γ w‖
            ≤ ‖-(γ : ℂ)‖ + ‖(γ : ℂ) * dampedDiscSqrt γ w‖ := norm_sub_le _ _
          _ = |γ| + |γ| * ‖dampedDiscSqrt γ w‖ := by
              rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |γ| + |γ| * 2 := by gcongr; exact hq.2
          _ = 3 * |γ| := by ring
      linarith
    have he1 : ‖Complex.exp (dampedRootPlus γ w * t)‖ ≤ E := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc (dampedRootPlus γ w * (t : ℂ)).re ≤ ‖dampedRootPlus γ w * (t : ℂ)‖ :=
            Complex.re_le_norm _
        _ = ‖dampedRootPlus γ w‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Rr * L := by gcongr
    have he2 : ‖Complex.exp (dampedRootMinus γ w * t)‖ ≤ E := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc (dampedRootMinus γ w * (t : ℂ)).re ≤ ‖dampedRootMinus γ w * (t : ℂ)‖ :=
            Complex.re_le_norm _
        _ = ‖dampedRootMinus γ w‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Rr * L := by gcongr
    have hdiff_lb : |γ| / 2 ≤ ‖dampedRootPlus γ w - dampedRootMinus γ w‖ := by
      rw [(dampedRoots_relations hγ hw).2.2.1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_pos.mpr hγ, hq.1]
    have hγpos : 0 < |γ| := abs_pos.mpr hγ
    have hphi2 : ‖dampedHelmholtzFundTwo γ w t‖ ≤ (4 * E) / |γ| := by
      rw [dampedHelmholtzFundTwo, norm_div]
      calc ‖Complex.exp (dampedRootPlus γ w * t) - Complex.exp (dampedRootMinus γ w * t)‖ /
            ‖dampedRootPlus γ w - dampedRootMinus γ w‖
          ≤ (E + E) / (|γ| / 2) := by
            gcongr
            · exact (norm_sub_le _ _).trans (add_le_add he1 he2)
        _ = (4 * E) / |γ| := by ring
    have hphi2' : ‖dampedHelmholtzFundTwoDeriv γ w t‖ ≤ 6 * E := by
      rw [dampedHelmholtzFundTwoDeriv, norm_div]
      have hnum : ‖dampedRootPlus γ w * Complex.exp (dampedRootPlus γ w * t) -
          dampedRootMinus γ w * Complex.exp (dampedRootMinus γ w * t)‖ ≤ 3 * |γ| * E := by
        calc ‖dampedRootPlus γ w * Complex.exp (dampedRootPlus γ w * t) -
              dampedRootMinus γ w * Complex.exp (dampedRootMinus γ w * t)‖
            ≤ ‖dampedRootPlus γ w‖ * ‖Complex.exp (dampedRootPlus γ w * t)‖ +
              ‖dampedRootMinus γ w‖ * ‖Complex.exp (dampedRootMinus γ w * t)‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ ≤ Rr * E + Rr * E := by gcongr
          _ = 3 * |γ| * E := by dsimp [Rr]; ring
      calc ‖dampedRootPlus γ w * Complex.exp (dampedRootPlus γ w * t) -
            dampedRootMinus γ w * Complex.exp (dampedRootMinus γ w * t)‖ /
            ‖dampedRootPlus γ w - dampedRootMinus γ w‖
          ≤ (3 * |γ| * E) / (|γ| / 2) := by gcongr
        _ = 6 * E := by field_simp [ne_of_gt hγpos]; ring
    have hphi1 : ‖dampedHelmholtzFundOne γ w t‖ ≤ E + (3 * |γ| / 2) * ((4 * E) / |γ|) := by
      rw [dampedHelmholtzFundOne]
      calc ‖Complex.exp (dampedRootPlus γ w * t) -
            dampedRootPlus γ w * dampedHelmholtzFundTwo γ w t‖
          ≤ ‖Complex.exp (dampedRootPlus γ w * t)‖ +
            ‖dampedRootPlus γ w‖ * ‖dampedHelmholtzFundTwo γ w t‖ :=
            (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
        _ ≤ E + (3 * |γ| / 2) * ((4 * E) / |γ|) := by gcongr
    refine ⟨hphi2.trans (le_max_left _ _),
      hphi2'.trans (le_max_of_le_right (le_max_left _ _)),
      hphi1.trans (le_max_of_le_right (le_max_right _ _))⟩

/-- Uniform Lipschitz regularity in `w` on `Metric.closedBall (0 : ℂ) (γ ^ 2 / 8)` for fixed
`t : ℝ` of `ODE.dampedHelmholtzFundTwo`, `ODE.dampedHelmholtzFundTwoDeriv`, and
`ODE.dampedHelmholtzFundOne`. -/
theorem exists_lipschitz_dampedHelmholtzFund {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (fun w ↦ dampedHelmholtzFundTwo γ w t)
        (Metric.closedBall (0 : ℂ) (γ ^ 2 / 8)) ∧
      LipschitzOnWith K (fun w ↦ dampedHelmholtzFundTwoDeriv γ w t)
        (Metric.closedBall (0 : ℂ) (γ ^ 2 / 8)) ∧
      LipschitzOnWith K (fun w ↦ dampedHelmholtzFundOne γ w t)
        (Metric.closedBall (0 : ℂ) (γ ^ 2 / 8)) := by
  let s : Set ℂ := Metric.closedBall (0 : ℂ) (γ ^ 2 / 8)
  have hγpos : 0 < |γ| := abs_pos.mpr hγ
  have hqL := lipschitzOnWith_dampedDiscSqrt hγ
  let Lr : ℝ≥0 := ⟨4 / |γ|, by positivity⟩
  let Rr : ℝ≥0 := ⟨3 * |γ| / 2, by positivity⟩
  have hr_maps : ∀ w ∈ s, dampedRootPlus γ w ∈ Metric.closedBall (0 : ℂ) (Rr : ℝ) ∧
      dampedRootMinus γ w ∈ Metric.closedBall (0 : ℂ) (Rr : ℝ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hq := dampedDiscSqrt_norm_bounds hγ hw
    simp only [Metric.mem_closedBall, dist_zero_right]
    constructor
    · dsimp [dampedRootPlus]
      rw [norm_div, Complex.norm_ofNat]
      have htri : ‖-(γ : ℂ) + (γ : ℂ) * dampedDiscSqrt γ w‖ ≤ 3 * |γ| := by
        calc ‖-(γ : ℂ) + (γ : ℂ) * dampedDiscSqrt γ w‖
            ≤ ‖-(γ : ℂ)‖ + ‖(γ : ℂ) * dampedDiscSqrt γ w‖ := norm_add_le _ _
          _ = |γ| + |γ| * ‖dampedDiscSqrt γ w‖ := by
              rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |γ| + |γ| * 2 := by gcongr; exact hq.2
          _ = 3 * |γ| := by ring
      change ‖-(γ : ℂ) + (γ : ℂ) * dampedDiscSqrt γ w‖ / 2 ≤ 3 * |γ| / 2
      linarith
    · dsimp [dampedRootMinus]
      rw [norm_div, Complex.norm_ofNat]
      have htri : ‖-(γ : ℂ) - (γ : ℂ) * dampedDiscSqrt γ w‖ ≤ 3 * |γ| := by
        calc ‖-(γ : ℂ) - (γ : ℂ) * dampedDiscSqrt γ w‖
            ≤ ‖-(γ : ℂ)‖ + ‖(γ : ℂ) * dampedDiscSqrt γ w‖ := norm_sub_le _ _
          _ = |γ| + |γ| * ‖dampedDiscSqrt γ w‖ := by
              rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |γ| + |γ| * 2 := by gcongr; exact hq.2
          _ = 3 * |γ| := by ring
      change ‖-(γ : ℂ) - (γ : ℂ) * dampedDiscSqrt γ w‖ / 2 ≤ 3 * |γ| / 2
      linarith
  have hr_norm : ∀ w ∈ s, ‖dampedRootPlus γ w‖ ≤ (Rr : ℝ) ∧
      ‖dampedRootMinus γ w‖ ≤ (Rr : ℝ) := fun w hw ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hr_maps w hw
  have hr1L : LipschitzOnWith Lr (dampedRootPlus γ) s := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro w₁ hw₁ w₂ hw₂
    rw [dist_eq_norm, dist_eq_norm]
    have hq := lipschitzOnWith_iff_dist_le_mul.mp hqL w₁ hw₁ w₂ hw₂
    rw [dist_eq_norm, dist_eq_norm] at hq
    change ‖dampedDiscSqrt γ w₁ - dampedDiscSqrt γ w₂‖ ≤ 8 / γ ^ 2 * ‖w₁ - w₂‖ at hq
    have hdiff : dampedRootPlus γ w₁ - dampedRootPlus γ w₂ =
        ((γ : ℂ) / 2) * (dampedDiscSqrt γ w₁ - dampedDiscSqrt γ w₂) := by
      dsimp [dampedRootPlus]; ring
    rw [hdiff, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    calc |γ| / 2 * ‖dampedDiscSqrt γ w₁ - dampedDiscSqrt γ w₂‖
        ≤ |γ| / 2 * (8 / γ ^ 2 * ‖w₁ - w₂‖) := by gcongr
      _ = (Lr : ℝ) * ‖w₁ - w₂‖ := by
          change _ = (4 / |γ|) * ‖w₁ - w₂‖
          rw [← sq_abs γ]; field_simp [ne_of_gt hγpos]; ring
  have hr2L : LipschitzOnWith Lr (dampedRootMinus γ) s := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro w₁ hw₁ w₂ hw₂
    rw [dist_eq_norm, dist_eq_norm]
    have hq := lipschitzOnWith_iff_dist_le_mul.mp hqL w₁ hw₁ w₂ hw₂
    rw [dist_eq_norm, dist_eq_norm] at hq
    change ‖dampedDiscSqrt γ w₁ - dampedDiscSqrt γ w₂‖ ≤ 8 / γ ^ 2 * ‖w₁ - w₂‖ at hq
    have hdiff : dampedRootMinus γ w₁ - dampedRootMinus γ w₂ =
        -((γ : ℂ) / 2) * (dampedDiscSqrt γ w₁ - dampedDiscSqrt γ w₂) := by
      dsimp [dampedRootMinus]; ring
    rw [hdiff, norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat]
    calc |γ| / 2 * ‖dampedDiscSqrt γ w₁ - dampedDiscSqrt γ w₂‖
        ≤ |γ| / 2 * (8 / γ ^ 2 * ‖w₁ - w₂‖) := by gcongr
      _ = (Lr : ℝ) * ‖w₁ - w₂‖ := by
          change _ = (4 / |γ|) * ‖w₁ - w₂‖
          rw [← sq_abs γ]; field_simp [ne_of_gt hγpos]; ring
  have hexpBase := lipschitzOnWith_cexp_mul t (Rr : ℝ) Rr.coe_nonneg
  let Le : ℝ≥0 := ⟨|t| * Real.exp ((Rr : ℝ) * |t|), by positivity⟩ * Lr
  have he1L : LipschitzOnWith Le (fun w ↦ Complex.exp (dampedRootPlus γ w * (t : ℂ))) s :=
    hexpBase.comp hr1L fun w hw ↦ (hr_maps w hw).1
  have he2L : LipschitzOnWith Le (fun w ↦ Complex.exp (dampedRootMinus γ w * (t : ℂ))) s :=
    hexpBase.comp hr2L fun w hw ↦ (hr_maps w hw).2
  let E : ℝ≥0 := ⟨Real.exp ((Rr : ℝ) * |t|), by positivity⟩
  have he1B : ∀ w ∈ s, ‖Complex.exp (dampedRootPlus γ w * (t : ℂ))‖ ≤ (E : ℝ) := fun w hw ↦ by
    rw [Complex.norm_exp]
    change Real.exp _ ≤ Real.exp ((Rr : ℝ) * |t|)
    apply Real.exp_le_exp.mpr
    calc (dampedRootPlus γ w * (t : ℂ)).re ≤ ‖dampedRootPlus γ w * (t : ℂ)‖ :=
          Complex.re_le_norm _
      _ = ‖dampedRootPlus γ w‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (Rr : ℝ) * |t| := mul_le_mul_of_nonneg_right (hr_norm w hw).1 (abs_nonneg t)
  have he2B : ∀ w ∈ s, ‖Complex.exp (dampedRootMinus γ w * (t : ℂ))‖ ≤ (E : ℝ) := fun w hw ↦ by
    rw [Complex.norm_exp]
    change Real.exp _ ≤ Real.exp ((Rr : ℝ) * |t|)
    apply Real.exp_le_exp.mpr
    calc (dampedRootMinus γ w * (t : ℂ)).re ≤ ‖dampedRootMinus γ w * (t : ℂ)‖ :=
          Complex.re_le_norm _
      _ = ‖dampedRootMinus γ w‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (Rr : ℝ) * |t| := mul_le_mul_of_nonneg_right (hr_norm w hw).2 (abs_nonneg t)
  let Linv : ℝ≥0 := ⟨32 / |γ| ^ 3, by positivity⟩
  let Binv : ℝ≥0 := ⟨2 / |γ|, by positivity⟩
  have hinvL : LipschitzOnWith Linv (fun w ↦ (dampedRootPlus γ w - dampedRootMinus γ w)⁻¹) s := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro w₁ hw₁ w₂ hw₂
    rw [dist_eq_norm, dist_eq_norm]
    have hq := lipschitzOnWith_iff_dist_le_mul.mp hqL w₁ hw₁ w₂ hw₂
    rw [dist_eq_norm, dist_eq_norm] at hq
    change ‖dampedDiscSqrt γ w₁ - dampedDiscSqrt γ w₂‖ ≤ 8 / γ ^ 2 * ‖w₁ - w₂‖ at hq
    rw [Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂
    have hrel₁ := dampedRoots_relations hγ hw₁
    have hrel₂ := dampedRoots_relations hγ hw₂
    have hq₁ := dampedDiscSqrt_norm_bounds hγ hw₁
    have hq₂ := dampedDiscSqrt_norm_bounds hγ hw₂
    have hdiff_ne₁ := hrel₁.2.2.2.1
    have hdiff_ne₂ := hrel₂.2.2.2.1
    have hsub : (dampedRootPlus γ w₁ - dampedRootMinus γ w₁)⁻¹ -
        (dampedRootPlus γ w₂ - dampedRootMinus γ w₂)⁻¹ =
        ((dampedRootPlus γ w₂ - dampedRootMinus γ w₂) -
          (dampedRootPlus γ w₁ - dampedRootMinus γ w₁)) /
        ((dampedRootPlus γ w₁ - dampedRootMinus γ w₁) *
          (dampedRootPlus γ w₂ - dampedRootMinus γ w₂)) := by
      field_simp [hdiff_ne₁, hdiff_ne₂]
    rw [hsub, norm_div, hrel₁.2.2.1, hrel₂.2.2.1, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hnum_eq : ‖(γ : ℂ) * dampedDiscSqrt γ w₂ - (γ : ℂ) * dampedDiscSqrt γ w₁‖ =
        |γ| * ‖dampedDiscSqrt γ w₁ - dampedDiscSqrt γ w₂‖ := by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
    rw [hnum_eq]
    have hden_lb : (|γ| * (1 / 2)) * (|γ| * (1 / 2)) ≤
        (|γ| * ‖dampedDiscSqrt γ w₁‖) * (|γ| * ‖dampedDiscSqrt γ w₂‖) := by
      gcongr
      · exact hq₁.1
      · exact hq₂.1
    calc |γ| * ‖dampedDiscSqrt γ w₁ - dampedDiscSqrt γ w₂‖ /
          ((|γ| * ‖dampedDiscSqrt γ w₁‖) * (|γ| * ‖dampedDiscSqrt γ w₂‖))
        ≤ |γ| * (8 / γ ^ 2 * ‖w₁ - w₂‖) / ((|γ| * (1 / 2)) * (|γ| * (1 / 2))) := by
          gcongr
      _ = (Linv : ℝ) * ‖w₁ - w₂‖ := by
          change _ = (32 / |γ| ^ 3) * ‖w₁ - w₂‖
          rw [← sq_abs γ]; field_simp [ne_of_gt hγpos]; ring
  have hinvB : ∀ w ∈ s, ‖(dampedRootPlus γ w - dampedRootMinus γ w)⁻¹‖ ≤ (Binv : ℝ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hrel := dampedRoots_relations hγ hw
    have hq := dampedDiscSqrt_norm_bounds hγ hw
    change ‖(dampedRootPlus γ w - dampedRootMinus γ w)⁻¹‖ ≤ 2 / |γ|
    rw [norm_inv, hrel.2.2.1, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← one_div,
      div_le_div_iff₀ (mul_pos hγpos (by linarith [hq.1])) hγpos]
    nlinarith [hq.1]
  have hnum2L := he1L.sub he2L
  have hnum2B : ∀ w ∈ s, ‖Complex.exp (dampedRootPlus γ w * t) -
      Complex.exp (dampedRootMinus γ w * t)‖ ≤ ((E + E : ℝ≥0) : ℝ) := fun w hw ↦
    (norm_sub_le _ _).trans (add_le_add (he1B w hw) (he2B w hw))
  have hphi2L : LipschitzOnWith ((E + E) * Linv + (Le + Le) * Binv)
      (fun w ↦ dampedHelmholtzFundTwo γ w t) s := by
    have hmul := lipschitzOnWith_mul_closedBall hnum2L hinvL hnum2B hinvB
    simpa [dampedHelmholtzFundTwo, div_eq_mul_inv] using hmul
  have hr1e1L := lipschitzOnWith_mul_closedBall hr1L he1L (fun w hw ↦ (hr_norm w hw).1) he1B
  have hr2e2L := lipschitzOnWith_mul_closedBall hr2L he2L (fun w hw ↦ (hr_norm w hw).2) he2B
  have hnum2'L := hr1e1L.sub hr2e2L
  have hnum2'B : ∀ w ∈ s, ‖dampedRootPlus γ w * Complex.exp (dampedRootPlus γ w * t) -
      dampedRootMinus γ w * Complex.exp (dampedRootMinus γ w * t)‖ ≤
      ((Rr * E + Rr * E : ℝ≥0) : ℝ) := fun w hw ↦ by
    push_cast
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul (hr_norm w hw).1 (he1B w hw)
        (norm_nonneg _) Rr.coe_nonneg))
      ((norm_mul_le _ _).trans (mul_le_mul (hr_norm w hw).2 (he2B w hw)
        (norm_nonneg _) Rr.coe_nonneg)))
  have hphi2'L : LipschitzOnWith
      ((Rr * E + Rr * E) * Linv +
        ((Rr * Le + Lr * E) + (Rr * Le + Lr * E)) * Binv)
      (fun w ↦ dampedHelmholtzFundTwoDeriv γ w t) s := by
    have hmul := lipschitzOnWith_mul_closedBall hnum2'L hinvL hnum2'B hinvB
    simpa [dampedHelmholtzFundTwoDeriv, div_eq_mul_inv] using hmul
  let B2 : ℝ≥0 := (E + E) * Binv
  have hphi2B : ∀ w ∈ s, ‖dampedHelmholtzFundTwo γ w t‖ ≤ (B2 : ℝ) := fun w hw ↦ by
    rw [dampedHelmholtzFundTwo, div_eq_mul_inv, norm_mul]
    push_cast [B2]
    exact mul_le_mul (hnum2B w hw) (hinvB w hw) (norm_nonneg _) (by positivity)
  have hphi1L : LipschitzOnWith
      (Le + (Rr * ((E + E) * Linv + (Le + Le) * Binv) + Lr * B2))
      (fun w ↦ dampedHelmholtzFundOne γ w t) s := by
    have hmul := lipschitzOnWith_mul_closedBall hr1L hphi2L (fun w hw ↦ (hr_norm w hw).1) hphi2B
    simpa [dampedHelmholtzFundOne] using he1L.sub hmul
  let K : ℝ≥0 := max ((E + E) * Linv + (Le + Le) * Binv)
    (max ((Rr * E + Rr * E) * Linv + ((Rr * Le + Lr * E) + (Rr * Le + Lr * E)) * Binv)
      (Le + (Rr * ((E + E) * Linv + (Le + Le) * Binv) + Lr * B2)))
  exact ⟨K, hphi2L.weaken (le_max_left _ _),
    hphi2'L.weaken (le_max_of_le_right (le_max_left _ _)),
    hphi1L.weaken (le_max_of_le_right (le_max_right _ _))⟩

end DampedHelmholtz

end ODE
