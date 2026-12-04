module

public import PaperLib.Probability.RandomMatrixUniversality.ResidualDerivatives

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Edge Upgrade Analytic and Multi-Point Good-Event Bounds

Under standard Lean axioms, analytic scaffolding for `EdgeGreenUpgrade`:

1. **Product derivative bounds**: Leibniz derivative bounds up to order `3`, continuity, and
   uniform boundedness for `Y ↦ φ Y * (Y - z • 1)⁻¹ j k` along rank-2 directions.
2. **Multi-point good-event stability**: perturbation stability of
   `multiPointGoodHermSet N pts M0 := ⋂ w ∈ pts, goodHermSet N w M0`, indicator-majorant
   integral bounds, and remainder bounds along `cos θ • s • B`.
3. **Integrability and Ward Cauchy--Schwarz**: entrywise integrability for the interpolated
   Wigner--GUE matrix `M(θ) = cos θ • A + sin θ • G` and the Ward pair sum bound
   `sum_ward_pair_le`.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexEUB (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Rank-2 Derivative Bounds for `φ * G_{jk}` -/
section ProductDerivativeBounds

variable {N : ℕ}

/-- A symmetric or skew-Hermitian rank-2 elementary matrix is Hermitian. -/
theorem isHermitian_symmOrSkew {a j : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) :
    B.IsHermitian := by
  rcases hB with rfl | rfl
  · exact Matrix.isHermitian_symmElementary a j
  · exact Matrix.isHermitian_skewHermitianElementary a j

/-- Support and entry-norm bounds for a symmetric or skew-Hermitian rank-2 elementary matrix. -/
theorem rankTwo_supp_and_norm {a j : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) :
    (∀ p q, (p ≠ a ∨ q ≠ j) → (p ≠ j ∨ q ≠ a) → B p q = 0) ∧
      ‖B a j‖ ≤ 1 ∧ ‖B j a‖ ≤ 1 := by
  have hnorm (u v : Fin N) : ‖B u v‖ ≤ 1 := by
    rcases hB with rfl | rfl
    · exact (Matrix.norm_apply_le_l2_opNorm _ u v).trans
        (Matrix.l2_opNorm_symmElementary_le_one a j)
    · exact (Matrix.norm_apply_le_l2_opNorm _ u v).trans
        (Matrix.l2_opNorm_skewHermitianElementary_le_one a j)
  refine ⟨fun p q hp hq ↦ ?_, hnorm a j, hnorm j a⟩
  have h1s : Matrix.single a j (1 : ℂ) p q = 0 := by rcases hp with h | h <;> simp [h.symm]
  have h2s : Matrix.single j a (1 : ℂ) p q = 0 := by rcases hq with h | h <;> simp [h.symm]
  by_cases haj : a = j
  · subst haj
    rcases hB with rfl | rfl
    · rw [Matrix.symmElementary_self]; exact h1s
    · rw [Matrix.skewHermitianElementary_self]; simp
  · rcases hB with rfl | rfl
    · rw [Matrix.symmElementary_of_ne haj, Matrix.add_apply, h1s, h2s, add_zero]
    · rw [Matrix.skewHermitianElementary_of_ne haj, Matrix.smul_apply, Matrix.sub_apply,
        h1s, h2s, sub_zero, smul_zero]

/-- Product rule at `t = 0` for `t ↦ φ(H + t • B) * (H + t • B - z • 1)⁻¹ j k`. -/
theorem deriv_test_mul_resolvent_zero {φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {z : ℂ}
    (hz : z.im ≠ 0) {H B : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (hB : B.IsHermitian)
    (hφ : ContDiff ℝ (3 : ℕ∞) (fun t : ℝ ↦ φ (hermPart H + t • B))) (j k : Fin N) :
    deriv (fun t : ℝ ↦ φ (H + t • B) * (H + t • B - z • 1)⁻¹ j k) 0 =
      deriv (fun t : ℝ ↦ φ (H + t • B)) 0 * (H - z • 1)⁻¹ j k +
        φ H * deriv (fun t : ℝ ↦ (H + t • B - z • 1)⁻¹ j k) 0 := by
  have hd1 : DifferentiableAt ℝ (fun t : ℝ ↦ φ (H + t • B)) 0 := by
    have h := (hφ.differentiable (by simp)).differentiableAt (x := 0)
    rwa [hermPart_eq_self hH] at h
  have hd2 : DifferentiableAt ℝ (fun t : ℝ ↦ (H + t • B - z • 1)⁻¹ j k) 0 :=
    ((by simpa [Matrix.perturbedResolvent_def] using
      Matrix.contDiff_perturbedResolvent_apply hH hB hz j k :
        ContDiff ℝ (⊤ : ℕ∞) _).differentiable (by simp)).differentiableAt
  simpa only [zero_smul, add_zero] using deriv_fun_mul hd1 hd2

/-- Explicit second-order Leibniz product rule for complex-valued `C^2` functions on `ℝ`. -/
theorem iteratedDeriv_two_mul_complex {g0 g1 : ℝ → ℂ} {t : ℝ}
    (h0 : ContDiff ℝ (2 : ℕ∞) g0) (h1 : ContDiff ℝ (2 : ℕ∞) g1) :
    iteratedDeriv 2 (fun s : ℝ ↦ g0 s * g1 s) t =
      iteratedDeriv 2 g0 t * g1 t + 2 * (deriv g0 t * deriv g1 t) +
        g0 t * iteratedDeriv 2 g1 t := by
  have hd0 : Differentiable ℝ g0 := h0.differentiable (by simp)
  have hd1 : Differentiable ℝ g1 := h1.differentiable (by simp)
  have hd0' : Differentiable ℝ (deriv g0) := fun s ↦ by
    have h := h0.differentiable_iteratedDeriv 1 (by norm_cast) s
    rwa [iteratedDeriv_one] at h
  have hd1' : Differentiable ℝ (deriv g1) := fun s ↦ by
    have h := h1.differentiable_iteratedDeriv 1 (by norm_cast) s
    rwa [iteratedDeriv_one] at h
  have hfirst : deriv (fun s : ℝ ↦ g0 s * g1 s) =
      fun s ↦ deriv g0 s * g1 s + g0 s * deriv g1 s :=
    funext fun s ↦ deriv_fun_mul (hd0 s) (hd1 s)
  have hadd := deriv_fun_add (f := fun s ↦ deriv g0 s * g1 s) (g := fun s ↦ g0 s * deriv g1 s)
    ((hd0' t).mul (hd1 t)) ((hd0 t).mul (hd1' t))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst, hadd,
    deriv_fun_mul (hd0' t) (hd1 t), deriv_fun_mul (hd0 t) (hd1' t),
    show deriv (deriv g0) t = iteratedDeriv 2 g0 t by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show deriv (deriv g1) t = iteratedDeriv 2 g1 t by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  ring

private lemma continuous_sum_finset_eub {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert x s hx ih =>
    rw [show (fun y ↦ ∑ i ∈ insert x s, f i y) = fun y ↦ f x y + ∑ i ∈ s, f i y from
      funext fun y ↦ Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Uniform order-`m` (`m ≤ 3`) Leibniz derivative bound for `φ * G_{jk}` along a rank-2
elementary direction, given entrywise resolvent bound `M ≥ 1`. -/
theorem norm_iteratedDeriv_test_mul_resolvent_le {φ : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {z : ℂ} (hz : z.im ≠ 0) {a j : Fin N} (k : Fin N) {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j)
    {C0 K_φ M : ℝ} (hC0 : 0 ≤ C0) (hKφ : 0 ≤ K_φ) (hM : 1 ≤ M)
    (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    (hφ_cd : ContDiff ℝ (3 : ℕ∞) (fun s : ℝ ↦ φ (hermPart Y + s • B)))
    (hφ_0 : ‖φ (hermPart Y + t • B)‖ ≤ C0)
    (hφ_d : ∀ r, 1 ≤ r → r ≤ 3 →
      ‖iteratedDeriv r (fun s : ℝ ↦ φ (hermPart Y + s • B)) t‖ ≤ K_φ)
    (hGt : ∀ u v, ‖(hermPart Y + t • B - z • 1)⁻¹ u v‖ ≤ M) {m : ℕ} (hm : m ≤ 3) :
    ‖iteratedDeriv m (fun s : ℝ ↦
        φ (hermPart Y + s • B) * (hermPart Y + s • B - z • 1)⁻¹ j k) t‖ ≤
      (m.factorial : ℝ) * 4 ^ m * (C0 + K_φ) * M ^ (m + 1) := by
  have hBh : B.IsHermitian := isHermitian_symmOrSkew hB
  obtain ⟨hsupp, hBaj, hBja⟩ := rankTwo_supp_and_norm hB
  let g0 : ℝ → ℂ := fun s ↦ φ (hermPart Y + s • B)
  let g1 : ℝ → ℂ := fun s ↦ (hermPart Y + s • B - z • 1)⁻¹ j k
  have hg0 : ContDiff ℝ (m : ℕ∞) g0 := hφ_cd.of_le (by exact_mod_cast hm)
  have hg1 : ContDiff ℝ (m : ℕ∞) g1 :=
    (by simpa [Matrix.perturbedResolvent_def] using
      Matrix.contDiff_perturbedResolvent_apply (isHermitian_hermPart Y) hBh hz j k :
        ContDiff ℝ (⊤ : ℕ∞) g1).of_le (by simp)
  let h : Fin 2 → ℝ → ℂ := ![g0, g1]
  have hprod : (fun s : ℝ ↦ g0 s * g1 s) = fun s ↦ ∏ r : Fin 2, h r s :=
    funext fun s ↦ by simp [h, Fin.prod_univ_two]
  change ‖iteratedDeriv m (fun s : ℝ ↦ g0 s * g1 s) t‖ ≤ _
  rw [hprod, iteratedDeriv_finset_prod m (fun r ↦ by fin_cases r <;> assumption) t]
  have hterm (σ : Fin m → Fin 2) :
      ‖∏ r : Fin 2, iteratedDeriv (Finset.univ.filter fun u ↦ σ u = r).card (h r) t‖ ≤
        (m.factorial : ℝ) * 2 ^ m * (C0 + K_φ) * M ^ (m + 1) := by
    rw [Fin.prod_univ_two, norm_mul]
    simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one]
    generalize hc0 : (Finset.univ.filter fun u : Fin m ↦ σ u = 0).card = c0
    generalize hc1 : (Finset.univ.filter fun u : Fin m ↦ σ u = 1).card = c1
    have hc0_le : c0 ≤ m := hc0 ▸ (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
    have hc1_le : c1 ≤ m := hc1 ▸ (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
    have h0 : ‖iteratedDeriv c0 g0 t‖ ≤ C0 + K_φ := by
      rcases c0 with _ | r
      · rw [iteratedDeriv_zero]; linarith
      · exact (hφ_d (r + 1) (by omega) (by omega)).trans (by linarith)
    have h1_raw := norm_iteratedDeriv_resolvent_apply_le_of_entry_bound (isHermitian_hermPart Y)
      hBh hz (by linarith) hsupp hBaj hBja c1 t hGt j k
    have hfac : (c1.factorial : ℝ) ≤ (m.factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le hc1_le)
    have hpow2 : (2 : ℝ) ^ c1 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hc1_le
    have hpowM : M ^ (c1 + 1) ≤ M ^ (m + 1) :=
      pow_le_pow_right₀ hM (Nat.add_le_add_right hc1_le 1)
    have h1 : ‖iteratedDeriv c1 g1 t‖ ≤ (m.factorial : ℝ) * 2 ^ m * M ^ (m + 1) :=
      h1_raw.trans (by gcongr)
    exact (mul_le_mul h0 h1 (norm_nonneg _) (add_nonneg hC0 hKφ)).trans_eq (by ring)
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ hterm σ)).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]; ring)

/-- Smoothness, continuity, and uniform derivative boundedness for the product test functional
`Y ↦ φ Y * (Y - z • 1)⁻¹ j k` up to order `L ≤ 3`. -/
theorem prod_test_resolvent_contDiff_cont_bdd {φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {C0 : ℝ}
    (hC0 : 0 ≤ C0) {z : ℂ} (hz : 0 < z.im)
    (hφ_cd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      ∀ Y, ContDiff ℝ (3 : ℕ∞) (fun t : ℝ ↦ φ (hermPart Y + t • B)))
    (hφ_cont : Continuous (fun Y ↦ φ (hermPart Y)))
    (hφ_deriv_cont : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      ∀ ℓ ∈ Finset.Ico 1 3,
        Continuous (fun Y ↦ iteratedDeriv ℓ (fun t : ℝ ↦ φ (hermPart Y + t • B)) 0))
    (hφ_bdd : ∀ Y, ‖φ (hermPart Y)‖ ≤ C0)
    (hφ_deriv_bdd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      ∀ ℓ ∈ Finset.Ico 1 3,
        ∃ K, ∀ Y (t : ℝ), ‖iteratedDeriv ℓ (fun s : ℝ ↦ φ (hermPart Y + s • B)) t‖ ≤ K)
    (j k : Fin N) {L : ℕ} (hL3 : L ≤ 3) :
    (∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → ∀ Y,
      ContDiff ℝ (L : ℕ∞) (fun t : ℝ ↦
        φ (hermPart Y + t • B) * (hermPart Y + t • B - z • 1)⁻¹ j k)) ∧
    Continuous (fun Y ↦ φ (hermPart Y) * (hermPart Y - z • 1)⁻¹ j k) ∧
    (∃ K, ∀ Y, ‖φ (hermPart Y) * (hermPart Y - z • 1)⁻¹ j k‖ ≤ K) ∧
    (∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 L,
      Continuous (fun Y ↦ iteratedDeriv ℓ (fun t : ℝ ↦
        φ (hermPart Y + t • B) * (hermPart Y + t • B - z • 1)⁻¹ j k) 0)) ∧
    (∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 L,
      ∃ K, ∀ Y (t : ℝ), ‖iteratedDeriv ℓ (fun u : ℝ ↦
        φ (hermPart Y + u • B) * (hermPart Y + u • B - z • 1)⁻¹ j k) t‖ ≤ K) := by
  have hG_cd (B : Matrix (Fin N) (Fin N) ℂ) (hB : B.IsHermitian)
      (Y : Matrix (Fin N) (Fin N) ℂ) :
      ContDiff ℝ (L : ℕ∞) (fun t : ℝ ↦ (hermPart Y + t • B - z • 1)⁻¹ j k) :=
    (by simpa [Matrix.perturbedResolvent_def] using
      Matrix.contDiff_perturbedResolvent_apply (isHermitian_hermPart Y) hB hz.ne' j k :
        ContDiff ℝ (⊤ : ℕ∞) _).of_le (by simp)
  have hleib (B : Matrix (Fin N) (Fin N) ℂ) (hB : B.IsHermitian) {ℓ : ℕ} (hℓL : ℓ ≤ L)
      (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
      iteratedDeriv ℓ (fun s : ℝ ↦
          φ (hermPart Y + s • B) * (hermPart Y + s • B - z • 1)⁻¹ j k) t =
        ∑ σ : Fin ℓ → Fin 2,
          iteratedDeriv (Finset.univ.filter fun u ↦ σ u = 0).card
            (fun s : ℝ ↦ φ (hermPart Y + s • B)) t *
          iteratedDeriv (Finset.univ.filter fun u ↦ σ u = 1).card
            (fun s : ℝ ↦ (hermPart Y + s • B - z • 1)⁻¹ j k) t := by
    let h : Fin 2 → ℝ → ℂ :=
      ![fun s ↦ φ (hermPart Y + s • B), fun s ↦ (hermPart Y + s • B - z • 1)⁻¹ j k]
    have hh : ∀ r : Fin 2, ContDiff ℝ (ℓ : ℕ∞) (h r) := fun r ↦ by
      fin_cases r
      · exact (hφ_cd B hB Y).of_le (by exact_mod_cast (by omega : ℓ ≤ 3))
      · exact (hG_cd B hB Y).of_le (by exact_mod_cast hℓL)
    have hprod : (fun s : ℝ ↦ φ (hermPart Y + s • B) * (hermPart Y + s • B - z • 1)⁻¹ j k) =
        fun s ↦ ∏ r : Fin 2, h r s := funext fun s ↦ by simp [h, Fin.prod_univ_two]
    rw [hprod, iteratedDeriv_finset_prod ℓ hh t]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [h, Fin.prod_univ_two]
  refine ⟨fun B hB Y ↦ ((hφ_cd B hB Y).of_le (by exact_mod_cast hL3)).mul (hG_cd B hB Y), ?_,
    ?_, ?_, ?_⟩
  · exact hφ_cont.mul (((continuous_apply k).comp (continuous_apply j)).comp
      (continuous_resolvent_hermPart hz.ne'))
  · exact ⟨C0 * z.im⁻¹, fun Y ↦ by
      rw [norm_mul]
      exact mul_le_mul (hφ_bdd Y)
        (norm_resolvent_apply_le_inv_im (isHermitian_hermPart Y) hz j k) (norm_nonneg _) hC0⟩
  · intro B hB ℓ hℓ
    have hℓL : ℓ ≤ L := (Finset.mem_Ico.mp hℓ).2.le
    have hℓ3 : ℓ < 3 := lt_of_lt_of_le (Finset.mem_Ico.mp hℓ).2 hL3
    rw [show (fun Y ↦ iteratedDeriv ℓ (fun t : ℝ ↦
        φ (hermPart Y + t • B) * (hermPart Y + t • B - z • 1)⁻¹ j k) 0) = _ from
      funext fun Y ↦ hleib B hB hℓL Y 0]
    refine continuous_sum_finset_eub Finset.univ fun σ _ ↦ Continuous.mul ?_
      (continuous_iteratedDeriv_resolvent_apply_zero hB hz.ne' _ j k)
    have hc0_lt : (Finset.univ.filter fun u : Fin ℓ ↦ σ u = 0).card < 3 :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin ℓ)) hℓ3
    generalize (Finset.univ.filter fun u : Fin ℓ ↦ σ u = 0).card = c0 at hc0_lt ⊢
    rcases c0 with _ | r
    · simpa only [iteratedDeriv_zero, zero_smul, add_zero] using hφ_cont
    · exact hφ_deriv_cont B hB (r + 1) (Finset.mem_Ico.mpr ⟨by omega, hc0_lt⟩)
  · intro B hB ℓ hℓ
    have hℓL : ℓ ≤ L := (Finset.mem_Ico.mp hℓ).2.le
    have hℓ3 : ℓ < 3 := lt_of_lt_of_le (Finset.mem_Ico.mp hℓ).2 hL3
    obtain ⟨K1, hK1⟩ := hφ_deriv_bdd B hB 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    obtain ⟨K2, hK2⟩ := hφ_deriv_bdd B hB 2 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    let Kφ : ℝ := max C0 (max (max 0 K1) (max 0 K2))
    let KG : ℝ := (ℓ.factorial : ℝ) * (max 1 ‖B‖) ^ ℓ * (max 1 |z.im|⁻¹) ^ (ℓ + 1)
    refine ⟨(2 : ℝ) ^ ℓ * (Kφ * KG), fun Y t ↦ ?_⟩
    rw [hleib B hB hℓL Y t]
    have hterm (σ : Fin ℓ → Fin 2) :
        ‖iteratedDeriv (Finset.univ.filter fun u ↦ σ u = 0).card
            (fun s : ℝ ↦ φ (hermPart Y + s • B)) t *
          iteratedDeriv (Finset.univ.filter fun u ↦ σ u = 1).card
            (fun s : ℝ ↦ (hermPart Y + s • B - z • 1)⁻¹ j k) t‖ ≤ Kφ * KG := by
      rw [norm_mul]
      have hc0_le : (Finset.univ.filter fun u : Fin ℓ ↦ σ u = 0).card ≤ ℓ :=
        (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin ℓ)
      have hc1_le : (Finset.univ.filter fun u : Fin ℓ ↦ σ u = 1).card ≤ ℓ :=
        (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin ℓ)
      generalize (Finset.univ.filter fun u : Fin ℓ ↦ σ u = 0).card = c0 at hc0_le ⊢
      generalize (Finset.univ.filter fun u : Fin ℓ ↦ σ u = 1).card = c1 at hc1_le ⊢
      have h0 : ‖iteratedDeriv c0 (fun s : ℝ ↦ φ (hermPart Y + s • B)) t‖ ≤ Kφ := by
        have hc0_lt : c0 < 3 := lt_of_le_of_lt hc0_le hℓ3
        interval_cases c0
        · rw [iteratedDeriv_zero]
          have hhY : (hermPart Y + t • B).IsHermitian :=
            (isHermitian_hermPart Y).add (hB.smul (by simp [IsSelfAdjoint]))
          have h00 : ‖φ (hermPart Y + t • B)‖ ≤ C0 := by
            simpa only [hermPart_eq_self hhY] using hφ_bdd (hermPart Y + t • B)
          exact h00.trans (le_max_left _ _)
        · exact (hK1 Y t).trans ((le_max_right 0 K1).trans
            ((le_max_left _ _).trans (le_max_right _ _)))
        · exact (hK2 Y t).trans ((le_max_right 0 K2).trans
            ((le_max_right _ _).trans (le_max_right _ _)))
      have h1 :
          ‖iteratedDeriv c1 (fun s : ℝ ↦ (hermPart Y + s • B - z • 1)⁻¹ j k) t‖ ≤ KG := by
        have hraw := Matrix.norm_iteratedDeriv_perturbedResolvent_apply_le (isHermitian_hermPart Y)
          hB hz.ne' c1 t j k
        simp only [Matrix.perturbedResolvent_def] at hraw
        refine hraw.trans ?_
        dsimp only [KG]
        have hfac : (c1.factorial : ℝ) ≤ (ℓ.factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le hc1_le)
        have hBpow : ‖B‖ ^ c1 ≤ (max 1 ‖B‖) ^ ℓ :=
          (pow_le_pow_left₀ (norm_nonneg B) (le_max_right 1 ‖B‖) c1).trans
            (pow_le_pow_right₀ (le_max_left 1 ‖B‖) hc1_le)
        have hzpow : |z.im|⁻¹ ^ (c1 + 1) ≤ (max 1 |z.im|⁻¹) ^ (ℓ + 1) :=
          (pow_le_pow_left₀ (by positivity) (le_max_right 1 |z.im|⁻¹) (c1 + 1)).trans
            (pow_le_pow_right₀ (le_max_left 1 |z.im|⁻¹) (Nat.add_le_add_right hc1_le 1))
        gcongr
      exact mul_le_mul h0 h1 (norm_nonneg _) (hC0.trans (le_max_left _ _))
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ hterm σ)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat])

end ProductDerivativeBounds

/-! ### Section 2: Multi-Point Good-Event Stability, Indicator, and Integrability -/
section MultiPointGoodBounds

variable {N : ℕ}

/-- Multi-point Hermitian resolvent good set: intersection of `goodHermSet N w M0` over all
spectral parameters `w ∈ pts`. -/
def multiPointGoodHermSet (N : ℕ) (pts : Finset ℂ) (M0 : ℝ) :
    Set (Matrix (Fin N) (Fin N) ℂ) :=
  ⋂ w ∈ pts, goodHermSet N w M0

/-- Membership characterization for `multiPointGoodHermSet`. -/
theorem mem_multiPointGoodHermSet_iff {pts : Finset ℂ} {M0 : ℝ}
    {Y : Matrix (Fin N) (Fin N) ℂ} :
    Y ∈ multiPointGoodHermSet N pts M0 ↔ ∀ w ∈ pts, Y ∈ goodHermSet N w M0 := by
  simp [multiPointGoodHermSet]

/-- Measurability of `multiPointGoodHermSet` when all spectral points lie off the real axis. -/
theorem measurableSet_multiPointGoodHermSet {pts : Finset ℂ} (hpts : ∀ w ∈ pts, w.im ≠ 0)
    (M0 : ℝ) : MeasurableSet (multiPointGoodHermSet N pts M0) :=
  MeasurableSet.biInter pts.countable_toSet fun w hw ↦ measurableSet_goodHermSet (hpts w hw) M0

/-- Stability of `multiPointGoodHermSet` under small rank-2 Hermitian perturbations. -/
theorem multiPointGoodHermSet_add_smul_of_mem {pts : Finset ℂ} (hpts : ∀ w ∈ pts, w.im ≠ 0)
    {a j : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j)
    {M0 t : ℝ} (hM0 : 0 < M0) (hsmall : 4 * |t| * M0 ≤ 1 / 2)
    {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y ∈ multiPointGoodHermSet N pts M0) :
    hermPart Y + t • B ∈ multiPointGoodHermSet N pts (2 * M0) := by
  rw [mem_multiPointGoodHermSet_iff] at hY ⊢
  exact fun w hw ↦ goodHermSet_add_smul_of_mem (hpts w hw) hB hM0 hsmall (hY w hw)

/-- Every realization of the interpolated Wigner--GUE matrix `cos θ • A ω + sin θ • G ω`
is Hermitian. -/
theorem isHermitian_interp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) (ω : Ω) :
    (Real.cos θ • A ω + Real.sin θ • G ω).IsHermitian :=
  ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
    ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))

/-- Measurability of the interpolated Wigner--GUE matrix `ω ↦ cos θ • A ω + sin θ • G ω`. -/
theorem measurable_interp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) :
    Measurable (fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω) := by
  refine measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun v ↦ ?_
  rw [show (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) u v) =
      fun ω ↦ (Real.cos θ : ℂ) * A ω u v + (Real.sin θ : ℂ) * G ω u v from funext fun ω ↦ by
    simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]]
  exact (measurable_const.mul (hdata.hA_meas u v)).add (measurable_const.mul (hdata.hG_meas u v))

/-- Measurability of a single resolvent entry `(M ω - z • 1)⁻¹ u v` for a measurable Hermitian
random matrix `M`. -/
theorem measurable_resolvent_apply_interp {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix (Fin N) (Fin N) ℂ} (hM_herm : ∀ ω, (M ω).IsHermitian)
    (hM_meas : Measurable M) {z : ℂ} (hz : z.im ≠ 0) (u v : Fin N) :
    Measurable (fun ω ↦ (M ω - z • 1)⁻¹ u v) := by
  rw [show (fun ω ↦ (M ω - z • 1)⁻¹ u v) = fun ω ↦ (hermPart (M ω) - z • 1)⁻¹ u v from
    funext fun ω ↦ by rw [hermPart_eq_self (hM_herm ω)]]
  exact (((continuous_apply v).comp (continuous_apply u)).comp
    (continuous_resolvent_hermPart hz)).measurable.comp hM_meas

/-- Measurability of the normalized trace `normTrace (M ω) z` for a measurable Hermitian
random matrix `M`. -/
theorem measurable_normTrace_interp {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix (Fin N) (Fin N) ℂ} (hM_herm : ∀ ω, (M ω).IsHermitian)
    (hM_meas : Measurable M) {z : ℂ} (hz : z.im ≠ 0) :
    Measurable (fun ω ↦ normTrace (M ω) z) := by
  rw [show (fun ω ↦ normTrace (M ω) z) =
      fun ω ↦ ((N : ℂ)⁻¹) * ∑ u : Fin N, (M ω - z • 1)⁻¹ u u from
    funext fun ω ↦ by rw [normTrace_def, Matrix.trace]; rfl]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun u _ ↦
    measurable_resolvent_apply_interp hM_herm hM_meas hz u u)

/-- Uniform resolvent entry bound `‖(H - w • 1)⁻¹ u v‖ ≤ 2` from edge proximity `δ_G ≤ 1 / 4`. -/
theorem norm_resolvent_le_two_of_edge {H : Matrix (Fin N) (Fin N) ℂ} {w : ℂ} {δ_G : ℝ}
    (hδ : δ_G ≤ 1 / 4) (hdiag : ∀ u, ‖(H - w • 1)⁻¹ u u + 1‖ ≤ δ_G)
    (hoff : ∀ u v, u ≠ v → ‖(H - w • 1)⁻¹ u v‖ ≤ δ_G) (u v : Fin N) :
    ‖(H - w • 1)⁻¹ u v‖ ≤ 2 := by
  by_cases huv : u = v
  · subst huv
    have h1 := hdiag u
    rw [show (H - w • 1)⁻¹ u u = ((H - w • 1)⁻¹ u u + 1) - 1 by ring]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  · exact (hoff u v huv).trans (by linarith)

/-- Good/bad event expectation bound for an integrable real-valued random variable. -/
theorem integral_le_good_bad {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {g : Ω → ℝ} (hg_int : Integrable g P) {Kg Kb : ℝ}
    (hgood : ∀ ω ∈ E, g ω ≤ Kg) (hbad : ∀ ω, g ω ≤ Kg + Kb) :
    ∫ ω, g ω ∂P ≤ Kg + Kb * P.real Eᶜ := by
  have hrhs : Integrable (fun ω ↦ Kg + Eᶜ.indicator (fun _ ↦ Kb) ω) P :=
    (integrable_const Kg).add ((integrable_const Kb).indicator hE.compl)
  have hpt (ω : Ω) : g ω ≤ Kg + Eᶜ.indicator (fun _ ↦ Kb) ω := by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_notMem (by simpa using hω), add_zero]; exact hgood ω hω
    · rw [Set.indicator_of_mem hω]; exact hbad ω
  calc ∫ ω, g ω ∂P
      ≤ ∫ ω, (Kg + Eᶜ.indicator (fun _ ↦ Kb) ω) ∂P := integral_mono hg_int hrhs hpt
    _ = Kg + Kb * P.real Eᶜ := by
        rw [integral_add (integrable_const Kg) ((integrable_const Kb).indicator hE.compl),
          integral_const, integral_indicator_const _ hE.compl, smul_eq_mul, smul_eq_mul,
          probReal_univ, one_mul, mul_comm]

/-- Good/bad event expectation norm bound for an integrable complex-valued random variable. -/
theorem norm_integral_le_good_bad {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {g : Ω → ℂ} (hg_int : Integrable g P) {Kg Kb : ℝ} (hKg : 0 ≤ Kg)
    (hgood : ∀ ω ∈ E, ‖g ω‖ ≤ Kg) (hbad : ∀ ω, ‖g ω‖ ≤ Kb) :
    ‖∫ ω, g ω ∂P‖ ≤ Kg + Kb * P.real Eᶜ :=
  (norm_integral_le_integral_norm g).trans
    (integral_le_good_bad hE hg_int.norm hgood fun ω ↦ by linarith [hbad ω])

/-- Measurability, boundedness, and expectation bound for the multi-point good-event indicator
majorant evaluated at the rank-2 decentered matrix `M ω - (c * X ω) • B`. -/
theorem integral_multiPointGoodHermSet_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : Ω → Matrix (Fin N) (Fin N) ℂ}
    {X : Ω → ℝ} {B : Matrix (Fin N) (Fin N) ℂ} {a j : Fin N}
    (hB : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j)
    {pts : Finset ℂ} (hpts : ∀ w ∈ pts, w.im ≠ 0)
    {E_edge : Set Ω} (hE_meas : MeasurableSet E_edge)
    (hE_good : ∀ ω ∈ E_edge, M ω ∈ multiPointGoodHermSet N pts 2)
    {c R K_good K_bad : ℝ} (hKg : 0 ≤ K_good) (hKb : 0 ≤ K_bad)
    (hM_herm : ∀ ω, (M ω).IsHermitian) (hM_meas : Measurable M)
    (hX_meas : Measurable X) (hX_bd : ∀ ω, |c * X ω| ≤ R) (hR_small : 32 * R ≤ 1) :
    Measurable (fun Y ↦
      K_good + (multiPointGoodHermSet N pts 4)ᶜ.indicator (fun _ ↦ K_bad) Y) ∧
    (∀ Y, |K_good + (multiPointGoodHermSet N pts 4)ᶜ.indicator (fun _ ↦ K_bad) Y| ≤
      K_good + K_bad) ∧
    ∫ ω, (K_good + (multiPointGoodHermSet N pts 4)ᶜ.indicator (fun _ ↦ K_bad)
      (M ω - (c * X ω) • B)) ∂P ≤ K_good + K_bad * P.real E_edgeᶜ := by
  have hmeas_set : MeasurableSet (multiPointGoodHermSet N pts 4)ᶜ :=
    (measurableSet_multiPointGoodHermSet hpts 4).compl
  have hF_meas : Measurable (fun Y ↦
      K_good + (multiPointGoodHermSet N pts 4)ᶜ.indicator (fun _ ↦ K_bad) Y) :=
    measurable_const.add (measurable_const.indicator hmeas_set)
  have hF_bd (Y : Matrix (Fin N) (Fin N) ℂ) :
      |K_good + (multiPointGoodHermSet N pts 4)ᶜ.indicator (fun _ ↦ K_bad) Y| ≤
        K_good + K_bad := by
    by_cases hY : Y ∈ (multiPointGoodHermSet N pts 4)ᶜ
    · rw [Set.indicator_of_mem hY, abs_of_nonneg (add_nonneg hKg hKb)]
    · rw [Set.indicator_of_notMem hY, add_zero, abs_of_nonneg hKg]; linarith
  refine ⟨hF_meas, hF_bd, ?_⟩
  have hY_meas : Measurable (fun ω ↦ M ω - (c * X ω) • B) :=
    hM_meas.sub ((measurable_const.mul hX_meas).smul measurable_const)
  have hint : Integrable (fun ω ↦
      K_good + (multiPointGoodHermSet N pts 4)ᶜ.indicator (fun _ ↦ K_bad)
        (M ω - (c * X ω) • B)) P :=
    (integrable_const (K_good + K_bad)).mono' (hF_meas.comp hY_meas).aestronglyMeasurable
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hF_bd _)
  refine integral_le_good_bad hE_meas hint (fun ω hω ↦ ?_)
    (fun ω ↦ (le_abs_self _).trans (hF_bd _))
  have hmem : M ω - (c * X ω) • B ∈ multiPointGoodHermSet N pts 4 := by
    rw [show M ω - (c * X ω) • B = hermPart (M ω) + (-(c * X ω)) • B by
      rw [hermPart_eq_self (hM_herm ω), neg_smul, sub_eq_add_neg], show (4 : ℝ) = 2 * 2 by norm_num]
    exact multiPointGoodHermSet_add_smul_of_mem hpts hB (by norm_num)
      (by rw [abs_neg]; linarith [hX_bd ω]) (hE_good ω hω)
  rw [Set.indicator_of_notMem (by simpa using hmem), add_zero]

/-- Indicator-majorant remainder derivative bound for
`s ↦ (φ * G_{jk})(hermPart Y + (cos θ * s) • B)` valid for `|t| ≤ R` and `m ≤ 3`. -/
theorem norm_iteratedDeriv_test_mul_resolvent_indicator_le
    {φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {θ R : ℝ}
    (hR_small : 32 * R ≤ 1) {z : ℂ} (hz_im : 0 < z.im)
    {pts : Finset ℂ} (hz_mem : z ∈ pts) (hpts_im : ∀ w ∈ pts, z.im ≤ w.im)
    {C0 C3 C_gl K_good K_bad : ℝ} (hC0 : 0 ≤ C0) (hC3 : 0 ≤ C3) (hCgl : 0 ≤ C_gl)
    {a j : Fin N} (k : Fin N) {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j)
    (hφ_cd : ∀ Y, ContDiff ℝ (3 : ℕ∞) (fun t : ℝ ↦ φ (hermPart Y + t • B)))
    (hφ_bdd : ∀ Y, ‖φ (hermPart Y)‖ ≤ C0)
    (hφ_good : ∀ Y (t : ℝ), (∀ w ∈ pts, ∀ u v, ‖(hermPart Y + t • B - w • 1)⁻¹ u v‖ ≤ 8) →
      ∀ r, 1 ≤ r → r ≤ 3 → ‖iteratedDeriv r (fun s : ℝ ↦ φ (hermPart Y + s • B)) t‖ ≤ C3)
    (hφ_glob : ∀ Y (t : ℝ), ∀ r, 1 ≤ r → r ≤ 3 →
      ‖iteratedDeriv r (fun s : ℝ ↦ φ (hermPart Y + s • B)) t‖ ≤ C_gl)
    {m : ℕ} (hm : m ≤ 3)
    (hKg_le : (m.factorial : ℝ) * 4 ^ m * 8 ^ (m + 1) * (C0 + C3) ≤ K_good)
    (hKb_le : (m.factorial : ℝ) * 4 ^ m * (C0 + C_gl) * (max 1 z.im⁻¹) ^ 4 ≤ K_bad)
    (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (ht : |t| ≤ R) :
    ‖iteratedDeriv m (fun s : ℝ ↦
        φ (hermPart Y + (Real.cos θ * s) • B) *
          (hermPart Y + (Real.cos θ * s) • B - z • 1)⁻¹ j k) t‖ ≤
      K_good + (multiPointGoodHermSet N pts 4)ᶜ.indicator (fun _ ↦ K_bad) Y := by
  have hBh := isHermitian_symmOrSkew hB
  set M_gl : ℝ := max 1 z.im⁻¹
  have hMgl1 : 1 ≤ M_gl := le_max_left 1 z.im⁻¹
  have hMgl_im : z.im⁻¹ ≤ M_gl := le_max_right 1 z.im⁻¹
  have hpts_ne : ∀ w ∈ pts, w.im ≠ 0 := fun w hw ↦ (lt_of_lt_of_le hz_im (hpts_im w hw)).ne'
  have hcomp := iteratedDeriv_comp_real_mul m
    (fun u : ℝ ↦ φ (hermPart Y + u • B) * (hermPart Y + u • B - z • 1)⁻¹ j k) (Real.cos θ) t
  have hnorm_le :
      ‖iteratedDeriv m (fun s : ℝ ↦
          φ (hermPart Y + (Real.cos θ * s) • B) *
            (hermPart Y + (Real.cos θ * s) • B - z • 1)⁻¹ j k) t‖ ≤
        ‖iteratedDeriv m (fun u : ℝ ↦
          φ (hermPart Y + u • B) * (hermPart Y + u • B - z • 1)⁻¹ j k) (Real.cos θ * t)‖ := by
    rw [hcomp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
  have hh : (hermPart Y + (Real.cos θ * t) • B).IsHermitian :=
    (isHermitian_hermPart Y).add (hBh.smul (by simp [IsSelfAdjoint]))
  have hφ0 : ‖φ (hermPart Y + (Real.cos θ * t) • B)‖ ≤ C0 := by
    simpa only [hermPart_eq_self hh] using hφ_bdd (hermPart Y + (Real.cos θ * t) • B)
  have hct : |Real.cos θ * t| ≤ R := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg t) (Real.abs_cos_le_one θ)).trans ht
  by_cases hY : Y ∈ multiPointGoodHermSet N pts 4
  · rw [Set.indicator_of_notMem (by simpa using hY), add_zero]
    have hY8 : hermPart Y + (Real.cos θ * t) • B ∈ multiPointGoodHermSet N pts 8 := by
      rw [show (8 : ℝ) = 2 * 4 by norm_num]
      exact multiPointGoodHermSet_add_smul_of_mem hpts_ne hB (by norm_num) (by linarith) hY
    have hG8 (w : ℂ) (hw : w ∈ pts) (u v : Fin N) :
        ‖(hermPart Y + (Real.cos θ * t) • B - w • 1)⁻¹ u v‖ ≤ 8 :=
      (mem_goodHermSet_of_isHermitian hh).mp ((mem_multiPointGoodHermSet_iff.mp hY8) w hw) u v
    have hbd := norm_iteratedDeriv_test_mul_resolvent_le hz_im.ne' k hB hC0 hC3 (by norm_num)
      Y (Real.cos θ * t) (hφ_cd Y) hφ0 (hφ_good Y (Real.cos θ * t) hG8) (hG8 z hz_mem) hm
    exact hnorm_le.trans (hbd.trans (by linarith))
  · rw [Set.indicator_of_mem hY]
    have hbd := norm_iteratedDeriv_test_mul_resolvent_le hz_im.ne' k hB hC0 hCgl hMgl1
      Y (Real.cos θ * t) (hφ_cd Y) hφ0 (hφ_glob Y (Real.cos θ * t))
      (fun u v ↦ (norm_resolvent_apply_le_inv_im hh hz_im u v).trans hMgl_im) hm
    have hpow : M_gl ^ (m + 1) ≤ M_gl ^ 4 := pow_le_pow_right₀ hMgl1 (by omega)
    have hKg_nn : 0 ≤ K_good := le_trans (by positivity) hKg_le
    have hbd' : ‖iteratedDeriv m (fun u : ℝ ↦
        φ (hermPart Y + u • B) * (hermPart Y + u • B - z • 1)⁻¹ j k) (Real.cos θ * t)‖ ≤ K_bad :=
      (hbd.trans (by gcongr)).trans hKb_le
    linarith [hnorm_le.trans hbd']

/-- Integrability of `(cos θ • A ω + sin θ • G ω) a j * g ω` for any bounded measurable
complex-valued random variable `g`. -/
theorem integrable_interp_entry_mul_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    (g : Ω → ℂ) {Kg : ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ ω, ‖g ω‖ ≤ Kg) (a j : Fin N) :
    Integrable (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) a j * g ω) P := by
  have hAre := Complex.continuous_re.measurable.comp (hdata.hA_meas a j)
  have hAim := Complex.continuous_im.measurable.comp (hdata.hA_meas a j)
  have hGre := Complex.continuous_re.measurable.comp (hdata.hG_meas a j)
  have hGim := Complex.continuous_im.measurable.comp (hdata.hG_meas a j)
  have hbd_int (X : Ω → ℝ) (hX : Measurable X) (hXR : ∀ ω, |X ω| ≤ R) (c : ℝ) :
      Integrable (fun ω ↦ ((c * X ω : ℝ) : ℂ) * g ω) P :=
    (integrable_const (|c| * R * Kg)).mono'
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hX)).mul
        hg_meas).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hXR ω) (abs_nonneg c)) (hg_bdd ω)
          (norm_nonneg _) (mul_nonneg (abs_nonneg c) hdata.hR_nonneg))
  have hgauss_int (X : Ω → ℝ) (hX : Measurable X) {v : ℝ≥0}
      (hXlaw : P.map X = gaussianReal 0 v) (c : ℝ) :
      Integrable (fun ω ↦ ((c * X ω : ℝ) : ℂ) * g ω) P := by
    have h1g : Integrable (fun x : ℝ ↦ |x|) (P.map X) := by
      rw [hXlaw]
      simpa only [id_eq, Real.norm_eq_abs] using
        (memLp_one_iff_integrable.mp (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by simp))).norm
    have h1X : Integrable (fun ω ↦ |X ω|) P := by
      rwa [integrable_map_measure continuous_abs.aestronglyMeasurable hX.aemeasurable] at h1g
    exact (h1X.const_mul (|c| * Kg)).mono'
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hX)).mul
        hg_meas).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hg_bdd ω) (by positivity)).trans_eq (by ring))
  by_cases haj : a = j
  · subst haj
    have hdiag_im {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian) : (X a a).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hX a) a)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
    rw [show (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) a a * g ω) =
        fun ω ↦ ((Real.cos θ * (A ω a a).re : ℝ) : ℂ) * g ω +
          ((Real.sin θ * (G ω a a).re : ℝ) : ℂ) * g ω from funext fun ω ↦ by
      have hA0 : A ω a a = ((A ω a a).re : ℂ) := by
        rw [← Complex.re_add_im (A ω a a), hdiag_im (hdata.hA_herm ω)]; simp
      have hG0 : G ω a a = ((G ω a a).re : ℂ) := by
        rw [← Complex.re_add_im (G ω a a), hdiag_im (hdata.hG_herm ω)]; simp
      conv_lhs =>
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
          Complex.real_smul, hA0, hG0]
      simp only [Complex.ofReal_mul]; ring]
    exact (hbd_int _ hAre (fun ω ↦ hdata.hA_re_bound ω a a) (Real.cos θ)).add
      (hgauss_int _ hGre (hdata.hG_re_law_diag a) (Real.sin θ))
  · rw [show (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) a j * g ω) =
        fun ω ↦ (((Real.cos θ * (A ω a j).re : ℝ) : ℂ) * g ω +
          Complex.I * (((Real.cos θ * (A ω a j).im : ℝ) : ℂ) * g ω)) +
        (((Real.sin θ * (G ω a j).re : ℝ) : ℂ) * g ω +
          Complex.I * (((Real.sin θ * (G ω a j).im : ℝ) : ℂ) * g ω)) from funext fun ω ↦ by
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
        Complex.real_smul]
      simp only [Complex.ofReal_mul]
      linear_combination (Real.cos θ : ℂ) * g ω * (Complex.re_add_im (A ω a j)).symm +
        (Real.sin θ : ℂ) * g ω * (Complex.re_add_im (G ω a j)).symm]
    have hAi := (hbd_int _ hAim (fun ω ↦ hdata.hA_im_bound ω a j) (Real.cos θ)).const_mul Complex.I
    have hGi := (hgauss_int _ hGim (hdata.hG_im_law_off a j haj) (Real.sin θ)).const_mul Complex.I
    exact ((hbd_int _ hAre (fun ω ↦ hdata.hA_re_bound ω a j) (Real.cos θ)).add hAi).add
      ((hgauss_int _ hGre (hdata.hG_re_law_off a j haj) (Real.sin θ)).add hGi)

/-- Ward identity and Cauchy--Schwarz pair sum bound for two upper-half-plane resolvents with
edge diagonal control `‖G(w)_{aa} + 1‖ ≤ δ_G`, `‖G(z)_{kk} + 1‖ ≤ δ_G`. -/
theorem sum_ward_pair_le {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    {z w : ℂ} (hz : 0 < z.im) (hw : z.im ≤ w.im) {δ_G : ℝ} (hδ : 0 ≤ δ_G) (a k : Fin N)
    (hGw : ‖(H - w • 1)⁻¹ a a + 1‖ ≤ δ_G) (hGz : ‖(H - z • 1)⁻¹ k k + 1‖ ≤ δ_G) :
    ∑ j : Fin N,
        (‖(H - w • 1)⁻¹ j a‖ + ‖(H - w • 1)⁻¹ a j‖) * ‖(H - z • 1)⁻¹ j k‖ ≤
      2 * (δ_G / z.im) := by
  have hw_pos : 0 < w.im := lt_of_lt_of_le hz hw
  have him_w : ((H - w • 1)⁻¹ a a).im ≤ δ_G := by
    rw [show ((H - w • 1)⁻¹ a a).im = ((H - w • 1)⁻¹ a a + 1).im by simp]
    exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hGw
  have him_z : ((H - z • 1)⁻¹ k k).im ≤ δ_G := by
    rw [show ((H - z • 1)⁻¹ k k).im = ((H - z • 1)⁻¹ k k + 1).im by simp]
    exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hGz
  have hdiv_w : ((H - w • 1)⁻¹ a a).im / w.im ≤ δ_G / z.im :=
    (div_le_div_of_nonneg_right him_w hw_pos.le).trans (div_le_div_of_nonneg_left hδ hz hw)
  have hdiv_z : ((H - z • 1)⁻¹ k k).im / z.im ≤ δ_G / z.im :=
    div_le_div_of_nonneg_right him_z hz.le
  have hpair (u : Fin N → ℝ) (hu_nn : ∀ j, 0 ≤ u j)
      (hu_sq : ∑ j : Fin N, u j ^ 2 = ((H - w • 1)⁻¹ a a).im / w.im) :
      ∑ j : Fin N, u j * ‖(H - z • 1)⁻¹ j k‖ ≤ δ_G / z.im := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) u
      (fun j ↦ ‖(H - z • 1)⁻¹ j k‖)
    rw [hu_sq, sum_norm_sq_resolvent_apply_col_eq hH hz k] at hcs
    have hnn_z : 0 ≤ ((H - z • 1)⁻¹ k k).im / z.im := by
      rw [← sum_norm_sq_resolvent_apply_col_eq hH hz k]
      exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hsq : (∑ j : Fin N, u j * ‖(H - z • 1)⁻¹ j k‖) ^ 2 ≤ (δ_G / z.im) ^ 2 :=
      hcs.trans ((mul_le_mul hdiv_w hdiv_z hnn_z (div_nonneg hδ hz.le)).trans_eq (sq _).symm)
    have hlhs_nn : 0 ≤ ∑ j : Fin N, u j * ‖(H - z • 1)⁻¹ j k‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu_nn j) (norm_nonneg _)
    nlinarith [sq_nonneg (∑ j : Fin N, u j * ‖(H - z • 1)⁻¹ j k‖ - δ_G / z.im),
      div_nonneg hδ hz.le]
  have h1 := hpair (fun j ↦ ‖(H - w • 1)⁻¹ j a‖) (fun _ ↦ norm_nonneg _)
    (sum_norm_sq_resolvent_apply_col_eq hH hw_pos a)
  have h2 := hpair (fun j ↦ ‖(H - w • 1)⁻¹ a j‖) (fun _ ↦ norm_nonneg _)
    (sum_norm_sq_resolvent_apply_eq hH hw_pos a)
  simp_rw [add_mul, Finset.sum_add_distrib]; linarith

end MultiPointGoodBounds

end ProbabilityTheory
