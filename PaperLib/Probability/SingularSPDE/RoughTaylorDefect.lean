module

public import PaperLib.Probability.SingularSPDE.RoughCoarsening
public import PaperLib.Probability.SingularSPDE.RoughTaylorBound

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Two-Path Chen Defect Bound and Uniform-Mesh Convergence for Taylor Approximants

Establishes the two-path almost-multiplicativity defect difference bound for `taylorFormApprox`
(exponent $\gamma / p > 1$) and proves that iterated tensor products of `taylorFormApprox` along
uniform meshes converge to the exact smooth signature `smoothSignature N (augPath x y)`.

## Main declarations

- `ProbabilityTheory.norm_taylorFormApprox_defect_sub_le`: two-path Chen defect difference bound
  at order $(\Delta + \Lambda) \omega^{\gamma / p}$.
- `ProbabilityTheory.uniformNodes`: uniform mesh nodes $u + (i/m)(v - u)$ on $[u, v]$.
- `ProbabilityTheory.tensorRangeProd_smoothSignature_eq`: exact Chen telescoping of
  `smoothSignature` along any node sequence.
- `ProbabilityTheory.norm_tensorRangeProd_step_le`: uniform exponential-type bound on iterated
  tensor products with step increments $\le \eta$.
- `ProbabilityTheory.norm_smoothSignature_sub_taylorFormApprox_le_sq`: $O((t - s)^2)$ one-step
  consistency between `smoothSignature N (augPath x y)` and `taylorFormApprox`.
- `ProbabilityTheory.tendsto_tensorRangeProd_taylorFormApprox`: convergence of uniform-mesh
  tensor products of `taylorFormApprox` to `smoothSignature N (augPath x y)`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped Topology Nat

namespace ProbabilityTheory

/-! ### Two-path Chen defect difference bound -/

section TwoPathDefectBound
variable {d e : ℕ}

private lemma rpow_one_div_mul_pow_le {ω Mh p : ℝ} {q : ℕ}
    (hω0 : 0 ≤ ω) (hp : 0 < p) (hMh0 : 0 ≤ Mh) (hMh : Mh ≤ ω ^ ((1 : ℝ) / p)) :
    ω ^ ((1 : ℝ) / p) * Mh ^ q ≤ ω ^ (((q + 1 : ℕ) : ℝ) / p) := by
  rcases hω0.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (div_pos one_pos hp).ne', zero_mul,
      Real.zero_rpow (div_pos (by positivity) hp).ne']
  · calc ω ^ ((1 : ℝ) / p) * Mh ^ q
        ≤ ω ^ ((1 : ℝ) / p) * (ω ^ ((1 : ℝ) / p)) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMh0 hMh q) (Real.rpow_nonneg hpos.le _)
      _ = ω ^ ((1 : ℝ) / p) * ω ^ ((q : ℝ) / p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, one_div, inv_mul_eq_div]
      _ = ω ^ (((q + 1 : ℕ) : ℝ) / p) := by
          rw [← Real.rpow_add hpos]; congr 1; push_cast; ring

private lemma rpow_add_alpha_le {ω Mh p α : ℝ} {q : ℕ}
    (hω0 : 0 ≤ ω) (hα0 : 0 < α) (hMh0 : 0 ≤ Mh) (hMh : Mh ≤ ω ^ ((1 : ℝ) / p)) :
    Mh ^ ((q : ℝ) + α) ≤ ω ^ (((q : ℝ) + α) / p) := by
  have hqa : 0 < (q : ℝ) + α := by positivity
  calc Mh ^ ((q : ℝ) + α)
      ≤ (ω ^ ((1 : ℝ) / p)) ^ ((q : ℝ) + α) := Real.rpow_le_rpow hMh0 hMh hqa.le
    _ = ω ^ (((q : ℝ) + α) / p) := by
        rw [← Real.rpow_mul hω0]; congr 1; ring

private lemma abs_shiftSum_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {p γ M : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hN : 1 ≤ N) (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    (hγN : (N : ℝ) < γ) (hγ1 : γ ≤ (N : ℝ) + 1)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    {s u t ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hZsu : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x y) s u l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (hZut : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x y) u t l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    {m L₁ R : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (hRN : R ≤ N) (hsum : m + R = N - L₁)
    (hL₁ : L₁ ≤ N - m) (w' : Fin m → Fin (d + e)) :
    |∑ β : Fin m → Fin d, ∑ c ∈ boundedMultiIndices m R,
      ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
        taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
          (R - ∑ i : Fin m, c i) (y s) (y u - y s) *
        (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
        polySigIntegral (augPath x y) u m c
          (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t| ≤
      termConst d e N M * prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hph0 := prodHolderConst_nonneg N M
  have hy_su : ‖y u - y s‖ ≤ ω ^ ((1 : ℝ) / p) :=
    (norm_sub_le_smoothSignature_augPath_one hN hx hy s u).trans
      (by simpa using hZsu ⟨1, Nat.lt_succ_of_le hN⟩ le_rfl)
  have hβc : ∀ (β : Fin m → Fin d) (c : Fin m → ℕ), c ∈ boundedMultiIndices m R →
      |∑ τ : (i : Fin m) → Fin (c i) → Fin e,
        taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
          (R - ∑ i : Fin m, c i) (y s) (y u - y s) *
        (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
        polySigIntegral (augPath x y) u m c
          (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t| ≤
      ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) * prodHolderConst N M *
        ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) := fun β c hc ↦ by
    rw [mem_boundedMultiIndices] at hc
    set q := R - ∑ i : Fin m, c i
    set L₂ := m + ∑ i : Fin m, c i
    have hL₂N : L₂ ≤ N := by omega
    have hL₂_pos : 1 ≤ L₂ := by omega
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hτ : ∀ τ : (i : Fin m) → Fin (c i) → Fin e,
        |taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
            q (y s) (y u - y s) *
          (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
          polySigIntegral (augPath x y) u m c
            (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t| ≤
        (N ! : ℝ) * prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) := fun τ ↦ by
      have hqc : ∀ i : Fin m, (q + 1) + c i ≤ N := fun i ↦ by
        have hci := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hG := isSmoothHolder_prod_partialDeriv hV hord hγN hγ1 hmN (by omega) c hqc w' β τ
      have hrem : |taylorRem
            (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
            q (y s) (y u - y s)| ≤
          prodHolderConst N M * ω ^ (((q + 1 : ℕ) : ℝ) / p) := by
        have h1 := abs_taylorRem_le_of_bound hph0 hG.2.1 (hG.2.2.1 (q + 1) le_rfl)
          (y s) (y u - y s)
        have h2 : ‖y u - y s‖ ^ (q + 1) ≤ ω ^ (((q + 1 : ℕ) : ℝ) / p) := by
          calc ‖y u - y s‖ ^ (q + 1)
              ≤ (ω ^ ((1 : ℝ) / p)) ^ (q + 1) := pow_le_pow_left₀ (norm_nonneg _) hy_su (q + 1)
            _ = ω ^ (((q + 1 : ℕ) : ℝ) / p) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hω0]; congr 1; ring
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hph0)
      have hinv : |∏ i : Fin m, ((c i) ! : ℝ)⁻¹| ≤ 1 := by
        rw [Finset.abs_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans_eq
          Finset.prod_const_one
        rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (c i))
      have hI : |polySigIntegral (augPath x y) u m c
            (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t| ≤
          (N ! : ℝ) * ω ^ ((L₂ : ℝ) / p) := by
        have h1 := abs_polySigIntegral_le_of_eq (contDiff_augPath hx hy) m c
          (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) rfl hL₂N u t
        have h2 : (L₂ ! : ℝ) ≤ (N ! : ℝ) := by exact_mod_cast Nat.factorial_le hL₂N
        exact h1.trans (mul_le_mul h2 (hZut ⟨L₂, Nat.lt_succ_of_le hL₂N⟩ hL₂_pos)
          (norm_nonneg _) (by positivity))
      have hpow : ω ^ (((q + 1 : ℕ) : ℝ) / p) * ω ^ ((L₂ : ℝ) / p) ≤
          ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) :=
        rpow_div_mul_two hω0 hω1 hp0
          (div_pos (by exact_mod_cast (show 0 < N + 1 - L₁ by omega)) hp0)
          (by positivity) (div_le_div_of_nonneg_right
            (by exact_mod_cast show N + 1 - L₁ ≤ (q + 1) + L₂ by omega) hp0.le)
      rw [abs_mul, abs_mul]
      calc |taylorRem _ q (y s) (y u - y s)| * |∏ i, ((c i) ! : ℝ)⁻¹| *
              |polySigIntegral _ u m c _ _ u t|
          ≤ (prodHolderConst N M * ω ^ (((q + 1 : ℕ) : ℝ) / p)) * 1 *
              ((N ! : ℝ) * ω ^ ((L₂ : ℝ) / p)) :=
            mul_le_mul (mul_le_mul hrem hinv (abs_nonneg _) (by positivity)) hI
              (abs_nonneg _) (by positivity)
        _ = (N ! : ℝ) * prodHolderConst N M *
              (ω ^ (((q + 1 : ℕ) : ℝ) / p) * ω ^ ((L₂ : ℝ) / p)) := by ring
        _ ≤ (N ! : ℝ) * prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    let Bτ := (N ! : ℝ) * prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)
    have hBτ0 : 0 ≤ Bτ := by positivity
    calc ∑ τ : (i : Fin m) → Fin (c i) → Fin e, _
        ≤ ∑ _τ : (i : Fin m) → Fin (c i) → Fin e, Bτ := Finset.sum_le_sum fun τ _ ↦ hτ τ
      _ = (Fintype.card ((i : Fin m) → Fin (c i) → Fin e) : ℝ) * Bτ := by simp
      _ ≤ ((max 1 e : ℕ) : ℝ) ^ R * Bτ :=
          mul_le_mul_of_nonneg_right (card_depFin_le c hc) hBτ0
      _ = ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) * prodHolderConst N M *
            ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) := by dsimp only [Bτ]; ring
  let Bc := ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) * prodHolderConst N M *
    ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)
  have hBc0 : 0 ≤ Bc := by positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ β : Fin m → Fin d, |∑ c ∈ boundedMultiIndices m R, _|
      ≤ ∑ β : Fin m → Fin d, ∑ c ∈ boundedMultiIndices m R, _ :=
        Finset.sum_le_sum fun β _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _β : Fin m → Fin d, ∑ _c ∈ boundedMultiIndices m R, Bc :=
        Finset.sum_le_sum fun β _ ↦ Finset.sum_le_sum fun c hc ↦ hβc β c hc
    _ = ((d ^ m : ℕ) : ℝ) * ((boundedMultiIndices m R).card : ℝ) * Bc := by simp [mul_assoc]
    _ ≤ ((d ^ m : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ) ^ m * Bc := by
        have hc : ((boundedMultiIndices m R).card : ℝ) ≤ ((R + 1 : ℕ) : ℝ) ^ m := by
          exact_mod_cast card_boundedMultiIndices_le m R
        gcongr
    _ = (((d ^ m : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ) ^ m *
          ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ)) *
          (prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) := by dsimp only [Bc]; ring
    _ ≤ termConst d e N M * (prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) :=
        mul_le_mul_of_nonneg_right (comb_shift_le_termConst d e N m R hmN hRN M) (by positivity)
    _ = termConst d e N M * prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) := by ring

private lemma abs_shiftSum_sub_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {p γ M : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hN : 1 ≤ N) (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    (hγN : (N : ℝ) < γ) (hγ1 : γ ≤ (N : ℝ) + 1)
    {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin e → ℝ}
    (hx₁ : ContDiff ℝ 1 x₁) (hy₁ : ContDiff ℝ 1 y₁)
    (hx₂ : ContDiff ℝ 1 x₂) (hy₂ : ContDiff ℝ 1 y₂)
    {s u t ω Δ Λ : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hΔ : 0 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hys : ‖y₁ s - y₂ s‖ ≤ Δ)
    (hZ₁su : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) s u l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (hZ₁ut : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) u t l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (hZ₂su : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₂ y₂) s u l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (hZdsu : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) s u l -
        smoothSignature N (augPath x₂ y₂) s u l‖ ≤ Λ * ω ^ ((l.1 : ℝ) / p))
    (hZdut : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) u t l -
        smoothSignature N (augPath x₂ y₂) u t l‖ ≤ Λ * ω ^ ((l.1 : ℝ) / p))
    {m L₁ R : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (hRN : R ≤ N) (hsum : m + R = N - L₁)
    (hL₁ : L₁ ≤ N - m) (w' : Fin m → Fin (d + e)) :
    |(∑ β : Fin m → Fin d, ∑ c ∈ boundedMultiIndices m R,
        ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
          taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
            (R - ∑ i : Fin m, c i) (y₁ s) (y₁ u - y₁ s) *
          (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
          polySigIntegral (augPath x₁ y₁) u m c
            (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t) -
     (∑ β : Fin m → Fin d, ∑ c ∈ boundedMultiIndices m R,
        ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
          taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
            (R - ∑ i : Fin m, c i) (y₂ s) (y₂ u - y₂ s) *
          (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
          polySigIntegral (augPath x₂ y₂) u m c
            (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t)| ≤
      2 * termConst d e N M * prodHolderConst N M * (Δ + Λ) *
        ω ^ ((γ - (L₁ : ℝ)) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hph0 := prodHolderConst_nonneg N M
  set α := γ - (N : ℝ)
  have hα0 : 0 < α := sub_pos.mpr hγN
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  have hγL₁_pos : 0 < (γ - (L₁ : ℝ)) / p := div_pos (by
    have hLN : (L₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show L₁ ≤ N by omega)
    linarith) hp0
  have hy₁_su : ‖y₁ u - y₁ s‖ ≤ ω ^ ((1 : ℝ) / p) :=
    (norm_sub_le_smoothSignature_augPath_one hN hx₁ hy₁ s u).trans
      (by simpa using hZ₁su ⟨1, Nat.lt_succ_of_le hN⟩ le_rfl)
  have hy₂_su : ‖y₂ u - y₂ s‖ ≤ ω ^ ((1 : ℝ) / p) :=
    (norm_sub_le_smoothSignature_augPath_one hN hx₂ hy₂ s u).trans
      (by simpa using hZ₂su ⟨1, Nat.lt_succ_of_le hN⟩ le_rfl)
  have hyd_su : ‖(y₁ u - y₁ s) - (y₂ u - y₂ s)‖ ≤ Λ * ω ^ ((1 : ℝ) / p) :=
    (norm_sub_sub_le_smoothSignature_augPath_one hN hx₁ hy₁ hx₂ hy₂ s u).trans
      (by simpa using hZdsu ⟨1, Nat.lt_succ_of_le hN⟩ le_rfl)
  set Mh := max ‖y₁ u - y₁ s‖ ‖y₂ u - y₂ s‖
  have hMh0 : 0 ≤ Mh := le_max_of_le_left (norm_nonneg _)
  have hMh_le : Mh ≤ ω ^ ((1 : ℝ) / p) := max_le hy₁_su hy₂_su
  simp_rw [← Finset.sum_sub_distrib]
  have hβc : ∀ (β : Fin m → Fin d) (c : Fin m → ℕ), c ∈ boundedMultiIndices m R →
      |∑ τ : (i : Fin m) → Fin (c i) → Fin e,
        (taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
            (R - ∑ i : Fin m, c i) (y₁ s) (y₁ u - y₁ s) *
          (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
          polySigIntegral (augPath x₁ y₁) u m c
            (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t -
         taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
            (R - ∑ i : Fin m, c i) (y₂ s) (y₂ u - y₂ s) *
          (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
          polySigIntegral (augPath x₂ y₂) u m c
            (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t)| ≤
      2 * ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) * prodHolderConst N M * (Δ + Λ) *
        ω ^ ((γ - (L₁ : ℝ)) / p) := fun β c hc ↦ by
    rw [mem_boundedMultiIndices] at hc
    set q := R - ∑ i : Fin m, c i
    set L₂ := m + ∑ i : Fin m, c i
    have hL₂N : L₂ ≤ N := by omega
    have hL₂_pos : 1 ≤ L₂ := by omega
    have hqL₂ : q + L₂ = N - L₁ := by omega
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hτ : ∀ τ : (i : Fin m) → Fin (c i) → Fin e,
        |taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
            q (y₁ s) (y₁ u - y₁ s) *
          (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
          polySigIntegral (augPath x₁ y₁) u m c
            (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t -
         taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
            q (y₂ s) (y₂ u - y₂ s) *
          (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
          polySigIntegral (augPath x₂ y₂) u m c
            (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t| ≤
        2 * (N ! : ℝ) * prodHolderConst N M * (Δ + Λ) *
          ω ^ ((γ - (L₁ : ℝ)) / p) := fun τ ↦ by
      have hqc : ∀ i : Fin m, (q + 1) + c i ≤ N := fun i ↦ by
        have hci := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      let G : (Fin e → ℝ) → ℝ :=
        fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z
      have hG : IsSmoothHolder (q + 1) α (prodHolderConst N M) G :=
        isSmoothHolder_prod_partialDeriv hV hord hγN hγ1 hmN (by omega) c hqc w' β τ
      let invF := ∏ i : Fin m, ((c i) ! : ℝ)⁻¹
      have hinv : |invF| ≤ 1 := by
        rw [Finset.abs_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans_eq
          Finset.prod_const_one
        rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (c i))
      have hrem_diff : |taylorRem G q (y₁ s) (y₁ u - y₁ s) -
            taylorRem G q (y₂ s) (y₂ u - y₂ s)| ≤
          prodHolderConst N M * (Δ + Λ) * ω ^ (((q : ℝ) + α) / p) := by
        have h1 := abs_taylorRem_sub_le hα0 hph0 hG.2.1 (hG.2.2.1 (q + 1) le_rfl) hG.2.2.2
          (y₁ s) (y₁ u) (y₂ s) (y₂ u)
        have hqa_pos : 0 < (q : ℝ) + α := by positivity
        have hp1 : prodHolderConst N M * ‖y₁ s - y₂ s‖ * Mh ^ ((q : ℝ) + α) ≤
            prodHolderConst N M * Δ * ω ^ (((q : ℝ) + α) / p) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hys hph0)
            (rpow_add_alpha_le hω0 hα0 hMh0 hMh_le) (Real.rpow_nonneg hMh0 _)
            (mul_nonneg hph0 hΔ)
        have hq1_le : ω ^ (((q + 1 : ℕ) : ℝ) / p) ≤ ω ^ (((q : ℝ) + α) / p) :=
          rpow_div_le_of_le_one hω0 hω1 hp0 hqa_pos (by push_cast; linarith)
        have hp2 : prodHolderConst N M * ‖(y₁ u - y₁ s) - (y₂ u - y₂ s)‖ * Mh ^ q ≤
            prodHolderConst N M * Λ * ω ^ (((q : ℝ) + α) / p) := by
          calc prodHolderConst N M * ‖(y₁ u - y₁ s) - (y₂ u - y₂ s)‖ * Mh ^ q
              ≤ prodHolderConst N M * (Λ * ω ^ ((1 : ℝ) / p)) * Mh ^ q :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyd_su hph0)
                  (pow_nonneg hMh0 q)
            _ = prodHolderConst N M * Λ * (ω ^ ((1 : ℝ) / p) * Mh ^ q) := by ring
            _ ≤ prodHolderConst N M * Λ * ω ^ (((q + 1 : ℕ) : ℝ) / p) :=
                mul_le_mul_of_nonneg_left (rpow_one_div_mul_pow_le hω0 hp0 hMh0 hMh_le)
                  (mul_nonneg hph0 hΛ)
            _ ≤ prodHolderConst N M * Λ * ω ^ (((q : ℝ) + α) / p) :=
                mul_le_mul_of_nonneg_left hq1_le (mul_nonneg hph0 hΛ)
        linarith
      have hrem₂ : |taylorRem G q (y₂ s) (y₂ u - y₂ s)| ≤
          prodHolderConst N M * ω ^ (((q + 1 : ℕ) : ℝ) / p) := by
        have h1 := abs_taylorRem_le_of_bound hph0 hG.2.1 (hG.2.2.1 (q + 1) le_rfl)
          (y₂ s) (y₂ u - y₂ s)
        have h2 : ‖y₂ u - y₂ s‖ ^ (q + 1) ≤ ω ^ (((q + 1 : ℕ) : ℝ) / p) := by
          calc ‖y₂ u - y₂ s‖ ^ (q + 1)
              ≤ (ω ^ ((1 : ℝ) / p)) ^ (q + 1) := pow_le_pow_left₀ (norm_nonneg _) hy₂_su (q + 1)
            _ = ω ^ (((q + 1 : ℕ) : ℝ) / p) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hω0]; congr 1; ring
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hph0)
      let I₁ := polySigIntegral (augPath x₁ y₁) u m c
        (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t
      let I₂ := polySigIntegral (augPath x₂ y₂) u m c
        (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t
      have hI₁ : |I₁| ≤ (N ! : ℝ) * ω ^ ((L₂ : ℝ) / p) := by
        have h1 := abs_polySigIntegral_le_of_eq (contDiff_augPath hx₁ hy₁) m c
          (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) rfl hL₂N u t
        have h2 : (L₂ ! : ℝ) ≤ (N ! : ℝ) := by exact_mod_cast Nat.factorial_le hL₂N
        exact h1.trans (mul_le_mul h2 (hZ₁ut ⟨L₂, Nat.lt_succ_of_le hL₂N⟩ hL₂_pos)
          (norm_nonneg _) (by positivity))
      have hId : |I₁ - I₂| ≤ (N ! : ℝ) * Λ * ω ^ ((L₂ : ℝ) / p) := by
        have h1 := abs_polySigIntegral_sub_le_of_eq (contDiff_augPath hx₁ hy₁)
          (contDiff_augPath hx₂ hy₂) m c (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i))
          rfl hL₂N u t
        have h2 : (L₂ ! : ℝ) ≤ (N ! : ℝ) := by exact_mod_cast Nat.factorial_le hL₂N
        have h3 := mul_le_mul h2 (hZdut ⟨L₂, Nat.lt_succ_of_le hL₂N⟩ hL₂_pos)
          (norm_nonneg _) (by positivity)
        exact h1.trans (h3.trans_eq (by ring))
      have hqL₂_real : ((q : ℝ) + α) + (L₂ : ℝ) = γ - (L₁ : ℝ) := by
        have h1 : (q : ℝ) + (L₂ : ℝ) = (N : ℝ) - (L₁ : ℝ) := by
          have hLN : L₁ ≤ N := by omega
          have h2 : ((q + L₂ : ℕ) : ℝ) = ((N - L₁ : ℕ) : ℝ) := by exact_mod_cast hqL₂
          rw [Nat.cast_add, Nat.cast_sub hLN] at h2
          exact h2
        dsimp only [α]; linarith
      have hpow1 : ω ^ (((q : ℝ) + α) / p) * ω ^ ((L₂ : ℝ) / p) ≤
          ω ^ ((γ - (L₁ : ℝ)) / p) :=
        rpow_div_mul_two hω0 hω1 hp0 hγL₁_pos (by positivity)
          (div_le_div_of_nonneg_right hqL₂_real.ge hp0.le)
      have hpow2 : ω ^ (((q + 1 : ℕ) : ℝ) / p) * ω ^ ((L₂ : ℝ) / p) ≤
          ω ^ ((γ - (L₁ : ℝ)) / p) :=
        rpow_div_mul_two hω0 hω1 hp0 hγL₁_pos (by positivity)
          (div_le_div_of_nonneg_right (by push_cast; linarith) hp0.le)
      have hsplit : taylorRem G q (y₁ s) (y₁ u - y₁ s) * invF * I₁ -
            taylorRem G q (y₂ s) (y₂ u - y₂ s) * invF * I₂ =
          (taylorRem G q (y₁ s) (y₁ u - y₁ s) - taylorRem G q (y₂ s) (y₂ u - y₂ s)) *
            invF * I₁ +
          taylorRem G q (y₂ s) (y₂ u - y₂ s) * invF * (I₁ - I₂) := by ring
      change |taylorRem G q (y₁ s) (y₁ u - y₁ s) * invF * I₁ -
          taylorRem G q (y₂ s) (y₂ u - y₂ s) * invF * I₂| ≤ _
      rw [hsplit]
      have ht1 : |(taylorRem G q (y₁ s) (y₁ u - y₁ s) - taylorRem G q (y₂ s) (y₂ u - y₂ s)) *
            invF * I₁| ≤
          (N ! : ℝ) * prodHolderConst N M * (Δ + Λ) * ω ^ ((γ - (L₁ : ℝ)) / p) := by
        rw [abs_mul, abs_mul]
        calc |taylorRem G q (y₁ s) (y₁ u - y₁ s) - taylorRem G q (y₂ s) (y₂ u - y₂ s)| *
                |invF| * |I₁|
            ≤ (prodHolderConst N M * (Δ + Λ) * ω ^ (((q : ℝ) + α) / p)) * 1 *
                ((N ! : ℝ) * ω ^ ((L₂ : ℝ) / p)) :=
              mul_le_mul (mul_le_mul hrem_diff hinv (abs_nonneg _) (by positivity)) hI₁
                (abs_nonneg _) (by positivity)
          _ = (N ! : ℝ) * prodHolderConst N M * (Δ + Λ) *
                (ω ^ (((q : ℝ) + α) / p) * ω ^ ((L₂ : ℝ) / p)) := by ring
          _ ≤ (N ! : ℝ) * prodHolderConst N M * (Δ + Λ) * ω ^ ((γ - (L₁ : ℝ)) / p) :=
              mul_le_mul_of_nonneg_left hpow1 (by positivity)
      have ht2 : |taylorRem G q (y₂ s) (y₂ u - y₂ s) * invF * (I₁ - I₂)| ≤
          (N ! : ℝ) * prodHolderConst N M * (Δ + Λ) * ω ^ ((γ - (L₁ : ℝ)) / p) := by
        rw [abs_mul, abs_mul]
        calc |taylorRem G q (y₂ s) (y₂ u - y₂ s)| * |invF| * |I₁ - I₂|
            ≤ (prodHolderConst N M * ω ^ (((q + 1 : ℕ) : ℝ) / p)) * 1 *
                ((N ! : ℝ) * Λ * ω ^ ((L₂ : ℝ) / p)) :=
              mul_le_mul (mul_le_mul hrem₂ hinv (abs_nonneg _) (by positivity)) hId
                (abs_nonneg _) (by positivity)
          _ = (N ! : ℝ) * prodHolderConst N M * Λ *
                (ω ^ (((q + 1 : ℕ) : ℝ) / p) * ω ^ ((L₂ : ℝ) / p)) := by ring
          _ ≤ (N ! : ℝ) * prodHolderConst N M * (Δ + Λ) * ω ^ ((γ - (L₁ : ℝ)) / p) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hpow2
                (by positivity) (by positivity)
      exact (abs_add_le _ _).trans (by linarith)
    let Bτ := 2 * (N ! : ℝ) * prodHolderConst N M * (Δ + Λ) * ω ^ ((γ - (L₁ : ℝ)) / p)
    have hBτ0 : 0 ≤ Bτ := by positivity
    calc ∑ τ : (i : Fin m) → Fin (c i) → Fin e, _
        ≤ ∑ _τ : (i : Fin m) → Fin (c i) → Fin e, Bτ := Finset.sum_le_sum fun τ _ ↦ hτ τ
      _ = (Fintype.card ((i : Fin m) → Fin (c i) → Fin e) : ℝ) * Bτ := by simp
      _ ≤ ((max 1 e : ℕ) : ℝ) ^ R * Bτ :=
          mul_le_mul_of_nonneg_right (card_depFin_le c hc) hBτ0
      _ = 2 * ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) * prodHolderConst N M * (Δ + Λ) *
            ω ^ ((γ - (L₁ : ℝ)) / p) := by dsimp only [Bτ]; ring
  let Bc := 2 * ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) * prodHolderConst N M * (Δ + Λ) *
    ω ^ ((γ - (L₁ : ℝ)) / p)
  have hBc0 : 0 ≤ Bc := by positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ β : Fin m → Fin d, |∑ c ∈ boundedMultiIndices m R, _|
      ≤ ∑ β : Fin m → Fin d, ∑ c ∈ boundedMultiIndices m R, _ :=
        Finset.sum_le_sum fun β _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _β : Fin m → Fin d, ∑ _c ∈ boundedMultiIndices m R, Bc :=
        Finset.sum_le_sum fun β _ ↦ Finset.sum_le_sum fun c hc ↦ hβc β c hc
    _ = ((d ^ m : ℕ) : ℝ) * ((boundedMultiIndices m R).card : ℝ) * Bc := by simp [mul_assoc]
    _ ≤ ((d ^ m : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ) ^ m * Bc := by
        have hc : ((boundedMultiIndices m R).card : ℝ) ≤ ((R + 1 : ℕ) : ℝ) ^ m := by
          exact_mod_cast card_boundedMultiIndices_le m R
        gcongr
    _ = (((d ^ m : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ) ^ m *
          ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ)) *
          (2 * prodHolderConst N M * (Δ + Λ) * ω ^ ((γ - (L₁ : ℝ)) / p)) := by
        dsimp only [Bc]; ring
    _ ≤ termConst d e N M * (2 * prodHolderConst N M * (Δ + Λ) * ω ^ ((γ - (L₁ : ℝ)) / p)) :=
        mul_le_mul_of_nonneg_right (comb_shift_le_termConst d e N m R hmN hRN M) (by positivity)
    _ = 2 * termConst d e N M * prodHolderConst N M * (Δ + Λ) * ω ^ ((γ - (L₁ : ℝ)) / p) := by
        ring

/-- **Two-path almost-multiplicativity defect difference bound**: for $N = \lfloor p \rfloor$,
$N < \gamma \le N + 1$, and both augmented signatures controlled by $\omega \in [0, 1]$ with
difference controlled by $\Lambda \omega^{l/p}$ and base separation $\le \Delta$, the difference
of Chen defects of `taylorFormApprox` is $O((\Delta + \Lambda) \omega^{\gamma / p})$. -/
theorem norm_taylorFormApprox_defect_sub_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {p γ M : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hN : 1 ≤ N) (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    (hγN : (N : ℝ) < γ) (hγ1 : γ ≤ (N : ℝ) + 1)
    {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin e → ℝ}
    (hx₁ : ContDiff ℝ 1 x₁) (hy₁ : ContDiff ℝ 1 y₁)
    (hx₂ : ContDiff ℝ 1 x₂) (hy₂ : ContDiff ℝ 1 y₂)
    {s u t ω Δ Λ : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hΔ : 0 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hys : ‖y₁ s - y₂ s‖ ≤ Δ) (hyu : ‖y₁ u - y₂ u‖ ≤ Δ)
    (hZ₁su : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) s u l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (hZ₁ut : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) u t l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (hZ₂su : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₂ y₂) s u l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (hZdsu : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) s u l -
        smoothSignature N (augPath x₂ y₂) s u l‖ ≤ Λ * ω ^ ((l.1 : ℝ) / p))
    (hZdut : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) u t l -
        smoothSignature N (augPath x₂ y₂) u t l‖ ≤ Λ * ω ^ ((l.1 : ℝ) / p))
    (k : Fin (N + 1)) :
    ‖((tensorMul (taylorFormApprox V x₁ y₁ N s u) (taylorFormApprox V x₁ y₁ N u t) -
        taylorFormApprox V x₁ y₁ N s t) -
      (tensorMul (taylorFormApprox V x₂ y₂ N s u) (taylorFormApprox V x₂ y₂ N u t) -
        taylorFormApprox V x₂ y₂ N s t)) k‖ ≤
      defectDiffConst d e N M * (Δ + Λ) * ω ^ (γ / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hγ0 : 0 < γ := lt_trans (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) hγN
  have hθ0 : 0 < γ / p := div_pos hγ0 hp0
  have htc0 := termConst_nonneg d e N M
  have hph0 := prodHolderConst_nonneg N M
  have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hNΔΛ : (N : ℝ) * Δ + Λ ≤ ((N + 1 : ℕ) : ℝ) * (Δ + Λ) := by
    push_cast; nlinarith
  refine (pi_norm_le_iff_of_nonneg (by
    exact mul_nonneg (mul_nonneg (defectDiffConst_nonneg d e N M) (add_nonneg hΔ hΛ))
      (Real.rpow_nonneg hω0 _))).mpr fun w ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs,
    taylorFormApprox_defect_eq V hx₁ hy₁ N s u t k w,
    taylorFormApprox_defect_eq V hx₂ hy₂ N s u t k w]
  have hsplit_top : ∀ a₁ b₁ a₂ b₂ : ℝ, (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) := by
    intros; ring
  rw [hsplit_top]
  have htail :
      |(∑ j : Fin k.1, ∑ L₁ ∈ Finset.Icc j.1 N,
          taylorFormTerm V x₁ y₁ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
            ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
              taylorFormTerm V x₁ y₁ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) -
       (∑ j : Fin k.1, ∑ L₁ ∈ Finset.Icc j.1 N,
          taylorFormTerm V x₂ y₂ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
            ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
              taylorFormTerm V x₂ y₂ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩))| ≤
      2 * ((N + 1 : ℕ) : ℝ) ^ 4 * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj_bd : ∀ j : Fin k.1,
        |∑ L₁ ∈ Finset.Icc j.1 N,
          (taylorFormTerm V x₁ y₁ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
              ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
                taylorFormTerm V x₁ y₁ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩) -
           taylorFormTerm V x₂ y₂ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
              ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
                taylorFormTerm V x₂ y₂ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩))| ≤
        2 * ((N + 1 : ℕ) : ℝ) ^ 3 * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) := fun j ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hL₁_bd : ∀ L₁ ∈ Finset.Icc j.1 N,
          |taylorFormTerm V x₁ y₁ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
              ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
                taylorFormTerm V x₁ y₁ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩) -
           taylorFormTerm V x₂ y₂ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
              ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
                taylorFormTerm V x₂ y₂ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)| ≤
          2 * ((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 * (Δ + Λ) *
            ω ^ (γ / p) := fun L₁ hL₁ ↦ by
        rw [Finset.mem_Icc] at hL₁
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hL₂_bd : ∀ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
            |taylorFormTerm V x₁ y₁ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
                taylorFormTerm V x₁ y₁ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩) -
             taylorFormTerm V x₂ y₂ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
                taylorFormTerm V x₂ y₂ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)| ≤
            2 * ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * (Δ + Λ) *
              ω ^ (γ / p) := fun L₂ hL₂ ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hL₂
          let A₁ := taylorFormTerm V x₁ y₁ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩)
          let A₂ := taylorFormTerm V x₂ y₂ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩)
          let B₁ := taylorFormTerm V x₁ y₁ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)
          let B₂ := taylorFormTerm V x₂ y₂ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)
          have hA₁d : |A₁ - A₂| ≤ termConst d e N M * ((N : ℝ) * Δ + Λ) * ω ^ ((L₁ : ℝ) / p) :=
            abs_taylorFormTerm_sub_le_rpow hV hord hx₁ hy₁ hx₂ hy₂ hΔ hΛ hys hZ₁su hZdsu
              hL₁.1 hL₁.2 _
          have hB₁ : |B₁| ≤ termConst d e N M * ω ^ ((L₂ : ℝ) / p) :=
            abs_taylorFormTerm_le_rpow hV hord hx₁ hy₁ hZ₁ut hL₂.1.1 hL₂.1.2 _
          have hA₂ : |A₂| ≤ termConst d e N M * ω ^ ((L₁ : ℝ) / p) :=
            abs_taylorFormTerm_le_rpow hV hord hx₂ hy₂ hZ₂su hL₁.1 hL₁.2 _
          have hB₁d : |B₁ - B₂| ≤ termConst d e N M * ((N : ℝ) * Δ + Λ) * ω ^ ((L₂ : ℝ) / p) :=
            abs_taylorFormTerm_sub_le_rpow hV hord hx₁ hy₁ hx₂ hy₂ hΔ hΛ hyu hZ₁ut hZdut
              hL₂.1.1 hL₂.1.2 _
          have hpow : ω ^ ((L₁ : ℝ) / p) * ω ^ ((L₂ : ℝ) / p) ≤ ω ^ (γ / p) :=
            rpow_div_mul_two hω0 hω1 hp0 hθ0
              (by exact_mod_cast show 0 < L₂ by have := j.2; omega)
              (div_le_div_of_nonneg_right (by
                have h1 : (N : ℝ) + 1 ≤ (L₁ : ℝ) + (L₂ : ℝ) := by
                  exact_mod_cast show N + 1 ≤ L₁ + L₂ by omega
                linarith) hp0.le)
          change |A₁ * B₁ - A₂ * B₂| ≤ _
          rw [show A₁ * B₁ - A₂ * B₂ = (A₁ - A₂) * B₁ + A₂ * (B₁ - B₂) by ring]
          have hm1 : |(A₁ - A₂) * B₁| ≤
              ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) := by
            rw [abs_mul]
            calc |A₁ - A₂| * |B₁|
                ≤ (termConst d e N M * ((N : ℝ) * Δ + Λ) * ω ^ ((L₁ : ℝ) / p)) *
                    (termConst d e N M * ω ^ ((L₂ : ℝ) / p)) :=
                  mul_le_mul hA₁d hB₁ (abs_nonneg _) (by positivity)
              _ = termConst d e N M ^ 2 * ((N : ℝ) * Δ + Λ) *
                    (ω ^ ((L₁ : ℝ) / p) * ω ^ ((L₂ : ℝ) / p)) := by ring
              _ ≤ termConst d e N M ^ 2 * (((N + 1 : ℕ) : ℝ) * (Δ + Λ)) * ω ^ (γ / p) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hNΔΛ (sq_nonneg _)) hpow
                    (by positivity) (by positivity)
              _ = ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) := by ring
          have hm2 : |A₂ * (B₁ - B₂)| ≤
              ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) := by
            rw [abs_mul]
            calc |A₂| * |B₁ - B₂|
                ≤ (termConst d e N M * ω ^ ((L₁ : ℝ) / p)) *
                    (termConst d e N M * ((N : ℝ) * Δ + Λ) * ω ^ ((L₂ : ℝ) / p)) :=
                  mul_le_mul hA₂ hB₁d (abs_nonneg _) (by positivity)
              _ = termConst d e N M ^ 2 * ((N : ℝ) * Δ + Λ) *
                    (ω ^ ((L₁ : ℝ) / p) * ω ^ ((L₂ : ℝ) / p)) := by ring
              _ ≤ termConst d e N M ^ 2 * (((N + 1 : ℕ) : ℝ) * (Δ + Λ)) * ω ^ (γ / p) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hNΔΛ (sq_nonneg _)) hpow
                    (by positivity) (by positivity)
              _ = ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) := by ring
          exact (abs_add_le _ _).trans (by linarith)
        let BL₂ := 2 * ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p)
        have hBL₂ : 0 ≤ BL₂ := by positivity
        calc ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂), _
            ≤ ∑ _L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂), BL₂ :=
              Finset.sum_le_sum hL₂_bd
          _ = (((Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂)).card : ℝ) * BL₂ := by
              simp
          _ ≤ ((N + 1 : ℕ) : ℝ) * BL₂ := by
              have hc : (((Finset.Icc (k.1 - j.1) N).filter
                  (fun L₂ ↦ N < L₁ + L₂)).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
                have h1 := Finset.card_filter_le (Finset.Icc (k.1 - j.1) N) (fun L₂ ↦ N < L₁ + L₂)
                rw [Nat.card_Icc] at h1
                exact_mod_cast h1.trans (Nat.sub_le (N + 1) _)
              exact mul_le_mul_of_nonneg_right hc hBL₂
          _ = 2 * ((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) := by
              dsimp only [BL₂]; ring
      let BL₁ := 2 * ((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p)
      have hBL₁ : 0 ≤ BL₁ := by positivity
      calc ∑ L₁ ∈ Finset.Icc j.1 N, _
          ≤ ∑ _L₁ ∈ Finset.Icc j.1 N, BL₁ := Finset.sum_le_sum hL₁_bd
        _ = ((Finset.Icc j.1 N).card : ℝ) * BL₁ := by simp
        _ ≤ ((N + 1 : ℕ) : ℝ) * BL₁ := by
            have hc : ((Finset.Icc j.1 N).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast Nat.sub_le (N + 1) j.1
            exact mul_le_mul_of_nonneg_right hc hBL₁
        _ = 2 * ((N + 1 : ℕ) : ℝ) ^ 3 * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) := by
            dsimp only [BL₁]; ring
    let Bj := 2 * ((N + 1 : ℕ) : ℝ) ^ 3 * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p)
    have hBj : 0 ≤ Bj := by positivity
    calc ∑ j : Fin k.1, _
        ≤ ∑ _j : Fin k.1, Bj := Finset.sum_le_sum fun j _ ↦ hj_bd j
      _ = (k.1 : ℝ) * Bj := by simp
      _ ≤ ((N + 1 : ℕ) : ℝ) * Bj := mul_le_mul_of_nonneg_right (by exact_mod_cast k.2.le) hBj
      _ = 2 * ((N + 1 : ℕ) : ℝ) ^ 4 * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) := by
          dsimp only [Bj]; ring
  have hshift :
      |(∑ j : Fin k.1, ∑ L₁ ∈ Finset.Icc j.1 (N - (k.1 - j.1)),
          taylorFormTerm V x₁ y₁ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
            ((∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                taylorFormTerm V x₁ y₁ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) -
             (∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                taylorFormTerm V x₁ y₁ s u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)))) -
       (∑ j : Fin k.1, ∑ L₁ ∈ Finset.Icc j.1 (N - (k.1 - j.1)),
          taylorFormTerm V x₂ y₂ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
            ((∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                taylorFormTerm V x₂ y₂ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) -
             (∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                taylorFormTerm V x₂ y₂ s u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩))))| ≤
      3 * ((N + 1 : ℕ) : ℝ) ^ 4 * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
        ω ^ (γ / p) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj_bd : ∀ j : Fin k.1,
        |∑ L₁ ∈ Finset.Icc j.1 (N - (k.1 - j.1)),
          (taylorFormTerm V x₁ y₁ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
              ((∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                  taylorFormTerm V x₁ y₁ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) -
               (∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                  taylorFormTerm V x₁ y₁ s u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩))) -
           taylorFormTerm V x₂ y₂ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
              ((∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                  taylorFormTerm V x₂ y₂ u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) -
               (∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                  taylorFormTerm V x₂ y₂ s u t (k.1 - j.1) L₂
                    (fun i ↦ w ⟨j.1 + i.1, by omega⟩))))| ≤
        3 * ((N + 1 : ℕ) : ℝ) ^ 3 * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
          ω ^ (γ / p) := fun j ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      set m := k.1 - j.1
      have hm1 : 1 ≤ m := by have := j.2; omega
      have hmN : m ≤ N := by have := k.2; omega
      let w' : Fin m → Fin (d + e) := fun i ↦ w ⟨j.1 + i.1, by omega⟩
      have hL₁_bd : ∀ L₁ ∈ Finset.Icc j.1 (N - m),
          |taylorFormTerm V x₁ y₁ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
              ((∑ L₂ ∈ Finset.Icc m (N - L₁), taylorFormTerm V x₁ y₁ u u t m L₂ w') -
               (∑ L₂ ∈ Finset.Icc m (N - L₁), taylorFormTerm V x₁ y₁ s u t m L₂ w')) -
           taylorFormTerm V x₂ y₂ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
              ((∑ L₂ ∈ Finset.Icc m (N - L₁), taylorFormTerm V x₂ y₂ u u t m L₂ w') -
               (∑ L₂ ∈ Finset.Icc m (N - L₁), taylorFormTerm V x₂ y₂ s u t m L₂ w'))| ≤
          3 * ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
            ω ^ (γ / p) := fun L₁ hL₁ ↦ by
        rw [Finset.mem_Icc] at hL₁
        set R := N - L₁ - m
        have hmR : m + R = N - L₁ := by omega
        have hRN : R ≤ N := by omega
        have hVcd : ∀ (i : Fin m) (β : Fin d), ContDiff ℝ R (vfMat V (w' i) β) := fun i β ↦ by
          have hv := (isLipGamma_vfMat hV (w' i) β).2.2.1
          rw [hord] at hv
          exact hv.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hRN))
        rw [← hmR, taylorFormTerm_base_shift_eq V hx₁ hy₁ w' hVcd s u t,
          taylorFormTerm_base_shift_eq V hx₂ hy₂ w' hVcd s u t]
        let A₁ := taylorFormTerm V x₁ y₁ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩)
        let A₂ := taylorFormTerm V x₂ y₂ s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩)
        let S₁ := ∑ β : Fin m → Fin d, ∑ c ∈ boundedMultiIndices m R,
          ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
            taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
              (R - ∑ i : Fin m, c i) (y₁ s) (y₁ u - y₁ s) *
            (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
            polySigIntegral (augPath x₁ y₁) u m c
              (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t
        let S₂ := ∑ β : Fin m → Fin d, ∑ c ∈ boundedMultiIndices m R,
          ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
            taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
              (R - ∑ i : Fin m, c i) (y₂ s) (y₂ u - y₂ s) *
            (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
            polySigIntegral (augPath x₂ y₂) u m c
              (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t
        have hA₁d : |A₁ - A₂| ≤ termConst d e N M * ((N : ℝ) * Δ + Λ) * ω ^ ((L₁ : ℝ) / p) :=
          abs_taylorFormTerm_sub_le_rpow hV hord hx₁ hy₁ hx₂ hy₂ hΔ hΛ hys hZ₁su hZdsu
            hL₁.1 (by omega) _
        have hA₂ : |A₂| ≤ termConst d e N M * ω ^ ((L₁ : ℝ) / p) :=
          abs_taylorFormTerm_le_rpow hV hord hx₂ hy₂ hZ₂su hL₁.1 (by omega) _
        have hS₁ : |S₁| ≤ termConst d e N M * prodHolderConst N M *
            ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) :=
          abs_shiftSum_le hp hN hV hord hγN hγ1 hx₁ hy₁ hω0 hω1 hZ₁su hZ₁ut hm1 hmN hRN hmR
            hL₁.2 w'
        have hSdiff : |S₁ - S₂| ≤ 2 * termConst d e N M * prodHolderConst N M * (Δ + Λ) *
            ω ^ ((γ - (L₁ : ℝ)) / p) :=
          abs_shiftSum_sub_le hp hN hV hord hγN hγ1 hx₁ hy₁ hx₂ hy₂ hω0 hω1 hΔ hΛ hys
            hZ₁su hZ₁ut hZ₂su hZdsu hZdut hm1 hmN hRN hmR hL₁.2 w'
        have hpow1 : ω ^ ((L₁ : ℝ) / p) * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) ≤ ω ^ (γ / p) :=
          rpow_div_mul_two hω0 hω1 hp0 hθ0
            (by exact_mod_cast show 0 < N + 1 - L₁ by omega)
            (div_le_div_of_nonneg_right (by
              have h1 : (N : ℝ) + 1 ≤ (L₁ : ℝ) + ((N + 1 - L₁ : ℕ) : ℝ) := by
                exact_mod_cast show N + 1 ≤ L₁ + (N + 1 - L₁) by omega
              linarith) hp0.le)
        have hpow2 : ω ^ ((L₁ : ℝ) / p) * ω ^ ((γ - (L₁ : ℝ)) / p) ≤ ω ^ (γ / p) :=
          rpow_div_mul_two hω0 hω1 hp0 hθ0
            (by
              have hLN : (L₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast show L₁ ≤ N by omega
              linarith)
            (div_le_div_of_nonneg_right (by linarith) hp0.le)
        change |A₁ * S₁ - A₂ * S₂| ≤ _
        rw [show A₁ * S₁ - A₂ * S₂ = (A₁ - A₂) * S₁ + A₂ * (S₁ - S₂) by ring]
        have hm1' : |(A₁ - A₂) * S₁| ≤
            ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
              ω ^ (γ / p) := by
          rw [abs_mul]
          calc |A₁ - A₂| * |S₁|
              ≤ (termConst d e N M * ((N : ℝ) * Δ + Λ) * ω ^ ((L₁ : ℝ) / p)) *
                  (termConst d e N M * prodHolderConst N M *
                    ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) :=
                mul_le_mul hA₁d hS₁ (abs_nonneg _) (by positivity)
            _ = termConst d e N M ^ 2 * prodHolderConst N M * ((N : ℝ) * Δ + Λ) *
                  (ω ^ ((L₁ : ℝ) / p) * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) := by ring
            _ ≤ termConst d e N M ^ 2 * prodHolderConst N M * (((N + 1 : ℕ) : ℝ) * (Δ + Λ)) *
                  ω ^ (γ / p) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hNΔΛ (by positivity)) hpow1
                  (by positivity) (by positivity)
            _ = ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
                  ω ^ (γ / p) := by ring
        have hm2' : |A₂ * (S₁ - S₂)| ≤
            2 * ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
              ω ^ (γ / p) := by
          rw [abs_mul]
          calc |A₂| * |S₁ - S₂|
              ≤ (termConst d e N M * ω ^ ((L₁ : ℝ) / p)) *
                  (2 * termConst d e N M * prodHolderConst N M * (Δ + Λ) *
                    ω ^ ((γ - (L₁ : ℝ)) / p)) :=
                mul_le_mul hA₂ hSdiff (abs_nonneg _) (by positivity)
            _ = 2 * 1 * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
                  (ω ^ ((L₁ : ℝ) / p) * ω ^ ((γ - (L₁ : ℝ)) / p)) := by ring
            _ ≤ 2 * ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
                  ω ^ (γ / p) := by
                have hconst : 2 * 1 * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) ≤
                    2 * ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * prodHolderConst N M *
                      (Δ + Λ) := by gcongr
                exact mul_le_mul hconst hpow2 (by positivity) (by positivity)
        exact (abs_add_le _ _).trans (by linarith)
      let BL₁ := 3 * ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
        ω ^ (γ / p)
      have hBL₁ : 0 ≤ BL₁ := by positivity
      calc ∑ L₁ ∈ Finset.Icc j.1 (N - m), _
          ≤ ∑ _L₁ ∈ Finset.Icc j.1 (N - m), BL₁ := Finset.sum_le_sum hL₁_bd
        _ = ((Finset.Icc j.1 (N - m)).card : ℝ) * BL₁ := by simp
        _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * BL₁ := by
            have hc1 : ((Finset.Icc j.1 (N - m)).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast show N - m + 1 - j.1 ≤ N + 1 by omega
            have hc2 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right (hc1.trans hc2) hBL₁
        _ = 3 * ((N + 1 : ℕ) : ℝ) ^ 3 * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
              ω ^ (γ / p) := by dsimp only [BL₁]; ring
    let Bj := 3 * ((N + 1 : ℕ) : ℝ) ^ 3 * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
      ω ^ (γ / p)
    have hBj : 0 ≤ Bj := by positivity
    calc ∑ j : Fin k.1, _
        ≤ ∑ _j : Fin k.1, Bj := Finset.sum_le_sum fun j _ ↦ by
            rw [← Finset.sum_sub_distrib]; exact hj_bd j
      _ = (k.1 : ℝ) * Bj := by simp
      _ ≤ ((N + 1 : ℕ) : ℝ) * Bj := mul_le_mul_of_nonneg_right (by exact_mod_cast k.2.le) hBj
      _ = 3 * ((N + 1 : ℕ) : ℝ) ^ 4 * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
            ω ^ (γ / p) := by dsimp only [Bj]; ring
  refine (abs_add_le _ _).trans ?_
  have h23 : 2 * ((N + 1 : ℕ) : ℝ) ^ 4 * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) ≤
      3 * ((N + 1 : ℕ) : ℝ) ^ 4 * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) := by
    have hnn : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ 4 * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) := by
      positivity
    linarith
  have hcomb :
      3 * ((N + 1 : ℕ) : ℝ) ^ 4 * termConst d e N M ^ 2 * (Δ + Λ) * ω ^ (γ / p) +
      3 * ((N + 1 : ℕ) : ℝ) ^ 4 * termConst d e N M ^ 2 * prodHolderConst N M * (Δ + Λ) *
        ω ^ (γ / p) =
      defectDiffConst d e N M * (Δ + Λ) * ω ^ (γ / p) := by
    rw [defectDiffConst_def]; ring
  linarith

end TwoPathDefectBound

/-! ### Uniform-mesh convergence of `tensorRangeProd (taylorFormApprox ...)` -/

section UniformMeshConvergence
variable {d e : ℕ}

/-- Uniform $m$-step mesh nodes on $[u, v]$: $t_i = u + (i / m)(v - u)$. -/
noncomputable def uniformNodes (u v : ℝ) (m : ℕ) (i : ℕ) : ℝ :=
  u + ((i : ℝ) / (m : ℝ)) * (v - u)

@[simp]
theorem uniformNodes_zero (u v : ℝ) (m : ℕ) : uniformNodes u v m 0 = u := by
  simp [uniformNodes]

theorem uniformNodes_self (u v : ℝ) {m : ℕ} (hm : m ≠ 0) : uniformNodes u v m m = v := by
  unfold uniformNodes
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [div_self hm', one_mul, add_sub_cancel]

theorem uniformNodes_step (u v : ℝ) {m : ℕ} (hm : m ≠ 0) (i : ℕ) :
    uniformNodes u v m (i + 1) - uniformNodes u v m i = (v - u) / (m : ℝ) := by
  unfold uniformNodes
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  push_cast; field_simp; ring

theorem uniformNodes_mono {u v : ℝ} (huv : u ≤ v) (m : ℕ) : Monotone (uniformNodes u v m) := by
  intro i j hij
  unfold uniformNodes
  have h1 : (i : ℝ) / (m : ℝ) ≤ (j : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg m)
  linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr huv)]

theorem uniformNodes_mem_Icc {u v : ℝ} (huv : u ≤ v) {m : ℕ} (hm : m ≠ 0)
    {i : ℕ} (hi : i ≤ m) : uniformNodes u v m i ∈ Set.Icc u v := by
  constructor
  · simpa only [uniformNodes_zero] using uniformNodes_mono huv m (Nat.zero_le i)
  · simpa only [uniformNodes_self u v hm] using uniformNodes_mono huv m hi

/-- Chen's multiplicative identity for `smoothSignature` at arbitrary real endpoints. -/
theorem tensorMul_smoothSignature {n N : ℕ} {z : ℝ → Fin n → ℝ} (hz : ContDiff ℝ 1 z)
    (s u t : ℝ) :
    tensorMul (smoothSignature N z s u) (smoothSignature N z u t) = smoothSignature N z s t := by
  set lo := min s (min u t)
  set hi := max s (max u t)
  have hs : s ∈ Set.Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
  have hu : u ∈ Set.Icc lo hi :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
  have ht : t ∈ Set.Icc lo hi :=
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  exact (isTensorChenMultiplicative_smoothSignature (a := lo) (b := hi) hx_eq).2
    ⟨s, hs⟩ ⟨u, hu⟩ ⟨t, ht⟩
where
  hx_eq := hz

/-- Diagonal smooth signature equals `tensorOne`. -/
theorem smoothSignature_self {n N : ℕ} (z : ℝ → Fin n → ℝ) (s : ℝ) :
    smoothSignature N z s s = tensorOne n N := by
  funext k w
  by_cases hk : k.1 = 0
  · obtain rfl : k = 0 := Fin.ext hk
    simp only [smoothSignature_apply, tensorOne_apply, Fin.val_zero, ↓reduceIte]
    rfl
  · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have h1 : smoothSignatureLevel z k.1 s s w = 0 := by
      revert w; rw [hk']; intro w; exact smoothSignatureLevel_self_succ z k' s w
    simp [smoothSignature_apply, h1, tensorOne_apply, hk]

/-- Exact Chen telescoping of `tensorRangeProd (smoothSignature N z)` along any node sequence. -/
theorem tensorRangeProd_smoothSignature_eq {n N : ℕ} {z : ℝ → Fin n → ℝ} (hz : ContDiff ℝ 1 z)
    (y : ℕ → ℝ) :
    ∀ m : ℕ, tensorRangeProd (smoothSignature N z) y m = smoothSignature N z (y 0) (y m)
  | 0 => by rw [tensorRangeProd_zero, smoothSignature_self]
  | m + 1 => by
      rw [tensorRangeProd_succ, tensorRangeProd_smoothSignature_eq hz y m,
        tensorMul_smoothSignature hz]

/-- Uniform bound on `tensorRangeProd B y r` when every step increment has norm $\le \eta$. -/
theorem norm_tensorRangeProd_step_le {n N : ℕ} {B : ℝ → ℝ → TruncatedTensor n N}
    (hB0 : ∀ s t, B s t 0 = fun _ ↦ 1) (y : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∀ (r : ℕ), (∀ i < r, ∀ k : Fin (N + 1), 1 ≤ k.1 → ‖B (y i) (y (i + 1)) k‖ ≤ η) →
      ∀ k : Fin (N + 1), ‖tensorRangeProd B y r k‖ ≤ (1 + (N : ℝ) * η) ^ r
  | 0, _, k => by
      rw [tensorRangeProd_zero, pow_zero]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun w ↦ ?_
      simp only [tensorOne_apply]; split_ifs <;> simp
  | r + 1, hstep, k => by
      rw [tensorRangeProd_succ]
      have hih := norm_tensorRangeProd_step_le hB0 y hη r
        (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi))
      have hbase_nn : 0 ≤ (1 + (N : ℝ) * η) ^ r := by positivity
      refine (norm_tensorMul_apply_le _ _ k).trans ?_
      rw [Fin.sum_univ_castSucc]
      have hlast : ‖tensorRangeProd B y r ⟨(Fin.last k.1).1, by omega⟩‖ *
            ‖B (y r) (y (r + 1)) ⟨k.1 - (Fin.last k.1).1, by omega⟩‖ ≤
          (1 + (N : ℝ) * η) ^ r := by
        have hfin_k : (⟨(Fin.last k.1).1, by omega⟩ : Fin (N + 1)) = k := Fin.ext rfl
        have hfin_0 : (⟨k.1 - (Fin.last k.1).1, by omega⟩ : Fin (N + 1)) = 0 :=
          Fin.ext (by simp)
        rw [hfin_k, hfin_0, hB0]
        have h1 : ‖(fun _ : Fin 0 → Fin n ↦ (1 : ℝ))‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
        exact (mul_le_mul (hih k) h1 (norm_nonneg _) hbase_nn).trans_eq (mul_one _)
      have hrest : ∑ j : Fin k.1,
            ‖tensorRangeProd B y r ⟨j.1, by omega⟩‖ *
              ‖B (y r) (y (r + 1)) ⟨k.1 - j.1, by omega⟩‖ ≤
          (N : ℝ) * η * (1 + (N : ℝ) * η) ^ r := by
        calc ∑ j : Fin k.1,
              ‖tensorRangeProd B y r ⟨j.1, by omega⟩‖ *
                ‖B (y r) (y (r + 1)) ⟨k.1 - j.1, by omega⟩‖
            ≤ ∑ _j : Fin k.1, (1 + (N : ℝ) * η) ^ r * η :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul (hih ⟨j.1, by omega⟩)
                  (hstep r (Nat.lt_succ_self r) ⟨k.1 - j.1, by omega⟩
                    (by dsimp; have := j.2; omega))
                  (norm_nonneg _) hbase_nn
          _ = (k.1 : ℝ) * ((1 + (N : ℝ) * η) ^ r * η) := by simp
          _ ≤ (N : ℝ) * ((1 + (N : ℝ) * η) ^ r * η) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp k.2) (by positivity)
          _ = (N : ℝ) * η * (1 + (N : ℝ) * η) ^ r := by ring
      calc (∑ j : Fin k.1, _) + _
          ≤ (N : ℝ) * η * (1 + (N : ℝ) * η) ^ r + (1 + (N : ℝ) * η) ^ r :=
            add_le_add hrest hlast
        _ = (1 + (N : ℝ) * η) ^ (r + 1) := by rw [pow_succ]; ring

/-- Triple tensor product norm bound when the middle factor vanishes at level $0$. -/
private lemma norm_triple_mul_le {n N : ℕ} {U E W : TruncatedTensor n N} {BU BE BW : ℝ}
    (hBU : 0 ≤ BU) (hBE : 0 ≤ BE) (hBW : 0 ≤ BW)
    (hU : ∀ k, ‖U k‖ ≤ BU) (hE0 : E 0 = 0) (hE : ∀ k : Fin (N + 1), 1 ≤ k.1 → ‖E k‖ ≤ BE)
    (hW : ∀ k, ‖W k‖ ≤ BW) (k : Fin (N + 1)) :
    ‖tensorMul (tensorMul U E) W k‖ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * BU * BE * BW := by
  have hE_all : ∀ j : Fin (N + 1), ‖E j‖ ≤ BE := fun j ↦ by
    by_cases hj : 1 ≤ j.1
    · exact hE j hj
    · obtain rfl : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hE0, norm_zero]; exact hBE
  have hUE : ∀ j : Fin (N + 1), ‖tensorMul U E j‖ ≤ ((N + 1 : ℕ) : ℝ) * BU * BE := fun j ↦ by
    refine (norm_tensorMul_apply_le U E j).trans ?_
    calc ∑ i : Fin (j.1 + 1), ‖U ⟨i.1, by omega⟩‖ * ‖E ⟨j.1 - i.1, by omega⟩‖
        ≤ ∑ _i : Fin (j.1 + 1), BU * BE :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hU _) (hE_all _) (norm_nonneg _) hBU
      _ = ((j.1 + 1 : ℕ) : ℝ) * (BU * BE) := by simp
      _ ≤ ((N + 1 : ℕ) : ℝ) * (BU * BE) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast j.2) (mul_nonneg hBU hBE)
      _ = ((N + 1 : ℕ) : ℝ) * BU * BE := by ring
  refine (norm_tensorMul_apply_le (tensorMul U E) W k).trans ?_
  calc ∑ j : Fin (k.1 + 1), ‖tensorMul U E ⟨j.1, by omega⟩‖ * ‖W ⟨k.1 - j.1, by omega⟩‖
      ≤ ∑ _j : Fin (k.1 + 1), (((N + 1 : ℕ) : ℝ) * BU * BE) * BW :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hUE _) (hW _) (norm_nonneg _) (by positivity)
    _ = ((k.1 + 1 : ℕ) : ℝ) * ((((N + 1 : ℕ) : ℝ) * BU * BE) * BW) := by simp
    _ ≤ ((N + 1 : ℕ) : ℝ) * ((((N + 1 : ℕ) : ℝ) * BU * BE) * BW) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast k.2) (by positivity)
    _ = ((N + 1 : ℕ) : ℝ) ^ 2 * BU * BE * BW := by ring

/-- One-step consistency: along a $C^1$ classical RDE solution on $[a, b]$, `taylorFormApprox`
matches `smoothSignature N (augPath x y)` up to $O((t - s)^2)$ at every level $k \le N$. -/
theorem norm_smoothSignature_sub_taylorFormApprox_le_sq
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {γ M a b : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hode : ∀ r ∈ Set.Icc a b, deriv y r = V (y r) (deriv x r)) :
    ∃ C_step C_sq : ℝ, 0 ≤ C_step ∧ 0 ≤ C_sq ∧
      (∀ s t, a ≤ s → s ≤ t → t ≤ b → ∀ k : Fin (N + 1), 1 ≤ k.1 →
        ‖smoothSignature N (augPath x y) s t k‖ ≤ C_step * (t - s) ∧
        ‖taylorFormApprox V x y N s t k‖ ≤ C_step * (t - s)) ∧
      (∀ s t, a ≤ s → s ≤ t → t ≤ b → ∀ k : Fin (N + 1),
        ‖smoothSignature N (augPath x y) s t k - taylorFormApprox V x y N s t k‖ ≤
          C_sq * (t - s) ^ 2) := by
  obtain ⟨Dx, hDx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx.continuous_deriv le_rfl).continuousOn (s := Set.Icc a b)
  obtain ⟨Dy, hDy⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy.continuous_deriv le_rfl).continuousOn (s := Set.Icc a b)
  set D := max 1 (max Dx Dy)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hDx_bd : ∀ r ∈ Set.Icc a b, ‖deriv x r‖ ≤ D := fun r hr ↦
    (hDx r hr).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hDy_bd : ∀ r ∈ Set.Icc a b, ‖deriv y r‖ ≤ D := fun r hr ↦
    (hDy r hr).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDz_bd : ∀ r ∈ Set.Icc a b, ‖deriv (augPath x y) r‖ ≤ D := fun r hr ↦ by
    refine (pi_norm_le_iff_of_nonneg hD0).mpr fun α ↦ ?_
    have hda : DifferentiableAt ℝ (augPath x y) r :=
      (contDiff_augPath hx hy).differentiable one_ne_zero r
    have hdx : DifferentiableAt ℝ x r := hx.differentiable one_ne_zero r
    have hdy : DifferentiableAt ℝ y r := hy.differentiable one_ne_zero r
    by_cases hα : α.1 < d
    · have h1 : HasDerivAt (fun t ↦ augPath x y t α) (deriv x r ⟨α.1, hα⟩) r := by
        have hfun : (fun t ↦ augPath x y t α) = fun t ↦ x t ⟨α.1, hα⟩ :=
          funext fun t ↦ augPath_apply_lt x y t hα
        rw [hfun]
        exact hasDerivAt_coord_of_contDiff hx ⟨α.1, hα⟩ r
      have h2 := hasDerivAt_coord_of_contDiff (contDiff_augPath hx hy) α r
      rw [h2.unique h1]
      exact (norm_le_pi_norm (deriv x r) ⟨α.1, hα⟩).trans (hDx_bd r hr)
    · have h1 : HasDerivAt (fun t ↦ augPath x y t α) (deriv y r ⟨α.1 - d, by omega⟩) r := by
        have hfun : (fun t ↦ augPath x y t α) = fun t ↦ y t ⟨α.1 - d, by omega⟩ :=
          funext fun t ↦ augPath_apply_ge x y t hα
        rw [hfun]
        exact hasDerivAt_coord_of_contDiff hy ⟨α.1 - d, by omega⟩ r
      have h2 := hasDerivAt_coord_of_contDiff (contDiff_augPath hx hy) α r
      rw [h2.unique h1]
      exact (norm_le_pi_norm (deriv y r) ⟨α.1 - d, by omega⟩).trans (hDy_bd r hr)
  set B := max 1 (b - a)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  set M' := max 1 M
  have hM'1 : 1 ≤ M' := le_max_left _ _
  have hM'0 : 0 ≤ M' := zero_le_one.trans hM'1
  have htc0 := termConst_nonneg d e N M
  have hsig_le : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b → ∀ (L : ℕ) (hLN : L ≤ N),
      ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ ≤
        D ^ N * (t - s) ^ L := fun {s t} hs hst ht L hLN ↦ by
    have h1 := norm_smoothSignature_le_of_deriv_le (contDiff_augPath hx hy) hD0 hDz_bd L hs hst ht
    exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 hLN)
      (pow_nonneg (sub_nonneg.mpr hst) L))
  have hpow_le_one : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b → ∀ {L : ℕ}, 1 ≤ L → L ≤ N →
      (t - s) ^ L ≤ B ^ N * (t - s) := fun {s t} hs hst ht {L} hL1 hLN ↦ by
    have hdt0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hdtB : t - s ≤ B := (show t - s ≤ b - a by linarith).trans (le_max_right 1 (b - a))
    calc (t - s) ^ L = (t - s) ^ (L - 1) * (t - s) := by
          rw [← pow_succ, Nat.sub_add_cancel hL1]
      _ ≤ B ^ (L - 1) * (t - s) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdt0 hdtB (L - 1)) hdt0
      _ ≤ B ^ N * (t - s) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by omega)) hdt0
  have hpow_le_two : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b → ∀ {L : ℕ}, 2 ≤ L → L ≤ N →
      (t - s) ^ L ≤ B ^ N * (t - s) ^ 2 := fun {s t} hs hst ht {L} hL2 hLN ↦ by
    have hdt0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hdtB : t - s ≤ B := (show t - s ≤ b - a by linarith).trans (le_max_right 1 (b - a))
    calc (t - s) ^ L = (t - s) ^ (L - 2) * (t - s) ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hL2]
      _ ≤ B ^ (L - 2) * (t - s) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdt0 hdtB (L - 2)) (sq_nonneg _)
      _ ≤ B ^ N * (t - s) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by omega)) (sq_nonneg _)
  set C_step := ((N + 1 : ℕ) : ℝ) * termConst d e N M * D ^ N * B ^ N
  set C_sq := (d : ℝ) * M' * D ^ 2 +
    (1 + ((N + 1 : ℕ) : ℝ) * termConst d e N M) * D ^ N * B ^ N
  refine ⟨C_step, C_sq, by positivity, by positivity, ?_, ?_⟩
  · intro s t hs hst ht k hk
    have hdt0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hkN : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
    have h1 : ‖smoothSignature N (augPath x y) s t k‖ ≤ D ^ N * B ^ N * (t - s) := by
      calc ‖smoothSignature N (augPath x y) s t k‖
          ≤ D ^ N * (t - s) ^ k.1 := hsig_le hs hst ht k.1 hkN
        _ ≤ D ^ N * (B ^ N * (t - s)) :=
            mul_le_mul_of_nonneg_left (hpow_le_one hs hst ht hk hkN) (by positivity)
        _ = D ^ N * B ^ N * (t - s) := by ring
    have h2 : ‖taylorFormApprox V x y N s t k‖ ≤ C_step * (t - s) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
      rw [Real.norm_eq_abs, taylorFormApprox_def]
      dsimp only
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ L ∈ Finset.Icc k.1 N,
          |taylorFormTerm V x y s s t k.1 L w| ≤ termConst d e N M * D ^ N * B ^ N * (t - s) :=
        fun L hL ↦ by
          rw [Finset.mem_Icc] at hL
          have ha1 := abs_taylorFormTerm_le hV hord hx hy s t hL.1 hL.2 w
          have ha2 := hsig_le hs hst ht L hL.2
          have ha3 := hpow_le_one hs hst ht (by omega) hL.2
          calc |taylorFormTerm V x y s s t k.1 L w|
              ≤ termConst d e N M * (D ^ N * (t - s) ^ L) :=
                ha1.trans (mul_le_mul_of_nonneg_left ha2 htc0)
            _ ≤ termConst d e N M * (D ^ N * (B ^ N * (t - s))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha3 (by positivity)) htc0
            _ = termConst d e N M * D ^ N * B ^ N * (t - s) := by ring
      let BT := termConst d e N M * D ^ N * B ^ N * (t - s)
      have hBT0 : 0 ≤ BT := by positivity
      calc ∑ L ∈ Finset.Icc k.1 N, |taylorFormTerm V x y s s t k.1 L w|
          ≤ ∑ _L ∈ Finset.Icc k.1 N, BT := Finset.sum_le_sum hterm
        _ = ((Finset.Icc k.1 N).card : ℝ) * BT := by simp
        _ ≤ ((N + 1 : ℕ) : ℝ) * BT := by
            have hc : ((Finset.Icc k.1 N).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast Nat.sub_le (N + 1) k.1
            exact mul_le_mul_of_nonneg_right hc hBT0
        _ = C_step * (t - s) := by dsimp only [BT, C_step]; ring
    refine ⟨h1.trans ?_, h2⟩
    have hc1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * termConst d e N M :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos N) (one_le_termConst d e N M)
    dsimp only [C_step]
    calc D ^ N * B ^ N * (t - s)
        = 1 * (D ^ N * B ^ N * (t - s)) := by ring
      _ ≤ (((N + 1 : ℕ) : ℝ) * termConst d e N M) * (D ^ N * B ^ N * (t - s)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = ((N + 1 : ℕ) : ℝ) * termConst d e N M * D ^ N * B ^ N * (t - s) := by ring
  · intro s t hs hst ht k
    have hdt0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hkN : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
    by_cases hk0 : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      have h0 : smoothSignature N (augPath x y) s t 0 - taylorFormApprox V x y N s t 0 = 0 := by
        rw [taylorFormApprox_zero]
        funext w
        change smoothSignature N (augPath x y) s t 0 w - 1 = 0
        simp only [smoothSignature_apply]
        exact sub_self 1
      rw [h0, norm_zero]; positivity
    · by_cases hk1 : k.1 = 1
      · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
        rw [Pi.sub_apply, Real.norm_eq_abs, smoothSignature_apply, taylorFormApprox_def]
        dsimp only
        have hsplit : Finset.Icc k.1 N = insert k.1 (Finset.Icc 2 N) := by
          ext L; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp; omega)]
        rw [show smoothSignatureLevel (augPath x y) k.1 s t w -
              (taylorFormTerm V x y s s t k.1 k.1 w +
                ∑ L ∈ Finset.Icc 2 N, taylorFormTerm V x y s s t k.1 L w) =
            (smoothSignatureLevel (augPath x y) k.1 s t w -
              taylorFormTerm V x y s s t k.1 k.1 w) -
            ∑ L ∈ Finset.Icc 2 N, taylorFormTerm V x y s s t k.1 L w by ring]
        have hdiag_diff : |smoothSignatureLevel (augPath x y) k.1 s t w -
              taylorFormTerm V x y s s t k.1 k.1 w| ≤
            (d : ℝ) * M' * D ^ 2 * (t - s) ^ 2 := by
          revert w; rw [hk1]; intro w
          rw [smoothSignatureLevel_succ, taylorFormTerm_diag_eq V hx hy s s t 1 w]
          simp only [smoothSignatureLevel_zero, one_mul, Fin.last_zero, Fin.prod_univ_one]
          have h1 : ∫ r in s..t, deriv (augPath x y) r (w 0) =
              ∫ r in s..t, ∑ β : Fin d, vfMat V (w 0) β (y r) * deriv x r β := by
            refine intervalIntegral.integral_congr fun r hr ↦ ?_
            rw [Set.uIcc_of_le hst] at hr
            exact deriv_augPath hx hy (hode r ⟨hs.trans hr.1, hr.2.trans ht⟩) (w 0)
          have h2 : ∑ β : Fin 1 → Fin d,
                vfMat V (w 0) (β 0) (y s) * smoothSignatureLevel x 1 s t β =
              ∫ r in s..t, ∑ β : Fin d, vfMat V (w 0) β (y s) * deriv x r β := by
            have hbi : ∑ β : Fin 1 → Fin d,
                  vfMat V (w 0) (β 0) (y s) * smoothSignatureLevel x 1 s t β =
                ∑ β : Fin d, vfMat V (w 0) β (y s) *
                  smoothSignatureLevel x 1 s t (fun _ ↦ β) := by
              refine Finset.sum_equiv (Equiv.funUnique (Fin 1) (Fin d))
                (by simp) fun β _ ↦ ?_
              congr 2; funext i; fin_cases i; rfl
            rw [hbi]
            have hint : ∀ β : Fin d, IntervalIntegrable
                (fun r ↦ vfMat V (w 0) β (y s) * deriv x r β) volume s t := fun β ↦
              (continuous_const.mul
                ((continuous_apply β).comp (hx.continuous_deriv le_rfl))).intervalIntegrable s t
            rw [intervalIntegral.integral_finsetSum (fun β _ ↦ hint β)]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [smoothSignatureLevel_succ]
            simp only [smoothSignatureLevel_zero, one_mul]
            rw [intervalIntegral.integral_const_mul]
          rw [h1, h2]
          have hint1 : IntervalIntegrable
              (fun r ↦ ∑ β : Fin d, vfMat V (w 0) β (y r) * deriv x r β) volume s t := by
            rw [show (fun r ↦ ∑ β : Fin d, vfMat V (w 0) β (y r) * deriv x r β) =
                ∑ β : Fin d, (fun r ↦ vfMat V (w 0) β (y r) * deriv x r β) by
              funext r; simp]
            refine IntervalIntegrable.sum Finset.univ fun β _ ↦ ?_
            have hv := isLipGamma_vfMat hV (w 0) β
            have hvc : Continuous (vfMat V (w 0) β) := by
              have hcd := hv.2.2.1
              rw [hord] at hcd
              exact (hcd.of_le (WithTop.coe_le_coe.mpr
                (ENat.natCast_le_natCast.mpr (Nat.zero_le N)))).continuous
            exact ((hvc.comp hy.continuous).mul
              ((continuous_apply β).comp (hx.continuous_deriv le_rfl))).intervalIntegrable s t
          have hint2 : IntervalIntegrable
              (fun r ↦ ∑ β : Fin d, vfMat V (w 0) β (y s) * deriv x r β) volume s t := by
            rw [show (fun r ↦ ∑ β : Fin d, vfMat V (w 0) β (y s) * deriv x r β) =
                ∑ β : Fin d, (fun r ↦ vfMat V (w 0) β (y s) * deriv x r β) by
              funext r; simp]
            exact IntervalIntegrable.sum Finset.univ fun β _ ↦
              (continuous_const.mul
                ((continuous_apply β).comp (hx.continuous_deriv le_rfl))).intervalIntegrable s t
          rw [← intervalIntegral.integral_sub hint1 hint2, ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := (d : ℝ) * M' * D ^ 2 * (t - s)) fun r hr ↦ ?_).trans_eq ?_
          · rw [Set.uIoc_of_le hst] at hr
            rw [← Finset.sum_sub_distrib, Real.norm_eq_abs]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hyrs : ‖y r - y s‖ ≤ D * (t - s) := by
              have hsigy := norm_smoothSignature_le_of_deriv_le hy hD0 hDy_bd 1
                hs hr.1.le (hr.2.trans ht)
              refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
              rw [Pi.sub_apply, Real.norm_eq_abs, ← smoothSignatureLevel_one hy s r (fun _ ↦ i)]
              have hle := (norm_le_pi_norm (smoothSignatureLevel y 1 s r) (fun _ ↦ i)).trans hsigy
              simp only [pow_one, Real.norm_eq_abs] at hle
              exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hD0)
            have hβ_bd : ∀ β : Fin d,
                |vfMat V (w 0) β (y r) * deriv x r β - vfMat V (w 0) β (y s) * deriv x r β| ≤
                  M' * D ^ 2 * (t - s) := fun β ↦ by
              rw [← sub_mul, abs_mul]
              have hv := isLipGamma_vfMat hV (w 0) β
              have hcd1 : ContDiff ℝ (1 + 0 : ℕ) (vfMat V (w 0) β) := by
                have hcd := hv.2.2.1; rw [hord] at hcd
                exact hcd.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hN))
              have hbd1 : ∀ z, ‖iteratedFDeriv ℝ (1 + 0) (vfMat V (w 0) β) z‖ ≤ M' := fun z ↦
                hv.2.2.2.1 1 (by rw [hord]; exact hN) z
              have hlip := abs_partialDeriv_sub_le hM'0 hcd1 hbd1 Fin.elim0 (y r) (y s)
              rw [partialDeriv_zero, partialDeriv_zero] at hlip
              have hdxr : |deriv x r β| ≤ D := by
                simpa only [Real.norm_eq_abs] using
                  (norm_le_pi_norm (deriv x r) β).trans
                    (hDx_bd r ⟨hs.trans hr.1.le, hr.2.trans ht⟩)
              calc |vfMat V (w 0) β (y r) - vfMat V (w 0) β (y s)| * |deriv x r β|
                  ≤ (M' * (D * (t - s))) * D :=
                    mul_le_mul (hlip.trans (mul_le_mul_of_nonneg_left hyrs hM'0)) hdxr
                      (abs_nonneg _) (by positivity)
                _ = M' * D ^ 2 * (t - s) := by ring
            calc ∑ β : Fin d, _
                ≤ ∑ _β : Fin d, M' * D ^ 2 * (t - s) := Finset.sum_le_sum fun β _ ↦ hβ_bd β
              _ = (d : ℝ) * M' * D ^ 2 * (t - s) := by simp [mul_assoc]
          · rw [abs_of_nonneg hdt0]; ring
        have htail_hi : |∑ L ∈ Finset.Icc 2 N, taylorFormTerm V x y s s t k.1 L w| ≤
            ((N + 1 : ℕ) : ℝ) * termConst d e N M * D ^ N * B ^ N * (t - s) ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ L ∈ Finset.Icc 2 N,
              |taylorFormTerm V x y s s t k.1 L w| ≤
                termConst d e N M * D ^ N * B ^ N * (t - s) ^ 2 := fun L hL ↦ by
            rw [Finset.mem_Icc] at hL
            have ha1 := abs_taylorFormTerm_le hV hord hx hy s t (by omega) hL.2 w
            have ha2 := hsig_le hs hst ht L hL.2
            have ha3 := hpow_le_two hs hst ht hL.1 hL.2
            calc |taylorFormTerm V x y s s t k.1 L w|
                ≤ termConst d e N M * (D ^ N * (t - s) ^ L) :=
                  ha1.trans (mul_le_mul_of_nonneg_left ha2 htc0)
              _ ≤ termConst d e N M * (D ^ N * (B ^ N * (t - s) ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha3 (by positivity)) htc0
              _ = termConst d e N M * D ^ N * B ^ N * (t - s) ^ 2 := by ring
          let BT := termConst d e N M * D ^ N * B ^ N * (t - s) ^ 2
          have hBT0 : 0 ≤ BT := by positivity
          calc ∑ L ∈ Finset.Icc 2 N, _
              ≤ ∑ _L ∈ Finset.Icc 2 N, BT := Finset.sum_le_sum hterm
            _ = ((Finset.Icc 2 N).card : ℝ) * BT := by simp
            _ ≤ ((N + 1 : ℕ) : ℝ) * BT := by
                have hc : ((Finset.Icc 2 N).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
                  rw [Nat.card_Icc]; exact_mod_cast Nat.sub_le (N + 1) 2
                exact mul_le_mul_of_nonneg_right hc hBT0
            _ = ((N + 1 : ℕ) : ℝ) * termConst d e N M * D ^ N * B ^ N * (t - s) ^ 2 := by
                dsimp only [BT]; ring
        refine (abs_sub _ _).trans ?_
        have hnn : 0 ≤ D ^ N * B ^ N * (t - s) ^ 2 := by positivity
        dsimp only [C_sq]; linarith
      · have hk2 : 2 ≤ k.1 := by omega
        have hsig2 : ‖smoothSignature N (augPath x y) s t k‖ ≤ D ^ N * B ^ N * (t - s) ^ 2 := by
          calc ‖smoothSignature N (augPath x y) s t k‖
              ≤ D ^ N * (t - s) ^ k.1 := hsig_le hs hst ht k.1 hkN
            _ ≤ D ^ N * (B ^ N * (t - s) ^ 2) :=
                mul_le_mul_of_nonneg_left (hpow_le_two hs hst ht hk2 hkN) (by positivity)
            _ = D ^ N * B ^ N * (t - s) ^ 2 := by ring
        have happrox2 : ‖taylorFormApprox V x y N s t k‖ ≤
            ((N + 1 : ℕ) : ℝ) * termConst d e N M * D ^ N * B ^ N * (t - s) ^ 2 := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
          rw [Real.norm_eq_abs, taylorFormApprox_def]
          dsimp only
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ L ∈ Finset.Icc k.1 N,
              |taylorFormTerm V x y s s t k.1 L w| ≤
                termConst d e N M * D ^ N * B ^ N * (t - s) ^ 2 := fun L hL ↦ by
            rw [Finset.mem_Icc] at hL
            have ha1 := abs_taylorFormTerm_le hV hord hx hy s t hL.1 hL.2 w
            have ha2 := hsig_le hs hst ht L hL.2
            have ha3 := hpow_le_two hs hst ht (by omega) hL.2
            calc |taylorFormTerm V x y s s t k.1 L w|
                ≤ termConst d e N M * (D ^ N * (t - s) ^ L) :=
                  ha1.trans (mul_le_mul_of_nonneg_left ha2 htc0)
              _ ≤ termConst d e N M * (D ^ N * (B ^ N * (t - s) ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha3 (by positivity)) htc0
              _ = termConst d e N M * D ^ N * B ^ N * (t - s) ^ 2 := by ring
          let BT := termConst d e N M * D ^ N * B ^ N * (t - s) ^ 2
          have hBT0 : 0 ≤ BT := by positivity
          calc ∑ L ∈ Finset.Icc k.1 N, _
              ≤ ∑ _L ∈ Finset.Icc k.1 N, BT := Finset.sum_le_sum hterm
            _ = ((Finset.Icc k.1 N).card : ℝ) * BT := by simp
            _ ≤ ((N + 1 : ℕ) : ℝ) * BT := by
                have hc : ((Finset.Icc k.1 N).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
                  rw [Nat.card_Icc]; exact_mod_cast Nat.sub_le (N + 1) k.1
                exact mul_le_mul_of_nonneg_right hc hBT0
            _ = ((N + 1 : ℕ) : ℝ) * termConst d e N M * D ^ N * B ^ N * (t - s) ^ 2 := by
                dsimp only [BT]; ring
        refine (norm_sub_le _ _).trans ?_
        have hnn : 0 ≤ (d : ℝ) * M' * D ^ 2 * (t - s) ^ 2 := by positivity
        dsimp only [C_sq]; linarith

/-- **Uniform-mesh convergence**: along any $C^1$ classical RDE solution on $[a, b]$, the iterated
tensor products of `taylorFormApprox` along uniform $m$-step meshes on $[u, v] \subseteq [a, b]$
converge to `smoothSignature N (augPath x y) u v` as $m \to \infty$. -/
theorem tendsto_tensorRangeProd_taylorFormApprox
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {γ M a b : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hode : ∀ r ∈ Set.Icc a b, deriv y r = V (y r) (deriv x r))
    {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) (k : Fin (N + 1)) :
    Tendsto
      (fun m : ℕ ↦ tensorRangeProd (taylorFormApprox V x y N) (uniformNodes u v m) m k)
      atTop (𝓝 (smoothSignature N (augPath x y) u v k)) := by
  obtain ⟨C_step, C_sq, hCs0, hCsq0, hstep, hsq⟩ :=
    norm_smoothSignature_sub_taylorFormApprox_le_sq hN hV hord hx hy hode
  set B_exp := Real.exp ((N : ℝ) * C_step * (v - u))
  have hBexp0 : 0 ≤ B_exp := (Real.exp_pos _).le
  set K_tot := ((N + 1 : ℕ) : ℝ) ^ 2 * B_exp ^ 2 * C_sq * (v - u) ^ 2
  have hKtot0 : 0 ≤ K_tot := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K_tot / ε)
  refine ⟨max 1 M₀, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 M₀).trans hm
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hM₀_le : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right 1 M₀).trans hm
  let nodes := uniformNodes u v m
  have hnodes_mem : ∀ i ≤ m, nodes i ∈ Set.Icc a b := fun i hi ↦ by
    have hmem := uniformNodes_mem_Icc huv hm0 hi
    exact ⟨hu.trans hmem.1, hmem.2.trans hv⟩
  have hnodes_le : ∀ i < m, nodes i ≤ nodes (i + 1) := fun i _ ↦
    uniformNodes_mono huv m (Nat.le_succ i)
  have hnodes_step : ∀ i, nodes (i + 1) - nodes i = (v - u) / (m : ℝ) :=
    uniformNodes_step u v hm0
  have hS_eq : smoothSignature N (augPath x y) u v =
      tensorRangeProd (smoothSignature N (augPath x y)) nodes m := by
    rw [tensorRangeProd_smoothSignature_eq (contDiff_augPath hx hy) nodes m]
    simp only [nodes, uniformNodes_zero, uniformNodes_self u v hm0]
  have hexp_bd : ∀ {r : ℕ}, r ≤ m →
      (1 + (N : ℝ) * (C_step * ((v - u) / (m : ℝ)))) ^ r ≤ B_exp := fun {r} hr ↦ by
    set η := (N : ℝ) * (C_step * ((v - u) / (m : ℝ)))
    have hx0 : 0 ≤ η :=
      mul_nonneg (Nat.cast_nonneg N) (mul_nonneg hCs0 (div_nonneg (sub_nonneg.mpr huv) hm_pos.le))
    have h1exp : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
    calc (1 + η) ^ r
        ≤ (Real.exp η) ^ r := pow_le_pow_left₀ (by linarith) h1exp r
      _ = Real.exp ((r : ℝ) * η) := (Real.exp_nat_mul η r).symm
      _ ≤ Real.exp ((m : ℝ) * η) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hx0)
      _ = B_exp := by
          dsimp only [B_exp, η]; congr 1; field_simp
  have hA_bd : ∀ (r : ℕ), r ≤ m → ∀ l : Fin (N + 1),
      ‖tensorRangeProd (smoothSignature N (augPath x y)) nodes r l‖ ≤ B_exp := fun r hr l ↦ by
    have h1 := norm_tensorRangeProd_step_le (fun _ _ ↦ funext fun _ ↦ rfl) nodes
      (mul_nonneg hCs0 (div_nonneg (sub_nonneg.mpr huv) hm_pos.le)) r (fun i hi j hj ↦ by
        have hst := (hstep (nodes i) (nodes (i + 1)) (hnodes_mem i (by omega)).1
          (hnodes_le i (by omega)) (hnodes_mem (i + 1) (by omega)).2 j hj).1
        rwa [hnodes_step i] at hst) l
    exact h1.trans (hexp_bd hr)
  have hB_bd : ∀ (i0 r : ℕ), i0 + r ≤ m → ∀ l : Fin (N + 1),
      ‖tensorRangeProd (taylorFormApprox V x y N) (fun j ↦ nodes (i0 + j)) r l‖ ≤ B_exp :=
    fun i0 r hr l ↦ by
      have h1 := norm_tensorRangeProd_step_le (taylorFormApprox_zero V x y N)
        (fun j ↦ nodes (i0 + j))
        (mul_nonneg hCs0 (div_nonneg (sub_nonneg.mpr huv) hm_pos.le)) r (fun j hj j' hj' ↦ by
          have hst := (hstep (nodes (i0 + j)) (nodes (i0 + j + 1))
            (hnodes_mem (i0 + j) (by omega)).1 (hnodes_le (i0 + j) (by omega))
            (hnodes_mem (i0 + j + 1) (by omega)).2 j' hj').2
          rw [show i0 + (j + 1) = i0 + j + 1 by omega]
          rwa [hnodes_step (i0 + j)] at hst) l
      exact h1.trans (hexp_bd (by omega))
  rw [dist_comm, dist_eq_norm, hS_eq]
  change ‖(tensorRangeProd (smoothSignature N (augPath x y)) nodes m -
      tensorRangeProd (taylorFormApprox V x y N) nodes m) k‖ < ε
  rw [tensorRangeProd_sub_eq_sum]
  have hsum_apply :
      (∑ i : Fin m,
        tensorMul (tensorMul (tensorRangeProd (smoothSignature N (augPath x y)) nodes i.1)
          (smoothSignature N (augPath x y) (nodes i.1) (nodes (i.1 + 1)) -
            taylorFormApprox V x y N (nodes i.1) (nodes (i.1 + 1))))
          (tensorRangeProd (taylorFormApprox V x y N) (fun r ↦ nodes (i.1 + 1 + r))
            (m - 1 - i.1))) k =
      ∑ i : Fin m,
        tensorMul (tensorMul (tensorRangeProd (smoothSignature N (augPath x y)) nodes i.1)
          (smoothSignature N (augPath x y) (nodes i.1) (nodes (i.1 + 1)) -
            taylorFormApprox V x y N (nodes i.1) (nodes (i.1 + 1))))
          (tensorRangeProd (taylorFormApprox V x y N) (fun r ↦ nodes (i.1 + 1 + r))
            (m - 1 - i.1)) k := by
    simp only [Finset.sum_apply]
  rw [hsum_apply]
  have hterm_bd : ∀ i : Fin m,
      ‖tensorMul (tensorMul (tensorRangeProd (smoothSignature N (augPath x y)) nodes i.1)
        (smoothSignature N (augPath x y) (nodes i.1) (nodes (i.1 + 1)) -
          taylorFormApprox V x y N (nodes i.1) (nodes (i.1 + 1))))
        (tensorRangeProd (taylorFormApprox V x y N) (fun r ↦ nodes (i.1 + 1 + r))
          (m - 1 - i.1)) k‖ ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 * B_exp * (C_sq * ((v - u) / (m : ℝ)) ^ 2) * B_exp := fun i ↦ by
    have hE0 : (smoothSignature N (augPath x y) (nodes i.1) (nodes (i.1 + 1)) -
        taylorFormApprox V x y N (nodes i.1) (nodes (i.1 + 1))) 0 = 0 := by
      change smoothSignature N (augPath x y) (nodes i.1) (nodes (i.1 + 1)) 0 -
        taylorFormApprox V x y N (nodes i.1) (nodes (i.1 + 1)) 0 = 0
      rw [taylorFormApprox_zero]
      funext w
      change smoothSignature N (augPath x y) (nodes i.1) (nodes (i.1 + 1)) 0 w - 1 = 0
      simp only [smoothSignature_apply]
      exact sub_self 1
    have hE : ∀ l : Fin (N + 1), 1 ≤ l.1 →
        ‖(smoothSignature N (augPath x y) (nodes i.1) (nodes (i.1 + 1)) -
          taylorFormApprox V x y N (nodes i.1) (nodes (i.1 + 1))) l‖ ≤
        C_sq * ((v - u) / (m : ℝ)) ^ 2 := fun l _ ↦ by
      have h1 := hsq (nodes i.1) (nodes (i.1 + 1)) (hnodes_mem i.1 (by omega)).1
        (hnodes_le i.1 i.2) (hnodes_mem (i.1 + 1) (by omega)).2 l
      rwa [hnodes_step i.1] at h1
    exact norm_triple_mul_le hBexp0 (by positivity) hBexp0 (hA_bd i.1 i.2.le) hE0 hE
      (hB_bd (i.1 + 1) (m - 1 - i.1) (by omega)) k
  have hle : ‖∑ i : Fin m,
      tensorMul (tensorMul (tensorRangeProd (smoothSignature N (augPath x y)) nodes i.1)
        (smoothSignature N (augPath x y) (nodes i.1) (nodes (i.1 + 1)) -
          taylorFormApprox V x y N (nodes i.1) (nodes (i.1 + 1))))
        (tensorRangeProd (taylorFormApprox V x y N) (fun r ↦ nodes (i.1 + 1 + r))
          (m - 1 - i.1)) k‖ ≤ K_tot / (m : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin m, _
        ≤ ∑ _i : Fin m,
            ((N + 1 : ℕ) : ℝ) ^ 2 * B_exp * (C_sq * ((v - u) / (m : ℝ)) ^ 2) * B_exp :=
          Finset.sum_le_sum fun i _ ↦ hterm_bd i
      _ = (m : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2 * B_exp * (C_sq * ((v - u) / (m : ℝ)) ^ 2) * B_exp) :=
          by simp
      _ = K_tot / (m : ℝ) := by
          dsimp only [K_tot]; field_simp
  refine hle.trans_lt ?_
  rw [div_lt_iff₀ hm_pos]
  have h1 : K_tot / ε < (m : ℝ) := hM₀.trans_le hM₀_le
  have h2 := (div_lt_iff₀ hε).mp h1
  linarith

end UniformMeshConvergence

end ProbabilityTheory
