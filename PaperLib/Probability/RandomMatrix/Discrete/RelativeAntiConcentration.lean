module

public import PaperLib.Probability.RandomMatrix.Discrete.CosineFourier
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Relative Anti-Concentration for Three-Point Random Walks on Linear Maps

This module proves the multi-dimensional relative anti-concentration inequality comparing the
kernel-hitting probability $\mathbb{P}(L(X) = 0)$ of an arbitrary non-identically-distributed
three-point random vector $X_j = E_{z_j, a_j, c_j}(\kappa_j)$ ($a_j < c_j$, $d_j = c_j - a_j > 0$)
under `ProbabilityTheory.threePointCubeMeasure (Fin n) α₀` with that of the lazy symmetric
three-point random vector $W_j = E_{0, -d_j, d_j}(\kappa_j)$ under
`ProbabilityTheory.threePointCubeMeasure (Fin n) α` at a smaller laziness parameter $\alpha > 0$.

Whenever the transpose image $L^\top(\mathbb{R}^r)$ contains at least one vector with at least
$s_0(\alpha_0, \varepsilon_0)$ nonzero coordinates, we establish
\[
  \mathbb{P}\bigl(L(X) = 0\bigr) \le \varepsilon_0 \, \mathbb{P}\bigl(L(W) = 0\bigr)
\]
uniformly over all dimensions $n, r \ge 1$ and all deterministic shift/step triples $(z, a, c)$
with $a_j < c_j$, without moment, boundedness, or commensurability assumptions on the step sizes
$d_j = c_j - a_j$. Combining the Fourier and Kolmogorov--Rogozin sublevel bounds from
`PaperLib.Probability.RandomMatrix.Discrete.CosineFourier` with Dirichlet simultaneous
approximation modulo $2\pi$ and iterated Cauchy--Davenport doubling in $\mathbb{Z}/q\mathbb{Z}$
(`ZMod.cauchy_davenport`), we extract $M$ pairwise $4 U_0$-separated multipliers inside a bounded
phase sublevel set and bound the small-phase box integral by disjoint Lebesgue translates.

## Main declarations

- `ProbabilityTheory.exists_separated_multipliers_of_cosinePhase_density`: additive-combinatorial
  extraction of $M$ pairwise $4 U_0$-separated real multipliers $\lambda_1, \dots, \lambda_M$ inside
  the $9^{2 M + 1} U_0$ phase sublevel set via Dirichlet approximation and `ZMod.cauchy_davenport`.
- `ProbabilityTheory.exists_relative_antiConcentration_params`: uniform existence of threshold
  support size $s_0 \ge 1$ and lazy parameter $\alpha \in (0, 1/16]$ enforcing
  $\mathbb{P}(L(X) = 0) \le \varepsilon_0 \, \mathbb{P}(L(W) = 0)$ whenever
  $|\mathrm{supp}(L^\top \xi_0)| \ge s_0$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

namespace ProbabilityTheory

/-! ### Dirichlet Quasi-Periods and Cauchy--Davenport Multiplier Separation -/

section AdditiveSeparation

private lemma exists_quasiPeriod {n : ℕ} (v : Fin n → ℝ) {P_min U₀ : ℝ}
    (hP_min : 0 < P_min) (hU₀ : 0 < U₀) :
    ∃ P : ℝ, P_min ≤ P ∧ cosinePhaseSum (fun j ↦ P * v j) ≤ U₀ := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨P_min, le_rfl, ?_⟩
    simp [cosinePhaseSum_def, hU₀.le]
  let N : ℕ := Nat.ceil (2 * Real.pi * Real.sqrt ((n : ℝ) / U₀)) + 1
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_bound : (n : ℝ) * (2 * Real.pi / (N : ℝ)) ^ 2 ≤ U₀ := by
    have hgt : 2 * Real.pi * Real.sqrt ((n : ℝ) / U₀) < (N : ℝ) := by
      dsimp [N]
      calc
        2 * Real.pi * Real.sqrt ((n : ℝ) / U₀)
          ≤ (Nat.ceil (2 * Real.pi * Real.sqrt ((n : ℝ) / U₀)) : ℝ) := Nat.le_ceil _
        _ < (Nat.ceil (2 * Real.pi * Real.sqrt ((n : ℝ) / U₀)) + 1 : ℕ) := by
            push_cast; linarith
    have hsq := pow_lt_pow_left₀ hgt (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1 : (2 * Real.pi) ^ 2 * ((n : ℝ) / U₀) * U₀ = (n : ℝ) * (2 * Real.pi) ^ 2 := by
      field_simp [hU₀.ne']
    nlinarith [mul_lt_mul_of_pos_right hsq hU₀]
  let cell : Fin (N ^ n + 1) → (Fin n → Fin N) := fun k j ↦
    let f := Int.fract (((k : ℕ) : ℝ) * P_min * v j / (2 * Real.pi))
    ⟨Nat.floor ((N : ℝ) * f), by
      have hf0 : 0 ≤ f := Int.fract_nonneg _
      have hf1 : f < 1 := Int.fract_lt_one _
      exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)⟩
  have hcard_lt : Fintype.card (Fin n → Fin N) < Fintype.card (Fin (N ^ n + 1)) := by
    simp
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard_lt
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let m : ℕ := (k₂ : ℕ) - (k₁ : ℕ)
  have hm_pos : 1 ≤ m := Nat.sub_pos_of_lt hlt
  let P : ℝ := (m : ℝ) * P_min
  have hP_ge : P_min ≤ P := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos
    nlinarith
  refine ⟨P, hP_ge, ?_⟩
  have hcoord : ∀ j : Fin n, 1 - Real.cos (P * v j) ≤ (2 * Real.pi / (N : ℝ)) ^ 2 := fun j ↦ by
    have hj := congr_fun heq j
    have hval : (cell k₁ j).val = (cell k₂ j).val := congr_arg Fin.val hj
    let x₁ : ℝ := ((k₁ : ℕ) : ℝ) * P_min * v j / (2 * Real.pi)
    let x₂ : ℝ := ((k₂ : ℕ) : ℝ) * P_min * v j / (2 * Real.pi)
    let b : ℕ := Nat.floor ((N : ℝ) * Int.fract x₁)
    have hb1_lo : (b : ℝ) ≤ (N : ℝ) * Int.fract x₁ :=
      Nat.floor_le (mul_nonneg hN_real_pos.le (Int.fract_nonneg x₁))
    have hb1_hi : (N : ℝ) * Int.fract x₁ < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hb_eq : Nat.floor ((N : ℝ) * Int.fract x₂) = b := hval.symm
    have hb2_lo : (b : ℝ) ≤ (N : ℝ) * Int.fract x₂ := by
      rw [← hb_eq]
      exact Nat.floor_le (mul_nonneg hN_real_pos.le (Int.fract_nonneg x₂))
    have hb2_hi : (N : ℝ) * Int.fract x₂ < (b : ℝ) + 1 := by
      rw [← hb_eq]
      exact Nat.lt_floor_add_one _
    let δ : ℝ := Int.fract x₂ - Int.fract x₁
    have hNδ_abs : |(N : ℝ) * δ| ≤ 1 := by
      rw [abs_le]
      dsimp [δ]; constructor <;> linarith
    have hδ_abs : |2 * Real.pi * δ| ≤ 2 * Real.pi / (N : ℝ) := by
      have h1 : |δ| ≤ 1 / (N : ℝ) := by
        rw [abs_mul, abs_of_pos hN_real_pos] at hNδ_abs
        rwa [le_div_iff₀' hN_real_pos]
      calc
        |2 * Real.pi * δ| = 2 * Real.pi * |δ| := by
            rw [abs_mul, abs_of_pos (by positivity)]
        _ ≤ 2 * Real.pi * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * Real.pi / (N : ℝ) := by ring
    let q_int : ℤ := Int.floor x₂ - Int.floor x₁
    have hx_diff : x₂ - x₁ = (q_int : ℝ) + δ := by
      have hf1 := Int.floor_add_fract x₁
      have hf2 := Int.floor_add_fract x₂
      dsimp [q_int, δ]
      push_cast
      linarith
    have hPv : P * v j = 2 * Real.pi * δ + (q_int : ℝ) * (2 * Real.pi) := by
      have hm_cast : (m : ℝ) = ((k₂ : ℕ) : ℝ) - ((k₁ : ℕ) : ℝ) := Nat.cast_sub hlt.le
      have hx_eq : P * v j = (x₂ - x₁) * (2 * Real.pi) := by
        dsimp [P, x₁, x₂]
        rw [hm_cast]
        field_simp [Real.pi_pos.ne']
      rw [hx_eq, hx_diff]
      ring
    rw [hPv, Real.cos_add_int_mul_two_pi]
    refine (one_sub_cos_le_sq (2 * Real.pi * δ)).trans ?_
    rw [← sq_abs (2 * Real.pi * δ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2
  calc
    cosinePhaseSum (fun j ↦ P * v j) = ∑ j : Fin n, (1 - Real.cos (P * v j)) := rfl
    _ ≤ ∑ _j : Fin n, (2 * Real.pi / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (n : ℝ) * (2 * Real.pi / (N : ℝ)) ^ 2 := by simp
    _ ≤ U₀ := hN_bound

/-- **Additive-combinatorial extraction of separated multipliers**: given $v \in \mathbb{R}^n$
whose cosine phase functional $g(\lambda) = \sum_j (1 - \cos(\lambda v_j))$ satisfies
$\mathrm{Leb}(\{t \in [0, P) : g(t) \le 16 U_0\}) \le P / (2 M)$ for all $P \ge P_{\min}$, there
exist $M$ real multipliers $\lambda_1, \dots, \lambda_M$ inside $g(\lambda_m) \le 9^{2 M + 1} U_0$
that are pairwise $4 U_0$-separated ($g(\lambda_{m_1} - \lambda_{m_2}) > 4 U_0$). -/
theorem exists_separated_multipliers_of_cosinePhase_density {n : ℕ} (v : Fin n → ℝ)
    {P_min U₀ : ℝ} (hP_min : 1 ≤ P_min) (hU₀ : 0 < U₀)
    {M_nat : ℕ} (hM : 4 ≤ M_nat)
    (hdens : ∀ P : ℝ, P_min ≤ P →
      volume.real {t : ℝ | 0 ≤ t ∧ t < P ∧ cosinePhaseSum (fun j ↦ t * v j) ≤ 16 * U₀} ≤
        P / (2 * (M_nat : ℝ))) :
    ∃ lam : Fin M_nat → ℝ,
      (∀ m : Fin M_nat,
        cosinePhaseSum (fun j ↦ lam m * v j) ≤ (9 : ℝ) ^ (2 * M_nat + 1) * U₀) ∧
      (∀ m₁ m₂ : Fin M_nat, m₁ ≠ m₂ →
        4 * U₀ < cosinePhaseSum (fun j ↦ (lam m₁ - lam m₂) * v j)) := by
  classical
  obtain ⟨P, hP_ge, hP_quasi⟩ := exists_quasiPeriod v (by linarith : 0 < P_min) hU₀
  have hP_pos : 0 < P := by linarith
  have hP_dens := hdens P hP_ge
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let g : ℝ → ℝ := fun t ↦ cosinePhaseSum (fun j ↦ t * v j)
  have hg_add : ∀ {t₁ t₂ A B : ℝ}, g t₁ ≤ A → g t₂ ≤ B →
      g (t₁ + t₂) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    intro t₁ t₂ A B h1 h2
    have heq : (fun j ↦ (t₁ + t₂) * v j) = (fun j ↦ t₁ * v j) + (fun j ↦ t₂ * v j) := by
      ext j; simp [add_mul]
    dsimp [g]
    rw [heq]
    exact cosinePhaseSum_add_le h1 h2
  have hg_neg : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    have heq : (fun j ↦ -t * v j) = -(fun j ↦ t * v j) := by ext j; simp
    dsimp [g]; rw [heq, cosinePhaseSum_neg]
  let V_sum : ℝ := 1 + ∑ j : Fin n, (P * v j) ^ 2
  have hV_pos : 1 ≤ V_sum := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hg_quad : ∀ h : ℝ, g h ≤ (h / P) ^ 2 * V_sum := fun h ↦ by
    calc
      g h = ∑ j : Fin n, (1 - Real.cos (h * v j)) := rfl
      _ ≤ ∑ j : Fin n, (h * v j) ^ 2 := Finset.sum_le_sum fun j _ ↦ one_sub_cos_le_sq _
      _ = (h / P) ^ 2 * ∑ j : Fin n, (P * v j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hP_pos.ne']
      _ ≤ (h / P) ^ 2 * V_sum :=
          mul_le_mul_of_nonneg_left (by dsimp [V_sum]; linarith) (sq_nonneg _)
  let L_steps : ℕ := 2 * M_nat
  let R₀ : ℕ := Nat.ceil (Real.sqrt (V_sum / U₀)) + 1
  have hR₀_pos : 1 ≤ R₀ := Nat.le_add_left 1 _
  have hR₀_bound : V_sum / (R₀ : ℝ) ^ 2 ≤ U₀ := by
    have hgt : Real.sqrt (V_sum / U₀) < (R₀ : ℝ) := by
      dsimp [R₀]
      calc
        Real.sqrt (V_sum / U₀) ≤ (Nat.ceil (Real.sqrt (V_sum / U₀)) : ℝ) := Nat.le_ceil _
        _ < (Nat.ceil (Real.sqrt (V_sum / U₀)) + 1 : ℕ) := by push_cast; linarith
    have hsq := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at hsq
    rw [div_le_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right hsq hU₀
    rw [div_mul_cancel₀ _ hU₀.ne'] at this
    linarith
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (2 ^ L_steps * R₀)
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_pos : 0 < q := hq_prime.pos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have h2L_le_q : 2 ^ L_steps ≤ q := by
    calc
      2 ^ L_steps = 2 ^ L_steps * 1 := (mul_one _).symm
      _ ≤ 2 ^ L_steps * R₀ := Nat.mul_le_mul_left _ hR₀_pos
      _ ≤ q := hq_ge
  have hR₀_le_q : R₀ ≤ q := by
    calc
      R₀ = 1 * R₀ := (one_mul _).symm
      _ ≤ 2 ^ L_steps * R₀ := Nat.mul_le_mul_right _ Nat.one_le_two_pow
      _ ≤ q := hq_ge
  have hg_step : ∀ h : ℝ, |h| ≤ P / (q : ℝ) → g h ≤ U₀ := fun h hh ↦ by
    have hdiv : |h / P| ≤ 1 / (q : ℝ) := by
      rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
      calc
        |h| ≤ P / (q : ℝ) := hh
        _ = 1 / (q : ℝ) * P := by ring
    have hsq : (h / P) ^ 2 ≤ 1 / (R₀ : ℝ) ^ 2 := by
      have h1 : (h / P) ^ 2 ≤ (1 / (q : ℝ)) ^ 2 := by
        rw [← sq_abs (h / P)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
      have h2 : (1 / (q : ℝ)) ^ 2 ≤ 1 / (R₀ : ℝ) ^ 2 := by
        rw [one_div_pow]
        gcongr
      exact h1.trans h2
    calc
      g h ≤ (h / P) ^ 2 * V_sum := hg_quad h
      _ ≤ (1 / (R₀ : ℝ) ^ 2) * V_sum := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = V_sum / (R₀ : ℝ) ^ 2 := by ring
      _ ≤ U₀ := hR₀_bound
  let gridPt : ZMod q → ℝ := fun x ↦ (x.val : ℝ) / (q : ℝ) * P
  let uLevel : ℕ → ℝ := fun l ↦ (9 : ℝ) ^ (l + 1) * U₀
  let ASet : ℕ → Finset (ZMod q) := fun l ↦
    Finset.univ.filter fun x : ZMod q ↦ g (gridPt x) ≤ uLevel l
  have hA0_card_ge : 2 ^ L_steps ≤ (ASet 0).card := by
    let emb : Fin (2 ^ L_steps) ↪ ZMod q :=
      { toFun := fun i ↦ (i.val : ZMod q)
        inj' := fun i₁ i₂ h ↦ by
          have hv := congr_arg ZMod.val h
          rw [ZMod.val_natCast_of_lt (i₁.isLt.trans_le h2L_le_q),
            ZMod.val_natCast_of_lt (i₂.isLt.trans_le h2L_le_q)] at hv
          exact Fin.ext hv }
    have himg_sub : Finset.univ.map emb ⊆ ASet 0 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      simp only [ASet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hval : (emb i).val = i.val := ZMod.val_natCast_of_lt (i.isLt.trans_le h2L_le_q)
      have hle_R₀ : (i.val : ℝ) / (q : ℝ) ≤ 1 / (R₀ : ℝ) := by
        have hmul_le : i.val * R₀ ≤ q := by
          calc
            i.val * R₀ ≤ 2 ^ L_steps * R₀ := Nat.mul_le_mul_right _ i.isLt.le
            _ ≤ q := hq_ge
        have hreal : (i.val : ℝ) * (R₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmul_le
        rw [div_le_div_iff₀ hq_real_pos (by positivity)]
        linarith
      have hg_pt : g (gridPt (emb i)) ≤ U₀ := by
        dsimp [gridPt]
        rw [hval]
        calc
          g ((i.val : ℝ) / (q : ℝ) * P)
            ≤ (((i.val : ℝ) / (q : ℝ) * P) / P) ^ 2 * V_sum := hg_quad _
          _ = ((i.val : ℝ) / (q : ℝ)) ^ 2 * V_sum := by
              rw [mul_div_cancel_right₀ _ hP_pos.ne']
          _ ≤ (1 / (R₀ : ℝ)) ^ 2 * V_sum :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle_R₀ 2) (by positivity)
          _ = V_sum / (R₀ : ℝ) ^ 2 := by ring
          _ ≤ U₀ := hR₀_bound
      dsimp [uLevel]; norm_num; linarith
    calc
      2 ^ L_steps = (Finset.univ.map emb).card := by simp
      _ ≤ (ASet 0).card := Finset.card_le_card himg_sub
  have hA0_card_le : 2 * M_nat * (ASet 0).card ≤ q := by
    let E16 : Set ℝ := {t : ℝ | 0 ≤ t ∧ t < P ∧ g t ≤ 16 * U₀}
    let cellInt : ZMod q → Set ℝ := fun x ↦
      Ico ((x.val : ℝ) / (q : ℝ) * P) (((x.val : ℝ) + 1) / (q : ℝ) * P)
    have hdisj : Set.PairwiseDisjoint (↑(ASet 0)) cellInt := by
      intro x _ y _ hxy
      refine Set.disjoint_iff.mpr fun t ⟨htx, hty⟩ ↦ ?_
      have hscale_pos : 0 < P / (q : ℝ) := div_pos hP_pos hq_real_pos
      have htx1 : (x.val : ℝ) * (P / (q : ℝ)) ≤ t := by
        simpa [div_mul_eq_mul_div, mul_div_assoc] using htx.1
      have htx2 : t < ((x.val : ℝ) + 1) * (P / (q : ℝ)) := by
        simpa [div_mul_eq_mul_div, mul_div_assoc] using htx.2
      have hty1 : (y.val : ℝ) * (P / (q : ℝ)) ≤ t := by
        simpa [div_mul_eq_mul_div, mul_div_assoc] using hty.1
      have hty2 : t < ((y.val : ℝ) + 1) * (P / (q : ℝ)) := by
        simpa [div_mul_eq_mul_div, mul_div_assoc] using hty.2
      have hxy_lt1 : (x.val : ℝ) < (y.val : ℝ) + 1 :=
        lt_of_mul_lt_mul_right (htx1.trans_lt hty2) hscale_pos.le
      have hyx_lt1 : (y.val : ℝ) < (x.val : ℝ) + 1 :=
        lt_of_mul_lt_mul_right (hty1.trans_lt htx2) hscale_pos.le
      have hnat1 : x.val < y.val + 1 := by exact_mod_cast hxy_lt1
      have hnat2 : y.val < x.val + 1 := by exact_mod_cast hyx_lt1
      exact hxy (ZMod.val_injective q (by omega))
    have hsub_E16 : (⋃ x ∈ ASet 0, cellInt x) ⊆ E16 := by
      intro t ht
      obtain ⟨x, hxA, htx⟩ := Set.mem_iUnion₂.mp ht
      have hx_bound : g (gridPt x) ≤ 9 * U₀ := by
        have hm := (Finset.mem_filter.mp hxA).2
        simpa [uLevel] using hm
      have ht0 : 0 ≤ t := le_trans (by positivity) htx.1
      have htP : t < P := by
        have hlt_q : x.val + 1 ≤ q := ZMod.val_lt x
        have hreal_le : ((x.val : ℝ) + 1) / (q : ℝ) ≤ 1 := by
          rw [div_le_one hq_real_pos]
          exact_mod_cast hlt_q
        calc
          t < ((x.val : ℝ) + 1) / (q : ℝ) * P := htx.2
          _ ≤ 1 * P := mul_le_mul_of_nonneg_right hreal_le hP_pos.le
          _ = P := one_mul P
      have hgt16 : g t ≤ 16 * U₀ := by
        let h : ℝ := t - gridPt x
        have hh0 : 0 ≤ h := sub_nonneg.mpr htx.1
        have hh_lt : h < P / (q : ℝ) := by
          dsimp [h, gridPt, cellInt] at htx ⊢
          linarith [htx.2,
            show ((x.val : ℝ) + 1) / (q : ℝ) * P - (x.val : ℝ) / (q : ℝ) * P = P / (q : ℝ) by ring]
        have hgh : g h ≤ U₀ := hg_step h (by rw [abs_of_nonneg hh0]; exact hh_lt.le)
        have ht_split : t = gridPt x + h := by dsimp [h]; ring
        rw [ht_split]
        refine (hg_add hx_bound hgh).trans_eq ?_
        have h9 : Real.sqrt (9 * U₀) = 3 * Real.sqrt U₀ := by
          rw [Real.sqrt_mul (by positivity), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by positivity)]
        rw [h9]
        nlinarith [Real.sq_sqrt hU₀.le]
      exact ⟨ht0, htP, hgt16⟩
    have hE16_sub_Icc : E16 ⊆ Icc 0 P := fun _ ht ↦ ⟨ht.1, ht.2.1.le⟩
    have hE16_fin : volume E16 ≠ ⊤ := by
      refine ((measure_mono hE16_sub_Icc).trans_lt ?_).ne
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hunion_vol : ((ASet 0).card : ℝ) * (P / (q : ℝ)) ≤ volume.real E16 := by
      have hmeas_cell : ∀ x ∈ ASet 0, MeasurableSet (cellInt x) := fun _ _ ↦ measurableSet_Ico
      have hunion_fin : volume (⋃ x ∈ ASet 0, cellInt x) ≠ ⊤ :=
        ((measure_mono hsub_E16).trans_lt hE16_fin.lt_top).ne
      have hmono_real : volume.real (⋃ x ∈ ASet 0, cellInt x) ≤ volume.real E16 :=
        measureReal_mono hsub_E16 hE16_fin
      rw [measureReal_biUnion_finset hdisj hmeas_cell
        (fun x hx ↦ ((measure_mono (subset_biUnion_of_mem hx)).trans_lt hunion_fin.lt_top).ne)]
        at hmono_real
      have hcell_vol : ∀ x : ZMod q, volume.real (cellInt x) = P / (q : ℝ) := fun x ↦ by
        dsimp [cellInt]
        rw [Measure.real, Real.volume_Ico]
        have hdiff : ((x.val : ℝ) + 1) / (q : ℝ) * P - (x.val : ℝ) / (q : ℝ) * P = P / (q : ℝ) := by
          ring
        rw [hdiff, ENNReal.toReal_ofReal (by positivity)]
      simp_rw [hcell_vol] at hmono_real
      simpa using hmono_real
    have hineq : ((ASet 0).card : ℝ) * (P / (q : ℝ)) ≤ P / (2 * (M_nat : ℝ)) :=
      hunion_vol.trans hP_dens
    have hM_pos_real : (0 : ℝ) < 2 * (M_nat : ℝ) := by positivity
    have hcancelP : ((ASet 0).card : ℝ) / (q : ℝ) ≤ 1 / (2 * (M_nat : ℝ)) := by
      have h1 : P * (((ASet 0).card : ℝ) / (q : ℝ)) ≤ P * (1 / (2 * (M_nat : ℝ))) := by
        linarith [hineq, show ((ASet 0).card : ℝ) * (P / (q : ℝ)) =
          P * (((ASet 0).card : ℝ) / (q : ℝ)) by ring,
          show P / (2 * (M_nat : ℝ)) = P * (1 / (2 * (M_nat : ℝ))) by ring]
      exact le_of_mul_le_mul_left h1 hP_pos
    have hreal_final : (2 * (M_nat : ℝ)) * ((ASet 0).card : ℝ) ≤ (q : ℝ) := by
      have := (div_le_div_iff₀ hq_real_pos hM_pos_real).mp hcancelP
      linarith
    exact_mod_cast hreal_final
  have hsumset_sub : ∀ l : ℕ, ASet l + ASet l ⊆ ASet (l + 1) := by
    intro l z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    have hx_le : g (gridPt x) ≤ uLevel l := (Finset.mem_filter.mp hx).2
    have hy_le : g (gridPt y) ≤ uLevel l := (Finset.mem_filter.mp hy).2
    have hu_pos : 0 < uLevel l := by dsimp [uLevel]; positivity
    have hU_le_ul : U₀ ≤ uLevel l := by
      dsimp [uLevel]
      have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ (l + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hul_succ : uLevel (l + 1) = 9 * uLevel l := by
      dsimp [uLevel]; rw [pow_succ']; ring
    simp only [ASet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hval_add := ZMod.val_add x y
    by_cases hlt_q : x.val + y.val < q
    · have hval_eq : (x + y).val = x.val + y.val := by
        rw [hval_add, Nat.mod_eq_of_lt hlt_q]
      have hgrid : gridPt (x + y) = gridPt x + gridPt y := by
        dsimp [gridPt]; rw [hval_eq]; push_cast; ring
      rw [hgrid, hul_succ]
      calc
        g (gridPt x + gridPt y) ≤ (Real.sqrt (uLevel l) + Real.sqrt (uLevel l)) ^ 2 :=
          hg_add hx_le hy_le
        _ = 4 * uLevel l := by nlinarith [Real.sq_sqrt hu_pos.le]
        _ ≤ 9 * uLevel l := by linarith
    · push Not at hlt_q
      have hlt_2q : x.val + y.val - q < q := by
        have hx_lt := ZMod.val_lt x
        have hy_lt := ZMod.val_lt y
        omega
      have hval_eq : (x + y).val = x.val + y.val - q := by
        rw [hval_add]
        have hsplit : x.val + y.val = (x.val + y.val - q) + q := by omega
        conv_lhs => rw [hsplit]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_2q]
      have hgrid : gridPt (x + y) = (gridPt x + gridPt y) + (-P) := by
        dsimp [gridPt]
        rw [hval_eq, Nat.cast_sub hlt_q, Nat.cast_add]
        field_simp [hq_real_pos.ne']
        ring
      have hsum1 : g (gridPt x + gridPt y) ≤ 4 * uLevel l := by
        calc
          g (gridPt x + gridPt y) ≤ (Real.sqrt (uLevel l) + Real.sqrt (uLevel l)) ^ 2 :=
            hg_add hx_le hy_le
          _ = 4 * uLevel l := by nlinarith [Real.sq_sqrt hu_pos.le]
      have hg_negP : g (-P) ≤ uLevel l := by
        rw [hg_neg]
        exact hP_quasi.trans hU_le_ul
      rw [hgrid, hul_succ]
      calc
        g ((gridPt x + gridPt y) + (-P))
          ≤ (Real.sqrt (4 * uLevel l) + Real.sqrt (uLevel l)) ^ 2 := hg_add hsum1 hg_negP
        _ = 9 * uLevel l := by
            have h4 : Real.sqrt (4 * uLevel l) = 2 * Real.sqrt (uLevel l) := by
              rw [Real.sqrt_mul (by positivity), hsqrt4]
            rw [h4]
            nlinarith [Real.sq_sqrt hu_pos.le]
  have hA_nonempty : ∀ l : ℕ, (ASet l).Nonempty := fun l ↦ by
    have h0_mem : (0 : ZMod q) ∈ ASet l := by
      simp only [ASet, Finset.mem_filter, Finset.mem_univ, true_and, gridPt, ZMod.val_zero,
        Nat.cast_zero, zero_div, zero_mul, g]
      change cosinePhaseSum (0 : Fin n → ℝ) ≤ uLevel l
      rw [cosinePhaseSum_zero]
      dsimp [uLevel]; positivity
    exact ⟨0, h0_mem⟩
  have hcard0_ge8 : 8 ≤ (ASet 0).card := by
    have h2L : 2 * M_nat ≤ 2 ^ L_steps := Nat.lt_two_pow_self.le
    omega
  have hcd_iter : ∀ l : ℕ, min q (2 ^ l * ((ASet 0).card - 1) + 1) ≤ (ASet l).card := by
    intro l
    induction l with
    | zero =>
      have hle_q : (ASet 0).card ≤ q := by
        calc
          (ASet 0).card ≤ Fintype.card (ZMod q) := Finset.card_le_univ _
          _ = q := ZMod.card q
      have h1 : 2 ^ 0 * ((ASet 0).card - 1) + 1 = (ASet 0).card := by omega
      rw [h1, min_eq_right hle_q]
    | succ l ih =>
      have hcd := (ZMod.cauchy_davenport hq_prime (hA_nonempty l) (hA_nonempty l)).trans
        (Finset.card_le_card (hsumset_sub l))
      by_cases hq_le : q ≤ (ASet l).card
      · have hmin_q : min q ((ASet l).card + (ASet l).card - 1) = q :=
          min_eq_left (by omega)
        rw [hmin_q] at hcd
        exact (min_le_left _ _).trans hcd
      · push Not at hq_le
        have hal_ge : 2 ^ l * ((ASet 0).card - 1) + 1 ≤ (ASet l).card := by
          have := ih; omega
        have hstep : 2 ^ (l + 1) * ((ASet 0).card - 1) + 1 ≤
            (ASet l).card + (ASet l).card - 1 := by
          have hpow : 2 ^ (l + 1) * ((ASet 0).card - 1) =
              2 ^ l * ((ASet 0).card - 1) + 2 ^ l * ((ASet 0).card - 1) := by ring
          omega
        exact (min_le_min_left q hstep).trans hcd
  have hAL_gt : M_nat * (ASet 0).card < (ASet L_steps).card := by
    have h2L_gt : 2 * M_nat ≤ 2 ^ L_steps := Nat.lt_two_pow_self.le
    have hbranch1 : M_nat * (ASet 0).card < q := by nlinarith
    have hbranch2 : M_nat * (ASet 0).card < 2 ^ L_steps * ((ASet 0).card - 1) + 1 := by
      have hsub1 : (ASet 0).card ≤ 2 * ((ASet 0).card - 1) := by omega
      have hmul1 : M_nat * (ASet 0).card ≤ 2 * M_nat * ((ASet 0).card - 1) := by nlinarith
      have hmul2 : 2 * M_nat * ((ASet 0).card - 1) ≤ 2 ^ L_steps * ((ASet 0).card - 1) :=
        Nat.mul_le_mul_right _ h2L_gt
      omega
    exact (lt_min hbranch1 hbranch2).trans_le (hcd_iter L_steps)
  let isSep : Finset (ZMod q) → Prop := fun F ↦
    F ⊆ ASet L_steps ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 4 * U₀ < g (gridPt x - gridPt y)
  let sepFam : Finset (Finset (ZMod q)) :=
    (ASet L_steps).powerset.filter isSep
  have hsep_ne : sepFam.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    exact ⟨Finset.empty_subset _, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  obtain ⟨F, hF_mem, hF_max⟩ := sepFam.exists_max_image Finset.card hsep_ne
  obtain ⟨hF_sub, hF_sep⟩ := (Finset.mem_filter.mp hF_mem).2
  have hcover : ASet L_steps ⊆ F + ASet 0 := by
    intro z hz
    have hex_close : ∃ x ∈ F, g (gridPt z - gridPt x) ≤ 4 * U₀ := by
      by_cases hzF : z ∈ F
      · refine ⟨z, hzF, ?_⟩
        rw [sub_self]
        change cosinePhaseSum (fun j : Fin n ↦ (0 : ℝ) * v j) ≤ 4 * U₀
        simp only [zero_mul]
        change cosinePhaseSum (0 : Fin n → ℝ) ≤ 4 * U₀
        rw [cosinePhaseSum_zero]; positivity
      · by_contra hno
        push Not at hno
        let F' : Finset (ZMod q) := insert z F
        have hF'_mem : F' ∈ sepFam := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset_iff.mpr ⟨hz, hF_sub⟩),
            Finset.insert_subset_iff.mpr ⟨hz, hF_sub⟩, ?_⟩
          intro a ha b hb hab
          by_cases haz : a = z <;> by_cases hbz : b = z
          · exact absurd (haz.trans hbz.symm) hab
          · rw [haz]
            exact hno b (Finset.mem_of_mem_insert_of_ne hb hbz)
          · rw [hbz]
            have haF : a ∈ F := Finset.mem_of_mem_insert_of_ne ha haz
            have hsym : gridPt a - gridPt z = -(gridPt z - gridPt a) := by ring
            rw [hsym, hg_neg]
            exact hno a haF
          · exact hF_sep a (Finset.mem_of_mem_insert_of_ne ha haz)
              b (Finset.mem_of_mem_insert_of_ne hb hbz) hab
        have hcard_le := hF_max F' hF'_mem
        rw [Finset.card_insert_of_notMem hzF] at hcard_le
        omega
    obtain ⟨x, hxF, hclose⟩ := hex_close
    let y : ZMod q := z - x
    have hy_mem : y ∈ ASet 0 := by
      simp only [ASet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hzx : x + y = z := add_sub_cancel x z
      have hadd : z.val = (x.val + y.val) % q := by
        rw [← hzx, ZMod.val_add]
      have hx_lt := ZMod.val_lt x
      have hy_lt := ZMod.val_lt y
      have hz_lt := ZMod.val_lt z
      by_cases hle_val : x.val ≤ z.val
      · have hy_val : y.val = z.val - x.val := by
          by_cases hlt_q : x.val + y.val < q
          · rw [Nat.mod_eq_of_lt hlt_q] at hadd
            omega
          · push Not at hlt_q
            have hmod : (x.val + y.val) % q = x.val + y.val - q := by
              have hsplit : x.val + y.val = (x.val + y.val - q) + q := by omega
              conv_lhs => rw [hsplit]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hadd
            omega
        have hgrid_y : gridPt y = gridPt z - gridPt x := by
          dsimp [gridPt]
          rw [hy_val, Nat.cast_sub hle_val]
          ring
        rw [hgrid_y]
        dsimp [uLevel]; norm_num; linarith
      · push Not at hle_val
        have hy_val : y.val = z.val + q - x.val := by
          by_cases hlt_q : x.val + y.val < q
          · rw [Nat.mod_eq_of_lt hlt_q] at hadd
            omega
          · push Not at hlt_q
            have hmod : (x.val + y.val) % q = x.val + y.val - q := by
              have hsplit : x.val + y.val = (x.val + y.val - q) + q := by omega
              conv_lhs => rw [hsplit]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hadd
            omega
        have hgrid_y : gridPt y = (gridPt z - gridPt x) + P := by
          dsimp [gridPt]
          rw [hy_val, Nat.cast_sub (by omega : x.val ≤ z.val + q), Nat.cast_add]
          field_simp [hq_real_pos.ne']
          ring
        rw [hgrid_y]
        calc
          g ((gridPt z - gridPt x) + P) ≤ (Real.sqrt (4 * U₀) + Real.sqrt U₀) ^ 2 :=
            hg_add hclose hP_quasi
          _ = 9 * U₀ := by
              have h4 : Real.sqrt (4 * U₀) = 2 * Real.sqrt U₀ := by
                rw [Real.sqrt_mul (by positivity), hsqrt4]
              rw [h4]
              nlinarith [Real.sq_sqrt hU₀.le]
          _ = uLevel 0 := by dsimp [uLevel]; ring
    exact Finset.mem_add.mpr ⟨x, hxF, y, hy_mem, add_sub_cancel x z⟩
  have hcard_prod : (ASet L_steps).card ≤ F.card * (ASet 0).card := by
    have hadd_sub : F + ASet 0 ⊆ (F ×ˢ ASet 0).image (fun p ↦ p.1 + p.2) := by
      intro w hw
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hw
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    calc
      (ASet L_steps).card ≤ (F + ASet 0).card := Finset.card_le_card hcover
      _ ≤ ((F ×ˢ ASet 0).image (fun p ↦ p.1 + p.2)).card := Finset.card_le_card hadd_sub
      _ ≤ (F ×ˢ ASet 0).card := Finset.card_image_le
      _ = F.card * (ASet 0).card := Finset.card_product _ _
  have hM_le_F : M_nat ≤ F.card := by
    have hlt : M_nat * (ASet 0).card < F.card * (ASet 0).card := hAL_gt.trans_le hcard_prod
    exact (Nat.lt_of_mul_lt_mul_right hlt).le
  obtain ⟨F₀, hF₀_sub, hF₀_card⟩ := Finset.exists_subset_card_eq hM_le_F
  let eqv : F₀ ≃ Fin M_nat := F₀.equivFinOfCardEq hF₀_card
  refine ⟨fun m ↦ gridPt (eqv.symm m).val, ?_, ?_⟩
  · intro m
    have hmem : (eqv.symm m).val ∈ ASet L_steps := hF_sub (hF₀_sub (eqv.symm m).prop)
    exact (Finset.mem_filter.mp hmem).2
  · intro m₁ m₂ hne
    have hne_val : (eqv.symm m₁).val ≠ (eqv.symm m₂).val :=
      fun h ↦ hne (eqv.symm.injective (Subtype.ext h))
    exact hF_sep _ (hF₀_sub (eqv.symm m₁).prop) _ (hF₀_sub (eqv.symm m₂).prop) hne_val

end AdditiveSeparation

/-! ### Main Multi-Dimensional Relative Anti-Concentration Theorem -/

section RelativeAntiConcentration

/-- **Uniform relative anti-concentration for three-point random walks on linear maps**: for every
$\alpha_0 \in (0, 1/2)$ and $\varepsilon_0 \in (0, 1)$, there exist a support threshold $s_0 \ge 1$
and a laziness parameter $\alpha \in (0, 1/16]$ such that for all dimensions $n, r \ge 1$, every
linear map $L : \mathbb{R}^n \to \mathbb{R}^r$ admitting some $\xi_0 \in \mathbb{R}^r$ with at
least $s_0$ nonzero coordinates in $L^\top \xi_0$, and all deterministic triples $z, a, c \in
\mathbb{R}^n$ with $a_j < c_j$ ($d_j = c_j - a_j$), one has
$\mathbb{P}(L(X) = 0) \le \varepsilon_0 \, \mathbb{P}(L(W) = 0)$. -/
theorem exists_relative_antiConcentration_params {α₀ ε₀ : ℝ}
    (hα₀_pos : 0 < α₀) (hα₀_lt : α₀ < 1 / 2)
    (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1) :
    ∃ (s₀ : ℕ) (α : ℝ), 1 ≤ s₀ ∧ 0 < α ∧ α ≤ 1 / 16 ∧
      ∀ {n r : ℕ}, 1 ≤ r →
        ∀ (L_map : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)),
          (∃ ξ₀ : Fin r → ℝ,
            s₀ ≤ (Finset.univ.filter
              fun j : Fin n ↦ ∑ l : Fin r, ξ₀ l * L_map (Pi.single j 1) l ≠ 0).card) →
          ∀ (z a c : Fin n → ℝ), (∀ j : Fin n, a j < c j) →
            (threePointCubeMeasure (Fin n) α₀).real
              {κ : Fin n → Fin 3 |
                L_map (fun j ↦ threePointEval (z j) (a j) (c j) (κ j)) = 0} ≤
              ε₀ * (threePointCubeMeasure (Fin n) α).real
                {κ : Fin n → Fin 3 |
                  L_map (fun j ↦ threePointEval 0 (-(c j - a j)) (c j - a j) (κ j)) = 0} := by
  let c₁ : ℝ := α₀ ^ 2
  have hc₁_pos : 0 < c₁ := sq_pos_of_pos hα₀_pos
  have hlog_pos : 0 < Real.log (2 / ε₀) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hε₀_pos]
    linarith
  let U₀ : ℝ := 2 / c₁ * Real.log (2 / ε₀)
  have hU₀_pos : 0 < U₀ := by positivity
  let M_nat : ℕ := Nat.ceil (4 / ε₀) + 4
  have hM_ge4 : 4 ≤ M_nat := Nat.le_add_left 4 _
  have hM_pos : 1 ≤ M_nat := by omega
  have h2_div_M : 2 / (M_nat : ℝ) ≤ ε₀ / 2 := by
    have hM_gt : 4 / ε₀ ≤ (M_nat : ℝ) := by
      dsimp [M_nat]
      calc
        4 / ε₀ ≤ (Nat.ceil (4 / ε₀) : ℝ) := Nat.le_ceil _
        _ ≤ (Nat.ceil (4 / ε₀) + 4 : ℕ) := by push_cast; linarith
    have hM_real_pos : (0 : ℝ) < (M_nat : ℝ) := by positivity
    rw [div_le_div_iff₀ hM_real_pos (by norm_num)]
    have := (div_le_iff₀ hε₀_pos).mp hM_gt
    linarith
  let K_scale : ℝ := (3 : ℝ) ^ (2 * M_nat + 1)
  have hK_pos : 0 < K_scale := by positivity
  let B_kr : ℝ := (16 * (M_nat : ℝ) * kolmogorovRogozinConst * Real.exp (8 * U₀)) ^ 2
  let s₀ : ℕ := Nat.ceil B_kr + 1
  have hs₀_ge1 : 1 ≤ s₀ := Nat.le_add_left 1 _
  have hs₀_large :
      (16 * (M_nat : ℝ) * kolmogorovRogozinConst * Real.exp (8 * U₀)) ^ 2 < (s₀ : ℝ) := by
    change B_kr < (s₀ : ℝ)
    dsimp [s₀]
    calc
      B_kr ≤ (Nat.ceil B_kr : ℝ) := Nat.le_ceil B_kr
      _ < (Nat.ceil B_kr + 1 : ℕ) := by push_cast; linarith
  let α : ℝ := min (1 / 16) (min (c₁ / 8) (Real.log 2 / (4 * (K_scale + 1) ^ 2 * U₀)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := by
    refine lt_min (by norm_num) (lt_min (by positivity) ?_)
    positivity
  have hα_le16 : α ≤ 1 / 16 := min_le_left _ _
  have hα_le_c₁ : 4 * α ≤ c₁ / 2 := by
    have h : α ≤ c₁ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hα_le_K : 4 * α * ((K_scale + 1) ^ 2 * U₀) ≤ Real.log 2 := by
    have h : α ≤ Real.log 2 / (4 * (K_scale + 1) ^ 2 * U₀) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hden_pos : 0 < 4 * (K_scale + 1) ^ 2 * U₀ := by positivity
    have := (le_div_iff₀ hden_pos).mp h
    linarith
  refine ⟨s₀, α, hs₀_ge1, hα_pos, hα_le16, ?_⟩
  intro n r _hr L_map ⟨ξ₀, hξ₀_supp⟩ z a c hac
  let d : Fin n → ℝ := fun j ↦ c j - a j
  have hd_pos : ∀ j : Fin n, 0 < d j := fun j ↦ sub_pos.mpr (hac j)
  let θOf : (Fin r → ℝ) → (Fin n → ℝ) := fun ξ j ↦ ∑ l : Fin r, ξ l * L_map (Pi.single j 1) l
  let f : (Fin r → ℝ) → ℝ := fun ξ ↦ cosinePhaseSum (fun j ↦ θOf ξ j * d j)
  have hf_cont : Continuous f := by
    dsimp only [f, θOf]; simp_rw [cosinePhaseSum_def]
    fun_prop
  have hθ_add : ∀ (ξ η : Fin r → ℝ) (j : Fin n),
      (θOf (ξ + η) j) * d j = θOf ξ j * d j + θOf η j * d j := fun ξ η j ↦ by
    simp only [θOf, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hf_add : ∀ {ξ η : Fin r → ℝ} {A B : ℝ}, f ξ ≤ A → f η ≤ B →
      f (ξ + η) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    intro ξ η A B h1 h2
    have heq : (fun j ↦ θOf (ξ + η) j * d j) =
        (fun j ↦ θOf ξ j * d j) + (fun j ↦ θOf η j * d j) := funext (hθ_add ξ η)
    dsimp [f]
    rw [heq]
    exact cosinePhaseSum_add_le h1 h2
  have hf_neg : ∀ ξ : Fin r → ℝ, f (-ξ) = f ξ := fun ξ ↦ by
    have heq : (fun j ↦ θOf (-ξ) j * d j) = -(fun j ↦ θOf ξ j * d j) := by
      ext j; simp [θOf, Finset.sum_neg_distrib]
    dsimp [f]; rw [heq, cosinePhaseSum_neg]
  let v : Fin n → ℝ := fun j ↦ θOf ξ₀ j * d j
  have hv_supp : s₀ ≤ (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0).card := by
    have hfilt_eq : (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0) =
        Finset.univ.filter (fun j : Fin n ↦ θOf ξ₀ j ≠ 0) := by
      ext j
      simp [v, (hd_pos j).ne']
    rw [hfilt_eq]
    exact hξ₀_supp
  have hf_smul : ∀ t : ℝ, f (t • ξ₀) = cosinePhaseSum (fun j ↦ t * v j) := fun t ↦ by
    dsimp [f, v]
    congr 1; ext j
    have hsum_smul : θOf (t • ξ₀) j = t * θOf ξ₀ j := by
      simp only [θOf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hsum_smul, mul_assoc]
  obtain ⟨P_min, hP_min, hdens⟩ :=
    exists_large_period_sublevel_le hs₀_ge1 hv_supp U₀ M_nat hM_pos hs₀_large
  obtain ⟨lam, hlam_le, hlam_sep⟩ :=
    exists_separated_multipliers_of_cosinePhase_density v hP_min hU₀_pos hM_ge4 hdens
  have hK_sq : (9 : ℝ) ^ (2 * M_nat + 1) = K_scale ^ 2 := by
    dsimp [K_scale]
    rw [← pow_mul]
    have h9 : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [h9, ← pow_mul, mul_comm 2 _]
  let Ct : ℝ := 1 + ∑ m : Fin M_nat, ∑ l : Fin r, |lam m * ξ₀ l|
  have hCt_pos : 0 < Ct := by
    refine lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right ?_)
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hshift_le_Ct : ∀ (m : Fin M_nat) (l : Fin r), |lam m * ξ₀ l| ≤ Ct := fun m l ↦ by
    have h1 : |lam m * ξ₀ l| ≤ ∑ l' : Fin r, |lam m * ξ₀ l'| :=
      Finset.single_le_sum (f := fun l' : Fin r ↦ |lam m * ξ₀ l'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
    have h2 : ∑ l' : Fin r, |lam m * ξ₀ l'| ≤ ∑ m' : Fin M_nat, ∑ l' : Fin r, |lam m' * ξ₀ l'| :=
      Finset.single_le_sum (f := fun m' : Fin M_nat ↦ ∑ l' : Fin r, |lam m' * ξ₀ l'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)
    dsimp [Ct]; linarith
  have hbox_bound : ∀ T : ℝ, 0 < T →
      ((2 * T) ^ r)⁻¹ * (∫ ξ in boxCube r T, cubeCosineSum α₀ z a c (θOf ξ)) ≤
        (ε₀ / 2) * ((T + Ct) / T) ^ r *
          (((2 * (T + Ct)) ^ r)⁻¹ *
            ∫ η in boxCube r (T + Ct), cubeCosineSum α 0 (-d) d (θOf η)) +
        (ε₀ / 2) *
          (((2 * T) ^ r)⁻¹ *
            ∫ ξ in boxCube r T, cubeCosineSum α 0 (-d) d (θOf ξ)) := by
    intro T hT
    let ΦX : (Fin r → ℝ) → ℝ := fun ξ ↦ cubeCosineSum α₀ z a c (θOf ξ)
    let ΦW : (Fin r → ℝ) → ℝ := fun ξ ↦ cubeCosineSum α 0 (-d) d (θOf ξ)
    have hΦX_cont : Continuous ΦX := by
      dsimp only [ΦX, θOf]; simp_rw [cubeCosineSum_def]
      fun_prop
    have hΦW_cont : Continuous ΦW := by
      dsimp only [ΦW, θOf]; simp_rw [cubeCosineSum_def]
      fun_prop
    have hΦW_nonneg : ∀ ξ : Fin r → ℝ, 0 ≤ ΦW ξ := fun ξ ↦
      (Real.exp_nonneg _).trans
        (cubeCosineSum_symm_ge_exp hα_pos.le (hα_le16.trans (by norm_num)) d (θOf ξ))
    let ET : Set (Fin r → ℝ) := boxCube r T ∩ {ξ | f ξ ≤ U₀}
    let LT : Set (Fin r → ℝ) := boxCube r T \ {ξ | f ξ ≤ U₀}
    have hsub_meas : MeasurableSet {ξ : Fin r → ℝ | f ξ ≤ U₀} :=
      (isClosed_le hf_cont continuous_const).measurableSet
    have hET_meas : MeasurableSet ET := (measurableSet_boxCube r T).inter hsub_meas
    have hLT_meas : MeasurableSet LT := (measurableSet_boxCube r T).diff hsub_meas
    have hET_sub : ET ⊆ boxCube r T := inter_subset_left
    have hLT_sub : LT ⊆ boxCube r T := sdiff_subset
    have hunion_BT : ET ∪ LT = boxCube r T := inter_union_sdiff _ _
    have hdisj_BT : Disjoint ET LT := disjoint_sdiff_self_right.mono_left inter_subset_right
    have hintX_BT : IntegrableOn ΦX (boxCube r T) volume :=
      ContinuousOn.integrableOn_compact (isCompact_boxCube r T) hΦX_cont.continuousOn
    have hintW_BT : IntegrableOn ΦW (boxCube r T) volume :=
      ContinuousOn.integrableOn_compact (isCompact_boxCube r T) hΦW_cont.continuousOn
    have hintW_BTC : IntegrableOn ΦW (boxCube r (T + Ct)) volume :=
      ContinuousOn.integrableOn_compact (isCompact_boxCube r (T + Ct)) hΦW_cont.continuousOn
    let HT : Set (Fin r → ℝ) := boxCube r (T + Ct) ∩ {η | f η ≤ (K_scale + 1) ^ 2 * U₀}
    have hHT_meas : MeasurableSet HT :=
      (measurableSet_boxCube r (T + Ct)).inter
        (isClosed_le hf_cont continuous_const).measurableSet
    have hHT_sub : HT ⊆ boxCube r (T + Ct) := inter_subset_left
    have hBTC_fin : volume (boxCube r (T + Ct)) ≠ ⊤ := by
      rw [volume_boxCube r (by linarith)]
      exact ENNReal.ofReal_ne_top
    have hHT_fin : volume HT ≠ ⊤ := ((measure_mono hHT_sub).trans_lt hBTC_fin.lt_top).ne
    let transSet : Fin M_nat → Set (Fin r → ℝ) := fun m ↦ ((lam m • ξ₀) + ·) '' ET
    have htrans_sub : ∀ m : Fin M_nat, transSet m ⊆ HT := by
      rintro m _ ⟨ξ, ⟨hξ_box, hξ_f⟩, rfl⟩
      refine ⟨fun l _ ↦ ?_, ?_⟩
      · have hξ_l : ξ l ∈ Icc (-T) T := hξ_box l (mem_univ l)
        have hm_l := hshift_le_Ct m l
        rw [abs_le] at hm_l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at hξ_l ⊢
        constructor <;> linarith
      · have hm_f : f (lam m • ξ₀) ≤ K_scale ^ 2 * U₀ := by
          rw [hf_smul, ← hK_sq]
          exact hlam_le m
        refine (hf_add hm_f hξ_f).trans_eq ?_
        have hK_sqrt : Real.sqrt (K_scale ^ 2 * U₀) = K_scale * Real.sqrt U₀ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK_pos.le]
        rw [hK_sqrt]
        nlinarith [Real.sq_sqrt hU₀_pos.le]
    have htrans_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M_nat))) transSet := by
      intro m₁ _ m₂ _ hm_ne
      refine Set.disjoint_iff.mpr fun η ⟨⟨ξ₁, hξ₁, h1⟩, ⟨ξ₂, hξ₂, h2⟩⟩ ↦ ?_
      have heq_shift : (lam m₁ - lam m₂) • ξ₀ = ξ₂ + (-ξ₁) := by
        ext l
        have hl := congr_fun (h1.trans h2.symm) l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hl ⊢
        linarith
      have hf_diff : f ((lam m₁ - lam m₂) • ξ₀) ≤ 4 * U₀ := by
        rw [heq_shift]
        have hneg1 : f (-ξ₁) ≤ U₀ := by rw [hf_neg]; exact hξ₁.2
        calc
          f (ξ₂ + (-ξ₁)) ≤ (Real.sqrt U₀ + Real.sqrt U₀) ^ 2 := hf_add hξ₂.2 hneg1
          _ = 4 * U₀ := by nlinarith [Real.sq_sqrt hU₀_pos.le]
      rw [hf_smul] at hf_diff
      linarith [hlam_sep m₁ m₂ hm_ne]
    have htrans_meas : ∀ m : Fin M_nat, MeasurableSet (transSet m) := fun m ↦ by
      dsimp [transSet]
      rw [Set.image_add_left]
      exact hET_meas.preimage (measurable_const.add measurable_id)
    have htrans_vol : ∀ m : Fin M_nat, volume.real (transSet m) = volume.real ET := fun m ↦ by
      dsimp [transSet, Measure.real]
      rw [Set.image_add_left, measure_preimage_add]
    have hET_vol_le : (M_nat : ℝ) * volume.real ET ≤ volume.real HT := by
      have hunion_sub : (⋃ m ∈ (Finset.univ : Finset (Fin M_nat)), transSet m) ⊆ HT :=
        iUnion₂_subset fun m _ ↦ htrans_sub m
      have hunion_fin : volume (⋃ m ∈ (Finset.univ : Finset (Fin M_nat)), transSet m) ≠ ⊤ :=
        ((measure_mono hunion_sub).trans_lt hHT_fin.lt_top).ne
      have hmono := measureReal_mono hunion_sub hHT_fin
      rw [measureReal_biUnion_finset htrans_disj (fun m _ ↦ htrans_meas m)
        (fun m hm ↦ ((measure_mono (subset_biUnion_of_mem hm)).trans_lt hunion_fin.lt_top).ne)]
        at hmono
      simp_rw [htrans_vol] at hmono
      simpa using hmono
    have hHT_vol_le : (1 / 2 : ℝ) * volume.real HT ≤ ∫ η in boxCube r (T + Ct), ΦW η := by
      have hpt_HT : ∀ η ∈ HT, (1 / 2 : ℝ) ≤ ΦW η := fun η hη ↦ by
        have h1 : Real.log (1 / 2) ≤ -4 * α * f η := by
          have hlog_half : Real.log (1 / 2) = -Real.log 2 := by
            rw [one_div, Real.log_inv]
          rw [hlog_half]
          linarith [mul_le_mul_of_nonneg_left hη.2 (by positivity : 0 ≤ 4 * α)]
        have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-4 * α * f η) := by
          have := Real.exp_le_exp.mpr h1
          rwa [Real.exp_log (by norm_num)] at this
        exact hexp_half.trans
          (cubeCosineSum_symm_ge_exp hα_pos.le (hα_le16.trans (by norm_num)) d (θOf η))
      have hconst_HT : IntegrableOn (fun _ : Fin r → ℝ ↦ (1 / 2 : ℝ)) HT volume :=
        integrableOn_const (hs := hHT_fin)
      calc
        (1 / 2 : ℝ) * volume.real HT
          = ∫ _η in HT, (1 / 2 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ η in HT, ΦW η :=
            setIntegral_mono_on hconst_HT (hintW_BTC.mono_set hHT_sub) hHT_meas hpt_HT
        _ ≤ ∫ η in boxCube r (T + Ct), ΦW η :=
            setIntegral_mono_set hintW_BTC (Eventually.of_forall hΦW_nonneg)
              hHT_sub.eventuallySubset
    have hintX_ET_le : (∫ ξ in ET, ΦX ξ) ≤ (ε₀ / 2) * ∫ η in boxCube r (T + Ct), ΦW η := by
      have hBT_fin : volume (boxCube r T) ≠ ⊤ := by
        rw [volume_boxCube r hT.le]; exact ENNReal.ofReal_ne_top
      have hET_fin : volume ET ≠ ⊤ := ((measure_mono hET_sub).trans_lt hBT_fin.lt_top).ne
      have hΦX_le1 : ∀ ξ ∈ ET, ΦX ξ ≤ 1 := fun ξ _ ↦ by
        refine (cubeCosineSum_le_exp hα₀_pos.le (by linarith) z a c (θOf ξ)).trans ?_
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (cosinePhaseSum_nonneg _))
      have hint_le_vol : (∫ ξ in ET, ΦX ξ) ≤ volume.real ET := by
        calc
          (∫ ξ in ET, ΦX ξ) ≤ ∫ _ξ in ET, (1 : ℝ) :=
            setIntegral_mono_on (hintX_BT.mono_set hET_sub)
              (integrableOn_const (hs := hET_fin)) hET_meas hΦX_le1
          _ = volume.real ET := by simp
      have hvol_le_int : volume.real ET ≤ (2 / (M_nat : ℝ)) * ∫ η in boxCube r (T + Ct), ΦW η := by
        have hM_real : (0 : ℝ) < (M_nat : ℝ) := by positivity
        have hcomb : (1 / 2 : ℝ) * ((M_nat : ℝ) * volume.real ET) ≤
            ∫ η in boxCube r (T + Ct), ΦW η :=
          (mul_le_mul_of_nonneg_left hET_vol_le (by norm_num)).trans hHT_vol_le
        have hdiv := (le_div_iff₀' hM_real).mpr (by linarith : (M_nat : ℝ) * volume.real ET ≤
          2 * ∫ η in boxCube r (T + Ct), ΦW η)
        linarith [hdiv, show 2 * (∫ η in boxCube r (T + Ct), ΦW η) / (M_nat : ℝ) =
          (2 / (M_nat : ℝ)) * ∫ η in boxCube r (T + Ct), ΦW η by ring]
      have hintW_nonneg : 0 ≤ ∫ η in boxCube r (T + Ct), ΦW η :=
        integral_nonneg hΦW_nonneg
      exact hint_le_vol.trans (hvol_le_int.trans
        (mul_le_mul_of_nonneg_right h2_div_M hintW_nonneg))
    have hintX_LT_le : (∫ ξ in LT, ΦX ξ) ≤ (ε₀ / 2) * ∫ ξ in boxCube r T, ΦW ξ := by
      have hpt_LT : ∀ ξ ∈ LT, ΦX ξ ≤ (ε₀ / 2) * ΦW ξ := fun ξ hξ ↦ by
        have hf_gt : U₀ < f ξ := not_le.mp hξ.2
        have hexp_gap : Real.exp (-c₁ * f ξ) ≤ (ε₀ / 2) * Real.exp (-4 * α * f ξ) := by
          have hlog_eps : Real.log (ε₀ / 2) = -Real.log (2 / ε₀) := by
            rw [← Real.log_inv, inv_div]
          have hexp_eps : ε₀ / 2 = Real.exp (-Real.log (2 / ε₀)) := by
            rw [← hlog_eps, Real.exp_log (by positivity)]
          rw [hexp_eps, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : (c₁ / 2) * U₀ ≤ (c₁ - 4 * α) * f ξ := by
            calc
              (c₁ / 2) * U₀ ≤ (c₁ / 2) * f ξ :=
                mul_le_mul_of_nonneg_left hf_gt.le (by positivity)
              _ ≤ (c₁ - 4 * α) * f ξ :=
                mul_le_mul_of_nonneg_right (by linarith) (cosinePhaseSum_nonneg _)
          have h2 : (c₁ / 2) * U₀ = Real.log (2 / ε₀) := by
            dsimp [U₀]
            field_simp [hc₁_pos.ne']
          linarith
        calc
          ΦX ξ ≤ Real.exp (-c₁ * f ξ) :=
            cubeCosineSum_le_exp hα₀_pos.le (by linarith) z a c (θOf ξ)
          _ ≤ (ε₀ / 2) * Real.exp (-4 * α * f ξ) := hexp_gap
          _ ≤ (ε₀ / 2) * ΦW ξ := mul_le_mul_of_nonneg_left
              (cubeCosineSum_symm_ge_exp hα_pos.le (hα_le16.trans (by norm_num)) d (θOf ξ))
              (by positivity)
      calc
        (∫ ξ in LT, ΦX ξ) ≤ ∫ ξ in LT, (ε₀ / 2) * ΦW ξ :=
          setIntegral_mono_on (hintX_BT.mono_set hLT_sub)
            ((hintW_BT.mono_set hLT_sub).const_mul _) hLT_meas hpt_LT
        _ = (ε₀ / 2) * ∫ ξ in LT, ΦW ξ := integral_const_mul _ _
        _ ≤ (ε₀ / 2) * ∫ ξ in boxCube r T, ΦW ξ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hintW_BT (Eventually.of_forall hΦW_nonneg)
              hLT_sub.eventuallySubset)
            (by positivity)
    have hsplit_int : (∫ ξ in boxCube r T, ΦX ξ) = (∫ ξ in ET, ΦX ξ) + (∫ ξ in LT, ΦX ξ) := by
      rw [← hunion_BT, setIntegral_union hdisj_BT hLT_meas
        (hintX_BT.mono_set hET_sub) (hintX_BT.mono_set hLT_sub)]
    have hsum_int : (∫ ξ in boxCube r T, ΦX ξ) ≤
        (ε₀ / 2) * (∫ η in boxCube r (T + Ct), ΦW η) +
          (ε₀ / 2) * (∫ ξ in boxCube r T, ΦW ξ) := by
      linarith [hsplit_int, hintX_ET_le, hintX_LT_le]
    have hmul_inv := mul_le_mul_of_nonneg_left hsum_int
      (by positivity : 0 ≤ ((2 * T) ^ r)⁻¹)
    have hTC_pos : 0 < T + Ct := by linarith
    have hratio : ((2 * T) ^ r)⁻¹ * ((ε₀ / 2) * ∫ η in boxCube r (T + Ct), ΦW η) =
        (ε₀ / 2) * ((T + Ct) / T) ^ r *
          (((2 * (T + Ct)) ^ r)⁻¹ * ∫ η in boxCube r (T + Ct), ΦW η) := by
      have hpow1 : (2 * T) ^ r = (2 : ℝ) ^ r * T ^ r := mul_pow 2 T r
      have hpow2 : (2 * (T + Ct)) ^ r = (2 : ℝ) ^ r * (T + Ct) ^ r := mul_pow 2 (T + Ct) r
      have hpow3 : ((T + Ct) / T) ^ r = (T + Ct) ^ r / T ^ r := div_pow (T + Ct) T r
      rw [hpow1, hpow2, hpow3]
      have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
      have hTr : T ^ r ≠ 0 := by positivity
      have hTCr : (T + Ct) ^ r ≠ 0 := by positivity
      field_simp [h2r, hTr, hTCr]
    linarith [hmul_inv, hratio]
  have hlim_X := tendsto_box_cosine_average_eq_zero_prob hα₀_pos.le (by linarith) L_map z a c
  have hlim_W := tendsto_box_cosine_average_eq_zero_prob
    hα_pos.le (by linarith : 2 * α ≤ 1) L_map 0 (-d) d
  have hlim_W_shift : Tendsto (fun T : ℝ ↦
      ((2 * (T + Ct)) ^ r)⁻¹ * ∫ η in boxCube r (T + Ct), cubeCosineSum α 0 (-d) d (θOf η))
      atTop
      (𝓝 ((threePointCubeMeasure (Fin n) α).real
        {κ : Fin n → Fin 3 | L_map (fun j ↦ threePointEval 0 (-d j) (d j) (κ j)) = 0})) :=
    hlim_W.comp (tendsto_atTop_add_const_right atTop Ct tendsto_id)
  have hlim_ratio : Tendsto (fun T : ℝ ↦ ((T + Ct) / T) ^ r) atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℝ ↦ 1 + Ct * T⁻¹) atTop (𝓝 (1 + Ct * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simp only [mul_zero, add_zero] at h1
    have h1' : Tendsto (fun T : ℝ ↦ (T + Ct) / T) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      field_simp [hT.ne']
    simpa using h1'.pow r
  let PW : ℝ := (threePointCubeMeasure (Fin n) α).real
    {κ : Fin n → Fin 3 | L_map (fun j ↦ threePointEval 0 (-d j) (d j) (κ j)) = 0}
  have hlim_rhs : Tendsto (fun T : ℝ ↦
      (ε₀ / 2) * ((T + Ct) / T) ^ r *
        (((2 * (T + Ct)) ^ r)⁻¹ * ∫ η in boxCube r (T + Ct), cubeCosineSum α 0 (-d) d (θOf η)) +
      (ε₀ / 2) *
        (((2 * T) ^ r)⁻¹ * ∫ ξ in boxCube r T, cubeCosineSum α 0 (-d) d (θOf ξ)))
      atTop (𝓝 (ε₀ * PW)) := by
    have hcomb := (((tendsto_const_nhds (x := ε₀ / 2)).mul hlim_ratio).mul hlim_W_shift).add
      ((tendsto_const_nhds (x := ε₀ / 2)).mul hlim_W)
    change Tendsto _ atTop (𝓝 ((ε₀ / 2) * 1 * PW + (ε₀ / 2) * PW)) at hcomb
    have hval : (ε₀ / 2) * 1 * PW + (ε₀ / 2) * PW = ε₀ * PW := by ring
    rwa [hval] at hcomb
  refine le_of_tendsto_of_tendsto (b := atTop) hlim_X hlim_rhs ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact hbox_bound T hT

end RelativeAntiConcentration

end ProbabilityTheory
