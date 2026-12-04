module

public import PaperLib.NumberTheory.Pretentious.CharacterDistance
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount
import PaperLib.NumberTheory.Pretentious.HalaszBound
import PaperLib.NumberTheory.Pretentious.MajorArcs
import PaperLib.NumberTheory.Pretentious.PolyaFourier
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.DirichletCharacter.PartialSum

/-!
# Pretentious Pólya–Vinogradov Reduction

Layer 3 Granville–Soundararajan / Granville–Mangerel pretentious Pólya–Vinogradov reduction:
* `DirichletCharacter.exists_primitive_opposite_parity_maxCharSum_le`: for any primitive
  complex Dirichlet character $\chi \pmod q$ with large maximal character sum
  $M(\chi) \ge \sqrt{q}\,\frac{\log q}{R}$ ($1 \le R \le (\log q)^{3/8}$), there exist a
  modulus $1 \le m \le R^2 (\log\log q)^4$, a primitive character $\xi \pmod m$ of opposite
  parity $\xi(-1) = -\chi(-1)$, and $1 \le N \le q$ such that
  $$M(\chi) \le A \frac{\sqrt{qm}}{\varphi(m)} \Bigl\|\sum_{1 \le n \le N}
  \frac{\chi(n)\overline{\xi(n)}}{n}\Bigr\|.$$
* `DirichletCharacter.exists_primitive_opposite_parity_maxCharSum_le_of_rpow`: power-saving
  specialization for $M(\chi) \ge \sqrt{q}\,(\log q)^{1 - 1/g}$ with $g \ge 3$.

## Main declarations

* `DirichletCharacter.exists_primitive_opposite_parity_maxCharSum_le`
* `DirichletCharacter.exists_primitive_opposite_parity_maxCharSum_le_of_rpow`
-/

@[expose] public section

open scoped BigOperators

namespace DirichletCharacter

private lemma changeLevel_mul_inv_apply {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ r) (n : ℕ) :
    ((χ.changeLevel (dvd_mul_right q r)) * (ξ.changeLevel (dvd_mul_left r q))⁻¹)
        (n : ZMod (q * r)) = χ n * ξ⁻¹ n := by
  by_cases hn : n.Coprime (q * r)
  · have hcop_qr : IsCoprime (n : ℤ) ((q * r : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hn
    rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv', ← Int.cast_natCast n,
      changeLevel_eq_cast_of_dvd' χ (dvd_mul_right q r) hcop_qr,
      changeLevel_eq_cast_of_dvd' ξ (dvd_mul_left r q) hcop_qr, MulChar.inv_apply_eq_inv']
    simp only [Int.cast_natCast]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    rcases not_and_or.mp (mt Nat.coprime_mul_iff_right.mpr hn) with hq | hr
    · rw [MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [MulChar.map_nonunit ξ⁻¹ (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

private lemma nonexceptional_majorArc_sup_le :
    ∃ Q_hal : ℕ, 3 ≤ Q_hal ∧ ∀ {q r₀ N : ℕ} [NeZero q],
      Q_hal ≤ q → 1 ≤ r₀ → (r₀ : ℝ) ≤ (Real.log q) ^ 2 →
      ∀ (hN1 : 1 ≤ N), N ≤ q →
      Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) ≤ ((N / r₀ : ℕ) : ℝ) →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∃ S_exc : Finset ((r : ℕ) × DirichletCharacter ℂ r), S_exc.card ≤ 12000 ∧
        ∀ r ∈ r₀.divisors, ∀ ξ ∈ primitiveFinset ℂ r, ⟨r, ξ⟩ ∉ S_exc →
          (Finset.Icc (max 1 (N / r₀)) N).sup'
            (Finset.nonempty_Icc.mpr (max_le hN1 (Nat.div_le_self N r₀)))
            (fun N' : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 N', χ n * ξ⁻¹ n / (n : ℂ)‖) ≤
            4 * (Real.log q) ^ (1 / 10 : ℝ) * Real.log (Real.log q) := by
  classical
  obtain ⟨Q₁, _, hcard_hal⟩ := Pretentious.card_halasz_exceptional_le
  obtain ⟨Q₂, _, hL_hal⟩ := Pretentious.norm_LFunction_le_of_not_halasz_exceptional
  refine ⟨max (max Q₁ Q₂) (max 3 ⌈Real.exp (Real.exp 20)⌉₊),
    le_trans (le_max_left 3 _) (le_max_right _ _),
    fun {q r₀ N} _ hq hr₀1 hr₀_le hN1 hNq hN_hal χ hχ ↦ ?_⟩
  have hq3 : 3 ≤ q := (le_max_left 3 _).trans ((le_max_right _ _).trans hq)
  have hQ₁q : Q₁ ≤ q := (le_max_left Q₁ Q₂).trans ((le_max_left _ _).trans hq)
  have hQ₂q : Q₂ ≤ q := (le_max_right Q₁ Q₂).trans ((le_max_left _ _).trans hq)
  let L : ℝ := Real.log q; let T₀ : ℝ := L ^ 2
  have hq_exp : Real.exp (Real.exp 20) ≤ q := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right 3 _).trans ((le_max_right _ _).trans hq))
  have hL_ge20 : Real.exp 20 ≤ L :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hq_exp)
  have hL_ge16 : 16 ≤ L := by linarith only [Real.add_one_le_exp (20 : ℝ), hL_ge20]
  have hL_sq_lt_q : L ^ 2 < q := by
    have hq_eq : (q : ℝ) = Real.exp L := (Real.exp_log (Nat.cast_pos.mpr (by omega))).symm
    have h3 : L ^ 3 / 6 ≤ Real.exp L := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp L (by linarith only [hL_ge16]) 3
    rw [hq_eq]
    have : 6 < L := by linarith only [hL_ge16]
    nlinarith only [this, hL_ge16, h3]
  let x_k : ℕ → ℝ := fun k ↦
    max (Real.exp (L ^ (1 / 2 : ℝ))) (Real.exp (L ^ ((20 / 21 : ℝ) ^ (k + 1))))
  let y_k : ℕ → ℝ := fun k ↦ Real.exp (L ^ ((20 / 21 : ℝ) ^ k))
  let S_k : ℕ → Finset ((r : ℕ) × DirichletCharacter ℂ r) := fun k ↦
    (r₀.divisors.sigma (primitiveFinset ℂ)).filter fun p ↦ ∃ τ ∈ Set.Icc (-T₀) T₀,
      Pretentious.distanceSq (Pretentious.dirichletTwist χ 0)
        (Pretentious.dirichletTwist p.2 (-τ)) (x_k k) ≤
        (19 / 20 : ℝ) * ∑ pr ∈ Pretentious.primesInRange 0 (x_k k), (1 : ℝ) / pr
  let S_exc := (Finset.range 15).biUnion S_k
  have hS_card : S_exc.card ≤ 12000 := Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ ↦ 800) fun k _ ↦
      hcard_hal hQ₁q hr₀1 hr₀_le χ (le_max_left _ _) (by positivity) le_rfl _
        (Finset.filter_subset _ _) fun p hp ↦ (Finset.mem_filter.mp hp).2).trans (by simp))
  refine ⟨S_exc, hS_card, fun r hr ξ hξ hnot ↦ ?_⟩
  have hr_dvd := Nat.dvd_of_mem_divisors hr; have hr1 := Nat.pos_of_dvd_of_pos hr_dvd hr₀1
  have : NeZero r := ⟨by omega⟩; have : NeZero (q * r) := ⟨by positivity⟩
  have hr_lt_q : r < q := by
    exact_mod_cast (Nat.cast_le (α := ℝ).mpr (Nat.le_of_dvd hr₀1 hr_dvd)).trans_lt
      (hr₀_le.trans_lt hL_sq_lt_q)
  rw [Finset.sup'_le_iff]; intro N' hN'; rcases Finset.mem_Icc.mp hN' with ⟨hN'_lo, hN'_hi⟩
  have hN'_ge_exp : Real.exp (L ^ (1 / 2 : ℝ)) ≤ (N' : ℝ) :=
    hN_hal.trans (by exact_mod_cast (le_max_right 1 (N / r₀)).trans hN'_lo)
  have hN'_le_q : (N' : ℝ) ≤ q := by exact_mod_cast hN'_hi.trans hNq
  have hlogN'_ge : L ^ (1 / 2 : ℝ) ≤ Real.log N' :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hN'_ge_exp)
  have hsqrtL_ge4 : 4 ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by linarith only [hL_ge16])]
    linarith only [hL_ge16]
  have hN'3 : 3 ≤ N' := by exact_mod_cast (by
    linarith only [hsqrtL_ge4, Real.add_one_le_exp (L ^ (1 / 2 : ℝ))] :
    (3 : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ))).trans hN'_ge_exp
  let Kset := (Finset.range 15).filter fun k ↦ (N' : ℝ) ≤ y_k k
  have h0_mem : 0 ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), by
    simpa [y_k, L] using (Real.exp_log (Nat.cast_pos.mpr (by omega : 0 < q))).symm ▸ hN'_le_q⟩
  let k := Kset.max' ⟨0, h0_mem⟩; have hk_mem := Finset.max'_mem Kset ⟨0, h0_mem⟩
  have hk15 : k < 15 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hxk_le : x_k k ≤ (N' : ℝ) := max_le hN'_ge_exp <| by
    by_cases hk14 : k = 14
    · rw [hk14]; exact (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le
        (by linarith only [hL_ge16]) (by norm_num))).trans hN'_ge_exp
    · have hnot1 : k + 1 ∉ Kset := fun h ↦ by have := Finset.le_max' Kset (k + 1) h; omega
      exact (not_le.mp fun hle ↦
        hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)).le
  have hll_ratio : Real.log (Real.log N') ≤ (21 / 20 : ℝ) * Real.log (Real.log (x_k k)) := by
    have h1 := (Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (Finset.mem_filter.mp hk_mem).2).trans_eq (Real.log_exp _)
    have h2 : L ^ ((20 / 21 : ℝ) ^ (k + 1)) ≤ Real.log (x_k k) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) (le_max_right _ _))
    have h3 := Real.log_le_log (by linarith only [hsqrtL_ge4, hlogN'_ge]) h1
    have h4 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith only [hL_ge16]) _) h2
    rw [Real.log_rpow (by linarith only [hL_ge16])] at h3 h4; rw [pow_succ'] at h4
    linarith only [h3, mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 21 / 20)]
  let ψ := (χ.changeLevel (dvd_mul_right q r)) * (ξ.changeLevel (dvd_mul_left r q))⁻¹
  have hL_bd : ∀ t ∈ Set.Icc (-T₀) T₀,
      ‖ψ.LFunction (1 + 1 / Real.log N' + Complex.I * t)‖ ≤ L ^ (1 / 10 : ℝ) :=
    fun t ht ↦ by
    have hnot_k : ⟨r, ξ⟩ ∉ S_k k :=
      fun hmem ↦ hnot (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk15, hmem⟩)
    have hdist : (19 / 20 : ℝ) *
          ∑ pr ∈ Pretentious.primesInRange 0 (x_k k), (1 : ℝ) / pr ≤
        Pretentious.distanceSq (Pretentious.dirichletTwist χ 0)
          (Pretentious.dirichletTwist ξ t) (x_k k) := by
      by_contra! hlt; exact hnot_k (Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hr, hξ⟩,
        ⟨-t, ⟨by linarith only [ht.2], by linarith only [ht.1]⟩, by simpa using hlt.le⟩⟩)
    exact (hL_hal hQ₂q hr_lt_q χ ξ hχ (le_max_left _ _) hxk_le hll_ratio hdist).trans
      (Real.rpow_le_rpow (by linarith only [hsqrtL_ge4, hlogN'_ge])
        (Real.log_le_log (by positivity) hN'_le_q) (by norm_num))
  have hperron := Pretentious.norm_sum_Icc_div_le_of_LFunction_bound ψ hN'3
    (one_le_pow₀ (by linarith only [hL_ge16]))
    (Real.rpow_nonneg (by linarith only [hL_ge16]) _) hL_bd
  dsimp only [ψ] at hperron
  simp_rw [changeLevel_mul_inv_apply] at hperron
  refine hperron.trans ?_
  have hlogN'_le_L : Real.log N' ≤ L := Real.log_le_log (by positivity) hN'_le_q
  have hlog_prod : Real.log (T₀ * Real.log N') ≤ 3 * Real.log L :=
    (Real.log_le_log
      (mul_pos (by dsimp [T₀]; positivity) (by linarith only [hsqrtL_ge4, hlogN'_ge]))
      (show T₀ * Real.log N' ≤ L ^ 3 by
        calc T₀ * Real.log N' ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hlogN'_le_L (sq_nonneg L)
          _ = L ^ 3 := by ring)).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  have hL10 : 1 ≤ L ^ (1 / 10 : ℝ) :=
    Real.one_le_rpow (by linarith only [hL_ge16]) (by norm_num)
  have hlogL20 : 20 ≤ Real.log L :=
    (Real.log_exp 20).symm.trans_le (Real.log_le_log (Real.exp_pos 20) hL_ge20)
  have hrem_4 : 2 * (Real.log N' + 2) / T₀ + 2 ≤ 4 := by
    have hdiv : 2 * (Real.log N' + 2) / T₀ ≤ 2 := by
      rw [div_le_iff₀ (by dsimp [T₀]; positivity)]
      have h1 : 2 * (L + 2) ≤ 2 * L ^ 2 := by nlinarith only [hL_ge16]
      dsimp [T₀]; linarith only [hlogN'_le_L, h1]
    linarith only [hdiv]
  have h4_le : 4 ≤ 1 / 2 * Real.log L * L ^ (1 / 10 : ℝ) :=
    (by linarith only [hlogL20] : (4 : ℝ) ≤ 1 / 2 * Real.log L).trans
      (le_mul_of_one_le_right (by positivity) hL10)
  have h2_le : 2 ≤ 1 / 2 * Real.log L := by linarith only [hlogL20]
  rw [add_assoc]; calc
    L ^ (1 / 10 : ℝ) * (Real.log (T₀ * Real.log N') + 2) + (2 * (Real.log N' + 2) / T₀ + 2)
        ≤ L ^ (1 / 10 : ℝ) * (3 * Real.log L + 1 / 2 * Real.log L) +
            1 / 2 * Real.log L * L ^ (1 / 10 : ℝ) := by gcongr; exact hrem_4.trans h4_le
      _ = 4 * L ^ (1 / 10 : ℝ) * Real.log L := by ring

/-- **Pretentious Pólya–Vinogradov reduction**: there exist absolute constants $A > 0$ and
$Q_0 \ge 3$ such that for every primitive complex Dirichlet character $\chi$ of modulus
$q \ge Q_0$ and every $1 \le R \le (\log q)^{3/8}$ satisfying
$M(\chi) \ge \sqrt{q}\,\frac{\log q}{R}$, there exist a modulus $1 \le m \le R^2 (\log\log q)^4$,
a primitive Dirichlet character $\xi \pmod m$ of opposite parity $\xi(-1) = -\chi(-1)$, and a
cutoff $1 \le N \le q$ such that
$$M(\chi) \le A \frac{\sqrt{qm}}{\varphi(m)} \Bigl\|\sum_{1 \le n \le N}
\frac{\chi(n)\overline{\xi(n)}}{n}\Bigr\|.$$ -/
theorem exists_primitive_opposite_parity_maxCharSum_le :
    ∃ A : ℝ, 0 < A ∧ ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ {q : ℕ} [NeZero q], Q₀ ≤ q → ∀ (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive →
        ∀ {R : ℝ}, 1 ≤ R → R ≤ (Real.log q) ^ (3 / 8 : ℝ) →
          Real.sqrt q * (Real.log q / R) ≤ χ.maxCharSum →
          ∃ (m N : ℕ) (_hm : NeZero m) (ξ : DirichletCharacter ℂ m),
            ξ.IsPrimitive ∧ (m : ℝ) ≤ R ^ 2 * (Real.log (Real.log q)) ^ 4 ∧
            ξ (-1) = -χ (-1) ∧ 1 ≤ N ∧ N ≤ q ∧
            χ.maxCharSum ≤ A * (Real.sqrt ((q : ℝ) * m) / (m.totient : ℝ)) *
              ‖∑ n ∈ Finset.Icc 1 N, χ n * starRingEnd ℂ (ξ n) / (n : ℂ)‖ := by
  classical
  obtain ⟨Q_hal, hQ_hal, hmajor_nonexc⟩ := nonexceptional_majorArc_sup_le
  let C_div : ℝ := Nat.divisorRpowBoundConst (1 / 20 : ℝ)
  have hC_div_pos : 0 < C_div := Nat.divisorRpowBoundConst_pos (by norm_num)
  let L₀ : ℝ := (2 ^ 60 : ℝ) * (C_div + 1)
  let Q₀ := max Q_hal (max 16 ⌈Real.exp (Real.exp L₀)⌉₊)
  refine ⟨64000, by norm_num, Q₀, le_trans hQ_hal (le_max_left _ _),
    fun {q} _ hq χ hχ {R} hR1 hR_up hM_ge ↦ ?_⟩
  have hQ_hal_q : Q_hal ≤ q := (le_max_left _ _).trans hq
  have hq16 : 16 ≤ q := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let L : ℝ := Real.log q; let ℓ : ℝ := Real.log L
  have hℓ_ge : L₀ ≤ ℓ := (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
    ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hq))))))
  have hℓ_ge60 : (2 ^ 60 : ℝ) ≤ ℓ :=
    (le_mul_of_one_le_right (by positivity) (by linarith only [hC_div_pos])).trans hℓ_ge
  have hℓ_pos : 0 < ℓ := by linarith only [hℓ_ge60]
  have hL_eq : L = Real.exp ℓ :=
    (Real.exp_log (Real.log_pos (by exact_mod_cast (by omega : 1 < q)))).symm
  have hL_exp (c : ℝ) : Real.exp (c * ℓ) = L ^ c := by rw [hL_eq, ← Real.exp_mul]; ring_nf
  have hL_ge20 : 20 ≤ L := by linarith only [Real.add_one_le_exp ℓ, hL_eq, hℓ_ge60]
  have hL_ge4 : 4 ≤ L := by linarith only [hL_ge20]
  have hL_pos : 0 < L := by linarith only [hL_ge20]
  have hpow2 : (ℓ / 2) ^ 2 / 2 ≤ L ^ (1 / 2 : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (ℓ / 2) (by positivity) 2
    rw [show Real.exp (ℓ / 2) = L ^ (1 / 2 : ℝ) by rw [← hL_exp]; congr 1; ring] at h
    simpa [Nat.factorial] using h
  have hL18_bd : (2 ^ 53 : ℝ) * ℓ ≤ L ^ (1 / 8 : ℝ) := by
    have hpow := Real.pow_div_factorial_le_exp (ℓ / 8) (by positivity) 2
    rw [show ℓ / 8 = (1 / 8 : ℝ) * ℓ by ring, hL_exp, show ((2 : ℕ).factorial : ℝ) = 2 by
      norm_num] at hpow
    exact (mul_le_mul_of_nonneg_right (by linarith only [hℓ_ge60] : (2 ^ 53 : ℝ) ≤ ℓ / 128)
      hℓ_pos.le).trans_eq (by ring) |>.trans hpow
  have hL980_bd : 1600 * C_div * ℓ ^ 4 ≤ L ^ (9 / 80 : ℝ) := by
    have hpow := Real.pow_div_factorial_le_exp (9 / 80 * ℓ) (by positivity) 5
    rw [hL_exp, show ((5 : ℕ).factorial : ℝ) = 120 by norm_num] at hpow
    have hc : (1600 : ℝ) * C_div ≤ (9 / 80 : ℝ) ^ 5 / 120 * L₀ := calc
      (1600 : ℝ) * C_div ≤ ((9 / 80 : ℝ) ^ 5 / 120 * 2 ^ 60) * C_div :=
          mul_le_mul_of_nonneg_right (by norm_num) hC_div_pos.le
      _ ≤ ((9 / 80 : ℝ) ^ 5 / 120 * 2 ^ 60) * (C_div + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = (9 / 80 : ℝ) ^ 5 / 120 * L₀ := by dsimp [L₀]; ring
    calc 1600 * C_div * ℓ ^ 4 ≤ ((9 / 80 : ℝ) ^ 5 / 120 * ℓ) * ℓ ^ 4 :=
          mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hℓ_ge (by norm_num)))
            (by positivity)
      _ = (9 / 80 * ℓ) ^ 5 / 120 := by ring
      _ ≤ L ^ (9 / 80 : ℝ) := hpow
  have hL10_exp : L ^ 10 ≤ Real.exp (L ^ (1 / 2 : ℝ)) := by
    have h10 : 10 * ℓ ≤ L ^ (1 / 2 : ℝ) :=
      ((mul_le_mul_of_nonneg_right (by linarith only [hℓ_ge60] : (10 : ℝ) ≤ ℓ / 8)
        hℓ_pos.le).trans_eq (by ring)).trans hpow2
    simpa [Real.rpow_natCast] using (hL_exp 10).symm.trans_le (Real.exp_le_exp.mpr h10)
  have hsqrtL_ge10 : 10 ≤ L ^ (1 / 2 : ℝ) :=
    (by nlinarith only [hℓ_ge60] : (10 : ℝ) ≤ (ℓ / 2) ^ 2 / 2).trans hpow2
  have hsqrtL_le_L4 : L ^ (1 / 2 : ℝ) ≤ L / 4 := by
    have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
      rw [← Real.rpow_add hL_pos]; norm_num
    nlinarith only [hsqrtL_ge10, hsq]
  have hexp_sq_lt_q : Real.exp (L ^ (1 / 2 : ℝ)) ^ 2 < q := by
    rw [← Real.exp_nat_mul, show (q : ℝ) = Real.exp L from (Real.exp_log hq_pos).symm]
    exact Real.exp_lt_exp.mpr (by push_cast; linarith only [hsqrtL_le_L4, hL_ge4])
  have hR_pos : 0 < R := by linarith only [hR1]
  have hLR_ge : L ^ (5 / 8 : ℝ) ≤ L / R := (le_div_iff₀ hR_pos).mpr
    ((mul_le_mul_of_nonneg_left hR_up (by positivity)).trans_eq
      (by rw [← Real.rpow_add hL_pos]; norm_num))
  have hM_pos : 0 < χ.maxCharSum := lt_of_lt_of_le (by positivity) hM_ge
  have h58 : L ^ (5 / 8 : ℝ) = L ^ (1 / 2 : ℝ) * L ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hL_pos]; norm_num
  have h24sqrt : 24 * Real.sqrt q ≤ χ.maxCharSum := by
    have h24 : (24 : ℝ) ≤ L ^ (5 / 8 : ℝ) := by
      rw [h58]
      exact (by linarith only [hL18_bd, hℓ_ge60] : (24 : ℝ) ≤ 10 * L ^ (1 / 8 : ℝ)).trans
        (mul_le_mul_of_nonneg_right hsqrtL_ge10 (by positivity))
    exact (by rw [mul_comm] : 24 * Real.sqrt q = Real.sqrt q * 24).trans_le
      ((mul_le_mul_of_nonneg_left (h24.trans hLR_ge) (Real.sqrt_nonneg _)).trans hM_ge)
  obtain ⟨t, _, ht_eq⟩ := χ.exists_mem_Icc_norm_sum_eq_maxCharSum (by omega)
  have hpolya := polya_fourier_bound (by omega) hχ t; rw [ht_eq] at hpolya
  by_cases hconst : (1 / 4 : ℝ) * χ.maxCharSum ≤
      (Real.sqrt q / (2 * Real.pi)) * ‖1 - χ⁻¹ (-1)‖ *
        ‖∑ h ∈ Finset.Icc 1 q, χ h / (h : ℂ)‖
  · have h1m_ne : 1 - χ⁻¹ (-1) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, mul_zero, zero_mul] at hconst; linarith only [hconst, hM_pos]
    have hχ_m1 : χ (-1) = -1 := by
      rcases sq_eq_one_iff.mp (by rw [sq, ← map_mul]; norm_num : χ (-1) ^ 2 = 1) with h1 | hm1
      · exact absurd (by rw [inv_apply_eq_conj, h1, map_one, sub_self]) h1m_ne
      · exact hm1
    have h1m_le : ‖1 - χ⁻¹ (-1)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [χ⁻¹.norm_le_one (-1)])
    have hle_sum : χ.maxCharSum ≤ 64000 * (Real.sqrt ((q : ℝ) * (1 : ℕ)) /
        ((1 : ℕ).totient : ℝ)) *
        ‖∑ n ∈ Finset.Icc 1 q,
          χ n * starRingEnd ℂ ((1 : DirichletCharacter ℂ 1) n) / (n : ℂ)‖ := by
      rw [show ∑ n ∈ Finset.Icc 1 q, χ n * starRingEnd ℂ ((1 : DirichletCharacter ℂ 1) n) /
          (n : ℂ) = ∑ h ∈ Finset.Icc 1 q, χ h / (h : ℂ) from
          Finset.sum_congr rfl fun n _ ↦ by
          have h1z : (n : ZMod 1) = 1 := Subsingleton.elim _ _; simp [h1z],
        Nat.cast_one, mul_one, Nat.totient_one, Nat.cast_one, div_one]
      have hstep : (Real.sqrt q / (2 * Real.pi)) * ‖1 - χ⁻¹ (-1)‖ ≤ 2 * Real.sqrt q :=
        (mul_le_mul (div_le_self (Real.sqrt_nonneg _) (by linarith only [Real.pi_gt_three]))
          h1m_le (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
      have hnn : (0 : ℝ) ≤ Real.sqrt q * ‖∑ h ∈ Finset.Icc 1 q, χ h / (h : ℂ)‖ := by
        positivity
      calc χ.maxCharSum ≤ 4 * ((Real.sqrt q / (2 * Real.pi)) * ‖1 - χ⁻¹ (-1)‖ *
              ‖∑ h ∈ Finset.Icc 1 q, χ h / (h : ℂ)‖) := by linarith only [hconst]
        _ ≤ 4 * (2 * Real.sqrt q * ‖∑ h ∈ Finset.Icc 1 q, χ h / (h : ℂ)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep (norm_nonneg _))
              (by norm_num)
        _ ≤ 64000 * Real.sqrt q * ‖∑ h ∈ Finset.Icc 1 q, χ h / (h : ℂ)‖ := by
            linarith only [hnn]
    refine ⟨1, q, inferInstance, 1, isPrimitive_one_level_one,
      ?_, ?_, by omega, le_rfl, hle_sum⟩
    · exact (by norm_num : ((1 : ℕ) : ℝ) ≤ 1 * 1).trans (mul_le_mul (one_le_pow₀ hR1)
        (one_le_pow₀ (by linarith only [hℓ_ge60])) zero_le_one (by positivity))
    · have h1z : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _; rw [h1z, map_one, hχ_m1, neg_neg]
  · push Not at hconst
    have hfour_lb : (1 / 2 : ℝ) * χ.maxCharSum ≤ (Real.sqrt q / (2 * Real.pi)) *
        ‖∑ h ∈ Finset.Icc 1 q, (χ⁻¹ h / (h : ℂ)) *
          (CircleMethod.stdExp ((h : ℝ) * ((t : ℝ) / q)) -
            χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * ((t : ℝ) / q))))‖ := by
      linarith only [hpolya, hconst, h24sqrt]
    have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    have hmain_M_lb : Real.pi * (χ.maxCharSum / Real.sqrt q) ≤
        ‖∑ h ∈ Finset.Icc 1 q, (χ⁻¹ h / (h : ℂ)) *
          (CircleMethod.stdExp ((h : ℝ) * ((t : ℝ) / q)) -
            χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * ((t : ℝ) / q))))‖ := by
      have hdiv := div_le_div_of_nonneg_right hfour_lb
        (div_nonneg hsqrt_pos.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
      rw [mul_div_cancel_left₀ _ (by positivity)] at hdiv
      exact hdiv.trans_eq' (by field_simp [hsqrt_pos.ne'])
    have hLR_le_M : L / R ≤ χ.maxCharSum / Real.sqrt q :=
      (le_div_iff₀ hsqrt_pos).mpr (by linarith only [hM_ge])
    have hfour_LR : 3 * (L / R) ≤
        ‖∑ h ∈ Finset.Icc 1 q, (χ⁻¹ h / (h : ℂ)) *
          (CircleMethod.stdExp ((h : ℝ) * ((t : ℝ) / q)) -
            χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * ((t : ℝ) / q))))‖ :=
      (mul_le_mul Real.pi_gt_three.le hLR_le_M (by positivity) (by positivity)).trans hmain_M_lb
    let R₀ : ℕ := ⌊R ^ 2 * ℓ ^ 4⌋₊
    have hprod256 : (256 : ℝ) ≤ R ^ 2 * ℓ ^ 4 :=
      (by norm_num : (256 : ℝ) = 1 * 256).trans_le
      (mul_le_mul (one_le_pow₀ hR1) ((by norm_num : (256 : ℝ) = 4 ^ 4).trans_le
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hℓ_ge60]) 4))
        (by norm_num) (by positivity))
    have hR₀_ge256 : 256 ≤ R₀ := Nat.le_floor hprod256
    have hR₀_le_real : (R₀ : ℝ) ≤ R ^ 2 * ℓ ^ 4 := Nat.floor_le (by positivity)
    have hR₀_ge_half : (1 / 2 : ℝ) * (R ^ 2 * ℓ ^ 4) ≤ R₀ := by
      linarith only [Nat.lt_floor_add_one (R ^ 2 * ℓ ^ 4), hprod256]
    have hR₀_le_L2 : (R₀ : ℝ) ≤ L ^ 2 := by
      have hR2 : R ^ 2 ≤ L ^ (3 / 4 : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hR_up 2).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num)
      have hℓ4 : ℓ ^ 4 ≤ L ^ (1 / 2 : ℝ) := calc
        ℓ ^ 4 ≤ (L ^ (1 / 8 : ℝ)) ^ 4 :=
          pow_le_pow_left₀ hℓ_pos.le (by linarith only [hL18_bd, hℓ_ge60]) 4
        _ = (L ^ (1 / 8 : ℝ)) ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ 4).symm
        _ = L ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hL_pos.le]; norm_num
      have hmul := (mul_le_mul hR2 hℓ4 (by positivity) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hL_pos])
      exact hR₀_le_real.trans (hmul.trans ((Real.rpow_le_rpow_of_exponent_le
        (by linarith only [hL_ge4]) (by norm_num : (3 / 4 + 1 / 2 : ℝ) ≤ 2)).trans_eq
        (Real.rpow_natCast L 2)))
    let U : ℕ := ⌈(R₀ : ℝ) ^ 2 * L ^ 2 * (Real.exp (L ^ (1 / 2 : ℝ)) + 2)⌉₊
    have hU_ge : (R₀ : ℝ) ^ 2 * L ^ 2 * (Real.exp (L ^ (1 / 2 : ℝ)) + 2) ≤ U :=
      Nat.le_ceil _
    have hU16 : 16 ≤ U := (Nat.cast_le (α := ℝ)).mp <| by
      have hL_sq : (16 : ℝ) ≤ L ^ 2 :=
        (by norm_num : (16 : ℝ) = 4 ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hL_ge4 2)
      exact_mod_cast ((by ring : (16 : ℝ) = 1 * 16 * 1).trans_le (mul_le_mul (mul_le_mul
        (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ R₀))) hL_sq
        (by norm_num) (by positivity))
        (by linarith only [Real.exp_pos (L ^ (1 / 2 : ℝ))]) (by norm_num) (by positivity))).trans
        hU_ge
    have hU_le_exp2 : (U : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ)) ^ 2 := by
      have hprod_le : (R₀ : ℝ) ^ 2 * L ^ 2 ≤ L ^ 6 := (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hR₀_le_L2 2) (sq_nonneg L)).trans_eq (by ring)
      have h2e : Real.exp (L ^ (1 / 2 : ℝ)) + 2 ≤ 2 * Real.exp (L ^ (1 / 2 : ℝ)) := by
        linarith only [Real.add_one_le_exp (L ^ (1 / 2 : ℝ)), hsqrtL_ge10]
      have hL6_10 : L ^ 6 * 2 + 1 ≤ L ^ 10 :=
        (by linarith only [one_le_pow₀ (by linarith only [hL_ge4] : (1 : ℝ) ≤ L) (n := 6)] :
          L ^ 6 * 2 + 1 ≤ L ^ 6 * 3).trans ((mul_le_mul_of_nonneg_left
          ((by norm_num : (3 : ℝ) ≤ 4 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hL_ge4 4))
          (by positivity)).trans_eq (by ring))
      calc (U : ℝ) ≤ (R₀ : ℝ) ^ 2 * L ^ 2 * (Real.exp (L ^ (1 / 2 : ℝ)) + 2) + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le
        _ ≤ L ^ 6 * (2 * Real.exp (L ^ (1 / 2 : ℝ))) + 1 := by gcongr
        _ ≤ (L ^ 6 * 2 + 1) * Real.exp (L ^ (1 / 2 : ℝ)) := by
            linarith only [Real.add_one_le_exp (L ^ (1 / 2 : ℝ)), hsqrtL_ge10]
        _ ≤ L ^ 10 * Real.exp (L ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hL6_10 (Real.exp_pos _).le
        _ ≤ Real.exp (L ^ (1 / 2 : ℝ)) ^ 2 :=
            (mul_le_mul_of_nonneg_right hL10_exp (Real.exp_pos _).le).trans_eq (sq _).symm
    have hUq : U < q := by exact_mod_cast hU_le_exp2.trans_lt hexp_sq_lt_q
    have hR₀_cube : 2 * (R₀ : ℝ) ^ 3 * L ^ 2 ≤ (U : ℝ) := by
      have hL8 : (2 : ℝ) ≤ L ^ 8 :=
        (by norm_num : (2 : ℝ) ≤ 4 ^ 8).trans (pow_le_pow_left₀ (by norm_num) hL_ge4 8)
      have h2R₀ : 2 * (R₀ : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ)) + 2 := calc
        2 * (R₀ : ℝ) ≤ 2 * L ^ 2 := by linarith only [hR₀_le_L2]
        _ ≤ L ^ 8 * L ^ 2 := mul_le_mul_of_nonneg_right hL8 (sq_nonneg L)
        _ = L ^ 10 := by ring
        _ ≤ Real.exp (L ^ (1 / 2 : ℝ)) + 2 := by linarith only [hL10_exp]
      calc 2 * (R₀ : ℝ) ^ 3 * L ^ 2 = (R₀ : ℝ) ^ 2 * L ^ 2 * (2 * R₀) := by ring
        _ ≤ (R₀ : ℝ) ^ 2 * L ^ 2 * (Real.exp (L ^ (1 / 2 : ℝ)) + 2) :=
            mul_le_mul_of_nonneg_left h2R₀ (by positivity)
        _ ≤ U := hU_ge
    have hq_halasz : (R₀ : ℝ) * (Real.exp (L ^ (1 / 2 : ℝ)) + 2) ≤ q := by
      have h1 : (1 : ℝ) ≤ (R₀ : ℝ) * L ^ 2 :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ R₀))
          (one_le_pow₀ (by linarith only [hL_ge4]))
      calc (R₀ : ℝ) * (Real.exp (L ^ (1 / 2 : ℝ)) + 2)
          ≤ ((R₀ : ℝ) * L ^ 2) * ((R₀ : ℝ) * (Real.exp (L ^ (1 / 2 : ℝ)) + 2)) :=
            le_mul_of_one_le_left (by positivity) h1
        _ = (R₀ : ℝ) ^ 2 * L ^ 2 * (Real.exp (L ^ (1 / 2 : ℝ)) + 2) := by ring
        _ ≤ U := hU_ge
        _ ≤ q := by exact_mod_cast hUq.le
    have hlogU_ge : L ^ (1 / 2 : ℝ) ≤ Real.log U := (Real.log_exp _).symm.trans_le
      (Real.log_le_log (Real.exp_pos _) ((by linarith only [Real.exp_pos (L ^ (1 / 2 : ℝ))] :
        Real.exp (L ^ (1 / 2 : ℝ)) ≤ Real.exp (L ^ (1 / 2 : ℝ)) + 2).trans
        ((le_mul_of_one_le_left
        (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast
        (by omega : 1 ≤ R₀))) (one_le_pow₀ (by linarith only [hL_ge4])))).trans hU_ge)))
    have hlogU_le : Real.log U ≤ 2 * L ^ (1 / 2 : ℝ) := by
      have h := Real.log_le_log (by positivity) hU_le_exp2; rwa [Real.log_pow, Real.log_exp] at h
    have hE_le : 2 ^ 45 * ((Real.log R₀ + ℓ + 1) * ((L + 1) / Real.log U + 1) +
        (L + 1) * ℓ / Real.sqrt R₀ + 1) ≤ (1 / 10 : ℝ) * (L / R) := by
      have hlogR₀_le : Real.log R₀ ≤ 2 * ℓ :=
        (Real.log_le_log (by positivity) hR₀_le_L2).trans_eq (by rw [Real.log_pow]; ring)
      have hdivU : (L + 1) / Real.log U + 1 ≤ 2 * L ^ (1 / 2 : ℝ) := by
        have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
          rw [← Real.rpow_add hL_pos]; norm_num
        rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith only [hsqrtL_ge10, hlogU_ge])]
        calc L + 1 ≤ 2 * L - L ^ (1 / 2 : ℝ) := by linarith only [hsqrtL_le_L4, hsqrtL_ge10]
          _ = (2 * L ^ (1 / 2 : ℝ) - 1) * L ^ (1 / 2 : ℝ) := by
              rw [sub_mul, mul_assoc, hsq, one_mul]
          _ ≤ (2 * L ^ (1 / 2 : ℝ) - 1) * Real.log U :=
              mul_le_mul_of_nonneg_left hlogU_ge (by linarith only [hsqrtL_ge10])
      have hterm1 := mul_le_mul (by linarith only [hlogR₀_le, hℓ_ge60] :
        Real.log R₀ + ℓ + 1 ≤ 4 * ℓ) hdivU (by positivity) (by positivity)
      have hterm1_LR : 2 ^ 45 * ((Real.log R₀ + ℓ + 1) * ((L + 1) / Real.log U + 1) + 1) ≤
          (1 / 20 : ℝ) * (L / R) := by
        have h1a : 2 ^ 45 * ((4 * ℓ) * (2 * L ^ (1 / 2 : ℝ)) + 1) ≤
            ((2 ^ 48 + 2 ^ 45 : ℝ) * ℓ) * L ^ (1 / 2 : ℝ) := by
          have := one_le_mul_of_one_le_of_one_le (by linarith only [hℓ_ge60] : 1 ≤ ℓ)
            (by linarith only [hsqrtL_ge10] : 1 ≤ L ^ (1 / 2 : ℝ))
          linarith only [this]
        have h1 : 2 ^ 45 * ((4 * ℓ) * (2 * L ^ (1 / 2 : ℝ)) + 1) ≤
            (1 / 20 : ℝ) * L ^ (5 / 8 : ℝ) := by
          have hcoef : (2 ^ 48 + 2 ^ 45 : ℝ) * ℓ ≤ (1 / 20 : ℝ) * L ^ (1 / 8 : ℝ) := by
            nlinarith only [hL18_bd, hℓ_pos]
          rw [h58]
          exact h1a.trans ((mul_le_mul_of_nonneg_right hcoef (by positivity)).trans_eq (by ring))
        exact (mul_le_mul_of_nonneg_left (add_le_add hterm1 le_rfl)
          (by norm_num : (0 : ℝ) ≤ 2 ^ 45)).trans
          (h1.trans (mul_le_mul_of_nonneg_left hLR_ge (by norm_num)))
      have hsqrtR₀_lb : (1 / 2 : ℝ) * R * ℓ ^ 2 ≤ Real.sqrt R₀ :=
        Real.le_sqrt (by positivity) (by positivity) |>.mpr (by linarith only [hR₀_ge_half,
          show ((1 / 2 : ℝ) * R * ℓ ^ 2) ^ 2 = (1 / 4 : ℝ) * (R ^ 2 * ℓ ^ 4) by ring])
      have hterm2_LR : 2 ^ 45 * ((L + 1) * ℓ / Real.sqrt R₀) ≤ (1 / 20 : ℝ) * (L / R) := by
        have h1 : (L + 1) * ℓ / Real.sqrt R₀ ≤ 4 * (L / R) / ℓ := by
          rw [div_le_div_iff₀ (by positivity) hℓ_pos]
          calc (L + 1) * ℓ * ℓ ≤ (2 * L) * ℓ ^ 2 := by nlinarith only [hL_ge4, hℓ_pos]
            _ = 4 * (L / R) * ((1 / 2 : ℝ) * R * ℓ ^ 2) := by field_simp [hR_pos.ne']; ring
            _ ≤ 4 * (L / R) * Real.sqrt R₀ :=
                mul_le_mul_of_nonneg_left hsqrtR₀_lb (by positivity)
        have h2 : 2 ^ 45 * (4 * (L / R) / ℓ) ≤ (1 / 20 : ℝ) * (L / R) := by
          rw [show 2 ^ 45 * (4 * (L / R) / ℓ) = (2 ^ 47 / ℓ) * (L / R) by ring]
          exact mul_le_mul_of_nonneg_right
            ((div_le_iff₀ hℓ_pos).mpr (by linarith only [hℓ_ge60]))
            (by positivity)
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
      linarith only [hterm1_LR, hterm2_LR]
    have hlogU_tail : 2 * (Real.log U + 1) ≤ (1 / 10 : ℝ) * (L / R) := by
      have h1 : 2 * (2 * L ^ (1 / 2 : ℝ) + 1) ≤ (1 / 10 : ℝ) * L ^ (5 / 8 : ℝ) := by
        rw [h58]; exact (by linarith only [hsqrtL_ge10] :
          2 * (2 * L ^ (1 / 2 : ℝ) + 1) ≤ 5 * L ^ (1 / 2 : ℝ)).trans
          ((mul_le_mul_of_nonneg_right (by linarith only [hL18_bd, hℓ_ge60] :
            (5 : ℝ) ≤ (1 / 10 : ℝ) * L ^ (1 / 8 : ℝ)) (by positivity)).trans_eq (by ring))
      linarith only [hlogU_le, h1, hLR_ge]
    rcases fourier_sum_major_or_minor χ ((t : ℝ) / q) hU16 hUq (by omega : 2 ≤ R₀)
        (by linarith only [hℓ_ge60]) hR₀_cube hU_ge hq_halasz with
      hminor_bd | ⟨r₀, N, a₀, hr₀1, hr₀_lt, hN1, hNq, hN_hal, hcop₀, hmajor_bd⟩
    · change _ ≤ 2 * (Real.log U + 1) + 2 ^ 45 * ((Real.log R₀ + ℓ + 1) *
        ((L + 1) / Real.log U + 1) + (L + 1) * ℓ / Real.sqrt R₀ + 1) at hminor_bd
      exfalso; linarith only [hfour_LR, hminor_bd, hlogU_tail, hE_le, div_pos hL_pos hR_pos]
    · change _ ≤ _ + (4 * Real.pi + 2 * Real.log (6 * (R₀ : ℝ) * L ^ 2) + 2 ^ 45 *
        ((Real.log R₀ + ℓ + 1) * ((L + 1) / Real.log U + 1) +
          (L + 1) * ℓ / Real.sqrt R₀ + 1)) at hmajor_bd
      have hr₀_le_real : (r₀ : ℝ) ≤ R ^ 2 * ℓ ^ 4 :=
        (by exact_mod_cast hr₀_lt.le : (r₀ : ℝ) ≤ R₀).trans hR₀_le_real
      have hlog6_le :
          4 * Real.pi + 2 * Real.log (6 * (R₀ : ℝ) * L ^ 2) ≤ (1 / 10 : ℝ) * (L / R) := by
        have h6 : 6 * (R₀ : ℝ) * L ^ 2 ≤ L ^ 5 := by
          have h6L : (6 : ℝ) ≤ L := by linarith only [hL_ge20]
          calc 6 * (R₀ : ℝ) * L ^ 2 ≤ L * L ^ 2 * L ^ 2 := by gcongr
            _ = L ^ 5 := by ring
        have hlog6 : Real.log (6 * (R₀ : ℝ) * L ^ 2) ≤ 5 * ℓ :=
          (Real.log_le_log (by positivity) h6).trans_eq (by rw [Real.log_pow]; rfl)
        have h12 : L ^ (1 / 8 : ℝ) ≤ (1 / 10 : ℝ) * (L ^ (1 / 2 : ℝ) * L ^ (1 / 8 : ℝ)) :=
          (le_mul_of_one_le_left (by positivity) (by linarith only [hsqrtL_ge10] :
            (1 : ℝ) ≤ (1 / 10 : ℝ) * L ^ (1 / 2 : ℝ))).trans_eq (by ring)
        rw [← h58] at h12; linarith only [hlog6, Real.pi_lt_four, hℓ_ge60, hL18_bd, h12, hLR_ge]
      have hmajor_M_lb : (5 / 2 : ℝ) * χ.maxCharSum / Real.sqrt q ≤
          ‖∑ h ∈ Finset.Icc 1 N, (χ⁻¹ h / (h : ℂ)) *
            (CircleMethod.stdExp ((h : ℝ) * (a₀ : ℝ) / r₀) -
              χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * (a₀ : ℝ) / r₀)))‖ := by
        have herr_le : (1 / 5 : ℝ) * (L / R) ≤ (1 / 5 : ℝ) * (χ.maxCharSum / Real.sqrt q) :=
          mul_le_mul_of_nonneg_left hLR_le_M (by norm_num)
        have hbd : ‖∑ h ∈ Finset.Icc 1 q, (χ⁻¹ h / (h : ℂ)) *
              (CircleMethod.stdExp ((h : ℝ) * ((t : ℝ) / q)) -
                χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * ((t : ℝ) / q))))‖ ≤
            ‖∑ h ∈ Finset.Icc 1 N, (χ⁻¹ h / (h : ℂ)) *
              (CircleMethod.stdExp ((h : ℝ) * (a₀ : ℝ) / r₀) -
                χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * (a₀ : ℝ) / r₀)))‖ +
              (1 / 5 : ℝ) * (L / R) := by
          have hsum_err : 4 * Real.pi + 2 * Real.log (6 * (R₀ : ℝ) * L ^ 2) +
              2 ^ 45 * ((Real.log R₀ + ℓ + 1) * ((L + 1) / Real.log U + 1) +
                (L + 1) * ℓ / Real.sqrt R₀ + 1) ≤ (1 / 5 : ℝ) * (L / R) := by
            linarith only [hlog6_le, hE_le]
          exact hmajor_bd.trans (add_le_add le_rfl hsum_err)
        calc (5 / 2 : ℝ) * χ.maxCharSum / Real.sqrt q
            = (5 / 2 : ℝ) * (χ.maxCharSum / Real.sqrt q) := by ring
          _ ≤ (Real.pi - 1 / 5) * (χ.maxCharSum / Real.sqrt q) :=
              mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three]) (by positivity)
          _ = Real.pi * (χ.maxCharSum / Real.sqrt q) -
                (1 / 5 : ℝ) * (χ.maxCharSum / Real.sqrt q) :=
              by ring
          _ ≤ ‖∑ h ∈ Finset.Icc 1 q, (χ⁻¹ h / (h : ℂ)) *
                (CircleMethod.stdExp ((h : ℝ) * ((t : ℝ) / q)) -
                  χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * ((t : ℝ) / q))))‖ -
              (1 / 5 : ℝ) * (L / R) := sub_le_sub hmain_M_lb herr_le
          _ ≤ ‖∑ h ∈ Finset.Icc 1 N, (χ⁻¹ h / (h : ℂ)) *
                (CircleMethod.stdExp ((h : ℝ) * (a₀ : ℝ) / r₀) -
                  χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * (a₀ : ℝ) / r₀)))‖ := by
              linarith only [hbd]
      have hgs := gauss_sum_majorArc_expansion hr₀1 hN1 χ hcop₀
      obtain ⟨S_exc, hS_card, hsup_bd⟩ := hmajor_nonexc hQ_hal_q hr₀1
        ((Nat.cast_le.mpr hr₀_lt.le).trans hR₀_le_L2) hN1 hNq hN_hal χ hχ
      have hnonexc_M : 16 * C_div * (r₀ : ℝ) ^ (11 / 20 : ℝ) * L ^ (1 / 10 : ℝ) * ℓ ≤
          (1 / 10 : ℝ) * (χ.maxCharSum / Real.sqrt q) := by
        have hr₀_1120 :
            (r₀ : ℝ) ^ (11 / 20 : ℝ) ≤ R ^ (11 / 10 : ℝ) * ℓ ^ (11 / 5 : ℝ) :=
          (Real.rpow_le_rpow (by positivity) hr₀_le_real (by norm_num)).trans_eq (by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity)]
            norm_num)
        have hR21 : R * R ^ (11 / 10 : ℝ) ≤ L ^ (63 / 80 : ℝ) := calc
          R * R ^ (11 / 10 : ℝ) = R ^ (1 + 11 / 10 : ℝ) := by
            rw [Real.rpow_add hR_pos, Real.rpow_one]
          _ ≤ (L ^ (3 / 8 : ℝ)) ^ (1 + 11 / 10 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hR_up (by norm_num)
          _ = L ^ (63 / 80 : ℝ) := by rw [← Real.rpow_mul hL_pos.le]; norm_num
        have hℓ_pow : ℓ ^ (11 / 5 : ℝ) * ℓ ≤ ℓ ^ 4 :=
          (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
            (by linarith only [hℓ_ge60]) (by norm_num : (11 / 5 : ℝ) ≤ 3)).trans_eq
            (Real.rpow_natCast ℓ 3)) hℓ_pos.le).trans_eq (by ring)
        have hfull : 16 * C_div * (r₀ : ℝ) ^ (11 / 20 : ℝ) * L ^ (1 / 10 : ℝ) * ℓ * R ≤
            (1 / 10 : ℝ) * L := calc
          16 * C_div * (r₀ : ℝ) ^ (11 / 20 : ℝ) * L ^ (1 / 10 : ℝ) * ℓ * R
              ≤ 16 * C_div * (R ^ (11 / 10 : ℝ) * ℓ ^ (11 / 5 : ℝ)) *
                  L ^ (1 / 10 : ℝ) * ℓ * R := by gcongr
            _ = 16 * C_div * (R * R ^ (11 / 10 : ℝ)) * (ℓ ^ (11 / 5 : ℝ) * ℓ) *
                  L ^ (1 / 10 : ℝ) := by ring
            _ ≤ 16 * C_div * L ^ (63 / 80 : ℝ) * ℓ ^ 4 * L ^ (1 / 10 : ℝ) := by gcongr
            _ = (16 * C_div * ℓ ^ 4) * (L ^ (63 / 80 : ℝ) * L ^ (1 / 10 : ℝ)) := by ring
            _ ≤ ((1 / 10 : ℝ) * L ^ (9 / 80 : ℝ)) * L ^ (71 / 80 : ℝ) :=
                mul_le_mul (by
                  have hnn : 0 ≤ C_div * ℓ ^ 4 := by positivity
                  linarith only [hL980_bd, hnn])
                  (by rw [← Real.rpow_add hL_pos]; norm_num) (by positivity) (by positivity)
            _ = (1 / 10 : ℝ) * L := by
                rw [mul_assoc, ← Real.rpow_add hL_pos,
                  show (9 / 80 + 71 / 80 : ℝ) = 1 by norm_num, Real.rpow_one]
        calc 16 * C_div * (r₀ : ℝ) ^ (11 / 20 : ℝ) * L ^ (1 / 10 : ℝ) * ℓ
            ≤ (1 / 10 : ℝ) * L / R := (le_div_iff₀ hR_pos).mpr hfull
          _ = (1 / 10 : ℝ) * (L / R) := mul_div_assoc _ _ _
          _ ≤ (1 / 10 : ℝ) * (χ.maxCharSum / Real.sqrt q) :=
              mul_le_mul_of_nonneg_left hLR_le_M (by norm_num)
      let term : (r : ℕ) × DirichletCharacter ℂ r → ℝ := fun p ↦
        (4 * Real.sqrt p.1 / (p.1.totient : ℝ)) * (Finset.Icc (max 1 (N / r₀)) N).sup'
          (Finset.nonempty_Icc.mpr (max_le hN1 (Nat.div_le_self N r₀)))
          (fun N' : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 N', χ n * p.2⁻¹ n / (n : ℂ)‖)
      have hnonexc_le : ∑ r ∈ r₀.divisors, ∑ ξ ∈ primitiveFinset ℂ r,
            (if ⟨r, ξ⟩ ∉ S_exc ∧ ξ (-1) = -χ (-1) then term ⟨r, ξ⟩ else 0) ≤
          16 * C_div * (r₀ : ℝ) ^ (11 / 20 : ℝ) * L ^ (1 / 10 : ℝ) * ℓ := by
        calc
          ∑ r ∈ r₀.divisors, ∑ ξ ∈ primitiveFinset ℂ r,
                (if ⟨r, ξ⟩ ∉ S_exc ∧ ξ (-1) = -χ (-1) then term ⟨r, ξ⟩ else 0)
              ≤ ∑ r ∈ r₀.divisors, ∑ _ξ ∈ primitiveFinset ℂ r,
                  (4 * Real.sqrt r / (r.totient : ℝ)) * (4 * L ^ (1 / 10 : ℝ) * ℓ) := by
                refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun ξ hξ ↦ ?_
                split_ifs with hcond
                · exact mul_le_mul_of_nonneg_left (hsup_bd r hr ξ hξ hcond.1) (by positivity)
                · positivity
          _ ≤ ∑ _r ∈ r₀.divisors, 16 * Real.sqrt r₀ * L ^ (1 / 10 : ℝ) * ℓ := by
                refine Finset.sum_le_sum fun r hr ↦ ?_
                have hr_dvd := Nat.dvd_of_mem_divisors hr
                have hr1 := Nat.pos_of_dvd_of_pos hr_dvd hr₀1
                have : NeZero r := ⟨by omega⟩
                have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
                have hcard_le : ((primitiveFinset ℂ r).card : ℝ) ≤ (r.totient : ℝ) := by
                  rw [card_primitiveFinset_eq_primitiveCard]; exact_mod_cast
                    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                      (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)).trans_eq
                      (sum_divisors_primitiveCard_complex r))
                rw [Finset.sum_const, nsmul_eq_mul]
                calc ((primitiveFinset ℂ r).card : ℝ) *
                      ((4 * Real.sqrt r / (r.totient : ℝ)) * (4 * L ^ (1 / 10 : ℝ) * ℓ))
                    ≤ (r.totient : ℝ) *
                      ((4 * Real.sqrt r / (r.totient : ℝ)) * (4 * L ^ (1 / 10 : ℝ) * ℓ)) :=
                      mul_le_mul_of_nonneg_right hcard_le (by positivity)
                  _ = 16 * Real.sqrt r * L ^ (1 / 10 : ℝ) * ℓ := by
                      field_simp [htot_pos.ne']; ring
                  _ ≤ 16 * Real.sqrt r₀ * L ^ (1 / 10 : ℝ) * ℓ := by
                      gcongr; exact Nat.cast_le.mpr (Nat.le_of_dvd hr₀1 hr_dvd)
          _ ≤ (C_div * (r₀ : ℝ) ^ (1 / 20 : ℝ)) *
                (16 * Real.sqrt r₀ * L ^ (1 / 10 : ℝ) * ℓ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by norm_num) r₀)
                (by positivity)
          _ = 16 * C_div * (r₀ : ℝ) ^ (11 / 20 : ℝ) * L ^ (1 / 10 : ℝ) * ℓ := by
              rw [Real.sqrt_eq_rpow]
              have hrpow : (r₀ : ℝ) ^ (1 / 20 : ℝ) * (r₀ : ℝ) ^ (1 / 2 : ℝ) =
                  (r₀ : ℝ) ^ (11 / 20 : ℝ) := by
                rw [← Real.rpow_add (Nat.cast_pos.mpr hr₀1)]; norm_num
              calc C_div * (r₀ : ℝ) ^ (1 / 20 : ℝ) *
                    (16 * (r₀ : ℝ) ^ (1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) * ℓ)
                  = 16 * C_div * ((r₀ : ℝ) ^ (1 / 20 : ℝ) * (r₀ : ℝ) ^ (1 / 2 : ℝ)) *
                      L ^ (1 / 10 : ℝ) * ℓ := by ring
                _ = _ := by rw [hrpow]
      have hsplit_gs : ∑ r ∈ r₀.divisors, ∑ ξ ∈ primitiveFinset ℂ r,
            (if ξ (-1) = -χ (-1) then term ⟨r, ξ⟩ else 0) =
          (∑ r ∈ r₀.divisors, ∑ ξ ∈ primitiveFinset ℂ r,
            (if ⟨r, ξ⟩ ∈ S_exc ∧ ξ (-1) = -χ (-1) then term ⟨r, ξ⟩ else 0)) +
          (∑ r ∈ r₀.divisors, ∑ ξ ∈ primitiveFinset ℂ r,
            (if ⟨r, ξ⟩ ∉ S_exc ∧ ξ (-1) = -χ (-1) then term ⟨r, ξ⟩ else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        by_cases hmem : ⟨r, ξ⟩ ∈ S_exc <;> by_cases hpar : ξ (-1) = -χ (-1) <;>
          simp [hmem, hpar]
      have hexc_lb : 2 * χ.maxCharSum / Real.sqrt q ≤
          ∑ r ∈ r₀.divisors, ∑ ξ ∈ primitiveFinset ℂ r,
            (if ⟨r, ξ⟩ ∈ S_exc ∧ ξ (-1) = -χ (-1) then term ⟨r, ξ⟩ else 0) := by
        have hgs' : (5 / 2 : ℝ) * (χ.maxCharSum / Real.sqrt q) ≤
            ∑ r ∈ r₀.divisors, ∑ ξ ∈ primitiveFinset ℂ r,
              (if ξ (-1) = -χ (-1) then term ⟨r, ξ⟩ else 0) := by
          have h52 : (5 / 2 : ℝ) * (χ.maxCharSum / Real.sqrt q) =
              (5 / 2 : ℝ) * χ.maxCharSum / Real.sqrt q := by ring
          rw [h52]
          exact hmajor_M_lb.trans hgs
        have h2 : 2 * χ.maxCharSum / Real.sqrt q = 2 * (χ.maxCharSum / Real.sqrt q) := by ring
        rw [h2]
        linarith only [hgs', hsplit_gs, hnonexc_le, hnonexc_M, div_nonneg hM_pos.le hsqrt_pos.le]
      let T_exc := (r₀.divisors.sigma (primitiveFinset ℂ)).filter
        fun p ↦ p ∈ S_exc ∧ p.2 (-1) = -χ (-1)
      have hexc_eq : ∑ r ∈ r₀.divisors, ∑ ξ ∈ primitiveFinset ℂ r,
          (if ⟨r, ξ⟩ ∈ S_exc ∧ ξ (-1) = -χ (-1) then term ⟨r, ξ⟩ else 0) =
          ∑ p ∈ T_exc, term p := by
        rw [Finset.sum_sigma']
        exact (Finset.sum_filter _ _).symm
      have hT_nonempty : T_exc.Nonempty := by
        by_contra! h_empty; rw [h_empty, Finset.sum_empty] at hexc_eq
        have : 0 < 2 * χ.maxCharSum / Real.sqrt q := by positivity
        linarith only [hexc_lb, hexc_eq, this]
      have hT_card : (T_exc.card : ℝ) ≤ 12000 := by
        exact_mod_cast (Finset.card_le_card
          (show T_exc ⊆ S_exc from fun p hp ↦ (Finset.mem_filter.mp hp).2.1)).trans hS_card
      obtain ⟨p₀, hp₀, hp₀_ge⟩ :
          ∃ p ∈ T_exc, (2 * χ.maxCharSum / Real.sqrt q) / 12000 ≤ term p := by
        by_contra! hlt
        have hsum_lt := Finset.sum_lt_sum_of_nonempty hT_nonempty fun p hp ↦ hlt p hp
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
        have hbad : (T_exc.card : ℝ) * (2 * χ.maxCharSum / Real.sqrt q / 12000) ≤
            2 * χ.maxCharSum / Real.sqrt q := (mul_le_mul_of_nonneg_right hT_card
          (by positivity)).trans_eq (by rw [mul_div_assoc', mul_div_cancel_left₀ _ (by norm_num)])
        linarith only [hexc_lb, hexc_eq, hsum_lt, hbad]
      rcases Finset.mem_filter.mp hp₀ with ⟨hp₀_sig, _, hp₀_par⟩
      rcases Finset.mem_sigma.mp hp₀_sig with ⟨hp₀_dvd, hp₀_prim⟩
      have hm1 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hp₀_dvd) hr₀1
      have : NeZero p₀.1 := ⟨by omega⟩
      obtain ⟨N', hN'_mem, hN'_max⟩ := Finset.exists_mem_eq_sup'
        (Finset.nonempty_Icc.mpr (max_le hN1 (Nat.div_le_self N r₀)))
        (fun N' : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 N', χ n * p₀.2⁻¹ n / (n : ℂ)‖)
      rcases Finset.mem_Icc.mp hN'_mem with ⟨hN'_lo, hN'_hi⟩
      have hm_le : (p₀.1 : ℝ) ≤ R ^ 2 * ℓ ^ 4 :=
        (Nat.cast_le.mpr (Nat.le_of_dvd hr₀1 (Nat.dvd_of_mem_divisors hp₀_dvd))).trans
          hr₀_le_real
      have hfinal : χ.maxCharSum ≤
          64000 * (Real.sqrt ((q : ℝ) * p₀.1) / (p₀.1.totient : ℝ)) *
          ‖∑ n ∈ Finset.Icc 1 N', χ n * starRingEnd ℂ (p₀.2 n) / (n : ℂ)‖ := by
        have hinv_eq : ‖∑ n ∈ Finset.Icc 1 N', χ n * p₀.2⁻¹ n / (n : ℂ)‖ =
            ‖∑ n ∈ Finset.Icc 1 N', χ n * starRingEnd ℂ (p₀.2 n) / (n : ℂ)‖ :=
          congrArg norm (Finset.sum_congr rfl fun n _ ↦ by rw [inv_apply_eq_conj p₀.2])
        dsimp [term] at hp₀_ge; rw [hN'_max, hinv_eq] at hp₀_ge
        have h2 : (2 * χ.maxCharSum) / 12000 ≤
            Real.sqrt q * ((4 * Real.sqrt p₀.1 / (p₀.1.totient : ℝ)) *
              ‖∑ n ∈ Finset.Icc 1 N', χ n * starRingEnd ℂ (p₀.2 n) / (n : ℂ)‖) := by
          have hmul := mul_le_mul_of_nonneg_left hp₀_ge (Real.sqrt_nonneg q)
          have hlhs : Real.sqrt q * ((2 * χ.maxCharSum / Real.sqrt q) / 12000) =
              (2 * χ.maxCharSum) / 12000 := by
            field_simp [(Real.sqrt_pos.mpr hq_pos).ne']
          linarith only [hmul, hlhs]
        have h1 : χ.maxCharSum ≤
            24000 * (Real.sqrt ((q : ℝ) * p₀.1) / (p₀.1.totient : ℝ)) *
            ‖∑ n ∈ Finset.Icc 1 N', χ n * starRingEnd ℂ (p₀.2 n) / (n : ℂ)‖ := calc
          χ.maxCharSum ≤ 6000 * (Real.sqrt q * ((4 * Real.sqrt p₀.1 / (p₀.1.totient : ℝ)) *
              ‖∑ n ∈ Finset.Icc 1 N', χ n * starRingEnd ℂ (p₀.2 n) / (n : ℂ)‖)) := by
            linarith only [h2]
          _ = 24000 * (Real.sqrt ((q : ℝ) * p₀.1) / (p₀.1.totient : ℝ)) *
              ‖∑ n ∈ Finset.Icc 1 N', χ n * starRingEnd ℂ (p₀.2 n) / (n : ℂ)‖ := by
            rw [Real.sqrt_mul hq_pos.le]; ring
        have hnn : 0 ≤ (Real.sqrt ((q : ℝ) * p₀.1) / (p₀.1.totient : ℝ)) *
            ‖∑ n ∈ Finset.Icc 1 N', χ n * starRingEnd ℂ (p₀.2 n) / (n : ℂ)‖ := by
          positivity
        linarith only [h1, hnn]
      exact ⟨p₀.1, N', inferInstance, p₀.2, mem_primitiveFinset_iff.mp hp₀_prim,
        hm_le, hp₀_par, (le_max_left 1 _).trans hN'_lo, hN'_hi.trans hNq, hfinal⟩

/-- Power-saving specialization of
`DirichletCharacter.exists_primitive_opposite_parity_maxCharSum_le`:
if $\chi \pmod q$ is primitive ($q \ge Q_0$) and
$M(\chi) \ge \sqrt{q}\,(\log q)^{1 - 1/g}$ for some $g \ge 3$, then there exist a modulus
$1 \le m \le (\log q)^{2/g}(\log\log q)^4$, a primitive character $\xi \pmod m$ with
$\xi(-1) = -\chi(-1)$, and $1 \le N \le q$ such that
$$M(\chi) \le A \frac{\sqrt{qm}}{\varphi(m)} \Bigl\|\sum_{1 \le n \le N}
\frac{\chi(n)\overline{\xi(n)}}{n}\Bigr\|.$$ -/
theorem exists_primitive_opposite_parity_maxCharSum_le_of_rpow :
    ∃ A : ℝ, 0 < A ∧ ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ {q : ℕ} [NeZero q], Q₀ ≤ q → ∀ (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive →
        ∀ {g : ℝ}, 3 ≤ g → Real.sqrt q * (Real.log q) ^ (1 - 1 / g) ≤ χ.maxCharSum →
          ∃ (m N : ℕ) (_hm : NeZero m) (ξ : DirichletCharacter ℂ m),
            ξ.IsPrimitive ∧
            (m : ℝ) ≤ (Real.log q) ^ (2 / g) * (Real.log (Real.log q)) ^ 4 ∧
            ξ (-1) = -χ (-1) ∧ 1 ≤ N ∧ N ≤ q ∧
            χ.maxCharSum ≤ A * (Real.sqrt ((q : ℝ) * m) / (m.totient : ℝ)) *
              ‖∑ n ∈ Finset.Icc 1 N, χ n * starRingEnd ℂ (ξ n) / (n : ℂ)‖ := by
  obtain ⟨A, hA, Q₀, hQ₀, hmain⟩ := exists_primitive_opposite_parity_maxCharSum_le
  refine ⟨A, hA, max Q₀ 3, le_max_right _ _, fun {q} _ hq χ hχ {g} hg hM ↦ ?_⟩
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (le_max_right Q₀ 3).trans hq
  have hexp1 : Real.exp 1 ≤ 3 := by
    have h1 : (9 / 10 : ℝ) ≤ (Real.exp (1 / 10 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith only [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    have h2 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 10) h1
      rw [inv_inv] at h
      linarith only [h]
    have h10 : Real.exp (1 : ℝ) = (Real.exp (1 / 10 : ℝ)) ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 10).trans (by norm_num)
  have hlogq_ge1 : 1 ≤ Real.log q := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (hexp1.trans hq3))
  have hlogq_pos : 0 < Real.log q := by linarith only [hlogq_ge1]
  let R : ℝ := (Real.log q) ^ (1 / g)
  have hR_up : R ≤ (Real.log q) ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogq_ge1
    ((one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hg).trans (by norm_num))
  have hR_div : Real.log q / R = (Real.log q) ^ (1 - 1 / g) := by
    dsimp [R]; rw [Real.rpow_sub hlogq_pos, Real.rpow_one]
  have hR_sq : R ^ 2 = (Real.log q) ^ (2 / g) := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogq_pos.le]; norm_num; ring_nf
  obtain ⟨m, N, hm, ξ, hξ, hm_le, hpar, hN1, hNq, hbd⟩ :=
    hmain ((le_max_left Q₀ 3).trans hq)
    χ hχ (Real.one_le_rpow hlogq_ge1 (by positivity)) hR_up (hR_div.symm ▸ hM)
  exact ⟨m, N, hm, ξ, hξ, hR_sq ▸ hm_le, hpar, hN1, hNq, hbd⟩

end DirichletCharacter
