module

public import PaperLib.Statistics.HighDimensional.RieszShellChaining

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import PaperLib.Probability.EmpiricalProcess.Symmetrization

/-!
# Dyadic Energy-Bucketing Chaining for Bounded Riesz Systems

Deterministic-sample Rademacher chaining bound for quadratic empirical processes on $\sqrt{k} B_1^I$
achieving $\log(k / \delta) \log(1 / \delta)$ without $\log m$ oversampling, supporting the direct
proof of `ProbabilityTheory.bounded_riesz_system_rip` following Brugiapaglia, Dirksen, Jung,
and Rauhut (*Appl. Comput. Harmon. Anal.* **53** (2021), 231–269, Theorem 2.13) and
Bourgain (*GAFA* LNM 2116 (2014), 65–70).

## Main declarations

- `PaperLib.expect_sup'_abs_sum_rademacher_quad_le`: deterministic-sample Rademacher chaining
  bound for quadratic empirical processes on $\sqrt{k} B_1^I$.
-/

open scoped BigOperators NNReal
open Finset

public section

namespace PaperLib

section DyadicChaining

/-- Bound for the $r = 0$ Lipschitz quadratic piece `phiZero`. -/
private lemma expect_sup'_phiZero_le {I : Type*} [Fintype I] [Nonempty I] {m : ℕ} (hm : 0 < m)
    {X : Fin m → I → ℝ} (hX : ∀ i j, |X i j| ≤ 1)
    {k : ℝ} (hk : 1 ≤ k) {F : Finset (I → ℝ)} (hF : F.Nonempty)
    (hF_l1 : ∀ z ∈ F, (∑ j : I, |z j|) ≤ Real.sqrt k) :
    (𝔼 ε : Fin m → ℤˣ, F.sup' hF fun z ↦
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiZero (∑ j : I, z j * X i j)|) ≤
      12 * Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) := by
  let _ := Classical.decEq (Fin m → ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let eval : (I → ℝ) → (Fin m → ℝ) := fun z i ↦ ∑ j : I, z j * X i j
  let T : Finset (Fin m → ℝ) := F.image eval
  have hT : T.Nonempty := hF.image eval
  have hpull : (𝔼 ε : Fin m → ℤˣ, F.sup' hF fun z ↦
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiZero (eval z i)|) =
      (m : ℝ)⁻¹ * (𝔼 ε : Fin m → ℤˣ, T.sup' hT fun t ↦
        |∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiZero (t i)|) := by
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    rw [Finset.sup'_image, Finset.mul₀_sup' (inv_nonneg.mpr hm_pos.le)]
    refine Finset.sup'_congr hF rfl fun z _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    rfl
  rw [hpull]
  have hcontr := ProbabilityTheory.expect_sup'_abs_sum_rademacher_lipschitz_le
    (κ := Fin m) hT (L := 2) zero_le_two (fun _ u ↦ phiZero u)
    (fun _ a b ↦ phiZero_lipschitz a b) (fun _ ↦ phiZero_zero)
  have hlin : (𝔼 ε : Fin m → ℤˣ, T.sup' hT fun t ↦ |∑ i : Fin m, ((ε i : ℤ) : ℝ) * t i|) ≤
      Real.sqrt k * (𝔼 ε : Fin m → ℤˣ, Finset.univ.sup' Finset.univ_nonempty fun j : I ↦
        |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    rw [Finset.sup'_image]
    refine Finset.sup'_le hF _ fun z hz ↦ ?_
    have hswap : ∑ i : Fin m, ((ε i : ℤ) : ℝ) * eval z i =
        ∑ j : I, z j * (∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j) := by
      dsimp only [eval]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [Function.comp_apply]
    rw [hswap]
    set Mε : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : I ↦
      |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|
    have hMε_nn : 0 ≤ Mε :=
      (abs_nonneg _).trans (Finset.le_sup' (f := fun j : I ↦
        |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|) (Finset.mem_univ (Classical.arbitrary I)))
    calc |∑ j : I, z j * (∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j)|
        ≤ ∑ j : I, |z j * (∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : I, |z j| * |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : I, |z j| * Mε := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun j : I ↦
            |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|) (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : I, |z j|) * Mε := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.sqrt k * Mε := mul_le_mul_of_nonneg_right (hF_l1 z hz) hMε_nn
  have hmax_sq : (𝔼 ε : Fin m → ℤˣ, Finset.univ.sup' Finset.univ_nonempty fun j : I ↦
        |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|) ^ 2 ≤
      4 * (m : ℝ) * Real.log (3 * (Fintype.card I : ℝ)) := by
    have h1 := sq_expect_le_expect_sq (fun ε : Fin m → ℤˣ ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : I ↦
        |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|)
    have h2 : ∀ ε : Fin m → ℤˣ,
        (Finset.univ.sup' Finset.univ_nonempty fun j : I ↦
          |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|) ^ 2 =
        Finset.univ.sup' Finset.univ_nonempty fun j : I ↦
          (∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j) ^ 2 := fun ε ↦ by
      obtain ⟨j0, hj0, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : I ↦ |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|)
      refine le_antisymm ?_ ?_
      · rw [hmax, sq_abs]
        exact Finset.le_sup' (f := fun j : I ↦ (∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j) ^ 2) hj0
      · refine Finset.sup'_le _ _ fun j _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (Finset.le_sup' (f := fun j : I ↦ |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|)
            (Finset.mem_univ j)) 2
    simp_rw [h2] at h1
    have hrad := rademacher_expect_sup'_sq_le (A := (Finset.univ : Finset I))
      Finset.univ_nonempty (c := fun j i ↦ X i j) hm_pos (fun j _ ↦ by
        calc ∑ i : Fin m, X i j ^ 2 ≤ ∑ _i : Fin m, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [← sq_abs]
                exact (pow_le_pow_left₀ (abs_nonneg _) (hX i j) 2).trans_eq (one_pow 2)
          _ = (m : ℝ) := by simp)
    simpa only [Finset.card_univ] using h1.trans hrad
  have hlog3 : Real.log (3 * (Fintype.card I : ℝ)) ≤
      2 * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by
    have hcard : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hle : 3 * (Fintype.card I : ℝ) ≤ (Real.exp 1 * (Fintype.card I : ℝ)) ^ 2 := by
      rw [mul_pow]
      have h1 : (3 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
      have h2 : (Fintype.card I : ℝ) ≤ (Fintype.card I : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hmax_le : (𝔼 ε : Fin m → ℤˣ, Finset.univ.sup' Finset.univ_nonempty fun j : I ↦
        |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|) ≤
      Real.sqrt (8 * (m : ℝ) * Real.log (Real.exp 1 * (Fintype.card I : ℝ))) := by
    have hsq : (𝔼 ε : Fin m → ℤˣ, Finset.univ.sup' Finset.univ_nonempty fun j : I ↦
          |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|) ^ 2 ≤
        (Real.sqrt (8 * (m : ℝ) * Real.log (Real.exp 1 * (Fintype.card I : ℝ)))) ^ 2 := by
      rw [Real.sq_sqrt (by
        have h1 : (1 : ℝ) ≤ Real.exp 1 * Fintype.card I := by
          have : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos
          have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith
        exact mul_nonneg (by positivity) (Real.log_nonneg h1))]
      nlinarith [hmax_sq, hlog3]
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hstep : (m : ℝ)⁻¹ * (𝔼 ε : Fin m → ℤˣ, T.sup' hT fun t ↦
        |∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiZero (t i)|) ≤
      (m : ℝ)⁻¹ * (4 * (Real.sqrt k *
        Real.sqrt (8 * (m : ℝ) * Real.log (Real.exp 1 * (Fintype.card I : ℝ))))) := by
    gcongr
    calc (𝔼 ε : Fin m → ℤˣ, T.sup' hT fun t ↦ |∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiZero (t i)|)
        ≤ 2 * 2 * (𝔼 ε : Fin m → ℤˣ, T.sup' hT fun t ↦
            |∑ i : Fin m, ((ε i : ℤ) : ℝ) * t i|) := hcontr
      _ ≤ 4 * (Real.sqrt k * (𝔼 ε : Fin m → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
            fun j : I ↦ |∑ i : Fin m, ((ε i : ℤ) : ℝ) * X i j|)) := by linarith [hlin]
      _ ≤ 4 * (Real.sqrt k *
            Real.sqrt (8 * (m : ℝ) * Real.log (Real.exp 1 * (Fintype.card I : ℝ)))) := by
          gcongr
  refine hstep.trans ?_
  have hlogN_nn : 0 ≤ Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by
    refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  have hlhs_eq : (m : ℝ)⁻¹ * (4 * (Real.sqrt k *
      Real.sqrt (8 * (m : ℝ) * Real.log (Real.exp 1 * (Fintype.card I : ℝ))))) =
      (4 * Real.sqrt 8) *
        Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) := by
    have hsqrt_m : (m : ℝ)⁻¹ = 1 / (Real.sqrt m * Real.sqrt m) := by
      rw [Real.mul_self_sqrt hm_pos.le, one_div]
    rw [← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ k),
      show k * (8 * (m : ℝ) * Real.log (Real.exp 1 * (Fintype.card I : ℝ))) =
        8 * ((k * Real.log (Real.exp 1 * (Fintype.card I : ℝ))) * (m : ℝ)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity),
      Real.sqrt_div (by positivity)]
    have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    rw [hsqrt_m]
    field_simp [hsm_ne]
  rw [hlhs_eq]
  have h48 : 4 * Real.sqrt 8 ≤ 12 := by
    have h8 : Real.sqrt 8 ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  exact mul_le_mul_of_nonneg_right h48 (Real.sqrt_nonneg _)


/-- Pointwise dyadic-shell decomposition bound for a single `z ∈ F` and sign vector `ε`. -/
private lemma quad_decomp_pointwise_bound {I : Type*} [Fintype I] {m L qmax : ℕ}
    (hm : 0 < m) (hL_pos : 1 ≤ L) (hqmax_pos : 1 ≤ qmax)
    {X : Fin m → I → ℝ} (hX : ∀ i j, |X i j| ≤ 1)
    {k δ Rtilde : ℝ} (hδ_pos : 0 < δ) (hR_pos : 0 < Rtilde)
    (hL_pow : Real.sqrt k ≤ (2 : ℝ) ^ L)
    (hqmax_inv : ((2 : ℝ) ^ qmax)⁻¹ ≤ δ / (8 * (L : ℝ)))
    {F : Finset (I → ℝ)} (hF_l1 : ∀ z ∈ F, (∑ j : I, |z j|) ≤ Real.sqrt k)
    (hR_le : ∀ z ∈ F, (m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : I, z j * X i j) ^ 2 ≤ Rtilde ^ 2)
    (Mtilde : Fin L → Fin qmax → (Fin m → ℤˣ) → ℝ)
    (hM_tail : ∀ (r : Fin L) (q : Fin qmax),
      ∀ w ∈ F.filter (fun z ↦
        ((2 : ℝ) ^ (r : ℕ)) ^ 2 * ((Finset.univ.filter (fun i : Fin m ↦
          (2 : ℝ) ^ (r : ℕ) < |∑ j : I, z j * X i j|)).card : ℝ) / (m : ℝ) ≤
          ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * Rtilde ^ 2)), ∀ ε : Fin m → ℤˣ,
      |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
          phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, w j * X i j)| ≤
        ((2 : ℝ) ^ (q : ℕ))⁻¹ * δ * Rtilde ^ 2 + Mtilde r q ε)
    (hqmax_ne : (Finset.univ : Finset (Fin qmax)).Nonempty)
    {z : I → ℝ} (hz : z ∈ F) (ε : Fin m → ℤˣ) :
    |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * (∑ j : I, z j * X i j) ^ 2| ≤
      |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiZero (∑ j : I, z j * X i j)| +
      3 * δ * Rtilde ^ 2 +
      Real.sqrt 2 * Real.sqrt (∑ r : Fin L,
        (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
          (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbdd_u : ∀ i : Fin m, |∑ j : I, z j * X i j| ≤ (2 : ℝ) ^ L := fun i ↦ by
    calc |∑ j : I, z j * X i j|
        ≤ ∑ j : I, |z j * X i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : I, |z j| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hX i j)
      _ ≤ Real.sqrt k := hF_l1 z hz
      _ ≤ (2 : ℝ) ^ L := hL_pow
  have hsplit : (m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * (∑ j : I, z j * X i j) ^ 2 =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiZero (∑ j : I, z j * X i j) +
      ∑ r : Fin L, (m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
        phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j) := by
    have h1 : ∀ i : Fin m, ((ε i : ℤ) : ℝ) * (∑ j : I, z j * X i j) ^ 2 =
        ((ε i : ℤ) : ℝ) * phiZero (∑ j : I, z j * X i j) +
        ∑ r : Fin L, ((ε i : ℤ) : ℝ) *
          phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j) := fun i ↦ by
      rw [sq_eq_phiZero_add_sum_phiShell L (hbdd_u i), mul_add, Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let alpha : Fin L → ℝ := fun r ↦
    ((2 : ℝ) ^ (r : ℕ)) ^ 2 * ((Finset.univ.filter (fun i : Fin m ↦
      (2 : ℝ) ^ (r : ℕ) < |∑ j : I, z j * X i j|)).card : ℝ) / (m : ℝ)
  have halpha_nn : ∀ r, 0 ≤ alpha r := fun r ↦ by dsimp only [alpha]; positivity
  have halpha_sum : ∑ r : Fin L, alpha r ≤ (4 / 3 : ℝ) * Rtilde ^ 2 := by
    have h1 := sum_shell_energy_le L (fun i ↦ ∑ j : I, z j * X i j)
    have hQm : (m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : I, z j * X i j) ^ 2 ≤ Rtilde ^ 2 := hR_le z hz
    dsimp only [alpha]
    rw [← Finset.sum_div, div_le_iff₀ hm_pos]
    have h2 : ∑ i : Fin m, (∑ j : I, z j * X i j) ^ 2 ≤ Rtilde ^ 2 * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hQm hm_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, mul_comm] at this
    nlinarith
  let small : Finset (Fin L) := Finset.univ.filter fun r ↦
    alpha r ≤ ((2 : ℝ) ^ qmax)⁻¹ * (2 * Rtilde ^ 2)
  let big : Finset (Fin L) := Finset.univ.filter fun r ↦
    ¬ (alpha r ≤ ((2 : ℝ) ^ qmax)⁻¹ * (2 * Rtilde ^ 2))
  have hpart : ∀ f : Fin L → ℝ, ∑ r : Fin L, f r = (∑ r ∈ small, f r) + (∑ r ∈ big, f r) :=
    fun f ↦ (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm
  rw [hpart]
  have hsmall_le : ∑ r ∈ small, |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
      phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j)| ≤ (3 / 4 : ℝ) * δ * Rtilde ^ 2 := by
    have hterm : ∀ r ∈ small, |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
        phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j)| ≤
        (3 / 4 : ℝ) * δ * Rtilde ^ 2 / (L : ℝ) := by
      intro r hr
      have halp := (Finset.mem_filter.mp hr).2
      let Sr := Finset.univ.filter (fun i : Fin m ↦ (2 : ℝ) ^ (r : ℕ) < |∑ j : I, z j * X i j|)
      have hsum_sub : ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
          phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j) =
          ∑ i ∈ Sr, ((ε i : ℤ) : ℝ) *
            phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j) := by
        refine (Finset.sum_subset (Finset.subset_univ Sr) fun i _ hi ↦ ?_).symm
        have hi' : |∑ j : I, z j * X i j| ≤ (2 : ℝ) ^ (r : ℕ) := by simpa [Sr] using hi
        rw [phiShell_eq_zero_of_abs_le (by positivity) hi', mul_zero]
      rw [hsum_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      have habs_le : |∑ i ∈ Sr, ((ε i : ℤ) : ℝ) *
          phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j)| ≤
          (Sr.card : ℝ) * (3 * ((2 : ℝ) ^ (r : ℕ)) ^ 2) := by
        calc |∑ i ∈ Sr, ((ε i : ℤ) : ℝ) *
                phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j)|
            ≤ ∑ i ∈ Sr, |((ε i : ℤ) : ℝ) *
                phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Sr, (3 * ((2 : ℝ) ^ (r : ℕ)) ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              have h1 : |((ε i : ℤ) : ℝ)| = 1 := by
                rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
              rw [h1, one_mul, abs_of_nonneg (phiShell_nonneg (by positivity))]
              exact phiShell_le (by positivity)
          _ = (Sr.card : ℝ) * (3 * ((2 : ℝ) ^ (r : ℕ)) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      calc (m : ℝ)⁻¹ * |∑ i ∈ Sr, ((ε i : ℤ) : ℝ) *
              phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j)|
          ≤ (m : ℝ)⁻¹ * ((Sr.card : ℝ) * (3 * ((2 : ℝ) ^ (r : ℕ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left habs_le (inv_nonneg.mpr hm_pos.le)
        _ = 3 * alpha r := by dsimp only [alpha, Sr]; ring
        _ ≤ 3 * (((2 : ℝ) ^ qmax)⁻¹ * (2 * Rtilde ^ 2)) := by linarith
        _ ≤ 3 * ((δ / (8 * (L : ℝ))) * (2 * Rtilde ^ 2)) := by
            gcongr
        _ = (3 / 4 : ℝ) * δ * Rtilde ^ 2 / (L : ℝ) := by ring
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
    calc ∑ r ∈ small, |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
            phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j)|
        ≤ ∑ _r ∈ small, ((3 / 4 : ℝ) * δ * Rtilde ^ 2 / (L : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (small.card : ℝ) * ((3 / 4 : ℝ) * δ * Rtilde ^ 2 / (L : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * ((3 / 4 : ℝ) * δ * Rtilde ^ 2 / (L : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_univ small |>.trans_eq (Fintype.card_fin L))
      _ = (3 / 4 : ℝ) * δ * Rtilde ^ 2 := by field_simp [hLpos.ne']
  have hex_qr : ∀ r ∈ big, ∃ q : Fin qmax,
      alpha r ≤ ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * Rtilde ^ 2) ∧
      ((2 : ℝ) ^ (q : ℕ))⁻¹ < alpha r / Rtilde ^ 2 := by
    intro r hr
    have hgt : ((2 : ℝ) ^ qmax)⁻¹ * (2 * Rtilde ^ 2) < alpha r :=
      lt_of_not_ge (Finset.mem_filter.mp hr).2
    have hle0 : alpha r ≤ ((2 : ℝ) ^ 0)⁻¹ * (2 * Rtilde ^ 2) := by
      have h1 : alpha r ≤ ∑ r' : Fin L, alpha r' :=
        Finset.single_le_sum (fun r' _ ↦ halpha_nn r') (Finset.mem_univ r)
      simp only [pow_zero, inv_one, one_mul]
      nlinarith [sq_nonneg Rtilde]
    let S : Finset (Fin qmax) := Finset.univ.filter fun q : Fin qmax ↦
      alpha r ≤ ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * Rtilde ^ 2)
    have hS_ne : S.Nonempty := ⟨⟨0, hqmax_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle0⟩⟩
    let q := S.max' hS_ne
    have hq_mem : alpha r ≤ ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * Rtilde ^ 2) :=
      (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hq_next : ((2 : ℝ) ^ ((q : ℕ) + 1))⁻¹ * (2 * Rtilde ^ 2) < alpha r := by
      by_cases htop : (q : ℕ) + 1 < qmax
      · by_contra hle
        push Not at hle
        have hmem' : (⟨(q : ℕ) + 1, htop⟩ : Fin qmax) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hle_max := Finset.le_max' S ⟨(q : ℕ) + 1, htop⟩ hmem'
        exact absurd hle_max (not_le.mpr (Nat.lt_succ_self (q : ℕ)))
      · have heq : (q : ℕ) + 1 = qmax := by omega
        rwa [heq]
    refine ⟨q, hq_mem, ?_⟩
    rw [lt_div_iff₀ (sq_pos_of_pos hR_pos)]
    have hpow : ((2 : ℝ) ^ ((q : ℕ) + 1))⁻¹ * (2 * Rtilde ^ 2) =
        ((2 : ℝ) ^ (q : ℕ))⁻¹ * Rtilde ^ 2 := by
      rw [pow_succ, mul_inv]; ring
    linarith
  have hqr_skolem : ∃ qr : Fin L → Fin qmax, ∀ r ∈ big,
      alpha r ≤ ((2 : ℝ) ^ (qr r : ℕ))⁻¹ * (2 * Rtilde ^ 2) ∧
      ((2 : ℝ) ^ (qr r : ℕ))⁻¹ < alpha r / Rtilde ^ 2 :=
    ⟨fun r ↦ if h : r ∈ big then Classical.choose (hex_qr r h) else ⟨0, hqmax_pos⟩,
     fun r hr ↦ by simpa [hr] using Classical.choose_spec (hex_qr r hr)⟩
  obtain ⟨qr, hqr_spec⟩ := hqr_skolem
  have hsum_inv_pow : ∑ r ∈ big, ((2 : ℝ) ^ (qr r : ℕ))⁻¹ ≤ 2 := by
    calc ∑ r ∈ big, ((2 : ℝ) ^ (qr r : ℕ))⁻¹
        ≤ ∑ r ∈ big, (alpha r / Rtilde ^ 2) :=
          Finset.sum_le_sum fun r hr ↦ (hqr_spec r hr).2.le
      _ ≤ ∑ r : Fin L, (alpha r / Rtilde ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun r ↦ div_nonneg (halpha_nn r) (sq_nonneg _)
      _ = (∑ r : Fin L, alpha r) / Rtilde ^ 2 := (Finset.sum_div _ _ _).symm
      _ ≤ ((4 / 3 : ℝ) * Rtilde ^ 2) / Rtilde ^ 2 :=
          div_le_div_of_nonneg_right halpha_sum (sq_nonneg _)
      _ ≤ 2 := by rw [mul_div_cancel_right₀ _ (sq_pos_of_pos hR_pos).ne']; norm_num
  have hbig_le : ∑ r ∈ big, |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
      phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j)| ≤
      2 * δ * Rtilde ^ 2 +
      Real.sqrt 2 * Real.sqrt (∑ r : Fin L,
        (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
          (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)) := by
    have h1 : ∑ r ∈ big, |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
        phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, z j * X i j)| ≤
        ∑ r ∈ big, (((2 : ℝ) ^ (qr r : ℕ))⁻¹ * δ * Rtilde ^ 2 + Mtilde r (qr r) ε) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hmem : z ∈ F.filter (fun w ↦
          ((2 : ℝ) ^ (r : ℕ)) ^ 2 * ((Finset.univ.filter (fun i : Fin m ↦
            (2 : ℝ) ^ (r : ℕ) < |∑ j : I, w j * X i j|)).card : ℝ) / (m : ℝ) ≤
            ((2 : ℝ) ^ (qr r : ℕ))⁻¹ * (2 * Rtilde ^ 2)) :=
        Finset.mem_filter.mpr ⟨hz, (hqr_spec r hr).1⟩
      exact hM_tail r (qr r) z hmem ε
    rw [Finset.sum_add_distrib] at h1
    have htail_big : ∑ r ∈ big, ((2 : ℝ) ^ (qr r : ℕ))⁻¹ * δ * Rtilde ^ 2 ≤
        2 * δ * Rtilde ^ 2 := by
      have hrew : ∑ r ∈ big, ((2 : ℝ) ^ (qr r : ℕ))⁻¹ * δ * Rtilde ^ 2 =
          (∑ r ∈ big, ((2 : ℝ) ^ (qr r : ℕ))⁻¹) * (δ * Rtilde ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hrew]
      have := mul_le_mul_of_nonneg_right hsum_inv_pow (by positivity : 0 ≤ δ * Rtilde ^ 2)
      linarith
    have hM_big : ∑ r ∈ big, Mtilde r (qr r) ε ≤
        Real.sqrt 2 * Real.sqrt (∑ r : Fin L,
          (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
            (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)) := by
      have hrew : ∑ r ∈ big, Mtilde r (qr r) ε =
          ∑ r ∈ big, Real.sqrt (((2 : ℝ) ^ (qr r : ℕ))⁻¹) *
            (Real.sqrt ((2 : ℝ) ^ (qr r : ℕ)) * Mtilde r (qr r) ε) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_assoc, ← Real.sqrt_mul (by positivity), inv_mul_cancel₀ (by positivity),
          Real.sqrt_one, one_mul]
      rw [hrew]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq big
        (fun r ↦ Real.sqrt (((2 : ℝ) ^ (qr r : ℕ))⁻¹))
        (fun r ↦ Real.sqrt ((2 : ℝ) ^ (qr r : ℕ)) * Mtilde r (qr r) ε)
      have hsq1 : ∑ r ∈ big, Real.sqrt (((2 : ℝ) ^ (qr r : ℕ))⁻¹) ^ 2 ≤ 2 := by
        have : ∀ r : Fin L, Real.sqrt (((2 : ℝ) ^ (qr r : ℕ))⁻¹) ^ 2 =
            ((2 : ℝ) ^ (qr r : ℕ))⁻¹ := fun r ↦ Real.sq_sqrt (by positivity)
        simp_rw [this]; exact hsum_inv_pow
      let gSup : Fin L → ℝ := fun r ↦
        (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
          (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)
      have hgSup_nn : ∀ r : Fin L, 0 ≤ gSup r := fun r ↦
        (mul_nonneg (by positivity) (sq_nonneg _)).trans
          (Finset.le_sup' (f := fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)
            (Finset.mem_univ ⟨0, hqmax_pos⟩))
      have hsq2 : ∑ r ∈ big, (Real.sqrt ((2 : ℝ) ^ (qr r : ℕ)) * Mtilde r (qr r) ε) ^ 2 ≤
          ∑ r : Fin L, gSup r := by
        calc ∑ r ∈ big, (Real.sqrt ((2 : ℝ) ^ (qr r : ℕ)) * Mtilde r (qr r) ε) ^ 2
            = ∑ r ∈ big, (2 : ℝ) ^ (qr r : ℕ) * (Mtilde r (qr r) ε) ^ 2 := by
              refine Finset.sum_congr rfl fun r _ ↦ by
                rw [mul_pow, Real.sq_sqrt (by positivity)]
          _ ≤ ∑ r ∈ big, gSup r :=
              Finset.sum_le_sum fun r _ ↦ Finset.le_sup'
                (f := fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)
                (Finset.mem_univ (qr r))
          _ ≤ ∑ r : Fin L, gSup r := Finset.sum_le_univ_sum_of_nonneg hgSup_nn
      have hsum_nn : 0 ≤ ∑ r : Fin L, gSup r := Finset.sum_nonneg fun r _ ↦ hgSup_nn r
      have hsq_all : (∑ r ∈ big, Real.sqrt (((2 : ℝ) ^ (qr r : ℕ))⁻¹) *
          (Real.sqrt ((2 : ℝ) ^ (qr r : ℕ)) * Mtilde r (qr r) ε)) ^ 2 ≤
          (Real.sqrt 2 * Real.sqrt (∑ r : Fin L, gSup r)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hsum_nn]
        exact hcs.trans (mul_le_mul hsq1 hsq2
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_two)
      exact le_of_sq_le_sq hsq_all (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    linarith
  nlinarith [hsmall_le, hbig_le, mul_nonneg hδ_pos.le (sq_nonneg Rtilde)]

/-- Existence of the dyadic shell count `L` and energy bucket depth `qmax` with their
logarithmic bounds. -/
private lemma exists_dyadic_L_qmax {k δ : ℝ} (hk : 1 ≤ k) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    ∃ L qmax : ℕ, (1 ≤ L ∧ Real.sqrt k ≤ (2 : ℝ) ^ L) ∧
      (∀ r : Fin L, (2 : ℝ) ^ (r : ℕ) ≤ Real.sqrt k) ∧
      (L : ℝ) ≤ 2 * Real.log (k / δ) ∧
      (1 ≤ qmax ∧ ((2 : ℝ) ^ qmax)⁻¹ ≤ δ / (8 * (L : ℝ))) ∧
      Real.log (3 * (2 : ℝ) ^ qmax * k) ≤ 9 * Real.log (k / δ) ∧
      Real.log (3 * (qmax : ℝ)) ≤ 7 * Real.log (k / δ) := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hkδ_ge : 2 ≤ k / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have hlogkδ_ge_half : (1 / 2 : ℝ) < Real.log (k / δ) :=
    half_lt_log_two.trans_le (Real.log_le_log two_pos hkδ_ge)
  have hexL : ∃ L : ℕ, 1 ≤ L ∧ Real.sqrt k ≤ (2 : ℝ) ^ L := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.sqrt k) one_lt_two
    exact ⟨max 1 n, le_max_left _ _, hn.le.trans (pow_le_pow_right₀ one_le_two (le_max_right _ _))⟩
  let L : ℕ := Nat.find hexL
  have hL_spec : 1 ≤ L ∧ Real.sqrt k ≤ (2 : ℝ) ^ L := Nat.find_spec hexL
  have ht_le_sk : ∀ r : Fin L, (2 : ℝ) ^ (r : ℕ) ≤ Real.sqrt k := by
    intro r
    rcases Nat.eq_zero_or_pos (r : ℕ) with hr0 | hr_pos
    · rw [hr0, pow_zero]; exact Real.one_le_sqrt.mpr hk
    · have hL_ge2 : 2 ≤ L := by omega
      have hmin : ¬ (1 ≤ L - 1 ∧ Real.sqrt k ≤ (2 : ℝ) ^ (L - 1)) :=
        Nat.find_min hexL (by omega)
      have hlt : (2 : ℝ) ^ (L - 1) < Real.sqrt k := by
        by_contra hge; push Not at hge; exact hmin ⟨by omega, hge⟩
      exact (pow_le_pow_right₀ one_le_two (by omega : (r : ℕ) ≤ L - 1)).trans hlt.le
  have hL_le_log : (L : ℝ) ≤ 2 * Real.log (k / δ) := by
    rcases eq_or_lt_of_le hL_spec.1 with hL1 | hL2
    · rw [← hL1]; push_cast; linarith [hlogkδ_ge_half]
    · have hmin : ¬ (1 ≤ L - 1 ∧ Real.sqrt k ≤ (2 : ℝ) ^ (L - 1)) :=
        Nat.find_min hexL (by omega)
      have hlt : (2 : ℝ) ^ (L - 1) < Real.sqrt k := by
        by_contra hge; push Not at hge; exact hmin ⟨by omega, hge⟩
      have hlog := Real.log_lt_log (by positivity) hlt
      rw [Real.log_pow, Real.log_sqrt hk_pos.le] at hlog
      have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub hL_spec.1, Nat.cast_one]
      rw [hLm1] at hlog
      have h1 : (L : ℝ) - 1 < Real.log k := by nlinarith [half_lt_log_two]
      have h2 : Real.log k + Real.log 2 ≤ Real.log (k / δ) := by
        rw [← Real.log_mul hk_pos.ne' two_ne_zero]
        exact Real.log_le_log (by positivity) (by rw [le_div_iff₀ hδ_pos]; nlinarith)
      linarith [half_lt_log_two]
  have hL_le_2k : (L : ℝ) ≤ 2 * k := by
    have hlogk : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos hk_pos
    rcases eq_or_lt_of_le hL_spec.1 with hL1 | hL2
    · rw [← hL1]; push_cast; linarith
    · have hmin : ¬ (1 ≤ L - 1 ∧ Real.sqrt k ≤ (2 : ℝ) ^ (L - 1)) :=
        Nat.find_min hexL (by omega)
      have hlt : (2 : ℝ) ^ (L - 1) < Real.sqrt k := by
        by_contra hge; push Not at hge; exact hmin ⟨by omega, hge⟩
      have hlog := Real.log_lt_log (by positivity) hlt
      rw [Real.log_pow, Real.log_sqrt hk_pos.le] at hlog
      have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub hL_spec.1, Nat.cast_one]
      rw [hLm1] at hlog
      nlinarith [half_lt_log_two]
  have hexq : ∃ q : ℕ, 1 ≤ q ∧ ((2 : ℝ) ^ q)⁻¹ ≤ δ / (8 * (L : ℝ)) := by
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_spec.1
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 * (L : ℝ) / δ) one_lt_two
    refine ⟨max 1 n, le_max_left _ _, ?_⟩
    have hpow : 8 * (L : ℝ) / δ ≤ (2 : ℝ) ^ max 1 n :=
      hn.le.trans (pow_le_pow_right₀ one_le_two (le_max_right _ _))
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := (div_le_iff₀ hδ_pos).mp hpow
    linarith
  let qmax : ℕ := Nat.find hexq
  have hqmax_spec : 1 ≤ qmax ∧ ((2 : ℝ) ^ qmax)⁻¹ ≤ δ / (8 * (L : ℝ)) := Nat.find_spec hexq
  have hqmax_ge2 : 2 ≤ qmax := by
    by_contra hlt
    have hq1 : qmax = 1 := by omega
    have h := hqmax_spec.2
    rw [hq1] at h
    have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL_spec.1
    have h8 : δ / (8 * (L : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    norm_num at h; linarith
  have h2qmax_lt : (2 : ℝ) ^ qmax < 16 * (L : ℝ) / δ := by
    have hmin : ¬ (1 ≤ qmax - 1 ∧ ((2 : ℝ) ^ (qmax - 1))⁻¹ ≤ δ / (8 * (L : ℝ))) :=
      Nat.find_min hexq (by omega)
    have hgt : δ / (8 * (L : ℝ)) < ((2 : ℝ) ^ (qmax - 1))⁻¹ := by
      by_contra hle; push Not at hle; exact hmin ⟨by omega, hle⟩
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_spec.1
    have h1 : (2 : ℝ) ^ (qmax - 1) < 8 * (L : ℝ) / δ := by
      rw [lt_div_iff₀ hδ_pos]
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (L : ℝ))).mp hgt
      have h3 := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < (2 : ℝ) ^ (qmax - 1) by positivity)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h3
      exact h3
    have hpow : (2 : ℝ) ^ qmax = 2 * (2 : ℝ) ^ (qmax - 1) := by
      have hqeq : qmax = (qmax - 1) + 1 := by omega
      conv_lhs => rw [hqeq, pow_succ]
      ring
    have h16 : 2 * (8 * (L : ℝ) / δ) = 16 * (L : ℝ) / δ := by ring
    linarith
  have hqmax_log : Real.log (3 * (2 : ℝ) ^ qmax * k) ≤ 9 * Real.log (k / δ) := by
    have hle : 3 * (2 : ℝ) ^ qmax * k ≤ (k / δ) ^ 9 := by
      have h1 : 3 * (2 : ℝ) ^ qmax * k ≤ 96 * (k / δ) ^ 2 := by
        have h96 : 3 * (16 * (2 * k) / δ) * k = 96 * (k ^ 2 / δ) := by ring
        have hδ1 : k ^ 2 / δ ≤ (k / δ) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ hδ_pos (sq_pos_of_pos hδ_pos)]
          have hδsq : δ ^ 2 ≤ δ := by nlinarith
          nlinarith [sq_nonneg k]
        have h2L : (2 : ℝ) ^ qmax ≤ 16 * (2 * k) / δ :=
          h2qmax_lt.le.trans (div_le_div_of_nonneg_right (by linarith) hδ_pos.le)
        nlinarith
      have hpow7 : (96 : ℝ) ≤ (k / δ) ^ 7 := by
        have : (2 : ℝ) ^ 7 ≤ (k / δ) ^ 7 := pow_le_pow_left₀ zero_le_two hkδ_ge 7
        norm_num at this; linarith
      have h9 : (k / δ) ^ 9 = (k / δ) ^ 7 * (k / δ) ^ 2 := by ring
      nlinarith [sq_nonneg (k / δ)]
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hlog; exact hlog
  have hqmax_card : Real.log (3 * (qmax : ℝ)) ≤ 7 * Real.log (k / δ) := by
    have hq_le : (qmax : ℝ) ≤ 12 * Real.log (k / δ) := by
      have h2q : (2 : ℝ) ^ qmax ≤ (k / δ) ^ 6 := by
        have h1 : (2 : ℝ) ^ qmax ≤ 32 * (k / δ) :=
          h2qmax_lt.le.trans (by
            have hdiv := div_le_div_of_nonneg_right
              (show 16 * (L : ℝ) ≤ 32 * k by linarith) hδ_pos.le
            have heq : 32 * k / δ = 32 * (k / δ) := by ring
            linarith)
        have h32 : (32 : ℝ) ≤ (k / δ) ^ 5 := by
          have : (2 : ℝ) ^ 5 ≤ (k / δ) ^ 5 := pow_le_pow_left₀ zero_le_two hkδ_ge 5
          norm_num at this; exact this
        have h6 : (k / δ) ^ 6 = (k / δ) ^ 5 * (k / δ) := by ring
        nlinarith [div_pos hk_pos hδ_pos]
      have hlog := Real.log_le_log (by positivity) h2q
      rw [Real.log_pow, Real.log_pow] at hlog
      nlinarith [half_lt_log_two]
    have h3q : 3 * (qmax : ℝ) ≤ (k / δ) ^ 7 := by
      have hlog_le : Real.log (k / δ) ≤ k / δ :=
        (Real.log_le_sub_one_of_pos (div_pos hk_pos hδ_pos)).trans (by linarith)
      have h36 : (36 : ℝ) ≤ (k / δ) ^ 6 := by
        have : (2 : ℝ) ^ 6 ≤ (k / δ) ^ 6 := pow_le_pow_left₀ zero_le_two hkδ_ge 6
        norm_num at this; linarith
      have h7 : (k / δ) ^ 7 = (k / δ) ^ 6 * (k / δ) := by ring
      nlinarith [div_pos hk_pos hδ_pos]
    have hlog := Real.log_le_log (by
      have : (0 : ℝ) < qmax := Nat.cast_pos.mpr hqmax_spec.1; positivity) h3q
    rw [Real.log_pow] at hlog; exact hlog
  exact ⟨L, qmax, hL_spec, ht_le_sk, hL_le_log, hqmax_spec, hqmax_log, hqmax_card⟩

/-- Jensen combination of the `L` shell chaining $L^2(\varepsilon)$ bounds. -/
private lemma rademacher_chaining_final_bound {I : Type*} [Fintype I] [Nonempty I]
    {m L qmax : ℕ} (hm : 0 < m) (hqmax_pos : 1 ≤ qmax)
    {k δ Rtilde : ℝ} (hk : 1 ≤ k) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hR_ge : 1 ≤ Rtilde) (hL_le_log : (L : ℝ) ≤ 2 * Real.log (k / δ))
    (hqmax_ne : (Finset.univ : Finset (Fin qmax)).Nonempty)
    (Mtilde : Fin L → Fin qmax → (Fin m → ℤˣ) → ℝ)
    (hM_L2 : ∀ r : Fin L,
      Real.sqrt (𝔼 ε : Fin m → ℤˣ,
        (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
          (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)) ≤
        17000 * Rtilde *
          Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
            Real.log (k / δ) / (m : ℝ)) * Real.log (1 / δ)) :
    Real.sqrt 2 * (𝔼 ε : Fin m → ℤˣ, Real.sqrt (∑ r : Fin L,
      (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
        (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2))) ≤
      34000 * Rtilde *
        Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
        Real.log (k / δ) * Real.log (1 / δ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hR_pos : 0 < Rtilde := lt_of_lt_of_le zero_lt_one hR_ge
  have hkδ_ge : 2 ≤ k / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have h1δ_ge : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have hlogkδ_pos : 0 < Real.log (k / δ) := by
    linarith [half_lt_log_two.trans_le (Real.log_le_log two_pos hkδ_ge)]
  have hlog1δ_pos : 0 < Real.log (1 / δ) := by
    linarith [half_lt_log_two.trans_le (Real.log_le_log two_pos h1δ_ge)]
  have hlogN_nn : 0 ≤ Real.log (Real.exp 1 * (Fintype.card I : ℝ)) := by
    refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  let Y : (Fin m → ℤˣ) → ℝ := fun ε ↦
    ∑ r : Fin L, (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
      (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)
  have hY_nn : ∀ ε, 0 ≤ Y ε := fun ε ↦ Finset.sum_nonneg fun r _ ↦
    (mul_nonneg (by positivity) (sq_nonneg _)).trans
      (Finset.le_sup' (f := fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)
        (Finset.mem_univ ⟨0, hqmax_pos⟩))
  have hjensen : (𝔼 ε : Fin m → ℤˣ, Real.sqrt (Y ε)) ≤ Real.sqrt (𝔼 ε : Fin m → ℤˣ, Y ε) := by
    have hsq := sq_expect_le_expect_sq (fun ε : Fin m → ℤˣ ↦ Real.sqrt (Y ε))
    have h1 : ∀ ε, Real.sqrt (Y ε) ^ 2 = Y ε := fun ε ↦ Real.sq_sqrt (hY_nn ε)
    simp_rw [h1] at hsq
    have h2 : (𝔼 ε : Fin m → ℤˣ, Real.sqrt (Y ε)) ^ 2 ≤
        (Real.sqrt (𝔼 ε : Fin m → ℤˣ, Y ε)) ^ 2 := by
      rwa [Real.sq_sqrt (Finset.expect_nonneg fun ε _ ↦ hY_nn ε)]
    exact le_of_sq_le_sq h2 (Real.sqrt_nonneg _)
  have hY_exp : (𝔼 ε : Fin m → ℤˣ, Y ε) ≤
      (L : ℝ) * (17000 * Rtilde *
        Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
          Real.log (k / δ) / (m : ℝ)) * Real.log (1 / δ)) ^ 2 := by
    dsimp only [Y]
    rw [Finset.expect_sum_comm]
    calc ∑ r : Fin L, (𝔼 ε : Fin m → ℤˣ,
            (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
              (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2))
        ≤ ∑ _r : Fin L, (17000 * Rtilde *
            Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
              Real.log (k / δ) / (m : ℝ)) * Real.log (1 / δ)) ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have h := hM_L2 r
          have hnn : 0 ≤ 𝔼 ε : Fin m → ℤˣ,
              (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
                (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2) :=
            Finset.expect_nonneg fun ε _ ↦
              (mul_nonneg (by positivity) (sq_nonneg _)).trans
                (Finset.le_sup' (f := fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)
                  (Finset.mem_univ ⟨0, hqmax_pos⟩))
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
          rwa [Real.sq_sqrt hnn] at hsq
      _ = (L : ℝ) * (17000 * Rtilde *
            Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
              Real.log (k / δ) / (m : ℝ)) * Real.log (1 / δ)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc Real.sqrt 2 * (𝔼 ε : Fin m → ℤˣ, Real.sqrt (Y ε))
      ≤ Real.sqrt 2 * Real.sqrt (𝔼 ε : Fin m → ℤˣ, Y ε) :=
        mul_le_mul_of_nonneg_left hjensen (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * Real.sqrt ((L : ℝ) * (17000 * Rtilde *
          Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
            Real.log (k / δ) / (m : ℝ)) * Real.log (1 / δ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY_exp) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * (L : ℝ)) * (17000 * Rtilde *
          Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
            Real.log (k / δ) / (m : ℝ)) * Real.log (1 / δ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg L), ← mul_assoc, ← Real.sqrt_mul zero_le_two,
          Real.sqrt_sq (by positivity)]
    _ ≤ Real.sqrt (4 * Real.log (k / δ)) * (17000 * Rtilde *
          Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
            Real.log (k / δ) / (m : ℝ)) * Real.log (1 / δ)) := by
        refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity)
    _ = 34000 * Rtilde *
          Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
          Real.log (k / δ) * Real.log (1 / δ) := by
        have h4 : Real.sqrt (4 * Real.log (k / δ)) = 2 * Real.sqrt (Real.log (k / δ)) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        have hsep : Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
            Real.log (k / δ) / (m : ℝ)) =
            Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
            Real.sqrt (Real.log (k / δ)) := by
          rw [show k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) * Real.log (k / δ) / (m : ℝ) =
              (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) * Real.log (k / δ) by
                ring,
            Real.sqrt_mul (by positivity)]
        rw [h4, hsep]
        have hsq : Real.sqrt (Real.log (k / δ)) * Real.sqrt (Real.log (k / δ)) =
            Real.log (k / δ) := Real.mul_self_sqrt hlogkδ_pos.le
        calc 2 * Real.sqrt (Real.log (k / δ)) * (17000 * Rtilde *
                (Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
                  Real.sqrt (Real.log (k / δ))) * Real.log (1 / δ))
            = 34000 * Rtilde *
                Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
                (Real.sqrt (Real.log (k / δ)) * Real.sqrt (Real.log (k / δ))) *
                Real.log (1 / δ) := by ring
          _ = _ := by rw [hsq]

private lemma expect_sup'_abs_sum_rademacher_quad_le_aux {I : Type*} [Fintype I] [Nonempty I]
    {m : ℕ} (hm : 0 < m) {X : Fin m → I → ℝ} (hX : ∀ i j, |X i j| ≤ 1)
    {k : ℝ} (hk : 1 ≤ k) {F : Finset (I → ℝ)} (hF : F.Nonempty)
    (hF_l1 : ∀ z ∈ F, (∑ j : I, |z j|) ≤ Real.sqrt k)
    {δ Rtilde : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hR_ge : 1 ≤ Rtilde)
    (hR_le : ∀ z ∈ F, (m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : I, z j * X i j) ^ 2 ≤ Rtilde ^ 2) :
    (𝔼 ε : Fin m → ℤˣ, F.sup' hF fun z ↦
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * (∑ j : I, z j * X i j) ^ 2|) ≤
      12 * Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) +
        3 * δ * Rtilde ^ 2 +
        34000 * Rtilde *
          Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
          Real.log (k / δ) * Real.log (1 / δ) := by
  have hR_pos : 0 < Rtilde := lt_of_lt_of_le zero_lt_one hR_ge
  obtain ⟨L, qmax, hL_spec, ht_le_sk, hL_le_log, hqmax_spec, hqmax_log, hqmax_card⟩ :=
    exists_dyadic_L_qmax hk hδ_pos hδ_half
  have hqmax_ne : (Finset.univ : Finset (Fin qmax)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hqmax_spec.1⟩⟩
  have hshell : ∀ r : Fin L,
      ∃ Mtilde : Fin qmax → (Fin m → ℤˣ) → ℝ,
        (∀ q : Fin qmax, ∀ ε, 0 ≤ Mtilde q ε) ∧
        (∀ q : Fin qmax, ∀ w ∈ F.filter (fun z ↦
            ((2 : ℝ) ^ (r : ℕ)) ^ 2 * ((Finset.univ.filter (fun i : Fin m ↦
              (2 : ℝ) ^ (r : ℕ) < |∑ j : I, z j * X i j|)).card : ℝ) / (m : ℝ) ≤
              ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * Rtilde ^ 2)), ∀ ε : Fin m → ℤˣ,
          |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
              phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, w j * X i j)| ≤
            ((2 : ℝ) ^ (q : ℕ))⁻¹ * δ * Rtilde ^ 2 + Mtilde q ε) ∧
        Real.sqrt (𝔼 ε : Fin m → ℤˣ,
          (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
            (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde q ε) ^ 2)) ≤
          17000 * Rtilde *
            Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
              Real.log (k / δ) / (m : ℝ)) * Real.log (1 / δ) :=
    fun r ↦ exists_shell_chaining_bound hm hX hk hδ_pos hδ_half
      (one_le_pow₀ one_le_two) (ht_le_sk r) hR_ge hF_l1 hqmax_spec.1 hqmax_log hqmax_card
  have hM_skolem : ∃ Mtilde : Fin L → Fin qmax → (Fin m → ℤˣ) → ℝ,
      ∀ r : Fin L,
        (∀ q : Fin qmax, ∀ ε, 0 ≤ Mtilde r q ε) ∧
        (∀ q : Fin qmax, ∀ w ∈ F.filter (fun z ↦
            ((2 : ℝ) ^ (r : ℕ)) ^ 2 * ((Finset.univ.filter (fun i : Fin m ↦
              (2 : ℝ) ^ (r : ℕ) < |∑ j : I, z j * X i j|)).card : ℝ) / (m : ℝ) ≤
              ((2 : ℝ) ^ (q : ℕ))⁻¹ * (2 * Rtilde ^ 2)), ∀ ε : Fin m → ℤˣ,
          |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
              phiShell ((2 : ℝ) ^ (r : ℕ)) (∑ j : I, w j * X i j)| ≤
            ((2 : ℝ) ^ (q : ℕ))⁻¹ * δ * Rtilde ^ 2 + Mtilde r q ε) ∧
        Real.sqrt (𝔼 ε : Fin m → ℤˣ,
          (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
            (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)) ≤
          17000 * Rtilde *
            Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) *
              Real.log (k / δ) / (m : ℝ)) * Real.log (1 / δ) :=
    ⟨fun r ↦ Classical.choose (hshell r), fun r ↦ Classical.choose_spec (hshell r)⟩
  obtain ⟨Mtilde, hM_spec⟩ := hM_skolem
  have hsup_pt : ∀ ε : Fin m → ℤˣ,
      (F.sup' hF fun z ↦
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * (∑ j : I, z j * X i j) ^ 2|) ≤
      (F.sup' hF fun z ↦
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiZero (∑ j : I, z j * X i j)|) +
      3 * δ * Rtilde ^ 2 +
      Real.sqrt 2 * Real.sqrt (∑ r : Fin L,
        (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
          (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2)) := fun ε ↦
    Finset.sup'_le hF _ fun z hz ↦
      (quad_decomp_pointwise_bound hm hL_spec.1 hqmax_spec.1 hX hδ_pos hR_pos
        hL_spec.2 hqmax_spec.2 hF_l1 hR_le Mtilde (fun r ↦ (hM_spec r).2.1) hqmax_ne hz ε).trans
      (add_le_add (add_le_add (Finset.le_sup' (f := fun w : I → ℝ ↦
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiZero (∑ j : I, w j * X i j)|) hz)
        le_rfl) le_rfl)
  have hexp_split : (𝔼 ε : Fin m → ℤˣ, F.sup' hF fun z ↦
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * (∑ j : I, z j * X i j) ^ 2|) ≤
      (𝔼 ε : Fin m → ℤˣ, F.sup' hF fun z ↦
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * phiZero (∑ j : I, z j * X i j)|) +
      3 * δ * Rtilde ^ 2 +
      Real.sqrt 2 * (𝔼 ε : Fin m → ℤˣ, Real.sqrt (∑ r : Fin L,
        (Finset.univ : Finset (Fin qmax)).sup' hqmax_ne
          (fun q : Fin qmax ↦ (2 : ℝ) ^ (q : ℕ) * (Mtilde r q ε) ^ 2))) := by
    refine (Finset.expect_le_expect fun ε _ ↦ hsup_pt ε).trans_eq ?_
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  exact hexp_split.trans (add_le_add (add_le_add (expect_sup'_phiZero_le hm hX hk hF hF_l1) le_rfl)
    (rademacher_chaining_final_bound hm hqmax_spec.1 hk hδ_pos hδ_half hR_ge
      hL_le_log hqmax_ne Mtilde (fun r ↦ (hM_spec r).2.2)))

/-- **Deterministic-sample dyadic energy-bucketing Rademacher chaining bound**:
for any nonempty finite index type `I`, sample size `m ≥ 1`, matrix `X : Fin m → I → ℝ` with
`|X i j| ≤ 1`, sparsity `k ≥ 1`, nonempty finite set `F ⊆ √k B_1^I`, and `0 < δ ≤ 1 / 2`,
setting `Rtilde = max 1 (max_{z ∈ F} √(m⁻¹ ∑ i, ⟨X i, z⟩^2))`, the empirical quadratic
Rademacher complexity satisfies
`𝔼 ε, max_{z ∈ F} |m⁻¹ ∑ i, ε_i ⟨X i, z⟩^2| ≤ 12 √(k log(e|I|) / m) + 3 δ Rtilde^2 +
34000 Rtilde √(k log(e|I|) / m) log(k / δ) log(1 / δ)`. -/
theorem expect_sup'_abs_sum_rademacher_quad_le {I : Type*} [Fintype I] [Nonempty I]
    {m : ℕ} (hm : 0 < m) {X : Fin m → I → ℝ} (hX : ∀ i j, |X i j| ≤ 1)
    {k : ℝ} (hk : 1 ≤ k) {F : Finset (I → ℝ)} (hF : F.Nonempty)
    (hF_l1 : ∀ z ∈ F, (∑ j : I, |z j|) ≤ Real.sqrt k)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    let Rtilde : ℝ := max 1 (F.sup' hF fun z ↦
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : I, z j * X i j) ^ 2))
    (𝔼 ε : Fin m → ℤˣ, F.sup' hF fun z ↦
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * (∑ j : I, z j * X i j) ^ 2|) ≤
      12 * Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) +
        3 * δ * Rtilde ^ 2 +
        34000 * Rtilde *
          Real.sqrt (k * Real.log (Real.exp 1 * (Fintype.card I : ℝ)) / (m : ℝ)) *
          Real.log (k / δ) * Real.log (1 / δ) := by
  refine expect_sup'_abs_sum_rademacher_quad_le_aux hm hX hk hF hF_l1 hδ_pos hδ_half
    (le_max_left _ _) fun z hz ↦ ?_
  have hle : Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : I, z j * X i j) ^ 2) ≤
      max 1 (F.sup' hF fun w ↦
        Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : I, w j * X i j) ^ 2)) :=
    (Finset.le_sup' (f := fun w ↦
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : I, w j * X i j) ^ 2)) hz).trans
      (le_max_right _ _)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rwa [Real.sq_sqrt (by positivity)] at hsq

end DyadicChaining

end PaperLib
