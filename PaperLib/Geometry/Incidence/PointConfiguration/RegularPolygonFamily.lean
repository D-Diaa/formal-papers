module

public import PaperLib.Geometry.Incidence.PointConfiguration.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular-Polygon Geometric `(3m)_4` and `(4m)_4` Configuration Families

Realizes the Grünbaum–Rigby / regular-polygon infinite families of geometric `(n_4)`
configurations in `ℙ ℝ (Fin 3 → ℝ)` under `Projectivization.orthogonal`:

* `PaperLib.PointConfiguration.exists_isGeomConfig_three_mul_four_real`: for every `m ≥ 7`, there
  exists a geometric `((3 * m)_4)` configuration in `ℙ ℝ (Fin 3 → ℝ)` built from three regular
  `m`-gon point orbits and three regular `m`-gon dual-line orbits with `(3, 3)` incidence block
  structure.
* `PaperLib.PointConfiguration.exists_isGeomConfig_four_mul_four_real`: for every `m ≥ 5`, there
  exists a geometric `((4 * m)_4)` configuration in `ℙ ℝ (Fin 3 → ℝ)` built from four regular
  `m`-gon point orbits and four regular `m`-gon dual-line orbits.
* `PaperLib.PointConfiguration.exists_isGeomConfig_twenty_four_real_crossRatio_phi`: at `m = 5`
  (`20_4`), the configuration exhibits four collinear points on a line of the configuration whose
  projective cross-ratio equals the golden ratio `(1 + Real.sqrt 5) / 2`.

## Main results

* `PaperLib.PointConfiguration.exists_isGeomConfig_three_mul_four_real`
* `PaperLib.PointConfiguration.exists_isGeomConfig_four_mul_four_real`
* `PaperLib.PointConfiguration.exists_isGeomConfig_twenty_four_real_crossRatio_phi`

## References

* B. Grünbaum and J. F. Rigby, *The real configuration (21_4)* (1990), J. London Math. Soc. (2) 41,
  336-346.
* B. Grünbaum, *Musings on an example of Danzer's* (2008), European J. Combin 29, 1910-1918.
* B. Grünbaum, *Configurations of Points and Lines* (2009), Graduate Studies in Mathematics 103, Ch.
  3.
-/

public section

open Finset Projectivization
open scoped LinearAlgebra.Projectivization

namespace PaperLib.PointConfiguration

/-! ### 1. Projective Polar-Coordinate, Periodicity, and Counting Helpers -/

section Helpers

private lemma polar_ne_zero (r α : ℝ) : (![r * Real.cos α, r * Real.sin α, 1] : Fin 3 → ℝ) ≠ 0 :=
  fun h ↦ one_ne_zero
    (by have h2 := congrFun h 2; simpa only [Matrix.cons_val, Pi.zero_apply] using h2)

private lemma dualLine_polar_ne_zero {d : ℝ} (hd : d ≠ 0) (α : ℝ) :
    (![Real.cos α, Real.sin α, -d] : Fin 3 → ℝ) ≠ 0 :=
  fun h ↦ neg_ne_zero.mpr hd
    (by have h2 := congrFun h 2; simpa only [Matrix.cons_val, Pi.zero_apply] using h2)

private lemma polar_dot_dualLine (r d α β : ℝ) :
    (![r * Real.cos α, r * Real.sin α, 1] : Fin 3 → ℝ) ⬝ᵥ ![Real.cos β, Real.sin β, -d] =
      r * Real.cos (α - β) - d := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [Real.cos_sub]
  ring

private lemma mk_polarPoint_eq_implies {r₁ r₂ α β : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {h₁ : (![r₁ * Real.cos α, r₁ * Real.sin α, 1] : Fin 3 → ℝ) ≠ 0}
    {h₂ : (![r₂ * Real.cos β, r₂ * Real.sin β, 1] : Fin 3 → ℝ) ≠ 0}
    (heq : mk ℝ ![r₁ * Real.cos α, r₁ * Real.sin α, 1] h₁ =
      mk ℝ ![r₂ * Real.cos β, r₂ * Real.sin β, 1] h₂) :
    r₁ = r₂ ∧ ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = α - β := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ _ h₁ h₂).mp heq
  have hc2 : (c : ℝ) = 1 := by
    have h2' := congrFun hc 2
    simpa only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, mul_one] using h2'
  have h0' : r₂ * Real.cos β = r₁ * Real.cos α := by
    have h0'' := congrFun hc 0
    simpa only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hc2, one_mul,
      Matrix.cons_val_zero] using h0''
  have h1' : r₂ * Real.sin β = r₁ * Real.sin α := by
    have h1'' := congrFun hc 1
    simpa only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hc2, one_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero] using h1''
  have hsq : r₁ ^ 2 = r₂ ^ 2 := by
    calc r₁ ^ 2 = r₁ ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = (r₁ * Real.cos α) ^ 2 + (r₁ * Real.sin α) ^ 2 := by ring
      _ = (r₂ * Real.cos β) ^ 2 + (r₂ * Real.sin β) ^ 2 := by rw [h0', h1']
      _ = r₂ ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) := by ring
      _ = r₂ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hr : r₁ = r₂ := (sq_eq_sq₀ hr₁.le hr₂.le).mp hsq
  subst hr
  have hca : Real.cos α = Real.cos β := (mul_left_cancel₀ hr₁.ne' h0').symm
  have hsa : Real.sin α = Real.sin β := (mul_left_cancel₀ hr₁.ne' h1').symm
  have hcab : Real.cos (α - β) = 1 := by
    rw [Real.cos_sub, hca, hsa, ← sq, ← sq]
    exact Real.cos_sq_add_sin_sq β
  exact ⟨rfl, (Real.cos_eq_one_iff (α - β)).mp hcab⟩

private lemma mk_polarLine_eq_implies {d₁ d₂ α β : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {h₁ : (![Real.cos α, Real.sin α, -d₁] : Fin 3 → ℝ) ≠ 0}
    {h₂ : (![Real.cos β, Real.sin β, -d₂] : Fin 3 → ℝ) ≠ 0}
    (heq : mk ℝ ![Real.cos α, Real.sin α, -d₁] h₁ = mk ℝ ![Real.cos β, Real.sin β, -d₂] h₂) :
    d₁ = d₂ ∧ ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = α - β := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ _ h₁ h₂).mp heq
  have h0 : (c : ℝ) * Real.cos β = Real.cos α := by
    have h0' := congrFun hc 0
    simpa only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] using h0'
  have h1 : (c : ℝ) * Real.sin β = Real.sin α := by
    have h1' := congrFun hc 1
    simpa only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero] using h1'
  have h2 : (c : ℝ) * (-d₂) = -d₁ := by
    have h2' := congrFun hc 2
    simpa only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] using h2'
  have hc_sq : (c : ℝ) ^ 2 = 1 := by
    calc (c : ℝ) ^ 2 = (c : ℝ) ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = ((c : ℝ) * Real.cos β) ^ 2 + ((c : ℝ) * Real.sin β) ^ 2 := by ring
      _ = Real.cos α ^ 2 + Real.sin α ^ 2 := by rw [h0, h1]
      _ = 1 := Real.cos_sq_add_sin_sq α
  have hc1 : (c : ℝ) = 1 := by
    rcases sq_eq_one_iff.mp hc_sq with hc_pos | hc_neg
    · exact hc_pos
    · exfalso; rw [hc_neg] at h2; linarith only [hd₁, hd₂, h2]
  have hd : d₁ = d₂ := by rw [hc1] at h2; linarith only [h2]
  subst hd
  have hca : Real.cos α = Real.cos β := by rw [← h0, hc1, one_mul]
  have hsa : Real.sin α = Real.sin β := by rw [← h1, hc1, one_mul]
  have hcab : Real.cos (α - β) = 1 := by
    rw [Real.cos_sub, hca, hsa, ← sq, ← sq]
    exact Real.cos_sq_add_sin_sq β
  exact ⟨rfl, (Real.cos_eq_one_iff (α - β)).mp hcab⟩

private lemma cos_eq_cos_iff_real {x y : ℝ} :
    Real.cos x = Real.cos y ↔ ∃ k : ℤ, y = 2 * k * Real.pi + x ∨ y = 2 * k * Real.pi - x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ha := Real.cos_add ((x + y) / 2) ((x - y) / 2)
    have hb := Real.cos_sub ((x + y) / 2) ((x - y) / 2)
    rw [show (x + y) / 2 + (x - y) / 2 = x by ring] at ha
    rw [show (x + y) / 2 - (x - y) / 2 = y by ring] at hb
    rcases mul_eq_zero.mp (by linarith only [ha, hb, h] : -2 * Real.sin ((x + y) / 2) *
        Real.sin ((x - y) / 2) = 0) with h0 | h0
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num))
      exact ⟨k, Or.inr (by linarith only [hk])⟩
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
      exact ⟨-k, Or.inl (by push_cast; linarith only [hk])⟩
  · rintro ⟨k, rfl | rfl⟩
    · rw [add_comm, show (2 : ℝ) * k * Real.pi = (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]
    · rw [← Real.cos_neg (2 * (k : ℝ) * Real.pi - x), show -(2 * (k : ℝ) * Real.pi - x) =
        x + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi]

private lemma cos_int_mul_pi_div_eq_cos_iff {m : ℕ} (hm : 0 < m) (a b : ℤ) :
    Real.cos ((a : ℝ) * (Real.pi / m)) = Real.cos ((b : ℝ) * (Real.pi / m)) ↔
      (2 * (m : ℤ)) ∣ (b - a) ∨ (2 * (m : ℤ)) ∣ (b + a) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [cos_eq_cos_iff_real]
  constructor
  · rintro ⟨k, hk | hk⟩
    · have hk' : (b : ℝ) * Real.pi = ((2 * k * m + a : ℤ) : ℝ) * Real.pi := by
        have hmul := congrArg (· * (m : ℝ)) hk
        push_cast
        have h1 : ((b : ℝ) * (Real.pi / m)) * m = b * Real.pi := by field_simp
        have h2 : (2 * (k : ℝ) * Real.pi + (a : ℝ) * (Real.pi / m)) * m =
            (2 * k * m + a : ℝ) * Real.pi := by field_simp
        linarith only [hmul, h1, h2]
      have hbi : b = 2 * k * m + a := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hk'
      exact Or.inl ⟨k, by linarith only [hbi]⟩
    · have hk' : (b : ℝ) * Real.pi = ((2 * k * m - a : ℤ) : ℝ) * Real.pi := by
        have hmul := congrArg (· * (m : ℝ)) hk
        push_cast
        have h1 : ((b : ℝ) * (Real.pi / m)) * m = b * Real.pi := by field_simp
        have h2 : (2 * (k : ℝ) * Real.pi - (a : ℝ) * (Real.pi / m)) * m =
            (2 * k * m - a : ℝ) * Real.pi := by field_simp
        linarith only [hmul, h1, h2]
      have hbi : b = 2 * k * m - a := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hk'
      exact Or.inr ⟨k, by linarith only [hbi]⟩
  · rintro (⟨k, hba⟩ | ⟨k, hba⟩)
    · refine ⟨k, Or.inl ?_⟩
      have hb : (b : ℝ) = (2 * k * m + a : ℤ) := by
        exact_mod_cast (by linarith only [hba] : b = 2 * k * m + a)
      rw [hb]; push_cast; field_simp
    · refine ⟨k, Or.inr ?_⟩
      have hb : (b : ℝ) = (2 * k * m - a : ℤ) := by
        exact_mod_cast (by linarith only [hba] : b = 2 * k * m - a)
      rw [hb]; push_cast; field_simp

private lemma fin_int_sub_dvd_iff_eq {m : ℕ} (k j : Fin m) :
    (m : ℤ) ∣ ((k : ℤ) - (j : ℤ)) ↔ k = j := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by subst h; rw [sub_self]; exact dvd_zero _⟩
  have hq0 : q = 0 := by nlinarith only [(hq : (k : ℤ) - j = m * q), k.isLt, j.isLt]
  subst hq0; exact Fin.ext (by omega)

private lemma card_filter_fin_mod_pair_k {m : ℕ} (hm : 0 < m) {d : ℤ} (hd1 : 1 ≤ d)
    (hdm : d < m) (j : Fin m) :
    (Finset.univ.filter fun k : Fin m ↦
      (m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + d)).card = 2 := by
  classical
  let k₂ : Fin m := ⟨(j.1 + m - d.toNat) % m, Nat.mod_lt _ hm⟩
  have hk₂_val : (k₂ : ℕ) = (j.1 + m - d.toNat) % m := rfl
  have hk₂_ne : j ≠ k₂ := by
    intro heq
    have hval : j.1 = (j.1 + m - d.toNat) % m := congrArg Fin.val heq
    have h1 : d.toNat < m := by omega
    have h2 : 1 ≤ d.toNat := by omega
    by_cases hj : j.1 < d.toNat
    · have hlt : j.1 + m - d.toNat < m := by omega
      rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have heq' : j.1 + m - d.toNat = (j.1 - d.toNat) + m := by omega
      rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hsub : ∀ k : Fin m,
      ((m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + d)) ↔ (k = j ∨ k = k₂) := by
    intro k; rw [fin_int_sub_dvd_iff_eq]
    refine or_congr_right ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hq01 : q = 0 ∨ q = 1 := by
        have hlt1 : -((m : ℤ)) < (k : ℤ) - j + d := by omega
        have hlt2 : (k : ℤ) - j + d < 2 * m := by omega
        have h1 : -1 < q := by nlinarith only [hq, hlt1, hlt2]
        have h2 : q < 2 := by nlinarith only [hq, hlt1, hlt2]
        omega
      apply Fin.ext; rw [hk₂_val]; rcases hq01 with rfl | rfl
      · have heq' : j.1 + m - d.toNat = (j.1 - d.toNat) + m := by omega
        rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · subst h; by_cases hj : j.1 < d.toNat
      · refine ⟨1, ?_⟩; rw [hk₂_val, Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨0, ?_⟩; have heq' : j.1 + m - d.toNat = (j.1 - d.toNat) + m := by omega
        rw [hk₂_val, heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hset : (Finset.univ.filter fun k : Fin m ↦
      (m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + d)) = {j, k₂} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hsub k]
  rw [hset, Finset.card_pair hk₂_ne]

private lemma card_filter_fin_mod_pair_j {m : ℕ} (hm : 0 < m) {d : ℤ} (hd1 : 1 ≤ d)
    (hdm : d < m) (k : Fin m) :
    (Finset.univ.filter fun j : Fin m ↦
      (m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + d)).card = 2 := by
  classical
  let j₂ : Fin m := ⟨(k.1 + d.toNat) % m, Nat.mod_lt _ hm⟩
  have hj₂_val : (j₂ : ℕ) = (k.1 + d.toNat) % m := rfl
  have hj₂_ne : k ≠ j₂ := by
    intro heq
    have hval : k.1 = (k.1 + d.toNat) % m := congrArg Fin.val heq
    have h1 : d.toNat < m := by omega
    have h2 : 1 ≤ d.toNat := by omega
    by_cases hk : k.1 + d.toNat < m
    · rw [Nat.mod_eq_of_lt hk] at hval; omega
    · have heq' : k.1 + d.toNat = (k.1 + d.toNat - m) + m := by omega
      rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hsub : ∀ j : Fin m,
      ((m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + d)) ↔ (j = k ∨ j = j₂) := by
    intro j; rw [fin_int_sub_dvd_iff_eq, eq_comm (a := k) (b := j)]
    refine or_congr_right ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hq01 : q = 0 ∨ q = 1 := by
        have hlt1 : -((m : ℤ)) < (k : ℤ) - j + d := by omega
        have hlt2 : (k : ℤ) - j + d < 2 * m := by omega
        have h1 : -1 < q := by nlinarith only [hq, hlt1, hlt2]
        have h2 : q < 2 := by nlinarith only [hq, hlt1, hlt2]
        omega
      apply Fin.ext; rw [hj₂_val]; rcases hq01 with rfl | rfl
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have heq' : k.1 + d.toNat = (k.1 + d.toNat - m) + m := by omega
        rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · subst h; by_cases hk : k.1 + d.toNat < m
      · refine ⟨0, ?_⟩; rw [hj₂_val, Nat.mod_eq_of_lt hk]; omega
      · refine ⟨1, ?_⟩; have heq' : k.1 + d.toNat = (k.1 + d.toNat - m) + m := by omega
        rw [hj₂_val, heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hset : (Finset.univ.filter fun j : Fin m ↦
      (m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + d)) = {k, j₂} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hsub j]
  rw [hset, Finset.card_pair hj₂_ne]

private lemma card_filter_prod_eq_sum {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [∀ a, DecidablePred fun b : B ↦ R a b] :
    (Finset.univ.filter fun x : A × B ↦ R x.1 x.2).card =
      ∑ a : A, (Finset.univ.filter fun b : B ↦ R a b).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]

end Helpers

/-! ### 2. The `(3m)_4` Family for `m ≥ 7` -/

section ThreeMulFour

private noncomputable def threeRadii (θ : ℝ) : Fin 3 → ℝ :=
  ![1, Real.cos θ / Real.cos (3 * θ), Real.cos (2 * θ) / Real.cos (3 * θ)]

private noncomputable def threeDist (θ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ, Real.cos θ * Real.cos (2 * θ) / Real.cos (3 * θ), Real.cos (2 * θ)]

private def threePhi : Fin 3 → ℤ := ![0, 2, 1]

private def threePsi : Fin 3 → ℤ := ![-1, 0, -2]

private lemma three_theta_bounds {m : ℕ} (hm : 7 ≤ m) :
    let θ := Real.pi / m
    0 < θ ∧ 6 * θ < Real.pi ∧ 3 * θ < Real.pi / 2 ∧
      0 < Real.cos (3 * θ) ∧ Real.cos (3 * θ) < Real.cos (2 * θ) ∧
      Real.cos (2 * θ) < Real.cos θ ∧ Real.cos θ < 1 := by
  intro θ
  have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hθ0 : 0 < θ := div_pos Real.pi_pos (by linarith only [hm7])
  have h6 : 6 * θ < Real.pi := by
    dsimp [θ]; rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hm7])]
    nlinarith only [Real.pi_pos, hm7]
  have h3 : 3 * θ < Real.pi / 2 := by linarith only [h6]
  have hc3 : 0 < Real.cos (3 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθ0, Real.pi_pos], h3⟩
  have h32 : Real.cos (3 * θ) < Real.cos (2 * θ) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith only [hθ0])
      (by linarith only [h3, Real.pi_pos]) (by linarith only [hθ0])
  have h21 : Real.cos (2 * θ) < Real.cos θ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le
      (by linarith only [h3, hθ0, Real.pi_pos]) (by linarith only [hθ0])
  have h10 : Real.cos θ < 1 := by
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith only [hθ0, h3, Real.pi_pos]) hθ0
  exact ⟨hθ0, h6, h3, hc3, h32, h21, h10⟩

private lemma threeRadii_pos_inj {m : ℕ} (hm : 7 ≤ m) :
    (∀ s : Fin 3, 0 < threeRadii (Real.pi / m) s) ∧
      Function.Injective (threeRadii (Real.pi / m)) := by
  obtain ⟨_, _, _, hc3, h32, h21, _⟩ := three_theta_bounds hm
  have hc2 : 0 < Real.cos (2 * (Real.pi / m)) := hc3.trans h32
  have hc1 : 0 < Real.cos (Real.pi / m) := hc2.trans h21
  have hlt1 : 1 < Real.cos (2 * (Real.pi / m)) / Real.cos (3 * (Real.pi / m)) :=
    (one_lt_div hc3).mpr h32
  have hlt2 : Real.cos (2 * (Real.pi / m)) / Real.cos (3 * (Real.pi / m)) <
      Real.cos (Real.pi / m) / Real.cos (3 * (Real.pi / m)) :=
    div_lt_div_of_pos_right h21 hc3
  refine ⟨fun s ↦ match s with | 0 => one_pos | 1 => div_pos hc1 hc3 | 2 => div_pos hc2 hc3,
    fun s₁ s₂ hs ↦ ?_⟩
  have h02 : threeRadii (Real.pi / m) 0 < threeRadii (Real.pi / m) 2 := hlt1
  have h21 : threeRadii (Real.pi / m) 2 < threeRadii (Real.pi / m) 1 := hlt2
  have h01 : threeRadii (Real.pi / m) 0 < threeRadii (Real.pi / m) 1 := h02.trans h21
  match s₁, s₂ with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 => exact absurd hs h01.ne | 1, 0 => exact absurd hs h01.ne'
  | 0, 2 => exact absurd hs h02.ne | 2, 0 => exact absurd hs h02.ne'
  | 2, 1 => exact absurd hs h21.ne | 1, 2 => exact absurd hs h21.ne'

private lemma threeDist_pos_inj {m : ℕ} (hm : 7 ≤ m) :
    (∀ t : Fin 3, 0 < threeDist (Real.pi / m) t) ∧
      Function.Injective (threeDist (Real.pi / m)) := by
  obtain ⟨_, _, _, hc3, h32, h21, _⟩ := three_theta_bounds hm
  have hc2 : 0 < Real.cos (2 * (Real.pi / m)) := hc3.trans h32
  have hc1 : 0 < Real.cos (Real.pi / m) := hc2.trans h21
  have hlt : Real.cos (Real.pi / m) <
      Real.cos (Real.pi / m) * Real.cos (2 * (Real.pi / m)) / Real.cos (3 * (Real.pi / m)) := by
    rw [lt_div_iff₀ hc3]
    exact mul_lt_mul_of_pos_left h32 hc1
  refine ⟨fun t ↦ match t with | 0 => hc1 | 1 => div_pos (mul_pos hc1 hc2) hc3 | 2 => hc2,
    fun t₁ t₂ ht ↦ ?_⟩
  have h20 : threeDist (Real.pi / m) 2 < threeDist (Real.pi / m) 0 := h21
  have h01 : threeDist (Real.pi / m) 0 < threeDist (Real.pi / m) 1 := hlt
  have h21' : threeDist (Real.pi / m) 2 < threeDist (Real.pi / m) 1 := h20.trans h01
  match t₁, t₂ with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 2, 0 => exact absurd ht h20.ne | 0, 2 => exact absurd ht h20.ne'
  | 0, 1 => exact absurd ht h01.ne | 1, 0 => exact absurd ht h01.ne'
  | 2, 1 => exact absurd ht h21'.ne | 1, 2 => exact absurd ht h21'.ne'

private lemma cos_two_mul_int_theta_cases {m : ℕ} (hm : 7 ≤ m) (u : ℤ) :
    let θ := Real.pi / m
    Real.cos ((2 * u : ℤ) * θ) = 1 ∨
      Real.cos ((2 * u : ℤ) * θ) = Real.cos (2 * θ) ∨
      Real.cos ((2 * u : ℤ) * θ) ≤ Real.cos (4 * θ) := by
  intro θ
  have hm0 : 0 < m := by omega
  let r : ℕ := (u % m).toNat
  have hr_nonneg : (0 : ℤ) ≤ u % m := Int.emod_nonneg u (by omega)
  have hr_lt : r < m := by
    have hlt := Int.emod_lt_of_pos u (by omega : (0 : ℤ) < m)
    omega
  have hu_eq : ∃ q : ℤ, u = q * m + r := ⟨u / m, by
    have h := Int.emod_add_mul_ediv u m
    have hr' : (r : ℤ) = u % m := Int.toNat_of_nonneg hr_nonneg
    linarith only [h, hr']⟩
  obtain ⟨q, hq⟩ := hu_eq
  have hcos_r : Real.cos ((2 * u : ℤ) * θ) = Real.cos (2 * (r : ℝ) * θ) := by
    rw [hq]
    push_cast
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    have harg : (2 * (q * m + r)) * (Real.pi / m) = 2 * r * (Real.pi / m) + q * (2 * Real.pi) := by
      field_simp; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos_r]
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · left; rw [hr0, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero]
  rcases eq_or_ne r 1 with hr1 | hr1
  · right; left; rw [hr1, Nat.cast_one, mul_one]
  rcases eq_or_ne r (m - 1) with hrm1 | hrm1
  · right; left
    have hsub : 2 * (r : ℝ) * θ = 2 * Real.pi - 2 * θ := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
      have hrcast : (r : ℝ) = (m : ℝ) - 1 := by
        rw [hrm1, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hrcast]; dsimp [θ]; field_simp
    rw [hsub, Real.cos_two_pi_sub]
  · right; right
    by_cases hhalf : 2 * r ≤ m
    · refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
      · have := (three_theta_bounds hm).1; positivity
      · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
        have hr2 : (2 * r : ℝ) ≤ m := by exact_mod_cast hhalf
        dsimp [θ]
        calc 2 * (r : ℝ) * (Real.pi / m) = (2 * r) / m * Real.pi := by ring
          _ ≤ 1 * Real.pi := by gcongr; exact (div_le_one (by positivity)).mpr hr2
          _ = Real.pi := one_mul _
      · have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
        have hθ0 := (three_theta_bounds hm).1
        nlinarith only [hr2, hθ0]
    · let s := m - r
      have hs2 : 2 ≤ s := by omega
      have hs_eq : Real.cos (2 * (r : ℝ) * θ) = Real.cos (2 * (s : ℝ) * θ) := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
        have hs_cast : (s : ℝ) = (m : ℝ) - r := by
          rw [Nat.cast_sub hr_lt.le]
        have hsub : 2 * (r : ℝ) * θ = 2 * Real.pi - 2 * (s : ℝ) * θ := by
          rw [hs_cast]; dsimp [θ]; field_simp; ring
        rw [hsub, Real.cos_two_pi_sub]
      rw [hs_eq]
      refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
      · have := (three_theta_bounds hm).1; positivity
      · have hs_le : (2 * s : ℝ) ≤ m := by exact_mod_cast (by omega : 2 * s ≤ m)
        dsimp [θ]
        calc 2 * (s : ℝ) * (Real.pi / m) = (2 * s) / m * Real.pi := by ring
          _ ≤ 1 * Real.pi := by gcongr; exact (div_le_one (by positivity)).mpr hs_le
          _ = Real.pi := one_mul _
      · have hs2r : (2 : ℝ) ≤ s := by exact_mod_cast hs2
        have hθ0 := (three_theta_bounds hm).1
        nlinarith only [hs2r, hθ0]

private lemma three_non_incid_01 {m : ℕ} (hm : 7 ≤ m) :
    1 < threeDist (Real.pi / m) 1 := by
  obtain ⟨_, _, _, hc3, h32, h21, _⟩ := three_theta_bounds hm
  let θ := Real.pi / m
  change 1 < Real.cos θ * Real.cos (2 * θ) / Real.cos (3 * θ)
  rw [one_lt_div hc3]
  have h2 := Real.two_mul_cos_mul_cos θ (2 * θ)
  have harg1 : θ - 2 * θ = -θ := by ring
  have harg2 : θ + 2 * θ = 3 * θ := by ring
  rw [harg1, harg2, Real.cos_neg] at h2
  linarith only [h2, h32.trans h21]

private lemma three_non_incid_12 {m : ℕ} (hm : 7 ≤ m) (u : ℤ) :
    let θ := Real.pi / m
    Real.cos ((2 * u : ℤ) * θ) ≠ Real.cos (2 * θ) * Real.cos (3 * θ) / Real.cos θ := by
  intro θ
  obtain ⟨hθ0, h6, _, hc3, h32, h21, h10⟩ := three_theta_bounds hm
  have hc2 : 0 < Real.cos (2 * θ) := hc3.trans h32
  have hc1 : 0 < Real.cos θ := hc2.trans h21
  have hlt_top : Real.cos (2 * θ) * Real.cos (3 * θ) / Real.cos θ < Real.cos (2 * θ) := by
    rw [div_lt_iff₀ hc1]
    exact mul_lt_mul_of_pos_left (h32.trans h21) hc2
  have hlt_one : Real.cos (2 * θ) * Real.cos (3 * θ) / Real.cos θ < 1 :=
    hlt_top.trans (h21.trans h10)
  have hlt_bot : Real.cos (4 * θ) < Real.cos (2 * θ) * Real.cos (3 * θ) / Real.cos θ := by
    rw [lt_div_iff₀ hc1]
    have ha := Real.two_mul_cos_mul_cos (2 * θ) (3 * θ)
    have hb := Real.two_mul_cos_mul_cos (4 * θ) θ
    rw [show 2 * θ - 3 * θ = -θ by ring, Real.cos_neg, show 2 * θ + 3 * θ = 5 * θ by ring] at ha
    rw [show 4 * θ - θ = 3 * θ by ring, show 4 * θ + θ = 5 * θ by ring] at hb
    linarith only [ha, hb, h32.trans h21]
  rcases cos_two_mul_int_theta_cases hm u with h | h | h
  · rw [h]; exact hlt_one.ne'
  · rw [h]; exact hlt_top.ne'
  · exact ne_of_lt (h.trans_lt hlt_bot)

private lemma three_non_incid_20 {m : ℕ} (hm : 7 ≤ m) (u : ℤ) :
    let θ := Real.pi / m
    Real.cos ((2 * u : ℤ) * θ) ≠ Real.cos θ * Real.cos (3 * θ) / Real.cos (2 * θ) := by
  intro θ
  obtain ⟨hθ0, h6, _, hc3, h32, h21, h10⟩ := three_theta_bounds hm
  have hc2 : 0 < Real.cos (2 * θ) := hc3.trans h32
  have hc1 : 0 < Real.cos θ := hc2.trans h21
  have hlt_top : Real.cos θ * Real.cos (3 * θ) / Real.cos (2 * θ) < Real.cos (2 * θ) := by
    rw [div_lt_iff₀ hc2]
    have ha := Real.two_mul_cos_mul_cos θ (3 * θ)
    have hb := Real.two_mul_cos_mul_cos (2 * θ) (2 * θ)
    rw [show θ - 3 * θ = -(2 * θ) by ring, Real.cos_neg, show θ + 3 * θ = 4 * θ by ring] at ha
    rw [sub_self, Real.cos_zero, show 2 * θ + 2 * θ = 4 * θ by ring] at hb
    have hc2_lt : Real.cos (2 * θ) < 1 := h21.trans h10
    linarith only [ha, hb, hc2_lt]
  have hlt_one : Real.cos θ * Real.cos (3 * θ) / Real.cos (2 * θ) < 1 :=
    hlt_top.trans (h21.trans h10)
  have hlt_bot : Real.cos (4 * θ) < Real.cos θ * Real.cos (3 * θ) / Real.cos (2 * θ) := by
    rw [lt_div_iff₀ hc2]
    have ha := Real.two_mul_cos_mul_cos θ (3 * θ)
    have hb := Real.two_mul_cos_mul_cos (4 * θ) (2 * θ)
    rw [show θ - 3 * θ = -(2 * θ) by ring, Real.cos_neg, show θ + 3 * θ = 4 * θ by ring] at ha
    rw [show 4 * θ - 2 * θ = 2 * θ by ring, show 4 * θ + 2 * θ = 6 * θ by ring] at hb
    have h46 : Real.cos (6 * θ) < Real.cos (4 * θ) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith only [hθ0]) h6.le (by linarith only [hθ0])
    linarith only [ha, hb, h46]
  rcases cos_two_mul_int_theta_cases hm u with h | h | h
  · rw [h]; exact hlt_one.ne'
  · rw [h]; exact hlt_top.ne'
  · exact ne_of_lt (h.trans_lt hlt_bot)

/-- For every `m ≥ 7`, there exists a geometric `((3 * m)_4)` configuration in `ℙ ℝ (Fin 3 → ℝ)`
constructed from three regular `m`-gon point orbits and three regular `m`-gon dual-line orbits. -/
theorem exists_isGeomConfig_three_mul_four_real {m : ℕ} (hm : 7 ≤ m) :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig (3 * m) 4 P L := by
  classical
  let θ := Real.pi / m
  have hm0 : 0 < m := by omega
  obtain ⟨hRpos, hRinj⟩ := threeRadii_pos_inj hm
  obtain ⟨hDpos, hDinj⟩ := threeDist_pos_inj hm
  let pPt : Fin 3 → Fin m → ℙ ℝ (Fin 3 → ℝ) := fun s k ↦
    mk ℝ ![threeRadii θ s * Real.cos (((2 * (k : ℤ) + threePhi s : ℤ) : ℝ) * θ),
      threeRadii θ s * Real.sin (((2 * (k : ℤ) + threePhi s : ℤ) : ℝ) * θ), 1]
      (polar_ne_zero _ _)
  let lPt : Fin 3 → Fin m → ℙ ℝ (Fin 3 → ℝ) := fun t j ↦
    mk ℝ ![Real.cos (((2 * (j : ℤ) + threePsi t : ℤ) : ℝ) * θ),
      Real.sin (((2 * (j : ℤ) + threePsi t : ℤ) : ℝ) * θ), -(threeDist θ t)]
      (dualLine_polar_ne_zero (hDpos t).ne' _)
  have hp_inj : Function.Injective (fun x : Fin 3 × Fin m ↦ pPt x.1 x.2) := by
    rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ heq
    obtain ⟨hr, n, hn⟩ := mk_polarPoint_eq_implies (hRpos s₁) (hRpos s₂) heq
    have hs : s₁ = s₂ := hRinj hr
    subst hs
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    have hdiff : ((2 * (k₁ : ℤ) + threePhi s₁ : ℤ) : ℝ) * (Real.pi / m) -
        ((2 * (k₂ : ℤ) + threePhi s₁ : ℤ) : ℝ) * (Real.pi / m) =
        (((k₁ : ℤ) - k₂ : ℤ) : ℝ) * (2 * Real.pi) / m := by
      push_cast; ring
    have hpi : ((n * m : ℤ) : ℝ) * (2 * Real.pi) = (((k₁ : ℤ) - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      have hmul := congrArg (· * (m : ℝ)) hn
      rw [hdiff] at hmul
      push_cast at hmul ⊢
      field_simp at hmul ⊢
      linarith only [hmul]
    have hint : (n * m : ℤ) = (k₁ : ℤ) - k₂ := by
      exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' hpi
    have hk : k₁ = k₂ := (fin_int_sub_dvd_iff_eq k₁ k₂).mp ⟨n, by linarith only [hint]⟩
    subst hk; rfl
  have hl_inj : Function.Injective (fun x : Fin 3 × Fin m ↦ lPt x.1 x.2) := by
    rintro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ heq
    obtain ⟨hd, n, hn⟩ := mk_polarLine_eq_implies (hDpos t₁) (hDpos t₂) heq
    have ht : t₁ = t₂ := hDinj hd
    subst ht
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    have hdiff : ((2 * (j₁ : ℤ) + threePsi t₁ : ℤ) : ℝ) * (Real.pi / m) -
        ((2 * (j₂ : ℤ) + threePsi t₁ : ℤ) : ℝ) * (Real.pi / m) =
        (((j₁ : ℤ) - j₂ : ℤ) : ℝ) * (2 * Real.pi) / m := by
      push_cast; ring
    have hpi : ((n * m : ℤ) : ℝ) * (2 * Real.pi) = (((j₁ : ℤ) - j₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      have hmul := congrArg (· * (m : ℝ)) hn
      rw [hdiff] at hmul
      push_cast at hmul ⊢
      field_simp at hmul ⊢
      linarith only [hmul]
    have hint : (n * m : ℤ) = (j₁ : ℤ) - j₂ := by
      exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' hpi
    have hj : j₁ = j₂ := (fin_int_sub_dvd_iff_eq j₁ j₂).mp ⟨n, by linarith only [hint]⟩
    subst hj; rfl
  let P : Finset (ℙ ℝ (Fin 3 → ℝ)) := Finset.univ.image (fun x : Fin 3 × Fin m ↦ pPt x.1 x.2)
  let L : Finset (ℙ ℝ (Fin 3 → ℝ)) := Finset.univ.image (fun x : Fin 3 × Fin m ↦ lPt x.1 x.2)
  have hPcard : P.card = 3 * m := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hLcard : L.card = 3 * m := by
    rw [Finset.card_image_of_injective _ hl_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have horth_iff : ∀ s t : Fin 3, ∀ k j : Fin m,
      (pPt s k).orthogonal (lPt t j) ↔
        threeRadii θ s *
          Real.cos (((2 * ((k : ℤ) - j) + (threePhi s - threePsi t) : ℤ) : ℝ) * θ) =
            threeDist θ t := by
    intro s t k j
    rw [orthogonal_mk (polar_ne_zero _ _) (dualLine_polar_ne_zero (hDpos t).ne' _),
      polar_dot_dualLine, sub_eq_zero]
    have harg : ((2 * (k : ℤ) + threePhi s : ℤ) : ℝ) * θ -
        ((2 * (j : ℤ) + threePsi t : ℤ) : ℝ) * θ =
        ((2 * ((k : ℤ) - j) + (threePhi s - threePsi t) : ℤ) : ℝ) * θ := by
      push_cast; ring
    rw [harg]
  have hblock_hit : ∀ {s t : Fin 3} {d : ℤ}, 1 ≤ d → d ≤ 3 →
      (∀ k j : Fin m, (pPt s k).orthogonal (lPt t j) ↔
        Real.cos (((2 * ((k : ℤ) - j) + d : ℤ) : ℝ) * θ) = Real.cos ((d : ℝ) * θ)) →
      ∀ k j : Fin m, (pPt s k).orthogonal (lPt t j) ↔
        ((m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + d)) := by
    intro s t d hd1 hd3 hcos k j
    rw [hcos k j, cos_int_mul_pi_div_eq_cos_iff hm0 _ d]
    have heq1 : (d - (2 * ((k : ℤ) - j) + d) = -(2 * ((k : ℤ) - j))) := by ring
    have heq2 : (d + (2 * ((k : ℤ) - j) + d) = 2 * ((k : ℤ) - j + d)) := by ring
    rw [heq1, heq2, dvd_neg]
    exact or_congr ⟨fun ⟨q, hq⟩ ↦ ⟨q, by linarith only [hq]⟩,
      fun ⟨q, hq⟩ ↦ ⟨q, by linarith only [hq]⟩⟩
      ⟨fun ⟨q, hq⟩ ↦ ⟨q, by linarith only [hq]⟩, fun ⟨q, hq⟩ ↦ ⟨q, by linarith only [hq]⟩⟩
  have hc3_pos : 0 < Real.cos (3 * θ) := (three_theta_bounds hm).2.2.2.1
  have hc2_pos : 0 < Real.cos (2 * θ) := hc3_pos.trans (three_theta_bounds hm).2.2.2.2.1
  have hc1_pos : 0 < Real.cos θ := hc2_pos.trans (three_theta_bounds hm).2.2.2.2.2.1
  have hit00 : ∀ k j : Fin m, (pPt 0 k).orthogonal (lPt 0 j) ↔
      ((m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + 1)) :=
    hblock_hit (by decide) (by decide) fun k j ↦ by
      rw [horth_iff]; simp only [threeRadii, threeDist, threePhi, threePsi, Matrix.cons_val_zero,
        one_mul, Int.reduceSub, Int.cast_one]
  have hit02 : ∀ k j : Fin m, (pPt 0 k).orthogonal (lPt 2 j) ↔
      ((m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + 2)) :=
    hblock_hit (by decide) (by decide) fun k j ↦ by
      rw [horth_iff]; simp only [threeRadii, threeDist, threePhi, threePsi, Matrix.cons_val_zero,
        Matrix.cons_val, one_mul, Int.reduceSub]; norm_num
  have hit10 : ∀ k j : Fin m, (pPt 1 k).orthogonal (lPt 0 j) ↔
      ((m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + 3)) :=
    hblock_hit (by decide) (by decide) fun k j ↦ by
      rw [horth_iff]
      simp only [threeRadii, threeDist, threePhi, threePsi, Matrix.cons_val_one,
        Matrix.cons_val_zero, Int.reduceSub]
      rw [div_mul_eq_mul_div, div_eq_iff hc3_pos.ne', mul_left_cancel_iff_of_pos hc1_pos]
      norm_num
  have hit11 : ∀ k j : Fin m, (pPt 1 k).orthogonal (lPt 1 j) ↔
      ((m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + 2)) :=
    hblock_hit (by decide) (by decide) fun k j ↦ by
      rw [horth_iff]
      simp only [threeRadii, threeDist, threePhi, threePsi, Matrix.cons_val_one,
        Matrix.cons_val_zero, sub_zero]
      rw [div_mul_eq_mul_div, div_eq_div_iff hc3_pos.ne' hc3_pos.ne',
        mul_right_cancel_iff_of_pos hc3_pos, mul_left_cancel_iff_of_pos hc1_pos]
      norm_num
  have hit21 : ∀ k j : Fin m, (pPt 2 k).orthogonal (lPt 1 j) ↔
      ((m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + 1)) :=
    hblock_hit (by decide) (by decide) fun k j ↦ by
      rw [horth_iff]
      simp only [threeRadii, threeDist, threePhi, threePsi, Matrix.cons_val, Matrix.cons_val_one,
        sub_zero]
      rw [div_mul_eq_mul_div, div_eq_div_iff hc3_pos.ne' hc3_pos.ne',
        mul_right_cancel_iff_of_pos hc3_pos]
      norm_num
      exact ⟨fun h ↦ mul_left_cancel₀ hc2_pos.ne' (by linarith only [h]), fun h ↦ by rw [h]; ring⟩
  have hit22 : ∀ k j : Fin m, (pPt 2 k).orthogonal (lPt 2 j) ↔
      ((m : ℤ) ∣ ((k : ℤ) - j) ∨ (m : ℤ) ∣ ((k : ℤ) - j + 3)) :=
    hblock_hit (by decide) (by decide) fun k j ↦ by
      rw [horth_iff]
      simp only [threeRadii, threeDist, threePhi, threePsi, Matrix.cons_val, Int.reduceSub]
      rw [div_mul_eq_mul_div, div_eq_iff hc3_pos.ne', mul_left_cancel_iff_of_pos hc2_pos]
      norm_num
  have nohit01 : ∀ k j : Fin m, ¬ (pPt 0 k).orthogonal (lPt 1 j) := fun k j h ↦ by
    rw [horth_iff] at h
    have hR0 : threeRadii θ 0 = 1 := rfl
    rw [hR0, one_mul] at h
    have hD1 := three_non_incid_01 hm
    linarith only [h, hD1,
      Real.cos_le_one (((2 * ((k : ℤ) - j) + (threePhi 0 - threePsi 1) : ℤ) : ℝ) * θ)]
  have nohit12 : ∀ k j : Fin m, ¬ (pPt 1 k).orthogonal (lPt 2 j) := fun k j h ↦ by
    rw [horth_iff] at h
    simp only [threeRadii, threeDist, threePhi, threePsi, Matrix.cons_val_one, Matrix.cons_val,
      Int.reduceSub] at h
    have heq : Real.cos ((2 * ((k : ℤ) - j + 2) : ℤ) * θ) =
        Real.cos (2 * θ) * Real.cos (3 * θ) / Real.cos θ := by
      rw [show (2 * ((k : ℤ) - j + 2) : ℤ) = 2 * ((k : ℤ) - j) + 4 by ring]
      rw [eq_div_iff hc1_pos.ne']
      have h' := (div_eq_iff hc3_pos.ne').mp (by simpa only [div_mul_eq_mul_div] using h)
      push_cast at h' ⊢
      linarith only [h']
    exact three_non_incid_12 hm ((k : ℤ) - j + 2) heq
  have nohit20 : ∀ k j : Fin m, ¬ (pPt 2 k).orthogonal (lPt 0 j) := fun k j h ↦ by
    rw [horth_iff] at h
    simp only [threeRadii, threeDist, threePhi, threePsi, Matrix.cons_val, Matrix.cons_val_zero,
      Int.reduceSub] at h
    have heq : Real.cos ((2 * ((k : ℤ) - j + 1) : ℤ) * θ) =
        Real.cos θ * Real.cos (3 * θ) / Real.cos (2 * θ) := by
      rw [show (2 * ((k : ℤ) - j + 1) : ℤ) = 2 * ((k : ℤ) - j) + 2 by ring]
      rw [eq_div_iff hc2_pos.ne']
      have h' := (div_eq_iff hc3_pos.ne').mp (by simpa only [div_mul_eq_mul_div] using h)
      push_cast at h' ⊢
      linarith only [h']
    exact three_non_incid_20 hm ((k : ℤ) - j + 1) heq
  refine ⟨P, L, isGeomConfig_iff.mpr ⟨hPcard, hLcard, fun p hp ↦ ?_, fun l hl ↦ ?_⟩⟩
  · rcases Finset.mem_image.mp hp with ⟨⟨s, k⟩, _, rfl⟩
    have hflt : {l ∈ L | (pPt s k).orthogonal l} =
        (Finset.univ.filter fun x : Fin 3 × Fin m ↦ (pPt s k).orthogonal (lPt x.1 x.2)).image
          (fun x : Fin 3 × Fin m ↦ lPt x.1 x.2) := by
      ext l
      simp only [L, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨x, hEq⟩, h⟩ ↦ ⟨x, hEq ▸ h, hEq⟩, fun ⟨x, h, hEq⟩ ↦ ⟨⟨x, hEq⟩, hEq ▸ h⟩⟩
    rw [hflt, Finset.card_image_of_injective _ hl_inj,
      card_filter_prod_eq_sum (fun t j ↦ (pPt s k).orthogonal (lPt t j)), Fin.sum_univ_three]
    match s with
    | 0 =>
      rw [Finset.filter_congr fun j _ ↦ hit00 k j,
        card_filter_fin_mod_pair_j hm0 (by decide) (by omega) k,
        Finset.filter_eq_empty_iff.mpr (fun j _ ↦ nohit01 k j), Finset.card_empty,
        Finset.filter_congr fun j _ ↦ hit02 k j,
        card_filter_fin_mod_pair_j hm0 (by decide) (by omega) k]
    | 1 =>
      rw [Finset.filter_congr fun j _ ↦ hit10 k j,
        card_filter_fin_mod_pair_j hm0 (by decide) (by omega) k,
        Finset.filter_congr fun j _ ↦ hit11 k j,
        card_filter_fin_mod_pair_j hm0 (by decide) (by omega) k,
        Finset.filter_eq_empty_iff.mpr (fun j _ ↦ nohit12 k j), Finset.card_empty]
    | 2 =>
      rw [Finset.filter_eq_empty_iff.mpr (fun j _ ↦ nohit20 k j), Finset.card_empty,
        Finset.filter_congr fun j _ ↦ hit21 k j,
        card_filter_fin_mod_pair_j hm0 (by decide) (by omega) k,
        Finset.filter_congr fun j _ ↦ hit22 k j,
        card_filter_fin_mod_pair_j hm0 (by decide) (by omega) k]
  · rcases Finset.mem_image.mp hl with ⟨⟨t, j⟩, _, rfl⟩
    have hflt : {p ∈ P | p.orthogonal (lPt t j)} =
        (Finset.univ.filter fun x : Fin 3 × Fin m ↦ (pPt x.1 x.2).orthogonal (lPt t j)).image
          (fun x : Fin 3 × Fin m ↦ pPt x.1 x.2) := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨x, hEq⟩, h⟩ ↦ ⟨x, hEq ▸ h, hEq⟩, fun ⟨x, h, hEq⟩ ↦ ⟨⟨x, hEq⟩, hEq ▸ h⟩⟩
    rw [hflt, Finset.card_image_of_injective _ hp_inj,
      card_filter_prod_eq_sum (fun s k ↦ (pPt s k).orthogonal (lPt t j)), Fin.sum_univ_three]
    match t with
    | 0 =>
      rw [Finset.filter_congr fun k _ ↦ hit00 k j,
        card_filter_fin_mod_pair_k hm0 (by decide) (by omega) j,
        Finset.filter_congr fun k _ ↦ hit10 k j,
        card_filter_fin_mod_pair_k hm0 (by decide) (by omega) j,
        Finset.filter_eq_empty_iff.mpr (fun k _ ↦ nohit20 k j), Finset.card_empty]
    | 1 =>
      rw [Finset.filter_eq_empty_iff.mpr (fun k _ ↦ nohit01 k j), Finset.card_empty,
        Finset.filter_congr fun k _ ↦ hit11 k j,
        card_filter_fin_mod_pair_k hm0 (by decide) (by omega) j,
        Finset.filter_congr fun k _ ↦ hit21 k j,
        card_filter_fin_mod_pair_k hm0 (by decide) (by omega) j]
    | 2 =>
      rw [Finset.filter_congr fun k _ ↦ hit02 k j,
        card_filter_fin_mod_pair_k hm0 (by decide) (by omega) j,
        Finset.filter_eq_empty_iff.mpr (fun k _ ↦ nohit12 k j), Finset.card_empty,
        Finset.filter_congr fun k _ ↦ hit22 k j,
        card_filter_fin_mod_pair_k hm0 (by decide) (by omega) j]

end ThreeMulFour

/-! ### 3. The `(4m)_4` Family (`m ≥ 5`) and the `(20_4)` Golden Cross-Ratio -/

section FourMulFour

private noncomputable def fourZeta (m : ℕ) : ℝ := 2 * Real.pi / m

private noncomputable def fourTheta (m : ℕ) : ℝ :=
  (Real.arccos (2 * Real.cos (fourZeta m) ^ 2 - Real.cos (fourZeta m)) - fourZeta m) / 2

private noncomputable def fourRadii (θ ζ : ℝ) : Fin 4 → ℝ :=
  ![Real.cos ζ / Real.cos θ, Real.cos ζ / Real.cos (θ + ζ), 1, 1]

private noncomputable def fourDist (θ ζ : ℝ) : Fin 4 → ℝ :=
  ![Real.cos θ, Real.cos (θ + ζ), Real.cos ζ, Real.cos ζ]

private noncomputable def fourPhi (θ : ℝ) : Fin 4 → ℝ := ![0, 0, θ, -θ]

private noncomputable abbrev fourPsi (θ : ℝ) : Fin 4 → ℝ := fourPhi θ

private lemma fourRadii_eq (θ ζ : ℝ) :
    fourRadii θ ζ 0 = Real.cos ζ / Real.cos θ ∧ fourRadii θ ζ 1 = Real.cos ζ / Real.cos (θ + ζ) ∧
      fourRadii θ ζ 2 = 1 ∧ fourRadii θ ζ 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩

private lemma fourDist_eq (θ ζ : ℝ) :
    fourDist θ ζ 0 = Real.cos θ ∧ fourDist θ ζ 1 = Real.cos (θ + ζ) ∧
      fourDist θ ζ 2 = Real.cos ζ ∧ fourDist θ ζ 3 = Real.cos ζ := ⟨rfl, rfl, rfl, rfl⟩

private lemma fourPhi_eq (θ : ℝ) :
    fourPhi θ 0 = 0 ∧ fourPhi θ 1 = 0 ∧ fourPhi θ 2 = θ ∧ fourPhi θ 3 = -θ := ⟨rfl, rfl, rfl, rfl⟩

private lemma four_angle_bounds {m : ℕ} (hm : 5 ≤ m) :
    let ζ := fourZeta m; let θ := fourTheta m
    0 < ζ ∧ 2 * ζ < Real.pi ∧ 0 < θ ∧ 2 * θ < ζ ∧ θ + ζ < Real.pi / 2 ∧
      0 < Real.cos (θ + ζ) ∧ Real.cos (θ + ζ) < Real.cos ζ ∧
      Real.cos ζ < Real.cos θ ∧ Real.cos θ < 1 ∧
      Real.cos (2 * θ + ζ) = 2 * Real.cos ζ ^ 2 - Real.cos ζ ∧
      Real.cos θ * Real.cos (θ + ζ) = Real.cos ζ ^ 2 := by
  intro ζ θ; have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hζ0 : 0 < ζ := div_pos Real.two_pi_pos (by linarith only [hm5])
  have h2ζ : 2 * ζ < Real.pi := by
    dsimp [ζ, fourZeta]; rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hm5])]
    nlinarith only [Real.pi_pos, hm5]
  have hcζ0 : 0 < Real.cos ζ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hζ0, Real.pi_pos], by linarith only [h2ζ]⟩
  have hcζ1 : Real.cos ζ < 1 := by simpa only [Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith only [h2ζ, Real.pi_pos]) hζ0
  let X := 2 * Real.cos ζ ^ 2 - Real.cos ζ
  have hc2ζ_lt_X : Real.cos (2 * ζ) < X := by rw [Real.cos_two_mul]; dsimp [X]; linarith only [hcζ1]
  have hneg_lt_X : Real.cos (Real.pi - ζ) < X := by
    rw [Real.cos_pi_sub]; dsimp [X]; linarith only [sq_pos_of_pos hcζ0]
  have hX_lt_cζ : X < Real.cos ζ := by dsimp [X]; nlinarith only [hcζ0, hcζ1]
  have hX_ge : -1 ≤ X := (Real.neg_one_le_cos (2 * ζ)).trans hc2ζ_lt_X.le
  have hX_le : X ≤ 1 := hX_lt_cζ.le.trans hcζ1.le
  have harccos_gt_ζ : ζ < Real.arccos X := by
    rw [← Real.arccos_cos hζ0.le (by linarith only [h2ζ, hζ0])]
    exact Real.arccos_lt_arccos hX_ge hX_lt_cζ hcζ1.le
  have harccos_lt_2ζ : Real.arccos X < 2 * ζ := by
    rw [← Real.arccos_cos (by linarith only [hζ0]) h2ζ.le]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hc2ζ_lt_X hX_le
  have harccos_lt_pi_sub : Real.arccos X < Real.pi - ζ := by
    rw [← Real.arccos_cos (x := Real.pi - ζ) (by linarith only [h2ζ, hζ0]) (by linarith only [hζ0])]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hneg_lt_X hX_le
  have h2θ : 2 * θ + ζ = Real.arccos X := by dsimp [θ, fourTheta]; ring
  have hθ0 : 0 < θ := by linarith only [h2θ, harccos_gt_ζ]
  have h2θ_lt : 2 * θ < ζ := by linarith only [h2θ, harccos_lt_2ζ]
  have hθζ_lt : θ + ζ < Real.pi / 2 := by linarith only [h2θ, harccos_lt_pi_sub, hθ0]
  have hcθζ0 : 0 < Real.cos (θ + ζ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθ0, hζ0, Real.pi_pos], hθζ_lt⟩
  have hcθζ_lt_cζ : Real.cos (θ + ζ) < Real.cos ζ := Real.cos_lt_cos_of_nonneg_of_le_pi hζ0.le
    (by linarith only [hθζ_lt, Real.pi_pos]) (by linarith only [hθ0])
  have hcζ_lt_cθ : Real.cos ζ < Real.cos θ := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le
    (by linarith only [h2ζ, Real.pi_pos]) (by linarith only [hθ0, h2θ_lt])
  have hcθ1 : Real.cos θ < 1 := by simpa only [Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith only [hθζ_lt, hζ0, Real.pi_pos]) hθ0
  have hcos_2θζ : Real.cos (2 * θ + ζ) = X := h2θ ▸ Real.cos_arccos hX_ge hX_le
  have hprod : Real.cos θ * Real.cos (θ + ζ) = Real.cos ζ ^ 2 := by
    have h2 := Real.two_mul_cos_mul_cos θ (θ + ζ); rw [show θ - (θ + ζ) = -ζ by ring,
      show θ + (θ + ζ) = 2 * θ + ζ by ring, Real.cos_neg, hcos_2θζ] at h2
    dsimp [X] at h2; linarith only [h2]
  exact ⟨hζ0, h2ζ, hθ0, h2θ_lt, hθζ_lt, hcθζ0, hcθζ_lt_cζ, hcζ_lt_cθ, hcθ1, hcos_2θζ, hprod⟩

private lemma fourRadii_pos {m : ℕ} (hm : 5 ≤ m) (s : Fin 4) :
    0 < fourRadii (fourTheta m) (fourZeta m) s := by
  obtain ⟨_, _, _, _, _, hcθζ0, hcθζ_lt_cζ, hcζ_lt_cθ, _, _, _⟩ := four_angle_bounds hm
  have hcζ0 := hcθζ0.trans hcθζ_lt_cζ; have hcθ0 := hcζ0.trans hcζ_lt_cθ
  exact match s with | 0 => div_pos hcζ0 hcθ0 | 1 => div_pos hcζ0 hcθζ0 | 2 | 3 => one_pos

private lemma fourDist_pos {m : ℕ} (hm : 5 ≤ m) (t : Fin 4) :
    0 < fourDist (fourTheta m) (fourZeta m) t := by
  obtain ⟨_, _, _, _, _, hcθζ0, hcθζ_lt_cζ, hcζ_lt_cθ, _, _, _⟩ := four_angle_bounds hm
  have hcζ0 := hcθζ0.trans hcθζ_lt_cζ; have hcθ0 := hcζ0.trans hcζ_lt_cθ
  match t with | 0 => exact hcθ0 | 1 => exact hcθζ0 | 2 | 3 => exact hcζ0

private lemma fourRadii_eq_cases {m : ℕ} (hm : 5 ≤ m) {s₁ s₂ : Fin 4}
    (hs : fourRadii (fourTheta m) (fourZeta m) s₁ = fourRadii (fourTheta m) (fourZeta m) s₂) :
    s₁ = s₂ ∨ (s₁ = 2 ∧ s₂ = 3) ∨ (s₁ = 3 ∧ s₂ = 2) := by
  obtain ⟨_, _, _, _, _, hcθζ0, hcθζ_lt_cζ, hcζ_lt_cθ, _, _, _⟩ := four_angle_bounds hm
  have h02 : fourRadii (fourTheta m) (fourZeta m) 0 < 1 :=
    (div_lt_one ((hcθζ0.trans hcθζ_lt_cζ).trans hcζ_lt_cθ)).mpr hcζ_lt_cθ
  have h21 : 1 < fourRadii (fourTheta m) (fourZeta m) 1 := (one_lt_div hcθζ0).mpr hcθζ_lt_cζ
  have h01 := h02.trans h21; match s₁, s₂ with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact Or.inl rfl
  | 2, 3 => exact Or.inr (Or.inl ⟨rfl, rfl⟩) | 3, 2 => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | 0, 2 | 0, 3 => exact absurd hs h02.ne | 2, 0 | 3, 0 => exact absurd hs h02.ne'
  | 2, 1 | 3, 1 => exact absurd hs h21.ne | 1, 2 | 1, 3 => exact absurd hs h21.ne'
  | 0, 1 => exact absurd hs h01.ne | 1, 0 => exact absurd hs h01.ne'

private lemma fourDist_eq_cases {m : ℕ} (hm : 5 ≤ m) {t₁ t₂ : Fin 4}
    (ht : fourDist (fourTheta m) (fourZeta m) t₁ = fourDist (fourTheta m) (fourZeta m) t₂) :
    t₁ = t₂ ∨ (t₁ = 2 ∧ t₂ = 3) ∨ (t₁ = 3 ∧ t₂ = 2) := by
  obtain ⟨_, _, _, _, _, _, h12, h20, _, _, _⟩ := four_angle_bounds hm
  have h10 := h12.trans h20; match t₁, t₂ with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact Or.inl rfl
  | 2, 3 => exact Or.inr (Or.inl ⟨rfl, rfl⟩) | 3, 2 => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | 1, 2 | 1, 3 => exact absurd ht h12.ne | 2, 1 | 3, 1 => exact absurd ht h12.ne'
  | 2, 0 | 3, 0 => exact absurd ht h20.ne | 0, 2 | 0, 3 => exact absurd ht h20.ne'
  | 1, 0 => exact absurd ht h10.ne | 0, 1 => exact absurd ht h10.ne'

private lemma int_mul_ne_two_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a) (u : ℤ) :
    (u : ℝ) * a ≠ b ∧ (u : ℝ) * a ≠ -b := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hu1 : (u : ℝ) ≤ -1 := by exact_mod_cast (by omega : u ≤ -1)
    exact ⟨fun h ↦ by nlinarith only [ha, hb, hba, hu1, h],
      fun h ↦ by nlinarith only [ha, hb, hba, hu1, h]⟩
  · rw [Int.cast_zero, zero_mul]; exact ⟨hb.ne, by linarith only [hb]⟩
  · have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (by omega : 1 ≤ u)
    exact ⟨fun h ↦ by nlinarith only [ha, hb, hba, hu1, h],
      fun h ↦ by nlinarith only [ha, hb, hba, hu1, h]⟩

private noncomputable def fourPointVec (m : ℕ) (s : Fin 4) (k : Fin m) : Fin 3 → ℝ :=
  ![fourRadii (fourTheta m) (fourZeta m) s *
      Real.cos ((k : ℝ) * fourZeta m + fourPhi (fourTheta m) s),
    fourRadii (fourTheta m) (fourZeta m) s *
      Real.sin ((k : ℝ) * fourZeta m + fourPhi (fourTheta m) s), 1]

private noncomputable def fourPoint (m : ℕ) (s : Fin 4) (k : Fin m) : ℙ ℝ (Fin 3 → ℝ) :=
  mk ℝ (fourPointVec m s k) (polar_ne_zero _ _)

private noncomputable def fourLine (m : ℕ) (hm : 5 ≤ m) (t : Fin 4) (j : Fin m) :
    ℙ ℝ (Fin 3 → ℝ) :=
  mk ℝ ![Real.cos ((j : ℝ) * fourZeta m + fourPsi (fourTheta m) t),
      Real.sin ((j : ℝ) * fourZeta m + fourPsi (fourTheta m) t),
      -(fourDist (fourTheta m) (fourZeta m) t)]
    (dualLine_polar_ne_zero (fourDist_pos hm t).ne' _)

private lemma four_angle_diff_mul {m : ℕ} (hm : 5 ≤ m) (n : ℤ) (a b : Fin m) {δ : ℝ}
    (hn : (n : ℝ) * (2 * Real.pi) = (a : ℝ) * fourZeta m - (b : ℝ) * fourZeta m + δ) :
    (((n * m - ((a : ℤ) - b)) : ℤ) : ℝ) * fourZeta m = δ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi : (m : ℝ) * fourZeta m = 2 * Real.pi := by dsimp [fourZeta]; field_simp
  push_cast; linear_combination hn + (n : ℝ) * h2pi

private lemma four_orbit_injective {m : ℕ} (hm : 5 ≤ m) {p : Fin 4 × Fin m → ℙ ℝ (Fin 3 → ℝ)}
    (himp : ∀ {x y : Fin 4 × Fin m}, p x = p y →
      (x.1 = y.1 ∨ (x.1 = 2 ∧ y.1 = 3) ∨ (x.1 = 3 ∧ y.1 = 2)) ∧
        ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = ((x.2 : ℝ) * fourZeta m +
          fourPhi (fourTheta m) x.1) - ((y.2 : ℝ) * fourZeta m + fourPhi (fourTheta m) y.1)) :
    Function.Injective p := by
  rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ heq
  obtain ⟨hζ0, _, hθ0, h2θ_lt, _, _, _, _, _, _, _⟩ := four_angle_bounds hm
  obtain ⟨hs, n, hn⟩ := himp heq
  have hmul := four_angle_diff_mul hm n k₁ k₂ (δ := fourPhi (fourTheta m) s₁ -
    fourPhi (fourTheta m) s₂) (by linarith only [hn])
  rcases hs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h0 : (((n * m - ((k₁ : ℤ) - k₂)) : ℤ) : ℝ) * fourZeta m = 0 := by rw [hmul, sub_self]
    have hi : n * m - ((k₁ : ℤ) - k₂) = 0 := by
      exact_mod_cast (mul_eq_zero.mp h0).resolve_right hζ0.ne'
    exact congrArg (s₁, ·) ((fin_int_sub_dvd_iff_eq k₁ k₂).mp ⟨n, by linarith only [hi]⟩)
  · exact absurd (by rw [hmul]; dsimp [fourPhi]; ring)
      (int_mul_ne_two_mul hζ0 (by linarith only [hθ0]) h2θ_lt _).1
  · exact absurd (by rw [hmul]; dsimp [fourPhi]; ring)
      (int_mul_ne_two_mul hζ0 (by linarith only [hθ0]) h2θ_lt _).2

private lemma fourPoint_injective {m : ℕ} (hm : 5 ≤ m) :
    Function.Injective (fun x : Fin 4 × Fin m ↦ fourPoint m x.1 x.2) :=
  four_orbit_injective hm fun {x y} heq ↦ by
    obtain ⟨hr, n, hn⟩ :=
      mk_polarPoint_eq_implies (fourRadii_pos hm x.1) (fourRadii_pos hm y.1) heq
    exact ⟨fourRadii_eq_cases hm hr, n, hn⟩

private lemma fourLine_injective {m : ℕ} (hm : 5 ≤ m) :
    Function.Injective (fun x : Fin 4 × Fin m ↦ fourLine m hm x.1 x.2) :=
  four_orbit_injective hm fun {x y} heq ↦ by
    obtain ⟨hd, n, hn⟩ := mk_polarLine_eq_implies (fourDist_pos hm x.1) (fourDist_pos hm y.1) heq
    exact ⟨fourDist_eq_cases hm hd, n, hn⟩

private lemma card_filter_fin_mod_shift_k {m : ℕ} (hm : 0 < m) (d : ℤ) (j : Fin m) :
    (Finset.univ.filter fun k : Fin m ↦ (m : ℤ) ∣ ((k : ℤ) - j + d)).card = 1 := by
  let r : ℤ := ((j : ℤ) - d) % m; have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  let k₀ : Fin m := ⟨r.toNat, (Int.toNat_lt hr0).mpr (Int.emod_lt_of_pos _ (by omega))⟩
  have hk₀ : (k₀ : ℤ) = r := Int.toNat_of_nonneg hr0
  have hdiv := Int.emod_add_mul_ediv ((j : ℤ) - d) m
  rw [show Finset.univ.filter (fun k : Fin m ↦ (m : ℤ) ∣ ((k : ℤ) - j + d)) = {k₀} by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [show (k : ℤ) - j + d = ((k : ℤ) - k₀) - (m : ℤ) * (((j : ℤ) - d) / m) by
      rw [hk₀]; linarith only [hdiv]]
    exact ⟨fun ⟨c, hc⟩ ↦ (fin_int_sub_dvd_iff_eq k k₀).mp
      ⟨c + ((j : ℤ) - d) / m, by linarith only [hc]⟩,
      fun h ↦ by subst h; exact ⟨-(((j : ℤ) - d) / m), by ring⟩⟩, Finset.card_singleton]

private lemma card_filter_fin_mod_shift_j {m : ℕ} (hm : 0 < m) (d : ℤ) (k : Fin m) :
    (Finset.univ.filter fun j : Fin m ↦ (m : ℤ) ∣ ((k : ℤ) - j + d)).card = 1 := by
  rw [Finset.filter_congr fun j _ ↦ by rw [show (k : ℤ) - j + d = -((j : ℤ) - k + (-d)) by ring,
    Int.dvd_neg], card_filter_fin_mod_shift_k hm (-d) k]

private lemma card_filter_fin_mod_pm_one_k {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    (Finset.univ.filter fun k : Fin m ↦
      (m : ℤ) ∣ ((k : ℤ) - j - 1) ∨ (m : ℤ) ∣ ((k : ℤ) - j + 1)).card = 2 := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin m ↦ (m : ℤ) ∣ ((k : ℤ) - j + (-1)))
      (Finset.univ.filter fun k : Fin m ↦ (m : ℤ) ∣ ((k : ℤ) - j + 1)) :=
    Finset.disjoint_left.mpr fun k h₁ h₂ ↦ by
      obtain ⟨c₁, hc₁⟩ := (Finset.mem_filter.mp h₁).2; obtain ⟨c₂, hc₂⟩ :=
        (Finset.mem_filter.mp h₂).2
      have := Int.le_of_dvd (by norm_num) (⟨c₂ - c₁, by linarith only [hc₁, hc₂]⟩ : (m : ℤ) ∣ 2)
      omega
  rw [Finset.filter_congr (fun k _ ↦ by rw [sub_eq_add_neg ((k : ℤ) - j) 1]), Finset.filter_or,
    Finset.card_union_of_disjoint hdisj, card_filter_fin_mod_shift_k (by omega) (-1) j,
    card_filter_fin_mod_shift_k (by omega) 1 j]

private lemma card_filter_fin_mod_pm_one_j {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    (Finset.univ.filter fun j : Fin m ↦ (m : ℤ) ∣ ((k : ℤ) - j - 1) ∨
      (m : ℤ) ∣ ((k : ℤ) - j + 1)).card = 2 := by
  rw [Finset.filter_congr fun j _ ↦ by rw [show (k : ℤ) - j - 1 = -((j : ℤ) - k + 1) by ring,
    show (k : ℤ) - j + 1 = -((j : ℤ) - k - 1) by ring, Int.dvd_neg, Int.dvd_neg, or_comm],
    card_filter_fin_mod_pm_one_k hm k]

private lemma cos_int_mul_fourZeta_cases {m : ℕ} (hm : 5 ≤ m) (u : ℤ) :
    Real.cos ((u : ℝ) * fourZeta m) = 1 ∨
      Real.cos ((u : ℝ) * fourZeta m) = Real.cos (fourZeta m) ∨
      Real.cos ((u : ℝ) * fourZeta m) ≤ Real.cos (2 * fourZeta m) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r : ℕ := (u % m).toNat; have hr0 : (0 : ℤ) ≤ u % m := Int.emod_nonneg u (by omega)
  have hr_lt : r < m := (Int.toNat_lt hr0).mpr (Int.emod_lt_of_pos u (by omega))
  have hcos_r : Real.cos ((u : ℝ) * fourZeta m) = Real.cos ((r : ℝ) * fourZeta m) := by
    have hu : u = (u / m) * m + r :=
      by linarith only [Int.emod_add_mul_ediv u m, Int.toNat_of_nonneg hr0]
    rw [hu]; push_cast; dsimp only [fourZeta]
    rw [show (((u / m : ℤ) : ℝ) * m + r) * (2 * Real.pi / m) = (r : ℝ) * (2 * Real.pi / m) +
      (u / m : ℤ) * (2 * Real.pi) by field_simp; ring, Real.cos_add_int_mul_two_pi]
  rw [hcos_r]; rcases Nat.eq_zero_or_pos r with hr0 | _
  · left; rw [hr0, Nat.cast_zero, zero_mul, Real.cos_zero]
  rcases eq_or_ne r 1 with hr1 | _; · right; left; rw [hr1, Nat.cast_one, one_mul]
  rcases eq_or_ne r (m - 1) with hrm1 | _
  · right; left; rw [show (r : ℝ) * fourZeta m = 2 * Real.pi - fourZeta m by
      rw [hrm1, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; dsimp [fourZeta]; field_simp,
      Real.cos_two_pi_sub]
  · right; right; let t := if 2 * r ≤ m then r else m - r
    have ht_eq : Real.cos ((r : ℝ) * fourZeta m) = Real.cos ((t : ℝ) * fourZeta m) := by
      by_cases hhalf : 2 * r ≤ m <;> simp only [t, hhalf, ↓reduceIte]
      rw [show (r : ℝ) * fourZeta m = 2 * Real.pi - ((m - r : ℕ) : ℝ) * fourZeta m by
        rw [Nat.cast_sub hr_lt.le]; dsimp [fourZeta]; field_simp; ring, Real.cos_two_pi_sub]
    have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast (by dsimp [t]; split_ifs <;> omega)
    have ht_le : (2 * t : ℝ) ≤ m := by exact_mod_cast (by dsimp [t]; split_ifs <;> omega)
    have hζ0 := (four_angle_bounds hm).1; rw [ht_eq]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ (by nlinarith only [hζ0, ht2])
    dsimp only [fourZeta]; rw [show (t : ℝ) * (2 * Real.pi / m) = (2 * t) / m * Real.pi by ring]
    nlinarith only [Real.pi_pos, (div_le_one (by positivity : (0 : ℝ) < m)).mpr ht_le]

private lemma four_non_incid_00 {m : ℕ} (hm : 5 ≤ m) :
    1 < Real.cos (fourTheta m) ^ 2 / Real.cos (fourZeta m) := by
  obtain ⟨hζ0, h2ζ, hθ0, h2θ_lt, _, hcθζ0, hcθζ_lt_cζ, _, _, _, _⟩ := four_angle_bounds hm
  have hc_lt := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le (by linarith only [h2ζ, hζ0])
    (by linarith only [h2θ_lt] : fourTheta m < fourZeta m / 2)
  have hc_half : 0 < Real.cos (fourZeta m / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hζ0, Real.pi_pos], by linarith only [h2ζ, hζ0]⟩
  have hsq_lt : Real.cos (fourZeta m / 2) ^ 2 < Real.cos (fourTheta m) ^ 2 := by
    nlinarith only [hc_lt, hc_half]
  have hhalf_sq := Real.cos_two_mul (fourZeta m / 2)
  rw [show 2 * (fourZeta m / 2) = fourZeta m by ring] at hhalf_sq
  rw [one_lt_div (hcθζ0.trans hcθζ_lt_cζ)]
  linarith only [hsq_lt, hhalf_sq, Real.cos_sq_le_one (fourTheta m)]

private lemma four_non_incid_11 {m : ℕ} (hm : 5 ≤ m) (u : ℤ) :
    Real.cos ((u : ℝ) * fourZeta m) ≠
      Real.cos (fourTheta m + fourZeta m) ^ 2 / Real.cos (fourZeta m) := by
  obtain ⟨hζ0, h2ζ, hθ0, h2θ_lt, _, hcθζ0, hcθζ_lt_cζ, hcζ_lt_cθ, hcθ1, _, _⟩ :=
    four_angle_bounds hm
  have hcζ0 := hcθζ0.trans hcθζ_lt_cζ; have hcζ1 := hcζ_lt_cθ.trans hcθ1
  have hlt_top : Real.cos (fourTheta m + fourZeta m) ^ 2 / Real.cos (fourZeta m) <
      Real.cos (fourZeta m) := by rw [div_lt_iff₀ hcζ0]; nlinarith only [hcθζ0, hcθζ_lt_cζ]
  have hlt_bot : Real.cos (2 * fourZeta m) <
      Real.cos (fourTheta m + fourZeta m) ^ 2 / Real.cos (fourZeta m) := by
    rw [lt_div_iff₀ hcζ0]; by_cases hm6 : m ≤ 6
    · have h2ζ_gt : Real.pi / 2 < 2 * fourZeta m := by
        have hm6' : (m : ℝ) ≤ 6 := (by exact_mod_cast hm6); dsimp [fourZeta]
        rw [mul_div_assoc', lt_div_iff₀ (Nat.cast_pos.mpr (by omega))]
        nlinarith only [Real.pi_pos, hm6']
      have hc2ζ_neg : Real.cos (2 * fourZeta m) < 0 := by
        have h := Real.cos_pos_of_mem_Ioo (x := Real.pi - 2 * fourZeta m)
          ⟨by linarith only [h2ζ, Real.pi_pos], by linarith only [h2ζ_gt]⟩
        rw [Real.cos_pi_sub] at h; linarith only [h]
      nlinarith only [mul_neg_of_neg_of_pos hc2ζ_neg hcζ0, sq_pos_of_pos hcθζ0]
    · have h3ζ : 3 * fourZeta m < Real.pi := by
        have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast (by omega : 7 ≤ m)
        dsimp [fourZeta]; rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hm7])]
        nlinarith only [Real.pi_pos, hm7]
      have hcos_lt := Real.cos_lt_cos_of_nonneg_of_le_pi
        (by linarith only [hθ0, hζ0] : 0 ≤ 2 * (fourTheta m + fourZeta m)) h3ζ.le
        (by linarith only [h2θ_lt])
      have ha := Real.two_mul_cos_mul_cos (2 * fourZeta m) (fourZeta m)
      have hb := Real.cos_two_mul (fourTheta m + fourZeta m)
      rw [show 2 * fourZeta m - fourZeta m = fourZeta m by ring,
        show 2 * fourZeta m + fourZeta m = 3 * fourZeta m by ring] at ha
      linarith only [ha, hb, hcos_lt, hcζ1]
  rcases cos_int_mul_fourZeta_cases hm u with h | h | h <;>
    [exact h.symm ▸ (hlt_top.trans hcζ1).ne'; exact h.symm ▸ hlt_top.ne';
     exact (h.trans_lt hlt_bot).ne]

private lemma cos_mul_zeta_add_eq_cos_iff {m : ℕ} (hm : 5 ≤ m) (u : ℤ) (α β : ℝ) :
    Real.cos ((u : ℝ) * fourZeta m + α) = Real.cos β ↔
      ∃ n : ℤ, ((u - n * m : ℤ) : ℝ) * fourZeta m + α = β ∨
        ((u - n * m : ℤ) : ℝ) * fourZeta m + α = -β := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (m : ℝ) * fourZeta m = 2 * Real.pi := by dsimp [fourZeta]; field_simp
  rw [cos_eq_cos_iff_real]; constructor
  · rintro ⟨n, hn | hn⟩
    · exact ⟨-n, Or.inl (by push_cast; linear_combination -hn + (n : ℝ) * hpi)⟩
    · exact ⟨n, Or.inr (by push_cast; linear_combination hn - (n : ℝ) * hpi)⟩
  · rintro ⟨n, hn | hn⟩
    · exact ⟨-n, Or.inl (by push_cast at hn ⊢; linear_combination -hn - (n : ℝ) * hpi)⟩
    · exact ⟨n, Or.inr (by push_cast at hn ⊢; linear_combination hn + (n : ℝ) * hpi)⟩

private lemma cos_mul_zeta_eq_cos_zeta_iff {m : ℕ} (hm : 5 ≤ m) (u : ℤ) :
    Real.cos ((u : ℝ) * fourZeta m) = Real.cos (fourZeta m) ↔
      (m : ℤ) ∣ (u - 1) ∨ (m : ℤ) ∣ (u + 1) := by
  have hζ0 := (four_angle_bounds hm).1
  have hz (n c : ℤ) (h : ((u - n * m + c : ℤ) : ℝ) * fourZeta m = 0) : (m : ℤ) ∣ u + c :=
    ⟨n, by have h0 : u - n * m + c = 0 := by exact_mod_cast (mul_eq_zero.mp h).resolve_right hζ0.ne'
           linarith only [h0]⟩
  rw [← add_zero ((u : ℝ) * fourZeta m), cos_mul_zeta_add_eq_cos_iff hm]; constructor
  · rintro ⟨n, hn | hn⟩
    · exact Or.inl (hz n (-1) (by push_cast at hn ⊢; linear_combination hn))
    · exact Or.inr (hz n 1 (by push_cast at hn ⊢; linear_combination hn))
  · rintro (⟨q, hq⟩ | ⟨q, hq⟩) <;> refine ⟨q, ?_⟩
    · exact Or.inl (by rw [show ((u - q * m : ℤ) : ℝ) = 1 from by
        exact_mod_cast (by linarith only [hq] : u - q * m = 1), one_mul, add_zero])
    · exact Or.inr (by rw [show ((u - q * m : ℤ) : ℝ) = -1 from by
        exact_mod_cast (by linarith only [hq] : u - q * m = -1), add_zero]; ring)

private lemma cos_mul_zeta_pm_two_theta_ne_cos_zeta {m : ℕ} (hm : 5 ≤ m) (u : ℤ) :
    Real.cos ((u : ℝ) * fourZeta m + 2 * fourTheta m) ≠ Real.cos (fourZeta m) ∧
      Real.cos ((u : ℝ) * fourZeta m - 2 * fourTheta m) ≠ Real.cos (fourZeta m) := by
  obtain ⟨hζ0, _, hθ0, h2θ_lt, _, _, _, _, _, _, _⟩ := four_angle_bounds hm
  have hne := int_mul_ne_two_mul hζ0 (by linarith only [hθ0]) h2θ_lt
  constructor <;> intro h
  · rw [cos_mul_zeta_add_eq_cos_iff hm] at h; rcases h with ⟨n, hn | hn⟩
    · exact (hne (u - n * m - 1)).2 (by push_cast at hn ⊢; linear_combination hn)
    · exact (hne (u - n * m + 1)).2 (by push_cast at hn ⊢; linear_combination hn)
  · rw [sub_eq_add_neg, cos_mul_zeta_add_eq_cos_iff hm] at h; rcases h with ⟨n, hn | hn⟩
    · exact (hne (u - n * m - 1)).1 (by push_cast at hn ⊢; linear_combination hn)
    · exact (hne (u - n * m + 1)).1 (by push_cast at hn ⊢; linear_combination hn)

private lemma cos_mul_zeta_sub_theta_eq_iff {m : ℕ} (hm : 5 ≤ m) (u c : ℤ) :
    Real.cos ((u : ℝ) * fourZeta m - fourTheta m) =
        Real.cos (fourTheta m + (c : ℝ) * fourZeta m) ↔ (m : ℤ) ∣ (u + c) := by
  obtain ⟨hζ0, _, hθ0, h2θ_lt, _, _, _, _, _, _, _⟩ := four_angle_bounds hm
  rw [sub_eq_add_neg, cos_mul_zeta_add_eq_cos_iff hm]
  refine ⟨?_, fun ⟨q, hq⟩ ↦ ⟨q, Or.inr ?_⟩⟩
  · rintro ⟨n, hn | hn⟩
    · exact absurd (by push_cast at hn ⊢; linear_combination hn :
          ((u - n * m - c : ℤ) : ℝ) * fourZeta m = 2 * fourTheta m)
        (int_mul_ne_two_mul hζ0 (by linarith only [hθ0]) h2θ_lt _).1
    · have hi : u - n * m + c = 0 := by
        exact_mod_cast (mul_eq_zero.mp (by push_cast at hn ⊢; linear_combination hn :
          ((u - n * m + c : ℤ) : ℝ) * fourZeta m = 0)).resolve_right hζ0.ne'
      exact ⟨n, by linarith only [hi]⟩
  · rw [show ((u - q * m : ℤ) : ℝ) = -c from by exact_mod_cast (by linarith only [hq] : _)]; ring

private lemma cos_mul_zeta_add_theta_eq_iff {m : ℕ} (hm : 5 ≤ m) (u c : ℤ) :
    Real.cos ((u : ℝ) * fourZeta m + fourTheta m) =
        Real.cos (fourTheta m + (c : ℝ) * fourZeta m) ↔ (m : ℤ) ∣ (u - c) := by
  rw [← Real.cos_neg, show -((u : ℝ) * fourZeta m + fourTheta m) =
      ((-u : ℤ) : ℝ) * fourZeta m - fourTheta m by push_cast; ring,
    cos_mul_zeta_sub_theta_eq_iff hm, show (-u : ℤ) + c = -(u - c) by ring, Int.dvd_neg]

private lemma four_orth_iff {m : ℕ} (hm : 5 ≤ m) (s t : Fin 4) (k j : Fin m) :
    (fourPoint m s k).orthogonal (fourLine m hm t j) ↔
      fourRadii (fourTheta m) (fourZeta m) s *
        Real.cos ((((k : ℤ) - j : ℤ) : ℝ) * fourZeta m +
          (fourPhi (fourTheta m) s - fourPhi (fourTheta m) t)) =
        fourDist (fourTheta m) (fourZeta m) t := by
  dsimp only [fourPoint, fourPointVec, fourLine, fourPsi]
  rw [orthogonal_mk (polar_ne_zero _ _) (dualLine_polar_ne_zero (fourDist_pos hm t).ne' _),
    polar_dot_dualLine, sub_eq_zero,
    show ((k : ℝ) * fourZeta m + fourPhi (fourTheta m) s) -
        ((j : ℝ) * fourZeta m + fourPhi (fourTheta m) t) =
      (((k : ℤ) - j : ℤ) : ℝ) * fourZeta m +
        (fourPhi (fourTheta m) s - fourPhi (fourTheta m) t) by push_cast; ring]

private lemma four_orth_blocks_a {m : ℕ} (hm : 5 ≤ m) :
    ((∀ k j : Fin m, ¬ (fourPoint m 0 k).orthogonal (fourLine m hm 0 j)) ∧
      (∀ k j : Fin m, ¬ (fourPoint m 1 k).orthogonal (fourLine m hm 1 j)) ∧
      (∀ k j : Fin m, ¬ (fourPoint m 2 k).orthogonal (fourLine m hm 3 j)) ∧
      (∀ k j : Fin m, ¬ (fourPoint m 3 k).orthogonal (fourLine m hm 2 j))) ∧
    ((∀ k j : Fin m, (fourPoint m 0 k).orthogonal (fourLine m hm 1 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j - 1) ∨ (m : ℤ) ∣ ((k : ℤ) - j + 1)) ∧
      (∀ k j : Fin m, (fourPoint m 1 k).orthogonal (fourLine m hm 0 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j - 1) ∨ (m : ℤ) ∣ ((k : ℤ) - j + 1)) ∧
      (∀ k j : Fin m, (fourPoint m 2 k).orthogonal (fourLine m hm 2 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j - 1) ∨ (m : ℤ) ∣ ((k : ℤ) - j + 1)) ∧
      (∀ k j : Fin m, (fourPoint m 3 k).orthogonal (fourLine m hm 3 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j - 1) ∨ (m : ℤ) ∣ ((k : ℤ) - j + 1))) := by
  obtain ⟨_, _, _, _, _, hcθζ0, hcθζ_lt_cζ, hcζ_lt_cθ, _, _, hprod⟩ := four_angle_bounds hm
  have hcζ0 := hcθζ0.trans hcθζ_lt_cζ; have hcθ0 := hcζ0.trans hcζ_lt_cθ
  obtain ⟨r0, r1, r2, r3⟩ := fourRadii_eq (fourTheta m) (fourZeta m)
  obtain ⟨d0, d1, d2, d3⟩ := fourDist_eq (fourTheta m) (fourZeta m)
  obtain ⟨p0, p1, p2, p3⟩ := fourPhi_eq (fourTheta m)
  refine ⟨⟨fun k j h ↦ ?_, fun k j h ↦ ?_, fun k j h ↦ ?_, fun k j h ↦ ?_⟩,
    ⟨fun k j ↦ ?_, fun k j ↦ ?_, fun k j ↦ ?_, fun k j ↦ ?_⟩⟩
  · rw [four_orth_iff, r0, d0, p0, sub_self, add_zero, div_mul_eq_mul_div, div_eq_iff hcθ0.ne'] at h
    exact ((Real.cos_le_one _).trans_lt (four_non_incid_00 hm)).ne
      ((eq_div_iff hcζ0.ne').mpr (by rw [mul_comm, h, sq]))
  · rw [four_orth_iff, r1, d1, p1, sub_self, add_zero, div_mul_eq_mul_div,
    div_eq_iff hcθζ0.ne'] at h
    exact four_non_incid_11 hm ((k : ℤ) - j) ((eq_div_iff hcζ0.ne').mpr (by rw [mul_comm, h, sq]))
  · rw [four_orth_iff, r2, d3, p2, p3, one_mul, sub_neg_eq_add, show fourTheta m + fourTheta m =
      2 * fourTheta m by ring] at h; exact (cos_mul_zeta_pm_two_theta_ne_cos_zeta hm _).1 h
  · rw [four_orth_iff, r3, d2, p3, p2, one_mul, show ((((k : ℤ) - j : ℤ) : ℝ) * fourZeta m) +
      (-fourTheta m - fourTheta m) = (((k : ℤ) - j : ℤ) : ℝ) * fourZeta m - 2 * fourTheta m by
      ring] at h; exact (cos_mul_zeta_pm_two_theta_ne_cos_zeta hm _).2 h
  · rw [four_orth_iff, r0, d1, p0, p1, sub_self, add_zero, div_mul_eq_mul_div,
      div_eq_iff hcθ0.ne', mul_comm (Real.cos (fourTheta m + fourZeta m)), hprod, sq,
      mul_left_cancel_iff_of_pos hcζ0, cos_mul_zeta_eq_cos_zeta_iff hm]
  · rw [four_orth_iff, r1, d0, p1, p0, sub_self, add_zero, div_mul_eq_mul_div,
      div_eq_iff hcθζ0.ne', hprod, sq, mul_left_cancel_iff_of_pos hcζ0,
      cos_mul_zeta_eq_cos_zeta_iff hm]
  · rw [four_orth_iff, r2, d2, p2, sub_self, one_mul, add_zero, cos_mul_zeta_eq_cos_zeta_iff hm]
  · rw [four_orth_iff, r3, d3, p3, sub_self, one_mul, add_zero, cos_mul_zeta_eq_cos_zeta_iff hm]

private lemma four_orth_blocks_b {m : ℕ} (hm : 5 ≤ m) :
    ((∀ k j : Fin m, (fourPoint m 0 k).orthogonal (fourLine m hm 2 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j + 0)) ∧
      (∀ k j : Fin m, (fourPoint m 0 k).orthogonal (fourLine m hm 3 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j + 0)) ∧
      (∀ k j : Fin m, (fourPoint m 2 k).orthogonal (fourLine m hm 0 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j + 0)) ∧
      (∀ k j : Fin m, (fourPoint m 3 k).orthogonal (fourLine m hm 0 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j + 0))) ∧
    ((∀ k j : Fin m, (fourPoint m 1 k).orthogonal (fourLine m hm 2 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j + 1)) ∧
      (∀ k j : Fin m, (fourPoint m 1 k).orthogonal (fourLine m hm 3 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j + (-1))) ∧
      (∀ k j : Fin m, (fourPoint m 2 k).orthogonal (fourLine m hm 1 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j + (-1))) ∧
      (∀ k j : Fin m, (fourPoint m 3 k).orthogonal (fourLine m hm 1 j) ↔
        (m : ℤ) ∣ ((k : ℤ) - j + 1))) := by
  obtain ⟨_, _, _, _, _, hcθζ0, hcθζ_lt_cζ, hcζ_lt_cθ, _, _, _⟩ := four_angle_bounds hm
  have hcζ0 := hcθζ0.trans hcθζ_lt_cζ; have hcθ0 := hcζ0.trans hcζ_lt_cθ
  obtain ⟨r0, r1, r2, r3⟩ := fourRadii_eq (fourTheta m) (fourZeta m)
  obtain ⟨d0, d1, d2, d3⟩ := fourDist_eq (fourTheta m) (fourZeta m)
  obtain ⟨p0, p1, p2, p3⟩ := fourPhi_eq (fourTheta m)
  have hs0 (u : ℤ) : Real.cos ((u : ℝ) * fourZeta m - fourTheta m) = Real.cos (fourTheta m) ↔
      (m : ℤ) ∣ (u + 0) := by
    simpa only [Int.cast_zero, zero_mul, add_zero] using cos_mul_zeta_sub_theta_eq_iff hm u 0
  have ha0 (u : ℤ) : Real.cos ((u : ℝ) * fourZeta m + fourTheta m) = Real.cos (fourTheta m) ↔
      (m : ℤ) ∣ (u + 0) := by
    simpa only [Int.cast_zero, zero_mul, add_zero, sub_zero] using
      cos_mul_zeta_add_theta_eq_iff hm u 0
  have hs1 (u : ℤ) : Real.cos ((u : ℝ) * fourZeta m - fourTheta m) =
      Real.cos (fourTheta m + fourZeta m) ↔ (m : ℤ) ∣ (u + 1) := by
    simpa only [Int.cast_one, one_mul] using cos_mul_zeta_sub_theta_eq_iff hm u 1
  have ha1 (u : ℤ) : Real.cos ((u : ℝ) * fourZeta m + fourTheta m) =
      Real.cos (fourTheta m + fourZeta m) ↔ (m : ℤ) ∣ (u + (-1)) := by
    simpa only [Int.cast_one, one_mul, sub_eq_add_neg] using cos_mul_zeta_add_theta_eq_iff hm u 1
  refine ⟨⟨fun k j ↦ ?_, fun k j ↦ ?_, fun k j ↦ ?_, fun k j ↦ ?_⟩,
    ⟨fun k j ↦ ?_, fun k j ↦ ?_, fun k j ↦ ?_, fun k j ↦ ?_⟩⟩
  · rw [four_orth_iff, r0, d2, p0, p2, zero_sub, div_mul_eq_mul_div, div_eq_iff hcθ0.ne',
      mul_left_cancel_iff_of_pos hcζ0, ← sub_eq_add_neg, hs0]
  · rw [four_orth_iff, r0, d3, p0, p3, zero_sub, neg_neg, div_mul_eq_mul_div, div_eq_iff hcθ0.ne',
      mul_left_cancel_iff_of_pos hcζ0, ha0]
  · rw [four_orth_iff, r2, d0, p2, p0, sub_zero, one_mul, ha0]
  · rw [four_orth_iff, r3, d0, p3, p0, sub_zero, one_mul, ← sub_eq_add_neg, hs0]
  · rw [four_orth_iff, r1, d2, p1, p2, zero_sub, div_mul_eq_mul_div, div_eq_iff hcθζ0.ne',
      mul_left_cancel_iff_of_pos hcζ0, ← sub_eq_add_neg, hs1]
  · rw [four_orth_iff, r1, d3, p1, p3, zero_sub, neg_neg, div_mul_eq_mul_div,
      div_eq_iff hcθζ0.ne', mul_left_cancel_iff_of_pos hcζ0, ha1]
  · rw [four_orth_iff, r2, d1, p2, p1, sub_zero, one_mul, ha1]
  · rw [four_orth_iff, r3, d1, p3, p1, sub_zero, one_mul, ← sub_eq_add_neg, hs1]

private lemma card_filter_image_prod {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α × β → γ) (hf : Function.Injective f) (R : γ → Prop) [DecidablePred R] :
    ((Finset.univ.image f).filter R).card =
      ∑ a : α, (Finset.univ.filter fun b ↦ R (f (a, b))).card := by
  classical
  have hflt : (Finset.univ.image f).filter R = (Finset.univ.filter fun x ↦ R (f x)).image f := by
    ext g; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨x, hEq⟩, h⟩ ↦ ⟨x, hEq ▸ h, hEq⟩, fun ⟨x, h, hEq⟩ ↦ ⟨⟨x, hEq⟩, hEq ▸ h⟩⟩
  rw [hflt, Finset.card_image_of_injective _ hf, card_filter_prod_eq_sum (fun a b ↦ R (f (a, b)))]

private lemma fcZero {m : ℕ} {R : Fin m → Prop} [dR : DecidablePred R] (h : ∀ a, ¬ R a) :
    (@Finset.filter (Fin m) R dR Finset.univ).card = 0 :=
  Finset.card_eq_zero.mpr ((Finset.filter_eq_empty_iff (s := Finset.univ)).mpr fun a _ ↦ h a)

private lemma fcEq {α : Type*} [Fintype α] {P Q : α → Prop} {dP : DecidablePred P}
    {dQ : DecidablePred Q} (h : ∀ a, P a ↔ Q a) {n : ℕ}
    (hn : (@Finset.filter α Q dQ Finset.univ).card = n) :
    (@Finset.filter α P dP Finset.univ).card = n :=
  (congrArg Finset.card <| Finset.ext fun a ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h a]).trans hn

private lemma fSum4 {a b c d x y z w : ℕ} (ha : a = x) (hb : b = y) (hc : c = z) (hd : d = w)
    (h : x + y + z + w = 4) : a + b + c + d = 4 := by subst ha hb hc hd; exact h

private lemma four_point_deg {m : ℕ} (hm : 5 ≤ m) (s : Fin 4) (k : Fin m) :
    ((Finset.univ.image fun x : Fin 4 × Fin m ↦ fourLine m hm x.1 x.2).filter
      ((fourPoint m s k).orthogonal ·)).card = 4 := by
  obtain ⟨⟨nh00, nh11, nh23, nh32⟩, h01, h10, h22, h33⟩ := four_orth_blocks_a hm
  obtain ⟨⟨h02, h03, h20, h30⟩, h12, h13, h21, h31⟩ := four_orth_blocks_b hm
  rw [card_filter_image_prod _ (fourLine_injective hm) ((fourPoint m s k).orthogonal ·),
    Fin.sum_univ_four]
  have j1 := card_filter_fin_mod_shift_j (by omega : 0 < m)
  have j2 := card_filter_fin_mod_pm_one_j (by omega : 3 ≤ m)
  rcases (by revert s; decide : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
  · exact fSum4 (fcZero (nh00 k)) (fcEq (h01 k) (j2 k))
      (fcEq (h02 k) (j1 0 k)) (fcEq (h03 k) (j1 0 k)) rfl
  · exact fSum4 (fcEq (h10 k) (j2 k)) (fcZero (nh11 k))
      (fcEq (h12 k) (j1 1 k)) (fcEq (h13 k) (j1 (-1) k)) rfl
  · exact fSum4 (fcEq (h20 k) (j1 0 k)) (fcEq (h21 k) (j1 (-1) k))
      (fcEq (h22 k) (j2 k)) (fcZero (nh23 k)) rfl
  · exact fSum4 (fcEq (h30 k) (j1 0 k)) (fcEq (h31 k) (j1 1 k))
      (fcZero (nh32 k)) (fcEq (h33 k) (j2 k)) rfl

private lemma four_line_deg {m : ℕ} (hm : 5 ≤ m) (t : Fin 4) (j : Fin m) :
    ((Finset.univ.image fun x : Fin 4 × Fin m ↦ fourPoint m x.1 x.2).filter
      (·.orthogonal (fourLine m hm t j))).card = 4 := by
  obtain ⟨⟨nh00, nh11, nh23, nh32⟩, h01, h10, h22, h33⟩ := four_orth_blocks_a hm
  obtain ⟨⟨h02, h03, h20, h30⟩, h12, h13, h21, h31⟩ := four_orth_blocks_b hm
  rw [card_filter_image_prod _ (fourPoint_injective hm) (·.orthogonal (fourLine m hm t j)),
    Fin.sum_univ_four]
  have k1 := card_filter_fin_mod_shift_k (by omega : 0 < m)
  have k2 := card_filter_fin_mod_pm_one_k (by omega : 3 ≤ m)
  rcases (by revert t; decide : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
  · exact fSum4 (fcZero (fun k ↦ nh00 k j)) (fcEq (fun k ↦ h10 k j) (k2 j))
      (fcEq (fun k ↦ h20 k j) (k1 0 j)) (fcEq (fun k ↦ h30 k j) (k1 0 j)) rfl
  · exact fSum4 (fcEq (fun k ↦ h01 k j) (k2 j)) (fcZero (fun k ↦ nh11 k j))
      (fcEq (fun k ↦ h21 k j) (k1 (-1) j)) (fcEq (fun k ↦ h31 k j) (k1 1 j)) rfl
  · exact fSum4 (fcEq (fun k ↦ h02 k j) (k1 0 j)) (fcEq (fun k ↦ h12 k j) (k1 1 j))
      (fcEq (fun k ↦ h22 k j) (k2 j)) (fcZero (fun k ↦ nh32 k j)) rfl
  · exact fSum4 (fcEq (fun k ↦ h03 k j) (k1 0 j)) (fcEq (fun k ↦ h13 k j) (k1 (-1) j))
      (fcZero (fun k ↦ nh23 k j)) (fcEq (fun k ↦ h33 k j) (k2 j)) rfl

private noncomputable def fourPts (m : ℕ) : Finset (ℙ ℝ (Fin 3 → ℝ)) :=
  Finset.univ.image (fun x : Fin 4 × Fin m ↦ fourPoint m x.1 x.2)

private noncomputable def fourLns (m : ℕ) (hm : 5 ≤ m) : Finset (ℙ ℝ (Fin 3 → ℝ)) :=
  Finset.univ.image (fun x : Fin 4 × Fin m ↦ fourLine m hm x.1 x.2)

private lemma four_isGeomConfig {m : ℕ} (hm : 5 ≤ m) :
    IsGeomConfig (4 * m) 4 (fourPts m) (fourLns m hm) := by
  refine isGeomConfig_iff.mpr ⟨by rw [fourPts, Finset.card_image_of_injective _
      (fourPoint_injective hm), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin], by
    rw [fourLns, Finset.card_image_of_injective _ (fourLine_injective hm), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin], fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · rcases Finset.mem_image.mp hp with ⟨⟨s, k⟩, _, rfl⟩; exact four_point_deg hm s k
  · rcases Finset.mem_image.mp hl with ⟨⟨t, j⟩, _, rfl⟩; exact four_line_deg hm t j

/-- For every `m ≥ 5`, there exists a geometric `((4 * m)_4)` configuration in `ℙ ℝ (Fin 3 → ℝ)`
constructed from four regular `m`-gon point orbits and four regular `m`-gon dual-line orbits. -/
theorem exists_isGeomConfig_four_mul_four_real {m : ℕ} (hm : 5 ≤ m) :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig (4 * m) 4 P L :=
  ⟨_, _, four_isGeomConfig hm⟩

private lemma fourPointVec_proj_ne_zero {m : ℕ} (hm : 5 ≤ m) (s : Fin 4) (k : Fin m) :
    (![fourPointVec m s k 0, fourPointVec m s k 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦
  (fourRadii_pos hm s).ne' (sq_eq_zero_iff.mp <| by
    let r := fourRadii (fourTheta m) (fourZeta m) s
    let α := (k : ℝ) * fourZeta m + fourPhi (fourTheta m) s
    have h0 : r * Real.cos α = 0 := congrFun h 0; have h1 : r * Real.sin α = 0 := congrFun h 1
    linear_combination -r ^ 2 * Real.cos_sq_add_sin_sq α + (r * Real.cos α) * h0 +
      (r * Real.sin α) * h1)

private lemma detFinTwo_polar (r₁ r₂ α β : ℝ) :
    detFinTwo ![r₁ * Real.cos α, r₁ * Real.sin α] ![r₂ * Real.cos β, r₂ * Real.sin β] =
      r₁ * r₂ * Real.sin (β - α) := by
  simp only [detFinTwo_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.sin_sub]; ring

private lemma detFinTwo_fourPointVec {m : ℕ} (s₁ s₂ : Fin 4) (k₁ k₂ : Fin m) :
    detFinTwo ![fourPointVec m s₁ k₁ 0, fourPointVec m s₁ k₁ 1]
        ![fourPointVec m s₂ k₂ 0, fourPointVec m s₂ k₂ 1] =
      fourRadii (fourTheta m) (fourZeta m) s₁ * fourRadii (fourTheta m) (fourZeta m) s₂ *
        Real.sin ((((k₂ : ℤ) - k₁ : ℤ) : ℝ) * fourZeta m +
          (fourPhi (fourTheta m) s₂ - fourPhi (fourTheta m) s₁)) := by
  simp only [fourPointVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [detFinTwo_polar, show ((k₂ : ℝ) * fourZeta m + fourPhi (fourTheta m) s₂) -
    ((k₁ : ℝ) * fourZeta m + fourPhi (fourTheta m) s₁) = (((k₂ : ℤ) - k₁ : ℤ) : ℝ) *
      fourZeta m + (fourPhi (fourTheta m) s₂ - fourPhi (fourTheta m) s₁) by push_cast; ring]

private lemma single2_dot_vec3 (a b c : ℝ) :
    (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ ![a, b, c] = c := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, zero_mul, one_mul, zero_add]; rfl

private lemma cos_fourZeta_five : 4 * Real.cos (fourZeta 5) = Real.sqrt 5 - 1 := by
  obtain ⟨_, _, _, _, _, hcθζ0, hcθζ_lt_cζ, hcζ_lt_cθ, hcθ1, _, _⟩ := four_angle_bounds le_rfl
  have hcζ0 := hcθζ0.trans hcθζ_lt_cζ; have hcζ1 := hcζ_lt_cθ.trans hcθ1
  have h5ζ : 5 * fourZeta 5 = 2 * Real.pi := by dsimp only [fourZeta]; ring
  have h23 : Real.cos (2 * fourZeta 5) = Real.cos (3 * fourZeta 5) := by rw [show 3 * fourZeta 5 =
    2 * Real.pi - 2 * fourZeta 5 by linarith only [h5ζ], Real.cos_two_pi_sub]
  rw [Real.cos_two_mul, Real.cos_three_mul] at h23
  have hquad : 4 * Real.cos (fourZeta 5) ^ 2 + 2 * Real.cos (fourZeta 5) - 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination -h23 : (Real.cos (fourZeta 5) - 1) *
      (4 * Real.cos (fourZeta 5) ^ 2 + 2 * Real.cos (fourZeta 5) - 1) = 0)).resolve_left
      (sub_ne_zero.mpr hcζ1.ne)
  have hsq : (4 * Real.cos (fourZeta 5) + 1) ^ 2 = Real.sqrt 5 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; linear_combination 4 * hquad
  linarith only [(sq_eq_sq₀ (by linarith only [hcζ0] : 0 ≤ 4 * Real.cos (fourZeta 5) + 1)
    (Real.sqrt_nonneg 5)).mp hsq]

private lemma twentyFour_crossRatio_alg {R0 R2 ζ θ : ℝ} (hR0 : 0 < R0) (hR2 : 0 < R2)
    (h5ζ : 5 * ζ = 2 * Real.pi) (hcζ1 : Real.cos ζ < 1)
    (hcos2θζ : Real.cos (2 * θ + ζ) = 2 * Real.cos ζ ^ 2 - Real.cos ζ)
    (h4c : 4 * Real.cos ζ = Real.sqrt 5 - 1) :
    (-(R0 * Real.sin (ζ - θ)) * -(R2 * Real.sin (2 * ζ + θ))) ≠ 0 ∧
      (-(R0 * R2 * Real.sin ζ) * -Real.sin (2 * ζ)) /
        (-(R0 * Real.sin (ζ - θ)) * -(R2 * Real.sin (2 * ζ + θ))) = (1 + Real.sqrt 5) / 2 := by
  have hsin_prod : Real.sin (ζ - θ) * Real.sin (2 * ζ + θ) = (1 - Real.cos ζ) / 2 := by
    have h2 := Real.two_mul_sin_mul_sin (ζ - θ) (2 * ζ + θ)
    rw [show (ζ - θ) - (2 * ζ + θ) = -(2 * θ + ζ) by ring, show (ζ - θ) + (2 * ζ + θ) = 3 * ζ
      by ring, Real.cos_neg, hcos2θζ, show 3 * ζ = 2 * Real.pi - 2 * ζ by linarith only [h5ζ],
      Real.cos_two_pi_sub, Real.cos_two_mul] at h2; linarith only [h2]
  have hden_eq : -(R0 * Real.sin (ζ - θ)) * -(R2 * Real.sin (2 * ζ + θ)) =
      (R0 * R2) * ((1 - Real.cos ζ) / 2) := by linear_combination (R0 * R2) * hsin_prod
  have hm_ne : R0 * R2 * ((1 - Real.cos ζ) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hR0.ne' hR2.ne') (by linarith only [hcζ1])
  have hnum_eq : -(R0 * R2 * Real.sin ζ) * -Real.sin (2 * ζ) =
      (R0 * R2) * ((1 - Real.cos ζ) / 2) * (4 * Real.cos ζ * (1 + Real.cos ζ)) := by
    rw [Real.sin_two_mul]
    linear_combination (2 * (R0 * R2) * Real.cos ζ) * Real.cos_sq_add_sin_sq ζ
  have hphi_eq : 4 * Real.cos ζ * (1 + Real.cos ζ) = (1 + Real.sqrt 5) / 2 := by
    have h4 : 4 * (4 * Real.cos ζ * (1 + Real.cos ζ)) = 4 * ((1 + Real.sqrt 5) / 2) := by
      linear_combination (4 * Real.cos ζ + Real.sqrt 5 + 3) * h4c + (@Real.sq_sqrt 5 (by norm_num))
    linarith only [h4]
  exact ⟨by rw [hden_eq]; exact hm_ne,
    by rw [hnum_eq, hden_eq, mul_div_cancel_left₀ _ hm_ne, hphi_eq]⟩

private noncomputable def fourProj2 (s : Fin 4) (k : Fin 5) : Fin 2 → ℝ :=
  ![fourPointVec 5 s k 0, fourPointVec 5 s k 1]

private lemma twentyFour_crossRatio_ratio :
    detFinTwo (fourProj2 0 0) (fourProj2 2 4) * detFinTwo (fourProj2 2 1) (fourProj2 1 4) ≠ 0 ∧
      detFinTwo (fourProj2 0 0) (fourProj2 1 4) * detFinTwo (fourProj2 2 1) (fourProj2 2 4) /
        (detFinTwo (fourProj2 0 0) (fourProj2 2 4) *
          detFinTwo (fourProj2 2 1) (fourProj2 1 4)) = (1 + Real.sqrt 5) / 2 := by
  obtain ⟨_, _, _, _, _, _, _, hcζ_lt_cθ, hcθ1, hcos2θζ, _⟩ := four_angle_bounds le_rfl
  have h5ζ : 5 * fourZeta 5 = 2 * Real.pi := by dsimp only [fourZeta]; ring
  have h4ζ : ((4 : ℤ) : ℝ) * fourZeta 5 = 2 * Real.pi - fourZeta 5 := by
    push_cast; linarith only [h5ζ]
  have h3ζ : ((3 : ℤ) : ℝ) * fourZeta 5 = 2 * Real.pi - 2 * fourZeta 5 := by
    push_cast; linarith only [h5ζ]
  obtain ⟨_, _, r2, _⟩ := fourRadii_eq (fourTheta 5) (fourZeta 5)
  obtain ⟨p0, p1, p2, _⟩ := fourPhi_eq (fourTheta 5)
  have h40 : (((4 : Fin 5) : ℤ) - ((0 : Fin 5) : ℤ)) = 4 := rfl
  have h41 : (((4 : Fin 5) : ℤ) - ((1 : Fin 5) : ℤ)) = 3 := rfl
  have hdet02 : detFinTwo (fourProj2 0 0) (fourProj2 1 4) =
      -(fourRadii (fourTheta 5) (fourZeta 5) 0 * fourRadii (fourTheta 5) (fourZeta 5) 1 *
        Real.sin (fourZeta 5)) := by
    dsimp only [fourProj2]; rw [detFinTwo_fourPointVec, p0, p1, h40, sub_self, add_zero, h4ζ,
      Real.sin_two_pi_sub]; ring
  have hdet13 : detFinTwo (fourProj2 2 1) (fourProj2 2 4) = -Real.sin (2 * fourZeta 5) := by
    dsimp only [fourProj2]; rw [detFinTwo_fourPointVec, r2, p2, h41, one_mul, one_mul, sub_self,
      add_zero, h3ζ, Real.sin_two_pi_sub]
  have hdet03 : detFinTwo (fourProj2 0 0) (fourProj2 2 4) =
      -(fourRadii (fourTheta 5) (fourZeta 5) 0 * Real.sin (fourZeta 5 - fourTheta 5)) := by
    dsimp only [fourProj2]; rw [detFinTwo_fourPointVec, r2, p0, p2, h40, mul_one, sub_zero, h4ζ,
      show 2 * Real.pi - fourZeta 5 + fourTheta 5 =
        2 * Real.pi - (fourZeta 5 - fourTheta 5) by ring, Real.sin_two_pi_sub, mul_neg]
  have hdet12 : detFinTwo (fourProj2 2 1) (fourProj2 1 4) =
      -(fourRadii (fourTheta 5) (fourZeta 5) 1 * Real.sin (2 * fourZeta 5 + fourTheta 5)) := by
    dsimp only [fourProj2]; rw [detFinTwo_fourPointVec, r2, p2, p1, h41, one_mul, zero_sub, h3ζ,
      show 2 * Real.pi - 2 * fourZeta 5 + -fourTheta 5 =
        2 * Real.pi - (2 * fourZeta 5 + fourTheta 5) by ring, Real.sin_two_pi_sub, mul_neg]
  rw [hdet02, hdet13, hdet03, hdet12]
  exact twentyFour_crossRatio_alg (fourRadii_pos le_rfl 0) (fourRadii_pos le_rfl 1) h5ζ
    (hcζ_lt_cθ.trans hcθ1) hcos2θζ cos_fourZeta_five

private def idx20 : Fin 4 → Fin 4 × Fin 5 | 0 => (0, 0) | 1 => (2, 1) | 2 => (1, 4) | 3 => (2, 4)

private lemma idx20_inj : ∀ a b : Fin 4, idx20 a = idx20 b → a = b := by decide

private lemma fourPointVec_ne_zero (m : ℕ) (s : Fin 4) (k : Fin m) :
    fourPointVec m s k ≠ 0 := polar_ne_zero _ _

/-- At `m = 5`, the regular-polygon geometric `(20_4)` configuration exhibits four collinear
points on a configuration line whose projective cross-ratio equals the golden ratio
`(1 + Real.sqrt 5) / 2`. -/
theorem exists_isGeomConfig_twenty_four_real_crossRatio_phi :
    ∃ (P L : Finset (ℙ ℝ (Fin 3 → ℝ))) (m₀ : ℙ ℝ (Fin 3 → ℝ))
      (q : Fin 4 → ℙ ℝ (Fin 3 → ℝ)),
      IsGeomConfig 20 4 P L ∧ m₀ ∈ L ∧ Function.Injective q ∧
        (∀ i, q i ∈ P ∧ (q i).orthogonal m₀) ∧
        lineCrossRatio (finrank_submodule_dualLine m₀) (q 0) (q 1) (q 2) (q 3) =
          (((1 + Real.sqrt 5) / 2 : ℝ) : OnePoint ℝ) := by
  have hm5 : 5 ≤ 5 := le_rfl
  let m₀ : ℙ ℝ (Fin 3 → ℝ) := fourLine 5 hm5 2 0
  let q : Fin 4 → ℙ ℝ (Fin 3 → ℝ) := fun i ↦ fourPoint 5 (idx20 i).1 (idx20 i).2
  have hq_inj : Function.Injective q := fun i j h ↦ idx20_inj i j (fourPoint_injective hm5 h)
  have hq_orth : ∀ i : Fin 4, (q i).orthogonal m₀ := fun
    | 0 => ((four_orth_blocks_b hm5).1.1 0 0).mpr ⟨0, rfl⟩
    | 1 => ((four_orth_blocks_a hm5).2.2.2.1 1 0).mpr (Or.inl ⟨0, rfl⟩)
    | 2 => ((four_orth_blocks_b hm5).2.1 4 0).mpr ⟨1, rfl⟩
    | 3 => ((four_orth_blocks_a hm5).2.2.2.1 4 0).mpr (Or.inr ⟨1, rfl⟩)
  have he2 : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ≠ 0 := fun h ↦
    one_ne_zero (α := ℝ) (by simpa using congrFun h 2)
  have hnot_e2 : mk ℝ (Pi.single 2 1) he2 ∉ dualLine m₀ := by
    rw [mem_dualLine_iff]; dsimp only [m₀, fourLine]
    rw [orthogonal_mk he2 (dualLine_polar_ne_zero (fourDist_pos hm5 2).ne' _), single2_dot_vec3]
    exact neg_ne_zero.mpr (fourDist_pos hm5 2).ne'
  have hmk_eq (s : Fin 4) (k : Fin 5) :
      mk ℝ (fourPointVec 5 s k) (fourPointVec_ne_zero 5 s k) = fourPoint 5 s k := rfl
  have hmem {s : Fin 4} {k : Fin 5} (h : (fourPoint 5 s k).orthogonal m₀) :
      fourPointVec 5 s k ∈ (dualLine m₀).submodule :=
    (Subspace.mem_submodule_iff (dualLine m₀) (fourPointVec_ne_zero 5 s k)).mpr
      (mem_dualLine_iff.mpr h)
  let nz := fourPointVec_proj_ne_zero hm5
  have hcr_proj := lineCrossRatio_proj_finTwo (finrank_submodule_dualLine m₀) 0 1
    (injOn_projFinTwo_dualLine (c₁ := 0) (c₂ := 1) (c₃ := 2) (by decide) (by decide)
      (by decide) hnot_e2)
    (fourPointVec_ne_zero 5 0 0) (fourPointVec_ne_zero 5 2 1)
    (fourPointVec_ne_zero 5 1 4) (fourPointVec_ne_zero 5 2 4)
    (hmem (hq_orth 0)) (hmem (hq_orth 1)) (hmem (hq_orth 2)) (hmem (hq_orth 3))
    (nz 0 0) (nz 2 1) (nz 1 4) (nz 2 4)
  obtain ⟨hden_ne, hratio⟩ := twentyFour_crossRatio_ratio
  have hcr : lineCrossRatio (finrank_submodule_dualLine m₀) (q 0) (q 1) (q 2) (q 3) =
      (((1 + Real.sqrt 5) / 2 : ℝ) : OnePoint ℝ) := by
    change lineCrossRatio (finrank_submodule_dualLine m₀)
        (fourPoint 5 0 0) (fourPoint 5 2 1) (fourPoint 5 1 4) (fourPoint 5 2 4) = _
    rw [← hmk_eq 0 0, ← hmk_eq 2 1, ← hmk_eq 1 4, ← hmk_eq 2 4, hcr_proj,
      crossRatio_mk_eq_coe_of_ne_zero (nz 0 0) (nz 2 1) (nz 1 4) (nz 2 4) hden_ne]
    exact congrArg (fun x : ℝ ↦ (x : OnePoint ℝ)) hratio
  exact ⟨fourPts 5, fourLns 5 hm5, m₀, q, four_isGeomConfig hm5,
    Finset.mem_image.mpr ⟨(2, 0), Finset.mem_univ _, rfl⟩, hq_inj,
    fun i ↦ ⟨Finset.mem_image.mpr ⟨idx20 i, Finset.mem_univ _, rfl⟩, hq_orth i⟩, hcr⟩

end FourMulFour

end PaperLib.PointConfiguration
