module

public import PaperLib.Analysis.OperatorAlgebraClassification.SmoothCurve

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Power-Series $C^1$ Moyal Families and Global Chern-Character Transport

Establishes uniform jet-norm and Schwartz weight bounds for iterated Moyal powers of $C^1$ matrix
curves, lifts smooth holomorphic functional calculus (`smoothPowerSeriesCurve`) and projection
rounding (`smoothRoundProjCurve`) to $C^1$ Moyal matrix curves, and integrates the Moyal ODE
`SmoothTraceAlg.moyal_chernDeg_identity` to prove global Chern-character transport:
$\mathrm{ch}(Q(1)) = \exp(-L_\theta)\,\mathrm{ch}(Q(0))$.

## Main declarations

- `CStarAlgebra.smoothPowerSeriesCurve`, `CStarAlgebra.matVal_smoothPowerSeriesCurve`: lifts smooth
  holomorphic power series $\sum_s c_s Z(t)^{\star_{t\theta} s}$ to $C^1$ Moyal matrix curves under
  a uniform $C^*$-norm bound $\le \rho < 1$.
- `CStarAlgebra.smoothRoundProjCurve`, `CStarAlgebra.matVal_smoothRoundProjCurve`: lifts pointwise
  projection rounding to $C^1$ Moyal matrix curves when
  $\sup_{t \in [0, 1]} \|\iota_{t\theta}(A(t)^2 - A(t))\|_{C^*} \le \rho < 1/4$.
- `CStarAlgebra.ringListProdCurve`, `CStarAlgebra.idempotent_tangent_eq`,
  `CStarAlgebra.chernDeg_curve_cont_and_deriv`: left-associated Moyal product curves, the deformed
  idempotent tangent identity on $(0, 1)$, and differentiability of homogeneous Chern components.
- `CStarAlgebra.chernChar_moyal_curve_transport`,
  `CStarAlgebra.chernChar_moyal_curve_transport_endpoints`: global Chern-character transport
  $\mathrm{ch}(Q(1)) = \exp(-L_\theta)\,\mathrm{ch}(Q(0))$ and its endpoint-recast form.
-/

@[expose] public section

open scoped CStarAlgebra Matrix

namespace CStarAlgebra

/-! ### Section 1: Uniform Power-Series Bounds and $C^1$ Projection Rounding -/

section PowerSeriesCurves

private lemma matVal_uniform_wNorm_bound {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (F : SmoothMatCurve n m θ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin m,
      ((matVal F t) i j).wNorm d ≤ C := by
  choose C hC using fun i j ↦ (F i j).val_bound_nonneg d
  refine ⟨∑ i : Fin m, ∑ j : Fin m, C i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hC i j).1, fun t ht i j ↦ ?_⟩
  have h1 : C i j ≤ ∑ l : Fin m, C i l :=
    Finset.single_le_sum (f := fun l : Fin m ↦ C i l) (fun l _ ↦ (hC i l).1) (Finset.mem_univ j)
  have h2 : ∑ l : Fin m, C i l ≤ ∑ r : Fin m, ∑ l : Fin m, C r l :=
    Finset.single_le_sum (f := fun r : Fin m ↦ ∑ l : Fin m, C r l)
      (fun r _ ↦ Finset.sum_nonneg fun l _ ↦ (hC r l).1) (Finset.mem_univ i)
  exact ((hC i j).2 t ht).trans (h1.trans h2)

private lemma matDeriv_uniform_wNorm_bound {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (F : SmoothMatCurve n m θ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j : Fin m,
      ((matDeriv F t) i j).wNorm d ≤ C := by
  choose C hC using fun i j ↦ (F i j).deriv_bound_nonneg d
  refine ⟨∑ i : Fin m, ∑ j : Fin m, C i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hC i j).1, fun t ht i j ↦ ?_⟩
  have h1 : C i j ≤ ∑ l : Fin m, C i l :=
    Finset.single_le_sum (f := fun l : Fin m ↦ C i l) (fun l _ ↦ (hC i l).1) (Finset.mem_univ j)
  have h2 : ∑ l : Fin m, C i l ≤ ∑ r : Fin m, ∑ l : Fin m, C r l :=
    Finset.single_le_sum (f := fun r : Fin m ↦ ∑ l : Fin m, C r l)
      (fun r _ ↦ Finset.sum_nonneg fun l _ ↦ (hC r l).1) (Finset.mem_univ i)
  exact ((hC i j).2 t ht).trans (h1.trans h2)

private lemma exists_uniform_jetRadius {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : SmoothMatCurve n m θ) (M : ℕ) {ρ : ℝ} (hρ : ρ < 1)
    (hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖smoothMatToCStar (hθ.smul t) (matVal Z t)‖ ≤ ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a : Fin n,
      matJetNorm (hθ.smul t) a M r (matVal Z t) ≤ (1 + max ρ 0) / 2 := by
  obtain ⟨CM, hCM0, hCM⟩ := matVal_uniform_wNorm_bound Z M
  let S : ℝ := 1 + ∑ j ∈ Finset.range (M + 1),
    (1 / (j.factorial : ℝ)) * ((m : ℝ) ^ 2 * CM)
  have hS : 0 < S := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (M + 1),
        (1 / (j.factorial : ℝ)) * ((m : ℝ) ^ 2 * CM) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hmax_lt : max ρ 0 < 1 := max_lt hρ zero_lt_one
  let r : ℝ := min 1 ((1 - max ρ 0) / (2 * S))
  have hr0 : 0 < r := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have hr1 : r ≤ 1 := min_le_left _ _
  refine ⟨r, hr0, hr1, fun t ht a ↦ ?_⟩
  have hjet1 : matJetNorm (hθ.smul t) a M 1 (matVal Z t) ≤ S := by
    have hterm : ∀ j ∈ Finset.range (M + 1),
        (1 ^ j / (j.factorial : ℝ)) *
          ‖smoothMatToCStar (hθ.smul t) (matDerivPow a j (matVal Z t))‖ ≤
        (1 / (j.factorial : ℝ)) * ((m : ℝ) ^ 2 * CM) := fun j hj ↦ by
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_smoothMatToCStar_le_sum_l1Norm (hθ.smul t) _).trans ?_
      calc ∑ i : Fin m, ∑ l : Fin m, ((matDerivPow a j (matVal Z t)) i l).l1Norm
          ≤ ∑ _i : Fin m, ∑ _l : Fin m, CM := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
            have hl1 : ((matDerivPow a j (matVal Z t)) i l).l1Norm ≤
                ((matVal Z t) i l).wNorm j := by
              rw [SmoothTorus.l1Norm_eq_tsum]
              change ∑' k : Fin n → ℤ, ‖((matDerivPow a j (matVal Z t)) i l).coeff k‖ ≤
                ∑' k : Fin n → ℤ, (1 + (latLen k : ℝ)) ^ j * ‖((matVal Z t) i l).coeff k‖
              refine (((matDerivPow a j (matVal Z t)) i l).summable_norm_coeff).tsum_le_tsum
                (fun k ↦ ?_) (((matVal Z t) i l).summable_weight j)
              rw [matDerivPow_apply, SmoothTorus.derivPow_coeff, norm_mul, norm_pow,
                Complex.norm_intCast]
              have ha : |(k a : ℝ)| ≤ 1 + (latLen k : ℝ) := by
                have habs : |(k a : ℝ)| = ((k a).natAbs : ℝ) := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                have hle : ((k a).natAbs : ℝ) ≤ (latLen k : ℝ) := by
                  exact_mod_cast natAbs_le_latLen k a
                linarith
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (abs_nonneg _) ha j) (norm_nonneg _)
            exact hl1.trans ((SmoothTorus.wNorm_mono hjM _).trans (hCM t ht i l))
        _ = (m : ℝ) ^ 2 * CM := by simp; ring
    have hsum : matJetNorm (hθ.smul t) a M 1 (matVal Z t) ≤
        ∑ j ∈ Finset.range (M + 1), (1 / (j.factorial : ℝ)) * ((m : ℝ) ^ 2 * CM) :=
      Finset.sum_le_sum hterm
    linarith
  have hrS : r * matJetNorm (hθ.smul t) a M 1 (matVal Z t) ≤ (1 - max ρ 0) / 2 := by
    calc r * matJetNorm (hθ.smul t) a M 1 (matVal Z t)
        ≤ ((1 - max ρ 0) / (2 * S)) * S :=
          mul_le_mul (min_le_right _ _) hjet1
            (matJetNorm_nonneg (hθ.smul t) a M zero_le_one _)
            (div_nonneg (by linarith) (by linarith))
      _ = (1 - max ρ 0) / 2 := by field_simp [hS.ne']
  have hbase : ‖smoothMatToCStar (hθ.smul t) (matVal Z t)‖ ≤ max ρ 0 :=
    (hZ t ht).trans (le_max_left ρ 0)
  linarith [matJetNorm_le_base_add (hθ.smul t) a M hr0.le hr1 (matVal Z t)]

private lemma powMatCurve_val_bound {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : SmoothMatCurve n m θ) {ρ : ℝ} (hρ : ρ < 1)
    (hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖smoothMatToCStar (hθ.smul t) (matVal Z t)‖ ≤ ρ) (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (i j : Fin m) (s : ℕ),
      (((matVal Z t) ^ s) i j).wNorm d ≤ K * ((1 + max ρ 0) / 2) ^ s := by
  set q : ℝ := (1 + max ρ 0) / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; have : 0 ≤ max ρ 0 := le_max_right _ _; linarith
  have hq1 : q < 1 := by dsimp only [q]; have : max ρ 0 < 1 := max_lt hρ zero_lt_one; linarith
  obtain ⟨r, hr0, hr1, hr⟩ := exists_uniform_jetRadius hθ Z (d + 2 * n) hρ hZ
  refine ⟨sobolevJetConst n d r * ((n : ℝ) + 1),
    mul_nonneg (sobolevJetConst_nonneg n d hr0) (by positivity), fun t ht i j s ↦ ?_⟩
  have hnorm_s : ‖smoothMatToCStar (hθ.smul t) ((matVal Z t) ^ s)‖ ≤ q ^ s := by
    rw [map_pow]
    cases s with
    | zero =>
      rw [pow_zero, pow_zero]
      have hsq : ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n (t • θ)))‖ *
          ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n (t • θ)))‖ =
          ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n (t • θ)))‖ := by
        simpa using (CStarRing.norm_star_mul_self
          (x := (1 : CStarMatrix (Fin m) (Fin m) (TorusModel n (t • θ))))).symm
      nlinarith [norm_nonneg (1 : CStarMatrix (Fin m) (Fin m) (TorusModel n (t • θ)))]
    | succ s =>
      refine (norm_pow_le' _ (Nat.succ_pos s)).trans
        (pow_le_pow_left₀ (norm_nonneg _) ?_ (s + 1))
      have hle : ‖smoothMatToCStar (hθ.smul t) (matVal Z t)‖ ≤ max ρ 0 :=
        (hZ t ht).trans (le_max_left _ _)
      have : max ρ 0 < 1 := max_lt hρ zero_lt_one
      dsimp only [q]; linarith
  have hjet_s : ∀ a : Fin n,
      matJetNorm (hθ.smul t) a (d + 2 * n) r ((matVal Z t) ^ s) ≤ q ^ s := fun a ↦
    matJetNorm_pow_le_max (hθ.smul t) a (d + 2 * n) hr0.le (matVal Z t) (hr t ht a) s
  calc (((matVal Z t) ^ s) i j).wNorm d
      ≤ sobolevJetConst n d r *
          (‖smoothMatToCStar (hθ.smul t) ((matVal Z t) ^ s)‖ +
            ∑ a : Fin n, matJetNorm (hθ.smul t) a (d + 2 * n) r ((matVal Z t) ^ s)) :=
        wNorm_entry_le_matJetNorm (hθ.smul t) d hr0 hr1 ((matVal Z t) ^ s) i j
    _ ≤ sobolevJetConst n d r * (q ^ s + ∑ _a : Fin n, q ^ s) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hnorm_s (Finset.sum_le_sum fun a _ ↦ hjet_s a))
          (sobolevJetConst_nonneg n d hr0)
    _ = sobolevJetConst n d r * ((n : ℝ) + 1) * q ^ s := by simp; ring

private lemma wNorm_matMul_le {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (d : ℕ)
    {A B : Matrix (Fin m) (Fin m) (SmoothTorus n θ)} {CA CB : ℝ}
    (hCA : 0 ≤ CA) (hA : ∀ i j, (A i j).wNorm d ≤ CA) (hB : ∀ i j, (B i j).wNorm d ≤ CB)
    (i j : Fin m) : ((A * B) i j).wNorm d ≤ (m : ℝ) * (CA * CB) := by
  calc ((A * B) i j).wNorm d
      ≤ ∑ l : Fin m, (A i l * B l j).wNorm d := SmoothTorus.wNorm_sum_le d Finset.univ _
    _ ≤ ∑ _l : Fin m, CA * CB := Finset.sum_le_sum fun l _ ↦
        (SmoothTorus.wNorm_mul_le d _ _).trans
          (mul_le_mul (hA i l) (hB l j) (SmoothTorus.wNorm_nonneg _ _) hCA)
    _ = (m : ℝ) * (CA * CB) := by simp

private lemma wNorm_matMoyalB_le {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (d : ℕ)
    {A B : Matrix (Fin m) (Fin m) (SmoothTorus n (t • θ))} {CA CB : ℝ}
    (hCA : 0 ≤ CA) (hA : ∀ i j, (A i j).wNorm (d + 1) ≤ CA)
    (hB : ∀ i j, (B i j).wNorm (d + 1) ≤ CB) (i j : Fin m) :
    (((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).moyalB θ A B i j).wNorm d ≤
      (m : ℝ) * (Real.pi * (∑ a : Fin n, ∑ b : Fin n, |θ a b|) * CA * CB) := by
  have hMθ : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, |θ a b| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have heq : ((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).moyalB θ A B i j =
      ∑ l : Fin m, (SmoothTorus.smoothTraceAlg n (t • θ)).moyalB θ (A i l) (B l j) := by
    simp only [SmoothTraceAlg.moyalB_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv, Finset.smul_sum]
    refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
  rw [heq]
  calc (∑ l : Fin m, (SmoothTorus.smoothTraceAlg n (t • θ)).moyalB θ (A i l) (B l j)).wNorm d
      ≤ ∑ l : Fin m, ((SmoothTorus.smoothTraceAlg n (t • θ)).moyalB θ (A i l) (B l j)).wNorm d :=
        SmoothTorus.wNorm_sum_le d Finset.univ _
    _ ≤ ∑ _l : Fin m, Real.pi * (∑ a : Fin n, ∑ b : Fin n, |θ a b|) * CA * CB := by
        refine Finset.sum_le_sum fun l _ ↦ (wNorm_moyalB_le d (A i l) (B l j)).trans ?_
        have hpm : 0 ≤ Real.pi * ∑ a : Fin n, ∑ b : Fin n, |θ a b| :=
          mul_nonneg Real.pi_pos.le hMθ
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hA i l) hpm) (hB l j)
          (SmoothTorus.wNorm_nonneg _ _) (mul_nonneg hpm hCA)
    _ = (m : ℝ) * (Real.pi * (∑ a : Fin n, ∑ b : Fin n, |θ a b|) * CA * CB) := by simp

private lemma powMatCurve_deriv_bound {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : SmoothMatCurve n m θ) {ρ : ℝ} (hρ : ρ < 1)
    (hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖smoothMatToCStar (hθ.smul t) (matVal Z t)‖ ≤ ρ) (d : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ (i j : Fin m) (s : ℕ),
      ((matDeriv (powMatCurve hθ Z s) t) i j).wNorm d ≤
        D * (s : ℝ) * ((1 + max ρ 0) / 2) ^ s := by
  set q : ℝ := (1 + max ρ 0) / 2
  have hq_ge : 1 / 2 ≤ q := by dsimp only [q]; have : 0 ≤ max ρ 0 := le_max_right _ _; linarith
  have hq_pos : 0 < q := by linarith
  obtain ⟨Kd, hKd0, hKd⟩ := powMatCurve_val_bound hθ Z hρ hZ d
  obtain ⟨Kd1, hKd10, hKd1⟩ := powMatCurve_val_bound hθ Z hρ hZ (d + 1)
  obtain ⟨CZ', hCZ'0, hCZ'⟩ := matDeriv_uniform_wNorm_bound Z d
  obtain ⟨CZ1, hCZ10, hCZ1⟩ := matVal_uniform_wNorm_bound Z (d + 1)
  let Mθ : ℝ := ∑ a : Fin n, ∑ b : Fin n, |θ a b|
  have hMθ : 0 ≤ Mθ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let D₀ : ℝ := (m : ℝ) ^ 2 * (Kd ^ 2 * CZ' + Real.pi * Mθ * Kd1 * CZ1 * Kd)
  have hD₀ : 0 ≤ D₀ := by positivity
  refine ⟨2 * D₀, by positivity, fun t ht i j s ↦ ?_⟩
  have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  cases s with
  | zero =>
    rw [matDeriv_powMatCurve_eq hθ Z t 0]
    simp
  | succ s =>
    rw [matDeriv_powMatCurve_eq hθ Z t (s + 1), Matrix.add_apply]
    have h1 : ((∑ u ∈ Finset.range (s + 1),
        (matVal Z t) ^ u * matDeriv Z t * (matVal Z t) ^ (s - u)) i j).wNorm d ≤
        ((s + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 2 * (Kd ^ 2 * CZ')) * q ^ s := by
      rw [Matrix.sum_apply]
      refine (SmoothTorus.wNorm_sum_le d _ _).trans ?_
      calc ∑ u ∈ Finset.range (s + 1),
              (((matVal Z t) ^ u * matDeriv Z t * (matVal Z t) ^ (s - u)) i j).wNorm d
          ≤ ∑ _u ∈ Finset.range (s + 1), (m : ℝ) ^ 2 * (Kd ^ 2 * CZ') * q ^ s := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have hus : u ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            have hA : ∀ r l, (((matVal Z t) ^ u * matDeriv Z t) r l).wNorm d ≤
                (m : ℝ) * ((Kd * q ^ u) * CZ') := fun r l ↦
              wNorm_matMul_le d (by positivity) (fun r' l' ↦ hKd t ht_cc r' l' u)
                (fun r' l' ↦ hCZ' t ht r' l') r l
            have hB := wNorm_matMul_le d (by positivity) hA
              (fun r' l' ↦ hKd t ht_cc r' l' (s - u)) i j
            have hpow : q ^ u * q ^ (s - u) = q ^ s := by
              rw [← pow_add, Nat.add_sub_of_le hus]
            calc (((matVal Z t) ^ u * matDeriv Z t * (matVal Z t) ^ (s - u)) i j).wNorm d
                ≤ (m : ℝ) * ((m : ℝ) * (Kd * q ^ u * CZ') * (Kd * q ^ (s - u))) := hB
              _ = (m : ℝ) ^ 2 * (Kd ^ 2 * CZ') * (q ^ u * q ^ (s - u)) := by ring
              _ = (m : ℝ) ^ 2 * (Kd ^ 2 * CZ') * q ^ s := by rw [hpow]
        _ = ((s + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 2 * (Kd ^ 2 * CZ')) * q ^ s := by simp; ring
    have h2 : ((∑ u ∈ Finset.range (s + 1),
        ((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).moyalB θ
          ((matVal Z t) ^ u) (matVal Z t) * (matVal Z t) ^ (s - u)) i j).wNorm d ≤
        ((s + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 2 * (Real.pi * Mθ * Kd1 * CZ1 * Kd)) * q ^ s := by
      rw [Matrix.sum_apply]
      refine (SmoothTorus.wNorm_sum_le d _ _).trans ?_
      calc ∑ u ∈ Finset.range (s + 1),
              ((((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).moyalB θ
                ((matVal Z t) ^ u) (matVal Z t) * (matVal Z t) ^ (s - u)) i j).wNorm d
          ≤ ∑ _u ∈ Finset.range (s + 1),
              (m : ℝ) ^ 2 * (Real.pi * Mθ * Kd1 * CZ1 * Kd) * q ^ s := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have hus : u ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            have hA : ∀ r l,
                ((((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).moyalB θ
                  ((matVal Z t) ^ u) (matVal Z t)) r l).wNorm d ≤
                (m : ℝ) * (Real.pi * Mθ * (Kd1 * q ^ u) * CZ1) := fun r l ↦
              wNorm_matMoyalB_le d (by positivity) (fun r' l' ↦ hKd1 t ht_cc r' l' u)
                (fun r' l' ↦ hCZ1 t ht_cc r' l') r l
            have hB := wNorm_matMul_le d (by positivity) hA
              (fun r' l' ↦ hKd t ht_cc r' l' (s - u)) i j
            have hpow : q ^ u * q ^ (s - u) = q ^ s := by
              rw [← pow_add, Nat.add_sub_of_le hus]
            calc _ ≤ (m : ℝ) * ((m : ℝ) * (Real.pi * Mθ * (Kd1 * q ^ u) * CZ1) *
                      (Kd * q ^ (s - u))) := hB
              _ = (m : ℝ) ^ 2 * (Real.pi * Mθ * Kd1 * CZ1 * Kd) * (q ^ u * q ^ (s - u)) := by
                  ring
              _ = (m : ℝ) ^ 2 * (Real.pi * Mθ * Kd1 * CZ1 * Kd) * q ^ s := by rw [hpow]
        _ = ((s + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 2 * (Real.pi * Mθ * Kd1 * CZ1 * Kd)) * q ^ s := by
            simp; ring
    have hq_inv : q ^ s ≤ 2 * q ^ (s + 1) := by
      rw [pow_succ]
      have hqs : 0 ≤ q ^ s := by positivity
      calc q ^ s = q ^ s * (2 * (1 / 2)) := by ring
        _ ≤ q ^ s * (2 * q) := mul_le_mul_of_nonneg_left (by linarith) hqs
        _ = 2 * (q ^ s * q) := by ring
    calc _ ≤ ((s + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 2 * (Kd ^ 2 * CZ')) * q ^ s +
            ((s + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 2 * (Real.pi * Mθ * Kd1 * CZ1 * Kd)) * q ^ s :=
          (SmoothTorus.wNorm_add_le d _ _).trans (add_le_add h1 h2)
      _ = D₀ * ((s + 1 : ℕ) : ℝ) * q ^ s := by dsimp only [D₀]; ring
      _ ≤ D₀ * ((s + 1 : ℕ) : ℝ) * (2 * q ^ (s + 1)) :=
          mul_le_mul_of_nonneg_left hq_inv (by positivity)
      _ = 2 * D₀ * ((s + 1 : ℕ) : ℝ) * q ^ (s + 1) := by ring

private lemma weighted_norm_tsum_le {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (d : ℕ)
    (c : ℕ → ℂ) (hc : ∀ s, ‖c s‖ ≤ 1) (f : ℕ → SmoothTorus n θ)
    {b : ℕ → ℝ} (hb : Summable b) (hf : ∀ s, (f s).wNorm d ≤ b s) (k : Fin n → ℤ) :
    (1 + (latLen k : ℝ)) ^ d * ‖∑' s : ℕ, c s * (f s).coeff k‖ ≤ ∑' s : ℕ, b s := by
  have hterm : Summable fun s : ℕ ↦ ‖c s * (f s).coeff k‖ := by
    refine hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    rw [norm_mul]
    have h1 : ‖(f s).coeff k‖ ≤ (f s).wNorm d :=
      (le_mul_of_one_le_left (norm_nonneg _)
        (one_le_pow₀ (one_le_one_add_latLen k))).trans
        ((f s).weight_mul_norm_coeff_le_wNorm d k)
    exact (mul_le_mul (hc s) (h1.trans (hf s)) (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])
  calc (1 + (latLen k : ℝ)) ^ d * ‖∑' s : ℕ, c s * (f s).coeff k‖
      ≤ (1 + (latLen k : ℝ)) ^ d * ∑' s : ℕ, ‖c s * (f s).coeff k‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm) (by positivity)
    _ = ∑' s : ℕ, (1 + (latLen k : ℝ)) ^ d * ‖c s * (f s).coeff k‖ := tsum_mul_left.symm
    _ ≤ ∑' s : ℕ, b s := by
        refine (hterm.mul_left _).tsum_le_tsum (fun s ↦ ?_) hb
        rw [norm_mul]
        have hw := (f s).weight_mul_norm_coeff_le_wNorm d k
        calc (1 + (latLen k : ℝ)) ^ d * (‖c s‖ * ‖(f s).coeff k‖)
            ≤ (1 + (latLen k : ℝ)) ^ d * (1 * ‖(f s).coeff k‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hc s) (norm_nonneg _)) (by positivity)
          _ = (1 + (latLen k : ℝ)) ^ d * ‖(f s).coeff k‖ := by ring
          _ ≤ b s := hw.trans (hf s)

private lemma wNorm_le_of_weighted_bound {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (d : ℕ)
    (g : SmoothTorus n θ) {M : ℝ}
    (hg : ∀ k : Fin n → ℤ, (1 + (latLen k : ℝ)) ^ (d + 2 * n) * ‖g.coeff k‖ ≤ M) :
    g.wNorm d ≤ (∑' k : Fin n → ℤ, ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹) * M := by
  have hpt : ∀ k : Fin n → ℤ,
      (1 + (latLen k : ℝ)) ^ d * ‖g.coeff k‖ ≤
        ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹ * M := fun k ↦ by
    have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ (2 * n) := pow_pos (one_add_latLen_pos k) _
    have hpow : (1 + (latLen k : ℝ)) ^ d =
        ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹ * (1 + (latLen k : ℝ)) ^ (d + 2 * n) := by
      rw [pow_add]; field_simp [hpos.ne']
    rw [hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg k) (by positivity)
  calc g.wNorm d
      ≤ ∑' k : Fin n → ℤ, ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹ * M :=
        (g.summable_weight d).tsum_le_tsum hpt ((summable_inv_one_add_latLen_pow n).mul_right _)
    _ = (∑' k : Fin n → ℤ, ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹) * M := tsum_mul_right

/-- **Power-Series $C^1$ Moyal Matrix Curve**: given a $C^1$ Moyal matrix curve $Z(t)$ with
uniform $C^*$-norm bound $\sup_{t \in [0, 1]} \|\iota_{t\theta}(Z(t))\|_{C^*} \le \rho < 1$ and
bounded coefficients $\|c_s\| \le 1$, the smooth power series $\sum_s c_s Z(t)^{\star_{t\theta} s}$
forms a $C^1$ Moyal matrix curve on $[0, 1]$. -/
noncomputable def smoothPowerSeriesCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (c : ℕ → ℂ) (hc : ∀ s, ‖c s‖ ≤ 1)
    (Z : SmoothMatCurve n m θ) {ρ : ℝ} (hρ : ρ < 1)
    (hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖smoothMatToCStar (hθ.smul t) (matVal Z t)‖ ≤ ρ) :
    SmoothMatCurve n m θ :=
  let q : ℝ := (1 + max ρ 0) / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; have : 0 ≤ max ρ 0 := le_max_right _ _; linarith
  have hq1 : q < 1 := by dsimp only [q]; have : max ρ 0 < 1 := max_lt hρ zero_lt_one; linarith
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hsum_q : Summable fun s : ℕ ↦ q ^ s := summable_geometric_of_lt_one hq0 hq1
  have hsum_sq : Summable fun s : ℕ ↦ (s : ℝ) * q ^ s := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
  fun i j ↦
    { val := fun t ↦
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          smoothPowerSeries (hθ.smul t) c hc (matVal Z t) ((hZ t ht).trans_lt hρ) i j
        else 0
      derivVal := fun t ↦
        if ht : t ∈ Set.Ioo (0 : ℝ) 1 then
          SmoothTorus.ofBound
            (fun k ↦ ∑' s : ℕ, c s * ((matDeriv (powMatCurve hθ Z s) t) i j).coeff k)
            (fun d ↦ by
              obtain ⟨D, _, hD⟩ := powMatCurve_deriv_bound hθ Z hρ hZ d
              refine ⟨∑' s : ℕ, D * ((s : ℝ) * q ^ s), fun k ↦
                weighted_norm_tsum_le d c hc (fun s ↦ (matDeriv (powMatCurve hθ Z s) t) i j)
                  (hsum_sq.mul_left D) (fun s ↦ by
                    simpa [mul_assoc] using hD t ht i j s) k⟩)
        else 0
      cont_coeff := fun k ↦ by
        obtain ⟨K, _, hK⟩ := powMatCurve_val_bound hθ Z hρ hZ 0
        have heq : Set.EqOn
            (fun t ↦ (if ht : t ∈ Set.Icc (0 : ℝ) 1 then
              smoothPowerSeries (hθ.smul t) c hc (matVal Z t) ((hZ t ht).trans_lt hρ) i j
              else 0).coeff k)
            (fun t ↦ ∑' s : ℕ, c s * (((matVal Z t) ^ s) i j).coeff k) (Set.Icc 0 1) := by
          intro t ht
          simp only [ht, ↓reduceDIte]
          exact smoothPowerSeries_coeff (hθ.smul t) c hc (matVal Z t)
            ((hZ t ht).trans_lt hρ) i j k
        refine (continuousOn_tsum (fun s ↦ ?_) (hsum_q.mul_left K) fun s t ht ↦ ?_).congr heq
        · have hfun : (fun t ↦ c s * (((matVal Z t) ^ s) i j).coeff k) =
              fun t ↦ c s * ((powMatCurve hθ Z s i j).val t).coeff k := by
            funext t; rw [← matVal_powMatCurve hθ Z t s]; rfl
          rw [hfun]
          exact continuousOn_const.mul ((powMatCurve hθ Z s i j).cont_coeff k)
        · rw [norm_mul]
          have h1 := (((matVal Z t) ^ s) i j).norm_coeff_le_l1Norm k
          exact (mul_le_mul (hc s) (h1.trans (hK t ht i j s)) (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul])
      hasDeriv_coeff := fun k t ht ↦ by
        obtain ⟨D, _, hD⟩ := powMatCurve_deriv_bound hθ Z hρ hZ 0
        obtain ⟨K, _, hK⟩ := powMatCurve_val_bound hθ Z hρ hZ 0
        have heq_nhds : (fun u ↦ (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
              smoothPowerSeries (hθ.smul u) c hc (matVal Z u) ((hZ u hu).trans_lt hρ) i j
              else 0).coeff k) =ᶠ[nhds t]
            (fun u ↦ ∑' s : ℕ, c s * (((matVal Z u) ^ s) i j).coeff k) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
          have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hu
          simp only [hu_cc, ↓reduceDIte]
          exact smoothPowerSeries_coeff (hθ.smul u) c hc (matVal Z u)
            ((hZ u hu_cc).trans_lt hρ) i j k
        have hterm_d : ∀ s u, u ∈ Set.Ioo (0 : ℝ) 1 →
            HasDerivAt (fun v ↦ c s * (((matVal Z v) ^ s) i j).coeff k)
              (c s * ((matDeriv (powMatCurve hθ Z s) u) i j).coeff k) u := fun s u hu ↦ by
          have hfun : (fun v ↦ c s * (((matVal Z v) ^ s) i j).coeff k) =
              fun v ↦ c s * ((powMatCurve hθ Z s i j).val v).coeff k := by
            funext v; rw [← matVal_powMatCurve hθ Z v s]; rfl
          rw [hfun]
          exact ((powMatCurve hθ Z s i j).hasDeriv_coeff k hu).const_mul (c s)
        have hterm_bd : ∀ s u, u ∈ Set.Ioo (0 : ℝ) 1 →
            ‖c s * ((matDeriv (powMatCurve hθ Z s) u) i j).coeff k‖ ≤
              D * ((s : ℝ) * q ^ s) := fun s u hu ↦ by
          rw [norm_mul]
          have h1 := ((matDeriv (powMatCurve hθ Z s) u) i j).norm_coeff_le_l1Norm k
          calc ‖c s‖ * ‖((matDeriv (powMatCurve hθ Z s) u) i j).coeff k‖
              ≤ 1 * (D * (s : ℝ) * q ^ s) :=
                mul_le_mul (hc s) (h1.trans (hD u hu i j s)) (norm_nonneg _) zero_le_one
            _ = D * ((s : ℝ) * q ^ s) := by ring
        have h0_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
        have h0_cc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self h0_mem
        have hsum0 : Summable fun s : ℕ ↦ c s * (((matVal Z (1 / 2)) ^ s) i j).coeff k := by
          refine Summable.of_norm_bounded (hsum_q.mul_left K) fun s ↦ ?_
          rw [norm_mul]
          have h1 := (((matVal Z (1 / 2)) ^ s) i j).norm_coeff_le_l1Norm k
          exact (mul_le_mul (hc s) (h1.trans (hK (1 / 2) h0_cc i j s))
            (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        have hd := hasDerivAt_tsum_of_isPreconnected (hsum_sq.mul_left D) isOpen_Ioo
          isPreconnected_Ioo hterm_d hterm_bd h0_mem hsum0 ht
        simp only [ht, ↓reduceDIte]
        exact hd.congr_of_eventuallyEq heq_nhds
      val_bound := fun d ↦ by
        obtain ⟨K, _, hK⟩ := powMatCurve_val_bound hθ Z hρ hZ (d + 2 * n)
        refine ⟨(∑' k : Fin n → ℤ, ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹) *
            (∑' s : ℕ, K * q ^ s), fun t ht ↦ ?_⟩
        simp only [ht, ↓reduceDIte]
        refine wNorm_le_of_weighted_bound d _ fun k ↦ ?_
        rw [smoothPowerSeries_coeff]
        exact weighted_norm_tsum_le (d + 2 * n) c hc (fun s ↦ ((matVal Z t) ^ s) i j)
          (hsum_q.mul_left K) (fun s ↦ hK t ht i j s) k
      deriv_bound := fun d ↦ by
        obtain ⟨D, _, hD⟩ := powMatCurve_deriv_bound hθ Z hρ hZ (d + 2 * n)
        refine ⟨(∑' k : Fin n → ℤ, ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹) *
            (∑' s : ℕ, D * ((s : ℝ) * q ^ s)), fun t ht ↦ ?_⟩
        simp only [ht, ↓reduceDIte]
        refine wNorm_le_of_weighted_bound d _ fun k ↦ ?_
        exact weighted_norm_tsum_le (d + 2 * n) c hc
          (fun s ↦ (matDeriv (powMatCurve hθ Z s) t) i j) (hsum_sq.mul_left D)
          (fun s ↦ by simpa [mul_assoc] using hD t ht i j s) k }

/-- For $t \in [0, 1]$, the fiber value of `smoothPowerSeriesCurve` agrees with
`smoothPowerSeries` evaluated at `matVal Z t`. -/
@[simp] lemma matVal_smoothPowerSeriesCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (c : ℕ → ℂ) (hc : ∀ s, ‖c s‖ ≤ 1)
    (Z : SmoothMatCurve n m θ) {ρ : ℝ} (hρ : ρ < 1)
    (hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖smoothMatToCStar (hθ.smul t) (matVal Z t)‖ ≤ ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    matVal (smoothPowerSeriesCurve hθ c hc Z hρ hZ) t =
      smoothPowerSeries (hθ.smul t) c hc (matVal Z t) ((hZ t ht).trans_lt hρ) := by
  refine Matrix.ext fun i j ↦ ?_
  change (smoothPowerSeriesCurve hθ c hc Z hρ hZ i j).val t = _
  dsimp only [smoothPowerSeriesCurve]
  simp only [ht, ↓reduceDIte]

/-- **Smooth Projection Rounding Curve**: given a $C^1$ Moyal matrix curve $A(t)$ with
$\sup_{t \in [0, 1]} \|\iota_{t\theta}(A(t)^2 - A(t))\|_{C^*} \le \rho < 1/4$, the pointwise
rounded curve given by `smoothRoundProj` at $A(t)$ forms a $C^1$ Moyal matrix curve on $[0, 1]$
(yielding exact smooth self-adjoint projections whenever $A(t)$ is self-adjoint). -/
noncomputable def smoothRoundProjCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (A : SmoothMatCurve n m θ) {ρ : ℝ} (hρ : ρ < 1 / 4)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖smoothMatToCStar (hθ.smul t) (matVal A t * matVal A t - matVal A t)‖ ≤ ρ) :
    SmoothMatCurve n m θ :=
  let Z := smulMatCurve (4 : ℂ) (subMatCurve (mulMatCurve hθ A A) A)
  have hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖smoothMatToCStar (hθ.smul t) (matVal Z t)‖ ≤ 4 * ρ :=
    fun t ht ↦ by
      have hval : matVal Z t = (4 : ℂ) • (matVal A t * matVal A t - matVal A t) := rfl
      rw [hval, map_smul, norm_smul, Complex.norm_ofNat]
      linarith [hA t ht]
  let Y := smoothPowerSeriesCurve hθ (fun s ↦ (invSqrtCoeff s : ℂ))
    (fun s ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_invSqrtCoeff_le_one s)
    Z (by linarith) hZ
  smulMatCurve (1 / 2 : ℂ)
    (addMatCurve oneMatCurve (mulMatCurve hθ (subMatCurve (smulMatCurve (2 : ℂ) A) oneMatCurve) Y))

/-- For $t \in [0, 1]$, the fiber value of `smoothRoundProjCurve` agrees with `smoothRoundProj`
evaluated at `matVal A t`. -/
@[simp] lemma matVal_smoothRoundProjCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (A : SmoothMatCurve n m θ) {ρ : ℝ} (hρ : ρ < 1 / 4)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖smoothMatToCStar (hθ.smul t) (matVal A t * matVal A t - matVal A t)‖ ≤ ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    matVal (smoothRoundProjCurve hθ A hρ hA) t =
      smoothRoundProj (hθ.smul t) (matVal A t) ((hA t ht).trans_lt hρ) := by
  dsimp only [smoothRoundProjCurve]
  rw [matVal_smulMatCurve, matVal_addMatCurve, matVal_oneMatCurve, matVal_mulMatCurve,
    matVal_subMatCurve, matVal_smulMatCurve, matVal_oneMatCurve,
    matVal_smoothPowerSeriesCurve (ht := ht)]
  rfl

end PowerSeriesCurves

/-! ### Section 2: Differentiating `chernChar` and Global Moyal Transport -/

section GlobalMoyalTransport

/-- Left-associated Moyal product curve `x₀ * f 0 * ... * f (k - 1)`. -/
noncomputable def ringListProdCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (x₀ : SmoothMatCurve n m θ) :
    ∀ {k : ℕ}, (Fin k → SmoothMatCurve n m θ) → SmoothMatCurve n m θ
  | 0, _ => x₀
  | _ + 1, f => mulMatCurve hθ (ringListProdCurve hθ x₀ (f ∘ Fin.castSucc)) (f (Fin.last _))

/-- Fiber value of `ringListProdCurve hθ x₀ f` is the left-associated product `ringListProdFrom`
of the fiber values. -/
lemma matVal_ringListProdCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (x₀ : SmoothMatCurve n m θ) (t : ℝ) :
    ∀ {k : ℕ} (f : Fin k → SmoothMatCurve n m θ),
      matVal (ringListProdCurve hθ x₀ f) t =
        ringListProdFrom (matVal x₀ t) (fun j ↦ matVal (f j) t)
  | 0, _ => rfl
  | _ + 1, f => by
    rw [ringListProdCurve, matVal_mulMatCurve, ringListProdFrom_succ,
      matVal_ringListProdCurve hθ x₀ t (f ∘ Fin.castSucc)]
    rfl

/-- Fiber derivative of `ringListProdCurve hθ x₀ f` equals the formal Moyal product derivative
`ringListProdDeriv` of the fiber values and derivatives. -/
lemma matDeriv_ringListProdCurve {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (x₀ : SmoothMatCurve n m θ) (t : ℝ) :
    ∀ {k : ℕ} (f : Fin k → SmoothMatCurve n m θ),
      matDeriv (ringListProdCurve hθ x₀ f) t =
        ringListProdDeriv ((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m) θ
          (matVal x₀ t) (matDeriv x₀ t) (fun j ↦ matVal (f j) t) (fun j ↦ matDeriv (f j) t)
  | 0, _ => rfl
  | _ + 1, f => by
    rw [ringListProdCurve, matDeriv_mulMatCurve, ringListProdDeriv_succ,
      matDeriv_ringListProdCurve hθ x₀ t (f ∘ Fin.castSucc),
      matVal_ringListProdCurve hθ x₀ t (f ∘ Fin.castSucc)]
    rfl

/-- Differentiating the idempotent relation $Q(t)^2 = Q(t)$ on $(0, 1)$ yields the Moyal-deformed
tangent identity $Q'(t) Q(t) + Q(t) Q'(t) + B_\theta(Q(t), Q(t)) = Q'(t)$. -/
lemma idempotent_tangent_eq {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Q : SmoothMatCurve n m θ)
    (hidem : ∀ t ∈ Set.Icc (0 : ℝ) 1, matVal Q t * matVal Q t = matVal Q t)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    matDeriv Q t * matVal Q t + matVal Q t * matDeriv Q t +
      ((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).moyalB θ (matVal Q t) (matVal Q t) =
      matDeriv Q t := by
  rw [← matDeriv_mulMatCurve hθ Q Q t]
  refine Matrix.ext fun i j ↦ SmoothTorus.ext (funext fun k ↦ ?_)
  have h1 := ((mulMatCurve hθ Q Q) i j).hasDeriv_coeff k ht
  have h2 := (Q i j).hasDeriv_coeff k ht
  have heq : (fun u ↦ ((mulMatCurve hθ Q Q i j).val u).coeff k) =ᶠ[nhds t]
      fun u ↦ ((Q i j).val u).coeff k := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    have hmul := hidem u (Set.Ioo_subset_Icc_self hu)
    have hent := congrFun (congrFun hmul i) j
    exact congrArg (fun x ↦ x.coeff k) hent
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-- Each homogeneous Chern component $t \mapsto \mathrm{ch}_r(Q(t))_u$ along a $C^1$ Moyal matrix
curve is continuous on $[0, 1]$ and differentiable on $(0, 1)$ with derivative given by
`SmoothTraceAlg.chernDerivExpr`. -/
lemma chernDeg_curve_cont_and_deriv {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Q : SmoothMatCurve n m θ) (r : ℕ) (u : Finset (Fin n)) :
    ContinuousOn (fun t ↦ ((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).chernDeg r
        (matVal Q t) u) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt
          (fun τ ↦ ((SmoothTorus.smoothTraceAlg n (τ • θ)).matrix m).chernDeg r (matVal Q τ) u)
          (((SmoothTorus.smoothTraceAlg n (t • θ)).matrix m).chernDerivExpr θ r
            (matVal Q t) (matDeriv Q t) u) t := by
  let S : (t : ℝ) → SmoothTraceAlg n (Matrix (Fin m) (Fin m) (SmoothTorus n (t • θ))) :=
    fun t ↦ (SmoothTorus.smoothTraceAlg n (t • θ)).matrix m
  let curveA : (Fin (2 * r) → Fin n) → SmoothMatCurve n m θ := fun a ↦
    ringListProdCurve hθ Q (fun j ↦ derivCoordMatCurve (a j) Q)
  have hval_eq : ∀ t : ℝ, (S t).chernDeg r (matVal Q t) u =
      ((2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ)) *
        ∑ a : Fin (2 * r) → Fin n, extTupleSign a u *
          ∑ i : Fin m, ((matVal (curveA a) t) i i).coeff 0 := fun t ↦ by
    rw [SmoothTraceAlg.chernDeg_def, Pi.smul_apply, smul_eq_mul, SmoothTraceAlg.formTr_apply,
      ← formProdFrom_const, formProdFrom_diff_of0_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul, SmoothTraceAlg.matrix_tr_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SmoothTorus.smoothTraceAlg_tr, matVal_ringListProdCurve]
    rfl
  have hderiv_eq : ∀ t : ℝ, (S t).chernDerivExpr θ r (matVal Q t) (matDeriv Q t) u =
      ((2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ)) *
        ∑ a : Fin (2 * r) → Fin n, extTupleSign a u *
          ∑ i : Fin m, ((matDeriv (curveA a) t) i i).coeff 0 := fun t ↦ by
    rw [SmoothTraceAlg.chernDerivExpr_def, Pi.smul_apply, smul_eq_mul, SmoothTraceAlg.formTr_apply,
      formProdDeriv_diff_of0_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul, SmoothTraceAlg.matrix_tr_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SmoothTorus.smoothTraceAlg_tr, matDeriv_ringListProdCurve]
    rfl
  constructor
  · have hfun : (fun t ↦ (S t).chernDeg r (matVal Q t) u) =
        fun t ↦ ((2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ)) *
          ∑ a : Fin (2 * r) → Fin n, extTupleSign a u *
            ∑ i : Fin m, ((matVal (curveA a) t) i i).coeff 0 := funext hval_eq
    rw [hfun]
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ ↦
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_))
    exact (curveA a i i).cont_coeff 0
  · intro t ht
    have hfun : (fun τ ↦ (S τ).chernDeg r (matVal Q τ) u) =
        fun τ ↦ ((2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ)) *
          ∑ a : Fin (2 * r) → Fin n, extTupleSign a u *
            ∑ i : Fin m, ((matVal (curveA a) τ) i i).coeff 0 := funext hval_eq
    rw [hfun, hderiv_eq t]
    refine (HasDerivAt.fun_sum fun a _ ↦
      (HasDerivAt.fun_sum fun i _ ↦
        (curveA a i i).hasDeriv_coeff 0 ht).const_mul _).const_mul _

private lemma complex_eq_of_hasDerivAt_zero_Ioo {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f 0 t) :
    f 1 = f 0 := by
  have hmid : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = f (1 / 2) := fun x hx ↦ by
    rcases le_total x (1 / 2) with hle | hle
    · have hsub : Set.Icc x (1 / 2) ⊆ Set.Ioo 0 1 :=
        fun y hy ↦ ⟨lt_of_lt_of_le hx.1 hy.1, by linarith [hy.2]⟩
      have hc := constant_of_has_deriv_right_zero (hcont.mono (hsub.trans Set.Ioo_subset_Icc_self))
        (fun y hy ↦ (hderiv y (hsub (Set.Ico_subset_Icc_self hy))).hasDerivWithinAt)
        (1 / 2) (Set.right_mem_Icc.mpr hle)
      exact hc.symm
    · have hsub : Set.Icc (1 / 2) x ⊆ Set.Ioo 0 1 :=
        fun y hy ↦ ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 hx.2⟩
      exact constant_of_has_deriv_right_zero (hcont.mono (hsub.trans Set.Ioo_subset_Icc_self))
        (fun y hy ↦ (hderiv y (hsub (Set.Ico_subset_Icc_self hy))).hasDerivWithinAt)
        x (Set.right_mem_Icc.mpr hle)
  have hlim : ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → f a = f (1 / 2) := fun a ha ↦ by
    have hmem_cl : a ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rwa [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    have hnb : Filter.NeBot (nhdsWithin a (Set.Ioo (0 : ℝ) 1)) :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    have ht1 : Filter.Tendsto f (nhdsWithin a (Set.Ioo (0 : ℝ) 1)) (nhds (f a)) :=
      (hcont a ha).mono_left (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
    have ht2 : Filter.Tendsto f (nhdsWithin a (Set.Ioo (0 : ℝ) 1)) (nhds (f (1 / 2))) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hmid x hx).symm)
    exact tendsto_nhds_unique' hnb ht1 ht2
  rw [hlim 1 (Set.right_mem_Icc.mpr zero_le_one), hlim 0 (Set.left_mem_Icc.mpr zero_le_one)]

/-- **Global Moyal Chern-Character Transport**: for any $C^1$ Moyal matrix curve $Q(t)$ of
idempotents on $[0, 1]$ at parameter $t \cdot \theta$ ($\theta$ alternating), the Chern character
satisfies $\mathrm{ch}(Q(1)) = \exp(-L_\theta)\,\mathrm{ch}(Q(0))$. -/
theorem chernChar_moyal_curve_transport {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Q : SmoothMatCurve n m θ)
    (hidem : ∀ t ∈ Set.Icc (0 : ℝ) 1, matVal Q t * matVal Q t = matVal Q t) :
    ((SmoothTorus.smoothTraceAlg n ((1 : ℝ) • θ)).matrix m).chernChar (matVal Q 1) =
      extExpL θ (-1)
        (((SmoothTorus.smoothTraceAlg n ((0 : ℝ) • θ)).matrix m).chernChar (matVal Q 0)) := by
  let S : (t : ℝ) → SmoothTraceAlg n (Matrix (Fin m) (Fin m) (SmoothTorus n (t • θ))) :=
    fun t ↦ (SmoothTorus.smoothTraceAlg n (t • θ)).matrix m
  let ch : ℝ → ExtForm n := fun t ↦ (S t).chernChar (matVal Q t)
  have hch_cont : ∀ u : Finset (Fin n), ContinuousOn (fun t ↦ ch t u) (Set.Icc 0 1) := fun u ↦ by
    have hfun : (fun t ↦ ch t u) =
        fun t ↦ ∑ r ∈ Finset.range (n / 2 + 1), (S t).chernDeg r (matVal Q t) u := by
      funext t; dsimp only [ch]; rw [SmoothTraceAlg.chernChar_def, Finset.sum_apply]
    rw [hfun]
    exact continuousOn_finsetSum _ fun r _ ↦ (chernDeg_curve_cont_and_deriv hθ Q r u).1
  have hch_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ u : Finset (Fin n),
      HasDerivAt (fun τ ↦ ch τ u) (-(extContrOp θ (ch t) u)) t := fun t ht u ↦ by
    have hfun : (fun τ ↦ ch τ u) =
        fun τ ↦ ∑ r ∈ Finset.range (n / 2 + 1), (S τ).chernDeg r (matVal Q τ) u := by
      funext τ; dsimp only [ch]; rw [SmoothTraceAlg.chernChar_def, Finset.sum_apply]
    rw [hfun]
    have hsum := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.range (n / 2 + 1)) ↦
      (chernDeg_curve_cont_and_deriv hθ Q r u).2 t ht
    convert hsum using 1
    have htan := idempotent_tangent_eq hθ Q hidem ht
    have hmoy : ∀ r : ℕ, (S t).chernDerivExpr θ r (matVal Q t) (matDeriv Q t) =
        -extContrOp θ ((S t).chernDeg (r + 1) (matVal Q t)) := fun r ↦
      (S t).moyal_chernDeg_identity hθ r (hidem t (Set.Ioo_subset_Icc_self ht)) htan
    have hdeg0 : extContrOp θ ((S t).chernDeg 0 (matVal Q t)) = 0 := by
      ext s
      by_contra hs
      have hdrop := extContrOp_degree_drop θ (d := 0)
        (fun s' hs' ↦ by
          by_contra hne
          exact hs' ((S t).chernDeg_eq_zero_of_ne_card 0 (matVal Q t) hne)) s hs
      omega
    have htop : (S t).chernDeg (n / 2 + 1) (matVal Q t) = 0 := by
      ext s
      refine (S t).chernDeg_eq_zero_of_ne_card (n / 2 + 1) (matVal Q t) ?_
      have hle : s.card ≤ n := by simpa using s.card_le_univ
      omega
    have hrhs_eq : extContrOp θ (ch t) =
        ∑ r ∈ Finset.range (n / 2 + 1), extContrOp θ ((S t).chernDeg (r + 1) (matVal Q t)) := by
      dsimp only [ch]
      rw [SmoothTraceAlg.chernChar_def, extContrOp_sum, Finset.sum_range_succ', hdeg0, add_zero,
        Finset.sum_range_succ, htop, extContrOp_zero, add_zero]
    rw [hrhs_eq, Finset.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [hmoy r, Pi.neg_apply]
  have hconst : extExpL θ 1 (ch 1) = ch 0 := by
    ext u
    let F : ℝ → ℂ := fun t ↦ extExpL θ t (ch t) u
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
      have hfun : F = fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          ((t : ℂ) ^ k / (k.factorial : ℂ)) * ((extContrOp θ)^[k] (ch t) u) := by
        funext t
        change (∑ k ∈ Finset.range (n + 1),
          (((t : ℂ) ^ k / (k.factorial : ℂ)) • (extContrOp θ)^[k] (ch t))) u = _
        simp [Finset.sum_apply]
      rw [hfun]
      refine continuousOn_finsetSum _ fun k _ ↦ ?_
      refine ((Complex.continuous_ofReal.pow k).div_const _).continuousOn.mul ?_
      have hiter_cont : ∀ m : ℕ, ∀ s : Finset (Fin n),
          ContinuousOn (fun t ↦ (extContrOp θ)^[m] (ch t) s) (Set.Icc 0 1) := fun m ↦ by
        induction m with
        | zero => exact hch_cont
        | succ m ihm =>
          intro s
          have hstep : (fun t ↦ (extContrOp θ)^[m + 1] (ch t) s) =
              fun t ↦ (1 / 2 : ℂ) * ∑ a : Fin n, ∑ b : Fin n,
                (θ a b : ℂ) * formContr b (formContr a ((extContrOp θ)^[m] (ch t))) s := by
            funext t
            simp only [Function.iterate_succ_apply', extContrOp_def, Pi.smul_apply,
              Finset.sum_apply, smul_eq_mul]
          rw [hstep]
          refine continuousOn_const.mul (continuousOn_finsetSum _ fun a _ ↦
            continuousOn_finsetSum _ fun b _ ↦ continuousOn_const.mul ?_)
          have hfc : (fun t ↦ formContr b (formContr a ((extContrOp θ)^[m] (ch t))) s) =
              fun t ↦ if b ∈ s then 0 else if a ∈ insert b s then 0 else
                ((-1 : ℂ) ^ (s.filter (· < b)).card *
                  (-1 : ℂ) ^ ((insert b s).filter (· < a)).card) *
                  ((extContrOp θ)^[m] (ch t) (insert a (insert b s))) := by
            funext t
            simp only [formContr_apply]
            split_ifs <;> simp [mul_assoc]
          rw [hfc]
          split_ifs
          · exact continuousOn_const
          · exact continuousOn_const
          · exact continuousOn_const.mul (ihm _)
      exact hiter_cont k u
    have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F 0 t := fun t ht ↦ by
      have hd := hasDerivAt_extExpL θ (ω := ch) (ω' := -extContrOp θ (ch t))
        (fun s ↦ hch_deriv t ht s) u
      have hzero : extExpL θ t (extContrOp θ (ch t) + -extContrOp θ (ch t)) u = 0 := by
        rw [add_neg_cancel]
        have h0 : extExpL θ t 0 = 0 := by simpa using extExpL_smul θ t 0 0
        rw [h0]; rfl
      rw [hzero] at hd
      exact hd
    have h10 := complex_eq_of_hasDerivAt_zero_Ioo hF_cont hF_deriv
    simpa [F, extExpL_zero] using h10
  have h := congrArg (extExpL θ (-1)) hconst
  rwa [extExpL_comp, neg_add_cancel, extExpL_zero] at h

/-- **Endpoint-Recast Moyal Transport**: recasts the endpoints `1 • θ = θ` and `0 • θ = 0` so
the $t = 1$ trace equals the $\exp(-L_\theta)$ contraction of the commutative-torus Chern character
at $t = 0$. -/
theorem chernChar_moyal_curve_transport_endpoints {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Q : SmoothMatCurve n m θ)
    (hidem : ∀ t ∈ Set.Icc (0 : ℝ) 1, matVal Q t * matVal Q t = matVal Q t) :
    let Q₁ := smoothMatRecast (one_smul ℝ θ) (matVal Q 1)
    let Q₀ := smoothMatRecast (zero_smul ℝ θ) (matVal Q 0)
    ((SmoothTorus.smoothTraceAlg n θ).matrix m).chernChar Q₁ =
      extExpL θ (-1) (((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar Q₀) := by
  intro Q₁ Q₀
  rw [smoothMatRecast_chernChar (one_smul ℝ θ), smoothMatRecast_chernChar (zero_smul ℝ θ)]
  exact chernChar_moyal_curve_transport hθ Q hidem

end GlobalMoyalTransport

end CStarAlgebra
