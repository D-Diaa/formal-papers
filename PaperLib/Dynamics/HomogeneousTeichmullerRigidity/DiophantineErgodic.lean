module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TraceQuantization
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Diophantine Convergents, Uniform Weyl Averaging, and Uniform Upper Bounds

This module supplies the ergodic and Diophantine estimates needed for Avila's quantization of
acceleration:
1. `exists_convergents_of_irrational`: continued-fraction convergents `(p j, q j)` of an
   irrational number `α` with `0 < q j`, `StrictMono q`, `Nat.Coprime (p j).natAbs (q j)`,
   `|α - p j / q j| ≤ 1 / (q j * q (j + 1))`, `q j → ∞`, and `p j / q j → α`.
2. `uniform_weyl_ergodic_avg`: uniform Weyl equidistribution of continuous `1`-periodic functions
   for rotations `β` close to an irrational `α`.
3. `uniform_upper_bound_cocycle`: uniform subadditive upper bound on cocycle norms near an
   irrational rotation `α`.
4. `cocycle_uniform_strip_bound` and `cocycle_lipschitz_in_rot`: uniform strip norm bound,
   horizontal Lipschitz bound, and telescoping rotation-perturbation estimate for analytic
   cocycles.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real Interval Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Dynamics

/-! ### 1. Continued Fraction Convergents for Irrational Numbers -/

section ContinuedFractions

private def cfNumAux (a₀ : ℤ) (b : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => a₀
  | n + 2 => (b n : ℤ) * cfNumAux a₀ b (n + 1) + cfNumAux a₀ b n

private def cfDenAux (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => b n * cfDenAux b (n + 1) + cfDenAux b n

private lemma cfDet_aux (a₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    cfNumAux a₀ b n * (cfDenAux b (n + 1) : ℤ) -
      (cfDenAux b n : ℤ) * cfNumAux a₀ b (n + 1) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [cfNumAux, cfDenAux]
  | succ k ih =>
    simp only [cfNumAux, cfDenAux, Nat.cast_add, Nat.cast_mul, pow_succ]
    linear_combination -ih

private lemma cfCoprime_aux (a₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    Nat.Coprime (cfNumAux a₀ b n).natAbs (cfDenAux b n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d : ℕ := Nat.gcd (cfNumAux a₀ b n).natAbs (cfDenAux b n)
  have hd1 : (d : ℤ) ∣ cfNumAux a₀ b n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd2 : (d : ℤ) ∣ (cfDenAux b n : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hd3 : (d : ℤ) ∣ (-1 : ℤ) ^ n := by
    rw [← cfDet_aux a₀ b n]
    exact dvd_sub (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
  have hd_one : d ∣ 1 := by
    have := Int.natCast_dvd.mp hd3
    simpa [Int.natAbs_pow] using this
  exact Nat.dvd_one.mp hd_one

private lemma cfDenAux_pos {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, 1 ≤ n → 0 < cfDenAux b n := by
  intro n hn
  match n with
  | 0 => omega
  | 1 => simp [cfDenAux]
  | k + 2 =>
    simp only [cfDenAux]
    have hbk := hb k
    have hk1 : 0 < cfDenAux b (k + 1) := cfDenAux_pos hb (k + 1) (by omega)
    nlinarith

private lemma cfDenAux_strictMono {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    StrictMono (fun j : ℕ ↦ cfDenAux b (j + 2)) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  change cfDenAux b (j + 2) < b (j + 1) * cfDenAux b (j + 2) + cfDenAux b (j + 1)
  have hbj1 : 1 ≤ b (j + 1) := hb (j + 1)
  have hpos : 0 < cfDenAux b (j + 1) := cfDenAux_pos hb (j + 1) (by omega)
  have hmul : cfDenAux b (j + 2) ≤ b (j + 1) * cfDenAux b (j + 2) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Every irrational number `α` admits a strictly increasing sequence of coprime continued-fraction
convergents `(p j, q j)` satisfying `|α - p j / q j| ≤ 1 / (q j * q (j + 1))`. -/
theorem exists_convergents_of_irrational {α : ℝ} (hα : Irrational α) :
    ∃ (p : ℕ → ℤ) (q : ℕ → ℕ),
      (∀ j, 0 < q j) ∧
      StrictMono q ∧
      (∀ j, Nat.Coprime (p j).natAbs (q j)) ∧
      (∀ j, |α - (p j : ℝ) / (q j : ℝ)| ≤ 1 / ((q j : ℝ) * (q (j + 1) : ℝ))) ∧
      Tendsto q atTop atTop ∧
      Tendsto (fun j ↦ (p j : ℝ) / (q j : ℝ)) atTop (𝓝 α) := by
  let g := GenContFract.of α
  have hnot_term : ∀ n : ℕ, ¬ g.TerminatedAt n := by
    intro n hterm
    have hterms : g.Terminates := ⟨n, hterm⟩
    obtain ⟨r, hr⟩ := (GenContFract.terminates_iff_rat α).mp hterms
    exact hα ⟨r, hr.symm⟩
  have hpart : ∀ n : ℕ, ∃ b : ℕ, 1 ≤ b ∧ g.s.get? n = some ⟨1, (b : ℝ)⟩ :=
    fun n ↦ by
    obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp (hnot_term n)
    have hgpa : gp.a = 1 :=
      GenContFract.of_partNum_eq_one (GenContFract.partNum_eq_s_a hgp)
    obtain ⟨ifp, _, hifp_b⟩ :=
      GenContFract.IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hgp
    have hge1_real : (1 : ℝ) ≤ gp.b :=
      GenContFract.of_one_le_get?_partDen (GenContFract.partDen_eq_s_b hgp)
    have hge1_int : (1 : ℤ) ≤ ifp.b := by
      have : (1 : ℝ) ≤ (ifp.b : ℝ) := hifp_b ▸ hge1_real
      exact_mod_cast this
    refine ⟨ifp.b.toNat, by omega, ?_⟩
    have hcast : ((ifp.b.toNat : ℕ) : ℝ) = gp.b := by
      rw [← hifp_b]
      have : ((ifp.b.toNat : ℕ) : ℤ) = ifp.b := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hgp]; congr 1
    cases gp with
    | mk a b => simp only at hgpa hcast; simp [hgpa, hcast]
  choose b hb_ge1 hb_eq using hpart
  have hconts : ∀ n : ℕ,
      ((cfNumAux ⌊α⌋ b n : ℝ) = (g.contsAux n).a) ∧
        ((cfDenAux b n : ℝ) = (g.contsAux n).b) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 => simp [cfNumAux, cfDenAux]
      | 1 => simp [cfNumAux, cfDenAux, g]
      | k + 2 =>
        have ih0 := ih k (by omega)
        have ih1 := ih (k + 1) (by omega)
        have hrec := GenContFract.contsAux_recurrence (hb_eq k) rfl rfl
        rw [hrec]
        simp [cfNumAux, cfDenAux, ih0.1, ih0.2, ih1.1, ih1.2]
  let p : ℕ → ℤ := fun j ↦ cfNumAux ⌊α⌋ b (j + 2)
  let q : ℕ → ℕ := fun j ↦ cfDenAux b (j + 2)
  have hq_pos : ∀ j, 0 < q j := fun j ↦ cfDenAux_pos hb_ge1 (j + 2) (by omega)
  have hq_mono : StrictMono q := cfDenAux_strictMono hb_ge1
  have hcop : ∀ j, Nat.Coprime (p j).natAbs (q j) := fun j ↦ cfCoprime_aux ⌊α⌋ b (j + 2)
  have hnum_eq : ∀ j, (p j : ℝ) = g.nums (j + 1) := fun j ↦ by
    rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux]
    exact (hconts (j + 2)).1
  have hden_eq : ∀ j, (q j : ℝ) = g.dens (j + 1) := fun j ↦ by
    rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
    exact (hconts (j + 2)).2
  have happrox : ∀ j,
      |α - (p j : ℝ) / (q j : ℝ)| ≤ 1 / ((q j : ℝ) * (q (j + 1) : ℝ)) := fun j ↦ by
    have hle := GenContFract.abs_sub_convs_le (v := α) (n := j + 1) (hnot_term (j + 1))
    rw [GenContFract.conv_eq_num_div_den] at hle
    simpa only [g, hnum_eq j, hden_eq j, hden_eq (j + 1)] using hle
  have hq_top : Tendsto q atTop atTop := hq_mono.tendsto_atTop
  have htend : Tendsto (fun j ↦ (p j : ℝ) / (q j : ℝ)) atTop (𝓝 α) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hinv_top : Tendsto (fun j ↦ (q j : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hq_top)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hinv_top) ε hε
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hq1 : (1 : ℝ) ≤ (q (j + 1) : ℝ) := by exact_mod_cast hq_pos (j + 1)
    have hqj_pos : (0 : ℝ) < (q j : ℝ) := Nat.cast_pos.mpr (hq_pos j)
    have hdist_le : |α - (p j : ℝ) / (q j : ℝ)| ≤ (q j : ℝ)⁻¹ := by
      refine (happrox j).trans ?_
      rw [one_div, inv_le_inv₀ (by positivity) hqj_pos]
      nlinarith
    have hlt := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hqj_pos)] at hlt
    exact hdist_le.trans_lt hlt
  exact ⟨p, q, hq_pos, hq_mono, hcop, happrox, hq_top, htend⟩

end ContinuedFractions

/-! ### 2. Uniform Weyl Equidistribution Near an Irrational Rotation -/

section UniformWeyl

private lemma exists_trigPoly_approx {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℤ) (c : ℤ → ℂ), ∀ t : ℝ,
      ‖(f t : ℂ) -
        ∑ k ∈ S, c k * Complex.exp (2 * π * I * (k : ℂ) * (t : ℂ))‖ ≤ ε := by
  have hperC : Function.Periodic (fun t : ℝ ↦ (f t : ℂ)) 1 := fun t ↦ by
    simp [hper t]
  have hcontC : Continuous (fun t : ℝ ↦ (f t : ℂ)) := Complex.continuous_ofReal.comp hf
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨hperC.lift, continuous_coinduced_dom.mpr hcontC⟩
  have hmem : F ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  change F ∈ closure ((Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) : Set _)) at hmem
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨P, hP_mem, hdist⟩ := hmem ε hε
  obtain ⟨g, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP_mem
  refine ⟨g.support, fun k ↦ g k, fun t ↦ ?_⟩
  have hle :
      ‖(F - g.sum (fun k a ↦ a • @fourier (1 : ℝ) k)) (t : AddCircle (1 : ℝ))‖ ≤
        ‖F - g.sum (fun k a ↦ a • @fourier (1 : ℝ) k)‖ :=
    ContinuousMap.norm_coe_le_norm _ _
  have hvalF : F (t : AddCircle (1 : ℝ)) = (f t : ℂ) := Function.Periodic.lift_coe hperC t
  have hvalP : (g.sum (fun k a ↦ a • @fourier (1 : ℝ) k)) (t : AddCircle (1 : ℝ)) =
      ∑ k ∈ g.support, g k * Complex.exp (2 * π * I * (k : ℂ) * (t : ℂ)) := by
    rw [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
  rw [ContinuousMap.coe_sub, Pi.sub_apply, hvalF, hvalP] at hle
  rw [dist_eq_norm] at hdist
  exact hle.trans hdist.le

private lemma integral_cexp_two_pi_I_mul_int (k : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (2 * π * I * (k : ℂ) * (t : ℂ))) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * π * I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ c⁻¹ * Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
      have hexp := hlin.cexp.const_mul c⁻¹
      convert hexp using 1
      field_simp [hc_ne]
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one]
      have : c = (k : ℂ) * (2 * π * I) := by dsimp only [c]; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [h1, h0, sub_self]

private lemma cexp_two_pi_I_mul_ne_one_of_irrational {α : ℝ} (hα : Irrational α)
    {k : ℤ} (hk : k ≠ 0) :
    Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) ≠ 1 := by
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hpiI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hkm : (k : ℂ) * (α : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ hpiI
    linear_combination hm
  have hkmR : (k : ℝ) * α = (m : ℝ) := by exact_mod_cast hkm
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  apply hα
  refine ⟨(m : ℚ) / (k : ℚ), ?_⟩
  push_cast
  field_simp [hkR]
  linarith

/-- Uniform Weyl equidistribution: for irrational `α`, continuous `1`-periodic `f : ℝ → ℝ`,
and `η > 0`, the Birkhoff averages along any rotation `β` sufficiently close to `α` converge
uniformly in `x ∈ ℝ` to `∫_0^1 f(t) dt`. -/
theorem uniform_weyl_ergodic_avg {α : ℝ} (hα : Irrational α)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∃ Δ > 0, ∀ β : ℝ, |β - α| < Δ →
      ∀ m : ℕ, N ≤ m → ∀ x : ℝ,
        |(m : ℝ)⁻¹ * (∑ j ∈ Finset.range m, f (x + (j : ℝ) * β)) -
          ∫ t in (0 : ℝ)..1, f t| ≤ η := by
  obtain ⟨S, c, hP⟩ := exists_trigPoly_approx hf hper (by linarith : 0 < η / 4)
  let P : ℝ → ℂ := fun t ↦
    ∑ k ∈ S, c k * Complex.exp (2 * π * I * (k : ℂ) * (t : ℂ))
  have hP_int : (∫ t in (0 : ℝ)..1, P t) = if (0 : ℤ) ∈ S then c 0 else 0 := by
    dsimp only [P]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        c k * Complex.exp (2 * π * I * (k : ℂ) * (t : ℂ))).intervalIntegrable 0 1]
    simp_rw [intervalIntegral.integral_const_mul, integral_cexp_two_pi_I_mul_int]
    by_cases h0 : (0 : ℤ) ∈ S
    · simp only [h0, ↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd h0 h
    · simp only [h0, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := fun heq ↦ h0 (heq ▸ hk)
      simp [hk0]
  have hmean_diff : ‖((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) -
      (if (0 : ℤ) ∈ S then c 0 else 0)‖ ≤ η / 4 := by
    rw [← hP_int, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ (f t : ℂ)).intervalIntegrable 0 1)
      ((by dsimp only [P]; fun_prop : Continuous P).intervalIntegrable 0 1)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ (f t : ℂ) - P t) (C := η / 4) (fun t _ ↦ hP t)
    simpa using hle
  let S' : Finset ℤ := S.erase 0
  have hΔ_one : ∀ k : ℤ, k ≠ 0 → ∃ δ > 0, ∀ β : ℝ, |β - α| < δ →
      ‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖ / 2 ≤
        ‖Complex.exp (2 * π * I * (k : ℂ) * (β : ℂ)) - 1‖ := fun k hk0 ↦ by
    have hne := cexp_two_pi_I_mul_ne_one_of_irrational hα hk0
    have hpos : 0 < ‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hcont : Continuous
        (fun β : ℝ ↦ ‖Complex.exp (2 * π * I * (k : ℂ) * (β : ℂ)) - 1‖) := by
      fun_prop
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      (‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖ / 2) (half_pos hpos)
    refine ⟨δ, hδ_pos, fun β hβ ↦ ?_⟩
    have hd := hδ (by simpa [Real.dist_eq] using hβ)
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  have hΔ_finset : ∀ T : Finset ℤ, (∀ k ∈ T, k ≠ 0) →
      ∃ Δ > 0, ∀ k ∈ T, ∀ β : ℝ, |β - α| < Δ →
        ‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖ / 2 ≤
          ‖Complex.exp (2 * π * I * (k : ℂ) * (β : ℂ)) - 1‖ := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨1, zero_lt_one, fun _ hk ↦ absurd hk (Finset.notMem_empty _)⟩
    | insert a s _ ih =>
      intro hne
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hΔ_one a (hne a (Finset.mem_insert_self a s))
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := ih fun k hk ↦ hne k (Finset.mem_insert_of_mem hk)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun k hk β hβ ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hδ₁ β (hβ.trans_le (min_le_left _ _))
      · exact hδ₂ k hks β (hβ.trans_le (min_le_right _ _))
  obtain ⟨Δ, hΔ_pos, hΔ⟩ := hΔ_finset S' fun k hk ↦ (Finset.mem_erase.mp hk).1
  let Msum : ℝ := ∑ k ∈ S',
    4 * ‖c k‖ / ‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖
  have hMsum_nn : 0 ≤ Msum := Finset.sum_nonneg fun k _ ↦ by positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (4 * Msum / η))
  have hN_pos : 0 < N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast (by linarith : (0 : ℝ) < (N : ℝ))
  refine ⟨N, hN_pos, Δ, hΔ_pos, fun β hβ m hm x ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos hm)
  have hm_ge : 4 * Msum / η ≤ (m : ℝ) := by
    have h1 : 4 * Msum / η < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have h2 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hM_div : Msum / (m : ℝ) ≤ η / 4 := by
    rw [div_le_iff₀ hm_pos]
    have hmul := (div_le_iff₀ hη).mp hm_ge
    linarith
  let avgF : ℂ :=
    (((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, f (x + (j : ℝ) * β) : ℝ) : ℂ)
  let avgP : ℂ :=
    (((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range m, P (x + (j : ℝ) * β)
  have havg_fp : ‖avgF - avgP‖ ≤ η / 4 := by
    have hrew : avgF - avgP = (((m : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ j ∈ Finset.range m, ((f (x + (j : ℝ) * β) : ℂ) - P (x + (j : ℝ) * β)) := by
      dsimp only [avgF, avgP]
      push_cast
      rw [Finset.sum_sub_distrib, mul_sub]
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hsum_le : ‖∑ j ∈ Finset.range m,
        ((f (x + (j : ℝ) * β) : ℂ) - P (x + (j : ℝ) * β))‖ ≤ (m : ℝ) * (η / 4) := by
      calc ‖∑ j ∈ Finset.range m, _‖
          ≤ ∑ j ∈ Finset.range m,
              ‖(f (x + (j : ℝ) * β) : ℂ) - P (x + (j : ℝ) * β)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range m, (η / 4) := Finset.sum_le_sum fun j _ ↦ hP _
        _ = (m : ℝ) * (η / 4) := by simp
    calc (m : ℝ)⁻¹ * ‖∑ j ∈ Finset.range m, _‖
        ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (η / 4)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)
      _ = η / 4 := by field_simp [hm_pos.ne']
  have havgP_diff : ‖avgP - (if (0 : ℤ) ∈ S then c 0 else 0)‖ ≤ Msum / (m : ℝ) := by
    have hswap : avgP = ∑ k ∈ S, c k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) *
        ((((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range m,
          Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ))) := by
      dsimp only [avgP, P]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : Complex.exp (2 * π * I * (k : ℂ) * ((x + (j : ℝ) * β : ℝ) : ℂ)) =
          Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) *
            Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    have hsplit : avgP - (if (0 : ℤ) ∈ S then c 0 else 0) =
        ∑ k ∈ S', c k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) *
          ((((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range m,
            Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ))) := by
      rw [hswap]
      by_cases h0 : (0 : ℤ) ∈ S
      · simp only [h0, ↓reduceIte]
        rw [← Finset.add_sum_erase S _ h0]
        have hterm0 : c 0 * Complex.exp (2 * π * I * ((0 : ℤ) : ℂ) * (x : ℂ)) *
            ((((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range m,
              Complex.exp (2 * π * I * ((0 : ℤ) : ℂ) *
                (((j : ℝ) * β : ℝ) : ℂ))) = c 0 := by
          simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have : (((m : ℝ)⁻¹ : ℝ) : ℂ) * (m : ℂ) = 1 := by
            rw [Complex.ofReal_inv, Complex.ofReal_natCast,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (lt_of_lt_of_le hN_pos hm).ne')]
          rw [this, mul_one]
        rw [hterm0, add_sub_cancel_left]
      · simp only [h0, ↓reduceIte, sub_zero, S', Finset.erase_eq_of_notMem h0]
    rw [hsplit]
    calc ‖∑ k ∈ S', _‖
        ≤ ∑ k ∈ S', ‖c k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) *
            ((((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range m,
              Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ S', (4 * ‖c k‖ /
            ‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖) / (m : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          set ω : ℂ := Complex.exp (2 * π * I * (k : ℂ) * (β : ℂ))
          have hω_norm : ‖ω‖ = 1 := by
            have : 2 * (π : ℂ) * I * (k : ℂ) * (β : ℂ) =
                (((2 * π * (k : ℝ) * β : ℝ) : ℂ) * I) := by push_cast; ring
            dsimp only [ω]
            rw [this, Complex.norm_exp_ofReal_mul_I]
          have hα_pos : 0 < ‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (cexp_two_pi_I_mul_ne_one_of_irrational hα hk0))
          have hω_sub_ge :
              ‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖ / 2 ≤ ‖ω - 1‖ :=
            hΔ k hk β hβ
          have hω_sub_pos : 0 < ‖ω - 1‖ := by linarith
          have hω_ne1 : ω - 1 ≠ 0 := norm_pos_iff.mp hω_sub_pos
          have hgeom_eq : (∑ j ∈ Finset.range m,
              Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ))) =
              (ω ^ m - 1) / (ω - 1) := by
            have hpow : ∀ j : ℕ,
                Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ)) = ω ^ j :=
              fun j ↦ by dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
            simp_rw [hpow]
            rw [eq_div_iff hω_ne1, mul_comm]
            exact mul_geom_sum ω m
          have hgeom_le : ‖(ω ^ m - 1) / (ω - 1)‖ ≤
              4 / ‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖ := by
            rw [norm_div]
            have hnum : ‖ω ^ m - 1‖ ≤ 2 := by
              calc ‖ω ^ m - 1‖ ≤ ‖ω ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = 2 := by rw [norm_pow, hω_norm, one_pow, norm_one]; norm_num
            calc ‖ω ^ m - 1‖ / ‖ω - 1‖
                ≤ 2 / (‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖ / 2) :=
                  div_le_div₀ (by norm_num) hnum (half_pos hα_pos) hω_sub_ge
              _ = 4 / ‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖ := by
                  field_simp [hα_pos.ne']; ring
          have hexpx : ‖Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))‖ = 1 := by
            have : 2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ) =
                (((2 * π * (k : ℝ) * x : ℝ) : ℂ) * I) := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hgeom_eq, norm_mul, norm_mul, norm_mul, hexpx, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
          calc ‖c k‖ * ((m : ℝ)⁻¹ * ‖(ω ^ m - 1) / (ω - 1)‖)
              ≤ ‖c k‖ * ((m : ℝ)⁻¹ *
                  (4 / ‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖)) := by
                gcongr
            _ = (4 * ‖c k‖ /
                  ‖Complex.exp (2 * π * I * (k : ℂ) * (α : ℂ)) - 1‖) / (m : ℝ) := by
                rw [div_eq_mul_inv]; ring
      _ = Msum / (m : ℝ) := by dsimp only [Msum]; rw [Finset.sum_div]
  let c0 : ℂ := if (0 : ℤ) ∈ S then c 0 else 0
  have htot : ‖avgF - ((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ)‖ ≤ η := by
    have htri : avgF - ((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) =
        (avgF - avgP) + (avgP - c0) -
          (((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) - c0) := by ring
    rw [htri]
    calc ‖(avgF - avgP) + (avgP - c0) - (((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) - c0)‖
        ≤ ‖(avgF - avgP) + (avgP - c0)‖ +
            ‖((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) - c0‖ :=
          norm_sub_le _ _
      _ ≤ ‖avgF - avgP‖ + ‖avgP - c0‖ +
            ‖((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) - c0‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ η / 4 + Msum / (m : ℝ) + η / 4 := by
          linarith [havg_fp, havgP_diff, hmean_diff]
      _ ≤ η := by linarith [hM_div]
  have hreal_norm : ‖avgF - ((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ)‖ =
      |(m : ℝ)⁻¹ * (∑ j ∈ Finset.range m, f (x + (j : ℝ) * β)) -
        ∫ t in (0 : ℝ)..1, f t| := by
    dsimp only [avgF]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rwa [hreal_norm] at htot

end UniformWeyl

/-! ### 3. Uniform Upper Bound and Rotation Perturbation for Analytic Cocycles -/

section UniformUpperBound

private lemma continuous_qpIterate_pair {A : ℝ → SL2ℂ} (hA : Continuous A) (n : ℕ) :
    Continuous
      (fun p : ℝ × ℝ ↦ (TransferCocycle.qpIterate p.1 A (n : ℤ) p.2 : Mat2ℂ)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, TransferCocycle.qpIterate_zero]
    exact continuous_const
  | succ k ih =>
    have hrew :
        (fun p : ℝ × ℝ ↦
          (TransferCocycle.qpIterate p.1 A ((k + 1 : ℕ) : ℤ) p.2 : Mat2ℂ)) =
        fun p : ℝ × ℝ ↦ (A (p.2 + (k : ℝ) * p.1) : Mat2ℂ) *
          (TransferCocycle.qpIterate p.1 A (k : ℤ) p.2 : Mat2ℂ) := by
      ext p
      rw [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul]
    rw [hrew]
    have hA_mat : Continuous (fun x : ℝ ↦ (A x : Mat2ℂ)) := continuous_subtype_val.comp hA
    exact (hA_mat.comp (continuous_snd.add (continuous_const.mul continuous_fst))).mul ih

private lemma periodic_qpIterate {A : ℝ → SL2ℂ} (hper : Function.Periodic A 1)
    (β : ℝ) (n : ℕ) :
    Function.Periodic (fun x : ℝ ↦ TransferCocycle.qpIterate β A (n : ℤ) x) 1 := by
  induction n with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    dsimp only
    have ihx := ih x
    dsimp only at ihx
    rw [TransferCocycle.qpIterate_succ_natCast, TransferCocycle.qpIterate_succ_natCast, ihx]
    congr 1
    rw [show x + 1 + (k : ℝ) * β = (x + (k : ℝ) * β) + 1 by ring, hper]

private lemma periodic_add_int_real {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (k : ℤ) (x : ℝ) :
    f (x + (k : ℝ)) = f x := by
  simpa only [zsmul_eq_mul, mul_one] using hper.int_mul k x

private lemma norm_qpIterate_le_pow {A : ℝ → SL2ℂ} {M : ℝ}
    (hbound : ∀ x : ℝ, ‖(A x : Mat2ℂ)‖ ≤ Real.exp M) (β : ℝ) (n : ℕ) (x : ℝ) :
    ‖(TransferCocycle.qpIterate β A (n : ℤ) x : Mat2ℂ)‖ ≤ Real.exp ((n : ℝ) * M) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, TransferCocycle.qpIterate_zero, zero_mul, Real.exp_zero]
    rw [Matrix.SpecialLinearGroup.coe_one, ← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one]
  | succ k ih =>
    rw [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul]
    calc ‖(A (x + (k : ℝ) * β) : Mat2ℂ) *
            (TransferCocycle.qpIterate β A (k : ℤ) x : Mat2ℂ)‖
        ≤ ‖(A (x + (k : ℝ) * β) : Mat2ℂ)‖ *
            ‖(TransferCocycle.qpIterate β A (k : ℤ) x : Mat2ℂ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ Real.exp M * Real.exp ((k : ℝ) * M) :=
          mul_le_mul (hbound _) ih (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * M) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma log_norm_qpIterate_block_le (β : ℝ) (A : ℝ → SL2ℂ) (K q : ℕ) (x : ℝ) :
    Real.log ‖(TransferCocycle.qpIterate β A ((q * K : ℕ) : ℤ) x : Mat2ℂ)‖ ≤
      ∑ s ∈ Finset.range q,
        Real.log ‖(TransferCocycle.qpIterate β A (K : ℤ)
          (x + (s : ℝ) * ((K : ℝ) * β)) : Mat2ℂ)‖ := by
  induction q with
  | zero =>
    simp only [zero_mul, Nat.cast_zero, TransferCocycle.qpIterate_zero, Finset.range_zero,
      Finset.sum_empty]
    rw [Matrix.SpecialLinearGroup.coe_one, ← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one,
      Real.log_one]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit : TransferCocycle.qpIterate β A (((m + 1) * K : ℕ) : ℤ) x =
        TransferCocycle.qpIterate β A (K : ℤ) (x + (m : ℝ) * ((K : ℝ) * β)) *
          TransferCocycle.qpIterate β A ((m * K : ℕ) : ℤ) x := by
      have hadd := TransferCocycle.qpIterate_add β A (K : ℤ) ((m * K : ℕ) : ℤ) x
      have hidx : (K : ℤ) + ((m * K : ℕ) : ℤ) = (((m + 1) * K : ℕ) : ℤ) := by
        push_cast; ring
      have harg : x + (((m * K : ℕ) : ℤ) : ℝ) * β = x + (m : ℝ) * ((K : ℝ) * β) := by
        push_cast; ring
      rw [hidx, harg] at hadd
      exact hadd
    rw [hsplit, Matrix.SpecialLinearGroup.coe_mul]
    have h1 : 0 < ‖(TransferCocycle.qpIterate β A (K : ℤ)
        (x + (m : ℝ) * ((K : ℝ) * β)) : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have h2 : 0 < ‖(TransferCocycle.qpIterate β A ((m * K : ℕ) : ℤ) x : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have h12 : 0 < ‖(TransferCocycle.qpIterate β A (K : ℤ)
        (x + (m : ℝ) * ((K : ℝ) * β)) : Mat2ℂ) *
        (TransferCocycle.qpIterate β A ((m * K : ℕ) : ℤ) x : Mat2ℂ)‖ := by
      rw [← Matrix.SpecialLinearGroup.coe_mul]
      exact lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hlog := Real.log_le_log h12 (Matrix.l2_opNorm_mul _ _)
    rw [Real.log_mul h1.ne' h2.ne'] at hlog
    linarith

private lemma upper_bound_from_block {A : ℝ → SL2ℂ} {α β L γ M : ℝ}
    {K M₀ N₁ m : ℕ} {g : ℝ → ℝ → ℝ}
    (hL_nn : 0 ≤ L) (hγ : 0 < γ) (hM_nn : 0 ≤ M)
    (hK_pos : 0 < K) (hM₀_pos : 0 < M₀) (hN₁_pos : 0 < N₁)
    (hMK_le : M₀ * K ≤ m) (hm_ge : N₁ ≤ m)
    (hKM_le : (K : ℝ) * M / (m : ℝ) ≤ γ / 4)
    (hA_bound : ∀ x : ℝ, ‖(A x : Mat2ℂ)‖ ≤ Real.exp M)
    (hg_def : ∀ b x : ℝ, g b x =
      (K : ℝ)⁻¹ * Real.log ‖(TransferCocycle.qpIterate b A (K : ℤ) x : Mat2ℂ)‖)
    (hg_close : ∀ x : ℝ, g β x ≤ g α x + γ / 4)
    (hweyl_q : ∀ q : ℕ, M₀ ≤ q → ∀ x : ℝ,
      (q : ℝ)⁻¹ * (∑ s ∈ Finset.range q, g α (x + (s : ℝ) * ((K : ℝ) * β))) ≤
        L + γ / 2)
    (x : ℝ) :
    (m : ℝ)⁻¹ * Real.log ‖(TransferCocycle.qpIterate β A (m : ℤ) x : Mat2ℂ)‖ ≤
      L + γ := by
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN₁_pos hm_ge)
  set q : ℕ := m / K
  set r : ℕ := m % K
  have hdiv_eq : m = q * K + r := by
    rw [mul_comm]
    exact (Nat.div_add_mod m K).symm
  have hr_lt : r < K := Nat.mod_lt m hK_pos
  have hq_ge : M₀ ≤ q := (Nat.le_div_iff_mul_le hK_pos).mpr hMK_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM₀_pos hq_ge)
  have hsplit : TransferCocycle.qpIterate β A (m : ℤ) x =
      TransferCocycle.qpIterate β A (r : ℤ) (x + ((q * K : ℕ) : ℝ) * β) *
        TransferCocycle.qpIterate β A ((q * K : ℕ) : ℤ) x := by
    have hadd := TransferCocycle.qpIterate_add β A (r : ℤ) ((q * K : ℕ) : ℤ) x
    have hidx : (r : ℤ) + ((q * K : ℕ) : ℤ) = (m : ℤ) := by omega
    rw [hidx] at hadd
    simpa only [Int.cast_natCast] using hadd
  have hnorm_split : Real.log ‖(TransferCocycle.qpIterate β A (m : ℤ) x : Mat2ℂ)‖ ≤
      (r : ℝ) * M +
        Real.log ‖(TransferCocycle.qpIterate β A ((q * K : ℕ) : ℤ) x : Mat2ℂ)‖ := by
    rw [hsplit, Matrix.SpecialLinearGroup.coe_mul]
    have hpos1 : 0 < ‖(TransferCocycle.qpIterate β A (r : ℤ)
        (x + ((q * K : ℕ) : ℝ) * β) : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hpos2 : 0 < ‖(TransferCocycle.qpIterate β A ((q * K : ℕ) : ℤ) x : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hpos12 : 0 < ‖(TransferCocycle.qpIterate β A (r : ℤ)
        (x + ((q * K : ℕ) : ℝ) * β) : Mat2ℂ) *
        (TransferCocycle.qpIterate β A ((q * K : ℕ) : ℤ) x : Mat2ℂ)‖ := by
      rw [← Matrix.SpecialLinearGroup.coe_mul]
      exact lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have h1 := Real.log_le_log hpos12 (Matrix.l2_opNorm_mul _ _)
    rw [Real.log_mul hpos1.ne' hpos2.ne'] at h1
    have hr_le := Real.log_le_log hpos1 (norm_qpIterate_le_pow hA_bound β r _)
    rw [Real.log_exp] at hr_le
    linarith
  have hblock := log_norm_qpIterate_block_le β A K q x
  have hsum_le : ∑ s ∈ Finset.range q,
      Real.log ‖(TransferCocycle.qpIterate β A (K : ℤ)
        (x + (s : ℝ) * ((K : ℝ) * β)) : Mat2ℂ)‖ ≤
      ((q * K : ℕ) : ℝ) * (L + 3 * γ / 4) := by
    have hrew_sum : (∑ s ∈ Finset.range q,
        Real.log ‖(TransferCocycle.qpIterate β A (K : ℤ)
          (x + (s : ℝ) * ((K : ℝ) * β)) : Mat2ℂ)‖) =
        (K : ℝ) * ∑ s ∈ Finset.range q, g β (x + (s : ℝ) * ((K : ℝ) * β)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hg_def]; field_simp [hK_posR.ne']
    rw [hrew_sum]
    have hstep1 : ∑ s ∈ Finset.range q, g β (x + (s : ℝ) * ((K : ℝ) * β)) ≤
        (∑ s ∈ Finset.range q, g α (x + (s : ℝ) * ((K : ℝ) * β))) +
          (q : ℝ) * (γ / 4) := by
      calc ∑ s ∈ Finset.range q, g β (x + (s : ℝ) * ((K : ℝ) * β))
          ≤ ∑ s ∈ Finset.range q, (g α (x + (s : ℝ) * ((K : ℝ) * β)) + γ / 4) :=
            Finset.sum_le_sum fun s _ ↦ hg_close _
        _ = (∑ s ∈ Finset.range q, g α (x + (s : ℝ) * ((K : ℝ) * β))) +
              (q : ℝ) * (γ / 4) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hstep2 : ∑ s ∈ Finset.range q, g α (x + (s : ℝ) * ((K : ℝ) * β)) ≤
        (q : ℝ) * (L + γ / 2) := by
      have hmul := mul_le_mul_of_nonneg_left (hweyl_q q hq_ge x) hq_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at hmul
      exact hmul
    have hstep3 : ∑ s ∈ Finset.range q, g β (x + (s : ℝ) * ((K : ℝ) * β)) ≤
        (q : ℝ) * (L + 3 * γ / 4) := by linarith
    calc (K : ℝ) * ∑ s ∈ Finset.range q, g β (x + (s : ℝ) * ((K : ℝ) * β))
        ≤ (K : ℝ) * ((q : ℝ) * (L + 3 * γ / 4)) :=
          mul_le_mul_of_nonneg_left hstep3 hK_posR.le
      _ = ((q * K : ℕ) : ℝ) * (L + 3 * γ / 4) := by push_cast; ring
  have hqK_le : ((q * K : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : q * K ≤ m)
  have hr_le_K : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast hr_lt.le
  have htot : Real.log ‖(TransferCocycle.qpIterate β A (m : ℤ) x : Mat2ℂ)‖ ≤
      (K : ℝ) * M + (m : ℝ) * (L + 3 * γ / 4) := by
    have hrm : (r : ℝ) * M ≤ (K : ℝ) * M := mul_le_mul_of_nonneg_right hr_le_K hM_nn
    have hqKm : ((q * K : ℕ) : ℝ) * (L + 3 * γ / 4) ≤ (m : ℝ) * (L + 3 * γ / 4) :=
      mul_le_mul_of_nonneg_right hqK_le (by linarith)
    linarith [hnorm_split, hblock, hsum_le]
  calc (m : ℝ)⁻¹ * Real.log ‖(TransferCocycle.qpIterate β A (m : ℤ) x : Mat2ℂ)‖
      ≤ (m : ℝ)⁻¹ * ((K : ℝ) * M + (m : ℝ) * (L + 3 * γ / 4)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hm_pos.le)
    _ = (K : ℝ) * M / (m : ℝ) + (L + 3 * γ / 4) := by field_simp [hm_pos.ne']
    _ ≤ L + γ := by linarith

private lemma exists_periodic_cocycle_bound {A : ℝ → SL2ℂ} (hA : Continuous A)
    (hper : Function.Periodic A 1) :
    ∃ M ≥ (1 : ℝ), ∀ x : ℝ, ‖(A x : Mat2ℂ)‖ ≤ Real.exp M := by
  have hnorm_cont : Continuous (fun x : ℝ ↦ ‖(A x : Mat2ℂ)‖) :=
    continuous_norm.comp (continuous_subtype_val.comp hA)
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hnorm_cont.continuousOn
  refine ⟨max 1 (Real.log (max 1 B)), le_max_left _ _, fun x ↦ ?_⟩
  have hfx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hper_n : ‖(A x : Mat2ℂ)‖ = ‖(A (Int.fract x) : Mat2ℂ)‖ := by
    have hfl := Int.floor_add_fract x
    have hx : x = Int.fract x + (⌊x⌋ : ℝ) := by linarith
    have hper_int := hper.int_mul ⌊x⌋ (Int.fract x)
    simp only [mul_one] at hper_int
    conv_lhs => rw [hx, hper_int]
  rw [hper_n]
  have hleB : ‖(A (Int.fract x) : Mat2ℂ)‖ ≤ B := by
    have := hB (Int.fract x) hfx
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
  calc ‖(A (Int.fract x) : Mat2ℂ)‖ ≤ max 1 B := hleB.trans (le_max_right _ _)
    _ = Real.exp (Real.log (max 1 B)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (max 1 (Real.log (max 1 B))) := Real.exp_le_exp.mpr (le_max_right _ _)

private lemma exists_rot_close_periodic {g : ℝ → ℝ → ℝ} (α : ℝ)
    (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hg_per : ∀ β : ℝ, Function.Periodic (g β) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ > 0, ∀ β : ℝ, |β - α| < Δ → ∀ x : ℝ, g β x ≤ g α x + ε := by
  have hcomp : IsCompact (Icc (α - 1) (α + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hunif := hcomp.uniformContinuousOn_of_continuous hg_cont.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀_pos, fun β hβ x ↦ ?_⟩
  have hfx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hx_eq : ∀ b : ℝ, g b x = g b (Int.fract x) := fun b ↦ by
    have hfl := Int.floor_add_fract x
    have hx : x = Int.fract x + (⌊x⌋ : ℝ) := by linarith
    conv_lhs => rw [hx, periodic_add_int_real (hg_per b)]
  rw [hx_eq β, hx_eq α]
  have hβ_mem : (β, Int.fract x) ∈ Icc (α - 1) (α + 1) ×ˢ Icc (0 : ℝ) 1 := by
    refine ⟨⟨?_, ?_⟩, hfx⟩
    · linarith [(abs_lt.mp (hβ.trans_le (min_le_left _ _))).1]
    · linarith [(abs_lt.mp (hβ.trans_le (min_le_left _ _))).2]
  have hα_mem : (α, Int.fract x) ∈ Icc (α - 1) (α + 1) ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, hfx⟩
  have hdist_p : dist (β, Int.fract x) (α, Int.fract x) < δ₀ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
    exact hβ.trans_le (min_le_right _ _)
  have hgd := hδ₀ (β, Int.fract x) hβ_mem (α, Int.fract x) hα_mem hdist_p
  rw [Real.dist_eq, abs_lt] at hgd
  linarith [hgd.2]

/-- Uniform subadditive upper bound (Furman / Avila): for an irrational rotation `α`,
continuous `1`-periodic cocycle `A : ℝ → SL2ℂ`, and tolerance `γ > 0`, cocycle norms for all
rotations `β` sufficiently close to `α` are uniformly bounded above by
`exp(m (L(α, A) + γ))` for large `m`, and by `C₁ exp(r (L(α, A) + γ))` for all `r : ℕ`. -/
theorem uniform_upper_bound_cocycle {α : ℝ} (hα : Irrational α)
    {A : ℝ → SL2ℂ} (hA : Continuous A) (hper : Function.Periodic A 1)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∃ Δ₁ > 0, ∃ C₁ ≥ (1 : ℝ),
      (∀ β : ℝ, |β - α| < Δ₁ → ∀ m : ℕ, N₁ ≤ m → ∀ x : ℝ,
        (m : ℝ)⁻¹ * Real.log ‖(TransferCocycle.qpIterate β A (m : ℤ) x : Mat2ℂ)‖ ≤
          TransferCocycle.qpLyapunov α A + γ) ∧
      (∀ β : ℝ, |β - α| < Δ₁ → ∀ r : ℕ, ∀ x : ℝ,
        ‖(TransferCocycle.qpIterate β A (r : ℤ) x : Mat2ℂ)‖ ≤
          C₁ * Real.exp ((r : ℝ) * (TransferCocycle.qpLyapunov α A + γ))) := by
  have hL_nn : 0 ≤ TransferCocycle.qpLyapunov α A := TransferCocycle.qpLyapunov_nonneg α A
  obtain ⟨M, hM_ge1, hA_bound⟩ := exists_periodic_cocycle_bound hA hper
  have htend := TransferCocycle.tendsto_qpLyapunov α hA hper
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp htend) (γ / 4) (by linarith)
  set K : ℕ := max 1 K₀
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let g : ℝ → ℝ → ℝ := fun β x ↦
    (K : ℝ)⁻¹ * Real.log ‖(TransferCocycle.qpIterate β A (K : ℤ) x : Mat2ℂ)‖
  have hK_avg : (∫ t in (0 : ℝ)..1, g α t) ≤
      TransferCocycle.qpLyapunov α A + γ / 4 := by
    have hrew : (∫ t in (0 : ℝ)..1, g α t) =
        (∫ t in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate α A (K : ℤ) t : Mat2ℂ)‖) / (K : ℝ) := by
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul, ← div_eq_inv_mul]
    rw [hrew]
    have hdist := hK₀ K (le_max_right _ _)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.2]
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) := by
    dsimp only [g]
    refine continuous_const.mul
      (Continuous.log (continuous_norm.comp (continuous_qpIterate_pair hA K)) fun p ↦ ?_)
    exact (lt_of_lt_of_le zero_lt_one
      (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)).ne'
  have hg_per : ∀ β : ℝ, Function.Periodic (g β) 1 := fun β x ↦ by
    have hpx := periodic_qpIterate hper β K x
    dsimp only at hpx
    dsimp only [g]
    rw [hpx]
  obtain ⟨Δ₀, hΔ₀_pos, hg_close⟩ :=
    exists_rot_close_periodic α hg_cont hg_per (by linarith : 0 < γ / 4)
  have hKα_irr : Irrational ((K : ℝ) * α) := by
    have hK_ne : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    simpa only [Rat.cast_natCast] using hα.ratCast_mul hK_ne
  have hgα_cont : Continuous (g α) :=
    continuous_const.mul (TransferCocycle.continuous_log_norm_qpIterate α hA K)
  obtain ⟨M₀, hM₀_pos, Δ₂, hΔ₂_pos, hweyl⟩ :=
    uniform_weyl_ergodic_avg hKα_irr hgα_cont (hg_per α) (by linarith : 0 < γ / 4)
  set Δ₁ : ℝ := min Δ₀ (Δ₂ / (K : ℝ))
  have hΔ₁_pos : 0 < Δ₁ := lt_min hΔ₀_pos (div_pos hΔ₂_pos hK_posR)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * (K : ℝ) * M / γ)
  set N₁ : ℕ := max (M₀ * K) (max 1 N₂)
  have hN₁_pos : 0 < N₁ :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 N₂).trans (le_max_right _ _))
  have hupper : ∀ β : ℝ, |β - α| < Δ₁ → ∀ m : ℕ, N₁ ≤ m → ∀ x : ℝ,
      (m : ℝ)⁻¹ * Real.log ‖(TransferCocycle.qpIterate β A (m : ℤ) x : Mat2ℂ)‖ ≤
        TransferCocycle.qpLyapunov α A + γ := fun β hβ m hm x ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN₁_pos hm)
    have hKβ : |(K : ℝ) * β - (K : ℝ) * α| < Δ₂ := by
      rw [← mul_sub, abs_mul, abs_of_pos hK_posR]
      exact (lt_div_iff₀' hK_posR).mp (hβ.trans_le (min_le_right _ _))
    have hKM_le : (K : ℝ) * M / (m : ℝ) ≤ γ / 4 := by
      have hm_gt : 4 * (K : ℝ) * M / γ < (m : ℝ) :=
        hN₂.trans_le (by exact_mod_cast ((le_max_right 1 N₂).trans (le_max_right _ _)).trans hm)
      rw [div_le_iff₀ hm_pos]
      have hmul := (div_lt_iff₀ hγ).mp hm_gt
      linarith
    exact upper_bound_from_block hL_nn hγ (by linarith) hK_pos hM₀_pos hN₁_pos
      ((le_max_left _ _).trans hm) hm hKM_le hA_bound (fun _ _ ↦ rfl)
      (hg_close β (hβ.trans_le (min_le_left _ _)))
      (fun q hq y ↦ by
        have hq' := (abs_le.mp (hweyl ((K : ℝ) * β) hKβ q hq y)).2
        linarith [hK_avg, hq']) x
  have hbound_all : ∀ β : ℝ, |β - α| < Δ₁ → ∀ r : ℕ, ∀ x : ℝ,
      ‖(TransferCocycle.qpIterate β A (r : ℤ) x : Mat2ℂ)‖ ≤
        Real.exp ((N₁ : ℝ) * M) *
          Real.exp ((r : ℝ) * (TransferCocycle.qpLyapunov α A + γ)) := fun β hβ r x ↦ by
    have hM_nn : 0 ≤ M := by linarith
    have he1 : (1 : ℝ) ≤ Real.exp ((N₁ : ℝ) * M) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg N₁) hM_nn)
    by_cases hr : N₁ ≤ r
    · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN₁_pos hr)
      have hlog_le : Real.log ‖(TransferCocycle.qpIterate β A (r : ℤ) x : Mat2ℂ)‖ ≤
          (r : ℝ) * (TransferCocycle.qpLyapunov α A + γ) := by
        have h1 := hupper β hβ r hr x
        have hmul := mul_le_mul_of_nonneg_left h1 hr_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
      have hpos : 0 < ‖(TransferCocycle.qpIterate β A (r : ℤ) x : Mat2ℂ)‖ :=
        lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
      have hle := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log hpos] at hle
      exact hle.trans (le_mul_of_one_le_left (Real.exp_pos _).le he1)
    · have hr_lt : r < N₁ := by omega
      have h1 := norm_qpIterate_le_pow hA_bound β r x
      have h2 : Real.exp ((r : ℝ) * M) ≤ Real.exp ((N₁ : ℝ) * M) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hr_lt.le) hM_nn)
      have h3 : (1 : ℝ) ≤ Real.exp ((r : ℝ) * (TransferCocycle.qpLyapunov α A + γ)) :=
        Real.one_le_exp (mul_nonneg (Nat.cast_nonneg r) (add_nonneg hL_nn hγ.le))
      exact (h1.trans h2).trans (le_mul_of_one_le_right (Real.exp_pos _).le h3)
  exact ⟨N₁, hN₁_pos, Δ₁, hΔ₁_pos, Real.exp ((N₁ : ℝ) * M),
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg N₁) (by linarith)), hupper, hbound_all⟩

end UniformUpperBound

/-! ### 4. Strip Bounds, Imaginary Shifts, and Rotation-Perturbation Estimates -/

section StripBoundAndLipschitz

/-- Vertical shift of an analytic cocycle: `z ↦ A (z + i y)`. -/
@[expose] def shiftCocycle (A : ℂ → SL2ℂ) (y : ℝ) : ℂ → SL2ℂ :=
  fun z ↦ A (z + (y : ℂ) * I)

/-- Restricting the strip width preserves analyticity of a cocycle. -/
theorem isAnalyticCocycle_mono {δ₁ δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₀) (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) :
    TransferCocycle.IsAnalyticCocycle δ₁ A := by
  have hsub : TransferCocycle.horizontalStrip δ₁ ⊆ TransferCocycle.horizontalStrip δ₀ :=
    fun z hz ↦ by
      rw [TransferCocycle.mem_horizontalStrip] at hz ⊢
      linarith
  exact TransferCocycle.isAnalyticCocycle_iff.mpr
    ⟨hδ₁, (TransferCocycle.isAnalyticCocycle_iff.mp hA).2.1.mono hsub,
      fun z hz ↦ (TransferCocycle.isAnalyticCocycle_iff.mp hA).2.2 z (hsub hz)⟩

/-- Vertical shift of an analytic cocycle on a sub-strip remains an analytic cocycle. -/
theorem isAnalyticCocycle_shiftCocycle {δ₀ δ₁ R : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (hR : 0 < R) (hsum : δ₁ + 2 * R ≤ δ₀)
    {y : ℝ} (hy : y ∈ Ioo (-δ₁) δ₁) :
    TransferCocycle.IsAnalyticCocycle (2 * R) (shiftCocycle A y) := by
  have hmap : MapsTo (fun z : ℂ ↦ z + (y : ℂ) * I)
      (TransferCocycle.horizontalStrip (2 * R)) (TransferCocycle.horizontalStrip δ₀) := by
    intro z hz
    rw [TransferCocycle.mem_horizontalStrip] at hz ⊢
    have him : (z + (y : ℂ) * I).im = z.im + y := by simp
    rw [him]
    have hy_abs : |y| < δ₁ := abs_lt.mpr hy
    linarith [abs_add_le z.im y]
  have hA' := TransferCocycle.isAnalyticCocycle_iff.mp hA
  refine TransferCocycle.isAnalyticCocycle_iff.mpr ⟨by positivity, ?_, ?_⟩
  · exact hA'.2.1.comp (differentiable_id.add (differentiable_const _)).differentiableOn hmap
  · intro z hz
    dsimp only [shiftCocycle]
    rw [show z + 1 + (y : ℂ) * I = (z + (y : ℂ) * I) + 1 by ring]
    exact hA'.2.2 _ (hmap hz)

/-- Complex iterates of `shiftCocycle A y` match complex iterates of `A` along `x + i y`. -/
theorem complexIterate_shiftCocycle (β : ℝ) (A : ℂ → SL2ℂ) (y : ℝ) (n : ℕ) (z : ℂ) :
    TransferCocycle.complexIterate β (shiftCocycle A y) n z =
      TransferCocycle.complexIterate β A n (z + (y : ℂ) * I) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [TransferCocycle.complexIterate_succ, TransferCocycle.complexIterate_succ, ih]
    congr 1
    dsimp only [shiftCocycle]
    congr 1; ring

private lemma periodic_int_strip {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (k : ℤ)
    {z : ℂ} (hz : z ∈ TransferCocycle.horizontalStrip δ₀) :
    A (z + (k : ℂ)) = A z := by
  have hper := (TransferCocycle.isAnalyticCocycle_iff.mp hA).2.2
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hzn : z + ((n : ℤ) : ℂ) ∈ TransferCocycle.horizontalStrip δ₀ := by
      rw [TransferCocycle.mem_horizontalStrip] at hz ⊢; simpa using hz
    rw [show z + ((n + 1 : ℤ) : ℂ) = (z + ((n : ℤ) : ℂ)) + 1 by push_cast; ring,
      hper _ hzn, ih]
  | pred n ih =>
    have hzn : z + ((-n - 1 : ℤ) : ℂ) ∈ TransferCocycle.horizontalStrip δ₀ := by
      rw [TransferCocycle.mem_horizontalStrip] at hz ⊢; simpa using hz
    have hstep := hper _ hzn
    rw [show z + ((-n - 1 : ℤ) : ℂ) + 1 = z + ((-n : ℤ) : ℂ) by push_cast; ring] at hstep
    rw [← hstep, ih]

private lemma l2_opNorm_le_two_mul_entry_bound {M : Mat2ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j : Fin 2, ‖M i j‖ ≤ C) : ‖M‖ ≤ 2 * C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
  have hrow : ∀ i : Fin 2,
      ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M x) i‖ ^ 2 ≤
        2 * C ^ 2 * ‖x‖ ^ 2 := fun i ↦ by
    have hsum : ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M x) i‖ ≤
        C * (‖x 0‖ + ‖x 1‖) := by
      rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
      calc ‖M i 0 * x 0 + M i 1 * x 1‖
          ≤ ‖M i 0 * x 0‖ + ‖M i 1 * x 1‖ := norm_add_le _ _
        _ = ‖M i 0‖ * ‖x 0‖ + ‖M i 1‖ * ‖x 1‖ := by rw [norm_mul, norm_mul]
        _ ≤ C * ‖x 0‖ + C * ‖x 1‖ := add_le_add
            (mul_le_mul_of_nonneg_right (h i 0) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (h i 1) (norm_nonneg _))
        _ = C * (‖x 0‖ + ‖x 1‖) := by ring
    have hnorm_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M x) i),
      sq_nonneg (‖x 0‖ - ‖x 1‖)]
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin 2, ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M x) i‖ ^ 2 ≤
      (2 * C * ‖x‖) ^ 2 := by
    rw [Fin.sum_univ_two]
    linarith [hrow 0, hrow 1]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma scalar_strip_bound_and_lip {δ₀ δ₁ : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (TransferCocycle.horizontalStrip δ₀))
    (hper : ∀ k : ℤ, ∀ z ∈ TransferCocycle.horizontalStrip δ₀, f (z + (k : ℂ)) = f z)
    (hδ₁_lt : δ₁ < δ₀) :
    ∃ B₀ ≥ (0 : ℝ), ∃ B₁ ≥ (0 : ℝ),
      (∀ z ∈ TransferCocycle.horizontalStrip δ₁, ‖f z‖ ≤ B₀) ∧
      (∀ y ∈ Ioo (-δ₁) δ₁, ∀ x₁ x₂ : ℝ,
        ‖f ((x₁ : ℂ) + (y : ℂ) * I) - f ((x₂ : ℂ) + (y : ℂ) * I)‖ ≤
          B₁ * |x₁ - x₂|) := by
  have hopen : IsOpen (TransferCocycle.horizontalStrip δ₀) := by
    change IsOpen {z : ℂ | |z.im| < δ₀}
    exact isOpen_lt Complex.continuous_im.abs continuous_const
  have hf_deriv_cont : ContinuousOn (deriv f) (TransferCocycle.horizontalStrip δ₀) :=
    (hf.deriv hopen).continuousOn
  let rect : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (-δ₁) δ₁)
  have hrect_comp : IsCompact rect :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -δ₁) (b := δ₁))).image (by fun_prop)
  have hrect_sub : rect ⊆ TransferCocycle.horizontalStrip δ₀ := by
    rintro z ⟨⟨x, y⟩, ⟨_, hy⟩, rfl⟩
    rw [TransferCocycle.mem_horizontalStrip]
    have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [him]
    exact lt_of_le_of_lt (abs_le.mpr hy) hδ₁_lt
  obtain ⟨B₀', hB₀'⟩ := hrect_comp.exists_bound_of_continuousOn
    (hf.continuousOn.norm.mono hrect_sub)
  obtain ⟨B₁', hB₁'⟩ := hrect_comp.exists_bound_of_continuousOn
    (hf_deriv_cont.norm.mono hrect_sub)
  set B₀ : ℝ := max 0 B₀'
  set B₁ : ℝ := max 0 B₁'
  have hshift_rect : ∀ z ∈ TransferCocycle.horizontalStrip δ₁,
      ∃ w ∈ rect, z = w + (⌊z.re⌋ : ℂ) := fun z hz ↦ by
    rw [TransferCocycle.mem_horizontalStrip] at hz
    refine ⟨((Int.fract z.re : ℝ) : ℂ) + (z.im : ℂ) * I,
      ⟨(Int.fract z.re, z.im), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        abs_le.mp hz.le⟩, rfl⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero, Complex.intCast_re]
      linarith [Int.floor_add_fract z.re]
    · simp
  have hnorm_bound : ∀ z ∈ TransferCocycle.horizontalStrip δ₁, ‖f z‖ ≤ B₀ :=
    fun z hz ↦ by
    obtain ⟨w, hw_rect, hz_eq⟩ := hshift_rect z hz
    rw [hz_eq, hper ⌊z.re⌋ w (hrect_sub hw_rect)]
    have hle := hB₀' w hw_rect
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_right _ _)
  have hderiv_bound : ∀ z ∈ TransferCocycle.horizontalStrip δ₁, ‖deriv f z‖ ≤ B₁ :=
    fun z hz ↦ by
    obtain ⟨w, hw_rect, hz_eq⟩ := hshift_rect z hz
    have hw_strip : w ∈ TransferCocycle.horizontalStrip δ₀ := hrect_sub hw_rect
    have hz_strip : z ∈ TransferCocycle.horizontalStrip δ₀ := by
      rw [TransferCocycle.mem_horizontalStrip] at hz ⊢; linarith
    have hderiv_eq : deriv f w = deriv f z := by
      have hhd_z : HasDerivAt f (deriv f z) z :=
        (hf.differentiableAt (hopen.mem_nhds hz_strip)).hasDerivAt
      have hhd_comp : HasDerivAt (fun u : ℂ ↦ f (u + (⌊z.re⌋ : ℂ))) (deriv f z) w := by
        have h1 : HasDerivAt (fun u : ℂ ↦ u + (⌊z.re⌋ : ℂ)) 1 w :=
          (hasDerivAt_id w).add_const _
        have hhd_w : HasDerivAt f (deriv f z) (w + (⌊z.re⌋ : ℂ)) := by rwa [← hz_eq]
        have hfd := hhd_w.hasFDerivAt.comp_hasDerivAt w h1
        change HasDerivAt (fun u : ℂ ↦ f (u + (⌊z.re⌋ : ℂ))) _ w at hfd
        simpa using hfd
      have hev : (fun u : ℂ ↦ f (u + (⌊z.re⌋ : ℂ))) =ᶠ[𝓝 w] f := by
        filter_upwards [hopen.mem_nhds hw_strip] with u hu
        exact hper ⌊z.re⌋ u hu
      exact (hhd_comp.congr_of_eventuallyEq hev.symm).deriv
    rw [← hderiv_eq]
    have hle := hB₁' w hw_rect
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_right _ _)
  refine ⟨B₀, le_max_left _ _, B₁, le_max_left _ _, hnorm_bound, fun y hy x₁ x₂ ↦ ?_⟩
  let g : ℝ → ℂ := fun t ↦ f ((t : ℂ) + (y : ℂ) * I)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (deriv f ((t : ℂ) + (y : ℂ) * I)) t := fun t ↦ by
    have hz₁ : (t : ℂ) + (y : ℂ) * I ∈ TransferCocycle.horizontalStrip δ₁ := by
      rw [TransferCocycle.mem_horizontalStrip]; simpa using abs_lt.mpr hy
    have hz₀ : (t : ℂ) + (y : ℂ) * I ∈ TransferCocycle.horizontalStrip δ₀ := by
      rw [TransferCocycle.mem_horizontalStrip] at hz₁ ⊢; linarith
    have hf_at : HasDerivAt f (deriv f ((t : ℂ) + (y : ℂ) * I)) ((t : ℂ) + (y : ℂ) * I) :=
      (hf.differentiableAt (hopen.mem_nhds hz₀)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * I) (1 : ℂ) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * I)
    have hfd := (hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    change HasDerivAt g _ t at hfd
    simpa using hfd
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t ↦ deriv f ((t : ℂ) + (y : ℂ) * I)) (s := univ) (C := B₁)
    (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
    (fun t _ ↦ hderiv_bound _ (by
      rw [TransferCocycle.mem_horizontalStrip]; simpa using abs_lt.mpr hy))
    convex_univ (mem_univ x₂) (mem_univ x₁)
  simpa only [g, Real.norm_eq_abs] using hle

/-- Every analytic cocycle on `S_{δ₀}` admits a uniform norm bound `exp M` (`M ≥ 1`)
and a uniform horizontal Lipschitz constant `C_Lip > 0` on every narrower strip `S_{δ₁}`. -/
theorem cocycle_uniform_strip_bound {δ₀ δ₁ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (_hδ₁_pos : 0 < δ₁)
    (hδ₁_lt : δ₁ < δ₀) :
    ∃ M ≥ (1 : ℝ), ∃ C_Lip > 0,
      (∀ z ∈ TransferCocycle.horizontalStrip δ₁, ‖(A z : Mat2ℂ)‖ ≤ Real.exp M) ∧
      (∀ y ∈ Ioo (-δ₁) δ₁, ∀ x₁ x₂ : ℝ,
        ‖(A ((x₁ : ℂ) + (y : ℂ) * I) : Mat2ℂ) -
            (A ((x₂ : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖ ≤
          C_Lip * |x₁ - x₂|) := by
  have hA' := TransferCocycle.isAnalyticCocycle_iff.mp hA
  have hentry : ∀ i j : Fin 2,
      ∃ B₀ ≥ (0 : ℝ), ∃ B₁ ≥ (0 : ℝ),
        (∀ z ∈ TransferCocycle.horizontalStrip δ₁, ‖(A z : Mat2ℂ) i j‖ ≤ B₀) ∧
        (∀ y ∈ Ioo (-δ₁) δ₁, ∀ x₁ x₂ : ℝ,
          ‖(A ((x₁ : ℂ) + (y : ℂ) * I) : Mat2ℂ) i j -
              (A ((x₂ : ℂ) + (y : ℂ) * I) : Mat2ℂ) i j‖ ≤ B₁ * |x₁ - x₂|) :=
    fun i j ↦ scalar_strip_bound_and_lip
      (TransferCocycle.differentiableOn_matrix_entry hA'.2.1 i j)
      (fun k z hz ↦ by
        exact congrFun (congrFun (congrArg Subtype.val (periodic_int_strip hA k hz)) i) j)
      hδ₁_lt
  obtain ⟨B₀00, hB₀00_nn, B₁00, hB₁00_nn, h00_n, h00_l⟩ := hentry 0 0
  obtain ⟨B₀01, hB₀01_nn, B₁01, hB₁01_nn, h01_n, h01_l⟩ := hentry 0 1
  obtain ⟨B₀10, hB₀10_nn, B₁10, hB₁10_nn, h10_n, h10_l⟩ := hentry 1 0
  obtain ⟨B₀11, hB₀11_nn, B₁11, hB₁11_nn, h11_n, h11_l⟩ := hentry 1 1
  set B₀ : ℝ := max (max B₀00 B₀01) (max B₀10 B₀11)
  set B₁ : ℝ := max (max B₁00 B₁01) (max B₁10 B₁11)
  have hB₀_nn : 0 ≤ B₀ :=
    hB₀00_nn.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB₁_nn : 0 ≤ B₁ :=
    hB₁00_nn.trans ((le_max_left _ _).trans (le_max_left _ _))
  set M : ℝ := max 1 (Real.log (max 1 (2 * B₀)))
  set C_Lip : ℝ := max 1 (2 * B₁)
  refine ⟨M, le_max_left _ _, C_Lip, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · intro z hz
    have hent : ∀ i j : Fin 2, ‖(A z : Mat2ℂ) i j‖ ≤ B₀ := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact (h00_n z hz).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (h01_n z hz).trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact (h10_n z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (h11_n z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc ‖(A z : Mat2ℂ)‖ ≤ 2 * B₀ := l2_opNorm_le_two_mul_entry_bound hB₀_nn hent
      _ ≤ max 1 (2 * B₀) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (2 * B₀))) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp M := Real.exp_le_exp.mpr (le_max_right _ _)
  · intro y hy x₁ x₂
    have hent : ∀ i j : Fin 2,
        ‖((A ((x₁ : ℂ) + (y : ℂ) * I) : Mat2ℂ) -
            (A ((x₂ : ℂ) + (y : ℂ) * I) : Mat2ℂ)) i j‖ ≤
          B₁ * |x₁ - x₂| := fun i j ↦ by
      rw [Matrix.sub_apply]
      fin_cases i <;> fin_cases j
      · exact (h00_l y hy x₁ x₂).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (abs_nonneg _))
      · exact (h01_l y hy x₁ x₂).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (abs_nonneg _))
      · exact (h10_l y hy x₁ x₂).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _))
      · exact (h11_l y hy x₁ x₂).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))
    calc ‖(A ((x₁ : ℂ) + (y : ℂ) * I) : Mat2ℂ) -
            (A ((x₂ : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖
        ≤ 2 * (B₁ * |x₁ - x₂|) :=
          l2_opNorm_le_two_mul_entry_bound (mul_nonneg hB₁_nn (abs_nonneg _)) hent
      _ = (2 * B₁) * |x₁ - x₂| := by ring
      _ ≤ C_Lip * |x₁ - x₂| :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- Telescoping rotation-perturbation bound for Lipschitz `SL(2, ℂ)` cocycles: if `B` is
`C_Lip`-Lipschitz and both `α`- and `β`-iterates satisfy `‖B_r‖ ≤ C exp(r μ)` (`μ ≥ 0`),
then `‖B_m(β, x) - B_m(α, x)‖ ≤ m² C² C_Lip exp(m μ) |β - α|`. -/
theorem cocycle_lipschitz_in_rot {B : ℝ → SL2ℂ} {α β C μ C_Lip : ℝ}
    (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hLip_nn : 0 ≤ C_Lip)
    (hLip : ∀ x₁ x₂ : ℝ,
      ‖(B x₁ : Mat2ℂ) - (B x₂ : Mat2ℂ)‖ ≤ C_Lip * |x₁ - x₂|)
    (hbound_α : ∀ r : ℕ, ∀ x : ℝ,
      ‖(TransferCocycle.qpIterate α B (r : ℤ) x : Mat2ℂ)‖ ≤
        C * Real.exp ((r : ℝ) * μ))
    (hbound_β : ∀ r : ℕ, ∀ x : ℝ,
      ‖(TransferCocycle.qpIterate β B (r : ℤ) x : Mat2ℂ)‖ ≤
        C * Real.exp ((r : ℝ) * μ))
    (m : ℕ) (x : ℝ) :
    ‖(TransferCocycle.qpIterate β B (m : ℤ) x : Mat2ℂ) -
        (TransferCocycle.qpIterate α B (m : ℤ) x : Mat2ℂ)‖ ≤
      (m : ℝ) ^ 2 * C ^ 2 * C_Lip * Real.exp ((m : ℝ) * μ) * |β - α| := by
  have htele : ∀ n : ℕ,
      (TransferCocycle.qpIterate β B (n : ℤ) x : Mat2ℂ) -
        (TransferCocycle.qpIterate α B (n : ℤ) x : Mat2ℂ) =
      ∑ k ∈ Finset.range n,
        (TransferCocycle.qpIterate α B ((n - 1 - k : ℕ) : ℤ) (x + ((k + 1 : ℕ) : ℝ) * α) :
          Mat2ℂ) *
        ((B (x + (k : ℝ) * β) : Mat2ℂ) - (B (x + (k : ℝ) * α) : Mat2ℂ)) *
        (TransferCocycle.qpIterate β B (k : ℤ) x : Mat2ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ r ih =>
      rw [TransferCocycle.qpIterate_succ_natCast, TransferCocycle.qpIterate_succ_natCast,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Finset.sum_range_succ]
      have hdecomp :
          (B (x + (r : ℝ) * β) : Mat2ℂ) *
              (TransferCocycle.qpIterate β B (r : ℤ) x : Mat2ℂ) -
          (B (x + (r : ℝ) * α) : Mat2ℂ) *
              (TransferCocycle.qpIterate α B (r : ℤ) x : Mat2ℂ) =
          ((B (x + (r : ℝ) * β) : Mat2ℂ) - (B (x + (r : ℝ) * α) : Mat2ℂ)) *
            (TransferCocycle.qpIterate β B (r : ℤ) x : Mat2ℂ) +
          (B (x + (r : ℝ) * α) : Mat2ℂ) *
            ((TransferCocycle.qpIterate β B (r : ℤ) x : Mat2ℂ) -
              (TransferCocycle.qpIterate α B (r : ℤ) x : Mat2ℂ)) := by
        noncomm_ring
      rw [hdecomp, ih, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkr : k < r := Finset.mem_range.mp hk
        have hidx : r + 1 - 1 - k = (r - 1 - k) + 1 := by omega
        rw [hidx, TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul]
        have harg : x + ((k + 1 : ℕ) : ℝ) * α + ((r - 1 - k : ℕ) : ℝ) * α =
            x + (r : ℝ) * α := by
          have : (k + 1 : ℕ) + (r - 1 - k) = r := by omega
          have hR : ((k + 1 : ℕ) : ℝ) + ((r - 1 - k : ℕ) : ℝ) = (r : ℝ) := by
            exact_mod_cast this
          linear_combination α * hR
        rw [harg]
        noncomm_ring
      · have h0 : r + 1 - 1 - r = 0 := by omega
        rw [h0, Nat.cast_zero, TransferCocycle.qpIterate_zero, Matrix.SpecialLinearGroup.coe_one,
          one_mul]
  rw [htele m]
  calc ‖∑ k ∈ Finset.range m, _‖
      ≤ ∑ k ∈ Finset.range m,
          ‖(TransferCocycle.qpIterate α B ((m - 1 - k : ℕ) : ℤ)
                (x + ((k + 1 : ℕ) : ℝ) * α) : Mat2ℂ) *
            ((B (x + (k : ℝ) * β) : Mat2ℂ) - (B (x + (k : ℝ) * α) : Mat2ℂ)) *
            (TransferCocycle.qpIterate β B (k : ℤ) x : Mat2ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range m,
          ((m : ℝ) * C ^ 2 * C_Lip * Real.exp ((m : ℝ) * μ) * |β - α|) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hmul1 := Matrix.l2_opNorm_mul
          ((TransferCocycle.qpIterate α B ((m - 1 - k : ℕ) : ℤ)
                (x + ((k + 1 : ℕ) : ℝ) * α) : Mat2ℂ) *
            ((B (x + (k : ℝ) * β) : Mat2ℂ) - (B (x + (k : ℝ) * α) : Mat2ℂ)))
          (TransferCocycle.qpIterate β B (k : ℤ) x : Mat2ℂ)
        have hmul2 := Matrix.l2_opNorm_mul
          (TransferCocycle.qpIterate α B ((m - 1 - k : ℕ) : ℤ)
            (x + ((k + 1 : ℕ) : ℝ) * α) : Mat2ℂ)
          ((B (x + (k : ℝ) * β) : Mat2ℂ) - (B (x + (k : ℝ) * α) : Mat2ℂ))
        have h1 := hbound_α (m - 1 - k) (x + ((k + 1 : ℕ) : ℝ) * α)
        have h2 : ‖(B (x + (k : ℝ) * β) : Mat2ℂ) - (B (x + (k : ℝ) * α) : Mat2ℂ)‖ ≤
            C_Lip * ((m : ℝ) * |β - α|) := by
          have hsub := hLip (x + (k : ℝ) * β) (x + (k : ℝ) * α)
          have heq : |x + (k : ℝ) * β - (x + (k : ℝ) * α)| = (k : ℝ) * |β - α| := by
            rw [show x + (k : ℝ) * β - (x + (k : ℝ) * α) = (k : ℝ) * (β - α) by ring,
              abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
          have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm.le
          rw [heq] at hsub
          exact hsub.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)) hLip_nn)
        have h3 := hbound_β k x
        have hexp_le : Real.exp (((m - 1 - k : ℕ) : ℝ) * μ) * Real.exp ((k : ℝ) * μ) ≤
            Real.exp ((m : ℝ) * μ) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsum_le : ((m - 1 - k : ℕ) : ℝ) + (k : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (by omega : (m - 1 - k) + k ≤ m)
          nlinarith
        have hprod : ‖(TransferCocycle.qpIterate α B ((m - 1 - k : ℕ) : ℤ)
              (x + ((k + 1 : ℕ) : ℝ) * α) : Mat2ℂ) *
            ((B (x + (k : ℝ) * β) : Mat2ℂ) - (B (x + (k : ℝ) * α) : Mat2ℂ)) *
            (TransferCocycle.qpIterate β B (k : ℤ) x : Mat2ℂ)‖ ≤
            (C * Real.exp (((m - 1 - k : ℕ) : ℝ) * μ)) *
              (C_Lip * ((m : ℝ) * |β - α|)) * (C * Real.exp ((k : ℝ) * μ)) :=
          hmul1.trans (mul_le_mul
            (hmul2.trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)))
            h3 (norm_nonneg _) (by positivity))
        calc ‖_‖ ≤ (C * Real.exp (((m - 1 - k : ℕ) : ℝ) * μ)) *
              (C_Lip * ((m : ℝ) * |β - α|)) * (C * Real.exp ((k : ℝ) * μ)) := hprod
          _ = ((m : ℝ) * C ^ 2 * C_Lip * |β - α|) *
              (Real.exp (((m - 1 - k : ℕ) : ℝ) * μ) * Real.exp ((k : ℝ) * μ)) := by ring
          _ ≤ ((m : ℝ) * C ^ 2 * C_Lip * |β - α|) * Real.exp ((m : ℝ) * μ) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = (m : ℝ) * C ^ 2 * C_Lip * Real.exp ((m : ℝ) * μ) * |β - α| := by ring
    _ = (m : ℝ) ^ 2 * C ^ 2 * C_Lip * Real.exp ((m : ℝ) * μ) * |β - α| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end StripBoundAndLipschitz

end Dynamics
