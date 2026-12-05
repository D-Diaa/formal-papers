module

public import PaperLib.NumberTheory.ModularForms.HalfIntegral.LFunction

import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Additively Twisted Half-Integral Weight $L$-Functions and Kim's Functional Equation

Analytic continuation, Dirichlet series, Kim's functional equation at cusps
$p/q \sim_{\Gamma_0(4N)} i\infty$, and Phragmén–Lindelöf convexity bounds for the additively twisted
completed and uncompleted $L$-functions $\eta_{p/q}(s, f)$ and $L_{p/q}(s, f)$ of
$f \in S_{k+1/2}(\Gamma_0(4N))$ ($N \ge 1$, $q \ge 1$, $p \in \mathbb{Z}$).

## Main declarations

- `PaperLib.HalfIntegralModular.IsGamma0EquivInfty`: cusp equivalence
  $p/q \sim_{\Gamma_0(M)} i\infty$, arithmetic criterion `isGamma0EquivInfty_iff`, parity lemma
  `odd_of_isGamma0EquivInfty_four_mul`, and sharpness counterexample
  `not_isGamma0EquivInfty_four_one_two`.
- `PaperLib.HalfIntegralModular.twistedHalfIntegralCompletedL`,
  `PaperLib.HalfIntegralModular.twistedHalfIntegralL`: completed and uncompleted additively twisted
  $L$-functions $\eta_{p/q}(s, f)$ and $L_{p/q}(s, f)$, entire continuation, finite order,
  congruence periodicity, Dirichlet series, untwisted specialization $L_{0/1}(s, f) = L(s, f)$,
  nonvanishing, Kim's functional equation, and convexity bounds.
-/

public section

open Asymptotics Complex Filter Matrix Matrix.SpecialLinearGroup Set Topology
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Pointwise Real

namespace PaperLib.HalfIntegralModular

/-! ### 1. Fractional power helpers and cusp equivalence $p/q \sim_{\Gamma_0(M)} i\infty$ -/

private lemma pos_of_one_le' {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < n := Nat.cast_pos.mpr hn

private lemma im_ray_pos' (x : ℝ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    0 < (((x : ℂ) + I * (y : ℂ)) / (a : ℂ)).im := by
  rw [show ((x : ℂ) + I * (y : ℂ)) / (a : ℂ) = ((x / a : ℝ) : ℂ) + I * ((y / a : ℝ) : ℂ) by
    push_cast; ring]; simpa using div_pos hy ha

private lemma ne_neg_nat_of_im_ne_zero' {z : ℂ} (hz : z.im ≠ 0) (m : ℕ) : z ≠ -(m : ℂ) :=
  fun hm ↦ hz (by have := congrArg Complex.im hm; simpa using this)

private lemma neg_I_mul_ofReal_cpow_add_half {y : ℝ} (hy : 0 < y) (k : ℕ) :
    (-I * (y : ℂ)) ^ ((k : ℂ) + 1 / 2) =
      (I ^ ((k : ℂ) + 1 / 2))⁻¹ * ((y ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hlog : Complex.log (-I * (y : ℂ)) = Complex.log (y : ℂ) - Complex.log I := Complex.ext
    (by simp [Complex.log_re, abs_of_pos hy])
    (by rw [Complex.log_im, Complex.sub_im, Complex.log_im, Complex.log_im, mul_comm (-I),
          Complex.arg_real_mul (-I) hy, Complex.arg_neg_I, Complex.arg_ofReal_of_nonneg hy.le,
          Complex.arg_I]; ring)
  rw [Complex.ofReal_cpow hy.le, show (((k : ℝ) + 1 / 2 : ℝ) : ℂ) = (k : ℂ) + 1 / 2 by
      push_cast; rfl,
    Complex.cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hyc),
    Complex.cpow_def_of_ne_zero I_ne_zero, Complex.cpow_def_of_ne_zero hyc, ← Complex.exp_neg,
    ← Complex.exp_add, hlog]; congr 1; ring

private lemma I_mul_ofReal_cpow_half_zpow {y : ℝ} (hy : 0 < y) (k : ℕ) :
    ((I * (y : ℂ)) ^ (1 / 2 : ℂ)) ^ (-(2 * (k : ℤ) + 1)) =
      (I ^ (1 / 2 : ℂ)) ^ (-(2 * (k : ℤ) + 1)) * ((y ^ (-((k : ℝ) + 1 / 2)) : ℝ) : ℂ) := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hlog : Complex.log (I * (y : ℂ)) = Complex.log I + Complex.log (y : ℂ) := Complex.ext
    (by simp [Complex.log_re, abs_of_pos hy])
    (by rw [Complex.log_im, Complex.add_im, Complex.log_im, Complex.log_im, mul_comm I,
          Complex.arg_real_mul I hy, Complex.arg_ofReal_of_nonneg hy.le, add_zero])
  have hhalf : (I * (y : ℂ)) ^ (1 / 2 : ℂ) = I ^ (1 / 2 : ℂ) * (y : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hyc),
      Complex.cpow_def_of_ne_zero I_ne_zero, Complex.cpow_def_of_ne_zero hyc, hlog, add_mul,
      Complex.exp_add]
  rw [hhalf, mul_zpow]; congr 1
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hy.le,
    ← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.rpow_mul hy.le]; congr 2; push_cast; ring

/-- A pair $(p, q) \in \mathbb{Z} \times \mathbb{N}$ represents a cusp $\Gamma_0(M)$-equivalent to
$i\infty$ if there exists $\gamma \in \Gamma_0(M)$ with $\gamma_{0,0} = p$ and
$\gamma_{1,0} = q$. -/
@[expose] def IsGamma0EquivInfty (M : ℕ) (p : ℤ) (q : ℕ) : Prop :=
  ∃ γ ∈ CongruenceSubgroup.Gamma0 M, γ 0 0 = p ∧ γ 1 0 = (q : ℤ)

lemma isGamma0EquivInfty_def (M : ℕ) (p : ℤ) (q : ℕ) :
    IsGamma0EquivInfty M p q ↔ ∃ γ ∈ CongruenceSubgroup.Gamma0 M, γ 0 0 = p ∧ γ 1 0 = (q : ℤ) :=
  Iff.rfl

/-- Arithmetic characterization:
$p/q \sim_{\Gamma_0(M)} i\infty \iff \gcd(p, q) = 1 \land M \mid q$. -/
@[simp, grind =]
theorem isGamma0EquivInfty_iff {M : ℕ} {p : ℤ} {q : ℕ} :
    IsGamma0EquivInfty M p q ↔ IsCoprime p (q : ℤ) ∧ (M : ℤ) ∣ (q : ℤ) := by
  constructor
  · rintro ⟨γ, hγ, hp, hq⟩
    have hdet := γ.det_coe; rw [Matrix.det_fin_two, hp, hq] at hdet
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, hq] at hγ
    exact ⟨⟨γ 1 1, -γ 0 1, by linear_combination hdet⟩, hγ⟩
  · rintro ⟨⟨d, b, hdb⟩, hdvd⟩
    let γ : SL(2, ℤ) := ⟨Matrix.of ![![p, -b], ![(q : ℤ), d] ], by
      simp [Matrix.det_fin_two]; linear_combination hdb⟩
    exact ⟨γ, (CongruenceSubgroup.Gamma0_mem.trans
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _)).mpr hdvd, rfl, rfl⟩

/-- Natural-divisibility reformulation of `IsGamma0EquivInfty`. -/
lemma isGamma0EquivInfty_iff_nat {M : ℕ} {p : ℤ} {q : ℕ} :
    IsGamma0EquivInfty M p q ↔ IsCoprime p (q : ℤ) ∧ M ∣ q := by
  rw [isGamma0EquivInfty_iff, Int.natCast_dvd_natCast]

/-- Whenever $p/q \sim_{\Gamma_0(4N)} i\infty$, the numerator $p$ is odd. -/
lemma odd_of_isGamma0EquivInfty_four_mul {N : ℕ} {p : ℤ} {q : ℕ}
    (h : IsGamma0EquivInfty (4 * N) p q) : Odd p := by
  obtain ⟨⟨d, b, hdb⟩, hdvd⟩ := isGamma0EquivInfty_iff_nat.mp h
  obtain ⟨m, hm⟩ : (2 : ℤ) ∣ (q : ℤ) := by exact_mod_cast dvd_trans ⟨2 * N, by ring⟩ hdvd
  rw [Int.odd_iff]
  have hmod := congrArg (· % 2)
    (show d * p = 1 - 2 * (b * m) by rw [hm] at hdb; linear_combination hdb)
  rw [Int.mul_emod] at hmod; rcases Int.emod_two_eq_zero_or_one p with hp | hp <;> simp_all

/-- Non-vacuity witness: $1/4 \sim_{\Gamma_0(4)} i\infty$. -/
lemma isGamma0EquivInfty_four_one_four : IsGamma0EquivInfty 4 1 4 :=
  isGamma0EquivInfty_iff.mpr ⟨isCoprime_one_left, dvd_rfl⟩

/-- Sharpness counterexample: $1/2 \nsim_{\Gamma_0(4)} i\infty$ since $4 \nmid 2$. -/
lemma not_isGamma0EquivInfty_four_one_two : ¬ IsGamma0EquivInfty 4 1 2 := by
  rw [isGamma0EquivInfty_iff_nat]; omega

/-! ### 2. Additively twisted $L$-functions $\eta_{p/q}(s, f)$ and $L_{p/q}(s, f)$ -/

private noncomputable def mkExpWeakFEPair' (f₁ f₂ : ℝ → ℂ) {k₀ : ℝ} {ε₀ : ℂ} {c₁ c₂ : ℝ}
    (hk₀ : 0 < k₀) (hε₀ : ε₀ ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf₁_cont : ContinuousOn f₁ (Set.Ioi 0)) (hf₂_cont : ContinuousOn f₂ (Set.Ioi 0))
    (hfeq : ∀ y ∈ Set.Ioi (0 : ℝ), f₁ (1 / y) = (ε₀ * ↑(y ^ k₀)) • f₂ y)
    (hf₁_exp : ∃ C > 0, ∀ y : ℝ, 1 ≤ y → ‖f₁ y‖ ≤ C * Real.exp (-c₁ * y))
    (hf₂_exp : ∃ C > 0, ∀ y : ℝ, 1 ≤ y → ‖f₂ y‖ ≤ C * Real.exp (-c₂ * y)) : WeakFEPair ℂ :=
  { f := f₁, g := f₂, k := k₀, ε := ε₀, f₀ := 0, g₀ := 0
    hf_int := hf₁_cont.locallyIntegrableOn measurableSet_Ioi
    hg_int := hf₂_cont.locallyIntegrableOn measurableSet_Ioi
    hk := hk₀, hε := hε₀, h_feq := hfeq
    hf_top r := by
      obtain ⟨C₁, _, hexp₁⟩ := hf₁_exp
      exact (Asymptotics.IsBigO.of_bound C₁ <| by
        filter_upwards [eventually_ge_atTop 1] with y hy
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hexp₁ y hy)
        |>.trans (isLittleO_exp_neg_mul_rpow_atTop hc₁ r).isBigO
    hg_top r := by
      obtain ⟨C₂, _, hexp₂⟩ := hf₂_exp
      exact (Asymptotics.IsBigO.of_bound C₂ <| by
        filter_upwards [eventually_ge_atTop 1] with y hy
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hexp₂ y hy)
        |>.trans (isLittleO_exp_neg_mul_rpow_atTop hc₂ r).isBigO }

private noncomputable def twistedWeakFEPair {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) : WeakFEPair ℂ :=
  let dn : ℕ := p.gcd (q : ℤ)
  have hdn_pos : 0 < dn := Int.gcd_pos_of_ne_zero_right p (by omega)
  let d : ℤ := (dn : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr hdn_pos
  have hd_p : d ∣ p := Int.gcd_dvd_left p (q : ℤ)
  have hd_q : d ∣ (q : ℤ) := Int.gcd_dvd_right p (q : ℤ)
  let p' : ℤ := p / d; let q' : ℤ := (q : ℤ) / d
  have hp'_mul : p' * d = p := Int.ediv_mul_cancel hd_p
  have hq'_mul : q' * d = (q : ℤ) := Int.ediv_mul_cancel hd_q
  have hq'_pos : 0 < q' := by have hq0 : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq; nlinarith
  have hcop : IsCoprime p' q' := Int.isCoprime_iff_gcd_eq_one.mpr <| by
    have hg := Int.gcd_div hd_p hd_q; change p'.gcd q' = dn / d.natAbs at hg
    rwa [Int.natAbs_natCast dn, Nat.div_self hdn_pos] at hg
  let u : ℤ := hcop.choose; let v : ℤ := hcop.choose_spec.choose
  have huv : u * p' + v * q' = 1 := hcop.choose_spec.choose_spec
  let γ : SL(2, ℤ) := ⟨Matrix.of ![![p', -v], ![q', u] ], by
    simp [Matrix.det_fin_two]; linear_combination huv⟩
  let g_cusp : ℍ → ℂ := halfSlash k f (metaplecticOfSL γ)
  let x₂ : ℝ := -(u : ℝ) / (d : ℝ); let a₂ : ℝ := (q' : ℝ) / (d : ℝ)
  let f₁ : ℝ → ℂ := fun y ↦ f (UpperHalfPlane.ofComplex (((p : ℂ) + I * (y : ℂ)) / (q : ℂ)))
  let f₂ : ℝ → ℂ := fun y ↦ g_cusp (UpperHalfPlane.ofComplex (((x₂ : ℂ) + I * (y : ℂ)) / (a₂ : ℂ)))
  have hq_pos : 0 < (q : ℝ) := pos_of_one_le' hq
  have hd_pos_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have ha₂_pos : 0 < a₂ := div_pos (by exact_mod_cast hq'_pos) hd_pos_r
  have h8N_pos : 0 < ((8 * N : ℕ) : ℝ) := pos_of_one_le' (by omega)
  let ε₀ : ℂ := ((I ^ (1 / 2 : ℂ)) ^ (-(2 * (k : ℤ) + 1)))⁻¹ *
    (((d : ℝ) ^ (-((k : ℝ) + 1 / 2)))⁻¹ : ℝ)
  have hε₀_ne : ε₀ ≠ 0 := mul_ne_zero (inv_ne_zero (zpow_ne_zero _
    ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr I_ne_zero)))
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.rpow_pos_of_pos hd_pos_r _).ne'))
  mkExpWeakFEPair' f₁ f₂ (k₀ := (k : ℝ) + 1 / 2) (ε₀ := ε₀)
    (c₁ := 2 * Real.pi / (1 * (q : ℝ))) (c₂ := 2 * Real.pi / (((8 * N : ℕ) : ℝ) * a₂))
    (by positivity) hε₀_ne (div_pos (by positivity) (mul_pos one_pos hq_pos))
    (div_pos (by positivity) (mul_pos h8N_pos ha₂_pos))
    (by simpa [f₁] using continuousOn_ray f.holo (p : ℝ) hq_pos)
    (continuousOn_ray (a := a₂) (halfSlash_mdiff k f.holo (metaplecticOfSL γ)) x₂ ha₂_pos)
    (fun y (hy : 0 < y) ↦ by
      have him₁ : 0 < (((p : ℂ) + I * ((1 / y : ℝ) : ℂ)) / (q : ℂ)).im := by
        simpa using im_ray_pos' (p : ℝ) hq_pos (one_div_pos.mpr hy)
      have him₂ := im_ray_pos' x₂ ha₂_pos hy
      let z₁ : ℍ := ⟨((p : ℂ) + I * ((1 / y : ℝ) : ℂ)) / (q : ℂ), him₁⟩
      let w₂ : ℍ := ⟨((x₂ : ℂ) + I * (y : ℂ)) / (a₂ : ℂ), him₂⟩
      have hq'c : (q' : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq'_pos.ne'
      have hdc : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have htc : I * (((d : ℝ) * y : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hd_pos_r hy).ne')
      obtain ⟨hden_w, hsmul_c⟩ := sl_denom_and_smul (M := γ) (z := w₂)
        (t := I * (((d : ℝ) * y : ℝ) : ℂ)) (by simpa [γ] using hq'c) htc (by
          change ((x₂ : ℂ) + I * (y : ℂ)) / (a₂ : ℂ) = _
          rw [show (γ 1 0 : ℂ) = (q' : ℂ) by simp [γ], show (γ 1 1 : ℂ) = (u : ℂ) by simp [γ]]
          dsimp [x₂, a₂]; push_cast; field_simp [hq'c, hdc])
      have hsmul_w : γ • w₂ = z₁ := by
        ext; rw [hsmul_c, show (γ 0 0 : ℂ) = (p' : ℂ) by simp [γ],
          show (γ 1 0 : ℂ) = (q' : ℂ) by simp [γ] ]
        change ((p' : ℂ) - 1 / (I * (((d : ℝ) * y : ℝ) : ℂ))) / (q' : ℂ) =
          ((p : ℂ) + I * ((1 / y : ℝ) : ℂ)) / (q : ℂ)
        rw [show (p : ℂ) = (p' : ℂ) * (d : ℂ) by exact_mod_cast hp'_mul.symm,
          show (q : ℂ) = (q' : ℂ) * (d : ℂ) by exact_mod_cast hq'_mul.symm]
        push_cast; field_simp [hq'c, hdc, hyc, I_ne_zero]; ring_nf; rw [I_sq]; ring
      have hslash : g_cusp w₂ = f z₁ * (I ^ (1 / 2 : ℂ)) ^ (-(2 * (k : ℤ) + 1)) *
          (((d : ℝ) ^ (-((k : ℝ) + 1 / 2)) : ℝ) : ℂ) *
          ((y ^ (-((k : ℝ) + 1 / 2)) : ℝ) : ℂ) := by
        dsimp [g_cusp]; rw [halfSlash_def, metaplecticOfSL_mat, metaplecticOfSL_factor]
        change f (γ • w₂) * ((UpperHalfPlane.denom γ w₂) ^ (1 / 2 : ℂ)) ^ (-(2 * (k : ℤ) + 1)) = _
        rw [hsmul_w, hden_w, I_mul_ofReal_cpow_half_zpow (mul_pos hd_pos_r hy) k,
          Real.mul_rpow hd_pos_r.le hy.le, Complex.ofReal_mul]; ring
      have hc1_ne : (I ^ (1 / 2 : ℂ)) ^ (-(2 * (k : ℤ) + 1)) ≠ 0 := zpow_ne_zero _
        ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr I_ne_zero)
      have hc2_ne : (((d : ℝ) ^ (-((k : ℝ) + 1 / 2)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hd_pos_r _).ne'
      have hy_c : ((y ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
          ((y ^ (-((k : ℝ) + 1 / 2)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero,
          Complex.ofReal_one]
      have hfz₁ : f z₁ = (ε₀ * ↑(y ^ ((k : ℝ) + 1 / 2))) * g_cusp w₂ := by
        rw [hslash]; dsimp [ε₀]; push_cast
        calc f z₁ = f z₁ * ((I ^ (1 / 2 : ℂ)) ^ (-(2 * (k : ℤ) + 1)) *
              ((I ^ (1 / 2 : ℂ)) ^ (-(2 * (k : ℤ) + 1)))⁻¹) *
              ((((d : ℝ) ^ (-((k : ℝ) + 1 / 2)) : ℝ) : ℂ) *
                (((d : ℝ) ^ (-((k : ℝ) + 1 / 2)) : ℝ) : ℂ)⁻¹) *
              (((y ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * ((y ^ (-((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) := by
              rw [mul_inv_cancel₀ hc1_ne, mul_inv_cancel₀ hc2_ne, hy_c]; ring
          _ = _ := by ring
      dsimp [f₁, f₂]
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him₁,
        UpperHalfPlane.ofComplex_apply_of_im_pos him₂]
      exact hfz₁)
    (by simpa [f₁] using exists_ray_exp_bound one_pos hq_pos f.zero_at_imInfty
          f.periodic_comp_ofComplex f.holo (p : ℝ))
    (exists_ray_exp_bound h8N_pos ha₂_pos (f.zero_at_cusps γ)
      (UpperHalfPlane.periodic_comp_ofComplex (f.periodic_halfSlash_eight_mul γ))
      (halfSlash_mdiff k f.holo (metaplecticOfSL γ)) x₂)

private lemma twistedWeakFEPair_props {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) :
    let P := twistedWeakFEPair hN hq p f
    P.Λ = mellin P.f ∧ P.symm.Λ = mellin P.g ∧ Differentiable ℂ P.Λ ∧
      (∀ s : ℂ, HasMellin P.f s (P.Λ s)) ∧ TauCeti.IsFiniteOrder P.Λ ∧
      (∀ s : ℂ, P.Λ s = P.ε * P.symm.Λ ((P.k : ℂ) - s)) ∧
      (∀ a b : ℝ, ∃ M > 0, ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖P.Λ s‖ ≤ M) := by
  let dn : ℕ := p.gcd (q : ℤ)
  have hdn_pos : 0 < dn := Int.gcd_pos_of_ne_zero_right p (by omega)
  let d : ℤ := (dn : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr hdn_pos
  have hd_p : d ∣ p := Int.gcd_dvd_left p (q : ℤ)
  have hd_q : d ∣ (q : ℤ) := Int.gcd_dvd_right p (q : ℤ)
  let p' : ℤ := p / d; let q' : ℤ := (q : ℤ) / d
  have hq'_mul : q' * d = (q : ℤ) := Int.ediv_mul_cancel hd_q
  have hq'_pos : 0 < q' := by have hq0 : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq; nlinarith
  have hcop : IsCoprime p' q' := Int.isCoprime_iff_gcd_eq_one.mpr <| by
    have hg := Int.gcd_div hd_p hd_q; change p'.gcd q' = dn / d.natAbs at hg
    rwa [Int.natAbs_natCast dn, Nat.div_self hdn_pos] at hg
  let u : ℤ := hcop.choose; let v : ℤ := hcop.choose_spec.choose
  let γ : SL(2, ℤ) := ⟨Matrix.of ![![p', -v], ![q', u] ], by
    simp [Matrix.det_fin_two]; linear_combination hcop.choose_spec.choose_spec⟩
  let x₂ : ℝ := -(u : ℝ) / (d : ℝ); let a₂ : ℝ := (q' : ℝ) / (d : ℝ)
  have hq_pos : 0 < (q : ℝ) := pos_of_one_le' hq
  have ha₂_pos : 0 < a₂ := div_pos (by exact_mod_cast hq'_pos) (by exact_mod_cast hd_pos)
  have h8N_pos : 0 < ((8 * N : ℕ) : ℝ) := pos_of_one_le' (by omega)
  exact weakFEPair_strong_props (twistedWeakFEPair hN hq p f) rfl rfl
    (c₁ := 2 * Real.pi / (1 * (q : ℝ))) (c₂ := 2 * Real.pi / (((8 * N : ℕ) : ℝ) * a₂))
    (div_pos (by positivity) (mul_pos one_pos hq_pos))
    (div_pos (by positivity) (mul_pos h8N_pos ha₂_pos))
    (by change ∃ C : ℝ, C > 0 ∧ ∀ y : ℝ, 1 ≤ y →
          ‖f (UpperHalfPlane.ofComplex (((p : ℂ) + I * (y : ℂ)) / (q : ℂ)))‖ ≤ _
        simpa using exists_ray_exp_bound one_pos hq_pos f.zero_at_imInfty
          f.periodic_comp_ofComplex f.holo (p : ℝ))
    (exists_ray_exp_bound h8N_pos ha₂_pos (f.zero_at_cusps γ)
      (UpperHalfPlane.periodic_comp_ofComplex (f.periodic_halfSlash_eight_mul γ))
      (halfSlash_mdiff k f.holo (metaplecticOfSL γ)) x₂)

/-- Completed additively twisted $L$-function $\eta_{p/q}(s, f)$ ($N \ge 1$, $q \ge 1$,
$p \in \mathbb{Z}$). -/
noncomputable def twistedHalfIntegralCompletedL {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) (s : ℂ) : ℂ :=
  (twistedWeakFEPair hN hq p f).Λ s

/-- Mellin transform representation of `twistedHalfIntegralCompletedL`. -/
lemma twistedHalfIntegralCompletedL_def {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) (s : ℂ) :
    twistedHalfIntegralCompletedL hN hq p f s =
      mellin (fun y : ℝ ↦ f (UpperHalfPlane.ofComplex (((p : ℂ) + I * (y : ℂ)) / (q : ℂ)))) s :=
  congrFun (twistedWeakFEPair_props hN hq p f).1 s

/-- Uncompleted additively twisted $L$-function $L_{p/q}(s, f) = (2\pi/q)^s \eta_{p/q}(s, f) /
\Gamma(s)$. -/
@[expose] noncomputable def twistedHalfIntegralL {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) (s : ℂ) : ℂ :=
  ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) ^ s *
    (twistedHalfIntegralCompletedL hN hq p f s / Complex.Gamma s)

lemma twistedHalfIntegralL_def {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) (s : ℂ) :
    twistedHalfIntegralL hN hq p f s = ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) ^ s *
      (twistedHalfIntegralCompletedL hN hq p f s / Complex.Gamma s) := rfl

@[simp, grind =] lemma twistedHalfIntegralL_neg_nat {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) (m : ℕ) :
    twistedHalfIntegralL hN hq p f (-(m : ℂ)) = 0 := by
  rw [twistedHalfIntegralL_def, Complex.Gamma_neg_nat_eq_zero, div_zero, mul_zero]

/-- Gamma-factor identity $\eta_{p/q}(s, f) = (2\pi/q)^{-s} \Gamma(s) L_{p/q}(s, f)$ away from
nonpositive integers. -/
theorem twistedHalfIntegralCompletedL_eq_mul_twistedHalfIntegralL {N k : ℕ} (hN : 1 ≤ N)
    {q : ℕ} (hq : 1 ≤ q) (p : ℤ) (f : HalfIntegralCuspForm N k) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    twistedHalfIntegralCompletedL hN hq p f s =
      ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) ^ (-s) *
        Complex.Gamma s * twistedHalfIntegralL hN hq p f s :=
  completed_eq_mul_uncompleted (div_pos (by positivity) (pos_of_one_le' hq))
    (twistedHalfIntegralCompletedL hN hq p f) hs

/-- Gamma-factor identity for $\eta_{p/q}(s, f)$ on $\mathrm{Re}(s) > 0$. -/
lemma twistedHalfIntegralCompletedL_eq_mul_of_re_pos {N k : ℕ} (hN : 1 ≤ N)
    {q : ℕ} (hq : 1 ≤ q) (p : ℤ) (f : HalfIntegralCuspForm N k) {s : ℂ} (hs : 0 < s.re) :
    twistedHalfIntegralCompletedL hN hq p f s =
      ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) ^ (-s) *
        Complex.Gamma s * twistedHalfIntegralL hN hq p f s :=
  twistedHalfIntegralCompletedL_eq_mul_twistedHalfIntegralL hN hq p f fun m hm ↦ by
    have := congrArg Complex.re hm; simp at this; linarith [m.cast_nonneg (α := ℝ)]

/-- Periodicity of $\eta_{p/q}(s, f)$ in $p \bmod q$. -/
theorem twistedHalfIntegralCompletedL_congr_modEq {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    {p₁ p₂ : ℤ} (hp : p₁ ≡ p₂ [ZMOD (q : ℤ)]) (f : HalfIntegralCuspForm N k) :
    twistedHalfIntegralCompletedL hN hq p₁ f = twistedHalfIntegralCompletedL hN hq p₂ f := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hp.symm
  ext s; simp only [twistedHalfIntegralCompletedL_def]
  refine congrArg (fun F ↦ mellin F s) (funext fun y ↦ ?_)
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift : ((p₁ : ℂ) + I * (y : ℂ)) / (q : ℂ) =
      ((p₂ : ℂ) + I * (y : ℂ)) / (q : ℂ) + (m : ℤ) * ((1 : ℝ) : ℂ) := by
    rw [show p₁ = p₂ + (q : ℤ) * m by linear_combination hm]; push_cast; field_simp [hqc]; ring
  rw [hshift]; exact f.periodic_comp_ofComplex.int_mul m (((p₂ : ℂ) + I * (y : ℂ)) / (q : ℂ))

/-- Periodicity of $L_{p/q}(s, f)$ in $p \bmod q$. -/
theorem twistedHalfIntegralL_congr_modEq {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    {p₁ p₂ : ℤ} (hp : p₁ ≡ p₂ [ZMOD (q : ℤ)]) (f : HalfIntegralCuspForm N k) :
    twistedHalfIntegralL hN hq p₁ f = twistedHalfIntegralL hN hq p₂ f := by
  ext s; simp [twistedHalfIntegralL_def, twistedHalfIntegralCompletedL_congr_modEq hN hq hp f]

/-- $\eta_{p/q}(s, f)$ is entire on $\mathbb{C}$. -/
@[fun_prop] theorem differentiable_twistedHalfIntegralCompletedL {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (f : HalfIntegralCuspForm N k) :
    Differentiable ℂ (twistedHalfIntegralCompletedL hN hq p f) :=
  (twistedWeakFEPair_props hN hq p f).2.2.1

/-- Mellin convergence to $\eta_{p/q}(s, f)$ for all $s \in \mathbb{C}$. -/
theorem hasMellin_twistedHalfIntegralCompletedL {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) (s : ℂ) :
    HasMellin (fun y : ℝ ↦ f (UpperHalfPlane.ofComplex (((p : ℂ) + I * (y : ℂ)) / (q : ℂ)))) s
      (twistedHalfIntegralCompletedL hN hq p f s) :=
  (twistedWeakFEPair_props hN hq p f).2.2.2.1 s

/-- $\eta_{p/q}(s, f)$ has finite order (`TauCeti.IsFiniteOrder`) on $\mathbb{C}$. -/
theorem isFiniteOrder_twistedHalfIntegralCompletedL {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) :
    TauCeti.IsFiniteOrder (twistedHalfIntegralCompletedL hN hq p f) :=
  (twistedWeakFEPair_props hN hq p f).2.2.2.2.1

/-- Uniform boundedness of $\eta_{p/q}(s, f)$ on every closed vertical strip. -/
theorem exists_twistedHalfIntegralCompletedL_strip_bound {N k : ℕ} (hN : 1 ≤ N)
    {q : ℕ} (hq : 1 ≤ q) (p : ℤ) (f : HalfIntegralCuspForm N k) (a b : ℝ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖twistedHalfIntegralCompletedL hN hq p f s‖ ≤ C :=
  (twistedWeakFEPair_props hN hq p f).2.2.2.2.2.2 a b

/-- $L_{p/q}(s, f)$ is entire on $\mathbb{C}$. -/
@[fun_prop] theorem differentiable_twistedHalfIntegralL {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (f : HalfIntegralCuspForm N k) :
    Differentiable ℂ (twistedHalfIntegralL hN hq p f) :=
  differentiable_uncompleted (div_pos (by positivity) (pos_of_one_le' hq))
    (differentiable_twistedHalfIntegralCompletedL hN hq p f)

/-- $L_{p/q}(s, f)$ has finite order (`TauCeti.IsFiniteOrder`) on $\mathbb{C}$. -/
theorem isFiniteOrder_twistedHalfIntegralL {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) :
    TauCeti.IsFiniteOrder (twistedHalfIntegralL hN hq p f) :=
  isFiniteOrder_uncompleted (div_pos (by positivity) (pos_of_one_le' hq))
    (isFiniteOrder_twistedHalfIntegralCompletedL hN hq p f)

/-- **Dirichlet series representation** of $L_{p/q}(s, f)$ on $\mathrm{Re}(s) > k/2 + 5/4$. -/
theorem hasSum_twistedHalfIntegralL {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) {s : ℂ} (hs : (k : ℝ) / 2 + 5 / 4 < s.re) :
    HasSum (fun n : ℕ ↦ f.coeff (n + 1) *
      Complex.exp (2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * (p : ℂ) / (q : ℂ)) /
        ((n + 1 : ℕ) : ℂ) ^ s) (twistedHalfIntegralL hN hq p f s) := by
  obtain ⟨A, hA, hbd⟩ := f.exists_uniform_bound hN
  simpa [HalfIntegralCuspForm.coeff_def, twistedHalfIntegralL_def,
    twistedHalfIntegralCompletedL_def] using
    (hasSum_ray_uncompleted hA f.periodic_comp_ofComplex f.holo f.zero_at_imInfty
      hbd (p : ℝ) (pos_of_one_le' hq) hs).1

/-- Agreement of `twistedHalfIntegralL` with its `LSeries` on $\mathrm{Re}(s) > k/2 + 5/4$. -/
theorem twistedHalfIntegralL_eq_lseries {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) (f : HalfIntegralCuspForm N k) {s : ℂ} (hs : (k : ℝ) / 2 + 5 / 4 < s.re) :
    twistedHalfIntegralL hN hq p f s = LSeries (fun n : ℕ ↦
      f.coeff n * Complex.exp (2 * Real.pi * I * (n : ℂ) * (p : ℂ) / (q : ℂ))) s := by
  let a_seq : ℕ → ℂ := fun n ↦
    f.coeff n * Complex.exp (2 * Real.pi * I * (n : ℂ) * (p : ℂ) / (q : ℂ))
  have h1 : HasSum (fun n : ℕ ↦ LSeries.term a_seq s (n + 1))
      (twistedHalfIntegralL hN hq p f s - ∑ i ∈ Finset.range 1, LSeries.term a_seq s i) := by
    rw [Finset.sum_range_one, LSeries.term_zero, sub_zero]
    exact (hasSum_twistedHalfIntegralL hN hq p f hs).congr_fun fun n ↦ by simp [a_seq]
  exact ((hasSum_nat_add_iff' 1).mp h1).tsum_eq.symm

/-- At $p = 0, q = 1$, $L_{0/1}(s, f) = L(s, f)$ everywhere on $\mathbb{C}$. -/
@[simp, grind =]
theorem twistedHalfIntegralL_zero_one {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k)
    (s : ℂ) : twistedHalfIntegralL hN le_rfl 0 f s = halfIntegralL hN f s := by
  let sN : ℝ := Real.sqrt (4 * (N : ℝ))
  have hsN : 0 < sN := Real.sqrt_pos.mpr (mul_pos (by positivity) (pos_of_one_le' hN))
  let F : ℝ → ℂ := fun y ↦ f (UpperHalfPlane.ofComplex (((0 : ℤ) + I * (y : ℂ)) / ((1 : ℕ) : ℂ)))
  have hcomp : (fun y : ℝ ↦ f (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (sN : ℂ))))) =
      fun y : ℝ ↦ F (y * sN⁻¹) := by ext y; dsimp [F]; congr 2; simp [div_eq_mul_inv]
  have hm := mellin_comp_mul_right F s (inv_pos.mpr hsN)
  have hpow : ((sN⁻¹ : ℝ) : ℂ) ^ (-s) = ((sN : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hsN).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hsN.ne'),
      ← Complex.ofReal_log (inv_nonneg.mpr hsN.le), ← Complex.ofReal_log hsN.le, Real.log_inv]
    push_cast; congr 1; ring
  have hdiv : ((2 * Real.pi / sN : ℝ) : ℂ) ^ s * ((sN : ℝ) : ℂ) ^ s =
      ((2 * Real.pi : ℝ) : ℂ) ^ s := by
    rw [← Complex.mul_cpow_ofReal_nonneg (div_nonneg (by positivity) hsN.le) hsN.le,
      ← Complex.ofReal_mul, div_mul_cancel₀ _ hsN.ne']
  rw [halfIntegralL_def, halfIntegralCompletedL_def, twistedHalfIntegralL_def,
    twistedHalfIntegralCompletedL_def]
  change _ = ((2 * Real.pi / sN : ℝ) : ℂ) ^ s *
    (mellin (fun y : ℝ ↦ f (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (sN : ℂ))))) s /
      Complex.Gamma s)
  rw [hcomp, hm, smul_eq_mul, hpow, Nat.cast_one, div_one, ← hdiv]; ring

@[simp, grind =] lemma twistedHalfIntegralCompletedL_zero {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (s : ℂ) :
    twistedHalfIntegralCompletedL hN hq p (0 : HalfIntegralCuspForm N k) s = 0 := by
  simp [twistedHalfIntegralCompletedL_def, mellin]

@[simp, grind =] lemma twistedHalfIntegralCompletedL_add {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (f g : HalfIntegralCuspForm N k) (s : ℂ) :
    twistedHalfIntegralCompletedL hN hq p (f + g) s =
      twistedHalfIntegralCompletedL hN hq p f s + twistedHalfIntegralCompletedL hN hq p g s := by
  simp only [twistedHalfIntegralCompletedL_def, HalfIntegralCuspForm.coe_add, Pi.add_apply]
  exact (hasMellin_add (hasMellin_twistedHalfIntegralCompletedL hN hq p f s).1
    (hasMellin_twistedHalfIntegralCompletedL hN hq p g s).1).2

@[simp, grind =] lemma twistedHalfIntegralCompletedL_smul {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (c : ℂ) (f : HalfIntegralCuspForm N k) (s : ℂ) :
    twistedHalfIntegralCompletedL hN hq p (c • f) s =
      c * twistedHalfIntegralCompletedL hN hq p f s := by
  simp only [twistedHalfIntegralCompletedL_def, HalfIntegralCuspForm.coe_smul, Pi.smul_apply]
  simp_rw [← smul_eq_mul, mellin_const_smul]

@[simp, grind =] lemma twistedHalfIntegralCompletedL_neg {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (f : HalfIntegralCuspForm N k) (s : ℂ) :
    twistedHalfIntegralCompletedL hN hq p (-f) s = -twistedHalfIntegralCompletedL hN hq p f s := by
  rw [show -f = (-1 : ℂ) • f by ext; simp, twistedHalfIntegralCompletedL_smul]; ring

@[simp, grind =] lemma twistedHalfIntegralCompletedL_sub {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (f g : HalfIntegralCuspForm N k) (s : ℂ) :
    twistedHalfIntegralCompletedL hN hq p (f - g) s =
      twistedHalfIntegralCompletedL hN hq p f s - twistedHalfIntegralCompletedL hN hq p g s := by
  rw [sub_eq_add_neg, twistedHalfIntegralCompletedL_add, twistedHalfIntegralCompletedL_neg,
    ← sub_eq_add_neg]

@[simp, grind =] lemma twistedHalfIntegralL_zero {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (s : ℂ) :
    twistedHalfIntegralL hN hq p (0 : HalfIntegralCuspForm N k) s = 0 := by
  simp [twistedHalfIntegralL_def]

@[simp, grind =] lemma twistedHalfIntegralL_add {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (f g : HalfIntegralCuspForm N k) (s : ℂ) :
    twistedHalfIntegralL hN hq p (f + g) s =
      twistedHalfIntegralL hN hq p f s + twistedHalfIntegralL hN hq p g s := by
  simp only [twistedHalfIntegralL_def, twistedHalfIntegralCompletedL_add]; ring

@[simp, grind =] lemma twistedHalfIntegralL_smul {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (c : ℂ) (f : HalfIntegralCuspForm N k) (s : ℂ) :
    twistedHalfIntegralL hN hq p (c • f) s = c * twistedHalfIntegralL hN hq p f s := by
  simp only [twistedHalfIntegralL_def, twistedHalfIntegralCompletedL_smul]; ring

@[simp, grind =] lemma twistedHalfIntegralL_neg {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (f : HalfIntegralCuspForm N k) (s : ℂ) :
    twistedHalfIntegralL hN hq p (-f) s = -twistedHalfIntegralL hN hq p f s := by
  simp only [twistedHalfIntegralL_def, twistedHalfIntegralCompletedL_neg]; ring

@[simp, grind =] lemma twistedHalfIntegralL_sub {N k : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) (p : ℤ) (f g : HalfIntegralCuspForm N k) (s : ℂ) :
    twistedHalfIntegralL hN hq p (f - g) s =
      twistedHalfIntegralL hN hq p f s - twistedHalfIntegralL hN hq p g s := by
  simp only [twistedHalfIntegralL_def, twistedHalfIntegralCompletedL_sub]; ring

/-- **Nonvanishing of $L_{p/q}(s, f)$**: if $f \neq 0$, then $L_{p/q}(s, f)$ is not identically
zero. -/
theorem exists_twistedHalfIntegralL_ne_zero {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) {f : HalfIntegralCuspForm N k} (hf : f ≠ 0) :
    ∃ s : ℂ, twistedHalfIntegralL hN hq p f s ≠ 0 := by
  by_contra! hall
  obtain ⟨A, hA, hbd⟩ := f.exists_uniform_bound hN
  let a_seq : ℕ → ℂ := fun n ↦ f.coeff n *
    Complex.exp (2 * Real.pi * I * (n : ℂ) * (p : ℂ) / (q : ℂ))
  have hLS₀ := (hasSum_ray_uncompleted hA f.periodic_comp_ofComplex f.holo f.zero_at_imInfty
    hbd (p : ℝ) (pos_of_one_le' hq) (s := (((k : ℝ) / 2 + 2 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; linarith)).2
  have hLS : LSeriesSummable a_seq (((k : ℝ) / 2 + 2 : ℝ) : ℂ) :=
    hLS₀.congr' _ (Filter.Eventually.of_forall fun n ↦
      by simp [a_seq, HalfIntegralCuspForm.coeff_def])
  have habs_ne : LSeries.abscissaOfAbsConv a_seq ≠ ⊤ :=
    ((LSeriesSummable.abscissaOfAbsConv_le hLS).trans_lt
      (by simpa [Complex.ofReal_re] using EReal.coe_lt_top ((k : ℝ) / 2 + 2))).ne
  have hev : (fun x : ℝ ↦ LSeries a_seq x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop ((k : ℝ) / 2 + 5 / 4)] with x hx
    rw [← twistedHalfIntegralL_eq_lseries hN hq p f (by simpa using hx)]; exact hall x
  have hzero := (LSeries_eventually_eq_zero_iff'.mp hev).resolve_right habs_ne
  apply hf; apply HalfIntegralCuspForm.coeff_injective; ext n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact ((mul_eq_zero.mp (hzero n hn.ne')).resolve_right (Complex.exp_ne_zero _)).trans (by simp)

/-- **Nonvanishing of $\eta_{p/q}(s, f)$** for $f \neq 0$. -/
theorem exists_twistedHalfIntegralCompletedL_ne_zero {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (p : ℤ) {f : HalfIntegralCuspForm N k} (hf : f ≠ 0) :
    ∃ s : ℂ, twistedHalfIntegralCompletedL hN hq p f s ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_twistedHalfIntegralL_ne_zero hN hq p hf
  exact ⟨s, fun h0 ↦ hs (by simp [twistedHalfIntegralL_def, h0])⟩

/-! ### 3. Kim's functional equation and twisted convexity bounds -/

/-- **Kim's functional equation** for additively twisted completed $L$-functions: when
$p/q \sim_{\Gamma_0(4N)} i\infty$ ($N \ge 1$, $q \ge 1$) and $p \overline{p} \equiv 1 \pmod q$,
$\eta_{p/q}(s, f) = i^{k+1/2} (-q/p)^{-(2k+1)} \epsilon_p^{2k+1}
\eta_{-\overline{p}/q}(k + 1/2 - s, f)$. -/
theorem twistedHalfIntegralCompletedL_functional_eq {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    {p p_bar : ℤ} (hcusp : IsGamma0EquivInfty (4 * N) p q)
    (hinv : p * p_bar ≡ 1 [ZMOD (q : ℤ)]) (f : HalfIntegralCuspForm N k) (s : ℂ) :
    twistedHalfIntegralCompletedL hN hq p f s =
      I ^ ((k : ℂ) + 1 / 2) *
        (TauCeti.kroneckerSym (-(q : ℤ)) p : ℂ) ^ (-(2 * (k : ℤ) + 1)) *
        shimuraEps p ^ (2 * k + 1) *
        twistedHalfIntegralCompletedL hN hq (-p_bar) f ((k : ℂ) + 1 / 2 - s) := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, p * p_bar - 1 = (q : ℤ) * b := Int.modEq_iff_dvd.mp hinv.symm
  let δ : SL(2, ℤ) := ⟨Matrix.of ![![p_bar, -b], ![-(q : ℤ), p] ], by
    simp [Matrix.det_fin_two]; linear_combination hb⟩
  have hδ : δ ∈ CongruenceSubgroup.Gamma0 (4 * N) := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_neg.mpr (isGamma0EquivInfty_iff.mp hcusp).2
  have hodd_p : Odd p := odd_of_isGamma0EquivInfty_four_mul hcusp
  obtain ⟨hkron_n, _⟩ := norm_kroneckerSym_of_gamma0 (by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hδ ⊢
    exact dvd_trans (dvd_mul_right 4 (N : ℤ)) (by simpa using hδ) : δ ∈ CongruenceSubgroup.Gamma0 4)
  have hkron_ne : (TauCeti.kroneckerSym (-(q : ℤ)) p : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff]; simpa [δ] using hkron_n.trans_ne zero_ne_one.symm
  have hI_ne : I ^ ((k : ℂ) + 1 / 2) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)).mpr I_ne_zero
  have heps_ne : shimuraEps p ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (shimuraEps_ne_zero_of_odd hodd_p)
  let κ : ℂ := I ^ ((k : ℂ) + 1 / 2) *
    (TauCeti.kroneckerSym (-(q : ℤ)) p : ℂ) ^ (-(2 * (k : ℤ) + 1)) * shimuraEps p ^ (2 * k + 1)
  have hκ_ne : κ ≠ 0 := mul_ne_zero (mul_ne_zero hI_ne (zpow_ne_zero _ hkron_ne)) heps_ne
  have hq_pos : 0 < (q : ℝ) := pos_of_one_le' hq
  have hc_q : 0 < 2 * Real.pi / (1 * (q : ℝ)) := div_pos (by positivity) (mul_pos one_pos hq_pos)
  let f₁ : ℝ → ℂ := fun y ↦ f (UpperHalfPlane.ofComplex (((p : ℂ) + I * (y : ℂ)) / (q : ℂ)))
  let f₂ : ℝ → ℂ := fun y ↦
    f (UpperHalfPlane.ofComplex ((((-p_bar : ℤ) : ℂ) + I * (y : ℂ)) / (q : ℂ)))
  have hf₁_exp : ∃ C > 0, ∀ y : ℝ, 1 ≤ y → ‖f₁ y‖ ≤ C * Real.exp (-(2 * Real.pi / (1 * q)) * y) :=
    by simpa [f₁] using exists_ray_exp_bound one_pos hq_pos f.zero_at_imInfty
         f.periodic_comp_ofComplex f.holo (p : ℝ)
  have hf₂_exp : ∃ C > 0, ∀ y : ℝ, 1 ≤ y → ‖f₂ y‖ ≤ C * Real.exp (-(2 * Real.pi / (1 * q)) * y) :=
    by simpa [f₂] using exists_ray_exp_bound one_pos hq_pos f.zero_at_imInfty
         f.periodic_comp_ofComplex f.holo ((-p_bar : ℤ) : ℝ)
  let P : WeakFEPair ℂ := mkExpWeakFEPair' f₁ f₂ (k₀ := (k : ℝ) + 1 / 2) (ε₀ := κ)
    (c₁ := 2 * Real.pi / (1 * (q : ℝ))) (c₂ := 2 * Real.pi / (1 * (q : ℝ)))
    (by positivity) hκ_ne hc_q hc_q
    (by simpa [f₁] using continuousOn_ray f.holo (p : ℝ) hq_pos)
    (by simpa [f₂] using continuousOn_ray f.holo ((-p_bar : ℤ) : ℝ) hq_pos)
    (fun y (hy : 0 < y) ↦ by
      have him₁ : 0 < (((p : ℂ) + I * ((1 / y : ℝ) : ℂ)) / (q : ℂ)).im := by
        simpa using im_ray_pos' (p : ℝ) hq_pos (one_div_pos.mpr hy)
      have him₂ : 0 < ((((-p_bar : ℤ) : ℂ) + I * (y : ℂ)) / (q : ℂ)).im := by
        simpa using im_ray_pos' ((-p_bar : ℤ) : ℝ) hq_pos hy
      let z₁ : ℍ := ⟨((p : ℂ) + I * ((1 / y : ℝ) : ℂ)) / (q : ℂ), him₁⟩
      let w₂ : ℍ := ⟨(((-p_bar : ℤ) : ℂ) + I * (y : ℂ)) / (q : ℂ), him₂⟩
      have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have htc : -I * ((1 / y : ℝ) : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hy).ne')
      obtain ⟨hden_z, hsmul_c⟩ := sl_denom_and_smul (M := δ) (z := z₁)
        (t := -I * ((1 / y : ℝ) : ℂ)) (by simp [δ, hqc]) htc (by
          change ((p : ℂ) + I * ((1 / y : ℝ) : ℂ)) / (q : ℂ) = _
          rw [show (δ 1 0 : ℂ) = -(q : ℂ) by simp [δ], show (δ 1 1 : ℂ) = (p : ℂ) by simp [δ]]
          push_cast; field_simp [hqc]; ring)
      have hsmul_z : δ • z₁ = w₂ := by
        ext; rw [hsmul_c, show (δ 0 0 : ℂ) = (p_bar : ℂ) by simp [δ],
          show (δ 1 0 : ℂ) = -(q : ℂ) by simp [δ] ]
        change ((p_bar : ℂ) - 1 / (-I * ((1 / y : ℝ) : ℂ))) / -(q : ℂ) =
          (((-p_bar : ℤ) : ℂ) + I * (y : ℂ)) / (q : ℂ)
        push_cast; field_simp [hqc, hyc, I_ne_zero]; ring_nf; rw [I_sq]; ring
      have hslash := f.slash_eq hδ z₁
      rw [hsmul_z, shimuraJ_pow_two_mul_add_one, hden_z,
        neg_I_mul_ofReal_cpow_add_half (one_div_pos.mpr hy) k,
        show δ 1 0 = -(q : ℤ) from rfl, show δ 1 1 = p from rfl] at hslash
      have hy_c : ((y ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
          (((1 / y) ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.mul_rpow hy.le (one_div_nonneg.mpr hy.le),
          mul_one_div_cancel hy.ne', Real.one_rpow, Complex.ofReal_one]
      have hk_c : ((TauCeti.kroneckerSym (-(q : ℤ)) p : ℂ) ^ (2 * k + 1)) *
          (TauCeti.kroneckerSym (-(q : ℤ)) p : ℂ) ^ (-(2 * (k : ℤ) + 1)) = 1 := by
        rw [← zpow_natCast, show ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by omega,
          ← zpow_add₀ hkron_ne, add_neg_cancel, zpow_zero]
      have hf_eq : f z₁ = (κ * ↑(y ^ ((k : ℝ) + 1 / 2))) * f w₂ := by
        rw [hslash, mul_pow, inv_pow]; dsimp [κ]
        calc f z₁ = f z₁ * (((TauCeti.kroneckerSym (-(q : ℤ)) p : ℂ) ^ (2 * k + 1)) *
              (TauCeti.kroneckerSym (-(q : ℤ)) p : ℂ) ^ (-(2 * (k : ℤ) + 1))) *
              ((shimuraEps p ^ (2 * k + 1))⁻¹ * shimuraEps p ^ (2 * k + 1)) *
              ((I ^ ((k : ℂ) + 1 / 2))⁻¹ * I ^ ((k : ℂ) + 1 / 2)) *
              (((y ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
                (((1 / y) ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
              rw [hk_c, inv_mul_cancel₀ heps_ne, inv_mul_cancel₀ hI_ne, hy_c]; ring
          _ = _ := by ring
      dsimp [f₁, f₂]
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him₁,
        UpperHalfPlane.ofComplex_apply_of_im_pos him₂]
      exact hf_eq)
    hf₁_exp hf₂_exp
  have hB := weakFEPair_strong_props P rfl rfl hc_q hc_q hf₁_exp hf₂_exp
  have hfe := hB.2.2.2.2.2.1 s
  rw [hB.1, hB.2.1] at hfe
  simpa [P, mkExpWeakFEPair', f₁, f₂, twistedHalfIntegralCompletedL_def, κ,
    show (((k : ℝ) + 1 / 2 : ℝ) : ℂ) = (k : ℂ) + 1 / 2 by push_cast; rfl] using hfe

/-- **Phragmén–Lindelöf convexity bound** for $L_{p/q}(s, f)$ at cusps
$p/q \sim_{\Gamma_0(4N)} i\infty$. -/
theorem exists_twistedHalfIntegralL_convexity_bound {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    {p : ℤ} (hcusp : IsGamma0EquivInfty (4 * N) p q) (f : HalfIntegralCuspForm N k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ,
      s.re ∈ Set.Icc ((k : ℝ) / 2 - 3 / 4 - ε) ((k : ℝ) / 2 + 5 / 4 + ε) →
        ‖twistedHalfIntegralL hN hq p f s‖ ≤
          C * (1 + |s.im|) ^ ((k : ℝ) / 2 + 5 / 4 - s.re + ε) := by
  obtain ⟨⟨p_bar, b, hpb⟩, hdvd⟩ := isGamma0EquivInfty_iff.mp hcusp
  have hinv : p * p_bar ≡ 1 [ZMOD (q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨b, by linear_combination -hpb⟩
  let δ : SL(2, ℤ) := ⟨Matrix.of ![![p_bar, b], ![-(q : ℤ), p] ], by
    simp [Matrix.det_fin_two]; linear_combination hpb⟩
  have hδ4 : δ ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (dvd_mul_right 4 (N : ℤ)) (dvd_neg.mpr hdvd)
  let ε₀ : ℂ := I ^ ((k : ℂ) + 1 / 2) *
    (TauCeti.kroneckerSym (-(q : ℤ)) p : ℂ) ^ (-(2 * (k : ℤ) + 1)) * shimuraEps p ^ (2 * k + 1)
  have hε₀_le : ‖ε₀‖ ≤ 1 := by
    have hI : ‖I ^ ((k : ℂ) + 1 / 2)‖ = 1 := by simpa using norm_cpow_add_half I_ne_zero (k : ℤ)
    have hk : ‖(TauCeti.kroneckerSym (-(q : ℤ)) p : ℂ)‖ = 1 :=
      (norm_kroneckerSym_of_gamma0 hδ4).1
    dsimp [ε₀]; rw [norm_mul, norm_mul, hI, norm_zpow, hk, _root_.one_zpow, norm_pow,
      norm_shimuraEps_of_odd (odd_of_isGamma0EquivInfty_four_mul hcusp)]; simp
  obtain ⟨A, hA, hbd⟩ := f.exists_uniform_bound hN
  have hq_pos : 0 < (q : ℝ) := pos_of_one_le' hq
  let c₀ : ℝ := 2 * Real.pi / (q : ℝ)
  have hc₀ : 0 < c₀ := div_pos (by positivity) hq_pos
  refine convexity_of_fe_and_right_bounds
    (L₂ := twistedHalfIntegralL hN hq (-p_bar) f) (c₀ := c₀) hc₀ hε₀_le
    (differentiable_twistedHalfIntegralL hN hq p f)
    (isFiniteOrder_twistedHalfIntegralL hN hq p f) ?_ ?_ ?_ hε
  · intro s hsim
    rw [← twistedHalfIntegralCompletedL_eq_mul_twistedHalfIntegralL hN hq p f
        (ne_neg_nat_of_im_ne_zero' hsim),
      twistedHalfIntegralCompletedL_functional_eq hN hq hcusp hinv f s,
      twistedHalfIntegralCompletedL_eq_mul_twistedHalfIntegralL hN hq (-p_bar) f
        (ne_neg_nat_of_im_ne_zero' (by simpa using hsim))]
  · intro σ₂ hσ₂
    obtain ⟨M, hM, hbd_r⟩ := exists_right_halfplane_bound hA f.periodic_comp_ofComplex f.holo
      f.zero_at_imInfty hbd (p : ℝ) hq_pos hσ₂
    exact ⟨M, hM, fun t ↦ by
      simpa [twistedHalfIntegralL_def, twistedHalfIntegralCompletedL_def, c₀] using
        hbd_r ((σ₂ : ℂ) + (t : ℂ) * I) (by simp)⟩
  · intro σ₂ hσ₂
    obtain ⟨M, hM, hbd_r⟩ := exists_right_halfplane_bound hA f.periodic_comp_ofComplex f.holo
      f.zero_at_imInfty hbd ((-p_bar : ℤ) : ℝ) hq_pos hσ₂
    exact ⟨M, hM, fun t ↦ by
      simpa [twistedHalfIntegralL_def, twistedHalfIntegralCompletedL_def, c₀] using
        hbd_r ((σ₂ : ℂ) - (t : ℂ) * I) (by simp)⟩

/-- Polynomial growth bound for $L_{p/q}(s, f)$ on any closed vertical strip when
$p/q \sim_{\Gamma_0(4N)} i\infty$. -/
theorem exists_twistedHalfIntegralL_strip_bound {N k : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    {p : ℤ} (hcusp : IsGamma0EquivInfty (4 * N) p q) (f : HalfIntegralCuspForm N k) (a b : ℝ) :
    ∃ C > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖twistedHalfIntegralL hN hq p f s‖ ≤ C * (1 + |s.im|) ^ A :=
  strip_bound_of_convexity (exists_twistedHalfIntegralL_convexity_bound hN hq hcusp f) a b

end PaperLib.HalfIntegralModular
