module

public import PaperLib.NumberTheory.LehmerSequence.RankVonMangoldt

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz

/-!
# Unit-Circle Logarithmic Bounds and Unconditional Rank-Fiber Asymptotics

This module completes the archimedean analysis of the rank-fiber von Mangoldt sum
$\Sigma_{\Lambda}(c_1, c_2; r)$ for every Lehmer pair $(\zeta, \eta, c_1, c_2)$ — including
the unit-circle regime $\|\eta\| = \|\zeta\|$ where $\eta / \zeta$ lies on the unit circle —
via Baker–Wüstholz linear forms in logarithms:

1. **Algebraicity and non-torsion of $\eta / \zeta$**: for every Lehmer pair
   $(\zeta, \eta, c_1, c_2)$, the root ratio satisfies
   $\eta / \zeta + \zeta / \eta = (c_1 / c_2 - 2 : \mathbb{Q})$, hence $\eta / \zeta$ is
   algebraic of degree at most $2$ over $\mathbb{Q}$ and $(\eta / \zeta)^d \ne 1$ for every
   $d \ge 1$.
2. **Unit-circle non-vacuity witness**: the complex conjugate pair
   $\zeta = (1 + i\sqrt{7}) / 2$, $\eta = (1 - i\sqrt{7}) / 2$ with parameters $(c_1, c_2) = (1, 2)$
   forms a genuine Lehmer pair with $\|\eta\| = \|\zeta\|$.
3. **Binary recurrence root-dominance helpers**: for an integer recurrence with $a_1 \ne 0$ and
   positive discriminant $a_1^2 + 4 a_2 > 0$, ordered characteristic roots
   $\|\beta\| \le \|\alpha\|$ satisfy strict dominance $\|\beta\| < \|\alpha\|$, which in turn
   forces $(\alpha / \beta)^m \ne 1$ for all $m \ge 1$.
4. **Unconditional logarithmic bound and rank-fiber asymptotics (`@[megatheorem_corollary]`)**:
   combining the open-disk bound (when $\|\eta\| < \|\zeta\|$) with the multiplicative
   Baker–Wüstholz lower bound on $\mathbb{Q}(\eta / \zeta)$ (when $\|\eta\| = \|\zeta\|$) yields
   $\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr| \le C_0 \log(d + 1)$ for all $d \ge 1$, and hence
   the unconditional totient asymptotic
   $\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \varphi(r) \log \|\zeta\|\bigr| \le
   C_1\, \tau(r) \log(r + 1)$ and linear totient upper bound
   $\Sigma_{\Lambda}(c_1, c_2; r) \le C_2\, \varphi(r)$ for every Lehmer pair and all $r \ge 1$.

## Main declarations

* `IsLehmerPair.div_add_inv_div_eq`: trace identity
  $\eta / \zeta + \zeta / \eta = (c_1 / c_2 - 2 : \mathbb{Q})$.
* `IsLehmerPair.isAlgebraic_eta_div_zeta`: algebraicity `IsAlgebraic ℚ (η / ζ)` via the quadratic
  $X^2 - (c_1 / c_2 - 2) X + 1 \in \mathbb{Q}[X]$.
* `IsLehmerPair.eta_div_zeta_pow_ne_one`: non-torsion $(\eta / \zeta)^d \ne 1$ for $d \ge 1$.
* `unitCircleLehmerZeta`, `unitCircleLehmerZeta_def`, `unitCircleLehmerEta`,
  `unitCircleLehmerEta_def`, `isLehmerPair_unitCircleLehmer`,
  `norm_unitCircleLehmerEta_eq_norm_zeta`: unit-circle Lehmer pair witness
  $\bigl((1 + i\sqrt{7}) / 2, (1 - i\sqrt{7}) / 2, 1, 2\bigr)$ with $\|\eta\| = \|\zeta\|$.
* `norm_charRoot_lt_of_disc_pos`, `div_pow_ne_one_of_norm_lt`: root-dominance and non-torsion
  helpers for integer binary recurrences with positive discriminant.
* `IsLehmerPair.exists_abs_log_norm_one_sub_div_pow_le`: unconditional existence of $C_0 > 0$
  bounding $\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr|$ by $C_0 \log(d + 1)$ for all $d \ge 1$
  (`@[megatheorem_corollary]`).
* `IsLehmerPair.exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le`: unconditional
  totient asymptotic error bound $C_1\, \tau(r) \log(r + 1)$ and linear totient upper bound
  $C_2\, \varphi(r)$ for all $r \ge 1$ and every Lehmer pair (`@[megatheorem_corollary]`).
-/

section RootRatioAndWitnesses

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

/-- Trace identity for the root ratio of any Lehmer pair $(\zeta, \eta, c_1, c_2)$:
$\eta / \zeta + \zeta / \eta = (c_1 / c_2 - 2 : \mathbb{Q})$. -/
public theorem div_add_inv_div_eq [hP : IsLehmerPair ζ η c₁ c₂] :
    η / ζ + ζ / η = (((c₁ : ℚ) / (c₂ : ℚ) - 2 : ℚ) : ℂ) := by
  have hζ : ζ ≠ 0 := zeta_ne_zero ζ η c₁ c₂
  have hη : η ≠ 0 := eta_ne_zero ζ η c₁ c₂
  push_cast
  rw [← hP.add_sq_eq, ← hP.mul_eq]
  field_simp [hζ, hη]
  ring

variable (c₁ c₂) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$, the root ratio $\eta / \zeta$ is algebraic over
$\mathbb{Q}$, annihilated by the monic quadratic $X^2 - (c_1 / c_2 - 2) X + 1 \in \mathbb{Q}[X]$. -/
public theorem isAlgebraic_eta_div_zeta [IsLehmerPair ζ η c₁ c₂] :
    IsAlgebraic ℚ (η / ζ) := by
  set a : ℚ := (c₁ : ℚ) / (c₂ : ℚ) - 2
  set p : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1
  have hp_ne : p ≠ 0 := by
    intro h0
    have hc2 : p.coeff 2 = 0 := by rw [h0]; simp
    have hc2_one : p.coeff 2 = 1 := by
      simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    linarith
  refine ⟨p, hp_ne, ?_⟩
  have hζ : ζ ≠ 0 := zeta_ne_zero ζ η c₁ c₂
  have hη : η ≠ 0 := eta_ne_zero ζ η c₁ c₂
  have htrace : (a : ℂ) = η / ζ + ζ / η := (div_add_inv_div_eq (ζ := ζ) (η := η)
    (c₁ := c₁) (c₂ := c₂)).symm
  simp only [p, map_add, map_sub, map_pow, map_mul, map_one, Polynomial.aeval_X,
    Polynomial.aeval_C, eq_ratCast]
  rw [htrace]
  field_simp [hζ, hη]
  ring

variable (c₁ c₂) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and every integer $d \ge 1$, the root ratio
satisfies $(\eta / \zeta)^d \ne 1$. -/
public theorem eta_div_zeta_pow_ne_one [hP : IsLehmerPair ζ η c₁ c₂] {d : ℕ} (hd : 1 ≤ d) :
    (η / ζ) ^ d ≠ 1 := by
  intro hpow
  apply hP.div_pow_ne_one hd
  rw [← inv_div, inv_pow, hpow, inv_one]

end IsLehmerPair

/-- First complex root $\zeta = (1 + i\sqrt{7}) / 2$ of the unit-circle Lehmer pair with
parameters $(c_1, c_2) = (1, 2)$. -/
@[expose]
public noncomputable def unitCircleLehmerZeta : ℂ :=
  ((1 : ℝ) + Complex.I * Real.sqrt 7) / 2

/-- Definitional unfolding of `unitCircleLehmerZeta`. -/
public theorem unitCircleLehmerZeta_def :
    unitCircleLehmerZeta = ((1 : ℝ) + Complex.I * Real.sqrt 7) / 2 := rfl

/-- Conjugate complex root $\eta = (1 - i\sqrt{7}) / 2$ of the unit-circle Lehmer pair with
parameters $(c_1, c_2) = (1, 2)$. -/
@[expose]
public noncomputable def unitCircleLehmerEta : ℂ :=
  ((1 : ℝ) - Complex.I * Real.sqrt 7) / 2

/-- Definitional unfolding of `unitCircleLehmerEta`. -/
public theorem unitCircleLehmerEta_def :
    unitCircleLehmerEta = ((1 : ℝ) - Complex.I * Real.sqrt 7) / 2 := rfl

/-- The complex conjugate roots `unitCircleLehmerZeta` and `unitCircleLehmerEta` have equal
modulus, so their ratio lies on the unit circle. -/
public theorem norm_unitCircleLehmerEta_eq_norm_zeta :
    ‖unitCircleLehmerEta‖ = ‖unitCircleLehmerZeta‖ := by
  have hconj : starRingEnd ℂ unitCircleLehmerZeta = unitCircleLehmerEta := by
    rw [unitCircleLehmerZeta_def, unitCircleLehmerEta_def]
    simp [sub_eq_add_neg, map_ofNat]
  rw [← hconj, Complex.norm_conj]

/-- Non-vacuity witness for the unit-circle regime:
$\bigl((1 + i\sqrt{7}) / 2, (1 - i\sqrt{7}) / 2, 1, 2\bigr)$ satisfies `IsLehmerPair` with
$\|\eta\| = \|\zeta\|$. -/
public theorem isLehmerPair_unitCircleLehmer :
    IsLehmerPair unitCircleLehmerZeta unitCircleLehmerEta 1 2 := by
  have hs7_sq : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have hadd_sq : (unitCircleLehmerZeta + unitCircleLehmerEta) ^ 2 = (1 : ℂ) := by
    rw [unitCircleLehmerZeta_def, unitCircleLehmerEta_def]
    push_cast
    ring
  have hmul : unitCircleLehmerZeta * unitCircleLehmerEta = (2 : ℂ) := by
    rw [unitCircleLehmerZeta_def, unitCircleLehmerEta_def]
    calc
      (((1 : ℝ) + Complex.I * Real.sqrt 7) / 2) * (((1 : ℝ) - Complex.I * Real.sqrt 7) / 2)
        = (1 - Complex.I ^ 2 * ((Real.sqrt 7 : ℝ) : ℂ) ^ 2) / 4 := by push_cast; ring
      _ = (2 : ℂ) := by rw [Complex.I_sq, hs7_sq]; norm_num
  have hζ_ne : unitCircleLehmerZeta ≠ 0 :=
    left_ne_zero_of_mul (hmul.symm ▸ two_ne_zero)
  have hη_ne : unitCircleLehmerEta ≠ 0 :=
    right_ne_zero_of_mul (hmul.symm ▸ two_ne_zero)
  refine ⟨by simpa using hadd_sq, by simpa using hmul, by decide, by decide, by decide,
    norm_unitCircleLehmerEta_eq_norm_zeta.le, fun {m} hm hpow ↦ ?_⟩
  set z : ℂ := unitCircleLehmerZeta / unitCircleLehmerEta
  have hz_int : IsIntegral ℤ z := by
    refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [hpow]
  have hz_inv_eq : z⁻¹ = z ^ (m - 1) := by
    have hmul_z : z * z ^ (m - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hm, hpow]
    exact (eq_inv_of_mul_eq_one_right hmul_z).symm
  have hz_inv_int : IsIntegral ℤ z⁻¹ := hz_inv_eq ▸ hz_int.pow (m - 1)
  have hsum_eq : z + z⁻¹ = ((-3 / 2 : ℚ) : ℂ) := by
    have hinv : z⁻¹ = unitCircleLehmerEta / unitCircleLehmerZeta := inv_div _ _
    rw [hinv]
    dsimp [z]
    push_cast
    have h1 : unitCircleLehmerZeta ^ 2 + unitCircleLehmerEta ^ 2 =
        (unitCircleLehmerZeta + unitCircleLehmerEta) ^ 2 -
          2 * (unitCircleLehmerZeta * unitCircleLehmerEta) := by ring
    field_simp [hζ_ne, hη_ne]
    rw [h1, hadd_sq, hmul]
    norm_num
  have hrat_complex : IsIntegral ℤ ((-3 / 2 : ℚ) : ℂ) := hsum_eq ▸ hz_int.add hz_inv_int
  have hrat : IsIntegral ℤ (-3 / 2 : ℚ) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp hrat_complex
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  have h2n : (2 * n : ℚ) = -3 := by
    have h1 : (n : ℚ) = -3 / 2 := hn
    linarith
  have h2n_int : (2 * n : ℤ) = -3 := by exact_mod_cast h2n
  omega

/-- For an integer quadratic $X^2 - a_1 X - a_2$ with $a_1 \ne 0$ and positive discriminant
$a_1^2 + 4 a_2 > 0$, any ordered pair of complex characteristic roots $\|\beta\| \le \|\alpha\|$
satisfies strict modulus dominance $\|\beta\| < \|\alpha\|$. -/
public theorem norm_charRoot_lt_of_disc_pos {a₁ a₂ : ℤ} {α β : ℂ} (ha₁ : a₁ ≠ 0)
    (hdisc : 0 < a₁ ^ 2 + 4 * a₂) (hsum : α + β = (a₁ : ℂ)) (hprod : α * β = -(a₂ : ℂ))
    (hnorm : ‖β‖ ≤ ‖α‖) : ‖β‖ < ‖α‖ := by
  set D : ℝ := ((a₁ ^ 2 + 4 * a₂ : ℤ) : ℝ)
  have hD_pos : 0 < D := Int.cast_pos.mpr hdisc
  set r : ℝ := Real.sqrt D
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hD_pos
  have hr_sq : r ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hsub_sq : (α - β) ^ 2 = (r : ℂ) ^ 2 := by
    have h1 : (α - β) ^ 2 = (α + β) ^ 2 - 4 * (α * β) := by ring
    rw [h1, hsum, hprod]
    have h2 : ((r ^ 2 : ℝ) : ℂ) = ((a₁ ^ 2 + 4 * a₂ : ℤ) : ℂ) := by
      rw [hr_sq]
      norm_cast
    rw [← Complex.ofReal_pow, h2]
    push_cast
    ring
  have hsub_or : α - β = (r : ℂ) ∨ α - β = -(r : ℂ) := sq_eq_sq_iff_eq_or_eq_neg.mp hsub_sq
  have hne : ‖β‖ ≠ ‖α‖ := by
    rcases hsub_or with hsub | hsub
    · have hα : α = (((a₁ : ℝ) + r) / 2 : ℝ) := by
        push_cast
        linear_combination (hsum + hsub) / 2
      have hβ : β = (((a₁ : ℝ) - r) / 2 : ℝ) := by
        push_cast
        linear_combination (hsum - hsub) / 2
      intro heq
      have hsq : ‖α‖ ^ 2 - ‖β‖ ^ 2 = (a₁ : ℝ) * r := by
        rw [hα, hβ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        ring
      have h0 : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 0 := by rw [heq, sub_self]
      have ha₁_ne : (a₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha₁
      exact mul_ne_zero ha₁_ne hr_pos.ne' (hsq.symm.trans h0)
    · have hα : α = (((a₁ : ℝ) - r) / 2 : ℝ) := by
        push_cast
        linear_combination (hsum + hsub) / 2
      have hβ : β = (((a₁ : ℝ) + r) / 2 : ℝ) := by
        push_cast
        linear_combination (hsum - hsub) / 2
      intro heq
      have hsq : ‖α‖ ^ 2 - ‖β‖ ^ 2 = -((a₁ : ℝ) * r) := by
        rw [hα, hβ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        ring
      have h0 : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 0 := by rw [heq, sub_self]
      have ha₁_ne : (a₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha₁
      exact neg_ne_zero.mpr (mul_ne_zero ha₁_ne hr_pos.ne') (hsq.symm.trans h0)
  exact lt_of_le_of_ne hnorm hne

/-- If $\beta \ne 0$ and $\|\beta\| < \|\alpha\|$, then $(\alpha / \beta)^m \ne 1$ for every
integer $m \ge 1$. -/
public theorem div_pow_ne_one_of_norm_lt {α β : ℂ} (hβ : β ≠ 0) (hlt : ‖β‖ < ‖α‖) {m : ℕ}
    (hm : 1 ≤ m) : (α / β) ^ m ≠ 1 := by
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hdiv : 1 < ‖α / β‖ := by
    rw [norm_div, one_lt_div hβ_pos]
    exact hlt
  intro hpow
  have h1 : 1 < ‖(α / β) ^ m‖ := by
    rw [norm_pow]
    exact one_lt_pow₀ hdiv (by omega)
  rw [hpow, norm_one] at h1
  exact lt_irrefl 1 h1

end RootRatioAndWitnesses

section UnitCircleBakerCorollaries

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (c₁ c₂) in
/-- Unconditional logarithmic bound on $\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr|$ for every Lehmer
pair $(\zeta, \eta, c_1, c_2)$: there exists a constant $C_0 > 0$ such that
$\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr| \le C_0 \log(d + 1)$ for all $d \ge 1$. When
$\|\eta\| < \|\zeta\|$ this follows from the elementary open-disk bound; when $\|\eta\| = \|\zeta\|$
it follows from the multiplicative Baker–Wüstholz lower bound over $\mathbb{Q}(\eta / \zeta)$. -/
@[megatheorem_corollary]
public theorem exists_abs_log_norm_one_sub_div_pow_le [hP : IsLehmerPair ζ η c₁ c₂] :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ d : ℕ, 1 ≤ d →
      |Real.log ‖1 - (η / ζ) ^ d‖| ≤ C₀ * Real.log ((d : ℝ) + 1) := by
  rcases lt_or_eq_of_le hP.norm_eta_le_norm_zeta with hlt | heq
  · exact exists_abs_log_norm_one_sub_div_pow_le_of_norm_lt c₁ c₂ hlt
  · set z : ℂ := η / ζ
    have hζ_ne : ζ ≠ 0 := zeta_ne_zero ζ η c₁ c₂
    have hη_ne : η ≠ 0 := eta_ne_zero ζ η c₁ c₂
    have hz_ne : z ≠ 0 := div_ne_zero hη_ne hζ_ne
    have hz_norm : ‖z‖ = 1 := by
      dsimp [z]
      rw [norm_div, heq, div_self (norm_ne_zero_iff.mpr hζ_ne)]
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({z} : Set ℂ)
    have hz_int : IsIntegral ℚ z := (isAlgebraic_eta_div_zeta c₁ c₂).isIntegral
    have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hz_int
    have : NumberField K := NumberField.mk
    let zK : K := ⟨z, IntermediateField.subset_adjoin ℚ ({z} : Set ℂ) rfl⟩
    let σ : K →+* ℂ := K.val.toRingHom
    have hσ_zK : σ zK = z := rfl
    have hzK_ne : zK ≠ 0 := fun h0 ↦ hz_ne (by rw [← hσ_zK, h0, map_zero])
    let α : Fin 1 → K := ![zK]
    have hα : ∀ i : Fin 1, α i ≠ 0 := fun i ↦ by fin_cases i; exact hzK_ne
    set C : ℝ := NumberField.bakerWustholzMultConst σ α
    have hC_ge1 : 1 ≤ C := NumberField.one_le_bakerWustholzMultConst σ α
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let C₀ : ℝ := C * (1 / Real.log 2 + 1)
    have hC₀_ge1 : 1 ≤ C₀ := by
      have hfac : 1 ≤ 1 / Real.log 2 + 1 := by linarith [one_div_pos.mpr hlog2]
      exact one_le_mul_of_one_le_of_one_le hC_ge1 hfac
    have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge1
    refine ⟨C₀, hC₀_pos, fun d hd ↦ ?_⟩
    let b : Fin 1 → ℤ := ![(d : ℤ)]
    have hprod_eq : (∏ i : Fin 1, σ (α i) ^ b i) = z ^ d := by
      simp [α, b, hσ_zK]
    have hprod_ne : (∏ i : Fin 1, σ (α i) ^ b i) ≠ 1 := by
      rw [hprod_eq]
      exact eta_div_zeta_pow_ne_one c₁ c₂ hd
    have hBW := NumberField.bakerWustholz_norm_prod_zpow_sub_one σ α hα b hprod_ne
    have hsup : (Finset.univ.sup fun i : Fin 1 ↦ (b i).natAbs) = d := by
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
      rw [huniv, Finset.sup_singleton]
      simp [b]
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hmax :
        max (1 : ℝ) ((Finset.univ.sup fun i : Fin 1 ↦ (b i).natAbs : ℕ) : ℝ) = (d : ℝ) := by
      rw [hsup, max_eq_right hd_ge1]
    rw [hprod_eq, hmax, norm_sub_rev] at hBW
    have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd_ge1
    have hed_pos : 0 < Real.exp 1 * (d : ℝ) := mul_pos (Real.exp_pos 1) hd_pos
    have hnorm_pos : 0 < ‖1 - z ^ d‖ :=
      (Real.rpow_pos_of_pos hed_pos (-C)).trans_le hBW
    have hnorm_le2 : ‖1 - z ^ d‖ ≤ 2 := by
      calc
        ‖(1 : ℂ) - z ^ d‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ d‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ ^ d := by rw [norm_one, norm_pow]
        _ = 2 := by rw [hz_norm, one_pow]; norm_num
    have hlog_lb : -C * (1 + Real.log (d : ℝ)) ≤ Real.log ‖1 - z ^ d‖ := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hed_pos (-C)) hBW
      rw [Real.log_rpow hed_pos, Real.log_mul (Real.exp_pos 1).ne' hd_pos.ne',
        Real.log_exp] at h1
      linarith
    have hlog_ub : Real.log ‖1 - z ^ d‖ ≤ Real.log 2 := Real.log_le_log hnorm_pos hnorm_le2
    have hlog2_le : Real.log 2 ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_le_log zero_lt_two (by linarith)
    have hlogd_le : Real.log (d : ℝ) ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_le_log hd_pos (by linarith)
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log ((d : ℝ) + 1) := by
      calc
        (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ (1 / Real.log 2) * Real.log ((d : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlog2_le (one_div_pos.mpr hlog2).le
    have hsum_le : 1 + Real.log (d : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log ((d : ℝ) + 1) := by
      linarith
    have hC_mul_le : C * (1 + Real.log (d : ℝ)) ≤ C₀ * Real.log ((d : ℝ) + 1) := by
      dsimp [C₀]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_le (zero_le_one.trans hC_ge1)
    have hlog_nn : 0 ≤ Real.log ((d : ℝ) + 1) := hlog2.le.trans hlog2_le
    refine abs_le.mpr ⟨by linarith, ?_⟩
    calc
      Real.log ‖1 - z ^ d‖ ≤ Real.log 2 := hlog_ub
      _ ≤ Real.log ((d : ℝ) + 1) := hlog2_le
      _ ≤ C₀ * Real.log ((d : ℝ) + 1) := le_mul_of_one_le_left hlog_nn hC₀_ge1

variable (c₁ c₂) in
/-- Unconditional Euler totient asymptotic and linear totient upper bound for the rank-fiber
von Mangoldt sum of any Lehmer pair $(\zeta, \eta, c_1, c_2)$ (whether $\|\eta\| < \|\zeta\|$ or
$\|\eta\| = \|\zeta\|$): there exist constants $C_1 > 0$ and $C_2 > 0$ such that for every integer
$r \ge 1$,
$\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \varphi(r) \log \|\zeta\|\bigr| \le
C_1\, \tau(r) \log(r + 1)$ and $\Sigma_{\Lambda}(c_1, c_2; r) \le C_2\, \varphi(r)$. -/
@[megatheorem_corollary]
public theorem exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le
    [IsLehmerPair ζ η c₁ c₂] :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ r : ℕ, 1 ≤ r →
      |lehmerRankVonMangoldtSum c₁ c₂ r - (r.totient : ℝ) * Real.log ‖ζ‖| ≤
        C₁ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) ∧
      lehmerRankVonMangoldtSum c₁ c₂ r ≤ C₂ * (r.totient : ℝ) :=
  exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le_of_exists_bound
    (ζ := ζ) (η := η) c₁ c₂ (exists_abs_log_norm_one_sub_div_pow_le c₁ c₂)

-- Non-vacuity witness 1: the unit-circle Lehmer pair `((1 + i√7) / 2, (1 - i√7) / 2, 1, 2)`
-- satisfies `‖η‖ = ‖ζ‖` and realizes the algebraicity and non-torsion lemmas.
example :
    IsAlgebraic ℚ (unitCircleLehmerEta / unitCircleLehmerZeta) ∧
      ‖unitCircleLehmerEta‖ = ‖unitCircleLehmerZeta‖ ∧
      (unitCircleLehmerEta / unitCircleLehmerZeta) ^ 3 ≠ 1 := by
  have : IsLehmerPair unitCircleLehmerZeta unitCircleLehmerEta 1 2 := isLehmerPair_unitCircleLehmer
  exact ⟨isAlgebraic_eta_div_zeta 1 2, norm_unitCircleLehmerEta_eq_norm_zeta,
    eta_div_zeta_pow_ne_one 1 2 (by decide)⟩

-- Non-vacuity witness 2: the Fibonacci characteristic roots satisfy `a₁ = 1 ≠ 0` and positive
-- discriminant `1^2 + 4 * 1 = 5 > 0`, realizing `norm_charRoot_lt_of_disc_pos` and
-- `div_pow_ne_one_of_norm_lt`.
example :
    ‖fibLehmerEta‖ < ‖fibLehmerZeta‖ ∧ (fibLehmerZeta / fibLehmerEta) ^ 5 ≠ 1 := by
  have hsum : fibLehmerZeta + fibLehmerEta = ((1 : ℤ) : ℂ) := by
    rw [fibLehmerZeta_def, fibLehmerEta_def]
    push_cast
    ring
  have hprod : fibLehmerZeta * fibLehmerEta = -((1 : ℤ) : ℂ) := by
    simpa using IsLehmerPair.mul_eq (ζ := fibLehmerZeta) (η := fibLehmerEta) (c₁ := 1) (c₂ := -1)
  have hlt : ‖fibLehmerEta‖ < ‖fibLehmerZeta‖ :=
    norm_charRoot_lt_of_disc_pos (a₁ := 1) (a₂ := 1) (by decide) (by decide) hsum hprod
      (IsLehmerPair.norm_eta_le_norm_zeta (ζ := fibLehmerZeta) (η := fibLehmerEta)
        (c₁ := 1) (c₂ := -1))
  exact ⟨hlt, div_pow_ne_one_of_norm_lt
    (IsLehmerPair.eta_ne_zero fibLehmerZeta fibLehmerEta 1 (-1)) hlt (by decide)⟩

end IsLehmerPair

end UnitCircleBakerCorollaries
