module

public import PaperLib.NumberTheory.ModularForms.EtaQuotientCusp
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bundled Newman–Ligozat Eta Quotients and Computable Logarithmic-Derivative $q$-Expansions

This module builds on `PaperLib.NumberTheory.ModularForms.EtaQuotient` and
`PaperLib.NumberTheory.ModularForms.EtaQuotientCusp` to provide:

1. **Bundled Newman–Ligozat modular and cusp forms on $\Gamma_0(N)$**:
   - `ModularForm.etaQuotientInftyOrder`, `ModularForm.ligozatCuspOrder_self`,
     `ModularForm.etaQuotientInftyOrder_nonneg_of_cuspOrder`,
     `ModularForm.etaQuotientInftyOrder_pos_of_cuspOrder`;
   - `ModularForm.isSquare_etaQuotientDisc_of_even_of_rat`: equivalence from rational squareness of
     $\prod_{\delta \mid N} \delta^{r_\delta}$ at even weight $k$ to integral squareness of
     `ModularForm.etaQuotientDisc r N k`;
   - `ModularForm.etaQuotientForm` and `CuspForm.etaQuotient`: bundled weight-$k$ modular and cusp
     forms on $\Gamma_0(N)$.
2. **Formal integral logarithmic-derivative recurrence and polynomial-time certificate verifiers**:
   - `ModularForm.eulerPartialProd`, `ModularForm.eulerSeries`,
     `ModularForm.etaQuotientUnitSeries`, `ModularForm.etaQuotientIntSeries`, and
     `ModularForm.etaQuotientIntSeries_eq_etaQuotientSeries`;
   - `ModularForm.etaQuotientDivisors`, `ModularForm.etaQuotientSigma1`,
     `ModularForm.etaQuotientLogWeight`, `ModularForm.etaQuotientDot`,
     `ModularForm.etaQuotientRevCoeffsAux`, `ModularForm.etaQuotientUnitCoeffs`,
     `ModularForm.etaQuotientCoeff`: fast computable integer Fourier coefficient evaluator via
     Euler's logarithmic-derivative recurrence;
   - `ModularForm.etaQuotientUnitSeries_coeff_eq_of_cert`,
     `ModularForm.etaQuotientIntSeries_coeff_eq_of_cert`: $O(M^2)$ certificate verifiers;
   - `ModularForm.qExpansion_etaQuotientForm`, `ModularForm.qExpansion_coeff_etaQuotientForm`,
     `CuspForm.qExpansion_etaQuotient`, `CuspForm.qExpansion_coeff_etaQuotient`, and leading-order
     theorems, proved under standard Lean axioms.

## Main declarations

- `ModularForm.etaQuotientInftyOrder`, `ModularForm.ligozatCuspOrder_self`,
  `ModularForm.isSquare_etaQuotientDisc_of_even_of_rat`, `ModularForm.etaQuotientForm`,
  `CuspForm.etaQuotient`.
- `ModularForm.eulerPartialProd`, `ModularForm.eulerSeries`, `ModularForm.etaQuotientUnitSeries`,
  `ModularForm.etaQuotientIntSeries`, `ModularForm.etaQuotientCoeff`,
  `ModularForm.etaQuotientUnitSeries_coeff_eq_of_cert`,
  `ModularForm.etaQuotientIntSeries_coeff_eq_of_cert`.
- `ModularForm.qExpansion_etaQuotient_eq_intSeries`,
  `ModularForm.qExpansion_coeff_etaQuotient_eq_coeff`,
  `ModularForm.qExpansion_etaQuotientForm`, `ModularForm.qExpansion_coeff_etaQuotientForm`,
  `CuspForm.qExpansion_etaQuotient`, `CuspForm.qExpansion_coeff_etaQuotient`.
-/

public section

open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup Topology
open UpperHalfPlane hiding I
open PaperLib.ModularForm
open scoped MatrixGroups ModularForm PowerSeries Real

namespace ModularForm

/-! ### 1. Order at $\infty$, Rational-Square Bridge, and Bundled Modular Eta Quotients -/

/-- Integer order formula at $\infty$ for an eta quotient $(N, r)$:
$v_\infty(N, r) = \bigl(\sum_{\delta \mid N} \delta r_\delta\bigr) / 24$. -/
@[expose] def etaQuotientInftyOrder (N : ℕ) (r : ℕ → ℤ) : ℤ :=
  (∑ δ ∈ N.divisors, (δ : ℤ) * r δ) / 24

/-- Definitional formula for `ModularForm.etaQuotientInftyOrder`. -/
theorem etaQuotientInftyOrder_def (N : ℕ) (r : ℕ → ℤ) :
    etaQuotientInftyOrder N r = (∑ δ ∈ N.divisors, (δ : ℤ) * r δ) / 24 :=
  (rfl)

/-- At $c = N$, Ligozat's cusp order `ligozatCuspOrder r N N` equals `etaQuotientInftyOrder N r`
whenever $24 \mid \sum_{\delta \mid N} \delta r_\delta$. -/
theorem ligozatCuspOrder_self {N : ℕ} (r : ℕ → ℤ)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ) :
    ligozatCuspOrder r N N = (etaQuotientInftyOrder N r : ℚ) := by
  have hsum : ∑ δ ∈ N.divisors, ((Nat.gcd δ N : ℚ) ^ 2 / (24 * (δ : ℚ))) * (r δ : ℚ) =
      ((∑ δ ∈ N.divisors, (δ : ℤ) * r δ : ℤ) : ℚ) / 24 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    have hgcd : Nat.gcd δ N = δ := Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hδ)
    have hδ0 : (δ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hδ).ne'
    rw [hgcd, Int.cast_mul, Int.cast_natCast]
    field_simp [hδ0]
  rw [ligozatCuspOrder_def, hsum]
  obtain ⟨m, hm⟩ := h1
  rw [etaQuotientInftyOrder_def, hm, Int.mul_ediv_cancel_left m (by decide : (24 : ℤ) ≠ 0)]
  push_cast
  ring

/-- Nonnegativity of `ligozatCuspOrder r N N` implies $0 \le v_\infty(N, r)$ when
$24 \mid \sum_{\delta \mid N} \delta r_\delta$. -/
theorem etaQuotientInftyOrder_nonneg_of_cuspOrder {N : ℕ} {r : ℕ → ℤ}
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (hc : 0 ≤ ligozatCuspOrder r N N) :
    0 ≤ etaQuotientInftyOrder N r := by
  rw [ligozatCuspOrder_self r h1] at hc
  exact_mod_cast hc

/-- Strict positivity of `ligozatCuspOrder r N N` implies $0 < v_\infty(N, r)$ when
$24 \mid \sum_{\delta \mid N} \delta r_\delta$. -/
theorem etaQuotientInftyOrder_pos_of_cuspOrder {N : ℕ} {r : ℕ → ℤ}
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (hc : 0 < ligozatCuspOrder r N N) :
    0 < etaQuotientInftyOrder N r := by
  rw [ligozatCuspOrder_self r h1] at hc
  exact_mod_cast hc

private lemma isSquare_int_of_nonneg_of_isSquare_rat {n : ℤ} (hn : 0 ≤ n)
    (hsq : IsSquare (n : ℚ)) : IsSquare n := by
  obtain ⟨x, hx⟩ := hsq
  have hq0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hmul : x * (x.den : ℚ) = (x.num : ℚ) :=
    (congrArg (· * (x.den : ℚ)) (Rat.num_div_den x)).symm.trans (div_mul_cancel₀ _ hq0)
  have hrat : (n.toNat : ℚ) * ((x.den ^ 2 : ℕ) : ℚ) = ((x.num.natAbs ^ 2 : ℕ) : ℚ) := by
    calc (n.toNat : ℚ) * ((x.den ^ 2 : ℕ) : ℚ)
        = (n : ℚ) * (x.den : ℚ) ^ 2 := by
            rw [show (n.toNat : ℚ) = (n : ℚ) by exact_mod_cast Int.toNat_of_nonneg hn]
            push_cast; rfl
      _ = (x * (x.den : ℚ)) ^ 2 := by rw [hx]; ring
      _ = (x.num : ℚ) ^ 2 := by rw [hmul]
      _ = ((x.num.natAbs ^ 2 : ℕ) : ℚ) := by simp
  have hnat : n.toNat * x.den ^ 2 = x.num.natAbs ^ 2 := by exact_mod_cast hrat
  have hdvd : x.den ^ 2 ∣ x.num.natAbs ^ 2 := ⟨n.toNat, by linarith⟩
  have hcop : Nat.Coprime (x.den ^ 2) (x.num.natAbs ^ 2) := x.reduced.symm.pow 2 2
  have hd1 : x.den ^ 2 = 1 := Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  rw [hd1, mul_one, sq] at hnat
  refine ⟨(x.num.natAbs : ℤ), ?_⟩
  have hcast : ((n.toNat : ℕ) : ℤ) = (x.num.natAbs : ℤ) * (x.num.natAbs : ℤ) := by
    exact_mod_cast hnat
  rwa [Int.toNat_of_nonneg hn] at hcast

/-- For even weight $k$, if $\prod_{\delta \mid N} \delta^{r_\delta} \in (\mathbb{Q}^\times)^2$,
then `ModularForm.etaQuotientDisc r N k` is a square in $\mathbb{Z}$. -/
theorem isSquare_etaQuotientDisc_of_even_of_rat {N : ℕ} {r : ℕ → ℤ} {k : ℤ}
    (hkeven : Even k) (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ)) :
    IsSquare (etaQuotientDisc r N k) := by
  have hsign : (-1 : ℤ) ^ k.natAbs = 1 := (Int.natAbs_even.mpr hkeven).neg_one_pow
  rw [etaQuotientDisc_def, hsign, one_mul]
  set D : ℤ := ∏ δ ∈ N.divisors, if r δ % 2 = 1 then (δ : ℤ) else 1
  have hD_nn : 0 ≤ D := Finset.prod_nonneg fun δ _ ↦ by
    split_ifs
    · exact Int.natCast_nonneg δ
    · exact zero_le_one
  set u : ℚ := ∏ δ ∈ N.divisors, (δ : ℚ) ^ (r δ / 2)
  have hu_ne : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun δ hδ ↦
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hδ).ne')
  have hrel : (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ) = u ^ 2 * (D : ℚ) := by
    dsimp only [u, D]
    rw [← Finset.prod_pow, Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ hδ ↦ ?_
    have hδ0 : (δ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hδ).ne'
    have hdiv : r δ = 2 * (r δ / 2) + r δ % 2 := by omega
    have hcases : r δ % 2 = 0 ∨ r δ % 2 = 1 := by omega
    conv_lhs => rw [hdiv, zpow_add₀ hδ0, mul_comm 2, _root_.zpow_mul, zpow_two]
    congr 1
    · ring
    · rcases hcases with hr | hr <;> rw [hr] <;> simp
  obtain ⟨q, hq⟩ := hsq
  refine isSquare_int_of_nonneg_of_isSquare_rat hD_nn ⟨q / u, ?_⟩
  have h1 : u ^ 2 * (D : ℚ) = q * q := hrel ▸ hq
  field_simp [hu_ne]
  linarith

/-- Bundled Newman–Ligozat modular eta quotient in $M_k(\Gamma_0(N))$. -/
noncomputable def etaQuotientForm (N : ℕ) (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 ≤ ligozatCuspOrder r N d) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) k where
  toFun := etaQuotient r N
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact etaQuotient_slash_Gamma0_of_isSquare ⟨hN, hk, h1, h2⟩
      (isSquare_etaQuotientDisc_of_even_of_rat hkeven hsq) hγ
  holo' := etaQuotient_mdifferentiable r N
  bdd_at_cusps' hc_cusp := by
    let _ : NeZero N := ⟨hN⟩
    exact etaQuotient_isBoundedAt_cusps hk hc
      (hc_cusp.mono (Subgroup.map_le_range (mapGL ℝ) (Gamma0 N)))

/-- Coercion of `ModularForm.etaQuotientForm` to a function on $\mathbb{H}$. -/
@[simp]
theorem coe_etaQuotientForm {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 ≤ ligozatCuspOrder r N d) :
    (⇑(etaQuotientForm N hN r k hk hkeven h1 h2 hsq hc) : ℍ → ℂ) = etaQuotient r N := by
  rfl

/-! ### 2. Formal Integral Euler and Eta-Quotient Power Series -/

/-- The finite truncated Euler product $\prod_{m=0}^{M-1} (1 - X^{\delta(m+1)})$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def eulerPartialProd (δ M : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (δ * (m + 1)))

/-- Definitional formula for `ModularForm.eulerPartialProd`. -/
theorem eulerPartialProd_def (δ M : ℕ) :
    eulerPartialProd δ M =
      ∏ m ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (δ * (m + 1))) :=
  (rfl)

/-- For $\delta > 0$, the finite truncated Euler product has constant coefficient $1$. -/
theorem constantCoeff_eulerPartialProd {δ : ℕ} (hδ : 0 < δ) (M : ℕ) :
    PowerSeries.constantCoeff (eulerPartialProd δ M) = 1 := by
  rw [eulerPartialProd_def, map_prod]
  refine Finset.prod_eq_one fun m _ ↦ ?_
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (Nat.mul_ne_zero hδ.ne' (Nat.succ_ne_zero m)), sub_zero]

private lemma eulerPartialProd_coeff_eq_of_lt {δ M₁ M₂ n : ℕ}
    (h1 : n < δ * (M₁ + 1)) (h12 : M₁ ≤ M₂) :
    (eulerPartialProd δ M₁).coeff n = (eulerPartialProd δ M₂).coeff n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih, ← add_assoc]
    conv_rhs => rw [eulerPartialProd_def, Finset.prod_range_succ, ← eulerPartialProd_def]
    have hlt : n < δ * (M₁ + d + 1) :=
      lt_of_lt_of_le h1 (Nat.mul_le_mul_left δ (by omega))
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow',
      ite_eq_right_iff.mpr (fun hs ↦ absurd hs (not_le.mpr hlt)), sub_zero]

/-- The formal integral Euler power series $\prod_{m=1}^{\infty} (1 - X^{\delta m})$ in
$\mathbb{Z}\llbracket X \rrbracket$, defined degree by degree from its stabilizing finite
partial products. -/
noncomputable def eulerSeries (δ : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (eulerPartialProd δ n).coeff n

/-- Definitional formula for `ModularForm.eulerSeries`. -/
theorem eulerSeries_def (δ : ℕ) :
    eulerSeries δ = PowerSeries.mk fun n ↦ (eulerPartialProd δ n).coeff n :=
  (rfl)

/-- The constant coefficient of `ModularForm.eulerSeries` is $1$. -/
@[simp]
theorem constantCoeff_eulerSeries (δ : ℕ) :
    PowerSeries.constantCoeff (eulerSeries δ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, eulerSeries_def, PowerSeries.coeff_mk,
    eulerPartialProd_def, Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- For $\delta > 0$ and $n \le M$, the $n$-th coefficient of `ModularForm.eulerSeries` agrees
with that of `ModularForm.eulerPartialProd δ M`. -/
theorem eulerSeries_coeff_eq_partialProd {δ M n : ℕ} (hδ : 0 < δ) (hn : n ≤ M) :
    (eulerSeries δ).coeff n = (eulerPartialProd δ M).coeff n := by
  rw [eulerSeries_def, PowerSeries.coeff_mk]
  exact eulerPartialProd_coeff_eq_of_lt
    (lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_left (n + 1) hδ)) hn

private lemma eulerSeries_eq_eulerProductUnit {δ : ℕ} (hδ : δ ≠ 0) :
    eulerSeries δ = (eulerProductUnit δ hδ).val := by
  rw [eulerProductUnit_val]
  ext n
  have hpos : 0 < δ := Nat.pos_of_ne_zero hδ
  have hexp : PowerSeries.expand δ hδ
      (∏ m ∈ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1))) =
      eulerPartialProd δ n := by
    rw [eulerPartialProd_def, map_prod]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [eulerSeries_coeff_eq_partialProd hpos le_rfl, ← hexp, PowerSeries.coeff_expand,
    PowerSeries.coeff_expand]
  split_ifs with hdvd
  · exact (coeff_eulerProductSeries_eq_finset (Nat.div_le_self n δ)).symm
  · rfl

/-- The unit-constant-term integral formal power series
$\prod_{\delta \mid N} \bigl(\prod_{m=1}^{\infty} (1 - X^{\delta m})\bigr)^{r_\delta}
\in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def etaQuotientUnitSeries (N : ℕ) (r : ℕ → ℤ) : PowerSeries ℤ :=
  ∏ δ ∈ N.divisors,
    if 0 ≤ r δ then eulerSeries δ ^ (r δ).toNat
    else PowerSeries.invOfUnit (eulerSeries δ) 1 ^ (-r δ).toNat

/-- Definitional formula for `ModularForm.etaQuotientUnitSeries`. -/
theorem etaQuotientUnitSeries_def (N : ℕ) (r : ℕ → ℤ) :
    etaQuotientUnitSeries N r =
      ∏ δ ∈ N.divisors,
        if 0 ≤ r δ then eulerSeries δ ^ (r δ).toNat
        else PowerSeries.invOfUnit (eulerSeries δ) 1 ^ (-r δ).toNat :=
  (rfl)

/-- The constant coefficient of `ModularForm.etaQuotientUnitSeries` is $1$. -/
@[simp]
theorem constantCoeff_etaQuotientUnitSeries (N : ℕ) (r : ℕ → ℤ) :
    PowerSeries.constantCoeff (etaQuotientUnitSeries N r) = 1 := by
  rw [etaQuotientUnitSeries_def, map_prod]
  refine Finset.prod_eq_one fun δ _ ↦ ?_
  split_ifs
  · rw [map_pow, constantCoeff_eulerSeries, one_pow]
  · rw [map_pow, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one, one_pow]

/-- The formal integral $q$-expansion of the eta quotient associated to $(N, r)$:
$X^{\max(0, v_\infty(N, r))} \prod_{\delta \mid N}
\bigl(\prod_{m=1}^{\infty} (1 - X^{\delta m})\bigr)^{r_\delta}
\in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def etaQuotientIntSeries (N : ℕ) (r : ℕ → ℤ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ (etaQuotientInftyOrder N r).toNat *
    etaQuotientUnitSeries N r

/-- Definitional formula for `ModularForm.etaQuotientIntSeries`. -/
theorem etaQuotientIntSeries_def (N : ℕ) (r : ℕ → ℤ) :
    etaQuotientIntSeries N r =
      (PowerSeries.X : PowerSeries ℤ) ^ (etaQuotientInftyOrder N r).toNat *
        etaQuotientUnitSeries N r :=
  (rfl)

/-- All coefficients of `ModularForm.etaQuotientIntSeries` below $v_\infty(N, r)$ vanish. -/
theorem etaQuotientIntSeries_coeff_eq_zero_of_lt {N : ℕ} {r : ℕ → ℤ} {n : ℕ}
    (hn : n < (etaQuotientInftyOrder N r).toNat) :
    (etaQuotientIntSeries N r).coeff n = 0 := by
  rw [etaQuotientIntSeries_def, PowerSeries.coeff_X_pow_mul',
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hn))]

/-- The leading coefficient of `ModularForm.etaQuotientIntSeries` at $v_\infty(N, r)$ is $1$. -/
@[simp]
theorem etaQuotientIntSeries_coeff_inftyOrder (N : ℕ) (r : ℕ → ℤ) :
    (etaQuotientIntSeries N r).coeff (etaQuotientInftyOrder N r).toNat = 1 := by
  have h := PowerSeries.coeff_X_pow_mul (etaQuotientUnitSeries N r)
    (etaQuotientInftyOrder N r).toNat 0
  rw [zero_add, ← etaQuotientIntSeries_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_etaQuotientUnitSeries] at h
  exact h

/-- Shifting by $v_\infty(N, r)$ extracts coefficients of `ModularForm.etaQuotientUnitSeries`. -/
theorem etaQuotientIntSeries_coeff_add (N : ℕ) (r : ℕ → ℤ) (m : ℕ) :
    (etaQuotientIntSeries N r).coeff (m + (etaQuotientInftyOrder N r).toNat) =
      (etaQuotientUnitSeries N r).coeff m := by
  rw [etaQuotientIntSeries_def, PowerSeries.coeff_X_pow_mul]

/-! ### 3. Logarithmic-Derivative Recurrence and Fast Computable Evaluator -/

/-- Computable ascending list of positive divisors of $N$ (empty when $N = 0$). -/
@[expose] def etaQuotientDivisors (N : ℕ) : List ℕ :=
  if N = 0 then []
  else ((List.range N).map (· + 1)).filter fun δ ↦ N % δ == 0

/-- Computable sum of positive divisors $\sigma_1(m) = \sum_{d \mid m} d$ ($0$ when $m = 0$). -/
@[expose] def etaQuotientSigma1 (m : ℕ) : ℕ :=
  (etaQuotientDivisors m).foldl (· + ·) 0

/-- Computable logarithmic-derivative weight
$w_{N, r}(k) = \sum_{\delta \mid N,\, \delta \mid k} \delta\,r_\delta\,\sigma_1(k / \delta)$. -/
@[expose] def etaQuotientLogWeight (N : ℕ) (r : ℕ → ℤ) (k : ℕ) : ℤ :=
  (etaQuotientDivisors N).foldl
    (fun (acc : ℤ) (δ : ℕ) ↦
      if k % δ == 0 then acc + (δ : ℤ) * r δ * (etaQuotientSigma1 (k / δ) : ℤ) else acc) 0

/-- Tail-recursive integer dot product $\mathrm{acc} + \sum_i w_i c_i$. -/
@[expose] def etaQuotientDot : List ℤ → List ℤ → ℤ → ℤ
  | w :: ws, c :: cs, acc => etaQuotientDot ws cs (acc + w * c)
  | _, _, acc => acc

/-- Tail-recursive builder producing the reversed coefficient list $[c_{n + \text{fuel} - 1},
\dots, c_0]$ from precomputed logarithmic weights $ws = [w(1), \dots, w(M)]$. -/
@[expose] def etaQuotientRevCoeffsAux (ws : List ℤ) : ℕ → ℕ → List ℤ → List ℤ
  | 0, _, rev => rev
  | fuel + 1, n, rev =>
    let cn : ℤ := -(etaQuotientDot ws rev 0) / (n : ℤ)
    etaQuotientRevCoeffsAux ws fuel (n + 1) (cn :: rev)

/-- Computable list $[c_0, c_1, \dots, c_M]$ of coefficients of `ModularForm.etaQuotientUnitSeries`
up to degree $M$, via Euler's logarithmic-derivative recurrence. -/
@[expose] def etaQuotientUnitCoeffs (N : ℕ) (r : ℕ → ℤ) (M : ℕ) : List ℤ :=
  let ws := (List.range M).map fun i ↦ etaQuotientLogWeight N r (i + 1)
  (etaQuotientRevCoeffsAux ws M 1 [1]).reverse

/-- Computable $n$-th integer Fourier coefficient of the eta quotient associated to $(N, r)$. -/
@[expose] def etaQuotientCoeff (N : ℕ) (r : ℕ → ℤ) (n : ℕ) : ℤ :=
  let v :=
    (((etaQuotientDivisors N).foldl (fun (acc : ℤ) (δ : ℕ) ↦ acc + (δ : ℤ) * r δ) 0) / 24).toNat
  if n < v then 0
  else
    let m := n - v
    let ws := (List.range m).map fun i ↦ etaQuotientLogWeight N r (i + 1)
    match etaQuotientRevCoeffsAux ws m 1 [1] with
    | c :: _ => c
    | [] => 0

private lemma mem_etaQuotientDivisors_iff {N δ : ℕ} :
    δ ∈ etaQuotientDivisors N ↔ δ ∈ N.divisors := by
  by_cases hN : N = 0
  · subst hN; simp [etaQuotientDivisors]
  · simp only [etaQuotientDivisors, ite_eq_right_iff.mpr (fun h ↦ absurd h hN), List.mem_filter,
      List.mem_map, List.mem_range, beq_iff_eq, Nat.mem_divisors]
    refine ⟨?_, fun ⟨hdvd, _⟩ ↦ ?_⟩
    · rintro ⟨⟨_, _, rfl⟩, hm⟩; exact ⟨Nat.dvd_of_mod_eq_zero hm, hN⟩
    · have hpos : 0 < δ := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hN)
      have hle : δ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
      exact ⟨⟨δ - 1, by omega, by omega⟩, Nat.mod_eq_zero_of_dvd hdvd⟩

private lemma nodup_etaQuotientDivisors (N : ℕ) : (etaQuotientDivisors N).Nodup := by
  by_cases hN : N = 0
  · subst hN; simp [etaQuotientDivisors]
  · simp only [etaQuotientDivisors, ite_eq_right_iff.mpr (fun h ↦ absurd h hN)]
    exact (List.nodup_range.map fun _ _ h ↦ Nat.succ.inj h).filter _

private lemma etaQuotientDivisors_toFinset (N : ℕ) :
    (etaQuotientDivisors N).toFinset = N.divisors := by
  ext δ; rw [List.mem_toFinset, mem_etaQuotientDivisors_iff]

private lemma foldl_add_eq_sum {α β : Type*} [AddCommMonoid β] (f : α → β) (a : β) (l : List α) :
    l.foldl (fun acc x ↦ acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

private lemma etaQuotientDivisors_sum_eq (N : ℕ) (r : ℕ → ℤ) :
    (etaQuotientDivisors N).foldl (fun (acc : ℤ) (δ : ℕ) ↦ acc + (δ : ℤ) * r δ) 0 =
      ∑ δ ∈ N.divisors, (δ : ℤ) * r δ := by
  rw [foldl_add_eq_sum (fun δ : ℕ ↦ (δ : ℤ) * r δ), zero_add,
    ← etaQuotientDivisors_toFinset N, ← List.sum_toFinset _ (nodup_etaQuotientDivisors N)]

private lemma etaQuotientSigma1_eq (m : ℕ) :
    etaQuotientSigma1 m = ∑ d ∈ m.divisors, d := by
  rw [etaQuotientSigma1, foldl_add_eq_sum (fun d : ℕ ↦ d), zero_add,
    ← etaQuotientDivisors_toFinset m, ← List.sum_toFinset _ (nodup_etaQuotientDivisors m)]

private lemma etaQuotientLogWeight_eq (N : ℕ) (r : ℕ → ℤ) (k : ℕ) :
    etaQuotientLogWeight N r k =
      ∑ δ ∈ N.divisors,
        if δ ∣ k then (δ : ℤ) * r δ * (∑ d ∈ (k / δ).divisors, (d : ℤ)) else 0 := by
  have hstep : ∀ (l : List ℕ) (a : ℤ),
      l.foldl (fun (acc : ℤ) (δ : ℕ) ↦
        if k % δ == 0 then acc + (δ : ℤ) * r δ * (etaQuotientSigma1 (k / δ) : ℤ) else acc) a =
      l.foldl (fun (acc : ℤ) (δ : ℕ) ↦
        acc + if δ ∣ k then (δ : ℤ) * r δ * (∑ d ∈ (k / δ).divisors, (d : ℤ)) else 0) a := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons δ tl ih =>
      intro a
      rw [List.foldl_cons, List.foldl_cons]
      have harg : (if (k % δ == 0) = true then
            a + (δ : ℤ) * r δ * (etaQuotientSigma1 (k / δ) : ℤ) else a) =
          a + if δ ∣ k then (δ : ℤ) * r δ * (∑ d ∈ (k / δ).divisors, (d : ℤ)) else 0 := by
        simp only [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, etaQuotientSigma1_eq, Nat.cast_sum]
        split_ifs <;> ring
      rw [harg]
      exact ih _
  rw [etaQuotientLogWeight, hstep, foldl_add_eq_sum, zero_add,
    ← etaQuotientDivisors_toFinset N, ← List.sum_toFinset _ (nodup_etaQuotientDivisors N)]

private noncomputable def logDeriv (P : PowerSeries ℤ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) * PowerSeries.derivative P * PowerSeries.invOfUnit P 1

private lemma invOfUnit_unique {P Q : PowerSeries ℤ}
    (hP : PowerSeries.constantCoeff P = 1) (hPQ : P * Q = 1) :
    Q = PowerSeries.invOfUnit P 1 := by
  calc Q = (PowerSeries.invOfUnit P 1 * P) * Q := by rw [PowerSeries.invOfUnit_mul P 1 hP, one_mul]
    _ = PowerSeries.invOfUnit P 1 := by rw [mul_assoc, hPQ, mul_one]

/-- `ModularForm.etaQuotientIntSeries N r` coincides with `PaperLib.ModularForm.etaQuotientSeries`
at `v = (etaQuotientInftyOrder N r).toNat`. -/
theorem etaQuotientIntSeries_eq_etaQuotientSeries (N : ℕ) (r : ℕ → ℤ) :
    etaQuotientIntSeries N r = etaQuotientSeries r N (etaQuotientInftyOrder N r).toNat := by
  rw [etaQuotientIntSeries_def, etaQuotientSeries_def]
  congr 1
  rw [etaQuotientUnitSeries_def, ← Finset.prod_attach N.divisors]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  set u := eulerProductUnit d.1 (Nat.pos_of_mem_divisors d.2).ne'
  have hval : eulerSeries d.1 = u.val := eulerSeries_eq_eulerProductUnit _
  have hinv : PowerSeries.invOfUnit (eulerSeries d.1) 1 = (u⁻¹ : (PowerSeries ℤ)ˣ).val :=
    (invOfUnit_unique (constantCoeff_eulerSeries d.1) (by rw [hval]; exact u.mul_inv)).symm
  split_ifs with hr
  · conv_rhs => rw [← Int.toNat_of_nonneg hr, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [hval]
  · have hneg : r d.1 = -((-r d.1).toNat : ℤ) := by omega
    conv_rhs =>
      rw [hneg, _root_.zpow_neg, ← _root_.inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [hinv]

private lemma logDeriv_mul {P Q : PowerSeries ℤ}
    (hP : PowerSeries.constantCoeff P = 1) (hQ : PowerSeries.constantCoeff Q = 1) :
    logDeriv (P * Q) = logDeriv P + logDeriv Q := by
  have hPQ : PowerSeries.constantCoeff (P * Q) = 1 := by rw [map_mul, hP, hQ, mul_one]
  have hinv : PowerSeries.invOfUnit (P * Q) 1 =
      PowerSeries.invOfUnit P 1 * PowerSeries.invOfUnit Q 1 := by
    refine (invOfUnit_unique hPQ ?_).symm
    calc (P * Q) * (PowerSeries.invOfUnit P 1 * PowerSeries.invOfUnit Q 1)
        = (P * PowerSeries.invOfUnit P 1) * (Q * PowerSeries.invOfUnit Q 1) := by ring
      _ = 1 := by rw [PowerSeries.mul_invOfUnit P 1 hP, PowerSeries.mul_invOfUnit Q 1 hQ, mul_one]
  simp only [logDeriv, hinv, Derivation.leibniz, smul_eq_mul]
  calc PowerSeries.X * (P * PowerSeries.derivative Q + Q * PowerSeries.derivative P) *
          (PowerSeries.invOfUnit P 1 * PowerSeries.invOfUnit Q 1)
      = (P * PowerSeries.invOfUnit P 1) *
          (PowerSeries.X * PowerSeries.derivative Q * PowerSeries.invOfUnit Q 1) +
        (Q * PowerSeries.invOfUnit Q 1) *
          (PowerSeries.X * PowerSeries.derivative P * PowerSeries.invOfUnit P 1) := by ring
    _ = PowerSeries.X * PowerSeries.derivative P * PowerSeries.invOfUnit P 1 +
          PowerSeries.X * PowerSeries.derivative Q * PowerSeries.invOfUnit Q 1 := by
        rw [PowerSeries.mul_invOfUnit P 1 hP, PowerSeries.mul_invOfUnit Q 1 hQ, one_mul, one_mul,
          add_comm]

private lemma logDeriv_invOfUnit {P : PowerSeries ℤ} (hP : PowerSeries.constantCoeff P = 1) :
    logDeriv (PowerSeries.invOfUnit P 1) = -logDeriv P := by
  have hPi : PowerSeries.constantCoeff (PowerSeries.invOfUnit P 1) = 1 := by
    rw [PowerSeries.constantCoeff_invOfUnit]; rfl
  have h0 : logDeriv P + logDeriv (PowerSeries.invOfUnit P 1) = 0 := by
    rw [← logDeriv_mul hP hPi, PowerSeries.mul_invOfUnit P 1 hP, logDeriv,
      PowerSeries.derivative_one, mul_zero, zero_mul]
  exact eq_neg_of_add_eq_zero_right h0

private lemma logDeriv_pow {P : PowerSeries ℤ} (hP : PowerSeries.constantCoeff P = 1) (e : ℕ) :
    logDeriv (P ^ e) = (e : ℤ) • logDeriv P := by
  induction e with
  | zero => simp [logDeriv]
  | succ e ih =>
    rw [pow_succ, logDeriv_mul (by rw [map_pow, hP, one_pow]) hP, ih]
    push_cast; rw [add_zsmul, one_zsmul]

private lemma logDeriv_finset_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) :
    logDeriv (∏ i ∈ s, f i) = ∑ i ∈ s, logDeriv (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [logDeriv]
  | insert a t hat ih =>
    have ht : ∀ i ∈ t, PowerSeries.constantCoeff (f i) = 1 :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.sum_insert hat,
      logDeriv_mul (hf a (Finset.mem_insert_self a t))
        (by rw [map_prod]; exact Finset.prod_eq_one ht),
      ih ht]

private lemma coeff_neg_logDeriv_one_sub_X_pow {s k : ℕ} (hs : 0 < s) (hk : 0 < k) :
    (-logDeriv (1 - (PowerSeries.X : PowerSeries ℤ) ^ s)).coeff k =
      if s ∣ k then (s : ℤ) else 0 := by
  set G : PowerSeries ℤ := PowerSeries.mk fun j ↦ if s ∣ j then 1 else 0
  have hconst : PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℤ) ^ s) = 1 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hs.ne', sub_zero]
  have hmul : (1 - (PowerSeries.X : PowerSeries ℤ) ^ s) * G = 1 := by
    ext j
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    simp only [G, PowerSeries.coeff_mk]
    cases j with
    | zero => simp [Nat.not_le_of_lt hs]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases hle : s ≤ j + 1
      · simp only [hle, ↓reduceIte]
        have hiff : s ∣ j + 1 - s ↔ s ∣ j + 1 := Nat.dvd_sub_iff_left hle dvd_rfl
        by_cases hd : s ∣ j + 1
        · simp [hd, hiff.mpr hd]
        · simp [hd, show ¬ s ∣ j + 1 - s from fun h ↦ hd (hiff.mp h)]
      · simp only [hle, ↓reduceIte, sub_zero]
        have hnd : ¬ s ∣ j + 1 := fun h ↦ hle (Nat.le_of_dvd (Nat.succ_pos j) h)
        simp [hnd]
  have hinv := (invOfUnit_unique hconst hmul).symm
  have hderiv : PowerSeries.X * PowerSeries.derivative (1 - (PowerSeries.X : PowerSeries ℤ) ^ s) =
      -((s : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ s) := by
    rw [map_sub, PowerSeries.derivative_one, PowerSeries.derivative_pow, PowerSeries.derivative_X,
      mul_one, zero_sub, mul_neg]
    congr 1
    rw [zsmul_eq_mul, Int.cast_natCast, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hs]
  have hneg : -logDeriv (1 - (PowerSeries.X : PowerSeries ℤ) ^ s) =
      (s : ℤ) • ((PowerSeries.X : PowerSeries ℤ) ^ s * G) := by
    rw [logDeriv, hderiv, hinv, neg_mul, neg_neg, smul_mul_assoc]
  rw [hneg, map_zsmul, PowerSeries.coeff_X_pow_mul', smul_eq_mul]
  simp only [G, PowerSeries.coeff_mk]
  by_cases hle : s ≤ k
  · simp only [hle, ↓reduceIte]
    have hiff : s ∣ k - s ↔ s ∣ k := Nat.dvd_sub_iff_left hle dvd_rfl
    by_cases hd : s ∣ k
    · simp [hd, hiff.mpr hd]
    · simp [hd, show ¬ s ∣ k - s from fun h ↦ hd (hiff.mp h)]
  · have hnd : ¬ s ∣ k := fun h ↦ hle (Nat.le_of_dvd hk h)
    simp [hle, hnd]

private lemma seriesAgreeUpTo_mul {M : ℕ} {P₁ Q₁ P₂ Q₂ : PowerSeries ℤ}
    (h1 : ∀ k ≤ M, P₁.coeff k = Q₁.coeff k) (h2 : ∀ k ≤ M, P₂.coeff k = Q₂.coeff k) :
    ∀ k ≤ M, (P₁ * P₂).coeff k = (Q₁ * Q₂).coeff k := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma coeff_neg_logDeriv_eulerSeries {δ k : ℕ} (hδ : 0 < δ) (hk : 0 < k) :
    (-logDeriv (eulerSeries δ)).coeff k =
      if δ ∣ k then (δ : ℤ) * ∑ d ∈ (k / δ).divisors, (d : ℤ) else 0 := by
  have hP := constantCoeff_eulerSeries δ
  have hQ := constantCoeff_eulerPartialProd hδ k
  have hagree : ∀ j ≤ k, (eulerSeries δ).coeff j = (eulerPartialProd δ k).coeff j :=
    fun _ hj ↦ eulerSeries_coeff_eq_partialProd hδ hj
  have hinv_ag : ∀ j ≤ k, (PowerSeries.invOfUnit (eulerSeries δ) 1).coeff j =
      (PowerSeries.invOfUnit (eulerPartialProd δ k) 1).coeff j := by
    have h1 : ∀ j ≤ k,
        (PowerSeries.invOfUnit (eulerSeries δ) 1 * eulerPartialProd δ k).coeff j =
          (1 : PowerSeries ℤ).coeff j := by
      rw [← PowerSeries.invOfUnit_mul _ 1 hP]
      exact seriesAgreeUpTo_mul (fun _ _ ↦ rfl) (fun j hj ↦ (hagree j hj).symm)
    have h2 := seriesAgreeUpTo_mul h1
      (fun _ _ ↦ rfl : ∀ j ≤ k, (PowerSeries.invOfUnit (eulerPartialProd δ k) 1).coeff j = _)
    rw [mul_assoc, PowerSeries.mul_invOfUnit _ 1 hQ, mul_one, one_mul] at h2
    exact h2
  have hxd_ag : ∀ j ≤ k,
      ((PowerSeries.X : PowerSeries ℤ) * PowerSeries.derivative (eulerSeries δ)).coeff j =
        ((PowerSeries.X : PowerSeries ℤ) *
          PowerSeries.derivative (eulerPartialProd δ k)).coeff j := by
    intro j hj
    cases j with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ j =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hagree (j + 1) hj]
  have hlog_eq : (-logDeriv (eulerSeries δ)).coeff k =
      (-logDeriv (eulerPartialProd δ k)).coeff k := by
    rw [map_neg, map_neg, neg_inj]
    exact seriesAgreeUpTo_mul hxd_ag hinv_ag k le_rfl
  rw [hlog_eq, eulerPartialProd_def, logDeriv_finset_prod]
  · rw [← Finset.sum_neg_distrib, map_sum]
    have hterm : ∀ m ∈ Finset.range k,
        (-logDeriv (1 - (PowerSeries.X : PowerSeries ℤ) ^ (δ * (m + 1)))).coeff k =
          if δ * (m + 1) ∣ k then ((δ * (m + 1) : ℕ) : ℤ) else 0 :=
      fun m _ ↦ coeff_neg_logDeriv_one_sub_X_pow (Nat.mul_pos hδ (Nat.succ_pos m)) hk
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hdk
    · obtain ⟨q, hq⟩ := hdk
      have hqpos : 0 < q := by nlinarith
      have hqdiv : k / δ = q := by rw [hq, Nat.mul_div_cancel_left q hδ]
      rw [hqdiv, Finset.mul_sum]
      have hsum_eq : ∑ m ∈ Finset.range k,
          (if δ * (m + 1) ∣ k then ((δ * (m + 1) : ℕ) : ℤ) else 0) =
          ∑ m ∈ (Finset.range k).filter (fun m ↦ m + 1 ∣ q), ((δ * (m + 1) : ℕ) : ℤ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [hq, mul_dvd_mul_iff_left hδ.ne']
      rw [hsum_eq]
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm
        exact Nat.mem_divisors.mpr ⟨hm.2, hqpos.ne'⟩
      · intro _ _ _ _ h; omega
      · intro d hd
        obtain ⟨hdq, _⟩ := Nat.mem_divisors.mp hd
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq hqpos
        have hdle : d ≤ q := Nat.le_of_dvd hqpos hdq
        have hqk : q ≤ k := by nlinarith
        exact ⟨d - 1,
          Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hdpos]⟩,
          Nat.sub_add_cancel hdpos⟩
      · intro m _; push_cast; rfl
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hndvd : ¬ δ * (m + 1) ∣ k := fun h ↦ hdk (dvd_trans (dvd_mul_right δ _) h)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hndvd
  · intro m _
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.mul_ne_zero hδ.ne' (Nat.succ_ne_zero m)), sub_zero]

private lemma etaQuotientUnitSeries_coeff_recurrence (N : ℕ) (r : ℕ → ℤ) (m : ℕ) :
    (etaQuotientUnitSeries N r).coeff (m + 1) =
      -(∑ j ∈ Finset.range (m + 1),
        etaQuotientLogWeight N r (j + 1) * (etaQuotientUnitSeries N r).coeff (m - j)) /
        ((m + 1 : ℕ) : ℤ) := by
  set U := etaQuotientUnitSeries N r
  have hU1 : PowerSeries.constantCoeff U = 1 := constantCoeff_etaQuotientUnitSeries N r
  have hW : ∀ k : ℕ, 0 < k → (-logDeriv U).coeff k = etaQuotientLogWeight N r k := by
    intro k hk
    have hlogU : logDeriv U = ∑ δ ∈ N.divisors, r δ • logDeriv (eulerSeries δ) := by
      rw [show U = _ from etaQuotientUnitSeries_def N r, logDeriv_finset_prod]
      · refine Finset.sum_congr rfl fun δ _ ↦ ?_
        split_ifs with hr
        · rw [logDeriv_pow (constantCoeff_eulerSeries δ), Int.toNat_of_nonneg hr]
        · have hPi : PowerSeries.constantCoeff (PowerSeries.invOfUnit (eulerSeries δ) 1) = 1 := by
            rw [PowerSeries.constantCoeff_invOfUnit]; rfl
          rw [logDeriv_pow hPi, logDeriv_invOfUnit (constantCoeff_eulerSeries δ), smul_neg,
            ← neg_zsmul, show -(((-r δ).toNat : ℕ) : ℤ) = r δ by omega]
      · intro δ _
        split_ifs
        · rw [map_pow, constantCoeff_eulerSeries, one_pow]
        · rw [map_pow, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one, one_pow]
    rw [hlogU, ← Finset.sum_neg_distrib, map_sum, etaQuotientLogWeight_eq]
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    rw [← smul_neg, map_zsmul, coeff_neg_logDeriv_eulerSeries (Nat.pos_of_mem_divisors hδ) hk,
      smul_eq_mul]
    split_ifs <;> ring
  have hW0 : (-logDeriv U).coeff 0 = 0 := by
    rw [map_neg, logDeriv, mul_assoc, PowerSeries.coeff_zero_X_mul, neg_zero]
  have hode : (PowerSeries.X : PowerSeries ℤ) * PowerSeries.derivative U =
      -((-logDeriv U) * U) := by
    rw [neg_mul, neg_neg, logDeriv, mul_assoc, PowerSeries.invOfUnit_mul U 1 hU1, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hode
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', hW0, zero_mul,
    add_zero] at hcoeff
  have hsum : ∑ j ∈ Finset.range (m + 1), (-logDeriv U).coeff (j + 1) * U.coeff (m + 1 - (j + 1)) =
      ∑ j ∈ Finset.range (m + 1), etaQuotientLogWeight N r (j + 1) * U.coeff (m - j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hW (j + 1) (Nat.succ_pos j), Nat.succ_sub_succ]
  rw [hsum] at hcoeff
  have hpos : ((m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  rw [← hcoeff, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
    Int.mul_ediv_cancel _ hpos]

private lemma etaQuotientDot_eq (w : ℕ → ℤ) (c : ℕ → ℤ) :
    ∀ (k m : ℕ) (ws rev : List ℤ) (acc : ℤ),
      rev.length = m → m ≤ ws.length →
      (∀ j < m, ws.getD j 0 = w (k + j)) →
      (∀ j < m, rev.getD j 0 = c (m - 1 - j)) →
      etaQuotientDot ws rev acc = acc + ∑ j ∈ Finset.range m, w (k + j) * c (m - 1 - j)
  | _, 0, _, [], acc, _, _, _, _ => by simp [etaQuotientDot]
  | _, 0, _, _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _, _ + 1, _, [], _, hlen, _, _, _ => by simp at hlen
  | _, _ + 1, [], _ :: _, _, hlen, hws, _, _ => by simp at hlen hws
  | k, m + 1, w0 :: ws, c0 :: rev, acc, hlen, hws, hw, hc => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hws' : m ≤ ws.length := by simp only [List.length_cons] at hws; omega
    have hw0 : w0 = w k := by simpa [List.getD_eq_getElem?_getD] using hw 0 (Nat.succ_pos m)
    have hc0 : c0 = c m := by simpa [List.getD_eq_getElem?_getD] using hc 0 (Nat.succ_pos m)
    have hw' : ∀ j < m, ws.getD j 0 = w (k + 1 + j) := fun j hj ↦ by
      simpa [List.getD_eq_getElem?_getD, add_assoc, add_comm 1 j] using hw (j + 1) (by omega)
    have hc' : ∀ j < m, rev.getD j 0 = c (m - 1 - j) := fun j hj ↦ by
      have h := hc (j + 1) (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at h ⊢
      rwa [show m + 1 - 1 - (j + 1) = m - 1 - j by omega] at h
    rw [etaQuotientDot, etaQuotientDot_eq w c (k + 1) m ws rev (acc + w0 * c0) hlen hws' hw' hc',
      Finset.sum_range_succ', hw0, hc0, add_zero, Nat.sub_zero, add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [show k + (j + 1) = k + 1 + j by omega,
        show m + 1 - 1 - (j + 1) = m - 1 - j by omega]

private lemma etaQuotientRevCoeffsAux_spec (N : ℕ) (r : ℕ → ℤ) (ws : List ℤ) :
    ∀ (fuel n : ℕ) (rev : List ℤ), 0 < n → n + fuel ≤ ws.length + 1 →
      (∀ j < ws.length, ws.getD j 0 = etaQuotientLogWeight N r (j + 1)) →
      rev.length = n →
      (∀ j < n, rev.getD j 0 = (etaQuotientUnitSeries N r).coeff (n - 1 - j)) →
      (etaQuotientRevCoeffsAux ws fuel n rev).length = n + fuel ∧
        ∀ j < n + fuel, (etaQuotientRevCoeffsAux ws fuel n rev).getD j 0 =
          (etaQuotientUnitSeries N r).coeff (n + fuel - 1 - j)
  | 0, n, rev, _, _, _, hlen, hrev => by simpa [etaQuotientRevCoeffsAux] using ⟨hlen, hrev⟩
  | fuel + 1, n, rev, hn, hws, hw, hlen, hrev => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hdot : etaQuotientDot ws rev 0 =
        ∑ j ∈ Finset.range (m + 1),
          etaQuotientLogWeight N r (j + 1) * (etaQuotientUnitSeries N r).coeff (m - j) := by
      have h := etaQuotientDot_eq (etaQuotientLogWeight N r)
        (fun i ↦ (etaQuotientUnitSeries N r).coeff i) 1 (m + 1) ws rev 0 hlen (by omega)
        (fun j hj ↦ by rw [hw j (by omega), add_comm 1 j])
        (fun j hj ↦ by simpa using hrev j hj)
      rw [zero_add] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [add_comm 1 j, Nat.add_sub_cancel]
    have hcn : -(etaQuotientDot ws rev 0) / ((m + 1 : ℕ) : ℤ) =
        (etaQuotientUnitSeries N r).coeff (m + 1) := by
      rw [hdot, ← etaQuotientUnitSeries_coeff_recurrence N r m]
    have hcons : ∀ j < m + 2,
        ((-(etaQuotientDot ws rev 0) / ((m + 1 : ℕ) : ℤ)) :: rev).getD j 0 =
          (etaQuotientUnitSeries N r).coeff (m + 2 - 1 - j) := by
      intro j hj
      cases j with
      | zero => simpa [List.getD_eq_getElem?_getD] using hcn
      | succ j => simpa [List.getD_eq_getElem?_getD] using hrev j (by omega)
    have hrec := etaQuotientRevCoeffsAux_spec N r ws fuel (m + 2)
      ((-(etaQuotientDot ws rev 0) / ((m + 1 : ℕ) : ℤ)) :: rev)
      (by omega) (by omega) hw (by simp [hlen]) hcons
    simpa only [etaQuotientRevCoeffsAux, show m + 2 + fuel = m + 1 + (fuel + 1) by omega] using hrec

private lemma etaQuotientRevCoeffs_init (N : ℕ) (r : ℕ → ℤ) (M : ℕ) :
    let ws := (List.range M).map fun i ↦ etaQuotientLogWeight N r (i + 1)
    (etaQuotientRevCoeffsAux ws M 1 [1]).length = M + 1 ∧
      ∀ j ≤ M, (etaQuotientRevCoeffsAux ws M 1 [1]).getD j 0 =
        (etaQuotientUnitSeries N r).coeff (M - j) := by
  intro ws
  have hws : ws.length = M := by simp [ws]
  have hw : ∀ j < ws.length, ws.getD j 0 = etaQuotientLogWeight N r (j + 1) := fun j hj ↦ by
    have hjM : j < M := hws ▸ hj
    simp [ws, List.getD_eq_getElem?_getD, List.getElem?_range hjM]
  have hinit : ∀ j < 1, ([1] : List ℤ).getD j 0 = (etaQuotientUnitSeries N r).coeff (1 - 1 - j) :=
    fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      simp [List.getD_eq_getElem?_getD, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  obtain ⟨hlen, hget⟩ := etaQuotientRevCoeffsAux_spec N r ws M 1 [1] one_pos (by omega) hw rfl hinit
  refine ⟨by omega, fun j hj ↦ ?_⟩
  simpa only [show 1 + M - 1 = M by omega] using hget j (by omega)

/-- For every $k \le M$, the $k$-th entry of `ModularForm.etaQuotientUnitCoeffs N r M` equals
the $k$-th coefficient of `ModularForm.etaQuotientUnitSeries N r`. -/
theorem etaQuotientUnitSeries_coeff (N : ℕ) (r : ℕ → ℤ) {M k : ℕ} (hk : k ≤ M) :
    (etaQuotientUnitSeries N r).coeff k = (etaQuotientUnitCoeffs N r M).getD k 0 := by
  obtain ⟨hlen, hget⟩ := etaQuotientRevCoeffs_init N r M
  set L := etaQuotientRevCoeffsAux
    ((List.range M).map fun i ↦ etaQuotientLogWeight N r (i + 1)) M 1 [1]
  have hrev : L.reverse.getD k 0 = L.getD (M - k) 0 := by
    have hk' : k < L.reverse.length := by rw [List.length_reverse]; omega
    have hmk : M - k < L.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk',
      List.getElem?_eq_getElem hmk, Option.getD_some, List.getElem_reverse, hlen,
      Nat.add_sub_cancel]
  rw [etaQuotientUnitCoeffs, hrev, hget (M - k) (by omega), Nat.sub_sub_self hk]

/-- The $n$-th coefficient of `ModularForm.etaQuotientIntSeries` equals the computable integer
`ModularForm.etaQuotientCoeff N r n`. -/
theorem etaQuotientIntSeries_coeff (N : ℕ) (r : ℕ → ℤ) (n : ℕ) :
    (etaQuotientIntSeries N r).coeff n = etaQuotientCoeff N r n := by
  rw [etaQuotientIntSeries_def, PowerSeries.coeff_X_pow_mul']
  unfold etaQuotientCoeff
  dsimp only
  rw [etaQuotientDivisors_sum_eq, ← etaQuotientInftyOrder_def]
  split_ifs with h1 h2
  · omega
  · obtain ⟨hlen, hget⟩ := etaQuotientRevCoeffs_init N r (n - (etaQuotientInftyOrder N r).toNat)
    set L := etaQuotientRevCoeffsAux
      ((List.range (n - (etaQuotientInftyOrder N r).toNat)).map
        fun i ↦ etaQuotientLogWeight N r (i + 1))
      (n - (etaQuotientInftyOrder N r).toNat) 1 [1]
    cases hL : L with
    | nil => simp [hL] at hlen
    | cons c cs =>
      have h0 := hget 0 (Nat.zero_le _)
      simp only [hL, Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some] at h0
      exact h0.symm
  · rfl
  · omega

/-- Certificate-based evaluator for `ModularForm.etaQuotientUnitSeries`: given precomputed lists
`ws` of logarithmic weights $[w(1), \dots, w(M)]$ and `cs` of coefficients $[c_0, \dots, c_M]$
satisfying the Euler logarithmic-derivative recurrence, every entry $c_k$ ($k < \text{cs.length}$)
equals `(etaQuotientUnitSeries N r).coeff k`. -/
theorem etaQuotientUnitSeries_coeff_eq_of_cert (N : ℕ) (r : ℕ → ℤ) (ws cs : List ℤ)
    (hlen : ws.length = cs.length - 1) (h0 : cs.getD 0 0 = 1)
    (hws : (List.range ws.length).all fun j ↦ ws.getD j 0 == etaQuotientLogWeight N r (j + 1))
    (hrec : (List.range ws.length).all fun m ↦
      ((m + 1 : ℕ) : ℤ) * cs.getD (m + 1) 0 ==
        -((List.range (m + 1)).foldl
          (fun acc j ↦ acc + ws.getD j 0 * cs.getD (m - j) 0) 0)) :
    ∀ k < cs.length, (etaQuotientUnitSeries N r).coeff k = cs.getD k 0 := by
  have hws' : ∀ j < ws.length, ws.getD j 0 = etaQuotientLogWeight N r (j + 1) := by
    intro j hj
    simpa using List.all_eq_true.mp hws j (List.mem_range.mpr hj)
  have hrec' : ∀ m < ws.length,
      ((m + 1 : ℕ) : ℤ) * cs.getD (m + 1) 0 =
        -∑ j ∈ Finset.range (m + 1), ws.getD j 0 * cs.getD (m - j) 0 := by
    intro m hm
    have h := List.all_eq_true.mp hrec m (List.mem_range.mpr hm)
    simp only [beq_iff_eq] at h
    rw [h, foldl_add_eq_sum (fun j ↦ ws.getD j 0 * cs.getD (m - j) 0), zero_add,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_etaQuotientUnitSeries, h0]
    | succ m =>
      have hm : m < ws.length := by omega
      rw [etaQuotientUnitSeries_coeff_recurrence N r m]
      have hsum : ∑ j ∈ Finset.range (m + 1),
            etaQuotientLogWeight N r (j + 1) * (etaQuotientUnitSeries N r).coeff (m - j) =
          ∑ j ∈ Finset.range (m + 1), ws.getD j 0 * cs.getD (m - j) 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < m + 1 := Finset.mem_range.mp hj
        rw [hws' j (by omega), ih (m - j) (by omega) (by omega)]
      rw [hsum, ← hrec' m hm]
      have hpos : ((m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      exact Int.mul_ediv_cancel_left _ hpos

/-- Certificate-based evaluator for `ModularForm.etaQuotientIntSeries`: if
`etaQuotientInftyOrder N r = v` and `(ws, cs)` certifies the unit-series coefficients up to degree
`cs.length - 1`, then `(etaQuotientIntSeries N r).coeff n` is `0` for `n < v` and
`cs.getD (n - v) 0` for `v ≤ n < v + cs.length`. -/
theorem etaQuotientIntSeries_coeff_eq_of_cert (N : ℕ) (r : ℕ → ℤ) (v : ℕ) (ws cs : List ℤ)
    (hv : etaQuotientInftyOrder N r = (v : ℤ))
    (hlen : ws.length = cs.length - 1) (h0 : cs.getD 0 0 = 1)
    (hws : (List.range ws.length).all fun j ↦ ws.getD j 0 == etaQuotientLogWeight N r (j + 1))
    (hrec : (List.range ws.length).all fun m ↦
      ((m + 1 : ℕ) : ℤ) * cs.getD (m + 1) 0 ==
        -((List.range (m + 1)).foldl
          (fun acc j ↦ acc + ws.getD j 0 * cs.getD (m - j) 0) 0)) :
    ∀ n < v + cs.length,
      (etaQuotientIntSeries N r).coeff n = if n < v then 0 else cs.getD (n - v) 0 := by
  have hunit := etaQuotientUnitSeries_coeff_eq_of_cert N r ws cs hlen h0 hws hrec
  intro n hn
  rw [etaQuotientIntSeries_def, PowerSeries.coeff_X_pow_mul', hv, Int.toNat_natCast]
  split_ifs with h1 h2
  · omega
  · exact hunit (n - v) (by omega)
  · rfl
  · omega

/-! ### 4. Analytic $q$-Expansions of Eta Quotients and Bundled Forms -/

/-- The width-$1$ $q$-expansion of `ModularForm.etaQuotient r N` with
$v_\infty(N, r) \in \mathbb{Z}_{\ge 0}$ coincides with the image of
`ModularForm.etaQuotientIntSeries N r` in $\mathbb{C}\llbracket X \rrbracket$. -/
theorem qExpansion_etaQuotient_eq_intSeries (N : ℕ) (r : ℕ → ℤ)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h0 : 0 ≤ etaQuotientInftyOrder N r) :
    qExpansion 1 (etaQuotient r N) =
      PowerSeries.map (Int.castRingHom ℂ) (etaQuotientIntSeries N r) := by
  have hv : ∑ δ ∈ N.divisors, (δ : ℤ) * r δ =
      24 * ((etaQuotientInftyOrder N r).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg h0, etaQuotientInftyOrder_def]
    exact (Int.mul_ediv_cancel' h1).symm
  rw [etaQuotientIntSeries_eq_etaQuotientSeries, etaQuotient_qExpansion_eq hv]

/-- Every $q$-expansion coefficient of `ModularForm.etaQuotient r N` equals the cast of the
computable integer `ModularForm.etaQuotientCoeff N r n`. -/
theorem qExpansion_coeff_etaQuotient_eq_coeff (N : ℕ) (r : ℕ → ℤ)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h0 : 0 ≤ etaQuotientInftyOrder N r) (n : ℕ) :
    (qExpansion 1 (etaQuotient r N)).coeff n = (etaQuotientCoeff N r n : ℂ) := by
  rw [qExpansion_etaQuotient_eq_intSeries N r h1 h0, PowerSeries.coeff_map,
    etaQuotientIntSeries_coeff]
  rfl

/-- The $q$-expansion of a bundled modular eta quotient `ModularForm.etaQuotientForm` is the image
of `ModularForm.etaQuotientIntSeries` in $\mathbb{C}\llbracket X \rrbracket$. -/
theorem qExpansion_etaQuotientForm {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 ≤ ligozatCuspOrder r N d) :
    qExpansion 1 ⇑(etaQuotientForm N hN r k hk hkeven h1 h2 hsq hc) =
      PowerSeries.map (Int.castRingHom ℂ) (etaQuotientIntSeries N r) := by
  rw [coe_etaQuotientForm]
  exact qExpansion_etaQuotient_eq_intSeries N r h1
    (etaQuotientInftyOrder_nonneg_of_cuspOrder h1 (hc N (Nat.mem_divisors_self N hN)))

/-- The $n$-th Fourier coefficient of `ModularForm.etaQuotientForm` is the integer
`ModularForm.etaQuotientCoeff N r n`. -/
theorem qExpansion_coeff_etaQuotientForm {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 ≤ ligozatCuspOrder r N d) (n : ℕ) :
    (qExpansion 1 ⇑(etaQuotientForm N hN r k hk hkeven h1 h2 hsq hc)).coeff n =
      (etaQuotientCoeff N r n : ℂ) := by
  rw [qExpansion_etaQuotientForm hN r k hk hkeven h1 h2 hsq hc, PowerSeries.coeff_map,
    etaQuotientIntSeries_coeff]
  rfl

/-- Every Fourier coefficient of `ModularForm.etaQuotientForm` strictly below $v_\infty(N, r)$
vanishes. -/
theorem qExpansion_coeff_etaQuotientForm_eq_zero_of_lt {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 ≤ ligozatCuspOrder r N d)
    {n : ℕ} (hn : n < (etaQuotientInftyOrder N r).toNat) :
    (qExpansion 1 ⇑(etaQuotientForm N hN r k hk hkeven h1 h2 hsq hc)).coeff n = 0 := by
  rw [qExpansion_etaQuotientForm hN r k hk hkeven h1 h2 hsq hc, PowerSeries.coeff_map,
    etaQuotientIntSeries_coeff_eq_zero_of_lt hn, map_zero]

/-- The leading Fourier coefficient of `ModularForm.etaQuotientForm` at $v_\infty(N, r)$ is $1$. -/
theorem qExpansion_coeff_etaQuotientForm_inftyOrder {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 ≤ ligozatCuspOrder r N d) :
    (qExpansion 1 ⇑(etaQuotientForm N hN r k hk hkeven h1 h2 hsq hc)).coeff
      (etaQuotientInftyOrder N r).toNat = 1 := by
  rw [qExpansion_etaQuotientForm hN r k hk hkeven h1 h2 hsq hc, PowerSeries.coeff_map,
    etaQuotientIntSeries_coeff_inftyOrder, map_one]

/-- Kernel-reduction check: the first coefficient of $\eta(\tau)^8 \eta(2\tau)^8$ is $1$. -/
theorem etaQuotientCoeff_levelTwo_weightEight_one :
    etaQuotientCoeff 2 (fun d ↦ if d = 1 ∨ d = 2 then 8 else 0) 1 = 1 := by decide

/-- Kernel-reduction check: the second coefficient of $\eta(\tau)^8 \eta(2\tau)^8$ is $-8$. -/
theorem etaQuotientCoeff_levelTwo_weightEight_two :
    etaQuotientCoeff 2 (fun d ↦ if d = 1 ∨ d = 2 then 8 else 0) 2 = -8 := by decide

/-- Kernel-reduction check: the fifth coefficient of $\Delta(\tau) = \eta(\tau)^{24}$ is
$\tau(5) = 4830$. -/
theorem etaQuotientCoeff_discriminant_five :
    etaQuotientCoeff 1 (fun d ↦ if d = 1 then 24 else 0) 5 = 4830 := by decide

/-- Certificate check: the $12$-th coefficient of $\Delta(\tau) = \eta(\tau)^{24}$ is
$\tau(12) = -370944$. -/
theorem etaQuotientIntSeries_discriminant_twelve :
    (etaQuotientIntSeries 1 (fun d ↦ if d = 1 then 24 else 0)).coeff 12 = -370944 := by
  have h := etaQuotientIntSeries_coeff_eq_of_cert 1 (fun d ↦ if d = 1 then 24 else 0) 1
    [24, 72, 96, 168, 144, 288, 192, 360, 312, 432, 288]
    [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944]
    (by decide) (by decide) (by decide) (by decide) (by decide) 12 (by decide)
  simpa using h

/-- Kernel-reduction check with negative exponents: the fifth coefficient of
$\eta(2\tau)^{10} / (\eta(\tau)^4 \eta(4\tau)^4)$ is $r_2(5) = 8$. -/
theorem etaQuotientCoeff_thetaSq_five :
    etaQuotientCoeff 4 (fun d ↦ if d = 2 then 10 else if d = 1 ∨ d = 4 then -4 else 0) 5 = 8 := by
  decide

end ModularForm

namespace CuspForm

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm

/-- Bundled Newman–Ligozat cuspidal eta quotient in $S_k(\Gamma_0(N))$. -/
noncomputable def etaQuotient (N : ℕ) (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 < ligozatCuspOrder r N d) :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) k where
  toFun := ModularForm.etaQuotient r N
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact etaQuotient_slash_Gamma0_of_isSquare ⟨hN, hk, h1, h2⟩
      (isSquare_etaQuotientDisc_of_even_of_rat hkeven hsq) hγ
  holo' := etaQuotient_mdifferentiable r N
  zero_at_cusps' hc_cusp := by
    let _ : NeZero N := ⟨hN⟩
    exact etaQuotient_isZeroAt_cusps hk hc
      (hc_cusp.mono (Subgroup.map_le_range (mapGL ℝ) (Gamma0 N)))

/-- Coercion of `CuspForm.etaQuotient` to a function on $\mathbb{H}$. -/
@[simp]
theorem coe_etaQuotient {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 < ligozatCuspOrder r N d) :
    (⇑(CuspForm.etaQuotient N hN r k hk hkeven h1 h2 hsq hc) : ℍ → ℂ) =
      ModularForm.etaQuotient r N := by
  rfl

/-- The $q$-expansion of a bundled cuspidal eta quotient `CuspForm.etaQuotient` is the image of
`ModularForm.etaQuotientIntSeries` in $\mathbb{C}\llbracket X \rrbracket$. -/
theorem qExpansion_etaQuotient {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 < ligozatCuspOrder r N d) :
    qExpansion 1 ⇑(CuspForm.etaQuotient N hN r k hk hkeven h1 h2 hsq hc) =
      PowerSeries.map (Int.castRingHom ℂ) (etaQuotientIntSeries N r) := by
  rw [CuspForm.coe_etaQuotient]
  exact qExpansion_etaQuotient_eq_intSeries N r h1
    (etaQuotientInftyOrder_pos_of_cuspOrder h1 (hc N (Nat.mem_divisors_self N hN))).le

/-- The $n$-th Fourier coefficient of `CuspForm.etaQuotient` is the integer
`ModularForm.etaQuotientCoeff N r n`. -/
theorem qExpansion_coeff_etaQuotient {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 < ligozatCuspOrder r N d) (n : ℕ) :
    (qExpansion 1 ⇑(CuspForm.etaQuotient N hN r k hk hkeven h1 h2 hsq hc)).coeff n =
      (etaQuotientCoeff N r n : ℂ) := by
  rw [CuspForm.qExpansion_etaQuotient hN r k hk hkeven h1 h2 hsq hc, PowerSeries.coeff_map,
    etaQuotientIntSeries_coeff]
  rfl

/-- Every Fourier coefficient of `CuspForm.etaQuotient` strictly below $v_\infty(N, r)$
vanishes. -/
theorem qExpansion_coeff_etaQuotient_eq_zero_of_lt {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 < ligozatCuspOrder r N d)
    {n : ℕ} (hn : n < (etaQuotientInftyOrder N r).toNat) :
    (qExpansion 1 ⇑(CuspForm.etaQuotient N hN r k hk hkeven h1 h2 hsq hc)).coeff n = 0 := by
  rw [CuspForm.qExpansion_etaQuotient hN r k hk hkeven h1 h2 hsq hc, PowerSeries.coeff_map,
    etaQuotientIntSeries_coeff_eq_zero_of_lt hn, map_zero]

/-- The leading Fourier coefficient of `CuspForm.etaQuotient` at $v_\infty(N, r)$ is $1$. -/
theorem qExpansion_coeff_etaQuotient_inftyOrder {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (hkeven : Even k)
    (h1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ))
    (hc : ∀ d ∈ N.divisors, 0 < ligozatCuspOrder r N d) :
    (qExpansion 1 ⇑(CuspForm.etaQuotient N hN r k hk hkeven h1 h2 hsq hc)).coeff
      (etaQuotientInftyOrder N r).toNat = 1 := by
  rw [CuspForm.qExpansion_etaQuotient hN r k hk hkeven h1 h2 hsq hc, PowerSeries.coeff_map,
    etaQuotientIntSeries_coeff_inftyOrder, map_one]

end CuspForm

end
