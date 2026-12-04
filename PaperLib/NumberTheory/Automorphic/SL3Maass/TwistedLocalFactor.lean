module

public import PaperLib.NumberTheory.Automorphic.SL3Maass.UnitaryKimSarnak
public import PaperLib.NumberTheory.Divisor.SquarefreeCore
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Twisted First-Moment Local Factors, Odd-Prime Euler Products, and $H$-Bounds on $\mathrm{GL}_3$

This module develops the closed-form twisted first-moment local factors $G_p(l)$ of Hua–Huang for
self-dual $\mathrm{GL}_3$ Hecke–Maass cusp forms, explicit evaluation formulas by $p$-adic
valuation parity, sharp local error bounds and $p^2$ sharpness, the unconditionally convergent
odd-prime Euler product $G(l)$, and the squarefree-core logarithmic upper bound
$H_\varepsilon(\phi; l)$.

## Main definitions

- `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor`: closed-form odd-prime local factor
  $G_p(l)$ for the $\mathrm{GL}_3$ quadratic-twisted first moment.
- `PaperLib.AutomorphicForm.gl3TwistedMomentProduct`: unconditionally convergent odd-prime Euler
  product $G(l) = \prod'_{p > 2} G_p(l)$.
- `PaperLib.AutomorphicForm.gl3TwistedMomentHBound`: squarefree-core logarithmic upper bound
  $H_\varepsilon(\phi; l)$.

## Main results

- `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_zero_right`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_prime_pow_mul`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_eq_one_of_not_dvd`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_eq_of_even_pos`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_eq_of_odd`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_one_eq`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_sq_eq`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_prime_eq`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_one_sub_sq_pos`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_even_ge`: coprime shift invariance,
  explicit rational formulas by $v_p(l)$ parity, and positivity bounds.
- `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_bounds_of_padicValNat_eq_zero`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_bounds_of_even_padicValNat`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor_bound_of_odd_padicValNat`,
  `PaperLib.AutomorphicForm.exists_prime_gl3TwistedMomentLocalFactor_sq_gt`: sharp explicit error
  bounds at zero, positive even, and odd $p$-adic valuations and $p^2$ sharpness.
- `PaperLib.AutomorphicForm.multipliable_gl3TwistedMomentLocalFactor`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentProduct_one_pos`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentProduct_eq_prod_mul_tprod`: unconditional Euler-product
  convergence, strict positivity at $l = 1$, and finite prime-support splitting.
- `PaperLib.AutomorphicForm.gl3TwistedMomentHBound_pos`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentHBound_sq_mul`,
  `PaperLib.AutomorphicForm.gl3TwistedMomentHBound_mono`: positivity, square-factor invariance,
  and $\varepsilon$-monotonicity of $H_\varepsilon(\phi; l)$.

## References

- S. Hua and B. Huang, *Determination of $\mathrm{GL}(3)$ cusp forms by central values of
  quadratic twisted $L$-functions*, Int. Math. Res. Not. IMRN **2023**, no. 15, 12961–12994,
  doi:10.1093/imrn/rnac077.
- D. Goldfeld, *Automorphic Forms and $L$-Functions for the Group $\mathrm{GL}(n, \mathbb{R})$*,
  Cambridge Studies in Advanced Mathematics **99**, Cambridge University Press, 2006.
- H. H. Kim, *Functoriality for the exterior square of $\mathrm{GL}_4$ and the symmetric fourth
  of $\mathrm{GL}_2$*, with Appendix 2 by H. H. Kim and P. Sarnak, J. Amer. Math. Soc. **16**
  (2003), 139–183, doi:10.1090/s0894-0347-02-00410-1.

## Tags

SL(3, Z), twisted first moment, local Euler factors, Kim-Sarnak bound, squarefree core
-/

public section

namespace PaperLib.AutomorphicForm

open PaperLib.Nat

/-! ### 1. Twisted First Moment Local Factor $G_p(l)$ and Evaluation API -/

section TwistedMomentLocalFactors

/-- Closed-form odd-prime local factor $G_p(l)$ of the twisted first moment of quadratic-twisted
self-dual $\mathrm{GL}_3$ central $L$-values. -/
@[expose] noncomputable def gl3TwistedMomentLocalFactor (ϕ : HeckeWhittakerForm) (p l : ℕ) : ℝ :=
  if ¬ (p.Prime ∧ p ≠ 2) ∨ l = 0 then 1
  else
    let S : ℝ := (ϕ.coeff p 1).re
    let x : ℝ := (1 : ℝ) / (p : ℝ)
    let Qp : ℝ := 1 - (S ^ 2 - 2 * S) * x + (S ^ 2 - 2 * S) * x ^ 2 - x ^ 3
    let Rp : ℝ := 1 - S * x + S * x ^ 2 - x ^ 3
    let a : ℕ := padicValNat p l
    if a = 0 then (x * Qp + 1 + S * x) * Rp / (1 + x)
    else if 2 ∣ a then (1 + S * x) * Rp / (1 + x)
    else (S + x) * Rp / (1 + x)

/-- Definitional equation for `PaperLib.AutomorphicForm.gl3TwistedMomentLocalFactor`. -/
lemma gl3TwistedMomentLocalFactor_def (ϕ : HeckeWhittakerForm) (p l : ℕ) :
    gl3TwistedMomentLocalFactor ϕ p l =
      if ¬ (p.Prime ∧ p ≠ 2) ∨ l = 0 then 1
      else
        let S : ℝ := (ϕ.coeff p 1).re
        let x : ℝ := (1 : ℝ) / (p : ℝ)
        let Qp : ℝ := 1 - (S ^ 2 - 2 * S) * x + (S ^ 2 - 2 * S) * x ^ 2 - x ^ 3
        let Rp : ℝ := 1 - S * x + S * x ^ 2 - x ^ 3
        let a : ℕ := padicValNat p l
        if a = 0 then (x * Qp + 1 + S * x) * Rp / (1 + x)
        else if 2 ∣ a then (1 + S * x) * Rp / (1 + x)
        else (S + x) * Rp / (1 + x) := rfl

@[simp, grind =] lemma gl3TwistedMomentLocalFactor_zero_right (ϕ : HeckeWhittakerForm) (p : ℕ) :
    gl3TwistedMomentLocalFactor ϕ p 0 = 1 := by simp [gl3TwistedMomentLocalFactor_def]

/-- Coprime shift invariance $G_p(p^a M) = G_p(p^a)$ when $M \neq 0$ and $\gcd(M, p) = 1$. -/
theorem gl3TwistedMomentLocalFactor_prime_pow_mul (ϕ : HeckeWhittakerForm) (p a : ℕ) {M : ℕ}
    (hM : M ≠ 0) (hcop : Nat.Coprime M p) :
    gl3TwistedMomentLocalFactor ϕ p (p ^ a * M) = gl3TwistedMomentLocalFactor ϕ p (p ^ a) := by
  by_cases hp : p.Prime ∧ p ≠ 2
  · have hpa : p ^ a ≠ 0 := pow_ne_zero a hp.1.ne_zero
    let _ : Fact p.Prime := ⟨hp.1⟩
    have hndvd : ¬ p ∣ M := hp.1.coprime_iff_not_dvd.mp hcop.symm
    have hval : padicValNat p (p ^ a * M) = padicValNat p (p ^ a) := by
      rw [Nat.padicValNat_def, Nat.padicValNat_def,
        ← Nat.factorization_def (p ^ a * M) hp.1, ← Nat.factorization_def (p ^ a) hp.1,
        Nat.factorization_mul hpa hM, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    simp only [gl3TwistedMomentLocalFactor_def, hp, mul_eq_zero, hpa, hM, or_self, hval]
  · simp [gl3TwistedMomentLocalFactor_def, hp]

private lemma padicValNat_eq_zero_of_not_dvd {p l : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ l) :
    padicValNat p l = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  exact Or.inr (Or.inr hndvd)

private lemma padicValNat_prime_pow_eq {p k : ℕ} (hp : p.Prime) :
    padicValNat p (p ^ k) = k := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def (p ^ k) hp, hp.factorization_pow,
    Finsupp.single_eq_same]

/-- Explicit rational formula for $G_p(1)$ at an odd prime $p$. -/
theorem gl3TwistedMomentLocalFactor_one_eq (ϕ : HeckeWhittakerForm) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) :
    gl3TwistedMomentLocalFactor ϕ p 1 =
      let S : ℝ := (ϕ.coeff p 1).re
      let x : ℝ := (1 : ℝ) / (p : ℝ)
      let Qp : ℝ := 1 - (S ^ 2 - 2 * S) * x + (S ^ 2 - 2 * S) * x ^ 2 - x ^ 3
      let Rp : ℝ := 1 - S * x + S * x ^ 2 - x ^ 3
      (x * Qp + 1 + S * x) * Rp / (1 + x) := by
  have hcond : ¬ (¬ (p.Prime ∧ p ≠ 2) ∨ (1 : ℕ) = 0) := by simp [hp, hp2]
  have hval : padicValNat p 1 = 0 := by rw [Nat.padicValNat_def, multiplicity_one_right]
  rw [gl3TwistedMomentLocalFactor_def, ite_eq_right hcond]
  simp only [hval, ↓reduceIte]

/-- Explicit rational formula for $G_p(p^2)$ at an odd prime $p$. -/
theorem gl3TwistedMomentLocalFactor_sq_eq (ϕ : HeckeWhittakerForm) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) :
    gl3TwistedMomentLocalFactor ϕ p (p ^ 2) =
      let S : ℝ := (ϕ.coeff p 1).re
      let x : ℝ := (1 : ℝ) / (p : ℝ)
      let Rp : ℝ := 1 - S * x + S * x ^ 2 - x ^ 3
      (1 + S * x) * Rp / (1 + x) := by
  have hcond : ¬ (¬ (p.Prime ∧ p ≠ 2) ∨ p ^ 2 = 0) := by simp [hp, hp2, hp.ne_zero]
  have hval : padicValNat p (p ^ 2) = 2 := padicValNat_prime_pow_eq hp
  rw [gl3TwistedMomentLocalFactor_def, ite_eq_right hcond]
  simp only [hval, OfNat.ofNat_ne_zero, ↓reduceIte, dvd_refl]

/-- Explicit rational formula for $G_p(p)$ at an odd prime $p$. -/
theorem gl3TwistedMomentLocalFactor_prime_eq (ϕ : HeckeWhittakerForm) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) :
    gl3TwistedMomentLocalFactor ϕ p p =
      let S : ℝ := (ϕ.coeff p 1).re
      let x : ℝ := (1 : ℝ) / (p : ℝ)
      let Rp : ℝ := 1 - S * x + S * x ^ 2 - x ^ 3
      (S + x) * Rp / (1 + x) := by
  have hcond : ¬ (¬ (p.Prime ∧ p ≠ 2) ∨ p = 0) := by simp [hp, hp2, hp.ne_zero]
  have hval : padicValNat p p = 1 := by simpa using padicValNat_prime_pow_eq (p := p) (k := 1) hp
  rw [gl3TwistedMomentLocalFactor_def, ite_eq_right hcond]
  simp only [hval, one_ne_zero, ↓reduceIte, Nat.not_even_one, ← even_iff_two_dvd]

/-- Coprime evaluation: $G_p(l) = G_p(1)$ whenever $p$ is an odd prime, $l \neq 0$, and $p \nmid l$.
-/
theorem gl3TwistedMomentLocalFactor_eq_one_of_not_dvd (ϕ : HeckeWhittakerForm) {p l : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hl : l ≠ 0) (hndvd : ¬ p ∣ l) :
    gl3TwistedMomentLocalFactor ϕ p l = gl3TwistedMomentLocalFactor ϕ p 1 := by
  have hcond : ¬ (¬ (p.Prime ∧ p ≠ 2) ∨ l = 0) := by simp [hp, hp2, hl]
  have hval : padicValNat p l = 0 := padicValNat_eq_zero_of_not_dvd hp hndvd
  rw [gl3TwistedMomentLocalFactor_def, ite_eq_right hcond,
    gl3TwistedMomentLocalFactor_one_eq ϕ hp hp2]
  simp only [hval, ↓reduceIte]

/-- Positive even-valuation evaluation: $G_p(l) = G_p(p^2)$ and explicit rational formula whenever
$p$ is an odd prime, $l \neq 0$, $v_p(l) \neq 0$, and $2 \mid v_p(l)$. -/
theorem gl3TwistedMomentLocalFactor_eq_of_even_pos (ϕ : HeckeWhittakerForm) {p l : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hl : l ≠ 0) (hval_ne : padicValNat p l ≠ 0)
    (heven : 2 ∣ padicValNat p l) :
    gl3TwistedMomentLocalFactor ϕ p l = gl3TwistedMomentLocalFactor ϕ p (p ^ 2) ∧
      gl3TwistedMomentLocalFactor ϕ p l =
        let S : ℝ := (ϕ.coeff p 1).re
        let x : ℝ := (1 : ℝ) / (p : ℝ)
        (1 + S * x) * (1 - S * x + S * x ^ 2 - x ^ 3) / (1 + x) := by
  have hcond : ¬ (¬ (p.Prime ∧ p ≠ 2) ∨ l = 0) := by simp [hp, hp2, hl]
  have hform : gl3TwistedMomentLocalFactor ϕ p l =
      let S : ℝ := (ϕ.coeff p 1).re
      let x : ℝ := (1 : ℝ) / (p : ℝ)
      (1 + S * x) * (1 - S * x + S * x ^ 2 - x ^ 3) / (1 + x) := by
    rw [gl3TwistedMomentLocalFactor_def, ite_eq_right hcond]
    simp only [hval_ne, heven, ↓reduceIte]
  exact ⟨hform.trans (gl3TwistedMomentLocalFactor_sq_eq ϕ hp hp2).symm, hform⟩

/-- Odd-valuation evaluation: $G_p(l) = G_p(p)$ and explicit rational formula whenever $p$ is an
odd prime, $l \neq 0$, and $2 \nmid v_p(l)$. -/
theorem gl3TwistedMomentLocalFactor_eq_of_odd (ϕ : HeckeWhittakerForm) {p l : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hl : l ≠ 0) (hodd : ¬ 2 ∣ padicValNat p l) :
    gl3TwistedMomentLocalFactor ϕ p l = gl3TwistedMomentLocalFactor ϕ p p ∧
      gl3TwistedMomentLocalFactor ϕ p l =
        let S : ℝ := (ϕ.coeff p 1).re
        let x : ℝ := (1 : ℝ) / (p : ℝ)
        (S + x) * (1 - S * x + S * x ^ 2 - x ^ 3) / (1 + x) := by
  have hcond : ¬ (¬ (p.Prime ∧ p ≠ 2) ∨ l = 0) := by simp [hp, hp2, hl]
  have hval_ne : padicValNat p l ≠ 0 := fun h0 ↦ hodd ⟨0, by omega⟩
  have hform : gl3TwistedMomentLocalFactor ϕ p l =
      let S : ℝ := (ϕ.coeff p 1).re
      let x : ℝ := (1 : ℝ) / (p : ℝ)
      (S + x) * (1 - S * x + S * x ^ 2 - x ^ 3) / (1 + x) := by
    rw [gl3TwistedMomentLocalFactor_def, ite_eq_right hcond]
    simp only [hval_ne, hodd, ↓reduceIte]
  exact ⟨hform.trans (gl3TwistedMomentLocalFactor_prime_eq ϕ hp hp2).symm, hform⟩

/-- Strict gap $G_p(1) - G_p(p^2) > 0$ for self-dual $\phi$ satisfying
`SatisfiesUnitaryKimSarnakAt ϕ p` at an odd prime $p$. -/
theorem gl3TwistedMomentLocalFactor_one_sub_sq_pos {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hks : SatisfiesUnitaryKimSarnakAt ϕ p) :
    0 < gl3TwistedMomentLocalFactor ϕ p 1 - gl3TwistedMomentLocalFactor ϕ p (p ^ 2) := by
  rw [gl3TwistedMomentLocalFactor_one_eq ϕ hp hp2, gl3TwistedMomentLocalFactor_sq_eq ϕ hp hp2]
  set S : ℝ := (ϕ.coeff p 1).re
  set x : ℝ := (1 : ℝ) / (p : ℝ)
  set Qp : ℝ := 1 - (S ^ 2 - 2 * S) * x + (S ^ 2 - 2 * S) * x ^ 2 - x ^ 3
  set Rp : ℝ := 1 - S * x + S * x ^ 2 - x ^ 3
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hx0 : 0 < x := one_div_pos.mpr hp_pos
  have h1x : 0 < 1 + x := by linarith
  have hbounds := hks.coeff_re_bounds_of_dual_eq hdual
  have hQp_pos : 0 < Qp := gl3LocalFactorQ_pos hp hp2 hbounds.1 hbounds.2
  have hRp_pos : 0 < Rp := gl3LocalFactorR_pos hp hp2 hbounds.2
  have hdiff : (x * Qp + 1 + S * x) * Rp / (1 + x) - (1 + S * x) * Rp / (1 + x) =
      x * Qp * Rp / (1 + x) := by ring
  rw [hdiff]
  exact div_pos (mul_pos (mul_pos hx0 hQp_pos) hRp_pos) h1x

/-- Uniform lower bound $2/5 \le G_p(p^{2i})$ for all $i \in \mathbb{N}$ at an odd prime $p$ for
self-dual $\phi$ satisfying `SatisfiesUnitaryKimSarnakAt ϕ p`. -/
theorem gl3TwistedMomentLocalFactor_even_ge {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (i : ℕ) (hks : SatisfiesUnitaryKimSarnakAt ϕ p) :
    (2 : ℝ) / 5 ≤ gl3TwistedMomentLocalFactor ϕ p (p ^ (2 * i)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hx0 : (0 : ℝ) < (1 : ℝ) / (p : ℝ) := one_div_pos.mpr hp_pos
  have h1x : (0 : ℝ) < 1 + (1 : ℝ) / (p : ℝ) := by linarith
  have hbounds := hks.coeff_re_bounds_of_dual_eq hdual
  obtain ⟨-, -, -, hlo_prod⟩ := gl3LocalFactor_shared_bounds hp hp2 hbounds.1 hbounds.2
  have hsq_ge : (2 : ℝ) / 5 ≤ gl3TwistedMomentLocalFactor ϕ p (p ^ 2) := by
    rw [gl3TwistedMomentLocalFactor_sq_eq ϕ hp hp2]
    exact (le_div_iff₀ h1x).mpr hlo_prod
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [mul_zero, pow_zero]
    linarith [gl3TwistedMomentLocalFactor_one_sub_sq_pos hdual hp hp2 hks]
  · have hpi_ne : p ^ (2 * i) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hval : padicValNat p (p ^ (2 * i)) = 2 * i := padicValNat_prime_pow_eq hp
    have heq := (gl3TwistedMomentLocalFactor_eq_of_even_pos ϕ hp hp2 hpi_ne (by omega)
      ⟨i, hval⟩).1
    rwa [heq]

end TwistedMomentLocalFactors

/-! ### 2. Sharp Local Bounds and $p^2$ Sharpness -/

section LocalFactorBounds

private lemma odd_prime_setup_aux {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    3 ≤ p ∧ (0 : ℝ) < p ∧ (0 : ℝ) < (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 / 3 ∧
      0 < 1 + (1 : ℝ) / p ∧ 1 ≤ (p : ℝ) ^ theta3 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le hp2.symm
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hx0 : (0 : ℝ) < (1 : ℝ) / p := by positivity
  have hx3 : (1 : ℝ) / p ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp3)
  exact ⟨hp3, hp_pos, hx0, hx3, by linarith, Real.one_le_rpow hp1 theta3_pos.le⟩

private lemma rpow_neg_one_plus_two_theta3_eq {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-1 + 2 * theta3) = ((p : ℝ) ^ theta3) ^ 2 * ((1 : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [Real.rpow_add hp_pos, Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
    one_div, mul_comm (p : ℝ)⁻¹, show (theta3 * (2 : ℕ)) = 2 * theta3 by push_cast; ring]

private lemma rpow_neg_two_plus_two_theta3_eq {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-2 + 2 * theta3) = ((p : ℝ) ^ theta3) ^ 2 * ((1 : ℝ) / (p : ℝ)) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h1 : (p : ℝ) ^ (-2 : ℝ) = ((1 : ℝ) / (p : ℝ)) ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp_pos.le,
      Real.rpow_natCast, one_div, inv_pow]
  have h2 : (p : ℝ) ^ (2 * theta3) = ((p : ℝ) ^ theta3) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; push_cast; ring
  rw [Real.rpow_add hp_pos, h1, h2, mul_comm]

private lemma odd_prime_rpow_sq_mul_inv_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p : ℝ) ^ theta3) ^ 2 * ((1 : ℝ) / (p : ℝ)) ≤ 3 / 4 := by
  obtain ⟨hp3, hp_pos, -, -, -, -⟩ := odd_prime_setup_aux hp hp2
  have h3p : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpow : (4 / 3 : ℝ) ≤ (p : ℝ) ^ ((2 : ℕ) / (7 : ℕ) : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (Real.rpow_nonneg hp_pos.le _)
      (by norm_num : (0 : ℝ) < (7 : ℕ)), ← Real.rpow_mul hp_pos.le,
      div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    exact (by norm_num : (4 / 3 : ℝ) ^ 7 ≤ (3 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h3p 2)
  rw [mul_one_div, div_le_iff₀ hp_pos, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 3 / 4)]
  calc ((p : ℝ) ^ theta3) ^ 2 / (3 / 4 : ℝ) = (4 / 3 : ℝ) * ((p : ℝ) ^ theta3) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ ((2 : ℕ) / (7 : ℕ) : ℝ) * ((p : ℝ) ^ theta3) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ = (p : ℝ) ^ ((2 : ℕ) / (7 : ℕ) : ℝ) * (p : ℝ) ^ (2 * theta3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 2; push_cast; ring
    _ = (p : ℝ) ^ ((2 : ℕ) / (7 : ℕ) + 2 * theta3) := (Real.rpow_add hp_pos _ _).symm
    _ = p := by rw [theta3_def]; norm_num

private lemma poly_val_zero_num_bound {T x R : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 1 / 3) (hR1 : 1 ≤ R)
    (hRx : R * x ≤ 1 / 2) (hT : |T| ≤ 2 * R) :
    |(-2 * T ^ 2 - 2 * T) * x ^ 2 + (T ^ 3 + 3 * T ^ 2 + 2 * T - 1) * x ^ 3 +
      (-2 * T ^ 3 - 2 * T ^ 2 + T - 1) * x ^ 4 + (T ^ 3 + 2 * T ^ 2 - 1) * x ^ 5 +
      (-T ^ 2 - T) * x ^ 6 + x ^ 7| ≤ 35 * (R ^ 2 * x ^ 2) := by
  have hR2ge1 : 1 ≤ R ^ 2 := by nlinarith
  have hRleR2 : R ≤ R ^ 2 := by nlinarith
  have hT2 : T ^ 2 ≤ 4 * R ^ 2 := by
    rw [← sq_abs T]; exact (pow_le_pow_left₀ (abs_nonneg _) hT 2).trans_eq (by ring)
  have hT3 : |T| ^ 3 ≤ 8 * R ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg _) hT 3).trans_eq (by ring)
  have hx2 : x ^ 2 ≤ 1 / 9 := by nlinarith
  have hx3p : x ^ 3 ≤ 1 / 27 := by nlinarith
  have hx4 : x ^ 4 ≤ 1 / 81 := by nlinarith
  have hR2x2 : 0 ≤ R ^ 2 * x ^ 2 := by positivity
  have h_a2 : |(-2 * T ^ 2 - 2 * T) * x ^ 2| ≤ 12 * (R ^ 2 * x ^ 2) := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hx0)]
    have h1 : |-2 * T ^ 2 - 2 * T| ≤ 12 * R ^ 2 := by
      have ha : |-2 * T ^ 2 - 2 * T| ≤ 2 * T ^ 2 + 2 * |T| := by
        calc |-2 * T ^ 2 - 2 * T| ≤ |-2 * T ^ 2| + |2 * T| := abs_sub _ _
          _ = 2 * T ^ 2 + 2 * |T| := by simp [abs_mul]
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg x)).trans_eq (by ring)
  have h_a3 : |(T ^ 3 + 3 * T ^ 2 + 2 * T - 1) * x ^ 3| ≤ 10 * (R ^ 2 * x ^ 2) := by
    rw [abs_mul, abs_of_pos (pow_pos hx0 3)]
    have h1 : |T ^ 3 + 3 * T ^ 2 + 2 * T - 1| ≤ |T| ^ 3 + 3 * T ^ 2 + 2 * |T| + 1 := by
      have ha := abs_sub (T ^ 3 + 3 * T ^ 2 + 2 * T) 1
      have hb := abs_add_le (T ^ 3 + 3 * T ^ 2) (2 * T)
      have hc := abs_add_le (T ^ 3) (3 * T ^ 2)
      simp only [abs_one, abs_pow, abs_mul, sq_abs, show |(2 : ℝ)| = 2 by norm_num,
        show |(3 : ℝ)| = 3 by norm_num] at ha hb hc
      linarith
    calc |T ^ 3 + 3 * T ^ 2 + 2 * T - 1| * x ^ 3
        ≤ (8 * R ^ 3 + 17 * R ^ 2) * x ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0.le 3)
      _ = (8 * (R * x) + 17 * x) * (R ^ 2 * x ^ 2) := by ring
      _ ≤ 10 * (R ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hR2x2
  have h_a4 : |(-2 * T ^ 3 - 2 * T ^ 2 + T - 1) * x ^ 4| ≤ 5 * (R ^ 2 * x ^ 2) := by
    rw [abs_mul, abs_of_pos (pow_pos hx0 4)]
    have h1 : |-2 * T ^ 3 - 2 * T ^ 2 + T - 1| ≤ 2 * |T| ^ 3 + 2 * T ^ 2 + |T| + 1 := by
      have ha := abs_sub (-2 * T ^ 3 - 2 * T ^ 2 + T) 1
      have hb := abs_add_le (-2 * T ^ 3 - 2 * T ^ 2) T
      have hc := abs_sub (-2 * T ^ 3) (2 * T ^ 2)
      simp only [abs_one, abs_pow, abs_mul, sq_abs, show |(-2 : ℝ)| = 2 by norm_num,
        show |(2 : ℝ)| = 2 by norm_num] at ha hb hc
      linarith
    have hRxx : 16 * (R * x) * x ≤ 16 * (1 / 2) * (1 / 3) := by nlinarith
    calc |-2 * T ^ 3 - 2 * T ^ 2 + T - 1| * x ^ 4
        ≤ (16 * R ^ 3 + 11 * R ^ 2) * x ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0.le 4)
      _ = (16 * (R * x) * x + 11 * x ^ 2) * (R ^ 2 * x ^ 2) := by ring
      _ ≤ 5 * (R ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hR2x2
  have h_a5 : |(T ^ 3 + 2 * T ^ 2 - 1) * x ^ 5| ≤ 2 * (R ^ 2 * x ^ 2) := by
    rw [abs_mul, abs_of_pos (pow_pos hx0 5)]
    have h1 : |T ^ 3 + 2 * T ^ 2 - 1| ≤ |T| ^ 3 + 2 * T ^ 2 + 1 := by
      have ha := abs_sub (T ^ 3 + 2 * T ^ 2) 1
      have hb := abs_add_le (T ^ 3) (2 * T ^ 2)
      simp only [abs_one, abs_pow, abs_mul, sq_abs, show |(2 : ℝ)| = 2 by norm_num] at ha hb
      linarith
    have hRxx2 : 8 * (R * x) * x ^ 2 ≤ 8 * (1 / 2) * (1 / 9) := by nlinarith
    calc |T ^ 3 + 2 * T ^ 2 - 1| * x ^ 5
        ≤ (8 * R ^ 3 + 9 * R ^ 2) * x ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0.le 5)
      _ = (8 * (R * x) * x ^ 2 + 9 * x ^ 3) * (R ^ 2 * x ^ 2) := by ring
      _ ≤ 2 * (R ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hR2x2
  have h_a67 : |(-T ^ 2 - T) * x ^ 6 + x ^ 7| ≤ 2 * (R ^ 2 * x ^ 2) := by
    have ha : |-T ^ 2 - T| ≤ 6 * R ^ 2 := by
      have h1 := abs_sub (-T ^ 2) T; rw [abs_neg, abs_sq] at h1; linarith
    have h6 : |(-T ^ 2 - T) * x ^ 6| ≤ 6 * R ^ 2 * x ^ 6 := by
      rw [abs_mul, abs_of_pos (pow_pos hx0 6)]
      exact mul_le_mul_of_nonneg_right ha (pow_nonneg hx0.le 6)
    have h7 : |x ^ 7| ≤ R ^ 2 * x ^ 6 := by
      rw [abs_of_pos (pow_pos hx0 7)]
      have : x ^ 7 ≤ 1 * x ^ 6 := by nlinarith [pow_nonneg hx0.le 6]
      exact this.trans (mul_le_mul_of_nonneg_right hR2ge1 (pow_nonneg hx0.le 6))
    have hsum : |(-T ^ 2 - T) * x ^ 6 + x ^ 7| ≤ (7 * x ^ 4) * (R ^ 2 * x ^ 2) := by
      linarith [abs_add_le ((-T ^ 2 - T) * x ^ 6) (x ^ 7),
        show 7 * R ^ 2 * x ^ 6 = (7 * x ^ 4) * (R ^ 2 * x ^ 2) by ring]
    exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith) hR2x2)
  have hreassoc : (-2 * T ^ 2 - 2 * T) * x ^ 2 + (T ^ 3 + 3 * T ^ 2 + 2 * T - 1) * x ^ 3 +
      (-2 * T ^ 3 - 2 * T ^ 2 + T - 1) * x ^ 4 + (T ^ 3 + 2 * T ^ 2 - 1) * x ^ 5 +
      (-T ^ 2 - T) * x ^ 6 + x ^ 7 =
      ((-2 * T ^ 2 - 2 * T) * x ^ 2 + (T ^ 3 + 3 * T ^ 2 + 2 * T - 1) * x ^ 3 +
        (-2 * T ^ 3 - 2 * T ^ 2 + T - 1) * x ^ 4 + (T ^ 3 + 2 * T ^ 2 - 1) * x ^ 5) +
      ((-T ^ 2 - T) * x ^ 6 + x ^ 7) := by ring
  rw [hreassoc]
  have ht1 := abs_add_le ((-2 * T ^ 2 - 2 * T) * x ^ 2 + (T ^ 3 + 3 * T ^ 2 + 2 * T - 1) * x ^ 3 +
    (-2 * T ^ 3 - 2 * T ^ 2 + T - 1) * x ^ 4 + (T ^ 3 + 2 * T ^ 2 - 1) * x ^ 5)
    ((-T ^ 2 - T) * x ^ 6 + x ^ 7)
  have ht2 := abs_add_le ((-2 * T ^ 2 - 2 * T) * x ^ 2 + (T ^ 3 + 3 * T ^ 2 + 2 * T - 1) * x ^ 3 +
    (-2 * T ^ 3 - 2 * T ^ 2 + T - 1) * x ^ 4) ((T ^ 3 + 2 * T ^ 2 - 1) * x ^ 5)
  have ht3 := abs_add_le ((-2 * T ^ 2 - 2 * T) * x ^ 2 + (T ^ 3 + 3 * T ^ 2 + 2 * T - 1) * x ^ 3)
    ((-2 * T ^ 3 - 2 * T ^ 2 + T - 1) * x ^ 4)
  have ht4 := abs_add_le ((-2 * T ^ 2 - 2 * T) * x ^ 2)
    ((T ^ 3 + 3 * T ^ 2 + 2 * T - 1) * x ^ 3)
  linarith

/-- Sharp explicit bounds at coprime indices ($v_p(l) = 0$):
$|G_p(l) - 1| \le 35\,p^{-2 + 2\theta_3}$ and $0 < 2/5 \le G_p(l)$. -/
theorem gl3TwistedMomentLocalFactor_bounds_of_padicValNat_eq_zero {ϕ : HeckeWhittakerForm}
    (hdual : ϕ.dual = ϕ) {p l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hl : l ≠ 0)
    (hval : padicValNat p l = 0) (hks : SatisfiesUnitaryKimSarnakAt ϕ p) :
    |gl3TwistedMomentLocalFactor ϕ p l - 1| ≤ 35 * (p : ℝ) ^ (-2 + 2 * theta3) ∧
      (2 : ℝ) / 5 ≤ gl3TwistedMomentLocalFactor ϕ p l := by
  have hndvd : ¬ p ∣ l := by
    intro hdvd
    rw [Nat.padicValNat_def, ← Nat.factorization_def l hp] at hval
    have hmem : p ∈ l.factorization.support := by
      rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, hl⟩
    exact Finsupp.mem_support_iff.mp hmem hval
  rw [gl3TwistedMomentLocalFactor_eq_one_of_not_dvd ϕ hp hp2 hl hndvd]
  have hge : (2 : ℝ) / 5 ≤ gl3TwistedMomentLocalFactor ϕ p 1 := by
    simpa using gl3TwistedMomentLocalFactor_even_ge hdual hp hp2 0 hks
  refine ⟨?_, hge⟩
  rw [gl3TwistedMomentLocalFactor_one_eq ϕ hp hp2]
  set S : ℝ := (ϕ.coeff p 1).re
  set T : ℝ := S - 1
  set x : ℝ := (1 : ℝ) / (p : ℝ)
  set R : ℝ := (p : ℝ) ^ theta3
  set Qp : ℝ := 1 - (S ^ 2 - 2 * S) * x + (S ^ 2 - 2 * S) * x ^ 2 - x ^ 3
  set Rp : ℝ := 1 - S * x + S * x ^ 2 - x ^ 3
  obtain ⟨-, -, hx0, hx3, h1x, hR1⟩ := odd_prime_setup_aux hp hp2
  have hbounds := hks.coeff_re_bounds_of_dual_eq hdual
  obtain ⟨-, hRx, hT, -⟩ := gl3LocalFactor_shared_bounds hp hp2 hbounds.1 hbounds.2
  have hpoly : (x * Qp + 1 + S * x) * Rp - (1 + x) =
      (-2 * T ^ 2 - 2 * T) * x ^ 2 + (T ^ 3 + 3 * T ^ 2 + 2 * T - 1) * x ^ 3 +
        (-2 * T ^ 3 - 2 * T ^ 2 + T - 1) * x ^ 4 + (T ^ 3 + 2 * T ^ 2 - 1) * x ^ 5 +
        (-T ^ 2 - T) * x ^ 6 + x ^ 7 := by
    dsimp only [Qp, Rp, T]; ring
  have hnum_abs : |(x * Qp + 1 + S * x) * Rp - (1 + x)| ≤ 35 * (R ^ 2 * x ^ 2) := by
    rw [hpoly]; exact poly_val_zero_num_bound hx0 hx3 hR1 hRx hT
  have hsub : (x * Qp + 1 + S * x) * Rp / (1 + x) - 1 =
      ((x * Qp + 1 + S * x) * Rp - (1 + x)) / (1 + x) := by
    rw [div_sub_one h1x.ne']
  rw [hsub, abs_div, abs_of_pos h1x, rpow_neg_two_plus_two_theta3_eq hp]
  calc |(x * Qp + 1 + S * x) * Rp - (1 + x)| / (1 + x)
      ≤ |(x * Qp + 1 + S * x) * Rp - (1 + x)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by linarith)
    _ = |(x * Qp + 1 + S * x) * Rp - (1 + x)| := div_one _
    _ ≤ 35 * (R ^ 2 * x ^ 2) := hnum_abs

/-- Sharp explicit bounds at positive even $p$-adic valuations ($2 \mid v_p(l)$, $v_p(l) \ge 1$):
$|G_p(l) - 1| \le 8\,p^{-1}$ and $0 < 2/5 \le G_p(l)$. -/
theorem gl3TwistedMomentLocalFactor_bounds_of_even_padicValNat {ϕ : HeckeWhittakerForm}
    (hdual : ϕ.dual = ϕ) {p l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hl : l ≠ 0)
    (hval_ne : padicValNat p l ≠ 0) (heven : 2 ∣ padicValNat p l)
    (hks : SatisfiesUnitaryKimSarnakAt ϕ p) :
    |gl3TwistedMomentLocalFactor ϕ p l - 1| ≤ 8 * (p : ℝ)⁻¹ ∧
      (2 : ℝ) / 5 ≤ gl3TwistedMomentLocalFactor ϕ p l := by
  have heq := gl3TwistedMomentLocalFactor_eq_of_even_pos ϕ hp hp2 hl hval_ne heven
  have hge : (2 : ℝ) / 5 ≤ gl3TwistedMomentLocalFactor ϕ p l := by
    rw [heq.1]; simpa using gl3TwistedMomentLocalFactor_even_ge hdual hp hp2 1 hks
  refine ⟨?_, hge⟩
  rw [heq.2]
  set S : ℝ := (ϕ.coeff p 1).re
  set x : ℝ := (1 : ℝ) / (p : ℝ)
  set Rp : ℝ := 1 - S * x + S * x ^ 2 - x ^ 3
  set R : ℝ := (p : ℝ) ^ theta3
  set T : ℝ := S - 1
  obtain ⟨-, -, hx0, hx3, h1x, -⟩ := odd_prime_setup_aux hp hp2
  have hbounds := hks.coeff_re_bounds_of_dual_eq hdual
  obtain ⟨-, hRx, hT, -⟩ := gl3LocalFactor_shared_bounds hp hp2 hbounds.1 hbounds.2
  have hR2x : R ^ 2 * x ≤ 3 / 4 := odd_prime_rpow_sq_mul_inv_le hp hp2
  have hid : (1 + S * x) * Rp - (1 + x) =
      -x + (-T ^ 2 - T) * x ^ 2 + (T ^ 2 + 2 * T) * x ^ 3 - (T + 1) * x ^ 4 := by
    dsimp only [Rp, T]; ring
  have hT2 : T ^ 2 ≤ 4 * R ^ 2 := by
    rw [← sq_abs T]; exact (pow_le_pow_left₀ (abs_nonneg _) hT 2).trans_eq (by ring)
  have hT2x : T ^ 2 * x ≤ 3 := by
    calc T ^ 2 * x ≤ (4 * R ^ 2) * x := mul_le_mul_of_nonneg_right hT2 hx0.le
      _ = 4 * (R ^ 2 * x) := by ring
      _ ≤ 3 := by linarith
  have hTx : |T| * x ≤ 1 := by
    calc |T| * x ≤ (2 * R) * x := mul_le_mul_of_nonneg_right hT hx0.le
      _ = 2 * (R * x) := by ring
      _ ≤ 1 := by linarith
  have h_x : |-x| ≤ x := by rw [abs_neg, abs_of_pos hx0]
  have h1 : |(-T ^ 2 - T) * x ^ 2| ≤ 4 * x := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hx0)]
    have ha : |-T ^ 2 - T| ≤ T ^ 2 + |T| := by
      have := abs_sub (-T ^ 2) T; rwa [abs_neg, abs_sq] at this
    calc |-T ^ 2 - T| * x ^ 2 ≤ (T ^ 2 + |T|) * x * x := by
          rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right ha (sq_nonneg x)
      _ ≤ 4 * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
  have h2 : |(T ^ 2 + 2 * T) * x ^ 3| ≤ 5 / 3 * x := by
    rw [abs_mul, abs_of_pos (pow_pos hx0 3)]
    have ha : |T ^ 2 + 2 * T| ≤ T ^ 2 + 2 * |T| := by
      calc |T ^ 2 + 2 * T| ≤ |T ^ 2| + |2 * T| := abs_add_le _ _
        _ = T ^ 2 + 2 * |T| := by simp [abs_mul]
    have h2' : (T ^ 2 + 2 * |T|) * x ≤ 5 := by linarith
    calc |T ^ 2 + 2 * T| * x ^ 3 ≤ ((T ^ 2 + 2 * |T|) * x) * x * x := by
          have : (T ^ 2 + 2 * |T|) * x * x * x = (T ^ 2 + 2 * |T|) * x ^ 3 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right ha (pow_nonneg hx0.le 3)
      _ ≤ 5 * (1 / 3) * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2' hx3 hx0.le (by norm_num)) hx0.le
      _ = 5 / 3 * x := by ring
  have h3 : |(T + 1) * x ^ 4| ≤ 1 / 3 * x := by
    rw [abs_mul, abs_of_pos (pow_pos hx0 4)]
    have ha : |T + 1| ≤ |T| + 1 := (abs_add_le T 1).trans_eq (by rw [abs_one])
    have hx2 : x ^ 2 ≤ 1 / 9 := by nlinarith
    have hx3p : x ^ 3 ≤ 1 / 27 := by nlinarith
    have hb : (|T| + 1) * x ^ 3 ≤ 1 / 3 := by
      calc (|T| + 1) * x ^ 3 = (|T| * x) * x ^ 2 + x ^ 3 := by ring
        _ ≤ 1 * (1 / 9) + 1 / 27 := add_le_add (mul_le_mul hTx hx2 (sq_nonneg x) zero_le_one) hx3p
        _ ≤ 1 / 3 := by norm_num
    calc |T + 1| * x ^ 4 ≤ ((|T| + 1) * x ^ 3) * x := by
          rw [mul_assoc, ← pow_succ]; exact mul_le_mul_of_nonneg_right ha (pow_nonneg hx0.le 4)
      _ ≤ 1 / 3 * x := mul_le_mul_of_nonneg_right hb hx0.le
  have hnum : |(1 + S * x) * Rp - (1 + x)| ≤ 8 * x := by
    rw [hid]
    have ht1 := abs_sub (-x + (-T ^ 2 - T) * x ^ 2 + (T ^ 2 + 2 * T) * x ^ 3) ((T + 1) * x ^ 4)
    have ht2 := abs_add_le (-x + (-T ^ 2 - T) * x ^ 2) ((T ^ 2 + 2 * T) * x ^ 3)
    have ht3 := abs_add_le (-x) ((-T ^ 2 - T) * x ^ 2)
    linarith
  rw [div_sub_one h1x.ne', abs_div, abs_of_pos h1x]
  calc |(1 + S * x) * Rp - (1 + x)| / (1 + x)
      ≤ |(1 + S * x) * Rp - (1 + x)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by linarith)
    _ = |(1 + S * x) * Rp - (1 + x)| := div_one _
    _ ≤ 8 * x := hnum
    _ = 8 * (p : ℝ)⁻¹ := by dsimp only [x]; rw [one_div]

/-- Sharp explicit bound at odd $p$-adic valuations ($2 \nmid v_p(l)$):
$|G_p(l) - \mathrm{Re}\,\lambda(p, 1)| \le 14\,p^{-1 + 2\theta_3}$. -/
theorem gl3TwistedMomentLocalFactor_bound_of_odd_padicValNat {ϕ : HeckeWhittakerForm}
    (hdual : ϕ.dual = ϕ) {p l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hl : l ≠ 0)
    (hodd : ¬ 2 ∣ padicValNat p l) (hks : SatisfiesUnitaryKimSarnakAt ϕ p) :
    |gl3TwistedMomentLocalFactor ϕ p l - (ϕ.coeff p 1).re| ≤ 14 * (p : ℝ) ^ (-1 + 2 * theta3) := by
  rw [(gl3TwistedMomentLocalFactor_eq_of_odd ϕ hp hp2 hl hodd).2]
  set S : ℝ := (ϕ.coeff p 1).re
  set x : ℝ := (1 : ℝ) / (p : ℝ)
  set Rp : ℝ := 1 - S * x + S * x ^ 2 - x ^ 3
  set R : ℝ := (p : ℝ) ^ theta3
  obtain ⟨-, -, hx0, hx3, h1x, hR1⟩ := odd_prime_setup_aux hp hp2
  have hbounds := hks.coeff_re_bounds_of_dual_eq hdual
  obtain ⟨-, -, hT, -⟩ := gl3LocalFactor_shared_bounds hp hp2 hbounds.1 hbounds.2
  have hS_abs : |S| ≤ 3 * R := by
    have h1 := abs_add_le (S - 1) 1
    rw [sub_add_cancel, abs_one] at h1
    linarith
  have hR2ge1 : 1 ≤ R ^ 2 := by nlinarith
  have hRleR2 : R ≤ R ^ 2 := by nlinarith
  have hS2 : S ^ 2 ≤ 9 * R ^ 2 := by
    rw [← sq_abs S]; exact (pow_le_pow_left₀ (abs_nonneg _) hS_abs 2).trans_eq (by ring)
  have hid : (S + x) * Rp - S * (1 + x) =
      (-S ^ 2 - S + 1) * x + (S ^ 2 - S) * x ^ 2 - x ^ 4 := by
    dsimp only [Rp]; ring
  have h1 : |(-S ^ 2 - S + 1) * x| ≤ 13 * (R ^ 2 * x) := by
    rw [abs_mul, abs_of_pos hx0]
    have ha : |-S ^ 2 - S + 1| ≤ 13 * R ^ 2 := by
      have h1' := abs_add_le (-S ^ 2 - S) 1
      have h2' := abs_sub (-S ^ 2) S
      rw [abs_one] at h1'; rw [abs_neg, abs_sq] at h2'; linarith
    exact (mul_le_mul_of_nonneg_right ha hx0.le).trans_eq (by ring)
  have h2 : |(S ^ 2 - S) * x ^ 2| ≤ 12 * x * (R ^ 2 * x) := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hx0)]
    have ha : |S ^ 2 - S| ≤ 12 * R ^ 2 := by
      have h1' := abs_sub (S ^ 2) S; rw [abs_sq] at h1'; linarith
    exact (mul_le_mul_of_nonneg_right ha (sq_nonneg x)).trans_eq (by ring)
  have h3 : |x ^ 4| ≤ x * (R ^ 2 * x) := by
    rw [abs_of_pos (pow_pos hx0 4)]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    calc x ^ 4 = x ^ 2 * (x * x) := by ring
      _ ≤ 1 * (x * x) := mul_le_mul_of_nonneg_right hx2 (by positivity)
      _ ≤ R ^ 2 * (x * x) := mul_le_mul_of_nonneg_right hR2ge1 (by positivity)
      _ = x * (R ^ 2 * x) := by ring
  have hnum : |(S + x) * Rp - S * (1 + x)| ≤ 14 * (1 + x) * (R ^ 2 * x) := by
    rw [hid]
    have ht1 := abs_sub ((-S ^ 2 - S + 1) * x + (S ^ 2 - S) * x ^ 2) (x ^ 4)
    have ht2 := abs_add_le ((-S ^ 2 - S + 1) * x) ((S ^ 2 - S) * x ^ 2)
    have hR2x : 0 ≤ R ^ 2 * x := by positivity
    have hcoeff : (13 + 13 * x) * (R ^ 2 * x) ≤ 14 * (1 + x) * (R ^ 2 * x) :=
      mul_le_mul_of_nonneg_right (by linarith) hR2x
    linarith
  have hsub : (S + x) * Rp / (1 + x) - S = ((S + x) * Rp - S * (1 + x)) / (1 + x) := by
    rw [div_sub' h1x.ne']; ring
  rw [hsub, abs_div, abs_of_pos h1x, div_le_iff₀ h1x, rpow_neg_one_plus_two_theta3_eq hp]
  exact hnum.trans_eq (by ring)

/-- Sharpness witness for `G_p(p^2)`: at $l = p^2$, $|G_p(p^2) - 1|$ decays like $p^{-1}$ rather
than $p^{-2 + 2\theta_3 + \varepsilon}$ (specifically, $|G_p(p^2) - 1| > p^{-2 + 2\theta_3 + 1/14}$
for all sufficiently large primes $p$). -/
theorem exists_prime_gl3TwistedMomentLocalFactor_sq_gt (ϕ : HeckeWhittakerForm)
    (hdual : ϕ.dual = ϕ) (hks : ∀ p : ℕ, p.Prime → p ≠ 2 → SatisfiesUnitaryKimSarnakAt ϕ p) :
    ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      (p : ℝ) ^ (-2 + 2 * theta3 + (1 : ℝ) / 14) <
        |gl3TwistedMomentLocalFactor ϕ p (p ^ 2) - 1| := by
  refine ⟨1000000, fun p hp hpP ↦ ?_⟩
  have hp2 : p ≠ 2 := by omega
  rw [gl3TwistedMomentLocalFactor_sq_eq ϕ hp hp2]
  set S : ℝ := (ϕ.coeff p 1).re
  set x : ℝ := (1 : ℝ) / (p : ℝ)
  set Rp : ℝ := 1 - S * x + S * x ^ 2 - x ^ 3
  set R : ℝ := (p : ℝ) ^ theta3
  set T : ℝ := S - 1
  obtain ⟨-, hp_pos, hx0, -, h1x, hR1⟩ := odd_prime_setup_aux hp hp2
  have hpr : (1000000 : ℝ) ≤ p := by exact_mod_cast hpP
  have hxp : x ≤ 1 / 1000000 := one_div_le_one_div_of_le (by norm_num) hpr
  obtain ⟨hlo, hhi⟩ := (hks p hp hp2).coeff_re_bounds_of_dual_eq hdual
  obtain ⟨-, -, hT_abs, -⟩ := gl3LocalFactor_shared_bounds hp hp2 hlo hhi
  have hid : (1 + S * x) * Rp - (1 + x) =
      -x + (-T ^ 2 - T) * x ^ 2 + (T ^ 2 + 2 * T) * x ^ 3 - (T + 1) * x ^ 4 := by
    dsimp only [Rp, T]; ring
  have hT2 : T ^ 2 ≤ 4 * R ^ 2 := by
    rw [← sq_abs T]; exact (pow_le_pow_left₀ (abs_nonneg _) hT_abs 2).trans_eq (by ring)
  have hR2x : R ^ 2 * x ≤ 1 / 50 := by
    have h1 : (p : ℝ) ^ (-((2 : ℕ) / (7 : ℕ) : ℝ)) ≤
        (1000000 : ℝ) ^ (-((2 : ℕ) / (7 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hpr (by norm_num))
    have h2 : (1000000 : ℝ) ^ (-((2 : ℕ) / (7 : ℕ) : ℝ)) ≤ 1 / 50 := by
      rw [Real.rpow_neg (by norm_num), ← one_div,
        one_div_le_one_div (by positivity) (by norm_num : (0 : ℝ) < 50),
        ← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < (7 : ℕ)),
        ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by norm_num),
        Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    have h7 : R ^ 2 * x = (p : ℝ) ^ (-((2 : ℕ) / (7 : ℕ) : ℝ)) := by
      dsimp only [R, x]
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_neg_one, ← Real.rpow_add hp_pos, theta3_def]
      congr 1; norm_num
    rw [h7]; exact h1.trans h2
  have hRx : R * x ≤ 1 / 50 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : R ≤ R ^ 2) hx0.le).trans hR2x
  have hT2x : T ^ 2 * x ≤ 4 / 50 := by
    calc T ^ 2 * x ≤ (4 * R ^ 2) * x := mul_le_mul_of_nonneg_right hT2 hx0.le
      _ = 4 * (R ^ 2 * x) := by ring
      _ ≤ 4 / 50 := by linarith
  have hTx : |T| * x ≤ 2 / 50 := by
    calc |T| * x ≤ (2 * R) * x := mul_le_mul_of_nonneg_right hT_abs hx0.le
      _ = 2 * (R * x) := by ring
      _ ≤ 2 / 50 := by linarith
  have herr : |(-T ^ 2 - T) * x ^ 2 + (T ^ 2 + 2 * T) * x ^ 3 - (T + 1) * x ^ 4| ≤ 1 / 4 * x := by
    have h1 : |(-T ^ 2 - T) * x ^ 2| ≤ 3 / 25 * x := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hx0)]
      have ha : |-T ^ 2 - T| ≤ T ^ 2 + |T| := by
        have := abs_sub (-T ^ 2) T; rwa [abs_neg, abs_sq] at this
      calc |-T ^ 2 - T| * x ^ 2 ≤ ((T ^ 2 + |T|) * x) * x := by
            rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right ha (sq_nonneg x)
        _ ≤ 3 / 25 * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
    have h2 : |(T ^ 2 + 2 * T) * x ^ 3| ≤ 1 / 100 * x := by
      rw [abs_mul, abs_of_pos (pow_pos hx0 3)]
      have ha : |T ^ 2 + 2 * T| ≤ T ^ 2 + 2 * |T| := by
        calc |T ^ 2 + 2 * T| ≤ |T ^ 2| + |2 * T| := abs_add_le _ _
          _ = T ^ 2 + 2 * |T| := by simp [abs_mul]
      calc |T ^ 2 + 2 * T| * x ^ 3 ≤ ((T ^ 2 + 2 * |T|) * x) * x * x := by
            have : (T ^ 2 + 2 * |T|) * x * x * x = (T ^ 2 + 2 * |T|) * x ^ 3 := by ring
            rw [this]; exact mul_le_mul_of_nonneg_right ha (pow_nonneg hx0.le 3)
        _ ≤ 4 / 25 * (1 / 1000000) * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hxp hx0.le (by norm_num)) hx0.le
        _ ≤ 1 / 100 * x := by linarith
    have h3 : |(T + 1) * x ^ 4| ≤ 1 / 100 * x := by
      rw [abs_mul, abs_of_pos (pow_pos hx0 4)]
      have ha : |T + 1| ≤ |T| + 1 := (abs_add_le T 1).trans_eq (by rw [abs_one])
      have hx2 : x ^ 2 ≤ 1 / 1000000 ^ 2 := by nlinarith
      have hx3p : x ^ 3 ≤ 1 / 1000000 ^ 3 := by nlinarith
      have hb : (|T| + 1) * x ^ 3 ≤ 1 / 100 := by
        calc (|T| + 1) * x ^ 3 = (|T| * x) * x ^ 2 + x ^ 3 := by ring
          _ ≤ (2 / 50) * (1 / 1000000 ^ 2) + 1 / 1000000 ^ 3 :=
              add_le_add (mul_le_mul hTx hx2 (sq_nonneg x) (by norm_num)) hx3p
          _ ≤ 1 / 100 := by norm_num
      calc |T + 1| * x ^ 4 ≤ ((|T| + 1) * x ^ 3) * x := by
            rw [mul_assoc, ← pow_succ]; exact mul_le_mul_of_nonneg_right ha (pow_nonneg hx0.le 4)
        _ ≤ 1 / 100 * x := mul_le_mul_of_nonneg_right hb hx0.le
    have ht1 := abs_sub ((-T ^ 2 - T) * x ^ 2 + (T ^ 2 + 2 * T) * x ^ 3) ((T + 1) * x ^ 4)
    have ht2 := abs_add_le ((-T ^ 2 - T) * x ^ 2) ((T ^ 2 + 2 * T) * x ^ 3)
    linarith
  have hnum_ge : 3 / 4 * x ≤ |(1 + S * x) * Rp - (1 + x)| := by
    rw [hid]
    set E : ℝ := (-T ^ 2 - T) * x ^ 2 + (T ^ 2 + 2 * T) * x ^ 3 - (T + 1) * x ^ 4
    have htri := abs_sub_abs_le_abs_sub (-x) (-E)
    rw [sub_neg_eq_add, abs_neg, abs_of_pos hx0, abs_neg] at htri
    have hadd : -x + (-T ^ 2 - T) * x ^ 2 + (T ^ 2 + 2 * T) * x ^ 3 - (T + 1) * x ^ 4 = -x + E := by
      dsimp only [E]; ring
    rw [hadd]; linarith
  have hdiv_ge : 1 / 2 * x ≤ |(1 + S * x) * Rp / (1 + x) - 1| := by
    rw [div_sub_one h1x.ne', abs_div, abs_of_pos h1x, le_div_iff₀ h1x]
    calc 1 / 2 * x * (1 + x) ≤ 1 / 2 * x * (1 + 1 / 1000000) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 3 / 4 * x := by linarith
      _ ≤ |(1 + S * x) * Rp - (1 + x)| := hnum_ge
  have hpow_lt : (p : ℝ) ^ (-2 + 2 * theta3 + (1 : ℝ) / 14) < 1 / 2 * x := by
    have hexp : (-2 + 2 * theta3 + (1 : ℝ) / 14) = -1 + -((3 : ℕ) / (14 : ℕ) : ℝ) := by
      rw [theta3_def]; norm_num
    rw [hexp, Real.rpow_add hp_pos, Real.rpow_neg_one]
    have hx_eq : x = (p : ℝ)⁻¹ := by dsimp only [x]; rw [one_div]
    rw [hx_eq]
    have h314 : (p : ℝ) ^ (-((3 : ℕ) / (14 : ℕ) : ℝ)) < 1 / 2 := by
      rw [Real.rpow_neg hp_pos.le, ← one_div,
        one_div_lt_one_div (by positivity) (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_lt_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < (14 : ℕ)),
        ← Real.rpow_mul hp_pos.le, div_mul_cancel₀ _ (by norm_num),
        Real.rpow_natCast, Real.rpow_natCast]
      exact (by norm_num : (2 : ℝ) ^ 14 < (1000000 : ℝ) ^ 3).trans_le
        (pow_le_pow_left₀ (by norm_num) hpr 3)
    calc (p : ℝ)⁻¹ * (p : ℝ) ^ (-((3 : ℕ) / (14 : ℕ) : ℝ)) < (p : ℝ)⁻¹ * (1 / 2) :=
          mul_lt_mul_of_pos_left h314 (inv_pos.mpr hp_pos)
      _ = 1 / 2 * (p : ℝ)⁻¹ := by ring
  exact hpow_lt.trans_le hdiv_ge

end LocalFactorBounds

/-! ### 3. Global Odd-Prime Euler Product $G(l)$ and Squarefree-Core $H$-Bound -/

section ProductAndHBound

/-- Global odd-prime Euler product $G(l) = \prod'_{p > 2} G_p(l)$. -/
@[expose] noncomputable def gl3TwistedMomentProduct (ϕ : HeckeWhittakerForm) (l : ℕ) : ℝ :=
  ∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2}, gl3TwistedMomentLocalFactor ϕ p.1 l

/-- Definitional equation for `PaperLib.AutomorphicForm.gl3TwistedMomentProduct`. -/
lemma gl3TwistedMomentProduct_def (ϕ : HeckeWhittakerForm) (l : ℕ) :
    gl3TwistedMomentProduct ϕ l =
      ∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2}, gl3TwistedMomentLocalFactor ϕ p.1 l := rfl

private lemma gl3TwistedMomentLocalFactor_prime_summable_aux {ϕ : HeckeWhittakerForm}
    (hdual : ϕ.dual = ϕ) {l : ℕ} (hl : l ≠ 0)
    (hks : ∀ p : ℕ, p.Prime → p ≠ 2 → SatisfiesUnitaryKimSarnakAt ϕ p) :
    Summable (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} ↦
      ‖gl3TwistedMomentLocalFactor ϕ p.1 l - 1‖) := by
  have hexp : -2 + 2 * theta3 < -1 := by rw [theta3_def]; norm_num
  have hsum_nat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 + 2 * theta3)) :=
    Real.summable_nat_rpow.mpr hexp
  have hsum_pr : Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-2 + 2 * theta3)) :=
    hsum_nat.comp_injective Nat.Primes.coe_nat_injective
  have hsum_sub : Summable (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} ↦
      35 * ((p.1 : ℕ) : ℝ) ^ (-2 + 2 * theta3)) :=
    (hsum_pr.comp_injective Subtype.coe_injective).mul_left 35
  refine hsum_sub.of_norm_bounded_eventually ?_
  have hfin : (l.primeFactors : Set ℕ).Finite := l.primeFactors.finite_toSet
  have hev : ∀ᶠ p : {p : Nat.Primes // (p : ℕ) ≠ 2} in Filter.cofinite,
      (p.1 : ℕ) ∉ l.primeFactors := by
    rw [Filter.eventually_cofinite]
    have hinj : Function.Injective (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} ↦ (p.1 : ℕ)) :=
      Nat.Primes.coe_nat_injective.comp Subtype.coe_injective
    have hpre : ((fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} ↦ (p.1 : ℕ)) ⁻¹'
        (l.primeFactors : Set ℕ)).Finite := hfin.preimage hinj.injOn
    exact hpre.subset fun p hp ↦ by simpa using hp
  filter_upwards [hev] with p hp_not_mem
  have hp_pr : (p.1 : ℕ).Prime := p.1.prop
  have hp2 : (p.1 : ℕ) ≠ 2 := p.2
  have hndvd : ¬ (p.1 : ℕ) ∣ l := fun hdvd ↦
    hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, hl⟩)
  have hval : padicValNat (p.1 : ℕ) l = 0 := padicValNat_eq_zero_of_not_dvd hp_pr hndvd
  have hbd := (gl3TwistedMomentLocalFactor_bounds_of_padicValNat_eq_zero hdual hp_pr hp2 hl hval
    (hks (p.1 : ℕ) hp_pr hp2)).1
  rw [norm_norm, Real.norm_eq_abs]
  exact hbd

/-- Unconditional convergence of the odd-prime Euler product defining `gl3TwistedMomentProduct ϕ l`.
-/
theorem multipliable_gl3TwistedMomentLocalFactor {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ)
    {l : ℕ} (hl : l ≠ 0) (hks : ∀ p : ℕ, p.Prime → p ≠ 2 → SatisfiesUnitaryKimSarnakAt ϕ p) :
    Multipliable
      (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} ↦ gl3TwistedMomentLocalFactor ϕ p.1 l) := by
  have h := multipliable_one_add_of_summable
    (gl3TwistedMomentLocalFactor_prime_summable_aux hdual hl hks)
  simpa only [add_sub_cancel] using h

private lemma gl3TwistedMomentLocalFactor_one_pos {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ)
    (hks : ∀ p : ℕ, p.Prime → p ≠ 2 → SatisfiesUnitaryKimSarnakAt ϕ p)
    (p : Nat.Primes) (hp2 : (p : ℕ) ≠ 2) :
    0 < gl3TwistedMomentLocalFactor ϕ p 1 := by
  have hge : (2 : ℝ) / 5 ≤ gl3TwistedMomentLocalFactor ϕ p 1 := by
    simpa using gl3TwistedMomentLocalFactor_even_ge hdual p.prop hp2 0 (hks p p.prop hp2)
  linarith

/-- Strict positivity $G(1) > 0$ at $l = 1$. -/
theorem gl3TwistedMomentProduct_one_pos {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ)
    (hks : ∀ p : ℕ, p.Prime → p ≠ 2 → SatisfiesUnitaryKimSarnakAt ϕ p) :
    0 < gl3TwistedMomentProduct ϕ 1 := by
  rw [gl3TwistedMomentProduct_def]
  have hne : ∀ p : {p : Nat.Primes // (p : ℕ) ≠ 2},
      1 + (gl3TwistedMomentLocalFactor ϕ p.1 1 - 1) ≠ 0 := by
    intro p
    rw [add_sub_cancel]
    exact (gl3TwistedMomentLocalFactor_one_pos hdual hks p.1 p.2).ne'
  have hsum := gl3TwistedMomentLocalFactor_prime_summable_aux hdual one_ne_zero hks
  have hprod_ne : (∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2},
      gl3TwistedMomentLocalFactor ϕ p.1 1) ≠ 0 := by
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hne hsum
  have hnonneg : 0 ≤ ∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2},
      gl3TwistedMomentLocalFactor ϕ p.1 1 :=
    tprod_nonneg fun p ↦ (gl3TwistedMomentLocalFactor_one_pos hdual hks p.1 p.2).le
  exact lt_of_le_of_ne hnonneg hprod_ne.symm

private lemma tprod_oddPrimes_split (f g : ℕ → ℝ) {l : ℕ} (hl : l ≠ 0)
    (hsum_c : Summable (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ ¬ (p : ℕ) ∣ l} ↦ ‖f p.1 - 1‖))
    (heq : ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ¬ (p : ℕ) ∣ l → f p = g p) :
    (∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2}, f p.1) =
      (∏ p ∈ l.primeFactors.filter (· ≠ 2), f p) *
        ∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ ¬ (p : ℕ) ∣ l}, g p.1 := by
  let oddFac : Finset ℕ := l.primeFactors.filter (· ≠ 2)
  let emb : {x // x ∈ oddFac} ↪ {p : Nat.Primes // (p : ℕ) ≠ 2} :=
    ⟨fun p ↦ ⟨⟨p.1, Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1⟩,
      (Finset.mem_filter.mp p.2).2⟩, fun a b hab ↦ by
      ext; exact congrArg (fun z ↦ (z.1 : ℕ)) hab⟩
  let S : Finset {p : Nat.Primes // (p : ℕ) ≠ 2} := oddFac.attach.map emb
  have hmemS : ∀ x : {p : Nat.Primes // (p : ℕ) ≠ 2}, x ∈ S ↔ (x.1 : ℕ) ∣ l := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_map.mp hx with ⟨q, -, hEq⟩
      have hql : q.1 ∣ l := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp q.2).1
      have hqeq : q.1 = (x.1 : ℕ) := congrArg (fun z ↦ (z.1 : ℕ)) hEq
      exact hqeq ▸ hql
    · intro hdvd
      refine Finset.mem_map.mpr ⟨⟨(x.1 : ℕ), Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨x.1.prop, hdvd, hl⟩, x.2⟩⟩, Finset.mem_attach _ _, rfl⟩
  let sSet : Set {p : Nat.Primes // (p : ℕ) ≠ 2} := (S : Set {p : Nat.Primes // (p : ℕ) ≠ 2})
  let e : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ ¬ (p : ℕ) ∣ l} ≃ (sSetᶜ : Set _) :=
    { toFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 ((hmemS ⟨y.1, y.2.1⟩).mp h)⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2, fun hdvd ↦ x.2 ((hmemS x.1).mpr hdvd)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hm_s : Multipliable ((fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} ↦ f p.1) ∘ (↑) : sSet → ℝ) :=
    (S.hasProd (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} ↦ f p.1)).multipliable
  have hm_c_e : Multipliable (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ ¬ (p : ℕ) ∣ l} ↦ f p.1) := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum_c
  have hm_c : Multipliable ((fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} ↦ f p.1) ∘ (↑) :
      (sSetᶜ : Set _) → ℝ) :=
    (e.multipliable_iff (f := fun x : (sSetᶜ : Set _) ↦ f x.1.1)).mp hm_c_e
  have hsplit := hm_s.tprod_mul_tprod_compl hm_c
  have hprod_eq : (∏' x : sSet, f x.1.1) = ∏ p ∈ oddFac, f p := by
    have h1 := Finset.tprod_subtype S (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} ↦ f p.1)
    change (∏' x : sSet, f x.1.1) = ∏ p ∈ S, f p.1 at h1
    rw [h1, Finset.prod_map]
    exact Finset.prod_attach oddFac f
  have htprod_eq : (∏' x : (sSetᶜ : Set _), f x.1.1) =
      ∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ ¬ (p : ℕ) ∣ l}, g p.1 := by
    rw [← e.tprod_eq]
    exact tprod_congr fun p ↦ heq p.1 p.2.1 p.2.2
  exact hsplit.symm.trans (congrArg₂ (· * ·) hprod_eq htprod_eq)

/-- Prime-support splitting $G(l) = \bigl(\prod_{p \mid l, p > 2} G_p(l)\bigr)
\prod'_{p \nmid l, p > 2} G_p(1)$. -/
theorem gl3TwistedMomentProduct_eq_prod_mul_tprod {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ)
    {l : ℕ} (hl : l ≠ 0) (hks : ∀ p : ℕ, p.Prime → p ≠ 2 → SatisfiesUnitaryKimSarnakAt ϕ p) :
    gl3TwistedMomentProduct ϕ l =
      (∏ p ∈ l.primeFactors.filter (· ≠ 2), gl3TwistedMomentLocalFactor ϕ p l) *
        ∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ ¬ (p : ℕ) ∣ l},
          gl3TwistedMomentLocalFactor ϕ p.1 1 := by
  let ι : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ ¬ (p : ℕ) ∣ l} → {p : Nat.Primes // (p : ℕ) ≠ 2} :=
    fun p ↦ ⟨p.1, p.2.1⟩
  have hsum_c : Summable (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ ¬ (p : ℕ) ∣ l} ↦
      ‖gl3TwistedMomentLocalFactor ϕ p.1 l - 1‖) :=
    (gl3TwistedMomentLocalFactor_prime_summable_aux hdual hl hks).comp_injective
      (i := ι) fun _ _ hab ↦ Subtype.ext (congrArg (fun z ↦ z.1) hab)
  exact tprod_oddPrimes_split (fun p ↦ gl3TwistedMomentLocalFactor ϕ p l)
    (fun p ↦ gl3TwistedMomentLocalFactor ϕ p 1) hl hsum_c
    (fun p hp2 hndvd ↦ gl3TwistedMomentLocalFactor_eq_one_of_not_dvd ϕ p.prop hp2 hl hndvd)

/-- Squarefree-core logarithmic upper bound $H_\varepsilon(\phi; l)$ matching Lemma 3.1 of Hua–Huang
with $(l)_1 = \mathrm{sqfreeCore}(l)$. -/
@[expose] noncomputable def gl3TwistedMomentHBound (ϕ : HeckeWhittakerForm) (ε : ℝ) (l : ℕ) :
    ℝ :=
  let S : Finset ℕ := (sqfreeCore l).primeFactors
  let f (p : ℕ) : ℝ := ‖ϕ.coeff p 1‖ + (p : ℝ) ^ (-1 + 2 * theta3 + ε)
  (∏ p ∈ S, f p) +
    ∑ p ∈ S, (p : ℝ) ^ (-1 + 2 * theta3) * Real.log (p : ℝ) * ∏ q ∈ S.erase p, f q

/-- Definitional equation for `PaperLib.AutomorphicForm.gl3TwistedMomentHBound`. -/
lemma gl3TwistedMomentHBound_def (ϕ : HeckeWhittakerForm) (ε : ℝ) (l : ℕ) :
    gl3TwistedMomentHBound ϕ ε l =
      let S : Finset ℕ := (sqfreeCore l).primeFactors
      let f (p : ℕ) : ℝ := ‖ϕ.coeff p 1‖ + (p : ℝ) ^ (-1 + 2 * theta3 + ε)
      (∏ p ∈ S, f p) +
        ∑ p ∈ S, (p : ℝ) ^ (-1 + 2 * theta3) * Real.log (p : ℝ) * ∏ q ∈ S.erase p, f q := rfl

/-- Strict positivity $H_\varepsilon(\phi; l) > 0$. -/
theorem gl3TwistedMomentHBound_pos (ϕ : HeckeWhittakerForm) (ε : ℝ) (l : ℕ) :
    0 < gl3TwistedMomentHBound ϕ ε l := by
  rw [gl3TwistedMomentHBound_def]
  set S : Finset ℕ := (sqfreeCore l).primeFactors
  set f : ℕ → ℝ := fun p ↦ ‖ϕ.coeff p 1‖ + (p : ℝ) ^ (-1 + 2 * theta3 + ε)
  have hf_pos : ∀ p ∈ S, 0 < f p := fun p hp ↦
    add_pos_of_nonneg_of_pos (norm_nonneg _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) _)
  have hprod : 0 < ∏ p ∈ S, f p := Finset.prod_pos hf_pos
  have hsum : 0 ≤ ∑ p ∈ S,
      (p : ℝ) ^ (-1 + 2 * theta3) * Real.log (p : ℝ) * ∏ q ∈ S.erase p, f q := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)))
      (Finset.prod_nonneg fun q hq ↦ (hf_pos q (Finset.mem_of_mem_erase hq)).le)
  linarith

private lemma sqfreeCore_sq_mul_local {b l : ℕ} (hb : 0 < b) :
    sqfreeCore (b ^ 2 * l) = sqfreeCore l := by
  by_cases hl : l = 0
  · subst hl; simp [sqfreeCore_zero]
  · refine sqfreeCore_eq_of_sq_mul_squarefree (squarefree_sqfreeCore l)
      (mul_pos hb (sqfreeRoot_pos (Nat.pos_of_ne_zero hl))) ?_
    rw [mul_pow, mul_assoc, sqfreeRoot_sq_mul_sqfreeCore]

/-- Square-factor invariance $H_\varepsilon(\phi; b^2 l) = H_\varepsilon(\phi; l)$ for $b \ge 1$. -/
theorem gl3TwistedMomentHBound_sq_mul (ϕ : HeckeWhittakerForm) (ε : ℝ) {b : ℕ} (hb : 0 < b)
    (l : ℕ) : gl3TwistedMomentHBound ϕ ε (b ^ 2 * l) = gl3TwistedMomentHBound ϕ ε l := by
  simp only [gl3TwistedMomentHBound_def, sqfreeCore_sq_mul_local hb]

/-- Monotonicity of `PaperLib.AutomorphicForm.gl3TwistedMomentHBound` in $\varepsilon$. -/
theorem gl3TwistedMomentHBound_mono (ϕ : HeckeWhittakerForm) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (l : ℕ) : gl3TwistedMomentHBound ϕ ε₁ l ≤ gl3TwistedMomentHBound ϕ ε₂ l := by
  rw [gl3TwistedMomentHBound_def, gl3TwistedMomentHBound_def]
  set S : Finset ℕ := (sqfreeCore l).primeFactors
  let f₁ : ℕ → ℝ := fun p ↦ ‖ϕ.coeff p 1‖ + (p : ℝ) ^ (-1 + 2 * theta3 + ε₁)
  let f₂ : ℕ → ℝ := fun p ↦ ‖ϕ.coeff p 1‖ + (p : ℝ) ^ (-1 + 2 * theta3 + ε₂)
  have hf_le : ∀ p ∈ S, 0 ≤ f₁ p ∧ f₁ p ≤ f₂ p := fun p hp ↦
    ⟨add_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      add_le_add_right (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le) (by linarith)) _⟩
  refine add_le_add
    (Finset.prod_le_prod₀ (fun p hp ↦ (hf_le p hp).1) (fun p hp ↦ (hf_le p hp).2))
    (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun q hq ↦ (hf_le q (Finset.mem_of_mem_erase hq)).1)
        (fun q hq ↦ (hf_le q (Finset.mem_of_mem_erase hq)).2))
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))))

end ProductAndHBound

end PaperLib.AutomorphicForm
