module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Weil Purity, Tempered Satake Parameters, and Generalized Ramanujan–Petersson Bounds

This module formalizes the archimedean core of unramified Satake–Frobenius compatibility for
$\mathrm{GL}_n$, bridging Deligne's Weil-$q$ purity of weight $w = n - 1$ on $\ell$-adic
cohomology of compact unitary Shimura varieties and Ramanujan–Petersson temperedness
($|\alpha_i| = 1$) of unramified Satake parameters:
* Weil-$q$ purity (`IsWeilPure`), temperedness (`IsTemperedSatake`), conjugate-product
  characterizations ($\beta_i \overline{\beta_i} = q^w$), and the half-twist equivalence
  (`frobEigenFromSatake` / `satakeFromFrobEigen`);
* unit-disk elementary symmetric bounds $\|e_k(M)\| \le \binom{|M|}{k}$, generalized
  Ramanujan–Petersson Hecke bounds (`normalizedHeckeEigenvalue`), classical Hasse–Weil, Vieta,
  Adams–Lefschetz power-trace, and local Euler-factor non-vanishing bounds;
* Poincaré polarization symmetry ($q^w \beta_i^{-1} = \overline{\beta_i}$), unconditional witnesses,
  and strict Hasse–Weil violation ($2 q^{1 / 2} < \|q + 1\|$) for non-tempered `alphaTriv`.

## Main declarations

All declarations reside in `namespace ShimuraVarieties.WeilPurity`:
* Temperedness, Weil purity, and conjugate products:
  `IsTemperedSatake`, `isTemperedSatake_def`, `isTemperedSatake_iff`,
  `IsTemperedSatake.norm_eq_one`, `IsTemperedSatake.norm_le_one`,
  `IsTemperedSatake.comp_equiv_iff`, `IsWeilPure`, `isWeilPure_def`, `isWeilPure_iff`,
  `IsWeilPure.one_lt`, `IsWeilPure.pos`, `IsWeilPure.norm_eq`, `IsWeilPure.rpow_pos`,
  `IsWeilPure.ne_zero`, `IsWeilPure.comp_equiv_iff`, `mul_star_eq_ofReal_norm_sq`,
  `norm_eq_one_iff_mul_star_eq_one`, `norm_eq_rpow_div_two_iff_mul_star_eq`,
  `norm_eq_rpow_div_two_iff_mul_star_eq_pow`, `norm_eq_rpow_div_two_iff_norm_sq_eq_pow`,
  `isTemperedSatake_iff_mul_star_eq_one`, `isWeilPure_iff_mul_star_eq_rpow`,
  `isWeilPure_iff_mul_star_eq_pow`.
* Half-twist equivalence and characteristic polynomials:
  `frobEigenFromSatake`, `frobEigenFromSatake_def`, `frobEigenFromSatake_apply`,
  `satakeFromFrobEigen`, `satakeFromFrobEigen_def`, `satakeFromFrobEigen_apply`, `frobCharPoly`,
  `frobCharPoly_def`, `monic_frobCharPoly`, `natDegree_frobCharPoly`,
  `satakeFromFrobEigen_frobEigenFromSatake`, `frobEigenFromSatake_satakeFromFrobEigen`,
  `isWeilPure_frobEigenFromSatake_iff`, `isTemperedSatake_satakeFromFrobEigen`,
  `prod_X_sub_C_eq_frobEigenFromSatake`, `frobCharPoly_eq_frobEigenFromSatake`,
  `untwist_isWeilPure`, `IsTemperedSatake.mul`, `IsWeilPure.mul`.
* Unitarity, Hecke bounds, Vieta bounds, Euler factors, and Lefschetz power traces:
  `IsTemperedSatake.ne_zero`, `IsTemperedSatake.norm_inv`, `IsTemperedSatake.inv_eq_star`,
  `IsTemperedSatake.inv`, `IsTemperedSatake.star`, `IsTemperedSatake.pow`,
  `IsTemperedSatake.norm_prod_eq_one`, `IsTemperedSatake.inv_prod_eq_star_prod`,
  `norm_prod_frobEigenFromSatake`, `multiset_esymm_cons`, `norm_multiset_esymm_le_choose`,
  `norm_multiset_esymm_le_choose_mul_pow`, `norm_esymm_ofFn_le_choose`,
  `normalizedHeckeEigenvalue`, `normalizedHeckeEigenvalue_def`, `normalizedHeckeEigenvalue_zero`,
  `norm_normalizedHeckeEigenvalue_self`, `norm_normalizedHeckeEigenvalue_le`, `esymm_ofFn_two_one`,
  `normalizedHeckeEigenvalue_two_one_eq_sum_frobEigen`,
  `norm_normalizedHeckeEigenvalue_two_one_le`, `hasseWeil_frobTrace_le`,
  `norm_esymm_ofFn_le_of_isWeilPure`, `norm_coeff_frobCharPoly_le_of_isWeilPure`,
  `IsWeilPure.norm_pow`, `IsWeilPure.pow_weight`, `IsWeilPure.pow_base`,
  `norm_sum_pow_le_of_isWeilPure`, `norm_sum_le_of_isWeilPure`,
  `prod_one_sub_mul_ne_zero_of_isWeilPure`.
* Polarization symmetry, unconditional witnesses, and non-tempered $\mathrm{GL}_2$ sharpness:
  `IsWeilPure.inv_eq_inv_rpow_mul_star`, `IsWeilPure.rpow_mul_inv_eq_star`,
  `IsWeilPure.pow_mul_inv_eq_star`, `ofFn_rpow_mul_inv_eq_map_star`,
  `ofFn_rpow_mul_inv_eq_ofFn_of_map_star`, `esymm_rpow_mul_inv_eq_of_map_star`,
  `frobCharPoly_rpow_mul_inv_eq_of_map_star`, `map_star_ofFn_eq_of_map_conj_frobCharPoly`,
  `ofFn_rpow_mul_inv_eq_ofFn_of_map_conj_frobCharPoly`, `unitSatake`, `unitSatake_def`,
  `unitSatake_apply`, `isTemperedSatake_unitSatake`, `isWeilPure_frobEigenFromSatake_unitSatake`,
  `isWeilPure_two_unitSatake`, `expImaginarySatake`, `expImaginarySatake_def`,
  `expImaginarySatake_apply`, `isTemperedSatake_expImaginarySatake`,
  `isWeilPure_frobEigenFromSatake_expImaginarySatake`, `pythagoreanSatake`,
  `pythagoreanSatake_def`, `pythagoreanSatake_zero`, `pythagoreanSatake_one`,
  `isTemperedSatake_pythagoreanSatake`, `map_star_ofFn_pythagoreanSatake`,
  `isWeilPure_frobEigenFromSatake_pythagoreanSatake`, `gaussianWeilFive`, `gaussianWeilFive_def`,
  `gaussianWeilFive_zero`, `gaussianWeilFive_one`, `isWeilPure_gaussianWeilFive`,
  `map_star_ofFn_gaussianWeilFive`, `alphaTriv`, `alphaTriv_def`, `alphaTriv_zero`,
  `alphaTriv_one`, `alphaTriv_mul_eq_one`, `prod_alphaTriv_eq_one`,
  `frobEigenFromSatake_alphaTriv_zero`, `frobEigenFromSatake_alphaTriv_one`,
  `sum_frobEigenFromSatake_alphaTriv`, `not_isTemperedSatake_alphaTriv`,
  `not_isWeilPure_frobEigenFromSatake_alphaTriv`, `two_mul_rpow_half_lt_norm_add_one`,
  `two_mul_rpow_half_lt_norm_sum_frobEigen_alphaTriv`,
  `two_mul_rpow_half_lt_norm_normalizedHecke_alphaTriv`.

tex`,
Section `\label{sec:sv-wpb}` (M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple
Shimura Varieties*, Annals of Math. Studies 151, Princeton Univ. Press, 2001, Ch. V Corollary V.4.5
and Ch. VII Theorem VII.1.9; P. Deligne, Publ. Math. IHÉS 52, 1980, Theorem 3.3.1):
* Subsection `\label{subsec:sv-wpb-purity}`: `\label{def:sv-wpb-tempered-weil}`,
  `\label{prop:sv-wpb-basic}`, `\label{thm:sv-wpb-conj-prod}`, `\label{def:sv-wpb-halftwist}`,
  `\label{thm:sv-wpb-equivalence}`, `\label{prop:sv-wpb-rankin-selberg}`.
* Subsection `\label{subsec:sv-wpb-bounds}`: `\label{prop:sv-wpb-unitary}`,
  `\label{thm:sv-wpb-esymm}`, `\label{def:sv-wpb-hecke}`,
  `\label{thm:sv-wpb-ramanujan-petersson}`, `\label{cor:sv-wpb-hasse-weil}`,
  `\label{prop:sv-wpb-vieta}`, `\label{thm:sv-wpb-lefschetz}`, `\label{prop:sv-wpb-euler}`.
* Subsection `\label{subsec:sv-wpb-polarization}`: `\label{thm:sv-wpb-polarization}`,
  `\label{thm:sv-wpb-real-charpoly}`.
* Subsection `\label{subsec:sv-wpb-witnesses}`: `\label{def:sv-wpb-producers}`,
  `\label{prop:sv-wpb-producers}`, `\label{def:sv-wpb-alpha-triv}`,
  `\label{thm:sv-wpb-sharpness}`.
-/

@[expose] public section

namespace ShimuraVarieties.WeilPurity

/-! ### 1. Tempered Satake Parameters, Weil-$q$ Purity, and Conjugate Products -/

/-- Ramanujan–Petersson archimedean temperedness for an unramified $\mathrm{GL}_n$ Satake
parameter $\alpha : \mathrm{Fin}\, n \to \mathbb{C}$: every coordinate has complex norm $1$. -/
def IsTemperedSatake {n : ℕ} (α : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, ‖α i‖ = 1

/-- Definitional unfolding of `IsTemperedSatake`. -/
theorem isTemperedSatake_def {n : ℕ} (α : Fin n → ℂ) :
    IsTemperedSatake α = ∀ i : Fin n, ‖α i‖ = 1 := rfl

/-- Pointwise norm characterization of `IsTemperedSatake`. -/
@[simp]
theorem isTemperedSatake_iff {n : ℕ} {α : Fin n → ℂ} :
    IsTemperedSatake α ↔ ∀ i : Fin n, ‖α i‖ = 1 := Iff.rfl

/-- Every coordinate of a tempered Satake family has unit complex norm. -/
theorem IsTemperedSatake.norm_eq_one {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : ‖α i‖ = 1 := hα i

/-- Every coordinate of a tempered Satake family lies in the closed unit disk. -/
theorem IsTemperedSatake.norm_le_one {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : ‖α i‖ ≤ 1 := (hα i).le

/-- Weyl group ($S_n$) permutation invariance of `IsTemperedSatake`. -/
theorem IsTemperedSatake.comp_equiv_iff {n : ℕ} {α : Fin n → ℂ} (e : Equiv.Perm (Fin n)) :
    IsTemperedSatake (α ∘ e) ↔ IsTemperedSatake α := by
  rw [isTemperedSatake_iff, isTemperedSatake_iff]
  constructor
  · intro h i
    simpa only [Function.comp_apply, e.apply_symm_apply] using h (e.symm i)
  · intro h i
    exact h (e i)

/-- Deligne Weil-$q$ purity of weight $w \in \mathbb{N}$ for an $n$-tuple of Frobenius eigenvalues
$\beta : \mathrm{Fin}\, n \to \mathbb{C}$: $1 < q$ and $\|\beta_i\| = q^{w / 2}$ for all $i$. -/
def IsWeilPure (q : ℝ) (w : ℕ) {n : ℕ} (β : Fin n → ℂ) : Prop :=
  1 < q ∧ ∀ i : Fin n, ‖β i‖ = q ^ ((w : ℝ) / 2)

/-- Definitional unfolding of `IsWeilPure`. -/
theorem isWeilPure_def (q : ℝ) (w : ℕ) {n : ℕ} (β : Fin n → ℂ) :
    IsWeilPure q w β = (1 < q ∧ ∀ i : Fin n, ‖β i‖ = q ^ ((w : ℝ) / 2)) := rfl

/-- Logical equivalence characterization of `IsWeilPure`. -/
@[simp]
theorem isWeilPure_iff {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ} :
    IsWeilPure q w β ↔ 1 < q ∧ ∀ i : Fin n, ‖β i‖ = q ^ ((w : ℝ) / 2) := Iff.rfl

/-- A Weil-$q$-pure family has base parameter $1 < q$. -/
theorem IsWeilPure.one_lt {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) : 1 < q := hβ.1

/-- A Weil-$q$-pure family has strictly positive base parameter $0 < q$. -/
theorem IsWeilPure.pos {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) : 0 < q := zero_lt_one.trans hβ.1

/-- Pointwise archimedean norm $\|\beta_i\| = q^{w / 2}$ of a Weil-pure eigenvalue. -/
theorem IsWeilPure.norm_eq {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) (i : Fin n) : ‖β i‖ = q ^ ((w : ℝ) / 2) := hβ.2 i

/-- Positivity of the weight-$w$ norm scale $q^{w / 2}$ under `IsWeilPure`. -/
theorem IsWeilPure.rpow_pos {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) : 0 < q ^ ((w : ℝ) / 2) :=
  Real.rpow_pos_of_pos hβ.pos ((w : ℝ) / 2)

/-- Every Weil-$q$-pure Frobenius eigenvalue is non-zero. -/
theorem IsWeilPure.ne_zero {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) (i : Fin n) : β i ≠ 0 := by
  intro hzero
  have hnorm : ‖β i‖ = 0 := by rw [hzero, norm_zero]
  have hpos : 0 < ‖β i‖ := (hβ.norm_eq i).symm ▸ hβ.rpow_pos
  linarith

/-- Permutation invariance of `IsWeilPure` under `Equiv.Perm (Fin n)`. -/
theorem IsWeilPure.comp_equiv_iff {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (e : Equiv.Perm (Fin n)) :
    IsWeilPure q w (β ∘ e) ↔ IsWeilPure q w β := by
  rw [isWeilPure_iff, isWeilPure_iff]
  refine and_congr_right' ⟨fun h i => ?_, fun h i => h (e i)⟩
  simpa only [Function.comp_apply, e.apply_symm_apply] using h (e.symm i)

/-- Private helper: squaring a positive real half-power $q^{x / 2}$ recovers $q^x$. -/
private lemma sq_rpow_div_two {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    (q ^ (x / 2)) ^ 2 = q ^ x := by
  rw [← Real.rpow_natCast (q ^ (x / 2)) 2, ← Real.rpow_mul hq (x / 2) (2 : ℕ)]
  push_cast
  have htwo : x / 2 * 2 = x := by ring
  rw [htwo]

/-- Product of a complex number with its `star` conjugate equals the cast of its squared norm. -/
theorem mul_star_eq_ofReal_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Complex unit-circle characterization: $\|z\| = 1$ if and only if $z \overline{z} = 1$. -/
theorem norm_eq_one_iff_mul_star_eq_one {z : ℂ} : ‖z‖ = 1 ↔ z * star z = 1 := by
  rw [mul_star_eq_ofReal_norm_sq, ← Complex.ofReal_one, Complex.ofReal_inj]
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  constructor
  · intro hz
    rw [hz, one_pow]
  · intro hsq
    have hone : (1 : ℝ) = 1 ^ 2 := by norm_num
    rw [hone] at hsq
    exact (sq_eq_sq₀ hnn zero_le_one).mp hsq

/-- Weil-$q$-number conjugate-product characterization with real exponent: for $0 < q$,
$\|z\| = q^{w / 2}$ if and only if $z \overline{z} = q^w$ in $\mathbb{C}$. -/
theorem norm_eq_rpow_div_two_iff_mul_star_eq {q : ℝ} (hq : 0 < q) (w : ℕ) (z : ℂ) :
    ‖z‖ = q ^ ((w : ℝ) / 2) ↔ z * star z = ((q ^ (w : ℝ) : ℝ) : ℂ) := by
  rw [mul_star_eq_ofReal_norm_sq, Complex.ofReal_inj, ← sq_rpow_div_two hq.le (w : ℝ)]
  exact (sq_eq_sq₀ (norm_nonneg z) (Real.rpow_nonneg hq.le ((w : ℝ) / 2))).symm

/-- Weil-$q$-number conjugate-product characterization with natural power $(q : \mathbb{C})^w$. -/
theorem norm_eq_rpow_div_two_iff_mul_star_eq_pow {q : ℝ} (hq : 0 < q) (w : ℕ) (z : ℂ) :
    ‖z‖ = q ^ ((w : ℝ) / 2) ↔ z * star z = (q : ℂ) ^ w := by
  rw [norm_eq_rpow_div_two_iff_mul_star_eq hq w z]
  rw [Real.rpow_natCast q w, Complex.ofReal_pow q w]

/-- Squared-norm characterization of weight-$w$ Weil-$q$ purity: for $0 < q$,
$\|z\| = q^{w / 2}$ if and only if $\|z^2\| = q^w$. -/
theorem norm_eq_rpow_div_two_iff_norm_sq_eq_pow {q : ℝ} (hq : 0 < q) (w : ℕ) (z : ℂ) :
    ‖z‖ = q ^ ((w : ℝ) / 2) ↔ ‖z ^ 2‖ = q ^ w := by
  rw [norm_pow z 2, ← Real.rpow_natCast q w, ← sq_rpow_div_two hq.le (w : ℝ)]
  exact (sq_eq_sq₀ (norm_nonneg z) (Real.rpow_nonneg hq.le ((w : ℝ) / 2))).symm

/-- Conjugate-product characterization of `IsTemperedSatake`: $\alpha_i \overline{\alpha_i} = 1$
for every coordinate $i$. -/
theorem isTemperedSatake_iff_mul_star_eq_one {n : ℕ} {α : Fin n → ℂ} :
    IsTemperedSatake α ↔ ∀ i : Fin n, α i * star (α i) = 1 := by
  rw [isTemperedSatake_iff]
  exact forall_congr' fun _ => norm_eq_one_iff_mul_star_eq_one

/-- Conjugate-product characterization of `IsWeilPure` via `Real.rpow`. -/
theorem isWeilPure_iff_mul_star_eq_rpow {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ} :
    IsWeilPure q w β ↔ 1 < q ∧ ∀ i : Fin n, β i * star (β i) = ((q ^ (w : ℝ) : ℝ) : ℂ) := by
  rw [isWeilPure_iff]
  refine and_congr_right fun hq => ?_
  have hqpos : 0 < q := zero_lt_one.trans hq
  exact forall_congr' fun i => norm_eq_rpow_div_two_iff_mul_star_eq hqpos w (β i)

/-- Conjugate-product characterization of `IsWeilPure` via natural powers $(q : \mathbb{C})^w$. -/
theorem isWeilPure_iff_mul_star_eq_pow {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ} :
    IsWeilPure q w β ↔ 1 < q ∧ ∀ i : Fin n, β i * star (β i) = (q : ℂ) ^ w := by
  rw [isWeilPure_iff]
  refine and_congr_right fun hq => ?_
  have hqpos : 0 < q := zero_lt_one.trans hq
  exact forall_congr' fun i => norm_eq_rpow_div_two_iff_mul_star_eq_pow hqpos w (β i)

/-! ### 2. Unramified Satake–Frobenius Half-Twist and Purity–Temperedness Equivalence -/

/-- Geometric Frobenius eigenvalues of cohomological weight $n - 1$ obtained from an unramified
$\mathrm{GL}_n$ Satake parameter $\alpha$ by the half-sum coweight twist $q^{(n - 1) / 2}$. -/
noncomputable def frobEigenFromSatake (q : ℝ) (n : ℕ) (α : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i

/-- Definitional unfolding of `frobEigenFromSatake`. -/
theorem frobEigenFromSatake_def (q : ℝ) (n : ℕ) (α : Fin n → ℂ) :
    frobEigenFromSatake q n α = fun i => ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i := rfl

/-- Coordinatewise evaluation of `frobEigenFromSatake`. -/
@[simp]
theorem frobEigenFromSatake_apply (q : ℝ) (n : ℕ) (α : Fin n → ℂ) (i : Fin n) :
    frobEigenFromSatake q n α i = ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i := rfl

/-- Inverse untwisting map recovering an unramified $\mathrm{GL}_n$ Satake parameter
$\alpha_i = q^{-(n - 1) / 2} \beta_i$ from Frobenius eigenvalues $\beta$ of weight $n - 1$. -/
noncomputable def satakeFromFrobEigen (q : ℝ) (n : ℕ) (β : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ))⁻¹ * β i

/-- Definitional unfolding of `satakeFromFrobEigen`. -/
theorem satakeFromFrobEigen_def (q : ℝ) (n : ℕ) (β : Fin n → ℂ) :
    satakeFromFrobEigen q n β =
      fun i => (((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ))⁻¹ * β i := rfl

/-- Coordinatewise evaluation of `satakeFromFrobEigen`. -/
@[simp]
theorem satakeFromFrobEigen_apply (q : ℝ) (n : ℕ) (β : Fin n → ℂ) (i : Fin n) :
    satakeFromFrobEigen q n β i = (((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ))⁻¹ * β i := rfl

/-- Monic characteristic polynomial $\prod_{i = 0}^{n - 1} (X - \beta_i) \in \mathbb{C}[X]$ of an
$n$-tuple of Frobenius eigenvalues $\beta$. -/
noncomputable def frobCharPoly {n : ℕ} (β : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))

/-- Definitional unfolding of `frobCharPoly`. -/
@[simp]
theorem frobCharPoly_def {n : ℕ} (β : Fin n → ℂ) :
    frobCharPoly β = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) := rfl

/-- `frobCharPoly β` is monic. -/
theorem monic_frobCharPoly {n : ℕ} (β : Fin n → ℂ) :
    (frobCharPoly β).Monic := by
  rw [frobCharPoly_def]
  exact Polynomial.monic_prod_of_monic Finset.univ (fun i => Polynomial.X - Polynomial.C (β i))
    fun i _ => Polynomial.monic_X_sub_C (β i)

/-- The natural degree of `frobCharPoly β` equals $n$. -/
theorem natDegree_frobCharPoly {n : ℕ} (β : Fin n → ℂ) :
    (frobCharPoly β).natDegree = n := by
  rw [frobCharPoly_def]
  rw [Polynomial.natDegree_prod_of_monic Finset.univ (fun i => Polynomial.X - Polynomial.C (β i))
    fun i _ => Polynomial.monic_X_sub_C (β i)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

/-- Private helper: non-vanishing and complex norm of a positive real power $q^x$. -/
private lemma rpow_ofReal_ne_zero_and_norm {q : ℝ} (hq : 0 < q) (x : ℝ) :
    ((q ^ x : ℝ) : ℂ) ≠ 0 ∧ ‖((q ^ x : ℝ) : ℂ)‖ = q ^ x := by
  have hcpos : 0 < q ^ x := Real.rpow_pos_of_pos hq x
  constructor
  · exact Complex.ofReal_ne_zero.mpr hcpos.ne'
  · rw [Complex.norm_real, Real.norm_of_nonneg hcpos.le]

/-- Left inverse identity `satakeFromFrobEigen q n (frobEigenFromSatake q n α) = α` for $0 < q$. -/
theorem satakeFromFrobEigen_frobEigenFromSatake {q : ℝ} (hq : 0 < q) (n : ℕ) (α : Fin n → ℂ) :
    satakeFromFrobEigen q n (frobEigenFromSatake q n α) = α := by
  ext i
  rw [satakeFromFrobEigen_apply, frobEigenFromSatake_apply]
  have hc : ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    (rpow_ofReal_ne_zero_and_norm hq (((n - 1 : ℕ) : ℝ) / 2)).1
  exact inv_mul_cancel_left₀ hc (α i)

/-- Right inverse identity `frobEigenFromSatake q n (satakeFromFrobEigen q n β) = β` for $0 < q$. -/
theorem frobEigenFromSatake_satakeFromFrobEigen {q : ℝ} (hq : 0 < q) (n : ℕ) (β : Fin n → ℂ) :
    frobEigenFromSatake q n (satakeFromFrobEigen q n β) = β := by
  ext i
  rw [frobEigenFromSatake_apply, satakeFromFrobEigen_apply]
  have hc_ne : ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    (rpow_ofReal_ne_zero_and_norm hq (((n - 1 : ℕ) : ℝ) / 2)).1
  exact mul_inv_cancel_left₀ hc_ne (β i)

/-- **Fundamental Purity–Temperedness Equivalence** (Harris–Taylor Cor. V.4.5 / Thm. VII.1.9;
Deligne Weil II): for $1 < q$, the half-twisted Frobenius eigenvalues
`frobEigenFromSatake q n α` are Weil-$q$-pure of weight $n - 1$ if and only if the Satake
parameter $\alpha$ is tempered (`IsTemperedSatake α`). -/
theorem isWeilPure_frobEigenFromSatake_iff {q : ℝ} (hq : 1 < q) {n : ℕ} (α : Fin n → ℂ) :
    IsWeilPure q (n - 1) (frobEigenFromSatake q n α) ↔ IsTemperedSatake α := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hcpos : 0 < q ^ (((n - 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos hqpos (((n - 1 : ℕ) : ℝ) / 2)
  have hcnorm : ‖((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)‖ = q ^ (((n - 1 : ℕ) : ℝ) / 2) :=
    (rpow_ofReal_ne_zero_and_norm hqpos (((n - 1 : ℕ) : ℝ) / 2)).2
  rw [isWeilPure_iff, isTemperedSatake_iff]
  constructor
  · intro h i
    have hi : ‖frobEigenFromSatake q n α i‖ = q ^ (((n - 1 : ℕ) : ℝ) / 2) := h.2 i
    rw [frobEigenFromSatake_apply, norm_mul, hcnorm] at hi
    exact mul_left_cancel₀ hcpos.ne' (hi.trans (mul_one _).symm)
  · intro h
    refine ⟨hq, fun i => ?_⟩
    rw [frobEigenFromSatake_apply, norm_mul, hcnorm, h i, mul_one]

/-- Untwisting any Weil-$q$-pure tuple $\beta$ of weight $n - 1$ yields a tempered Satake
parameter `satakeFromFrobEigen q n β`. -/
theorem isTemperedSatake_satakeFromFrobEigen {q : ℝ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q (n - 1) β) :
    IsTemperedSatake (satakeFromFrobEigen q n β) := by
  rw [← isWeilPure_frobEigenFromSatake_iff hβ.one_lt]
  rwa [frobEigenFromSatake_satakeFromFrobEigen hβ.pos n β]

/-- Characteristic polynomial factorization of a weight-$(n - 1)$ Weil-pure tuple $\beta$ in terms
of its untwisted tempered Satake parameter `satakeFromFrobEigen q n β`. -/
theorem prod_X_sub_C_eq_frobEigenFromSatake {q : ℝ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q (n - 1) β) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) =
      ∏ i : Fin n,
        (Polynomial.X -
          Polynomial.C
            (((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * satakeFromFrobEigen q n β i)) := by
  have hinv := frobEigenFromSatake_satakeFromFrobEigen hβ.pos n β
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : frobEigenFromSatake q n (satakeFromFrobEigen q n β) i = β i := congr_fun hinv i
  rw [frobEigenFromSatake_apply] at hi
  rw [hi]

/-- `frobCharPoly` compatibility with `frobEigenFromSatake` and `satakeFromFrobEigen`. -/
theorem frobCharPoly_eq_frobEigenFromSatake {q : ℝ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q (n - 1) β) :
    frobCharPoly β = frobCharPoly (frobEigenFromSatake q n (satakeFromFrobEigen q n β)) := by
  rw [frobEigenFromSatake_satakeFromFrobEigen hβ.pos n β]

/-- Complete converse untwisting theorem for any weight-$(n - 1)$ Weil-pure Frobenius tuple
$\beta$: $\alpha_i = q^{-(n - 1) / 2} \beta_i$ satisfies `IsTemperedSatake α`,
`frobEigenFromSatake q n α = β`, and splits $\prod_i (X - \beta_i)$ into twisted Satake factors. -/
theorem untwist_isWeilPure {q : ℝ} {n : ℕ} {β : Fin n → ℂ} (hβ : IsWeilPure q (n - 1) β) :
    let α : Fin n → ℂ := fun i => (((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ))⁻¹ * β i
    IsTemperedSatake α ∧ frobEigenFromSatake q n α = β ∧
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) =
        ∏ i : Fin n,
          (Polynomial.X - Polynomial.C (((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i)) :=
  ⟨isTemperedSatake_satakeFromFrobEigen hβ, frobEigenFromSatake_satakeFromFrobEigen hβ.pos n β,
    prod_X_sub_C_eq_frobEigenFromSatake hβ⟩

/-- Pointwise product stability of `IsTemperedSatake`. -/
theorem IsTemperedSatake.mul {n : ℕ} {α₁ α₂ : Fin n → ℂ}
    (h₁ : IsTemperedSatake α₁) (h₂ : IsTemperedSatake α₂) :
    IsTemperedSatake (fun i => α₁ i * α₂ i) := fun i => by
  rw [norm_mul, h₁.norm_eq_one i, h₂.norm_eq_one i, mul_one]

/-- Pointwise product additivity of weights for `IsWeilPure`: multiplying pure families of weights
$w_1$ and $w_2$ yields a pure family of weight $w_1 + w_2$. -/
theorem IsWeilPure.mul {q : ℝ} {w₁ w₂ : ℕ} {n : ℕ} {β₁ β₂ : Fin n → ℂ}
    (h₁ : IsWeilPure q w₁ β₁) (h₂ : IsWeilPure q w₂ β₂) :
    IsWeilPure q (w₁ + w₂) (fun i => β₁ i * β₂ i) := by
  rw [isWeilPure_iff]
  refine ⟨h₁.one_lt, fun i => ?_⟩
  rw [norm_mul, h₁.norm_eq i, h₂.norm_eq i, ← Real.rpow_add h₁.pos]
  push_cast
  rw [add_div]

/-! ### 3. Unitarity, Elementary Symmetric Bounds, and Generalized Ramanujan–Petersson Bounds -/

/-- Every coordinate of a tempered Satake family is non-zero. -/
theorem IsTemperedSatake.ne_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : α i ≠ 0 := by
  intro hzero
  have hnorm : ‖α i‖ = 1 := hα i
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Every reciprocal $(\alpha_i)^{-1}$ of a tempered Satake parameter has norm $1$. -/
theorem IsTemperedSatake.norm_inv {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : ‖(α i)⁻¹‖ = 1 := by
  rw [_root_.norm_inv, hα i, inv_one]

/-- Unitarity of tempered Satake coordinates: $(\alpha_i)^{-1} = \overline{\alpha_i}$. -/
theorem IsTemperedSatake.inv_eq_star {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : (α i)⁻¹ = star (α i) := by
  have hmul : α i * star (α i) = 1 := norm_eq_one_iff_mul_star_eq_one.mp (hα i)
  exact inv_eq_of_mul_eq_one_right hmul

/-- Contragredient stability: if $\alpha$ is tempered, then $i \mapsto (\alpha_i)^{-1}$ is
tempered. -/
theorem IsTemperedSatake.inv {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) :
    IsTemperedSatake (fun i => (α i)⁻¹) :=
  fun i => hα.norm_inv i

/-- Conjugation stability: if $\alpha$ is tempered, then $i \mapsto \overline{\alpha_i}$ is
tempered. -/
theorem IsTemperedSatake.star {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) :
    IsTemperedSatake (fun i => Star.star (α i)) := fun i => by
  rw [norm_star]
  exact hα i

/-- Power / base-change stability: if $\alpha$ is tempered, so is $i \mapsto \alpha_i^m$ for all
$m \in \mathbb{N}$. -/
theorem IsTemperedSatake.pow {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) (m : ℕ) :
    IsTemperedSatake (fun i => (α i) ^ m) := fun i => by
  rw [norm_pow, hα i, one_pow]

/-- Unitary central character: the determinant product $\prod_{i = 0}^{n - 1} \alpha_i$ of a
tempered Satake family has norm $1$. -/
theorem IsTemperedSatake.norm_prod_eq_one {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) :
    ‖∏ i : Fin n, α i‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ => hα i

/-- Unitarity of the central character product:
$(\prod_i \alpha_i)^{-1} = \overline{\prod_i \alpha_i}$. -/
theorem IsTemperedSatake.inv_prod_eq_star_prod {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) :
    (∏ i : Fin n, α i)⁻¹ = Star.star (∏ i : Fin n, α i) := by
  have hmul : (∏ i : Fin n, α i) * Star.star (∏ i : Fin n, α i) = 1 :=
    norm_eq_one_iff_mul_star_eq_one.mp hα.norm_prod_eq_one
  exact inv_eq_of_mul_eq_one_right hmul

/-- Top-degree determinant norm of `frobEigenFromSatake q n α` under `IsTemperedSatake`:
$\|\prod_i \beta_i\| = q^{n(n - 1) / 2}$ for $0 < q$. -/
theorem norm_prod_frobEigenFromSatake {q : ℝ} (hq : 0 < q) {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) :
    ‖∏ i : Fin n, frobEigenFromSatake q n α i‖ = q ^ (((n * (n - 1) : ℕ) : ℝ) / 2) := by
  have hcnorm : ‖((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)‖ = q ^ (((n - 1 : ℕ) : ℝ) / 2) :=
    (rpow_ofReal_ne_zero_and_norm hq (((n - 1 : ℕ) : ℝ) / 2)).2
  rw [norm_prod]
  have hterm :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ‖frobEigenFromSatake q n α i‖ = q ^ (((n - 1 : ℕ) : ℝ) / 2) := by
    intro i _
    rw [frobEigenFromSatake_apply, norm_mul, hcnorm, hα i, mul_one]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.rpow_natCast (q ^ (((n - 1 : ℕ) : ℝ) / 2)) n, ← Real.rpow_mul hq.le]
  congr 1
  push_cast
  ring

/-- Pascal recursion for elementary symmetric functions on `Multiset`:
$e_{k + 1}(a ::_m M) = e_{k + 1}(M) + a \cdot e_k(M)$. -/
theorem multiset_esymm_cons {R : Type*} [CommSemiring R] (a : R) (M : Multiset R) (k : ℕ) :
    (a ::ₘ M).esymm (k + 1) = M.esymm (k + 1) + a * M.esymm k := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add]
  congr 1
  rw [Multiset.map_map]
  have hfun : (Multiset.prod ∘ Multiset.cons a) = fun t : Multiset R => a * t.prod := by
    ext t
    simp only [Function.comp_apply, Multiset.prod_cons]
  rw [hfun, Multiset.sum_map_mul_left]

/-- **Archimedean Unit-Disk Elementary Symmetric Bound**: for every multiset $M$ of complex
numbers in the closed unit disk ($\|z\| \le 1$ for all $z \in M$) and every $k \in \mathbb{N}$,
$\|e_k(M)\| \le \binom{|M|}{k}$. -/
theorem norm_multiset_esymm_le_choose (M : Multiset ℂ) (hM : ∀ z ∈ M, ‖z‖ ≤ 1) (k : ℕ) :
    ‖M.esymm k‖ ≤ (Nat.choose M.card k : ℝ) := by
  induction M using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero =>
      simp only [Multiset.esymm_zero, norm_one, Multiset.card_zero, Nat.choose_zero_right,
        Nat.cast_one, le_refl]
    | succ k =>
      have hlt : (0 : Multiset ℂ).card < k + 1 := by
        simp only [Multiset.card_zero]
        exact Nat.succ_pos k
      rw [Multiset.esymm_of_card_lt hlt, norm_zero]
      simp only [Multiset.card_zero, Nat.choose_zero_succ, Nat.cast_zero, le_refl]
  | cons a M ih =>
    have ha : ‖a‖ ≤ 1 := hM a (Multiset.mem_cons_self a M)
    have hM' : ∀ z ∈ M, ‖z‖ ≤ 1 := fun z hz => hM z (Multiset.mem_cons_of_mem hz)
    cases k with
    | zero =>
      simp only [Multiset.esymm_zero, norm_one, Nat.choose_zero_right, Nat.cast_one, le_refl]
    | succ k =>
      rw [multiset_esymm_cons, Multiset.card_cons, Nat.choose_succ_succ]
      push_cast
      have htri : ‖M.esymm (k + 1) + a * M.esymm k‖ ≤ ‖M.esymm (k + 1)‖ + ‖a * M.esymm k‖ :=
        norm_add_le (M.esymm (k + 1)) (a * M.esymm k)
      rw [norm_mul] at htri
      have hmul : ‖a‖ * ‖M.esymm k‖ ≤ 1 * (Nat.choose M.card k : ℝ) :=
        mul_le_mul ha (ih hM' k) (norm_nonneg _) zero_le_one
      rw [one_mul] at hmul
      have hstep1 : ‖M.esymm (k + 1)‖ ≤ (Nat.choose M.card (k + 1) : ℝ) := ih hM' (k + 1)
      linarith

/-- Scaled archimedean elementary symmetric bound on a disk of radius $R \ge 0$: if $\|z\| \le R$
for all $z \in M$, then $\|e_k(M)\| \le \binom{|M|}{k} R^k$. -/
theorem norm_multiset_esymm_le_choose_mul_pow (M : Multiset ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ z ∈ M, ‖z‖ ≤ R) (k : ℕ) :
    ‖M.esymm k‖ ≤ (Nat.choose M.card k : ℝ) * R ^ k := by
  induction M using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero =>
      simp only [Multiset.esymm_zero, norm_one, Multiset.card_zero, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, mul_one, le_refl]
    | succ k =>
      have hlt : (0 : Multiset ℂ).card < k + 1 := by
        simp only [Multiset.card_zero]
        exact Nat.succ_pos k
      rw [Multiset.esymm_of_card_lt hlt, norm_zero]
      simp only [Multiset.card_zero, Nat.choose_zero_succ, Nat.cast_zero, zero_mul, le_refl]
  | cons a M ih =>
    have ha : ‖a‖ ≤ R := hM a (Multiset.mem_cons_self a M)
    have hM' : ∀ z ∈ M, ‖z‖ ≤ R := fun z hz => hM z (Multiset.mem_cons_of_mem hz)
    cases k with
    | zero =>
      simp only [Multiset.esymm_zero, norm_one, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        mul_one, le_refl]
    | succ k =>
      rw [multiset_esymm_cons, Multiset.card_cons, Nat.choose_succ_succ]
      push_cast
      have htri : ‖M.esymm (k + 1) + a * M.esymm k‖ ≤ ‖M.esymm (k + 1)‖ + ‖a * M.esymm k‖ :=
        norm_add_le (M.esymm (k + 1)) (a * M.esymm k)
      rw [norm_mul] at htri
      have hih_k : ‖M.esymm k‖ ≤ (Nat.choose M.card k : ℝ) * R ^ k := ih hM' k
      have hih_k1 : ‖M.esymm (k + 1)‖ ≤ (Nat.choose M.card (k + 1) : ℝ) * R ^ (k + 1) :=
        ih hM' (k + 1)
      have hmul : ‖a‖ * ‖M.esymm k‖ ≤ R * ((Nat.choose M.card k : ℝ) * R ^ k) :=
        mul_le_mul ha hih_k (norm_nonneg _) hR
      have hrw : R * ((Nat.choose M.card k : ℝ) * R ^ k) =
          (Nat.choose M.card k : ℝ) * R ^ (k + 1) := by
        rw [pow_succ]
        ring
      rw [hrw] at hmul
      linarith

/-- Elementary symmetric polynomial bound for tempered Satake tuples:
$\|e_k(\alpha_0, \dots, \alpha_{n - 1})\| \le \binom{n}{k}$. -/
theorem norm_esymm_ofFn_le_choose {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (k : ℕ) :
    ‖(List.ofFn α : Multiset ℂ).esymm k‖ ≤ (Nat.choose n k : ℝ) := by
  have hcard : (List.ofFn α : Multiset ℂ).card = n := by
    rw [Multiset.coe_card, List.length_ofFn]
  have hbound :
      ‖(List.ofFn α : Multiset ℂ).esymm k‖ ≤
        (Nat.choose (List.ofFn α : Multiset ℂ).card k : ℝ) := by
    refine norm_multiset_esymm_le_choose (List.ofFn α : Multiset ℂ) ?_ k
    intro z hz
    rw [Multiset.mem_coe, List.mem_ofFn] at hz
    rcases hz with ⟨i, rfl⟩
    exact hα.norm_le_one i
  rwa [hcard] at hbound

/-- Geometrically normalized $k$-th unramified Hecke eigenvalue for $\mathrm{GL}_n$:
$\lambda_k(q, \alpha) = q^{k(n - k) / 2} e_k(\alpha_0, \dots, \alpha_{n - 1})$, corresponding to
the minuscule coweight $\mu_k = (1^k, 0^{n - k})$ with half-sum pairing
$\langle \rho, \mu_k \rangle = k(n - k) / 2$. -/
noncomputable def normalizedHeckeEigenvalue (q : ℝ) {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ :=
  ((q ^ (((k * (n - k) : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (List.ofFn α : Multiset ℂ).esymm k

/-- Definitional unfolding of `normalizedHeckeEigenvalue`. -/
@[simp]
theorem normalizedHeckeEigenvalue_def (q : ℝ) {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    normalizedHeckeEigenvalue q α k =
      ((q ^ (((k * (n - k) : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (List.ofFn α : Multiset ℂ).esymm k :=
  rfl

/-- At degree $k = 0$, the normalized Hecke eigenvalue equals $1$. -/
theorem normalizedHeckeEigenvalue_zero (q : ℝ) {n : ℕ} (α : Fin n → ℂ) :
    normalizedHeckeEigenvalue q α 0 = 1 := by
  rw [normalizedHeckeEigenvalue_def, Multiset.esymm_zero, mul_one]
  simp only [zero_mul, Nat.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one]

/-- At top degree $k = n$, the normalized Hecke eigenvalue equals the central character product
and has unit norm for tempered $\alpha$. -/
theorem norm_normalizedHeckeEigenvalue_self (q : ℝ) {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) :
    ‖normalizedHeckeEigenvalue q α n‖ = 1 := by
  rw [normalizedHeckeEigenvalue_def]
  simp only [tsub_self, mul_zero, Nat.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one,
    one_mul]
  have hcard : (List.ofFn α : Multiset ℂ).card = n := by
    rw [Multiset.coe_card, List.length_ofFn]
  have hself :
      Multiset.powersetCard (List.ofFn α : Multiset ℂ).card (List.ofFn α : Multiset ℂ) =
        {(List.ofFn α : Multiset ℂ)} :=
    Multiset.powersetCard_self _
  rw [hcard] at hself
  unfold Multiset.esymm
  rw [hself, Multiset.map_singleton, Multiset.sum_singleton, Multiset.prod_coe, Fin.prod_ofFn]
  exact hα.norm_prod_eq_one

/-- **Generalized Ramanujan–Petersson Hecke Eigenvalue Bound**: for $0 < q$ and tempered Satake
parameter $\alpha : \mathrm{Fin}\, n \to \mathbb{C}$, the $k$-th normalized Hecke eigenvalue
satisfies $\|\lambda_k(q, \alpha)\| \le \binom{n}{k} q^{k(n - k) / 2}$. -/
theorem norm_normalizedHeckeEigenvalue_le {q : ℝ} (hq : 0 < q) {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (k : ℕ) :
    ‖normalizedHeckeEigenvalue q α k‖ ≤
      (Nat.choose n k : ℝ) * q ^ (((k * (n - k) : ℕ) : ℝ) / 2) := by
  rw [normalizedHeckeEigenvalue_def, norm_mul]
  have hcnorm :
      ‖((q ^ (((k * (n - k) : ℕ) : ℝ) / 2) : ℝ) : ℂ)‖ =
        q ^ (((k * (n - k) : ℕ) : ℝ) / 2) :=
    (rpow_ofReal_ne_zero_and_norm hq (((k * (n - k) : ℕ) : ℝ) / 2)).2
  rw [hcnorm, mul_comm]
  have hcpos : 0 ≤ q ^ (((k * (n - k) : ℕ) : ℝ) / 2) :=
    Real.rpow_nonneg hq.le (((k * (n - k) : ℕ) : ℝ) / 2)
  exact mul_le_mul_of_nonneg_right (norm_esymm_ofFn_le_choose hα k) hcpos

/-- Explicit formula $e_1(\alpha_0, \alpha_1) = \alpha_0 + \alpha_1$ for `Fin 2 → ℂ`. -/
theorem esymm_ofFn_two_one (α : Fin 2 → ℂ) :
    (List.ofFn α : Multiset ℂ).esymm 1 = α 0 + α 1 := by
  have hfn : (List.ofFn α : Multiset ℂ) = α 0 ::ₘ {α 1} := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one]
    rfl
  rw [hfn, Multiset.esymm_pair_one]

/-- For $\mathrm{GL}_2$ at $k = 1$, the normalized Hecke eigenvalue coincides with the weight-$1$
Frobenius trace $\beta_0 + \beta_1$. -/
theorem normalizedHeckeEigenvalue_two_one_eq_sum_frobEigen (q : ℝ) (α : Fin 2 → ℂ) :
    normalizedHeckeEigenvalue q α 1 =
      frobEigenFromSatake q 2 α 0 + frobEigenFromSatake q 2 α 1 := by
  rw [normalizedHeckeEigenvalue_def, esymm_ofFn_two_one]
  rw [frobEigenFromSatake_apply, frobEigenFromSatake_apply]
  have hexp : (((1 * (2 - 1) : ℕ) : ℝ) / 2) = (((2 - 1 : ℕ) : ℝ) / 2) := by norm_num
  rw [hexp, mul_add]

/-- **Classical Hasse–Weil / Deligne–Ramanujan–Petersson Bound** ($\mathrm{GL}_2, k = 1$): for
$0 < q$ and tempered $\alpha : \mathrm{Fin}\, 2 \to \mathbb{C}$,
$\|\lambda_1(q, \alpha)\| \le 2 q^{1 / 2}$. -/
theorem norm_normalizedHeckeEigenvalue_two_one_le {q : ℝ} (hq : 0 < q) {α : Fin 2 → ℂ}
    (hα : IsTemperedSatake α) :
    ‖normalizedHeckeEigenvalue q α 1‖ ≤ 2 * q ^ (1 / 2 : ℝ) := by
  have hgen := norm_normalizedHeckeEigenvalue_le hq hα 1
  have hchoose : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
  have hexp : (((1 * (2 - 1) : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) := by norm_num
  rwa [hchoose, hexp] at hgen

/-- Classical Hasse–Weil bound stated directly on the Frobenius trace $\beta_0 + \beta_1$ of a
tempered $\mathrm{GL}_2$ Satake pair. -/
theorem hasseWeil_frobTrace_le {q : ℝ} (hq : 0 < q) {α : Fin 2 → ℂ}
    (hα : IsTemperedSatake α) :
    ‖frobEigenFromSatake q 2 α 0 + frobEigenFromSatake q 2 α 1‖ ≤ 2 * q ^ (1 / 2 : ℝ) := by
  rw [← normalizedHeckeEigenvalue_two_one_eq_sum_frobEigen q α]
  exact norm_normalizedHeckeEigenvalue_two_one_le hq hα

/-- Elementary symmetric bound for Weil-pure Frobenius eigenvalues of weight $w$:
$\|e_k(\beta_0, \dots, \beta_{n - 1})\| \le \binom{n}{k} q^{k w / 2}$. -/
theorem norm_esymm_ofFn_le_of_isWeilPure {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) (k : ℕ) :
    ‖(List.ofFn β : Multiset ℂ).esymm k‖ ≤ (Nat.choose n k : ℝ) * q ^ (((k * w : ℕ) : ℝ) / 2) := by
  have hcard : (List.ofFn β : Multiset ℂ).card = n := by
    rw [Multiset.coe_card, List.length_ofFn]
  have hR : 0 ≤ q ^ ((w : ℝ) / 2) := Real.rpow_nonneg hβ.pos.le ((w : ℝ) / 2)
  have hbound : ‖(List.ofFn β : Multiset ℂ).esymm k‖ ≤
      (Nat.choose (List.ofFn β : Multiset ℂ).card k : ℝ) * (q ^ ((w : ℝ) / 2)) ^ k := by
    refine norm_multiset_esymm_le_choose_mul_pow (List.ofFn β : Multiset ℂ) hR ?_ k
    intro z hz
    rw [Multiset.mem_coe, List.mem_ofFn] at hz
    rcases hz with ⟨i, rfl⟩
    exact (hβ.norm_eq i).le
  rw [hcard] at hbound
  have hpow : (q ^ ((w : ℝ) / 2)) ^ k = q ^ (((k * w : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast (q ^ ((w : ℝ) / 2)) k, ← Real.rpow_mul hβ.pos.le]
    congr 1
    push_cast
    ring
  rwa [hpow] at hbound

/-- Private helper rewriting `frobCharPoly f` as a `Multiset` product over `List.ofFn f`. -/
private lemma frobCharPoly_eq_multiset_prod {n : ℕ} (f : Fin n → ℂ) :
    frobCharPoly f =
      (((List.ofFn f : Multiset ℂ).map fun t => Polynomial.X - Polynomial.C t)).prod := by
  rw [frobCharPoly_def, ← Fin.prod_ofFn]
  rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]
  rfl

/-- Vieta archimedean bound on the $(n - k)$-th coefficient of the characteristic polynomial
`frobCharPoly β` of a weight-$w$ Weil-pure tuple ($k \le n$). -/
theorem norm_coeff_frobCharPoly_le_of_isWeilPure {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) {k : ℕ} (hk : k ≤ n) :
    ‖(frobCharPoly β).coeff (n - k)‖ ≤ (Nat.choose n k : ℝ) * q ^ (((k * w : ℕ) : ℝ) / 2) := by
  have hcard : (List.ofFn β : Multiset ℂ).card = n := by rw [Multiset.coe_card, List.length_ofFn]
  have hsub_le : n - k ≤ (List.ofFn β : Multiset ℂ).card := hcard.symm ▸ Nat.sub_le n k
  have hk_eq : (List.ofFn β : Multiset ℂ).card - (n - k) = k :=
    hcard.symm ▸ Nat.sub_sub_self hk
  rw [frobCharPoly_eq_multiset_prod β, Multiset.prod_X_sub_C_coeff _ hsub_le, hk_eq]
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_esymm_ofFn_le_of_isWeilPure hβ k

/-- Pointwise norm of $m$-th Frobenius powers under `IsWeilPure`:
$\|\beta_i^m\| = q^{m w / 2}$ for every $m \in \mathbb{N}$. -/
theorem IsWeilPure.norm_pow {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) (m : ℕ) (i : Fin n) :
    ‖(β i) ^ m‖ = q ^ (((m * w : ℕ) : ℝ) / 2) := by
  rw [_root_.norm_pow, hβ.norm_eq i]
  rw [← Real.rpow_natCast (q ^ ((w : ℝ) / 2)) m, ← Real.rpow_mul hβ.pos.le]
  congr 1
  push_cast
  ring

/-- Base-$q$ power stability of `IsWeilPure`: raising $\beta$ to the $m$-th power produces a
Weil-$q$-pure tuple of weight $m \cdot w$. -/
theorem IsWeilPure.pow_weight {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) (m : ℕ) :
    IsWeilPure q (m * w) (fun i => (β i) ^ m) :=
  ⟨hβ.one_lt, fun i => hβ.norm_pow m i⟩

/-- Base-change $\mathbb{F}_q \rightsquigarrow \mathbb{F}_{q^m}$ stability of `IsWeilPure`: for
$0 < m$, raising $\beta$ to the $m$-th power produces a Weil-$(q^m)$-pure tuple of weight $w$. -/
theorem IsWeilPure.pow_base {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) {m : ℕ} (hm : 0 < m) :
    IsWeilPure (q ^ m) w (fun i => (β i) ^ m) := by
  refine ⟨one_lt_pow₀ hβ.one_lt hm.ne', fun i => ?_⟩
  rw [hβ.norm_pow m i, ← Real.rpow_natCast q m, ← Real.rpow_mul hβ.pos.le]
  congr 1
  push_cast
  ring

/-- **Adams / Lefschetz Frobenius Power-Trace Bound**: for any weight-$w$ Weil-$q$-pure tuple
$\beta : \mathrm{Fin}\, n \to \mathbb{C}$ and any $m \in \mathbb{N}$,
$\|\sum_{i = 0}^{n - 1} \beta_i^m\| \le n \cdot q^{m w / 2}$. -/
theorem norm_sum_pow_le_of_isWeilPure {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) (m : ℕ) :
    ‖∑ i : Fin n, (β i) ^ m‖ ≤ (n : ℝ) * q ^ (((m * w : ℕ) : ℝ) / 2) := by
  have htri : ‖∑ i : Fin n, (β i) ^ m‖ ≤ ∑ i : Fin n, ‖(β i) ^ m‖ :=
    norm_sum_le Finset.univ fun i => (β i) ^ m
  have hsum : (∑ i : Fin n, ‖(β i) ^ m‖) = (n : ℝ) * q ^ (((m * w : ℕ) : ℝ) / 2) := by
    have hcongr :
        (∑ i : Fin n, ‖(β i) ^ m‖) = ∑ _i : Fin n, q ^ (((m * w : ℕ) : ℝ) / 2) :=
      Finset.sum_congr rfl fun i _ => hβ.norm_pow m i
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Degree-$1$ Frobenius trace bound $\|\sum_{i = 0}^{n - 1} \beta_i\| \le n \cdot q^{w / 2}$
under `IsWeilPure q w β`. -/
theorem norm_sum_le_of_isWeilPure {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) :
    ‖∑ i : Fin n, β i‖ ≤ (n : ℝ) * q ^ ((w : ℝ) / 2) := by
  have hpow := norm_sum_pow_le_of_isWeilPure hβ 1
  simpa only [pow_one, one_mul] using hpow

/-- Non-vanishing of the reciprocal local Euler factor $\prod_{i = 0}^{n - 1} (1 - \beta_i z)$ on
the open disk $\|z\| < q^{-w / 2}$ (representing $z = q^{-s}$ in the half-plane of convergence). -/
theorem prod_one_sub_mul_ne_zero_of_isWeilPure {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) {z : ℂ} (hz : ‖z‖ < (q ^ ((w : ℝ) / 2))⁻¹) :
    (∏ i : Fin n, (1 - β i * z)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _ hzero
  have heq : β i * z = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm_one : ‖β i * z‖ = 1 := by
    rw [heq, norm_one]
  rw [norm_mul, hβ.norm_eq i] at hnorm_one
  have hlt : q ^ ((w : ℝ) / 2) * ‖z‖ < q ^ ((w : ℝ) / 2) * (q ^ ((w : ℝ) / 2))⁻¹ :=
    mul_lt_mul_of_pos_left hz hβ.rpow_pos
  rw [mul_inv_cancel₀ hβ.rpow_pos.ne'] at hlt
  linarith

/-! ### 4. Polarization and Functional Equation Symmetry of Weil-Pure Frobenius Polynomials -/

/-- Reciprocal formula for a weight-$w$ Weil-$q$-pure eigenvalue:
$(\beta_i)^{-1} = q^{-w} \overline{\beta_i}$. -/
theorem IsWeilPure.inv_eq_inv_rpow_mul_star {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) (i : Fin n) :
    (β i)⁻¹ = (((q ^ (w : ℝ) : ℝ) : ℂ))⁻¹ * star (β i) := by
  have hconj : β i * star (β i) = ((q ^ (w : ℝ) : ℝ) : ℂ) :=
    (norm_eq_rpow_div_two_iff_mul_star_eq hβ.pos w (β i)).mp (hβ.norm_eq i)
  have hqw_ne : ((q ^ (w : ℝ) : ℝ) : ℂ) ≠ 0 :=
    (rpow_ofReal_ne_zero_and_norm hβ.pos (w : ℝ)).1
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    β i * ((((q ^ (w : ℝ) : ℝ) : ℂ))⁻¹ * star (β i)) =
        (((q ^ (w : ℝ) : ℝ) : ℂ))⁻¹ * (β i * star (β i)) := by ring
    _ = (((q ^ (w : ℝ) : ℝ) : ℂ))⁻¹ * ((q ^ (w : ℝ) : ℝ) : ℂ) := by rw [hconj]
    _ = 1 := inv_mul_cancel₀ hqw_ne

/-- Poincaré duality pairing identity $q^w (\beta_i)^{-1} = \overline{\beta_i}$ via `Real.rpow`. -/
theorem IsWeilPure.rpow_mul_inv_eq_star {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) (i : Fin n) :
    ((q ^ (w : ℝ) : ℝ) : ℂ) * (β i)⁻¹ = star (β i) := by
  rw [hβ.inv_eq_inv_rpow_mul_star i]
  have hqw_ne : ((q ^ (w : ℝ) : ℝ) : ℂ) ≠ 0 :=
    (rpow_ofReal_ne_zero_and_norm hβ.pos (w : ℝ)).1
  exact mul_inv_cancel_left₀ hqw_ne (star (β i))

/-- Poincaré duality pairing identity $(q : \mathbb{C})^w (\beta_i)^{-1} = \overline{\beta_i}$ via
natural power. -/
theorem IsWeilPure.pow_mul_inv_eq_star {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) (i : Fin n) :
    (q : ℂ) ^ w * (β i)⁻¹ = star (β i) := by
  have hrw : ((q ^ (w : ℝ) : ℝ) : ℂ) = (q : ℂ) ^ w := by
    rw [Real.rpow_natCast q w, Complex.ofReal_pow q w]
  rw [← hrw]
  exact hβ.rpow_mul_inv_eq_star i

/-- For any Weil-$q$-pure tuple $\beta$ of weight $w$, the multiset of polarized reciprocals
$q^w \beta_i^{-1}$ equals the complex-conjugated root multiset. -/
theorem ofFn_rpow_mul_inv_eq_map_star {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β) :
    (List.ofFn (fun i => ((q ^ (w : ℝ) : ℝ) : ℂ) * (β i)⁻¹) : Multiset ℂ) =
      (List.ofFn β : Multiset ℂ).map star := by
  have hfun : (fun i => ((q ^ (w : ℝ) : ℝ) : ℂ) * (β i)⁻¹) = star ∘ β := by
    ext i
    exact hβ.rpow_mul_inv_eq_star i
  rw [hfun, Multiset.map_coe, List.map_ofFn]

/-- **Polarization / Functional Equation Multiset Symmetry**: if $\beta$ is Weil-$q$-pure of weight
$w$ and `(List.ofFn β : Multiset ℂ)` is stable under `star`, then the multiset of polarized
reciprocals $q^w \beta_i^{-1}$ coincides with `(List.ofFn β : Multiset ℂ)`. -/
theorem ofFn_rpow_mul_inv_eq_ofFn_of_map_star {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β)
    (hstar : (List.ofFn β : Multiset ℂ).map star = (List.ofFn β : Multiset ℂ)) :
    (List.ofFn (fun i => ((q ^ (w : ℝ) : ℝ) : ℂ) * (β i)⁻¹) : Multiset ℂ) =
      (List.ofFn β : Multiset ℂ) := by
  rw [ofFn_rpow_mul_inv_eq_map_star hβ, hstar]

/-- Functional equation symmetry of all elementary symmetric functions under `star`-stability. -/
theorem esymm_rpow_mul_inv_eq_of_map_star {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β)
    (hstar : (List.ofFn β : Multiset ℂ).map star = (List.ofFn β : Multiset ℂ)) (k : ℕ) :
    (List.ofFn (fun i => ((q ^ (w : ℝ) : ℝ) : ℂ) * (β i)⁻¹) : Multiset ℂ).esymm k =
      (List.ofFn β : Multiset ℂ).esymm k := by
  rw [ofFn_rpow_mul_inv_eq_ofFn_of_map_star hβ hstar]

/-- Functional equation symmetry of `frobCharPoly` under `star`-stability of the root multiset. -/
theorem frobCharPoly_rpow_mul_inv_eq_of_map_star {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β)
    (hstar : (List.ofFn β : Multiset ℂ).map star = (List.ofFn β : Multiset ℂ)) :
    frobCharPoly (fun i => ((q ^ (w : ℝ) : ℝ) : ℂ) * (β i)⁻¹) = frobCharPoly β := by
  rw [frobCharPoly_eq_multiset_prod, frobCharPoly_eq_multiset_prod]
  rw [ofFn_rpow_mul_inv_eq_ofFn_of_map_star hβ hstar]

/-- Private helper: the root multiset of $\prod_{z \in M} (X - C(z))$ over $\mathbb{C}$ is $M$. -/
private lemma roots_multiset_prod_X_sub_C (M : Multiset ℂ) :
    ((M.map fun z => Polynomial.X - Polynomial.C z).prod).roots = M := by
  induction M using Multiset.induction_on with
  | empty =>
    simp only [Multiset.empty_eq_zero, Multiset.map_zero, Multiset.prod_zero, Polynomial.roots_one]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hne_left : Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
    have hmonic_right : ((M.map fun z => Polynomial.X - Polynomial.C z).prod).Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun z _ => Polynomial.monic_X_sub_C z
    have hmul_ne :
        (Polynomial.X - Polynomial.C a) *
          (M.map fun z => Polynomial.X - Polynomial.C z).prod ≠ 0 :=
      mul_ne_zero hne_left hmonic_right.ne_zero
    rw [Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]

/-- If `frobCharPoly β` is fixed by coefficientwise complex conjugation `starRingEnd ℂ` (for
instance whenever `frobCharPoly β` has real, rational, or integer coefficients), then the root
multiset `(List.ofFn β : Multiset ℂ)` is stable under `star`. -/
theorem map_star_ofFn_eq_of_map_conj_frobCharPoly {n : ℕ} {β : Fin n → ℂ}
    (hreal : Polynomial.map (starRingEnd ℂ) (frobCharPoly β) = frobCharPoly β) :
    (List.ofFn β : Multiset ℂ).map star = (List.ofFn β : Multiset ℂ) := by
  have hmap : Polynomial.map (starRingEnd ℂ) (frobCharPoly β) = frobCharPoly (star ∘ β) := by
    rw [frobCharPoly_def, frobCharPoly_def, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have heq : frobCharPoly (star ∘ β) = frobCharPoly β := by
    rw [← hmap, hreal]
  have hroots : ∀ f : Fin n → ℂ, (frobCharPoly f).roots = (List.ofFn f : Multiset ℂ) := by
    intro f
    rw [frobCharPoly_eq_multiset_prod f]
    exact roots_multiset_prod_X_sub_C (List.ofFn f : Multiset ℂ)
  rw [Multiset.map_coe, List.map_ofFn, ← hroots (star ∘ β), heq, hroots β]

/-- Polarization multiset symmetry deduced directly from conjugation-invariance of the Frobenius
characteristic polynomial `frobCharPoly β`. -/
theorem ofFn_rpow_mul_inv_eq_ofFn_of_map_conj_frobCharPoly {q : ℝ} {w : ℕ} {n : ℕ} {β : Fin n → ℂ}
    (hβ : IsWeilPure q w β)
    (hreal : Polynomial.map (starRingEnd ℂ) (frobCharPoly β) = frobCharPoly β) :
    (List.ofFn (fun i => ((q ^ (w : ℝ) : ℝ) : ℂ) * (β i)⁻¹) : Multiset ℂ) =
      (List.ofFn β : Multiset ℂ) :=
  ofFn_rpow_mul_inv_eq_ofFn_of_map_star hβ (map_star_ofFn_eq_of_map_conj_frobCharPoly hreal)

/-! ### 5. Unconditional Producers, CM Witnesses, and Non-Tempered $\mathrm{GL}_2$ Sharpness -/

/-- Constant unit Satake family $\alpha_i = 1$ on $\mathrm{Fin}\, n$. -/
def unitSatake (n : ℕ) : Fin n → ℂ := fun _ => 1

/-- Definitional unfolding of `unitSatake`. -/
theorem unitSatake_def (n : ℕ) : unitSatake n = fun _ => (1 : ℂ) := rfl

/-- Coordinatewise evaluation of `unitSatake`. -/
@[simp]
theorem unitSatake_apply (n : ℕ) (i : Fin n) : unitSatake n i = 1 := rfl

/-- Producer 1 for `IsTemperedSatake`: the constant unit family `unitSatake n` is tempered. -/
theorem isTemperedSatake_unitSatake (n : ℕ) : IsTemperedSatake (unitSatake n) := by
  intro i
  rw [unitSatake_apply, norm_one]

/-- Producer 1 for `IsWeilPure`: for any $1 < q$ and $n \in \mathbb{N}$, twisting `unitSatake n`
produces a weight-$(n - 1)$ Weil-$q$-pure family. -/
theorem isWeilPure_frobEigenFromSatake_unitSatake {q : ℝ} (hq : 1 < q) (n : ℕ) :
    IsWeilPure q (n - 1) (frobEigenFromSatake q n (unitSatake n)) :=
  (isWeilPure_frobEigenFromSatake_iff hq (unitSatake n)).mpr (isTemperedSatake_unitSatake n)

/-- Hypothesis-free closed witness of `IsWeilPure` at prime base $q = 2$. -/
theorem isWeilPure_two_unitSatake (n : ℕ) :
    IsWeilPure 2 (n - 1) (frobEigenFromSatake 2 n (unitSatake n)) :=
  isWeilPure_frobEigenFromSatake_unitSatake one_lt_two n

/-- Unitary exponential Satake family $\alpha_i = \exp(\theta_i \sqrt{-1})$ parameterizing the full
archimedean tempered torus $(S^1)^n$ by real angles $\theta : \mathrm{Fin}\, n \to \mathbb{R}$. -/
noncomputable def expImaginarySatake {n : ℕ} (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun i => Complex.exp ((θ i : ℂ) * Complex.I)

/-- Definitional unfolding of `expImaginarySatake`. -/
theorem expImaginarySatake_def {n : ℕ} (θ : Fin n → ℝ) :
    expImaginarySatake θ = fun i => Complex.exp ((θ i : ℂ) * Complex.I) := rfl

/-- Coordinatewise evaluation of `expImaginarySatake`. -/
@[simp]
theorem expImaginarySatake_apply {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    expImaginarySatake θ i = Complex.exp ((θ i : ℂ) * Complex.I) := rfl

/-- Producer 2 for `IsTemperedSatake`: every angle tuple $\theta : \mathrm{Fin}\, n \to \mathbb{R}$
defines a tempered Satake family `expImaginarySatake θ`. -/
theorem isTemperedSatake_expImaginarySatake {n : ℕ} (θ : Fin n → ℝ) :
    IsTemperedSatake (expImaginarySatake θ) := by
  intro i
  rw [expImaginarySatake_apply]
  exact Complex.norm_exp_ofReal_mul_I (θ i)

/-- Producer 2 for `IsWeilPure`: twisting `expImaginarySatake θ` at any $1 < q$ yields a
weight-$(n - 1)$ Weil-$q$-pure family. -/
theorem isWeilPure_frobEigenFromSatake_expImaginarySatake {q : ℝ} (hq : 1 < q) {n : ℕ}
    (θ : Fin n → ℝ) :
    IsWeilPure q (n - 1) (frobEigenFromSatake q n (expImaginarySatake θ)) :=
  (isWeilPure_frobEigenFromSatake_iff hq (expImaginarySatake θ)).mpr
    (isTemperedSatake_expImaginarySatake θ)

/-- Concrete Pythagorean CM Satake pair $((3 + 4i)/5,\, (3 - 4i)/5)$ on $\mathrm{Fin}\, 2$ with
distinct non-real conjugate-reciprocal coordinates. -/
noncomputable def pythagoreanSatake : Fin 2 → ℂ :=
  ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5]

/-- Definitional unfolding of `pythagoreanSatake`. -/
theorem pythagoreanSatake_def :
    pythagoreanSatake = ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5] := rfl

/-- Coordinate `0` of `pythagoreanSatake`. -/
@[simp]
theorem pythagoreanSatake_zero : pythagoreanSatake 0 = (3 + 4 * Complex.I) / 5 := rfl

/-- Coordinate `1` of `pythagoreanSatake`. -/
@[simp]
theorem pythagoreanSatake_one : pythagoreanSatake 1 = (3 - 4 * Complex.I) / 5 := rfl

/-- Producer 3 for `IsTemperedSatake`: `pythagoreanSatake` is unconditionally tempered. -/
theorem isTemperedSatake_pythagoreanSatake : IsTemperedSatake pythagoreanSatake := by
  rw [isTemperedSatake_iff_mul_star_eq_one]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [pythagoreanSatake_zero]
    simp only [star_div₀, star_add, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
    have hprod : (3 + 4 * Complex.I) / 5 * ((3 + 4 * -Complex.I) / 5) =
        (9 - 16 * Complex.I ^ 2) / 25 := by ring
    rw [hprod, Complex.I_sq]
    norm_num
  · rw [pythagoreanSatake_one]
    simp only [star_div₀, star_sub, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
    have hprod : (3 - 4 * Complex.I) / 5 * ((3 - 4 * -Complex.I) / 5) =
        (9 - 16 * Complex.I ^ 2) / 25 := by ring
    rw [hprod, Complex.I_sq]
    norm_num

/-- Conjugation stability of the root multiset of `pythagoreanSatake`. -/
theorem map_star_ofFn_pythagoreanSatake :
    (List.ofFn pythagoreanSatake : Multiset ℂ).map star =
      (List.ofFn pythagoreanSatake : Multiset ℂ) := by
  have hfn : (List.ofFn pythagoreanSatake : Multiset ℂ) =
      pythagoreanSatake 0 ::ₘ {pythagoreanSatake 1} := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one]
    rfl
  rw [hfn, Multiset.map_cons, Multiset.map_singleton]
  have h0 : star (pythagoreanSatake 0) = pythagoreanSatake 1 := by
    rw [pythagoreanSatake_zero, pythagoreanSatake_one]
    simp only [star_div₀, star_add, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
    ring
  have h1 : star (pythagoreanSatake 1) = pythagoreanSatake 0 := by
    rw [pythagoreanSatake_zero, pythagoreanSatake_one]
    simp only [star_div₀, star_sub, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
    ring
  rw [h0, h1]
  exact Multiset.pair_comm (pythagoreanSatake 1) (pythagoreanSatake 0)

/-- Twisting `pythagoreanSatake` at any $1 < q$ produces a weight-$1$ Weil-$q$-pure pair. -/
theorem isWeilPure_frobEigenFromSatake_pythagoreanSatake {q : ℝ} (hq : 1 < q) :
    IsWeilPure q 1 (frobEigenFromSatake q 2 pythagoreanSatake) :=
  (isWeilPure_frobEigenFromSatake_iff hq pythagoreanSatake).mpr isTemperedSatake_pythagoreanSatake

/-- Concrete Gaussian Weil-$5$-number pair $(3 + 4i,\, 3 - 4i)$ of weight $w = 2$ above $p = 5$. -/
noncomputable def gaussianWeilFive : Fin 2 → ℂ :=
  ![3 + 4 * Complex.I, 3 - 4 * Complex.I]

/-- Definitional unfolding of `gaussianWeilFive`. -/
theorem gaussianWeilFive_def :
    gaussianWeilFive = ![3 + 4 * Complex.I, 3 - 4 * Complex.I] := rfl

/-- Coordinate `0` of `gaussianWeilFive`. -/
@[simp]
theorem gaussianWeilFive_zero : gaussianWeilFive 0 = 3 + 4 * Complex.I := rfl

/-- Coordinate `1` of `gaussianWeilFive`. -/
@[simp]
theorem gaussianWeilFive_one : gaussianWeilFive 1 = 3 - 4 * Complex.I := rfl

/-- Producer 3 for `IsWeilPure`: `gaussianWeilFive` is Weil-$5$-pure of weight $2$. -/
theorem isWeilPure_gaussianWeilFive : IsWeilPure 5 2 gaussianWeilFive := by
  rw [isWeilPure_iff_mul_star_eq_pow]
  refine ⟨by norm_num, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [gaussianWeilFive_zero]
    simp only [star_add, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
    have hprod : (3 + 4 * Complex.I) * (3 + 4 * -Complex.I) = 9 - 16 * Complex.I ^ 2 := by ring
    rw [hprod, Complex.I_sq]
    norm_num
  · rw [gaussianWeilFive_one]
    simp only [star_sub, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
    have hprod : (3 - 4 * Complex.I) * (3 - 4 * -Complex.I) = 9 - 16 * Complex.I ^ 2 := by ring
    rw [hprod, Complex.I_sq]
    norm_num

/-- Conjugation stability of `(List.ofFn gaussianWeilFive : Multiset ℂ)`. -/
theorem map_star_ofFn_gaussianWeilFive :
    (List.ofFn gaussianWeilFive : Multiset ℂ).map star =
      (List.ofFn gaussianWeilFive : Multiset ℂ) := by
  have hfn : (List.ofFn gaussianWeilFive : Multiset ℂ) =
      gaussianWeilFive 0 ::ₘ {gaussianWeilFive 1} := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one]
    rfl
  rw [hfn, Multiset.map_cons, Multiset.map_singleton]
  have h0 : star (gaussianWeilFive 0) = gaussianWeilFive 1 := by
    rw [gaussianWeilFive_zero, gaussianWeilFive_one]
    simp only [star_add, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
    ring
  have h1 : star (gaussianWeilFive 1) = gaussianWeilFive 0 := by
    rw [gaussianWeilFive_zero, gaussianWeilFive_one]
    simp only [star_sub, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
    ring
  rw [h0, h1]
  exact Multiset.pair_comm (gaussianWeilFive 1) (gaussianWeilFive 0)

/-- Non-tempered unramified Satake parameter $(q^{1 / 2},\, q^{-1 / 2})$ of the trivial automorphic
representation of $\mathrm{GL}_2$, whose weight-$1$ Frobenius twist $(q, 1)$ computes the reducible
$H^0 \oplus H^2$ cohomology of $\mathbb{P}^1_{\mathbb{F}_q}$. -/
noncomputable def alphaTriv (q : ℝ) : Fin 2 → ℂ :=
  ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)]

/-- Definitional unfolding of `alphaTriv`. -/
theorem alphaTriv_def (q : ℝ) :
    alphaTriv q = ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)] := rfl

/-- Coordinate `0` of `alphaTriv q` equals $q^{1 / 2}$. -/
@[simp]
theorem alphaTriv_zero (q : ℝ) : alphaTriv q 0 = ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) := rfl

/-- Coordinate `1` of `alphaTriv q` equals $q^{-1 / 2}$. -/
@[simp]
theorem alphaTriv_one (q : ℝ) : alphaTriv q 1 = ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := rfl

/-- Unit central character of the trivial $\mathrm{GL}_2$ Satake pair:
$\alpha_{\mathrm{triv}}(q)_0 \cdot \alpha_{\mathrm{triv}}(q)_1 = 1$ for $0 < q$. -/
theorem alphaTriv_mul_eq_one {q : ℝ} (hq : 0 < q) : alphaTriv q 0 * alphaTriv q 1 = 1 := by
  rw [alphaTriv_zero, alphaTriv_one, ← Complex.ofReal_mul, ← Real.rpow_add hq]
  have hzero : (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 := by ring
  rw [hzero, Real.rpow_zero, Complex.ofReal_one]

/-- Determinant product $\prod_{i \in \mathrm{Fin}\, 2} \alpha_{\mathrm{triv}}(q)_i = 1$ for
$0 < q$. -/
theorem prod_alphaTriv_eq_one {q : ℝ} (hq : 0 < q) : (∏ i : Fin 2, alphaTriv q i) = 1 := by
  rw [Fin.prod_univ_two]
  exact alphaTriv_mul_eq_one hq

/-- Weight-$1$ Frobenius eigenvalue at index `0` of `alphaTriv q` equals $q$ ($H^2$ factor) for
$0 \le q$. -/
theorem frobEigenFromSatake_alphaTriv_zero {q : ℝ} (hq : 0 ≤ q) :
    frobEigenFromSatake q 2 (alphaTriv q) 0 = (q : ℂ) := by
  rw [frobEigenFromSatake_apply, alphaTriv_zero, ← Complex.ofReal_mul]
  have hexp : (((2 - 1 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) := by norm_num
  have hsq : q ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) = (q ^ (1 / 2 : ℝ)) ^ 2 := by ring
  rw [hexp, hsq, sq_rpow_div_two hq 1, Real.rpow_one]

/-- Weight-$1$ Frobenius eigenvalue at index `1` of `alphaTriv q` equals $1$ ($H^0$ factor) for
$0 < q$. -/
theorem frobEigenFromSatake_alphaTriv_one {q : ℝ} (hq : 0 < q) :
    frobEigenFromSatake q 2 (alphaTriv q) 1 = 1 := by
  rw [frobEigenFromSatake_apply, alphaTriv_one]
  have hexp : (((2 - 1 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) := by norm_num
  rw [hexp, ← alphaTriv_zero q, ← alphaTriv_one q]
  exact alphaTriv_mul_eq_one hq

/-- The Frobenius trace of `alphaTriv q` at weight $1$ equals $q + 1 = |\mathbb{P}^1(\mathbb{F}_q)|$
for $0 < q$. -/
theorem sum_frobEigenFromSatake_alphaTriv {q : ℝ} (hq : 0 < q) :
    (∑ i : Fin 2, frobEigenFromSatake q 2 (alphaTriv q) i) = (q : ℂ) + 1 := by
  rw [Fin.sum_univ_two, frobEigenFromSatake_alphaTriv_zero hq.le,
    frobEigenFromSatake_alphaTriv_one hq]

/-- **Sharpness Part 1 (Failure of Temperedness)**: for every $1 < q$, the trivial-representation
Satake pair `alphaTriv q` is *not* tempered, even though its central character is unitary. -/
theorem not_isTemperedSatake_alphaTriv {q : ℝ} (hq : 1 < q) :
    ¬ IsTemperedSatake (alphaTriv q) := by
  intro htemp
  have h0 : ‖alphaTriv q 0‖ = 1 := htemp 0
  have hqpos : 0 < q := zero_lt_one.trans hq
  rw [alphaTriv_zero, (rpow_ofReal_ne_zero_and_norm hqpos (1 / 2 : ℝ)).2] at h0
  have hgt : 1 < q ^ (1 / 2 : ℝ) := Real.one_lt_rpow hq (by norm_num)
  linarith

/-- **Sharpness Part 2 (Failure of Weight-$1$ Weil Purity)**: for every $1 < q$, the twisted
eigenvalues `frobEigenFromSatake q 2 (alphaTriv q)` fail weight-$1$ Weil-$q$ purity. -/
theorem not_isWeilPure_frobEigenFromSatake_alphaTriv {q : ℝ} (hq : 1 < q) :
    ¬ IsWeilPure q 1 (frobEigenFromSatake q 2 (alphaTriv q)) := by
  have heq : (1 : ℕ) = 2 - 1 := rfl
  rw [heq, isWeilPure_frobEigenFromSatake_iff hq (alphaTriv q)]
  exact not_isTemperedSatake_alphaTriv hq

/-- **Sharpness Part 3 (Strict Violation of Hasse–Weil Bound)**: for every $1 < q$, the trace
$q + 1$ of the non-tempered trivial $\mathrm{GL}_2$ parameter strictly exceeds the Hasse–Weil bound
$2 q^{1 / 2} < \|(q : \mathbb{C}) + 1\|$ because $(\sqrt{q} - 1)^2 > 0$. -/
theorem two_mul_rpow_half_lt_norm_add_one {q : ℝ} (hq : 1 < q) :
    2 * q ^ (1 / 2 : ℝ) < ‖(q : ℂ) + 1‖ := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hcast : (q : ℂ) + 1 = ((q + 1 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hsub_pos : 0 < q ^ (1 / 2 : ℝ) - 1 := sub_pos.mpr (Real.one_lt_rpow hq (by norm_num))
  have hsq_pos : 0 < (q ^ (1 / 2 : ℝ) - 1) ^ 2 := sq_pos_of_pos hsub_pos
  have hsq_q : (q ^ (1 / 2 : ℝ)) ^ 2 = q := by rw [sq_rpow_div_two hqpos.le 1, Real.rpow_one]
  have hid : (q ^ (1 / 2 : ℝ) - 1) ^ 2 = q + 1 - 2 * q ^ (1 / 2 : ℝ) := by
    rw [sub_sq, hsq_q]
    ring
  linarith

/-- Strict Hasse–Weil bound violation stated directly for the Frobenius trace of `alphaTriv q` at
every $1 < q$, demonstrating why cuspidality / Weil II purity is indispensable for
Ramanujan–Petersson. -/
theorem two_mul_rpow_half_lt_norm_sum_frobEigen_alphaTriv {q : ℝ} (hq : 1 < q) :
    2 * q ^ (1 / 2 : ℝ) < ‖∑ i : Fin 2, frobEigenFromSatake q 2 (alphaTriv q) i‖ := by
  rw [sum_frobEigenFromSatake_alphaTriv (zero_lt_one.trans hq)]
  exact two_mul_rpow_half_lt_norm_add_one hq

/-- Strict Ramanujan–Petersson bound violation on `normalizedHeckeEigenvalue q (alphaTriv q) 1`
for every $1 < q$. -/
theorem two_mul_rpow_half_lt_norm_normalizedHecke_alphaTriv {q : ℝ} (hq : 1 < q) :
    2 * q ^ (1 / 2 : ℝ) < ‖normalizedHeckeEigenvalue q (alphaTriv q) 1‖ := by
  rw [normalizedHeckeEigenvalue_two_one_eq_sum_frobEigen q (alphaTriv q), ← Fin.sum_univ_two]
  exact two_mul_rpow_half_lt_norm_sum_frobEigen_alphaTriv hq

end ShimuraVarieties.WeilPurity
