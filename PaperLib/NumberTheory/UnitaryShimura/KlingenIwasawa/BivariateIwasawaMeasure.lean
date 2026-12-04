module

public import TauCeti.NumberTheory.Padics.PowerSeries

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Topological Iwasawa Specialization, Kummer Lipschitz Congruences, and Zariski Rigidity

Let $\Lambda = \mathbb{Z}_p[\![ X ]\!]$ be the one-variable Iwasawa formal power-series algebra over
the $p$-adic integers, and consider bivariate polynomial-power-series families in
$(\mathbb{Z}_p[\![ X ]\!])[Y]$ and bivariate formal power-series families in
$(\mathbb{Z}_p[\![ X ]\!])[\![ Y ]\!]$ modeling cyclotomic--anticyclotomic towers in the theory of
ordinary $\Lambda$-adic Klingen Eisenstein series.

This module develops the topological specialization homomorphisms at $p$-divisible arithmetic
loci, exact Weierstrass linear-division difference divisibility (higher Kummer congruences and
non-archimedean $1$-Lipschitz continuity), iterated Weierstrass root factorization, quantitative
$(p, X)^N$ coefficient decay, one-variable and bivariate Zariski density uniqueness across infinite
injective sequences of evaluation points in $p\mathbb{Z}_p$, and finite-set non-uniqueness
sharpness witnesses.

## Main declarations

* `UnitaryShimura.BivariateIwasawaMeasure.ArithmeticEvaluationLocus`: pairs
  $(c_{\mathrm{cyc}}, c_{\mathrm{anti}}) \in \mathbb{Z}_p \times \mathbb{Z}_p$ with
  $p \mid c_{\mathrm{cyc}}$ and $p \mid c_{\mathrm{anti}}$, together with concrete ground families
  `trivialAugmentationLocus`, `cyclotomicPowerLocus`, `shiftedMultipleLocus`, and
  `principalTwistLocus`, coordinate divisibility helper `dvd_one_add_p_pow_sub_one`, group-like
  diamond composition `ArithmeticEvaluationLocus.diamondMul`, and classical weight injectivity
  `cyclotomicCoord_injective`.
* `UnitaryShimura.BivariateIwasawaMeasure.evalPadicSeries`,
  `UnitaryShimura.BivariateIwasawaMeasure.evalPadicSeries_X`,
  `UnitaryShimura.BivariateIwasawaMeasure.evalPadicSeries_C`,
  `UnitaryShimura.BivariateIwasawaMeasure.evalPadicSeries_zero_coord`,
  `UnitaryShimura.BivariateIwasawaMeasure.dvd_evalPadicSeries_sub_constantCoeff`,
  `UnitaryShimura.BivariateIwasawaMeasure.isUnit_evalPadicSeries_iff`: continuous
  $\mathbb{Z}_p$-algebra specialization $\mathrm{ev}_c : \mathbb{Z}_p[\![ X ]\!] \to \mathbb{Z}_p$
  for $p \mid c$, augmentation recovery of `PowerSeries.constantCoeff`, congruence modulo $p$ to
  the constant term, and local-ring unit reflection.
* `UnitaryShimura.BivariateIwasawaMeasure.evalBivariatePolySeries`,
  `UnitaryShimura.BivariateIwasawaMeasure.mapCyclotomicPoly`,
  `UnitaryShimura.BivariateIwasawaMeasure.evalBivariateAlgHom`,
  `UnitaryShimura.BivariateIwasawaMeasure.evalBivariatePowerSeries`: bivariate specialization on
  $(\mathbb{Z}_p[\![ X ]\!])[Y]$ and its extension to $(\mathbb{Z}_p[\![ X ]\!])[\![ Y ]\!]$.
* `UnitaryShimura.BivariateIwasawaMeasure.dvd_evalPadicSeries_sub`,
  `UnitaryShimura.BivariateIwasawaMeasure.dvd_pow_evalPadicSeries_sub`,
  `UnitaryShimura.BivariateIwasawaMeasure.norm_evalPadicSeries_sub_le`,
  `UnitaryShimura.BivariateIwasawaMeasure.dvd_evalBivariatePolySeries_sub_of_dvd`: exact difference
  divisibility $(c_1 - c_2) \mid (\mathrm{ev}_{c_1}(F) - \mathrm{ev}_{c_2}(F))$, higher Kummer
  congruences modulo $p^m$, ultrametric Lipschitz bounds, and bivariate Kummer congruences.
* `UnitaryShimura.BivariateIwasawaMeasure.exists_prod_linear_dvd_of_zeros`,
  `UnitaryShimura.BivariateIwasawaMeasure.pow_p_dvd_coeff_mul_prod_linear`,
  `UnitaryShimura.BivariateIwasawaMeasure.eq_zero_of_infinite_padic_zeros`,
  `UnitaryShimura.BivariateIwasawaMeasure.eq_of_eq_on_infinite_padic_loci`: iterated Weierstrass
  factorization $F = Q_N \prod_{i < N}(X - C(c_i))$, $(p, X)^N$ coefficient divisibility
  $p^{N - d} \mid [X^d] F$, and Zariski density uniqueness on $\mathbb{Z}_p[\![ X ]\!]$.
* `UnitaryShimura.BivariateIwasawaMeasure.eq_zero_bivariate_of_infinite_grid`,
  `UnitaryShimura.BivariateIwasawaMeasure.eq_bivariate_of_eq_on_infinite_grid`,
  `UnitaryShimura.BivariateIwasawaMeasure.eq_bivariate_of_cyclotomicPowerLocus_tail`,
  `UnitaryShimura.BivariateIwasawaMeasure.eq_bivariatePowerSeries_of_eq_on_grid`,
  `UnitaryShimura.BivariateIwasawaMeasure.exists_nonzero_vanishing_on_finset`: bivariate grid
  uniqueness on `ArithmeticEvaluationLocus p` and monic finite-locus non-uniqueness sharpness.

## References

* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*, Invent. Math. 195
  (2014), 1--277, Sections 3.1 and 11.1.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Grad. Texts in Math. 83,
  Springer, 1997, Chapter 7.
-/

@[expose] public section

namespace UnitaryShimura.BivariateIwasawaMeasure

/-!
### Arithmetic Evaluation Loci and Concrete Cyclotomic--Anticyclotomic Towers
-/

section EvaluationLocus

/-- An arithmetic evaluation locus over `ℤ_[p]` consists of a cyclotomic specialization coordinate
`cycCoord ∈ pℤ_[p]` and an anticyclotomic specialization coordinate `antiCoord ∈ pℤ_[p]`. Because
the norm topology on `ℤ_[p]` is the `(p)`-adic topology, divisibility by `p` is equivalent to
topological nilpotence (`PowerSeries.HasEval`). -/
structure ArithmeticEvaluationLocus (p : ℕ) [Fact p.Prime] where
  /-- Cyclotomic Iwasawa specialization coordinate in `pℤ_[p]`. -/
  cycCoord : ℤ_[p]
  /-- Anticyclotomic Iwasawa specialization coordinate in `pℤ_[p]`. -/
  antiCoord : ℤ_[p]
  /-- Divisibility of `cycCoord` by the uniformizer `p` in `ℤ_[p]`. -/
  dvd_cyc : (p : ℤ_[p]) ∣ cycCoord
  /-- Divisibility of `antiCoord` by the uniformizer `p` in `ℤ_[p]`. -/
  dvd_anti : (p : ℤ_[p]) ∣ antiCoord

/-- Two arithmetic evaluation loci coincide whenever both their cyclotomic and anticyclotomic
coordinates coincide in `ℤ_[p]`. -/
theorem ArithmeticEvaluationLocus.ext {p : ℕ} [Fact p.Prime]
    {L₁ L₂ : ArithmeticEvaluationLocus p} (hcyc : L₁.cycCoord = L₂.cycCoord)
    (hanti : L₁.antiCoord = L₂.antiCoord) : L₁ = L₂ := by
  cases L₁
  cases L₂
  cases hcyc
  cases hanti
  rfl

/-- Coordinatewise equality characterization for `ArithmeticEvaluationLocus`. -/
theorem ArithmeticEvaluationLocus.ext_iff {p : ℕ} [Fact p.Prime]
    {L₁ L₂ : ArithmeticEvaluationLocus p} :
    L₁ = L₂ ↔ L₁.cycCoord = L₂.cycCoord ∧ L₁.antiCoord = L₂.antiCoord := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl⟩
  · rintro ⟨hcyc, hanti⟩
    exact ArithmeticEvaluationLocus.ext hcyc hanti

/-- The cyclotomic coordinate of any `ArithmeticEvaluationLocus` is topologically nilpotent in
`ℤ_[p]`, hence satisfies `PowerSeries.HasEval`. -/
theorem ArithmeticEvaluationLocus.isTopologicallyNilpotent_cycCoord {p : ℕ} [Fact p.Prime]
    (L : ArithmeticEvaluationLocus p) : IsTopologicallyNilpotent L.cycCoord :=
  TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr L.dvd_cyc

/-- The anticyclotomic coordinate of any `ArithmeticEvaluationLocus` is topologically nilpotent in
`ℤ_[p]`, hence satisfies `PowerSeries.HasEval`. -/
theorem ArithmeticEvaluationLocus.isTopologicallyNilpotent_antiCoord {p : ℕ} [Fact p.Prime]
    (L : ArithmeticEvaluationLocus p) : IsTopologicallyNilpotent L.antiCoord :=
  TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr L.dvd_anti

/-- Both coordinates of an `ArithmeticEvaluationLocus` lie strictly inside the open unit disc of
`ℤ_[p]`. -/
theorem ArithmeticEvaluationLocus.norm_coords_lt_one {p : ℕ} [Fact p.Prime]
    (L : ArithmeticEvaluationLocus p) :
    ‖L.cycCoord‖ < 1 ∧ ‖L.antiCoord‖ < 1 := by
  refine ⟨?_, ?_⟩
  · exact (PadicInt.norm_lt_one_iff_dvd L.cycCoord).mpr L.dvd_cyc
  · exact (PadicInt.norm_lt_one_iff_dvd L.antiCoord).mpr L.dvd_anti

/-- Shifting `1` by either coordinate of an `ArithmeticEvaluationLocus` produces a principal
$p$-adic unit in `1 + pℤ_[p] ⊆ ℤ_[p]ˣ`. -/
theorem ArithmeticEvaluationLocus.isUnit_one_add_coords {p : ℕ} [Fact p.Prime]
    (L : ArithmeticEvaluationLocus p) :
    IsUnit (1 + L.cycCoord) ∧ IsUnit (1 + L.antiCoord) :=
  ⟨PadicInt.isUnit_one_add_of_dvd L.dvd_cyc, PadicInt.isUnit_one_add_of_dvd L.dvd_anti⟩

/-- For every prime `p` and exponent `k : ℕ`, the uniformizer `(p : ℤ_[p])` divides the principal
cyclotomic power increment `(1 + p) ^ k - 1` in `ℤ_[p]`. -/
theorem dvd_one_add_p_pow_sub_one (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (p : ℤ_[p]) ∣ (1 + (p : ℤ_[p])) ^ k - 1 := by
  have hdvd : (1 + (p : ℤ_[p])) - 1 ∣ (1 + (p : ℤ_[p])) ^ k - (1 : ℤ_[p]) ^ k :=
    sub_dvd_pow_sub_pow (1 + (p : ℤ_[p])) 1 k
  rwa [add_sub_cancel_left, one_pow] at hdvd

/-- The augmentation evaluation locus `(0, 0)` corresponding to the trivial character `(1 + X ↦ 1,
1 + Y ↦ 1)` on both Iwasawa variables. -/
noncomputable def trivialAugmentationLocus (p : ℕ) [Fact p.Prime] :
    ArithmeticEvaluationLocus p where
  cycCoord := 0
  antiCoord := 0
  dvd_cyc := dvd_zero (p : ℤ_[p])
  dvd_anti := dvd_zero (p : ℤ_[p])

@[scoped simp]
theorem trivialAugmentationLocus_cycCoord (p : ℕ) [Fact p.Prime] :
    (trivialAugmentationLocus p).cycCoord = 0 :=
  rfl

@[scoped simp]
theorem trivialAugmentationLocus_antiCoord (p : ℕ) [Fact p.Prime] :
    (trivialAugmentationLocus p).antiCoord = 0 :=
  rfl

/-- The classical cyclotomic--anticyclotomic power locus `((1 + p)^k - 1, (1 + p)^w - 1)` for
integer weight pair `(k, w) ∈ ℕ × ℕ`, sending `1 + X ↦ (1 + p)^k` and `1 + Y ↦ (1 + p)^w`. -/
noncomputable def cyclotomicPowerLocus (p : ℕ) [Fact p.Prime] (k w : ℕ) :
    ArithmeticEvaluationLocus p where
  cycCoord := (1 + (p : ℤ_[p])) ^ k - 1
  antiCoord := (1 + (p : ℤ_[p])) ^ w - 1
  dvd_cyc := dvd_one_add_p_pow_sub_one p k
  dvd_anti := dvd_one_add_p_pow_sub_one p w

@[scoped simp]
theorem cyclotomicPowerLocus_cycCoord (p : ℕ) [Fact p.Prime] (k w : ℕ) :
    (cyclotomicPowerLocus p k w).cycCoord = (1 + (p : ℤ_[p])) ^ k - 1 :=
  rfl

@[scoped simp]
theorem cyclotomicPowerLocus_antiCoord (p : ℕ) [Fact p.Prime] (k w : ℕ) :
    (cyclotomicPowerLocus p k w).antiCoord = (1 + (p : ℤ_[p])) ^ w - 1 :=
  rfl

/-- At weight `(0, 0)`, the cyclotomic--anticyclotomic power locus reduces to the augmentation
origin `trivialAugmentationLocus p`. -/
@[scoped simp]
theorem cyclotomicPowerLocus_zero_zero (p : ℕ) [Fact p.Prime] :
    cyclotomicPowerLocus p 0 0 = trivialAugmentationLocus p := by
  apply ArithmeticEvaluationLocus.ext
  · simp [cyclotomicPowerLocus, trivialAugmentationLocus]
  · simp [cyclotomicPowerLocus, trivialAugmentationLocus]

/-- The explicit uniformizer-scaled locus `(p * a, p * b)` parametrizing arbitrary points of the
open maximal-ideal bidisc `pℤ_[p] × pℤ_[p]`. -/
noncomputable def shiftedMultipleLocus (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    ArithmeticEvaluationLocus p where
  cycCoord := (p : ℤ_[p]) * a
  antiCoord := (p : ℤ_[p]) * b
  dvd_cyc := dvd_mul_right (p : ℤ_[p]) a
  dvd_anti := dvd_mul_right (p : ℤ_[p]) b

@[scoped simp]
theorem shiftedMultipleLocus_cycCoord (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    (shiftedMultipleLocus p a b).cycCoord = (p : ℤ_[p]) * a :=
  rfl

@[scoped simp]
theorem shiftedMultipleLocus_antiCoord (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    (shiftedMultipleLocus p a b).antiCoord = (p : ℤ_[p]) * b :=
  rfl

/-- At `(0, 0)`, `shiftedMultipleLocus` coincides with `trivialAugmentationLocus`. -/
@[scoped simp]
theorem shiftedMultipleLocus_zero_zero (p : ℕ) [Fact p.Prime] :
    shiftedMultipleLocus p 0 0 = trivialAugmentationLocus p := by
  apply ArithmeticEvaluationLocus.ext
  · simp [shiftedMultipleLocus, trivialAugmentationLocus]
  · simp [shiftedMultipleLocus, trivialAugmentationLocus]

/-- Divisibility of a principal-unit twisted weight coordinate `(1 + p * u) * (1 + p) ^ k - 1`
by the uniformizer `p` in `ℤ_[p]`. -/
theorem dvd_principal_twist_pow_sub_one {p : ℕ} [Fact p.Prime] (u : ℤ_[p]) (k : ℕ) :
    (p : ℤ_[p]) ∣ (1 + (p : ℤ_[p]) * u) * (1 + (p : ℤ_[p])) ^ k - 1 := by
  have hdecomp :
      (1 + (p : ℤ_[p]) * u) * (1 + (p : ℤ_[p])) ^ k - 1 =
        (p : ℤ_[p]) * (u * (1 + (p : ℤ_[p])) ^ k) + ((1 + (p : ℤ_[p])) ^ k - 1) := by
    ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_right (p : ℤ_[p]) _) (dvd_one_add_p_pow_sub_one p k)

/-- The principal-unit twisted weight locus sending `1 + X ↦ (1 + p u)(1 + p)^k` and
`1 + Y ↦ (1 + p v)(1 + p)^w`, modeling classical weight-character specializations with pro-$p$
nebentypus twists in `1 + pℤ_[p]`. -/
noncomputable def principalTwistLocus (p : ℕ) [Fact p.Prime] (u v : ℤ_[p]) (k w : ℕ) :
    ArithmeticEvaluationLocus p where
  cycCoord := (1 + (p : ℤ_[p]) * u) * (1 + (p : ℤ_[p])) ^ k - 1
  antiCoord := (1 + (p : ℤ_[p]) * v) * (1 + (p : ℤ_[p])) ^ w - 1
  dvd_cyc := dvd_principal_twist_pow_sub_one u k
  dvd_anti := dvd_principal_twist_pow_sub_one v w

@[scoped simp]
theorem principalTwistLocus_cycCoord (p : ℕ) [Fact p.Prime] (u v : ℤ_[p]) (k w : ℕ) :
    (principalTwistLocus p u v k w).cycCoord =
      (1 + (p : ℤ_[p]) * u) * (1 + (p : ℤ_[p])) ^ k - 1 :=
  rfl

@[scoped simp]
theorem principalTwistLocus_antiCoord (p : ℕ) [Fact p.Prime] (u v : ℤ_[p]) (k w : ℕ) :
    (principalTwistLocus p u v k w).antiCoord =
      (1 + (p : ℤ_[p]) * v) * (1 + (p : ℤ_[p])) ^ w - 1 :=
  rfl

/-- Untwisting `u = 0, v = 0` in `principalTwistLocus` recovers `cyclotomicPowerLocus`. -/
@[scoped simp]
theorem principalTwistLocus_zero_zero (p : ℕ) [Fact p.Prime] (k w : ℕ) :
    principalTwistLocus p 0 0 k w = cyclotomicPowerLocus p k w := by
  apply ArithmeticEvaluationLocus.ext
  · simp [principalTwistLocus, cyclotomicPowerLocus]
  · simp [principalTwistLocus, cyclotomicPowerLocus]

/-- Coordinate involution exchanging the cyclotomic and anticyclotomic components of an
`ArithmeticEvaluationLocus`. -/
def ArithmeticEvaluationLocus.swap {p : ℕ} [Fact p.Prime]
    (L : ArithmeticEvaluationLocus p) : ArithmeticEvaluationLocus p where
  cycCoord := L.antiCoord
  antiCoord := L.cycCoord
  dvd_cyc := L.dvd_anti
  dvd_anti := L.dvd_cyc

@[scoped simp]
theorem ArithmeticEvaluationLocus.swap_cycCoord {p : ℕ} [Fact p.Prime]
    (L : ArithmeticEvaluationLocus p) : L.swap.cycCoord = L.antiCoord :=
  rfl

@[scoped simp]
theorem ArithmeticEvaluationLocus.swap_antiCoord {p : ℕ} [Fact p.Prime]
    (L : ArithmeticEvaluationLocus p) : L.swap.antiCoord = L.cycCoord :=
  rfl

@[scoped simp]
theorem ArithmeticEvaluationLocus.swap_swap {p : ℕ} [Fact p.Prime]
    (L : ArithmeticEvaluationLocus p) : L.swap.swap = L :=
  ArithmeticEvaluationLocus.ext rfl rfl

/-- Closure of `pℤ_[p]` under the diamond group operation `a ⋆ b = (1 + a) * (1 + b) - 1`. -/
theorem dvd_diamond_comp {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]}
    (ha : (p : ℤ_[p]) ∣ a) (hb : (p : ℤ_[p]) ∣ b) :
    (p : ℤ_[p]) ∣ (1 + a) * (1 + b) - 1 := by
  have hrew : (1 + a) * (1 + b) - 1 = a * (1 + b) + b := by
    ring
  rw [hrew]
  exact dvd_add (dvd_mul_of_dvd_left ha (1 + b)) hb

/-- Multiplicative group-law composition on `ArithmeticEvaluationLocus p` transported from the
principal unit group `(1 + pℤ_[p]) × (1 + pℤ_[p])` via `c₁ ⋆ c₂ = (1 + c₁)(1 + c₂) - 1`. -/
noncomputable def ArithmeticEvaluationLocus.diamondMul {p : ℕ} [Fact p.Prime]
    (L₁ L₂ : ArithmeticEvaluationLocus p) : ArithmeticEvaluationLocus p where
  cycCoord := (1 + L₁.cycCoord) * (1 + L₂.cycCoord) - 1
  antiCoord := (1 + L₁.antiCoord) * (1 + L₂.antiCoord) - 1
  dvd_cyc := dvd_diamond_comp L₁.dvd_cyc L₂.dvd_cyc
  dvd_anti := dvd_diamond_comp L₁.dvd_anti L₂.dvd_anti

@[scoped simp]
theorem ArithmeticEvaluationLocus.diamondMul_cycCoord {p : ℕ} [Fact p.Prime]
    (L₁ L₂ : ArithmeticEvaluationLocus p) :
    (L₁.diamondMul L₂).cycCoord = (1 + L₁.cycCoord) * (1 + L₂.cycCoord) - 1 :=
  rfl

@[scoped simp]
theorem ArithmeticEvaluationLocus.diamondMul_antiCoord {p : ℕ} [Fact p.Prime]
    (L₁ L₂ : ArithmeticEvaluationLocus p) :
    (L₁.diamondMul L₂).antiCoord = (1 + L₁.antiCoord) * (1 + L₂.antiCoord) - 1 :=
  rfl

/-- Composing `cyclotomicPowerLocus` under `diamondMul` adds the cyclotomic and anticyclotomic
integer weights. -/
theorem diamondMul_cyclotomicPowerLocus (p : ℕ) [Fact p.Prime] (k₁ w₁ k₂ w₂ : ℕ) :
    (cyclotomicPowerLocus p k₁ w₁).diamondMul (cyclotomicPowerLocus p k₂ w₂) =
      cyclotomicPowerLocus p (k₁ + k₂) (w₁ + w₂) := by
  apply ArithmeticEvaluationLocus.ext
  · simp only [ArithmeticEvaluationLocus.diamondMul_cycCoord, cyclotomicPowerLocus_cycCoord]
    rw [add_sub_cancel, add_sub_cancel, ← pow_add]
  · simp only [ArithmeticEvaluationLocus.diamondMul_antiCoord, cyclotomicPowerLocus_antiCoord]
    rw [add_sub_cancel, add_sub_cancel, ← pow_add]

/-- The classical cyclotomic weight sequence `k ↦ (1 + p)^k - 1` in `pℤ_[p]` is injective on `ℕ`
for every prime `p`. -/
theorem cyclotomicCoord_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun k : ℕ ↦ (1 + (p : ℤ_[p])) ^ k - 1) := by
  intro k₁ k₂ h
  have hpow : (1 + (p : ℤ_[p])) ^ k₁ = (1 + (p : ℤ_[p])) ^ k₂ :=
    sub_left_inj.mp h
  have hcast₁ : (((1 + p) ^ k₁ : ℕ) : ℤ_[p]) = (1 + (p : ℤ_[p])) ^ k₁ := by
    push_cast
    rfl
  have hcast₂ : (((1 + p) ^ k₂ : ℕ) : ℤ_[p]) = (1 + (p : ℤ_[p])) ^ k₂ := by
    push_cast
    rfl
  have hnat : (1 + p) ^ k₁ = (1 + p) ^ k₂ := by
    apply Nat.cast_injective (R := ℤ_[p])
    rw [hcast₁, hcast₂]
    exact hpow
  have hp : 1 < 1 + p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd hnat (ne_of_lt (Nat.pow_lt_pow_right hp hlt))
  · rfl
  · exact absurd hnat.symm (ne_of_lt (Nat.pow_lt_pow_right hp hgt))

/-- Consequently, `cyclotomicPowerLocus p` is jointly injective in `(k, w) ∈ ℕ × ℕ`. -/
theorem cyclotomicPowerLocus_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun kw : ℕ × ℕ ↦ cyclotomicPowerLocus p kw.1 kw.2) := by
  rintro ⟨k₁, w₁⟩ ⟨k₂, w₂⟩ h
  rw [ArithmeticEvaluationLocus.ext_iff] at h
  obtain ⟨hk, hw⟩ := h
  simp only [cyclotomicPowerLocus_cycCoord, cyclotomicPowerLocus_antiCoord] at hk hw
  exact Prod.ext (cyclotomicCoord_injective p hk) (cyclotomicCoord_injective p hw)

end EvaluationLocus

/-!
### Continuous One-Variable Iwasawa Power-Series Specialization
-/

section OneVariableSpecialization

variable {p : ℕ} [Fact p.Prime]

/-- Continuous `ℤ_[p]`-algebra specialization homomorphism `ev_c : ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] ℤ_[p]` at any
$p$-divisible evaluation point `c ∈ pℤ_[p]`, defined via `PowerSeries.aeval` and topological
nilpotence of `pℤ_[p]`. -/
noncomputable def evalPadicSeries (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c) :
    PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p] :=
  PowerSeries.aeval (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc)

/-- Specialization at `c ∈ pℤ_[p]` sends the formal variable `X` to `c`. -/
@[scoped simp]
theorem evalPadicSeries_X (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c) :
    evalPadicSeries c hc PowerSeries.X = c :=
  PowerSeries.aeval_X (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc)

/-- Specialization at `c ∈ pℤ_[p]` fixes every constant formal power series `C a`. -/
@[scoped simp]
theorem evalPadicSeries_C (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c) (a : ℤ_[p]) :
    evalPadicSeries c hc (PowerSeries.C a) = a := by
  simp [evalPadicSeries]

/-- Specialization at `c ∈ pℤ_[p]` sends `X ^ n` to `c ^ n`. -/
@[scoped simp]
theorem evalPadicSeries_X_pow (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c) (n : ℕ) :
    evalPadicSeries c hc (PowerSeries.X ^ n) = c ^ n := by
  rw [map_pow, evalPadicSeries_X]

/-- Specialization of a monomial `a X^n ∈ ℤ_[p]⟦X⟧` at `c ∈ pℤ_[p]` equals `a * c ^ n`. -/
theorem evalPadicSeries_monomial (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c) (n : ℕ) (a : ℤ_[p]) :
    evalPadicSeries c hc (PowerSeries.monomial n a) = a * c ^ n := by
  have hmon :
      (PowerSeries.monomial n a : PowerSeries ℤ_[p]) =
        PowerSeries.C a * PowerSeries.X ^ n := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul_X_pow]
  rw [hmon, map_mul, evalPadicSeries_C, evalPadicSeries_X_pow]

/-- Specialization at `c ∈ pℤ_[p]` sends the group-like topological generator `1 + X` to `1 + c`. -/
@[scoped simp]
theorem evalPadicSeries_one_add_X (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c) :
    evalPadicSeries c hc (1 + PowerSeries.X) = 1 + c := by
  rw [map_add, map_one, evalPadicSeries_X]

/-- Specialization at `c ∈ pℤ_[p]` sends the diamond power `(1 + X) ^ n` to `(1 + c) ^ n`. -/
theorem evalPadicSeries_one_add_X_pow (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c) (n : ℕ) :
    evalPadicSeries c hc ((1 + PowerSeries.X) ^ n) = (1 + c) ^ n := by
  rw [map_pow, evalPadicSeries_one_add_X]

/-- At the cyclotomic weight-$k$ coordinate `(1 + p)^k - 1`, the diamond power `(1 + X)^e`
evaluates to `(1 + p)^{k e}`. -/
theorem evalPadicSeries_cyclotomic_one_add_X_pow (k w e : ℕ) :
    evalPadicSeries (cyclotomicPowerLocus p k w).cycCoord
        (cyclotomicPowerLocus p k w).dvd_cyc ((1 + PowerSeries.X) ^ e) =
      (1 + (p : ℤ_[p])) ^ (k * e) := by
  rw [evalPadicSeries_one_add_X_pow, cyclotomicPowerLocus_cycCoord, add_sub_cancel, ← pow_mul]

/-- On embedded polynomials `P : Polynomial ℤ_[p]`, `evalPadicSeries c hc` agrees with standard
polynomial evaluation `P.eval c`. -/
theorem evalPadicSeries_coe_polynomial (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c)
    (P : Polynomial ℤ_[p]) :
    evalPadicSeries c hc (P : PowerSeries ℤ_[p]) = P.eval c := by
  rw [PowerSeries.algHom_coe_eq_aeval, evalPadicSeries_X, Polynomial.aeval_def,
    Algebra.algebraMap_self, Polynomial.eval₂_id]

/-- Naturality of `evalPadicSeries` under polynomial substitution `Polynomial.aeval D P` for any
base ring `R` mapping to `ℤ_[p]` (for instance `R = ℤ` in local Siegel polynomial interpolation). -/
theorem evalPadicSeries_polynomial_aeval {R : Type*} [CommSemiring R] [Algebra R ℤ_[p]]
    [Algebra R (PowerSeries ℤ_[p])] [IsScalarTower R ℤ_[p] (PowerSeries ℤ_[p])]
    (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c) (D : PowerSeries ℤ_[p]) (P : Polynomial R) :
    evalPadicSeries c hc (Polynomial.aeval D P) =
      Polynomial.aeval (evalPadicSeries c hc D) P := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      IsScalarTower.algebraMap_apply R ℤ_[p] (PowerSeries ℤ_[p]),
      PowerSeries.algebraMap_eq, map_mul, evalPadicSeries_C, map_pow]

/-- Convergent $p$-adic series expansion `∑_{n ≥ 0} coeff n F * c^n` of `evalPadicSeries c hc F`. -/
theorem hasSum_evalPadicSeries (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c) (F : PowerSeries ℤ_[p]) :
    HasSum (fun n ↦ PowerSeries.coeff n F * c ^ n) (evalPadicSeries c hc F) := by
  simpa [evalPadicSeries, smul_eq_mul] using
    PowerSeries.hasSum_aeval
      (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc) F

/-- Evaluating at the augmentation coordinate `c = 0` recovers `PowerSeries.constantCoeff F`. -/
@[scoped simp]
theorem evalPadicSeries_zero_coord (hc : (p : ℤ_[p]) ∣ (0 : ℤ_[p])) (F : PowerSeries ℤ_[p]) :
    evalPadicSeries 0 hc F = PowerSeries.constantCoeff F := by
  have hdiv := PadicInt.X_sub_C_mul_divXSubC_add_C_aeval hc F
  have hconst := congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) hdiv
  simpa [evalPadicSeries, map_add, map_mul, map_sub] using hconst

/-- For every `c ∈ pℤ_[p]` and `F ∈ ℤ_[p]⟦X⟧`, the evaluation shift
`evalPadicSeries c hc F - PowerSeries.constantCoeff F` is an exact multiple of `c` in `ℤ_[p]`. -/
theorem coord_dvd_evalPadicSeries_sub_constantCoeff (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c)
    (F : PowerSeries ℤ_[p]) :
    c ∣ evalPadicSeries c hc F - PowerSeries.constantCoeff F := by
  let G : PowerSeries ℤ_[p] := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) F
  have hsplit : F = PowerSeries.X * G + PowerSeries.C (PowerSeries.constantCoeff F) :=
    PowerSeries.eq_X_mul_shift_add_const F
  refine ⟨evalPadicSeries c hc G, ?_⟩
  have heval := congrArg (evalPadicSeries c hc) hsplit
  rw [map_add, map_mul, evalPadicSeries_X, evalPadicSeries_C] at heval
  exact sub_eq_iff_eq_add.mpr heval

/-- Every specialization `evalPadicSeries c hc F` is congruent modulo `p` to the constant
coefficient `PowerSeries.constantCoeff F`. -/
theorem dvd_evalPadicSeries_sub_constantCoeff (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c)
    (F : PowerSeries ℤ_[p]) :
    (p : ℤ_[p]) ∣ evalPadicSeries c hc F - PowerSeries.constantCoeff F :=
  dvd_trans hc (coord_dvd_evalPadicSeries_sub_constantCoeff c hc F)

/-- **Iwasawa unit reflection**: a formal power series `F ∈ ℤ_[p]⟦X⟧` is invertible in the Iwasawa
algebra `(ℤ_[p]⟦X⟧)ˣ` if and only if its specialization `evalPadicSeries c hc F` at a single
$p$-divisible point `c ∈ pℤ_[p]` is a $p$-adic unit in `ℤ_[p]ˣ`. -/
theorem isUnit_evalPadicSeries_iff (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c)
    (F : PowerSeries ℤ_[p]) :
    IsUnit (evalPadicSeries c hc F) ↔ IsUnit F := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← not_iff_not,
    PadicInt.not_isUnit_iff_dvd, PadicInt.not_isUnit_iff_dvd]
  have hdiff : (p : ℤ_[p]) ∣ evalPadicSeries c hc F - PowerSeries.constantCoeff F :=
    dvd_evalPadicSeries_sub_constantCoeff c hc F
  constructor
  · intro hev
    have hneg : (p : ℤ_[p]) ∣ evalPadicSeries c hc F -
        (evalPadicSeries c hc F - PowerSeries.constantCoeff F) :=
      dvd_sub hev hdiff
    rwa [sub_sub_cancel] at hneg
  · intro hconst
    have hsum : (p : ℤ_[p]) ∣
        (evalPadicSeries c hc F - PowerSeries.constantCoeff F) + PowerSeries.constantCoeff F :=
      dvd_add hdiff hconst
    rwa [sub_add_cancel] at hsum

end OneVariableSpecialization

/-!
### Bivariate Polynomial and Power-Series Specialization
-/

section BivariateSpecialization

variable {p : ℕ} [Fact p.Prime]

/-- Bivariate specialization of a polynomial-over-power-series family
`G ∈ Polynomial (PowerSeries ℤ_[p]) = (ℤ_[p]⟦X⟧)[Y]` at an arithmetic evaluation locus
`L = (c_cyc, c_anti)`, evaluating cyclotomic power-series coefficients at `L.cycCoord` and the
anticyclotomic polynomial variable `Y` at `L.antiCoord`. -/
noncomputable def evalBivariatePolySeries (L : ArithmeticEvaluationLocus p)
    (G : Polynomial (PowerSeries ℤ_[p])) : ℤ_[p] :=
  Polynomial.eval₂ (evalPadicSeries L.cycCoord L.dvd_cyc).toRingHom L.antiCoord G

/-- Coefficientwise cyclotomic specialization `Polynomial (PowerSeries ℤ_[p]) → Polynomial ℤ_[p]`
at `c ∈ pℤ_[p]`, mapping each coefficient series via `evalPadicSeries c hc`. -/
noncomputable def mapCyclotomicPoly (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c)
    (G : Polynomial (PowerSeries ℤ_[p])) : Polynomial ℤ_[p] :=
  G.map (evalPadicSeries c hc).toRingHom

@[scoped simp]
theorem coeff_mapCyclotomicPoly (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c)
    (G : Polynomial (PowerSeries ℤ_[p])) (n : ℕ) :
    (mapCyclotomicPoly c hc G).coeff n = evalPadicSeries c hc (G.coeff n) := by
  simp [mapCyclotomicPoly]

/-- Bivariate evaluation `evalBivariatePolySeries L G` factors cleanly as first specializing the
cyclotomic power-series coefficients via `mapCyclotomicPoly` and then evaluating the resulting
polynomial in `ℤ_[p][Y]` at `L.antiCoord`. -/
theorem evalBivariatePolySeries_eq_eval_mapCyclotomicPoly (L : ArithmeticEvaluationLocus p)
    (G : Polynomial (PowerSeries ℤ_[p])) :
    evalBivariatePolySeries L G =
      (mapCyclotomicPoly L.cycCoord L.dvd_cyc G).eval L.antiCoord := by
  rw [mapCyclotomicPoly, Polynomial.eval_map, evalBivariatePolySeries]

/-- Bundled `ℤ_[p]`-algebra homomorphism version of `evalBivariatePolySeries L`. -/
noncomputable def evalBivariateAlgHom (L : ArithmeticEvaluationLocus p) :
    Polynomial (PowerSeries ℤ_[p]) →ₐ[ℤ_[p]] ℤ_[p] :=
  (Polynomial.aeval L.antiCoord).comp
    (Polynomial.mapAlgHom (evalPadicSeries L.cycCoord L.dvd_cyc))

@[scoped simp]
theorem evalBivariateAlgHom_apply (L : ArithmeticEvaluationLocus p)
    (G : Polynomial (PowerSeries ℤ_[p])) :
    evalBivariateAlgHom L G = evalBivariatePolySeries L G := by
  simp only [evalBivariateAlgHom, AlgHom.comp_apply, Polynomial.coe_mapAlgHom]
  rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    Polynomial.eval_map, evalBivariatePolySeries]
  rfl

@[scoped simp]
theorem evalBivariatePolySeries_zero (L : ArithmeticEvaluationLocus p) :
    evalBivariatePolySeries L 0 = 0 := by
  simp [evalBivariatePolySeries]

@[scoped simp]
theorem evalBivariatePolySeries_one (L : ArithmeticEvaluationLocus p) :
    evalBivariatePolySeries L 1 = 1 := by
  simp [evalBivariatePolySeries]

@[scoped simp]
theorem evalBivariatePolySeries_C (L : ArithmeticEvaluationLocus p) (F : PowerSeries ℤ_[p]) :
    evalBivariatePolySeries L (Polynomial.C F) = evalPadicSeries L.cycCoord L.dvd_cyc F := by
  simp [evalBivariatePolySeries]

@[scoped simp]
theorem evalBivariatePolySeries_X (L : ArithmeticEvaluationLocus p) :
    evalBivariatePolySeries L Polynomial.X = L.antiCoord := by
  simp [evalBivariatePolySeries]

theorem evalBivariatePolySeries_monomial (L : ArithmeticEvaluationLocus p) (n : ℕ)
    (F : PowerSeries ℤ_[p]) :
    evalBivariatePolySeries L (Polynomial.monomial n F) =
      evalPadicSeries L.cycCoord L.dvd_cyc F * L.antiCoord ^ n := by
  simp [evalBivariatePolySeries]

theorem evalBivariatePolySeries_add (L : ArithmeticEvaluationLocus p)
    (G₁ G₂ : Polynomial (PowerSeries ℤ_[p])) :
    evalBivariatePolySeries L (G₁ + G₂) =
      evalBivariatePolySeries L G₁ + evalBivariatePolySeries L G₂ := by
  rw [← evalBivariateAlgHom_apply, map_add, evalBivariateAlgHom_apply, evalBivariateAlgHom_apply]

theorem evalBivariatePolySeries_sub (L : ArithmeticEvaluationLocus p)
    (G₁ G₂ : Polynomial (PowerSeries ℤ_[p])) :
    evalBivariatePolySeries L (G₁ - G₂) =
      evalBivariatePolySeries L G₁ - evalBivariatePolySeries L G₂ := by
  rw [← evalBivariateAlgHom_apply, map_sub, evalBivariateAlgHom_apply, evalBivariateAlgHom_apply]

theorem evalBivariatePolySeries_mul (L : ArithmeticEvaluationLocus p)
    (G₁ G₂ : Polynomial (PowerSeries ℤ_[p])) :
    evalBivariatePolySeries L (G₁ * G₂) =
      evalBivariatePolySeries L G₁ * evalBivariatePolySeries L G₂ := by
  rw [← evalBivariateAlgHom_apply, map_mul, evalBivariateAlgHom_apply, evalBivariateAlgHom_apply]

theorem evalBivariatePolySeries_pow (L : ArithmeticEvaluationLocus p)
    (G : Polynomial (PowerSeries ℤ_[p])) (n : ℕ) :
    evalBivariatePolySeries L (G ^ n) = evalBivariatePolySeries L G ^ n := by
  rw [← evalBivariateAlgHom_apply, map_pow, evalBivariateAlgHom_apply]

/-- At the augmentation origin `(0, 0)`, `evalBivariatePolySeries` extracts the constant term of
the degree-`0` anticyclotomic coefficient `G.coeff 0`. -/
@[scoped simp]
theorem evalBivariatePolySeries_trivialAugmentationLocus
    (G : Polynomial (PowerSeries ℤ_[p])) :
    evalBivariatePolySeries (trivialAugmentationLocus p) G =
      PowerSeries.constantCoeff (G.coeff 0) := by
  rw [evalBivariatePolySeries_eq_eval_mapCyclotomicPoly, trivialAugmentationLocus_antiCoord,
    ← Polynomial.coeff_zero_eq_eval_zero, coeff_mapCyclotomicPoly]
  exact evalPadicSeries_zero_coord _ (G.coeff 0)

/-- Coefficientwise cyclotomic specialization `PowerSeries (PowerSeries ℤ_[p]) →ₐ[ℤ_[p]]
PowerSeries ℤ_[p]` on full bivariate formal power series. -/
noncomputable def mapCyclotomicPowerSeries (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c) :
    PowerSeries (PowerSeries ℤ_[p]) →ₐ[ℤ_[p]] PowerSeries ℤ_[p] :=
  { PowerSeries.map (evalPadicSeries c hc).toRingHom with
    commutes' r := by
      have halg :
          algebraMap ℤ_[p] (PowerSeries (PowerSeries ℤ_[p])) r =
            PowerSeries.C (PowerSeries.C r) := by
        change algebraMap ℤ_[p] (MvPowerSeries Unit (PowerSeries ℤ_[p])) r = _
        rw [MvPowerSeries.algebraMap_apply, PowerSeries.algebraMap_eq, ← PowerSeries.C_apply]
      rw [halg, PowerSeries.algebraMap_eq]
      change PowerSeries.map (evalPadicSeries c hc).toRingHom (PowerSeries.C (PowerSeries.C r)) =
        PowerSeries.C r
      rw [PowerSeries.map_C]
      exact congrArg PowerSeries.C (evalPadicSeries_C c hc r) }

@[scoped simp]
theorem coeff_mapCyclotomicPowerSeries (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c)
    (H : PowerSeries (PowerSeries ℤ_[p])) (n : ℕ) :
    PowerSeries.coeff n (mapCyclotomicPowerSeries c hc H) =
      evalPadicSeries c hc (PowerSeries.coeff n H) :=
  rfl

/-- Full bivariate Iwasawa specialization `PowerSeries (PowerSeries ℤ_[p]) →ₐ[ℤ_[p]] ℤ_[p]` at an
`ArithmeticEvaluationLocus p`, extending `evalBivariatePolySeries` from `(ℤ_[p]⟦X⟧)[Y]` to the
two-variable formal power-series algebra `(ℤ_[p]⟦X⟧)⟦Y⟧`. -/
noncomputable def evalBivariatePowerSeries (L : ArithmeticEvaluationLocus p) :
    PowerSeries (PowerSeries ℤ_[p]) →ₐ[ℤ_[p]] ℤ_[p] :=
  (evalPadicSeries L.antiCoord L.dvd_anti).comp
    (mapCyclotomicPowerSeries L.cycCoord L.dvd_cyc)

@[scoped simp]
theorem evalBivariatePowerSeries_C (L : ArithmeticEvaluationLocus p) (F : PowerSeries ℤ_[p]) :
    evalBivariatePowerSeries L (PowerSeries.C F) = evalPadicSeries L.cycCoord L.dvd_cyc F := by
  simp only [evalBivariatePowerSeries, AlgHom.comp_apply]
  have hmap :
      mapCyclotomicPowerSeries L.cycCoord L.dvd_cyc (PowerSeries.C F) =
        PowerSeries.C (evalPadicSeries L.cycCoord L.dvd_cyc F) :=
    PowerSeries.map_C (evalPadicSeries L.cycCoord L.dvd_cyc).toRingHom F
  rw [hmap, evalPadicSeries_C]

@[scoped simp]
theorem evalBivariatePowerSeries_X (L : ArithmeticEvaluationLocus p) :
    evalBivariatePowerSeries L PowerSeries.X = L.antiCoord := by
  simp only [evalBivariatePowerSeries, AlgHom.comp_apply]
  have hmap :
      mapCyclotomicPowerSeries L.cycCoord L.dvd_cyc PowerSeries.X = PowerSeries.X :=
    PowerSeries.map_X (evalPadicSeries L.cycCoord L.dvd_cyc).toRingHom
  rw [hmap, evalPadicSeries_X]

/-- On embedded bivariate polynomial-power-series `G : Polynomial (PowerSeries ℤ_[p])`,
`evalBivariatePowerSeries L` agrees identically with `evalBivariatePolySeries L G`. -/
theorem evalBivariatePowerSeries_coe_polynomial (L : ArithmeticEvaluationLocus p)
    (G : Polynomial (PowerSeries ℤ_[p])) :
    evalBivariatePowerSeries L (G : PowerSeries (PowerSeries ℤ_[p])) =
      evalBivariatePolySeries L G := by
  induction G using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.coe_add, map_add, hP, hQ, evalBivariatePolySeries_add]
  | monomial n F =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, evalBivariatePowerSeries_C,
      evalBivariatePowerSeries_X, evalBivariatePolySeries_mul, evalBivariatePolySeries_C,
      evalBivariatePolySeries_pow, evalBivariatePolySeries_X]

end BivariateSpecialization

/-!
### Exact Difference Divisibility and Kummer Lipschitz Stability
-/

section DifferenceDivisibility

variable {p : ℕ} [Fact p.Prime]

/-- Explicit Weierstrass linear-division difference formula: for any `c₁, c₂ ∈ pℤ_[p]` and any
formal power series `F ∈ ℤ_[p]⟦X⟧`, the specialized difference `ev_{c₁}(F) - ev_{c₂}(F)` equals
`(c₁ - c₂)` times `ev_{c₁}(divXSubC _ F)`. -/
theorem evalPadicSeries_sub_eq_mul_divXSubC {c₁ c₂ : ℤ_[p]}
    (hc₁ : (p : ℤ_[p]) ∣ c₁) (hc₂ : (p : ℤ_[p]) ∣ c₂) (F : PowerSeries ℤ_[p]) :
    evalPadicSeries c₁ hc₁ F - evalPadicSeries c₂ hc₂ F =
      (c₁ - c₂) *
        evalPadicSeries c₁ hc₁
          (PowerSeries.divXSubC
            (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc₂) F) := by
  have hdiv := PadicInt.X_sub_C_mul_divXSubC_add_C_aeval hc₂ F
  have heval := congrArg (evalPadicSeries c₁ hc₁) hdiv.symm
  rw [map_add, map_mul, map_sub, evalPadicSeries_X, evalPadicSeries_C, evalPadicSeries_C] at heval
  exact sub_eq_iff_eq_add.mpr heval

/-- **Exact Kummer / Lipschitz difference divisibility**: for any two $p$-divisible points
`c₁, c₂ ∈ pℤ_[p]` and every formal power series `F ∈ ℤ_[p]⟦X⟧`, the point difference `c₁ - c₂`
divides `evalPadicSeries c₁ hc₁ F - evalPadicSeries c₂ hc₂ F` in `ℤ_[p]`. -/
theorem dvd_evalPadicSeries_sub {c₁ c₂ : ℤ_[p]}
    (hc₁ : (p : ℤ_[p]) ∣ c₁) (hc₂ : (p : ℤ_[p]) ∣ c₂) (F : PowerSeries ℤ_[p]) :
    (c₁ - c₂) ∣ (evalPadicSeries c₁ hc₁ F - evalPadicSeries c₂ hc₂ F) :=
  ⟨_, evalPadicSeries_sub_eq_mul_divXSubC hc₁ hc₂ F⟩

/-- Higher Kummer congruence stability: whenever `(p : ℤ_[p]) ^ m ∣ c₁ - c₂` for $p$-divisible
points `c₁, c₂ ∈ pℤ_[p]`, every series `F ∈ ℤ_[p]⟦X⟧` satisfies
`(p : ℤ_[p]) ^ m ∣ evalPadicSeries c₁ hc₁ F - evalPadicSeries c₂ hc₂ F`. -/
theorem dvd_pow_evalPadicSeries_sub {c₁ c₂ : ℤ_[p]}
    (hc₁ : (p : ℤ_[p]) ∣ c₁) (hc₂ : (p : ℤ_[p]) ∣ c₂) {m : ℕ}
    (hm : (p : ℤ_[p]) ^ m ∣ c₁ - c₂) (F : PowerSeries ℤ_[p]) :
    (p : ℤ_[p]) ^ m ∣ evalPadicSeries c₁ hc₁ F - evalPadicSeries c₂ hc₂ F :=
  dvd_trans hm (dvd_evalPadicSeries_sub hc₁ hc₂ F)

/-- Ideal-membership formulation of Kummer congruence stability on `ℤ_[p]⟦X⟧`. -/
theorem evalPadicSeries_sub_mem_ideal {c₁ c₂ : ℤ_[p]}
    (hc₁ : (p : ℤ_[p]) ∣ c₁) (hc₂ : (p : ℤ_[p]) ∣ c₂) {I : Ideal ℤ_[p]}
    (hI : c₁ - c₂ ∈ I) (F : PowerSeries ℤ_[p]) :
    evalPadicSeries c₁ hc₁ F - evalPadicSeries c₂ hc₂ F ∈ I := by
  obtain ⟨q, hq⟩ := dvd_evalPadicSeries_sub hc₁ hc₂ F
  rw [hq]
  exact I.mul_mem_right q hI

/-- Non-archimedean $1$-Lipschitz bound: for every `F ∈ ℤ_[p]⟦X⟧` and `c₁, c₂ ∈ pℤ_[p]`,
`‖ev_{c₁}(F) - ev_{c₂}(F)‖ ≤ ‖c₁ - c₂‖`. -/
theorem norm_evalPadicSeries_sub_le {c₁ c₂ : ℤ_[p]}
    (hc₁ : (p : ℤ_[p]) ∣ c₁) (hc₂ : (p : ℤ_[p]) ∣ c₂) (F : PowerSeries ℤ_[p]) :
    ‖evalPadicSeries c₁ hc₁ F - evalPadicSeries c₂ hc₂ F‖ ≤ ‖c₁ - c₂‖ := by
  obtain ⟨q, hq⟩ := dvd_evalPadicSeries_sub hc₁ hc₂ F
  rw [hq, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one q)

private lemma sub_dvd_poly_eval_sub {R : Type*} [CommRing R] (P : Polynomial R) (x y : R) :
    (x - y) ∣ (P.eval x - P.eval y) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [Polynomial.eval_add, Polynomial.eval_add, add_sub_add_comm]
    exact dvd_add h₁ h₂
  | monomial n a =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow x y n) a

/-- Along a fixed cyclotomic coordinate `L₁.cycCoord = L₂.cycCoord`, the anticyclotomic coordinate
difference `L₁.antiCoord - L₂.antiCoord` divides the bivariate specialization difference. -/
theorem dvd_evalBivariatePolySeries_sub_of_cycCoord_eq {L₁ L₂ : ArithmeticEvaluationLocus p}
    (hcyc : L₁.cycCoord = L₂.cycCoord) (G : Polynomial (PowerSeries ℤ_[p])) :
    (L₁.antiCoord - L₂.antiCoord) ∣
      (evalBivariatePolySeries L₁ G - evalBivariatePolySeries L₂ G) := by
  have hmap :
      mapCyclotomicPoly L₁.cycCoord L₁.dvd_cyc G =
        mapCyclotomicPoly L₂.cycCoord L₂.dvd_cyc G := by
    cases L₁
    cases L₂
    cases hcyc
    rfl
  rw [evalBivariatePolySeries_eq_eval_mapCyclotomicPoly,
    evalBivariatePolySeries_eq_eval_mapCyclotomicPoly, hmap]
  exact sub_dvd_poly_eval_sub _ L₁.antiCoord L₂.antiCoord

/-- Along a fixed anticyclotomic coordinate `L₁.antiCoord = L₂.antiCoord`, the cyclotomic
coordinate difference `L₁.cycCoord - L₂.cycCoord` divides the bivariate specialization
difference. -/
theorem dvd_evalBivariatePolySeries_sub_of_antiCoord_eq {L₁ L₂ : ArithmeticEvaluationLocus p}
    (hanti : L₁.antiCoord = L₂.antiCoord) (G : Polynomial (PowerSeries ℤ_[p])) :
    (L₁.cycCoord - L₂.cycCoord) ∣
      (evalBivariatePolySeries L₁ G - evalBivariatePolySeries L₂ G) := by
  induction G using Polynomial.induction_on' with
  | add G₁ G₂ h₁ h₂ =>
    rw [evalBivariatePolySeries_add, evalBivariatePolySeries_add, add_sub_add_comm]
    exact dvd_add h₁ h₂
  | monomial n F =>
    rw [evalBivariatePolySeries_monomial, evalBivariatePolySeries_monomial, hanti, ← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_evalPadicSeries_sub L₁.dvd_cyc L₂.dvd_cyc F) _

/-- **Bivariate Kummer congruence**: if `d ∈ ℤ_[p]` divides both `L₁.cycCoord - L₂.cycCoord` and
`L₁.antiCoord - L₂.antiCoord`, then `d` divides
`evalBivariatePolySeries L₁ G - evalBivariatePolySeries L₂ G` for every bivariate family `G`. -/
theorem dvd_evalBivariatePolySeries_sub_of_dvd {L₁ L₂ : ArithmeticEvaluationLocus p} {d : ℤ_[p]}
    (hcyc : d ∣ L₁.cycCoord - L₂.cycCoord) (hanti : d ∣ L₁.antiCoord - L₂.antiCoord)
    (G : Polynomial (PowerSeries ℤ_[p])) :
    d ∣ evalBivariatePolySeries L₁ G - evalBivariatePolySeries L₂ G := by
  let M : ArithmeticEvaluationLocus p :=
    { cycCoord := L₁.cycCoord
      antiCoord := L₂.antiCoord
      dvd_cyc := L₁.dvd_cyc
      dvd_anti := L₂.dvd_anti }
  have htel :
      evalBivariatePolySeries L₁ G - evalBivariatePolySeries L₂ G =
        (evalBivariatePolySeries L₁ G - evalBivariatePolySeries M G) +
          (evalBivariatePolySeries M G - evalBivariatePolySeries L₂ G) := by
    ring
  rw [htel]
  have hd₁ : d ∣ evalBivariatePolySeries L₁ G - evalBivariatePolySeries M G :=
    dvd_trans hanti (dvd_evalBivariatePolySeries_sub_of_cycCoord_eq (L₁ := L₁) (L₂ := M) rfl G)
  have hd₂ : d ∣ evalBivariatePolySeries M G - evalBivariatePolySeries L₂ G :=
    dvd_trans hcyc (dvd_evalBivariatePolySeries_sub_of_antiCoord_eq (L₁ := M) (L₂ := L₂) rfl G)
  exact dvd_add hd₁ hd₂

/-- Ultrametric max-norm $1$-Lipschitz bound on bivariate evaluation loci:
`‖ev_{L₁}(G) - ev_{L₂}(G)‖ ≤ max ‖L₁.cycCoord - L₂.cycCoord‖ ‖L₁.antiCoord - L₂.antiCoord‖`. -/
theorem norm_evalBivariatePolySeries_sub_le (L₁ L₂ : ArithmeticEvaluationLocus p)
    (G : Polynomial (PowerSeries ℤ_[p])) :
    ‖evalBivariatePolySeries L₁ G - evalBivariatePolySeries L₂ G‖ ≤
      max ‖L₁.cycCoord - L₂.cycCoord‖ ‖L₁.antiCoord - L₂.antiCoord‖ := by
  let M : ArithmeticEvaluationLocus p :=
    { cycCoord := L₁.cycCoord
      antiCoord := L₂.antiCoord
      dvd_cyc := L₁.dvd_cyc
      dvd_anti := L₂.dvd_anti }
  have htel :
      evalBivariatePolySeries L₁ G - evalBivariatePolySeries L₂ G =
        (evalBivariatePolySeries L₁ G - evalBivariatePolySeries M G) +
          (evalBivariatePolySeries M G - evalBivariatePolySeries L₂ G) := by
    ring
  obtain ⟨q₁, hq₁⟩ := dvd_evalBivariatePolySeries_sub_of_cycCoord_eq (L₁ := L₁) (L₂ := M) rfl G
  obtain ⟨q₂, hq₂⟩ := dvd_evalBivariatePolySeries_sub_of_antiCoord_eq (L₁ := M) (L₂ := L₂) rfl G
  have hb₁ : ‖evalBivariatePolySeries L₁ G - evalBivariatePolySeries M G‖ ≤
      ‖L₁.antiCoord - L₂.antiCoord‖ := by
    rw [hq₁, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one q₁)
  have hb₂ : ‖evalBivariatePolySeries M G - evalBivariatePolySeries L₂ G‖ ≤
      ‖L₁.cycCoord - L₂.cycCoord‖ := by
    rw [hq₂, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one q₂)
  rw [htel]
  refine (PadicInt.nonarchimedean _ _).trans ?_
  rw [max_comm]
  exact max_le_max hb₂ hb₁

end DifferenceDivisibility

/-!
### Iterated Weierstrass Root Division and One-Variable Zariski Density Uniqueness
-/

section ZariskiRigidity

variable {p : ℕ} [Fact p.Prime]

/-- Linear Weierstrass factor criterion in terms of `evalPadicSeries`: for `c ∈ pℤ_[p]`,
`(X - C c) ∣ F` in `ℤ_[p]⟦X⟧` if and only if `evalPadicSeries c hc F = 0`. -/
theorem X_sub_C_dvd_iff_evalPadicSeries_eq_zero (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c)
    (F : PowerSeries ℤ_[p]) :
    (PowerSeries.X - PowerSeries.C c) ∣ F ↔ evalPadicSeries c hc F = 0 :=
  PadicInt.X_sub_C_dvd_iff_aeval_eq_zero hc F

/-- Finite-range iterated Weierstrass root division: if `c : ℕ → ℤ_[p]` has pairwise distinct
$p$-divisible values on `Finset.range N` at which `F ∈ ℤ_[p]⟦X⟧` vanishes, then `F` is divisible by
`∏ i ∈ Finset.range N, (X - C (c i))`. -/
theorem exists_prod_linear_dvd_of_zeros_range {N : ℕ} {c : ℕ → ℤ_[p]}
    (hc : ∀ i < N, (p : ℤ_[p]) ∣ c i)
    (hinj : Set.InjOn c {i : ℕ | i < N})
    {F : PowerSeries ℤ_[p]}
    (hF : ∀ i (hi : i < N), evalPadicSeries (c i) (hc i hi) F = 0) :
    ∃ Q : PowerSeries ℤ_[p],
      F = Q * ∏ i ∈ Finset.range N, (PowerSeries.X - PowerSeries.C (c i)) := by
  induction N with
  | zero =>
    refine ⟨F, ?_⟩
    rw [Finset.range_zero, Finset.prod_empty, mul_one]
  | succ N ih =>
    have hc' : ∀ i < N, (p : ℤ_[p]) ∣ c i := fun i hi ↦ hc i (Nat.lt_succ_of_lt hi)
    have hinj' : Set.InjOn c {i : ℕ | i < N} :=
      hinj.mono fun i hi ↦ Nat.lt_succ_of_lt hi
    have hF' : ∀ i (hi : i < N), evalPadicSeries (c i) (hc' i hi) F = 0 :=
      fun i hi ↦ hF i (Nat.lt_succ_of_lt hi)
    obtain ⟨Q, hQ⟩ := ih hc' hinj' hF'
    have hcN : (p : ℤ_[p]) ∣ c N := hc N (Nat.lt_succ_self N)
    have hFN : evalPadicSeries (c N) hcN F = 0 := hF N (Nat.lt_succ_self N)
    have heval_prod :
        evalPadicSeries (c N) hcN
            (∏ i ∈ Finset.range N, (PowerSeries.X - PowerSeries.C (c i))) =
          ∏ i ∈ Finset.range N, (c N - c i) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_sub, evalPadicSeries_X, evalPadicSeries_C]
    have hprod_ne : (∏ i ∈ Finset.range N, (c N - c i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      rw [Finset.mem_range] at hi
      apply sub_ne_zero.mpr
      intro heq
      have hidx : N = i := hinj (Nat.lt_succ_self N) (Nat.lt_succ_of_lt hi) heq
      omega
    have hQ_zero : evalPadicSeries (c N) hcN Q = 0 := by
      have hmul :
          evalPadicSeries (c N) hcN Q * (∏ i ∈ Finset.range N, (c N - c i)) = 0 := by
        rw [← heval_prod, ← map_mul, ← hQ, hFN]
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact h0
      · exact absurd h0 hprod_ne
    obtain ⟨Q', hQ'⟩ := (X_sub_C_dvd_iff_evalPadicSeries_eq_zero (c N) hcN Q).mpr hQ_zero
    refine ⟨Q', ?_⟩
    rw [Finset.prod_range_succ, hQ, hQ']
    ring

/-- **Iterated Weierstrass root division**: for an injective sequence `c : ℕ → ℤ_[p]` with
`p ∣ c n` for every `n`, if `evalPadicSeries (c n) (hc n) F = 0` for all `n : ℕ`, then for every
truncation length `N : ℕ` there exists `Q ∈ ℤ_[p]⟦X⟧` such that
`F = Q * ∏ i ∈ Finset.range N, (X - C (c i))`. -/
theorem exists_prod_linear_dvd_of_zeros {c : ℕ → ℤ_[p]}
    (hc : ∀ n, (p : ℤ_[p]) ∣ c n) (hinj : Function.Injective c)
    {F : PowerSeries ℤ_[p]} (hF : ∀ n, evalPadicSeries (c n) (hc n) F = 0)
    (N : ℕ) :
    ∃ Q : PowerSeries ℤ_[p],
      F = Q * ∏ i ∈ Finset.range N, (PowerSeries.X - PowerSeries.C (c i)) :=
  exists_prod_linear_dvd_of_zeros_range
    (fun i _ ↦ hc i)
    hinj.injOn
    (fun i _ ↦ hF i)

/-- **`(p, X)^N` coefficient filtration estimate**: for any sequence `c : ℕ → ℤ_[p]` with
`p ∣ c i` for `i < N`, any quotient series `Q ∈ ℤ_[p]⟦X⟧`, and any degree `d ≤ N`, the prime power
`(p : ℤ_[p]) ^ (N - d)` divides the degree-`d` coefficient of
`Q * ∏ i ∈ Finset.range N, (X - C (c i))`. -/
theorem pow_p_dvd_coeff_mul_prod_linear {N : ℕ} {c : ℕ → ℤ_[p]}
    (hc : ∀ i < N, (p : ℤ_[p]) ∣ c i) (Q : PowerSeries ℤ_[p]) {d : ℕ} (hd : d ≤ N) :
    (p : ℤ_[p]) ^ (N - d) ∣
      PowerSeries.coeff d (Q * ∏ i ∈ Finset.range N, (PowerSeries.X - PowerSeries.C (c i))) := by
  induction N generalizing d with
  | zero =>
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0
    simp
  | succ N ih =>
    let G : PowerSeries ℤ_[p] :=
      Q * ∏ i ∈ Finset.range N, (PowerSeries.X - PowerSeries.C (c i))
    have hG_eq :
        Q * ∏ i ∈ Finset.range (N + 1), (PowerSeries.X - PowerSeries.C (c i)) =
          G * (PowerSeries.X - PowerSeries.C (c N)) := by
      rw [Finset.prod_range_succ, ← mul_assoc]
    rw [hG_eq]
    have hc' : ∀ i < N, (p : ℤ_[p]) ∣ c i := fun i hi ↦ hc i (Nat.lt_succ_of_lt hi)
    have hcN : (p : ℤ_[p]) ∣ c N := hc N (Nat.lt_succ_self N)
    cases d with
    | zero =>
      rw [Nat.sub_zero, mul_sub, map_sub, PowerSeries.coeff_zero_mul_X,
        PowerSeries.coeff_mul_C, zero_sub, dvd_neg, pow_succ]
      exact mul_dvd_mul (ih hc' (Nat.zero_le N)) hcN
    | succ d' =>
      have hd' : d' ≤ N := Nat.le_of_succ_le_succ hd
      rw [Nat.succ_sub_succ, mul_sub, map_sub, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mul_C]
      have hterm1 : (p : ℤ_[p]) ^ (N - d') ∣ PowerSeries.coeff d' G := ih hc' hd'
      have hterm2 : (p : ℤ_[p]) ^ (N - d') ∣ PowerSeries.coeff (d' + 1) G * c N := by
        rcases Nat.eq_or_lt_of_le hd' with rfl | hlt
        · rw [Nat.sub_self, pow_zero]
          exact one_dvd _
        · have hsucc_le : d' + 1 ≤ N := hlt
          have hexp : N - d' = N - (d' + 1) + 1 := by
            omega
          rw [hexp, pow_succ]
          exact mul_dvd_mul (ih hc' hsucc_le) hcN
      exact dvd_sub hterm1 hterm2

/-- **Quantitative finite-locus coefficient precision**: if `F ∈ ℤ_[p]⟦X⟧` vanishes at `N`
distinct $p$-divisible points `c 0, …, c (N - 1) ∈ pℤ_[p]`, then every coefficient of degree
`d ≤ N` satisfies `(p : ℤ_[p]) ^ (N - d) ∣ coeff d F`. -/
theorem pow_p_dvd_coeff_of_zeros_range {N : ℕ} {c : ℕ → ℤ_[p]}
    (hc : ∀ i < N, (p : ℤ_[p]) ∣ c i)
    (hinj : Set.InjOn c {i : ℕ | i < N})
    {F : PowerSeries ℤ_[p]}
    (hF : ∀ i (hi : i < N), evalPadicSeries (c i) (hc i hi) F = 0)
    {d : ℕ} (hd : d ≤ N) :
    (p : ℤ_[p]) ^ (N - d) ∣ PowerSeries.coeff d F := by
  obtain ⟨Q, hQ⟩ := exists_prod_linear_dvd_of_zeros_range hc hinj hF
  rw [hQ]
  exact pow_p_dvd_coeff_mul_prod_linear hc Q hd

private lemma eq_zero_of_forall_pow_p_dvd {a : ℤ_[p]}
    (ha : ∀ m : ℕ, (p : ℤ_[p]) ^ m ∣ a) : a = 0 := by
  by_contra hne
  obtain ⟨b, hb⟩ := ha (a.valuation + 1)
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, mul_zero] at hb
    exact hne hb
  have hval := congrArg PadicInt.valuation hb
  rw [PadicInt.valuation_p_pow_mul (a.valuation + 1) b hb_ne] at hval
  omega

/-- **Zariski density vanishing theorem**: if `c : ℕ → ℤ_[p]` is an injective sequence of
$p$-divisible points and `F ∈ ℤ_[p]⟦X⟧` vanishes under `evalPadicSeries (c n) (hc n)` for every
`n : ℕ`, then `F = 0` identically in `ℤ_[p]⟦X⟧`. -/
theorem eq_zero_of_infinite_padic_zeros {c : ℕ → ℤ_[p]}
    (hc : ∀ n, (p : ℤ_[p]) ∣ c n) (hinj : Function.Injective c)
    {F : PowerSeries ℤ_[p]} (hF : ∀ n, evalPadicSeries (c n) (hc n) F = 0) :
    F = 0 := by
  apply PowerSeries.ext
  intro d
  rw [map_zero]
  apply eq_zero_of_forall_pow_p_dvd
  intro m
  obtain ⟨Q, hQ⟩ := exists_prod_linear_dvd_of_zeros hc hinj hF (d + m)
  have hdvd := pow_p_dvd_coeff_mul_prod_linear (N := d + m) (fun i _ ↦ hc i) Q
    (Nat.le_add_right d m)
  rwa [Nat.add_sub_cancel_left, ← hQ] at hdvd

/-- **Zariski density uniqueness theorem**: any two Iwasawa formal power series
`F₁, F₂ ∈ ℤ_[p]⟦X⟧` whose specializations agree on an infinite injective sequence of $p$-divisible
points `c : ℕ → ℤ_[p]` are identically equal (`F₁ = F₂`). -/
theorem eq_of_eq_on_infinite_padic_loci {c : ℕ → ℤ_[p]}
    (hc : ∀ n, (p : ℤ_[p]) ∣ c n) (hinj : Function.Injective c)
    {F₁ F₂ : PowerSeries ℤ_[p]}
    (hF : ∀ n, evalPadicSeries (c n) (hc n) F₁ = evalPadicSeries (c n) (hc n) F₂) :
    F₁ = F₂ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_infinite_padic_zeros hc hinj fun n ↦ ?_
  rw [map_sub, hF n, sub_self]

/-- **Classical tail-weight Zariski uniqueness**: if `F₁, F₂ ∈ ℤ_[p]⟦X⟧` have equal specializations
at `(1 + p)^k - 1` for all classical integer weights `k ≥ k₀` above an arbitrary threshold `k₀ : ℕ`,
then `F₁ = F₂` identically in `ℤ_[p]⟦X⟧`. -/
theorem eq_of_eq_on_tail_cyclotomic_weights (k₀ : ℕ) {F₁ F₂ : PowerSeries ℤ_[p]}
    (hF : ∀ k ≥ k₀,
      evalPadicSeries ((1 + (p : ℤ_[p])) ^ k - 1) (dvd_one_add_p_pow_sub_one p k) F₁ =
        evalPadicSeries ((1 + (p : ℤ_[p])) ^ k - 1) (dvd_one_add_p_pow_sub_one p k) F₂) :
    F₁ = F₂ := by
  let c : ℕ → ℤ_[p] := fun n ↦ (1 + (p : ℤ_[p])) ^ (k₀ + n) - 1
  have hc : ∀ n, (p : ℤ_[p]) ∣ c n := fun n ↦ dvd_one_add_p_pow_sub_one p (k₀ + n)
  have hinj : Function.Injective c := by
    intro n₁ n₂ h
    have hsum : k₀ + n₁ = k₀ + n₂ := cyclotomicCoord_injective p h
    omega
  exact eq_of_eq_on_infinite_padic_loci hc hinj fun n ↦ hF (k₀ + n) (Nat.le_add_right k₀ n)

end ZariskiRigidity

/-!
### Bivariate Grid Zariski Uniqueness and Finite-Locus Non-Uniqueness Sharpness
-/

section BivariateGridAndSharpness

variable {p : ℕ} [Fact p.Prime]

private lemma mapCyclotomicPoly_congr_coord {c₁ c₂ : ℤ_[p]}
    (hc₁ : (p : ℤ_[p]) ∣ c₁) (hc₂ : (p : ℤ_[p]) ∣ c₂) (h : c₁ = c₂)
    (G : Polynomial (PowerSeries ℤ_[p])) :
    mapCyclotomicPoly c₁ hc₁ G = mapCyclotomicPoly c₂ hc₂ G := by
  subst h
  rfl

private lemma mapCyclotomicPowerSeries_congr_coord {c₁ c₂ : ℤ_[p]}
    (hc₁ : (p : ℤ_[p]) ∣ c₁) (hc₂ : (p : ℤ_[p]) ∣ c₂) (h : c₁ = c₂)
    (H : PowerSeries (PowerSeries ℤ_[p])) :
    mapCyclotomicPowerSeries c₁ hc₁ H = mapCyclotomicPowerSeries c₂ hc₂ H := by
  subst h
  rfl

/-- **Bivariate Zariski vanishing on `ArithmeticEvaluationLocus` grids**: let
`L : ℕ → ℕ → ArithmeticEvaluationLocus p` be an infinite grid whose row cyclotomic coordinates
`(L i j).cycCoord = (L i 0).cycCoord` form an injective sequence in `i` and whose anticyclotomic
coordinates `j ↦ (L i j).antiCoord` are injective in `j` along each row `i`. Any bivariate family
`G ∈ (ℤ_[p]⟦X⟧)[Y]` vanishing at every grid point `L i j` is identically `0`. -/
theorem eq_zero_bivariate_of_infinite_grid {L : ℕ → ℕ → ArithmeticEvaluationLocus p}
    (hrow : ∀ i j, (L i j).cycCoord = (L i 0).cycCoord)
    (hcyc_inj : Function.Injective (fun i ↦ (L i 0).cycCoord))
    (hanti_inj : ∀ i, Function.Injective (fun j ↦ (L i j).antiCoord))
    {G : Polynomial (PowerSeries ℤ_[p])}
    (hG : ∀ i j, evalBivariatePolySeries (L i j) G = 0) :
    G = 0 := by
  have hpoly_zero : ∀ i, mapCyclotomicPoly (L i 0).cycCoord (L i 0).dvd_cyc G = 0 := by
    intro i
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hrange_inf : (Set.range (fun j ↦ (L i j).antiCoord)).Infinite :=
      Set.infinite_range_of_injective (hanti_inj i)
    refine hrange_inf.mono ?_
    rintro _ ⟨j, rfl⟩
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    have hmap_eq :=
      mapCyclotomicPoly_congr_coord (L i 0).dvd_cyc (L i j).dvd_cyc (hrow i j).symm G
    rw [hmap_eq, ← evalBivariatePolySeries_eq_eval_mapCyclotomicPoly]
    exact hG i j
  apply (fun h ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ h))
  intro r
  rw [Polynomial.coeff_zero]
  refine eq_zero_of_infinite_padic_zeros (fun i ↦ (L i 0).dvd_cyc) hcyc_inj fun i ↦ ?_
  rw [← coeff_mapCyclotomicPoly, hpoly_zero i, Polynomial.coeff_zero]

/-- **Bivariate Zariski uniqueness on `ArithmeticEvaluationLocus` grids**: two bivariate families
`G₁, G₂ ∈ (ℤ_[p]⟦X⟧)[Y]` agreeing under `evalBivariatePolySeries` across an infinite product grid
`L : ℕ → ℕ → ArithmeticEvaluationLocus p` are identically equal (`G₁ = G₂`). -/
theorem eq_bivariate_of_eq_on_infinite_grid {L : ℕ → ℕ → ArithmeticEvaluationLocus p}
    (hrow : ∀ i j, (L i j).cycCoord = (L i 0).cycCoord)
    (hcyc_inj : Function.Injective (fun i ↦ (L i 0).cycCoord))
    (hanti_inj : ∀ i, Function.Injective (fun j ↦ (L i j).antiCoord))
    {G₁ G₂ : Polynomial (PowerSeries ℤ_[p])}
    (hG : ∀ i j, evalBivariatePolySeries (L i j) G₁ = evalBivariatePolySeries (L i j) G₂) :
    G₁ = G₂ := by
  rw [← sub_eq_zero]
  refine eq_zero_bivariate_of_infinite_grid hrow hcyc_inj hanti_inj fun i j ↦ ?_
  rw [evalBivariatePolySeries_sub, hG i j, sub_self]

/-- **Canonical bivariate classical-weight tail uniqueness**: if `G₁, G₂ ∈ (ℤ_[p]⟦X⟧)[Y]` agree on
`cyclotomicPowerLocus p k w` for all cyclotomic weights `k ≥ k₀` and all anticyclotomic weights
`w ≥ w₀`, then `G₁ = G₂` identically in `(ℤ_[p]⟦X⟧)[Y]`. -/
theorem eq_bivariate_of_cyclotomicPowerLocus_tail (k₀ w₀ : ℕ)
    {G₁ G₂ : Polynomial (PowerSeries ℤ_[p])}
    (hG : ∀ k ≥ k₀, ∀ w ≥ w₀,
      evalBivariatePolySeries (cyclotomicPowerLocus p k w) G₁ =
        evalBivariatePolySeries (cyclotomicPowerLocus p k w) G₂) :
    G₁ = G₂ := by
  let L : ℕ → ℕ → ArithmeticEvaluationLocus p :=
    fun i j ↦ cyclotomicPowerLocus p (k₀ + i) (w₀ + j)
  have hrow : ∀ i j, (L i j).cycCoord = (L i 0).cycCoord := fun _ _ ↦ rfl
  have hcyc_inj : Function.Injective (fun i ↦ (L i 0).cycCoord) := by
    intro i₁ i₂ h
    have hsum : k₀ + i₁ = k₀ + i₂ := cyclotomicCoord_injective p h
    omega
  have hanti_inj : ∀ i, Function.Injective (fun j ↦ (L i j).antiCoord) := by
    intro _ j₁ j₂ h
    have hsum : w₀ + j₁ = w₀ + j₂ := cyclotomicCoord_injective p h
    omega
  exact eq_bivariate_of_eq_on_infinite_grid hrow hcyc_inj hanti_inj fun i j ↦
    hG (k₀ + i) (Nat.le_add_right k₀ i) (w₀ + j) (Nat.le_add_right w₀ j)

/-- **Two-variable formal power-series Zariski vanishing**: on the full two-variable Iwasawa
algebra `PowerSeries (PowerSeries ℤ_[p]) = (ℤ_[p]⟦X⟧)⟦Y⟧`, vanishing under
`evalBivariatePowerSeries` across an infinite grid `L : ℕ → ℕ → ArithmeticEvaluationLocus p`
forces `H = 0`. -/
theorem eq_zero_bivariatePowerSeries_of_grid {L : ℕ → ℕ → ArithmeticEvaluationLocus p}
    (hrow : ∀ i j, (L i j).cycCoord = (L i 0).cycCoord)
    (hcyc_inj : Function.Injective (fun i ↦ (L i 0).cycCoord))
    (hanti_inj : ∀ i, Function.Injective (fun j ↦ (L i j).antiCoord))
    {H : PowerSeries (PowerSeries ℤ_[p])}
    (hH : ∀ i j, evalBivariatePowerSeries (L i j) H = 0) :
    H = 0 := by
  have hrow_series : ∀ i, mapCyclotomicPowerSeries (L i 0).cycCoord (L i 0).dvd_cyc H = 0 := by
    intro i
    refine eq_zero_of_infinite_padic_zeros (fun j ↦ (L i j).dvd_anti) (hanti_inj i) fun j ↦ ?_
    have hmap_eq :=
      mapCyclotomicPowerSeries_congr_coord (L i 0).dvd_cyc (L i j).dvd_cyc (hrow i j).symm H
    rw [hmap_eq]
    exact hH i j
  apply PowerSeries.ext
  intro r
  rw [map_zero]
  refine eq_zero_of_infinite_padic_zeros (fun i ↦ (L i 0).dvd_cyc) hcyc_inj fun i ↦ ?_
  rw [← coeff_mapCyclotomicPowerSeries, hrow_series i, map_zero]

/-- **Two-variable formal power-series Zariski uniqueness**: any two bivariate formal power series
`H₁, H₂ ∈ (ℤ_[p]⟦X⟧)⟦Y⟧` agreeing under `evalBivariatePowerSeries` on an infinite grid of
`ArithmeticEvaluationLocus p` are identically equal (`H₁ = H₂`). -/
theorem eq_bivariatePowerSeries_of_eq_on_grid {L : ℕ → ℕ → ArithmeticEvaluationLocus p}
    (hrow : ∀ i j, (L i j).cycCoord = (L i 0).cycCoord)
    (hcyc_inj : Function.Injective (fun i ↦ (L i 0).cycCoord))
    (hanti_inj : ∀ i, Function.Injective (fun j ↦ (L i j).antiCoord))
    {H₁ H₂ : PowerSeries (PowerSeries ℤ_[p])}
    (hH : ∀ i j, evalBivariatePowerSeries (L i j) H₁ = evalBivariatePowerSeries (L i j) H₂) :
    H₁ = H₂ := by
  rw [← sub_eq_zero]
  refine eq_zero_bivariatePowerSeries_of_grid hrow hcyc_inj hanti_inj fun i j ↦ ?_
  rw [map_sub, hH i j, sub_self]

private lemma coeff_prod_finset_X_sub_C_eq_zero_and_one (S : Finset ℤ_[p]) :
    (∀ d > S.card,
        PowerSeries.coeff d (∏ c ∈ S, (PowerSeries.X - PowerSeries.C c)) = 0) ∧
      PowerSeries.coeff S.card (∏ c ∈ S, (PowerSeries.X - PowerSeries.C c)) = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Finset.prod_empty]
    refine ⟨fun d hd ↦ ?_, PowerSeries.coeff_zero_one⟩
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.ne_of_gt hd)]
  | @insert a s ha ih =>
    rcases ih with ⟨hgt, htop⟩
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, mul_comm]
    let P : PowerSeries ℤ_[p] := ∏ c ∈ s, (PowerSeries.X - PowerSeries.C c)
    change (∀ d > s.card + 1,
        PowerSeries.coeff d (P * (PowerSeries.X - PowerSeries.C a)) = 0) ∧
      PowerSeries.coeff (s.card + 1) (P * (PowerSeries.X - PowerSeries.C a)) = 1
    refine ⟨fun d hd ↦ ?_, ?_⟩
    · cases d with
      | zero => omega
      | succ d' =>
        have hd' : d' > s.card := by
          omega
        have hd'1 : d' + 1 > s.card := by
          omega
        rw [mul_sub, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
          hgt d' hd', hgt (d' + 1) hd'1, zero_mul, sub_zero]
    · rw [mul_sub, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
        htop, hgt (s.card + 1) (Nat.lt_succ_self s.card), zero_mul, sub_zero]

/-- For every finite set `S : Finset ℤ_[p]`, the monic linear-factor product
`∏ c ∈ S, (X - C c) ∈ ℤ_[p]⟦X⟧` has leading degree-`S.card` coefficient equal to `1`, hence is
strictly nonzero in `ℤ_[p]⟦X⟧`. -/
theorem prod_finset_X_sub_C_ne_zero (S : Finset ℤ_[p]) :
    (∏ c ∈ S, (PowerSeries.X - PowerSeries.C c) : PowerSeries ℤ_[p]) ≠ 0 := by
  intro hzero
  have h1 : PowerSeries.coeff S.card (∏ c ∈ S, (PowerSeries.X - PowerSeries.C c)) = 1 :=
    (coeff_prod_finset_X_sub_C_eq_zero_and_one S).2
  rw [hzero, map_zero] at h1
  exact zero_ne_one h1

/-- **Finite-set non-uniqueness sharpness**: Zariski density uniqueness genuinely requires
infinitely many distinct evaluation points. For every finite set `S : Finset ℤ_[p]` of
$p$-divisible points, there exists a nonzero series `F ∈ ℤ_[p]⟦X⟧` vanishing at every `c ∈ S`. -/
theorem exists_nonzero_vanishing_on_finset (S : Finset ℤ_[p])
    (hS : ∀ c ∈ S, (p : ℤ_[p]) ∣ c) :
    ∃ F : PowerSeries ℤ_[p], F ≠ 0 ∧
      ∀ c (hc : c ∈ S), evalPadicSeries c (hS c hc) F = 0 := by
  refine ⟨∏ x ∈ S, (PowerSeries.X - PowerSeries.C x), prod_finset_X_sub_C_ne_zero S, ?_⟩
  intro c hc
  rw [map_prod]
  refine Finset.prod_eq_zero hc ?_
  rw [map_sub, evalPadicSeries_X, evalPadicSeries_C, sub_self]

private lemma coeff_prod_range_X_sub_C_eq_zero_and_one (N : ℕ) (c : ℕ → ℤ_[p]) :
    (∀ d > N,
        PowerSeries.coeff d (∏ i ∈ Finset.range N, (PowerSeries.X - PowerSeries.C (c i))) = 0) ∧
      PowerSeries.coeff N (∏ i ∈ Finset.range N, (PowerSeries.X - PowerSeries.C (c i))) = 1 := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty]
    refine ⟨fun d hd ↦ ?_, PowerSeries.coeff_zero_one⟩
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.ne_of_gt hd)]
  | succ N ih =>
    rcases ih with ⟨hgt, htop⟩
    rw [Finset.prod_range_succ]
    let P : PowerSeries ℤ_[p] := ∏ i ∈ Finset.range N, (PowerSeries.X - PowerSeries.C (c i))
    change (∀ d > N + 1,
        PowerSeries.coeff d (P * (PowerSeries.X - PowerSeries.C (c N))) = 0) ∧
      PowerSeries.coeff (N + 1) (P * (PowerSeries.X - PowerSeries.C (c N))) = 1
    refine ⟨fun d hd ↦ ?_, ?_⟩
    · cases d with
      | zero => omega
      | succ d' =>
        have hd' : d' > N := by
          omega
        have hd'1 : d' + 1 > N := by
          omega
        rw [mul_sub, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
          hgt d' hd', hgt (d' + 1) hd'1, zero_mul, sub_zero]
    · rw [mul_sub, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
        htop, hgt (N + 1) (Nat.lt_succ_self N), zero_mul, sub_zero]

/-- Indexed `Finset.range N` formulation of finite-locus non-uniqueness sharpness: for any `N : ℕ`
and points `c 0, …, c (N - 1) ∈ pℤ_[p]`, the monic product
`∏ i ∈ Finset.range N, (X - C (c i)) ∈ ℤ_[p]⟦X⟧` is nonzero yet vanishes at each `c i`. -/
theorem prod_range_X_sub_C_ne_zero_and_vanishes (N : ℕ) (c : ℕ → ℤ_[p])
    (hc : ∀ i < N, (p : ℤ_[p]) ∣ c i) :
    (∏ i ∈ Finset.range N, (PowerSeries.X - PowerSeries.C (c i)) : PowerSeries ℤ_[p]) ≠ 0 ∧
      ∀ i (hi : i < N),
        evalPadicSeries (c i) (hc i hi)
          (∏ j ∈ Finset.range N, (PowerSeries.X - PowerSeries.C (c j))) = 0 := by
  refine ⟨?_, ?_⟩
  · intro hzero
    have h1 :
        PowerSeries.coeff N
          (∏ i ∈ Finset.range N, (PowerSeries.X - PowerSeries.C (c i))) = 1 :=
      (coeff_prod_range_X_sub_C_eq_zero_and_one N c).2
    rw [hzero, map_zero] at h1
    exact zero_ne_one h1
  · intro i hi
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hi) ?_
    rw [map_sub, evalPadicSeries_X, evalPadicSeries_C, sub_self]

/-- Bivariate finite-set non-uniqueness sharpness: for any finite set
`S : Finset (ArithmeticEvaluationLocus p)`, there exists a nonzero bivariate polynomial-power-series
`G ∈ Polynomial (PowerSeries ℤ_[p])` vanishing under `evalBivariatePolySeries` at every `L ∈ S`. -/
theorem exists_nonzero_bivariate_vanishing_on_finset
    (S : Finset (ArithmeticEvaluationLocus p)) :
    ∃ G : Polynomial (PowerSeries ℤ_[p]), G ≠ 0 ∧
      ∀ L ∈ S, evalBivariatePolySeries L G = 0 := by
  classical
  let Scyc : Finset ℤ_[p] := S.image ArithmeticEvaluationLocus.cycCoord
  have hScyc : ∀ c ∈ Scyc, (p : ℤ_[p]) ∣ c := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨L, _, rfl⟩
    exact L.dvd_cyc
  obtain ⟨F, hF_ne, hF_van⟩ := exists_nonzero_vanishing_on_finset Scyc hScyc
  refine ⟨Polynomial.C F, ?_, ?_⟩
  · intro hC0
    exact hF_ne (Polynomial.C_eq_zero.mp hC0)
  · intro L hL
    rw [evalBivariatePolySeries_C]
    exact hF_van L.cycCoord (Finset.mem_image_of_mem ArithmeticEvaluationLocus.cycCoord hL)

end BivariateGridAndSharpness

end UnitaryShimura.BivariateIwasawaMeasure
