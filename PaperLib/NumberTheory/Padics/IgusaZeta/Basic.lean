module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Derivative
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Polynomial

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Taylor

/-!
# Restricted Power Series over $\mathbb{Z}_p$, Product Haar Scaling, and Igusa's Local Zeta Function

Canonical definitions and foundational properties for $p$-adic restricted power series
$\mathbb{Q}_p\{X_1, \dots, X_n\}$ and $\mathbb{Z}_p\{X_1, \dots, X_n\}$, total-degree truncations,
modulo-$p$ polynomial reductions, evaluation on $\mathbb{Z}_p^n$, normalized product Haar measures
on $\mathbb{Z}_p^n$, coset and valuation-shell scaling laws, Igusa's local zeta function
$Z_p(f; s)$, and exact univariate monomial zeta evaluations. All results are proved under standard
Lean axioms.

## Main definitions

- `PaperLib.IgusaZeta.unitRadius`, `PaperLib.IgusaZeta.RestrictedSeries`,
  `PaperLib.IgusaZeta.IntRestrictedSeries`: unit polyradius and the Tate algebras
  $\mathbb{Q}_p\{X_1, \dots, X_n\}$ and $\mathbb{Z}_p\{X_1, \dots, X_n\}$.
- `PaperLib.IgusaZeta.toRestrictedSeries`, `PaperLib.IgusaZeta.truncPoly`,
  `PaperLib.IgusaZeta.truncSeries`, `PaperLib.IgusaZeta.reduceModP`,
  `PaperLib.IgusaZeta.reduceModPRingHom`, `PaperLib.IgusaZeta.intEval`,
  `PaperLib.IgusaZeta.evalOnInt`, `PaperLib.IgusaZeta.intEvalRingHom`: truncations, modulo-$p$
  reduction, and evaluation homomorphisms on $\mathbb{Z}_p^n$.
- `PaperLib.IgusaZeta.padicIntHaar`, `PaperLib.IgusaZeta.padicIntVecMeasure`,
  `PaperLib.IgusaZeta.padicUnitTorus`, `PaperLib.IgusaZeta.valuationShell`,
  `PaperLib.IgusaZeta.cosetBall`: normalized product Haar probability measure on $\mathbb{Z}_p^n$,
  unit torus, valuation shells, and coset balls.
- `PaperLib.IgusaZeta.igusaZeta`: Igusa's local zeta function $Z_p(f; s)$.

## Main results

- `PaperLib.IgusaZeta.continuous_intEval`, `PaperLib.IgusaZeta.toZMod_intEval`,
  `PaperLib.IgusaZeta.reduceModP_restrictedPDeriv`: continuity and modulo-$p$ compatibility of
  restricted power series evaluation and partial differentiation.
- `PaperLib.IgusaZeta.padicIntHaar_cosetBall_oneVar`,
  `PaperLib.IgusaZeta.integral_cosetBall_oneVar`, `PaperLib.IgusaZeta.integral_cosetBall`,
  `PaperLib.IgusaZeta.integral_valuationShell`: coset-ball and valuation-shell scaling laws.
- `PaperLib.IgusaZeta.integrable_norm_intEval_cpow`,
  `PaperLib.IgusaZeta.igusaZeta_eq_tsum_valuationShell`,
  `PaperLib.IgusaZeta.igusaZeta_monomial_oneVar`: integrability, valuation-shell decomposition, and
  univariate monomial evaluation of Igusa's local zeta function.

## References

- J.-I. Igusa, *Complex powers and asymptotic expansions. I*, J. Reine Angew. Math. **268/269**
  (1974), 110–130, `doi:10.1515/crll.1974.268-269.110`.
- J.-I. Igusa, *Complex powers and asymptotic expansions. II*, J. Reine Angew. Math. **278/279**
  (1975), 307–321, `doi:10.1515/crll.1975.278-279.307`.
- J.-I. Igusa, *An Introduction to the Theory of Local Zeta Functions*, AMS/IP Studies in Advanced
  Mathematics **14**, AMS, 2000/2007, `doi:10.1090/amsip/014`.
- J. Denef, *On the degree of Igusa's local zeta function*, Amer. J. Math. **109** (1987),
  991–1008, `doi:10.2307/2374583`.
- N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, GTM **58**, Springer, 1977,
  `doi:10.1007/978-1-4684-0047-2`.
- A. M. Robert, *A Course in p-adic Analysis*, GTM **198**, Springer, 2000,
  `doi:10.1007/978-1-4757-3254-2`.

## Tags

Igusa local zeta function, p-adic integral, restricted power series, Tate algebra, Haar measure
-/

public section

open Filter MeasureTheory Set
open scoped Topology Pointwise

namespace PaperLib.IgusaZeta

/-- The Borel measurable space structure on $\mathbb{Z}_p$ induced by its $p$-adic metric
topology. -/
noncomputable local instance instMeasurableSpacePadicInt (p : ℕ) [Fact p.Prime] :
    MeasurableSpace ℤ_[p] := borel ℤ_[p]

local instance instBorelSpacePadicInt (p : ℕ) [Fact p.Prime] : BorelSpace ℤ_[p] :=
  BorelSpace.mk rfl

/-! ### Restricted Power Series, Truncations, Modulo-$p$ Reduction, and Evaluation -/

/-- The unit polyradius $(1, \dots, 1) \in \mathbb{R}^n$. -/
abbrev unitRadius (n : ℕ) : Fin n → ℝ := fun _ ↦ (1 : ℝ)

/-- The Tate algebra $\mathbb{Q}_p\{X_1, \dots, X_n\}$ of restricted power series over
$\mathbb{Q}_p$ at the unit polyradius. -/
abbrev RestrictedSeries (p : ℕ) [Fact p.Prime] (n : ℕ) : Type :=
  MvPowerSeries.IsRestricted.subring (R := ℚ_[p]) (unitRadius n)

/-- The integral Tate algebra $\mathbb{Z}_p\{X_1, \dots, X_n\}$ of restricted power series with
coefficients in $\mathbb{Z}_p$. -/
abbrev IntRestrictedSeries (p : ℕ) [Fact p.Prime] (n : ℕ) : Type :=
  MvPowerSeries.IsRestricted.subring (R := ℤ_[p]) (unitRadius n)

/-- Canonical inclusion $\mathbb{Z}_p\{X_1, \dots, X_n\} \hookrightarrow
\mathbb{Q}_p\{X_1, \dots, X_n\}$. -/
noncomputable def toRestrictedSeries {p : ℕ} [Fact p.Prime] {n : ℕ} :
    IntRestrictedSeries p n →+* RestrictedSeries p n :=
  TauCeti.MvPowerSeries.restrictedMap (c := unitRadius n) PadicInt.Coe.ringHom (C := 1)
    (fun x ↦ by simp)

@[simp]
theorem coeff_toRestrictedSeries {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) (ω : Fin n →₀ ℕ) :
    MvPowerSeries.coeff ω (toRestrictedSeries f : MvPowerSeries (Fin n) ℚ_[p]) =
      PadicInt.Coe.ringHom (MvPowerSeries.coeff ω (f : MvPowerSeries (Fin n) ℤ_[p])) :=
  TauCeti.MvPowerSeries.coeff_restrictedMap (c := unitRadius n) PadicInt.Coe.ringHom (C := 1)
    (fun x ↦ by simp) f ω

/-- The degree-$\le D$ polynomial truncation $f_D \in \mathbb{Z}_p[X_1, \dots, X_n]$ of
$f \in \mathbb{Z}_p\{X_1, \dots, X_n\}$. -/
noncomputable def truncPoly {p : ℕ} [Fact p.Prime] {n : ℕ} (D : ℕ)
    (f : IntRestrictedSeries p n) : MvPolynomial (Fin n) ℤ_[p] :=
  MvPowerSeries.truncTotal (D + 1) (f : MvPowerSeries (Fin n) ℤ_[p])

/-- The degree-$\le D$ truncation $f_D$ viewed inside $\mathbb{Z}_p\{X_1, \dots, X_n\}$. -/
noncomputable def truncSeries {p : ℕ} [Fact p.Prime] {n : ℕ} (D : ℕ)
    (f : IntRestrictedSeries p n) : IntRestrictedSeries p n :=
  TauCeti.MvPowerSeries.polynomialToRestricted (unitRadius n) (truncPoly D f)

@[simp]
theorem coeff_truncPoly {p : ℕ} [Fact p.Prime] {n : ℕ} (D : ℕ)
    (f : IntRestrictedSeries p n) (ω : Fin n →₀ ℕ) :
    (truncPoly D f).coeff ω =
      if ω.degree ≤ D then MvPowerSeries.coeff ω (f : MvPowerSeries (Fin n) ℤ_[p]) else 0 := by
  simp only [truncPoly, MvPowerSeries.coeff_truncTotal_eq_ite, Nat.lt_succ_iff]

@[simp]
theorem coeff_truncSeries {p : ℕ} [Fact p.Prime] {n : ℕ} (D : ℕ)
    (f : IntRestrictedSeries p n) (ω : Fin n →₀ ℕ) :
    MvPowerSeries.coeff ω (truncSeries D f : MvPowerSeries (Fin n) ℤ_[p]) =
      if ω.degree ≤ D then MvPowerSeries.coeff ω (f : MvPowerSeries (Fin n) ℤ_[p]) else 0 := by
  simp [truncSeries]

theorem toZMod_eq_zero_iff_norm_lt_one {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) :
    PadicInt.toZMod a = 0 ↔ ‖a‖ < 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact h
    have hnu : ¬IsUnit a := fun hu ↦ IsLocalRing.notMem_maximalIdeal.mpr hu hmem
    rw [PadicInt.isUnit_iff] at hnu
    exact lt_of_le_of_ne (PadicInt.norm_le_one _) hnu
  · obtain ⟨b, rfl⟩ := a.norm_lt_one_iff_dvd.mp h
    simp [map_mul]

/-- The set of exponents where $f \in \mathbb{Z}_p\{X_1, \dots, X_n\}$ has unit coefficient is
finite. -/
theorem finite_support_toZMod {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) :
    {ω : Fin n →₀ ℕ | PadicInt.toZMod
      (MvPowerSeries.coeff ω (f : MvPowerSeries (Fin n) ℤ_[p])) ≠ 0}.Finite := by
  have hfin : {ω : Fin n →₀ ℕ | (1 / 2 : ℝ) ≤
      ‖MvPowerSeries.coeff ω (f : MvPowerSeries (Fin n) ℤ_[p])‖ *
        ω.prod (unitRadius n · ^ ·)}.Finite := by
    simpa [Filter.eventually_cofinite, not_lt] using f.2.eventually (gt_mem_nhds (by norm_num))
  refine hfin.subset fun ω hω ↦ ?_
  have hnotlt : ¬‖MvPowerSeries.coeff ω (f : MvPowerSeries (Fin n) ℤ_[p])‖ < 1 :=
    mt (toZMod_eq_zero_iff_norm_lt_one _).mpr hω
  have hnorm : ‖MvPowerSeries.coeff ω (f : MvPowerSeries (Fin n) ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnotlt)
  simp only [Set.mem_ofPred_eq, hnorm, unitRadius, one_pow, Finsupp.prod, Finset.prod_const_one,
    mul_one]
  norm_num

/-- The modulo-$p$ reduction $\overline{f} \in \mathbb{F}_p[X_1, \dots, X_n]$ of
$f \in \mathbb{Z}_p\{X_1, \dots, X_n\}$. -/
noncomputable def reduceModP {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ ω ∈ (finite_support_toZMod f).toFinset,
    MvPolynomial.monomial ω
      (PadicInt.toZMod (MvPowerSeries.coeff ω (f : MvPowerSeries (Fin n) ℤ_[p])))

@[simp]
theorem coeff_reduceModP {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) (ω : Fin n →₀ ℕ) :
    (reduceModP f).coeff ω =
      PadicInt.toZMod (MvPowerSeries.coeff ω (f : MvPowerSeries (Fin n) ℤ_[p])) := by
  classical
  simp only [reduceModP, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs with h
  · rfl
  · exact (not_not.mp h).symm

/-- Modulo-$p$ reduction as a ring homomorphism $\mathbb{Z}_p\{X_1, \dots, X_n\} \to+*
\mathbb{F}_p[X_1, \dots, X_n]$. -/
noncomputable def reduceModPRingHom {p : ℕ} [Fact p.Prime] {n : ℕ} :
    IntRestrictedSeries p n →+* MvPolynomial (Fin n) (ZMod p) where
  toFun := reduceModP
  map_one' := by
    ext ω; classical
    rw [coeff_reduceModP]
    by_cases h0 : ω = 0
    · subst h0; simp
    · simp [MvPolynomial.coeff_one, MvPowerSeries.coeff_one, h0, Ne.symm h0]
  map_mul' f g := by
    ext ω; classical
    rw [coeff_reduceModP]
    simp [MvPowerSeries.coeff_mul, MvPolynomial.coeff_mul]
  map_zero' := by ext ω; rw [coeff_reduceModP]; simp
  map_add' f g := by ext ω; rw [coeff_reduceModP]; simp

/-- Modulo-$p$ reduction commutes with formal partial derivatives. -/
theorem reduceModP_restrictedPDeriv {p : ℕ} [Fact p.Prime] {n : ℕ} (i : Fin n)
    (f : IntRestrictedSeries p n) :
    reduceModP (TauCeti.MvPowerSeries.restrictedPDeriv i f) =
      MvPolynomial.pderiv i (reduceModP f) := by
  ext ω
  rw [coeff_reduceModP, MvPolynomial.coeff_pderiv, coeff_reduceModP]
  simp [MvPowerSeries.coeff_pderiv]

/-- For every $f \in \mathbb{Z}_p\{X_1, \dots, X_n\}$, $\overline{f_D} = \overline{f}$ for all
sufficiently large $D$. -/
theorem exists_forall_ge_reduceModP_truncSeries_eq {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) :
    ∃ N₀ : ℕ, ∀ D ≥ N₀, reduceModP (truncSeries D f) = reduceModP f := by
  classical
  let S := (finite_support_toZMod f).toFinset
  refine ⟨S.sup Finsupp.degree, fun D hD ↦ ?_⟩
  ext ω
  rw [coeff_reduceModP, coeff_reduceModP, coeff_truncSeries]
  by_cases hω : ω ∈ S
  · have hdeg : ω.degree ≤ D := (Finset.le_sup hω).trans hD
    simp [hdeg]
  · simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq, not_not] at hω
    split_ifs <;> simp [hω]

/-- Evaluation of $f \in \mathbb{Z}_p\{X_1, \dots, X_n\}$ at a point $x \in \mathbb{Z}_p^n$. -/
noncomputable def intEval {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) (x : Fin n → ℤ_[p]) : ℤ_[p] :=
  MvPowerSeries.restrictedEval₂ (c := unitRadius n) (RingHom.id ℤ_[p]) x (fun _ ↦ le_rfl)
    (fun _ ↦ PadicInt.norm_le_one _) f

/-- Evaluation of $f \in \mathbb{Q}_p\{X_1, \dots, X_n\}$ at a point $x \in \mathbb{Z}_p^n$. -/
noncomputable def evalOnInt {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : RestrictedSeries p n) (x : Fin n → ℤ_[p]) : ℚ_[p] :=
  MvPowerSeries.restrictedEval₂ (R := ℚ_[p]) (S := ℚ_[p]) (c := unitRadius n)
    (RingHom.id ℚ_[p]) (fun i ↦ (x i : ℚ_[p])) (fun _ ↦ le_rfl)
    (fun _ ↦ by simpa using PadicInt.norm_le_one _) f

/-- Evaluation of $f \in \mathbb{Z}_p\{X_1, \dots, X_n\}$ as a ring homomorphism into
$\mathbb{Z}_p$. -/
noncomputable def intEvalRingHom {p : ℕ} [Fact p.Prime] {n : ℕ} (x : Fin n → ℤ_[p]) :
    IntRestrictedSeries p n →+* ℤ_[p] :=
  MvPowerSeries.restrictedEval₂ (c := unitRadius n) (RingHom.id ℤ_[p]) x (fun _ ↦ le_rfl)
    (fun _ ↦ PadicInt.norm_le_one _)

@[simp]
theorem intEvalRingHom_apply {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) (x : Fin n → ℤ_[p]) :
    intEvalRingHom x f = intEval f x := by rfl

@[simp]
theorem coe_intEval {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) (x : Fin n → ℤ_[p]) :
    (intEval f x : ℚ_[p]) = evalOnInt (toRestrictedSeries f) x := by
  have hsum := ((f.2.summable_weightedEvalTerm (c := unitRadius n) (RingHom.id ℤ_[p]) x
    (fun _ ↦ le_rfl) (fun _ ↦ PadicInt.norm_le_one _)).hasSum).map
    PadicInt.Coe.ringHom continuous_subtype_val
  unfold intEval evalOnInt
  rw [MvPowerSeries.restrictedEval₂_apply, MvPowerSeries.restrictedEval₂_apply,
    TauCeti.Huber.weightedEval_def, TauCeti.Huber.weightedEval_def]
  change PadicInt.Coe.ringHom _ = _
  rw [← hsum.tsum_eq]
  congr 1; ext ω
  simp only [Function.comp_apply, TauCeti.Huber.weightedEvalTerm_def, map_mul, RingHom.id_apply,
    coeff_toRestrictedSeries]
  congr 1
  exact map_prod PadicInt.Coe.ringHom _ _

theorem intEval_truncSeries {p : ℕ} [Fact p.Prime] {n : ℕ} (D : ℕ)
    (f : IntRestrictedSeries p n) (x : Fin n → ℤ_[p]) :
    intEval (truncSeries D f) x = MvPolynomial.eval x (truncPoly D f) := by
  rw [intEval, truncSeries, TauCeti.MvPowerSeries.polynomialToRestricted_apply]
  exact MvPowerSeries.restrictedEval₂_polynomial (c := unitRadius n) (RingHom.id ℤ_[p]) x
    (fun _ ↦ le_rfl) (fun _ ↦ PadicInt.norm_le_one _) (truncPoly D f)

theorem norm_intEval_sub_intEval_le {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f g : IntRestrictedSeries p n) (x : Fin n → ℤ_[p]) :
    ‖intEval f x - intEval g x‖ ≤ ‖f - g‖ := by
  rw [← intEvalRingHom_apply, ← intEvalRingHom_apply, ← map_sub]
  exact MvPowerSeries.norm_restrictedEval₂_le (c := unitRadius n) (RingHom.id ℤ_[p]) x
    (fun _ ↦ le_rfl) (fun _ ↦ PadicInt.norm_le_one _) (f - g)

theorem tendsto_truncSeries {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) :
    Tendsto (fun D : ℕ ↦ truncSeries D f) atTop (𝓝 f) :=
  (TauCeti.MvPowerSeries.tendsto_truncTotal_atTop f).comp (tendsto_add_atTop_nat 1)

/-- For fixed $f \in \mathbb{Z}_p\{X_1, \dots, X_n\}$, $x \mapsto f(x)$ is continuous on
$\mathbb{Z}_p^n$. -/
@[continuity]
theorem continuous_intEval {p : ℕ} [Fact p.Prime] {n : ℕ} (f : IntRestrictedSeries p n) :
    Continuous (intEval f) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨D, hD⟩ := (Metric.tendsto_nhds.mp (tendsto_truncSeries f) (ε / 3) (by linarith)).exists
  have hcontD : Continuous (fun x ↦ intEval (truncSeries D f) x) := by
    simp_rw [intEval_truncSeries]; exact (truncPoly D f).continuous_eval
  have hball := Metric.tendsto_nhds.mp (hcontD.continuousAt (x := x₀)) (ε / 3) (by linarith)
  refine hball.mono fun x hx ↦ ?_
  rw [dist_eq_norm, norm_sub_rev] at hD
  rw [dist_eq_norm] at hx ⊢
  have h1 : ‖intEval f x - intEval (truncSeries D f) x‖ ≤ ε / 3 :=
    (norm_intEval_sub_intEval_le f (truncSeries D f) x).trans hD.le
  have h3 : ‖intEval (truncSeries D f) x₀ - intEval f x₀‖ ≤ ε / 3 := by
    rw [norm_sub_rev]
    exact (norm_intEval_sub_intEval_le f (truncSeries D f) x₀).trans hD.le
  have htri1 := norm_add_le (intEval f x - intEval (truncSeries D f) x)
    ((intEval (truncSeries D f) x - intEval (truncSeries D f) x₀) +
      (intEval (truncSeries D f) x₀ - intEval f x₀))
  have htri2 := norm_add_le (intEval (truncSeries D f) x - intEval (truncSeries D f) x₀)
    (intEval (truncSeries D f) x₀ - intEval f x₀)
  have heq : intEval f x - intEval f x₀ =
      (intEval f x - intEval (truncSeries D f) x) +
        ((intEval (truncSeries D f) x - intEval (truncSeries D f) x₀) +
          (intEval (truncSeries D f) x₀ - intEval f x₀)) := by ring
  rw [heq]
  linarith

/-- Modulo-$p$ reduction commutes with evaluation on $\mathbb{Z}_p^n$. -/
theorem toZMod_intEval {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) (x : Fin n → ℤ_[p]) :
    PadicInt.toZMod (intEval f x) =
      MvPolynomial.eval (fun i ↦ PadicInt.toZMod (x i)) (reduceModP f) := by
  obtain ⟨N₀, hN₀⟩ := exists_forall_ge_reduceModP_truncSeries_eq f
  obtain ⟨D, hD₁, hD₂⟩ := ((Filter.eventually_ge_atTop N₀).and
    (Metric.tendsto_nhds.mp (tendsto_truncSeries f) 1 zero_lt_one)).exists
  rw [dist_eq_norm, norm_sub_rev] at hD₂
  have hnorm : ‖intEval f x - intEval (truncSeries D f) x‖ < 1 :=
    (norm_intEval_sub_intEval_le f (truncSeries D f) x).trans_lt hD₂
  rw [← toZMod_eq_zero_iff_norm_lt_one, map_sub, sub_eq_zero] at hnorm
  rw [hnorm, ← hN₀ D hD₁, intEval_truncSeries]
  have hmap : reduceModP (truncSeries D f) = MvPolynomial.map PadicInt.toZMod (truncPoly D f) := by
    ext ω; rw [coeff_reduceModP, coeff_truncSeries, MvPolynomial.coeff_map, coeff_truncPoly]
  rw [hmap, MvPolynomial.eval_map, MvPolynomial.eval]
  exact MvPolynomial.hom_eval₂ (truncPoly D f) (RingHom.id ℤ_[p]) PadicInt.toZMod x

/-! ### Normalized Haar Measure, Coset Balls, and Valuation Shells -/

/-- The normalized additive Haar probability measure on $\mathbb{Z}_p$ with
$\mu(\mathbb{Z}_p) = 1$. -/
noncomputable def padicIntHaar (p : ℕ) [Fact p.Prime] :
    @Measure ℤ_[p] (borel ℤ_[p]) :=
  Measure.addHaarMeasure ⊤

instance instIsProbabilityMeasurePadicIntHaar (p : ℕ) [Fact p.Prime] :
    @IsProbabilityMeasure ℤ_[p] (borel ℤ_[p]) (padicIntHaar p) :=
  ⟨Measure.addHaarMeasure_self⟩

/-- The normalized product Haar probability measure on $\mathbb{Z}_p^n$ with
$\mu_n(\mathbb{Z}_p^n) = 1$. -/
noncomputable def padicIntVecMeasure (p : ℕ) [Fact p.Prime] (n : ℕ) :
    @Measure (Fin n → ℤ_[p]) (@MeasurableSpace.pi (Fin n) (fun _ ↦ ℤ_[p])
      (fun _ ↦ borel ℤ_[p])) :=
  Measure.pi (fun _ : Fin n ↦ padicIntHaar p)

instance instIsProbabilityMeasurePadicIntVecMeasure (p : ℕ) [Fact p.Prime] (n : ℕ) :
    @IsProbabilityMeasure (Fin n → ℤ_[p]) (@MeasurableSpace.pi (Fin n) (fun _ ↦ ℤ_[p])
      (fun _ ↦ borel ℤ_[p])) (padicIntVecMeasure p n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ padicIntHaar p))

/-- The $p$-adic unit torus $(\mathbb{Z}_p^\times)^n \subseteq \mathbb{Z}_p^n$. -/
def padicUnitTorus (p : ℕ) [Fact p.Prime] (n : ℕ) : Set (Fin n → ℤ_[p]) :=
  {u | ∀ i, IsUnit (u i)}

/-- The valuation shell $W_k = \{x \in \mathbb{Z}_p^n : \forall i,\, \lvert x_i \rvert_p =
p^{-k_i}\}$ for $k \in \mathbb{N}^n$. -/
def valuationShell (p : ℕ) [Fact p.Prime] {n : ℕ} (k : Fin n → ℕ) : Set (Fin n → ℤ_[p]) :=
  {x | ∀ i, ‖x i‖ = (p : ℝ) ^ (-(k i : ℤ))}

/-- The coset ball $a + p^m \mathbb{Z}_p^n \subseteq \mathbb{Z}_p^n$ for $a \in \mathbb{Z}_p^n$
and $m \in \mathbb{N}$. -/
noncomputable def cosetBall (p : ℕ) [Fact p.Prime] {n : ℕ} (a : Fin n → ℤ_[p]) (m : ℕ) :
    Set (Fin n → ℤ_[p]) :=
  Set.range (fun y : Fin n → ℤ_[p] ↦ a + (p : ℤ_[p]) ^ m • y)

theorem mem_cosetBall_iff {p : ℕ} [Fact p.Prime] {n : ℕ} {a x : Fin n → ℤ_[p]} {m : ℕ} :
    x ∈ cosetBall p a m ↔ ∀ i, ‖x i - a i‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  simp only [cosetBall, Set.mem_range, funext_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  refine ⟨fun ⟨y, hy⟩ i ↦ ⟨y i, ?_⟩, fun h ↦ ?_⟩
  · have h1 := hy i
    linear_combination -h1
  · choose y hy using h
    refine ⟨y, fun i ↦ ?_⟩
    have h1 := hy i
    linear_combination -h1

theorem padicIntHaar_cosetBall_oneVar (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (m : ℕ) :
    padicIntHaar p {x : ℤ_[p] | ‖x - a‖ ≤ (p : ℝ) ^ (-(m : ℤ))} =
      ((p ^ m : ℕ) : ENNReal)⁻¹ := by
  have hp_pos : (0 : ENNReal) < (p ^ m : ℕ) := by
    exact_mod_cast pow_pos (Fact.out : p.Prime).pos m
  have hp_ne_top : ((p ^ m : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  let K : Set ℤ_[p] := {x | ‖x‖ ≤ (p : ℝ) ^ (-(m : ℤ))}
  have hK_eq : K = (RingHom.ker (PadicInt.toZModPow (p := p) m) : Set ℤ_[p]) := by
    ext x
    simp only [K, Set.mem_ofPred_eq, SetLike.mem_coe]
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  have hK_meas : MeasurableSet K := by
    have hball : K = Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ))) := by
      ext x; simp [K, dist_zero_right]
    rw [hball]; exact Metric.isClosed_closedBall.measurableSet
  have ha_eq : {x : ℤ_[p] | ‖x - a‖ ≤ (p : ℝ) ^ (-(m : ℤ))} = (fun x ↦ (-a) + x) ⁻¹' K := by
    ext x; simp [K, sub_eq_add_neg, add_comm]
  rw [ha_eq, padicIntHaar, measure_preimage_add]
  have hsurj : Function.Surjective (PadicInt.toZModPow (p := p) m) := by
    intro z
    refine ⟨(z.val : ℤ_[p]), ?_⟩
    simp
  choose sec hsec using hsurj
  have hpart : (Set.univ : Set ℤ_[p]) = ⋃ c : ZMod (p ^ m), (fun x ↦ (-sec c) + x) ⁻¹' K := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, true_iff]
    refine ⟨PadicInt.toZModPow m x, ?_⟩
    rw [hK_eq, SetLike.mem_coe, RingHom.mem_ker, map_add, map_neg, hsec, neg_add_cancel]
  have hdisj : Pairwise (fun c₁ c₂ : ZMod (p ^ m) ↦
      Disjoint ((fun x ↦ (-sec c₁) + x) ⁻¹' K) ((fun x ↦ (-sec c₂) + x) ⁻¹' K)) := by
    intro c₁ c₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    rw [Set.mem_preimage, hK_eq, SetLike.mem_coe, RingHom.mem_ker, map_add, map_neg,
      hsec] at hx₁ hx₂
    exact (eq_of_neg_add_eq_zero hx₁).trans (eq_of_neg_add_eq_zero hx₂).symm
  have hsum := measure_iUnion (μ := padicIntHaar p)
    hdisj fun c ↦ measurable_const_add (-sec c) hK_meas
  rw [← hpart, measure_univ] at hsum
  simp only [padicIntHaar, measure_preimage_add, tsum_fintype, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hsum
  have hsum' : ((p ^ m : ℕ) : ENNReal) * padicIntHaar p K = 1 := hsum.symm
  calc
    padicIntHaar p K
      = ((p ^ m : ℕ) : ENNReal)⁻¹ * (((p ^ m : ℕ) : ENNReal) * padicIntHaar p K) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hp_pos.ne' hp_ne_top, one_mul]
    _ = ((p ^ m : ℕ) : ENNReal)⁻¹ := by rw [hsum', mul_one]

theorem measure_map_add_pow_mul (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (m : ℕ) :
    Measure.map (fun y : ℤ_[p] ↦ a + (p : ℤ_[p]) ^ m * y) (padicIntHaar p) =
      ((p ^ m : ℕ) : ENNReal) •
        (padicIntHaar p).restrict {x : ℤ_[p] | ‖x - a‖ ≤ (p : ℝ) ^ (-(m : ℤ))} := by
  let f : ℤ_[p] → ℤ_[p] := fun y ↦ a + (p : ℤ_[p]) ^ m * y
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ h
    have hsub : (p : ℤ_[p]) ^ m * (y₁ - y₂) = 0 := by
      have h1 : a + (p : ℤ_[p]) ^ m * y₁ = a + (p : ℤ_[p]) ^ m * y₂ := h
      linear_combination h1
    have hp0 : (p : ℤ_[p]) ^ m ≠ 0 :=
      pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hp0)
  have hf_range : Set.range f = {x : ℤ_[p] | ‖x - a‖ ≤ (p : ℝ) ^ (-(m : ℤ))} := by
    ext x
    simp only [f, Set.mem_range, Set.mem_ofPred_eq, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
    · linear_combination -hy
    · linear_combination -hy
  have hf_cont : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have hf_emb : Topology.IsClosedEmbedding f :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hf_cont hf_inj hf_cont.isClosedMap
  have hf_measEmb : MeasurableEmbedding f := hf_emb.measurableEmbedding
  have : (padicIntHaar p).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure ⊤
  let μ' : Measure ℤ_[p] := Measure.comap f (padicIntHaar p)
  have hμ'_inv : μ'.IsAddLeftInvariant := by
    refine ⟨fun c ↦ ?_⟩
    ext s hs
    have himg : f '' ((fun y ↦ c + y) ⁻¹' s) =
        (fun x ↦ ((p : ℤ_[p]) ^ m * c) + x) ⁻¹' (f '' s) := by
      ext x; simp only [Set.mem_image, Set.mem_preimage, f]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨c + y, hy, by linear_combination hxy⟩,
        fun ⟨y', hy', hxy'⟩ ↦ ⟨y' - c, by simpa [sub_eq_add_neg, add_comm] using hy',
          by linear_combination hxy'⟩⟩
    rw [Measure.map_apply (measurable_const_add _) hs,
      Measure.comap_apply f hf_inj (fun _ ht ↦ hf_measEmb.measurableSet_image.mpr ht) _ hs,
      Measure.comap_apply f hf_inj (fun _ ht ↦ hf_measEmb.measurableSet_image.mpr ht) _
        (measurable_const_add c hs),
      himg, padicIntHaar, measure_preimage_add]
  have hμ'_fin : IsFiniteMeasure μ' := by
    refine ⟨?_⟩
    rw [Measure.comap_apply f hf_inj (fun _ ht ↦ hf_measEmb.measurableSet_image.mpr ht) _
      MeasurableSet.univ, Set.image_univ, hf_range, padicIntHaar_cosetBall_oneVar]
    exact ENNReal.inv_lt_top.mpr (by exact_mod_cast pow_pos (Fact.out : p.Prime).pos m)
  have hc := Measure.isAddLeftInvariant_eq_smul μ' (padicIntHaar p)
  have hc_val : (μ'.addHaarScalarFactor (padicIntHaar p) : ENNReal) =
      ((p ^ m : ℕ) : ENNReal)⁻¹ := by
    have h1 := congrArg (fun m₀ : Measure ℤ_[p] ↦ m₀ Set.univ) hc
    simp only [smul_apply, measure_univ, μ',
      Measure.comap_apply f hf_inj (fun _ ht ↦ hf_measEmb.measurableSet_image.mpr ht) _
        MeasurableSet.univ, Set.image_univ, hf_range, padicIntHaar_cosetBall_oneVar] at h1
    change ((p ^ m : ℕ) : ENNReal)⁻¹ = (μ'.addHaarScalarFactor (padicIntHaar p) : ENNReal) * 1 at h1
    rw [mul_one] at h1
    exact h1.symm
  rw [← hf_range]
  ext s hs
  rw [Measure.map_apply hf_emb.measurable hs, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have h1 := congrArg (fun m₀ : Measure ℤ_[p] ↦ m₀ (f ⁻¹' s)) hc
  rw [smul_apply, Measure.nnreal_smul_coe_apply, hc_val,
    Measure.comap_apply f hf_inj (fun _ ht ↦ hf_measEmb.measurableSet_image.mpr ht) _
      (hf_emb.measurable hs), Set.image_preimage_eq_inter_range] at h1
  have hp_pos : (0 : ENNReal) < (p ^ m : ℕ) := by
    exact_mod_cast pow_pos (Fact.out : p.Prime).pos m
  have hp_ne_top : ((p ^ m : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    padicIntHaar p (f ⁻¹' s)
      = ((p ^ m : ℕ) : ENNReal) * (((p ^ m : ℕ) : ENNReal)⁻¹ * padicIntHaar p (f ⁻¹' s)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hp_pos.ne' hp_ne_top, one_mul]
    _ = ((p ^ m : ℕ) : ENNReal) * padicIntHaar p (s ∩ Set.range f) := by rw [← h1]

theorem integrable_comp_add_pow_mul (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (m : ℕ)
    {Φ : ℤ_[p] → ℂ} (hΦ : Integrable Φ (padicIntHaar p)) :
    Integrable (fun y : ℤ_[p] ↦ Φ (a + (p : ℤ_[p]) ^ m * y)) (padicIntHaar p) := by
  have hcont : Continuous (fun y : ℤ_[p] ↦ a + (p : ℤ_[p]) ^ m * y) :=
    continuous_const.add (continuous_const.mul continuous_id)
  refine (integrable_map_measure ?_ hcont.measurable.aemeasurable).mp ?_
  · rw [measure_map_add_pow_mul]
    exact hΦ.restrict.aestronglyMeasurable.smul_measure _
  · rw [measure_map_add_pow_mul]
    exact hΦ.restrict.smul_measure (ENNReal.natCast_ne_top _)

theorem integral_cosetBall_oneVar (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (m : ℕ)
    {Φ : ℤ_[p] → ℂ} (hΦ : Integrable Φ (padicIntHaar p)) :
    ∫ x in {x : ℤ_[p] | ‖x - a‖ ≤ (p : ℝ) ^ (-(m : ℤ))}, Φ x ∂(padicIntHaar p) =
      (p : ℂ) ^ (-(m : ℤ)) * ∫ y : ℤ_[p], Φ (a + (p : ℤ_[p]) ^ m * y) ∂(padicIntHaar p) := by
  set I : ℂ := ∫ x in {x : ℤ_[p] | ‖x - a‖ ≤ (p : ℝ) ^ (-(m : ℤ))}, Φ x ∂(padicIntHaar p)
  have hcont : Continuous (fun y : ℤ_[p] ↦ a + (p : ℤ_[p]) ^ m * y) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hmap := measure_map_add_pow_mul p a m
  have hint_map : ∫ y : ℤ_[p], Φ (a + (p : ℤ_[p]) ^ m * y) ∂(padicIntHaar p) =
      ((p ^ m : ℕ) : ℝ) • I := by
    rw [← integral_map hcont.measurable.aemeasurable
      (hmap ▸ hΦ.restrict.aestronglyMeasurable.smul_measure _), hmap, integral_smul_measure]
    simp [I]
  have hp_ne : ((p : ℂ) ^ m) ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [hint_map, Complex.real_smul, Nat.cast_pow, Complex.ofReal_pow,
    Complex.ofReal_natCast, zpow_neg, zpow_natCast]
  exact (inv_mul_cancel_left₀ hp_ne I).symm

theorem padicIntHaar_valuationShell_oneVar (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicIntHaar p {x : ℤ_[p] | ‖x‖ = (p : ℝ) ^ (-(k : ℤ))} =
      ((p ^ k : ℕ) : ENNReal)⁻¹ - ((p ^ (k + 1) : ℕ) : ENNReal)⁻¹ := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hsub : {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} ⊆
      {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ))} :=
    fun _ hx ↦ le_trans hx (zpow_le_zpow_right₀ hp1.le (by omega))
  have hmeas : MeasurableSet {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} := by
    have hball : {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} =
        Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by
      ext x; simp [dist_zero_right]
    rw [hball]; exact Metric.isClosed_closedBall.measurableSet
  have hdiff : {x : ℤ_[p] | ‖x‖ = (p : ℝ) ^ (-(k : ℤ))} =
      {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ))} \
        {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
    refine ⟨fun hx ↦ ⟨hx.le, hx ▸ zpow_lt_zpow_right₀ hp1 (by omega)⟩, fun ⟨hle, hgt⟩ ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp only [norm_zero] at hgt
      exact absurd hgt (not_lt.mpr (zpow_nonneg (by positivity) _))
    · have hv := PadicInt.norm_eq_zpow_neg_valuation hx0
      rw [hv] at hle hgt ⊢
      have hv1 : -(k + 1 : ℤ) < -(x.valuation : ℤ) := (zpow_lt_zpow_iff_right₀ hp1).mp hgt
      have hv2 : -(x.valuation : ℤ) ≤ -(k : ℤ) := (zpow_le_zpow_iff_right₀ hp1).mp hle
      congr 1; omega
  rw [hdiff, measure_sdiff hsub hmeas.nullMeasurableSet (measure_ne_top _ _)]
  simpa using congrArg₂ (· - ·)
    (padicIntHaar_cosetBall_oneVar p 0 k) (padicIntHaar_cosetBall_oneVar p 0 (k + 1))

theorem integral_valuationShell_oneVar (p : ℕ) [Fact p.Prime] (k : ℕ)
    {Φ : ℤ_[p] → ℂ} (hΦ : Integrable Φ (padicIntHaar p)) :
    ∫ x in {x : ℤ_[p] | ‖x‖ = (p : ℝ) ^ (-(k : ℤ))}, Φ x ∂(padicIntHaar p) =
      (p : ℂ) ^ (-(k : ℤ)) *
        ∫ u in {u : ℤ_[p] | IsUnit u}, Φ ((p : ℤ_[p]) ^ k * u) ∂(padicIntHaar p) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hsub : {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} ⊆
      {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ))} :=
    fun _ hx ↦ le_trans hx (zpow_le_zpow_right₀ hp1.le (by omega))
  have hmeas : MeasurableSet {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} := by
    have hball : {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} =
        Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by
      ext x; simp [dist_zero_right]
    rw [hball]; exact Metric.isClosed_closedBall.measurableSet
  have hmeas1 : MeasurableSet {u : ℤ_[p] | ‖u‖ ≤ (p : ℝ) ^ (-(1 : ℤ))} := by
    have hball : {u : ℤ_[p] | ‖u‖ ≤ (p : ℝ) ^ (-(1 : ℤ))} =
        Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(1 : ℤ))) := by
      ext x; simp [dist_zero_right]
    rw [hball]; exact Metric.isClosed_closedBall.measurableSet
  have hdiff : {x : ℤ_[p] | ‖x‖ = (p : ℝ) ^ (-(k : ℤ))} =
      {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ))} \
        {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
    refine ⟨fun hx ↦ ⟨hx.le, hx ▸ zpow_lt_zpow_right₀ hp1 (by omega)⟩, fun ⟨hle, hgt⟩ ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp only [norm_zero] at hgt
      exact absurd hgt (not_lt.mpr (zpow_nonneg (by positivity) _))
    · have hv := PadicInt.norm_eq_zpow_neg_valuation hx0
      rw [hv] at hle hgt ⊢
      have hv1 : -(k + 1 : ℤ) < -(x.valuation : ℤ) := (zpow_lt_zpow_iff_right₀ hp1).mp hgt
      have hv2 : -(x.valuation : ℤ) ≤ -(k : ℤ) := (zpow_le_zpow_iff_right₀ hp1).mp hle
      congr 1; omega
  have hunit_eq : {u : ℤ_[p] | IsUnit u} =
      Set.univ \ {u : ℤ_[p] | ‖u‖ ≤ (p : ℝ) ^ (-(1 : ℤ))} := by
    ext u
    simp only [Set.mem_ofPred_eq, PadicInt.isUnit_iff, Set.mem_sdiff, Set.mem_univ, true_and,
      not_le, zpow_neg_one]
    refine ⟨fun hu ↦ by rw [hu]; exact inv_lt_one_of_one_lt₀ hp1, fun hgt ↦ ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; simp only [norm_zero] at hgt; linarith [inv_pos.mpr (zero_lt_one.trans hp1)]
    · have hv := PadicInt.norm_eq_zpow_neg_valuation hu0
      rw [hv] at hgt ⊢
      have hv_lt : (-1 : ℤ) < -(u.valuation : ℤ) := by
        rw [← zpow_neg_one] at hgt
        exact (zpow_lt_zpow_iff_right₀ hp1).mp hgt
      have hv0 : u.valuation = 0 := by omega
      simp [hv0]
  have hΦ_shift : Integrable (fun y : ℤ_[p] ↦ Φ ((p : ℤ_[p]) ^ k * y)) (padicIntHaar p) := by
    simpa using integrable_comp_add_pow_mul p 0 k hΦ
  rw [hdiff, setIntegral_sdiff hmeas hΦ.integrableOn hsub]
  have hball_k : ∫ x in {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ))}, Φ x ∂(padicIntHaar p) =
      (p : ℂ) ^ (-(k : ℤ)) * ∫ y : ℤ_[p], Φ ((p : ℤ_[p]) ^ k * y) ∂(padicIntHaar p) := by
    simpa using integral_cosetBall_oneVar p 0 k hΦ
  have hball_k1 : ∫ x in {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))}, Φ x ∂(padicIntHaar p) =
      (p : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) *
        ∫ z : ℤ_[p], Φ ((p : ℤ_[p]) ^ (k + 1) * z) ∂(padicIntHaar p) := by
    simpa using integral_cosetBall_oneVar p 0 (k + 1) hΦ
  have hball_one : ∫ y in {y : ℤ_[p] | ‖y‖ ≤ (p : ℝ) ^ (-(1 : ℤ))},
      Φ ((p : ℤ_[p]) ^ k * y) ∂(padicIntHaar p) =
      (p : ℂ) ^ (-(1 : ℤ)) *
        ∫ z : ℤ_[p], Φ ((p : ℤ_[p]) ^ (k + 1) * z) ∂(padicIntHaar p) := by
    have h := integral_cosetBall_oneVar p 0 1 hΦ_shift
    simpa [pow_succ, mul_assoc] using h
  rw [hball_k, hball_k1, hunit_eq,
    setIntegral_sdiff hmeas1 hΦ_shift.integrableOn (Set.subset_univ _),
    setIntegral_univ, hball_one]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hzpow : (p : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) =
      (p : ℂ) ^ (-(k : ℤ)) * (p : ℂ) ^ (-(1 : ℤ)) := by
    rw [← zpow_add₀ hp_ne]; congr 1; omega
  rw [hzpow]
  ring

theorem padicIntVecMeasure_cosetBall (p : ℕ) [Fact p.Prime] {n : ℕ}
    (a : Fin n → ℤ_[p]) (m : ℕ) :
    padicIntVecMeasure p n (cosetBall p a m) = ((p ^ (n * m) : ℕ) : ENNReal)⁻¹ := by
  have hset : cosetBall p a m =
      Set.pi Set.univ (fun i : Fin n ↦ {x : ℤ_[p] | ‖x - a i‖ ≤ (p : ℝ) ^ (-(m : ℤ))}) := by
    ext x; simp [mem_cosetBall_iff]
  rw [hset, padicIntVecMeasure, Measure.pi_pi]
  simp_rw [padicIntHaar_cosetBall_oneVar]
  clear hset a
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih, Nat.succ_mul, pow_add, Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm]

theorem integral_cosetBall (p : ℕ) [Fact p.Prime] {n : ℕ} (a : Fin n → ℤ_[p]) (m : ℕ)
    {Φ : (Fin n → ℤ_[p]) → ℂ} (hΦ : Continuous Φ) :
    ∫ x in cosetBall p a m, Φ x ∂(padicIntVecMeasure p n) =
      (p : ℂ) ^ (-((n * m : ℕ) : ℤ)) *
        ∫ y : Fin n → ℤ_[p], Φ (a + (p : ℤ_[p]) ^ m • y) ∂(padicIntVecMeasure p n) := by
  induction n with
  | zero =>
    have hset : cosetBall p a m = Set.univ := by ext x; simp [mem_cosetBall_iff]
    have hsub : ∀ x y : Fin 0 → ℤ_[p], x = y := fun x y ↦ funext fun i ↦ Fin.elim0 i
    rw [hset, setIntegral_univ]
    simp [hsub _ a]
  | succ n ih =>
    let e : (Fin (n + 1) → ℤ_[p]) ≃ᵐ ℤ_[p] × (Fin n → ℤ_[p]) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℤ_[p]) 0
    have he : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ padicIntHaar p)
        ((padicIntHaar p).prod (padicIntVecMeasure p n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ padicIntHaar p) 0
    have he_symm_cont : Continuous e.symm :=
      continuous_pi fun i ↦
        Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
    let S₀ : Set ℤ_[p] := {x₀ | ‖x₀ - a 0‖ ≤ (p : ℝ) ^ (-(m : ℤ))}
    let S₁ : Set (Fin n → ℤ_[p]) := cosetBall p (Fin.tail a) m
    have hpre : cosetBall p a m = e ⁻¹' (S₀ ×ˢ S₁) := by
      ext x
      simp only [e, S₀, S₁, mem_cosetBall_iff, Set.mem_preimage, Set.mem_prod,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
      exact Fin.forall_fin_succ
    have hΦ_symm_cont : Continuous (fun z : ℤ_[p] × (Fin n → ℤ_[p]) ↦ Φ (e.symm z)) :=
      hΦ.comp he_symm_cont
    have hΦ_symm_int : Integrable (fun z : ℤ_[p] × (Fin n → ℤ_[p]) ↦ Φ (e.symm z))
        ((padicIntHaar p).prod (padicIntVecMeasure p n)) :=
      hΦ_symm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hΦ_eq : Φ = fun x ↦ Φ (e.symm (e x)) := by ext x; simp
    unfold padicIntVecMeasure
    rw [hpre, hΦ_eq, he.setIntegral_preimage_emb e.measurableEmbedding
        (g := fun z ↦ Φ (e.symm z)) (S₀ ×ˢ S₁),
      setIntegral_prod _ hΦ_symm_int.integrableOn]
    have hinner : ∀ x₀ : ℤ_[p],
        (∫ ys in S₁, Φ (e.symm (x₀, ys)) ∂(padicIntVecMeasure p n)) =
          (p : ℂ) ^ (-((n * m : ℕ) : ℤ)) *
            ∫ ys : Fin n → ℤ_[p],
              Φ (e.symm (x₀, Fin.tail a + (p : ℤ_[p]) ^ m • ys)) ∂(padicIntVecMeasure p n) :=
      fun x₀ ↦ ih (Fin.tail a) (hΦ_symm_cont.comp (continuous_const.prodMk continuous_id))
    change ∫ x₀ in S₀,
      (∫ ys in S₁, Φ (e.symm (x₀, ys)) ∂(padicIntVecMeasure p n)) ∂(padicIntHaar p) = _
    simp_rw [hinner, integral_const_mul]
    have houter_int : Integrable (fun x₀ : ℤ_[p] ↦
        ∫ ys : Fin n → ℤ_[p],
          Φ (e.symm (x₀, Fin.tail a + (p : ℤ_[p]) ^ m • ys)) ∂(padicIntVecMeasure p n))
        (padicIntHaar p) := by
      have hprod_cont : Continuous (fun z : ℤ_[p] × (Fin n → ℤ_[p]) ↦
          Φ (e.symm (z.1, Fin.tail a + (p : ℤ_[p]) ^ m • z.2))) :=
        hΦ_symm_cont.comp (continuous_fst.prodMk
          (continuous_const.add (continuous_snd.const_smul ((p : ℤ_[p]) ^ m))))
      exact (hprod_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integral_prod_left
    rw [integral_cosetBall_oneVar p (a 0) m houter_int]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hpow : (p : ℂ) ^ (-((n * m : ℕ) : ℤ)) * (p : ℂ) ^ (-(m : ℤ)) =
        (p : ℂ) ^ (-(((n + 1) * m : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hp_ne]; congr 1; push_cast; ring
    rw [← mul_assoc, hpow]
    congr 1
    let Φ' : (Fin (n + 1) → ℤ_[p]) → ℂ := fun y ↦ Φ (a + (p : ℤ_[p]) ^ m • y)
    have hΦ'_cont : Continuous Φ' :=
      hΦ.comp (continuous_const.add (continuous_id.const_smul ((p : ℤ_[p]) ^ m)))
    have hΦ'_symm : Integrable (fun z : ℤ_[p] × (Fin n → ℤ_[p]) ↦ Φ' (e.symm z))
        ((padicIntHaar p).prod (padicIntVecMeasure p n)) :=
      (hΦ'_cont.comp he_symm_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hΦ'_eq : (fun y ↦ Φ (e.symm (e (a + (p : ℤ_[p]) ^ m • y)))) =
        fun y ↦ Φ' (e.symm (e y)) := by
      ext y; simp [Φ']
    rw [hΦ'_eq, he.integral_comp' (fun z ↦ Φ' (e.symm z)), integral_prod _ hΦ'_symm]
    congr 1; ext y₀; congr 1; ext ys
    simp only [Φ', e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    congr 1; ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]

theorem integral_valuationShell (p : ℕ) [Fact p.Prime] {n : ℕ} (k : Fin n → ℕ)
    {Φ : (Fin n → ℤ_[p]) → ℂ} (hΦ : Continuous Φ) :
    ∫ x in valuationShell p k, Φ x ∂(padicIntVecMeasure p n) =
      (p : ℂ) ^ (-((∑ i, k i : ℕ) : ℤ)) *
        ∫ u in padicUnitTorus p n, Φ (fun i ↦ (p : ℤ_[p]) ^ (k i) * u i)
          ∂(padicIntVecMeasure p n) := by
  induction n with
  | zero =>
    have hset1 : valuationShell p k = Set.univ := by ext x; simp [valuationShell]
    have hset2 : padicUnitTorus p 0 = Set.univ := by ext u; simp [padicUnitTorus]
    rw [hset1, hset2, setIntegral_univ, setIntegral_univ]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, neg_zero, zpow_zero,
      one_mul]
    congr 1; ext u; congr 1; ext i; exact Fin.elim0 i
  | succ n ih =>
    let e : (Fin (n + 1) → ℤ_[p]) ≃ᵐ ℤ_[p] × (Fin n → ℤ_[p]) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℤ_[p]) 0
    have he : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ padicIntHaar p)
        ((padicIntHaar p).prod (padicIntVecMeasure p n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ padicIntHaar p) 0
    have he_symm_cont : Continuous e.symm :=
      continuous_pi fun i ↦
        Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
    let S₀ : Set ℤ_[p] := {x₀ | ‖x₀‖ = (p : ℝ) ^ (-(k 0 : ℤ))}
    let S₁ : Set (Fin n → ℤ_[p]) := valuationShell p (Fin.tail k)
    let U₀ : Set ℤ_[p] := {u₀ | IsUnit u₀}
    let U₁ : Set (Fin n → ℤ_[p]) := padicUnitTorus p n
    have hpreW : valuationShell p k = e ⁻¹' (S₀ ×ˢ S₁) := by
      ext x
      simp only [e, S₀, S₁, valuationShell, Set.mem_preimage, Set.mem_prod,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
      exact Fin.forall_fin_succ
    have hpreU : padicUnitTorus p (n + 1) = e ⁻¹' (U₀ ×ˢ U₁) := by
      ext u
      simp only [e, U₀, U₁, padicUnitTorus, Set.mem_preimage, Set.mem_prod,
        MeasurableEquiv.piFinSuccAbove_apply]
      exact Fin.forall_fin_succ
    have hΦ_symm_cont : Continuous (fun z : ℤ_[p] × (Fin n → ℤ_[p]) ↦ Φ (e.symm z)) :=
      hΦ.comp he_symm_cont
    have hΦ_symm_int : Integrable (fun z : ℤ_[p] × (Fin n → ℤ_[p]) ↦ Φ (e.symm z))
        ((padicIntHaar p).prod (padicIntVecMeasure p n)) :=
      hΦ_symm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hΦ_eq : Φ = fun x ↦ Φ (e.symm (e x)) := by ext x; simp
    unfold padicIntVecMeasure
    rw [hpreW, hΦ_eq, he.setIntegral_preimage_emb e.measurableEmbedding
        (g := fun z ↦ Φ (e.symm z)) (S₀ ×ˢ S₁),
      setIntegral_prod _ hΦ_symm_int.integrableOn]
    have hinner : ∀ x₀ : ℤ_[p],
        (∫ xs in S₁, Φ (e.symm (x₀, xs)) ∂(padicIntVecMeasure p n)) =
          (p : ℂ) ^ (-((∑ j, Fin.tail k j : ℕ) : ℤ)) *
            ∫ us in U₁,
              Φ (e.symm (x₀, fun j ↦ (p : ℤ_[p]) ^ (Fin.tail k j) * us j))
                ∂(padicIntVecMeasure p n) :=
      fun x₀ ↦ ih (Fin.tail k) (hΦ_symm_cont.comp (continuous_const.prodMk continuous_id))
    change ∫ x₀ in S₀,
      (∫ xs in S₁, Φ (e.symm (x₀, xs)) ∂(padicIntVecMeasure p n)) ∂(padicIntHaar p) = _
    simp_rw [hinner, integral_const_mul]
    have houter_int : Integrable (fun x₀ : ℤ_[p] ↦
        ∫ us in U₁,
          Φ (e.symm (x₀, fun j ↦ (p : ℤ_[p]) ^ (Fin.tail k j) * us j))
            ∂(padicIntVecMeasure p n)) (padicIntHaar p) := by
      have hprod_cont : Continuous (fun z : ℤ_[p] × (Fin n → ℤ_[p]) ↦
          Φ (e.symm (z.1, fun j ↦ (p : ℤ_[p]) ^ (Fin.tail k j) * z.2 j))) :=
        hΦ_symm_cont.comp (continuous_fst.prodMk
          (continuous_pi fun j ↦ continuous_const.mul ((continuous_apply j).comp continuous_snd)))
      have hprod_int : Integrable (fun z : ℤ_[p] × (Fin n → ℤ_[p]) ↦
          Φ (e.symm (z.1, fun j ↦ (p : ℤ_[p]) ^ (Fin.tail k j) * z.2 j)))
          ((padicIntHaar p).prod ((padicIntVecMeasure p n).restrict U₁)) :=
        (hprod_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).mono_measure
            (Measure.prod_mono le_rfl Measure.restrict_le_self)
      exact hprod_int.integral_prod_left
    rw [integral_valuationShell_oneVar p (k 0) houter_int]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hpow : (p : ℂ) ^ (-((∑ j, Fin.tail k j : ℕ) : ℤ)) * (p : ℂ) ^ (-(k 0 : ℤ)) =
        (p : ℂ) ^ (-((∑ i, k i : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hp_ne]; congr 1
      change -((∑ j : Fin n, k j.succ : ℕ) : ℤ) + -(k 0 : ℤ) = -((∑ i, k i : ℕ) : ℤ)
      rw [Fin.sum_univ_succ]; push_cast; ring
    rw [← mul_assoc, hpow]
    congr 1
    let Φ' : (Fin (n + 1) → ℤ_[p]) → ℂ := fun u ↦ Φ (fun i ↦ (p : ℤ_[p]) ^ (k i) * u i)
    have hΦ'_cont : Continuous Φ' :=
      hΦ.comp (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i))
    have hΦ'_symm : Integrable (fun z : ℤ_[p] × (Fin n → ℤ_[p]) ↦ Φ' (e.symm z))
        ((padicIntHaar p).prod (padicIntVecMeasure p n)) :=
      (hΦ'_cont.comp he_symm_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hΦ'_eq : (fun u ↦ Φ (e.symm (e fun i ↦ (p : ℤ_[p]) ^ (k i) * u i))) =
        fun u ↦ Φ' (e.symm (e u)) := by ext u; simp [Φ']
    rw [hpreU, hΦ'_eq, he.setIntegral_preimage_emb e.measurableEmbedding
        (g := fun z ↦ Φ' (e.symm z)) (U₀ ×ˢ U₁),
      setIntegral_prod _ hΦ'_symm.integrableOn]
    congr 1; ext u₀; congr 1; ext us
    simp only [Φ', e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    congr 1; ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]

/-- Continuity of $\lvert f(x) \rvert_p^s$ on $\mathbb{Z}_p^n$ whenever $\mathrm{Re}(s) > 0$. -/
@[continuity]
theorem continuous_norm_intEval_cpow {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) {s : ℂ} (hs : 0 < s.re) :
    Continuous (fun x : Fin n → ℤ_[p] ↦ ((‖intEval f x‖ : ℂ) ^ s)) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  by_cases h0 : intEval f x₀ = 0
  · rw [ContinuousAt, h0, norm_zero, Complex.ofReal_zero, Complex.zero_cpow (by
      intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs)]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hrpow : Tendsto (fun x : Fin n → ℤ_[p] ↦ ‖intEval f x‖ ^ s.re)
        (𝓝 x₀) (𝓝 (‖intEval f x₀‖ ^ s.re)) :=
      ((continuous_norm.comp (continuous_intEval f)).continuousAt (x := x₀)).rpow_const
        (p := s.re) (Or.inr hs.le)
    rw [h0, norm_zero, Real.zero_rpow hs.ne'] at hrpow
    refine (Metric.tendsto_nhds.mp hrpow ε hε).mono fun x hx ↦ ?_
    rw [dist_zero_right] at hx ⊢
    by_cases hx0 : ‖intEval f x‖ = 0
    · have h0s : ((0 : ℂ) ^ s) = 0 := Complex.zero_cpow (by
        intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs)
      simpa [hx0, h0s] using hε
    · have hpos : 0 < ‖intEval f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simpa [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] using hx
  · refine (Complex.continuousAt_ofReal_cpow_const ‖intEval f x₀‖ s
      (Or.inl hs)).comp (f := fun x ↦ ‖intEval f x‖)
      ((continuous_norm.comp (continuous_intEval f)).continuousAt (x := x₀))

/-- Integrability of $\lvert f(x) \rvert_p^s$ on $\mathbb{Z}_p^n$ whenever $\mathrm{Re}(s) > 0$. -/
theorem integrable_norm_intEval_cpow {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : Fin n → ℤ_[p] ↦ ((‖intEval f x‖ : ℂ) ^ s)) (padicIntVecMeasure p n) :=
  (continuous_norm_intEval_cpow f hs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Igusa's local zeta function $Z_p(f; s) = \int_{\mathbb{Z}_p^n} \lvert f(x) \rvert_p^s \,
d\mu_n(x)$ for $f \in \mathbb{Z}_p\{X_1, \dots, X_n\}$ and $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 0$. -/
noncomputable def igusaZeta {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) (s : ℂ) : ℂ :=
  ∫ x : Fin n → ℤ_[p], ((‖intEval f x‖ : ℂ) ^ s) ∂(padicIntVecMeasure p n)

/-- Decomposition of Igusa's local zeta function as a sum over valuation shells
$W_k = \{x \in \mathbb{Z}_p^n : \forall i,\, \lvert x_i \rvert_p = p^{-k_i}\}$
($k \in \mathbb{N}^n$). -/
theorem igusaZeta_eq_tsum_valuationShell {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : IntRestrictedSeries p n) {s : ℂ} (hs : 0 < s.re) :
    igusaZeta f s =
      ∑' k : Fin n → ℕ,
        ∫ x in valuationShell p k, ((‖intEval f x‖ : ℂ) ^ s) ∂(padicIntVecMeasure p n) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hzero_one : padicIntHaar p ({0} : Set ℤ_[p]) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
    rw [zero_add]
    have hlt : ((p : ENNReal))⁻¹ < 1 :=
      ENNReal.inv_lt_one.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have htend : Tendsto (fun m : ℕ ↦ ((p ^ m : ℕ) : ENNReal)⁻¹) atTop (𝓝 0) := by
      simpa [ENNReal.inv_pow] using ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    have hsub0 : ({0} : Set ℤ_[p]) ⊆ {x : ℤ_[p] | ‖x - 0‖ ≤ (p : ℝ) ^ (-(m : ℤ))} := by
      intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx
      simp
    calc
      padicIntHaar p ({0} : Set ℤ_[p])
        ≤ padicIntHaar p {x : ℤ_[p] | ‖x - 0‖ ≤ (p : ℝ) ^ (-(m : ℤ))} := measure_mono hsub0
      _ = ((p ^ m : ℕ) : ENNReal)⁻¹ := padicIntHaar_cosetBall_oneVar p 0 m
      _ ≤ ε := (hm m le_rfl).le
  have hnull : padicIntVecMeasure p n {x : Fin n → ℤ_[p] | ∃ i, x i = 0} = 0 := by
    have hunion : {x : Fin n → ℤ_[p] | ∃ i, x i = 0} =
        ⋃ i : Fin n, Set.pi Set.univ (Function.update (fun _ : Fin n ↦ Set.univ) i {0}) := by
      ext x; simp [Set.mem_pi, Function.update_apply]
    rw [hunion, measure_iUnion_null_iff]
    intro i
    rw [padicIntVecMeasure, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero_one])
  have hmeasW : ∀ k : Fin n → ℕ, MeasurableSet (valuationShell p k) := by
    intro k
    have hpi : valuationShell p k =
        Set.pi Set.univ (fun i : Fin n ↦ Metric.sphere (0 : ℤ_[p]) ((p : ℝ) ^ (-(k i : ℤ)))) := by
      ext x; simp [valuationShell]
    rw [hpi]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isClosed_sphere.measurableSet
  have hdisj : Pairwise (fun k₁ k₂ : Fin n → ℕ ↦
      Disjoint (valuationShell p k₁) (valuationShell p k₂)) := by
    intro k₁ k₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (funext fun i ↦ ?_)
    have h1 := hx₁ i; rw [hx₂ i] at h1
    have h2 : -(k₁ i : ℤ) = -(k₂ i : ℤ) := (zpow_right_inj₀ (by positivity) hp1.ne').mp h1.symm
    omega
  have hcover : (⋃ k : Fin n → ℕ, valuationShell p k) =
      {x : Fin n → ℤ_[p] | ∃ i, x i = 0}ᶜ := by
    ext x
    simp only [Set.mem_iUnion, valuationShell, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists]
    refine ⟨fun ⟨k, hk⟩ i hi ↦ ?_, fun hx ↦ ?_⟩
    · have h1 := hk i; rw [hi, norm_zero] at h1
      exact absurd h1 (ne_of_lt (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _))
    · refine ⟨fun i ↦ (x i).valuation, fun i ↦ ?_⟩
      exact PadicInt.norm_eq_zpow_neg_valuation (hx i)
  have hae : (⋃ k : Fin n → ℕ, valuationShell p k) =ᵐ[padicIntVecMeasure p n] Set.univ := by
    rw [hcover]
    exact Filter.eventuallyEqSet_univ.mpr (compl_mem_ae_iff.mpr hnull)
  rw [igusaZeta, ← setIntegral_univ, ← setIntegral_congr_set hae,
    integral_iUnion hmeasW hdisj (integrable_norm_intEval_cpow f hs).integrableOn]

/-- Exact evaluation of Igusa's local zeta function for a univariate monomial $X^k$
($k \in \mathbb{N}$):
$Z_p(X^k; s) = (1 - p^{-1}) \sum_{l \ge 0} p^{-(ks + 1)l} = \frac{1 - p^{-1}}{1 - p^{-(ks+1)}}$. -/
theorem igusaZeta_monomial_oneVar (p : ℕ) [Fact p.Prime] (k : ℕ)
    {s : ℂ} (hs : 0 < s.re) :
    igusaZeta (TauCeti.MvPowerSeries.polynomialToRestricted (R := ℤ_[p]) (unitRadius 1)
      (MvPolynomial.X (0 : Fin 1) ^ k)) s =
      (1 - (p : ℂ)⁻¹) * ∑' l : ℕ, (p : ℂ) ^ (-((k * l : ℕ) : ℤ) * s - (l : ℤ)) := by
  let f : IntRestrictedSeries p 1 :=
    TauCeti.MvPowerSeries.polynomialToRestricted (R := ℤ_[p]) (unitRadius 1)
      (MvPolynomial.X (0 : Fin 1) ^ k)
  rw [igusaZeta_eq_tsum_valuationShell f hs]
  let e : ℕ ≃ (Fin 1 → ℕ) :=
    { toFun := fun l _ ↦ l
      invFun := fun v ↦ v 0
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ funext fun i ↦ by rw [Subsingleton.elim i 0] }
  rw [← e.tsum_eq]
  rw [← tsum_mul_left]
  congr 1; ext l
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_pos_r : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hval : ∀ x ∈ valuationShell p (e l),
      ((‖intEval f x‖ : ℂ) ^ s) = (p : ℂ) ^ (-((k * l : ℕ) : ℤ) * s) := by
    intro x hx
    have hev : intEval f x = (x 0) ^ k := by
      dsimp only [f]
      rw [intEval, TauCeti.MvPowerSeries.polynomialToRestricted_apply,
        MvPowerSeries.restrictedEval₂_polynomial]
      simp
    rw [hev, norm_pow, hx 0]
    simp only [e, Equiv.coe_fn_mk]
    have hpz : ((p : ℝ) ^ (-(l : ℤ))) ^ k = (p : ℝ) ^ (-((k * l : ℕ) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    rw [hpz, Complex.cpow_def_of_ne_zero (by exact_mod_cast (zpow_pos hp_pos_r _).ne'),
      Complex.cpow_def_of_ne_zero hp_ne]
    congr 1
    have hlog : (((p : ℝ) ^ (-((k * l : ℕ) : ℤ)) : ℝ) : ℂ).log =
        (-((k * l : ℕ) : ℂ)) * (p : ℂ).log := by
      rw [← Complex.ofReal_log (zpow_nonneg hp_pos_r.le _), Real.log_zpow, Complex.ofReal_mul,
        Complex.ofReal_intCast, Complex.ofReal_log hp_pos_r.le, Complex.ofReal_natCast]
      push_cast; ring
    rw [hlog]; push_cast; ring
  rw [setIntegral_congr_fun (by
      have hpi : valuationShell p (e l) =
          Set.pi Set.univ (fun _ : Fin 1 ↦ Metric.sphere (0 : ℤ_[p]) ((p : ℝ) ^ (-(l : ℤ)))) := by
        ext x; simp [valuationShell, e]
      rw [hpi]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isClosed_sphere.measurableSet) hval,
    setIntegral_const]
  have hmeasW : padicIntVecMeasure p 1 (valuationShell p (e l)) =
      ((p ^ l : ℕ) : ENNReal)⁻¹ - ((p ^ (l + 1) : ℕ) : ENNReal)⁻¹ := by
    have hpi : valuationShell p (e l) =
        Set.pi Set.univ (fun _ : Fin 1 ↦ {x : ℤ_[p] | ‖x‖ = (p : ℝ) ^ (-(l : ℤ))}) := by
      ext x; simp [valuationShell, e]
    rw [hpi, padicIntVecMeasure, Measure.pi_pi]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      padicIntHaar_valuationShell_oneVar]
  have hleW : ((p ^ (l + 1) : ℕ) : ENNReal)⁻¹ ≤ ((p ^ l : ℕ) : ENNReal)⁻¹ := by
    gcongr
    · exact (Fact.out : p.Prime).one_lt.le
    · exact Nat.le_succ l
  have hreal : ((padicIntVecMeasure p 1 (valuationShell p (e l))).toReal : ℂ) =
      (1 - (p : ℂ)⁻¹) * (p : ℂ) ^ (-(l : ℤ)) := by
    rw [hmeasW, ENNReal.toReal_sub_of_le hleW (ENNReal.inv_ne_top.mpr (by
      exact_mod_cast (pow_pos (Fact.out : p.Prime).pos l).ne'))]
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast
    rw [pow_succ, mul_inv, zpow_neg, zpow_natCast]
    ring
  have hcpow : (p : ℂ) ^ (-((k * l : ℕ) : ℤ) * s - (l : ℤ)) =
      (p : ℂ) ^ (-((k * l : ℕ) : ℤ) * s) * (p : ℂ) ^ (-(l : ℤ)) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hp_ne]; norm_cast
  simp only [Measure.real, Complex.real_smul, hreal, hcpow]
  ring

end PaperLib.IgusaZeta
