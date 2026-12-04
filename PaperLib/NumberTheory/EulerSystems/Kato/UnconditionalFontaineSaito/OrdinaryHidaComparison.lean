/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.FilteredPhiModule
public import PaperLib.NumberTheory.HidaOrdinaryKlingenCongruence.HidaOrdinaryIdempotent
public import PaperLib.NumberTheory.PadicHodge.FontaineDualExponential

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Ordinary Hida Local Galois Filtration, Crystalline Admissibility, and Bloch–Kato Orthogonality

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
the $p$-ordinary local $p$-adic Hodge and Galois representation structure of a cuspidal newform
$f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ ($k \ge 2$, $v_p(a_p(f)) = 0$) in both the good ordinary
($p \nmid N$) and $p$-ordinary Steinberg / ramified ($p \mid N$) regimes:

1. **Hensel unit-root factorization**: for every prime $p$, $a_p \in \mathbb{Z}_p^\times$, and
   $c \in p\mathbb{Z}_p$ (unifying good ordinary $c = \chi_f(p) p^{k-1}$ and Steinberg/ramified
   $c = 0$), the Hecke polynomial $X^2 - a_p X + c$ admits a unique unit root
   $\alpha_p \in \mathbb{Z}_p^\times$ and complementary root $\beta_p = a_p - \alpha_p$ with
   $v_p(\beta_p) = k - 1$ in the good ordinary case and $\beta_p = 0$ in the Steinberg case.
2. **Upper-triangular local Galois filtration**: exact $G$-equivariant short exact sequence
   $0 \to V^+(\delta_1) \to V(\rho) \to V^-(\delta_2) \to 0$ attached to any twisted $1$-cocycle
   for $(\delta_1, \delta_2)$, matching unramified quotient $\delta_2(\mathrm{Frob}_p) = \alpha_p$,
   ramified subcharacter $\delta_1 = \chi_{\mathrm{cyc}}^{k-1} \cdot \psi_1$, and coboundary
   splitting.
3. **Strongly divisible lattice, Hida ordinary idempotent, and weak admissibility**: explicit
   Fontaine–Laffaille strongly divisible lattice (`StronglyDivisibleLattice p 2`) with Hodge–Tate
   weights $\{0, k - 1\}$ and Mazur endpoint equality $t_N = k - 1 = t_H$, explicit evaluation of
   Hida's ordinary idempotent $e_{\mathrm{ord}} = \lim_{n \to \infty} \varphi^{n!}$ onto the unique
   unit-root line, and weak admissibility for both good ordinary filtered $\varphi$-modules and
   $p$-ordinary Steinberg $(\varphi, N)$-modules for every Mazur $\mathcal{L}$-invariant.
4. **Local Bloch–Kato $H^1_f$ orthogonality**: parametric `BlochKatoComplex` and
   `BlochKatoDuality` constructions proving $H^1_f(V)^\perp = H^1_f(V^*(1))$ across both
   non-exceptional regimes ($\det(1 - \varphi) \neq 0$) and the exceptional split-multiplicative
   Steinberg regime ($a_p = 1$, arbitrary $\mathcal{L}$-invariant $\mathcal{L} \in K$).

## Main definitions

* `ordinaryHeckePoly`, `goodOrdinaryHeckePoly`, `ordinaryUnitRoot`, `ordinaryNonUnitRoot`
* `IsTwistedOneCocycle`, `upperTriangularMat`, `upperTriangularRep`, `ordinarySubLine`
* `ordinaryStronglyDivisibleLattice`, `ordinaryHodgeFiltration`, `ordinaryFrobCLM`
* `steinbergFrobMat`, `steinbergMonodromyMat`, `steinbergHodgeLine`
* `nonExceptionalBlochKatoComplex`, `nonExceptionalBlochKatoDuality`
* `steinbergSplitBlochKatoComplex`, `steinbergSplitBlochKatoDuality`

## Main results

* `exists_unique_unit_root_ordinaryHeckePoly`: Hensel existence and global uniqueness of the unit
  root $\alpha_p \in \mathbb{Z}_p^\times$ and Newton slope split $v_p(\alpha_p) = 0$,
  $v_p(\beta_p) = k - 1$.
* `ordinaryFiltration_exact_equivariant`: exact $G$-equivariant short exact sequence
  $0 \to K(\delta_1) \to \rho \to K(\delta_2) \to 0$.
* `hidaOrdinaryProjector_ordinaryFrob`: closed formula for Hida's ordinary idempotent on the
  ordinary Frobenius lattice, isolating the unit-root line $\mathbb{Z}_p e_0$.
* `ordinary_weaklyAdmissible_iff_hodgeLine_ne_unitRoot` and
  `steinberg_semistable_weaklyAdmissible_all_LInvariant`: explicit weak admissibility for good
  ordinary and Steinberg filtered $(\varphi, N)$-modules.
* `ordinary_blochKato_orthogonality_all`: unified local Bloch–Kato $H^1_f$ orthogonality across
  all ordinary newform regimes.

## References

* H. Hida, *Galois representations into $\mathrm{GL}_2(\mathbb{Z}_p[[X]])$ attached to ordinary
  cusp forms*, Invent. Math. **85** (1986), 545–613.
* A. Wiles, *On ordinary $\lambda$-adic representations associated to modular forms*, Invent.
  Math. **94** (1988), 529–573, Theorem 2.1.4 and Theorem 2.2.2.
* J.-M. Fontaine and G. Laffaille, *Construction de représentations $p$-adiques*, Ann. Sci. ÉNS
  **15** (1982), 547–608.
* S. Bloch and K. Kato, *$L$-functions and Tamagawa numbers of motives*, The Grothendieck
  Festschrift, Vol. I, Birkhäuser (1990), 333–400, Proposition 3.8.
* B. Mazur, J. Tate, and J. Teitelbaum, *On $p$-adic analogues of the conjectures of Birch and
  Swinnerton-Dyer*, Invent. Math. **84** (1986), 1–48.
-/

public section

noncomputable section

open Filter Matrix Polynomial Topology
open PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille
open HidaOrdinary
open PadicHodge.FontaineDualExponential

namespace PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito

/-! ### 1. Hensel Unit-Root Extraction for Ordinary Hecke Polynomials -/

section OrdinaryHeckeHensel

variable {p : ℕ} [Fact p.Prime]

private theorem padicInt_norm_add_eq_right {x y : ℤ_[p]} (hlt : ‖x‖ < ‖y‖) :
    ‖x + y‖ = ‖y‖ := by
  have hle1 : ‖x + y‖ ≤ ‖y‖ :=
    (PadicInt.nonarchimedean x y).trans (max_le (le_of_lt hlt) le_rfl)
  have hle2 : ‖y‖ ≤ max ‖x + y‖ ‖-x‖ := by
    simpa [add_sub_cancel_left] using PadicInt.nonarchimedean (x + y) (-x)
  rw [norm_neg] at hle2
  rcases le_max_iff.mp hle2 with h1 | h2
  · exact le_antisymm hle1 h1
  · exact absurd h2 (not_le_of_gt hlt)

private theorem padicInt_valuation_eq_zero_of_isUnit {x : ℤ_[p]} (hx : IsUnit x) :
    x.valuation = 0 := by
  have hn1 : ‖x‖ = 1 := PadicInt.isUnit_iff.mp hx
  have hne : x ≠ 0 := fun h ↦ by simp [h] at hn1
  rw [PadicInt.norm_eq_zpow_neg_valuation hne] at hn1
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  by_contra hval
  exact ne_of_lt (zpow_lt_one_of_neg₀ hp1 (by omega : (-(x.valuation : ℤ)) < 0)) hn1

/-- The quadratic local Hecke polynomial $X^2 - a_p X + c \in \mathbb{Z}_p[X]$. -/
@[expose] def ordinaryHeckePoly (a_p c : ℤ_[p]) : Polynomial ℤ_[p] :=
  X ^ 2 - C a_p * X + C c

/-- Good-prime weight-$k$ Hecke polynomial $X^2 - a_p X + \chi_p p^{k-1} \in \mathbb{Z}_p[X]$. -/
@[expose] def goodOrdinaryHeckePoly (k : ℕ) (a_p χ_p : ℤ_[p]) : Polynomial ℤ_[p] :=
  ordinaryHeckePoly a_p (χ_p * (p : ℤ_[p]) ^ (k - 1))

/-- Evaluation of `ordinaryHeckePoly a_p c` at any $x \in \mathbb{Z}_p$. -/
@[simp] theorem eval_ordinaryHeckePoly (a_p c x : ℤ_[p]) :
    (ordinaryHeckePoly a_p c).eval x = x ^ 2 - a_p * x + c := by
  simp [ordinaryHeckePoly]

/-- Formal derivative of `ordinaryHeckePoly a_p c` is $2 X - a_p$. -/
theorem derivative_ordinaryHeckePoly (a_p c : ℤ_[p]) :
    (ordinaryHeckePoly a_p c).derivative = C (2 : ℤ_[p]) * X - C a_p := by
  simp only [ordinaryHeckePoly, derivative_add, derivative_sub, derivative_pow, derivative_X,
    derivative_C, derivative_mul, Nat.cast_ofNat, mul_one, zero_mul, zero_add, add_zero]
  ring

/-- **Hensel Unit-Root Factorization Theorem**: for any prime $p$ (including $p = 2$), any
$p$-ordinary eigenvalue $a_p \in \mathbb{Z}_p^\times$, and any $c \in p\mathbb{Z}_p$
($\|c\|_p < 1$), $X^2 - a_p X + c$ has a unique unit root $\alpha_p \in \mathbb{Z}_p^\times$. -/
theorem exists_unique_unit_root_ordinaryHeckePoly {a_p c : ℤ_[p]}
    (ha : IsUnit a_p) (hc : ‖c‖ < 1) :
    ∃! α_p : ℤ_[p], IsUnit α_p ∧ (ordinaryHeckePoly a_p c).eval α_p = 0 := by
  have ha_norm : ‖a_p‖ = 1 := PadicInt.isUnit_iff.mp ha
  have hF_a : (ordinaryHeckePoly a_p c).aeval a_p = c := by
    change (ordinaryHeckePoly a_p c).eval a_p = c; rw [eval_ordinaryHeckePoly]; ring
  have hF'_a : (ordinaryHeckePoly a_p c).derivative.aeval a_p = a_p := by
    change (ordinaryHeckePoly a_p c).derivative.eval a_p = a_p
    rw [derivative_ordinaryHeckePoly]
    simp only [eval_sub, eval_mul, eval_C, eval_X]; ring
  have hnorm : ‖(ordinaryHeckePoly a_p c).aeval a_p‖ <
      ‖(ordinaryHeckePoly a_p c).derivative.aeval a_p‖ ^ 2 := by
    rw [hF_a, hF'_a, ha_norm, one_pow]; exact hc
  obtain ⟨α_p, hroot, hdist, _, huniq⟩ := hensels_lemma hnorm
  rw [hF'_a, ha_norm] at hdist huniq
  have hα_unit : IsUnit α_p := by
    rw [PadicInt.isUnit_iff, show α_p = (α_p - a_p) + a_p by ring,
      padicInt_norm_add_eq_right (ha_norm.symm ▸ hdist), ha_norm]
  refine ⟨α_p, ⟨hα_unit, hroot⟩, ?_⟩
  rintro z ⟨hz_unit, hz_root⟩
  have hprod : z * (z - a_p) = -c := by
    rw [eval_ordinaryHeckePoly] at hz_root; linear_combination hz_root
  have hz_dist : ‖z - a_p‖ < 1 := by
    have hn := congrArg norm hprod
    rw [norm_mul, PadicInt.isUnit_iff.mp hz_unit, one_mul, norm_neg] at hn
    exact hn ▸ hc
  exact huniq z hz_root hz_dist

/-- The unique $p$-adic unit root $\alpha_p \in \mathbb{Z}_p^\times$ of $X^2 - a_p X + c$. -/
def ordinaryUnitRoot {a_p c : ℤ_[p]} (ha : IsUnit a_p) (hc : ‖c‖ < 1) : ℤ_[p] :=
  (exists_unique_unit_root_ordinaryHeckePoly ha hc).choose

/-- The complementary non-unit root $\beta_p := a_p - \alpha_p \in p\mathbb{Z}_p$. -/
def ordinaryNonUnitRoot {a_p c : ℤ_[p]} (ha : IsUnit a_p) (hc : ‖c‖ < 1) : ℤ_[p] :=
  a_p - ordinaryUnitRoot ha hc

/-- `ordinaryUnitRoot ha hc` is a $p$-adic unit. -/
theorem ordinaryUnitRoot_isUnit {a_p c : ℤ_[p]} (ha : IsUnit a_p) (hc : ‖c‖ < 1) :
    IsUnit (ordinaryUnitRoot ha hc) :=
  (exists_unique_unit_root_ordinaryHeckePoly ha hc).choose_spec.1.1

/-- `ordinaryUnitRoot ha hc` is a root of $X^2 - a_p X + c$. -/
theorem eval_ordinaryUnitRoot {a_p c : ℤ_[p]} (ha : IsUnit a_p) (hc : ‖c‖ < 1) :
    (ordinaryHeckePoly a_p c).eval (ordinaryUnitRoot ha hc) = 0 :=
  (exists_unique_unit_root_ordinaryHeckePoly ha hc).choose_spec.1.2

/-- Global uniqueness: every unit root of $X^2 - a_p X + c$ equals `ordinaryUnitRoot ha hc`. -/
theorem ordinaryUnitRoot_unique {a_p c z : ℤ_[p]} (ha : IsUnit a_p) (hc : ‖c‖ < 1)
    (hz : IsUnit z) (hroot : (ordinaryHeckePoly a_p c).eval z = 0) :
    z = ordinaryUnitRoot ha hc :=
  (exists_unique_unit_root_ordinaryHeckePoly ha hc).choose_spec.2 z ⟨hz, hroot⟩

/-- Sum of roots: $\alpha_p + \beta_p = a_p$. -/
theorem ordinaryUnitRoot_add_nonUnitRoot {a_p c : ℤ_[p]} (ha : IsUnit a_p) (hc : ‖c‖ < 1) :
    ordinaryUnitRoot ha hc + ordinaryNonUnitRoot ha hc = a_p := by
  simp [ordinaryNonUnitRoot]

/-- Product of roots: $\alpha_p \beta_p = c$. -/
theorem ordinaryUnitRoot_mul_nonUnitRoot {a_p c : ℤ_[p]} (ha : IsUnit a_p) (hc : ‖c‖ < 1) :
    ordinaryUnitRoot ha hc * ordinaryNonUnitRoot ha hc = c := by
  have hroot := eval_ordinaryUnitRoot ha hc
  rw [eval_ordinaryHeckePoly] at hroot
  dsimp only [ordinaryNonUnitRoot]
  linear_combination -hroot

/-- Polynomial factorization $X^2 - a_p X + c = (X - \alpha_p)(X - \beta_p)$ over $\mathbb{Z}_p$. -/
theorem ordinaryHeckePoly_eq_mul_roots {a_p c : ℤ_[p]} (ha : IsUnit a_p) (hc : ‖c‖ < 1) :
    ordinaryHeckePoly a_p c =
      (X - C (ordinaryUnitRoot ha hc)) * (X - C (ordinaryNonUnitRoot ha hc)) := by
  have hsum := ordinaryUnitRoot_add_nonUnitRoot ha hc
  have hmul := ordinaryUnitRoot_mul_nonUnitRoot ha hc
  calc
    ordinaryHeckePoly a_p c = X ^ 2 - C (ordinaryUnitRoot ha hc + ordinaryNonUnitRoot ha hc) * X +
        C (ordinaryUnitRoot ha hc * ordinaryNonUnitRoot ha hc) := by rw [hsum, hmul]; rfl
    _ = (X - C (ordinaryUnitRoot ha hc)) * (X - C (ordinaryNonUnitRoot ha hc)) := by
      simp only [map_add, map_mul]; ring

/-- Exact $p$-adic norm of the non-unit root: $\|\beta_p\|_p = \|c\|_p$. -/
theorem norm_ordinaryNonUnitRoot {a_p c : ℤ_[p]} (ha : IsUnit a_p) (hc : ‖c‖ < 1) :
    ‖ordinaryNonUnitRoot ha hc‖ = ‖c‖ := by
  have hmul := congrArg norm (ordinaryUnitRoot_mul_nonUnitRoot ha hc)
  rw [norm_mul, PadicInt.isUnit_iff.mp (ordinaryUnitRoot_isUnit ha hc), one_mul] at hmul
  exact hmul

/-- Strict contraction norm of the non-unit root: $\|\beta_p\|_p < 1$. -/
theorem norm_ordinaryNonUnitRoot_lt_one {a_p c : ℤ_[p]} (ha : IsUnit a_p) (hc : ‖c‖ < 1) :
    ‖ordinaryNonUnitRoot ha hc‖ < 1 :=
  (norm_ordinaryNonUnitRoot ha hc).symm ▸ hc

/-- Norm condition $\|\chi_p p^{k-1}\|_p < 1$ for weight $k \ge 2$ and $\chi_p \in \mathbb{Z}_p$. -/
theorem norm_nebentypus_mul_pow_lt_one {k : ℕ} (hk : 2 ≤ k) (χ_p : ℤ_[p]) :
    ‖χ_p * (p : ℤ_[p]) ^ (k - 1)‖ < 1 := by
  rw [norm_mul, norm_pow, PadicInt.norm_p]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpow_lt : ((p : ℝ)⁻¹) ^ (k - 1) < 1 :=
    pow_lt_one₀ (inv_nonneg.mpr (by positivity)) (inv_lt_one_of_one_lt₀ hp1) (by omega)
  exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one χ_p)) hpow_lt

/-- Exact Newton slopes $\{0, k - 1\}$ in the good $p$-ordinary case ($k \ge 2$,
$a_p, \chi_p \in \mathbb{Z}_p^\times$): $v_p(\alpha_p) = 0$, $\beta_p \neq 0$,
$v_p(\beta_p) = k - 1$, and $\beta_p = \beta_{\mathrm{unr}} p^{k-1}$ with
$\alpha_p \beta_{\mathrm{unr}} = \chi_p$. -/
theorem goodOrdinary_newton_slopes {k : ℕ} (hk : 2 ≤ k) {a_p χ_p : ℤ_[p]}
    (ha : IsUnit a_p) (hχ : IsUnit χ_p) :
    let hc := norm_nebentypus_mul_pow_lt_one (p := p) hk χ_p
    let α_p := ordinaryUnitRoot ha hc
    let β_p := ordinaryNonUnitRoot ha hc
    α_p.valuation = 0 ∧ β_p ≠ 0 ∧ β_p.valuation = k - 1 ∧
      ∃ β_unr : ℤ_[p], IsUnit β_unr ∧ α_p * β_unr = χ_p ∧
        β_p = β_unr * (p : ℤ_[p]) ^ (k - 1) := by
  intro hc α_p β_p
  have hα_u : IsUnit α_p := ordinaryUnitRoot_isUnit ha hc
  have hα_ne : α_p ≠ 0 := fun h ↦ by
    have := PadicInt.isUnit_iff.mp hα_u; simp [h] at this
  obtain ⟨uα, huα⟩ := hα_u
  let β_unr : ℤ_[p] := χ_p * (uα⁻¹ : ℤ_[p]ˣ)
  have hβ_unr_u : IsUnit β_unr := hχ.mul (Units.isUnit uα⁻¹)
  have hβ_unr_ne : β_unr ≠ 0 := fun h ↦ by
    have := PadicInt.isUnit_iff.mp hβ_unr_u; simp [h] at this
  have hα_mul_unr : α_p * β_unr = χ_p := by
    dsimp only [β_unr]
    rw [← huα, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hβ_eq : β_p = β_unr * (p : ℤ_[p]) ^ (k - 1) := by
    apply mul_left_cancel₀ hα_ne
    calc
      α_p * β_p = χ_p * (p : ℤ_[p]) ^ (k - 1) := ordinaryUnitRoot_mul_nonUnitRoot ha hc
      _ = (α_p * β_unr) * (p : ℤ_[p]) ^ (k - 1) := by rw [hα_mul_unr]
      _ = α_p * (β_unr * (p : ℤ_[p]) ^ (k - 1)) := by ring
  have hp_ne : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hβ_ne : β_p ≠ 0 := hβ_eq ▸ mul_ne_zero hβ_unr_ne (pow_ne_zero _ hp_ne)
  have hβ_val : β_p.valuation = k - 1 := by
    rw [hβ_eq, mul_comm, PadicInt.valuation_p_pow_mul (k - 1) β_unr hβ_unr_ne,
      padicInt_valuation_eq_zero_of_isUnit hβ_unr_u, add_zero]
  exact ⟨padicInt_valuation_eq_zero_of_isUnit (ordinaryUnitRoot_isUnit ha hc), hβ_ne, hβ_val,
    β_unr, hβ_unr_u, hα_mul_unr, hβ_eq⟩

/-- In the $p$-ordinary Steinberg / ramified regime ($c = 0$, $a_p \in \mathbb{Z}_p^\times$),
$\alpha_p = a_p$ and $\beta_p = 0$. -/
theorem steinberg_ordinaryUnitRoot_eq {a_p : ℤ_[p]} (ha : IsUnit a_p) :
    let hc : ‖(0 : ℤ_[p])‖ < 1 := by simp
    ordinaryUnitRoot ha hc = a_p ∧ ordinaryNonUnitRoot ha hc = 0 := by
  intro hc
  have hroot : (ordinaryHeckePoly a_p 0).eval a_p = 0 := by rw [eval_ordinaryHeckePoly]; ring
  have hα : a_p = ordinaryUnitRoot ha hc := ordinaryUnitRoot_unique ha hc ha hroot
  exact ⟨hα.symm, by simp [ordinaryNonUnitRoot, ← hα]⟩

end OrdinaryHeckeHensel

/-! ### 2. Exact Upper-Triangular Local Galois Representation Filtration -/

section UpperTriangularGalois

variable {K G : Type*} [Field K] [Group G]

/-- Twisted $1$-cocycle condition $b(gh) = \delta_1(g) b(h) + b(g) \delta_2(h)$ characterizing
upper-triangular matrix homomorphisms $G \to \mathrm{GL}_2(K)$. -/
@[expose] def IsTwistedOneCocycle (δ₁ δ₂ : G →* Kˣ) (b : G → K) : Prop :=
  ∀ g h : G, b (g * h) = (δ₁ g : K) * b h + b g * (δ₂ h : K)

/-- Every twisted $1$-cocycle vanishes at the identity element $1 \in G$. -/
theorem IsTwistedOneCocycle.map_one {δ₁ δ₂ : G →* Kˣ} {b : G → K}
    (hb : IsTwistedOneCocycle δ₁ δ₂ b) : b 1 = 0 := by
  have h := hb 1 1
  rw [mul_one, δ₁.map_one, δ₂.map_one, Units.val_one, one_mul, mul_one] at h
  linear_combination -h

/-- Every coboundary $b(g) = c(\delta_2(g) - \delta_1(g))$ is a twisted $1$-cocycle. -/
theorem isTwistedOneCocycle_coboundary (δ₁ δ₂ : G →* Kˣ) (c : K) :
    IsTwistedOneCocycle δ₁ δ₂ (fun g ↦ c * ((δ₂ g : K) - (δ₁ g : K))) := fun g h ↦ by
  simp only [map_mul, Units.val_mul]; ring

/-- The $2 \times 2$ upper-triangular matrix
$\begin{pmatrix} \delta_1(g) & b(g) \\ 0 & \delta_2(g) \end{pmatrix}$. -/
@[expose] def upperTriangularMat (δ₁ δ₂ : G →* Kˣ) (b : G → K) (g : G) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![(δ₁ g : K), b g], ![0, (δ₂ g : K)]]

/-- Multiplicativity of `upperTriangularMat` under the twisted $1$-cocycle law. -/
theorem upperTriangularMat_mul {δ₁ δ₂ : G →* Kˣ} {b : G → K}
    (hb : IsTwistedOneCocycle δ₁ δ₂ b) (g h : G) :
    upperTriangularMat δ₁ δ₂ b (g * h) =
      upperTriangularMat δ₁ δ₂ b g * upperTriangularMat δ₁ δ₂ b h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperTriangularMat, Matrix.mul_apply, Fin.sum_univ_two, hb g h]

/-- Identity law for `upperTriangularMat` under the twisted $1$-cocycle law. -/
theorem upperTriangularMat_one {δ₁ δ₂ : G →* Kˣ} {b : G → K}
    (hb : IsTwistedOneCocycle δ₁ δ₂ b) :
    upperTriangularMat δ₁ δ₂ b 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperTriangularMat, hb.map_one]

/-- Trace of `upperTriangularMat` equals $\delta_1(g) + \delta_2(g)$. -/
theorem upperTriangularMat_trace (δ₁ δ₂ : G →* Kˣ) (b : G → K) (g : G) :
    (upperTriangularMat δ₁ δ₂ b g).trace = (δ₁ g : K) + (δ₂ g : K) := by
  simp [upperTriangularMat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

/-- Determinant of `upperTriangularMat` equals $\delta_1(g) \delta_2(g)$. -/
theorem upperTriangularMat_det (δ₁ δ₂ : G →* Kˣ) (b : G → K) (g : G) :
    (upperTriangularMat δ₁ δ₂ b g).det = (δ₁ g : K) * (δ₂ g : K) := by
  simp [upperTriangularMat, Matrix.det_fin_two]

/-- Characteristic polynomial of `upperTriangularMat` factors as
$(X - \delta_1(g))(X - \delta_2(g))$. -/
theorem upperTriangularMat_charpoly (δ₁ δ₂ : G →* Kˣ) (b : G → K) (g : G) :
    (upperTriangularMat δ₁ δ₂ b g).charpoly =
      (X - C (δ₁ g : K)) * (X - C (δ₂ g : K)) := by
  rw [Matrix.charpoly_fin_two, upperTriangularMat_trace, upperTriangularMat_det]
  simp only [map_add, map_mul]; ring

/-- Genuine $2$-dimensional upper-triangular representation $\rho : G \to \mathrm{End}_K(K^2)$
attached to characters $(\delta_1, \delta_2)$ and a twisted $1$-cocycle $b$. -/
@[expose] def upperTriangularRep (δ₁ δ₂ : G →* Kˣ) (b : G → K)
    (hb : IsTwistedOneCocycle δ₁ δ₂ b) : Representation K G (Fin 2 → K) where
  toFun g := Matrix.toLin' (upperTriangularMat δ₁ δ₂ b g)
  map_one' := by rw [upperTriangularMat_one hb, Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [upperTriangularMat_mul hb g h, Matrix.toLin'_mul]; rfl

/-- Explicit coordinate action of `upperTriangularRep δ₁ δ₂ b hb g` on $v \in K^2$. -/
theorem upperTriangularRep_apply (δ₁ δ₂ : G →* Kˣ) (b : G → K)
    (hb : IsTwistedOneCocycle δ₁ δ₂ b) (g : G) (v : Fin 2 → K) :
    upperTriangularRep δ₁ δ₂ b hb g v =
      ![(δ₁ g : K) * v 0 + b g * v 1, (δ₂ g : K) * v 1] := by
  funext i
  fin_cases i <;>
    simp [upperTriangularRep, upperTriangularMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

end UpperTriangularGalois

section UpperTriangularSubspaces

/-- The $1$-dimensional ordinary subline $V^+ = K e_0 = \{v \in K^2 \mid v_1 = 0\}$. -/
@[expose] def ordinarySubLine (K : Type*) [Field K] : Submodule K (Fin 2 → K) where
  carrier := { v | v 1 = 0 }
  add_mem' {a b} ha hb := by change a 1 + b 1 = 0; rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c v hv := by change c * v 1 = 0; rw [hv, mul_zero]

/-- Membership criterion for `ordinarySubLine K`. -/
@[simp] theorem mem_ordinarySubLine_iff {K : Type*} [Field K] {v : Fin 2 → K} :
    v ∈ ordinarySubLine K ↔ v 1 = 0 := Iff.rfl

/-- Canonical inclusion $\iota : K \hookrightarrow K^2$ onto $V^+ = K e_0$. -/
@[expose] def ordinarySubInclusion (K : Type*) [Field K] : K →ₗ[K] (Fin 2 → K) where
  toFun x := ![x, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

/-- Canonical quotient projection $\pi : K^2 \twoheadrightarrow K$ with kernel $V^+$. -/
@[expose] def ordinaryQuotProj (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] K where
  toFun v := v 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end UpperTriangularSubspaces

section UpperTriangularFiltration

variable {K G : Type*} [Field K] [Group G]

/-- **Exact $G$-equivariant upper-triangular filtration**:
$0 \to K(\delta_1) \xrightarrow{\iota} V(\rho) \xrightarrow{\pi} K(\delta_2) \to 0$ is exact,
$V^+ = \mathrm{range}(\iota) = \ker(\pi)$ is $G$-stable, $\iota$ intertwines $\delta_1$, and
$\pi$ intertwines $\delta_2$. -/
theorem ordinaryFiltration_exact_equivariant (δ₁ δ₂ : G →* Kˣ) (b : G → K)
    (hb : IsTwistedOneCocycle δ₁ δ₂ b) :
    Function.Injective (ordinarySubInclusion K) ∧
      Function.Surjective (ordinaryQuotProj K) ∧
      LinearMap.ker (ordinaryQuotProj K) = LinearMap.range (ordinarySubInclusion K) ∧
      LinearMap.range (ordinarySubInclusion K) = ordinarySubLine K ∧
      (∀ (g : G) (x : K),
        upperTriangularRep δ₁ δ₂ b hb g (ordinarySubInclusion K x) =
          ordinarySubInclusion K ((δ₁ g : K) * x)) ∧
      (∀ (g : G) (v : Fin 2 → K),
        ordinaryQuotProj K (upperTriangularRep δ₁ δ₂ b hb g v) =
          (δ₂ g : K) * ordinaryQuotProj K v) := by
  have hinj : Function.Injective (ordinarySubInclusion K) := fun x y hxy ↦ by
    simpa [ordinarySubInclusion] using congrFun hxy 0
  have hrange : LinearMap.range (ordinarySubInclusion K) = ordinarySubLine K := by
    ext v
    rw [LinearMap.mem_range, mem_ordinarySubLine_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ by simpa [ordinarySubInclusion] using congrFun hx.symm 1, fun hv ↦ ?_⟩
    refine ⟨v 0, funext fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · exact hv.symm
  have hker : LinearMap.ker (ordinaryQuotProj K) = LinearMap.range (ordinarySubInclusion K) := by
    rw [hrange]; ext v; rfl
  refine ⟨hinj, fun y ↦ ⟨![0, y], rfl⟩, hker, hrange, ?_, ?_⟩
  · intro g x
    rw [upperTriangularRep_apply]
    funext i; fin_cases i <;> simp [ordinarySubInclusion]
  · intro g v; rw [upperTriangularRep_apply]; rfl

/-- **Local ordinary character specialization**: with inertia $I \le G$, Frobenius element
$\mathrm{Frob}_p \in G$, cyclotomic character $\chi_{\mathrm{cyc}}$, unramified quotient
$\delta_2$ ($\delta_2(\mathrm{Frob}_p) = \alpha_p$), and ramified subcharacter
$\delta_1 = \chi_{\mathrm{cyc}}^{k-1} \cdot \psi_1$, the quotient is trivial on $I$, the subline
acts on $I$ by $\chi_{\mathrm{cyc}}^{k-1}\psi_1$, and Frobenius trace/determinant match
$(a_p, \chi_p p^{k-1})$. -/
theorem ordinaryFiltration_local_characters {I : Subgroup G} {frob : G} {k : ℕ}
    {χ_cyc ψ₁ δ₁ δ₂ : G →* Kˣ} {b : G → K} (hb : IsTwistedOneCocycle δ₁ δ₂ b)
    (hδ₁ : ∀ g : G, (δ₁ g : K) = (χ_cyc g : K) ^ (k - 1) * (ψ₁ g : K))
    (hδ₂_unr : ∀ σ ∈ I, δ₂ σ = 1)
    {p_val a_p χ_p α_p β_unr : K}
    (hcyc_frob : (χ_cyc frob : K) = p_val)
    (hδ₂_frob : (δ₂ frob : K) = α_p)
    (hψ₁_frob : (ψ₁ frob : K) = β_unr)
    (hsum : α_p + β_unr * p_val ^ (k - 1) = a_p)
    (hmul : α_p * β_unr = χ_p) :
    (∀ σ ∈ I, ∀ v : Fin 2 → K,
      ordinaryQuotProj K (upperTriangularRep δ₁ δ₂ b hb σ v) = ordinaryQuotProj K v) ∧
      (∀ σ ∈ I, ∀ x : K,
        upperTriangularRep δ₁ δ₂ b hb σ (ordinarySubInclusion K x) =
          ordinarySubInclusion K ((χ_cyc σ : K) ^ (k - 1) * (ψ₁ σ : K) * x)) ∧
      (upperTriangularMat δ₁ δ₂ b frob).trace = a_p ∧
      (upperTriangularMat δ₁ δ₂ b frob).det = χ_p * p_val ^ (k - 1) := by
  have hex := ordinaryFiltration_exact_equivariant δ₁ δ₂ b hb
  refine ⟨fun σ hσ v ↦ ?_, fun σ hσ x ↦ ?_, ?_, ?_⟩
  · rw [hex.2.2.2.2.2 σ v, hδ₂_unr σ hσ, Units.val_one, one_mul]
  · rw [hex.2.2.2.2.1 σ x, hδ₁ σ]
  · rw [upperTriangularMat_trace, hδ₁ frob, hcyc_frob, hψ₁_frob, hδ₂_frob]
    linear_combination hsum
  · rw [upperTriangularMat_det, hδ₁ frob, hcyc_frob, hψ₁_frob, hδ₂_frob, ← hmul]; ring

/-- Unipotent basis-change splitting: `upperTriangularMat δ₁ δ₂ b` conjugates via
$\begin{pmatrix} 1 & c \\ 0 & 1 \end{pmatrix}$ to $\delta_1 \oplus \delta_2$ iff
$b(g) = c(\delta_2(g) - \delta_1(g))$. -/
theorem upperTriangularMat_split_iff_coboundary (δ₁ δ₂ : G →* Kˣ) (b : G → K) (c : K) :
    let U : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, c], ![0, 1]]
    let Uinv : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, -c], ![0, 1]]
    (∀ g : G, Uinv * upperTriangularMat δ₁ δ₂ b g * U =
      upperTriangularMat δ₁ δ₂ (fun _ ↦ 0) g) ↔
      ∀ g : G, b g = c * ((δ₂ g : K) - (δ₁ g : K)) := by
  intro U Uinv
  constructor
  · intro h g
    have h01 := congrFun (congrFun (h g) 0) 1
    simp only [U, Uinv, upperTriangularMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
    linear_combination h01
  · intro h g
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Uinv, upperTriangularMat, Matrix.mul_apply, Fin.sum_univ_two, h g]
    ring

end UpperTriangularFiltration

/-! ### 3. Strongly Divisible Lattice, Hida Idempotent, and Hodge Weights -/

section StronglyDivisibleAndHida

variable {p : ℕ} [Fact p.Prime]

/-- Upper-triangular unit Frobenius matrix
$U = \begin{pmatrix} \alpha_p & u \\ 0 & \beta_{\mathrm{unr}} \end{pmatrix}$ over $\mathbb{Z}_p$. -/
@[expose] def ordinaryUnitMatrix (α_p β_unr u : ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  Matrix.of ![![α_p, u], ![0, β_unr]]

/-- Determinant of `ordinaryUnitMatrix α_p β_unr u` equals $\alpha_p \beta_{\mathrm{unr}}$. -/
theorem det_ordinaryUnitMatrix (α_p β_unr u : ℤ_[p]) :
    (ordinaryUnitMatrix α_p β_unr u).det = α_p * β_unr := by
  simp [ordinaryUnitMatrix, Matrix.det_fin_two]

/-- Rank-$2$ Fontaine–Laffaille strongly divisible lattice `StronglyDivisibleLattice p 2` attached
to a good $p$-ordinary newform of weight $k \ge 2$ with Hodge–Tate weights $\{0, k - 1\}$. -/
@[expose] def ordinaryStronglyDivisibleLattice (k : ℕ) (α_p β_unr u : ℤ_[p])
    (hα : IsUnit α_p) (hβ : IsUnit β_unr) : StronglyDivisibleLattice p 2 where
  weights := ![0, k - 1]
  weights_mono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  unitMatrix := ordinaryUnitMatrix α_p β_unr u
  isUnit_det := by rw [det_ordinaryUnitMatrix]; exact hα.mul hβ

/-- Explicit Frobenius matrix of `ordinaryStronglyDivisibleLattice`:
$\varphi = \begin{pmatrix} \alpha_p & u p^{k-1} \\ 0 & \beta_{\mathrm{unr}} p^{k-1} \end{pmatrix}$
over $\mathbb{Z}_p$. -/
theorem ordinaryStronglyDivisibleLattice_frobMatrix (k : ℕ) (α_p β_unr u : ℤ_[p])
    (hα : IsUnit α_p) (hβ : IsUnit β_unr) :
    (ordinaryStronglyDivisibleLattice k α_p β_unr u hα hβ).frobMatrix =
      Matrix.of ![![α_p, u * (p : ℤ_[p]) ^ (k - 1)],
        ![0, β_unr * (p : ℤ_[p]) ^ (k - 1)]] := by
  apply Matrix.ext; intro i j
  change (ordinaryUnitMatrix α_p β_unr u *
    Matrix.diagonal (fun m : Fin 2 ↦ (p : ℤ_[p]) ^ ((![0, k - 1] : Fin 2 → ℕ) m))) i j = _
  fin_cases i <;> fin_cases j <;> simp [ordinaryUnitMatrix, Matrix.mul_diagonal]

/-- Trace, determinant, characteristic polynomial, and Mazur endpoint equality
$t_N(L) = v_p(\det \varphi) = k - 1 = t_H(L)$ for `ordinaryStronglyDivisibleLattice`. -/
theorem ordinaryStronglyDivisibleLattice_invariants (k : ℕ) (α_p β_unr u : ℤ_[p])
    (hα : IsUnit α_p) (hβ : IsUnit β_unr) :
    let L := ordinaryStronglyDivisibleLattice k α_p β_unr u hα hβ
    L.frobMatrix.trace = α_p + β_unr * (p : ℤ_[p]) ^ (k - 1) ∧
      L.frobMatrix.det = (α_p * β_unr) * (p : ℤ_[p]) ^ (k - 1) ∧
      L.frobMatrix.charpoly =
        (X - C α_p) * (X - C (β_unr * (p : ℤ_[p]) ^ (k - 1))) ∧
      L.frobMatrix.det.valuation = k - 1 := by
  intro L
  have hmat := ordinaryStronglyDivisibleLattice_frobMatrix k α_p β_unr u hα hβ
  have htr : L.frobMatrix.trace = α_p + β_unr * (p : ℤ_[p]) ^ (k - 1) := by
    rw [hmat, Matrix.trace_fin_two]; rfl
  have hdet : L.frobMatrix.det = (α_p * β_unr) * (p : ℤ_[p]) ^ (k - 1) := by
    rw [hmat, Matrix.det_fin_two]; simp; ring
  have hcp : L.frobMatrix.charpoly =
      (X - C α_p) * (X - C (β_unr * (p : ℤ_[p]) ^ (k - 1))) := by
    rw [Matrix.charpoly_fin_two, htr, hdet]; simp only [map_add, map_mul]; ring
  have hmazur : L.frobMatrix.det.valuation = k - 1 := by
    rw [L.valuation_det_eq_hodgeNumber, hodgePolygon_self]
    simp [L, ordinaryStronglyDivisibleLattice, Fin.sum_univ_two]
  exact ⟨htr, hdet, hcp, hmazur⟩

/-- The canonical Hodge–Tate decreasing filtration on $K^2$ of weights $\{0, k - 1\}$. -/
@[expose] def ordinaryHodgeFiltration (K : Type*) [Field K] (k : ℕ) :
    PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.DecreasingFiltration K (Fin 2 → K) :=
  coordWeightFiltration K ![0, (k : ℤ) - 1]

/-- Exact Hodge–Tate weights $\{0, k - 1\}$ ($k \ge 2$): graded multiplicities are $1$ at $0$ and
$k - 1$, $0$ elsewhere, Hodge number $t_H = k - 1$, regularity holds, and
$\mathrm{Fil}^{k-1} = K e_1$ is disjoint from the unit-root line $K e_0$. -/
theorem ordinaryHodgeFiltration_weights (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) :
    let F := ordinaryHodgeFiltration K k
    F.HasWeightBounds 0 ((k : ℤ) - 1) ∧
      F.hodgeMult 0 = 1 ∧
      F.hodgeMult ((k : ℤ) - 1) = 1 ∧
      (∀ i : ℤ, i ≠ 0 → i ≠ (k : ℤ) - 1 → F.hodgeMult i = 0) ∧
      F.hodgeNumber 0 ((k : ℤ) - 1) = (k : ℤ) - 1 ∧
      F.IsRegular ∧
      (∀ v : Fin 2 → K, v ∈ F.fil ((k : ℤ) - 1) ↔ v 0 = 0) ∧
      Disjoint (ordinarySubLine K) (F.fil ((k : ℤ) - 1)) := by
  intro F
  have hw_inj : Function.Injective (![(0 : ℤ), (k : ℤ) - 1]) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  have hw_bnd : ∀ j : Fin 2, (0 : ℤ) ≤ (![(0 : ℤ), (k : ℤ) - 1]) j ∧
      (![(0 : ℤ), (k : ℤ) - 1]) j ≤ (k : ℤ) - 1 := fun j ↦ by
    fin_cases j <;> simp <;> omega
  have hwb : F.HasWeightBounds 0 ((k : ℤ) - 1) :=
    coordWeightFiltration_hasWeightBounds K _ (by omega) hw_bnd
  have hm0 : F.hodgeMult 0 = 1 := by
    dsimp only [F, ordinaryHodgeFiltration]
    rw [coordWeightFiltration_hodgeMult]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ (![(0 : ℤ), (k : ℤ) - 1]) j = 0) = {0} := by
      ext j; fin_cases j <;> simp; omega
    rw [hfilt, Finset.card_singleton]
  have hmk : F.hodgeMult ((k : ℤ) - 1) = 1 := by
    dsimp only [F, ordinaryHodgeFiltration]
    rw [coordWeightFiltration_hodgeMult]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦
        (![(0 : ℤ), (k : ℤ) - 1]) j = (k : ℤ) - 1) = {1} := by
      ext j; fin_cases j <;> simp; omega
    rw [hfilt, Finset.card_singleton]
  have hm_other : ∀ i : ℤ, i ≠ 0 → i ≠ (k : ℤ) - 1 → F.hodgeMult i = 0 := fun i hi0 hik ↦ by
    dsimp only [F, ordinaryHodgeFiltration]
    rw [coordWeightFiltration_hodgeMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; fin_cases j <;> simp [hi0.symm, hik.symm]
  have hnum : F.hodgeNumber 0 ((k : ℤ) - 1) = (k : ℤ) - 1 := by
    dsimp only [F, ordinaryHodgeFiltration]
    rw [coordWeightFiltration_hodgeNumber K _ hw_bnd]; simp [Fin.sum_univ_two]
  have hfil : ∀ v : Fin 2 → K, v ∈ F.fil ((k : ℤ) - 1) ↔ v 0 = 0 := fun v ↦ by
    change (∀ j : Fin 2, (![(0 : ℤ), (k : ℤ) - 1]) j < (k : ℤ) - 1 → v j = 0) ↔ v 0 = 0
    exact ⟨fun hv ↦ hv 0 (by simp; omega), fun hv0 j hj ↦ by
      fin_cases j
      · exact hv0
      · simp at hj⟩
  have hdisj : Disjoint (ordinarySubLine K) (F.fil ((k : ℤ) - 1)) := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    funext i; fin_cases i
    · exact (hfil v).mp hv2
    · exact mem_ordinarySubLine_iff.mp hv1
  exact ⟨hwb, hm0, hmk, hm_other, hnum, coordWeightFiltration_isRegular_of_injective K hw_inj,
    hfil, hdisj⟩

/-- Every $\mathbb{Z}_p$-linear endomorphism on $\mathbb{Z}_p^2$ is profinitely locally finite
in the sense of `HidaOrdinary.IsProfinitelyLocallyFinite`. -/
theorem isProfinitelyLocallyFinite_fin2_padicInt (u : (Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 2 → ℤ_[p])) :
    IsProfinitelyLocallyFinite ℤ_[p] u := by
  refine ⟨⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩⟩
  · rw [Metric.mem_nhds_iff] at hs
    rcases hs with ⟨ε, hε, hball⟩
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    let I : Submodule ℤ_[p] ℤ_[p] := Ideal.span {(p : ℤ_[p]) ^ n}
    let V : Submodule ℤ_[p] (Fin 2 → ℤ_[p]) :=
      { carrier := { v | ∀ i : Fin 2, v i ∈ I }
        add_mem' := fun ha hb i ↦ I.add_mem (ha i) (hb i)
        zero_mem' := fun _ ↦ I.zero_mem
        smul_mem' := fun c v hv i ↦ I.smul_mem c (hv i) }
    refine ⟨V, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hI_open : IsOpen (I : Set ℤ_[p]) := by
        have hI_eq : (I : Set ℤ_[p]) = Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
          ext x
          simpa [I, Metric.mem_closedBall, dist_zero_right] using
            (PadicInt.norm_le_pow_iff_mem_span_pow x n).symm
        rw [hI_eq]
        exact IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p])
          (zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _).ne'
      have hV_eq : (V : Set (Fin 2 → ℤ_[p])) =
          (fun v : Fin 2 → ℤ_[p] ↦ v 0) ⁻¹' (I : Set ℤ_[p]) ∩
            (fun v : Fin 2 → ℤ_[p] ↦ v 1) ⁻¹' (I : Set ℤ_[p]) := by
        ext v
        change (∀ i : Fin 2, v i ∈ I) ↔ v 0 ∈ I ∧ v 1 ∈ I
        exact Fin.forall_fin_two
      rw [hV_eq]
      exact (hI_open.preimage (continuous_apply 0)).inter (hI_open.preimage (continuous_apply 1))
    · let q : (Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 2 → ℤ_[p] ⧸ I) :=
        { toFun := fun v i ↦ I.mkQ (v i)
          map_add' := fun _ _ ↦ funext fun _ ↦ map_add I.mkQ _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul I.mkQ _ _ }
      have hker : LinearMap.ker q = V := by
        ext v
        rw [LinearMap.mem_ker, funext_iff]
        exact forall_congr' fun i ↦ Submodule.Quotient.mk_eq_zero I
      have hsurj : Function.Surjective q := fun f ↦ by
        obtain ⟨x0, hx0⟩ := I.mkQ_surjective (f 0)
        obtain ⟨x1, hx1⟩ := I.mkQ_surjective (f 1)
        refine ⟨![x0, x1], funext fun i ↦ ?_⟩
        fin_cases i
        · exact hx0
        · exact hx1
      have _ : Finite (ℤ_[p] ⧸ I) :=
        Finite.of_equiv _ (PadicInt.quotientSpanPowEquivZMod n).toEquiv.symm
      exact Finite.of_equiv (Fin 2 → ℤ_[p] ⧸ I)
        ((Submodule.quotEquivOfEq _ _ hker.symm).trans
          (q.quotKerEquivOfSurjective hsurj)).toEquiv.symm
    · intro v hv i
      have hmem : ∀ j : Fin 2, ∃ c : ℤ_[p], v j = (p : ℤ_[p]) ^ n * c := fun j ↦
        Ideal.mem_span_singleton.mp (hv j)
      choose c hc using hmem
      have hv_eq : v = (p : ℤ_[p]) ^ n • c := funext hc
      rw [hv_eq, map_smul, Pi.smul_apply, smul_eq_mul]
      exact Ideal.mem_span_singleton.mpr ⟨u c i, rfl⟩
    · intro v hv
      apply hball
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖v‖ ≤ (p : ℝ) ^ (-n : ℤ) :=
        (pi_norm_le_iff_of_nonneg (zpow_nonneg (Nat.cast_nonneg p) _)).mpr fun i ↦
          (PadicInt.norm_le_pow_iff_mem_span_pow (v i) n).mpr (hv i)
      exact lt_of_le_of_lt hle hn
  · rintro ⟨V, ⟨hVo, _, _⟩, hVs⟩
    exact Filter.mem_of_superset (hVo.mem_nhds V.zero_mem) hVs

/-- Continuous $\mathbb{Z}_p$-linear Frobenius endomorphism on $\mathbb{Z}_p^2$ attached to
$\begin{pmatrix} \alpha_p & w \\ 0 & \beta_p \end{pmatrix}$. -/
@[expose] def ordinaryFrobCLM (α_p β_p w : ℤ_[p]) :
    (Fin 2 → ℤ_[p]) →L[ℤ_[p]] (Fin 2 → ℤ_[p]) where
  toLinearMap := Matrix.toLin' (Matrix.of ![![α_p, w], ![0, β_p]])
  cont := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · dsimp only
      have h0 : (fun v : Fin 2 → ℤ_[p] ↦
          (Matrix.toLin' (Matrix.of ![![α_p, w], ![0, β_p]])).toFun v 0) =
          fun v ↦ α_p * v 0 + w * v 1 := funext fun v ↦ by
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, h0]
      exact (continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1))
    · dsimp only
      have h1 : (fun v : Fin 2 → ℤ_[p] ↦
          (Matrix.toLin' (Matrix.of ![![α_p, w], ![0, β_p]])).toFun v 1) =
          fun v ↦ β_p * v 1 := funext fun v ↦ by
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, h1]
      exact continuous_const.mul (continuous_apply 1)

/-- Pointwise evaluation of `ordinaryFrobCLM α_p β_p w`. -/
@[simp] theorem ordinaryFrobCLM_apply (α_p β_p w : ℤ_[p]) (v : Fin 2 → ℤ_[p]) :
    ordinaryFrobCLM α_p β_p w v = ![α_p * v 0 + w * v 1, β_p * v 1] := by
  funext i
  fin_cases i <;>
    simp [ordinaryFrobCLM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem tendsto_unit_pow_factorial_one {α : ℤ_[p]} (hα : IsUnit α) :
    Tendsto (fun n : ℕ ↦ α ^ Nat.factorial n) atTop (𝓝 (1 : ℤ_[p])) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  let N := Fintype.card (ZMod (p ^ m))ˣ
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  rcases Nat.dvd_factorial Fintype.card_pos hn with ⟨q, hq⟩
  let e := PadicInt.quotientSpanPowEquivZMod (p := p) m
  let toZ : ℤ_[p] →+* ZMod (p ^ m) :=
    e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}))
  obtain ⟨u, hu_eq⟩ := hα.map toZ
  have htoZ : toZ (α ^ Nat.factorial n - 1) = 0 := by
    rw [map_sub, map_pow, map_one, ← hu_eq, hq, pow_mul, ← Units.val_pow_eq_pow_val,
      pow_card_eq_one, Units.val_one, one_pow, sub_self]
  have hmem : α ^ Nat.factorial n - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ m} :=
    Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (by simpa [toZ] using htoZ))
  exact lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mpr hmem) hm

private theorem isUnit_sub_of_isUnit_of_norm_lt_one {α β : ℤ_[p]}
    (hα : IsUnit α) (hβ : ‖β‖ < 1) : IsUnit (β - α) := by
  rw [PadicInt.isUnit_iff, sub_eq_add_neg]
  have hlt : ‖β‖ < ‖-α‖ := by rw [norm_neg, PadicInt.isUnit_iff.mp hα]; exact hβ
  rw [padicInt_norm_add_eq_right hlt, norm_neg, PadicInt.isUnit_iff.mp hα]

/-- **Hida Ordinary Idempotent Formula on Ordinary Crystalline Lattices**: for
$\alpha_p \in \mathbb{Z}_p^\times$, $\beta_p \in p\mathbb{Z}_p$, and $w \in \mathbb{Z}_p$,
letting $\gamma := w (\beta_p - \alpha_p)^{-1} \in \mathbb{Z}_p$, Hida's ordinary idempotent
$e_{\mathrm{ord}} = \lim_{n \to \infty} \varphi^{n!}$ acts on $\mathbb{Z}_p^2$ by
$e_{\mathrm{ord}}(x, y) = (x - \gamma y, 0)$. Its image `ordinarySubmodule ℤ_[p] φ` is the
unit-root line $\mathbb{Z}_p e_0$, complementing
$\ker(e_{\mathrm{ord}}) = \mathbb{Z}_p (\gamma, 1)$. -/
theorem hidaOrdinaryProjector_ordinaryFrob {α_p β_p : ℤ_[p]} (w : ℤ_[p])
    (hα : IsUnit α_p) (hβ : ‖β_p‖ < 1) :
    let φ := ordinaryFrobCLM α_p β_p w
    have : IsProfinitelyLocallyFinite ℤ_[p] (φ : (Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 2 → ℤ_[p])) :=
      isProfinitelyLocallyFinite_fin2_padicInt _
    ∃ γ : ℤ_[p], (β_p - α_p) * γ = w ∧
      (∀ v : Fin 2 → ℤ_[p],
        hidaOrdinaryProjector ℤ_[p] φ v = ![v 0 - γ * v 1, 0]) ∧
      (∀ v : Fin 2 → ℤ_[p],
        v ∈ ordinarySubmodule ℤ_[p] φ ↔ v 1 = 0) ∧
      (∀ v : Fin 2 → ℤ_[p],
        v ∈ (hidaOrdinaryProjector ℤ_[p] φ : (Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 2 → ℤ_[p])).ker ↔
          v 0 = γ * v 1) := by
  intro φ _
  obtain ⟨u, hu⟩ := isUnit_sub_of_isUnit_of_norm_lt_one hα hβ
  let γ : ℤ_[p] := (u⁻¹ : ℤ_[p]ˣ) * w
  have hγ : (β_p - α_p) * γ = w := by
    dsimp only [γ]
    rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hiter : ∀ (n : ℕ) (v : Fin 2 → ℤ_[p]),
      ((φ : (Fin 2 → ℤ_[p]) → (Fin 2 → ℤ_[p]))^[n]) v =
        ![α_p ^ n * (v 0 - γ * v 1) + β_p ^ n * (γ * v 1), β_p ^ n * v 1] := by
    intro n v
    induction n with
    | zero => funext i; fin_cases i <;> simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, ordinaryFrobCLM_apply]
      funext i
      fin_cases i
      · change α_p * (α_p ^ n * (v 0 - γ * v 1) + β_p ^ n * (γ * v 1)) + w * (β_p ^ n * v 1) =
          α_p ^ (n + 1) * (v 0 - γ * v 1) + β_p ^ (n + 1) * (γ * v 1)
        have hw : α_p * γ + w = β_p * γ := by linear_combination -hγ
        calc
          α_p * (α_p ^ n * (v 0 - γ * v 1) + β_p ^ n * (γ * v 1)) + w * (β_p ^ n * v 1) =
              α_p ^ (n + 1) * (v 0 - γ * v 1) + β_p ^ n * ((α_p * γ + w) * v 1) := by ring
          _ = α_p ^ (n + 1) * (v 0 - γ * v 1) + β_p ^ n * ((β_p * γ) * v 1) := by rw [hw]
          _ = α_p ^ (n + 1) * (v 0 - γ * v 1) + β_p ^ (n + 1) * (γ * v 1) := by ring
      · change β_p * (β_p ^ n * v 1) = β_p ^ (n + 1) * v 1; ring
  have hproj : ∀ v : Fin 2 → ℤ_[p],
      hidaOrdinaryProjector ℤ_[p] φ v = ![v 0 - γ * v 1, 0] := fun v ↦ by
    have hfac_atTop : Tendsto Nat.factorial atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (Nat.self_le_factorial n)⟩
    have hα_t := tendsto_unit_pow_factorial_one hα
    have hβ_t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hβ).comp hfac_atTop
    have ht0 : Tendsto (fun n : ℕ ↦
        α_p ^ Nat.factorial n * (v 0 - γ * v 1) + β_p ^ Nat.factorial n * (γ * v 1))
        atTop (𝓝 (v 0 - γ * v 1)) := by
      simpa [one_mul, zero_mul, add_zero] using
        (hα_t.mul_const (v 0 - γ * v 1)).add (hβ_t.mul_const (γ * v 1))
    have ht1 : Tendsto (fun n : ℕ ↦ β_p ^ Nat.factorial n * v 1) atTop (𝓝 (0 : ℤ_[p])) := by
      simpa [zero_mul] using hβ_t.mul_const (v 1)
    have ht : Tendsto (fun n : ℕ ↦
        ((φ : (Fin 2 → ℤ_[p]) → (Fin 2 → ℤ_[p]))^[Nat.factorial n]) v)
        atTop (𝓝 (![v 0 - γ * v 1, 0])) := by
      rw [tendsto_pi_nhds]; intro i; simp only [hiter]
      fin_cases i
      · exact ht0
      · exact ht1
    exact tendsto_nhds_unique (tendsto_iterate_factorial_hidaOrdinaryProjector ℤ_[p] φ v) ht
  refine ⟨γ, hγ, hproj, ?_, ?_⟩
  · intro v
    rw [mem_ordinarySubmodule_iff, hproj]
    refine ⟨fun h ↦ by simpa using (congrFun h 1).symm, fun hv1 ↦ funext fun i ↦ ?_⟩
    fin_cases i
    · simp [hv1]
    · exact hv1.symm
  · intro v
    rw [LinearMap.mem_ker]
    change hidaOrdinaryProjector ℤ_[p] φ v = 0 ↔ v 0 = γ * v 1
    rw [hproj]
    refine ⟨fun h ↦ sub_eq_zero.mp (by simpa using congrFun h 0), fun h0 ↦ funext fun i ↦ ?_⟩
    fin_cases i
    · simp [h0]
    · rfl

end StronglyDivisibleAndHida

/-! ### 4. Weak Admissibility (Good Ordinary & Steinberg with $\mathcal{L}$-Invariant) -/

section WeakAdmissibilityOrdinary

variable {K : Type*} [Field K]

/-- Induced Hodge endpoint $t_H(W)$ of a subspace $W \le K^2$ relative to a weight-$k$ Hodge
filtration with $\mathrm{Fil}^0 = K^2$, $\mathrm{Fil}^1 = \cdots = \mathrm{Fil}^{k-1} = H$, and
$\mathrm{Fil}^k = 0$. -/
@[expose] def twoStepSubspaceHodge (k : ℕ) (H W : Submodule K (Fin 2 → K)) : ℤ :=
  ((k : ℤ) - 1) * (Module.finrank K (W ⊓ H : Submodule K (Fin 2 → K)) : ℤ)

/-- For a $1$-dimensional Hodge line $H$ and $1$-dimensional subspace $W \le K^2$,
$t_H(W) = k - 1$ if $W = H$ and $t_H(W) = 0$ if $W \neq H$. -/
theorem twoStepSubspaceHodge_of_finrank_one {k : ℕ} {H W : Submodule K (Fin 2 → K)}
    (hH : Module.finrank K H = 1) (hW : Module.finrank K W = 1) :
    twoStepSubspaceHodge k H W = if W = H then (k : ℤ) - 1 else 0 := by
  unfold twoStepSubspaceHodge
  split_ifs with hEq
  · subst hEq; rw [inf_idem, hH]; simp
  · have hinf_le : Module.finrank K (W ⊓ H : Submodule K (Fin 2 → K)) ≤ 1 :=
      (Submodule.finrank_mono inf_le_left).trans_eq hW
    have hinf_ne : Module.finrank K (W ⊓ H : Submodule K (Fin 2 → K)) ≠ 1 := fun h1 ↦
      hEq ((Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hW.symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hH.symm)))
    have h0 : Module.finrank K (W ⊓ H : Submodule K (Fin 2 → K)) = 0 := by omega
    rw [h0]; simp

/-- On the full plane $W = \top$, $t_H(\top) = k - 1$ for any $1$-dimensional Hodge line $H$. -/
@[simp] theorem twoStepSubspaceHodge_top {k : ℕ} {H : Submodule K (Fin 2 → K)}
    (hH : Module.finrank K H = 1) :
    twoStepSubspaceHodge k H ⊤ = (k : ℤ) - 1 := by
  rw [twoStepSubspaceHodge, top_inf_eq, hH]; simp

/-- On the zero subspace $W = \bot$, $t_H(\bot) = 0$. -/
@[simp] theorem twoStepSubspaceHodge_bot (k : ℕ) (H : Submodule K (Fin 2 → K)) :
    twoStepSubspaceHodge k H ⊥ = 0 := by
  simp [twoStepSubspaceHodge]

end WeakAdmissibilityOrdinary

section StandardLines

/-- The $1$-dimensional Hodge line $H_{\mathrm{std}} = K e_1 = \{v \in K^2 \mid v_0 = 0\}$. -/
@[expose] def standardHodgeLine (K : Type*) [Field K] : Submodule K (Fin 2 → K) where
  carrier := { v | v 0 = 0 }
  add_mem' {a b} ha hb := by change a 0 + b 0 = 0; rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c v hv := by change c * v 0 = 0; rw [hv, mul_zero]

/-- Membership criterion for `standardHodgeLine K`. -/
@[simp] theorem mem_standardHodgeLine_iff {K : Type*} [Field K] {v : Fin 2 → K} :
    v ∈ standardHodgeLine K ↔ v 0 = 0 := Iff.rfl

/-- `standardHodgeLine K` is $1$-dimensional. -/
theorem finrank_standardHodgeLine (K : Type*) [Field K] :
    Module.finrank K (standardHodgeLine K) = 1 := by
  let e : K ≃ₗ[K] standardHodgeLine K :=
    { toFun := fun y ↦ ⟨![0, y], rfl⟩
      invFun := fun v ↦ v.1 1
      map_add' := fun _ _ ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (funext fun i ↦ by
        fin_cases i
        · exact hv.symm
        · rfl) }
  rw [← e.finrank_eq, Module.finrank_self]

/-- `ordinarySubLine K` is $1$-dimensional. -/
theorem finrank_ordinarySubLine (K : Type*) [Field K] :
    Module.finrank K (ordinarySubLine K) = 1 := by
  let e : K ≃ₗ[K] ordinarySubLine K :=
    { toFun := fun x ↦ ⟨![x, 0], rfl⟩
      invFun := fun v ↦ v.1 0
      map_add' := fun _ _ ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (funext fun i ↦ by
        fin_cases i
        · rfl
        · exact hv.symm) }
  rw [← e.finrank_eq, Module.finrank_self]

/-- Nilpotent Steinberg monodromy matrix
$N_{\mathrm{St}} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. -/
@[expose] def steinbergMonodromyMat (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![0, 1], ![0, 0]]

end StandardLines

section WeakAdmissibilityMain

variable {K : Type*} [Field K]

/-- **Good $p$-Ordinary Weak Admissibility Criterion**: for $k \ge 2$ and an upper-triangular
Frobenius $\varphi = \begin{pmatrix} \alpha_p & w \\ 0 & \beta_p \end{pmatrix}$ with
$v(\alpha_p) = 0$ and $v(\beta_p) = k - 1$, $t_N(K^2) = k - 1 = t_H(K^2)$, and every
$1$-dimensional $\varphi$-stable line satisfies $t_H(W) \le t_N(W)$ if and only if the Hodge line
$H$ is distinct from the unit-root line $K e_0$. -/
theorem ordinary_weaklyAdmissible_iff_hodgeLine_ne_unitRoot {k : ℕ} (hk : 2 ≤ k)
    (v : AddValuation K (WithTop ℤ)) {α_p β_p w : K}
    (hvα : v α_p = (0 : ℤ)) (hvβ : v β_p = ((k : ℤ) - 1 : ℤ))
    {H : Submodule K (Fin 2 → K)} (hH : Module.finrank K H = 1) :
    let φ : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![α_p, w], ![0, β_p]]
    v φ.det = ((k : ℤ) - 1 : ℤ) ∧
      ((∀ (W : Submodule K (Fin 2 → K)) (μ : K),
          Module.finrank K W = 1 →
          (∀ x ∈ W, φ.mulVec x = μ • x) →
          (twoStepSubspaceHodge k H W : WithTop ℤ) ≤ v μ) ↔
        H ≠ ordinarySubLine K) := by
  intro φ
  have hdet : v φ.det = ((k : ℤ) - 1 : ℤ) := by
    have hd : φ.det = α_p * β_p := by simp [φ, Matrix.det_fin_two]
    rw [hd, v.map_mul, hvα, hvβ, ← WithTop.coe_add, zero_add]
  have hunit_eig : ∀ x ∈ ordinarySubLine K, φ.mulVec x = α_p • x := fun x hx ↦ by
    have hx1 : x 1 = 0 := mem_ordinarySubLine_iff.mp hx
    funext i; fin_cases i <;> simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx1]
  refine ⟨hdet, ⟨fun hwa hEq ↦ ?_, fun hne W μ hW heig ↦ ?_⟩⟩
  · have hle := hwa (ordinarySubLine K) α_p (finrank_ordinarySubLine K) hunit_eig
    rw [twoStepSubspaceHodge_of_finrank_one hH (finrank_ordinarySubLine K), ite_eq_left hEq.symm,
      hvα] at hle
    have hle' : (k : ℤ) - 1 ≤ 0 := WithTop.coe_le_coe.mp hle
    omega
  · have hWne : W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hW; omega
    obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    have hxe := heig x hxW
    have hx0_eq : α_p * x 0 + w * x 1 = μ * x 0 := by
      simpa [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxe 0
    have hx1_eq : β_p * x 1 = μ * x 1 := by
      simpa [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxe 1
    rw [twoStepSubspaceHodge_of_finrank_one hH hW]
    by_cases hx1 : x 1 = 0
    · have hW_eq : W = ordinarySubLine K := by
        have hsp : Module.finrank K (Submodule.span K {x}) = 1 := finrank_span_singleton hx0
        have h1 := Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxW)) (hsp.trans hW.symm)
        have h2 := Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_ordinarySubLine_iff.mpr hx1)))
          (hsp.trans (finrank_ordinarySubLine K).symm)
        exact h1.symm.trans h2
      rw [ite_eq_right (hW_eq ▸ hne.symm)]
      have hx0_ne : x 0 ≠ 0 := fun hz ↦ hx0 (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hx1, mul_zero, add_zero] at hx0_eq
      rw [mul_right_cancel₀ hx0_ne hx0_eq.symm, hvα]
    · rw [mul_right_cancel₀ hx1 hx1_eq.symm, hvβ]
      split_ifs
      · exact le_rfl
      · exact WithTop.coe_le_coe.mpr (by omega)

/-- The $p$-ordinary Steinberg Frobenius matrix $\varphi_{\mathrm{St}} = \mathrm{diag}(a_p, p a_p)$
at weight $k = 2$. -/
@[expose] def steinbergFrobMat (p_val a_p : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![a_p, 0], ![0, p_val * a_p]]

/-- The $1$-dimensional Steinberg Hodge line
$\mathrm{Fil}^1 D_{\mathrm{st}} = K (\mathcal{L} e_0 + e_1)$ parameterized by $\mathcal{L}$. -/
@[expose] def steinbergHodgeLine (L_inv : K) : Submodule K (Fin 2 → K) :=
  Submodule.span K {![L_inv, (1 : K)]}

/-- `steinbergHodgeLine L_inv` is $1$-dimensional for every $\mathcal{L} \in K$. -/
theorem finrank_steinbergHodgeLine (L_inv : K) :
    Module.finrank K (steinbergHodgeLine L_inv) = 1 :=
  finrank_span_singleton (fun h ↦ (one_ne_zero (α := K)) (by simpa using congrFun h 1))

/-- **Steinberg Semistable $(\varphi, N)$-Module and Weak Admissibility for All
$\mathcal{L}$-Invariants**: proves $N_{\mathrm{St}} \neq 0$, $N_{\mathrm{St}}^2 = 0$,
$N_{\mathrm{St}} \varphi_{\mathrm{St}} = p \cdot \varphi_{\mathrm{St}} N_{\mathrm{St}}$,
$t_N(K^2) = 1 = t_H(K^2)$, uniqueness of the $1$-dimensional $N_{\mathrm{St}}$-stable line
$\ker N_{\mathrm{St}} = K e_0$, and weak admissibility for every $\mathcal{L} \in K$. -/
theorem steinberg_semistable_weaklyAdmissible_all_LInvariant
    (v : AddValuation K (WithTop ℤ)) {p_val a_p : K}
    (hvp : v p_val = (1 : ℤ)) (hva : v a_p = (0 : ℤ)) (L_inv : K) :
    let φ := steinbergFrobMat p_val a_p
    let N := steinbergMonodromyMat K
    N ≠ 0 ∧
      N * N = 0 ∧
      N * φ = p_val • (φ * N) ∧
      v φ.det = (1 : ℤ) ∧
      twoStepSubspaceHodge 2 (steinbergHodgeLine L_inv) ⊤ = 1 ∧
      (∀ W : Submodule K (Fin 2 → K),
        Module.finrank K W = 1 →
        (∀ x ∈ W, N.mulVec x ∈ W) →
        W = ordinarySubLine K ∧
          (twoStepSubspaceHodge 2 (steinbergHodgeLine L_inv) W : WithTop ℤ) ≤ v a_p) := by
  intro φ N
  have hN_ne : N ≠ 0 := fun h ↦ by
    have h01 : N 0 1 = (0 : K) := congrFun (congrFun h 0) 1
    exact one_ne_zero h01
  have hN_sq : N * N = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, steinbergMonodromyMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hcomm : N * φ = p_val • (φ * N) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, φ, steinbergMonodromyMat, steinbergFrobMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : v φ.det = (1 : ℤ) := by
    have hd : φ.det = p_val * (a_p * a_p) := by
      simp [φ, steinbergFrobMat, Matrix.det_fin_two]; ring
    rw [hd, v.map_mul, v.map_mul, hvp, hva, ← WithTop.coe_add, ← WithTop.coe_add,
      add_zero, add_zero]
  have htop : twoStepSubspaceHodge 2 (steinbergHodgeLine L_inv) ⊤ = 1 := by
    rw [twoStepSubspaceHodge_top (finrank_steinbergHodgeLine L_inv)]; norm_num
  have hH_ne : steinbergHodgeLine L_inv ≠ ordinarySubLine K := fun hEq ↦ by
    have hmem : (![L_inv, (1 : K)] : Fin 2 → K) ∈ steinbergHodgeLine L_inv :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [hEq] at hmem
    exact one_ne_zero (mem_ordinarySubLine_iff.mp hmem)
  refine ⟨hN_ne, hN_sq, hcomm, hdet, htop, fun W hW hNstab ↦ ?_⟩
  have hW_sub : W ≤ ordinarySubLine K := fun x hxW ↦ by
    rw [mem_ordinarySubLine_iff]
    by_contra hx1
    have hNxW : N.mulVec x ∈ W := hNstab x hxW
    have hNx_eq : N.mulVec x = ![x 1, 0] := funext fun i ↦ by
      fin_cases i <;> simp [N, steinbergMonodromyMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hx_ne : x ≠ 0 := fun h ↦ hx1 (by simp [h])
    have hspan_eq : Submodule.span K {x} = W :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxW))
        ((finrank_span_singleton hx_ne).trans hW.symm)
    rw [← hspan_eq, Submodule.mem_span_singleton] at hNxW
    rcases hNxW with ⟨c, hc⟩
    have hc1 : c * x 1 = 0 := by simpa [hNx_eq] using congrFun hc 1
    have hc0 : c * x 0 = x 1 := by simpa [hNx_eq] using congrFun hc 0
    rw [(mul_eq_zero.mp hc1).resolve_right hx1, zero_mul] at hc0
    exact hx1 hc0.symm
  have hW_eq : W = ordinarySubLine K :=
    Submodule.eq_of_le_of_finrank_eq hW_sub (hW.trans (finrank_ordinarySubLine K).symm)
  refine ⟨hW_eq, ?_⟩
  rw [twoStepSubspaceHodge_of_finrank_one (finrank_steinbergHodgeLine L_inv) hW,
    ite_eq_right (hW_eq ▸ hH_ne.symm), hva]

end WeakAdmissibilityMain

/-! ### 5. Parametric Local Bloch–Kato $H^1_f$ Duality Across All Ordinary Regimes -/

section BlochKatoOrdinaryPairing

/-- Standard symplectic pairing $\langle x, y \rangle = x_0 y_1 - x_1 y_0$ on $K^2$. -/
@[expose] def symplecticFin2Pairing (K : Type*) [Field K] :
    (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ x 0 * y 1 - x 1 * y 0
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp; ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp; ring

/-- Nondegeneracy of `symplecticFin2Pairing K`. -/
theorem nondegenerate_symplecticFin2Pairing (K : Type*) [Field K] :
    (symplecticFin2Pairing K).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have h0 := hx ![0, 1]; have h1 := hx ![1, 0]
    simp only [symplecticFin2Pairing, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero, zero_sub,
      neg_eq_zero] at h0 h1
    funext i; fin_cases i
    · exact h0
    · exact h1
  · have h0 := hy ![0, 1]; have h1 := hy ![1, 0]
    simp only [symplecticFin2Pairing, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, zero_sub, neg_eq_zero,
      one_mul, zero_mul] at h0 h1
    funext i; fin_cases i
    · exact h0
    · exact h1

/-- Right symplectic orthogonal of `ordinarySubLine K` is `ordinarySubLine K` itself. -/
theorem orthRight_ordinarySubLine (K : Type*) [Field K] :
    PadicHodge.pairingOrthRight (symplecticFin2Pairing K) (ordinarySubLine K) =
      ordinarySubLine K := by
  ext y
  rw [PadicHodge.mem_pairingOrthRight_iff, mem_ordinarySubLine_iff]
  refine ⟨fun hy ↦ by simpa [symplecticFin2Pairing] using hy ![1, 0] rfl, fun hy1 x hx1 ↦ ?_⟩
  change x 0 * y 1 - x 1 * y 0 = 0
  rw [mem_ordinarySubLine_iff.mp hx1, hy1]; ring

/-- Left symplectic orthogonal of `ordinarySubLine K` is `ordinarySubLine K` itself. -/
theorem orthLeft_ordinarySubLine (K : Type*) [Field K] :
    PadicHodge.pairingOrthLeft (symplecticFin2Pairing K) (ordinarySubLine K) =
      ordinarySubLine K := by
  ext x
  rw [PadicHodge.mem_pairingOrthLeft_iff, mem_ordinarySubLine_iff]
  refine ⟨fun hx ↦ by simpa [symplecticFin2Pairing] using hx ![1, 0] rfl, fun hx1 y hy1 ↦ ?_⟩
  change x 0 * y 1 - x 1 * y 0 = 0
  rw [hx1, mem_ordinarySubLine_iff.mp hy1]; ring

/-- Right symplectic orthogonal of `standardHodgeLine K` is `standardHodgeLine K` itself. -/
theorem orthRight_standardHodgeLine (K : Type*) [Field K] :
    PadicHodge.pairingOrthRight (symplecticFin2Pairing K) (standardHodgeLine K) =
      standardHodgeLine K := by
  ext y
  rw [PadicHodge.mem_pairingOrthRight_iff, mem_standardHodgeLine_iff]
  refine ⟨fun hy ↦ by simpa [symplecticFin2Pairing] using hy ![0, 1] rfl, fun hy0 x hx0 ↦ ?_⟩
  change x 0 * y 1 - x 1 * y 0 = 0
  rw [mem_standardHodgeLine_iff.mp hx0, hy0]; ring

/-- One-step Hodge filtration on $K^2$ centered at $0$ with
$\mathrm{Fil}^0 D_{\mathrm{dR}} = \mathrm{standardHodgeLine}\,K$. -/
@[expose] def criticalDeRhamFiltration (K : Type*) [Field K] :
    PadicHodge.FontaineDualExponential.DecreasingFiltration K (Fin 2 → K) :=
  PadicHodge.FontaineDualExponential.DecreasingFiltration.stepAt 0 (standardHodgeLine K)

/-- Tangent coordinate map $D_{\mathrm{dR}} / \mathrm{Fil}^0 D_{\mathrm{dR}} \to_K K$,
$[x] \mapsto x_0$. -/
@[expose] def criticalTangentCoord (K : Type*) [Field K] :
    ((Fin 2 → K) ⧸ (criticalDeRhamFiltration K).fil 0) →ₗ[K] K :=
  ((criticalDeRhamFiltration K).fil 0).liftQ
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun x hx ↦ by
      rw [criticalDeRhamFiltration,
        PadicHodge.FontaineDualExponential.DecreasingFiltration.stepAt_fil_self] at hx
      exact hx)

end BlochKatoOrdinaryPairing

section BlochKatoOrdinaryOrthogonality

variable {K : Type*} [Field K]

/-- Evaluation of `criticalTangentCoord` on `tangentProj x` yields $x_0$. -/
@[simp] theorem criticalTangentCoord_tangentProj (x : Fin 2 → K) :
    criticalTangentCoord K ((criticalDeRhamFiltration K).tangentProj x) = x 0 := rfl

/-- **Parametric Non-Exceptional Rank-$2$ Bloch–Kato Complex**: for any $2 \times 2$ crystalline
Frobenius matrix $\varphi \in M_2(K)$ with $\det(I_2 - \varphi) \neq 0$, constructs the exact
Fontaine–Bloch–Kato complex on $K^2$ with $\mathrm{Fil}^0 = K e_1$ and
$H^1_e = H^1_f = H^1_g = K e_0$. -/
@[expose] def nonExceptionalBlochKatoComplex (φ : Matrix (Fin 2) (Fin 2) K)
    (hdet : (1 - φ).det ≠ 0) :
    BlochKatoComplex K (Fin 2 → K) (Fin 2 → K) (Fin 2 → K) where
  filtration := criticalDeRhamFiltration K
  phi := Matrix.toLin' φ
  crisToDeRham := LinearMap.id
  connectingMap :=
    let R : Matrix (Fin 2) (Fin 2) K := (1 - φ)⁻¹
    let evalR0 : (Fin 2 → K) →ₗ[K] K :=
      { toFun := fun u ↦ (R.mulVec u) 0
        map_add' := fun u v ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun c u ↦ by simp [Matrix.mulVec_smul] }
    (ordinarySubInclusion K).comp
      ((criticalTangentCoord K).comp
        (LinearMap.snd K (Fin 2 → K) ((Fin 2 → K) ⧸ (criticalDeRhamFiltration K).fil 0)) -
        evalR0.comp
          (LinearMap.fst K (Fin 2 → K) ((Fin 2 → K) ⧸ (criticalDeRhamFiltration K).fil 0)))
  deRhamSubspace := ordinarySubLine K
  exact_connecting := by
    have hunit : IsUnit (1 - φ).det := isUnit_iff_ne_zero.mpr hdet
    have hmul_l : (1 - φ)⁻¹ * (1 - φ) = 1 := Matrix.nonsing_inv_mul (1 - φ) hunit
    have hmul_r : (1 - φ) * (1 - φ)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - φ) hunit
    ext ⟨u, q⟩
    obtain ⟨x, rfl⟩ := (criticalDeRhamFiltration K).surjective_tangentProj q
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h0
      have hcoord : x 0 - ((1 - φ)⁻¹.mulVec u) 0 = 0 := by
        simpa [ordinarySubInclusion, criticalTangentCoord_tangentProj] using congrFun h0 0
      refine ⟨(1 - φ)⁻¹.mulVec u, Prod.ext ?_ ?_⟩
      · change (1 - φ)⁻¹.mulVec u - φ.mulVec ((1 - φ)⁻¹.mulVec u) = u
        have h1 : (1 - φ)⁻¹.mulVec u - φ.mulVec ((1 - φ)⁻¹.mulVec u) =
            (1 - φ).mulVec ((1 - φ)⁻¹.mulVec u) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        rw [h1, Matrix.mulVec_mulVec, hmul_r, Matrix.one_mulVec]
      · change (criticalDeRhamFiltration K).tangentProj ((1 - φ)⁻¹.mulVec u) =
          (criticalDeRhamFiltration K).tangentProj x
        rw [← sub_eq_zero, ← map_sub,
          (criticalDeRhamFiltration K).tangentProj_eq_zero_iff, criticalDeRhamFiltration,
          PadicHodge.FontaineDualExponential.DecreasingFiltration.stepAt_fil_self,
          mem_standardHodgeLine_iff]
        change ((1 - φ)⁻¹.mulVec u) 0 - x 0 = 0
        linear_combination -hcoord
    · rintro ⟨z, hz⟩
      have hz1 : (1 - φ).mulVec z = u := by
        have h1 := congrArg Prod.fst hz
        change z - φ.mulVec z = u at h1
        rwa [Matrix.sub_mulVec, Matrix.one_mulVec]
      have hz_rec : (1 - φ)⁻¹.mulVec u = z := by
        rw [← hz1, Matrix.mulVec_mulVec, hmul_l, Matrix.one_mulVec]
      have hz2 : criticalTangentCoord K ((criticalDeRhamFiltration K).tangentProj z) =
          criticalTangentCoord K ((criticalDeRhamFiltration K).tangentProj x) :=
        congrArg (fun p ↦ criticalTangentCoord K p.2) hz
      rw [criticalTangentCoord_tangentProj, criticalTangentCoord_tangentProj] at hz2
      funext i
      fin_cases i
      · change x 0 - ((1 - φ)⁻¹.mulVec u) 0 = 0; rw [hz_rec, hz2, sub_self]
      · rfl
  crystalline_le_deRham := by rintro _ ⟨_, rfl⟩; rfl

/-- Exact identification $H^1_e = H^1_f = H^1_g = K e_0$ and
$D_{\mathrm{cris}}^{\varphi = 1} = \bot$ for `nonExceptionalBlochKatoComplex φ hdet`. -/
theorem nonExceptionalBlochKatoComplex_subspaces (φ : Matrix (Fin 2) (Fin 2) K)
    (hdet : (1 - φ).det ≠ 0) :
    let C := nonExceptionalBlochKatoComplex φ hdet
    C.blochKatoE = ordinarySubLine K ∧
      C.blochKatoF = ordinarySubLine K ∧
      C.blochKatoG = ordinarySubLine K ∧
      phiFixedSubspace C.phi = ⊥ ∧
      Module.finrank K C.blochKatoF = 1 := by
  intro C
  have hE : C.blochKatoE = ordinarySubLine K := by
    ext v
    change v ∈ LinearMap.range C.blochKatoExp ↔ v ∈ ordinarySubLine K
    rw [LinearMap.mem_range, mem_ordinarySubLine_iff]
    constructor
    · rintro ⟨q, hq⟩
      have h1 := congrFun hq 1
      exact h1.symm
    · intro hv1
      refine ⟨(criticalDeRhamFiltration K).tangentProj ![v 0, 0], ?_⟩
      funext i; fin_cases i
      · change v 0 - ((1 - φ)⁻¹.mulVec 0) 0 = v 0; simp
      · exact hv1.symm
  have hF : C.blochKatoF = ordinarySubLine K :=
    le_antisymm C.blochKatoF_le_blochKatoG (hE ▸ C.blochKatoE_le_blochKatoF)
  have hphi : phiFixedSubspace C.phi = ⊥ := by
    have hmul_l : (1 - φ)⁻¹ * (1 - φ) = 1 :=
      Matrix.nonsing_inv_mul (1 - φ) (isUnit_iff_ne_zero.mpr hdet)
    ext z
    rw [mem_phiFixedSubspace_iff, Submodule.mem_bot]
    refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, map_zero]⟩
    have h1 : (1 - φ).mulVec z = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact sub_eq_zero.mpr (by simpa [C, nonExceptionalBlochKatoComplex] using hz.symm)
    have h2 : (1 - φ)⁻¹.mulVec ((1 - φ).mulVec z) = 0 := by rw [h1, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, hmul_l, Matrix.one_mulVec] at h2
  exact ⟨hE, hF, rfl, hphi, by rw [hF]; exact finrank_ordinarySubLine K⟩

/-- **Parametric Non-Exceptional Rank-$2$ Bloch–Kato Duality**: for any dual pair
$(\varphi, \varphi^*)$ with $\det(1 - \varphi) \neq 0$ and $\det(1 - \varphi^*) \neq 0$, proves
full Bloch–Kato duality $H^1_f(V)^\perp = H^1_f(V^*(1))$ and bijectivity of Fontaine's dual
exponential. -/
@[expose] def nonExceptionalBlochKatoDuality (φ φDual : Matrix (Fin 2) (Fin 2) K)
    (hdet : (1 - φ).det ≠ 0) (hdetDual : (1 - φDual).det ≠ 0) :
    BlochKatoDuality K (Fin 2 → K) (Fin 2 → K) (Fin 2 → K)
      (Fin 2 → K) (Fin 2 → K) (Fin 2 → K) where
  prim := nonExceptionalBlochKatoComplex φ hdet
  dual := nonExceptionalBlochKatoComplex φDual hdetDual
  tatePairing := symplecticFin2Pairing K
  nondegenerate_tate := nondegenerate_symplecticFin2Pairing K
  deRhamPairing := symplecticFin2Pairing K
  nondegenerate_deRham := nondegenerate_symplecticFin2Pairing K
  orth_filZero := by
    change PadicHodge.pairingOrthRight (symplecticFin2Pairing K)
      ((criticalDeRhamFiltration K).fil 0) = (criticalDeRhamFiltration K).fil 0
    rw [criticalDeRhamFiltration,
      PadicHodge.FontaineDualExponential.DecreasingFiltration.stepAt_fil_self]
    exact orthRight_standardHodgeLine K
  orth_blochKatoF := by
    rw [(nonExceptionalBlochKatoComplex_subspaces φ hdet).2.1,
      (nonExceptionalBlochKatoComplex_subspaces φDual hdetDual).2.1]
    exact orthRight_ordinarySubLine K
  blochKatoG_eq_orth_dualE := by
    rw [(nonExceptionalBlochKatoComplex_subspaces φDual hdetDual).1, orthLeft_ordinarySubLine K]
    rfl
  dualBlochKatoG_eq_orth_primE := by
    rw [(nonExceptionalBlochKatoComplex_subspaces φ hdet).1, orthRight_ordinarySubLine K]
    rfl

/-- **Split-Multiplicative $p$-Ordinary Steinberg Bloch–Kato Complex** ($k = 2$, $a_p = 1$,
$p \neq 1$ in $K$, arbitrary $\mathcal{L}$-invariant $\mathcal{L} \in K$): in the Hodge basis
$(e_0, \mathcal{L} e_0 + e_1)$, Frobenius acts by
$\varphi_{\mathcal{L}} = \begin{pmatrix} 1 & (1 - p)\mathcal{L} \\ 0 & p \end{pmatrix}$ and
$H^1_e = 0 \subsetneq H^1_f = K e_0 \subsetneq H^1_g = K^2$. -/
@[expose] def steinbergSplitBlochKatoComplex (p_val L_inv : K) (hp1 : (1 : K) - p_val ≠ 0) :
    BlochKatoComplex K (Fin 2 → K) (Fin 2 → K) (Fin 2 → K) where
  filtration := criticalDeRhamFiltration K
  phi := Matrix.toLin' (Matrix.of ![![(1 : K), (1 - p_val) * L_inv], ![0, p_val]])
  crisToDeRham := LinearMap.id
  connectingMap :=
    let linForm : (Fin 2 → K) →ₗ[K] K :=
      { toFun := fun u ↦ u 0 + L_inv * u 1
        map_add' := fun _ _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ by simp; ring }
    (ordinarySubInclusion K).comp
      (linForm.comp
        (LinearMap.fst K (Fin 2 → K) ((Fin 2 → K) ⧸ (criticalDeRhamFiltration K).fil 0)))
  deRhamSubspace := ⊤
  exact_connecting := by
    ext ⟨u, q⟩
    obtain ⟨x, rfl⟩ := (criticalDeRhamFiltration K).surjective_tangentProj q
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h0
      have hu : u 0 + L_inv * u 1 = 0 := by
        simpa [ordinarySubInclusion] using congrFun h0 0
      refine ⟨![x 0, (1 - p_val)⁻¹ * u 1], Prod.ext ?_ ?_⟩
      · change (![x 0, (1 - p_val)⁻¹ * u 1] : Fin 2 → K) -
          (Matrix.of ![![(1 : K), (1 - p_val) * L_inv], ![0, p_val]]).mulVec
            ![x 0, (1 - p_val)⁻¹ * u 1] = u
        funext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, one_mul]
          have hcancel : (1 - p_val) * L_inv * ((1 - p_val)⁻¹ * u 1) = L_inv * u 1 := by
            calc
              (1 - p_val) * L_inv * ((1 - p_val)⁻¹ * u 1) =
                  ((1 - p_val) * (1 - p_val)⁻¹) * (L_inv * u 1) := by ring
              _ = L_inv * u 1 := by rw [mul_inv_cancel₀ hp1, one_mul]
          rw [hcancel]
          linear_combination -hu
        · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, zero_mul, zero_add]
          calc
            (1 - p_val)⁻¹ * u 1 - p_val * ((1 - p_val)⁻¹ * u 1) =
                ((1 - p_val) * (1 - p_val)⁻¹) * u 1 := by ring
            _ = u 1 := by rw [mul_inv_cancel₀ hp1, one_mul]
      · change (criticalDeRhamFiltration K).tangentProj ![x 0, (1 - p_val)⁻¹ * u 1] =
          (criticalDeRhamFiltration K).tangentProj x
        rw [← sub_eq_zero, ← map_sub,
          (criticalDeRhamFiltration K).tangentProj_eq_zero_iff, criticalDeRhamFiltration,
          PadicHodge.FontaineDualExponential.DecreasingFiltration.stepAt_fil_self,
          mem_standardHodgeLine_iff]
        change x 0 - x 0 = 0; exact sub_self _
    · rintro ⟨z, hz⟩
      have h1 : z - (Matrix.of ![![(1 : K), (1 - p_val) * L_inv], ![0, p_val]]).mulVec z = u :=
        congrArg Prod.fst hz
      have hz0 : z 0 - (1 * z 0 + (1 - p_val) * L_inv * z 1) = u 0 := by
        simpa [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
      have hz1 : z 1 - (0 * z 0 + p_val * z 1) = u 1 := by
        simpa [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 1
      funext i
      fin_cases i
      · change u 0 + L_inv * u 1 = 0; rw [← hz0, ← hz1]; ring
      · rfl
  crystalline_le_deRham := fun _ _ ↦ trivial

/-- Exact Bloch–Kato subspaces in the split-multiplicative Steinberg regime:
$H^1_e = \bot$, $H^1_f = K e_0$, $H^1_g = \top$, and $D_{\mathrm{cris}}^{\varphi = 1} = K e_0$. -/
theorem steinbergSplitBlochKatoComplex_subspaces (p_val L_inv : K) (hp1 : (1 : K) - p_val ≠ 0) :
    let C := steinbergSplitBlochKatoComplex p_val L_inv hp1
    C.blochKatoE = ⊥ ∧
      C.blochKatoF = ordinarySubLine K ∧
      C.blochKatoG = ⊤ ∧
      phiFixedSubspace C.phi = ordinarySubLine K ∧
      Module.finrank K C.blochKatoF = 1 := by
  intro C
  have hE : C.blochKatoE = ⊥ := by
    ext v
    change v ∈ LinearMap.range C.blochKatoExp ↔ v ∈ (⊥ : Submodule K (Fin 2 → K))
    rw [LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨q, rfl⟩
      funext i; fin_cases i
      · change (0 : K) + L_inv * 0 = 0; ring
      · rfl
    · intro hv
      refine ⟨0, ?_⟩
      rw [map_zero, hv]
  have hF : C.blochKatoF = ordinarySubLine K := by
    ext v
    change v ∈ LinearMap.range C.connectingMap ↔ v ∈ ordinarySubLine K
    rw [LinearMap.mem_range, mem_ordinarySubLine_iff]
    constructor
    · rintro ⟨p', hp'⟩
      have h1 := congrFun hp' 1
      exact h1.symm
    · intro hv1
      refine ⟨(![v 0, 0], 0), ?_⟩
      funext i; fin_cases i
      · change v 0 + L_inv * 0 = v 0; ring
      · exact hv1.symm
  have hphi : phiFixedSubspace C.phi = ordinarySubLine K := by
    ext z
    rw [mem_phiFixedSubspace_iff, mem_ordinarySubLine_iff]
    constructor
    · intro hz
      have h1 : p_val * z 1 = z 1 := by
        simpa [C, steinbergSplitBlochKatoComplex, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] using congrFun hz 1
      exact (mul_eq_zero.mp (by linear_combination -h1 : (1 - p_val) * z 1 = 0)).resolve_left hp1
    · intro hz1
      funext i; fin_cases i <;>
        simp [C, steinbergSplitBlochKatoComplex, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hz1]
  exact ⟨hE, hF, rfl, hphi, by rw [hF]; exact finrank_ordinarySubLine K⟩

/-- **Split-Multiplicative $p$-Ordinary Steinberg Bloch–Kato Duality**: proves full local
Tate–Bloch–Kato duality $H^1_f(V)^\perp = H^1_f(V^*(1))$ and $H^1_e(V)^\perp = H^1_g(V^*(1))$ for
every Mazur $\mathcal{L}$-invariant $\mathcal{L} \in K$ (with $p \neq 1$ in $K$). -/
@[expose] def steinbergSplitBlochKatoDuality (p_val L_inv : K) (hp1 : (1 : K) - p_val ≠ 0) :
    BlochKatoDuality K (Fin 2 → K) (Fin 2 → K) (Fin 2 → K)
      (Fin 2 → K) (Fin 2 → K) (Fin 2 → K) where
  prim := steinbergSplitBlochKatoComplex p_val L_inv hp1
  dual := steinbergSplitBlochKatoComplex p_val L_inv hp1
  tatePairing := symplecticFin2Pairing K
  nondegenerate_tate := nondegenerate_symplecticFin2Pairing K
  deRhamPairing := symplecticFin2Pairing K
  nondegenerate_deRham := nondegenerate_symplecticFin2Pairing K
  orth_filZero := by
    change PadicHodge.pairingOrthRight (symplecticFin2Pairing K)
      ((criticalDeRhamFiltration K).fil 0) = (criticalDeRhamFiltration K).fil 0
    rw [criticalDeRhamFiltration,
      PadicHodge.FontaineDualExponential.DecreasingFiltration.stepAt_fil_self]
    exact orthRight_standardHodgeLine K
  orth_blochKatoF := by
    rw [(steinbergSplitBlochKatoComplex_subspaces p_val L_inv hp1).2.1]
    exact orthRight_ordinarySubLine K
  blochKatoG_eq_orth_dualE := by
    rw [(steinbergSplitBlochKatoComplex_subspaces p_val L_inv hp1).1,
      PadicHodge.pairingOrthLeft_bot]
    rfl
  dualBlochKatoG_eq_orth_primE := by
    rw [(steinbergSplitBlochKatoComplex_subspaces p_val L_inv hp1).1,
      PadicHodge.pairingOrthRight_bot]
    rfl

/-- **Unified Local Bloch–Kato $H^1_f$ Orthogonality for All Ordinary Newforms**:
covers both (i) the non-exceptional regime ($\det(1 - \varphi) \neq 0$,
$\det(1 - \varphi^*) \neq 0$: good ordinary, non-split Steinberg, and ramified principal series),
where $H^1_e = H^1_f = H^1_g$ and Fontaine's dual exponential is bijective, and (ii) the
exceptional split-multiplicative Steinberg regime ($a_p = 1$, arbitrary $\mathcal{L}$-invariant),
where $H^1_e = \bot \subsetneq H^1_f \subsetneq H^1_g = \top$ and still
$H^1_f(V)^\perp = H^1_f(V^*(1))$ with $\dim_K H^1_f(V) = 1$. -/
theorem ordinary_blochKato_orthogonality_all :
    (∀ (φ φDual : Matrix (Fin 2) (Fin 2) K) (hdet : (1 - φ).det ≠ 0)
        (hdetDual : (1 - φDual).det ≠ 0),
      let D := nonExceptionalBlochKatoDuality φ φDual hdet hdetDual
      PadicHodge.pairingOrthRight D.tatePairing D.prim.blochKatoF = D.dual.blochKatoF ∧
        PadicHodge.pairingOrthLeft D.tatePairing D.dual.blochKatoF = D.prim.blochKatoF ∧
        Module.finrank K D.prim.blochKatoF = 1 ∧
        Function.Bijective D.dualExp) ∧
    (∀ (p_val L_inv : K) (hp1 : (1 : K) - p_val ≠ 0),
      let D := steinbergSplitBlochKatoDuality p_val L_inv hp1
      PadicHodge.pairingOrthRight D.tatePairing D.prim.blochKatoF = D.dual.blochKatoF ∧
        PadicHodge.pairingOrthLeft D.tatePairing D.dual.blochKatoF = D.prim.blochKatoF ∧
        Module.finrank K D.prim.blochKatoF = 1 ∧
        D.prim.blochKatoE = ⊥ ∧ D.prim.blochKatoG = ⊤) := by
  refine ⟨fun φ φDual hdet hdetDual ↦ ?_, fun p_val L_inv hp1 ↦ ?_⟩
  · let D := nonExceptionalBlochKatoDuality φ φDual hdet hdetDual
    have hsub := nonExceptionalBlochKatoComplex_subspaces φ hdet
    have hsubD := nonExceptionalBlochKatoComplex_subspaces φDual hdetDual
    exact ⟨D.orth_blochKatoF, D.orthLeft_dual_blochKatoF, hsub.2.2.2.2,
      D.bijective_dualExp_of_dual_phiFixed_eq_bot hsubD.2.2.2.1⟩
  · let D := steinbergSplitBlochKatoDuality p_val L_inv hp1
    have hsub := steinbergSplitBlochKatoComplex_subspaces p_val L_inv hp1
    exact ⟨D.orth_blochKatoF, D.orthLeft_dual_blochKatoF, hsub.2.2.2.2, hsub.1, hsub.2.2.1⟩

end BlochKatoOrdinaryOrthogonality

end PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito
