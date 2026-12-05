module

public import PaperLib.Combinatorics.DoubleSchubert.DividedDiff

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Right and Shifted $\beta$-Demazure Operators and $0$-Hecke Braid Relations

Develops the right $\beta$-Demazure operators $\pi_i$ and shifted $\beta$-Demazure operators
$\widehat{\pi}_i = \pi_i + \beta \mathrm{id}$ on $S[x_0, x_1, \dots]$ (`MvPolynomial ℕ S`) over an
arbitrary commutative ring $S$ and parameter $\beta \in S$, proves their twisted Leibniz laws,
$0$-Hecke quadratic laws, distant commutativity, and Yang–Baxter braid relations, lifts them via
Matsumoto's theorem on finite symmetric subgroups to word-independent permutation operators $\pi_w$
and $\widehat{\pi}_w$ ($w \in S_\infty$), and establishes staircase degree preservation and
unit-triangular vanishing transfer from $\widehat{\pi}_u$ to nil-Hecke divided differences
$\partial^u$.

## Main declarations

* `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazure`,
  `PaperLib.Combinatorics.DoubleGrothendieck.shiftedBetaDemazure`,
  `PaperLib.Combinatorics.DoubleGrothendieck.shiftedBetaDemazure_eq_mul_adjNatDivDiff`,
  `PaperLib.Combinatorics.DoubleGrothendieck.mul_betaDemazure`,
  `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazure_eq_iff`,
  `PaperLib.Combinatorics.DoubleGrothendieck.mul_shiftedBetaDemazure`,
  `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazure_sub_C_mul_C`.
* `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazure_mul_left`,
  `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazure_mul_right`,
  `PaperLib.Combinatorics.DoubleGrothendieck.shiftedBetaDemazure_mul`,
  `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazure_mul_self`,
  `PaperLib.Combinatorics.DoubleGrothendieck.shiftedBetaDemazure_mul_self`,
  `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazure_comm`,
  `PaperLib.Combinatorics.DoubleGrothendieck.shiftedBetaDemazure_comm`,
  `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazure_braid`,
  `PaperLib.Combinatorics.DoubleGrothendieck.shiftedBetaDemazure_braid`.
* `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazurePerm`,
  `PaperLib.Combinatorics.DoubleGrothendieck.shiftedBetaDemazurePerm`,
  `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazurePerm_eq_prod_of_reduced`,
  `PaperLib.Combinatorics.DoubleGrothendieck.shiftedBetaDemazurePerm_eq_prod_of_reduced`,
  `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazurePerm_mul_of_length_add`,
  `PaperLib.Combinatorics.DoubleGrothendieck.shiftedBetaDemazurePerm_mul_of_length_add`.
* `PaperLib.Combinatorics.DoubleGrothendieck.vars_betaDemazure_subset_range`,
  `PaperLib.Combinatorics.DoubleGrothendieck.degreeOf_betaDemazure_lt`,
  `PaperLib.Combinatorics.DoubleGrothendieck.vars_shiftedBetaDemazure_subset_range`,
  `PaperLib.Combinatorics.DoubleGrothendieck.degreeOf_shiftedBetaDemazure_lt`,
  `shiftedBetaDemazurePerm_eq_zero_of_not_mem_symmSubgroup`,
  `ev_divDiff_eq_zero_of_forall_ev_shiftedBetaDemazurePerm_eq_zero`,
  `eq_zero_of_forall_ev_shiftedBetaDemazurePerm_eq_zero`.

## References

* Michel Demazure, *Désingularisation des variétés de Schubert généralisées*,
  Annales Scientifiques de l'École Normale Supérieure **7** (1974), no. 1, 53–88,
  DOI: `10.24033/asens.1261`.
* William Fulton and Alain Lascoux, *A Pieri formula in the Grothendieck ring of a flag bundle*,
  Duke Mathematical Journal **76** (1994), no. 3, 711–729,
  DOI: `10.1215/s0012-7094-94-07627-8`.
* Anders Björner and Francesco Brenti, *Combinatorics of Coxeter Groups*,
  Springer, 2005, DOI: `10.1007/3-540-27596-7`.
* Ezra Miller and Bernd Sturmfels, *Combinatorial Commutative Algebra*,
  Springer, 2005, DOI: `10.1007/b138602`.
* Cristian Lenart, Shawn Robinson, and Frank Sottile, *Grothendieck polynomials via permutation
  patterns and chains in the Bruhat order*, American Journal of Mathematics **128** (2006), no. 4,
  805–848, DOI: `10.1353/ajm.2006.0034`.
-/

public section

namespace PaperLib.Combinatorics.DoubleGrothendieck

open Combinatorics.DoubleSchubert TauCeti

section SimpleDemazure

variable {S : Type*} [CommRing S]

variable (S) in
/-- The right $\beta$-Demazure operator $\pi_i : S[x] \to_S S[x]$ defined by
$\pi_i(f) = \partial^{s_i}((1 + \beta x_{i+1}) f)$. -/
@[expose] noncomputable def betaDemazure (β : S) (i : ℕ) :
    MvPolynomial ℕ S →ₗ[S] MvPolynomial ℕ S :=
  adjNatDivDiff S i ∘ₗ LinearMap.mulLeft S (1 + MvPolynomial.C β * MvPolynomial.X (i + 1))

variable (S) in
lemma betaDemazure_def (β : S) (i : ℕ) :
    betaDemazure S β i =
      adjNatDivDiff S i ∘ₗ
        LinearMap.mulLeft S (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) := rfl

/-- Pointwise evaluation $\pi_i(f) = \partial^{s_i}((1 + \beta x_{i+1}) f)$. -/
theorem betaDemazure_apply (β : S) (i : ℕ) (f : MvPolynomial ℕ S) :
    betaDemazure S β i f =
      adjNatDivDiff S i ((1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * f) := rfl

variable (S) in
/-- The shifted $\beta$-Demazure operator $\widehat{\pi}_i = \pi_i + \beta \mathrm{id}$ on
$S[x]$. -/
@[expose] noncomputable def shiftedBetaDemazure (β : S) (i : ℕ) :
    MvPolynomial ℕ S →ₗ[S] MvPolynomial ℕ S :=
  betaDemazure S β i + β • LinearMap.id

variable (S) in
lemma shiftedBetaDemazure_def (β : S) (i : ℕ) :
    shiftedBetaDemazure S β i = betaDemazure S β i + β • LinearMap.id := rfl

/-- Pointwise evaluation $\widehat{\pi}_i(f) = \pi_i(f) + \beta \cdot f$. -/
theorem shiftedBetaDemazure_apply (β : S) (i : ℕ) (f : MvPolynomial ℕ S) :
    shiftedBetaDemazure S β i f = betaDemazure S β i f + β • f := rfl

/-- Polynomial-scalar form $\widehat{\pi}_i(f) = \pi_i(f) + C(\beta) f$. -/
theorem shiftedBetaDemazure_eq_add_C_mul (β : S) (i : ℕ) (f : MvPolynomial ℕ S) :
    shiftedBetaDemazure S β i f = betaDemazure S β i f + MvPolynomial.C β * f := by
  rw [shiftedBetaDemazure_apply, MvPolynomial.smul_eq_C_mul]

/-- Characterizing polynomial identity
$(x_i - x_{i+1}) \pi_i(f) = (1 + \beta x_{i+1}) f - (1 + \beta x_i) s_i(f)$. -/
theorem mul_betaDemazure (β : S) (i : ℕ) (f : MvPolynomial ℕ S) :
    (MvPolynomial.X i - MvPolynomial.X (i + 1)) * betaDemazure S β i f =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * f -
        (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S (simpleReflection i) f := by
  rw [betaDemazure_apply, mul_adjNatDivDiff, map_mul, map_add, map_one, map_mul,
    MvPolynomial.rename_C, MvPolynomial.rename_X, Equiv.swap_apply_right,
    ← permAlgHom_simpleReflection]

/-- Uniqueness characterization of `betaDemazure S β i f`. -/
theorem betaDemazure_eq_iff (β : S) (i : ℕ) {f g : MvPolynomial ℕ S} :
    betaDemazure S β i f = g ↔
      (MvPolynomial.X i - MvPolynomial.X (i + 1)) * g =
        (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * f -
          (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S (simpleReflection i) f :=
  ⟨fun h ↦ h ▸ mul_betaDemazure β i f, fun h ↦
    MvPolynomial.isLeftRegular_X_sub_X (show i ≠ i + 1 by omega)
      (by dsimp only; rw [mul_betaDemazure, h])⟩

/-- Symmetric uniqueness characterization `g = betaDemazure S β i f`. -/
theorem eq_betaDemazure_iff (β : S) (i : ℕ) {f g : MvPolynomial ℕ S} :
    g = betaDemazure S β i f ↔
      (MvPolynomial.X i - MvPolynomial.X (i + 1)) * g =
        (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * f -
          (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S (simpleReflection i) f := by
  rw [eq_comm, betaDemazure_eq_iff]

/-- Factorization $\widehat{\pi}_i(f) = (1 + \beta x_i) \partial^{s_i}(f)$. -/
theorem shiftedBetaDemazure_eq_mul_adjNatDivDiff (β : S) (i : ℕ) (f : MvPolynomial ℕ S) :
    shiftedBetaDemazure S β i f =
      (1 + MvPolynomial.C β * MvPolynomial.X i) * adjNatDivDiff S i f := by
  apply MvPolynomial.isLeftRegular_X_sub_X (show i ≠ i + 1 by omega)
  dsimp only
  rw [shiftedBetaDemazure_eq_add_C_mul, mul_add, mul_betaDemazure,
    show (MvPolynomial.X i - MvPolynomial.X (i + 1)) *
        ((1 + MvPolynomial.C β * MvPolynomial.X i) * adjNatDivDiff S i f) =
      (1 + MvPolynomial.C β * MvPolynomial.X i) *
        ((MvPolynomial.X i - MvPolynomial.X (i + 1)) * adjNatDivDiff S i f) by ring,
    mul_adjNatDivDiff, ← permAlgHom_simpleReflection]
  ring

/-- Characterizing polynomial identity
$(x_i - x_{i+1}) \widehat{\pi}_i(f) = (1 + \beta x_i)(f - s_i(f))$. -/
theorem mul_shiftedBetaDemazure (β : S) (i : ℕ) (f : MvPolynomial ℕ S) :
    (MvPolynomial.X i - MvPolynomial.X (i + 1)) * shiftedBetaDemazure S β i f =
      (1 + MvPolynomial.C β * MvPolynomial.X i) *
        (f - permAlgHom S (simpleReflection i) f) := by
  rw [shiftedBetaDemazure_eq_mul_adjNatDivDiff, ← mul_assoc,
    mul_comm (MvPolynomial.X i - MvPolynomial.X (i + 1)) (1 + MvPolynomial.C β * MvPolynomial.X i),
    mul_assoc, mul_adjNatDivDiff, ← permAlgHom_simpleReflection]

/-- Uniqueness characterization of `shiftedBetaDemazure S β i f`. -/
theorem shiftedBetaDemazure_eq_iff (β : S) (i : ℕ) {f g : MvPolynomial ℕ S} :
    shiftedBetaDemazure S β i f = g ↔
      (MvPolynomial.X i - MvPolynomial.X (i + 1)) * g =
        (1 + MvPolynomial.C β * MvPolynomial.X i) *
          (f - permAlgHom S (simpleReflection i) f) :=
  ⟨fun h ↦ h ▸ mul_shiftedBetaDemazure β i f, fun h ↦
    MvPolynomial.isLeftRegular_X_sub_X (show i ≠ i + 1 by omega)
      (by dsimp only; rw [mul_shiftedBetaDemazure, h])⟩

/-- Evaluation of $\pi_i$ at $1$: $\pi_i(1) = -\beta$. -/
@[simp, grind =] theorem betaDemazure_one (β : S) (i : ℕ) :
    betaDemazure S β i 1 = -MvPolynomial.C β := by
  rw [betaDemazure_eq_iff, map_one]; ring

/-- Evaluation of $\pi_i$ on scalar constants: $\pi_i(c) = -\beta c$. -/
@[simp, grind =] theorem betaDemazure_C (β c : S) (i : ℕ) :
    betaDemazure S β i (MvPolynomial.C c) = -MvPolynomial.C (β * c) := by
  rw [betaDemazure_eq_iff, permAlgHom_C, map_mul]; ring

/-- Evaluation of $\widehat{\pi}_i$ at $1$: $\widehat{\pi}_i(1) = 0$. -/
@[simp, grind =] theorem shiftedBetaDemazure_one (β : S) (i : ℕ) :
    shiftedBetaDemazure S β i 1 = 0 := by
  rw [shiftedBetaDemazure_eq_mul_adjNatDivDiff, adjNatDivDiff_one, mul_zero]

/-- Evaluation of $\widehat{\pi}_i$ on scalar constants: $\widehat{\pi}_i(c) = 0$. -/
@[simp, grind =] theorem shiftedBetaDemazure_C (β c : S) (i : ℕ) :
    shiftedBetaDemazure S β i (MvPolynomial.C c) = 0 := by
  rw [shiftedBetaDemazure_eq_mul_adjNatDivDiff, adjNatDivDiff_C, mul_zero]

/-- Action of $\pi_i$ on $x_i$: $\pi_i(x_i) = 1$. -/
@[simp, grind =] theorem betaDemazure_X_self (β : S) (i : ℕ) :
    betaDemazure S β i (MvPolynomial.X i) = 1 := by
  rw [betaDemazure_eq_iff, permAlgHom_X, simpleReflection_apply_self]; ring

/-- Action of $\pi_i$ on $x_{i+1}$: $\pi_i(x_{i+1}) = -(1 + \beta(x_i + x_{i+1}))$. -/
theorem betaDemazure_X_succ (β : S) (i : ℕ) :
    betaDemazure S β i (MvPolynomial.X (i + 1)) =
      -(1 + MvPolynomial.C β * (MvPolynomial.X i + MvPolynomial.X (i + 1))) := by
  rw [betaDemazure_eq_iff, permAlgHom_X, simpleReflection_apply_succ]; ring

/-- Action of $\pi_i$ on $x_k$ for $k \notin \{i, i + 1\}$: $\pi_i(x_k) = -\beta x_k$. -/
theorem betaDemazure_X_of_ne (β : S) {i k : ℕ} (hki : k ≠ i) (hki1 : k ≠ i + 1) :
    betaDemazure S β i (MvPolynomial.X k) = -MvPolynomial.C β * MvPolynomial.X k := by
  rw [betaDemazure_eq_iff, permAlgHom_X, simpleReflection_apply_of_ne hki hki1]; ring

/-- Action of $\widehat{\pi}_i$ on $x_i$: $\widehat{\pi}_i(x_i) = 1 + \beta x_i$. -/
theorem shiftedBetaDemazure_X_self (β : S) (i : ℕ) :
    shiftedBetaDemazure S β i (MvPolynomial.X i) = 1 + MvPolynomial.C β * MvPolynomial.X i := by
  rw [shiftedBetaDemazure_eq_mul_adjNatDivDiff, adjNatDivDiff_X_self, mul_one]

/-- Action of $\widehat{\pi}_i$ on $x_{i+1}$: $\widehat{\pi}_i(x_{i+1}) = -(1 + \beta x_i)$. -/
theorem shiftedBetaDemazure_X_succ (β : S) (i : ℕ) :
    shiftedBetaDemazure S β i (MvPolynomial.X (i + 1)) =
      -(1 + MvPolynomial.C β * MvPolynomial.X i) := by
  rw [shiftedBetaDemazure_eq_mul_adjNatDivDiff, adjNatDivDiff_X_succ, mul_neg, mul_one]

/-- Action of $\widehat{\pi}_i$ on $x_k$ for $k \notin \{i, i + 1\}$ vanishes. -/
theorem shiftedBetaDemazure_X_of_ne (β : S) {i k : ℕ} (hki : k ≠ i) (hki1 : k ≠ i + 1) :
    shiftedBetaDemazure S β i (MvPolynomial.X k) = 0 := by
  rw [shiftedBetaDemazure_eq_mul_adjNatDivDiff, adjNatDivDiff_X_of_ne hki hki1, mul_zero]

/-- Action of $\pi_i$ on a scaled linear difference $(x_i - y) u$:
$\pi_i((x_i - y) u) = (1 + \beta y) u$. -/
theorem betaDemazure_sub_C_mul_C (β y u : S) (i : ℕ) :
    betaDemazure S β i ((MvPolynomial.X i - MvPolynomial.C y) * MvPolynomial.C u) =
      MvPolynomial.C ((1 + β * y) * u) := by
  simp only [betaDemazure_eq_iff, map_mul, map_sub, map_add, map_one, permAlgHom_X,
    simpleReflection_apply_self, permAlgHom_C]
  ring

/-- Every image $\pi_i(f)$ is invariant under the simple reflection $s_i$. -/
@[simp, grind =] theorem permAlgHom_simpleReflection_betaDemazure (β : S) (i : ℕ)
    (f : MvPolynomial ℕ S) :
    permAlgHom S (simpleReflection i) (betaDemazure S β i f) = betaDemazure S β i f := by
  apply MvPolynomial.isLeftRegular_X_sub_X (show i ≠ i + 1 by omega)
  dsimp only
  have h := congrArg (permAlgHom S (simpleReflection i)) (mul_betaDemazure β i f)
  rw [map_mul, map_sub, map_sub, permAlgHom_X, permAlgHom_X, simpleReflection_apply_self,
    simpleReflection_apply_succ, map_mul, map_mul, map_add, map_add, map_one, map_mul, map_mul,
    permAlgHom_C, permAlgHom_X, permAlgHom_X, simpleReflection_apply_self,
    simpleReflection_apply_succ, permAlgHom_simpleReflection_self] at h
  linear_combination -h - mul_betaDemazure β i f

/-- On $s_i$-invariant polynomials, $\pi_i(f) = -\beta f$. -/
theorem betaDemazure_of_permAlgHom_eq {β : S} {i : ℕ} {f : MvPolynomial ℕ S}
    (hf : permAlgHom S (simpleReflection i) f = f) :
    betaDemazure S β i f = -MvPolynomial.C β * f := by
  rw [betaDemazure_eq_iff, hf]; ring

/-- On $s_i$-invariant polynomials, $\widehat{\pi}_i(f) = 0$. -/
theorem shiftedBetaDemazure_of_permAlgHom_eq {β : S} {i : ℕ} {f : MvPolynomial ℕ S}
    (hf : permAlgHom S (simpleReflection i) f = f) :
    shiftedBetaDemazure S β i f = 0 := by
  rw [shiftedBetaDemazure_eq_iff, mul_zero, hf, sub_self, mul_zero]

/-- If neither $i$ nor $i + 1$ occurs in `f.vars`, then $\pi_i(f) = -\beta f$. -/
theorem betaDemazure_of_notMem_vars (β : S) {i : ℕ} {f : MvPolynomial ℕ S}
    (hi : i ∉ f.vars) (hi1 : i + 1 ∉ f.vars) :
    betaDemazure S β i f = -MvPolynomial.C β * f :=
  betaDemazure_of_permAlgHom_eq <| permAlgHom_eq_self_of_notMem_vars fun _ hk ↦
    simpleReflection_apply_of_ne (fun h ↦ hi (h ▸ hk)) (fun h ↦ hi1 (h ▸ hk))

/-- If neither $i$ nor $i + 1$ occurs in `f.vars`, then $\widehat{\pi}_i(f) = 0$. -/
theorem shiftedBetaDemazure_eq_zero_of_notMem_vars (β : S) {i : ℕ} {f : MvPolynomial ℕ S}
    (hi : i ∉ f.vars) (hi1 : i + 1 ∉ f.vars) :
    shiftedBetaDemazure S β i f = 0 := by
  rw [shiftedBetaDemazure_eq_mul_adjNatDivDiff, adjNatDivDiff_eq_zero_of_notMem_vars hi hi1,
    mul_zero]

/-- First twisted Leibniz rule
$\pi_i(f g) = \pi_i(f) g + (1 + \beta x_i) s_i(f) \partial^{s_i}(g)$. -/
theorem betaDemazure_mul_left (β : S) (i : ℕ) (f g : MvPolynomial ℕ S) :
    betaDemazure S β i (f * g) =
      betaDemazure S β i f * g +
        (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S (simpleReflection i) f *
          adjNatDivDiff S i g := by
  rw [betaDemazure_eq_iff, mul_add, ← mul_assoc, mul_betaDemazure,
    show (MvPolynomial.X i - MvPolynomial.X (i + 1)) *
        ((1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S (simpleReflection i) f *
          adjNatDivDiff S i g) =
      (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S (simpleReflection i) f *
        ((MvPolynomial.X i - MvPolynomial.X (i + 1)) * adjNatDivDiff S i g) by ring,
    mul_adjNatDivDiff, ← permAlgHom_simpleReflection, map_mul]
  ring

/-- Second twisted Leibniz rule
$\pi_i(f g) = f \pi_i(g) + (1 + \beta x_i) \partial^{s_i}(f) s_i(g)$. -/
theorem betaDemazure_mul_right (β : S) (i : ℕ) (f g : MvPolynomial ℕ S) :
    betaDemazure S β i (f * g) =
      f * betaDemazure S β i g +
        (1 + MvPolynomial.C β * MvPolynomial.X i) * adjNatDivDiff S i f *
          permAlgHom S (simpleReflection i) g := by
  rw [mul_comm f g, betaDemazure_mul_left]; ring

/-- Twisted Leibniz rule $\widehat{\pi}_i(f g) = \widehat{\pi}_i(f) g + s_i(f) \widehat{\pi}_i(g)$
for the shifted $\beta$-Demazure operator. -/
theorem shiftedBetaDemazure_mul (β : S) (i : ℕ) (f g : MvPolynomial ℕ S) :
    shiftedBetaDemazure S β i (f * g) =
      shiftedBetaDemazure S β i f * g +
        permAlgHom S (simpleReflection i) f * shiftedBetaDemazure S β i g := by
  rw [shiftedBetaDemazure_eq_mul_adjNatDivDiff, adjNatDivDiff_mul,
    ← permAlgHom_simpleReflection, shiftedBetaDemazure_eq_mul_adjNatDivDiff,
    shiftedBetaDemazure_eq_mul_adjNatDivDiff]
  ring

/-- Symmetric twisted Leibniz rule
$\widehat{\pi}_i(f g) = f \widehat{\pi}_i(g) + \widehat{\pi}_i(f) s_i(g)$. -/
theorem shiftedBetaDemazure_mul_symm (β : S) (i : ℕ) (f g : MvPolynomial ℕ S) :
    shiftedBetaDemazure S β i (f * g) =
      f * shiftedBetaDemazure S β i g +
        shiftedBetaDemazure S β i f * permAlgHom S (simpleReflection i) g := by
  rw [mul_comm f g, shiftedBetaDemazure_mul]; ring

/-- Symmetric-factor linearity for $\pi_i$: if $s_i(f) = f$, then $\pi_i(f g) = f \pi_i(g)$. -/
theorem betaDemazure_mul_of_permAlgHom_eq (β : S) {i : ℕ} {f : MvPolynomial ℕ S}
    (hf : permAlgHom S (simpleReflection i) f = f) (g : MvPolynomial ℕ S) :
    betaDemazure S β i (f * g) = f * betaDemazure S β i g := by
  rw [betaDemazure_mul_right,
    (adjNatDivDiff_eq_zero_iff i).mpr (by rwa [← permAlgHom_simpleReflection]),
    mul_zero, zero_mul, add_zero]

/-- Symmetric-factor linearity for $\widehat{\pi}_i$: if $s_i(f) = f$, then
$\widehat{\pi}_i(f g) = f \widehat{\pi}_i(g)$. -/
theorem shiftedBetaDemazure_mul_of_permAlgHom_eq (β : S) {i : ℕ} {f : MvPolynomial ℕ S}
    (hf : permAlgHom S (simpleReflection i) f = f) (g : MvPolynomial ℕ S) :
    shiftedBetaDemazure S β i (f * g) = f * shiftedBetaDemazure S β i g := by
  rw [shiftedBetaDemazure_mul, shiftedBetaDemazure_of_permAlgHom_eq hf, zero_mul, zero_add, hf]

/-- Pointwise $0$-Hecke quadratic relation $\pi_i(\pi_i(f)) = (-\beta) \cdot \pi_i(f)$. -/
theorem betaDemazure_betaDemazure_self (β : S) (i : ℕ) (f : MvPolynomial ℕ S) :
    betaDemazure S β i (betaDemazure S β i f) = (-β) • betaDemazure S β i f := by
  rw [betaDemazure_of_permAlgHom_eq (permAlgHom_simpleReflection_betaDemazure β i f),
    neg_smul, MvPolynomial.smul_eq_C_mul, neg_mul]

/-- Operator $0$-Hecke quadratic relation $\pi_i \circ \pi_i = (-\beta) \pi_i$. -/
theorem betaDemazure_mul_self (β : S) (i : ℕ) :
    betaDemazure S β i * betaDemazure S β i = (-β) • betaDemazure S β i :=
  LinearMap.ext fun f ↦ betaDemazure_betaDemazure_self β i f

/-- Pointwise $0$-Hecke quadratic relation
$\widehat{\pi}_i(\widehat{\pi}_i(f)) = \beta \cdot \widehat{\pi}_i(f)$. -/
theorem shiftedBetaDemazure_shiftedBetaDemazure_self (β : S) (i : ℕ) (f : MvPolynomial ℕ S) :
    shiftedBetaDemazure S β i (shiftedBetaDemazure S β i f) =
      β • shiftedBetaDemazure S β i f := by
  simp only [shiftedBetaDemazure_apply, map_add, map_smul]
  simp only [betaDemazure_betaDemazure_self, neg_smul, MvPolynomial.smul_eq_C_mul]
  ring

/-- Operator $0$-Hecke quadratic relation
$\widehat{\pi}_i \circ \widehat{\pi}_i = \beta \widehat{\pi}_i$. -/
theorem shiftedBetaDemazure_mul_self (β : S) (i : ℕ) :
    shiftedBetaDemazure S β i * shiftedBetaDemazure S β i = β • shiftedBetaDemazure S β i :=
  LinearMap.ext fun f ↦ shiftedBetaDemazure_shiftedBetaDemazure_self β i f

/-- Pointwise distant commutativity $\pi_i(\pi_j(f)) = \pi_j(\pi_i(f))$ for $|i - j| \ge 2$. -/
theorem betaDemazure_comm_apply (β : S) {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i)
    (f : MvPolynomial ℕ S) :
    betaDemazure S β i (betaDemazure S β j f) = betaDemazure S β j (betaDemazure S β i f) := by
  apply MvPolynomial.isLeftRegular_X_sub_X (show i ≠ i + 1 by omega)
  apply MvPolynomial.isLeftRegular_X_sub_X (show j ≠ j + 1 by omega)
  dsimp only
  have hsij : simpleReflection i * simpleReflection j = simpleReflection j * simpleReflection i :=
    simpleReflection_comm h
  have hsi_j : (simpleReflection i : Equiv.Perm ℕ) j = j :=
    simpleReflection_apply_of_ne (by omega) (by omega)
  have hsi_j1 : (simpleReflection i : Equiv.Perm ℕ) (j + 1) = j + 1 :=
    simpleReflection_apply_of_ne (by omega) (by omega)
  have hsj_i : (simpleReflection j : Equiv.Perm ℕ) i = i :=
    simpleReflection_apply_of_ne (by omega) (by omega)
  have hsj_i1 : (simpleReflection j : Equiv.Perm ℕ) (i + 1) = i + 1 :=
    simpleReflection_apply_of_ne (by omega) (by omega)
  have eqL1 := mul_betaDemazure β i (betaDemazure S β j f)
  have eqL2 := mul_betaDemazure β j f
  have eqL3 : (MvPolynomial.X j - MvPolynomial.X (j + 1)) *
        permAlgHom S (simpleReflection i) (betaDemazure S β j f) =
      (1 + MvPolynomial.C β * MvPolynomial.X (j + 1)) * permAlgHom S (simpleReflection i) f -
        (1 + MvPolynomial.C β * MvPolynomial.X j) *
          permAlgHom S (simpleReflection i * simpleReflection j) f := by
    have ht := congrArg (permAlgHom S (simpleReflection i)) eqL2
    simpa only [map_mul, map_sub, map_add, map_one, permAlgHom_C, permAlgHom_X, hsi_j, hsi_j1,
      ← permAlgHom_mul] using ht
  have eqR1 := mul_betaDemazure β j (betaDemazure S β i f)
  have eqR2 := mul_betaDemazure β i f
  have eqR3 : (MvPolynomial.X i - MvPolynomial.X (i + 1)) *
        permAlgHom S (simpleReflection j) (betaDemazure S β i f) =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * permAlgHom S (simpleReflection j) f -
        (1 + MvPolynomial.C β * MvPolynomial.X i) *
          permAlgHom S (simpleReflection i * simpleReflection j) f := by
    have ht := congrArg (permAlgHom S (simpleReflection j)) eqR2
    simpa only [map_mul, map_sub, map_add, map_one, permAlgHom_C, permAlgHom_X, hsj_i, hsj_i1,
      ← permAlgHom_mul, hsij] using ht
  linear_combination
    (MvPolynomial.X j - MvPolynomial.X (j + 1)) * eqL1 +
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * eqL2 -
      (1 + MvPolynomial.C β * MvPolynomial.X i) * eqL3 -
    ((MvPolynomial.X i - MvPolynomial.X (i + 1)) * eqR1 +
      (1 + MvPolynomial.C β * MvPolynomial.X (j + 1)) * eqR2 -
      (1 + MvPolynomial.C β * MvPolynomial.X j) * eqR3)

/-- Distant $\beta$-Demazure operators ($|i - j| \ge 2$) commute. -/
theorem betaDemazure_comm (β : S) {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    betaDemazure S β i * betaDemazure S β j = betaDemazure S β j * betaDemazure S β i :=
  LinearMap.ext fun f ↦ betaDemazure_comm_apply β h f

/-- Pointwise distant commutativity for `shiftedBetaDemazure`. -/
theorem shiftedBetaDemazure_comm_apply (β : S) {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i)
    (f : MvPolynomial ℕ S) :
    shiftedBetaDemazure S β i (shiftedBetaDemazure S β j f) =
      shiftedBetaDemazure S β j (shiftedBetaDemazure S β i f) := by
  simp only [shiftedBetaDemazure_apply, map_add, map_smul]
  simp only [betaDemazure_comm_apply β h, MvPolynomial.smul_eq_C_mul]
  ring

/-- Distant shifted $\beta$-Demazure operators ($|i - j| \ge 2$) commute. -/
theorem shiftedBetaDemazure_comm (β : S) {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    shiftedBetaDemazure S β i * shiftedBetaDemazure S β j =
      shiftedBetaDemazure S β j * shiftedBetaDemazure S β i :=
  LinearMap.ext fun f ↦ shiftedBetaDemazure_comm_apply β h f

/-- Pointwise Yang–Baxter braid relation
$\pi_i(\pi_{i+1}(\pi_i(f))) = \pi_{i+1}(\pi_i(\pi_{i+1}(f)))$. -/
theorem betaDemazure_braid_apply (β : S) (i : ℕ) (f : MvPolynomial ℕ S) :
    betaDemazure S β i (betaDemazure S β (i + 1) (betaDemazure S β i f)) =
      betaDemazure S β (i + 1) (betaDemazure S β i (betaDemazure S β (i + 1) f)) := by
  apply MvPolynomial.isLeftRegular_X_sub_X (show i ≠ i + 2 by omega)
  apply MvPolynomial.isLeftRegular_X_sub_X (show i + 1 ≠ i + 2 by omega)
  apply MvPolynomial.isLeftRegular_X_sub_X (show i ≠ i + 1 by omega)
  dsimp only
  set s₀ := simpleReflection i; set s₁ := simpleReflection (i + 1)
  set g := betaDemazure S β i f; set h := betaDemazure S β (i + 1) f
  have hs₀_0 : (s₀ : Equiv.Perm ℕ) i = i + 1 := simpleReflection_apply_self i
  have hs₀_1 : (s₀ : Equiv.Perm ℕ) (i + 1) = i := simpleReflection_apply_succ i
  have hs₀_2 : (s₀ : Equiv.Perm ℕ) (i + 2) = i + 2 :=
    simpleReflection_apply_of_ne (by omega) (by omega)
  have hs₁_0 : (s₁ : Equiv.Perm ℕ) i = i := simpleReflection_apply_of_ne (by omega) (by omega)
  have hs₁_1 : (s₁ : Equiv.Perm ℕ) (i + 1) = i + 2 := simpleReflection_apply_self (i + 1)
  have hs₁_2 : (s₁ : Equiv.Perm ℕ) (i + 2) = i + 1 := simpleReflection_apply_succ (i + 1)
  have hs₀_g : permAlgHom S s₀ g = g := permAlgHom_simpleReflection_betaDemazure β i f
  have hs₁_h : permAlgHom S s₁ h = h := permAlgHom_simpleReflection_betaDemazure β (i + 1) f
  have eqL1 := mul_betaDemazure β i (betaDemazure S β (i + 1) g)
  have eqL2 : (MvPolynomial.X (i + 1) - MvPolynomial.X (i + 2)) * betaDemazure S β (i + 1) g =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 2)) * g -
        (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * permAlgHom S s₁ g :=
    mul_betaDemazure β (i + 1) g
  have eqL3 : (MvPolynomial.X i - MvPolynomial.X (i + 2)) *
        permAlgHom S s₀ (betaDemazure S β (i + 1) g) =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 2)) * g -
        (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S (s₀ * s₁) g := by
    have ht := congrArg (permAlgHom S s₀) eqL2
    simpa only [map_mul, map_sub, map_add, map_one, permAlgHom_C, permAlgHom_X, hs₀_1, hs₀_2,
      hs₀_g, ← permAlgHom_mul] using ht
  have eqLg : (MvPolynomial.X i - MvPolynomial.X (i + 1)) * g =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * f -
        (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S s₀ f := mul_betaDemazure β i f
  have eqL4 : (MvPolynomial.X i - MvPolynomial.X (i + 2)) * permAlgHom S s₁ g =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 2)) * permAlgHom S s₁ f -
        (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S (s₁ * s₀) f := by
    have ht := congrArg (permAlgHom S s₁) eqLg
    simpa only [map_mul, map_sub, map_add, map_one, permAlgHom_C, permAlgHom_X, hs₁_0, hs₁_1,
      ← permAlgHom_mul] using ht
  have eqL5 : (MvPolynomial.X (i + 1) - MvPolynomial.X (i + 2)) * permAlgHom S (s₀ * s₁) g =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 2)) * permAlgHom S (s₀ * s₁) f -
        (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * permAlgHom S (s₀ * s₁ * s₀) f := by
    have ht := congrArg (permAlgHom S s₀) eqL4
    simpa only [map_mul, map_sub, map_add, map_one, permAlgHom_C, permAlgHom_X, hs₀_0, hs₀_2,
      ← permAlgHom_mul, mul_assoc] using ht
  have eqR1 : (MvPolynomial.X (i + 1) - MvPolynomial.X (i + 2)) *
        betaDemazure S β (i + 1) (betaDemazure S β i h) =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 2)) * betaDemazure S β i h -
        (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) *
          permAlgHom S s₁ (betaDemazure S β i h) :=
    mul_betaDemazure β (i + 1) (betaDemazure S β i h)
  have eqR2 : (MvPolynomial.X i - MvPolynomial.X (i + 1)) * betaDemazure S β i h =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * h -
        (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S s₀ h :=
    mul_betaDemazure β i h
  have eqR3 : (MvPolynomial.X i - MvPolynomial.X (i + 2)) *
        permAlgHom S s₁ (betaDemazure S β i h) =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 2)) * h -
        (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S (s₁ * s₀) h := by
    have ht := congrArg (permAlgHom S s₁) eqR2
    simpa only [map_mul, map_sub, map_add, map_one, permAlgHom_C, permAlgHom_X, hs₁_0, hs₁_1,
      hs₁_h, ← permAlgHom_mul] using ht
  have eqRh : (MvPolynomial.X (i + 1) - MvPolynomial.X (i + 2)) * h =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 2)) * f -
        (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * permAlgHom S s₁ f :=
    mul_betaDemazure β (i + 1) f
  have eqR4 : (MvPolynomial.X i - MvPolynomial.X (i + 2)) * permAlgHom S s₀ h =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 2)) * permAlgHom S s₀ f -
        (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S (s₀ * s₁) f := by
    have ht := congrArg (permAlgHom S s₀) eqRh
    simpa only [map_mul, map_sub, map_add, map_one, permAlgHom_C, permAlgHom_X, hs₀_1, hs₀_2,
      ← permAlgHom_mul] using ht
  have eqR5 : (MvPolynomial.X i - MvPolynomial.X (i + 1)) * permAlgHom S (s₁ * s₀) h =
      (1 + MvPolynomial.C β * MvPolynomial.X (i + 1)) * permAlgHom S (s₁ * s₀) f -
        (1 + MvPolynomial.C β * MvPolynomial.X i) * permAlgHom S (s₀ * s₁ * s₀) f := by
    have ht := congrArg (permAlgHom S s₁) eqR4
    simp only [map_mul, map_sub, map_add, map_one, permAlgHom_C, permAlgHom_X, hs₁_0, hs₁_2,
      ← permAlgHom_mul] at ht
    rwa [show s₁ * (s₀ * s₁) = s₀ * s₁ * s₀ by
      rw [← mul_assoc]; exact (simpleReflection_braid i).symm] at ht
  set c₀ := 1 + MvPolynomial.C β * MvPolynomial.X i
  set c₁ := 1 + MvPolynomial.C β * MvPolynomial.X (i + 1)
  set c₂ := 1 + MvPolynomial.C β * MvPolynomial.X (i + 2)
  set d₀₁ : MvPolynomial ℕ S := MvPolynomial.X i - MvPolynomial.X (i + 1)
  set d₀₂ : MvPolynomial ℕ S := MvPolynomial.X i - MvPolynomial.X (i + 2)
  set d₁₂ : MvPolynomial ℕ S := MvPolynomial.X (i + 1) - MvPolynomial.X (i + 2)
  have hc_ident : d₀₂ * c₁ - d₁₂ * c₀ = d₀₁ * c₂ := by simp only [c₀, c₁, c₂, d₀₁, d₀₂, d₁₂]; ring
  linear_combination
    d₀₂ * d₁₂ * eqL1 + d₀₂ * c₁ * eqL2 - d₁₂ * c₀ * eqL3 + c₂ * g * hc_ident +
      c₂ ^ 2 * eqLg - c₁ ^ 2 * eqL4 + c₀ ^ 2 * eqL5 -
    (d₀₂ * d₀₁ * eqR1 + d₀₂ * c₂ * eqR2 - d₀₁ * c₁ * eqR3 +
      c₁ * c₂ * eqRh - c₀ * c₂ * eqR4 + c₀ * c₁ * eqR5)

/-- Operator Yang–Baxter braid relation $\pi_i \circ \pi_{i+1} \circ \pi_i =
\pi_{i+1} \circ \pi_i \circ \pi_{i+1}$. -/
theorem betaDemazure_braid (β : S) (i : ℕ) :
    betaDemazure S β i * betaDemazure S β (i + 1) * betaDemazure S β i =
      betaDemazure S β (i + 1) * betaDemazure S β i * betaDemazure S β (i + 1) :=
  LinearMap.ext fun f ↦ betaDemazure_braid_apply β i f

/-- Pointwise Yang–Baxter braid relation for `shiftedBetaDemazure`. -/
theorem shiftedBetaDemazure_braid_apply (β : S) (i : ℕ) (f : MvPolynomial ℕ S) :
    shiftedBetaDemazure S β i (shiftedBetaDemazure S β (i + 1) (shiftedBetaDemazure S β i f)) =
      shiftedBetaDemazure S β (i + 1)
        (shiftedBetaDemazure S β i (shiftedBetaDemazure S β (i + 1) f)) := by
  simp only [shiftedBetaDemazure_apply, map_add, map_smul]
  simp only [betaDemazure_betaDemazure_self, betaDemazure_braid_apply β i, neg_smul,
    MvPolynomial.smul_eq_C_mul]
  ring

/-- Operator Yang–Baxter braid relation $\widehat{\pi}_i \circ \widehat{\pi}_{i+1} \circ
\widehat{\pi}_i = \widehat{\pi}_{i+1} \circ \widehat{\pi}_i \circ \widehat{\pi}_{i+1}$. -/
theorem shiftedBetaDemazure_braid (β : S) (i : ℕ) :
    shiftedBetaDemazure S β i * shiftedBetaDemazure S β (i + 1) * shiftedBetaDemazure S β i =
      shiftedBetaDemazure S β (i + 1) * shiftedBetaDemazure S β i *
        shiftedBetaDemazure S β (i + 1) :=
  LinearMap.ext fun f ↦ shiftedBetaDemazure_braid_apply β i f

/-- Specialization of $\pi_i$ at $\beta = 0$ recovers $\partial^{s_i}$. -/
@[simp, grind =] theorem betaDemazure_zero (i : ℕ) :
    betaDemazure S 0 i = adjNatDivDiff S i :=
  LinearMap.ext fun f ↦ by simp [betaDemazure_apply]

/-- Specialization of $\widehat{\pi}_i$ at $\beta = 0$ recovers $\partial^{s_i}$. -/
@[simp, grind =] theorem shiftedBetaDemazure_zero (i : ℕ) :
    shiftedBetaDemazure S 0 i = adjNatDivDiff S i := by
  rw [shiftedBetaDemazure_def, betaDemazure_zero, zero_smul, add_zero]

/-- Base change commutes with `betaDemazure`. -/
theorem map_betaDemazure {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (ψ : S₁ →+* S₂) (β : S₁) (i : ℕ) (f : MvPolynomial ℕ S₁) :
    MvPolynomial.map ψ (betaDemazure S₁ β i f) =
      betaDemazure S₂ (ψ β) i (MvPolynomial.map ψ f) := by
  rw [betaDemazure_apply, map_adjNatDivDiff, (MvPolynomial.map ψ).map_mul,
    (MvPolynomial.map ψ).map_add, (MvPolynomial.map ψ).map_one, (MvPolynomial.map ψ).map_mul,
    MvPolynomial.map_C, MvPolynomial.map_X, ← betaDemazure_apply]

/-- Base change commutes with `shiftedBetaDemazure`. -/
theorem map_shiftedBetaDemazure {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (ψ : S₁ →+* S₂) (β : S₁) (i : ℕ) (f : MvPolynomial ℕ S₁) :
    MvPolynomial.map ψ (shiftedBetaDemazure S₁ β i f) =
      shiftedBetaDemazure S₂ (ψ β) i (MvPolynomial.map ψ f) := by
  rw [shiftedBetaDemazure_eq_mul_adjNatDivDiff, (MvPolynomial.map ψ).map_mul,
    (MvPolynomial.map ψ).map_add, (MvPolynomial.map ψ).map_one, (MvPolynomial.map ψ).map_mul,
    MvPolynomial.map_C, MvPolynomial.map_X, map_adjNatDivDiff,
    ← shiftedBetaDemazure_eq_mul_adjNatDivDiff]

end SimpleDemazure

section PermDemazure

private lemma list_le_foldr_max_nat (M : List ℕ) {a : ℕ} (ha : a ∈ M) : a ≤ M.foldr max 0 := by
  induction M with
  | nil => simp at ha
  | cons _ _ ih =>
    exact (List.mem_cons.mp ha).elim (fun h ↦ h ▸ le_max_left _ _)
      fun h ↦ (ih h).trans (le_max_right _ _)

private lemma map_val_pmap_fin_nat {N : ℕ} (L : List ℕ) (hL : ∀ r ∈ L, r < N) :
    (L.pmap (fun r hr ↦ (⟨r, hr⟩ : Fin N)) hL).map Fin.val = L := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg (a :: ·) (ih fun r hr ↦ hL r (List.mem_cons_of_mem a hr))

private lemma prod_map_eq_of_reduced_wordProd_eq {G : Type*} [Monoid G] (op : ℕ → G)
    (hcomm : ∀ {i j : ℕ}, i + 2 ≤ j ∨ j + 2 ≤ i → op i * op j = op j * op i)
    (hbraid : ∀ i : ℕ, op i * op (i + 1) * op i = op (i + 1) * op i * op (i + 1))
    {w : SymmInf} {L₁ L₂ : List ℕ}
    (hp₁ : wordProd L₁ = w) (hl₁ : L₁.length = coxeterLength w)
    (hp₂ : wordProd L₂ = w) (hl₂ : L₂.length = coxeterLength w) :
    (L₁.map op).prod = (L₂.map op).prod := by
  set n := max (L₁.foldr max 0 + 2) (L₂.foldr max 0 + 2)
  have hL₁ : ∀ a ∈ L₁, a < n - 1 := fun a ha ↦ by have := list_le_foldr_max_nat L₁ ha; omega
  have hL₂ : ∀ a ∈ L₂, a < n - 1 := fun a ha ↦ by have := list_le_foldr_max_nat L₂ ha; omega
  let ω₁ : List (Fin (n - 1)) := L₁.pmap (fun a ha ↦ ⟨a, ha⟩) hL₁
  let ω₂ : List (Fin (n - 1)) := L₂.pmap (fun a ha ↦ ⟨a, ha⟩) hL₂
  have hmap₁ : ω₁.map Fin.val = L₁ := map_val_pmap_fin_nat L₁ hL₁
  have hmap₂ : ω₂.map Fin.val = L₂ := map_val_pmap_fin_nat L₂ hL₂
  have hred₁ : (TauCeti.permCoxeterSystem n).IsReduced ω₁ := by
    rw [CoxeterSystem.IsReduced, ← coxeterLength_ofPermFin n, ofPermFin_wordProd, hmap₁, hp₁,
      ← hl₁, List.length_pmap]
  have hred₂ : (TauCeti.permCoxeterSystem n).IsReduced ω₂ := by
    rw [CoxeterSystem.IsReduced, ← coxeterLength_ofPermFin n, ofPermFin_wordProd, hmap₂, hp₂,
      ← hl₂, List.length_pmap]
  have hprod : (TauCeti.permCoxeterSystem n).wordProd ω₁ =
      (TauCeti.permCoxeterSystem n).wordProd ω₂ := ofPermFin_injective n <| by
    rw [ofPermFin_wordProd, ofPermFin_wordProd, hmap₁, hmap₂, hp₁, hp₂]
  have hbraid_fin : ∀ r s : Fin (n - 1),
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) r s).map (fun x ↦ op x.val)).prod =
        ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) s r).map (fun x ↦ op x.val)).prod := by
    intro r s; rcases eq_or_ne r s with rfl | hrs; · rfl
    have hv : (r : ℕ) ≠ (s : ℕ) := fun h ↦ hrs (Fin.ext h)
    by_cases hadj : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r
    · rw [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_three hadj,
        CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_three hadj.symm,
        TauCeti.prod_map_alternatingWord_three, TauCeti.prod_map_alternatingWord_three]
      rcases hadj with h1 | h2
      · rw [← h1]; exact (hbraid r.val).symm
      · rw [← h2]; exact hbraid s.val
    · have h2 : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r := by omega
      rw [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_two h2,
        CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_two h2.symm,
        TauCeti.prod_map_alternatingWord_two, TauCeti.prod_map_alternatingWord_two]
      exact hcomm h2
  have hmats := TauCeti.matsumoto (TauCeti.permCoxeterSystem n) (fun x : Fin (n - 1) ↦ op x.val)
    hbraid_fin hred₁ hred₂ hprod
  have hm₁ : ω₁.map (fun x ↦ op x.val) = L₁.map op := by rw [← hmap₁, List.map_map]; rfl
  have hm₂ : ω₂.map (fun x ↦ op x.val) = L₂.map op := by rw [← hmap₂, List.map_map]; rfl
  rwa [hm₁, hm₂] at hmats

variable {S : Type*} [CommRing S]

variable (S) in
/-- The permutation $\beta$-Demazure operator $\pi_w : S[x] \to_S S[x]$ along any reduced word
of $w \in S_\infty$. -/
@[expose] noncomputable def betaDemazurePerm (β : S) (w : SymmInf) :
    MvPolynomial ℕ S →ₗ[S] MvPolynomial ℕ S :=
  ((Classical.choose (exists_reduced_word w)).map (betaDemazure S β)).prod

variable (S) in
lemma betaDemazurePerm_def (β : S) (w : SymmInf) :
    betaDemazurePerm S β w =
      ((Classical.choose (exists_reduced_word w)).map (betaDemazure S β)).prod := rfl

variable (S) in
/-- The shifted permutation $\beta$-Demazure operator $\widehat{\pi}_w : S[x] \to_S S[x]$ along
any reduced word of $w \in S_\infty$. -/
@[expose] noncomputable def shiftedBetaDemazurePerm (β : S) (w : SymmInf) :
    MvPolynomial ℕ S →ₗ[S] MvPolynomial ℕ S :=
  ((Classical.choose (exists_reduced_word w)).map (shiftedBetaDemazure S β)).prod

variable (S) in
lemma shiftedBetaDemazurePerm_def (β : S) (w : SymmInf) :
    shiftedBetaDemazurePerm S β w =
      ((Classical.choose (exists_reduced_word w)).map (shiftedBetaDemazure S β)).prod := rfl

/-- Word independence of $\pi_w$: for any reduced word `L` of `w`,
`betaDemazurePerm S β w = (L.map (betaDemazure S β)).prod`. -/
theorem betaDemazurePerm_eq_prod_of_reduced (β : S) {w : SymmInf} {L : List ℕ}
    (hprod : wordProd L = w) (hlen : L.length = coxeterLength w) :
    betaDemazurePerm S β w = (L.map (betaDemazure S β)).prod := by
  have hch := Classical.choose_spec (exists_reduced_word w)
  exact prod_map_eq_of_reduced_wordProd_eq (betaDemazure S β) (betaDemazure_comm β)
    (betaDemazure_braid β) hch.1 hch.2 hprod hlen

/-- Word independence of $\widehat{\pi}_w$: for any reduced word `L` of `w`,
`shiftedBetaDemazurePerm S β w = (L.map (shiftedBetaDemazure S β)).prod`. -/
theorem shiftedBetaDemazurePerm_eq_prod_of_reduced (β : S) {w : SymmInf} {L : List ℕ}
    (hprod : wordProd L = w) (hlen : L.length = coxeterLength w) :
    shiftedBetaDemazurePerm S β w = (L.map (shiftedBetaDemazure S β)).prod := by
  have hch := Classical.choose_spec (exists_reduced_word w)
  exact prod_map_eq_of_reduced_wordProd_eq (shiftedBetaDemazure S β)
    (shiftedBetaDemazure_comm β) (shiftedBetaDemazure_braid β) hch.1 hch.2 hprod hlen

/-- At $w = 1$, $\pi_1 = \mathrm{id}$. -/
@[simp, grind =] theorem betaDemazurePerm_one (β : S) : betaDemazurePerm S β 1 = 1 := by
  rw [betaDemazurePerm_eq_prod_of_reduced β (L := []) wordProd_nil coxeterLength_one.symm]; rfl

/-- At $w = 1$, $\widehat{\pi}_1 = \mathrm{id}$. -/
@[simp, grind =] theorem shiftedBetaDemazurePerm_one (β : S) :
    shiftedBetaDemazurePerm S β 1 = 1 := by
  rw [shiftedBetaDemazurePerm_eq_prod_of_reduced β (L := []) wordProd_nil coxeterLength_one.symm]
  rfl

/-- At a simple reflection $s_i$, $\pi_{s_i} = \pi_i$. -/
@[simp, grind =] theorem betaDemazurePerm_simpleReflection (β : S) (i : ℕ) :
    betaDemazurePerm S β (simpleReflection i) = betaDemazure S β i := by
  rw [betaDemazurePerm_eq_prod_of_reduced β (L := [i]) (wordProd_singleton i)
    (by simp [coxeterLength_simpleReflection]), List.map_singleton, List.prod_singleton]

/-- At a simple reflection $s_i$, $\widehat{\pi}_{s_i} = \widehat{\pi}_i$. -/
@[simp, grind =] theorem shiftedBetaDemazurePerm_simpleReflection (β : S) (i : ℕ) :
    shiftedBetaDemazurePerm S β (simpleReflection i) = shiftedBetaDemazure S β i := by
  rw [shiftedBetaDemazurePerm_eq_prod_of_reduced β (L := [i]) (wordProd_singleton i)
    (by simp [coxeterLength_simpleReflection]), List.map_singleton, List.prod_singleton]

/-- Length-additive multiplicativity $\pi_u \circ \pi_v = \pi_{u v}$ when
$\ell(u v) = \ell(u) + \ell(v)$. -/
theorem betaDemazurePerm_mul_of_length_add (β : S) {u v : SymmInf}
    (h : coxeterLength (u * v) = coxeterLength u + coxeterLength v) :
    betaDemazurePerm S β u * betaDemazurePerm S β v = betaDemazurePerm S β (u * v) := by
  obtain ⟨L₁, hp₁, hl₁⟩ := exists_reduced_word u; obtain ⟨L₂, hp₂, hl₂⟩ := exists_reduced_word v
  rw [betaDemazurePerm_eq_prod_of_reduced β hp₁ hl₁,
    betaDemazurePerm_eq_prod_of_reduced β hp₂ hl₂,
    betaDemazurePerm_eq_prod_of_reduced β (L := L₁ ++ L₂)
      (by rw [wordProd_append, hp₁, hp₂]) (by rw [List.length_append, hl₁, hl₂, h]),
    List.map_append, List.prod_append]

/-- Pointwise form of `betaDemazurePerm_mul_of_length_add`. -/
theorem betaDemazurePerm_mul_of_length_add_apply (β : S) {u v : SymmInf}
    (h : coxeterLength (u * v) = coxeterLength u + coxeterLength v) (f : MvPolynomial ℕ S) :
    betaDemazurePerm S β u (betaDemazurePerm S β v f) = betaDemazurePerm S β (u * v) f :=
  LinearMap.congr_fun (betaDemazurePerm_mul_of_length_add β h) f

/-- Length-additive multiplicativity $\widehat{\pi}_u \circ \widehat{\pi}_v = \widehat{\pi}_{u v}$
when $\ell(u v) = \ell(u) + \ell(v)$. -/
theorem shiftedBetaDemazurePerm_mul_of_length_add (β : S) {u v : SymmInf}
    (h : coxeterLength (u * v) = coxeterLength u + coxeterLength v) :
    shiftedBetaDemazurePerm S β u * shiftedBetaDemazurePerm S β v =
      shiftedBetaDemazurePerm S β (u * v) := by
  obtain ⟨L₁, hp₁, hl₁⟩ := exists_reduced_word u; obtain ⟨L₂, hp₂, hl₂⟩ := exists_reduced_word v
  rw [shiftedBetaDemazurePerm_eq_prod_of_reduced β hp₁ hl₁,
    shiftedBetaDemazurePerm_eq_prod_of_reduced β hp₂ hl₂,
    shiftedBetaDemazurePerm_eq_prod_of_reduced β (L := L₁ ++ L₂)
      (by rw [wordProd_append, hp₁, hp₂]) (by rw [List.length_append, hl₁, hl₂, h]),
    List.map_append, List.prod_append]

/-- Pointwise form of `shiftedBetaDemazurePerm_mul_of_length_add`. -/
theorem shiftedBetaDemazurePerm_mul_of_length_add_apply (β : S) {u v : SymmInf}
    (h : coxeterLength (u * v) = coxeterLength u + coxeterLength v) (f : MvPolynomial ℕ S) :
    shiftedBetaDemazurePerm S β u (shiftedBetaDemazurePerm S β v f) =
      shiftedBetaDemazurePerm S β (u * v) f :=
  LinearMap.congr_fun (shiftedBetaDemazurePerm_mul_of_length_add β h) f

/-- Right ascent step $\pi_w \circ \pi_i = \pi_{w s_i}$ when $\ell(w) < \ell(w s_i)$. -/
theorem betaDemazurePerm_mul_betaDemazure_of_lt (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (w * simpleReflection i)) :
    betaDemazurePerm S β w * betaDemazure S β i =
      betaDemazurePerm S β (w * simpleReflection i) := by
  have hle := coxeterLength_mul_le w (simpleReflection i)
  rw [coxeterLength_simpleReflection] at hle
  rw [← betaDemazurePerm_simpleReflection,
    betaDemazurePerm_mul_of_length_add β (by rw [coxeterLength_simpleReflection]; omega)]

/-- Pointwise form of `betaDemazurePerm_mul_betaDemazure_of_lt`. -/
theorem betaDemazurePerm_mul_betaDemazure_of_lt_apply (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (w * simpleReflection i)) (f : MvPolynomial ℕ S) :
    betaDemazurePerm S β w (betaDemazure S β i f) =
      betaDemazurePerm S β (w * simpleReflection i) f :=
  LinearMap.congr_fun (betaDemazurePerm_mul_betaDemazure_of_lt β h) f

/-- Right descent step $\pi_w \circ \pi_i = (-\beta) \pi_w$ when $\ell(w s_i) < \ell(w)$. -/
theorem betaDemazurePerm_mul_betaDemazure_of_gt (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength (w * simpleReflection i) < coxeterLength w) :
    betaDemazurePerm S β w * betaDemazure S β i = (-β) • betaDemazurePerm S β w := by
  have hlt : coxeterLength (w * simpleReflection i) <
      coxeterLength (w * simpleReflection i * simpleReflection i) := by
    rw [mul_assoc, simpleReflection_mul_self, mul_one]; exact h
  have hw := (betaDemazurePerm_mul_betaDemazure_of_lt β hlt).symm
  rw [mul_assoc, simpleReflection_mul_self, mul_one] at hw
  rw [hw, mul_assoc, betaDemazure_mul_self, mul_smul_comm]

/-- Pointwise form of `betaDemazurePerm_mul_betaDemazure_of_gt`. -/
theorem betaDemazurePerm_mul_betaDemazure_of_gt_apply (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength (w * simpleReflection i) < coxeterLength w) (f : MvPolynomial ℕ S) :
    betaDemazurePerm S β w (betaDemazure S β i f) = (-β) • betaDemazurePerm S β w f :=
  LinearMap.congr_fun (betaDemazurePerm_mul_betaDemazure_of_gt β h) f

/-- Left ascent step $\pi_i \circ \pi_w = \pi_{s_i w}$ when $\ell(w) < \ell(s_i w)$. -/
theorem betaDemazure_mul_betaDemazurePerm_of_lt (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (simpleReflection i * w)) :
    betaDemazure S β i * betaDemazurePerm S β w =
      betaDemazurePerm S β (simpleReflection i * w) := by
  have hle := coxeterLength_mul_le (simpleReflection i) w
  rw [coxeterLength_simpleReflection] at hle
  rw [← betaDemazurePerm_simpleReflection,
    betaDemazurePerm_mul_of_length_add β (by rw [coxeterLength_simpleReflection]; omega)]

/-- Pointwise form of `betaDemazure_mul_betaDemazurePerm_of_lt`. -/
theorem betaDemazure_mul_betaDemazurePerm_of_lt_apply (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (simpleReflection i * w)) (f : MvPolynomial ℕ S) :
    betaDemazure S β i (betaDemazurePerm S β w f) =
      betaDemazurePerm S β (simpleReflection i * w) f :=
  LinearMap.congr_fun (betaDemazure_mul_betaDemazurePerm_of_lt β h) f

/-- Left descent step $\pi_i \circ \pi_w = (-\beta) \pi_w$ when $\ell(s_i w) < \ell(w)$. -/
theorem betaDemazure_mul_betaDemazurePerm_of_gt (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength (simpleReflection i * w) < coxeterLength w) :
    betaDemazure S β i * betaDemazurePerm S β w = (-β) • betaDemazurePerm S β w := by
  have hlt : coxeterLength (simpleReflection i * w) <
      coxeterLength (simpleReflection i * (simpleReflection i * w)) := by
    rw [← mul_assoc, simpleReflection_mul_self, one_mul]; exact h
  have hw := (betaDemazure_mul_betaDemazurePerm_of_lt β hlt).symm
  rw [← mul_assoc, simpleReflection_mul_self, one_mul] at hw
  rw [hw, ← mul_assoc, betaDemazure_mul_self, smul_mul_assoc]

/-- Pointwise form of `betaDemazure_mul_betaDemazurePerm_of_gt`. -/
theorem betaDemazure_mul_betaDemazurePerm_of_gt_apply (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength (simpleReflection i * w) < coxeterLength w) (f : MvPolynomial ℕ S) :
    betaDemazure S β i (betaDemazurePerm S β w f) = (-β) • betaDemazurePerm S β w f :=
  LinearMap.congr_fun (betaDemazure_mul_betaDemazurePerm_of_gt β h) f

/-- Right ascent step $\widehat{\pi}_w \circ \widehat{\pi}_i = \widehat{\pi}_{w s_i}$ when
$\ell(w) < \ell(w s_i)$. -/
theorem shiftedBetaDemazurePerm_mul_shiftedBetaDemazure_of_lt (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (w * simpleReflection i)) :
    shiftedBetaDemazurePerm S β w * shiftedBetaDemazure S β i =
      shiftedBetaDemazurePerm S β (w * simpleReflection i) := by
  have hle := coxeterLength_mul_le w (simpleReflection i)
  rw [coxeterLength_simpleReflection] at hle
  rw [← shiftedBetaDemazurePerm_simpleReflection,
    shiftedBetaDemazurePerm_mul_of_length_add β (by rw [coxeterLength_simpleReflection]; omega)]

/-- Pointwise form of `shiftedBetaDemazurePerm_mul_shiftedBetaDemazure_of_lt`. -/
theorem shiftedBetaDemazurePerm_mul_shiftedBetaDemazure_of_lt_apply (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (w * simpleReflection i)) (f : MvPolynomial ℕ S) :
    shiftedBetaDemazurePerm S β w (shiftedBetaDemazure S β i f) =
      shiftedBetaDemazurePerm S β (w * simpleReflection i) f :=
  LinearMap.congr_fun (shiftedBetaDemazurePerm_mul_shiftedBetaDemazure_of_lt β h) f

/-- Right descent step $\widehat{\pi}_w \circ \widehat{\pi}_i = \beta \widehat{\pi}_w$ when
$\ell(w s_i) < \ell(w)$. -/
theorem shiftedBetaDemazurePerm_mul_shiftedBetaDemazure_of_gt (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength (w * simpleReflection i) < coxeterLength w) :
    shiftedBetaDemazurePerm S β w * shiftedBetaDemazure S β i =
      β • shiftedBetaDemazurePerm S β w := by
  have hlt : coxeterLength (w * simpleReflection i) <
      coxeterLength (w * simpleReflection i * simpleReflection i) := by
    rw [mul_assoc, simpleReflection_mul_self, mul_one]; exact h
  have hw := (shiftedBetaDemazurePerm_mul_shiftedBetaDemazure_of_lt β hlt).symm
  rw [mul_assoc, simpleReflection_mul_self, mul_one] at hw
  rw [hw, mul_assoc, shiftedBetaDemazure_mul_self, mul_smul_comm]

/-- Pointwise form of `shiftedBetaDemazurePerm_mul_shiftedBetaDemazure_of_gt`. -/
theorem shiftedBetaDemazurePerm_mul_shiftedBetaDemazure_of_gt_apply (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength (w * simpleReflection i) < coxeterLength w) (f : MvPolynomial ℕ S) :
    shiftedBetaDemazurePerm S β w (shiftedBetaDemazure S β i f) =
      β • shiftedBetaDemazurePerm S β w f :=
  LinearMap.congr_fun (shiftedBetaDemazurePerm_mul_shiftedBetaDemazure_of_gt β h) f

/-- Left ascent step $\widehat{\pi}_i \circ \widehat{\pi}_w = \widehat{\pi}_{s_i w}$ when
$\ell(w) < \ell(s_i w)$. -/
theorem shiftedBetaDemazure_mul_shiftedBetaDemazurePerm_of_lt (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (simpleReflection i * w)) :
    shiftedBetaDemazure S β i * shiftedBetaDemazurePerm S β w =
      shiftedBetaDemazurePerm S β (simpleReflection i * w) := by
  have hle := coxeterLength_mul_le (simpleReflection i) w
  rw [coxeterLength_simpleReflection] at hle
  rw [← shiftedBetaDemazurePerm_simpleReflection,
    shiftedBetaDemazurePerm_mul_of_length_add β (by rw [coxeterLength_simpleReflection]; omega)]

/-- Pointwise form of `shiftedBetaDemazure_mul_shiftedBetaDemazurePerm_of_lt`. -/
theorem shiftedBetaDemazure_mul_shiftedBetaDemazurePerm_of_lt_apply (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength w < coxeterLength (simpleReflection i * w)) (f : MvPolynomial ℕ S) :
    shiftedBetaDemazure S β i (shiftedBetaDemazurePerm S β w f) =
      shiftedBetaDemazurePerm S β (simpleReflection i * w) f :=
  LinearMap.congr_fun (shiftedBetaDemazure_mul_shiftedBetaDemazurePerm_of_lt β h) f

/-- Left descent step $\widehat{\pi}_i \circ \widehat{\pi}_w = \beta \widehat{\pi}_w$ when
$\ell(s_i w) < \ell(w)$. -/
theorem shiftedBetaDemazure_mul_shiftedBetaDemazurePerm_of_gt (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength (simpleReflection i * w) < coxeterLength w) :
    shiftedBetaDemazure S β i * shiftedBetaDemazurePerm S β w =
      β • shiftedBetaDemazurePerm S β w := by
  have hlt : coxeterLength (simpleReflection i * w) <
      coxeterLength (simpleReflection i * (simpleReflection i * w)) := by
    rw [← mul_assoc, simpleReflection_mul_self, one_mul]; exact h
  have hw := (shiftedBetaDemazure_mul_shiftedBetaDemazurePerm_of_lt β hlt).symm
  rw [← mul_assoc, simpleReflection_mul_self, one_mul] at hw
  rw [hw, ← mul_assoc, shiftedBetaDemazure_mul_self, smul_mul_assoc]

/-- Pointwise form of `shiftedBetaDemazure_mul_shiftedBetaDemazurePerm_of_gt`. -/
theorem shiftedBetaDemazure_mul_shiftedBetaDemazurePerm_of_gt_apply (β : S) {w : SymmInf} {i : ℕ}
    (h : coxeterLength (simpleReflection i * w) < coxeterLength w) (f : MvPolynomial ℕ S) :
    shiftedBetaDemazure S β i (shiftedBetaDemazurePerm S β w f) =
      β • shiftedBetaDemazurePerm S β w f :=
  LinearMap.congr_fun (shiftedBetaDemazure_mul_shiftedBetaDemazurePerm_of_gt β h) f

/-- Specialization of $\pi_w$ at $\beta = 0$ recovers $\partial^w$. -/
@[simp, grind =] theorem betaDemazurePerm_zero (w : SymmInf) :
    betaDemazurePerm S 0 w = divDiff S w := by
  obtain ⟨L, hp, hl⟩ := exists_reduced_word w
  rw [betaDemazurePerm_eq_prod_of_reduced 0 hp hl, divDiff_eq_prod_of_reduced hp hl,
    show betaDemazure S 0 = adjNatDivDiff S from funext betaDemazure_zero]

/-- Specialization of $\widehat{\pi}_w$ at $\beta = 0$ recovers $\partial^w$. -/
@[simp, grind =] theorem shiftedBetaDemazurePerm_zero (w : SymmInf) :
    shiftedBetaDemazurePerm S 0 w = divDiff S w := by
  obtain ⟨L, hp, hl⟩ := exists_reduced_word w
  rw [shiftedBetaDemazurePerm_eq_prod_of_reduced 0 hp hl, divDiff_eq_prod_of_reduced hp hl,
    show shiftedBetaDemazure S 0 = adjNatDivDiff S from funext shiftedBetaDemazure_zero]

/-- Base change commutes with `betaDemazurePerm`. -/
theorem map_betaDemazurePerm {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (ψ : S₁ →+* S₂) (β : S₁) (w : SymmInf) (f : MvPolynomial ℕ S₁) :
    MvPolynomial.map ψ (betaDemazurePerm S₁ β w f) =
      betaDemazurePerm S₂ (ψ β) w (MvPolynomial.map ψ f) := by
  obtain ⟨L, hp, hl⟩ := exists_reduced_word w
  rw [betaDemazurePerm_eq_prod_of_reduced β hp hl,
    betaDemazurePerm_eq_prod_of_reduced (ψ β) hp hl]; clear hp hl
  induction L generalizing f with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]; rw [map_betaDemazure, ih]

/-- Base change commutes with `shiftedBetaDemazurePerm`. -/
theorem map_shiftedBetaDemazurePerm {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (ψ : S₁ →+* S₂) (β : S₁) (w : SymmInf) (f : MvPolynomial ℕ S₁) :
    MvPolynomial.map ψ (shiftedBetaDemazurePerm S₁ β w f) =
      shiftedBetaDemazurePerm S₂ (ψ β) w (MvPolynomial.map ψ f) := by
  obtain ⟨L, hp, hl⟩ := exists_reduced_word w
  rw [shiftedBetaDemazurePerm_eq_prod_of_reduced β hp hl,
    shiftedBetaDemazurePerm_eq_prod_of_reduced (ψ β) hp hl]; clear hp hl
  induction L generalizing f with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]; rw [map_shiftedBetaDemazure, ih]

end PermDemazure

section StaircaseAndTriangularity

variable {S : Type*} [CommRing S]

private lemma degreeOf_adjNatDivDiff_self_le (r : ℕ) (G : MvPolynomial ℕ S) :
    (adjNatDivDiff S r G).degreeOf r ≤ max (G.degreeOf r) (G.degreeOf (r + 1)) - 1 := by
  set Q := adjNatDivDiff S r G
  by_cases hQ : Q = 0
  · simp [hQ]
  · have hdeg_lhs : ((MvPolynomial.X r - MvPolynomial.X (r + 1)) * Q).degreeOf r =
        Q.degreeOf r + 1 := by
      rw [show (MvPolynomial.X r - MvPolynomial.X (r + 1)) * Q =
          Q * MvPolynomial.X r + -(Q * MvPolynomial.X (r + 1)) by ring]
      have h1 := (MvPolynomial.degreeOf_mul_X_eq_degreeOf_add_one_iff r Q).mpr hQ
      have h2 : (-(Q * MvPolynomial.X (r + 1))).degreeOf r = Q.degreeOf r := by
        rw [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_mul_X_of_ne Q (by omega)]
      rw [MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (by omega), h1]
    have hdeg_rhs : (G - MvPolynomial.rename (Equiv.swap r (r + 1)) G).degreeOf r ≤
        max (G.degreeOf r) (G.degreeOf (r + 1)) := by
      refine (MvPolynomial.degreeOf_sub_le r _ _).trans ?_
      have hswap : (MvPolynomial.rename (Equiv.swap r (r + 1)) G).degreeOf r =
          G.degreeOf (r + 1) := by
        simpa [Equiv.swap_apply_right] using MvPolynomial.degreeOf_rename_of_injective
          (p := G) (Equiv.swap r (r + 1)).injective (r + 1)
      rw [hswap]
    rw [mul_adjNatDivDiff] at hdeg_lhs
    have hle : Q.degreeOf r + 1 ≤ max (G.degreeOf r) (G.degreeOf (r + 1)) :=
      hdeg_lhs ▸ hdeg_rhs
    omega

private lemma degreeOf_adjNatDivDiff_succ_eq (r : ℕ) (G : MvPolynomial ℕ S) :
    (adjNatDivDiff S r G).degreeOf (r + 1) = (adjNatDivDiff S r G).degreeOf r := by
  have hswap : MvPolynomial.rename (Equiv.swap r (r + 1)) (adjNatDivDiff S r G) =
      adjNatDivDiff S r G := by
    rw [adjNatDivDiff_def, MvPolynomial.rename_swap_swapDividedDiff_self]
  have hdeg := MvPolynomial.degreeOf_rename_of_injective
    (p := adjNatDivDiff S r G) (Equiv.swap r (r + 1)).injective r
  rwa [Equiv.swap_apply_left, hswap] at hdeg

private lemma degreeOf_adjNatDivDiff_of_ne {r k : ℕ} (hkr : k ≠ r) (hkr1 : k ≠ r + 1)
    (G : MvPolynomial ℕ S) :
    (adjNatDivDiff S r G).degreeOf k ≤ G.degreeOf k := by
  classical
  set Q := adjNatDivDiff S r G; set d := Q.degreeOf k
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · omega
  · have hQsupp : Q.support.Nonempty := by
      by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
      have : d = 0 := by simp [d, MvPolynomial.degreeOf_eq_sup, h0]
      omega
    obtain ⟨m₀, hm₀, hm₀d⟩ := Finset.exists_mem_eq_sup Q.support hQsupp (fun m ↦ m k)
    rw [← MvPolynomial.degreeOf_eq_sup k Q] at hm₀d
    obtain ⟨m, hm_filt, hmax⟩ := Finset.exists_max_image
      (Q.support.filter fun m ↦ m k = d) (fun m ↦ m r)
      ⟨m₀, Finset.mem_filter.mpr ⟨hm₀, hm₀d.symm⟩⟩
    obtain ⟨hm_supp, hmk⟩ := Finset.mem_filter.mp hm_filt
    have hcoeff1 : (Q * MvPolynomial.X r).coeff (m + Finsupp.single r 1) = Q.coeff m :=
      MvPolynomial.coeff_mul_X m r Q
    have hcoeff2 : (Q * MvPolynomial.X (r + 1)).coeff (m + Finsupp.single r 1) = 0 := by
      by_contra hne
      have hmem := MvPolynomial.mem_support_iff.mpr hne
      rw [MvPolynomial.support_mul_X, Finset.mem_map] at hmem
      obtain ⟨m', hm'_supp, hm'_eq⟩ := hmem
      change m' + Finsupp.single (r + 1) 1 = m + Finsupp.single r 1 at hm'_eq
      have hm'k : m' k = d := by
        simpa [Finsupp.single_apply, hkr.symm, hkr1.symm, hmk] using
          congrArg (fun x : ℕ →₀ ℕ ↦ x k) hm'_eq
      have hm'r : m' r = m r + 1 := by
        simpa [Finsupp.single_apply, show r + 1 ≠ r by omega] using
          congrArg (fun x : ℕ →₀ ℕ ↦ x r) hm'_eq
      have := hmax m' (Finset.mem_filter.mpr ⟨hm'_supp, hm'k⟩); omega
    have hprod_supp : m + Finsupp.single r 1 ∈
        ((MvPolynomial.X r - MvPolynomial.X (r + 1)) * Q).support := by
      rw [MvPolynomial.mem_support_iff,
        show (MvPolynomial.X r - MvPolynomial.X (r + 1)) * Q =
          Q * MvPolynomial.X r - Q * MvPolynomial.X (r + 1) by ring,
        MvPolynomial.coeff_sub, hcoeff1, hcoeff2, sub_zero]
      exact MvPolynomial.mem_support_iff.mp hm_supp
    have hd_le : d ≤ ((MvPolynomial.X r - MvPolynomial.X (r + 1)) * Q).degreeOf k := by
      simpa [Finsupp.single_apply, hkr.symm, hmk] using
        MvPolynomial.monomial_le_degreeOf k hprod_supp
    have hrhs : (G - MvPolynomial.rename (Equiv.swap r (r + 1)) G).degreeOf k ≤ G.degreeOf k := by
      refine (MvPolynomial.degreeOf_sub_le k _ _).trans ?_
      have hswap : (MvPolynomial.rename (Equiv.swap r (r + 1)) G).degreeOf k = G.degreeOf k := by
        simpa [Equiv.swap_apply_of_ne_of_ne hkr hkr1] using
          MvPolynomial.degreeOf_rename_of_injective (p := G) (Equiv.swap r (r + 1)).injective k
      rw [hswap, max_self]
    rw [mul_adjNatDivDiff] at hd_le
    exact hd_le.trans hrhs

private lemma degreeOf_betaDemazure_le_aux (β : S) (r : ℕ) (F : MvPolynomial ℕ S) :
    ((betaDemazure S β r F).degreeOf r ≤ max (F.degreeOf r) (F.degreeOf (r + 1) + 1) - 1) ∧
      ((betaDemazure S β r F).degreeOf (r + 1) ≤
        max (F.degreeOf r) (F.degreeOf (r + 1) + 1) - 1) ∧
      ∀ k, k ≠ r → k ≠ r + 1 → (betaDemazure S β r F).degreeOf k ≤ F.degreeOf k := by
  set G := (1 + MvPolynomial.C β * MvPolynomial.X (r + 1)) * F
  have hG_eq : G = F + MvPolynomial.C β * (F * MvPolynomial.X (r + 1)) := by simp [G]; ring
  have hGr : G.degreeOf r ≤ F.degreeOf r := by
    rw [hG_eq]; refine (MvPolynomial.degreeOf_add_le r _ _).trans (max_le le_rfl ?_)
    exact (MvPolynomial.degreeOf_C_mul_le _ r β).trans
      (by rw [MvPolynomial.degreeOf_mul_X_of_ne F (by omega)])
  have hGr1 : G.degreeOf (r + 1) ≤ F.degreeOf (r + 1) + 1 := by
    rw [hG_eq]; refine (MvPolynomial.degreeOf_add_le (r + 1) _ _).trans (max_le (Nat.le_succ _) ?_)
    exact (MvPolynomial.degreeOf_C_mul_le _ (r + 1) β).trans
      (MvPolynomial.degreeOf_mul_X_self (r + 1) F)
  have hGk : ∀ k, k ≠ r + 1 → G.degreeOf k ≤ F.degreeOf k := fun k hk ↦ by
    rw [hG_eq]; refine (MvPolynomial.degreeOf_add_le k _ _).trans (max_le le_rfl ?_)
    exact (MvPolynomial.degreeOf_C_mul_le _ k β).trans
      (by rw [MvPolynomial.degreeOf_mul_X_of_ne F hk])
  have hself : (betaDemazure S β r F).degreeOf r ≤
      max (F.degreeOf r) (F.degreeOf (r + 1) + 1) - 1 := by
    rw [betaDemazure_apply]
    exact (degreeOf_adjNatDivDiff_self_le r G).trans (Nat.sub_le_sub_right (max_le_max hGr hGr1) 1)
  refine ⟨hself, ?_, fun k hkr hkr1 ↦ ?_⟩
  · rw [betaDemazure_apply, degreeOf_adjNatDivDiff_succ_eq, ← betaDemazure_apply]; exact hself
  · rw [betaDemazure_apply]; exact (degreeOf_adjNatDivDiff_of_ne hkr hkr1 G).trans (hGk k hkr1)

/-- Staircase variable-support preservation under `betaDemazure`: if $r + 1 < N$ and
`F.vars ⊆ Finset.range N`, then `(betaDemazure S β r F).vars ⊆ Finset.range N`. -/
theorem vars_betaDemazure_subset_range (β : S) {r N : ℕ} (hr : r + 1 < N) {F : MvPolynomial ℕ S}
    (hvars : F.vars ⊆ Finset.range N) :
    (betaDemazure S β r F).vars ⊆ Finset.range N := by
  intro k hk; by_contra hkN
  have hge : N ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hkN)
  have hFk : F.degreeOf k = 0 := by
    by_contra hne; exact hkN (hvars (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne))
  have hle := (degreeOf_betaDemazure_le_aux β r F).2.2 k (by omega) (by omega)
  exact MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hk (by omega)

/-- Staircase degree preservation under `betaDemazure`: if $r + 1 < N$ and
$\deg_{x_i}(F) < N - i$ for all $i < N$, then $\deg_{x_i}(\pi_r(F)) < N - i$ for all $i < N$. -/
theorem degreeOf_betaDemazure_lt (β : S) {r N : ℕ} (hr : r + 1 < N) {F : MvPolynomial ℕ S}
    (hdeg : ∀ i < N, F.degreeOf i < N - i) :
    ∀ i < N, (betaDemazure S β r F).degreeOf i < N - i := by
  obtain ⟨hd_r, hd_r1, hd_ne⟩ := degreeOf_betaDemazure_le_aux β r F
  have hFr := hdeg r (by omega); have hFr1 := hdeg (r + 1) hr
  intro i hi
  by_cases hir : i = r
  · subst hir; omega
  · by_cases hir1 : i = r + 1
    · subst hir1; omega
    · exact lt_of_le_of_lt (hd_ne i hir hir1) (hdeg i hi)

/-- Staircase variable-support preservation under `shiftedBetaDemazure` for $r + 1 < N$. -/
theorem vars_shiftedBetaDemazure_subset_range (β : S) {r N : ℕ} (hr : r + 1 < N)
    {F : MvPolynomial ℕ S} (hvars : F.vars ⊆ Finset.range N) :
    (shiftedBetaDemazure S β r F).vars ⊆ Finset.range N := by
  intro k hk; by_contra hkN
  have h1 : (betaDemazure S β r F).degreeOf k = 0 := by
    by_contra hne
    exact hkN (vars_betaDemazure_subset_range β hr hvars
      (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne))
  have h2 : F.degreeOf k = 0 := by
    by_contra hne; exact hkN (hvars (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne))
  have hle : (shiftedBetaDemazure S β r F).degreeOf k ≤ 0 := by
    rw [shiftedBetaDemazure_eq_add_C_mul]
    exact (MvPolynomial.degreeOf_add_le k _ _).trans
      (max_le (by omega) ((MvPolynomial.degreeOf_C_mul_le F k β).trans (by omega)))
  exact MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hk (by omega)

/-- Staircase degree preservation under `shiftedBetaDemazure` for $r + 1 < N$. -/
theorem degreeOf_shiftedBetaDemazure_lt (β : S) {r N : ℕ} (hr : r + 1 < N)
    {F : MvPolynomial ℕ S} (hdeg : ∀ i < N, F.degreeOf i < N - i) :
    ∀ i < N, (shiftedBetaDemazure S β r F).degreeOf i < N - i := by
  intro i hi; rw [shiftedBetaDemazure_eq_add_C_mul]
  exact lt_of_le_of_lt (MvPolynomial.degreeOf_add_le i _ _) <|
    max_lt (degreeOf_betaDemazure_lt β hr hdeg i hi)
      (lt_of_le_of_lt (MvPolynomial.degreeOf_C_mul_le F i β) (hdeg i hi))

private lemma prod_betaDemazure_staircase (β : S) {N : ℕ} (L : List ℕ)
    (hL : ∀ r ∈ L, r + 1 < N) {F : MvPolynomial ℕ S}
    (hvars : F.vars ⊆ Finset.range N) (hdeg : ∀ i < N, F.degreeOf i < N - i) :
    (((L.map (betaDemazure S β)).prod) F).vars ⊆ Finset.range N ∧
      ∀ i < N, (((L.map (betaDemazure S β)).prod) F).degreeOf i < N - i := by
  induction L generalizing F with
  | nil => exact ⟨hvars, hdeg⟩
  | cons r L ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    obtain ⟨hv', hd'⟩ := ih (fun j hj ↦ hL j (List.mem_cons_of_mem r hj)) hvars hdeg
    have hr := hL r (List.mem_cons_self ..)
    exact ⟨vars_betaDemazure_subset_range β hr hv', degreeOf_betaDemazure_lt β hr hd'⟩

private lemma prod_shiftedBetaDemazure_staircase (β : S) {N : ℕ} (L : List ℕ)
    (hL : ∀ r ∈ L, r + 1 < N) {F : MvPolynomial ℕ S}
    (hvars : F.vars ⊆ Finset.range N) (hdeg : ∀ i < N, F.degreeOf i < N - i) :
    (((L.map (shiftedBetaDemazure S β)).prod) F).vars ⊆ Finset.range N ∧
      ∀ i < N, (((L.map (shiftedBetaDemazure S β)).prod) F).degreeOf i < N - i := by
  induction L generalizing F with
  | nil => exact ⟨hvars, hdeg⟩
  | cons r L ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    obtain ⟨hv', hd'⟩ := ih (fun j hj ↦ hL j (List.mem_cons_of_mem r hj)) hvars hdeg
    have hr := hL r (List.mem_cons_self ..)
    exact ⟨vars_shiftedBetaDemazure_subset_range β hr hv',
      degreeOf_shiftedBetaDemazure_lt β hr hd'⟩

/-- Staircase variable-support preservation under `betaDemazurePerm` for $w \in S_N$. -/
theorem vars_betaDemazurePerm_subset_range (β : S) {N : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup N) {F : MvPolynomial ℕ S}
    (hvars : F.vars ⊆ Finset.range N) (hdeg : ∀ i < N, F.degreeOf i < N - i) :
    (betaDemazurePerm S β w F).vars ⊆ Finset.range N := by
  obtain ⟨L, hp, hl, hbd⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  rw [betaDemazurePerm_eq_prod_of_reduced β hp hl]
  exact (prod_betaDemazure_staircase β L hbd hvars hdeg).1

/-- Staircase degree preservation under `betaDemazurePerm` for $w \in S_N$. -/
theorem degreeOf_betaDemazurePerm_lt (β : S) {N : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup N) {F : MvPolynomial ℕ S}
    (hvars : F.vars ⊆ Finset.range N) (hdeg : ∀ i < N, F.degreeOf i < N - i) :
    ∀ i < N, (betaDemazurePerm S β w F).degreeOf i < N - i := by
  obtain ⟨L, hp, hl, hbd⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  rw [betaDemazurePerm_eq_prod_of_reduced β hp hl]
  exact (prod_betaDemazure_staircase β L hbd hvars hdeg).2

/-- Staircase variable-support preservation under `shiftedBetaDemazurePerm` for $w \in S_N$. -/
theorem vars_shiftedBetaDemazurePerm_subset_range (β : S) {N : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup N) {F : MvPolynomial ℕ S}
    (hvars : F.vars ⊆ Finset.range N) (hdeg : ∀ i < N, F.degreeOf i < N - i) :
    (shiftedBetaDemazurePerm S β w F).vars ⊆ Finset.range N := by
  obtain ⟨L, hp, hl, hbd⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  rw [shiftedBetaDemazurePerm_eq_prod_of_reduced β hp hl]
  exact (prod_shiftedBetaDemazure_staircase β L hbd hvars hdeg).1

/-- Staircase degree preservation under `shiftedBetaDemazurePerm` for $w \in S_N$. -/
theorem degreeOf_shiftedBetaDemazurePerm_lt (β : S) {N : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup N) {F : MvPolynomial ℕ S}
    (hvars : F.vars ⊆ Finset.range N) (hdeg : ∀ i < N, F.degreeOf i < N - i) :
    ∀ i < N, (shiftedBetaDemazurePerm S β w F).degreeOf i < N - i := by
  obtain ⟨L, hp, hl, hbd⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  rw [shiftedBetaDemazurePerm_eq_prod_of_reduced β hp hl]
  exact (prod_shiftedBetaDemazure_staircase β L hbd hvars hdeg).2

/-- Staircase annihilation: if $N \le r + 1$, `F.vars ⊆ Finset.range N`, and
$\deg_{x_i}(F) < N - i$ for all $i < N$, then `shiftedBetaDemazure S β r F = 0`. -/
theorem shiftedBetaDemazure_eq_zero_of_le_succ (β : S) {r N : ℕ} (hr : N ≤ r + 1)
    {F : MvPolynomial ℕ S} (hvars : F.vars ⊆ Finset.range N)
    (hdeg : ∀ i < N, F.degreeOf i < N - i) :
    shiftedBetaDemazure S β r F = 0 := by
  refine shiftedBetaDemazure_eq_zero_of_notMem_vars β (fun hmem ↦ ?_) (fun hmem1 ↦ ?_)
  · have hrN : r < N := Finset.mem_range.mp (hvars hmem)
    have hd0 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hmem
    have := hdeg r hrN; omega
  · have := Finset.mem_range.mp (hvars hmem1); omega

/-- Outside $S_N$, `shiftedBetaDemazurePerm S β u` annihilates every polynomial in the $N$-th
staircase submodule. -/
theorem shiftedBetaDemazurePerm_eq_zero_of_not_mem_symmSubgroup (β : S) {N : ℕ} {u : SymmInf}
    (hu : u ∉ symmSubgroup N) {F : MvPolynomial ℕ S}
    (hvars : F.vars ⊆ Finset.range N) (hdeg : ∀ i < N, F.degreeOf i < N - i) :
    shiftedBetaDemazurePerm S β u F = 0 := by
  suffices hword : ∀ (L : List ℕ) (G : MvPolynomial ℕ S),
      (∃ r ∈ L, N ≤ r + 1) → G.vars ⊆ Finset.range N → (∀ i < N, G.degreeOf i < N - i) →
        ((L.map (shiftedBetaDemazure S β)).prod) G = 0 by
    obtain ⟨L, hp, hl⟩ := exists_reduced_word u
    rw [shiftedBetaDemazurePerm_eq_prod_of_reduced β hp hl]
    refine hword L F ?_ hvars hdeg
    by_contra hnot; push Not at hnot; exact hu (hp ▸ wordProd_mem_symmSubgroup hnot)
  intro L
  induction L using List.reverseRecOn with
  | nil => rintro _ ⟨_, hmem, _⟩ _ _; simp at hmem
  | append_singleton L r ih =>
    intro G hex hvG hdG
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_apply_eq_comp]
    by_cases hr : r + 1 < N
    · obtain ⟨s, hs, hsN⟩ := hex
      have hsL : s ∈ L := (List.mem_append.mp hs).elim id fun hsr ↦ by
        rw [List.mem_singleton.mp hsr] at hsN; omega
      exact ih (shiftedBetaDemazure S β r G) ⟨s, hsL, hsN⟩
        (vars_shiftedBetaDemazure_subset_range β hr hvG)
        (degreeOf_shiftedBetaDemazure_lt β hr hdG)
    · rw [shiftedBetaDemazure_eq_zero_of_le_succ β (Nat.le_of_not_lt hr) hvG hdG, map_zero]

private def IsLinearFactorProd (β : S) (P : MvPolynomial ℕ S) : Prop :=
  ∃ M : List ℕ, P = (M.map fun m ↦ 1 + MvPolynomial.C β * MvPolynomial.X m).prod

private lemma isLinearFactorProd_one (β : S) : IsLinearFactorProd β (1 : MvPolynomial ℕ S) :=
  ⟨[], rfl⟩

private lemma isLinearFactorProd_single (β : S) (i : ℕ) :
    IsLinearFactorProd β (1 + MvPolynomial.C β * MvPolynomial.X i) := ⟨[i], by simp⟩

private lemma isLinearFactorProd_mul {β : S} {P Q : MvPolynomial ℕ S}
    (hP : IsLinearFactorProd β P) (hQ : IsLinearFactorProd β Q) :
    IsLinearFactorProd β (P * Q) := by
  obtain ⟨M₁, rfl⟩ := hP; obtain ⟨M₂, rfl⟩ := hQ; exact ⟨M₁ ++ M₂, by simp⟩

private lemma isLinearFactorProd_permAlgHom {β : S} (w : SymmInf) {P : MvPolynomial ℕ S}
    (hP : IsLinearFactorProd β P) : IsLinearFactorProd β (permAlgHom S w P) := by
  obtain ⟨M, rfl⟩ := hP; refine ⟨M.map (w : Equiv.Perm ℕ), ?_⟩
  rw [map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun m _ ↦ by simp [map_add, map_mul, permAlgHom_X])

private lemma isUnit_ev_of_isLinearFactorProd {β : S} (ev : MvPolynomial ℕ S →ₐ[S] S)
    (hunit : ∀ i : ℕ, IsUnit (ev (1 + MvPolynomial.C β * MvPolynomial.X i)))
    {P : MvPolynomial ℕ S} (hP : IsLinearFactorProd β P) : IsUnit (ev P) := by
  obtain ⟨M, rfl⟩ := hP; induction M with
  | nil => simp
  | cons m M ih => simp only [List.map_cons, List.prod_cons, map_mul]; exact (hunit m).mul ih

private lemma prod_map_adjNatDivDiff_eq_zero_of_length_gt (L : List ℕ)
    (hgt : coxeterLength (wordProd L) < L.length) :
    (L.map (adjNatDivDiff S)).prod = 0 := by
  induction L with
  | nil => simp at hgt
  | cons i M ih =>
    rw [List.map_cons, List.prod_cons]
    rcases lt_or_eq_of_le (coxeterLength_wordProd_le M) with hlt | heq
    · rw [ih hlt, mul_zero]
    · rw [← divDiff_eq_prod_of_reduced rfl heq.symm, ← divDiff_simpleReflection]
      exact divDiff_mul_eq_zero_of_length_lt (by
        rw [coxeterLength_simpleReflection, heq, ← wordProd_cons]
        simpa [Nat.add_comm] using hgt)

private noncomputable def lowerDivDiffIdeal (D : MvPolynomial ℕ S) (k : ℕ) :
    Ideal (MvPolynomial ℕ S) :=
  Ideal.span {Q : MvPolynomial ℕ S |
    ∃ L' : List ℕ, L'.length < k ∧ Q = ((L'.map (adjNatDivDiff S)).prod) D}

private lemma lowerDivDiffIdeal_mono (D : MvPolynomial ℕ S) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    lowerDivDiffIdeal D k₁ ≤ lowerDivDiffIdeal D k₂ :=
  Ideal.span_mono fun _ ⟨L', hlen, hQ⟩ ↦ ⟨L', lt_of_lt_of_le hlen h, hQ⟩

private lemma shiftedBetaDemazure_mem_lowerDivDiffIdeal (β : S) (i : ℕ) (D : MvPolynomial ℕ S)
    (k : ℕ) {H : MvPolynomial ℕ S} (hH : H ∈ lowerDivDiffIdeal D k) :
    shiftedBetaDemazure S β i H ∈ lowerDivDiffIdeal D (k + 1) := by
  refine Submodule.span_induction (p := fun x _ ↦
      shiftedBetaDemazure S β i x ∈ lowerDivDiffIdeal D (k + 1)) ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Ideal.add_mem _ hx hy) ?_ hH
  · rintro _ ⟨L', hlen, rfl⟩; rw [shiftedBetaDemazure_eq_mul_adjNatDivDiff]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i :: L', by simpa using hlen, ?_⟩)
    simp [mul_apply_eq_comp]
  · intro P x hx_k hx
    change shiftedBetaDemazure S β i (P * x) ∈ lowerDivDiffIdeal D (k + 1)
    rw [shiftedBetaDemazure_mul]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (lowerDivDiffIdeal_mono D (Nat.le_succ k) hx_k))
      (Ideal.mul_mem_left _ _ hx)

private lemma prod_shiftedBetaDemazure_eq_mul_add_mem (β : S) (D : MvPolynomial ℕ S)
    (L : List ℕ) :
    ∃ U R_low : MvPolynomial ℕ S, IsLinearFactorProd β U ∧
      R_low ∈ lowerDivDiffIdeal D L.length ∧
      ((L.map (shiftedBetaDemazure S β)).prod) D =
        U * ((L.map (adjNatDivDiff S)).prod) D + R_low := by
  induction L with
  | nil => exact ⟨1, 0, isLinearFactorProd_one β, (lowerDivDiffIdeal D 0).zero_mem, by simp⟩
  | cons i L ih =>
    obtain ⟨U, R_low, hU, hR, heq⟩ := ih
    set Q := ((L.map (adjNatDivDiff S)).prod) D
    have hQ_mem : Q ∈ lowerDivDiffIdeal D (i :: L).length :=
      Ideal.subset_span ⟨L, Nat.lt_succ_self L.length, rfl⟩
    refine ⟨permAlgHom S (simpleReflection i) U * (1 + MvPolynomial.C β * MvPolynomial.X i),
      shiftedBetaDemazure S β i U * Q + shiftedBetaDemazure S β i R_low,
      isLinearFactorProd_mul (isLinearFactorProd_permAlgHom (simpleReflection i) hU)
        (isLinearFactorProd_single β i),
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hQ_mem)
        (shiftedBetaDemazure_mem_lowerDivDiffIdeal β i D L.length hR), ?_⟩
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [heq, map_add, shiftedBetaDemazure_mul, shiftedBetaDemazure_eq_mul_adjNatDivDiff β i Q]
    ring

private lemma ev_eq_zero_of_mem_lowerDivDiffIdeal (ev : MvPolynomial ℕ S →ₐ[S] S)
    {D : MvPolynomial ℕ S} {k : ℕ}
    (hih : ∀ v : SymmInf, coxeterLength v < k → ev (divDiff S v D) = 0)
    {H : MvPolynomial ℕ S} (hH : H ∈ lowerDivDiffIdeal D k) : ev H = 0 := by
  refine Submodule.span_induction (p := fun x _ ↦ ev x = 0) ?_ (map_zero ev)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun P x _ hx ↦ by change ev (P * x) = 0; rw [map_mul, hx, mul_zero]) hH
  rintro _ ⟨L', hlen, rfl⟩
  rcases lt_or_eq_of_le (coxeterLength_wordProd_le L') with hgt | heq
  · rw [prod_map_adjNatDivDiff_eq_zero_of_length_gt L' hgt, LinearMap.zero_apply, map_zero]
  · rw [← divDiff_eq_prod_of_reduced rfl heq.symm]
    exact hih (wordProd L') (heq ▸ hlen)

/-- **Unit-triangular vanishing transfer**: if an $S$-algebra evaluation
`ev : MvPolynomial ℕ S →ₐ[S] S` sends every linear factor $1 + \beta x_i$ to a unit in $S$ and
annihilates $\widehat{\pi}_u(D)$ for every $u \in S_\infty$, then `ev` annihilates $\partial^u(D)$
for every $u \in S_\infty$. -/
theorem ev_divDiff_eq_zero_of_forall_ev_shiftedBetaDemazurePerm_eq_zero
    {β : S} (ev : MvPolynomial ℕ S →ₐ[S] S)
    (hunit : ∀ i : ℕ, IsUnit (ev (1 + MvPolynomial.C β * MvPolynomial.X i)))
    {D : MvPolynomial ℕ S}
    (hvanish : ∀ u : SymmInf, ev (shiftedBetaDemazurePerm S β u D) = 0) :
    ∀ u : SymmInf, ev (divDiff S u D) = 0 := by
  suffices hstrong : ∀ (n : ℕ) (u : SymmInf), coxeterLength u = n → ev (divDiff S u D) = 0 from
    fun u ↦ hstrong (coxeterLength u) u rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hlen
    obtain ⟨L, hp, hl⟩ := exists_reduced_word u
    obtain ⟨U, R_low, hU, hR, hexp⟩ := prod_shiftedBetaDemazure_eq_mul_add_mem β D L
    rw [← shiftedBetaDemazurePerm_eq_prod_of_reduced β hp hl,
      ← divDiff_eq_prod_of_reduced hp hl] at hexp
    have hev0 := hvanish u
    rw [hexp, map_add, map_mul,
      ev_eq_zero_of_mem_lowerDivDiffIdeal ev (fun v hv ↦ ih (coxeterLength v)
        (by rw [hl, hlen] at hv; exact hv) v rfl) hR,
      add_zero] at hev0
    exact (isUnit_ev_of_isLinearFactorProd ev hunit hU).mul_right_eq_zero.mp hev0

/-- If an $S$-algebra evaluation `ev : MvPolynomial ℕ S →ₐ[S] S` annihilates $\partial^u(D)$ for
every $u \in S_\infty$, then $D = 0$. -/
theorem eq_zero_of_forall_ev_divDiff_eq_zero (ev : MvPolynomial ℕ S →ₐ[S] S)
    {D : MvPolynomial ℕ S} (h : ∀ u : SymmInf, ev (divDiff S u D) = 0) : D = 0 := by
  classical
  by_contra hD
  set S_k := (Finset.range (D.totalDegree + 1)).filter fun k ↦
    ∃ u : SymmInf, coxeterLength u = k ∧ divDiff S u D ≠ 0
  have h0_mem : 0 ∈ S_k := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), 1, coxeterLength_one, by simpa using hD⟩
  set k := S_k.max' ⟨0, h0_mem⟩
  obtain ⟨_, u, hk, hu_ne⟩ := Finset.mem_filter.mp (Finset.max'_mem S_k ⟨0, h0_mem⟩)
  set Q := divDiff S u D
  have hQ_diff : ∀ i : ℕ, adjNatDivDiff S i Q = 0 := fun i ↦ by
    rw [← divDiff_simpleReflection]
    rcases lt_or_eq_of_le (coxeterLength_mul_le (simpleReflection i) u) with hlt | heq
    · exact divDiff_mul_eq_zero_of_length_lt_apply hlt D
    · rw [divDiff_mul_of_length_add_apply heq]
      by_contra hne0
      have hdeg_le : coxeterLength (simpleReflection i * u) ≤ D.totalDegree := by
        by_contra! hgt; exact hne0 (divDiff_eq_zero_of_totalDegree_lt hgt)
      have hlen_su : coxeterLength (simpleReflection i * u) = k + 1 := by
        rw [heq, coxeterLength_simpleReflection, hk, add_comm]
      have hmem_succ : k + 1 ∈ S_k := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_su ▸ hdeg_le)),
          simpleReflection i * u, hlen_su, hne0⟩
      have := Finset.le_max' S_k (k + 1) hmem_succ; omega
  have hQ_vars : Q.vars = ∅ := by
    by_contra hne
    have hnonempty : Q.vars.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    set m := Q.vars.max' hnonempty
    have hswap := (adjNatDivDiff_eq_zero_iff m).mp (hQ_diff m)
    have hdeg_eq : Q.degreeOf (m + 1) = Q.degreeOf m := by
      have hr := MvPolynomial.degreeOf_rename_of_injective
        (p := Q) (Equiv.swap m (m + 1)).injective m
      rwa [Equiv.swap_apply_left, hswap] at hr
    have hm1 : m + 1 ∈ Q.vars := by
      rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, hdeg_eq]
      exact MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp (Finset.max'_mem Q.vars hnonempty)
    have := Finset.le_max' Q.vars (m + 1) hm1; omega
  have hQC := MvPolynomial.vars_eq_empty_iff_eq_C.mp hQ_vars
  have hc0 : Q.coeff 0 = 0 := by
    have hevQ : ev Q = 0 := h u
    rw [hQC] at hevQ
    change ev (algebraMap S (MvPolynomial ℕ S) (Q.coeff 0)) = 0 at hevQ
    rwa [ev.commutes] at hevQ
  exact hu_ne (by rw [hQC, hc0, map_zero])

/-- If an $S$-algebra evaluation `ev : MvPolynomial ℕ S →ₐ[S] S` sends every $1 + \beta x_i$ to a
unit in $S$ and annihilates $\widehat{\pi}_u(D)$ for every $u \in S_\infty$, then $D = 0$. -/
theorem eq_zero_of_forall_ev_shiftedBetaDemazurePerm_eq_zero
    {β : S} (ev : MvPolynomial ℕ S →ₐ[S] S)
    (hunit : ∀ i : ℕ, IsUnit (ev (1 + MvPolynomial.C β * MvPolynomial.X i)))
    {D : MvPolynomial ℕ S}
    (hvanish : ∀ u : SymmInf, ev (shiftedBetaDemazurePerm S β u D) = 0) : D = 0 :=
  eq_zero_of_forall_ev_divDiff_eq_zero ev
    (ev_divDiff_eq_zero_of_forall_ev_shiftedBetaDemazurePerm_eq_zero ev hunit hvanish)

end StaircaseAndTriangularity

section Witnesses

/-- Adjacent $\beta$-Demazure operators $\pi_0$ and $\pi_1$ over $\mathbb{Z}$ at $\beta = 1$ do not
commute. -/
theorem betaDemazure_int_zero_one_not_comm :
    betaDemazure ℤ 1 0 * betaDemazure ℤ 1 1 ≠ betaDemazure ℤ 1 1 * betaDemazure ℤ 1 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (MvPolynomial.X 1 : MvPolynomial ℕ ℤ)
  simp only [mul_apply_eq_comp] at h1
  rw [betaDemazure_X_self, betaDemazure_one, betaDemazure_X_succ] at h1
  have h2 : betaDemazure ℤ 1 1
      (-(1 + MvPolynomial.C (1 : ℤ) * (MvPolynomial.X 0 + MvPolynomial.X 1))) =
      MvPolynomial.X 0 := by
    rw [map_neg, map_add, betaDemazure_one, MvPolynomial.C_1, one_mul, map_add,
      betaDemazure_X_of_ne 1 (by omega) (by omega), betaDemazure_X_self, MvPolynomial.C_1]
    ring
  change -MvPolynomial.C (1 : ℤ) = betaDemazure ℤ 1 1
    (-(1 + MvPolynomial.C (1 : ℤ) * (MvPolynomial.X 0 + MvPolynomial.X 1))) at h1
  rw [h2] at h1
  have hev := congrArg (MvPolynomial.eval fun _ ↦ (0 : ℤ)) h1
  simp at hev

/-- Unlike nil-Hecke divided differences, $\pi_0 \circ \pi_0$ is non-zero over $\mathbb{Z}$ when
$\beta = 1$: $(\pi_0 \circ \pi_0)(x_1) \neq 0$. -/
theorem betaDemazure_int_sq_X_one_ne_zero :
    (betaDemazure ℤ 1 0 * betaDemazure ℤ 1 0) (MvPolynomial.X 1 : MvPolynomial ℕ ℤ) ≠ 0 := by
  rw [betaDemazure_mul_self, LinearMap.smul_apply, betaDemazure_X_succ]
  intro h0; have hev := congrArg (MvPolynomial.eval fun _ ↦ (0 : ℤ)) h0; simp at hev

/-- Non-vanishing witness for `shiftedBetaDemazurePerm`: $\widehat{\pi}_{s_0}(x_0) \neq 0$ over
$\mathbb{Z}$ at $\beta = 1$. -/
theorem shiftedBetaDemazurePerm_int_simpleReflection_ne_zero :
    shiftedBetaDemazurePerm ℤ 1 (simpleReflection 0) (MvPolynomial.X 0 : MvPolynomial ℕ ℤ) ≠ 0 := by
  rw [shiftedBetaDemazurePerm_simpleReflection, shiftedBetaDemazure_X_self]
  intro h0; have hev := congrArg (MvPolynomial.eval fun _ ↦ (0 : ℤ)) h0; simp at hev

end Witnesses

end PaperLib.Combinatorics.DoubleGrothendieck
