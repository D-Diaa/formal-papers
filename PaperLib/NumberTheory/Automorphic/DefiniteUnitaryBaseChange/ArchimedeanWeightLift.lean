/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Archimedean Weight Lift, Regular Harish-Chandra Parameters, and Borel Principal Series

For a regular $C$-algebraic conjugate-self-dual weight tuple
$a : (E \to+* \mathbb{C}) \to \mathrm{Fin}\,n \to \mathbb{Z}$, archimedean base change from a
compact unitary group $\mathrm{U}(n)$ to $\mathrm{GL}_n(\mathbb{C})$ maps the finite-dimensional
algebraic representation of highest weight $k \mapsto -a_\tau(n - 1 - k)$ to the irreducible
unitary Borel principal series induced from the normalized character
`borelWeightChar a τ` on the upper-triangular Borel subgroup
$B_n(\mathbb{C}) = \mathrm{blockParabolicSubgroup}\,\langle n, \mathrm{id}\rangle\,\mathbb{C}$.

This module establishes the regular Harish-Chandra parameter algebra, the archimedean Weil
$L$-parameter characters on $W_{\mathbb{C}} = \mathbb{C}^\times$, the modulus, compact-torus,
conjugate-contragredient, rank-one, and rank-cast identities for `borelWeightChar` and
`IsRegularAlgebraicCuspidalOfWeight`, and the continuous right-translation realization of the
unitary Borel principal series via the left Gram–Schmidt / Iwasawa decomposition
$\mathrm{GL}_n(\mathbb{C}) = B_n^+(\mathbb{C}) \cdot \mathrm{U}(n)$, all under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.harishChandraDoubledParam`:
  doubled Harish-Chandra infinitesimal parameter
  $\lambda^{\mathrm{HC}}_{a, \tau}(k) = 2 a_\tau(k) + n - 1 - 2 k \in \mathbb{Z}$.
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.complexPhaseHom`,
  `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.archimedeanWeilWeightChar`:
  complex phase homomorphism $z \mapsto z / \|z\|$ and archimedean Weil $L$-parameter constituent
  character $z \mapsto (z / \|z\|)^{\lambda^{\mathrm{HC}}_{a, \tau}(k)}$ on $\mathbb{C}^\times$.
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.borelDiagUnit`:
  $k$-th diagonal entry homomorphism $B_n(R) \to R^\times$ on
  `AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R`.
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.longWeylGL`,
  `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.conjContragredientGL`,
  `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.borelConjContragredientEquiv`:
  longest Weyl permutation matrix $w_0$, conjugate-contragredient involution
  $g \mapsto w_0 g^{-\mathsf{H}} w_0^{-1}$ on $\mathrm{GL}_n(\mathbb{C})$, and its restriction to
  $B_n(\mathbb{C})$.
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.borelPrincipalSeriesSubmodule`,
  `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.glRightTranslate`,
  `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.borelPrincipalSeriesRep`:
  continuous Borel principal-series function space on $\mathrm{GL}_n(\mathbb{C})$ and its
  $\mathrm{GL}_n(\mathbb{C})$-representation by right translation.
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.leftIwasawaBorel`,
  `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.leftIwasawaUnitary`,
  `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.intHarmonicMonomial`,
  `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.canonicalBorelSection`:
  continuous left Iwasawa decomposition
  $g = b^+(g) k(g) \in B_n^+(\mathbb{C}) \cdot \mathrm{U}(n)$ and canonical nonzero continuous
  section of `borelPrincipalSeriesSubmodule a τ`.
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.staircaseCAlgebraicWeight`:
  explicit family of conjugate-self-dual staircase weights $k \mapsto c (n - 1 - 2k)$.

## Main results

- Regularity and Weil parity:
`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.strictAnti_harishChandraDoubledParam`,
`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.injective_harishChandraDoubledParam`,
`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.harishChandraDoubledParam_conj_rev`,
`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.archimedeanWeilWeightChar_neg_one`.
- Borel character identities:
`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.norm_borelWeightChar`,
`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.borelWeightChar_of_norm_diag_eq_one`,
`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.borelWeightChar_conjContragredient`,
`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.borelWeightChar_one_apply`,
  plus rank-one regularity and rank-cast transport across `AutomorphicForm.glCastEquiv`.
- Principal-series realization, non-vacuity, and sharpness:
`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.borelPrincipalSeriesSubmodule_ne_bot`,
`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.isRegularCAlgebraicWeight_staircase`.

## References

- L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*, in
  *Automorphic Forms, Shimura Varieties, and $L$-functions*, Vol. I (Ann Arbor, MI, 1988),
  Perspectives in Mathematics **10**, Academic Press (1990), 77–159.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton Mathematical Series **36**, Princeton University Press (1986), ISBN 978-0-691-09089-4.
- J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, Société
  Mathématique de France (1999), §3.3.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, Société Mathématique de France (2011), §4.3–4.4.

## Tags

unitary base change, regular C-algebraic weight, Harish-Chandra parameter, Borel principal series,
Iwasawa decomposition
-/

public noncomputable section

open Complex IsDedekindDomain NumberField
open scoped BigOperators ComplexConjugate ComplexOrder Matrix MatrixGroups NumberField Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Doubled Harish-Chandra Infinitesimal Parameter and Conjugate-Self-Dual Regularity -/

section HarishChandraParam

/-- Doubled Harish-Chandra infinitesimal parameter
$\lambda^{\mathrm{HC}}_{a, \tau}(k) = 2 a_\tau(k) + n - 1 - 2 k \in \mathbb{Z}$ attached to a
weight tuple $a : (E \to+* \mathbb{C}) \to \mathrm{Fin}\,n \to \mathbb{Z}$ at a complex embedding
$\tau : E \to+* \mathbb{C}$ (Clozel 1990, §3.5; Labesse 2011, §4.4). -/
@[expose]
def harishChandraDoubledParam {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) : ℤ :=
  2 * a τ k + (n : ℤ) - 1 - 2 * (k.1 : ℤ)

/-- Every coordinate of `harishChandraDoubledParam a τ` has the parity of $n - 1$. -/
theorem even_harishChandraDoubledParam_sub {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) :
    Even (harishChandraDoubledParam a τ k - ((n : ℤ) - 1)) :=
  ⟨a τ k - (k.1 : ℤ), by
    dsimp only [harishChandraDoubledParam]
    ring⟩

/-- Antitonicity of $k \mapsto a_\tau(k)$ upgrades to strict antitonicity of the doubled
Harish-Chandra parameter $k \mapsto 2 a_\tau(k) + n - 1 - 2 k$ via the strictly decreasing Weyl
shift $-2k$. -/
theorem strictAnti_harishChandraDoubledParam_of_antitone {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ} (ha : Antitone (a τ)) :
    StrictAnti (harishChandraDoubledParam a τ) := by
  intro i j hij
  have haij : a τ j ≤ a τ i := ha (le_of_lt hij)
  have _ : (i.1 : ℤ) < (j.1 : ℤ) := by exact_mod_cast hij
  dsimp only [harishChandraDoubledParam]
  omega

/-- For any regular $C$-algebraic weight `a`, the doubled Harish-Chandra parameter
`harishChandraDoubledParam a τ` is strictly decreasing on `Fin n`. -/
theorem strictAnti_harishChandraDoubledParam {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) :
    StrictAnti (harishChandraDoubledParam a τ) :=
  strictAnti_harishChandraDoubledParam_of_antitone
    (((isRegularCAlgebraicWeight_iff a).mp ha).1 τ)

/-- Regularity (pairwise distinctness) of the doubled Harish-Chandra coordinates of any regular
$C$-algebraic weight. -/
theorem injective_harishChandraDoubledParam {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) :
    Function.Injective (harishChandraDoubledParam a τ) :=
  (strictAnti_harishChandraDoubledParam ha τ).injective

/-- Distinct indices yield distinct doubled Harish-Chandra parameters for any regular
$C$-algebraic weight. -/
theorem harishChandraDoubledParam_ne_of_ne {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) {i j : Fin n} (hij : i ≠ j) :
    harishChandraDoubledParam a τ i ≠ harishChandraDoubledParam a τ j :=
  (injective_harishChandraDoubledParam ha τ).ne hij

/-- Exact conjugate-self-dual anti-symmetry of the doubled Harish-Chandra parameter under complex
conjugation of $\tau$ and order reversal `Fin.rev` on `Fin n`. -/
theorem harishChandraDoubledParam_conj_rev {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (k : Fin n) :
    harishChandraDoubledParam a ((starRingEnd ℂ).comp τ) (Fin.rev k) =
      -harishChandraDoubledParam a τ k := by
  have hsym := ((isRegularCAlgebraicWeight_iff a).mp ha).2 τ k
  have hk_lt : k.1 < n := k.2
  have hrev : ((Fin.rev k).1 : ℤ) = (n : ℤ) - 1 - (k.1 : ℤ) := by
    rw [Fin.val_rev]
    omega
  dsimp only [harishChandraDoubledParam]
  rw [hrev]
  omega

/-- Norm-one complex phase homomorphism $z \mapsto z / \|z\|$ on $\mathbb{C}^\times$. -/
def complexPhaseHom : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 ((z : ℂ) / (‖(z : ℂ)‖ : ℂ))
    (div_ne_zero z.ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)))
  map_one' := by ext; simp
  map_mul' z₁ z₂ := by
    ext
    simp only [Units.val_mul, Units.val_mk0, norm_mul, Complex.ofReal_mul]
    ring

@[simp]
theorem coe_complexPhaseHom (z : ℂˣ) :
    (complexPhaseHom z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ) := by
  rfl

/-- Archimedean Weil group $L$-parameter constituent character
$\chi_{a, \tau, k} : W_{\mathbb{C}} = \mathbb{C}^\times \to \mathbb{C}^\times$ sending $z$ to
$(z / \|z\|)^{\lambda^{\mathrm{HC}}_{a, \tau}(k)}$ (Labesse 2011, §4.4). -/
def archimedeanWeilWeightChar {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) : ℂˣ →* ℂˣ :=
  (zpowGroupHom (harishChandraDoubledParam a τ k)).comp complexPhaseHom

@[simp]
theorem coe_archimedeanWeilWeightChar {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) (z : ℂˣ) :
    (archimedeanWeilWeightChar a τ k z : ℂ) =
      ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (harishChandraDoubledParam a τ k) := by
  simp [archimedeanWeilWeightChar]

/-- Central parity sign of `archimedeanWeilWeightChar` at $-1 \in \mathbb{R}^\times \subset
\mathbb{C}^\times$: evaluating at $-1$ yields $(-1)^{n - 1}$ ($+1$ conjugate-orthogonal for odd
$n$, $-1$ conjugate-symplectic for even $n$). -/
theorem archimedeanWeilWeightChar_neg_one {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) :
    (archimedeanWeilWeightChar a τ k (-1 : ℂˣ) : ℂ) = (-1 : ℂ) ^ ((n : ℤ) - 1) := by
  rw [coe_archimedeanWeilWeightChar]
  simp only [Units.val_neg, Units.val_one, norm_neg, norm_one, Complex.ofReal_one, div_one]
  obtain ⟨m, hm⟩ := even_harishChandraDoubledParam_sub a τ k
  have hexp : harishChandraDoubledParam a τ k = 2 * m + ((n : ℤ) - 1) := by omega
  rw [hexp, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
    show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]

end HarishChandraParam

/-! ### 2. Upper-Triangular Borel Subgroup, Diagonal Units, and `borelWeightChar` Identities -/

section BorelCharacterAlgebra

private lemma continuous_prod_fin {X M : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] {n : ℕ} {f : Fin n → X → M}
    (hf : ∀ k, Continuous (f k)) :
    Continuous (fun x ↦ ∏ k : Fin n, f k x) := by
  suffices ∀ s : Finset (Fin n), Continuous (fun x ↦ ∏ k ∈ s, f k x) from this Finset.univ
  intro s
  refine Finset.induction_on s continuous_const fun k t hkt ih ↦ ?_
  have heq : (fun x ↦ ∏ j ∈ insert k t, f j x) = fun x ↦ f k x * ∏ j ∈ t, f j x :=
    funext fun x ↦ Finset.prod_insert hkt
  rw [heq]
  exact (hf k).mul ih

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
  change z * (starRingEnd ℂ) z = (‖z‖ : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Over any commutative ring $R$, an invertible matrix $g \in \mathrm{GL}_n(R)$ lies in the
upper-triangular Borel subgroup `AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R` if and only if
its underlying matrix `g.val` is upper triangular (`Matrix.IsUpperTriangular`). -/
theorem mem_borel_iff_isUpperTriangular {n : ℕ} {R : Type*} [CommRing R] {g : GL (Fin n) R} :
    g ∈ AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R ↔ g.val.IsUpperTriangular := by
  rw [AutomorphicForm.mem_blockParabolicSubgroup_iff]
  refine ⟨fun h i j hij ↦ h.1 i j hij, fun hg ↦ ⟨fun i j hij ↦ hg hij, ?_⟩⟩
  have hdet_unit : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
  rw [Matrix.det_of_isUpperTriangular hg] at hdet_unit
  have hdiag_unit : ∀ i : Fin n, IsUnit (g.val i i) := fun i ↦
    isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun k : Fin n ↦ g.val k k) (Finset.mem_univ i))
      hdet_unit
  have hinv_rec : ∀ m : ℕ, ∀ i j : Fin n, n - i.1 = m → j < i → (g⁻¹).val i j = 0 := fun m ↦
    Nat.strongRecOn m fun m ih i j hm hji ↦ by
      have hmul := congrFun (congrFun (Units.mul_inv g) i) j
      rw [Matrix.mul_apply, Matrix.one_apply_ne hji.ne', Finset.sum_eq_single i] at hmul
      · exact (hdiag_unit i).mul_right_eq_zero.mp hmul
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hg hlt, zero_mul]
        · have hkm : n - k.1 < m := by
            have _ := k.2; have _ : i.1 < k.1 := hgt; omega
          rw [ih (n - k.1) hkm k j rfl (hji.trans hgt), mul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  exact fun i j hji ↦ hinv_rec (n - i.1) i j rfl hji

@[simp]
theorem coe_borelDiagUnit {n : ℕ} {R : Type*} [CommRing R] (k : Fin n)
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R) :
    (borelDiagUnit k b : R) = b.1.val k k := by
  rfl

@[simp]
theorem coe_inv_borelDiagUnit {n : ℕ} {R : Type*} [CommRing R] (k : Fin n)
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R) :
    (((borelDiagUnit k b)⁻¹ : Rˣ) : R) = (b.1⁻¹).val k k := by
  rfl

/-- Explicit product formula for `borelWeightChar a τ b` in terms of the public
diagonal unit projections `borelDiagUnit k b`. -/
theorem borelWeightChar_eq_prod {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    borelWeightChar a τ b =
      ∏ k : Fin n,
        borelDiagUnit k b ^ (-a τ k) *
          (Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit k b)) ^
            (a τ k + ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) := by
  rfl

/-- Complex value of `borelWeightChar a τ b` as a product over diagonal entries
`b.1.val k k`. -/
theorem coe_borelWeightChar {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    (borelWeightChar a τ b : ℂ) =
      ∏ k : Fin n,
        (b.1.val k k) ^ (-a τ k) *
          (star (b.1.val k k)) ^ (a τ k + ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) := by
  rw [borelWeightChar_eq_prod]
  push_cast
  rfl

/-- Continuity of the $k$-th diagonal unit projection `borelDiagUnit k` on $B_n(\mathbb{C})$. -/
theorem continuous_borelDiagUnit {n : ℕ} (k : Fin n) :
    Continuous (borelDiagUnit (R := ℂ) k) :=
  Units.continuous_iff.mpr
    ⟨(Units.continuous_val.comp continuous_subtype_val).matrix_elem k k,
      ((Units.continuous_val.comp continuous_inv).comp continuous_subtype_val).matrix_elem k k⟩

/-- Continuity of `borelWeightChar a τ` as a character $B_n(\mathbb{C}) \to
\mathbb{C}^\times$. -/
theorem continuous_borelWeightChar {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    Continuous (borelWeightChar a τ) := by
  have hstar : Continuous (Units.map (starRingEnd ℂ).toMonoidHom : ℂˣ →* ℂˣ) :=
    Units.continuous_iff.mpr
      ⟨continuous_star.comp Units.continuous_val,
        continuous_star.comp (Units.continuous_val.comp continuous_inv)⟩
  have hfun : (borelWeightChar a τ :
      AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ → ℂˣ) =
      fun b ↦ ∏ k : Fin n,
        borelDiagUnit k b ^ (-a τ k) *
          (Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit k b)) ^
            (a τ k + ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) :=
    funext (borelWeightChar_eq_prod a τ)
  rw [hfun]
  refine continuous_prod_fin fun k ↦ ?_
  exact ((continuous_zpow (-a τ k)).comp (continuous_borelDiagUnit k)).mul
    ((continuous_zpow (a τ k + ((n : ℤ) - 1 - 2 * (k.1 : ℤ)))).comp
      (hstar.comp (continuous_borelDiagUnit k)))

/-- **Half-modular character norm identity**: on the upper-triangular Borel subgroup
$B_n(\mathbb{C})$, the complex norm of `borelWeightChar a τ b` equals the unitary
half-modulus $\delta_{B_n(\mathbb{C})}^{1/2}(b) = \prod_{k = 0}^{n - 1} \|b_{k, k}\|^{n - 1 - 2k}$,
independently of $a$ and $\tau$. -/
theorem norm_borelWeightChar {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    ‖(borelWeightChar a τ b : ℂ)‖ =
      ∏ k : Fin n, ‖b.1.val k k‖ ^ ((n : ℤ) - 1 - 2 * (k.1 : ℤ)) := by
  rw [coe_borelWeightChar, norm_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hne : b.1.val k k ≠ 0 := by rw [← coe_borelDiagUnit]; exact (borelDiagUnit k b).ne_zero
  have hnorm_ne : ‖b.1.val k k‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hns : ‖star (b.1.val k k)‖ = ‖b.1.val k k‖ := Complex.norm_conj (b.1.val k k)
  rw [norm_mul, norm_zpow, norm_zpow, hns, ← zpow_add₀ hnorm_ne]
  congr 1
  ring

/-- On positive real diagonal / upper-triangular elements (`0 < b.1.val k k` in the complex real
order, i.e., `b ∈ B_n^+(ℂ)`), `borelWeightChar a τ b` evaluates to the real half-modulus
$\prod_{k = 0}^{n - 1} b_{k, k}^{n - 1 - 2 k}$ independently of $a$ and $\tau$. -/
theorem coe_borelWeightChar_of_diag_pos {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    {b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ}
    (hb : ∀ k : Fin n, 0 < b.1.val k k) :
    (borelWeightChar a τ b : ℂ) =
      ∏ k : Fin n, (b.1.val k k) ^ ((n : ℤ) - 1 - 2 * (k.1 : ℤ)) := by
  rw [coe_borelWeightChar]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  obtain ⟨x, hx_pos, hxk⟩ := RCLike.pos_iff_exists_ofReal.mp (hb k)
  have hb_ne : b.1.val k k ≠ 0 := by rw [← hxk]; exact Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hstar : star (b.1.val k k) = b.1.val k k := by rw [← hxk]; exact Complex.conj_ofReal x
  rw [hstar, ← zpow_add₀ hb_ne]
  congr 1
  ring

private lemma unitsMap_star_eq_inv_of_norm_eq_one {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) :
    Units.map (starRingEnd ℂ).toMonoidHom u = u⁻¹ := by
  refine mul_eq_one_iff_eq_inv'.mp (Units.ext ?_)
  change (u : ℂ) * star (u : ℂ) = 1
  rw [mul_star_eq_norm_sq, hu, Complex.ofReal_one, one_pow]

/-- **Compact diagonal torus evaluation** (Labesse 2011, §4.4): whenever every diagonal entry of
$b \in B_n(\mathbb{C})$ has norm $1$ ($b_{k,k} \in \mathrm{U}(1)$, so
$\overline{b_{k,k}} = b_{k,k}^{-1}$), `borelWeightChar a τ b` evaluates to
$\prod_{k = 0}^{n - 1} b_{k, k}^{-(2 a_\tau(k) + n - 1 - 2 k)}$. -/
theorem borelWeightChar_of_norm_diag_eq_one {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    {b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ}
    (hb : ∀ k : Fin n, ‖b.1.val k k‖ = 1) :
    borelWeightChar a τ b =
      ∏ k : Fin n,
        borelDiagUnit k b ^ (-(2 * a τ k + (n : ℤ) - 1 - 2 * (k.1 : ℤ))) := by
  rw [borelWeightChar_eq_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hinv : Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit k b) =
      (borelDiagUnit k b)⁻¹ :=
    unitsMap_star_eq_inv_of_norm_eq_one (hb k)
  rw [hinv, inv_zpow', ← zpow_add]
  congr 1
  ring

/-- Compact-torus evaluation of `borelWeightChar` written directly in terms of
`-harishChandraDoubledParam a τ k`. -/
theorem borelWeightChar_eq_prod_neg_harishChandraDoubledParam {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    {b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ}
    (hb : ∀ k : Fin n, ‖b.1.val k k‖ = 1) :
    borelWeightChar a τ b =
      ∏ k : Fin n, borelDiagUnit k b ^ (-harishChandraDoubledParam a τ k) :=
  borelWeightChar_of_norm_diag_eq_one a τ hb

/-- Every element in the intersection $B_n(\mathbb{C}) \cap \mathrm{U}(n)$ is diagonal and has
diagonal entries of complex norm $1$. -/
theorem isDiag_and_norm_eq_one_of_mem_borel_unitary {n : ℕ}
    {b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ}
    (hb : b.1 ∈ unitarySubgroup (GL (Fin n) ℂ)) :
    (∀ i j : Fin n, i ≠ j → b.1.val i j = 0) ∧ ∀ k : Fin n, ‖b.1.val k k‖ = 1 := by
  have hinv_star : (b.1⁻¹).val = (b.1.val)ᴴ := by
    rw [TauCeti.coe_inv_eq_star_of_mem_unitarySubgroup hb, Matrix.star_eq_conjTranspose]
  have hoff : ∀ i j : Fin n, i ≠ j → b.1.val i j = 0 := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hinv0 : (b.1⁻¹).val j i = 0 := b.2.2 j i hlt
      rw [hinv_star, Matrix.conjTranspose_apply] at hinv0
      exact star_eq_zero.mp hinv0
    · exact b.2.1 i j hgt
  refine ⟨hoff, fun k ↦ ?_⟩
  have hmul : b.1.val k k * star (b.1.val k k) = 1 := by
    have h1 : (b.1.val * (b.1⁻¹).val) k k = 1 := by rw [Units.mul_inv, Matrix.one_apply_eq]
    rw [hinv_star, upperTri_diag_mul b.2.1 (fun i j hji ↦ by
      rw [← hinv_star]; exact b.2.2 i j hji), Matrix.conjTranspose_apply] at h1
    exact h1
  have hc : ((‖b.1.val k k‖ : ℂ) ^ 2) = 1 := (mul_star_eq_norm_sq _).symm.trans hmul
  have hsq : (‖b.1.val k k‖ ^ 2 : ℝ) = 1 := by exact_mod_cast hc
  nlinarith [norm_nonneg (b.1.val k k)]

/-- Evaluation of `borelWeightChar a τ b` for $b \in B_n(\mathbb{C}) \cap \mathrm{U}(n)$. -/
theorem borelWeightChar_of_mem_unitarySubgroup {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    {b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ}
    (hb : b.1 ∈ unitarySubgroup (GL (Fin n) ℂ)) :
    borelWeightChar a τ b =
      ∏ k : Fin n, borelDiagUnit k b ^ (-harishChandraDoubledParam a τ k) :=
  borelWeightChar_eq_prod_neg_harishChandraDoubledParam a τ
    (isDiag_and_norm_eq_one_of_mem_borel_unitary hb).2

/-! ### 3. Weyl Conjugate-Contragredient Involution, Rank-One Identity, and Rank-Cast Transport -/

private lemma antiDiagRev_mul_self (n : ℕ) (R : Type*) [CommRing R] :
    (Matrix.of fun i j : Fin n ↦ if j = Fin.rev i then (1 : R) else 0) *
      (Matrix.of fun i j : Fin n ↦ if j = Fin.rev i then (1 : R) else 0) = 1 := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · simp [Fin.rev_rev, eq_comm, Matrix.one_apply]
  · exact fun j _ hji ↦ by simp [hji]
  · exact fun hmem ↦ absurd (Finset.mem_univ (Fin.rev i)) hmem

/-- Longest Weyl group element $w_0 \in \mathrm{GL}_n(R)$ representing the order-reversing
involution `Fin.rev` on `Fin n`. -/
def longWeylGL (n : ℕ) (R : Type*) [CommRing R] : GL (Fin n) R where
  val := Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0
  inv := Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0
  val_inv := antiDiagRev_mul_self n R
  inv_val := antiDiagRev_mul_self n R

@[simp]
theorem longWeylGL_inv (n : ℕ) (R : Type*) [CommRing R] :
    (longWeylGL n R)⁻¹ = longWeylGL n R := by
  rfl

/-- Conjugating any $n \times n$ matrix $M$ by `longWeylGL n R` reverses both row and column
indices via `Fin.rev`. -/
theorem longWeylGL_conj_apply {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((longWeylGL n R).val * M * ((longWeylGL n R)⁻¹).val) i j =
      M (Fin.rev i) (Fin.rev j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
  · have heq : j = Fin.rev (Fin.rev j) := (Fin.rev_rev j).symm
    have h1 : ((longWeylGL n R)⁻¹).val (Fin.rev j) j = 1 := by
      change (if j = Fin.rev (Fin.rev j) then (1 : R) else 0) = 1
      rw [← heq]; simp
    rw [h1, mul_one, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
    · change (if Fin.rev i = Fin.rev i then (1 : R) else 0) * M (Fin.rev i) (Fin.rev j) = _
      simp
    · intro r _ hri
      change (if r = Fin.rev i then (1 : R) else 0) * M r (Fin.rev j) = 0
      simp [hri]
    · exact fun hmem ↦ absurd (Finset.mem_univ (Fin.rev i)) hmem
  · intro m _ hmj
    have hne : j ≠ Fin.rev m := fun h ↦ hmj (by rw [h, Fin.rev_rev])
    change _ * (if j = Fin.rev m then (1 : R) else 0) = 0
    simp [hne]
  · exact fun hmem ↦ absurd (Finset.mem_univ (Fin.rev j)) hmem

private def invConjTransposeGL (n : ℕ) : GL (Fin n) ℂ ≃* GL (Fin n) ℂ where
  toFun g :=
    { val := ((g⁻¹).val)ᴴ
      inv := (g.val)ᴴ
      val_inv := by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
      inv_val := by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one] }
  invFun g :=
    { val := ((g⁻¹).val)ᴴ
      inv := (g.val)ᴴ
      val_inv := by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
      inv_val := by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one] }
  left_inv g := Units.ext (Matrix.conjTranspose_conjTranspose g.val)
  right_inv g := Units.ext (Matrix.conjTranspose_conjTranspose g.val)
  map_mul' g h := by
    apply Units.ext
    change (((g * h)⁻¹).val)ᴴ = ((g⁻¹).val)ᴴ * ((h⁻¹).val)ᴴ
    rw [mul_inv_rev, Units.val_mul, Matrix.conjTranspose_mul]

/-- The Borel-preserving conjugate-contragredient outer involution
$\theta(g) = w_0 g^{-\mathsf{H}} w_0^{-1}$ on $\mathrm{GL}_n(\mathbb{C})$. -/
def conjContragredientGL (n : ℕ) : GL (Fin n) ℂ ≃* GL (Fin n) ℂ :=
  (invConjTransposeGL n).trans (MulAut.conj (longWeylGL n ℂ))

theorem conjContragredientGL_val (n : ℕ) (g : GL (Fin n) ℂ) :
    (conjContragredientGL n g).val =
      (longWeylGL n ℂ).val * ((g⁻¹).val)ᴴ * ((longWeylGL n ℂ)⁻¹).val := by
  rfl

theorem conjContragredientGL_val_apply {n : ℕ} (g : GL (Fin n) ℂ) (i j : Fin n) :
    (conjContragredientGL n g).val i j = star ((g⁻¹).val (Fin.rev j) (Fin.rev i)) := by
  rw [conjContragredientGL_val, longWeylGL_conj_apply, Matrix.conjTranspose_apply]

@[simp]
theorem conjContragredientGL_involutive {n : ℕ} (g : GL (Fin n) ℂ) :
    conjContragredientGL n (conjContragredientGL n g) = g := by
  apply Units.ext
  ext i j
  have hinv : (conjContragredientGL n g)⁻¹ = conjContragredientGL n g⁻¹ :=
    (map_inv (conjContragredientGL n) g).symm
  rw [conjContragredientGL_val_apply, hinv, conjContragredientGL_val_apply, inv_inv,
    Fin.rev_rev, Fin.rev_rev, star_star]

theorem continuous_conjContragredientGL (n : ℕ) :
    Continuous (conjContragredientGL n) := by
  have hct : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ Mᴴ) :=
    continuous_matrix fun i j ↦ continuous_star.comp (continuous_id.matrix_elem j i)
  have hval : Continuous (fun g : GL (Fin n) ℂ ↦ (conjContragredientGL n g).val) := by
    have hfun : (fun g : GL (Fin n) ℂ ↦ (conjContragredientGL n g).val) =
        fun g ↦ (longWeylGL n ℂ).val * ((g⁻¹).val)ᴴ * ((longWeylGL n ℂ)⁻¹).val := rfl
    rw [hfun]
    exact ((continuous_const.mul (hct.comp (Units.continuous_val.comp continuous_inv))).mul
      continuous_const)
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  have hinv_eq : (fun g : GL (Fin n) ℂ ↦ ((conjContragredientGL n g)⁻¹).val) =
      fun g ↦ (conjContragredientGL n g⁻¹).val :=
    funext fun g ↦ congrArg Units.val (map_inv (conjContragredientGL n) g).symm
  rw [hinv_eq]
  exact hval.comp continuous_inv

/-- `conjContragredientGL n` preserves the upper-triangular Borel subgroup $B_n(\mathbb{C})$. -/
theorem conjContragredientGL_mem_borel {n : ℕ}
    {b : GL (Fin n) ℂ} (hb : b ∈ AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    conjContragredientGL n b ∈ AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ := by
  rw [mem_borel_iff_isUpperTriangular]
  intro i j hji
  rw [conjContragredientGL_val_apply, hb.2 (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hji),
    star_zero]

/-- Involutive group automorphism of the upper-triangular Borel subgroup $B_n(\mathbb{C})$ induced
by $b \mapsto w_0 b^{-\mathsf{H}} w_0^{-1}$. -/
def borelConjContragredientEquiv (n : ℕ) :
    AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ ≃*
      AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ where
  toFun b := ⟨conjContragredientGL n b.1, by
    rw [mem_borel_iff_isUpperTriangular]
    intro i j hji
    rw [conjContragredientGL_val_apply, b.2.2 (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hji),
      star_zero]⟩
  invFun b := ⟨conjContragredientGL n b.1, by
    rw [mem_borel_iff_isUpperTriangular]
    intro i j hji
    rw [conjContragredientGL_val_apply, b.2.2 (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hji),
      star_zero]⟩
  left_inv b := Subtype.ext (conjContragredientGL_involutive b.1)
  right_inv b := Subtype.ext (conjContragredientGL_involutive b.1)
  map_mul' a b := Subtype.ext (map_mul (conjContragredientGL n) a.1 b.1)

@[simp]
theorem borelDiagUnit_borelConjContragredientEquiv {n : ℕ} (k : Fin n)
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    borelDiagUnit k (borelConjContragredientEquiv n b) =
      (Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit (Fin.rev k) b))⁻¹ := by
  apply Units.ext
  change (conjContragredientGL n b.1).val k k = star (((borelDiagUnit (Fin.rev k) b)⁻¹ : ℂˣ) : ℂ)
  rw [conjContragredientGL_val_apply, coe_inv_borelDiagUnit]

/-- **Conjugate-contragredient Weyl inversion compatibility**: for any regular $C$-algebraic
conjugate-self-dual weight `a` and any $b \in B_n(\mathbb{C})$, evaluating
`borelWeightChar a ((starRingEnd ℂ).comp τ)` at $w_0 b^{-\mathsf{H}} w_0^{-1}$ equals the
conjugate-contragredient normalized Borel character $\overline{\chi_{a, \tau}(b)}$ (which preserves
the positive half-modulus $\delta_{B_n(\mathbb{C})}^{1/2}$ while inverting the compact-torus
unitary character). -/
theorem borelWeightChar_conjContragredient {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    borelWeightChar a ((starRingEnd ℂ).comp τ)
        (borelConjContragredientEquiv n b) =
      Units.map (starRingEnd ℂ).toMonoidHom (borelWeightChar a τ b) := by
  have hsym := ((isRegularCAlgebraicWeight_iff a).mp ha).2
  rw [borelWeightChar_eq_prod, borelWeightChar_eq_prod, map_prod]
  let revEquiv : Fin n ≃ Fin n :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  rw [← Equiv.prod_comp revEquiv]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change borelDiagUnit (Fin.rev j) (borelConjContragredientEquiv n b) ^
        (-a ((starRingEnd ℂ).comp τ) (Fin.rev j)) *
      (Units.map (starRingEnd ℂ).toMonoidHom
        (borelDiagUnit (Fin.rev j) (borelConjContragredientEquiv n b))) ^
          (a ((starRingEnd ℂ).comp τ) (Fin.rev j) + ((n : ℤ) - 1 - 2 * ((Fin.rev j).1 : ℤ))) =
    Units.map (starRingEnd ℂ).toMonoidHom
      (borelDiagUnit j b ^ (-a τ j) *
        (Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit j b)) ^
          (a τ j + ((n : ℤ) - 1 - 2 * (j.1 : ℤ))))
  rw [borelDiagUnit_borelConjContragredientEquiv, Fin.rev_rev]
  have hstar_inv_star : Units.map (starRingEnd ℂ).toMonoidHom
      (Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit j b))⁻¹ = (borelDiagUnit j b)⁻¹ :=
    Units.ext (star_star ((b.1⁻¹).val j j))
  have hstar_star : Units.map (starRingEnd ℂ).toMonoidHom
      (Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit j b)) = borelDiagUnit j b :=
    Units.ext (star_star (b.1.val j j))
  have ha_eq : a ((starRingEnd ℂ).comp τ) (Fin.rev j) = -a τ j := by linarith [hsym τ j]
  have hj_lt : j.1 < n := j.2
  have hrev_val : ((Fin.rev j).1 : ℤ) = (n : ℤ) - 1 - (j.1 : ℤ) := by rw [Fin.val_rev]; omega
  have hexp2 : -(-a τ j + ((n : ℤ) - 1 - 2 * ((n : ℤ) - 1 - (j.1 : ℤ)))) =
      a τ j + ((n : ℤ) - 1 - 2 * (j.1 : ℤ)) := by ring
  rw [hstar_inv_star, ha_eq, neg_neg, hrev_val, map_mul, map_zpow, map_zpow, hstar_star,
    inv_zpow', inv_zpow', hexp2, mul_comm]

/-- On the compact torus $b \in B_n(\mathbb{C})$ with $\|b_{k, k}\| = 1$, Weyl
conjugate-contragredient evaluation inverts `borelWeightChar a τ b`. -/
theorem borelWeightChar_conjContragredient_of_norm_diag_eq_one {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) {b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ}
    (hb : ∀ k : Fin n, ‖b.1.val k k‖ = 1) :
    borelWeightChar a ((starRingEnd ℂ).comp τ)
        (borelConjContragredientEquiv n b) =
      (borelWeightChar a τ b)⁻¹ := by
  rw [borelWeightChar_conjContragredient ha τ b]
  refine unitsMap_star_eq_inv_of_norm_eq_one ?_
  rw [norm_borelWeightChar]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [hb k, one_zpow]

/-- **Rank-one identity (`n = 1`)**: for every $b \in B_1(\mathbb{C})$, the half-modular shift
$1 - 1 - 2 \cdot 0$ vanishes and `borelWeightChar a τ b` evaluates to
$(b_{0, 0} / \overline{b_{0, 0}})^{-a_\tau(0)}$. -/
theorem borelWeightChar_one_apply {E : Type*} [Field E]
    (a : (E →+* ℂ) → Fin 1 → ℤ) (τ : E →+* ℂ)
    (b : AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ ℂ) :
    (borelWeightChar a τ b : ℂ) =
      (b.1.val 0 0 / star (b.1.val 0 0)) ^ (-a τ 0) := by
  rw [coe_borelWeightChar, Fin.prod_univ_one, Fin.val_zero]
  have hexp : a τ 0 + (((1 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ)) = a τ 0 := by ring
  rw [hexp, div_zpow, div_eq_mul_inv, ← zpow_neg (star (b.1.val 0 0)), neg_neg]

/-- At rank $n = 1$, every element of $\mathrm{GL}_1(R)$ belongs to the upper-triangular Borel
subgroup `AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ R`. -/
@[simp]
theorem borel_one_eq_top (R : Type*) [CommRing R] :
    AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ R = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_borel_iff_isUpperTriangular]
  intro i j hji
  fin_cases i; fin_cases j
  exact False.elim (lt_irrefl _ hji)

/-- **Rank-one archimedean weight-regularity bridge**: if $a$ is a regular $C$-algebraic weight of
rank $1$ over a CM field $E$ and $\pi$ is a continuous representation of
$\mathrm{GL}_1(\mathbb{A}_E)$ on $\mathbb{C}$ whose archimedean restriction at every infinite place
$w$ acts on $1 \in \mathbb{C}$ by the norm-one ratio character
$(g_{0, 0} / \overline{g_{0, 0}})^{-a_w(0)}$, then $\pi$ satisfies
`IsRegularAlgebraicCuspidalOfWeight a π`. -/
theorem isRegularAlgebraicCuspidalOfWeight_one_of_archChar
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {a : (E →+* ℂ) → Fin 1 → ℤ} (ha : IsRegularCAlgebraicWeight a)
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) ℂ}
    (harch : ∀ (w : InfinitePlace E) (g : GL (Fin 1) ℂ),
      let ew : w.Completion ≃+* ℂ :=
        InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
      π (AutomorphicForm.glOfCompletion E 1 w
        (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g)) (1 : ℂ) =
        (g.val 0 0 / star (g.val 0 0)) ^ (-a w.embedding 0)) :
    IsRegularAlgebraicCuspidalOfWeight a π := by
  rw [isRegularAlgebraicCuspidalOfWeight_iff]
  refine ⟨ha, fun w ↦ ?_⟩
  let ew : w.Completion ≃+* ℂ :=
    InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  have hmem1 : ∀ g : GL (Fin 1) ℂ, g ∈ AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ ℂ :=
    fun _ ↦ by rw [borel_one_eq_top]; trivial
  let χw : GL (Fin 1) ℂ →* ℂˣ :=
    (borelWeightChar a w.embedding).comp
      { toFun := fun g ↦ ⟨g, hmem1 g⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hχw_cont : Continuous (fun g : GL (Fin 1) ℂ ↦ (χw g : ℂ)) :=
    Units.continuous_val.comp
      ((continuous_borelWeightChar a w.embedding).comp (continuous_id.subtype_mk hmem1))
  let jw : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] (GL (Fin 1) ℂ → ℂ) :=
    { toFun := fun x g ↦ (x : ℂ) * (χw g : ℂ)
      map_add' := fun x y ↦ funext fun g ↦ add_mul (x : ℂ) (y : ℂ) (χw g : ℂ)
      map_smul' := fun c x ↦ funext fun g ↦ mul_assoc c (x : ℂ) (χw g : ℂ) }
  refine ⟨⊤, jw, dense_univ, fun _ _ ↦ Submodule.mem_top, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 : (x : ℂ) * (χw 1 : ℂ) = (y : ℂ) * (χw 1 : ℂ) := congrFun hxy 1
    rw [map_one, Units.val_one, mul_one, mul_one] at h1
    exact Subtype.ext h1
  · intro x h g _
    have hx_eq : x.1 = x.1 • (1 : ℂ) := (mul_one x.1).symm
    have hπx : π (AutomorphicForm.glOfCompletion E 1 w
        (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1 = x.1 * (χw h : ℂ) := by
      conv_lhs => rw [hx_eq, map_smul]
      rw [harch w h, smul_eq_mul]
      exact congrArg (x.1 * ·) (borelWeightChar_one_apply a w.embedding ⟨h, hmem1 h⟩).symm
    change (π (AutomorphicForm.glOfCompletion E 1 w
        (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1) * (χw g : ℂ) =
      x.1 * (χw (g * h) : ℂ)
    rw [hπx, map_mul, Units.val_mul]
    ring
  · intro x
    refine ⟨continuous_const.mul hχw_cont, fun b g ↦ ?_⟩
    change (x : ℂ) * (χw (b.1 * g) : ℂ) =
      (borelWeightChar a w.embedding b : ℂ) * ((x : ℂ) * (χw g : ℂ))
    have hmul : χw (b.1 * g) = borelWeightChar a w.embedding b * χw g :=
      map_mul (borelWeightChar a w.embedding) b ⟨g, hmem1 g⟩
    rw [hmul, Units.val_mul]
    ring

/-- Rank-cast invariance of `IsRegularCAlgebraicWeight` along `hmn : m = n`. -/
theorem isRegularCAlgebraicWeight_cast_iff {E : Type*} [Field E] {m n : ℕ} (hmn : m = n)
    (a : (E →+* ℂ) → Fin n → ℤ) :
    IsRegularCAlgebraicWeight
        (fun τ (k : Fin m) ↦ a τ ⟨k.1, k.2.trans_eq hmn⟩) ↔
      IsRegularCAlgebraicWeight a := by
  subst hmn
  rfl

/-- **Rank-cast transport across `AutomorphicForm.glCastEquiv` (intertwined form)**: if $h_{mn} :
m = n$ and a continuous linear equivalence $T : H_1 \simeq_L H_2$ intertwines $\pi_n$ with $\pi_m$
along `AutomorphicForm.glCastEquiv hmn`, then `IsRegularAlgebraicCuspidalOfWeight a π_n` transports
to `IsRegularAlgebraicCuspidalOfWeight (fun τ k ↦ a τ ⟨k.1, k.2.trans_eq hmn⟩) π_m`. -/
theorem isRegularAlgebraicCuspidalOfWeight_of_glCastEquiv_intertwined
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {m n : ℕ} (hmn : m = n)
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {a : (E →+* ℂ) → Fin n → ℤ}
    {π_n : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H₁}
    {π_m : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 E) E)) H₂}
    (T : H₁ ≃L[ℂ] H₂)
    (hT : ∀ (g : GL (Fin m) (AdeleRing (𝓞 E) E)) (v : H₁),
      T (π_n (AutomorphicForm.glCastEquiv hmn g) v) = π_m g (T v))
    (hπ : IsRegularAlgebraicCuspidalOfWeight a π_n) :
    IsRegularAlgebraicCuspidalOfWeight
      (fun τ k ↦ a τ ⟨k.1, k.2.trans_eq hmn⟩) π_m := by
  subst hmn
  rw [isRegularAlgebraicCuspidalOfWeight_iff] at hπ ⊢
  refine ⟨hπ.1, fun w ↦ ?_⟩
  let ew : w.Completion ≃+* ℂ :=
    InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  obtain ⟨Ww, jw, hdense, hinv, hinj, heq, hcont_borel⟩ := hπ.2 w
  let Ww' : Submodule ℂ H₂ := Ww.map T.toLinearMap
  have hmem_symm : ∀ y : Ww', T.symm y.1 ∈ Ww := by rintro ⟨_, ⟨x, hx, rfl⟩⟩; simpa using hx
  let eW : Ww' →ₗ[ℂ] Ww :=
    { toFun := fun y ↦ ⟨T.symm y.1, hmem_symm y⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add T.symm y₁.1 y₂.1)
      map_smul' := fun c y ↦ Subtype.ext (map_smul T.symm c y.1) }
  refine ⟨Ww', jw.comp eW, ?_, ?_, ?_, ?_, fun y ↦ hcont_borel (eW y)⟩
  · have himg : (Ww' : Set H₂) = T '' (Ww : Set H₁) := by ext z; simp [Ww']
    rw [himg]
    exact T.surjective.denseRange.dense_image T.continuous hdense
  · rintro g ⟨_, ⟨x, hx, rfl⟩⟩
    let ga := AutomorphicForm.glOfCompletion E m w
      (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g)
    have hTx : π_m ga (T x) = T (π_n ga x) := by
      simpa [AutomorphicForm.glCastEquiv_rfl] using (hT ga x).symm
    change π_m ga (T x) ∈ Ww'
    rw [hTx]
    exact ⟨π_n ga x, hinv g ⟨x, hx⟩, rfl⟩
  · intro y₁ y₂ hy
    exact Subtype.ext (T.symm.injective (congrArg Subtype.val (hinj hy)))
  · intro y h g hy'
    let ha_el := AutomorphicForm.glOfCompletion E m w
      (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)
    have hsymm_act : T.symm (π_m ha_el y.1) = π_n ha_el (T.symm y.1) :=
      T.injective (by
        rw [T.apply_symm_apply]
        simpa [AutomorphicForm.glCastEquiv_rfl] using (hT ha_el (T.symm y.1)).symm)
    have hsub : (⟨T.symm (π_m ha_el y.1), hmem_symm ⟨π_m ha_el y.1, hy'⟩⟩ : Ww) =
        ⟨π_n ha_el (eW y).1, hinv h (eW y)⟩ := Subtype.ext hsymm_act
    change jw ⟨T.symm (π_m ha_el y.1), hmem_symm ⟨π_m ha_el y.1, hy'⟩⟩ g = jw (eW y) (g * h)
    rw [hsub]
    exact heq (eW y) h g (hinv h (eW y))

/-- **Rank-cast equivalence via `ContRepresentation.restrict` along `AutomorphicForm.glCastEquiv`**:
for $h_{mn} : m = n$, restricting $\pi$ along `AutomorphicForm.glCastEquiv hmn` preserves
`IsRegularAlgebraicCuspidalOfWeight` with cast weight tuple. -/
theorem isRegularAlgebraicCuspidalOfWeight_restrict_glCastEquiv
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {m n : ℕ} (hmn : m = n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : (E →+* ℂ) → Fin n → ℤ}
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H} :
    IsRegularAlgebraicCuspidalOfWeight
        (fun τ k ↦ a τ ⟨k.1, k.2.trans_eq hmn⟩)
        (π.restrict (AutomorphicForm.glCastEquiv hmn).toMonoidHom) ↔
      IsRegularAlgebraicCuspidalOfWeight a π := by
  constructor
  · intro h
    subst hmn
    exact isRegularAlgebraicCuspidalOfWeight_of_glCastEquiv_intertwined rfl
      (ContinuousLinearEquiv.refl ℂ H) (fun _ _ ↦ rfl) h
  · intro h
    exact isRegularAlgebraicCuspidalOfWeight_of_glCastEquiv_intertwined hmn
      (ContinuousLinearEquiv.refl ℂ H) (fun _ _ ↦ rfl) h

end BorelCharacterAlgebra

/-! ### 4. Continuous Borel Principal-Series Function Space and Right-Translation Realization -/

section BorelPrincipalSeries

/-- The continuous unitary Borel principal-series function space
$\mathrm{Ind}_{B_n(\mathbb{C})}^{\mathrm{GL}_n(\mathbb{C})}(\chi_{a, \tau})$ consisting of
continuous functions $f : \mathrm{GL}_n(\mathbb{C}) \to \mathbb{C}$ satisfying
$f(b g) = \chi_{a, \tau}(b)\,f(g)$ for all $b \in B_n(\mathbb{C})$ and
$g \in \mathrm{GL}_n(\mathbb{C})$ (Clozel 1990, §3.5; Knapp 1986, Ch. VII). -/
def borelPrincipalSeriesSubmodule {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    Submodule ℂ (GL (Fin n) ℂ → ℂ) where
  carrier := {f | Continuous f ∧
    ∀ (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) (g : GL (Fin n) ℂ),
      f (b.1 * g) = (borelWeightChar a τ b : ℂ) * f g}
  add_mem' {f₁ f₂} hf₁ hf₂ :=
    ⟨hf₁.1.add hf₂.1, fun b g ↦ by
      change f₁ (b.1 * g) + f₂ (b.1 * g) =
        (borelWeightChar a τ b : ℂ) * (f₁ g + f₂ g)
      rw [hf₁.2 b g, hf₂.2 b g, mul_add]⟩
  zero_mem' := ⟨continuous_const, fun _ _ ↦ (mul_zero _).symm⟩
  smul_mem' c {f} hf :=
    ⟨continuous_const.mul hf.1, fun b g ↦ by
      change c * f (b.1 * g) = (borelWeightChar a τ b : ℂ) * (c * f g)
      rw [hf.2 b g, mul_left_comm]⟩

theorem mem_borelPrincipalSeriesSubmodule_iff {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ} {f : GL (Fin n) ℂ → ℂ} :
    f ∈ borelPrincipalSeriesSubmodule a τ ↔
      Continuous f ∧
      ∀ (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) (g : GL (Fin n) ℂ),
        f (b.1 * g) = (borelWeightChar a τ b : ℂ) * f g := by
  rfl

/-- Right-translation linear endomorphism $(R_g f)(x) = f(x g)$ on functions
$\mathrm{GL}_n(\mathbb{C}) \to \mathbb{C}$. -/
def glRightTranslate {n : ℕ} (g : GL (Fin n) ℂ) :
    (GL (Fin n) ℂ → ℂ) →ₗ[ℂ] (GL (Fin n) ℂ → ℂ) where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem glRightTranslate_apply {n : ℕ} (g : GL (Fin n) ℂ) (f : GL (Fin n) ℂ → ℂ)
    (x : GL (Fin n) ℂ) :
    glRightTranslate g f x = f (x * g) := by
  rfl

@[simp]
theorem glRightTranslate_one {n : ℕ} :
    glRightTranslate (1 : GL (Fin n) ℂ) = LinearMap.id := by
  ext f x; simp [glRightTranslate]

theorem glRightTranslate_mul {n : ℕ} (g h : GL (Fin n) ℂ) :
    glRightTranslate (g * h) = (glRightTranslate g).comp (glRightTranslate h) := by
  ext f x; simp [glRightTranslate, mul_assoc]

/-- **Right-translation $\mathrm{GL}_n(\mathbb{C})$-invariance** of
`borelPrincipalSeriesSubmodule a τ`: if $f \in \mathrm{borelPrincipalSeriesSubmodule}\;a\;\tau$,
then $x \mapsto f(x g)$ also lies in `borelPrincipalSeriesSubmodule a τ`. -/
theorem glRightTranslate_mem_borelPrincipalSeriesSubmodule {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ}
    {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ borelPrincipalSeriesSubmodule a τ)
    (g : GL (Fin n) ℂ) :
    glRightTranslate g f ∈ borelPrincipalSeriesSubmodule a τ :=
  ⟨hf.1.comp (continuous_id.mul continuous_const), fun b x ↦ by
    change f ((b.1 * x) * g) = (borelWeightChar a τ b : ℂ) * f (x * g)
    rw [mul_assoc, hf.2 b (x * g)]⟩

/-- The canonical left $\mathbb{C}$-linear representation of $\mathrm{GL}_n(\mathbb{C})$ on
`borelPrincipalSeriesSubmodule a τ` by right translation $(g \cdot f)(x) = f(x g)$. -/
def borelPrincipalSeriesRep {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    Representation ℂ (GL (Fin n) ℂ) (borelPrincipalSeriesSubmodule a τ) where
  toFun g :=
    { toFun := fun f ↦ ⟨glRightTranslate g f.1,
        glRightTranslate_mem_borelPrincipalSeriesSubmodule f.2 g⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; exact congrArg f.1 (mul_assoc x g h).symm

@[simp]
theorem coe_borelPrincipalSeriesRep_apply {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    (g : GL (Fin n) ℂ) (f : borelPrincipalSeriesSubmodule a τ) (x : GL (Fin n) ℂ) :
    ((borelPrincipalSeriesRep a τ g f : borelPrincipalSeriesSubmodule a τ) :
      GL (Fin n) ℂ → ℂ) x = f.1 (x * g) := by
  rfl

/-- Conjugate-contragredient involution $(\mathcal{C} f)(g) = \overline{f(w_0 g^{-\mathsf{H}}
w_0^{-1})}$ mapping `borelPrincipalSeriesSubmodule a τ` into
`borelPrincipalSeriesSubmodule a ((starRingEnd ℂ).comp τ)` for any regular $C$-algebraic weight
`a`. -/
theorem conjContragredient_mem_borelPrincipalSeriesSubmodule {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    {τ : E →+* ℂ} {f : GL (Fin n) ℂ → ℂ}
    (hf : f ∈ borelPrincipalSeriesSubmodule a τ) :
    (fun g : GL (Fin n) ℂ ↦ star (f (conjContragredientGL n g))) ∈
      borelPrincipalSeriesSubmodule a ((starRingEnd ℂ).comp τ) := by
  refine ⟨continuous_star.comp (hf.1.comp (continuous_conjContragredientGL n)), fun b g ↦ ?_⟩
  dsimp only
  have hmul : conjContragredientGL n (b.1 * g) =
      (borelConjContragredientEquiv n b).1 * conjContragredientGL n g :=
    map_mul (conjContragredientGL n) b.1 g
  rw [hmul, hf.2 (borelConjContragredientEquiv n b) (conjContragredientGL n g), star_mul, mul_comm]
  congr 1
  have hbc := borelWeightChar_conjContragredient ha τ (borelConjContragredientEquiv n b)
  have hb_inv : borelConjContragredientEquiv n (borelConjContragredientEquiv n b) = b :=
    Subtype.ext (conjContragredientGL_involutive b.1)
  rw [hb_inv] at hbc
  exact (congrArg (Units.val : ℂˣ → ℂ) hbc).symm

/-! ### 5. Left Iwasawa Decomposition $B_n^+(\mathbb{C}) \cdot \mathrm{U}(n)$ and Nonzero Section -/

/-- Unitary factor $k(g) \in \mathrm{U}(n)$ in the left Gram–Schmidt / Iwasawa decomposition
$g = b^+(g) k(g)$ of $g \in \mathrm{GL}_n(\mathbb{C})$, obtained from
`TauCeti.iwasawaHomeomorph ℂ n` at $g^{-1}$. -/
def leftIwasawaUnitary {n : ℕ} (g : GL (Fin n) ℂ) : GL (Fin n) ℂ :=
  (((TauCeti.iwasawaHomeomorph ℂ n).symm g⁻¹).1 : GL (Fin n) ℂ)⁻¹

theorem leftIwasawaUnitary_mem {n : ℕ} (g : GL (Fin n) ℂ) :
    leftIwasawaUnitary g ∈ unitarySubgroup (GL (Fin n) ℂ) :=
  Subgroup.inv_mem _ ((TauCeti.iwasawaHomeomorph ℂ n).symm g⁻¹).1.2

theorem continuous_leftIwasawaUnitary (n : ℕ) :
    Continuous (leftIwasawaUnitary (n := n)) :=
  (continuous_subtype_val.comp
    (continuous_fst.comp ((TauCeti.iwasawaHomeomorph ℂ n).symm.continuous.comp continuous_inv))).inv

private lemma isUpperTriangular_and_pos_inv_leftIwasawaBorel {n : ℕ} (g : GL (Fin n) ℂ) :
    (((leftIwasawaUnitary g * g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular) ∧
      ∀ i : Fin n, 0 < ((leftIwasawaUnitary g * g⁻¹ : GL (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) i i := by
  let k₀ := ((TauCeti.iwasawaHomeomorph ℂ n).symm g⁻¹).1
  simpa only [leftIwasawaUnitary] using
    (TauCeti.iwasawaHomeomorph_symm_unitary_eq_iff g⁻¹ k₀.1 k₀.2).mp rfl

/-- Upper-triangular positive-diagonal Borel factor $b^+(g) = g \cdot k(g)^{-1} \in B_n(\mathbb{C})$
in the left Iwasawa decomposition $g = b^+(g) k(g)$. -/
def leftIwasawaBorel {n : ℕ} (g : GL (Fin n) ℂ) :
    AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ :=
  ⟨g * (leftIwasawaUnitary g)⁻¹, by
    have hinv_eq : (g * (leftIwasawaUnitary g)⁻¹)⁻¹ = leftIwasawaUnitary g * g⁻¹ := by
      rw [mul_inv_rev, inv_inv]
    have htri_inv := (isUpperTriangular_and_pos_inv_leftIwasawaBorel g).1
    have hmem_inv : (g * (leftIwasawaUnitary g)⁻¹)⁻¹ ∈
        AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ := by
      rw [hinv_eq, mem_borel_iff_isUpperTriangular]
      exact htri_inv
    simpa using (AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ).inv_mem hmem_inv⟩

@[simp]
theorem leftIwasawaBorel_mul_leftIwasawaUnitary {n : ℕ} (g : GL (Fin n) ℂ) :
    (leftIwasawaBorel g).1 * leftIwasawaUnitary g = g := by
  exact inv_mul_cancel_right g (leftIwasawaUnitary g)

theorem continuous_leftIwasawaBorel (n : ℕ) :
    Continuous (leftIwasawaBorel (n := n)) :=
  (continuous_id.mul (continuous_leftIwasawaUnitary n).inv).subtype_mk _

theorem leftIwasawaBorel_diag_pos {n : ℕ} (g : GL (Fin n) ℂ) (k : Fin n) :
    0 < (leftIwasawaBorel g).1.val k k := by
  have hinv_eq : ((leftIwasawaBorel g)⁻¹).1 = leftIwasawaUnitary g * g⁻¹ := by
    change (g * (leftIwasawaUnitary g)⁻¹)⁻¹ = _
    rw [mul_inv_rev, inv_inv]
  have hpos_inv : 0 < ((leftIwasawaBorel g)⁻¹).1.val k k := by
    rw [hinv_eq]; exact (isUpperTriangular_and_pos_inv_leftIwasawaBorel g).2 k
  obtain ⟨r, hr_pos, hr_eq⟩ := RCLike.pos_iff_exists_ofReal.mp hpos_inv
  have hmul : (leftIwasawaBorel g).1.val k k * ((leftIwasawaBorel g)⁻¹).1.val k k = 1 :=
    (borelDiagUnit k (leftIwasawaBorel g)).val_inv
  rw [← hr_eq] at hmul
  have hb_eq : (leftIwasawaBorel g).1.val k k = ((r⁻¹ : ℝ) : ℂ) := by
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    calc (leftIwasawaBorel g).1.val k k * (r : ℂ) = 1 := hmul
      _ = ((r⁻¹ * r : ℝ) : ℂ) := by rw [inv_mul_cancel₀ hr_pos.ne', Complex.ofReal_one]
      _ = ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) := Complex.ofReal_mul _ _
  rw [hb_eq]
  exact RCLike.pos_iff_exists_ofReal.mpr ⟨r⁻¹, inv_pos.mpr hr_pos, rfl⟩

@[simp]
theorem leftIwasawaUnitary_one (n : ℕ) :
    leftIwasawaUnitary (1 : GL (Fin n) ℂ) = 1 := by
  have hu1 : (1 : GL (Fin n) ℂ) ∈ unitarySubgroup (GL (Fin n) ℂ) := Subgroup.one_mem _
  have heq : (((TauCeti.iwasawaHomeomorph ℂ n).symm 1).1 : GL (Fin n) ℂ) = 1 := by
    rw [TauCeti.iwasawaHomeomorph_symm_unitary_eq_iff _ 1 hu1]
    simp only [inv_one, one_mul, Units.val_one]
    exact ⟨Matrix.blockTriangular_one, fun _ ↦ by simp⟩
  unfold leftIwasawaUnitary
  rw [inv_one, heq, inv_one]

@[simp]
theorem leftIwasawaBorel_one (n : ℕ) :
    leftIwasawaBorel (1 : GL (Fin n) ℂ) = 1 := by
  apply Subtype.ext
  change (1 : GL (Fin n) ℂ) * (leftIwasawaUnitary 1)⁻¹ = 1
  simp

private def borelCompactTorus {n : ℕ}
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ :=
  ⟨TauCeti.diagGL (fun k ↦ complexPhaseHom (borelDiagUnit k b)), by
    rw [mem_borel_iff_isUpperTriangular, TauCeti.diagGL_coe]
    intro i j hji
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hji)⟩

private lemma borelCompactTorus_mem_unitary {n : ℕ}
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    (borelCompactTorus b).1 ∈ unitarySubgroup (GL (Fin n) ℂ) := by
  rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose]
  change (TauCeti.diagGL _).val * ((TauCeti.diagGL _).val)ᴴ = 1
  rw [TauCeti.diagGL_coe, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    let u := borelDiagUnit i b
    have hnorm_ne : (‖(u : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr u.ne_zero)
    have hsr : star ((‖(u : ℂ)‖ : ℂ)) = (‖(u : ℂ)‖ : ℂ) := Complex.conj_ofReal _
    change ((u : ℂ) / (‖(u : ℂ)‖ : ℂ)) * star ((u : ℂ) / (‖(u : ℂ)‖ : ℂ)) = 1
    rw [star_div₀, hsr, div_mul_div_comm, mul_star_eq_norm_sq, ← sq,
      div_self (pow_ne_zero 2 hnorm_ne)]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma norm_borelCompactTorus_diag {n : ℕ}
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) (k : Fin n) :
    ‖(borelCompactTorus b).1.val k k‖ = 1 :=
  (isDiag_and_norm_eq_one_of_mem_borel_unitary (borelCompactTorus_mem_unitary b)).2 k

private lemma leftIwasawaUnitary_borel_mul {n : ℕ}
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) (g : GL (Fin n) ℂ) :
    leftIwasawaUnitary (b.1 * g) = (borelCompactTorus b).1 * leftIwasawaUnitary g := by
  let k' : GL (Fin n) ℂ := ((borelCompactTorus b).1 * leftIwasawaUnitary g)⁻¹
  have hk'_mem : k' ∈ unitarySubgroup (GL (Fin n) ℂ) :=
    Subgroup.inv_mem _
      (Subgroup.mul_mem _ (borelCompactTorus_mem_unitary b) (leftIwasawaUnitary_mem g))
  let p : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ :=
    b * leftIwasawaBorel g * (borelCompactTorus b)⁻¹
  have hrem_eq : k'⁻¹ * (b.1 * g)⁻¹ = (p⁻¹).1 := by
    have hg_inv : g⁻¹ = (leftIwasawaUnitary g)⁻¹ * ((leftIwasawaBorel g).1)⁻¹ := by
      conv_lhs => rw [← leftIwasawaBorel_mul_leftIwasawaUnitary g]
      exact mul_inv_rev _ _
    calc k'⁻¹ * (b.1 * g)⁻¹
        = ((borelCompactTorus b).1 * leftIwasawaUnitary g) * (g⁻¹ * b.1⁻¹) := by
            dsimp only [k']; rw [inv_inv, mul_inv_rev]
      _ = (borelCompactTorus b).1 * leftIwasawaUnitary g *
            ((leftIwasawaUnitary g)⁻¹ * ((leftIwasawaBorel g).1)⁻¹ * b.1⁻¹) := by rw [hg_inv]
      _ = (borelCompactTorus b).1 * ((leftIwasawaBorel g).1)⁻¹ * b.1⁻¹ := by
            simp only [mul_assoc, mul_inv_cancel_left]
      _ = (p⁻¹).1 := by
            dsimp only [p]
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc]
  have hp_pos : ∀ i : Fin n, 0 < (p⁻¹).1.val i i := fun i ↦ by
    have hdiag_p : p.1.val i i = (‖(borelDiagUnit i b : ℂ)‖ : ℂ) *
        (leftIwasawaBorel g).1.val i i := by
      have hm : borelDiagUnit i p =
          borelDiagUnit i b * borelDiagUnit i (leftIwasawaBorel g) *
            (borelDiagUnit i (borelCompactTorus b))⁻¹ := by
        dsimp only [p]; rw [map_mul, map_mul, map_inv]
      have hval := congrArg (Units.val : ℂˣ → ℂ) hm
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, coe_borelDiagUnit] at hval
      have htc : (borelCompactTorus b).1.val i i = b.1.val i i / (‖b.1.val i i‖ : ℂ) := by
        change (TauCeti.diagGL _).val i i = _
        rw [TauCeti.diagGL_coe, Matrix.diagonal_apply_eq]; rfl
      rw [htc, inv_div] at hval
      have hbu_ne : b.1.val i i ≠ 0 := (borelDiagUnit i b).ne_zero
      rw [coe_borelDiagUnit, hval]; field_simp [hbu_ne]
    obtain ⟨rg, hrg_pos, hrg_eq⟩ := RCLike.pos_iff_exists_ofReal.mp (leftIwasawaBorel_diag_pos g i)
    have hprod_pos : 0 < ‖(borelDiagUnit i b : ℂ)‖ * rg :=
      mul_pos (norm_pos_iff.mpr (borelDiagUnit i b).ne_zero) hrg_pos
    have hp_real : p.1.val i i = ((‖(borelDiagUnit i b : ℂ)‖ * rg : ℝ) : ℂ) := by
      rw [hdiag_p, ← hrg_eq, Complex.ofReal_mul]; rfl
    have hpinv_mul : p.1.val i i * (p⁻¹).1.val i i = 1 := (borelDiagUnit i p).val_inv
    rw [hp_real] at hpinv_mul
    have hpinv_eq : (p⁻¹).1.val i i = (((‖(borelDiagUnit i b : ℂ)‖ * rg)⁻¹ : ℝ) : ℂ) := by
      apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hprod_pos.ne')
      calc (p⁻¹).1.val i i * ((‖(borelDiagUnit i b : ℂ)‖ * rg : ℝ) : ℂ)
          = ((‖(borelDiagUnit i b : ℂ)‖ * rg : ℝ) : ℂ) * (p⁻¹).1.val i i := mul_comm _ _
        _ = 1 := hpinv_mul
        _ = (((‖(borelDiagUnit i b : ℂ)‖ * rg)⁻¹ * (‖(borelDiagUnit i b : ℂ)‖ * rg) : ℝ) : ℂ) := by
            rw [inv_mul_cancel₀ hprod_pos.ne', Complex.ofReal_one]
        _ = (((‖(borelDiagUnit i b : ℂ)‖ * rg)⁻¹ : ℝ) : ℂ) *
              ((‖(borelDiagUnit i b : ℂ)‖ * rg : ℝ) : ℂ) := Complex.ofReal_mul _ _
    rw [hpinv_eq]
    exact RCLike.pos_iff_exists_ofReal.mpr ⟨_, inv_pos.mpr hprod_pos, rfl⟩
  have hsymm_eq :
      (((TauCeti.iwasawaHomeomorph ℂ n).symm (b.1 * g)⁻¹).1 : GL (Fin n) ℂ) = k' := by
    rw [TauCeti.iwasawaHomeomorph_symm_unitary_eq_iff _ k' hk'_mem, hrem_eq]
    exact ⟨mem_borel_iff_isUpperTriangular.mp (p⁻¹).2, hp_pos⟩
  change (((TauCeti.iwasawaHomeomorph ℂ n).symm (b.1 * g)⁻¹).1 : GL (Fin n) ℂ)⁻¹ = _
  rw [hsymm_eq]
  exact inv_inv _

private lemma leftIwasawaBorel_borel_mul {n : ℕ}
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) (g : GL (Fin n) ℂ) :
    leftIwasawaBorel (b.1 * g) =
      b * leftIwasawaBorel g * (borelCompactTorus b)⁻¹ := by
  apply Subtype.ext
  change (b.1 * g) * (leftIwasawaUnitary (b.1 * g))⁻¹ =
    b.1 * (g * (leftIwasawaUnitary g)⁻¹) * ((borelCompactTorus b).1)⁻¹
  rw [leftIwasawaUnitary_borel_mul, mul_inv_rev]
  simp only [mul_assoc]

/-- Continuous harmonic monomial on $\mathbb{C}$ extending the character $u \mapsto u^m$ of
$\mathrm{U}(1)$ to all of $\mathbb{C}$ without singularities: $z^m$ for $m \ge 0$ and
$\overline{z}^{-m}$ for $m < 0$. -/
def intHarmonicMonomial (m : ℤ) (z : ℂ) : ℂ :=
  if 0 ≤ m then z ^ m.toNat else (star z) ^ (-m).toNat

theorem continuous_intHarmonicMonomial (m : ℤ) :
    Continuous (intHarmonicMonomial m) := by
  unfold intHarmonicMonomial
  split_ifs
  · exact continuous_pow m.toNat
  · exact continuous_star.pow (-m).toNat

@[simp]
theorem intHarmonicMonomial_one (m : ℤ) :
    intHarmonicMonomial m 1 = 1 := by
  unfold intHarmonicMonomial; split_ifs <;> simp

/-- Exact $\mathrm{U}(1)$-equivariance of `intHarmonicMonomial m` across all $z \in \mathbb{C}$
(including $z = 0$). -/
theorem intHarmonicMonomial_unit_mul (m : ℤ) {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) (z : ℂ) :
    intHarmonicMonomial m ((u : ℂ) * z) = ((u ^ m : ℂˣ) : ℂ) * intHarmonicMonomial m z := by
  unfold intHarmonicMonomial
  split_ifs with hm
  · have hpow_u : ((u ^ m : ℂˣ) : ℂ) = (u : ℂ) ^ m.toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg hm]
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rw [mul_pow, hpow_u]
  · have hm_neg : 0 ≤ -m := by omega
    have hm_eq : m = -((-m).toNat : ℤ) := by rw [Int.toNat_of_nonneg hm_neg, neg_neg]
    have hpow_u : ((u ^ m : ℂˣ) : ℂ) = (star (u : ℂ)) ^ (-m).toNat := by
      have hstar_u : star (u : ℂ) = ((u⁻¹ : ℂˣ) : ℂ) :=
        congrArg Units.val (unitsMap_star_eq_inv_of_norm_eq_one hu)
      conv_lhs => rw [hm_eq]
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hstar_u]
    rw [star_mul', mul_pow, hpow_u]

/-- **Canonical continuous Borel principal-series section** on $\mathrm{GL}_n(\mathbb{C})$ built
from the left Iwasawa decomposition $g = b^+(g) k(g)$:
$s_{a, \tau}(g) = \chi_{a, \tau}(b^+(g)) \prod_{k = 0}^{n - 1} \phi_{-\lambda_k}(k(g)_{k, k})$. -/
def canonicalBorelSection {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (g : GL (Fin n) ℂ) : ℂ :=
  (borelWeightChar a τ (leftIwasawaBorel g) : ℂ) *
    ∏ k : Fin n,
      intHarmonicMonomial (-harishChandraDoubledParam a τ k) ((leftIwasawaUnitary g).val k k)

theorem continuous_canonicalBorelSection {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    Continuous (canonicalBorelSection a τ) := by
  refine (Units.continuous_val.comp
    ((continuous_borelWeightChar a τ).comp (continuous_leftIwasawaBorel n))).mul ?_
  refine continuous_prod_fin fun k ↦ ?_
  exact (continuous_intHarmonicMonomial _).comp
    ((Units.continuous_val.comp (continuous_leftIwasawaUnitary n)).matrix_elem k k)

@[simp]
theorem canonicalBorelSection_one {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    canonicalBorelSection a τ 1 = 1 := by
  simp [canonicalBorelSection]

theorem canonicalBorelSection_borel_mul {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) (g : GL (Fin n) ℂ) :
    canonicalBorelSection a τ (b.1 * g) =
      (borelWeightChar a τ b : ℂ) * canonicalBorelSection a τ g := by
  dsimp only [canonicalBorelSection]
  rw [leftIwasawaBorel_borel_mul, leftIwasawaUnitary_borel_mul, map_mul, map_mul, map_inv]
  have hdiag_mul : ∀ k : Fin n,
      ((borelCompactTorus b).1 * leftIwasawaUnitary g).val k k =
        (borelDiagUnit k (borelCompactTorus b) : ℂ) * (leftIwasawaUnitary g).val k k := fun k ↦ by
    rw [coe_borelDiagUnit]
    change ((TauCeti.diagGL (fun j ↦ complexPhaseHom (borelDiagUnit j b)) : GL (Fin n) ℂ).val *
      (leftIwasawaUnitary g).val) k k =
      (TauCeti.diagGL (fun j ↦ complexPhaseHom (borelDiagUnit j b)) : GL (Fin n) ℂ).val k k *
        (leftIwasawaUnitary g).val k k
    rw [TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
  have hprod_unit :
      (∏ k : Fin n,
        intHarmonicMonomial (-harishChandraDoubledParam a τ k)
          (((borelCompactTorus b).1 * leftIwasawaUnitary g).val k k)) =
      (borelWeightChar a τ (borelCompactTorus b) : ℂ) *
        ∏ k : Fin n,
          intHarmonicMonomial (-harishChandraDoubledParam a τ k)
            ((leftIwasawaUnitary g).val k k) := by
    have hcp : ∀ f : Fin n → ℂˣ, ((∏ k : Fin n, f k : ℂˣ) : ℂ) = ∏ k : Fin n, (f k : ℂ) :=
      fun f ↦ map_prod (Units.coeHom ℂ) f Finset.univ
    rw [borelWeightChar_eq_prod_neg_harishChandraDoubledParam a τ (norm_borelCompactTorus_diag b),
      hcp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hdiag_mul k]
    exact intHarmonicMonomial_unit_mul (-harishChandraDoubledParam a τ k)
      (norm_borelCompactTorus_diag b k) ((leftIwasawaUnitary g).val k k)
  rw [hprod_unit]
  push_cast
  have htc_ne : (borelWeightChar a τ (borelCompactTorus b) : ℂ) ≠ 0 :=
    (borelWeightChar a τ (borelCompactTorus b)).ne_zero
  field_simp [htc_ne]

/-- For every rank $n$, every field $E$, every weight tuple $a$, and every complex embedding $\tau$,
`canonicalBorelSection a τ` belongs to `borelPrincipalSeriesSubmodule a τ`. -/
theorem canonicalBorelSection_mem_borelPrincipalSeriesSubmodule {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    canonicalBorelSection a τ ∈ borelPrincipalSeriesSubmodule a τ :=
  ⟨continuous_canonicalBorelSection a τ, canonicalBorelSection_borel_mul a τ⟩

theorem canonicalBorelSection_ne_zero {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    canonicalBorelSection a τ ≠ 0 := by
  intro h0
  have h1 : canonicalBorelSection a τ 1 = 0 := congrFun h0 1
  rw [canonicalBorelSection_one] at h1
  exact one_ne_zero h1

/-- **Unconditional non-vanishing of the continuous Borel principal series**: for every $n \in
\mathbb{N}$, every field $E$, every weight tuple $a$, and every $\tau : E \to+* \mathbb{C}$,
`borelPrincipalSeriesSubmodule a τ ≠ ⊥`. -/
theorem borelPrincipalSeriesSubmodule_ne_bot {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    borelPrincipalSeriesSubmodule a τ ≠ ⊥ := by
  intro hbot
  have hmem := canonicalBorelSection_mem_borelPrincipalSeriesSubmodule a τ
  rw [hbot, Submodule.mem_bot] at hmem
  exact canonicalBorelSection_ne_zero a τ hmem

/-- Restriction to the maximal compact subgroup $\mathrm{U}(n) \le \mathrm{GL}_n(\mathbb{C})$
uniquely determines every function in `borelPrincipalSeriesSubmodule a τ`. -/
theorem eq_of_mem_borelPrincipalSeriesSubmodule_of_eqOn_unitary {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ}
    {f₁ f₂ : GL (Fin n) ℂ → ℂ}
    (hf₁ : f₁ ∈ borelPrincipalSeriesSubmodule a τ)
    (hf₂ : f₂ ∈ borelPrincipalSeriesSubmodule a τ)
    (hU : ∀ k ∈ unitarySubgroup (GL (Fin n) ℂ), f₁ k = f₂ k) :
    f₁ = f₂ := by
  funext g
  calc f₁ g = f₁ ((leftIwasawaBorel g).1 * leftIwasawaUnitary g) := by
          rw [leftIwasawaBorel_mul_leftIwasawaUnitary]
    _ = (borelWeightChar a τ (leftIwasawaBorel g) : ℂ) *
          f₁ (leftIwasawaUnitary g) := hf₁.2 _ _
    _ = (borelWeightChar a τ (leftIwasawaBorel g) : ℂ) *
          f₂ (leftIwasawaUnitary g) := by rw [hU _ (leftIwasawaUnitary_mem g)]
    _ = f₂ ((leftIwasawaBorel g).1 * leftIwasawaUnitary g) := (hf₂.2 _ _).symm
    _ = f₂ g := by rw [leftIwasawaBorel_mul_leftIwasawaUnitary]

end BorelPrincipalSeries

/-! ### 6. Concrete Non-Vacuity Families and Hypothesis-Sharpness Counterexamples -/

section NonVacuityAndSharpness

/-- Explicit conjugate-self-dual staircase weight $a_\tau(k) = c (n - 1 - 2k)$ scaled by an
integer $c \in \mathbb{Z}$. -/
@[expose]
def staircaseCAlgebraicWeight (E : Type*) [Field E] (n : ℕ) (c : ℤ) :
    (E →+* ℂ) → Fin n → ℤ :=
  fun _ k ↦ c * ((n : ℤ) - 1 - 2 * (k.1 : ℤ))

/-- For every field $E$, every rank $n \in \mathbb{N}$, and every integer $c \ge 0$,
`staircaseCAlgebraicWeight E n c` satisfies `IsRegularCAlgebraicWeight` with
doubled Harish-Chandra parameter $(2c + 1)(n - 1 - 2k)$. -/
theorem isRegularCAlgebraicWeight_staircase (E : Type*) [Field E] (n : ℕ) {c : ℤ}
    (hc : 0 ≤ c) :
    IsRegularCAlgebraicWeight (staircaseCAlgebraicWeight E n c) ∧
      ∀ (τ : E →+* ℂ) (k : Fin n),
        harishChandraDoubledParam (staircaseCAlgebraicWeight E n c) τ k =
          (2 * c + 1) * ((n : ℤ) - 1 - 2 * (k.1 : ℤ)) := by
  rw [isRegularCAlgebraicWeight_iff]
  refine ⟨⟨fun _ i j hij ↦ ?_, fun _ k ↦ ?_⟩, fun _ k ↦ ?_⟩
  · have hij' : (i.1 : ℤ) ≤ (j.1 : ℤ) := by exact_mod_cast hij
    dsimp only [staircaseCAlgebraicWeight]
    nlinarith
  · have hk_lt : k.1 < n := k.2
    have hrev : ((Fin.rev k).1 : ℤ) = (n : ℤ) - 1 - (k.1 : ℤ) := by
      rw [Fin.val_rev]
      omega
    dsimp only [staircaseCAlgebraicWeight]
    rw [hrev]
    ring
  · dsimp only [harishChandraDoubledParam, staircaseCAlgebraicWeight]
    ring

/-- **Sharpness of `Antitone` under conjugate-self-dual symmetry**: at rank $n = 3$, the weight
$a_\tau = (-1, 0, 1)$ satisfies exact conjugate-self-dual symmetry
$a_{\bar{\tau}}(\mathrm{rev}(k)) + a_\tau(k) = 0$ at every embedding $\tau$, yet fails `Antitone`
and collapses all three doubled Harish-Chandra parameters to $0$. -/
theorem exists_conjSymm_not_antitone_harishChandra_collision (E : Type*) [Field E] :
    ∃ a : (E →+* ℂ) → Fin 3 → ℤ,
      (∀ (τ : E →+* ℂ) (k : Fin 3),
        a ((starRingEnd ℂ).comp τ) (Fin.rev k) + a τ k = 0) ∧
      (∀ (τ : E →+* ℂ) (k : Fin 3), harishChandraDoubledParam a τ k = 0) ∧
      ∀ τ : E →+* ℂ, ¬ Function.Injective (harishChandraDoubledParam a τ) := by
  refine ⟨fun _ k ↦ (k.1 : ℤ) - 1, fun _ k ↦ ?_, fun _ k ↦ ?_, fun τ hinj ↦ ?_⟩
  · fin_cases k <;> norm_num [Fin.rev]
  · fin_cases k <;> norm_num [harishChandraDoubledParam]
  · have h01 : (0 : Fin 3) = 1 := hinj (by norm_num [harishChandraDoubledParam])
    exact Fin.zero_ne_one h01

/-- **Sharpness of conjugate-self-dual symmetry in `borelWeightChar_conjContragredient`**: over
every number field $E$, the constant weight $a_\tau(0) = 1$ at rank $n = 1$ is `Antitone` at every
embedding $\tau$, yet there exists $b \in B_1(\mathbb{C}) \cap \mathrm{U}(1)$ at which
`borelWeightChar a ((starRingEnd ℂ).comp τ) (borelConjContragredientEquiv 1 b)` disagrees with
`Units.map (starRingEnd ℂ).toMonoidHom (borelWeightChar a τ b)`. -/
theorem exists_antitone_borelWeightChar_conjContragredient_ne
    (E : Type*) [Field E] [NumberField E] :
    ∃ (a : (E →+* ℂ) → Fin 1 → ℤ) (τ : E →+* ℂ)
      (b : AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ ℂ),
      (∀ σ : E →+* ℂ, Antitone (a σ)) ∧
      ‖b.1.val 0 0‖ = 1 ∧
      borelWeightChar a ((starRingEnd ℂ).comp τ)
          (borelConjContragredientEquiv 1 b) ≠
        Units.map (starRingEnd ℂ).toMonoidHom (borelWeightChar a τ b) := by
  let w₀ : InfinitePlace E := Classical.arbitrary (InfinitePlace E)
  let u₀ : ℂ := (3 : ℂ) / 5 + ((4 : ℂ) / 5) * Complex.I
  have hu₀_star : star u₀ = (3 : ℂ) / 5 - ((4 : ℂ) / 5) * Complex.I := by
    change (starRingEnd ℂ) u₀ = _
    simp only [u₀, map_add, map_div₀, map_ofNat, map_mul, Complex.conj_I]
    ring
  have hu₀_mul : u₀ * star u₀ = 1 := by
    rw [hu₀_star]; dsimp only [u₀]; ring_nf; rw [Complex.I_sq]; norm_num
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hu₀_mul; exact zero_ne_one hu₀_mul
  let u : ℂˣ := ⟨u₀, star u₀, hu₀_mul, mul_comm u₀ (star u₀) ▸ hu₀_mul⟩
  let b : AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ ℂ :=
    ⟨TauCeti.diagGL (fun _ : Fin 1 ↦ u), by rw [borel_one_eq_top]; trivial⟩
  have hb00 : b.1.val 0 0 = u₀ := by
    change (TauCeti.diagGL (fun _ : Fin 1 ↦ u)).val 0 0 = u₀
    rw [TauCeti.diagGL_coe, Matrix.diagonal_apply_eq]
  have hnorm : ‖b.1.val 0 0‖ = 1 := by
    rw [hb00]
    have hsq : ((‖u₀‖ : ℂ) ^ 2) = 1 := (mul_star_eq_norm_sq u₀).symm.trans hu₀_mul
    have hsq_r : ‖u₀‖ ^ 2 = 1 := by exact_mod_cast hsq
    nlinarith [norm_nonneg u₀]
  refine ⟨fun _ _ ↦ 1, w₀.embedding, b, fun _ ↦ antitone_const, hnorm, fun heq ↦ ?_⟩
  have hval := congrArg (Units.val : ℂˣ → ℂ) heq
  change (borelWeightChar (fun _ _ ↦ (1 : ℤ))
      ((starRingEnd ℂ).comp w₀.embedding) (borelConjContragredientEquiv 1 b) : ℂ) =
    star (borelWeightChar (fun _ _ ↦ (1 : ℤ)) w₀.embedding b : ℂ) at hval
  rw [borelWeightChar_one_apply, borelWeightChar_one_apply] at hval
  have hb_inv00 : (b.1⁻¹).val 0 0 = star u₀ := by
    have h1 := congrFun (congrFun (Units.mul_inv (TauCeti.diagGL (fun _ : Fin 1 ↦ u))) 0) 0
    rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq, TauCeti.diagGL_coe, Matrix.diagonal_apply_eq] at h1
    exact mul_left_cancel₀ hu₀_ne (h1.trans hu₀_mul.symm)
  have hbc00 : (borelConjContragredientEquiv 1 b).1.val 0 0 = u₀ := by
    change (conjContragredientGL 1 b.1).val 0 0 = u₀
    rw [conjContragredientGL_val_apply, show Fin.rev (0 : Fin 1) = 0 from rfl, hb_inv00, star_star]
  rw [hbc00, hb00] at hval
  have hcalc : (u₀ / star u₀) ^ (-1 : ℤ) = -(7 : ℂ) / 25 - ((24 : ℂ) / 25) * Complex.I := by
    have hinv_u : u₀⁻¹ = star u₀ := (mul_eq_one_iff_inv_eq₀ hu₀_ne).mp hu₀_mul
    rw [zpow_neg_one, inv_div, div_eq_mul_inv, hinv_u, hu₀_star]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hcalc] at hval
  have him := congrArg Complex.im hval
  simp [Complex.sub_im, Complex.neg_im, Complex.div_ofNat_im, Complex.mul_im, Complex.I_re,
    Complex.I_im] at him
  linarith

end NonVacuityAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
