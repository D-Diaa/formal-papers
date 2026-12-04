/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanWeightLift
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Compact Unitary Weyl Torus Character, Highest-Weight Uniqueness, and Euler–Poincaré Cutout

For a compact unitary group $\mathrm{U}(n) = \mathrm{U}(I_n) \le \mathrm{GL}_n(\mathbb{C})$, the
diagonal circle torus $T_c = (S^1)^n$ forms the exact intersection of $\mathrm{U}(n)$ with the
upper-triangular Borel subgroup $B_n(\mathbb{C})$. Restricting a finite-dimensional algebraic
representation $\rho_{\mathrm{alg}} : \mathrm{GL}_n(\mathbb{C}) \to \mathrm{GL}_d(\mathbb{C})$ with
a nonzero Borel highest-weight vector $v_{\mathrm{hw}}$ of character
$b \mapsto \prod_{k = 0}^{n - 1} b_{k, k}^{-a_\tau(n - 1 - k)}$ to $T_c$ exhibits $v_{\mathrm{hw}}$
as a $T_c$-eigenvector and uniquely pins down the integer weight tuple $a_\tau$.

On the angle cube $[0, 2\pi]^n$, Weyl's alternating numerator $A_\mu(\theta)$ factors at the Weyl
half-sum shift $\rho_k = n - 1 - k$ as the Vandermonde product
$\Delta(\theta) = \prod_{i < j} (e^{i \theta_i} - e^{i \theta_j})$, satisfies exact Schur–Fourier
orthogonality on strictly decreasing integer tuples, and equips the continuous Laurent Schur Weyl
character $\chi_d(\theta)$ with $L^2$-orthonormality under the normalized Weyl integration density
$\|\Delta(\theta)\|^2 / (n!\,(2\pi)^n)$. Pairing against the conjugate character
$\overline{\chi_{d_0}(\theta)}$ realizes Labesse's archimedean Euler–Poincaré pseudocoefficient
trace projection isolating the multiplicity of a single regular cohomological weight.

## Main definitions

- `compactUnitaryTorus`, `compactTorusToBorel`, `compactTorusChar`: diagonal torus embedding
  $(S^1)^n \to \mathrm{U}(I_n)$, its lift to $B_n(\mathbb{C})$, and the integer torus character
  group homomorphism $(S^1)^n \to \mathbb{C}^\times$.
- `compactWeylShift`, `compactWeylNumerator`: Weyl staircase shift $\rho_k = n - 1 - k$ and Weyl
  alternating exponential sum $A_\mu(\theta)$ on $(\mathrm{Fin}\,n \to \mathbb{R})$.
- `compactTorusWeylCharacter`, `compactWeylCharacter`, `compactWeylMeasureWeight`,
  `eulerPoincareTorusPseudocoeff`: continuous Laurent Schur Weyl character on $(S^1)^n$ and
  $\mathbb{R}^n$, normalized Weyl measure density $\|\Delta(\theta)\|^2 / (n!\,(2\pi)^n)$, and
  Labesse's central torus pseudocoefficient.

## Main results

- Compact torus embedding and Borel intersection: `compactUnitaryTorus_mem_borel`,
  `mem_borel_iff_mem_range_compactUnitaryTorus`.
- Highest-weight eigencharacter and integer weight uniqueness:
  `eq_of_forall_circle_prod_zpow_eq`, `compactUnitaryTorus_mulVec_of_borel_highestWeight`,
  `weight_eq_of_compactUnitaryTorus_eigenvector`, `weight_eq_of_borel_highestWeight`.
- Regular shifted weights, Vandermonde denominator, and Fourier orthogonality:
  `strictAnti_weight_add_compactWeylShift`,
  `compactWeylNumerator_compactWeylShift_eq_vandermondeProd`,
  `integral_torusCube_compactWeylNumerator_mul_star`.
- Division-free Weyl character formula, Schur orthonormality, and Euler–Poincaré trace cutout:
  `compactWeylCharacter_mul_denom`, `compactWeylCharacter_eq_div_of_denom_ne_zero`,
  `integral_compactWeylCharacter_orthonormal`,
  `integral_weight_compactWeylCharacter_orthonormal`,
  `integral_eulerPoincare_isotypic_cutout`.

## References

- L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*, in
  *Automorphic Forms, Shimura Varieties, and $L$-functions*, Vol. I (Ann Arbor, MI, 1988),
  Perspectives in Mathematics **10**, Academic Press (1990), §3, 77–159.
- J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, Société
  Mathématique de France (1999), §3.3.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, Société Mathématique de France (2011), §4.3.
- H. Weyl, *The Classical Groups: Their Invariants and Representations*, Princeton University Press
  (1939), ISBN 978-0-691-05756-9, Ch. VII.

## Tags

compact unitary group, Weyl character formula, highest weight uniqueness, Vandermonde determinant,
Schur orthogonality, Euler-Poincare pseudocoefficient
-/

public noncomputable section

open Complex MeasureTheory
open scoped BigOperators ComplexConjugate Matrix MatrixGroups Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Compact Unitary Torus Embedding and Upper-Triangular Borel Intersection -/

section CompactUnitaryTorus

private lemma continuous_finset_sum_aux {X A : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] {ι : Type*} (s : Finset ι)
    {f : ι → X → A} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a t hat ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_aux {X M : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] {ι : Type*} (s : Finset ι)
    {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a t hat ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
      funext fun x ↦ Finset.prod_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht_mem : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ht_sum : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
      clear ha hf ih hat
      induction t using Finset.induction_on with
      | empty => simp
      | insert b u hbu ihu =>
        have heq : (fun x ↦ ∑ i ∈ insert b u, f i x) = fun x ↦ f b x + ∑ i ∈ u, f i x :=
          funext fun x ↦ Finset.sum_insert hbu
        rw [heq]
        exact (ht_mem b (Finset.mem_insert_self b u)).add
          (ihu fun i hi ↦ ht_mem i (Finset.mem_insert_of_mem hi))
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert hat
    rw [heq, MeasureTheory.integral_add ha ht_sum, ih ht_mem, Finset.sum_insert hat]

private lemma circle_coe_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  have hz : ‖(z : ℂ)‖ = 1 := norm_eq_of_mem_sphere z
  change (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma coe_circleToUnits (z : Circle) : ((Circle.toUnits z : ℂˣ) : ℂ) = (z : ℂ) := rfl

private lemma coe_inv_circleToUnits (z : Circle) :
    (((Circle.toUnits z)⁻¹ : ℂˣ) : ℂ) = star (z : ℂ) :=
  mul_left_cancel₀ (Circle.toUnits z).ne_zero
    ((Units.mul_inv (Circle.toUnits z)).trans (circle_coe_mul_star z).symm)

/-- Diagonal compact torus embedding $(S^1)^n \to \mathrm{U}(I_n)$ sending a circle tuple
$z : \mathrm{Fin}\,n \to \mathrm{Circle}$ to the unitary diagonal matrix $\mathrm{diag}(z_0, \dots,
z_{n - 1}) \in \mathrm{U}(1)$ (`z_k * star z_k = 1`). -/
def compactUnitaryTorus (n : ℕ) :
    (Fin n → Circle) →* UnitarySimilitude.U (1 : Matrix (Fin n) (Fin n) ℂ) where
  toFun z := ⟨TauCeti.diagGL (fun k ↦ Circle.toUnits (z k)), by
    rw [UnitarySimilitude.mem_U_iff, Matrix.mul_one, TauCeti.diagGL_coe,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, coe_circleToUnits]
      exact circle_coe_mul_star (z i)
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]⟩
  map_one' := Subtype.ext <| by
    change TauCeti.diagGL (fun k : Fin n ↦ Circle.toUnits ((1 : Fin n → Circle) k)) = 1
    have h1 : (fun k : Fin n ↦ Circle.toUnits ((1 : Fin n → Circle) k)) = 1 :=
      funext fun _ ↦ map_one Circle.toUnits
    rw [h1, map_one]
  map_mul' z₁ z₂ := Subtype.ext <| by
    change TauCeti.diagGL (fun k : Fin n ↦ Circle.toUnits ((z₁ * z₂) k)) =
      TauCeti.diagGL (fun k ↦ Circle.toUnits (z₁ k)) *
        TauCeti.diagGL (fun k ↦ Circle.toUnits (z₂ k))
    have hm : (fun k : Fin n ↦ Circle.toUnits ((z₁ * z₂) k)) =
        (fun k ↦ Circle.toUnits (z₁ k)) * (fun k ↦ Circle.toUnits (z₂ k)) :=
      funext fun k ↦ map_mul Circle.toUnits (z₁ k) (z₂ k)
    rw [hm, map_mul]

@[simp]
theorem compactUnitaryTorus_val (n : ℕ) (z : Fin n → Circle) :
    (compactUnitaryTorus n z).1.val = Matrix.diagonal (fun k ↦ (z k : ℂ)) := by
  change (TauCeti.diagGL (fun k ↦ Circle.toUnits (z k))).val = _
  rw [TauCeti.diagGL_coe]; rfl

theorem compactUnitaryTorus_inv_val (n : ℕ) (z : Fin n → Circle) :
    ((compactUnitaryTorus n z).1⁻¹).val = Matrix.diagonal (fun k ↦ star (z k : ℂ)) := by
  change ((TauCeti.diagGL (fun k ↦ Circle.toUnits (z k)))⁻¹).val = _
  rw [← map_inv, TauCeti.diagGL_coe]
  exact congrArg Matrix.diagonal (funext fun k ↦ coe_inv_circleToUnits (z k))

/-- Injectivity of the diagonal compact torus embedding `compactUnitaryTorus n`. -/
theorem injective_compactUnitaryTorus (n : ℕ) :
    Function.Injective (compactUnitaryTorus n) := fun z₁ z₂ h ↦
  funext fun k ↦ Subtype.ext <| by
    simpa [compactUnitaryTorus_val] using congrFun (congrFun (congrArg (fun u ↦ u.1.val) h) k) k

/-- Continuity of the diagonal compact torus embedding `compactUnitaryTorus n`. -/
theorem continuous_compactUnitaryTorus (n : ℕ) :
    Continuous (compactUnitaryTorus n) := by
  refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
  · change Continuous (fun z : Fin n → Circle ↦ (compactUnitaryTorus n z).1.val)
    simp_rw [compactUnitaryTorus_val]
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp_rw [Matrix.diagonal_apply_eq]
      exact continuous_subtype_val.comp (continuous_apply i)
    · simp_rw [Matrix.diagonal_apply_ne _ hij]; exact continuous_const
  · change Continuous (fun z : Fin n → Circle ↦ ((compactUnitaryTorus n z).1⁻¹).val)
    simp_rw [compactUnitaryTorus_inv_val]
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp_rw [Matrix.diagonal_apply_eq]
      exact continuous_star.comp (continuous_subtype_val.comp (continuous_apply i))
    · simp_rw [Matrix.diagonal_apply_ne _ hij]; exact continuous_const

/-- Every image of `compactUnitaryTorus n` lies in `unitarySubgroup (GL (Fin n) ℂ)`. -/
theorem compactUnitaryTorus_mem_unitarySubgroup (n : ℕ) (z : Fin n → Circle) :
    (compactUnitaryTorus n z).1 ∈ unitarySubgroup (GL (Fin n) ℂ) := by
  rw [← UnitarySimilitude.U_one_eq_unitarySubgroup]; exact (compactUnitaryTorus n z).2

/-- Every diagonal unitary matrix `(compactUnitaryTorus n z).1` lies inside the upper-triangular
Borel subgroup `AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ`. -/
theorem compactUnitaryTorus_mem_borel (n : ℕ) (z : Fin n → Circle) :
    (compactUnitaryTorus n z).1 ∈ AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ := by
  rw [mem_borel_iff_isUpperTriangular, compactUnitaryTorus_val]
  exact fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij.ne'

/-- Group homomorphism lifting `compactUnitaryTorus n` into the upper-triangular Borel subgroup
`AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ`. -/
def compactTorusToBorel (n : ℕ) :
    (Fin n → Circle) →* AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ where
  toFun z := ⟨(compactUnitaryTorus n z).1, compactUnitaryTorus_mem_borel n z⟩
  map_one' := Subtype.ext <| by change (compactUnitaryTorus n 1).1 = 1; rw [map_one]; rfl
  map_mul' z₁ z₂ := Subtype.ext <| by
    change (compactUnitaryTorus n (z₁ * z₂)).1 =
      (compactUnitaryTorus n z₁).1 * (compactUnitaryTorus n z₂).1
    rw [map_mul]; rfl

@[simp]
theorem coe_compactTorusToBorel (n : ℕ) (z : Fin n → Circle) :
    (compactTorusToBorel n z).1 = (compactUnitaryTorus n z).1 := by rfl

@[simp]
theorem borelDiagUnit_compactTorusToBorel {n : ℕ} (k : Fin n) (z : Fin n → Circle) :
    borelDiagUnit k (compactTorusToBorel n z) = Circle.toUnits (z k) := by
  apply Units.ext
  rw [coe_borelDiagUnit, coe_compactTorusToBorel, compactUnitaryTorus_val,
    Matrix.diagonal_apply_eq]; rfl

/-- Exact characterization of $B_n(\mathbb{C}) \cap \mathrm{U}(I_n)$: an element of
`UnitarySimilitude.U (1 : Matrix (Fin n) (Fin n) ℂ)` lies in
`AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ` if and only if it belongs to the range of
`compactUnitaryTorus n`. -/
theorem mem_borel_iff_mem_range_compactUnitaryTorus {n : ℕ}
    (u : UnitarySimilitude.U (1 : Matrix (Fin n) (Fin n) ℂ)) :
    u.1 ∈ AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ ↔
      u ∈ Set.range (compactUnitaryTorus n) := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · let b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ := ⟨u.1, hu⟩
    have hunit : b.1 ∈ unitarySubgroup (GL (Fin n) ℂ) := by
      rw [← UnitarySimilitude.U_one_eq_unitarySubgroup]; exact u.2
    obtain ⟨hdiag, hnorm⟩ := isDiag_and_norm_eq_one_of_mem_borel_unitary hunit
    obtain ⟨z, hz⟩ : ∃ z : Fin n → Circle, ∀ k : Fin n, (z k : ℂ) = u.1.val k k :=
      ⟨fun k ↦ ⟨u.1.val k k, mem_sphere_zero_iff_norm.mpr (hnorm k)⟩, fun _ ↦ rfl⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext; apply Units.ext
    rw [compactUnitaryTorus_val]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, hz]
    · rw [Matrix.diagonal_apply_ne _ hij]; exact (hdiag i j hij).symm
  · rintro ⟨z, rfl⟩; exact compactUnitaryTorus_mem_borel n z

/-- Evaluating `borelWeightChar a τ` along `compactTorusToBorel n` produces the
product of circle powers with exponents `-harishChandraDoubledParam a τ k`. -/
theorem borelWeightChar_compactTorusToBorel {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (z : Fin n → Circle) :
    borelWeightChar a τ (compactTorusToBorel n z) =
      ∏ k : Fin n, Circle.toUnits (z k) ^ (-harishChandraDoubledParam a τ k) := by
  have hb : (compactTorusToBorel n z).1 ∈ unitarySubgroup (GL (Fin n) ℂ) := by
    rw [coe_compactTorusToBorel]; exact compactUnitaryTorus_mem_unitarySubgroup n z
  rw [borelWeightChar_of_mem_unitarySubgroup a τ hb]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [borelDiagUnit_compactTorusToBorel]

end CompactUnitaryTorus

/-! ### 2. Highest-Weight Torus Eigencharacter and Integer Weight Uniqueness -/

section HighestWeightUniqueness

/-- Multiplicative character $(S^1)^n \to \mathbb{C}^\times$ attached to an integer tuple
$m : \mathrm{Fin}\,n \to \mathbb{Z}$, sending $z$ to $\prod_{k = 0}^{n - 1} z_k^{m_k}$. -/
def compactTorusChar {n : ℕ} (m : Fin n → ℤ) : (Fin n → Circle) →* ℂˣ where
  toFun z := ∏ k : Fin n, Circle.toUnits (z k) ^ m k
  map_one' := by simp
  map_mul' z₁ z₂ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [Pi.mul_apply, map_mul, mul_zpow]

@[simp]
theorem coe_compactTorusChar {n : ℕ} (m : Fin n → ℤ) (z : Fin n → Circle) :
    (compactTorusChar m z : ℂ) = ∏ k : Fin n, (z k : ℂ) ^ m k := by
  change ((∏ k : Fin n, Circle.toUnits (z k) ^ m k : ℂˣ) : ℂ) = _; push_cast; rfl

/-- **Uniqueness of integer torus characters on $(S^1)^n$**: if two integer exponent tuples
$m_1, m_2 : \mathrm{Fin}\,n \to \mathbb{Z}$ define equal functions
$z \mapsto \prod_{k = 0}^{n - 1} z_k^{m_k}$ on `(Fin n → Circle)`, then $m_1 = m_2$. -/
theorem eq_of_forall_circle_prod_zpow_eq {n : ℕ} {m₁ m₂ : Fin n → ℤ}
    (h : ∀ z : Fin n → Circle,
      (∏ k : Fin n, (z k : ℂ) ^ m₁ k) = ∏ k : Fin n, (z k : ℂ) ^ m₂ k) :
    m₁ = m₂ := by
  funext j
  by_contra hne
  set Δ : ℤ := m₁ j - m₂ j
  have hΔr : (Δ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
  let θ : ℝ := Real.pi / (2 * (Δ : ℝ))
  let z : Fin n → Circle := Function.update 1 j (Circle.exp θ)
  have hz_eval : ∀ m : Fin n → ℤ,
      (∏ k : Fin n, (z k : ℂ) ^ m k) = (Circle.exp θ : ℂ) ^ m j := fun m ↦ by
    rw [Finset.prod_eq_single j]
    · simp [z]
    · exact fun k _ hkj ↦ by simp [z, Function.update_of_ne hkj]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hj_eq : (Circle.exp θ : ℂ) ^ m₁ j = (Circle.exp θ : ℂ) ^ m₂ j := by
    simpa only [hz_eval] using h z
  have hbase_ne : (Circle.exp θ : ℂ) ≠ 0 := (Circle.toUnits (Circle.exp θ)).ne_zero
  have hzpow_one : (Circle.exp θ : ℂ) ^ Δ = 1 := by
    dsimp only [Δ]; rw [zpow_sub₀ hbase_ne, hj_eq, div_self (zpow_ne_zero _ hbase_ne)]
  have hexp_eq : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Circle.coe_exp, ← Complex.exp_int_mul] at hzpow_one
    have hreal : (Δ : ℝ) * θ = Real.pi / 2 := by dsimp only [θ]; field_simp [hΔr]
    have harg : (Δ : ℂ) * ((θ : ℂ) * Complex.I) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      rw [← hreal]; push_cast; ring
    rwa [harg] at hzpow_one
  have hre := congrArg Complex.re hexp_eq
  rw [Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] at hre
  have hcos : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsin : (Complex.sin ((Real.pi / 2 : ℝ) : ℂ)).im = 0 := by
    rw [← Complex.ofReal_sin, Complex.ofReal_im]
  rw [hcos, hsin] at hre; norm_num at hre

/-- Injectivity of the character parameterization `m ↦ compactTorusChar m`. -/
theorem injective_compactTorusChar (n : ℕ) :
    Function.Injective (compactTorusChar (n := n)) := fun _ _ h ↦
  eq_of_forall_circle_prod_zpow_eq fun z ↦ by
    simpa only [coe_compactTorusChar] using congrArg (fun χ : (Fin n → Circle) →* ℂˣ ↦ (χ z : ℂ)) h

/-- **Vandermonde uniqueness of linear combinations on distinct circle nodes**: if $N$ pairwise
distinct elements $\zeta_0, \dots, \zeta_{N - 1} \in S^1$ satisfy
$\sum_{r = 0}^{N - 1} c_r \zeta_k^r = 0$ for every $k$, then $c = 0$. -/
theorem eq_zero_of_vandermonde_circle_sum_eq_zero {N : ℕ} {ζ : Fin N → Circle}
    (hζ : Function.Injective ζ) {c : Fin N → ℂ}
    (hc : ∀ k : Fin N, (∑ r : Fin N, c r * (ζ k : ℂ) ^ (r.1 : ℕ)) = 0) :
    c = 0 := by
  have hζc : Function.Injective (fun k : Fin N ↦ (ζ k : ℂ)) := fun _ _ hij ↦ hζ (Subtype.ext hij)
  let V : Matrix (Fin N) (Fin N) ℂ := Matrix.vandermonde (fun k : Fin N ↦ (ζ k : ℂ))
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hζc.ne (Finset.mem_Ioi.mp hj).ne')
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun k ↦ ?_)
  simpa only [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm (c _),
    Pi.zero_apply] using hc k

/-- Any finite-dimensional complex vector space `Fin d → ℂ` possessing a nonzero vector `v ≠ 0` has
positive dimension `1 ≤ d`. -/
theorem one_le_dim_of_ne_zero {d : ℕ} {v : Fin d → ℂ} (hv : v ≠ 0) : 1 ≤ d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0; exact hv (funext fun i ↦ Fin.elim0 i)

/-- **Compact unitary torus eigencharacter of a Borel highest-weight vector**: for any
homomorphism $\rho_{\mathrm{alg}} : \mathrm{GL}_n(\mathbb{C}) \to \mathrm{GL}_d(\mathbb{C})$ and
vector $v_{\mathrm{hw}} : \mathrm{Fin}\,d \to \mathbb{C}$ transforming under
`AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ` by the highest-weight character
$\prod_{k = 0}^{n - 1} b_{k, k}^{-a_\tau(n - 1 - k)}$, restricting to `compactUnitaryTorus n z`
acts on $v_{\mathrm{hw}}$ by the eigenvalue $\prod_{k = 0}^{n - 1} z_k^{-a_\tau(n - 1 - k)}$. -/
theorem compactUnitaryTorus_mulVec_of_borel_highestWeight {E : Type*} [Field E] {n d : ℕ}
    (ρ_alg : GL (Fin n) ℂ →* GL (Fin d) ℂ)
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    (v_hw : Fin d → ℂ)
    (h_hw : ∀ b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ,
      (ρ_alg b.1).val.mulVec v_hw =
        ((∏ k : Fin n, borelDiagUnit k b ^ (-a τ (Fin.rev k)) : ℂˣ) : ℂ) • v_hw)
    (z : Fin n → Circle) :
    (ρ_alg (compactUnitaryTorus n z).1).val.mulVec v_hw =
      (∏ k : Fin n, (z k : ℂ) ^ (-a τ (Fin.rev k))) • v_hw := by
  have hb := h_hw (compactTorusToBorel n z)
  rw [coe_compactTorusToBorel] at hb
  rw [hb]; congr 1; push_cast
  exact Finset.prod_congr rfl fun k _ ↦ by rw [borelDiagUnit_compactTorusToBorel, coe_circleToUnits]

/-- Nonzero Borel highest-weight vectors force `1 ≤ d` and exhibit `v_hw` as a joint eigenvector of
`ρ_alg (compactUnitaryTorus n z).1` for all `z : Fin n → Circle`. -/
theorem one_le_dim_and_compactUnitaryTorus_eigenvector {E : Type*} [Field E] {n d : ℕ}
    (ρ_alg : GL (Fin n) ℂ →* GL (Fin d) ℂ)
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    {v_hw : Fin d → ℂ} (hv : v_hw ≠ 0)
    (h_hw : ∀ b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ,
      (ρ_alg b.1).val.mulVec v_hw =
        ((∏ k : Fin n, borelDiagUnit k b ^ (-a τ (Fin.rev k)) : ℂˣ) : ℂ) • v_hw) :
    1 ≤ d ∧ ∀ z : Fin n → Circle,
      (ρ_alg (compactUnitaryTorus n z).1).val.mulVec v_hw =
        (∏ k : Fin n, (z k : ℂ) ^ (-a τ (Fin.rev k))) • v_hw :=
  ⟨one_le_dim_of_ne_zero hv, compactUnitaryTorus_mulVec_of_borel_highestWeight ρ_alg a τ v_hw h_hw⟩

/-- **Uniqueness of the integer weight tuple from compact unitary torus action**: if a nonzero
vector `v_hw ≠ 0` is simultaneously a `compactUnitaryTorus n`-eigenvector of character
$\prod_k z_k^{-a_{1, \tau}(\mathrm{rev}\,k)}$ and $\prod_k z_k^{-a_{2, \tau}(\mathrm{rev}\,k)}$,
then `a₁ τ = a₂ τ`. -/
theorem weight_eq_of_compactUnitaryTorus_eigenvector {E : Type*} [Field E] {n d : ℕ}
    (ρ_alg : GL (Fin n) ℂ →* GL (Fin d) ℂ)
    {a₁ a₂ : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ}
    {v_hw : Fin d → ℂ} (hv : v_hw ≠ 0)
    (h₁ : ∀ z : Fin n → Circle,
      (ρ_alg (compactUnitaryTorus n z).1).val.mulVec v_hw =
        (∏ k : Fin n, (z k : ℂ) ^ (-a₁ τ (Fin.rev k))) • v_hw)
    (h₂ : ∀ z : Fin n → Circle,
      (ρ_alg (compactUnitaryTorus n z).1).val.mulVec v_hw =
        (∏ k : Fin n, (z k : ℂ) ^ (-a₂ τ (Fin.rev k))) • v_hw) :
    a₁ τ = a₂ τ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, v_hw i₀ ≠ 0 := Function.ne_iff.mp hv
  have hchar : ∀ z : Fin n → Circle,
      (∏ k : Fin n, (z k : ℂ) ^ (-a₁ τ (Fin.rev k))) =
        ∏ k : Fin n, (z k : ℂ) ^ (-a₂ τ (Fin.rev k)) := fun z ↦ by
    have hi := congrFun ((h₁ z).symm.trans (h₂ z)) i₀
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_right_cancel₀ hi₀ hi
  have hneg := eq_of_forall_circle_prod_zpow_eq hchar
  exact funext fun k ↦ by simpa only [Fin.rev_rev, neg_inj] using congrFun hneg (Fin.rev k)

/-- **Uniqueness of the Borel highest-weight parameter**: if a nonzero highest-weight vector
`v_hw ≠ 0` transforms under `AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ` according to both
`a₁ τ` and `a₂ τ`, then `a₁ τ = a₂ τ`. -/
theorem weight_eq_of_borel_highestWeight {E : Type*} [Field E] {n d : ℕ}
    (ρ_alg : GL (Fin n) ℂ →* GL (Fin d) ℂ)
    {a₁ a₂ : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ}
    {v_hw : Fin d → ℂ} (hv : v_hw ≠ 0)
    (h₁ : ∀ b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ,
      (ρ_alg b.1).val.mulVec v_hw =
        ((∏ k : Fin n, borelDiagUnit k b ^ (-a₁ τ (Fin.rev k)) : ℂˣ) : ℂ) • v_hw)
    (h₂ : ∀ b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ,
      (ρ_alg b.1).val.mulVec v_hw =
        ((∏ k : Fin n, borelDiagUnit k b ^ (-a₂ τ (Fin.rev k)) : ℂˣ) : ℂ) • v_hw) :
    a₁ τ = a₂ τ :=
  weight_eq_of_compactUnitaryTorus_eigenvector ρ_alg hv
    (compactUnitaryTorus_mulVec_of_borel_highestWeight ρ_alg a₁ τ v_hw h₁)
    (compactUnitaryTorus_mulVec_of_borel_highestWeight ρ_alg a₂ τ v_hw h₂)

end HighestWeightUniqueness

/-! ### 3. Weyl Half-Sum Shift, Alternating Numerator, and Vandermonde Factorization -/

section WeylNumeratorAndVandermonde

/-- Integral Weyl staircase shift $\rho_k = n - 1 - k \in \mathbb{Z}$ for $\mathrm{U}(n)$
(Clozel 1990, §3; Weyl 1939, Ch. VII). -/
@[expose]
def compactWeylShift (n : ℕ) (k : Fin n) : ℤ :=
  (n : ℤ) - 1 - (k.1 : ℤ)

/-- `compactWeylShift n` is strictly decreasing on `Fin n`. -/
theorem strictAnti_compactWeylShift (n : ℕ) : StrictAnti (compactWeylShift n) := by
  intro i j hij
  have _ : (i.1 : ℤ) < (j.1 : ℤ) := by exact_mod_cast hij
  dsimp only [compactWeylShift]; omega

@[simp]
theorem compactWeylShift_rev (n : ℕ) (k : Fin n) :
    compactWeylShift n (Fin.rev k) = (k.1 : ℤ) := by
  have hk : k.1 < n := k.2
  dsimp only [compactWeylShift]; rw [Fin.val_rev]; omega

/-- Adding `compactWeylShift n` upgrades any `Antitone` integer tuple `w : Fin n → ℤ` to a
`StrictAnti` shifted weight `k ↦ w k + compactWeylShift n k`. -/
theorem strictAnti_add_compactWeylShift {n : ℕ} {w : Fin n → ℤ} (hw : Antitone w) :
    StrictAnti (fun k ↦ w k + compactWeylShift n k) :=
  hw.add_strictAnti (strictAnti_compactWeylShift n)

/-- Whenever `Antitone (a τ)` holds for an archimedean weight tuple `a`, the Weyl-shifted tuple
`k ↦ a τ k + compactWeylShift n k` is strictly decreasing (`StrictAnti`). -/
theorem strictAnti_weight_add_compactWeylShift {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ} (ha : Antitone (a τ)) :
    StrictAnti (fun k ↦ a τ k + compactWeylShift n k) :=
  strictAnti_add_compactWeylShift ha

/-- Compatibility between `compactWeylShift` and the doubled Harish-Chandra parameter
`harishChandraDoubledParam` of `ArchimedeanWeightLift`. -/
theorem two_mul_add_compactWeylShift_sub_eq_harishChandraDoubledParam
    {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) :
    2 * (a τ k + compactWeylShift n k) - ((n : ℤ) - 1) =
      harishChandraDoubledParam a τ k := by
  change 2 * (a τ k + ((n : ℤ) - 1 - (k.1 : ℤ))) - ((n : ℤ) - 1) =
    2 * a τ k + (n : ℤ) - 1 - 2 * (k.1 : ℤ)
  ring

/-- Weyl alternating exponential sum
$A_\mu(\theta) = \sum_{\sigma \in S_n} \mathrm{sgn}(\sigma)
\prod_{k = 0}^{n - 1} \exp(i \mu_{\sigma(k)} \theta_k)$ on angle coordinates
$\theta : \mathrm{Fin}\,n \to \mathbb{R}$ (Weyl 1939, Ch. VII, §5). -/
@[expose]
def compactWeylNumerator {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n),
    Equiv.Perm.sign σ • ∏ k : Fin n, Complex.exp (Complex.I * (μ (σ k) : ℂ) * (θ k : ℂ))

/-- Continuity of `compactWeylNumerator μ` on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_compactWeylNumerator {n : ℕ} (μ : Fin n → ℤ) :
    Continuous (compactWeylNumerator μ) := by
  unfold compactWeylNumerator
  refine continuous_finset_sum_aux Finset.univ fun σ _ ↦ ?_
  have hprod : Continuous (fun θ : Fin n → ℝ ↦
      ∏ k : Fin n, Complex.exp (Complex.I * (μ (σ k) : ℂ) * (θ k : ℂ))) :=
    continuous_finset_prod_aux Finset.univ fun k _ ↦
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k)))
  have hsmul : (fun θ : Fin n → ℝ ↦ Equiv.Perm.sign σ •
      ∏ k : Fin n, Complex.exp (Complex.I * (μ (σ k) : ℂ) * (θ k : ℂ))) =
      fun θ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ k : Fin n, Complex.exp (Complex.I * (μ (σ k) : ℂ) * (θ k : ℂ)) :=
    funext fun _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [hsmul]; exact continuous_const.mul hprod

/-- Leibniz determinant representation of `compactWeylNumerator μ θ` as
$\det(\exp(i \mu_r \theta_c))_{0 \le r, c < n}$. -/
theorem compactWeylNumerator_eq_det {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ) :
    compactWeylNumerator μ θ =
      (Matrix.of fun r c : Fin n ↦ Complex.exp (Complex.I * (μ r : ℂ) * (θ c : ℂ))).det := by
  rw [Matrix.det_apply']; unfold compactWeylNumerator
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]

/-- Antisymmetry of `compactWeylNumerator` under permuting the weight tuple `μ` by
`τ : Equiv.Perm (Fin n)`. -/
theorem compactWeylNumerator_comp_perm_left {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) :
    compactWeylNumerator (μ ∘ τ) θ = Equiv.Perm.sign τ • compactWeylNumerator μ θ := by
  rw [compactWeylNumerator_eq_det, compactWeylNumerator_eq_det]
  have hsub : (Matrix.of fun r c : Fin n ↦
      Complex.exp (Complex.I * ((μ ∘ τ) r : ℂ) * (θ c : ℂ))) =
      (Matrix.of fun r c : Fin n ↦
        Complex.exp (Complex.I * (μ r : ℂ) * (θ c : ℂ))).submatrix τ id := rfl
  rw [hsub, Matrix.det_permute]; simp [Units.smul_def, zsmul_eq_mul]

/-- Antisymmetry of `compactWeylNumerator` under permuting the angle coordinates `θ` by
`τ : Equiv.Perm (Fin n)`. -/
theorem compactWeylNumerator_comp_perm_right {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) :
    compactWeylNumerator μ (θ ∘ τ) = Equiv.Perm.sign τ • compactWeylNumerator μ θ := by
  rw [compactWeylNumerator_eq_det, compactWeylNumerator_eq_det]
  have hsub : (Matrix.of fun r c : Fin n ↦
      Complex.exp (Complex.I * (μ r : ℂ) * ((θ ∘ τ) c : ℂ))) =
      ((Matrix.of fun r c : Fin n ↦
        Complex.exp (Complex.I * (μ r : ℂ) * (θ c : ℂ)))ᵀ.submatrix τ id)ᵀ := rfl
  rw [hsub, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
  simp [Units.smul_def, zsmul_eq_mul]

/-- Singular-weight vanishing: if `μ` is not injective, `compactWeylNumerator μ θ = 0`. -/
theorem compactWeylNumerator_eq_zero_of_not_injective {n : ℕ} {μ : Fin n → ℤ}
    (hμ : ¬ Function.Injective μ) (θ : Fin n → ℝ) :
    compactWeylNumerator μ θ = 0 := by
  simp only [Function.Injective, not_forall] at hμ
  obtain ⟨i, j, hij, hne⟩ := hμ
  rw [compactWeylNumerator_eq_det]
  exact Matrix.det_zero_of_row_eq hne (funext fun _ ↦ by simp [hij])

/-- Singular-angle vanishing: if two distinct circle coordinates coincide
($\exp(i \theta_r) = \exp(i \theta_s)$ for $r \neq s$), then `compactWeylNumerator μ θ = 0`. -/
theorem compactWeylNumerator_eq_zero_of_exp_eq {n : ℕ} (μ : Fin n → ℤ) {θ : Fin n → ℝ}
    {r s : Fin n} (hrs : r ≠ s)
    (hθ : Complex.exp (Complex.I * (θ r : ℂ)) = Complex.exp (Complex.I * (θ s : ℂ))) :
    compactWeylNumerator μ θ = 0 := by
  rw [compactWeylNumerator_eq_det]
  refine Matrix.det_zero_of_column_eq hrs fun i ↦ ?_
  have hexp : ∀ t : ℝ, Complex.exp (Complex.I * (μ i : ℂ) * (t : ℂ)) =
      (Complex.exp (Complex.I * (t : ℂ))) ^ (μ i) := fun t ↦ by
    rw [← Complex.exp_int_mul]; congr 1; ring
  change Complex.exp (Complex.I * (μ i : ℂ) * (θ r : ℂ)) =
    Complex.exp (Complex.I * (μ i : ℂ) * (θ s : ℂ))
  rw [hexp (θ r), hexp (θ s), hθ]

/-- Complex conjugation sends `compactWeylNumerator μ θ` to `compactWeylNumerator (-μ) θ`. -/
theorem star_compactWeylNumerator {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ) :
    star (compactWeylNumerator μ θ) = compactWeylNumerator (-μ) θ := by
  unfold compactWeylNumerator; rw [star_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, star_mul', star_intCast,
    star_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (μ (σ k) : ℂ) * (θ k : ℂ))) = _
  rw [← Complex.exp_conj]; congr 1
  simp only [Pi.neg_apply, Int.cast_neg, map_mul, Complex.conj_I, map_intCast,
    Complex.conj_ofReal]; ring

/-- $2\pi$-periodicity of `compactWeylNumerator μ` in every angle coordinate, showing that
`compactWeylNumerator μ` descends to $(S^1)^n$. -/
theorem compactWeylNumerator_add_two_pi_mul {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ)
    (m : Fin n → ℤ) :
    compactWeylNumerator μ (fun k ↦ θ k + (m k : ℝ) * (2 * Real.pi)) =
      compactWeylNumerator μ θ := by
  unfold compactWeylNumerator
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
  have hsplit : Complex.I * (μ (σ k) : ℂ) * ((θ k + (m k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      Complex.I * (μ (σ k) : ℂ) * (θ k : ℂ) +
        ((μ (σ k) * m k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Vandermonde factorization of the Weyl denominator**: at `μ = compactWeylShift n`, the Weyl
alternating sum factors as $\prod_{0 \le i < j < n} (e^{i \theta_i} - e^{i \theta_j})$. -/
theorem compactWeylNumerator_compactWeylShift_eq_vandermondeProd {n : ℕ} (θ : Fin n → ℝ) :
    compactWeylNumerator (compactWeylShift n) θ =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))) := by
  let z : Fin n → ℂ := fun k ↦ Complex.exp (Complex.I * (θ k : ℂ))
  let M : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun r c ↦ Complex.exp (Complex.I * (compactWeylShift n r : ℂ) * (θ c : ℂ))
  rw [compactWeylNumerator_eq_det]
  change M.det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z i - z j)
  let revEquiv : Fin n ≃ Fin n :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  have hreindex : (Matrix.reindex revEquiv revEquiv M) =
      (Matrix.vandermonde (fun k : Fin n ↦ z (Fin.rev k)))ᵀ := by
    refine Matrix.ext fun i k ↦ ?_
    change Complex.exp (Complex.I * (compactWeylShift n (Fin.rev i) : ℂ) * (θ (Fin.rev k) : ℂ)) =
      (Complex.exp (Complex.I * (θ (Fin.rev k) : ℂ))) ^ (i.1 : ℕ)
    rw [compactWeylShift_rev, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hdet : M.det = (Matrix.vandermonde (fun k : Fin n ↦ z (Fin.rev k))).det := by
    rw [← Matrix.det_reindex_self revEquiv M, hreindex, Matrix.det_transpose]
  rw [hdet, Matrix.det_vandermonde, Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_nbij' (fun p ↦ ⟨Fin.rev p.2, Fin.rev p.1⟩)
    (fun p ↦ ⟨Fin.rev p.2, Fin.rev p.1⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · exact fun _ _ ↦ by ext <;> simp [Fin.rev_rev]
  · exact fun _ _ ↦ by ext <;> simp [Fin.rev_rev]

end WeylNumeratorAndVandermonde

/-! ### 4. Fourier Orthogonality of `compactWeylNumerator` on $[0, 2\pi]^n$ -/

section FourierOrthogonality

private lemma two_pi_pos_aux : (0 : ℝ) < 2 * Real.pi :=
  mul_pos zero_lt_two Real.pi_pos

private lemma perm_apply_inv_self {α : Type*} (τ : Equiv.Perm α) (x : α) :
    τ (τ⁻¹ x) = x := by
  change (τ * τ⁻¹) x = x; rw [mul_inv_cancel, Equiv.Perm.one_apply]

private lemma perm_inv_apply_self {α : Type*} (τ : Equiv.Perm α) (x : α) :
    τ⁻¹ (τ x) = x := by
  change (τ⁻¹ * τ) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply]

/-- One-dimensional Fourier character orthogonality on $[0, 2\pi]$:
$\int_0^{2\pi} e^{i m t}\,dt = 2\pi$ if $m = 0$ and $0$ if $m \neq 0$. -/
theorem integral_Icc_exp_int_mul_I (m : ℤ) :
    ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le two_pi_pos_aux.le]
  by_cases hm : m = 0
  · subst hm; simp [intervalIntegral.integral_const, Complex.real_smul]
  · rw [ite_eq_right hm]
    set c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun t ↦ Complex.exp (c * (t : ℂ)) / c
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
      have hd0 : HasDerivAt (fun s : ℝ ↦ Complex.ofRealCLM s) (Complex.ofRealCLM 1) t :=
        Complex.ofRealCLM.hasDerivAt
      have hd1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using hd0.const_mul c
      have hd2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := hd1.cexp
      simpa only [F, mul_div_cancel_right₀ _ hc] using hd2.div_const c
    have hint : IntervalIntegrable (fun (t : ℝ) ↦ Complex.exp (c * (t : ℂ)))
        MeasureTheory.volume (0 : ℝ) (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    have hfun : (fun (t : ℝ) ↦ Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) =
        fun (t : ℝ) ↦ Complex.exp (c * (t : ℂ)) := rfl
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have h2pi : c * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [c]; push_cast; ring
    rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self]

/-- Product-cube Fourier monomial orthogonality on $[0, 2\pi]^n$:
$\int_{[0, 2\pi]^n} \prod_{k = 0}^{n - 1} e^{i m_k \theta_k}\,d\theta = (2\pi)^n$ if $m = 0$ and
$0$ otherwise. -/
theorem integral_torusCube_prod_exp_int {n : ℕ} (m : Fin n → ℤ) :
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
      (∏ k : Fin n, Complex.exp (Complex.I * (m k : ℂ) * (θ k : ℂ))) =
    if m = 0 then (2 * Real.pi : ℂ) ^ n else 0 := by
  have hset : Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi) =
      Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    ext θ; simp [Set.mem_Icc, Pi.le_def]
  have hmeas : (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)).restrict
      (Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi)) =
      MeasureTheory.Measure.pi
        (fun _ : Fin n ↦ MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) := by
    rw [hset]
    exact MeasureTheory.Measure.restrict_pi_pi (fun _ : Fin n ↦ MeasureTheory.volume)
      (fun _ : Fin n ↦ Set.Icc (0 : ℝ) (2 * Real.pi))
  rw [hmeas, MeasureTheory.integral_fintype_prod_eq_prod
    (fun (k : Fin n) (t : ℝ) ↦ Complex.exp (Complex.I * (m k : ℂ) * (t : ℂ)))]
  simp only [integral_Icc_exp_int_mul_I]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm]
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hm
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hk₀)

private lemma id_le_of_strictMono_fin {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f)
    (i : Fin n) : i ≤ f i := by
  let g : ℕ → ℕ := fun m ↦ if hm : m < n then (f ⟨m, hm⟩).1 else m + n
  have hg : StrictMono g := by
    intro a b hab; dsimp only [g]
    split_ifs with ha hb
    · exact hf hab
    · have hfa : (f ⟨a, ha⟩).1 < n := (f ⟨a, ha⟩).2
      omega
    · omega
    · omega
  have hle : i.1 ≤ g i.1 := hg.id_le i.1
  dsimp only [g] at hle; rw [dite_eq_left i.2] at hle
  exact Fin.le_def.mpr hle

private lemma strictMono_perm_eq_one {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : StrictMono τ) :
    τ = 1 := by
  have hτ_inv : StrictMono (τ⁻¹ : Equiv.Perm (Fin n)) := by
    intro a b hab; by_contra hnot
    have hle : τ (τ⁻¹ b) ≤ τ (τ⁻¹ a) := hτ.monotone (not_lt.mp hnot)
    rw [perm_apply_inv_self, perm_apply_inv_self] at hle
    exact (not_le_of_gt hab) hle
  ext i
  have h1 : i ≤ τ i := id_le_of_strictMono_fin hτ i
  have h2 : τ i ≤ τ⁻¹ (τ i) := id_le_of_strictMono_fin hτ_inv (τ i)
  rw [perm_inv_apply_self] at h2
  exact congrArg Fin.val (le_antisymm h1 h2).symm

private lemma eq_and_perm_eq_of_strictAnti_comp_eq {n : ℕ} {μ₁ μ₂ : Fin n → ℤ}
    (hμ₁ : StrictAnti μ₁) (hμ₂ : StrictAnti μ₂)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hcomp : μ₁ ∘ σ₁ = μ₂ ∘ σ₂) :
    μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  let τ : Equiv.Perm (Fin n) := σ₁ * σ₂⁻¹
  have hτ_eq : ∀ k : Fin n, μ₁ (τ k) = μ₂ k := fun k ↦ by
    have hk : μ₁ (σ₁ (σ₂⁻¹ k)) = μ₂ (σ₂ (σ₂⁻¹ k)) := congrFun hcomp (σ₂⁻¹ k)
    rwa [perm_apply_inv_self] at hk
  have hτ_mono : StrictMono τ := fun i j hij ↦ by
    have hlt : μ₁ (τ j) < μ₁ (τ i) := by rw [hτ_eq i, hτ_eq j]; exact hμ₂ hij
    by_contra hnot; exact (not_le_of_gt hlt) (hμ₁.antitone (not_lt.mp hnot))
  have hτ1 : τ = 1 := strictMono_perm_eq_one hτ_mono
  refine ⟨funext fun k ↦ ?_, mul_inv_eq_one.mp hτ1⟩
  simpa only [hτ1, Equiv.Perm.one_apply] using (hτ_eq k)

/-- **Fourier orthogonality of `compactWeylNumerator` on $[0, 2\pi]^n$**: for strictly decreasing
integer tuples `μ₁, μ₂ : Fin n → ℤ`, the integral of
`compactWeylNumerator μ₁ θ * star (compactWeylNumerator μ₂ θ)` over $[0, 2\pi]^n$ equals
$n!\,(2\pi)^n$ if `μ₁ = μ₂` and $0$ if `μ₁ ≠ μ₂`. -/
theorem integral_torusCube_compactWeylNumerator_mul_star {n : ℕ}
    {μ₁ μ₂ : Fin n → ℤ} (hμ₁ : StrictAnti μ₁) (hμ₂ : StrictAnti μ₂) :
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
      compactWeylNumerator μ₁ θ * star (compactWeylNumerator μ₂ θ) =
    if μ₁ = μ₂ then (Nat.factorial n : ℂ) * (2 * Real.pi : ℂ) ^ n else 0 := by
  let term : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → (Fin n → ℝ) → ℂ :=
    fun σ₁ σ₂ θ ↦ ((Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ : ℤˣ) : ℂ) *
      ∏ k : Fin n, Complex.exp (Complex.I * ((μ₁ (σ₁ k) - μ₂ (σ₂ k) : ℤ) : ℂ) * (θ k : ℂ))
  have hexpand : ∀ θ : Fin n → ℝ,
      compactWeylNumerator μ₁ θ * star (compactWeylNumerator μ₂ θ) =
        ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n), term σ₁ σ₂ θ := fun θ ↦ by
    rw [star_compactWeylNumerator]; dsimp only [compactWeylNumerator, term]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      show (((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
          ∏ k : Fin n, Complex.exp (Complex.I * (μ₁ (σ₁ k) : ℂ) * (θ k : ℂ))) *
        (((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
          ∏ k : Fin n, Complex.exp (Complex.I * ((-μ₂) (σ₂ k) : ℂ) * (θ k : ℂ))) =
        (((Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ : ℤˣ) : ℂ)) *
          ((∏ k : Fin n, Complex.exp (Complex.I * (μ₁ (σ₁ k) : ℂ) * (θ k : ℂ))) *
            ∏ k : Fin n, Complex.exp (Complex.I * ((-μ₂) (σ₂ k) : ℂ) * (θ k : ℂ))) by
        push_cast; ring,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_add]; congr 1
    simp only [Pi.neg_apply, Int.cast_neg, Int.cast_sub]; ring
  have hcont : ∀ σ₁ σ₂ : Equiv.Perm (Fin n), Continuous (term σ₁ σ₂) := fun _ _ ↦
    continuous_const.mul <| continuous_finset_prod_aux Finset.univ fun k _ ↦
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k)))
  have hint_inner : ∀ σ₁ σ₂ : Equiv.Perm (Fin n),
      IntegrableOn (term σ₁ σ₂) (Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi))
        MeasureTheory.volume := fun σ₁ σ₂ ↦ (hcont σ₁ σ₂).integrableOn_Icc
  have hint_outer : ∀ σ₁ : Equiv.Perm (Fin n),
      IntegrableOn (fun θ ↦ ∑ σ₂ : Equiv.Perm (Fin n), term σ₁ σ₂ θ)
        (Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi)) MeasureTheory.volume :=
    fun σ₁ ↦ (continuous_finset_sum_aux Finset.univ fun σ₂ _ ↦ hcont σ₁ σ₂).integrableOn_Icc
  simp_rw [hexpand]
  rw [integral_finset_sum_aux Finset.univ fun σ₁ _ ↦ hint_outer σ₁]
  have hsum_eq : (∑ σ₁ : Equiv.Perm (Fin n),
      ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
        ∑ σ₂ : Equiv.Perm (Fin n), term σ₁ σ₂ θ) =
      ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ : ℤˣ) : ℂ) *
          (if (fun k ↦ μ₁ (σ₁ k) - μ₂ (σ₂ k)) = 0 then (2 * Real.pi : ℂ) ^ n else 0) := by
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [integral_finset_sum_aux Finset.univ fun σ₂ _ ↦ hint_inner σ₁ σ₂]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    dsimp only [term]
    rw [MeasureTheory.integral_const_mul, integral_torusCube_prod_exp_int]
  rw [hsum_eq]
  by_cases hμ : μ₁ = μ₂
  · subst hμ; rw [ite_eq_left rfl]
    have hcollapse : ∀ σ₁ : Equiv.Perm (Fin n),
        (∑ σ₂ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ : ℤˣ) : ℂ) *
            (if (fun k ↦ μ₁ (σ₁ k) - μ₁ (σ₂ k)) = 0 then (2 * Real.pi : ℂ) ^ n else 0)) =
          (2 * Real.pi : ℂ) ^ n := fun σ₁ ↦ by
      rw [Finset.sum_eq_single σ₁]
      · have hzero : (fun k ↦ μ₁ (σ₁ k) - μ₁ (σ₁ k)) = 0 := funext fun _ ↦ sub_self _
        rw [Int.units_mul_self _, ite_eq_left hzero, Units.val_one, Int.cast_one, one_mul]
      · intro σ₂ _ hne
        have hnonzero : (fun k ↦ μ₁ (σ₁ k) - μ₁ (σ₂ k)) ≠ 0 := fun hz ↦
          hne (eq_and_perm_eq_of_strictAnti_comp_eq hμ₁ hμ₁
            (funext fun k ↦ sub_eq_zero.mp (congrFun hz k))).2.symm
        rw [ite_eq_right hnonzero, mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_univ σ₁) hmem
    simp_rw [hcollapse, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  · rw [ite_eq_right hμ]
    refine Finset.sum_eq_zero fun σ₁ _ ↦ Finset.sum_eq_zero fun σ₂ _ ↦ ?_
    have hnonzero : (fun k ↦ μ₁ (σ₁ k) - μ₂ (σ₂ k)) ≠ 0 := fun hz ↦
      hμ (eq_and_perm_eq_of_strictAnti_comp_eq hμ₁ hμ₂
        (funext fun k ↦ sub_eq_zero.mp (congrFun hz k))).1
    rw [ite_eq_right hnonzero, mul_zero]

/-- Real $L^2$-norm integral of the Weyl denominator on $[0, 2\pi]^n$:
$\int_{[0, 2\pi]^n} \|\Delta(\theta)\|^2\,d\theta = n!\,(2\pi)^n$. -/
theorem integral_torusCube_norm_sq_compactWeylShift (n : ℕ) :
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
      ‖compactWeylNumerator (compactWeylShift n) θ‖ ^ 2 =
    (Nat.factorial n : ℝ) * (2 * Real.pi) ^ n := by
  have hc := integral_torusCube_compactWeylNumerator_mul_star
    (strictAnti_compactWeylShift n) (strictAnti_compactWeylShift n)
  rw [ite_eq_left rfl] at hc
  have hnorm : ∀ θ : Fin n → ℝ,
      compactWeylNumerator (compactWeylShift n) θ *
        star (compactWeylNumerator (compactWeylShift n) θ) =
      Complex.ofRealCLM (‖compactWeylNumerator (compactWeylShift n) θ‖ ^ 2) := fun θ ↦ by
    change _ * (starRingEnd ℂ) _ = ((‖compactWeylNumerator (compactWeylShift n) θ‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm] at hc
  have hint : IntegrableOn (fun θ : Fin n → ℝ ↦
      ‖compactWeylNumerator (compactWeylShift n) θ‖ ^ 2)
      (Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi)) MeasureTheory.volume :=
    ((continuous_compactWeylNumerator (compactWeylShift n)).norm.pow 2).integrableOn_Icc
  rw [ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint] at hc
  exact Complex.ofReal_injective (hc.trans (by push_cast; ring))

end FourierOrthogonality

/-! ### 5. Continuous Weyl Character, Schur Orthogonality, and Euler–Poincaré Trace Cutout -/

section WeylCharacterAndEulerPoincare

/-- Continuous compact torus Weyl character on $(S^1)^n$ attached to a dominant integer weight
`d : TauCeti.DominantWeight n`, realized everywhere without singular-wall division by the Laurent
Schur polynomial $(\prod_k z_k)^{d_{\mathrm{det}}} s_{\mu(d)}(z_0, \dots, z_{n - 1})$. -/
def compactTorusWeylCharacter {n : ℕ} (d : TauCeti.DominantWeight n) (z : Fin n → Circle) : ℂ :=
  (((∏ k : Fin n, Circle.toUnits (z k)) ^ d.detShift : ℂˣ) : ℂ) *
    MvPolynomial.eval (fun k ↦ (z k : ℂ)) (TauCeti.diagramSchurPoly n ℂ d.detShiftShape)

/-- Compact unitary Weyl character in angle coordinates $\theta : \mathrm{Fin}\,n \to \mathbb{R}$,
evaluating `compactTorusWeylCharacter d` at $k \mapsto \mathrm{Circle.exp}(\theta_k)$. -/
def compactWeylCharacter {n : ℕ} (d : TauCeti.DominantWeight n) (θ : Fin n → ℝ) : ℂ :=
  compactTorusWeylCharacter d (fun k ↦ Circle.exp (θ k))

/-- At the identity angle $\theta = 0$, `compactWeylCharacter d 0` evaluates directly to the Weyl
dimension `MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n ℂ d.detShiftShape)`. -/
theorem compactWeylCharacter_zero_angle {n : ℕ} (d : TauCeti.DominantWeight n) :
    compactWeylCharacter d 0 =
      MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n ℂ d.detShiftShape) := by
  have hexp0 : Circle.exp 0 = 1 := Subtype.ext (by simp)
  have hfun1 : (fun k : Fin n ↦ Circle.exp ((0 : Fin n → ℝ) k)) = 1 :=
    funext fun _ ↦ hexp0
  change compactTorusWeylCharacter d (fun k : Fin n ↦ Circle.exp ((0 : Fin n → ℝ) k)) = _
  rw [hfun1]
  unfold compactTorusWeylCharacter
  have hprod1 : (∏ k : Fin n, Circle.toUnits ((1 : Fin n → Circle) k)) = 1 := by simp
  have hcoe1 : (fun k : Fin n ↦ (((1 : Fin n → Circle) k : Circle) : ℂ)) = 1 :=
    funext fun _ ↦ rfl
  rw [hprod1, one_zpow, Units.val_one, one_mul, hcoe1]

@[simp]
theorem compactWeylCharacter_zero (n : ℕ) (θ : Fin n → ℝ) :
    compactWeylCharacter ⟨0, fun _ _ _ ↦ le_rfl⟩ θ = 1 := by
  let d₀ : TauCeti.DominantWeight n := ⟨0, fun _ _ _ ↦ le_rfl⟩
  have hdet : d₀.detShift = 0 := by cases n <;> rfl
  have hbot : d₀.detShiftShape = (⊥ : YoungDiagram) := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    have hb : (⊥ : YoungDiagram).rowLen i = 0 :=
      Nat.eq_zero_of_not_pos fun h ↦
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    rw [hb]
    by_cases hi : i < n
    · have hrow := TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift d₀ ⟨i, hi⟩
      rw [hdet, add_zero] at hrow; exact Nat.cast_injective hrow
    · exact TauCeti.DominantWeight.rowLen_detShiftShape_eq_zero_of_le d₀ (Nat.le_of_not_lt hi)
  change (((∏ k : Fin n, Circle.toUnits (Circle.exp (θ k))) ^ d₀.detShift : ℂˣ) : ℂ) *
      MvPolynomial.eval (fun k ↦ (Circle.exp (θ k) : ℂ))
        (TauCeti.diagramSchurPoly n ℂ d₀.detShiftShape) = 1
  rw [hdet, hbot]; simp

/-- Continuity of `compactWeylCharacter d` on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_compactWeylCharacter {n : ℕ} (d : TauCeti.DominantWeight n) :
    Continuous (compactWeylCharacter d) := by
  have hz_k : ∀ k : Fin n, Continuous (fun θ : Fin n → ℝ ↦ (Circle.exp (θ k) : ℂ)) :=
    fun k ↦ continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_apply k))
  have hdet_fac : Continuous (fun θ : Fin n → ℝ ↦
      (((∏ k : Fin n, Circle.toUnits (Circle.exp (θ k))) ^ d.detShift : ℂˣ) : ℂ)) := by
    refine Units.continuous_val.comp ((continuous_zpow d.detShift).comp
      (Units.continuous_iff.mpr ⟨?_, ?_⟩))
    · change Continuous (fun θ : Fin n → ℝ ↦
        ((∏ k : Fin n, Circle.toUnits (Circle.exp (θ k)) : ℂˣ) : ℂ))
      simp_rw [Units.coe_prod, coe_circleToUnits]
      exact continuous_finset_prod_aux Finset.univ fun k _ ↦ hz_k k
    · change Continuous (fun θ : Fin n → ℝ ↦
        (((∏ k : Fin n, Circle.toUnits (Circle.exp (θ k)))⁻¹ : ℂˣ) : ℂ))
      have hinv_eq : (fun θ : Fin n → ℝ ↦
          (((∏ k : Fin n, Circle.toUnits (Circle.exp (θ k)))⁻¹ : ℂˣ) : ℂ)) =
          fun θ ↦ ∏ k : Fin n, star (Circle.exp (θ k) : ℂ) := funext fun θ ↦ by
        rw [← Finset.prod_inv_distrib, Units.coe_prod]
        exact Finset.prod_congr rfl fun k _ ↦ coe_inv_circleToUnits (Circle.exp (θ k))
      rw [hinv_eq]
      exact continuous_finset_prod_aux Finset.univ fun k _ ↦ continuous_star.comp (hz_k k)
  let P : MvPolynomial (Fin n) ℂ := TauCeti.diagramSchurPoly n ℂ d.detShiftShape
  have hpoly : Continuous (fun θ : Fin n → ℝ ↦
      MvPolynomial.eval (fun k ↦ (Circle.exp (θ k) : ℂ)) P) := by
    have heq : (fun θ : Fin n → ℝ ↦ MvPolynomial.eval (fun k ↦ (Circle.exp (θ k) : ℂ)) P) =
        fun θ ↦ ∑ m ∈ P.support, P.coeff m *
          ∏ k ∈ m.support, (Circle.exp (θ k) : ℂ) ^ (m k) :=
      funext fun _ ↦ MvPolynomial.eval_eq _ P
    rw [heq]
    refine continuous_finset_sum_aux P.support fun m _ ↦ continuous_const.mul ?_
    exact continuous_finset_prod_aux m.support fun k _ ↦ (hz_k k).pow (m k)
  exact hdet_fac.mul hpoly

/-- Weyl-group symmetry of `compactWeylCharacter d` under permuting angle coordinates. -/
theorem compactWeylCharacter_comp_perm {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) :
    compactWeylCharacter d (θ ∘ w) = compactWeylCharacter d θ := by
  dsimp only [compactWeylCharacter, compactTorusWeylCharacter, Function.comp_apply]
  have hprod : (∏ k : Fin n, Circle.toUnits (Circle.exp (θ (w k)))) =
      ∏ k : Fin n, Circle.toUnits (Circle.exp (θ k)) :=
    Equiv.prod_comp w fun k ↦ Circle.toUnits (Circle.exp (θ k))
  have heval : MvPolynomial.eval ((fun k : Fin n ↦ (Circle.exp (θ k) : ℂ)) ∘ w)
        (TauCeti.diagramSchurPoly n ℂ d.detShiftShape) =
      MvPolynomial.eval (fun k : Fin n ↦ (Circle.exp (θ k) : ℂ))
        (TauCeti.diagramSchurPoly n ℂ d.detShiftShape) := by
    rw [← MvPolynomial.eval_rename, TauCeti.isSymmetric_diagramSchurPoly n ℂ d.detShiftShape w]
  rw [hprod]; exact congrArg (_ * ·) heval

private lemma eval_alternant_circleExp_eq_compactWeylNumerator {n : ℕ} (β : Fin n → ℕ)
    (θ : Fin n → ℝ) :
    MvPolynomial.eval (fun k : Fin n ↦ (Circle.exp (θ k) : ℂ)) (TauCeti.alternant (Fin n) ℂ β) =
      compactWeylNumerator (fun k ↦ (β k : ℤ)) θ := by
  rw [TauCeti.alternant_eq_sum, map_sum]; dsimp only [compactWeylNumerator]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change MvPolynomial.eval (fun k : Fin n ↦ (Circle.exp (θ k) : ℂ))
      (Equiv.Perm.sign σ⁻¹ • ∏ i : Fin n, MvPolynomial.X (σ⁻¹ i) ^ β i) = _
  rw [Equiv.Perm.sign_inv, Units.smul_def, Units.smul_def, map_zsmul, map_prod]; congr 1
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [perm_inv_apply_self, map_pow, MvPolynomial.eval_X, Circle.coe_exp,
    ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- **Division-free Weyl character identity everywhere on $\mathbb{R}^n$**: for every dominant
weight `d : TauCeti.DominantWeight n` and every (regular or singular) angle tuple `θ`,
$\chi_d(\theta) \cdot A_\rho(\theta) = A_{d + \rho}(\theta)$. -/
theorem compactWeylCharacter_mul_denom {n : ℕ} (d : TauCeti.DominantWeight n) (θ : Fin n → ℝ) :
    compactWeylCharacter d θ * compactWeylNumerator (compactWeylShift n) θ =
      compactWeylNumerator (fun k ↦ d.1 k + compactWeylShift n k) θ := by
  have hpoly := congrArg (MvPolynomial.eval (fun k : Fin n ↦ (Circle.exp (θ k) : ℂ)))
    (TauCeti.diagramSchurPoly_mul_alternant (R := ℂ) n d.detShiftShape
      d.colLen_zero_detShiftShape_le)
  rw [map_mul, eval_alternant_circleExp_eq_compactWeylNumerator,
    eval_alternant_circleExp_eq_compactWeylNumerator] at hpoly
  have hshift_eq : (fun k : Fin n ↦ ((n - 1 - k.1 : ℕ) : ℤ)) = compactWeylShift n := by
    funext k; have _ := k.2; dsimp only [compactWeylShift]; omega
  rw [hshift_eq] at hpoly
  dsimp only [compactWeylCharacter, compactTorusWeylCharacter]
  rw [mul_assoc, hpoly]; dsimp only [compactWeylNumerator]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]; congr 1
  have hdet_prod : (((∏ k : Fin n, Circle.toUnits (Circle.exp (θ k))) ^ d.detShift : ℂˣ) : ℂ) =
      ∏ k : Fin n, Complex.exp (Complex.I * (d.detShift : ℂ) * (θ k : ℂ)) := by
    rw [← Finset.prod_zpow, Units.coe_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Units.val_zpow_eq_zpow_val, coe_circleToUnits, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; ring
  rw [hdet_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Complex.exp_add]; congr 1
  have hbeta : ((d.detShiftShape.betaNumber n (σ k) : ℕ) : ℤ) + d.detShift =
      d.1 (σ k) + compactWeylShift n (σ k) := by
    have hrow := TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift d (σ k)
    have _ := (σ k).2; rw [YoungDiagram.betaNumber_def]; dsimp only [compactWeylShift]
    push_cast; omega
  have hbeta_c : ((d.detShiftShape.betaNumber n (σ k) : ℕ) : ℂ) + (d.detShift : ℂ) =
      (d.1 (σ k) + compactWeylShift n (σ k) : ℂ) := by exact_mod_cast hbeta
  calc Complex.I * (d.detShift : ℂ) * (θ k : ℂ) +
        Complex.I * ((d.detShiftShape.betaNumber n (σ k) : ℕ) : ℂ) * (θ k : ℂ)
      = Complex.I * (((d.detShiftShape.betaNumber n (σ k) : ℕ) : ℂ) + (d.detShift : ℂ)) *
          (θ k : ℂ) := by ring
    _ = Complex.I * ((d.1 (σ k) + compactWeylShift n (σ k) : ℤ) : ℂ) * (θ k : ℂ) := by
          rw [hbeta_c]; push_cast; rfl

/-- **Weyl character quotient formula on regular torus angles**: whenever the Weyl denominator
`compactWeylNumerator (compactWeylShift n) θ` is nonzero, `compactWeylCharacter d θ` equals the
ratio `A_{d + ρ}(θ) / A_ρ(θ)`. -/
theorem compactWeylCharacter_eq_div_of_denom_ne_zero {n : ℕ} (d : TauCeti.DominantWeight n)
    {θ : Fin n → ℝ} (hθ : compactWeylNumerator (compactWeylShift n) θ ≠ 0) :
    compactWeylCharacter d θ =
      compactWeylNumerator (fun k ↦ d.1 k + compactWeylShift n k) θ /
        compactWeylNumerator (compactWeylShift n) θ :=
  eq_div_of_mul_eq hθ (compactWeylCharacter_mul_denom d θ)

/-- Normalized Weyl integration density
$w_n(\theta) = \|\Delta(\theta)\|^2 / (n!\,(2\pi)^n) \ge 0$ on $[0, 2\pi]^n$. -/
@[expose]
def compactWeylMeasureWeight (n : ℕ) (θ : Fin n → ℝ) : ℝ :=
  ‖compactWeylNumerator (compactWeylShift n) θ‖ ^ 2 /
    ((Nat.factorial n : ℝ) * (2 * Real.pi) ^ n)

/-- Labesse's archimedean Euler–Poincaré central torus pseudocoefficient
$f^{\mathrm{EP}}_d(\theta) = \overline{\chi_d(\theta)}$ (Labesse 1999, §3.3; Labesse 2011, §4.3). -/
def eulerPoincareTorusPseudocoeff {n : ℕ} (d : TauCeti.DominantWeight n) (θ : Fin n → ℝ) : ℂ :=
  star (compactWeylCharacter d θ)

theorem compactWeylMeasureWeight_nonneg (n : ℕ) (θ : Fin n → ℝ) :
    0 ≤ compactWeylMeasureWeight n θ :=
  div_nonneg (sq_nonneg _)
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos two_pi_pos_aux n)).le

@[fun_prop]
theorem continuous_compactWeylMeasureWeight (n : ℕ) :
    Continuous (compactWeylMeasureWeight n) :=
  (((continuous_compactWeylNumerator (compactWeylShift n)).norm.pow 2).div_const _)

/-- Total mass of the normalized Weyl integration density on $[0, 2\pi]^n$ equals $1$. -/
theorem integral_compactWeylMeasureWeight_eq_one (n : ℕ) :
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), compactWeylMeasureWeight n θ = 1 := by
  dsimp only [compactWeylMeasureWeight]
  rw [MeasureTheory.integral_div, integral_torusCube_norm_sq_compactWeylShift]
  exact div_self (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos two_pi_pos_aux n)).ne'

/-- **Schur orthonormality of compact unitary Weyl characters**: under the normalized Weyl
integration density `compactWeylMeasureWeight n`, the Weyl characters of two dominant weights
`d₁, d₂ : TauCeti.DominantWeight n` satisfy $\langle \chi_{d_1}, \chi_{d_2} \rangle = \delta_{d_1,
d_2}$. -/
theorem integral_compactWeylCharacter_orthonormal {n : ℕ}
    (d₁ d₂ : TauCeti.DominantWeight n) :
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
      (compactWeylMeasureWeight n θ : ℂ) *
        (compactWeylCharacter d₁ θ * star (compactWeylCharacter d₂ θ)) =
    if d₁ = d₂ then 1 else 0 := by
  set C_norm : ℂ := (Nat.factorial n : ℂ) * (2 * Real.pi : ℂ) ^ n
  have hC_ne : C_norm ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
      (pow_ne_zero n (by exact_mod_cast two_pi_pos_aux.ne'))
  have hpt : ∀ θ : Fin n → ℝ,
      (compactWeylMeasureWeight n θ : ℂ) *
          (compactWeylCharacter d₁ θ * star (compactWeylCharacter d₂ θ)) =
        C_norm⁻¹ *
          (compactWeylNumerator (fun k ↦ d₁.1 k + compactWeylShift n k) θ *
            star (compactWeylNumerator (fun k ↦ d₂.1 k + compactWeylShift n k) θ)) := fun θ ↦ by
    have hd_norm : ((‖compactWeylNumerator (compactWeylShift n) θ‖ ^ 2 : ℝ) : ℂ) =
        compactWeylNumerator (compactWeylShift n) θ *
          star (compactWeylNumerator (compactWeylShift n) θ) := by
      change _ = _ * (starRingEnd ℂ) _; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hmw : (compactWeylMeasureWeight n θ : ℂ) =
        C_norm⁻¹ * (compactWeylNumerator (compactWeylShift n) θ *
          star (compactWeylNumerator (compactWeylShift n) θ)) := by
      dsimp only [compactWeylMeasureWeight, C_norm]; rw [Complex.ofReal_div, hd_norm]
      push_cast; ring
    rw [hmw, ← compactWeylCharacter_mul_denom d₁ θ, ← compactWeylCharacter_mul_denom d₂ θ,
      star_mul']; ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_torusCube_compactWeylNumerator_mul_star
    (strictAnti_add_compactWeylShift d₁.antitone) (strictAnti_add_compactWeylShift d₂.antitone)]
  by_cases hd : d₁ = d₂
  · subst hd; rw [ite_eq_left rfl, ite_eq_left rfl]; exact inv_mul_cancel₀ hC_ne
  · have hsh_ne : (fun k ↦ d₁.1 k + compactWeylShift n k) ≠
        fun k ↦ d₂.1 k + compactWeylShift n k := fun h ↦
      hd (Subtype.ext (funext fun k ↦ add_right_cancel (congrFun h k)))
    rw [ite_eq_right hsh_ne, ite_eq_right hd, mul_zero]

/-- **Archimedean cohomological weight character orthonormality** (Labesse 1999, §3.3; Labesse
2011, §4.3): for any archimedean weight tuples `a₁, a₂` with `Antitone (a₁ τ)` and
`Antitone (a₂ τ)`, the Weyl character `χ_{a₁ τ}` has unit $L^2$-norm under Weyl integration
measure and is orthogonal to `χ_{a₂ τ}` whenever `a₁ τ ≠ a₂ τ`. -/
theorem integral_weight_compactWeylCharacter_orthonormal {E : Type*} [Field E] {n : ℕ}
    {a₁ a₂ : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ}
    (ha₁ : Antitone (a₁ τ)) (ha₂ : Antitone (a₂ τ)) :
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
      (compactWeylMeasureWeight n θ : ℂ) *
        (compactWeylCharacter ⟨a₁ τ, ha₁⟩ θ * star (compactWeylCharacter ⟨a₂ τ, ha₂⟩ θ)) =
    if a₁ τ = a₂ τ then 1 else 0 := by
  rw [integral_compactWeylCharacter_orthonormal]
  by_cases ha : a₁ τ = a₂ τ
  · rw [ite_eq_left (Subtype.ext ha), ite_eq_left ha]
  · rw [ite_eq_right (fun h ↦ ha (congrArg Subtype.val h)), ite_eq_right ha]

/-- **Labesse Euler–Poincaré archimedean pseudocoefficient trace cutout**: integrating
`eulerPoincareTorusPseudocoeff d₀` against any finite linear combination
$\sum_{d \in S} c_d \chi_d(\theta)$ of irreducible compact unitary characters with respect to
`compactWeylMeasureWeight n` projects out the exact multiplicity/coefficient `c d₀` (and `0` if
`d₀ ∉ S`). -/
theorem integral_eulerPoincare_isotypic_cutout {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n))
    (c : TauCeti.DominantWeight n → ℂ)
    (d₀ : TauCeti.DominantWeight n) :
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
      (compactWeylMeasureWeight n θ : ℂ) *
        (eulerPoincareTorusPseudocoeff d₀ θ * ∑ d ∈ S, c d * compactWeylCharacter d θ) =
    if d₀ ∈ S then c d₀ else 0 := by
  have hexpand : ∀ θ : Fin n → ℝ,
      (compactWeylMeasureWeight n θ : ℂ) *
          (eulerPoincareTorusPseudocoeff d₀ θ * ∑ d ∈ S, c d * compactWeylCharacter d θ) =
        ∑ d ∈ S, c d * ((compactWeylMeasureWeight n θ : ℂ) *
          (compactWeylCharacter d θ * star (compactWeylCharacter d₀ θ))) := fun θ ↦ by
    dsimp only [eulerPoincareTorusPseudocoeff]; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexpand]
  have hint : ∀ d ∈ S, IntegrableOn
      (fun θ ↦ c d * ((compactWeylMeasureWeight n θ : ℂ) *
        (compactWeylCharacter d θ * star (compactWeylCharacter d₀ θ))))
      (Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi)) MeasureTheory.volume := fun d _ ↦
    (continuous_const.mul ((Complex.continuous_ofReal.comp
      (continuous_compactWeylMeasureWeight n)).mul
        ((continuous_compactWeylCharacter d).mul
          (continuous_star.comp (continuous_compactWeylCharacter d₀))))).integrableOn_Icc
  rw [integral_finset_sum_aux S hint]
  have hsum : (∑ d ∈ S, ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
        c d * ((compactWeylMeasureWeight n θ : ℂ) *
          (compactWeylCharacter d θ * star (compactWeylCharacter d₀ θ)))) =
      ∑ d ∈ S, if d = d₀ then c d else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_compactWeylCharacter_orthonormal]
    by_cases hd : d = d₀ <;> simp [hd]
  rw [hsum]
  by_cases hmem : d₀ ∈ S
  · rw [ite_eq_left hmem, Finset.sum_eq_single d₀]
    · simp
    · exact fun _ _ hne ↦ ite_eq_right hne
    · exact fun habs ↦ absurd hmem habs
  · rw [ite_eq_right hmem]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    exact ite_eq_right fun (heq : d = d₀) ↦ hmem (heq ▸ hd)

end WeylCharacterAndEulerPoincare

/-! ### 6. Concrete Non-Vacuity Examples ($n = 1, 2, 3$) and Hypothesis-Sharpness Counterexamples -/

section NonVacuityAndSharpness

/-- Explicit rank-$1$ Weyl denominator evaluation: at $n = 1$,
`compactWeylNumerator (compactWeylShift 1) θ = 1` for every $\theta : \mathrm{Fin}\,1 \to
\mathbb{R}$. -/
theorem compactWeylNumerator_shift_one (θ : Fin 1 → ℝ) :
    compactWeylNumerator (compactWeylShift 1) θ = 1 := by
  rw [compactWeylNumerator_compactWeylShift_eq_vandermondeProd]
  have h0 : Finset.Ioi (0 : Fin 1) = ∅ := by ext j; fin_cases j; simp
  rw [Fin.prod_univ_one, h0, Finset.prod_empty]

/-- Explicit rank-$2$ Weyl denominator evaluation:
$A_\rho(\theta_0, \theta_1) = e^{i \theta_0} - e^{i \theta_1}$. -/
theorem compactWeylNumerator_shift_two (θ : Fin 2 → ℝ) :
    compactWeylNumerator (compactWeylShift 2) θ =
      Complex.exp (Complex.I * (θ 0 : ℂ)) - Complex.exp (Complex.I * (θ 1 : ℂ)) := by
  rw [compactWeylNumerator_compactWeylShift_eq_vandermondeProd, Fin.prod_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> simp
  rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- Explicit rank-$3$ Vandermonde Weyl denominator evaluation:
$A_\rho(\theta_0, \theta_1, \theta_2) = (e^{i \theta_0} - e^{i \theta_1})
(e^{i \theta_0} - e^{i \theta_2})(e^{i \theta_1} - e^{i \theta_2})$. -/
theorem compactWeylNumerator_shift_three (θ : Fin 3 → ℝ) :
    compactWeylNumerator (compactWeylShift 3) θ =
      (Complex.exp (Complex.I * (θ 0 : ℂ)) - Complex.exp (Complex.I * (θ 1 : ℂ))) *
        (Complex.exp (Complex.I * (θ 0 : ℂ)) - Complex.exp (Complex.I * (θ 2 : ℂ))) *
        (Complex.exp (Complex.I * (θ 1 : ℂ)) - Complex.exp (Complex.I * (θ 2 : ℂ))) := by
  rw [compactWeylNumerator_compactWeylShift_eq_vandermondeProd, Fin.prod_univ_three]
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by ext j; fin_cases j <;> simp
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by ext j; fin_cases j <;> simp
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by ext j; fin_cases j <;> simp
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by simp
  rw [h0, h1, h2, Finset.prod_insert h12, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_empty, mul_one, mul_assoc]

/-- Concrete rank-$2$ Borel highest-weight example: for the standard representation
$\mathrm{id} : \mathrm{GL}_2(\mathbb{C}) \to \mathrm{GL}_2(\mathbb{C})$, $e_0 = (1, 0)$ is a
nonzero Borel highest-weight vector of weight $a_\tau = (0, -1)$ with compact torus eigenvalue
$z_0$. -/
theorem standardRep_fin2_borel_highestWeight (E : Type*) [Field E] (τ : E →+* ℂ) :
    let v_hw : Fin 2 → ℂ := ![1, 0]
    let a : (E →+* ℂ) → Fin 2 → ℤ := fun _ ↦ ![0, -1]
    v_hw ≠ 0 ∧
      (∀ b : AutomorphicForm.blockParabolicSubgroup ⟨2, id⟩ ℂ,
        ((MonoidHom.id (GL (Fin 2) ℂ)) b.1).val.mulVec v_hw =
          ((∏ k : Fin 2, borelDiagUnit k b ^ (-a τ (Fin.rev k)) : ℂˣ) : ℂ) • v_hw) ∧
      ∀ z : Fin 2 → Circle,
        ((MonoidHom.id (GL (Fin 2) ℂ)) (compactUnitaryTorus 2 z).1).val.mulVec v_hw =
          (z 0 : ℂ) • v_hw := by
  intro v_hw a
  have hv : v_hw ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have h_hw : ∀ b : AutomorphicForm.blockParabolicSubgroup ⟨2, id⟩ ℂ,
      ((MonoidHom.id (GL (Fin 2) ℂ)) b.1).val.mulVec v_hw =
        ((∏ k : Fin 2, borelDiagUnit k b ^ (-a τ (Fin.rev k)) : ℂˣ) : ℂ) • v_hw := fun b ↦ by
    have hb10 : b.1.val 1 0 = 0 := b.2.1 1 0 (by norm_num)
    have hprod : ((∏ k : Fin 2, borelDiagUnit k b ^ (-a τ (Fin.rev k)) : ℂˣ) : ℂ) =
        b.1.val 0 0 := by rw [Fin.prod_univ_two]; simp [a, Fin.rev]
    rw [hprod]; funext i; fin_cases i
    · simp [v_hw, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [v_hw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb10]
  refine ⟨hv, h_hw, fun z ↦ ?_⟩
  rw [compactUnitaryTorus_mulVec_of_borel_highestWeight (MonoidHom.id _) a τ v_hw h_hw z]
  congr 1; rw [Fin.prod_univ_two]; simp [a, Fin.rev]

/-- Concrete rank-$3$ regular $C$-algebraic staircase non-vacuity: for
$a_1 = \mathrm{staircaseCAlgebraicWeight}\,E\,3\,1 = (2, 0, -2)$ and
$a_0 = \mathrm{staircaseCAlgebraicWeight}\,E\,3\,0 = (0, 0, 0)$, `χ_{a₁ τ}` has unit Weyl
$L^2$-norm and is orthogonal to `χ_{a₀ τ}` on $[0, 2\pi]^3$. -/
theorem staircase_fin3_eulerPoincare_orthonormal (E : Type*) [Field E] (τ : E →+* ℂ) :
    let a₁ := staircaseCAlgebraicWeight E 3 1
    let a₀ := staircaseCAlgebraicWeight E 3 0
    let ha₁ : Antitone (a₁ τ) :=
      ((isRegularCAlgebraicWeight_iff a₁).mp
        (isRegularCAlgebraicWeight_staircase E 3 (by norm_num : (0 : ℤ) ≤ 1)).1).1 τ
    let ha₀ : Antitone (a₀ τ) :=
      ((isRegularCAlgebraicWeight_iff a₀).mp
        (isRegularCAlgebraicWeight_staircase E 3 (by norm_num : (0 : ℤ) ≤ 0)).1).1 τ
    (∫ θ in Set.Icc (0 : Fin 3 → ℝ) (fun _ ↦ 2 * Real.pi),
        (compactWeylMeasureWeight 3 θ : ℂ) *
          (compactWeylCharacter ⟨a₁ τ, ha₁⟩ θ * star (compactWeylCharacter ⟨a₁ τ, ha₁⟩ θ))) = 1 ∧
      (∫ θ in Set.Icc (0 : Fin 3 → ℝ) (fun _ ↦ 2 * Real.pi),
        (compactWeylMeasureWeight 3 θ : ℂ) *
          (compactWeylCharacter ⟨a₁ τ, ha₁⟩ θ * star (compactWeylCharacter ⟨a₀ τ, ha₀⟩ θ))) =
            0 := by
  intro a₁ a₀ ha₁ ha₀
  refine ⟨?_, ?_⟩
  · rw [integral_weight_compactWeylCharacter_orthonormal ha₁ ha₁, ite_eq_left rfl]
  · have hne : a₁ τ ≠ a₀ τ := fun h ↦ by
      have h0 : (1 : ℤ) * ((3 : ℤ) - 1 - 2 * 0) = (0 : ℤ) * ((3 : ℤ) - 1 - 2 * 0) :=
        congrFun h 0
      norm_num at h0
    rw [integral_weight_compactWeylCharacter_orthonormal ha₁ ha₀, ite_eq_right hne]

/-- **Sharpness of `v_hw ≠ 0` in `weight_eq_of_borel_highestWeight`**: when `v_hw = 0`, distinct
weight tuples `a₁ τ ≠ a₂ τ` simultaneously satisfy the Borel highest-weight eigencharacter equation
on any representation `ρ_alg`. -/
theorem exists_distinct_weights_borel_highestWeight_at_zero (E : Type*) [Field E] (τ : E →+* ℂ) :
    ∃ a₁ a₂ : (E →+* ℂ) → Fin 1 → ℤ,
      a₁ τ ≠ a₂ τ ∧
      (∀ b : AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ ℂ,
        ((MonoidHom.id (GL (Fin 1) ℂ)) b.1).val.mulVec (0 : Fin 1 → ℂ) =
          ((∏ k : Fin 1, borelDiagUnit k b ^ (-a₁ τ (Fin.rev k)) : ℂˣ) : ℂ) • (0 : Fin 1 → ℂ)) ∧
      ∀ b : AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ ℂ,
        ((MonoidHom.id (GL (Fin 1) ℂ)) b.1).val.mulVec (0 : Fin 1 → ℂ) =
          ((∏ k : Fin 1, borelDiagUnit k b ^ (-a₂ τ (Fin.rev k)) : ℂˣ) : ℂ) • (0 : Fin 1 → ℂ) :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ zero_ne_one (congrFun h 0), fun _ ↦ by simp,
    fun _ ↦ by simp⟩

/-- **Sharpness of strict decrease (`StrictAnti`) vs weak decrease (`Antitone`) in
`integral_torusCube_compactWeylNumerator_mul_star`**: the constant tuple `μ = 0 : Fin 2 → ℤ` is
`Antitone`, yet `compactWeylNumerator μ` vanishes identically so its diagonal integral on
$[0, 2\pi]^2$ is $0 \neq 2!\,(2\pi)^2$. -/
theorem exists_antitone_compactWeylNumerator_integral_ne_factorial :
    ∃ μ : Fin 2 → ℤ,
      Antitone μ ∧
      (∫ θ in Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2 * Real.pi),
        compactWeylNumerator μ θ * star (compactWeylNumerator μ θ)) = 0 ∧
      (∫ θ in Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2 * Real.pi),
        compactWeylNumerator μ θ * star (compactWeylNumerator μ θ)) ≠
        (Nat.factorial 2 : ℂ) * (2 * Real.pi : ℂ) ^ 2 := by
  have hzero : ∀ θ : Fin 2 → ℝ, compactWeylNumerator (0 : Fin 2 → ℤ) θ = 0 := fun θ ↦
    compactWeylNumerator_eq_zero_of_not_injective (fun hinj ↦ Fin.zero_ne_one (hinj rfl)) θ
  have hpos : (Nat.factorial 2 : ℂ) * (2 * Real.pi : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (by exact_mod_cast two_pi_pos_aux.ne'))
  refine ⟨0, antitone_const, by simp [hzero], ?_⟩
  simp only [hzero, zero_mul, MeasureTheory.integral_zero]
  exact hpos.symm

/-- **Sharpness of matching Weyl chamber (`StrictAnti`) vs bare injectivity in
`integral_torusCube_compactWeylNumerator_mul_star`**: at $n = 2$, $\mu_1 = (1, 0)$ (`StrictAnti`)
and $\mu_2 = (0, 1)$ (injective, `StrictMono`) satisfy $\mu_1 \neq \mu_2$, yet their inner product
on $[0, 2\pi]^2$ equals $-2!\,(2\pi)^2 \neq 0$. -/
theorem exists_injective_ne_compactWeylNumerator_integral_ne_zero :
    ∃ μ₁ μ₂ : Fin 2 → ℤ,
      StrictAnti μ₁ ∧
      Function.Injective μ₂ ∧
      μ₁ ≠ μ₂ ∧
      (∫ θ in Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2 * Real.pi),
        compactWeylNumerator μ₁ θ * star (compactWeylNumerator μ₂ θ)) =
        -((Nat.factorial 2 : ℂ) * (2 * Real.pi : ℂ) ^ 2) ∧
      (∫ θ in Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2 * Real.pi),
        compactWeylNumerator μ₁ θ * star (compactWeylNumerator μ₂ θ)) ≠ 0 := by
  let μ₁ : Fin 2 → ℤ := ![1, 0]
  let μ₂ : Fin 2 → ℤ := ![0, 1]
  have hμ₁ : StrictAnti μ₁ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [μ₁] at hij ⊢
  have hμ₂ : Function.Injective μ₂ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [μ₂] at hij ⊢
  have hne : μ₁ ≠ μ₂ := fun h ↦ by
    have h0 := congrFun h 0; norm_num [μ₁, μ₂] at h0
  have hswap : μ₂ = μ₁ ∘ Equiv.swap (0 : Fin 2) 1 := by funext i; fin_cases i <;> rfl
  have hint_val : (∫ θ in Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2 * Real.pi),
      compactWeylNumerator μ₁ θ * star (compactWeylNumerator μ₂ θ)) =
      -((Nat.factorial 2 : ℂ) * (2 * Real.pi : ℂ) ^ 2) := by
    have hpt : ∀ θ : Fin 2 → ℝ,
        compactWeylNumerator μ₁ θ * star (compactWeylNumerator μ₂ θ) =
          -(compactWeylNumerator μ₁ θ * star (compactWeylNumerator μ₁ θ)) := fun θ ↦ by
      rw [hswap, compactWeylNumerator_comp_perm_left, Equiv.Perm.sign_swap Fin.zero_ne_one]
      simp [Units.smul_def]
    simp_rw [hpt]
    rw [MeasureTheory.integral_neg, integral_torusCube_compactWeylNumerator_mul_star hμ₁ hμ₁,
      ite_eq_left rfl]
  have hnz : -((Nat.factorial 2 : ℂ) * (2 * Real.pi : ℂ) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by exact_mod_cast two_pi_pos_aux.ne')))
  exact ⟨μ₁, μ₂, hμ₁, hμ₂, hne, hint_val, hint_val ▸ hnz⟩

end NonVacuityAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
