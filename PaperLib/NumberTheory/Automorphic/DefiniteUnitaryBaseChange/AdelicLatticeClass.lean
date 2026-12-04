/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.DefiniteClassNumber
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.HermitianLatticeFiniteness
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.UnitaryCongruenceSubgroups

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Multiplicity

/-!
# Adelic Hermitian Lattice Map and Unconditional Double-Coset Finiteness

Constructs the global $\mathcal{O}_K$-lattice $L(g) = K^n \cap \widehat{\mathcal{O}}_K^n g^{-1}$
attached to an element $g \in \mathrm{U}(J)(\mathbb{A}_{K, f})$ over an imaginary quadratic CM
field $K$, proves exact double-coset equivariance, discriminant/covolume preservation via local
Smith normal form and CM prime-conjugation pairing, and CRT-based injectivity on
$\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / K(1)$. Combining this injection
with the unconditional Hermite–Minkowski finiteness theorem of `HermitianLatticeFiniteness` yields
unconditional finiteness of level-$1$ and all congruence double-coset quotients (with zero
`[Finite ...]` hypothesis) and evaluates the Gaussian rank-$1$ class number
$h(\mathbb{Q}(i), I_1) = 1$, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS
  **16** (1963), 5–30.
* G. Shimura, *Arithmetic of Unitary Groups*, Ann. of Math. (2) **79** (1964), 369–409.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque **336** (2011), §1–2.
-/

public noncomputable section

open Complex Function IsDedekindDomain Matrix Module NumberField Submodule
open scoped AdicCompletionExtension BigOperators ComplexConjugate ComplexOrder MatrixGroups
open scoped NumberField RestrictedProduct

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Local-to-Global Integrality and Adelic Hermitian Lattices -/

section AdelicLatticeBasics

variable {K : Type*} [Field K] [NumberField K]

/-- Local-to-global integrality in a number field: $x \in K$ lies in $\mathcal{O}_K$ iff its
image in every finite completion $K_w$ lies in $\mathcal{O}_{K_w}$. -/
theorem mem_range_algebraMap_ringOfIntegers_iff_forall_adicCompletionIntegers (x : K) :
    (∃ c : 𝓞 K, x = algebraMap (𝓞 K) K c) ↔
      ∀ w : HeightOneSpectrum (𝓞 K),
        algebraMap K (w.adicCompletion K) x ∈ w.adicCompletionIntegers K := by
  refine ⟨fun ⟨c, hc⟩ w ↦ ?_, fun h ↦ ?_⟩
  · rw [hc, w.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (K := K) c,
      ValuationSubring.algebraMap_apply]
    exact Subtype.prop _
  · obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x fun w ↦ by
      have hw := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w).mp (h w)
      rwa [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hw
    exact ⟨c, hc.symm⟩

private lemma coe_algebraMap_adicCompletionIntegers_eq (w : HeightOneSpectrum (𝓞 K)) (c : 𝓞 K) :
    ((algebraMap (𝓞 K) (w.adicCompletionIntegers K) c : w.adicCompletionIntegers K) :
      w.adicCompletion K) = algebraMap K (w.adicCompletion K) (c : K) := by
  rw [← ValuationSubring.algebraMap_apply,
    ← w.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (K := K) c]
private lemma valued_coe_of_irreducible (w : HeightOneSpectrum (𝓞 K))
    {ϖ : w.adicCompletionIntegers K} (hϖ : Irreducible ϖ) :
    Valued.v (ϖ : w.adicCompletion K) = WithZero.exp (-1 : ℤ) :=
  w.valued_algebraMap_eq_exp_neg_one_of_irreducible (K := K) hϖ
private lemma exp_zsmul_pow (a : ℤ) (k : ℕ) :
    (WithZero.exp a : WithZero (Multiplicative ℤ)) ^ k = WithZero.exp ((k : ℤ) * a) := by
  induction k with
  | zero => simp [WithZero.exp_zero]
  | succ m ih => rw [pow_succ, ih, ← WithZero.exp_add]; congr 1; push_cast; ring
private lemma exp_neg_one_pow (k : ℕ) :
    (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) ^ k = WithZero.exp (-(k : ℤ)) := by
  rw [exp_zsmul_pow]; simp
private lemma sum_mul_one_col {R : Type*} [Semiring R] {n : ℕ} (f : Fin n → R) (i : Fin n) :
    ∑ j : Fin n, f j * (1 : Matrix (Fin n) (Fin n) R) j i = f i := by
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro j _ hji; simp [Matrix.one_apply_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi
private lemma sum_one_row_mul {R : Type*} [Semiring R] {n : ℕ} (i : Fin n) (f : Fin n → R) :
    ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) R) i j * f j = f i := by
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi
private lemma subtype_det_eq (w : HeightOneSpectrum (𝓞 K)) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K)) :
    (A.det : w.adicCompletion K) = (A.map (w.adicCompletionIntegers K).subtype).det := by
  change (w.adicCompletionIntegers K).subtype A.det = _
  simpa only [RingHom.mapMatrix_apply] using RingHom.map_det (w.adicCompletionIntegers K).subtype A
private lemma finsupp_sum_apply_aux {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → β →₀ M) (b : β) : (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h _ => simp [Finset.sum_insert h]
private lemma toAddSubgroup_span_int {E : Type*} [AddCommGroup E] (s : Set E) :
    (Submodule.span ℤ s).toAddSubgroup = AddSubgroup.closure s :=
  le_antisymm
    (fun _ hx ↦ Submodule.span_induction (fun _ hy ↦ AddSubgroup.subset_closure hy)
      (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun k _ _ ha ↦ zsmul_mem ha k) hx)
    (fun _ hx ↦ AddSubgroup.closure_induction (fun _ hy ↦ Submodule.subset_span hy)
      (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ ha ↦ neg_mem ha) hx)

variable (K) [IsCMField K]

/-- Global $\mathcal{O}_K$-lattice $L(g) = \{v \in K^n \mid \forall w,\, v_w g_w \in
\mathcal{O}_{K_w}^n\}$ attached to $g \in \mathrm{U}(J)(\mathbb{A}_{K, f})$. -/
@[expose] def adelicLattice {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (g : finiteAdelicUnitary K J) : Submodule (𝓞 K) (Fin n → K) where
  carrier := {v : Fin n → K |
    ∀ (i : Fin n) (w : HeightOneSpectrum (𝓞 K)),
      (∑ j : Fin n, algebraMap K (w.adicCompletion K) (v j) * g.1.val j i w) ∈
        w.adicCompletionIntegers K}
  zero_mem' _ _ := by simp
  add_mem' {u v} hu hv i w := by
    have hsum : (∑ j : Fin n, algebraMap K (w.adicCompletion K) ((u + v) j) * g.1.val j i w) =
        (∑ j : Fin n, algebraMap K (w.adicCompletion K) (u j) * g.1.val j i w) +
          (∑ j : Fin n, algebraMap K (w.adicCompletion K) (v j) * g.1.val j i w) :=
      (Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply, map_add, add_mul]).trans
        Finset.sum_add_distrib
    rw [hsum]; exact add_mem (hu i w) (hv i w)
  smul_mem' a {v} hv i w := by
    have hsum : (∑ j : Fin n, algebraMap K (w.adicCompletion K) ((a • v) j) * g.1.val j i w) =
        algebraMap K (w.adicCompletion K) (a : K) *
          (∑ j : Fin n, algebraMap K (w.adicCompletion K) (v j) * g.1.val j i w) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        change algebraMap K (w.adicCompletion K) ((a : K) * v j) * g.1.val j i w = _
        rw [map_mul, mul_assoc]
    rw [hsum]
    exact mul_mem (by rw [← coe_algebraMap_adicCompletionIntegers_eq]; exact Subtype.prop _)
      (hv i w)

variable {K}

/-- Membership characterization of `adelicLattice K J g`. -/
theorem mem_adelicLattice_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (g : finiteAdelicUnitary K J) (v : Fin n → K) :
    v ∈ adelicLattice K J g ↔
      ∀ (i : Fin n) (w : HeightOneSpectrum (𝓞 K)),
        (∑ j : Fin n, algebraMap K (w.adicCompletion K) (v j) * g.1.val j i w) ∈
          w.adicCompletionIntegers K :=
  Iff.rfl

/-- At the identity $g = 1$, `adelicLattice K J 1` equals `standardHermitianLattice K n`. -/
@[simp] theorem adelicLattice_one {n : ℕ} (J : Matrix (Fin n) (Fin n) K) :
    adelicLattice K J 1 = standardHermitianLattice K n := by
  ext v; rw [mem_adelicLattice_iff, mem_standardHermitianLattice_iff]
  have hcoord : ∀ (i : Fin n) (w : HeightOneSpectrum (𝓞 K)),
      (∑ j : Fin n, algebraMap K (w.adicCompletion K) (v j) *
        (1 : finiteAdelicUnitary K J).1.val j i w) = algebraMap K (w.adicCompletion K) (v i) := by
    intro i w; rw [Finset.sum_eq_single i]
    · rw [← evalFiniteAdele_apply K w]; simp [Matrix.one_apply_eq]
    · intro j _ hji; rw [← evalFiniteAdele_apply K w]; simp [Matrix.one_apply_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hcoord]
  exact ⟨fun h i ↦ (mem_range_algebraMap_ringOfIntegers_iff_forall_adicCompletionIntegers _).mpr
      (h i),
    fun h i ↦ (mem_range_algebraMap_ringOfIntegers_iff_forall_adicCompletionIntegers _).mp (h i)⟩

private lemma vecMul_eval_mul {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (a b : finiteAdelicUnitary K J) (v : Fin n → K) (i : Fin n)
    (w : HeightOneSpectrum (𝓞 K)) :
    (∑ j : Fin n, algebraMap K (w.adicCompletion K) (v j) * (a * b).1.val j i w) =
      ∑ l : Fin n, (∑ j : Fin n, algebraMap K (w.adicCompletion K) (v j) * a.1.val j l w) *
        b.1.val l i w := by
  have hmul : ∀ j, (a * b).1.val j i w = ∑ l : Fin n, a.1.val j l w * b.1.val l i w := fun j ↦ by
    rw [← evalFiniteAdele_apply K w, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, evalFiniteAdele_apply, evalFiniteAdele_apply]
  simp_rw [hmul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_mul]; simp_rw [mul_assoc]

/-- Right $K(1)$-invariance: `adelicLattice K J (g * k) = adelicLattice K J g` for all
$k \in K(1)$. -/
theorem adelicLattice_mul_right_mem_levelOne {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (g : finiteAdelicUnitary K J) {k : finiteAdelicUnitary K J}
    (hk : k ∈ unitaryLevelOneSubgroup K J) :
    adelicLattice K J (g * k) = adelicLattice K J g := by
  have hle : ∀ (a b : finiteAdelicUnitary K J), b ∈ unitaryLevelOneSubgroup K J →
      adelicLattice K J a ≤ adelicLattice K J (a * b) := fun a b hb v hv i w ↦ by
    rw [vecMul_eval_mul]
    exact sum_mem fun l _ ↦
      mul_mem (hv l w) (((mem_unitaryLevelOneSubgroup_iff K J b).mp hb).1 l i w)
  have hback : adelicLattice K J (g * k) ≤ adelicLattice K J g := by
    have h1 := hle (g * k) k⁻¹ ((unitaryLevelOneSubgroup K J).inv_mem hk)
    simpa [mul_assoc] using h1
  exact le_antisymm hback (hle g k hk)

/-- Left $\mathrm{U}(J)(K)$-equivariance: `unitaryRowLinearEquiv K J γ` maps
$L(\gamma g)$ onto $L(g)$. -/
theorem adelicLattice_map_unitaryRowLinearEquiv {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (γ : UnitarySimilitude.U J) (g : finiteAdelicUnitary K J) :
    (adelicLattice K J (cmRatToFiniteAdelicU K J γ * g)).map
        ((unitaryRowLinearEquiv K J γ).toLinearMap.restrictScalars (𝓞 K)) =
      adelicLattice K J g := by
  have hiff : ∀ v : Fin n → K, v ∈ adelicLattice K J (cmRatToFiniteAdelicU K J γ * g) ↔
      v ᵥ* γ.1.val ∈ adelicLattice K J g := fun v ↦ by
    simp only [mem_adelicLattice_iff]
    refine forall₂_congr fun i w ↦ ?_
    have heq : (∑ j : Fin n, algebraMap K (w.adicCompletion K) (v j) *
          (cmRatToFiniteAdelicU K J γ * g).1.val j i w) =
        ∑ l : Fin n, algebraMap K (w.adicCompletion K) ((v ᵥ* γ.1.val) l) * g.1.val l i w := by
      rw [vecMul_eval_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1; simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
      exact Finset.sum_congr rfl fun j _ ↦ rfl
    rw [heq]
  ext u; simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
    unitaryRowLinearEquiv_apply]
  refine ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ (hiff v).mp hv, fun hu ↦ ⟨u ᵥ* (γ⁻¹).1.val, ?_, ?_⟩⟩
  · rw [hiff, Matrix.vecMul_vecMul, Subgroup.coe_inv, Units.inv_mul, Matrix.vecMul_one]; exact hu
  · rw [Matrix.vecMul_vecMul, Subgroup.coe_inv, Units.inv_mul, Matrix.vecMul_one]

/-- Left $\mathrm{U}(J)(K)$-multiplication induces an isometry between $L(\gamma g)$ and $L(g)$. -/
theorem isHermitianLatticeIsometric_adelicLattice_mul_left {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (γ : UnitarySimilitude.U J) (g : finiteAdelicUnitary K J) :
    IsHermitianLatticeIsometric K J (adelicLattice K J (cmRatToFiniteAdelicU K J γ * g))
      (adelicLattice K J g) :=
  ⟨γ, adelicLattice_map_unitaryRowLinearEquiv J γ g⟩

end AdelicLatticeBasics

/-! ### 2. Denominator Clearing, Local Smith Normal Form, and Covolume Preservation -/

section BoundednessAndInjectivity

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

private lemma cmConjInt_eq_ringOfIntegersComplexConj (y : 𝓞 K) :
    cmConjInt K y = IsCMField.ringOfIntegersComplexConj K y :=
  NumberField.RingOfIntegers.ext (cmConjInt_coe K y)
private lemma coe_cmLocalIntEquiv_symm (w : HeightOneSpectrum (𝓞 K))
    (y : (conjPrime K w).adicCompletionIntegers K) :
    ((cmLocalIntEquiv K w).symm y : w.adicCompletion K) = (cmLocalCompEquiv K w).symm y.1 :=
  (cmLocalCompEquiv K w).injective <| by
    rw [RingEquiv.apply_symm_apply, ← cmLocalIntEquiv_coe]
    exact congrArg Subtype.val ((cmLocalIntEquiv K w).apply_symm_apply y)
private lemma valued_cmLocalCompEquiv_eq (w : HeightOneSpectrum (𝓞 K)) (x : w.adicCompletion K) :
    Valued.v (cmLocalCompEquiv K w x) = Valued.v x := by
  have hint : ∀ y : w.adicCompletionIntegers K,
      Valued.v (cmLocalCompEquiv K w y.1) = Valued.v y.1 := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers K)
      obtain ⟨k, u, hyu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hϖ
      have hϖ' : Irreducible (cmLocalIntEquiv K w ϖ) :=
        ⟨fun hu ↦ hϖ.not_isUnit (by
          simpa using hu.map (cmLocalIntEquiv K w).symm.toRingHom),
         fun a b hab ↦ by
          have h1 := congrArg (cmLocalIntEquiv K w).symm hab
          rw [RingEquiv.symm_apply_apply, map_mul] at h1
          exact (hϖ.isUnit_or_isUnit h1).imp
            (fun h ↦ by simpa using h.map (cmLocalIntEquiv K w).toRingHom)
            (fun h ↦ by simpa using h.map (cmLocalIntEquiv K w).toRingHom)⟩
      have hval1 : Valued.v y.1 = WithZero.exp (-(k : ℤ)) := by
        have hcoe : y.1 = (u.1 : w.adicCompletion K) * (ϖ : w.adicCompletion K) ^ k := by
          simpa [map_mul, map_pow] using congrArg (w.adicCompletionIntegers K).subtype hyu
        rw [hcoe, map_mul, map_pow,
          HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit, one_mul,
          valued_coe_of_irreducible w hϖ, exp_neg_one_pow]
      have hval2 : Valued.v (cmLocalCompEquiv K w y.1) = WithZero.exp (-(k : ℤ)) := by
        have hy2 : cmLocalIntEquiv K w y =
            cmLocalIntEquiv K w u.1 * (cmLocalIntEquiv K w ϖ) ^ k := by
          simpa [map_mul, map_pow] using congrArg (cmLocalIntEquiv K w) hyu
        have hcoe : cmLocalCompEquiv K w y.1 =
            ((cmLocalIntEquiv K w u.1 : _) : (conjPrime K w).adicCompletion K) *
              ((cmLocalIntEquiv K w ϖ : _) : (conjPrime K w).adicCompletion K) ^ k := by
          rw [← cmLocalIntEquiv_coe K w y]
          simpa [map_mul, map_pow] using
            congrArg ((conjPrime K w).adicCompletionIntegers K).subtype hy2
        rw [hcoe, map_mul, map_pow,
          HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp (by simp), one_mul,
          valued_coe_of_irreducible (conjPrime K w) hϖ', exp_neg_one_pow]
      rw [hval1, hval2]
  rcases ValuationSubring.mem_or_inv_mem (w.adicCompletionIntegers K) x with hx | hx
  · exact hint ⟨x, hx⟩
  · have h1 := hint ⟨x⁻¹, hx⟩
    rw [map_inv₀, map_inv₀, map_inv₀] at h1
    exact inv_injective h1

private lemma conjPrime_absNorm (w : HeightOneSpectrum (𝓞 K)) :
    (conjPrime K w).asIdeal.absNorm = w.asIdeal.absNorm := by
  have hmap : Ideal.map (cmConjInt K).toRingHom (conjPrime K w).asIdeal = w.asIdeal := by
    ext x
    have hsurj : Function.Surjective (cmConjInt K).toRingHom := (cmConjInt K).surjective
    rw [Ideal.mem_map_iff_of_surjective (cmConjInt K).toRingHom hsurj]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨cmConjInt K x, ?_, cmConjInt_apply_apply K x⟩⟩
    · rw [← hyx]; change cmConjInt K y ∈ w.asIdeal
      rw [cmConjInt_eq_ringOfIntegersComplexConj]; exact hy
    · change IsCMField.ringOfIntegersComplexConj K (cmConjInt K x) ∈ w.asIdeal
      rwa [← cmConjInt_eq_ringOfIntegersComplexConj, cmConjInt_apply_apply]
  let e := Ideal.quotientEquiv (conjPrime K w).asIdeal w.asIdeal (cmConjInt K) hmap.symm
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard, Nat.card_congr e.toEquiv]

omit [IsCMField K] in
private lemma exists_pow_absNorm_mul_mem (w : HeightOneSpectrum (𝓞 K)) (x : w.adicCompletion K) :
    ∃ e : ℕ, ((w.asIdeal.absNorm ^ e : ℕ) : w.adicCompletion K) * x ∈
      w.adicCompletionIntegers K := by
  have hlt : Valued.v ((w.asIdeal.absNorm : ℕ) : w.adicCompletion K) < 1 := by
    rw [show ((w.asIdeal.absNorm : ℕ) : w.adicCompletion K) =
        algebraMap K (w.adicCompletion K) (algebraMap (𝓞 K) K (w.asIdeal.absNorm : 𝓞 K)) by simp,
      HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply,
      HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem w _).mpr
      (by simpa using Ideal.absNorm_mem w.asIdeal)
  have hne : Valued.v ((w.asIdeal.absNorm : ℕ) : w.adicCompletion K) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr <|
      Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm w)).ne'
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne
  have hm_le : m ≤ Multiplicative.ofAdd (-1 : ℤ) := by
    have hm_lt : m < 1 := WithZero.coe_lt_coe.mp (hm.symm ▸ hlt)
    have hneg : Multiplicative.toAdd m < 0 := by simpa using Multiplicative.toAdd_lt.mpr hm_lt
    change Multiplicative.toAdd m ≤ -1; omega
  rcases eq_or_ne (Valued.v x) 0 with hx0 | hxne
  · exact ⟨0, by rw [(Valuation.zero_iff _).mp hx0, mul_zero]; exact zero_mem _⟩
  · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hxne
    let e : ℕ := (Multiplicative.toAdd k).toNat
    refine ⟨e, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w).mpr ?_⟩
    rw [Nat.cast_pow, map_mul, map_pow, ← hm, ← hk, ← WithZero.coe_pow, ← WithZero.coe_mul,
      ← WithZero.coe_one, WithZero.coe_le_coe]
    refine (mul_le_mul_left (pow_le_pow_left' hm_le e) k).trans ?_
    change Multiplicative.toAdd ((Multiplicative.ofAdd (-1 : ℤ)) ^ e * k) ≤ 0
    rw [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; dsimp only [e]; omega

omit [IsCMField K] in
private lemma exists_clear_den_finset {ι : Type*} [Finite ι]
    (a : ι → FiniteAdeleRing (𝓞 K) K) (S₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ M : ℕ, 0 < M ∧ S₀ ⊆ primesDividing K M ∧
      (∀ (i : ι) (w : HeightOneSpectrum (𝓞 K)),
        (M : w.adicCompletion K) * a i w ∈ w.adicCompletionIntegers K) ∧
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ primesDividing K M →
        ∀ i : ι, a i w ∈ w.adicCompletionIntegers K) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    S₀ ∪ Finset.univ.biUnion fun i : ι ↦ (FiniteAdeleRing.finite_valued_one_lt (a i)).toFinset
  let f (w : HeightOneSpectrum (𝓞 K)) (i : ι) : ℕ := (exists_pow_absNorm_mul_mem w (a i w)).choose
  let e_at (w : HeightOneSpectrum (𝓞 K)) : ℕ := max 1 (Finset.univ.sup (f w))
  let g_prod (w : HeightOneSpectrum (𝓞 K)) : ℕ := w.asIdeal.absNorm ^ e_at w
  let M : ℕ := ∏ w ∈ S, g_prod w
  have hM_pos : 0 < M := Finset.prod_pos fun w _ ↦
    pow_pos (Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm w)) _
  have hS_sub : S ⊆ primesDividing K M := fun w hw ↦ by
    rw [mem_primesDividing_iff K hM_pos]
    rcases (dvd_pow_self _ (show e_at w ≠ 0 by dsimp only [e_at]; omega)).trans
        (Finset.dvd_prod_of_mem g_prod hw) with ⟨q, hq⟩
    dsimp only [M]; rw [hq, Nat.cast_mul]
    exact Ideal.mul_mem_right (q : 𝓞 K) w.asIdeal (by simpa using Ideal.absNorm_mem w.asIdeal)
  have hout : ∀ w ∉ S, ∀ i : ι, a i w ∈ w.adicCompletionIntegers K := fun w hw i ↦ by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]; by_contra hgt; push Not at hgt
    exact hw (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      (Set.Finite.mem_toFinset _).mpr hgt⟩))
  refine ⟨M, hM_pos, Finset.subset_union_left.trans hS_sub, fun i w ↦ ?_,
    fun w hw ↦ hout w fun hwS ↦ hw (hS_sub hwS)⟩
  by_cases hw : w ∈ S
  · have he₀_le : f w i ≤ e_at w :=
      le_trans (Finset.le_sup (f := f w) (Finset.mem_univ i)) (le_max_right 1 _)
    rcases (pow_dvd_pow _ he₀_le).trans (Finset.dvd_prod_of_mem g_prod hw) with ⟨q, hq⟩
    dsimp only [M]; rw [hq, Nat.cast_mul, mul_comm _ (q : w.adicCompletion K), mul_assoc]
    exact mul_mem (natCast_mem _ q) (exists_pow_absNorm_mul_mem w (a i w)).choose_spec
  · exact mul_mem (natCast_mem _ M) (hout w hw i)

/-- Every $g \in \mathrm{U}(J)(\mathbb{A}_{K, f})$ admits a positive integer denominator $M > 0$
clearing both $g$ and $g^{-1}$ at all finite places and divisible by any prescribed finite set of
primes, outside whose divisors $g_w \in \mathrm{GL}_n(\mathcal{O}_{K_w})$. -/
theorem exists_clear_den_finiteAdelicUnitary {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (g : finiteAdelicUnitary K J) (S₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ M : ℕ, 0 < M ∧ S₀ ⊆ primesDividing K M ∧
      (∀ i j (w : HeightOneSpectrum (𝓞 K)),
        (M : w.adicCompletion K) * g.1.val i j w ∈ w.adicCompletionIntegers K) ∧
      (∀ i j (w : HeightOneSpectrum (𝓞 K)),
        (M : w.adicCompletion K) * (g.1⁻¹).val i j w ∈ w.adicCompletionIntegers K) ∧
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ primesDividing K M →
        (∀ i j, g.1.val i j w ∈ w.adicCompletionIntegers K) ∧
        (∀ i j, (g.1⁻¹).val i j w ∈ w.adicCompletionIntegers K)) := by
  let a : (Fin n × Fin n) ⊕ (Fin n × Fin n) → FiniteAdeleRing (𝓞 K) K :=
    Sum.elim (fun p ↦ g.1.val p.1 p.2) (fun p ↦ (g.1⁻¹).val p.1 p.2)
  obtain ⟨M, hM, hS₀, hmul, hout⟩ := exists_clear_den_finset a S₀
  exact ⟨M, hM, hS₀, fun i j w ↦ hmul (Sum.inl (i, j)) w, fun i j w ↦ hmul (Sum.inr (i, j)) w,
    fun w hw ↦ ⟨fun i j ↦ hout w hw (Sum.inl (i, j)), fun i j ↦ hout w hw (Sum.inr (i, j))⟩⟩

/-- **Form Denominator Preservation**: if $m \cdot J \in M_n(\mathcal{O}_K)$, then
$m \cdot h_J(v, w) \in \mathcal{O}_K$ for all $v, w \in L(g)$. -/
theorem adelicLattice_form_denom_mem {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    (g : finiteAdelicUnitary K J) {m : ℕ}
    (hmJ : ∀ i j : Fin n, ∃ c : 𝓞 K, (m : K) * J i j = algebraMap (𝓞 K) K c)
    {v w : Fin n → K} (hv : v ∈ adelicLattice K J g) (hw : w ∈ adelicLattice K J g) :
    ∃ c : 𝓞 K, (m : K) * hermitianForm K J v w = algebraMap (𝓞 K) K c := by
  refine (mem_range_algebraMap_ringOfIntegers_iff_forall_adicCompletionIntegers _).mpr fun w₀ ↦ ?_
  let ι := algebraMap K (w₀.adicCompletion K)
  let uv : Fin n → w₀.adicCompletion K := fun a ↦ ∑ i : Fin n, ι (v i) * g.1.val i a w₀
  let uw : Fin n → w₀.adicCompletion K := fun b ↦
    ∑ j : Fin n, ι (IsCMField.complexConj K (w j)) *
      ((cmFiniteAdeleStarRing K).star (g.1.val j b)) w₀
  have huw : ∀ b, uw b ∈ w₀.adicCompletionIntegers K := fun b ↦ by
    have hconj_eq : uw b = (cmLocalCompEquiv K w₀).symm
        (∑ j : Fin n, algebraMap K ((conjPrime K w₀).adicCompletion K) (w j) *
          g.1.val j b (conjPrime K w₀)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, ← cmFiniteAdeleStarRing_apply K (g.1.val j b) w₀]; congr 1
      apply (cmLocalCompEquiv K w₀).injective
      rw [RingEquiv.apply_symm_apply, cmLocalCompEquiv_algebraMap,
        IsCMField.complexConj_apply_apply]
    rw [hconj_eq, ← coe_cmLocalIntEquiv_symm w₀ ⟨_, hw b (conjPrime K w₀)⟩]
    exact Subtype.prop _
  have hU : ∀ i j : Fin n,
      ∑ a : Fin n, ∑ b : Fin n, g.1.val i a w₀ * ι (J a b) *
        ((cmFiniteAdeleStarRing K).star (g.1.val j b)) w₀ = ι (J i j) := fun i j ↦ by
    let _ : StarRing (FiniteAdeleRing (𝓞 K) K) := cmFiniteAdeleStarRing K
    have h := congrArg (evalFiniteAdele K w₀)
      (congrFun (congrFun ((mem_finiteAdelicUnitary_iff K J g.1).mp g.2) i) j)
    have hLHS : evalFiniteAdele K w₀ ((g.1.val * J.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)) *
          g.1.valᴴ) i j) =
        ∑ a : Fin n, ∑ b : Fin n, g.1.val i a w₀ * ι (J a b) *
          ((cmFiniteAdeleStarRing K).star (g.1.val j b)) w₀ := by
      rw [Matrix.mul_apply, map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_mul, Matrix.mul_apply, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [map_mul, evalFiniteAdele_apply, evalFiniteAdele_apply, evalFiniteAdele_apply]; rfl
    exact hLHS.symm.trans (h.trans (by rw [Matrix.map_apply, evalFiniteAdele_apply]; rfl))
  have hform : ι ((m : K) * hermitianForm K J v w) =
      ∑ a : Fin n, ∑ b : Fin n, uv a * ι ((m : K) * J a b) * uw b := by
    let term (i j a b : Fin n) := (ι (v i) * g.1.val i a w₀) * (ι (m : K) * ι (J a b)) *
      (ι (IsCMField.complexConj K (w j)) * ((cmFiniteAdeleStarRing K).star (g.1.val j b)) w₀)
    have hL : ι ((m : K) * hermitianForm K J v w) =
        ∑ i, ∑ j, ∑ a, ∑ b, term i j a b := by
      have hhf : hermitianForm K J v w =
          ∑ i, ∑ j, v i * J i j * IsCMField.complexConj K (w j) := by
        rw [hermitianForm_eq_dotProduct]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hhf, map_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_mul, ← hU i j, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [term]; ring
    have hR : (∑ a : Fin n, ∑ b : Fin n, uv a * ι ((m : K) * J a b) * uw b) =
        ∑ a, ∑ b, ∑ i, ∑ j, term i j a b :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        dsimp only [uv, uw, term]; rw [map_mul, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    rw [hL, hR]
    calc ∑ i, ∑ j, ∑ a, ∑ b, term i j a b
        = ∑ i, ∑ a, ∑ j, ∑ b, term i j a b := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ b, term i j a b := Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, term i j a b := Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hform]
  refine sum_mem fun a _ ↦ sum_mem fun b _ ↦ mul_mem (mul_mem (hv a w₀) ?_) (huw b)
  obtain ⟨c, hc⟩ := hmJ a b
  rw [hc, ← coe_algebraMap_adicCompletionIntegers_eq]; exact Subtype.prop _

omit [IsCMField K] in
private lemma natCard_local_quot_span_eq (w : HeightOneSpectrum (𝓞 K))
    {r : w.adicCompletionIntegers K} (hr : r ≠ 0) :
    ∃ k : ℕ, Valued.v (r : w.adicCompletion K) = WithZero.exp (-(k : ℤ)) ∧
      Nat.card (w.adicCompletionIntegers K ⧸ Ideal.span {r}) = w.asIdeal.absNorm ^ k := by
  let R := w.adicCompletionIntegers K; let Kw := w.adicCompletion K
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨k, u, hru⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  refine ⟨k, ?_, ?_⟩
  · have hcoe : (r : Kw) = (u.1 : Kw) * (ϖ : Kw) ^ k := by
      have := congrArg R.subtype hru; simpa [map_mul, map_pow] using this
    rw [hcoe, map_mul, map_pow,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit, one_mul,
      valued_coe_of_irreducible w hϖ, exp_neg_one_pow]
  · have hspan : Ideal.span {r} = IsLocalRing.maximalIdeal R ^ k := by
      rw [hru, Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
        hϖ.maximalIdeal_eq]
    let e := (quotientPowEquivAdicCompletionIntegers K w k).trans
      (Ideal.quotientEquivAlgOfEq ℤ hspan.symm).toRingEquiv
    rw [← Nat.card_congr e.toEquiv, ← Ideal.absNorm_eq_natCard, map_pow]

omit [IsCMField K] in
private lemma natCard_local_vecMul_quot_eq (w : HeightOneSpectrum (𝓞 K)) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K)) (hdet : A.det ≠ 0) :
    let R := w.adicCompletionIntegers K
    let T : (Fin n → R) →ₗ[R] (Fin n → R) :=
      { toFun := fun v ↦ v ᵥ* A, map_add' := Matrix.add_vecMul A,
        map_smul' := fun c v ↦ by
          ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc] }
    ∃ k : ℕ, Valued.v (A.det : w.adicCompletion K) = WithZero.exp (-(k : ℤ)) ∧
      Nat.card ((Fin n → R) ⧸ LinearMap.range T) = w.asIdeal.absNorm ^ k := by
  classical
  let R := w.adicCompletionIntegers K; let Kw := w.adicCompletion K
  let T : (Fin n → R) →ₗ[R] (Fin n → R) :=
    { toFun := fun v ↦ v ᵥ* A, map_add' := Matrix.add_vecMul A,
      map_smul' := fun c v ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc] }
  have hT_inj : Function.Injective T := fun v₁ v₂ hv ↦ by
    have hAK : IsUnit (A.map R.subtype).det := by
      rw [← subtype_det_eq w A]
      exact isUnit_iff_ne_zero.mpr (mt (fun h0 ↦ Subtype.ext h0) hdet)
    have hmul : (fun i ↦ (v₁ i : Kw)) ᵥ* A.map R.subtype =
        (fun i ↦ (v₂ i : Kw)) ᵥ* A.map R.subtype := funext fun j ↦ by
      simpa [T, Matrix.vecMul, dotProduct, map_sum, map_mul] using
        congrArg R.subtype (congrFun hv j)
    have hinv := congrArg (· ᵥ* (A.map R.subtype)⁻¹) hmul
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hAK,
      Matrix.vecMul_one, Matrix.vecMul_one] at hinv
    exact funext fun i ↦ Subtype.ext (congrFun hinv i)
  let N := LinearMap.range T; let eN : (Fin n → R) ≃ₗ[R] N := LinearEquiv.ofInjective T hT_inj
  let e₀ := Pi.basisFun R (Fin n)
  obtain ⟨b', a, ab', hab'⟩ := Submodule.exists_smith_normal_form_of_rank_eq e₀ eN.symm.finrank_eq
  have ha_ne : ∀ i : Fin n, a i ≠ 0 := fun i h0 ↦
    ab'.ne_zero i (Subtype.ext (by rw [hab' i, h0, zero_smul]; rfl))
  have hdet_assoc : ∃ u : Rˣ, A.det = u * ∏ i : Fin n, a i := by
    let bN2 : Basis (Fin n) R N := e₀.map eN
    let M_ch : Matrix (Fin n) (Fin n) R := ab'.toMatrix bN2
    have hM_ch_unit : IsUnit M_ch.det := isUnit_iff_exists_inv.mpr ⟨_, by
      have h := congrArg Matrix.det (ab'.toMatrix_mul_toMatrix_flip bN2)
      rwa [Matrix.det_mul, Matrix.det_one] at h⟩
    have hM0_unit : IsUnit (b'.toMatrix e₀).det := isUnit_iff_exists_inv.mpr ⟨_, by
      have h := congrArg Matrix.det (b'.toMatrix_mul_toMatrix_flip e₀)
      rwa [Matrix.det_mul, Matrix.det_one] at h⟩
    have hmat_eq : b'.toMatrix e₀ * Aᵀ = Matrix.diagonal a * M_ch := by
      ext i j
      have hLHS : (b'.toMatrix e₀ * Aᵀ) i j = b'.repr (T (e₀ j)) i := by
        have hT_eq : T (e₀ j) = ∑ k : Fin n, A j k • e₀ k := by
          ext k; simp [T, e₀, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.single_apply]
        rw [hT_eq, map_sum, finsupp_sum_apply_aux, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp [Basis.toMatrix_apply, Matrix.transpose_apply, mul_comm]
      have hRHS : (Matrix.diagonal a * M_ch) i j = b'.repr (T (e₀ j)) i := by
        have h2 : T (e₀ j) = ∑ k : Fin n, (M_ch k j * a k) • b' k := by
          have hcoe := congrArg Subtype.val (ab'.sum_repr (bN2 j)).symm
          rw [Submodule.coe_sum] at hcoe
          exact hcoe.trans (Finset.sum_congr rfl fun k _ ↦ by
            change M_ch k j • (ab' k : Fin n → R) = _; rw [hab' k, smul_smul])
        rw [h2, map_sum, finsupp_sum_apply_aux, Matrix.diagonal_mul]
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hLHS, hRHS]
    have hdet_eq := congrArg Matrix.det hmat_eq
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal] at hdet_eq
    refine ⟨hM0_unit.unit⁻¹ * hM_ch_unit.unit, ?_⟩
    have hu1 : ((hM0_unit.unit⁻¹ : Rˣ) : R) * (b'.toMatrix e₀).det = 1 := by
      simpa only [IsUnit.unit_spec] using Units.inv_mul hM0_unit.unit
    calc A.det = ((hM0_unit.unit⁻¹ : Rˣ) : R) * ((b'.toMatrix e₀).det * A.det) := by
          rw [← mul_assoc, hu1, one_mul]
      _ = ((hM0_unit.unit⁻¹ : Rˣ) : R) * ((∏ i, a i) * M_ch.det) := congrArg _ hdet_eq
      _ = ((hM0_unit.unit⁻¹ * hM_ch_unit.unit : Rˣ) : R) * ∏ i, a i := by
          rw [Units.val_mul, IsUnit.unit_spec]; ring
  let qMap : (Fin n → R) →ₗ[R] (∀ i : Fin n, R ⧸ Ideal.span {a i}) :=
    { toFun := fun x i ↦ Ideal.Quotient.mk (Ideal.span {a i}) (b'.repr x i)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun c x ↦ funext fun i ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          map_mul]; rfl }
  have hq_surj : Function.Surjective qMap := fun y ↦ by
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (y i)
    refine ⟨∑ i : Fin n, r i • b' i, funext fun i ↦ ?_⟩
    change Ideal.Quotient.mk _ (b'.repr (∑ j, r j • b' j) i) = y i
    rw [map_sum, finsupp_sum_apply_aux]
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hr i
  have hq_ker : LinearMap.ker qMap = N := by
    ext x; rw [LinearMap.mem_ker, funext_iff]
    refine ⟨fun hx ↦ ?_, fun hx i ↦ ?_⟩
    · choose c hc using fun i ↦
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hx i))
      rw [show x = ∑ i : Fin n, c i • (ab' i : Fin n → R) by
        rw [← b'.sum_repr x]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [hab' i, smul_smul, hc i, mul_comm]]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (ab' i).2
    · let y : N := ⟨x, hx⟩
      have hy_eq : x = ∑ j : Fin n, (ab'.repr y j * a j) • b' j := by
        have hcoe := congrArg Subtype.val (ab'.sum_repr y).symm
        rw [Submodule.coe_sum] at hcoe
        exact hcoe.trans (Finset.sum_congr rfl fun j _ ↦ by
          change ab'.repr y j • (ab' j : Fin n → R) = _; rw [hab' j, smul_smul])
      change Ideal.Quotient.mk _ (b'.repr x i) = 0
      rw [hy_eq, map_sum, finsupp_sum_apply_aux]
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ⟨ab'.repr y i, mul_comm _ _⟩)
  let eQ := (Submodule.quotEquivOfEq N (LinearMap.ker qMap) hq_ker.symm).trans
    (qMap.quotKerEquivOfSurjective hq_surj)
  choose e he_val he_card using fun i : Fin n ↦ natCard_local_quot_span_eq w (ha_ne i)
  have _ : ∀ i : Fin n, Finite (R ⧸ Ideal.span {a i}) := fun i ↦
    Nat.finite_of_card_ne_zero (by
      rw [he_card i]
      exact (pow_pos (Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm w)) _).ne')
  refine ⟨∑ i : Fin n, e i, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hdet_assoc
    have hcoe : (A.det : Kw) = (u.1 : Kw) * ∏ i : Fin n, (a i : Kw) := by
      simpa [map_mul, map_prod] using congrArg R.subtype hu
    rw [hcoe, map_mul,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit, one_mul,
      map_prod]; simp_rw [he_val]
    have hprod_exp : (∏ i : Fin n, (WithZero.exp (-(e i : ℤ)) : WithZero (Multiplicative ℤ))) =
        WithZero.exp (-(∑ i : Fin n, (e i : ℤ))) := by
      rw [← Finset.sum_neg_distrib]
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => rw [Finset.prod_empty, Finset.sum_empty, WithZero.exp_zero]
      | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← WithZero.exp_add]
    rw [hprod_exp, Nat.cast_sum]
  · rw [Nat.card_congr eQ.toEquiv, Nat.card_pi, Finset.prod_congr rfl fun i _ ↦ he_card i,
      Finset.prod_pow_eq_pow_sum]

private def scaledIntSubmodule {n : ℕ} (M : ℕ) (L : Submodule (𝓞 K) (Fin n → K)) :
    Submodule ℤ (Fin n → K) :=
  (L.restrictScalars ℤ).map (LinearMap.lsmul ℤ (Fin n → K) (M : ℤ))

omit [IsCMField K] in
private lemma eval_mat_mul_eq_one {n : ℕ} {A B : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)}
    (hAB : A * B = 1) (w : HeightOneSpectrum (𝓞 K)) (a b : Fin n) :
    ∑ l : Fin n, A a l w * B l b w = (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) a b := by
  have h := congrArg (evalFiniteAdele K w) (congrFun (congrFun hAB a) b)
  rw [Matrix.mul_apply, map_sum] at h
  refine (Finset.sum_congr rfl fun l _ ↦ by
    rw [← evalFiniteAdele_apply K w, ← evalFiniteAdele_apply K w, ← map_mul]).trans (h.trans ?_)
  by_cases hab : a = b <;> [ (subst hab; simp [Matrix.one_apply_eq]); simp [hab] ]

private lemma eval_mul_inv_sum {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (g : finiteAdelicUnitary K J)
    (w : HeightOneSpectrum (𝓞 K)) (a b : Fin n) :
    ∑ l : Fin n, g.1.val a l w * (g.1⁻¹).val l b w =
      (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) a b :=
  eval_mat_mul_eq_one (Units.mul_inv g.1) w a b

private lemma eval_inv_mul_sum {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (g : finiteAdelicUnitary K J)
    (w : HeightOneSpectrum (𝓞 K)) (a b : Fin n) :
    ∑ l : Fin n, (g.1⁻¹).val a l w * g.1.val l b w =
      (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) a b :=
  eval_mat_mul_eq_one (Units.inv_mul g.1) w a b

omit [IsCMField K] in
private lemma inv_natCast_mem_of_notMem_primesDividing {M : ℕ} (hM : 0 < M)
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ primesDividing K M) :
    ((M : w.adicCompletion K)⁻¹) ∈ w.adicCompletionIntegers K := by
  have hMu : IsUnit (M : w.adicCompletionIntegers K) := by
    rw [← map_natCast (algebraMap (𝓞 K) (w.adicCompletionIntegers K))]
    exact (w.isUnit_algebraMap_adicCompletionIntegers_iff (K := K) (M : 𝓞 K)).mpr
      (mt (mem_primesDividing_iff K hM w).mpr hw)
  have h1 := congrArg (w.adicCompletionIntegers K).subtype (Units.mul_inv hMu.unit)
  rw [map_mul, map_one, show (hMu.unit : w.adicCompletionIntegers K) = (M : _) from
    IsUnit.unit_spec hMu, map_natCast] at h1
  have hM_ne : (M : w.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [mul_left_cancel₀ hM_ne ((mul_inv_cancel₀ hM_ne).trans h1.symm)]; exact Subtype.prop _

private lemma valued_det_inv_ne_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    (g : finiteAdelicUnitary K J) (w : HeightOneSpectrum (𝓞 K)) :
    Valued.v ((g.1⁻¹).val.det w) ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr <| by
    have h1 := congrArg (evalFiniteAdele K w) (congrArg Matrix.det (Units.inv_mul g.1))
    rw [Matrix.det_mul, Matrix.det_one, map_mul, map_one, evalFiniteAdele_apply,
      evalFiniteAdele_apply] at h1
    exact left_ne_zero_of_mul_eq_one h1

private lemma relIndex_scaled_adelicLattice_eq (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hdetJ : IsUnit J.det)
    (g : finiteAdelicUnitary K J) {M : ℕ} (hM : 0 < M)
    (hMg : ∀ i j w, (M : w.adicCompletion K) * g.1.val i j w ∈ w.adicCompletionIntegers K)
    (hMginv : ∀ i j w, (M : w.adicCompletion K) * (g.1⁻¹).val i j w ∈ w.adicCompletionIntegers K)
    (hout : ∀ w, w ∉ primesDividing K M →
      (∀ i j, g.1.val i j w ∈ w.adicCompletionIntegers K) ∧
      (∀ i j, (g.1⁻¹).val i j w ∈ w.adicCompletionIntegers K)) :
    let L₀ := (standardHermitianLattice K n).restrictScalars ℤ
    let L₃ := scaledIntSubmodule M (adelicLattice K J g)
    L₃ ≤ L₀ ∧ L₃.toAddSubgroup.relIndex L₀.toAddSubgroup = M ^ (2 * n) := by
  classical
  let L₀ := (standardHermitianLattice K n).restrictScalars ℤ
  let L₃ := scaledIntSubmodule M (adelicLattice K J g)
  have hL₃_le : L₃ ≤ L₀ := by
    rintro _ ⟨u, hu, rfl⟩
    refine (mem_standardHermitianLattice_iff K _).mpr fun i ↦
      (mem_range_algebraMap_ringOfIntegers_iff_forall_adicCompletionIntegers _).mpr fun w ↦ ?_
    dsimp only [LinearMap.lsmul_apply]
    have hcalc : algebraMap K (w.adicCompletion K) (((M : ℤ) • u) i) =
        ∑ l : Fin n, (∑ j : Fin n, algebraMap K (w.adicCompletion K) (u j) * g.1.val j l w) *
          ((M : w.adicCompletion K) * (g.1⁻¹).val l i w) := by
      calc algebraMap K (w.adicCompletion K) (((M : ℤ) • u) i)
          = (M : w.adicCompletion K) * algebraMap K (w.adicCompletion K) (u i) := by
            change algebraMap K (w.adicCompletion K) ((M : ℤ) • u i) = _
            rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_natCast]
        _ = (M : w.adicCompletion K) * ∑ j : Fin n, algebraMap K (w.adicCompletion K) (u j) *
              (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) j i := by
            rw [sum_mul_one_col]
        _ = ∑ l : Fin n, (∑ j : Fin n, algebraMap K (w.adicCompletion K) (u j) * g.1.val j l w) *
              ((M : w.adicCompletion K) * (g.1⁻¹).val l i w) := by
            simp_rw [← eval_mul_inv_sum g w, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcalc]; exact sum_mem fun l _ ↦ mul_mem (hu l w) (hMginv l i w)
  refine ⟨hL₃_le, ?_⟩
  have hM2_pos : 0 < M ^ 2 := pow_pos hM 2
  have hprimes_eq : primesDividing K (M ^ 2) = primesDividing K M := by
    ext w; rw [mem_primesDividing_iff K hM2_pos, mem_primesDividing_iff K hM, Nat.cast_pow]
    exact ⟨fun h ↦ w.isPrime.mem_of_pow_mem 2 h, fun h ↦ by rw [sq]; exact Ideal.mul_mem_left _ _ h⟩
  let Aw (w : primesDividing K M) : Matrix (Fin n) (Fin n) (w.1.adicCompletionIntegers K) :=
    Matrix.of fun i j ↦ ⟨(M : w.1.adicCompletion K) * (g.1⁻¹).val i j w.1, hMginv i j w.1⟩
  let Tw (w : primesDividing K M) :
      (Fin n → w.1.adicCompletionIntegers K) →ₗ[w.1.adicCompletionIntegers K]
        (Fin n → w.1.adicCompletionIntegers K) :=
    { toFun := fun v ↦ v ᵥ* Aw w, map_add' := Matrix.add_vecMul (Aw w),
      map_smul' := fun c v ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc] }
  let Nw (w : primesDividing K M) := LinearMap.range (Tw w)
  let vc (v : L₀.toAddSubgroup) (i : Fin n) : 𝓞 K :=
    ((mem_standardHermitianLattice_iff K v.1).mp v.2 i).choose
  have hvc : ∀ (v : L₀.toAddSubgroup) (i : Fin n), (vc v i : K) = v.1 i := fun v i ↦
    ((mem_standardHermitianLattice_iff K v.1).mp v.2 i).choose_spec.symm
  let Φ : L₀.toAddSubgroup →+
      ∀ w : primesDividing K M, (Fin n → w.1.adicCompletionIntegers K) ⧸ Nw w :=
    { toFun := fun v w ↦ Submodule.Quotient.mk fun i ↦
        algebraMap (𝓞 K) (w.1.adicCompletionIntegers K) (vc v i)
      map_zero' := funext fun w ↦ by
        change Submodule.Quotient.mk _ = (0 : _ ⧸ Nw w); rw [Submodule.Quotient.mk_eq_zero]
        have h0 : (fun i ↦ algebraMap (𝓞 K) (w.1.adicCompletionIntegers K) (vc 0 i)) = 0 :=
          funext fun i ↦ by
            have hi : vc 0 i = 0 := IsFractionRing.injective (𝓞 K) K <| by
              change (vc 0 i : K) = 0; rw [hvc 0 i]; rfl
            rw [hi, map_zero]; rfl
        rw [h0]; exact zero_mem _
      map_add' := fun u v ↦ funext fun w ↦ by
        have hadd : (fun i ↦ algebraMap (𝓞 K) (w.1.adicCompletionIntegers K) (vc (u + v) i)) =
            (fun i ↦ algebraMap (𝓞 K) (w.1.adicCompletionIntegers K) (vc u i)) +
              (fun i ↦ algebraMap (𝓞 K) (w.1.adicCompletionIntegers K) (vc v i)) :=
          funext fun i ↦ by
            rw [Pi.add_apply, ← map_add]; congr 1
            exact IsFractionRing.injective (𝓞 K) K <| by
              change (vc (u + v) i : K) = (vc u i : K) + (vc v i : K)
              rw [hvc, hvc, hvc]; rfl
        exact (congrArg (Submodule.Quotient.mk (p := Nw w)) hadd).trans
          (Submodule.Quotient.mk_add (p := Nw w)) }
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    choose z hz using fun w : primesDividing K M ↦ Quotient.exists_rep (y w)
    let eCRT := ringOfIntegersQuotientEquivPiLocal K hM2_pos
    choose c hc using fun i : Fin n ↦
      Ideal.Quotient.mk_surjective (eCRT.symm fun w ↦
        Ideal.Quotient.mk (Ideal.span {((M ^ 2 : ℕ) : w.1.adicCompletionIntegers K)})
          (z ⟨w.1, hprimes_eq ▸ w.2⟩ i))
    let v : L₀.toAddSubgroup := ⟨fun i ↦ algebraMap (𝓞 K) K (c i), fun i ↦ ⟨c i, rfl⟩⟩
    refine ⟨v, funext fun w ↦ ?_⟩
    rw [← hz w]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    have hdiff : ∀ i : Fin n,
        algebraMap (𝓞 K) (w.1.adicCompletionIntegers K) (vc v i) - z w i ∈
          Ideal.span {((M ^ 2 : ℕ) : w.1.adicCompletionIntegers K)} := fun i ↦ by
      rw [IsFractionRing.injective (𝓞 K) K (hvc v i)]
      have h1 := congrFun (congrArg eCRT (hc i)) ⟨w.1, hprimes_eq.symm ▸ w.2⟩
      rw [RingEquiv.apply_symm_apply, ringOfIntegersQuotientEquivPiLocal_mk] at h1
      exact Ideal.Quotient.eq.mp h1
    choose r hr using fun i : Fin n ↦ Ideal.mem_span_singleton.mp (hdiff i)
    let Bg : Matrix (Fin n) (Fin n) (w.1.adicCompletionIntegers K) :=
      Matrix.of fun i j ↦ ⟨(M : w.1.adicCompletion K) * g.1.val i j w.1, hMg i j w.1⟩
    refine ⟨r ᵥ* Bg, funext fun j ↦ Subtype.ext ?_⟩
    change (w.1.adicCompletionIntegers K).subtype (((r ᵥ* Bg) ᵥ* Aw w) j) =
      (w.1.adicCompletionIntegers K).subtype (algebraMap (𝓞 K) _ (vc v j) - z w j)
    rw [hr j, Matrix.vecMul_vecMul]
    have hBA : ∀ a b, ((Bg * Aw w) a b : w.1.adicCompletion K) =
        ((M ^ 2 : ℕ) : w.1.adicCompletion K) * (1 : Matrix (Fin n) (Fin n) _) a b := fun a b ↦ by
      change (w.1.adicCompletionIntegers K).subtype ((Bg * Aw w) a b) = _
      rw [Matrix.mul_apply, map_sum, ← eval_mul_inv_sum g w.1 a b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul]
      change ((M : w.1.adicCompletion K) * g.1.val a l w.1) *
          ((M : w.1.adicCompletion K) * (g.1⁻¹).val l b w.1) = _
      rw [Nat.cast_pow, sq]; ring
    rw [Matrix.vecMul, dotProduct, map_sum, map_mul, map_natCast]
    calc ∑ a : Fin n, (w.1.adicCompletionIntegers K).subtype (r a * (Bg * Aw w) a j)
        = ∑ a : Fin n, ((M ^ 2 : ℕ) : w.1.adicCompletion K) * (r a : w.1.adicCompletion K) *
            (1 : Matrix (Fin n) (Fin n) _) a j :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [map_mul]
            change (r a : w.1.adicCompletion K) * ((Bg * Aw w) a j : w.1.adicCompletion K) = _
            rw [hBA a j]; ring
      _ = ((M ^ 2 : ℕ) : w.1.adicCompletion K) * (r j : w.1.adicCompletion K) :=
          sum_mul_one_col _ j
  have hΦ_ker : Φ.ker = L₃.toAddSubgroup.addSubgroupOf L₀.toAddSubgroup := by
    ext v; rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, funext_iff]
    change (∀ w : primesDividing K M, Φ v w = 0) ↔ v.1 ∈ L₃
    have hM_neK : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hL₃_iff : v.1 ∈ L₃ ↔ (fun i ↦ (M : K)⁻¹ * v.1 i) ∈ adelicLattice K J g := by
      refine ⟨fun ⟨u, hu, huv⟩ ↦ ?_, fun hu ↦ ⟨fun i ↦ (M : K)⁻¹ * v.1 i, hu, funext fun i ↦ by
        change (M : ℤ) • ((M : K)⁻¹ * v.1 i) = v.1 i
        rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel_left₀ hM_neK]⟩⟩
      rwa [show (fun i ↦ (M : K)⁻¹ * v.1 i) = u from funext fun i ↦ by
        have hi := congrFun huv i; change (M : ℤ) • u i = v.1 i at hi
        rw [← hi, zsmul_eq_mul, Int.cast_natCast, inv_mul_cancel_left₀ hM_neK]]
    rw [hL₃_iff, mem_adelicLattice_iff]
    refine ⟨fun hker i w ↦ ?_, fun hlat w ↦ ?_⟩
    · by_cases hw : w ∈ primesDividing K M
      · obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero (Nw ⟨w, hw⟩)).mp (hker ⟨w, hw⟩)
        have hM_neW : (M : w.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        have hv_eq : ∀ j, algebraMap K (w.adicCompletion K) (v.1 j) =
            ∑ l : Fin n, (u l : w.adicCompletion K) *
              ((M : w.adicCompletion K) * (g.1⁻¹).val l j w) := fun j ↦ by
          have hj : ((u ᵥ* Aw ⟨w, hw⟩) j : w.adicCompletion K) =
              ((algebraMap (𝓞 K) (w.adicCompletionIntegers K) (vc v j) : _) : w.adicCompletion K) :=
            congrArg Subtype.val (congrFun hu j)
          rw [← hvc v j, ← coe_algebraMap_adicCompletionIntegers_eq, ← hj]
          change (w.adicCompletionIntegers K).subtype ((u ᵥ* Aw ⟨w, hw⟩) j) = _
          rw [Matrix.vecMul, dotProduct, map_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul]; rfl
        have hcalc : (∑ j : Fin n, algebraMap K (w.adicCompletion K) ((M : K)⁻¹ * v.1 j) *
              g.1.val j i w) = (u i : w.adicCompletion K) := by
          calc _ = ∑ j : Fin n, (M : w.adicCompletion K)⁻¹ *
                (∑ l : Fin n, (u l : w.adicCompletion K) *
                  ((M : w.adicCompletion K) * (g.1⁻¹).val l j w)) * g.1.val j i w :=
              Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_inv₀, map_natCast, hv_eq j]
            _ = ∑ l : Fin n, (u l : w.adicCompletion K) *
                  (∑ j : Fin n, (g.1⁻¹).val l j w * g.1.val j i w) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                field_simp [hM_neW]
            _ = (u i : w.adicCompletion K) := by
              simp_rw [eval_inv_mul_sum g w]; exact sum_mul_one_col _ i
        rw [hcalc]; exact (u i).2
      · refine sum_mem fun j _ ↦ mul_mem ?_ ((hout w hw).1 j i)
        rw [map_mul, map_inv₀, map_natCast, ← hvc v j, ← coe_algebraMap_adicCompletionIntegers_eq]
        exact mul_mem (inv_natCast_mem_of_notMem_primesDividing hM hw) (Subtype.prop _)
    · change Submodule.Quotient.mk _ = (0 : _ ⧸ Nw w); rw [Submodule.Quotient.mk_eq_zero]
      let u : Fin n → w.1.adicCompletionIntegers K := fun l ↦
        ⟨∑ j : Fin n, algebraMap K (w.1.adicCompletion K) ((M : K)⁻¹ * v.1 j) * g.1.val j l w.1,
          hlat l w.1⟩
      refine ⟨u, funext fun i ↦ Subtype.ext ?_⟩
      change (w.1.adicCompletionIntegers K).subtype ((u ᵥ* Aw w) i) =
        ((algebraMap (𝓞 K) (w.1.adicCompletionIntegers K) (vc v i) : _) : w.1.adicCompletion K)
      rw [coe_algebraMap_adicCompletionIntegers_eq, hvc v i, Matrix.vecMul, dotProduct, map_sum]
      have hM_neW : (M : w.1.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      calc ∑ l : Fin n, (w.1.adicCompletionIntegers K).subtype (u l * Aw w l i)
          = ∑ l : Fin n, (∑ j : Fin n, (M : w.1.adicCompletion K)⁻¹ *
              algebraMap K (w.1.adicCompletion K) (v.1 j) * g.1.val j l w.1) *
              ((M : w.1.adicCompletion K) * (g.1⁻¹).val l i w.1) :=
            Finset.sum_congr rfl fun l _ ↦ by
              rw [map_mul]
              change (∑ j : Fin n, algebraMap K (w.1.adicCompletion K) ((M : K)⁻¹ * v.1 j) *
                  g.1.val j l w.1) * ((M : w.1.adicCompletion K) * (g.1⁻¹).val l i w.1) = _
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_inv₀, map_natCast]
        _ = ∑ j : Fin n, algebraMap K (w.1.adicCompletion K) (v.1 j) *
              (∑ l : Fin n, g.1.val j l w.1 * (g.1⁻¹).val l i w.1) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
              field_simp [hM_neW]
        _ = algebraMap K (w.1.adicCompletion K) (v.1 i) := by
            simp_rw [eval_mul_inv_sum g w.1]; exact sum_mul_one_col _ i
  have hAw_det_eq : ∀ w : primesDividing K M, ((Aw w).det : w.1.adicCompletion K) =
      (M : w.1.adicCompletion K) ^ n * (g.1⁻¹).val.det w.1 := fun w ↦ by
    have h2 : ((g.1⁻¹).val.map (evalFiniteAdele K w.1)).det = (g.1⁻¹).val.det w.1 := by
      rw [← evalFiniteAdele_apply K w.1]
      simpa only [RingHom.mapMatrix_apply] using
        (RingHom.map_det (evalFiniteAdele K w.1) (g.1⁻¹).val).symm
    rw [subtype_det_eq w.1 (Aw w), show (Aw w).map (w.1.adicCompletionIntegers K).subtype =
        (M : w.1.adicCompletion K) • (g.1⁻¹).val.map (evalFiniteAdele K w.1) from
        Matrix.ext fun i j ↦ by simp [Aw, Matrix.map_apply, evalFiniteAdele_apply],
      Matrix.det_smul, Fintype.card_fin, h2]
  have hAw_det : ∀ w : primesDividing K M, (Aw w).det ≠ 0 := fun w h0 ↦ by
    have hcoe : ((Aw w).det : w.1.adicCompletion K) = 0 := congrArg Subtype.val h0
    rw [hAw_det_eq w] at hcoe
    exact mul_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr hM.ne'))
      ((Valuation.ne_zero_iff _).mp (valued_det_inv_ne_zero g w.1)) hcoe
  choose kw hkw_val hkw_card using fun w : primesDividing K M ↦
    natCard_local_vecMul_quot_eq w.1 (Aw w) (hAw_det w)
  have _ : ∀ w : primesDividing K M, Finite ((Fin n → w.1.adicCompletionIntegers K) ⧸ Nw w) :=
    fun w ↦ Nat.finite_of_card_ne_zero (by
      rw [hkw_card w]
      exact (pow_pos (Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm w.1)) _).ne')
  let eIdx := (QuotientAddGroup.quotientAddEquivOfEq hΦ_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ_surj)
  have hrel_prod : L₃.toAddSubgroup.relIndex L₀.toAddSubgroup =
      ∏ w ∈ primesDividing K M,
        w.asIdeal.absNorm ^ (if hw : w ∈ primesDividing K M then kw ⟨w, hw⟩ else 0) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index, Nat.card_congr eIdx.toEquiv, Nat.card_pi,
      ← Finset.prod_coe_sort (primesDividing K M)]
    exact Finset.prod_congr rfl fun w _ ↦ by
      rw [hkw_card w]; simp only [w.2, ↓reduceDIte]
  have hdet_inv : ∀ w : HeightOneSpectrum (𝓞 K),
      Valued.v ((g.1⁻¹).val.det w) * Valued.v ((g.1⁻¹).val.det (conjPrime K w)) = 1 := fun w ↦ by
    let _ : StarRing (FiniteAdeleRing (𝓞 K) K) := cmFiniteAdeleStarRing K
    have hdet_u : g.1.val.det * star g.1.val.det = 1 := by
      have h1 := congrArg Matrix.det ((mem_finiteAdelicUnitary_iff K J g.1).mp g.2)
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at h1
      have hJu : IsUnit (J.map (algebraMap K (FiniteAdeleRing (𝓞 K) K))).det := by
        rw [show (J.map (algebraMap K (FiniteAdeleRing (𝓞 K) K))).det =
            algebraMap K (FiniteAdeleRing (𝓞 K) K) J.det from by
          simpa only [RingHom.mapMatrix_apply] using
            (RingHom.map_det (algebraMap K (FiniteAdeleRing (𝓞 K) K)) J).symm]
        exact hdetJ.map _
      exact hJu.mul_right_cancel (by rw [one_mul]; linear_combination h1)
    have hg_inv_det : (g.1⁻¹).val.det * g.1.val.det = 1 := by
      rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
    have hstar_inv : (g.1⁻¹).val.det * star (g.1⁻¹).val.det = 1 := by
      have h1 : (g.1⁻¹).val.det * star (g.1⁻¹).val.det * (g.1.val.det * star g.1.val.det) = 1 := by
        rw [show (g.1⁻¹).val.det * star (g.1⁻¹).val.det * (g.1.val.det * star g.1.val.det) =
            ((g.1⁻¹).val.det * g.1.val.det) * star (g.1.val.det * (g.1⁻¹).val.det) by
              rw [star_mul]; ring, hg_inv_det, mul_comm g.1.val.det, hg_inv_det, star_one, mul_one]
      rwa [hdet_u, mul_one] at h1
    have hw := congrArg Valued.v (congrArg (evalFiniteAdele K w) hstar_inv)
    rw [map_mul, map_one, evalFiniteAdele_apply, evalFiniteAdele_apply,
      cmFiniteAdeleStarRing_apply, map_mul, map_one] at hw
    have hsymm := valued_cmLocalCompEquiv_eq w
      ((cmLocalCompEquiv K w).symm ((g.1⁻¹).val.det (conjPrime K w)))
    rw [(cmLocalCompEquiv K w).apply_symm_apply] at hsymm; rwa [hsymm.symm] at hw
  have hval_M : ∀ w : HeightOneSpectrum (𝓞 K),
      Valued.v ((M : ℕ) : w.adicCompletion K) =
        WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {(M : 𝓞 K)}) : ℤ)) := fun w ↦ by
    have hspan := span_natCast_adicCompletionIntegers_eq_pow K w hM
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers K)
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow] at hspan
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
    have hv := congrArg Valued.v (show ((M : ℕ) : w.adicCompletion K) * (u.1 : w.adicCompletion K) =
        (ϖ : w.adicCompletion K) ^ multiplicity w.asIdeal (Ideal.span {(M : 𝓞 K)}) by
      simpa [map_mul, map_pow, map_natCast] using congrArg (w.adicCompletionIntegers K).subtype hu)
    rwa [map_mul, map_pow, valued_coe_of_irreducible w hϖ, exp_neg_one_pow,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit, mul_one] at hv
  let dfun : HeightOneSpectrum (𝓞 K) → ℤ := fun w ↦
    Multiplicative.toAdd (WithZero.unzero (valued_det_inv_ne_zero g w))
  have hkw_add : ∀ w : primesDividing K M,
      (kw w : ℤ) = (n : ℤ) * (multiplicity w.1.asIdeal (Ideal.span {(M : 𝓞 K)}) : ℤ) -
        dfun w.1 := fun w ↦ by
    have hv := congrArg Valued.v (hAw_det_eq w)
    rw [hkw_val w, map_mul, map_pow, hval_M w.1, exp_zsmul_pow,
      ← WithZero.coe_unzero (valued_det_inv_ne_zero g w.1)] at hv
    have h1 : (WithZero.exp (-(kw w : ℤ)) : WithZero (Multiplicative ℤ)) =
        WithZero.exp ((n : ℤ) * -(multiplicity w.1.asIdeal (Ideal.span {(M : 𝓞 K)}) : ℤ) +
          dfun w.1) := by
      rw [WithZero.exp_add]; exact hv
    linarith [WithZero.exp_injective h1]
  have hdfun_conj : ∀ w, dfun w + dfun (conjPrime K w) = 0 := fun w ↦ by
    have h1 := hdet_inv w
    rw [← WithZero.coe_unzero (valued_det_inv_ne_zero g w),
      ← WithZero.coe_unzero (valued_det_inv_ne_zero g (conjPrime K w)), ← WithZero.coe_mul,
      ← WithZero.coe_one] at h1
    simpa [dfun] using congrArg Multiplicative.toAdd (WithZero.coe_inj.mp h1)
  have hreal : (L₃.toAddSubgroup.relIndex L₀.toAddSubgroup : ℝ) = ((M ^ (2 * n) : ℕ) : ℝ) := by
    rw [hrel_prod, Nat.cast_prod]
    let P : ℝ := ∏ w ∈ primesDividing K M, (w.asIdeal.absNorm : ℝ) ^ (-dfun w)
    have hP_pos : 0 < P := Finset.prod_pos fun w _ ↦
      zpow_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm w))) _
    have hP_sq : P * P = 1 := by
      have hmem_conj : ∀ w ∈ primesDividing K M, conjPrime K w ∈ primesDividing K M :=
        fun w hw ↦ by
          rw [mem_primesDividing_iff K hM] at hw ⊢
          rw [mem_asIdeal_conjPrime_iff, map_natCast]; exact hw
      have hP_conj : (∏ w ∈ primesDividing K M,
            ((conjPrime K w).asIdeal.absNorm : ℝ) ^ (-dfun (conjPrime K w))) = P :=
        Finset.prod_bij (fun w _ ↦ conjPrime K w) hmem_conj
          (fun _ _ _ _ h ↦ by
            have := congrArg (conjPrime K) h
            rwa [conjPrime_conjPrime, conjPrime_conjPrime] at this)
          (fun w hw ↦ ⟨conjPrime K w, hmem_conj w hw, conjPrime_conjPrime K w⟩) (fun _ _ ↦ rfl)
      conv_lhs => arg 1; rw [← hP_conj]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun w _ ↦ ?_
      rw [conjPrime_absNorm, ← zpow_add₀ (Nat.cast_ne_zero.mpr
          (Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm w)).ne'),
        show -dfun (conjPrime K w) + -dfun w = 0 by linarith [hdfun_conj w], zpow_zero]
    have hP_one : P = 1 := by nlinarith
    have hnorm_M : ∏ w ∈ primesDividing K M,
        w.asIdeal.absNorm ^ multiplicity w.asIdeal (Ideal.span {(M : 𝓞 K)}) = M ^ 2 := by
      have hbot : (Ideal.span {(M : 𝓞 K)} : Ideal (𝓞 K)) ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hM.ne'
      have hfac : (Ideal.span {(M : 𝓞 K)} : Ideal (𝓞 K)) =
          ∏ w ∈ primesDividing K M,
            w.asIdeal ^ multiplicity w.asIdeal (Ideal.span {(M : 𝓞 K)}) := by
        conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hbot]
        exact finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ by
          rw [Function.mem_mulSupport] at hw; rw [Finset.mem_coe, mem_primesDividing_iff K hM]
          by_contra hnot
          exact hw (by rw [multiplicity_eq_zero_of_not_dvd (by rwa [Ideal.dvd_span_singleton]),
            pow_zero, Ideal.one_eq_top])
      have h1 := congrArg Ideal.absNorm hfac
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg, map_prod] at h1
      simpa only [map_pow] using h1.symm
    calc ∏ w ∈ primesDividing K M,
          ((w.asIdeal.absNorm ^ (if hw : w ∈ primesDividing K M then kw ⟨w, hw⟩ else 0) : ℕ) : ℝ)
        = ∏ w ∈ primesDividing K M,
            ((w.asIdeal.absNorm : ℝ) ^ (n * multiplicity w.asIdeal (Ideal.span {(M : 𝓞 K)})) *
              (w.asIdeal.absNorm : ℝ) ^ (-dfun w)) := Finset.prod_congr rfl fun w hw ↦ by
          simp only [hw, ↓reduceDIte, Nat.cast_pow]
          rw [← zpow_natCast, hkw_add ⟨w, hw⟩, sub_eq_add_neg, zpow_add₀ (Nat.cast_ne_zero.mpr
              (Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm w)).ne'),
            show ((n : ℤ) * (multiplicity w.asIdeal (Ideal.span {(M : 𝓞 K)}) : ℤ)) =
              ((n * multiplicity w.asIdeal (Ideal.span {(M : 𝓞 K)}) : ℕ) : ℤ) by push_cast; rfl,
            zpow_natCast]
      _ = (∏ w ∈ primesDividing K M,
            (w.asIdeal.absNorm : ℝ) ^ (n * multiplicity w.asIdeal (Ideal.span {(M : 𝓞 K)}))) * P :=
          Finset.prod_mul_distrib
      _ = ((M ^ (2 * n) : ℕ) : ℝ) := by
          rw [hP_one, mul_one, show ((M ^ (2 * n) : ℕ) : ℝ) = ((M ^ 2 : ℕ) : ℝ) ^ n by
              rw [pow_mul, Nat.cast_pow, Nat.cast_pow],
            ← hnorm_M, Nat.cast_prod, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.cast_pow, ← pow_mul, mul_comm]
  exact_mod_cast hreal

/-- **Boundedness and Covolume Preservation**: for any imaginary quadratic field $K$, any
positive-definite $(J.map \tau)$, and any $g \in \mathrm{U}(J)(\mathbb{A}_{K, f})$, the adelic
Hermitian lattice `adelicLattice K J g` satisfies `IsBoundedHermitianLattice J τ m D` with the
exact same $(m, D)$ witnessing `standardHermitianLattice K n`. -/
theorem isBoundedHermitianLattice_adelicLattice (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef)
    {m : ℕ} {D : ℝ} (hstd : IsBoundedHermitianLattice J τ m D (standardHermitianLattice K n))
    (g : finiteAdelicUnitary K J) :
    IsBoundedHermitianLattice J τ m D (adelicLattice K J g) := by
  classical
  have hmJ : ∀ i j : Fin n, ∃ c : 𝓞 K, (m : K) * J i j = algebraMap (𝓞 K) K c := fun i j ↦ by
    have hsingle : ∀ a : Fin n, (Pi.single a (1 : K) : Fin n → K) ∈ standardHermitianLattice K n :=
      fun a k ↦ by by_cases hka : k = a; · subst hka; exact ⟨1, by simp⟩
                   · exact ⟨0, by simp [Pi.single_eq_of_ne hka]⟩
    have hform : hermitianForm K J (Pi.single i 1) (Pi.single j 1) = J i j := by
      rw [hermitianForm_eq_dotProduct]; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    simpa only [hform] using hstd.2 _ (hsingle i) _ (hsingle j)
  refine ⟨?_, fun v hv w hw ↦ adelicLattice_form_denom_mem g hmJ hv hw⟩
  obtain ⟨⟨b₀, hb₀_span, hb₀_det, hb₀_cov⟩, _⟩ := hstd
  obtain ⟨M, hM, _, hMg, hMginv, hout⟩ := exists_clear_den_finiteAdelicUnitary J g ∅
  have hdetJ : IsUnit J.det := (isCMHermitian_and_isUnit_det_of_posDef_map hpos).2
  obtain ⟨hL₃_le, hrel_L₀⟩ := relIndex_scaled_adelicLattice_eq hdeg hdetJ g hM hMg hMginv hout
  let L₀Z := (standardHermitianLattice K n).restrictScalars ℤ
  let LgZ := (adelicLattice K J g).restrictScalars ℤ
  let L₃Z := scaledIntSubmodule M (adelicLattice K J g)
  have hM_le_Lg : scaledIntSubmodule M (standardHermitianLattice K n) ≤ LgZ := by
    rintro _ ⟨u, hu, rfl⟩ i w
    dsimp only [LinearMap.lsmul_apply]
    have hcalc : (∑ j : Fin n, algebraMap K (w.adicCompletion K) (((M : ℤ) • u) j) *
          g.1.val j i w) =
        ∑ j : Fin n, algebraMap K (w.adicCompletion K) (u j) *
          ((M : w.adicCompletion K) * g.1.val j i w) :=
      Finset.sum_congr rfl fun j _ ↦ by
        change algebraMap K (w.adicCompletion K) ((M : ℤ) • u j) * g.1.val j i w = _
        rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_natCast]; ring
    rw [hcalc]; refine sum_mem fun j _ ↦ mul_mem ?_ (hMg j i w)
    rw [(hu j).choose_spec, ← coe_algebraMap_adicCompletionIntegers_eq]; exact Subtype.prop _
  obtain ⟨_, Φ, _, _, _, hΦ_gram⟩ := exists_real_isometric_embed hpos
  have hb₀_indep_Q : LinearIndependent ℚ b₀ := by
    have hMne : (Matrix.of (Φ ∘ b₀)).det ≠ 0 := fun h0 ↦ by
      rw [hΦ_gram b₀, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at hb₀_det
      exact lt_irrefl 0 hb₀_det
    have hR : LinearIndependent ℝ (Φ ∘ b₀) :=
      ((Pi.basisFun ℝ (Fin (2 * n))).is_basis_iff_det.mpr <| by
        rw [Basis.det_apply, ← Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hMne).1
    rw [Fintype.linearIndependent_iff]; intro c hsum i
    have hΦc : ∑ j : Fin (2 * n), (c j : ℝ) • (Φ ∘ b₀) j = 0 := by
      have h1 := congrArg Φ hsum; rw [map_zero, map_sum] at h1
      exact (Finset.sum_congr rfl fun j _ ↦ by
        rw [Function.comp_apply, Rat.cast_smul_eq_qsmul ℝ, map_smul]).trans h1
    simpa using Fintype.linearIndependent_iff.mp hR (fun j ↦ (c j : ℝ)) hΦc i
  have hfr_Q : Module.finrank ℚ (Fin n → K) = 2 * n := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hdeg, mul_comm]
  let mkQBasis : ∀ (f : Fin (2 * n) → Fin n → K), LinearIndependent ℚ f →
      Basis (Fin (2 * n)) ℚ (Fin n → K) := fun f hf ↦
    Basis.mk hf (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hf, Fintype.card_fin, hfr_Q])).ge
  let B₀Q := mkQBasis b₀ hb₀_indep_Q
  have hb₀_mem : ∀ i : Fin (2 * n), b₀ i ∈ L₀Z := fun i ↦
    (SetLike.ext_iff.mp hb₀_span (b₀ i)).mp (Submodule.subset_span ⟨i, rfl⟩)
  have hb₀Z_indep : LinearIndependent ℤ (fun i : Fin (2 * n) ↦ (⟨b₀ i, hb₀_mem i⟩ : L₀Z)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hcQ : ∑ j : Fin (2 * n), (c j : ℚ) • b₀ j = 0 := by
      have hval := congrArg Subtype.val hc; rw [Submodule.coe_sum, Submodule.coe_zero] at hval
      exact (Finset.sum_congr rfl fun j _ ↦ by rw [Int.cast_smul_eq_zsmul ℚ]; rfl).trans hval
    exact_mod_cast Fintype.linearIndependent_iff.mp hb₀_indep_Q (fun j ↦ (c j : ℚ)) hcQ i
  let B₀Z : Basis (Fin (2 * n)) ℤ L₀Z := Basis.mk hb₀Z_indep <| by
    have hind : ∀ x ∈ Submodule.span ℤ (Set.range b₀), ∀ hx : x ∈ L₀Z,
        (⟨x, hx⟩ : L₀Z) ∈ Submodule.span ℤ (Set.range fun i ↦ (⟨b₀ i, hb₀_mem i⟩ : L₀Z)) :=
      fun x hx ↦ Submodule.span_induction
        (fun _ ⟨i, hi⟩ ↦ by subst hi; exact fun _ ↦ Submodule.subset_span ⟨i, rfl⟩)
        (fun _ ↦ zero_mem _)
        (fun a b ha hb iha ihb _ ↦
          add_mem (iha ((SetLike.ext_iff.mp hb₀_span a).mp ha))
            (ihb ((SetLike.ext_iff.mp hb₀_span b).mp hb)))
        (fun k a ha iha _ ↦ smul_mem _ k (iha ((SetLike.ext_iff.mp hb₀_span a).mp ha))) hx
    rintro ⟨v, hv⟩ _; exact hind v ((SetLike.ext_iff.mp hb₀_span v).mpr hv) hv
  have _ : Module.Finite ℤ L₀Z := Module.Finite.of_basis B₀Z
  have hL₀_fr : Module.finrank ℤ L₀Z = 2 * n := by
    rw [Module.finrank_eq_card_basis B₀Z, Fintype.card_fin]
  have hmulM_inj : ∀ {x y : Fin n → K}, (M : ℤ) • x = (M : ℤ) • y → x = y := fun h ↦
    funext fun i ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hM.ne' : (M : K) ≠ 0) (by
      simpa [zsmul_eq_mul] using congrFun h i)
  let mkMulM {A B : Submodule ℤ (Fin n → K)} (hAB : ∀ x ∈ A, (M : ℤ) • x ∈ B) : A →ₗ[ℤ] B :=
    { toFun := fun x ↦ ⟨(M : ℤ) • x.1, hAB x.1 x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (smul_comm _ _ _) }
  let mulM_Lg := mkMulM (A := LgZ) (B := L₀Z) fun x hx ↦ hL₃_le ⟨x, hx, rfl⟩
  let mulM_L₀ := mkMulM (A := L₀Z) (B := LgZ) fun x hx ↦ hM_le_Lg ⟨x, hx, rfl⟩
  have hmulM_Lg_inj : Function.Injective mulM_Lg := fun _ _ h ↦
    Subtype.ext (hmulM_inj (congrArg Subtype.val h))
  have hmulM_L₀_inj : Function.Injective mulM_L₀ := fun _ _ h ↦
    Subtype.ext (hmulM_inj (congrArg Subtype.val h))
  have _ : Module.Finite ℤ LgZ := Module.Finite.of_injective mulM_Lg hmulM_Lg_inj
  have _ : Module.Free ℤ LgZ := Module.free_of_finite_type_torsion_free'
  have hLg_fr : Module.finrank ℤ LgZ = 2 * n := le_antisymm
    ((LinearMap.finrank_le_finrank_of_injective hmulM_Lg_inj).trans_eq hL₀_fr)
    (hL₀_fr ▸ LinearMap.finrank_le_finrank_of_injective hmulM_L₀_inj)
  let BgZ : Basis (Fin (2 * n)) ℤ LgZ :=
    (Module.Free.chooseBasis ℤ LgZ).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hLg_fr, Fintype.card_fin]))
  let bg : Fin (2 * n) → Fin n → K := fun i ↦ (BgZ i).1
  have hbg_span : Submodule.span ℤ (Set.range bg) = LgZ := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (BgZ i).2) fun v hv ↦ ?_
    have hsum : v = ∑ i : Fin (2 * n), BgZ.repr ⟨v, hv⟩ i • bg i := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (BgZ.sum_repr ⟨v, hv⟩).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hbg_indep_Q : LinearIndependent ℚ bg := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    let d : ℕ := ∏ j : Fin (2 * n), (c j).den
    have hd_pos : 0 < d := Finset.prod_pos fun j _ ↦ (c j).pos
    let z : Fin (2 * n) → ℤ := fun j ↦ (c j).num * (d / (c j).den : ℕ)
    have hz_eq : ∀ j, (z j : ℚ) = (d : ℚ) * c j := fun j ↦ by
      dsimp only [z]; conv_rhs => rw [← Rat.num_div_den (c j)]
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) (Nat.cast_ne_zero.mpr (c j).den_nz)]; ring
    have hz_sum : ∑ j : Fin (2 * n), z j • BgZ j = 0 := Subtype.ext <| by
      rw [Submodule.coe_sum, Submodule.coe_zero]
      calc ∑ j : Fin (2 * n), z j • bg j = ∑ j : Fin (2 * n), (z j : ℚ) • bg j :=
            Finset.sum_congr rfl fun j _ ↦ (Int.cast_smul_eq_zsmul ℚ _ _).symm
        _ = (d : ℚ) • ∑ j : Fin (2 * n), c j • bg j := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hz_eq, mul_smul]
        _ = 0 := by rw [hc, smul_zero]
    have hz0 := Fintype.linearIndependent_iff.mp BgZ.linearIndependent z hz_sum i
    have hi := hz_eq i; rw [hz0, Int.cast_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (Nat.cast_ne_zero.mpr hd_pos.ne')
  let BgQ := mkQBasis bg hbg_indep_Q
  let b3 : Fin (2 * n) → Fin n → K := fun i ↦ (M : ℚ) • bg i
  have hb3_indep_Q : LinearIndependent ℚ b3 := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hc' : ∑ j : Fin (2 * n), ((M : ℚ) * c j) • bg j = 0 := by
      rw [← hc]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [b3]; rw [smul_smul, mul_comm]
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hbg_indep_Q _ hc' i)).resolve_left
      (Nat.cast_ne_zero.mpr hM.ne')
  let B3Q := mkQBasis b3 hb3_indep_Q
  have hB₀Q_apply : ∀ i, B₀Q i = b₀ i := fun i ↦ by simp [B₀Q, mkQBasis]
  have hBgQ_apply : ∀ i, BgQ i = bg i := fun i ↦ by simp [BgQ, mkQBasis]
  have hB3Q_apply : ∀ i, B3Q i = b3 i := fun i ↦ by simp [B3Q, mkQBasis]
  have hL₀_cl : L₀Z.toAddSubgroup = AddSubgroup.closure (Set.range B₀Q) := by
    rw [congrArg Set.range (funext hB₀Q_apply), ← toAddSubgroup_span_int, hb₀_span]
  have hL₃_cl : L₃Z.toAddSubgroup = AddSubgroup.closure (Set.range B3Q) := by
    rw [congrArg Set.range (funext hB3Q_apply), ← toAddSubgroup_span_int]
    have hb3_eq : ∀ i, b3 i = (M : ℤ) • bg i := fun i ↦ by
      dsimp only [b3]; rw [show (M : ℚ) = ((M : ℤ) : ℚ) by norm_cast, Int.cast_smul_eq_zsmul]
    rw [show Submodule.span ℤ (Set.range b3) = L₃Z from
      le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨bg i, (BgZ i).2, (hb3_eq i).symm⟩)
        fun _ ⟨u, hu, huv⟩ ↦ huv ▸ Submodule.span_induction
          (fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span ⟨i, hb3_eq i⟩) (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [LinearMap.map_add]; exact add_mem ha hb)
          (fun k _ _ ha ↦ by rw [LinearMap.map_smul]; exact smul_mem _ k ha)
          ((SetLike.ext_iff.mp hbg_span u).mpr hu)]
  have hdet_03 : |B₀Q.det B3Q| = (M : ℚ) ^ (2 * n) := by
    have h := AddSubgroup.relIndex_eq_abs_det L₃Z.toAddSubgroup L₀Z.toAddSubgroup hL₃_le B3Q B₀Q
      hL₃_cl hL₀_cl
    rw [hrel_L₀, Nat.cast_pow] at h; exact h.symm
  have hdet_g3 : BgQ.det B3Q = (M : ℚ) ^ (2 * n) := by
    have hto : BgQ.toMatrix B3Q = (M : ℚ) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ) := by
      ext i j; rw [Basis.toMatrix_apply, hB3Q_apply, show b3 j = (M : ℚ) • BgQ j from by
        rw [hBgQ_apply], map_smul, Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : j = i <;> [ (subst hij; simp [Matrix.one_apply_eq]);
        simp [hij, Matrix.one_apply_ne (Ne.symm hij)] ]
    rw [Basis.det_apply, hto, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hdet_0g : |B₀Q.det BgQ| = 1 := by
    have hmul : B₀Q.det B3Q = B₀Q.det BgQ * BgQ.det B3Q := by
      simp only [Basis.det_apply]; rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix]
    rw [hmul, abs_mul, hdet_g3, abs_of_pos (a := (M : ℚ) ^ (2 * n))
      (pow_pos (Nat.cast_pos.mpr hM) (2 * n))] at hdet_03
    exact mul_right_cancel₀ (pow_ne_zero (2 * n) (Nat.cast_ne_zero.mpr hM.ne'))
      (hdet_03.trans (one_mul _).symm)
  have hgram_eq : (hermitianRealGram J τ bg).det = (hermitianRealGram J τ b₀).det := by
    have hΦ_mat : Matrix.of (Φ ∘ bg) =
        ((B₀Q.toMatrix BgQ)ᵀ).map (algebraMap ℚ ℝ) * Matrix.of (Φ ∘ b₀) := by
      ext i j
      have hbg_eq : bg i = ∑ k : Fin (2 * n), (B₀Q.toMatrix BgQ k i) • b₀ k := by
        rw [← hBgQ_apply i, ← B₀Q.sum_repr (BgQ i)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hB₀Q_apply, Basis.toMatrix_apply]
      change Φ (bg i) j = _
      rw [hbg_eq, map_sum, Finset.sum_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, Pi.smul_apply, Rat.smul_def, Matrix.map_apply, Matrix.transpose_apply]; rfl
    have hmap_det : (((B₀Q.toMatrix BgQ)ᵀ).map (algebraMap ℚ ℝ)).det =
        algebraMap ℚ ℝ (B₀Q.det BgQ) := by
      rw [Basis.det_apply, ← Matrix.det_transpose (B₀Q.toMatrix BgQ)]
      simpa only [RingHom.mapMatrix_apply] using
        (RingHom.map_det (algebraMap ℚ ℝ) (B₀Q.toMatrix BgQ)ᵀ).symm
    rw [hΦ_gram bg, hΦ_gram b₀, hΦ_mat, Matrix.transpose_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, hmap_det]
    have hsq : ((algebraMap ℚ ℝ) (B₀Q.det BgQ)) ^ 2 = 1 := by
      rw [← map_pow, show (B₀Q.det BgQ) ^ 2 = 1 by rw [← sq_abs, hdet_0g, one_pow], map_one]
    calc _ = (algebraMap ℚ ℝ (B₀Q.det BgQ)) ^ 2 *
            ((Matrix.of (Φ ∘ b₀)).det * (Matrix.of (Φ ∘ b₀)).det) := by ring
      _ = _ := by rw [hsq, one_mul, Matrix.det_mul, Matrix.det_transpose]
  exact ⟨bg, hbg_span, hgram_eq ▸ hb₀_det, hgram_eq ▸ hb₀_cov⟩

private lemma adelicLattice_le_imp_inv_mul_int {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    {g₁ g₂ : finiteAdelicUnitary K J} (hle : adelicLattice K J g₁ ≤ adelicLattice K J g₂) :
    ∀ i j (w₀ : HeightOneSpectrum (𝓞 K)),
      (g₁⁻¹ * g₂).1.val i j w₀ ∈ w₀.adicCompletionIntegers K := by
  classical
  intro i₀ j₀ w₀
  let a : (Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → FiniteAdeleRing (𝓞 K) K :=
    Sum.elim (fun p ↦ g₁.1.val p.1 p.2)
      (Sum.elim (fun p ↦ (g₁.1⁻¹).val p.1 p.2) (fun p ↦ (g₁⁻¹ * g₂).1.val p.1 p.2))
  obtain ⟨M, hM, hS₀, hmul, hout⟩ := exists_clear_den_finset a {w₀}
  have hw₀M : w₀ ∈ primesDividing K M := hS₀ (Finset.mem_singleton_self w₀)
  have hM3_pos : 0 < M ^ 3 := pow_pos hM 3
  have hprimes3 : primesDividing K (M ^ 3) = primesDividing K M := by
    ext w; rw [mem_primesDividing_iff K hM3_pos, mem_primesDividing_iff K hM, Nat.cast_pow]
    exact ⟨fun h ↦ w.isPrime.mem_of_pow_mem 3 h, fun h ↦ by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; exact Ideal.mul_mem_left _ _ h⟩
  let eCRT := ringOfIntegersQuotientEquivPiLocal K hM3_pos
  let target (j : Fin n) (w : primesDividing K (M ^ 3)) : w.1.adicCompletionIntegers K :=
    if w.1 = w₀ then
      ⟨(M : w.1.adicCompletion K) * (g₁.1⁻¹).val i₀ j w.1, hmul (Sum.inr (Sum.inl (i₀, j))) w.1⟩
    else 0
  choose y hy using fun j : Fin n ↦
    Ideal.Quotient.mk_surjective (eCRT.symm fun w ↦
      Ideal.Quotient.mk (Ideal.span {((M ^ 3 : ℕ) : w.1.adicCompletionIntegers K)}) (target j w))
  have hy_mod : ∀ (j : Fin n) (w : primesDividing K (M ^ 3)),
      algebraMap (𝓞 K) (w.1.adicCompletionIntegers K) (y j) - target j w ∈
        Ideal.span {((M ^ 3 : ℕ) : w.1.adicCompletionIntegers K)} := fun j w ↦ by
    have h1 := congrFun (congrArg eCRT (hy j)) w
    rw [RingEquiv.apply_symm_apply, ringOfIntegersQuotientEquivPiLocal_mk] at h1
    exact Ideal.Quotient.eq.mp h1
  let v : Fin n → K := fun j ↦ (M : K)⁻¹ * (y j : K)
  have hv_w0_approx : ∀ a : Fin n, ∃ t : w₀.adicCompletionIntegers K,
      (∑ j : Fin n, algebraMap K (w₀.adicCompletion K) (v j) * g₁.1.val j a w₀) =
        (1 : Matrix (Fin n) (Fin n) (w₀.adicCompletion K)) i₀ a +
          (M : w₀.adicCompletion K) * (t : w₀.adicCompletion K) := fun a ↦ by
    have hM_neW : (M : w₀.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    choose r hr using fun j : Fin n ↦
      Ideal.mem_span_singleton.mp (hy_mod j ⟨w₀, hprimes3.symm ▸ hw₀M⟩)
    have hvy : ∀ j : Fin n, algebraMap K (w₀.adicCompletion K) (v j) =
        (g₁.1⁻¹).val i₀ j w₀ + ((M ^ 2 : ℕ) : w₀.adicCompletion K) * (r j : w₀.adicCompletion K) :=
      fun j ↦ by
        have hj := congrArg (w₀.adicCompletionIntegers K).subtype (hr j)
        rw [map_sub, map_mul, map_natCast,
          show (w₀.adicCompletionIntegers K).subtype (algebraMap (𝓞 K) _ (y j)) =
            algebraMap K (w₀.adicCompletion K) (y j : K) from
            coe_algebraMap_adicCompletionIntegers_eq w₀ (y j),
          show (w₀.adicCompletionIntegers K).subtype (target j ⟨w₀, hprimes3.symm ▸ hw₀M⟩) =
            (M : w₀.adicCompletion K) * (g₁.1⁻¹).val i₀ j w₀ by simp [target]] at hj
        dsimp only [v]; rw [map_mul, map_inv₀, map_natCast,
          show algebraMap K (w₀.adicCompletion K) (y j : K) =
              (M : w₀.adicCompletion K) * (g₁.1⁻¹).val i₀ j w₀ +
                ((M ^ 3 : ℕ) : w₀.adicCompletion K) * (r j : w₀.adicCompletion K) by
            change algebraMap K (w₀.adicCompletion K) (y j : K) -
                (M : w₀.adicCompletion K) * (g₁.1⁻¹).val i₀ j w₀ =
              ((M ^ 3 : ℕ) : w₀.adicCompletion K) * (r j : w₀.adicCompletion K) at hj
            linear_combination hj, mul_add, inv_mul_cancel_left₀ hM_neW, Nat.cast_pow, Nat.cast_pow,
          show (M : w₀.adicCompletion K) ^ 3 = (M : w₀.adicCompletion K) *
            (M : w₀.adicCompletion K) ^ 2 by ring, ← mul_assoc, inv_mul_cancel_left₀ hM_neW]
    let t : w₀.adicCompletionIntegers K :=
      ∑ j : Fin n, r j * ⟨(M : w₀.adicCompletion K) * g₁.1.val j a w₀, hmul (Sum.inl (j, a)) w₀⟩
    refine ⟨t, ?_⟩
    simp_rw [hvy, add_mul, Finset.sum_add_distrib, eval_inv_mul_sum g₁ w₀ i₀ a]
    congr 1; change _ = (M : w₀.adicCompletion K) * (w₀.adicCompletionIntegers K).subtype t
    dsimp only [t]; rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]; change _ = (M : w₀.adicCompletion K) *
      ((r j : w₀.adicCompletion K) * ((M : w₀.adicCompletion K) * g₁.1.val j a w₀))
    rw [Nat.cast_pow]; ring
  have hv_mem : v ∈ adelicLattice K J g₁ := fun a w ↦ by
    by_cases hwM : w ∈ primesDividing K M
    · by_cases hww0 : w = w₀
      · subst hww0; obtain ⟨t, ht⟩ := hv_w0_approx a; rw [ht]
        refine add_mem ?_ (mul_mem (natCast_mem _ M) t.2)
        by_cases hia : i₀ = a <;> [ (subst hia; simp [Matrix.one_apply_eq]); simp [hia] ]
      · have hM_neW : (M : w.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        choose r hr using fun j : Fin n ↦
          Ideal.mem_span_singleton.mp (hy_mod j ⟨w, hprimes3.symm ▸ hwM⟩)
        have hcalc : (∑ j : Fin n, algebraMap K (w.adicCompletion K) (v j) * g₁.1.val j a w) =
            ∑ j : Fin n, (M : w.adicCompletion K) * (r j : w.adicCompletion K) *
              ((M : w.adicCompletion K) * g₁.1.val j a w) := Finset.sum_congr rfl fun j _ ↦ by
          have hj := congrArg (w.adicCompletionIntegers K).subtype (hr j)
          rw [map_sub, map_mul, map_natCast,
            show (w.adicCompletionIntegers K).subtype (target j ⟨w, hprimes3.symm ▸ hwM⟩) = 0 by
              simp [target, hww0], sub_zero,
            show (w.adicCompletionIntegers K).subtype (algebraMap (𝓞 K) _ (y j)) =
              algebraMap K (w.adicCompletion K) (y j : K) from
              coe_algebraMap_adicCompletionIntegers_eq w (y j)] at hj
          dsimp only [v]; rw [map_mul, map_inv₀, map_natCast,
            show algebraMap K (w.adicCompletion K) (y j : K) =
              ((M ^ 3 : ℕ) : w.adicCompletion K) * (r j : w.adicCompletion K) from hj, Nat.cast_pow]
          field_simp [hM_neW]
        rw [hcalc]
        exact sum_mem fun j _ ↦
          mul_mem (mul_mem (natCast_mem _ M) (r j).2) (hmul (Sum.inl (j, a)) w)
    · refine sum_mem fun j _ ↦ mul_mem ?_ (hout w hwM (Sum.inl (j, a)))
      dsimp only [v]
      rw [map_mul, map_inv₀, map_natCast, ← coe_algebraMap_adicCompletionIntegers_eq]
      exact mul_mem (inv_natCast_mem_of_notMem_primesDividing hM hwM) (Subtype.prop _)
  have hv_g2 : (∑ j : Fin n, algebraMap K (w₀.adicCompletion K) (v j) * g₂.1.val j j₀ w₀) ∈
      w₀.adicCompletionIntegers K := (hle hv_mem) j₀ w₀
  choose t ht using hv_w0_approx
  have hsplit : (∑ j : Fin n, algebraMap K (w₀.adicCompletion K) (v j) * g₂.1.val j j₀ w₀) =
      (g₁⁻¹ * g₂).1.val i₀ j₀ w₀ +
        ∑ a : Fin n, (t a : w₀.adicCompletion K) *
          ((M : w₀.adicCompletion K) * (g₁⁻¹ * g₂).1.val a j₀ w₀) := by
    have hg2 : g₁ * (g₁⁻¹ * g₂) = g₂ := by group
    conv_lhs => rw [← hg2]
    rw [vecMul_eval_mul]; simp_rw [ht, add_mul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (sum_one_row_mul i₀ _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [eq_sub_of_add_eq hsplit.symm]
  exact sub_mem hv_g2 (sum_mem fun a _ ↦ mul_mem (t a).2 (hmul (Sum.inr (Sum.inr (a, j₀))) w₀))

/-- **Lattice-Equality Rigidity**: if $L(g_1) = L(g_2)$, then $g_1^{-1} g_2 \in K(1)$. -/
theorem adelicLattice_eq_imp_inv_mul_mem_levelOne {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    {g₁ g₂ : finiteAdelicUnitary K J} (heq : adelicLattice K J g₁ = adelicLattice K J g₂) :
    g₁⁻¹ * g₂ ∈ unitaryLevelOneSubgroup K J :=
  (mem_unitaryLevelOneSubgroup_iff K J _).mpr ⟨adelicLattice_le_imp_inv_mul_int heq.le,
    fun i j w ↦ by
      have hinv : ((g₁⁻¹ * g₂).1⁻¹ : GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) = (g₂⁻¹ * g₁).1 := by
        change ((g₁⁻¹ * g₂)⁻¹).1 = _; rw [_root_.mul_inv_rev, inv_inv]
      rw [hinv]; exact adelicLattice_le_imp_inv_mul_int heq.symm.le i j w⟩

/-- Canonical map from level-$1$ double cosets
$\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / K(1)$ into
`HermitianLatticeIsometryClass J τ m D`. -/
def adelicLatticeClassMap (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef)
    {m : ℕ} {D : ℝ} (hstd : IsBoundedHermitianLattice J τ m D (standardHermitianLattice K n)) :
    DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range (unitaryLevelOneSubgroup K J) →
      HermitianLatticeIsometryClass J τ m D :=
  Quotient.lift (fun g ↦ Quotient.mk (hermitianLatticeIsometrySetoid J τ m D)
      ⟨adelicLattice K J g, isBoundedHermitianLattice_adelicLattice hdeg hpos hstd g⟩)
    fun g₁ g₂ ⟨_, ⟨γ, rfl⟩, k, hk, hEq⟩ ↦ Quotient.sound <| by
      change IsHermitianLatticeIsometric K J (adelicLattice K J g₁) (adelicLattice K J g₂)
      rw [hEq, adelicLattice_mul_right_mem_levelOne J _ hk]
      exact (isHermitianLatticeIsometric_equivalence J).symm
        (isHermitianLatticeIsometric_adelicLattice_mul_left J γ g₁)

/-- **Injectivity of the Adelic Lattice Class Map**: distinct level-$1$ double cosets yield
non-isometric Hermitian $\mathcal{O}_K$-lattices. -/
theorem adelicLatticeClassMap_injective (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef)
    {m : ℕ} {D : ℝ} (hstd : IsBoundedHermitianLattice J τ m D (standardHermitianLattice K n)) :
    Function.Injective (adelicLatticeClassMap hdeg hpos hstd) := fun q₁ q₂ heq ↦ by
  refine Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ h ↦ ?_) heq
  obtain ⟨γ, hγ⟩ := Quotient.exact h
  change (adelicLattice K J g₁).map _ = adelicLattice K J g₂ at hγ
  have hmem_map : ∀ (L : Submodule (𝓞 K) (Fin n → K)) (v : Fin n → K),
      v ∈ L ↔ v ᵥ* γ.1.val ∈ L.map
        ((unitaryRowLinearEquiv K J γ).toLinearMap.restrictScalars (𝓞 K)) := fun L v ↦ by
    rw [Submodule.mem_map]
    refine ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨u, hu, huv⟩ ↦ ?_⟩
    have hvu : u = v := by
      simpa [Matrix.vecMul_vecMul, Subgroup.coe_inv] using congrArg (· ᵥ* (γ⁻¹).1.val) huv
    rwa [← hvu]
  have hlat_eq : adelicLattice K J g₁ = adelicLattice K J (cmRatToFiniteAdelicU K J γ * g₂) := by
    ext v
    rw [hmem_map, hγ, ← adelicLattice_map_unitaryRowLinearEquiv J γ g₂, ← hmem_map]
  have hk : g₁⁻¹ * (cmRatToFiniteAdelicU K J γ * g₂) ∈ unitaryLevelOneSubgroup K J :=
    adelicLattice_eq_imp_inv_mul_mem_levelOne hlat_eq
  refine Quotient.sound ⟨(cmRatToFiniteAdelicU K J γ)⁻¹,
    ⟨γ⁻¹, map_inv (cmRatToFiniteAdelicU K J) γ⟩, _, hk, ?_⟩
  group

end BoundednessAndInjectivity

/-! ### 3. Unconditional Double-Coset Finiteness, Class Numbers, and Gaussian Rank-1 Witness -/

section UnconditionalFiniteness

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

/-- **Unconditional Level-1 Double-Coset Finiteness** (via positive-definiteness at one complex
embedding $\tau$): holds for all ranks $n \in \mathbb{N}$ (including $n = 0$). -/
theorem finite_doubleCosetQuotient_unitaryLevelOne_of_posDef (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef) :
    Finite (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range
      (unitaryLevelOneSubgroup K J)) := by
  obtain ⟨m, D, hm, hD, hstd⟩ := exists_standardHermitianLattice_mem_bounded hdeg hpos
  have _ := finite_hermitianLatticeIsometryClass hdeg hpos hm hD
  exact Finite.of_injective (adelicLatticeClassMap hdeg hpos hstd)
    (adelicLatticeClassMap_injective hdeg hpos hstd)
/-- **Unconditional Level-1 Double-Coset Finiteness for Totally Definite Unitary Groups**
(Borel 1963; Shimura 1964; Gross 1999): for every imaginary quadratic CM field $K$ and every
totally definite Hermitian matrix $J \in M_n(K)$,
$\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / K(1)$ is finite. -/
theorem finite_doubleCosetQuotient_unitaryLevelOne (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : IsTotallyDefiniteHermitianMatrix J) :
    Finite (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range
      (unitaryLevelOneSubgroup K J)) :=
  let ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  finite_doubleCosetQuotient_unitaryLevelOne_of_posDef hdeg (hJ.2.2.2 τ)
/-- **Unconditional Congruence-Level Double-Coset Finiteness** (via positive-definiteness at one
embedding $\tau$): holds for every rank $n \in \mathbb{N}$ (including $n = 0$), level $N > 0$, and
intermediate subgroup $K(N) \le U \le K(1)$. -/
theorem finite_doubleCosetQuotient_of_unitaryPrincipalCongruence_le_of_posDef
    (hdeg : Module.finrank ℚ K = 2) {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ}
    (hpos : (J.map τ).PosDef) {N : ℕ} (hN : 0 < N) {U : Subgroup (finiteAdelicUnitary K J)}
    (hKU : unitaryPrincipalCongruence K J N ≤ U) (_hUK : U ≤ unitaryLevelOneSubgroup K J) :
    Finite (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range U) :=
  let _ := finite_doubleCosetQuotient_of_relIndex_ne_zero _
    (unitaryPrincipalCongruence_le_levelOne K J N)
    (relIndex_unitaryPrincipalCongruence_le_universal K J hN).2
    (finite_doubleCosetQuotient_unitaryLevelOne_of_posDef hdeg hpos)
  Finite.of_surjective (doubleCosetLevelProj _ hKU) (doubleCosetLevelProj_surjective _ hKU)
/-- **Unconditional Congruence-Level Double-Coset Finiteness**: for every imaginary quadratic CM
field $K$, totally definite $J$, level $N > 0$, and intermediate subgroup
$K(N) \le U \le K(1)$, the double-coset quotient
$\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / U$ is finite. -/
theorem finite_doubleCosetQuotient_of_unitaryPrincipalCongruence_le
    (hdeg : Module.finrank ℚ K = 2) {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    (hJ : IsTotallyDefiniteHermitianMatrix J) {N : ℕ} (hN : 0 < N)
    {U : Subgroup (finiteAdelicUnitary K J)}
    (hKU : unitaryPrincipalCongruence K J N ≤ U) (hUK : U ≤ unitaryLevelOneSubgroup K J) :
    Finite (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range U) :=
  let ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  finite_doubleCosetQuotient_of_unitaryPrincipalCongruence_le_of_posDef hdeg (hJ.2.2.2 τ) hN hKU hUK
variable (K) in
/-- Level-$1$ definite unitary class number
$h(K, J) = |\mathrm{U}(J)(K) \backslash \mathrm{U}(J)(\mathbb{A}_{K, f}) / K(1)|$. -/
@[expose] def unitaryClassNumber {n : ℕ} (J : Matrix (Fin n) (Fin n) K) : ℕ :=
  Nat.card (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range (unitaryLevelOneSubgroup K J))
/-- Positivity of the level-$1$ definite unitary class number ($h(K, J) \ge 1$) under
positive-definiteness at one embedding $\tau$. -/
theorem unitaryClassNumber_pos_of_posDef (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef) :
    0 < unitaryClassNumber K J := by
  have _ := finite_doubleCosetQuotient_unitaryLevelOne_of_posDef hdeg hpos
  have _ : Nonempty (DoubleCosetQuotient (cmRatToFiniteAdelicU K J).range
      (unitaryLevelOneSubgroup K J)) := ⟨DoubleCosetQuotient.mk _ _ 1⟩
  exact Nat.card_pos
/-- Positivity of the level-$1$ definite unitary class number ($h(K, J) \ge 1$). -/
theorem unitaryClassNumber_pos (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : IsTotallyDefiniteHermitianMatrix J) :
    0 < unitaryClassNumber K J :=
  let ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  unitaryClassNumber_pos_of_posDef hdeg (hJ.2.2.2 τ)
/-- The identity matrix $I_n$ over $\mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$ is
positive-definite at every complex embedding for every rank $n \in \mathbb{N}$. -/
theorem posDef_one_gaussianRat (n : ℕ) (τ : CyclotomicField 4 ℚ →+* ℂ) :
    ((1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)).map τ).PosDef := by
  rw [show (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)).map τ =
      Matrix.diagonal (fun _ : Fin n ↦ (1 : ℂ)) from
    Matrix.ext fun i j ↦ by by_cases hij : i = j <;> [ (subst hij; simp); simp [hij] ]]
  exact Matrix.PosDef.diagonal fun _ ↦ zero_lt_one
/-- For every rank $n \ge 1$, the identity matrix $I_n$ over $\mathbb{Q}(i)$ is totally definite
Hermitian. -/
theorem isTotallyDefiniteHermitianMatrix_one_gaussianRat {n : ℕ} (hn : 1 ≤ n) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    IsTotallyDefiniteHermitianMatrix
      (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)) := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  exact ⟨hn, Matrix.conjTranspose_one, by simp, posDef_one_gaussianRat n⟩
/-- **Exact Gaussian Rank-1 Class Number**: $h(\mathbb{Q}(i), I_1) = 1$. -/
theorem unitaryClassNumber_gaussianRat_one_eq_one :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    unitaryClassNumber (CyclotomicField 4 ℚ)
      (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)) = 1 := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  have hdeg : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by norm_num)),
      show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  obtain ⟨τ⟩ := (inferInstance : Nonempty (CyclotomicField 4 ℚ →+* ℂ))
  obtain ⟨hJ_td, hτ_data⟩ := gaussianRat_unimodular_rankOne_classNumber_eq_one
  obtain ⟨hstd, _, hcard1⟩ := hτ_data τ
  have _ : Finite (HermitianLatticeIsometryClass
      (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)) τ 1 1) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hle : unitaryClassNumber (CyclotomicField 4 ℚ)
      (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)) ≤ 1 :=
    (Nat.card_le_card_of_injective _
      (adelicLatticeClassMap_injective hdeg (posDef_one_gaussianRat 1 τ) hstd)).trans_eq hcard1
  have hpos_card := unitaryClassNumber_pos hdeg hJ_td
  omega

end UnconditionalFiniteness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
