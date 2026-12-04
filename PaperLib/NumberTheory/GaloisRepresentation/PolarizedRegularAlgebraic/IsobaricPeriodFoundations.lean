/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.AutomorphicCarriers
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.CrystallineAdmissible.UnramifiedGaloisDescent
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.TiltingWittTheta
public import PaperLib.NumberTheory.GaloisRepresentation.CompatibleSystem
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import PaperLib.RingTheory.Frobenius.Arithmetic
public import PaperLib.RingTheory.Perfectoid.DeRhamPeriod
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.Padics.AlgebraicClosure

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Regular Hodge--Tate Weights, Fontaine Period Units, and Kummer--Cyclotomic Foundations

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), strictly below
`PaperLib.NumberTheory.Automorphic.PolarizedGalois`, this module develops the algebraic,
$p$-adic Hodge-theoretic, and Kummer--cyclotomic foundations for all-rank ($n \ge 1$) polarized
regular $C$-algebraic Galois representations over CM number fields (Clozel--Harris--Taylor 2008;
Shin 2011; Fontaine 1994; Serre 1968), corresponding to `IsobaricPeriodFoundations.tex`
(`\label{sec:pra-ipf-overview}`):
- `\label{def:pra-ipf-weights-diag}`: `labeledHodgeWeight`, `labeledHodgeWeight_apply`,
  `symmetricLadderWeight`, `symmetricLadderWeight_apply`, `pelDiagUnitsHom`,
  `pelDiagUnitsHom_apply`, `pelMatrixRep`, `pelMatrixRep_apply`, `ConjSelfDualSatake`.
- `\label{thm:pra-ipf-hodge-semisimple}`: `conjSelfDualSatake_iff`, `strictAnti_labeledHodgeWeight`,
  `injective_labeledHodgeWeight`, `labeledHodgeWeight_conj_rev_add`,
  `isRegularCAlgebraicWeight_symmetricLadderWeight`, `strictAnti_symmetricLadderWeight`,
  `map_diagonalGL_units`, `diagonalGL_mul_units`, `isSemisimple_pelDiagUnitsHom`.
- `\label{def:pra-ipf-local-decomp-kummer}`: `pelLocalDecompGroup`, `pelLocalDecompToGlobal`,
  `pelLocalDecompRep`, `pelLocalDecompRep_apply`, `kummerQuadSignChar`, `kummerRamifiedFinset`,
  `kummerRamifiedFinset_one`.
- `\label{thm:pra-ipf-fontaine-admissibility}`: `pelLocalDecompFixesEmbedding`,
  `localCyclotomicCharacter_pelLocalDecompToGlobal`,
  `cyclotomicCharacterPow_pelLocalDecompToGlobal`,
  `fontaineThetaDeRhamField_bDeRhamPlusGaloisEquiv`, `exists_padicBDeRham_cyclotomic_unit`,
  `exists_bDeRham_rat_quadratic_kummer_unit`, `isPeriodAdmissible_of_semilinear_trivialization`,
  `isPeriodAdmissible_pelLocalDecompRep_of_diagUnits`.
- `\label{thm:pra-ipf-kummer-cyclotomic-frob}`: `exists_root_kummerQuadSignChar`,
  `kummerQuadSignChar_one_eq_one`, `continuous_kummerQuadSignChar`, `kummerQuadSignChar_cmConj`,
  `mem_kummerRamifiedFinset_iff`, `inertia_le_ker_localCyclotomicCharacter`,
  `coe_cyclotomicCharacterPow_of_isArithFrobAt`.
-/

public noncomputable section

open Complex Ideal IsDedekindDomain Matrix NumberField Polynomial PaperLib.AutomorphicForm
open TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped BigOperators ComplexConjugate PaperLib.FontaineTheory.DeRhamValuation
open scoped PaperLib.FontaineTheory.UnramifiedGaloisDescent MatrixGroups NumberField nonZeroDivisors
open scoped Pointwise TensorProduct Topology

namespace PaperLib

/-! ### 1. Labeled Hodge--Tate Combinatorics, Symmetric Ladders, and Diagonal Semisimplicity -/

section WeightsAndDiagonalFoundations

/-- Labeled $\ell$-adic Hodge--Tate weight $w_{\tau, k} = a_\tau(k) + (n - 1 - k)$ attached to an
algebraic weight $a : (E \to+* \mathbb{C}) \to \mathrm{Fin}\,n \to \mathbb{Z}$. -/
@[expose] def labeledHodgeWeight {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) : ℤ :=
  a τ k + ((n : ℤ) - 1 - (k.1 : ℤ))

/-- Definitional coordinate formula for `labeledHodgeWeight`. -/
@[simp]
theorem labeledHodgeWeight_apply {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) :
    labeledHodgeWeight a τ k = a τ k + ((n : ℤ) - 1 - (k.1 : ℤ)) :=
  rfl

/-- Every `IsRegularCAlgebraicWeight` induces strictly decreasing (`StrictAnti`) labeled
Hodge--Tate weights across `Fin n`. -/
theorem strictAnti_labeledHodgeWeight {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a) (τ : E →+* ℂ) :
    StrictAnti (labeledHodgeWeight a τ) := by
  obtain ⟨hant, _⟩ := (isRegularCAlgebraicWeight_iff a).mp ha
  intro i j hij
  have hij_a : a τ j ≤ a τ i := hant τ hij.le
  have hij_z : (i.1 : ℤ) < (j.1 : ℤ) := Nat.cast_lt.mpr hij
  dsimp only [labeledHodgeWeight]
  linarith

/-- Pairwise distinctness (`Function.Injective`) of `labeledHodgeWeight a τ` for every regular
$C$-algebraic weight `a`. -/
theorem injective_labeledHodgeWeight {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a) (τ : E →+* ℂ) :
    Function.Injective (labeledHodgeWeight a τ) :=
  (strictAnti_labeledHodgeWeight ha τ).injective

/-- Conjugate-reversal symmetry of `labeledHodgeWeight` for any regular $C$-algebraic weight `a`:
$w_{\bar\tau, n - 1 - k} + w_{\tau, k} = n - 1$. -/
theorem labeledHodgeWeight_conj_rev_add {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (k : Fin n) :
    labeledHodgeWeight a ((starRingEnd ℂ).comp τ) k.rev +
      labeledHodgeWeight a τ k = (n : ℤ) - 1 := by
  have hcsd := ((isRegularCAlgebraicWeight_iff a).mp ha).2 τ k
  dsimp only [labeledHodgeWeight]
  rw [Fin.val_rev]
  have hk_lt : k.1 < n := k.2
  omega

/-- Parametric all-rank symmetric ladder weight $a_\tau(k) = m \cdot (n - 1 - 2k)$ ($m \in
\mathbb{N}$), equal to $0$ at $m = 0$ and strictly decreasing with step $2m$ for all $m \ge 1$. -/
@[expose] def symmetricLadderWeight (E : Type*) [Field E] (n m : ℕ) :
    (E →+* ℂ) → Fin n → ℤ :=
  fun _ k ↦ (m : ℤ) * ((n : ℤ) - 1 - 2 * (k.1 : ℤ))

/-- Coordinate evaluation of `symmetricLadderWeight`. -/
@[simp]
theorem symmetricLadderWeight_apply (E : Type*) [Field E] (n m : ℕ)
    (τ : E →+* ℂ) (k : Fin n) :
    symmetricLadderWeight E n m τ k = (m : ℤ) * ((n : ℤ) - 1 - 2 * (k.1 : ℤ)) :=
  rfl

/-- `symmetricLadderWeight E n m` satisfies `IsRegularCAlgebraicWeight` for all $n, m \in
\mathbb{N}$. -/
theorem isRegularCAlgebraicWeight_symmetricLadderWeight (E : Type*) [Field E] (n m : ℕ) :
    IsRegularCAlgebraicWeight (symmetricLadderWeight E n m) := by
  rw [isRegularCAlgebraicWeight_iff]
  refine ⟨fun _ i j hij ↦ ?_, fun _ k ↦ ?_⟩
  · dsimp only [symmetricLadderWeight]
    nlinarith [Int.ofNat_le.mpr hij, Int.natCast_nonneg m]
  · dsimp only [symmetricLadderWeight]
    rw [Fin.val_rev]
    have hk_lt : k.1 < n := k.2
    have hrev_z : (((n - (k.1 + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - (k.1 : ℤ) := by omega
    rw [hrev_z]
    ring

/-- Strict antitonicity of `symmetricLadderWeight E n m τ` whenever $1 \le m$. -/
theorem strictAnti_symmetricLadderWeight (E : Type*) [Field E] (n : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (τ : E →+* ℂ) :
    StrictAnti (symmetricLadderWeight E n m τ) := by
  intro i j hij
  rw [symmetricLadderWeight_apply, symmetricLadderWeight_apply]
  nlinarith [Int.ofNat_lt.mpr hij, Int.ofNat_le.mpr hm]

/-- Ring-homomorphism functoriality of `AutomorphicForm.diagonalGL`. -/
theorem map_diagonalGL_units {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (d : Fin n → Rˣ) :
    Matrix.GeneralLinearGroup.map φ (diagonalGL d) =
      diagonalGL (fun k ↦ Units.map φ.toMonoidHom (d k)) := by
  apply Units.ext
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [coe_diagonalGL]
  · simp [coe_diagonalGL, Matrix.diagonal_apply_ne _ hij]

/-- Multiplicativity of `AutomorphicForm.diagonalGL` under coordinatewise unit multiplication. -/
theorem diagonalGL_mul_units {R : Type*} [CommRing R] {n : ℕ} (d₁ d₂ : Fin n → Rˣ) :
    diagonalGL d₁ * diagonalGL d₂ = diagonalGL (fun k ↦ d₁ k * d₂ k) := by
  apply Units.ext
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [coe_diagonalGL]
  · simp [coe_diagonalGL, Matrix.diagonal_apply_ne _ hij]

/-- Diagonal $\mathrm{GL}_n(R)$-valued group homomorphism assembled from $n$ characters
$c_k : G \to R^\times$. -/
@[expose] def pelDiagUnitsHom {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (c : Fin n → G →* Rˣ) : G →* GL (Fin n) R where
  toFun g := diagonalGL (fun k : Fin n ↦ c k g)
  map_one' := by
    apply Units.ext
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  map_mul' g₁ g₂ := by
    rw [diagonalGL_mul_units]
    congr 1
    funext k
    exact map_mul (c k) g₁ g₂

/-- Pointwise evaluation of `pelDiagUnitsHom`. -/
@[simp]
theorem pelDiagUnitsHom_apply {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (c : Fin n → G →* Rˣ) (g : G) :
    pelDiagUnitsHom c g = diagonalGL (fun k : Fin n ↦ c k g) :=
  rfl

/-- Canonical $k$-linear representation on $k^n$ (`Fin n → k`) attached to a matrix group
homomorphism $\rho : G \to \mathrm{GL}_n(k)$. -/
@[expose] def pelMatrixRep {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) : Representation k G (Fin n → k) where
  toFun g := Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) k)
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Matrix.toLin'_mul]

/-- Pointwise matrix-vector evaluation of `pelMatrixRep`. -/
@[simp]
theorem pelMatrixRep_apply {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) (v : Fin n → k) :
    pelMatrixRep ρ g v = (ρ g : Matrix (Fin n) (Fin n) k).mulVec v :=
  rfl

/-- Semisimplicity of any diagonal representation `pelMatrixRep (pelDiagUnitsHom c)` over a
field $K$ across all ranks $n$. -/
theorem isSemisimple_pelDiagUnitsHom {G K : Type*} [Group G] [Field K] {n : ℕ}
    (c : Fin n → G →* Kˣ) :
    (pelMatrixRep (pelDiagUnitsHom c)).IsSemisimpleRepresentation := by
  classical
  let ρ := pelMatrixRep (pelDiagUnitsHom c)
  let coordSub : Finset (Fin n) → Submodule K (Fin n → K) := fun s ↦
    { carrier := { v | ∀ i ∉ s, v i = 0 }
      add_mem' := fun {u v} hu hv i hi ↦ by simp [hu i hi, hv i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun r {v} hv i hi ↦ by simp [hv i hi] }
  have hcoord_inv : ∀ (s : Finset (Fin n)) (g : G) {v : Fin n → K},
      v ∈ coordSub s → ρ g v ∈ coordSub s := fun s g {v} hv i hi ↦ by
    change ((pelDiagUnitsHom c g).val.mulVec v) i = 0
    simp [pelDiagUnitsHom, coe_diagonalGL, Matrix.mulVec_diagonal, hv i hi]
  refine ⟨fun W ↦ ?_⟩
  have hind : ∀ t : Finset (Fin n),
      ∃ s : Finset (Fin n), Disjoint W.toSubmodule (coordSub s) ∧
        coordSub t ≤ W.toSubmodule ⊔ coordSub s := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨∅, ?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro v _ hv0
        funext i
        exact hv0 i (Finset.notMem_empty i)
      · intro v hv0
        have hv : v = 0 := funext fun i ↦ hv0 i (Finset.notMem_empty i)
        rw [hv]
        exact Submodule.zero_mem _
    | insert j t _ ih =>
      obtain ⟨s, hdisj, hspan⟩ := ih
      let ej : Fin n → K := Pi.single j 1
      by_cases hej : ej ∈ W.toSubmodule ⊔ coordSub s
      · refine ⟨s, hdisj, fun u hu ↦ ?_⟩
        have hu_rest : u - u j • ej ∈ coordSub t := fun i hit ↦ by
          by_cases hij : i = j
          · subst hij
            simp [ej]
          · have hni : i ∉ insert j t := fun hm ↦ (Finset.mem_insert.mp hm).elim hij hit
            simp [ej, Pi.single_eq_of_ne hij, hu i hni]
        have hdecomp : u = u j • ej + (u - u j • ej) := (add_sub_cancel _ _).symm
        rw [hdecomp]
        exact Submodule.add_mem _ (Submodule.smul_mem _ (u j) hej) (hspan hu_rest)
      · refine ⟨insert j s, ?_, ?_⟩
        · rw [Submodule.disjoint_def]
          intro w hwW hws
          have hw_rest : w - w j • ej ∈ coordSub s := fun i his ↦ by
            by_cases hij : i = j
            · subst hij
              simp [ej]
            · have hni : i ∉ insert j s := fun hm ↦ (Finset.mem_insert.mp hm).elim hij his
              simp [ej, Pi.single_eq_of_ne hij, hws i hni]
          by_cases hwj : w j = 0
          · have hws' : w ∈ coordSub s := by simpa [hwj] using hw_rest
            exact Submodule.disjoint_def.mp hdisj w hwW hws'
          · exfalso
            have hej_mem : ej ∈ W.toSubmodule ⊔ coordSub s := by
              have hlin : ej = (w j)⁻¹ • w - (w j)⁻¹ • (w - w j • ej) := by
                funext i
                by_cases hij : i = j
                · subst hij
                  simp [ej, inv_mul_cancel₀ hwj]
                · simp [ej, Pi.single_eq_of_ne hij]
              rw [hlin]
              exact Submodule.sub_mem _
                (Submodule.smul_mem _ _ (Submodule.mem_sup_left hwW))
                (Submodule.smul_mem _ _ (Submodule.mem_sup_right hw_rest))
            exact hej hej_mem
        · intro u hu
          have hu_rest : u - u j • ej ∈ coordSub t := fun i hit ↦ by
            by_cases hij : i = j
            · subst hij
              simp [ej]
            · have hni : i ∉ insert j t := fun hm ↦ (Finset.mem_insert.mp hm).elim hij hit
              simp [ej, Pi.single_eq_of_ne hij, hu i hni]
          have hej_ins : ej ∈ coordSub (insert j s) := fun i hi ↦
            Pi.single_eq_of_ne (fun hij : i = j ↦ hi (hij ▸ Finset.mem_insert_self j s)) 1
          have hmono : coordSub s ≤ coordSub (insert j s) := fun v hv i hi ↦
            hv i (fun h ↦ hi (Finset.mem_insert_of_mem h))
          have hdecomp : u = u j • ej + (u - u j • ej) := (add_sub_cancel _ _).symm
          rw [hdecomp]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ (u j) (Submodule.mem_sup_right hej_ins))
            (sup_le le_sup_left (hmono.trans le_sup_right) (hspan hu_rest))
  obtain ⟨s, hdisj, hspan⟩ := hind Finset.univ
  let W' : Subrepresentation ρ :=
    { toSubmodule := coordSub s
      apply_mem_toSubmodule := fun g _ hv ↦ hcoord_inv s g hv }
  refine ⟨W', ⟨?_, ?_⟩⟩
  · rw [disjoint_iff]
    apply Subrepresentation.ext
    change (W ⊓ W').toSubmodule = (⊥ : Submodule K (Fin n → K))
    exact disjoint_iff.mp hdisj
  · rw [codisjoint_iff]
    apply Subrepresentation.ext
    change (W ⊔ W').toSubmodule = (⊤ : Submodule K (Fin n → K))
    rw [eq_top_iff]
    intro v _
    exact hspan (fun i hi ↦ absurd (Finset.mem_univ i) hi)

/-- Conjugate-self-duality predicate on unramified Satake parameter tuples outside a finite locus
$S$ of height-one primes of $\mathcal{O}_E$. -/
def ConjSelfDualSatake {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) : Prop :=
  ∀ w ∉ S, conjPrime E w ∉ S →
    unramifiedSatakeInvPoly (fun j ↦ (α (conjPrime E w) j : ℂ)) =
      unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ))

/-- Unfolding equivalence for `ConjSelfDualSatake`. -/
theorem conjSelfDualSatake_iff {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) :
    ConjSelfDualSatake S α ↔
      ∀ w ∉ S, conjPrime E w ∉ S →
        unramifiedSatakeInvPoly (fun j ↦ (α (conjPrime E w) j : ℂ)) =
          unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ)) :=
  Iff.rfl

end WeightsAndDiagonalFoundations

/-! ### 2. Local Decomposition Groups, Fontaine Cyclotomic--Kummer Units, & $B_{\mathrm{dR}}$ -/

section FontainePeriodUnitsAndAdmissibility

private abbrev absGalEquiv {K : Type*} [Field K] (g : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
  g

/-- Local decomposition subgroup $D_{\tau_\ell} = \mathrm{Gal}(\overline{\mathbb{Q}}_\ell /
\mathbb{Q}_\ell(\tau_\ell(E))) \le G_{\mathbb{Q}_\ell}$ attached to $\tau_\ell : E \to+*
\overline{\mathbb{Q}}_\ell$. -/
@[expose] def pelLocalDecompGroup {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ) :
    Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]) :=
  (IntermediateField.adjoin ℚ_[ℓ]
    (Set.range fun i ↦ τ_ℓ (Module.finBasis ℚ E i))).fixingSubgroup

/-- Every $g \in D_{\tau_\ell}$ fixes $\tau_\ell(x)$ for all $x \in E$. -/
theorem pelLocalDecompFixesEmbedding {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ)
    {g : Field.absoluteGaloisGroup ℚ_[ℓ]} (hg : g ∈ pelLocalDecompGroup ℓ τ_ℓ)
    (x : E) : AlgEquiv.toRingEquiv g (τ_ℓ x) = τ_ℓ x := by
  change absGalEquiv g (τ_ℓ x) = τ_ℓ x
  let b := Module.finBasis ℚ E
  rw [← b.sum_repr x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, map_mul, map_ratCast]
  congr 1
  exact (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg (τ_ℓ (b i))
    (IntermediateField.subset_adjoin ℚ_[ℓ] _ ⟨i, rfl⟩)

private def pelLocalAlgEquiv {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ) (g : pelLocalDecompGroup ℓ τ_ℓ) :
    let _ := τ_ℓ.toAlgebra
    PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
  let _ := τ_ℓ.toAlgebra
  { absGalEquiv g.1 with commutes' := pelLocalDecompFixesEmbedding ℓ τ_ℓ g.2 }

/-- Canonical restriction homomorphism $\iota_{\widetilde{\tau}_\ell} : D_{\tau_\ell} \to
\mathrm{Gal}(\overline{E}/E)$ induced by $\widetilde{\tau}_\ell : \overline{E} \to_{\mathrm{alg}}
\overline{\mathbb{Q}}_\ell$. -/
@[expose] def pelLocalDecompToGlobal {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ : let _ := τ_ℓ.toAlgebra; AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ) :
    pelLocalDecompGroup ℓ τ_ℓ →* Field.absoluteGaloisGroup E where
  toFun g :=
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    ext_τ.restrictNormalHom
      { (g.1 : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
        commutes' := pelLocalDecompFixesEmbedding ℓ τ_ℓ g.2 }
  map_one' := by
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    change (ext_τ.restrictNormalHom (pelLocalAlgEquiv ℓ τ_ℓ 1) :
      AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) = 1
    rw [show pelLocalAlgEquiv ℓ τ_ℓ 1 = 1 from AlgEquiv.ext fun _ ↦ rfl, map_one]
  map_mul' g₁ g₂ := by
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    change (ext_τ.restrictNormalHom (pelLocalAlgEquiv ℓ τ_ℓ (g₁ * g₂)) :
      AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) =
      ext_τ.restrictNormalHom (pelLocalAlgEquiv ℓ τ_ℓ g₁) *
        ext_τ.restrictNormalHom (pelLocalAlgEquiv ℓ τ_ℓ g₂)
    rw [show pelLocalAlgEquiv ℓ τ_ℓ (g₁ * g₂) =
      pelLocalAlgEquiv ℓ τ_ℓ g₁ * pelLocalAlgEquiv ℓ τ_ℓ g₂ from AlgEquiv.ext fun _ ↦ rfl,
      map_mul]

/-- Restricted local $\mathbb{Q}_\ell$-linear representation on $L^n$ (`Fin n → L`) attached to a
global $L$-model $\rho_L : \mathrm{Gal}(\overline{E}/E) \to \mathrm{GL}_n(L)$. -/
@[expose] def pelLocalDecompRep {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ : let _ := τ_ℓ.toAlgebra; AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L) :
    Representation ℚ_[ℓ] (pelLocalDecompGroup ℓ τ_ℓ) (Fin n → L) where
  toFun g :=
    (Matrix.toLin' (ρ_L (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) :
      Matrix (Fin n) (Fin n) L)).restrictScalars ℚ_[ℓ]
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Matrix.toLin'_mul]

/-- Pointwise matrix-vector evaluation of `pelLocalDecompRep`. -/
@[simp]
theorem pelLocalDecompRep_apply {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ : let _ := τ_ℓ.toAlgebra; AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L)
    (g : pelLocalDecompGroup ℓ τ_ℓ) (v : Fin n → L) :
    pelLocalDecompRep ℓ τ_ℓ ext_τ L ρ_L g v =
      (ρ_L (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) : Matrix (Fin n) (Fin n) L).mulVec v := rfl

/-- Restricting `localCyclotomicCharacter ℓ E` along `pelLocalDecompToGlobal` recovers
`localCyclotomicCharacter ℓ ℚ_[ℓ]`. -/
theorem localCyclotomicCharacter_pelLocalDecompToGlobal
    {E : Type*} [Field E] [NumberField E] (ℓ : ℕ) [hp : Fact ℓ.Prime]
    (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ : let _ := τ_ℓ.toAlgebra; AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (g : pelLocalDecompGroup ℓ τ_ℓ) :
    TauCeti.localCyclotomicCharacter ℓ E (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) =
      TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g.1 := by
  let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
  rw [TauCeti.localCyclotomicCharacter_apply, TauCeti.localCyclotomicCharacter_apply]
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.mp fun r ↦ ?_
  have : NeZero (ℓ ^ r) := ⟨(pow_pos hp.out.pos r).ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure E) (ℓ ^ r)
  have hζ_ℓ : IsPrimitiveRoot (ext_τ ζ) (ℓ ^ r) := hζ.map_of_injective ext_τ.injective
  let gE : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
    { absGalEquiv g.1 with commutes' := pelLocalDecompFixesEmbedding ℓ τ_ℓ g.2 }
  have hcomm : ext_τ (absGalEquiv (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) ζ) =
      absGalEquiv g.1 (ext_τ ζ) := ext_τ.restrictNormalHom_commutes gE ζ
  have hspecE := cyclotomicCharacter.spec ℓ
    (absGalEquiv (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g)).toRingEquiv ζ hζ.pow_eq_one
  have hspecQ := cyclotomicCharacter.spec ℓ (absGalEquiv g.1).toRingEquiv (ext_τ ζ) hζ_ℓ.pow_eq_one
  let eE := ((cyclotomicCharacter (AlgebraicClosure E) ℓ
    (absGalEquiv (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g)).toRingEquiv : ℤ_[ℓ]).toZModPow r).val
  let eQ := ((cyclotomicCharacter (AlgebraicClosure ℚ_[ℓ]) ℓ
    (absGalEquiv g.1).toRingEquiv : ℤ_[ℓ]).toZModPow r).val
  have hpow_eq : (ext_τ ζ) ^ eE = (ext_τ ζ) ^ eQ := by
    calc (ext_τ ζ) ^ eE = ext_τ (ζ ^ eE) := (map_pow ext_τ ζ eE).symm
      _ = ext_τ ((absGalEquiv (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g)).toRingEquiv ζ) :=
            congrArg ext_τ hspecE.symm
      _ = (absGalEquiv g.1).toRingEquiv (ext_τ ζ) := hcomm
      _ = (ext_τ ζ) ^ eQ := hspecQ
  apply ZMod.val_injective
  exact hζ_ℓ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hpow_eq

/-- Integer-power cyclotomic character naturality along `pelLocalDecompToGlobal`. -/
theorem cyclotomicCharacterPow_pelLocalDecompToGlobal
    {E A : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] [CommRing A] [Algebra ℤ_[ℓ] A]
    (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ : let _ := τ_ℓ.toAlgebra; AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (m : ℤ) (g : pelLocalDecompGroup ℓ τ_ℓ) :
    TauCeti.cyclotomicCharacterPow ℓ E A m (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) =
      TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] A m g.1 := by
  rw [TauCeti.cyclotomicCharacterPow_apply, TauCeti.cyclotomicCharacterPow_apply,
    localCyclotomicCharacter_pelLocalDecompToGlobal]

private abbrev WittInvPB (ℓ : ℕ) [Fact ℓ.Prime] :=
  Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))

private lemma maximalIdeal_bDeRhamPlus_span_and_complete (ℓ : ℕ) [hp : Fact ℓ.Prime] :
    (∃ ξ_inv : WittInvPB ℓ,
      IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) =
        Ideal.span {(algebraMap (WittInvPB ℓ)
          (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) ξ_inv)}) ∧
    IsAdicComplete (IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ))
      (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  let I := RingHom.ker (fontaineThetaInvertP PB ℓ)
  obtain ⟨ξ, hξ⟩ := IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta (p := ℓ) (A := PB)
  let ξ_inv : WittInvPB ℓ := algebraMap _ (WittInvPB ℓ) ξ
  have hI : I = Ideal.span {ξ_inv} := ker_fontaineThetaInvertP_eq_span hξ
  have hfg : I.FG := hI ▸ Submodule.fg_span_singleton _
  have hmax : IsLocalRing.maximalIdeal (BDeRhamPlus PB ℓ) =
      I.map (algebraMap _ (BDeRhamPlus PB ℓ)) := by
    rw [← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ])]
    have hker_eq :
        RingHom.ker (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])) =
          RingHom.ker (fontaineThetaDeRham PB ℓ) := by
      rw [IsPerfectoidField.fontaineThetaDeRhamField_def]
      exact Ideal.ext fun _ ↦ map_eq_zero_iff
        (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ]))
        (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])).injective
    rw [hker_eq, ker_fontaineThetaDeRham_eq_span hξ, hI, Ideal.map_span, Set.image_singleton]
    rfl
  have hspan : IsLocalRing.maximalIdeal (BDeRhamPlus PB ℓ) =
      Ideal.span {(algebraMap (WittInvPB ℓ) (BDeRhamPlus PB ℓ) ξ_inv)} := by
    rw [hmax, hI, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨ξ_inv, hspan⟩, hmax ▸ AdicCompletion.isAdicComplete_self I hfg⟩

private lemma exists_wittInvPB_sub_mem_maximalIdeal (ℓ : ℕ) [hp : Fact ℓ.Prime]
    (u : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    ∃ z : WittInvPB ℓ,
      u - algebraMap (WittInvPB ℓ)
        (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) z ∈
        IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
  have hF : Function.Surjective (fun y : ModP (powerBoundedSubring ℂ_[ℓ]) ℓ ↦ y ^ ℓ) :=
    @IsIntegralPerfectoid.frobenius_surjective ℓ hp (powerBoundedSubring ℂ_[ℓ]) _ inferInstance
  obtain ⟨z, hz⟩ := surjective_fontaineThetaInvertP hF
    ((IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])).symm
      (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) u))
  refine ⟨z, ?_⟩
  rw [← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ]),
    RingHom.mem_ker, map_sub,
    IsPerfectoidField.fontaineThetaDeRhamField_apply
      (x := algebraMap (WittInvPB ℓ) _ z),
    fontaineThetaDeRham_algebraMap, hz, RingEquiv.apply_symm_apply, sub_self]

private lemma map_mem_maximalIdeal_local {S : Type*} [CommRing S] [IsLocalRing S]
    (e : S ≃+* S) {u : S} (hu : u ∈ IsLocalRing.maximalIdeal S) :
    e u ∈ IsLocalRing.maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hu ⊢
  exact fun hunit ↦ hu (by
    have hs := hunit.map e.symm.toRingHom
    rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.symm_apply_apply] at hs)

/-- $G_{\mathbb{Q}_\ell}$-equivariance of $\theta_{\mathrm{dR}} : B_{\mathrm{dR}}^+ \to+*
\mathbb{C}_\ell$ with respect to `FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv`. -/
theorem fontaineThetaDeRhamField_bDeRhamPlusGaloisEquiv (ℓ : ℕ) [hp : Fact ℓ.Prime]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ])]
    (galC : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (hPB : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : powerBoundedSubring ℂ_[ℓ]),
      ((g • x : powerBoundedSubring ℂ_[ℓ]) : ℂ_[ℓ]) = galC g x.1)
    (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (x : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
        (FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
          (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g x) =
      galC g (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) x) := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  have hloc : ((galC g).toRingHom.comp
        (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])).toRingHom).comp
        (fontaineThetaInvertP PB ℓ) =
      ((IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])).toRingHom.comp
        (fontaineThetaInvertP PB ℓ)).comp
        (FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv ℓ
          (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (ℓ : PadicHodge.Ainf ℓ PB))
    ext w
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv_algebraMap,
      fontaineThetaInvertP_algebraMap, fontaineThetaInvertP_algebraMap,
      IsPerfectoidField.powerBoundedSubringInvertPEquiv_algebraMap,
      IsPerfectoidField.powerBoundedSubringInvertPEquiv_algebraMap,
      PadicHodge.fontaineTheta_ainfGaloisEquiv]
    exact (hPB g (WittVector.fontaineTheta PB ℓ w)).symm
  obtain ⟨z, hmem⟩ := exists_wittInvPB_sub_mem_maximalIdeal ℓ x
  let x₀ : BDeRhamPlus PB ℓ := algebraMap (WittInvPB ℓ) _ z
  have hker_max :=
    IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ])
  have hθ_x0 : IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) x₀ =
      IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) x := by
    have h0 := RingHom.mem_ker.mp (hker_max.symm ▸ hmem)
    rw [map_sub] at h0
    exact (sub_eq_zero.mp h0).symm
  let ePlus := FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g
  have hθ_diff : IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
      (ePlus (x - x₀)) = 0 :=
    RingHom.mem_ker.mp (hker_max.symm ▸ map_mem_maximalIdeal_local ePlus hmem)
  have hx_decomp : x = (x - x₀) + x₀ := (sub_add_cancel x x₀).symm
  conv_lhs => rw [hx_decomp, map_add, map_add, hθ_diff, zero_add]
  have hg_x0 : ePlus x₀ = algebraMap (WittInvPB ℓ) _
      (FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g z) :=
    FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_of ℓ
      (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g z
  rw [hg_x0, ← hθ_x0, IsPerfectoidField.fontaineThetaDeRhamField_apply,
    IsPerfectoidField.fontaineThetaDeRhamField_apply, fontaineThetaDeRham_algebraMap,
    fontaineThetaDeRham_algebraMap]
  exact (RingHom.congr_fun hloc z).symm

/-- Fontaine's cyclotomic uniformizer `t_plus` and period unit `u_t` in
$B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})^\times$ transforming via integer powers of the
$\ell$-adic cyclotomic character. -/
theorem exists_padicBDeRham_cyclotomic_unit (ℓ : ℕ) [hp : Fact ℓ.Prime]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ])]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (galC : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (hgalC_coe : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ),
      galC g (x : ℂ_[ℓ]) = (AlgEquiv.toRingEquiv g x : ℂ_[ℓ]))
    (hPB : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : powerBoundedSubring ℂ_[ℓ]),
      ((g • x : powerBoundedSubring ℂ_[ℓ]) : ℂ_[ℓ]) = galC g x.1)
    (halgZ : ∀ a : ℤ_[ℓ],
      algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) (algebraMap ℤ_[ℓ] ℚ_[ℓ] a) =
        algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
          (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
          (FontaineTheory.bDeRhamPlusPadicIntHom ℓ (powerBoundedSubring ℂ_[ℓ]) a))
    (hsmulB : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ])
      (z : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ),
      g • z = FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g z) :
    let PB := powerBoundedSubring ℂ_[ℓ]
    ∃ (t_plus : BDeRhamPlus PB ℓ) (u_t : (BDeRham PB ℓ)ˣ),
      Irreducible t_plus ∧
      IsLocalRing.maximalIdeal (BDeRhamPlus PB ℓ) = Ideal.span {t_plus} ∧
      (u_t : BDeRham PB ℓ) = algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ) t_plus ∧
      ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (m : ℤ),
        g • ((u_t ^ m : (BDeRham PB ℓ)ˣ) : BDeRham PB ℓ) =
          algebraMap ℚ_[ℓ] (BDeRham PB ℓ)
            (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g : ℚ_[ℓ]) *
            ((u_t ^ m : (BDeRham PB ℓ)ˣ) : BDeRham PB ℓ) := by
  intro PB
  have : NeZero ℓ := ⟨hp.out.ne_zero⟩
  obtain ⟨z₁, hz₁⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) ℓ
  have hz₁_pow : z₁ ^ ℓ = 1 := hz₁.pow_eq_one
  have hz₁_ne : z₁ ≠ 1 := hz₁.ne_one hp.out.one_lt
  choose pthRoot hpthRoot using
    fun w : PadicAlgCl ℓ ↦ IsAlgClosed.exists_pow_nat_eq w hp.out.pos
  let seqAux : ℕ → PadicAlgCl ℓ := fun k ↦ Nat.rec z₁ (fun _ prev ↦ pthRoot prev) k
  let seqAlg : ℕ → PadicAlgCl ℓ := fun n ↦ Nat.casesOn n 1 seqAux
  have hseq_pow : ∀ n : ℕ, (seqAlg (n + 1)) ^ ℓ = seqAlg n := fun n ↦ by
    cases n with
    | zero => exact hz₁_pow
    | succ n => exact hpthRoot (seqAux n)
  have hseq_one : ∀ n : ℕ, (seqAlg n) ^ (ℓ ^ n) = 1 := fun n ↦ by
    induction n with
    | zero => simp [seqAlg]
    | succ n ih => rw [pow_succ', pow_mul, hseq_pow, ih]
  let ιC : PadicAlgCl ℓ →+* ℂ_[ℓ] := algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
  have hseq_norm : ∀ n : ℕ, ‖ιC (seqAlg n)‖ ≤ 1 := fun n ↦ by
    rw [← PadicComplex.coe_eq ℓ, PadicComplex.norm_extends ℓ]
    have hpow1 : ‖seqAlg n‖ ^ (ℓ ^ n) = 1 := by
      rw [← norm_pow, hseq_one n, norm_one]
    by_contra! hgt
    linarith [one_lt_pow₀ hgt (pow_ne_zero n hp.out.ne_zero)]
  have hseq_memO : ∀ n : ℕ, ιC (seqAlg n) ∈ 𝓞_ℂ_[ℓ] := fun n ↦ by
    rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
      PadicComplex.valuation_coe]
    exact hseq_norm n
  let eOPB : 𝓞_ℂ_[ℓ] ≃+* PB := FontaineTheory.thetaPadicComplexIntEquivPowerBounded ℓ
  let ζO : FontaineTheory.TiltPerfection.CompatibleRootSystem 𝓞_ℂ_[ℓ] ℓ :=
    ⟨fun n ↦ ⟨ιC (seqAlg n), hseq_memO n⟩, fun n ↦ Subtype.ext (by
      change (ιC (seqAlg (n + 1))) ^ ℓ = ιC (seqAlg n)
      rw [← map_pow, hseq_pow])⟩
  let ζ : FontaineTheory.TiltPerfection.CompatibleRootSystem PB ℓ :=
    Perfection.mapMonoidHom ℓ eOPB.toMonoidHom ζO
  have hζO : FontaineTheory.TiltPerfection.IsCyclotomicRootSystem ℓ ζO :=
    Subtype.ext (map_one ιC)
  have hζ : FontaineTheory.TiltPerfection.IsCyclotomicRootSystem ℓ ζ := by
    change eOPB (FontaineTheory.TiltPerfection.rootCoord ℓ 0 ζO) = 1
    rw [hζO, map_one]
  let _ : Fact ¬IsUnit (ℓ : 𝓞_ℂ_[ℓ]) := FontaineTheory.thetaFactNotIsUnitPadicComplexInt ℓ
  let _ : IsAdicComplete (Ideal.span {(ℓ : 𝓞_ℂ_[ℓ])}) 𝓞_ℂ_[ℓ] :=
    FontaineTheory.thetaIsAdicCompletePadicComplexInt ℓ
  let εO : FontaineTheory.TiltRing ℓ 𝓞_ℂ_[ℓ] := FontaineTheory.TiltPerfection.toPreTilt ℓ ζO
  let ε : FontaineTheory.TiltRing ℓ PB := FontaineTheory.TiltPerfection.toPreTilt ℓ ζ
  have hε_eq : ε = FontaineTheory.tiltRingHom ℓ eOPB.toRingHom εO :=
    (FontaineTheory.TiltPerfection.preTiltRingHom_toPreTilt ℓ eOPB.toRingHom ζO).symm
  have hεO_untilt : εO.untilt = 1 :=
    FontaineTheory.TiltPerfection.untilt_of_isCyclotomicRootSystem hζO
  have hζO1_ne : FontaineTheory.TiltPerfection.rootCoord ℓ 1 ζO ≠ 1 := fun h1 ↦
    hz₁_ne (ιC.injective ((congrArg Subtype.val h1).trans (map_one ιC).symm))
  have hεO1_untilt :
      ((frobeniusEquiv (FontaineTheory.TiltRing ℓ 𝓞_ℂ_[ℓ]) ℓ).symm εO).untilt ≠ 1 := by
    have h1 := FontaineTheory.TiltPerfection.untilt_iterate_frobeniusEquiv_symm_toPreTilt ζO 1
    rw [Function.iterate_one] at h1
    exact h1.symm ▸ hζO1_ne
  have hpC : (ℓ : ℂ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hkerO :=
    FontaineTheory.ThetaKernel.ker_fontaineTheta_eq_span_xiCyclotomic_of_valuationIntegers
      (PadicComplex.valued ℓ).v (PadicComplexInt.integers ℓ) hpC hεO_untilt hεO1_untilt
  have hwitt_xi : FontaineTheory.ainfRingHom ℓ eOPB.toRingHom
      (FontaineTheory.ThetaKernel.xiCyclotomic εO) =
      FontaineTheory.ThetaKernel.xiCyclotomic ε := by
    rw [FontaineTheory.ThetaKernel.xiCyclotomic_def,
      FontaineTheory.ThetaKernel.xiCyclotomic_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, FontaineTheory.ainfRingHom_teichmuller]
    congr 2
    apply (frobeniusEquiv (FontaineTheory.TiltRing ℓ PB) ℓ).injective
    rw [RingEquiv.apply_symm_apply, hε_eq, frobeniusEquiv_def, ← map_pow, ← frobeniusEquiv_def,
      RingEquiv.apply_symm_apply]
  have hainf_inv : ∀ w : FontaineTheory.AInfRing ℓ PB,
      FontaineTheory.ainfRingHom ℓ eOPB.toRingHom
        (FontaineTheory.ainfRingHom ℓ eOPB.symm.toRingHom w) = w := fun w ↦
    WittVector.ext fun n ↦ FontaineTheory.TiltPerfection.preTilt_ext fun k ↦ by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff k (w.coeff n))
      rw [FontaineTheory.coeff_ainfRingHom, FontaineTheory.coeff_ainfRingHom]
      have h1 := FontaineTheory.coeff_tiltRingHom_mk ℓ eOPB.symm.toRingHom k hr.symm
      have h2 := FontaineTheory.coeff_tiltRingHom_mk ℓ eOPB.toRingHom k h1
      rw [h2, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingHom.coe_coe, eOPB.apply_symm_apply, hr]
  have hkerPB : RingHom.ker (WittVector.fontaineTheta PB ℓ) =
      Ideal.span {FontaineTheory.ThetaKernel.xiCyclotomic ε} := by
    ext w
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hw0
      have hwO : FontaineTheory.ainfRingHom ℓ eOPB.symm.toRingHom w ∈
          RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[ℓ] ℓ) := by
        rw [RingHom.mem_ker]
        apply eOPB.injective
        change eOPB.toRingHom _ = eOPB.toRingHom 0
        rw [map_zero, ← FontaineTheory.thetaRingHom_apply,
          ← (FontaineTheory.thetaRingHom_frobenius_and_functorial ℓ eOPB.toRingHom _).2,
          hainf_inv, FontaineTheory.thetaRingHom_apply]
        exact hw0
      rw [hkerO, Ideal.mem_span_singleton] at hwO
      obtain ⟨c, hc⟩ := hwO
      refine ⟨FontaineTheory.ainfRingHom ℓ eOPB.toRingHom c, ?_⟩
      have hm := congrArg (FontaineTheory.ainfRingHom ℓ eOPB.toRingHom) hc
      rwa [hainf_inv, map_mul, hwitt_xi] at hm
    · rintro ⟨c, rfl⟩
      have hm := (FontaineTheory.thetaRingHom_frobenius_and_functorial ℓ eOPB.toRingHom
        (FontaineTheory.ThetaKernel.xiCyclotomic εO *
          FontaineTheory.ainfRingHom ℓ eOPB.symm.toRingHom c)).2
      rw [map_mul, hwitt_xi, hainf_inv] at hm
      change WittVector.fontaineTheta PB ℓ _ = _ at hm
      rw [hm]
      have hxiO : WittVector.fontaineTheta 𝓞_ℂ_[ℓ] ℓ
          (FontaineTheory.ThetaKernel.xiCyclotomic εO) = 0 :=
        RingHom.mem_ker.mp (hkerO ▸ Ideal.mem_span_singleton_self _)
      change eOPB (WittVector.fontaineTheta 𝓞_ℂ_[ℓ] ℓ _) = 0
      rw [map_mul, hxiO, zero_mul, map_zero]
  have hcycPB :
      (∑ i ∈ Finset.range ℓ,
        (((frobeniusEquiv (FontaineTheory.TiltRing ℓ PB) ℓ).symm ε).untilt) ^ i) = 0 :=
    (FontaineTheory.ThetaKernel.xiCyclotomic_mem_ker_iff ε).mp
      (hkerPB ▸ Ideal.mem_span_singleton_self _)
  have hmaxPB : (RingHom.ker (fontaineThetaInvertP PB ℓ)).IsMaximal := by
    let eInv := IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])
    let φ := eInv.toRingHom.comp (fontaineThetaInvertP PB ℓ)
    have hF : Function.Surjective (fun x : ModP PB ℓ ↦ x ^ ℓ) :=
      @IsIntegralPerfectoid.frobenius_surjective ℓ hp PB _ inferInstance
    have hker_eq : RingHom.ker φ = RingHom.ker (fontaineThetaInvertP PB ℓ) :=
      Ideal.ext fun _ ↦ map_eq_zero_iff eInv eInv.injective
    exact hker_eq ▸ RingHom.ker_isMaximal_of_surjective φ
      (eInv.surjective.comp (surjective_fontaineThetaInvertP hF))
  have hp_reg : (ℓ : PB) ∈ PB⁰ :=
    mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ hpC (congrArg Subtype.val h0))
  have hdist : WittVector.IsDistinguished (FontaineTheory.ThetaKernel.xiCyclotomic ε) :=
    FontaineTheory.ThetaKernel.isDistinguished_xiCyclotomic
      (FontaineTheory.TiltPerfection.untilt_of_isCyclotomicRootSystem hζ)
  let t_plus : BDeRhamPlus PB ℓ :=
    FontaineTheory.FontaineLog.fontainePeriodT PB ℓ ε
      (FontaineTheory.TiltPerfection.untilt_of_isCyclotomicRootSystem hζ)
  have hirr : Irreducible t_plus :=
    FontaineTheory.tDeRham_irreducible_of_cyclotomic hcycPB hkerPB hmaxPB
  have hmax_t : IsLocalRing.maximalIdeal (BDeRhamPlus PB ℓ) = Ideal.span {t_plus} :=
    (FontaineTheory.bDeRhamPlus_maximalIdeal_eq_span_tDeRham hcycPB hkerPB hmaxPB).1
  let _ : Field (BDeRham PB ℓ) := IsFractionRing.toField (BDeRhamPlus PB ℓ)
  have ht_bdr_ne : algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ) t_plus ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (BDeRhamPlus PB ℓ) (BDeRham PB ℓ))).mpr
      hirr.ne_zero
  let u_t : (BDeRham PB ℓ)ˣ :=
    Units.mk0 (algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ) t_plus) ht_bdr_ne
  have hact : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (n : ℕ),
      g • FontaineTheory.TiltPerfection.rootCoord ℓ n ζ =
        (FontaineTheory.TiltPerfection.rootCoord ℓ n ζ) ^
          (PadicInt.toZModPow n (TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g : ℤ_[ℓ])).val := by
    intro g n
    apply Subtype.ext
    rw [hPB g]
    change galC g (ιC (seqAlg n)) = (ιC (seqAlg n)) ^ _
    rw [← PadicComplex.coe_eq ℓ, hgalC_coe g (seqAlg n),
      TauCeti.localCyclotomicCharacter_apply,
      cyclotomicCharacter.spec ℓ g.toRingEquiv (seqAlg n) (hseq_one n),
      PadicComplex.coe_eq ℓ, map_pow]
    rfl
  refine ⟨t_plus, u_t, hirr, hmax_t, rfl, fun g m ↦ ?_⟩
  rw [hsmulB g,
    FontaineTheory.bDeRhamGaloisEquiv_tDeRham_zpow hp_reg hdist hkerPB ζ hζ
      (TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ]) hact u_t rfl g m]
  congr 1
  have hhom_eq : ((algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ)).comp
      (FontaineTheory.bDeRhamPlusPadicIntHom ℓ PB)) =
      (algebraMap ℚ_[ℓ] (BDeRham PB ℓ)).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ]) :=
    RingHom.ext fun a ↦ (halgZ a).symm
  let u1 := Units.map ((algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ)).comp
    (FontaineTheory.bDeRhamPlusPadicIntHom ℓ PB)).toMonoidHom
    (TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g)
  let u2 := Units.map (algebraMap ℚ_[ℓ] (BDeRham PB ℓ)).toMonoidHom
    (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g)
  have hu_pow : u1 ^ m = u2 := by
    apply Units.ext
    change ((u1 ^ m : (BDeRham PB ℓ)ˣ) : BDeRham PB ℓ) =
      algebraMap ℚ_[ℓ] (BDeRham PB ℓ)
        (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g : ℚ_[ℓ])
    have hu1_eq : u1 = Units.map ((algebraMap ℚ_[ℓ] (BDeRham PB ℓ)).comp
        (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toMonoidHom
        (TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g) := by
      dsimp only [u1]
      rw [hhom_eq]
    rw [hu1_eq, ← map_zpow, TauCeti.cyclotomicCharacterPow_apply]
    rfl
  exact congrArg Units.val hu_pow

/-- Henselian quadratic Kummer units in $B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})^\times$ and
$\mathbb{C}_\ell^\times$ scaled by $\psi(\iota_{\widetilde{\tau}_\ell}(g))$. -/
theorem exists_bDeRham_rat_quadratic_kummer_unit
    {E : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ])]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (galC : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (hgalC_coe : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ),
      galC g (x : ℂ_[ℓ]) = (AlgEquiv.toRingEquiv g x : ℂ_[ℓ]))
    (hPB : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : powerBoundedSubring ℂ_[ℓ]),
      ((g • x : powerBoundedSubring ℂ_[ℓ]) : ℂ_[ℓ]) = galC g x.1)
    (hsmulB : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ])
      (z : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ),
      g • z = FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g z)
    (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    {q : ℚ} (hq : q ≠ 0)
    (r_E : AlgebraicClosure E) (hr_sq : r_E ^ 2 = algebraMap ℚ (AlgebraicClosure E) q)
    (ψ : Field.absoluteGaloisGroup E →* ℤˣ)
    (hψ : ∀ σ : Field.absoluteGaloisGroup E,
      AlgEquiv.toRingEquiv σ r_E = (ψ σ : AlgebraicClosure E) * r_E) :
    let PB := powerBoundedSubring ℂ_[ℓ]
    ∃ (c_q : ℂ_[ℓ]ˣ) (v_q : (BDeRham PB ℓ)ˣ),
      (∀ g : pelLocalDecompGroup ℓ τ_ℓ,
        galC g.1 (c_q : ℂ_[ℓ]) =
          ((ψ (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) : ℤ) : ℂ_[ℓ]) * (c_q : ℂ_[ℓ])) ∧
      (∀ g : pelLocalDecompGroup ℓ τ_ℓ,
        g.1 • (v_q : BDeRham PB ℓ) =
          ((ψ (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) : ℤ) : BDeRham PB ℓ) *
            (v_q : BDeRham PB ℓ)) := by
  intro PB
  let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
  let S := BDeRhamPlus PB ℓ
  let J := IsLocalRing.maximalIdeal S
  let θ := IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
  have hkerθ : RingHom.ker θ = J :=
    IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ])
  let ιC : PadicAlgCl ℓ →+* ℂ_[ℓ] := algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
  let r_ℓ : PadicAlgCl ℓ := ext_τ r_E
  have hr_C_sq : (ιC r_ℓ) ^ 2 = algebraMap ℚ ℂ_[ℓ] q := by
    rw [← map_pow]
    have hmap : r_ℓ ^ 2 = algebraMap ℚ (PadicAlgCl ℓ) q := by
      change (ext_τ r_E) ^ 2 = _
      rw [← map_pow, hr_sq, eq_ratCast, map_ratCast, eq_ratCast]
    rw [hmap, eq_ratCast, map_ratCast, eq_ratCast]
  have hq_C_ne : algebraMap ℚ ℂ_[ℓ] q ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ ℂ_[ℓ]).injective).mpr hq
  have hr_C_ne : ιC r_ℓ ≠ 0 := fun h0 ↦ hq_C_ne (by rw [← hr_C_sq, h0, zero_pow two_ne_zero])
  let c_q : ℂ_[ℓ]ˣ := Units.mk0 (ιC r_ℓ) hr_C_ne
  have hc_act : ∀ g : pelLocalDecompGroup ℓ τ_ℓ,
      galC g.1 (c_q : ℂ_[ℓ]) =
        ((ψ (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) : ℤ) : ℂ_[ℓ]) * (c_q : ℂ_[ℓ]) := by
    intro g
    let gE : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { absGalEquiv g.1 with
        commutes' := fun x ↦ pelLocalDecompFixesEmbedding ℓ τ_ℓ g.2 x }
    have hcomm : absGalEquiv g.1 r_ℓ =
        ext_τ (AlgEquiv.toRingEquiv (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) r_E) :=
      (ext_τ.restrictNormalHom_commutes gE r_E).symm
    change galC g.1 (ιC r_ℓ) = _
    rw [← PadicComplex.coe_eq ℓ, hgalC_coe g.1 r_ℓ]
    change (absGalEquiv g.1 r_ℓ : ℂ_[ℓ]) = _
    rw [hcomm, hψ, map_mul, map_intCast, PadicComplex.coe_eq ℓ, map_mul, map_intCast]
    rfl
  have hden_unit : IsUnit ((q.den : ℕ) : S) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    change ((q.den : ℕ) : S) ∉ J
    rw [← hkerθ, RingHom.mem_ker, map_natCast]
    exact Nat.cast_ne_zero.mpr q.den_nz
  let u_den : Sˣ := hden_unit.unit
  have hden_eq : (u_den : S) = ((q.den : ℕ) : S) := IsUnit.unit_spec hden_unit
  have hθ_uden : θ ((u_den⁻¹ : Sˣ) : S) = ((q.den : ℂ_[ℓ]))⁻¹ := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.den_nz : (q.den : ℂ_[ℓ]) ≠ 0)
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr q.den_nz)]
    have hu : ((u_den : S) * ((u_den⁻¹ : Sˣ) : S)) = 1 := Units.mul_inv u_den
    have hθu := congrArg θ hu
    rwa [map_mul, map_one, hden_eq, map_natCast] at hθu
  let q_S : S := (q.num : S) * ((u_den⁻¹ : Sˣ) : S)
  have hθ_qS : θ q_S = algebraMap ℚ ℂ_[ℓ] q := by
    rw [show q_S = (q.num : S) * ((u_den⁻¹ : Sˣ) : S) from rfl, map_mul, map_intCast,
      hθ_uden, eq_ratCast]
    conv_rhs => rw [← Rat.num_div_den q]
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_mul_inv]
  let ePlus := fun g : Field.absoluteGaloisGroup ℚ_[ℓ] ↦
    FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g
  have hg_qS : ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ], ePlus g q_S = q_S := by
    intro g
    have hg_inv : ePlus g ((u_den⁻¹ : Sˣ) : S) = ((u_den⁻¹ : Sˣ) : S) := by
      apply u_den.mul_right_inj.mp
      have hu : (u_den : S) * ((u_den⁻¹ : Sˣ) : S) = 1 := Units.mul_inv u_den
      have hgu := congrArg (ePlus g) hu
      rwa [map_mul, map_one, hden_eq, map_natCast, ← hden_eq, ← hu] at hgu
    change ePlus g ((q.num : S) * ((u_den⁻¹ : Sˣ) : S)) = _
    rw [map_mul, map_intCast, hg_inv]
  obtain ⟨a₀, ha₀⟩ := IsPerfectoidField.surjective_fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
    (ιC r_ℓ)
  let f : S[X] := Polynomial.X ^ 2 - Polynomial.C q_S
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C q_S two_ne_zero
  have hf_a0 : f.eval a₀ ∈ J := by
    rw [← hkerθ, RingHom.mem_ker]
    change θ (f.eval a₀) = 0
    rw [show f.eval a₀ = a₀ ^ 2 - q_S by simp only [f, eval_sub, eval_pow, eval_X, eval_C],
      map_sub, map_pow, ha₀, hθ_qS, hr_C_sq, sub_self]
  have hf_deriv : ∀ x : S, f.derivative.eval x = 2 * x := fun x ↦ by
    dsimp only [f]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, eval_mul, eval_C, eval_X]
  have h2_C_ne : (2 : ℂ_[ℓ]) ≠ 0 := two_ne_zero
  have hf'_a0 : IsUnit (f.derivative.eval a₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    change f.derivative.eval a₀ ∉ J
    rw [← hkerθ, RingHom.mem_ker, hf_deriv, map_mul, map_ofNat, ha₀]
    exact mul_ne_zero h2_C_ne hr_C_ne
  have hcomp : IsAdicComplete J S := (maximalIdeal_bDeRhamPlus_span_and_complete ℓ).2
  have hhens : HenselianRing S J := @IsAdicComplete.henselianRing S _ J hcomp
  obtain ⟨b_q, hb_root, hb_mod⟩ :=
    hhens.is_henselian f hf_monic a₀ hf_a0 (hf'_a0.map (Ideal.Quotient.mk J))
  have hθ_b : IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) b_q = ιC r_ℓ := by
    have hdiff : θ (b_q - a₀) = 0 := RingHom.mem_ker.mp (hkerθ.symm ▸ hb_mod)
    rw [map_sub, ha₀, sub_eq_zero] at hdiff
    exact hdiff
  have hb_sq : b_q ^ 2 = q_S := by
    have hev : b_q ^ 2 - q_S = 0 := by
      simpa only [Polynomial.IsRoot.def, f, eval_sub, eval_pow, eval_X, eval_C] using hb_root
    exact sub_eq_zero.mp hev
  have hb_ne : b_q ≠ 0 := fun h0 ↦ hr_C_ne (by rw [← hθ_b, h0, map_zero])
  let _ : Field (BDeRham PB ℓ) := IsFractionRing.toField S
  have hb_bdr_ne : algebraMap S (BDeRham PB ℓ) b_q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S (BDeRham PB ℓ))).mpr hb_ne
  let v_q : (BDeRham PB ℓ)ˣ := Units.mk0 (algebraMap S (BDeRham PB ℓ) b_q) hb_bdr_ne
  refine ⟨c_q, v_q, hc_act, fun g ↦ ?_⟩
  let s_g : ℤ := (ψ (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g) : ℤ)
  have hs_unit : (ψ (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g)) ^ 2 = 1 := Int.units_sq _
  have hs_sq : s_g ^ 2 = 1 := by
    dsimp only [s_g]
    rw [← Units.val_pow_eq_pow_val, hs_unit, Units.val_one]
  have hlhs_root : f.eval (ePlus g.1 b_q) = 0 := by
    simp only [f, eval_sub, eval_pow, eval_X, eval_C]
    rw [← map_pow, hb_sq, hg_qS g.1, sub_self]
  have hrhs_root : f.eval ((s_g : S) * b_q) = 0 := by
    simp only [f, eval_sub, eval_pow, eval_X, eval_C]
    rw [mul_pow, ← Int.cast_pow, hs_sq, Int.cast_one, one_mul, hb_sq, sub_self]
  have hsub_not_unit : ¬IsUnit (ePlus g.1 b_q - (s_g : S) * b_q) := by
    rw [← IsLocalRing.notMem_maximalIdeal, not_not]
    change _ ∈ J
    rw [← hkerθ, RingHom.mem_ker]
    dsimp only [θ, ePlus]
    rw [map_sub, map_mul, map_intCast,
      fontaineThetaDeRhamField_bDeRhamPlusGaloisEquiv ℓ galC hPB g.1 b_q, hθ_b, sub_eq_zero]
    exact hc_act g
  have hderiv_unit : IsUnit (f.derivative.eval (ePlus g.1 b_q)) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    change _ ∉ J
    dsimp only [θ, ePlus] at hkerθ ⊢
    rw [← hkerθ, RingHom.mem_ker, hf_deriv, map_mul, map_ofNat,
      fontaineThetaDeRhamField_bDeRhamPlusGaloisEquiv ℓ galC hPB g.1 b_q, hθ_b]
    exact mul_ne_zero h2_C_ne
      ((map_ne_zero_iff (galC g.1) (galC g.1).injective).mpr hr_C_ne)
  have heq_S : ePlus g.1 b_q = (s_g : S) * b_q :=
    IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hlhs_root hrhs_root hsub_not_unit hderiv_unit
  change g.1 • algebraMap S (BDeRham PB ℓ) b_q =
    (s_g : BDeRham PB ℓ) * algebraMap S (BDeRham PB ℓ) b_q
  rw [hsmulB g.1, FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap, heq_S,
    map_mul, map_intCast]

/-- All-rank semilinear trivialization $B$-admissibility theorem: whenever `ρ_H : H →*
GL (Fin n) F` admits `Q : GL (Fin n) B` satisfying $\iota_B(\rho_H(h)) \cdot h(Q) = Q$ for all
$h \in H$, `pelMatrixRep ρ_H` is `PadicHodge.IsPeriodAdmissible B`. -/
theorem isPeriodAdmissible_of_semilinear_trivialization
    {H F B : Type*} [Group H] [Field F] [Field B] [Algebra F B]
    [MulSemiringAction H B] [SMulCommClass H F B] {n : ℕ}
    (ρ_H : H →* GL (Fin n) F) (Q : GL (Fin n) B)
    (hQ : ∀ h : H,
      Matrix.GeneralLinearGroup.map (algebraMap F B) (ρ_H h) *
        Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom H B h) Q = Q) :
    PadicHodge.IsPeriodAdmissible B (pelMatrixRep ρ_H) := by
  rw [PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap]
  refine ⟨PadicHodge.injective_fontaineComparisonMap B (pelMatrixRep ρ_H), ?_⟩
  let colVec : Fin n → B ⊗[F] (Fin n → F) := fun k ↦
    ∑ i : Fin n, (Q.val i k) ⊗ₜ[F] Pi.single i (1 : F)
  have hcol_inv : ∀ (k : Fin n) (h : H),
      PadicHodge.periodDiagLin B (pelMatrixRep ρ_H) h (colVec k) = colVec k := by
    intro k h
    dsimp only [colVec]
    rw [map_sum]
    have hstep : ∀ i : Fin n,
        PadicHodge.periodDiagLin B (pelMatrixRep ρ_H) h
          ((Q.val i k) ⊗ₜ[F] Pi.single i (1 : F)) =
          ∑ j : Fin n, ((h • Q.val i k) * algebraMap F B ((ρ_H h).val j i)) ⊗ₜ[F]
            Pi.single j (1 : F) := fun i ↦ by
      rw [PadicHodge.periodDiagLin_tmul]
      have hv : pelMatrixRep ρ_H h (Pi.single i (1 : F)) =
          ∑ j : Fin n, ((ρ_H h).val j i) • Pi.single j (1 : F) := by
        funext j
        simp [pelMatrixRep_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
      rw [hv, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← TensorProduct.sum_tmul]
    congr 1
    have hjk := congrArg (fun M : GL (Fin n) B ↦ M.val j k) (hQ h)
    change (∑ i : Fin n, algebraMap F B ((ρ_H h).val j i) * (h • Q.val i k)) = Q.val j k at hjk
    simpa only [mul_comm] using hjk
  let dCol : Fin n → PadicHodge.fontaineDieudonne B (pelMatrixRep ρ_H) :=
    fun k ↦ ⟨colVec k, hcol_inv k⟩
  let Qinv : Matrix (Fin n) (Fin n) B := (Q⁻¹ : GL (Fin n) B).val
  have hbasis_mem : ∀ j : Fin n,
      (1 : B) ⊗ₜ[F] Pi.single j (1 : F) ∈
        LinearMap.range (PadicHodge.fontaineComparisonMap B (pelMatrixRep ρ_H)) := by
    intro j
    refine ⟨∑ k : Fin n,
      (Qinv k j) ⊗ₜ[PadicHodge.periodFixedField H F B] dCol k, ?_⟩
    rw [map_sum]
    simp only [PadicHodge.fontaineComparisonMap_tmul, dCol, colVec, Finset.smul_sum]
    have hsmul : ∀ (k i : Fin n),
        (Qinv k j) • ((Q.val i k) ⊗ₜ[F] (Pi.single i (1 : F) : Fin n → F)) =
          (Q.val i k * Qinv k j) ⊗ₜ[F] (Pi.single i (1 : F) : Fin n → F) := fun k i ↦ by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
    simp_rw [hsmul]
    rw [Finset.sum_comm]
    have hprod : ∀ i : Fin n,
        (∑ k : Fin n, Q.val i k * Qinv k j) = (1 : Matrix (Fin n) (Fin n) B) i j := fun i ↦
      congrFun (congrFun (Units.mul_inv Q) i) j
    simp_rw [← TensorProduct.sum_tmul, hprod]
    rw [Finset.sum_eq_single j]
    · rw [Matrix.one_apply_eq]
    · intro i _ hij
      rw [Matrix.one_apply_ne hij, TensorProduct.zero_tmul]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  intro z
  rw [← LinearMap.mem_range]
  refine TensorProduct.inductionOn z (fun b v ↦ ?_)
    (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
  have hv_sum : v = ∑ j : Fin n, v j • Pi.single j (1 : F) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv_sum, TensorProduct.tmul_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hterm : b ⊗ₜ[F] (v j • Pi.single j (1 : F)) =
      (b * algebraMap F B (v j)) • ((1 : B) ⊗ₜ[F] Pi.single j (1 : F)) := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, mul_comm (algebraMap F B (v j)) b]
  rw [hterm]
  exact Submodule.smul_mem _ _ (hbasis_mem j)

/-- Specialization of `isPeriodAdmissible_of_semilinear_trivialization` to `pelLocalDecompRep` over
$L = \perp$ ($\mathbb{Q}_\ell \subseteq \overline{\mathbb{Q}}_\ell$) for any diagonal local
representation trivialized by units `u : Fin n → Bˣ`. -/
theorem isPeriodAdmissible_pelLocalDecompRep_of_diagUnits
    {E B : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    [Field B] [Algebra ℚ_[ℓ] B] [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) B]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ] B] (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ : let _ := τ_ℓ.toAlgebra; AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (ρ_bot : Field.absoluteGaloisGroup E →*
      GL (Fin n) (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)))
    (c : Fin n → pelLocalDecompGroup ℓ τ_ℓ →* ℚ_[ℓ]ˣ)
    (hc : ∀ g : pelLocalDecompGroup ℓ τ_ℓ,
      Matrix.GeneralLinearGroup.map (IntermediateField.botEquiv ℚ_[ℓ] (PadicAlgCl ℓ)).toRingHom
        (ρ_bot (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g)) = diagonalGL (fun k : Fin n ↦ c k g))
    (u : Fin n → Bˣ)
    (hu : ∀ (k : Fin n) (g : pelLocalDecompGroup ℓ τ_ℓ),
      g.1 • (u k : B) = algebraMap ℚ_[ℓ] B (c k g : ℚ_[ℓ]) * (u k : B)) :
    PadicHodge.IsPeriodAdmissible B (pelLocalDecompRep ℓ τ_ℓ ext_τ ⊥ ρ_bot) := by
  let H := pelLocalDecompGroup ℓ τ_ℓ
  let eBot := IntermediateField.botEquiv ℚ_[ℓ] (PadicAlgCl ℓ)
  let ρ_Q : H →* GL (Fin n) ℚ_[ℓ] := pelDiagUnitsHom c
  let Q : GL (Fin n) B := diagonalGL (fun k : Fin n ↦ (u k)⁻¹)
  have hQ : ∀ g : H,
      Matrix.GeneralLinearGroup.map (algebraMap ℚ_[ℓ] B) (ρ_Q g) *
        Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom H B g) Q = Q := fun g ↦ by
    rw [show ρ_Q g = diagonalGL (fun k ↦ c k g) from rfl,
      show Q = diagonalGL (fun k ↦ (u k)⁻¹) from rfl,
      map_diagonalGL_units, map_diagonalGL_units, diagonalGL_mul_units]
    congr 1; funext i
    let gu := Units.map (MulSemiringAction.toRingHom H B g).toMonoidHom
    let cu := Units.map (algebraMap ℚ_[ℓ] B).toMonoidHom (c i g)
    have hgu : gu (u i) = cu * u i := Units.ext (hu i g)
    change cu * gu ((u i)⁻¹) = (u i)⁻¹
    rw [map_inv, hgu, _root_.mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  have hadm_Q : PadicHodge.IsPeriodAdmissible B (pelMatrixRep ρ_Q) :=
    isPeriodAdmissible_of_semilinear_trivialization ρ_Q Q hQ
  let linIso : (Fin n → (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))) ≃ₗ[ℚ_[ℓ]] (Fin n → ℚ_[ℓ]) :=
    LinearEquiv.piCongrRight fun _ ↦ eBot.toLinearEquiv
  let bIso : B ⊗[ℚ_[ℓ]] (Fin n → (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))) ≃ₗ[B]
      B ⊗[ℚ_[ℓ]] (Fin n → ℚ_[ℓ]) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) linIso
  have hdiag_iso : ∀ (g : H)
      (z : B ⊗[ℚ_[ℓ]] (Fin n → (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)))),
      bIso (PadicHodge.periodDiagLin B (pelLocalDecompRep ℓ τ_ℓ ext_τ ⊥ ρ_bot) g z) =
        PadicHodge.periodDiagLin B (pelMatrixRep ρ_Q) g (bIso z) := fun g z ↦ by
    refine TensorProduct.inductionOn z (fun b v ↦ ?_) (fun _ _ hx hy ↦ by
      rw [map_add, map_add, map_add, map_add, hx, hy])
    change (g • b) ⊗ₜ[ℚ_[ℓ]] (linIso (pelLocalDecompRep ℓ τ_ℓ ext_τ ⊥ ρ_bot g v)) =
      (g • b) ⊗ₜ[ℚ_[ℓ]] (pelMatrixRep ρ_Q g (linIso v))
    congr 1; funext i
    change eBot ((Matrix.mulVec (ρ_bot (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g)).val v) i) =
      (Matrix.mulVec (ρ_Q g).val (fun j ↦ eBot (v j))) i
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hix : eBot ((ρ_bot (pelLocalDecompToGlobal ℓ τ_ℓ ext_τ g)).val i x) = (ρ_Q g).val i x :=
      congrArg (fun M : GL (Fin n) ℚ_[ℓ] ↦ M.val i x) (hc g)
    rw [hix]
  let dieuIso :
      PadicHodge.fontaineDieudonne B (pelLocalDecompRep ℓ τ_ℓ ext_τ ⊥ ρ_bot) ≃ₗ[
        PadicHodge.periodFixedField H ℚ_[ℓ] B]
      PadicHodge.fontaineDieudonne B (pelMatrixRep ρ_Q) :=
    { toFun := fun d ↦ ⟨bIso d.1, fun g ↦ by rw [← hdiag_iso g d.1, d.2 g]⟩
      map_add' := fun d₁ d₂ ↦ Subtype.ext (map_add bIso d₁.1 d₂.1)
      map_smul' := fun r d ↦ Subtype.ext (bIso.map_smul (r : B) d.1)
      invFun := fun d ↦ ⟨bIso.symm d.1, fun g ↦ bIso.injective (by
        rw [hdiag_iso g (bIso.symm d.1), bIso.apply_symm_apply, d.2 g])⟩
      left_inv := fun d ↦ Subtype.ext (bIso.symm_apply_apply d.1)
      right_inv := fun d ↦ Subtype.ext (bIso.apply_symm_apply d.1) }
  rw [PadicHodge.isPeriodAdmissible_def]
  exact ⟨inferInstance,
    (LinearEquiv.finrank_eq dieuIso).trans (hadm_Q.2.trans (LinearEquiv.finrank_eq linIso.symm))⟩

end FontainePeriodUnitsAndAdmissibility

/-! ### 3. Quadratic Kummer Characters & $\ell$-Adic Cyclotomic Inertia/Frobenius Laws -/

section KummerAndCyclotomicFoundations

private def kummerRoot (E : Type*) [Field E] (d : ℤ) : AlgebraicClosure E :=
  if d = 1 then 1
  else Classical.choose (IsAlgClosed.exists_pow_nat_eq (d : AlgebraicClosure E) two_pos)

private lemma kummerRoot_sq (E : Type*) [Field E] (d : ℤ) :
    (kummerRoot E d) ^ 2 = (d : AlgebraicClosure E) := by
  dsimp only [kummerRoot]; split_ifs with hd1
  · subst hd1; norm_num
  · exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (d : AlgebraicClosure E) two_pos)

private lemma kummerRoot_ne_zero {E : Type*} [Field E] [CharZero E] {d : ℤ} (hd : d ≠ 0) :
    kummerRoot E d ≠ 0 := fun h0 ↦ by
  have hsq := kummerRoot_sq E d
  rw [h0, zero_pow two_ne_zero] at hsq
  exact (Int.cast_ne_zero.mpr hd) hsq.symm

private def kummerSignFun (E : Type*) [Field E] (d : ℤ) (σ : Field.absoluteGaloisGroup E) : ℤˣ :=
  @ite ℤˣ (AlgEquiv.toRingEquiv σ (kummerRoot E d) = kummerRoot E d)
    (Classical.propDecidable _) 1 (-1)

private lemma kummerSignFun_spec {E : Type*} [Field E] (d : ℤ) (σ : Field.absoluteGaloisGroup E) :
    AlgEquiv.toRingEquiv σ (kummerRoot E d) =
      ((kummerSignFun E d σ : ℤ) : AlgebraicClosure E) * kummerRoot E d := by
  classical
  dsimp only [kummerSignFun]
  have hsq : (AlgEquiv.toRingEquiv σ (kummerRoot E d)) ^ 2 = (kummerRoot E d) ^ 2 := by
    rw [← map_pow, kummerRoot_sq, map_intCast]
  split_ifs with heq
  · simp [heq]
  · simp [(sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left heq]

/-- Quadratic Kummer Galois sign character $\psi_{E, d} : G_E \to \mathbb{Z}^\times = \{\pm 1\}$. -/
def kummerQuadSignChar (E : Type*) [Field E] [CharZero E] (d : ℤ) (hd : d ≠ 0) :
    Field.absoluteGaloisGroup E →* ℤˣ where
  toFun := kummerSignFun E d
  map_one' := by
    classical
    dsimp only [kummerSignFun]
    have h1 : AlgEquiv.toRingEquiv (1 : Field.absoluteGaloisGroup E) (kummerRoot E d) =
        kummerRoot E d := rfl
    split_ifs with heq
    · rfl
    · exact absurd h1 heq
  map_mul' σ₁ σ₂ := by
    have h12 : (((kummerSignFun E d (σ₁ * σ₂) : ℤ) : AlgebraicClosure E)) * kummerRoot E d =
        (((kummerSignFun E d σ₁ * kummerSignFun E d σ₂ : ℤˣ) : ℤ) : AlgebraicClosure E) *
          kummerRoot E d := by
      rw [← kummerSignFun_spec d (σ₁ * σ₂)]
      change AlgEquiv.toRingEquiv σ₁ (AlgEquiv.toRingEquiv σ₂ (kummerRoot E d)) = _
      rw [kummerSignFun_spec d σ₂, map_mul, map_intCast, kummerSignFun_spec d σ₁,
        ← mul_assoc, mul_comm ((kummerSignFun E d σ₂ : ℤ) : AlgebraicClosure E),
        Units.val_mul, Int.cast_mul]
    exact Units.ext (Int.cast_injective (mul_right_cancel₀ (kummerRoot_ne_zero hd) h12))

/-- Existence of an algebraic square root $r \in \overline{E}$ of $d \in \mathbb{Z} \setminus \{0\}$
transforming under $G_E$ by `kummerQuadSignChar E d hd`. -/
theorem exists_root_kummerQuadSignChar (E : Type*) [Field E] [CharZero E] {d : ℤ} (hd : d ≠ 0) :
    ∃ r : AlgebraicClosure E, r ^ 2 = algebraMap ℚ (AlgebraicClosure E) (d : ℚ) ∧
      ∀ σ : Field.absoluteGaloisGroup E,
        AlgEquiv.toRingEquiv σ r = ((kummerQuadSignChar E d hd σ : ℤ) : AlgebraicClosure E) * r :=
  ⟨kummerRoot E d, by rw [kummerRoot_sq, eq_ratCast, Rat.cast_intCast], kummerSignFun_spec d⟩

/-- Triviality of `kummerQuadSignChar E 1 one_ne_zero`. -/
@[simp]
theorem kummerQuadSignChar_one_eq_one {E : Type*} [Field E] [CharZero E]
    (σ : Field.absoluteGaloisGroup E) : kummerQuadSignChar E 1 one_ne_zero σ = 1 := by
  have hr1 : kummerRoot E 1 = 1 := by
    dsimp only [kummerRoot]; split_ifs with h1
    · rfl
    · exact absurd rfl h1
  have hspec := kummerSignFun_spec (E := E) 1 σ
  rw [hr1, map_one, mul_one, ← Int.cast_one] at hspec
  exact Units.ext (Int.cast_injective hspec.symm)

/-- Krull-topology local constancy (hence continuity into any topological space $X$) of
`kummerQuadSignChar E d hd`. -/
theorem continuous_kummerQuadSignChar {E X : Type*} [Field E] [CharZero E]
    [TopologicalSpace X] {d : ℤ} (hd : d ≠ 0) (f : ℤˣ → X) :
    Continuous (fun σ : Field.absoluteGaloisGroup E ↦ f (kummerQuadSignChar E d hd σ)) := by
  rw [continuous_iff_continuousAt]; intro g
  rw [ContinuousAt, Filter.tendsto_def]; intro s hs
  have hgs : f (kummerQuadSignChar E d hd g) ∈ s := mem_of_mem_nhds hs
  let g' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := g
  let K_r : IntermediateField E (AlgebraicClosure E) :=
    IntermediateField.adjoin E ({kummerRoot E d} : Set (AlgebraicClosure E))
  have hfin : FiniteDimensional E K_r :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (kummerRoot E d))
  have hmem_nhds :
      (fun h : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E ↦ g' * h) ''
        (K_r.fixingSubgroup : Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)) ∈ nhds g' :=
    ((galGroupBasis E (AlgebraicClosure E)).nhds_hasBasis g').mem_of_mem
      ⟨K_r.fixingSubgroup, ⟨K_r, hfin, rfl⟩, rfl⟩
  refine Filter.mem_of_superset hmem_nhds ?_
  rintro σ ⟨h, hh, rfl⟩
  let h_abs : Field.absoluteGaloisGroup E := h
  have hfix : AlgEquiv.toRingEquiv h_abs (kummerRoot E d) = 1 * kummerRoot E d := by
    rw [one_mul]
    exact (IntermediateField.mem_fixingSubgroup_iff K_r h).mp hh (kummerRoot E d)
      (IntermediateField.subset_adjoin E _ (Set.mem_singleton _))
  have hcast : ((kummerQuadSignChar E d hd h_abs : ℤ) : AlgebraicClosure E) =
      ((1 : ℤ) : AlgebraicClosure E) := by
    rw [Int.cast_one]
    exact mul_right_cancel₀ (kummerRoot_ne_zero hd) ((kummerSignFun_spec d h_abs).symm.trans hfix)
  have hh1 : kummerQuadSignChar E d hd h_abs = 1 := Units.ext (Int.cast_injective hcast)
  change f (kummerQuadSignChar E d hd (g * h_abs)) ∈ s
  rw [map_mul, hh1, mul_one]; exact hgs

private lemma kummerQuadSignChar_map_ringEquiv {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] (e : K ≃+* L) {d : ℤ} (hd : d ≠ 0) (σ : Field.absoluteGaloisGroup L) :
    kummerQuadSignChar K d hd (Field.absoluteGaloisGroup.map e.toRingHom σ) =
      kummerQuadSignChar L d hd σ := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  let liftAlg : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := liftAlg.toAlgebra
  let φ : AlgebraicClosure K →+* AlgebraicClosure L :=
    algebraMap (AlgebraicClosure K) (AlgebraicClosure L)
  have hcomm : φ (AlgEquiv.toRingEquiv (Field.absoluteGaloisGroup.map e.toRingHom σ)
      (kummerRoot K d)) = AlgEquiv.toRingEquiv σ (φ (kummerRoot K d)) :=
    TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K L σ (kummerRoot K d)
  have hφ_sq : (φ (kummerRoot K d)) ^ 2 = (kummerRoot L d) ^ 2 := by
    rw [← map_pow, kummerRoot_sq, map_intCast, kummerRoot_sq]
  have hφ_ne : φ (kummerRoot K d) ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr (kummerRoot_ne_zero hd)
  rw [kummerSignFun_spec d _, map_mul, map_intCast] at hcomm
  have hrhs : AlgEquiv.toRingEquiv σ (φ (kummerRoot K d)) =
      ((kummerQuadSignChar L d hd σ : ℤ) : AlgebraicClosure L) * φ (kummerRoot K d) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hφ_sq with heq | hneg
    · rw [heq, kummerSignFun_spec d σ]; rfl
    · rw [hneg, map_neg, kummerSignFun_spec d σ, mul_neg]; rfl
  rw [hrhs] at hcomm
  exact Units.ext (Int.cast_injective (mul_right_cancel₀ hφ_ne hcomm))

/-- Invariance of `kummerQuadSignChar E d hd` under the CM Galois involution for rational
$d \in \mathbb{Z} \setminus \{0\}$. -/
theorem kummerQuadSignChar_cmConj {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {d : ℤ} (hd : d ≠ 0) (σ : Field.absoluteGaloisGroup E) :
    kummerQuadSignChar E d hd
        (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) =
      kummerQuadSignChar E d hd σ := by
  rw [TauCeti.absoluteGaloisGroupMapEquiv_apply]
  exact kummerQuadSignChar_map_ringEquiv (IsCMField.complexConj E).toRingEquiv hd σ

private lemma finite_places_containing_nat {E : Type*} [Field E] [NumberField E]
    {m : ℕ} (hm : m ≠ 0) :
    { w : HeightOneSpectrum (𝓞 E) | ((m : ℕ) : 𝓞 E) ∈ w.asIdeal }.Finite := by
  let B : ℕ := m ^ Module.finrank ℤ (𝓞 E)
  have hB_pos : 0 < B := pow_pos (Nat.pos_of_ne_zero hm) _
  have hfin_I : { I : Ideal (𝓞 E) | Ideal.absNorm I ≤ B }.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_le B
  have hsub : { w : HeightOneSpectrum (𝓞 E) | ((m : ℕ) : 𝓞 E) ∈ w.asIdeal } ⊆
      HeightOneSpectrum.asIdeal ⁻¹' { I : Ideal (𝓞 E) | Ideal.absNorm I ≤ B } := fun w hw ↦ by
    change Ideal.absNorm w.asIdeal ≤ B
    have hdvd : Ideal.absNorm w.asIdeal ∣ Ideal.absNorm (Ideal.span {((m : ℕ) : 𝓞 E)}) :=
      Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw))
    rw [Ideal.absNorm_span_natCast] at hdvd
    exact Nat.le_of_dvd hB_pos hdvd
  exact (hfin_I.preimage (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)).subset hsub

/-- Finite set of height-one places of $E$ potentially ramified in $E(\sqrt{d}) / E$. -/
def kummerRamifiedFinset (E : Type*) [Field E] [NumberField E] (d : ℤ) :
    Finset (HeightOneSpectrum (𝓞 E)) :=
  if hd : d = 0 ∨ d = 1 then ∅
  else
    have hm : 2 * d.natAbs ≠ 0 :=
      mul_ne_zero two_ne_zero (Int.natAbs_ne_zero.mpr (fun h ↦ hd (Or.inl h)))
    (finite_places_containing_nat (E := E) hm).toFinset

/-- At $d = 1$, `kummerRamifiedFinset E 1` is empty. -/
@[simp]
theorem kummerRamifiedFinset_one (E : Type*) [Field E] [NumberField E] :
    kummerRamifiedFinset E 1 = ∅ := by
  dsimp only [kummerRamifiedFinset]; split_ifs with hd01
  · rfl
  · exact False.elim (hd01 (Or.inr rfl))

/-- Membership characterization for `kummerRamifiedFinset E d` when $d \notin \{0, 1\}$. -/
theorem mem_kummerRamifiedFinset_iff {E : Type*} [Field E] [NumberField E]
    {d : ℤ} (hd0 : d ≠ 0) (hd1 : d ≠ 1) (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ kummerRamifiedFinset E d ↔ ((2 * d.natAbs : ℕ) : 𝓞 E) ∈ w.asIdeal := by
  dsimp only [kummerRamifiedFinset]; split_ifs with hd01
  · exact False.elim ((not_or.mpr ⟨hd0, hd1⟩) hd01)
  · rw [Set.Finite.mem_toFinset]; rfl

/-- Inertia triviality of `localCyclotomicCharacter ℓ E` at every prime $Q \mid \mathfrak{p}_w$
away from $\ell$ (`(ℓ : 𝓞 E) ∉ w.asIdeal`). -/
theorem inertia_le_ker_localCyclotomicCharacter {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [hp : Fact ℓ.Prime] {w : HeightOneSpectrum (𝓞 E)} (hℓw : (ℓ : 𝓞 E) ∉ w.asIdeal)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.LiesOver w.asIdeal]
    {γ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hγ : γ ∈ Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)) :
    TauCeti.localCyclotomicCharacter ℓ E (γ : Field.absoluteGaloisGroup E) = 1 := by
  let γ_abs : Field.absoluteGaloisGroup E := γ
  change TauCeti.localCyclotomicCharacter ℓ E γ_abs = 1
  rw [TauCeti.localCyclotomicCharacter_apply]
  apply Units.ext; refine PadicInt.ext_of_toZModPow.mp fun r ↦ ?_
  rw [Units.val_one, map_one]
  have : NeZero (ℓ ^ r) := ⟨(pow_pos hp.out.pos r).ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure E) (ℓ ^ r)
  have hζ_pow : ζ ^ (ℓ ^ r) = 1 := hζ.pow_eq_one
  let ζO : 𝓞 (AlgebraicClosure E) :=
    ⟨ζ, ⟨X ^ (ℓ ^ r) - 1, monic_X_pow_sub_C 1 (pow_pos hp.out.pos r).ne', by simp [hζ_pow]⟩⟩
  have hζO_pow : ζO ^ (ℓ ^ r) = 1 := Subtype.ext hζ_pow
  have hγ_eq : γ • ζO = ζO := by
    by_contra hne
    have hsub_ne : γ • ζO - ζO ≠ 0 := sub_ne_zero.mpr hne
    have hγζ_pow : (γ • ζO) ^ (ℓ ^ r) = 1 := by
      change (MulSemiringAction.toRingHom _ _ γ ζO) ^ (ℓ ^ r) = 1
      rw [← map_pow, hζO_pow, map_one]
    have hprod0 :
        (∑ i ∈ Finset.range (ℓ ^ r), (γ • ζO) ^ i * ζO ^ (ℓ ^ r - 1 - i)) * (γ • ζO - ζO) = 0 := by
      rw [geom_sum₂_mul, hγζ_pow, hζO_pow, sub_self]
    have hsum0 : ∑ i ∈ Finset.range (ℓ ^ r), (γ • ζO) ^ i * ζO ^ (ℓ ^ r - 1 - i) = 0 :=
      (mul_eq_zero.mp hprod0).resolve_right hsub_ne
    have hmk_eq : Ideal.Quotient.mk Q (γ • ζO) = Ideal.Quotient.mk Q ζO :=
      Ideal.Quotient.eq.mpr (Ideal.mem_inertia.mp hγ ζO)
    have hmk_sum : Ideal.Quotient.mk Q
        (∑ i ∈ Finset.range (ℓ ^ r), (γ • ζO) ^ i * ζO ^ (ℓ ^ r - 1 - i)) =
        ((ℓ ^ r : ℕ) : 𝓞 (AlgebraicClosure E) ⧸ Q) * (Ideal.Quotient.mk Q ζO) ^ (ℓ ^ r - 1) := by
      rw [map_sum]
      have hterm : ∀ i ∈ Finset.range (ℓ ^ r),
          Ideal.Quotient.mk Q ((γ • ζO) ^ i * ζO ^ (ℓ ^ r - 1 - i)) =
            (Ideal.Quotient.mk Q ζO) ^ (ℓ ^ r - 1) := fun i hi ↦ by
        have hexp_i : i + (ℓ ^ r - 1 - i) = ℓ ^ r - 1 := by
          have := Finset.mem_range.mp hi; omega
        rw [map_mul, map_pow, map_pow, hmk_eq, ← pow_add, hexp_i]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum0, map_zero] at hmk_sum
    have hmul_ζ : (((ℓ ^ r : ℕ) : 𝓞 (AlgebraicClosure E) ⧸ Q) *
        (Ideal.Quotient.mk Q ζO) ^ (ℓ ^ r - 1)) * Ideal.Quotient.mk Q ζO = 0 := by
      rw [← hmk_sum, zero_mul]
    have hpow_one : (Ideal.Quotient.mk Q ζO) ^ (ℓ ^ r - 1) * Ideal.Quotient.mk Q ζO = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (pow_pos hp.out.pos r), ← map_pow, hζO_pow, map_one]
    rw [mul_assoc, hpow_one, mul_one] at hmul_ζ
    have hmem_Q : ((ℓ ^ r : ℕ) : 𝓞 (AlgebraicClosure E)) ∈ Q :=
      Ideal.Quotient.eq_zero_iff_mem.mp hmul_ζ
    have hmem_w : ((ℓ : 𝓞 E) ^ r) ∈ w.asIdeal := by
      have hunder : Q.under (𝓞 E) = w.asIdeal :=
        (Ideal.LiesOver.over (P := Q) (p := w.asIdeal)).symm
      rw [← hunder, Ideal.mem_under, map_pow, map_natCast, ← Nat.cast_pow]; exact hmem_Q
    exact hℓw (w.isPrime.mem_of_pow_mem r hmem_w)
  have hspec := cyclotomicCharacter.spec ℓ γ.toRingEquiv ζ hζ_pow
  have hγ_val : γ.toRingEquiv ζ = ζ ^ 1 := by rw [pow_one]; exact congrArg Subtype.val hγ_eq
  rw [hγ_val] at hspec
  let c := (PadicInt.toZModPow r (cyclotomicCharacter (AlgebraicClosure E) ℓ γ.toRingEquiv : ℤ_[ℓ]))
  by_cases hr0 : r = 0
  · subst hr0
    have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  · have h1_lt : 1 < ℓ ^ r := one_lt_pow₀ hp.out.one_lt hr0
    apply ZMod.val_injective; rw [ZMod.val_one'' (ne_of_gt h1_lt)]
    exact (hζ.pow_inj h1_lt c.val_lt hspec).symm

/-- Evaluation of `cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m` at an arithmetic Frobenius
$\sigma$ above $w$ (`(ℓ : 𝓞 E) ∉ w.asIdeal`): returns $N(w)^m$. -/
theorem coe_cyclotomicCharacterPow_of_isArithFrobAt {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [hp : Fact ℓ.Prime] (m : ℤ)
    {w : HeightOneSpectrum (𝓞 E)} (hℓw : (ℓ : 𝓞 E) ∉ w.asIdeal)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.LiesOver w.asIdeal]
    {σ : Field.absoluteGaloisGroup E}
    (hσ : IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q) :
    (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m σ : PadicAlgCl ℓ) =
      ((Ideal.absNorm w.asIdeal : PadicAlgCl ℓ)) ^ m := by
  let q : ℕ := Ideal.absNorm w.asIdeal
  let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
  have hσ_alg : (MulSemiringAction.toAlgHom (𝓞 E) (𝓞 (AlgebraicClosure E)) σ').IsArithFrobAt Q :=
    hσ
  have hcyc_eq : ((TauCeti.localCyclotomicCharacter ℓ E σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (q : ℤ_[ℓ]) := by
    rw [TauCeti.localCyclotomicCharacter_apply]
    refine PadicInt.ext_of_toZModPow.mp fun r ↦ ?_
    rw [map_natCast]
    have : NeZero (ℓ ^ r) := ⟨(pow_pos hp.out.pos r).ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure E) (ℓ ^ r)
    have hζ_pow : ζ ^ (ℓ ^ r) = 1 := hζ.pow_eq_one
    let ζO : 𝓞 (AlgebraicClosure E) :=
      ⟨ζ, ⟨X ^ (ℓ ^ r) - 1, monic_X_pow_sub_C 1 (pow_pos hp.out.pos r).ne', by simp [hζ_pow]⟩⟩
    have hζO_pow : ζO ^ (ℓ ^ r) = 1 := Subtype.ext hζ_pow
    have hnot_Q : ((ℓ ^ r : ℕ) : 𝓞 (AlgebraicClosure E)) ∉ Q := fun hmem_Q ↦ by
      have hunder : Q.under (𝓞 E) = w.asIdeal :=
        (Ideal.LiesOver.over (P := Q) (p := w.asIdeal)).symm
      have hmem_w : ((ℓ : 𝓞 E) ^ r) ∈ w.asIdeal := by
        rw [← hunder, Ideal.mem_under, map_pow, map_natCast, ← Nat.cast_pow]; exact hmem_Q
      exact hℓw (w.isPrime.mem_of_pow_mem r hmem_w)
    have hfrob_ζO := hσ_alg.apply_of_pow_eq_one hζO_pow hnot_Q
    have hcard_q : Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = q := by
      rw [(Ideal.LiesOver.over (P := Q) (p := w.asIdeal)).symm, ← Ideal.absNorm_eq_natCard]
    rw [MulSemiringAction.toAlgHom_apply, hcard_q] at hfrob_ζO
    have hfrob_ζ : (σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E).toRingEquiv ζ = ζ ^ q :=
      congrArg Subtype.val hfrob_ζO
    have hspec := cyclotomicCharacter.spec ℓ
      (σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E).toRingEquiv ζ hζ_pow
    rw [hfrob_ζ] at hspec
    have hq_mod : ζ ^ ((q : ZMod (ℓ ^ r)).val) = ζ ^ q := by
      conv_lhs => rw [ZMod.val_natCast, hζ.eq_orderOf, pow_mod_orderOf]
    rw [← hq_mod] at hspec
    apply ZMod.val_injective
    exact (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hspec).symm
  let uq : ℤ_[ℓ]ˣ := TauCeti.localCyclotomicCharacter ℓ E σ
  have huq_map :
      ((Units.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).toMonoidHom uq : (PadicAlgCl ℓ)ˣ) :
        PadicAlgCl ℓ) = (q : PadicAlgCl ℓ) := by
    change algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (uq : ℤ_[ℓ]) = _; rw [hcyc_eq, map_natCast]
  rw [TauCeti.cyclotomicCharacterPow_apply, map_zpow, Units.val_zpow_eq_zpow_val, huq_map]

end KummerAndCyclotomicFoundations

end PaperLib
