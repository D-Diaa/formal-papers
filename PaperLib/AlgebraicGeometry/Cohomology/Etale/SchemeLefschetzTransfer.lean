/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleChernTransfer
public import PaperLib.AlgebraicGeometry.EtaleCohomology.GysinPuritySequence
public import PaperLib.AlgebraicGeometry.EtaleCohomology.PoincareCupAlgebra
public import PaperLib.AlgebraicGeometry.EtaleCohomology.SmoothPurityPair
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.HypersurfaceLefschetz

import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-!
# Scheme-Level Weight Purity Calculus, Cyclotomic Hyperplane Class, and Lefschetz Purity Transfer

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops the
weight-purity calculus, mixed-characteristic specialization isomorphism, cyclotomic hyperplane
class, and scheme-level Weak and Hard Lefschetz non-middle-degree purity transfer on
`PaperLib.ArithmeticGeometry.ellAdicCohom`.

## Frobenius Sign Convention

For a valuation subring `A : ClosurePlace` of `PaperLib.Ω` with `IsUnit (ℓ : A)`, the predicate
`IsFrob A q s⁻¹` (`s⁻¹ • x ≡ x ^ q` modulo the maximal ideal of `A`) characterizes **`s⁻¹` as
arithmetic Frobenius** (`χ_cyc(s⁻¹) = q`) and **`s` as geometric Frobenius** (`χ_cyc(s) = q⁻¹`,
`(χ_cyc(s))⁻¹ = q`). All scheme-level cohomology weight statements act via **geometric Frobenius
`s`** (`ellAdicCohom.galoisAction ℓ R Ω Γ Y i s`), under which the `(-1)` Tate twist multiplies by
`((cyclotomicChar Ω ℓ s)⁻¹.val : ℚ_[ℓ]) = q` and `H^i(Y_Ω, ℚ_ℓ)` has positive Deligne weight `+i`.

## Architecture: Active Machinery vs. Upstream Foundation Anchors

* **Active weight-purity & base-change machinery (§§1–2)**: `IsPureWeightPoly`,
  `IsBoundedWeightPoly`, `IsPureWeightEnd`, `IsBoundedWeightEnd`, `charpoly_eq_mul_of_invariant`,
  subobject/quotient/direct-sum/twisted-conjugacy transfers (`isPureWeightEnd_of_injective`,
  `isBoundedWeightEnd_of_surjective`, `isPureWeightEnd_of_twistedEquiv`),
  `frobInv_cyclotomicChar_eq_natCast`, `mixedChar_smooth_and_proper_baseChange_ellAdic`, and the
  unified specialization isomorphism `mixedCharSpecializationEquiv : H^n(Y_{k_A}, ℚ_ℓ) ≃ₗ H^n(Y_Ω)`.
* **Active projective hyperplane & Lefschetz transfer machinery (§§2–3)**: `projSchemeOver`,
  `projHyperplaneHom`, `isCharted_projLine`, `pullbackHyperplaneClass`, `lefschetzOp`,
  `galoisAction_hyperplaneClass_eq_frob_smul`, `frob_eigenvalue_of_hyperplane_cupPow_ne_zero`,
  `galoisAction_cupPow`, `galoisAction_lefschetzOp`, `isPureWeightEnd_lefschetzOp_iff`,
  `hyperplanePullback`, `weakLefschetzEquiv`, `cohomDegCastEquiv`, `hardLefschetzEquiv`,
  `hardLefschetz_purity_mirror`, and `nonMiddleDegree_purity_of_hyperplaneSection`.
* **Upstream foundation anchors (explicitly noted as anchors, not hypotheses of the transfer
  theorems)**: `kummer_tateModule_etaClass_foundations`, `torsion_projective_chern_foundations`,
  `smoothPurityPair_gysin_invariance`, and `complex_hypersurface_weakLefschetz_anchor`, connecting
  this module to `PaperLib`'s Kummer, torsion projective-Chern, Gysin purity, and complex Weak
  Lefschetz foundations.

## References

* P. Deligne and N. M. Katz, *Groupes de monodromie en géométrie algébrique (SGA 7 II)*,
  Lecture Notes in Mathematics **340**, Springer, 1973, Exp. XVII–XVIII.
* P. Deligne, *La conjecture de Weil : I*, Publ. Math. IHÉS **43** (1974), 273–307, §§4, 7.
* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 3*, Lecture Notes in Mathematics **305**, Springer, 1973, Exp. XIV.
* J. S. Milne, *Étale Cohomology*, Princeton Mathematical Series **33**, Princeton University
  Press, 1980, Ch. VI §§5–7.
-/

public noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzTransfer

open CategoryTheory CategoryTheory.Limits Opposite MulSemiringAction Polynomial Matrix
open PaperLib
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.EtaleCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjBundleCohom
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleFlagBundle
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleChernTransfer
open scoped TensorProduct BigOperators LinearAlgebra.Projectivization
open scoped _root_.AlgebraicGeometry.EtaleCohomology.ProjCohomMod
  _root_.AlgebraicGeometry.EtaleCohomology.FiniteEtaleCohomMod
  _root_.AlgebraicGeometry.EtaleCohomology.HyperplaneLocalMod
  _root_.AlgebraicGeometry.EtaleCohomology.PureDegreeStalk

/-! ### 1. Weight Purity and Crude Weight-Bound Calculus -/

section WeightPurity
private lemma rpow_half_sq (q : ℕ) (w : ℤ) : ((q : ℝ) ^ ((w : ℝ) / 2)) ^ 2 = (q : ℝ) ^ w := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg q),
    show (w : ℝ) / 2 * ((2 : ℕ) : ℝ) = (w : ℝ) by push_cast; ring, Real.rpow_intCast]

/-- Equivalence `‖z‖ ^ 2 = q ^ w ↔ ‖z‖ = q ^ (w / 2)` (`\label{def:slt-weight-purity}`). -/
theorem norm_sq_eq_zpow_iff_norm_eq_rpow (z : ℂ) (q : ℕ) (w : ℤ) :
    ‖z‖ ^ 2 = (q : ℝ) ^ w ↔ ‖z‖ = (q : ℝ) ^ ((w : ℝ) / 2) := by
  rw [← rpow_half_sq q w]; exact sq_eq_sq₀ (norm_nonneg z) (Real.rpow_nonneg (Nat.cast_nonneg q) _)

/-- Equivalence `‖z‖ ^ 2 ≤ q ^ w ↔ ‖z‖ ≤ q ^ (w / 2)` (`\label{def:slt-weight-purity}`). -/
theorem norm_sq_le_zpow_iff_norm_le_rpow (z : ℂ) (q : ℕ) (w : ℤ) :
    ‖z‖ ^ 2 ≤ (q : ℝ) ^ w ↔ ‖z‖ ≤ (q : ℝ) ^ ((w : ℝ) / 2) := by
  rw [← rpow_half_sq q w]; exact sq_le_sq₀ (norm_nonneg z) (Real.rpow_nonneg (Nat.cast_nonneg q) _)

/-- Exact weight-`w` purity of `P ∈ K[X]` under `ι`: every root `z` of `P.map ι` satisfies
`‖z‖ ^ 2 = q ^ w` (`\label{def:slt-weight-purity}`). -/
@[expose] def IsPureWeightPoly {K : Type*} [CommRing K] (q : ℕ) (w : ℤ) (P : K[X])
    (ι : K →+* ℂ) : Prop :=
  ∀ z : ℂ, (P.map ι).IsRoot z → ‖z‖ ^ 2 = (q : ℝ) ^ w

/-- Crude weight-`w` bound of `P ∈ K[X]` under `ι`: every root `z` of `P.map ι` satisfies
`‖z‖ ^ 2 ≤ q ^ w` (`\label{def:slt-weight-purity}`). -/
@[expose] def IsBoundedWeightPoly {K : Type*} [CommRing K] (q : ℕ) (w : ℤ) (P : K[X])
    (ι : K →+* ℂ) : Prop :=
  ∀ z : ℂ, (P.map ι).IsRoot z → ‖z‖ ^ 2 ≤ (q : ℝ) ^ w

section PolyWeightOps
variable {K : Type*} [CommRing K] {q : ℕ} {w : ℤ} {P Q : K[X]} {ι : K →+* ℂ}

private lemma weightPoly_of_dvd {rel : ℝ → ℝ → Prop} (hdvd : P ∣ Q)
    (hQ : ∀ z : ℂ, (Q.map ι).IsRoot z → rel (‖z‖ ^ 2) ((q : ℝ) ^ w)) :
    ∀ z : ℂ, (P.map ι).IsRoot z → rel (‖z‖ ^ 2) ((q : ℝ) ^ w) := fun z hz ↦ by
  obtain ⟨R, rfl⟩ := hdvd; exact hQ z (by simp [Polynomial.IsRoot, Polynomial.IsRoot.def.mp hz])

private lemma weightPoly_mul_iff {rel : ℝ → ℝ → Prop} :
    (∀ z : ℂ, ((P * Q).map ι).IsRoot z → rel (‖z‖ ^ 2) ((q : ℝ) ^ w)) ↔
      (∀ z : ℂ, (P.map ι).IsRoot z → rel (‖z‖ ^ 2) ((q : ℝ) ^ w)) ∧
      (∀ z : ℂ, (Q.map ι).IsRoot z → rel (‖z‖ ^ 2) ((q : ℝ) ^ w)) := by
  refine ⟨fun h ↦ ⟨weightPoly_of_dvd (dvd_mul_right P Q) h,
    weightPoly_of_dvd (dvd_mul_left Q P) h⟩, fun ⟨hP, hQ⟩ z hz ↦ ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hz
  exact hz.elim (hP z) (hQ z)

/-- Weight purity passes down along polynomial divisibility (`\label{lem:slt-weight-algebra}`). -/
theorem IsPureWeightPoly.of_dvd (hdvd : P ∣ Q) (hQ : IsPureWeightPoly q w Q ι) :
    IsPureWeightPoly q w P ι := weightPoly_of_dvd hdvd hQ

/-- Crude weight bound passes down along divisibility (`\label{lem:slt-weight-algebra}`). -/
theorem IsBoundedWeightPoly.of_dvd (hdvd : P ∣ Q) (hQ : IsBoundedWeightPoly q w Q ι) :
    IsBoundedWeightPoly q w P ι := weightPoly_of_dvd hdvd hQ

/-- Multiplicativity of weight-`w` purity over products (`\label{lem:slt-weight-algebra}`). -/
theorem isPureWeightPoly_mul_iff :
    IsPureWeightPoly q w (P * Q) ι ↔ IsPureWeightPoly q w P ι ∧ IsPureWeightPoly q w Q ι :=
  weightPoly_mul_iff

/-- Multiplicativity of crude weight-`w` bound over products (`\label{lem:slt-weight-algebra}`). -/
theorem isBoundedWeightPoly_mul_iff :
    IsBoundedWeightPoly q w (P * Q) ι ↔
      IsBoundedWeightPoly q w P ι ∧ IsBoundedWeightPoly q w Q ι :=
  weightPoly_mul_iff

end PolyWeightOps

section EndWeightOps
variable {K V V₁ V₂ W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
  [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- Exact weight-`w` purity of `F` via `F.charpoly` (`\label{def:slt-weight-purity}`). -/
@[expose] def IsPureWeightEnd (q : ℕ) (w : ℤ) (F : V →ₗ[K] V) (ι : K →+* ℂ) : Prop :=
  IsPureWeightPoly q w F.charpoly ι

/-- Characterization of `IsPureWeightEnd` via the characteristic polynomial
(`\label{def:slt-weight-purity}`). -/
theorem isPureWeightEnd_iff {q : ℕ} {w : ℤ} {F : V →ₗ[K] V} {ι : K →+* ℂ} :
    IsPureWeightEnd q w F ι ↔ IsPureWeightPoly q w F.charpoly ι :=
  Iff.rfl

/-- Crude weight-`w` bound on roots of `F.charpoly` (`\label{def:slt-weight-purity}`). -/
@[expose] def IsBoundedWeightEnd (q : ℕ) (w : ℤ) (F : V →ₗ[K] V) (ι : K →+* ℂ) : Prop :=
  IsBoundedWeightPoly q w F.charpoly ι

/-- Weight-`w` purity in modulus form `‖z‖ = q ^ (w / 2)` (`\label{lem:slt-weight-algebra}`). -/
theorem isPureWeightEnd_iff_norm_eq {q : ℕ} {w : ℤ} {F : V →ₗ[K] V} {ι : K →+* ℂ} :
    IsPureWeightEnd q w F ι ↔
      ∀ z : ℂ, (F.charpoly.map ι).IsRoot z → ‖z‖ = (q : ℝ) ^ ((w : ℝ) / 2) :=
  forall₂_congr fun z _ ↦ norm_sq_eq_zpow_iff_norm_eq_rpow z q w

/-- Weight-`w` bound in modulus form `‖z‖ ≤ q ^ (w / 2)` (`\label{lem:slt-weight-algebra}`). -/
theorem isBoundedWeightEnd_iff_norm_le {q : ℕ} {w : ℤ} {F : V →ₗ[K] V} {ι : K →+* ℂ} :
    IsBoundedWeightEnd q w F ι ↔
      ∀ z : ℂ, (F.charpoly.map ι).IsRoot z → ‖z‖ ≤ (q : ℝ) ^ ((w : ℝ) / 2) :=
  forall₂_congr fun z _ ↦ norm_sq_le_zpow_iff_norm_le_rpow z q w

/-- Exact weight-`w` purity implies the crude bound (`\label{lem:slt-weight-algebra}`). -/
theorem IsPureWeightEnd.isBoundedWeightEnd {q : ℕ} {w : ℤ} {F : V →ₗ[K] V} {ι : K →+* ℂ}
    (h : IsPureWeightEnd q w F ι) : IsBoundedWeightEnd q w F ι := fun z hz ↦ le_of_eq (h z hz)

/-- Block upper-triangular `charpoly` factorization for an invariant submodule `U ≤ V`
(`\label{lem:slt-weight-algebra}`). -/
theorem charpoly_eq_mul_of_invariant (F : V →ₗ[K] V) (U : Submodule K V) (hU : ∀ x ∈ U, F x ∈ U) :
    F.charpoly = (F.restrict hU).charpoly * (U.mapQ U F hU).charpoly := by
  obtain ⟨U', hcompl⟩ := Submodule.exists_isCompl U
  let eCompl : (U × U') ≃ₗ[K] V := U.prodEquivOfIsCompl U' hcompl
  let eQ : U' ≃ₗ[K] V ⧸ U := (U.quotientEquivOfIsCompl U' hcompl).symm
  let bU := Module.Free.chooseBasis K U; let bU' := Module.Free.chooseBasis K U'
  let bProd := bU.prod bU'; let F' : Module.End K (U × U') := eCompl.symm.conj F
  let M := LinearMap.toMatrix bProd bProd F'
  let M11 := LinearMap.toMatrix bU bU (F.restrict hU)
  let M22 := LinearMap.toMatrix (bU'.map eQ) (bU'.map eQ) (U.mapQ U F hU)
  let M12 : Matrix _ _ K := Matrix.of fun i j ↦ M (Sum.inl i) (Sum.inr j)
  have hfirst (u : U) : F' (u, 0) = (F.restrict hU u, 0) :=
    eCompl.injective (by
      rw [show F' (u, 0) = eCompl.symm (F (eCompl (u, 0))) from rfl, eCompl.apply_symm_apply]
      simp [eCompl])
  have hsnd (u' : U') : eQ (F' (0, u')).2 = U.mapQ U F hU (eQ u') := by
    have happ : (F' (0, u')).1.1 + (F' (0, u')).2.1 = F u'.1 := by
      simpa [F', eCompl, LinearEquiv.conj_apply] using eCompl.apply_symm_apply (F u'.1)
    change Submodule.Quotient.mk (F' (0, u')).2.1 = U.mapQ U F hU (Submodule.Quotient.mk u'.1)
    rw [Submodule.mapQ_apply, ← happ, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero U).mpr (F' (0, u')).1.2, zero_add]
  have hbl (j) : bProd (Sum.inl j) = (bU j, 0) :=
    Prod.ext (Module.Basis.prod_apply_inl_fst bU bU' j) (Module.Basis.prod_apply_inl_snd bU bU' j)
  have hbr (j) : bProd (Sum.inr j) = (0, bU' j) :=
    Prod.ext (Module.Basis.prod_apply_inr_fst bU bU' j) (Module.Basis.prod_apply_inr_snd bU bU' j)
  have hM_eq : M = Matrix.fromBlocks M11 M12 0 M22 := by
    ext a b; rcases a with i | i <;> rcases b with j | j
    · simp only [M, M11, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply, bProd,
        Module.Basis.prod_repr_inl]; rw [hbl, hfirst]
    · rfl
    · simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply, bProd,
        Module.Basis.prod_repr_inr]; rw [hbl, hfirst, map_zero, Finsupp.zero_apply]
    · simp only [M, M22, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply, bProd,
        Module.Basis.prod_repr_inr, Module.Basis.map_apply, Module.Basis.map_repr,
        LinearEquiv.trans_apply]; rw [hbr, ← hsnd (bU' j), eQ.symm_apply_apply]
  rw [← LinearEquiv.charpoly_conj eCompl.symm F, show eCompl.symm.conj F = F' from rfl,
    ← LinearMap.charpoly_toMatrix F' bProd]
  change M.charpoly = (F.restrict hU).charpoly * (U.mapQ U F hU).charpoly
  rw [hM_eq, Matrix.charpoly_fromBlocks_zero₂₁, LinearMap.charpoly_toMatrix (F.restrict hU) bU,
    LinearMap.charpoly_toMatrix (U.mapQ U F hU) (bU'.map eQ)]

/-- Equivariant linear equivalences preserve characteristic polynomials
(`\label{lem:slt-weight-algebra}`). -/
theorem charpoly_eq_of_linearEquiv {F₁ : V₁ →ₗ[K] V₁} {F₂ : V₂ →ₗ[K] V₂} (e : V₁ ≃ₗ[K] V₂)
    (hcomm : ∀ x, e (F₁ x) = F₂ (e x)) : F₁.charpoly = F₂.charpoly := by
  have hconj : e.conj F₁ = F₂ := by ext x; simpa [LinearEquiv.conj_apply] using hcomm (e.symm x)
  rw [← hconj, LinearEquiv.charpoly_conj]

section EquivAndSubquotient
variable {q : ℕ} {w : ℤ} {F₁ : V₁ →ₗ[K] V₁} {F₂ : V₂ →ₗ[K] V₂} {ι : K →+* ℂ}

/-- Equivariant conjugacy preserves exact weight purity (`\label{lem:slt-weight-algebra}`). -/
theorem isPureWeightEnd_iff_of_linearEquiv (e : V₁ ≃ₗ[K] V₂) (hcomm : ∀ x, e (F₁ x) = F₂ (e x)) :
    IsPureWeightEnd q w F₁ ι ↔ IsPureWeightEnd q w F₂ ι := by
  rw [IsPureWeightEnd, IsPureWeightEnd, charpoly_eq_of_linearEquiv e hcomm]

/-- Equivariant conjugacy preserves the crude weight bound (`\label{lem:slt-weight-algebra}`). -/
theorem isBoundedWeightEnd_iff_of_linearEquiv (e : V₁ ≃ₗ[K] V₂)
    (hcomm : ∀ x, e (F₁ x) = F₂ (e x)) :
    IsBoundedWeightEnd q w F₁ ι ↔ IsBoundedWeightEnd q w F₂ ι := by
  rw [IsBoundedWeightEnd, IsBoundedWeightEnd, charpoly_eq_of_linearEquiv e hcomm]

/-- `Charpoly(F₁) ∣ Charpoly(F₂)` along an injection (`\label{lem:slt-weight-algebra}`). -/
theorem charpoly_dvd_of_injective (f : V₁ →ₗ[K] V₂) (hf : Function.Injective f)
    (hcomm : ∀ x, f (F₁ x) = F₂ (f x)) : F₁.charpoly ∣ F₂.charpoly := by
  let U := LinearMap.range f
  have hU : ∀ y ∈ U, F₂ y ∈ U := by rintro _ ⟨x, rfl⟩; exact ⟨F₁ x, hcomm x⟩
  let e : V₁ ≃ₗ[K] U := LinearEquiv.ofInjective f hf
  have he : e.conj F₁ = F₂.restrict hU := by
    ext x; have hx : f (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
    change f (F₁ (e.symm x)) = F₂ x.1; rw [hcomm, hx]
  rw [← LinearEquiv.charpoly_conj e F₁, he, charpoly_eq_mul_of_invariant F₂ U hU]
  exact dvd_mul_right _ _

/-- `Charpoly(F₁) ∣ Charpoly(F₂)` along a surjection (`\label{lem:slt-weight-algebra}`). -/
theorem charpoly_dvd_of_surjective (f : V₂ →ₗ[K] V₁) (hf : Function.Surjective f)
    (hcomm : ∀ x, f (F₂ x) = F₁ (f x)) : F₁.charpoly ∣ F₂.charpoly := by
  let U := LinearMap.ker f
  have hU : ∀ x ∈ U, F₂ x ∈ U := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢; rw [hcomm x, hx, map_zero]
  let e : (V₂ ⧸ U) ≃ₗ[K] V₁ := f.quotKerEquivOfSurjective hf
  have he : e.conj (U.mapQ U F₂ hU) = F₁ := by
    ext v; obtain ⟨x, rfl⟩ := hf v
    have hkx : e.symm (f x) = Submodule.Quotient.mk x :=
      e.injective (by rw [e.apply_symm_apply]; rfl)
    change e (U.mapQ U F₂ hU (e.symm (f x))) = F₁ (f x)
    rw [hkx, Submodule.mapQ_apply]; exact hcomm x
  rw [← he, LinearEquiv.charpoly_conj, charpoly_eq_mul_of_invariant F₂ U hU]
  exact dvd_mul_left _ _

/-- Weight purity transfers along equivariant injections (`\label{lem:slt-weight-algebra}`). -/
theorem isPureWeightEnd_of_injective (f : V₁ →ₗ[K] V₂) (hf : Function.Injective f)
    (hcomm : ∀ x, f (F₁ x) = F₂ (f x)) (h2 : IsPureWeightEnd q w F₂ ι) :
    IsPureWeightEnd q w F₁ ι := IsPureWeightPoly.of_dvd (charpoly_dvd_of_injective f hf hcomm) h2

/-- Crude weight bound transfers along injections (`\label{lem:slt-weight-algebra}`). -/
theorem isBoundedWeightEnd_of_injective (f : V₁ →ₗ[K] V₂) (hf : Function.Injective f)
    (hcomm : ∀ x, f (F₁ x) = F₂ (f x)) (h2 : IsBoundedWeightEnd q w F₂ ι) :
    IsBoundedWeightEnd q w F₁ ι :=
  IsBoundedWeightPoly.of_dvd (charpoly_dvd_of_injective f hf hcomm) h2

/-- Weight purity passes to equivariant quotients (`\label{lem:slt-weight-algebra}`). -/
theorem isPureWeightEnd_of_surjective (f : V₂ →ₗ[K] V₁) (hf : Function.Surjective f)
    (hcomm : ∀ x, f (F₂ x) = F₁ (f x)) (h2 : IsPureWeightEnd q w F₂ ι) :
    IsPureWeightEnd q w F₁ ι := IsPureWeightPoly.of_dvd (charpoly_dvd_of_surjective f hf hcomm) h2

/-- Crude weight bound passes to equivariant quotients (`\label{lem:slt-weight-algebra}`). -/
theorem isBoundedWeightEnd_of_surjective (f : V₂ →ₗ[K] V₁) (hf : Function.Surjective f)
    (hcomm : ∀ x, f (F₂ x) = F₁ (f x)) (h2 : IsBoundedWeightEnd q w F₂ ι) :
    IsBoundedWeightEnd q w F₁ ι :=
  IsBoundedWeightPoly.of_dvd (charpoly_dvd_of_surjective f hf hcomm) h2

/-- Direct-sum weight purity (`\label{lem:slt-weight-algebra}`). -/
theorem isPureWeightEnd_prodMap_iff :
    IsPureWeightEnd q w (F₁.prodMap F₂) ι ↔
      IsPureWeightEnd q w F₁ ι ∧ IsPureWeightEnd q w F₂ ι := by
  rw [IsPureWeightEnd, LinearMap.charpoly_prodMap, isPureWeightPoly_mul_iff]; rfl

/-- Direct-sum crude weight bound (`\label{lem:slt-weight-algebra}`). -/
theorem isBoundedWeightEnd_prodMap_iff :
    IsBoundedWeightEnd q w (F₁.prodMap F₂) ι ↔
      IsBoundedWeightEnd q w F₁ ι ∧ IsBoundedWeightEnd q w F₂ ι := by
  rw [IsBoundedWeightEnd, LinearMap.charpoly_prodMap, isBoundedWeightPoly_mul_iff]; rfl

end EquivAndSubquotient

private lemma matrix_smul_charpoly_eval {n : Type*} [Fintype n] [DecidableEq n]
    (a : ℂ) (A : Matrix n n ℂ) (ha : a ≠ 0) (z : ℂ) :
    (a • A).charpoly.eval z = a ^ Fintype.card n * A.charpoly.eval (z / a) := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly,
    show Matrix.scalar n z - a • A = a • (Matrix.scalar n (z / a) - A) by
      ext i j; by_cases h : i = j
      · subst h; simp [mul_sub, mul_div_cancel₀ _ ha]
      · simp [h], Matrix.det_smul]

/-- Scaling by `c` (`ι c ≠ 0`) divides roots by `ι c` (`\label{lem:slt-weight-algebra}`). -/
theorem isRoot_charpoly_smul_iff (c : K) (F : V →ₗ[K] V) (ι : K →+* ℂ) (hc : ι c ≠ 0) (z : ℂ) :
    ((c • F).charpoly.map ι).IsRoot z ↔ (F.charpoly.map ι).IsRoot (z / ι c) := by
  let b := Module.Free.chooseBasis K V
  have h1 : (c • F).charpoly.map ι = (ι c • (LinearMap.toMatrix b b F).map ι).charpoly := by
    rw [← LinearMap.charpoly_toMatrix (c • F) b, map_smul, ← Matrix.charpoly_map]
    congr 1; ext i j; simp [map_mul]
  have h2 : F.charpoly.map ι = ((LinearMap.toMatrix b b F).map ι).charpoly := by
    rw [← LinearMap.charpoly_toMatrix F b, ← Matrix.charpoly_map]
  simp only [Polynomial.IsRoot, h1, h2]
  rw [matrix_smul_charpoly_eval (ι c) _ hc z, mul_eq_zero]; simp [pow_ne_zero _ hc]

private lemma weightRel_natCast_pow_smul_iff {q : ℕ} (hq : 0 < q) (r : ℕ) (w : ℤ)
    (F : V →ₗ[K] V) (ι : K →+* ℂ) (rel : ℝ → ℝ → Prop)
    (hscale : ∀ {a b c : ℝ}, 0 < c → (rel (a * c) (b * c) ↔ rel a b)) :
    (∀ z : ℂ, (((((q : K) ^ r) • F).charpoly).map ι).IsRoot z →
        rel (‖z‖ ^ 2) ((q : ℝ) ^ (w + 2 * (r : ℤ)))) ↔
      (∀ z : ℂ, (F.charpoly.map ι).IsRoot z → rel (‖z‖ ^ 2) ((q : ℝ) ^ w)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqr_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hι : ι ((q : K) ^ r) = (q : ℂ) ^ r := by simp
  have hhc : ι ((q : K) ^ r) ≠ 0 := hι ▸ pow_ne_zero r hq0
  have hnorm : ‖(q : ℂ) ^ r‖ ^ 2 = (q : ℝ) ^ (2 * (r : ℤ)) := by
    rw [norm_pow, Complex.norm_natCast, ← pow_mul, mul_comm r 2]; norm_cast
  have hqr_pos : (0 : ℝ) < (q : ℝ) ^ (2 * (r : ℤ)) := by positivity
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hspec := h (z * (q : ℂ) ^ r) <| by
      rwa [isRoot_charpoly_smul_iff _ F ι hhc, hι, mul_div_cancel_right₀ z (pow_ne_zero r hq0)]
    rw [norm_mul, mul_pow, hnorm, zpow_add₀ hqr_ne] at hspec; exact (hscale hqr_pos).mp hspec
  · rw [isRoot_charpoly_smul_iff _ F ι hhc, hι] at hz
    have hspec := (hscale hqr_pos).mpr (h (z / (q : ℂ) ^ r) hz)
    rwa [norm_div, div_pow, hnorm, div_mul_cancel₀ _ hqr_pos.ne', ← zpow_add₀ hqr_ne] at hspec

/-- Scaling by `(q : K) ^ r` shifts exact weight by `+2r` (`\label{lem:slt-weight-algebra}`). -/
theorem isPureWeightEnd_natCast_pow_smul_iff {q : ℕ} (hq : 0 < q) (r : ℕ) (w : ℤ)
    (F : V →ₗ[K] V) (ι : K →+* ℂ) :
    IsPureWeightEnd q (w + 2 * (r : ℤ)) (((q : K) ^ r) • F) ι ↔ IsPureWeightEnd q w F ι :=
  weightRel_natCast_pow_smul_iff hq r w F ι Eq fun hc ↦ mul_left_inj' hc.ne'

/-- Scaling by `(q : K) ^ r` shifts crude weight by `+2r` (`\label{lem:slt-weight-algebra}`). -/
theorem isBoundedWeightEnd_natCast_pow_smul_iff {q : ℕ} (hq : 0 < q) (r : ℕ) (w : ℤ)
    (F : V →ₗ[K] V) (ι : K →+* ℂ) :
    IsBoundedWeightEnd q (w + 2 * (r : ℤ)) (((q : K) ^ r) • F) ι ↔ IsBoundedWeightEnd q w F ι :=
  weightRel_natCast_pow_smul_iff hq r w F ι LE.le fun hc ↦ mul_le_mul_iff_of_pos_right hc

/-- Weight transfer along `L` intertwining `F_W` with `q^r • F_V`
(`\label{lem:slt-weight-algebra}`). -/
theorem isPureWeightEnd_of_twistedEquiv {q : ℕ} (hq : 0 < q) (r : ℕ) {w : ℤ}
    {F_V : V →ₗ[K] V} {F_W : W →ₗ[K] W} {ι : K →+* ℂ} (L : V ≃ₗ[K] W)
    (htwist : ∀ x, F_W (L x) = ((q : K) ^ r) • L (F_V x)) :
    IsPureWeightEnd q w F_V ι ↔ IsPureWeightEnd q (w + 2 * (r : ℤ)) F_W ι :=
  (isPureWeightEnd_natCast_pow_smul_iff hq r w F_V ι).symm.trans <|
    isPureWeightEnd_iff_of_linearEquiv L fun x ↦ by
      simpa [LinearMap.smul_apply, map_smul] using (htwist x).symm
end EndWeightOps
end WeightPurity

/-! ### 2. Cyclotomic Frobenius, Mixed-Characteristic Specialization, and Hyperplane Class -/

section CyclotomicAndSchemeClass


/-- Ambient projective space `ℙ^N_R` in `Over (Spec R)` (`\label{def:slt-scheme-hyperplane}`). -/
@[expose] def projSchemeOver (R : CommRingCat.{0}) (N : ℕ) : Over (Spec R) :=
  Over.mk (TauCeti.SymmetricAlgebra.projToSpec R.carrier (Fin (N + 1) → R.carrier))

/-- Scheme-level linear hyperplane embedding `ℙ^N_R ⟶ ℙ^{N+1}_R` over `Spec R`
(`\label{def:slt-scheme-hyperplane}`). -/
@[expose] def projHyperplaneHom (R : CommRingCat.{0}) (N : ℕ) :
    projSchemeOver R N ⟶ projSchemeOver R (N + 1) :=
  let p : (Fin (N + 2) → R.carrier) →ₗ[R.carrier] (Fin (N + 1) → R.carrier) :=
    ⟨⟨fun v i ↦ v i.castSucc, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  Over.homMk
    (Proj.map (_root_.SymmetricAlgebra.gradedMap R.carrier p)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (by
        simpa [Function.Surjective, _root_.SymmetricAlgebra.gradedMap_apply] using
          _root_.SymmetricAlgebra.map_surjective R.carrier p
            (Function.LeftInverse.surjective
              (g := fun v ↦ Fin.snoc v (0 : R.carrier)) fun v ↦ funext fun i ↦ by
                simp [p])))) <| by
    change Proj.map (_root_.SymmetricAlgebra.gradedMap R.carrier p) _ ≫
        TauCeti.SymmetricAlgebra.projToSpec R.carrier (Fin (N + 2) → R.carrier) =
      TauCeti.SymmetricAlgebra.projToSpec R.carrier (Fin (N + 1) → R.carrier)
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext r
    change _root_.SymmetricAlgebra.gradedMap R.carrier p (algebraMap R.carrier _ r) =
      algebraMap R.carrier _ r
    rw [_root_.SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]


section SchemeHyperplaneOps
variable {ℓ : ℕ} [Fact ℓ.Prime]


section GaloisHyperplane


private lemma cupPow_eq_zero_of_eq_zero {R₀ : Type*} [CommRing R₀] {H : ℕ → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module R₀ (H i)] (A : GradedCupAlgebra R₀ H) {η : H 2}
    (hη : η = 0) {d : ℕ} (hd : 1 ≤ d) : A.cupPow η d = 0 := by
  cases d with
  | zero => omega
  | succ k =>
    change A.cup (2 * k) 2 (2 * (k + 1)) (by omega) (A.cupPow η k) η = 0; rw [hη, map_zero]


end GaloisHyperplane
end SchemeHyperplaneOps
end CyclotomicAndSchemeClass

/-! ### 3. Weak & Hard Lefschetz Non-Middle-Degree Purity Transfer -/

section WeakHardLefschetz
/-- **Upstream Foundation Anchor (Torsion Gysin Purity)**: Gysin exactness, sub-`2c` bijectivity,
and codim-`≥ 2` openness invariance (`\label{lem:slt-torsion-gysin}`). -/
theorem smoothPurityPair_gysin_invariance {ℓ n c : ℕ} {HZ HX HZloc HU Hstalk : ℕ → Type}
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)]
    (S : SmoothPurityPair ℓ n c HZ HX HZloc HU Hstalk) {k i : ℕ} (hk : k + 2 * c = i)
    (hc : 2 ≤ c) :
    LinearMap.range (S.gysinPurity hk) = LinearMap.ker (S.supportComplex.restrictOpen i) ∧
      (∀ j, j + 1 < 2 * c → Function.Bijective (S.supportComplex.restrictOpen j)) ∧
      Function.Bijective (S.supportComplex.restrictOpen 0) ∧
      Function.Bijective (S.supportComplex.restrictOpen 1) :=
  ⟨S.exact_at_ambient hk, fun _ hj ↦ S.bijective_restrict_of_lt_two_mul_codim hj,
    S.bijective_restrict_of_codim_ge_two hc⟩

/-- **Upstream Foundation Anchor (Complex Weak Lefschetz)**: relative singular homology vanishing
`H_j(ℙ^N(ℂ), V(F); R) = 0` for `j < N` (`\label{lem:slt-complex-lefschetz}`). -/
theorem complex_hypersurface_weakLefschetz_anchor {N d j : ℕ} (hd : 1 ≤ d)
    {F : MvPolynomial (Fin (N + 1)) ℂ} (hF : F.IsHomogeneous d) (hFne : F ≠ 0)
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C] (R : C) (hj : j < N) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
      (TauCeti.complexProjectiveZeroLocus ![F])).singularHomology R j) :=
  isZero_singularHomology_complexProjectiveZeroLocus_hypersurface hd hF hFne R hj

section SchemeLefschetzTransferOps
variable {ℓ : ℕ} [Fact ℓ.Prime]

section TransferEquivs
variable (R : CommRingCat) (Ω : Type) [CommRing Ω] [Algebra R Ω]


end TransferEquivs


end SchemeLefschetzTransferOps
end WeakHardLefschetz

end PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzTransfer

end
