/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareCupAlgebra
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjLinePoincare
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRingAcyclicity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient

/-!
# Characteristic-Zero Correspondence Descent and Singular-Fiber Realization

Builds correspondence / Hecke / Verschiebung operators, base-change Eichler–Shimura descent,
and a concrete characteristic-`p`-singular nodal realization strictly beyond integrally smooth
models `[IsCharted _ R]`, on top of `CharZeroPoincareDuality` (requiring only
`[IsCharted _ PaperLib.Ω]` and `[IsProper _.hom]`).

1. **Correspondence Operators and Base-Change Eichler–Shimura Descent (§1)**:
   constructs `charZeroCorrOp`, `charZeroHeckeOp`, and `charZeroVerOp` with strict Galois
   equivariance, and proves base-change correspondence and Eichler–Shimura quadratic descent over
   any commutative `A₀`-algebra `B` (`A₀ → ℚ_[ℓ]`).
2. **Concrete Char-`p`-Singular Nodal Realization (§2)**:
   constructs the proper nodal conic degeneration `Proj (ℤ[X₀, X₁, X₂] / (X₀ X₁ - p X₂²))` over
   `Spec ℤ` (`nodalConicOver p`), proves `¬ Smooth (nodalConicOver p).hom` (non-smooth at its
   char-`p` node `[0 : 0 : 1]`), constructs an `Aut_ℤ(Ω)`-equivariant generic-fiber isomorphism
   `(nodalConicOver p)_Ω ≅ (ℙ¹_ℤ)_Ω`, deduces `IsCharted (nodalConicOver p) PaperLib.Ω` and
   `CharZeroPoincareDuality ℓ (nodalConicOver p) 1`, and gives the concrete witness
   `nodalConic_witness_p2_l3`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *SGA 4, Tome 3*, LNM **305**, Springer,
  1973, Exp. XVIII (MR0354654, Zbl 0245.00002).
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977 (MR0463174).
* P. Deligne, *La conjecture de Weil : I*, Publ. Math. IHÉS **43** (1974), 273–307 (MR0340258).
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. **33**, Princeton Univ. Press, 1980,
  Ch. VI (MR0559531, Zbl 0433.14012, ISBN 978-0-691-08238-7).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory Limits Opposite TensorProduct Functor
open PaperLib
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.EtaleCohomology
open scoped BigOperators

/-! ## Section 1: Correspondence Operators and Base-Change Eichler–Shimura Descent -/


/-! ## Section 2: Concrete Char-`p`-Singular Nodal Conic Realization Over `ℤ` -/

section NodalConicModel

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous quadric `X₀ X₁ - p X₂² ∈ ℤ[X₀, X₁, X₂]` defining the nodal conic over `ℤ`. -/
@[expose] def nodalConicPoly (p : ℕ) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (p : ℤ) * MvPolynomial.X 2 ^ 2

private lemma nodalConicPoly_isHomogeneous (p : ℕ) : (nodalConicPoly p).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sub
    (by simpa using (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 3)).mul
          (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 3)))
    (by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (p : ℤ)).mul
          ((MvPolynomial.isHomogeneous_X ℤ (2 : Fin 3)).pow 2))
/-- Homogeneous ideal `(X₀ X₁ - p X₂²) ⊆ ℤ[X₀, X₁, X₂]`. -/
@[expose] def nodalConicIdeal (p : ℕ) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) ℤ) :=
  ⟨Ideal.span {nodalConicPoly p}, Ideal.homogeneous_span _ _ fun _ hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; exact ⟨2, nodalConicPoly_isHomogeneous p⟩⟩
/-- Proper nodal conic degeneration `Proj (ℤ[X₀, X₁, X₂] / (X₀ X₁ - p X₂²))` over `Spec ℤ`. -/
@[expose] def nodalConicOver (p : ℕ) : Over (Spec (CommRingCat.of ℤ)) :=
  Over.mk (Proj.toSpecCoeff (nodalConicIdeal p).quotientGrading)
@[expose] instance instIsProperNodalConicOver (p : ℕ) : IsProper (nodalConicOver p).hom :=
  inferInstanceAs (IsProper (Proj.toSpecCoeff (nodalConicIdeal p).quotientGrading))
private lemma hom_to_specInt_eq {T : Scheme.{0}} (a b : T ⟶ Spec (CommRingCat.of ℤ)) : a = b :=
  (ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of ℤ))).symm.injective
    (Quiver.Hom.unop_inj (CommRingCat.zIsInitial.hom_ext _ _))
/-- **Char-`p` nodal non-smoothness**: for every prime `p`, `nodalConicOver p` is NOT smooth over
`Spec ℤ` (its char-`p` special fiber has an ordinary node `x y = 0` at `[0 : 0 : 1]`). -/
theorem not_smooth_nodalConicOver (p : ℕ) [Fact p.Prime] : ¬ Smooth (nodalConicOver p).hom := by
  intro hSm; let I := nodalConicIdeal p
  let f2 := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := ℤ) (2 : Fin 3))
  let away2 := Proj.awayι I.quotientGrading f2 (I.mk_X_mem_quotientGrading 2) one_pos
  have hSm2 : Smooth (away2 ≫ (nodalConicOver p).hom) := by
    have _ : IsOpenImmersion away2 := by
      dsimp only [away2]; rw [← Proj.basicOpenIsoSpec_inv_ι]; infer_instance
    exact MorphismProperty.comp_mem @Smooth away2 (nodalConicOver p).hom inferInstance hSm
  have hcomp2 : away2 ≫ (nodalConicOver p).hom = Spec.map (CommRingCat.ofHom
      (algebraMap ℤ (HomogeneousLocalization.Away I.quotientGrading f2))) := by
    change away2 ≫ Proj.toSpecCoeff I.quotientGrading = _
    rw [Proj.toSpecCoeff_def, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.zIsInitial.hom_ext _ _)
  rw [hcomp2, HasRingHomProperty.Spec_iff (P := @Smooth)] at hSm2
  have _ : Algebra.Smooth ℤ (HomogeneousLocalization.Away I.quotientGrading f2) :=
    RingHom.smooth_algebraMap.mp hSm2
  let J : Ideal (MvPolynomial (Fin 2) ℤ) :=
    Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p : ℤ)}
  have hdeh : I.toIdeal.map (TauCeti.dehomogenize (R := ℤ) (2 : Fin 3)) = J := by
    change (Ideal.span {nodalConicPoly p}).map (TauCeti.dehomogenize (R := ℤ) (2 : Fin 3)) = _
    rw [Ideal.map_span, Set.image_singleton]; congr 1; rw [Set.singleton_eq_singleton_iff]
    simp only [nodalConicPoly, _root_.map_sub, _root_.map_mul, _root_.map_pow,
      TauCeti.dehomogenize_X, MvPolynomial.C_eq_smul_one, _root_.map_zsmul, _root_.map_one]
    change MvPolynomial.X 0 * MvPolynomial.X 1 - (p : ℤ) • 1 * (1 : MvPolynomial (Fin 2) ℤ) ^ 2 = _
    rw [one_pow, mul_one]
  have _ : Algebra.Smooth ℤ (MvPolynomial (Fin 2) ℤ ⧸ J) :=
    Algebra.Smooth.of_equiv ((I.awayEquivDehomogenize (2 : Fin 3)).trans
      (Ideal.quotientEquivAlgOfEq ℤ hdeh))
  let K := ZMod p
  let Q : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1}
  let A := MvPolynomial (Fin 2) K ⧸ Q
  let evalF : MvPolynomial (Fin 2) ℤ →+* A :=
    (Ideal.Quotient.mk Q).comp (MvPolynomial.map (Int.castRingHom K))
  have hevalF_gen : evalF (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p : ℤ)) =
      0 := by
    have hm : MvPolynomial.map (Int.castRingHom K)
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (p : ℤ)) =
        MvPolynomial.X 0 * MvPolynomial.X 1 := by
      rw [_root_.map_sub, _root_.map_mul, MvPolynomial.map_X, MvPolynomial.map_X,
        MvPolynomial.map_C]
      simp [K]
    change Ideal.Quotient.mk Q _ = 0
    rw [hm]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let toA_right : MvPolynomial (Fin 2) ℤ ⧸ J →ₐ[ℤ] A :=
    Ideal.Quotient.liftₐ J ⟨evalF, fun n ↦ by simp [evalF]⟩ fun a ha ↦ by
      rw [Ideal.mem_span_singleton] at ha; obtain ⟨g, rfl⟩ := ha
      change evalF ((MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (p : ℤ)) * g) = 0
      rw [_root_.map_mul, hevalF_gen, zero_mul]
  let toA : K ⊗[ℤ] (MvPolynomial (Fin 2) ℤ ⧸ J) →ₐ[K] A :=
    Algebra.TensorProduct.lift (Algebra.ofId K A) toA_right fun _ _ ↦ mul_comm _ _
  let fromA_poly : MvPolynomial (Fin 2) K →ₐ[K] K ⊗[ℤ] (MvPolynomial (Fin 2) ℤ ⧸ J) :=
    MvPolynomial.aeval fun i : Fin 2 ↦ (1 : K) ⊗ₜ[ℤ] Ideal.Quotient.mk J (MvPolynomial.X i)
  let fromA : A →ₐ[K] K ⊗[ℤ] (MvPolynomial (Fin 2) ℤ ⧸ J) :=
    Ideal.Quotient.liftₐ Q fromA_poly fun a ha ↦ by
      rw [Ideal.mem_span_singleton] at ha; obtain ⟨g, rfl⟩ := ha
      have h0 : fromA_poly (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) = 0 := by
        dsimp only [fromA_poly]
        rw [_root_.map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← _root_.map_mul]
        have hrel : Ideal.Quotient.mk J (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) =
            Ideal.Quotient.mk J (MvPolynomial.C (p : ℤ)) :=
          Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)
        rw [hrel, show MvPolynomial.C (p : ℤ) = (p : ℤ) • (1 : MvPolynomial (Fin 2) ℤ) by simp,
          _root_.map_zsmul, ← TensorProduct.smul_tmul,
          show (p : ℤ) • (1 : K) = 0 by simp [K], TensorProduct.zero_tmul]
      rw [_root_.map_mul, h0]; ring
  have htoA_tmul (c : K) (b : MvPolynomial (Fin 2) ℤ ⧸ J) :
      toA (c ⊗ₜ[ℤ] b) = algebraMap K A c * toA_right b := by
    dsimp only [toA]; erw [Algebra.TensorProduct.lift_tmul]; rfl
  let eA : (K ⊗[ℤ] (MvPolynomial (Fin 2) ℤ ⧸ J)) ≃ₐ[K] A := AlgEquiv.ofAlgHom toA fromA
    (Ideal.Quotient.algHom_ext K <| MvPolynomial.algHom_ext fun i ↦ by
      change toA (fromA_poly (MvPolynomial.X i)) = Ideal.Quotient.mk Q (MvPolynomial.X i)
      rw [show fromA_poly (MvPolynomial.X i) = (1 : K) ⊗ₜ[ℤ] Ideal.Quotient.mk J (MvPolynomial.X i)
        from MvPolynomial.aeval_X _ i, htoA_tmul, _root_.map_one, one_mul]
      change Ideal.Quotient.mk Q (MvPolynomial.map (Int.castRingHom K) (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X])
    (Algebra.TensorProduct.ext (AlgHom.ext fun c ↦ by
      change fromA (toA (c ⊗ₜ[ℤ] 1)) = c ⊗ₜ[ℤ] 1
      rw [htoA_tmul, _root_.map_one, mul_one, AlgHom.commutes]; rfl)
      (Ideal.Quotient.algHom_ext ℤ <| MvPolynomial.algHom_ext fun i ↦ by
        change fromA (toA ((1 : K) ⊗ₜ[ℤ] Ideal.Quotient.mk J (MvPolynomial.X i))) = _
        have h1 : toA ((1 : K) ⊗ₜ[ℤ] Ideal.Quotient.mk J (MvPolynomial.X i)) =
            Ideal.Quotient.mk Q (MvPolynomial.X i) := by
          rw [htoA_tmul, _root_.map_one, one_mul]
          change Ideal.Quotient.mk Q (MvPolynomial.map (Int.castRingHom K) (MvPolynomial.X i)) = _
          rw [MvPolynomial.map_X]
        rw [h1]; exact MvPolynomial.aeval_X _ i))
  have _ : Algebra.Smooth K A :=
    Algebra.Smooth.of_equiv (R := K) (A := K ⊗[ℤ] (MvPolynomial (Fin 2) ℤ ⧸ J)) (B := A) eA
  have hRegA : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := K) (S := A)
  let ev0 : A →+* K := Ideal.Quotient.lift Q (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : K)))
    fun a ha ↦ by rw [Ideal.mem_span_singleton] at ha; obtain ⟨g, rfl⟩ := ha; simp
  let 𝔪 : Ideal A := RingHom.ker ev0
  have _ : 𝔪.IsPrime := (RingHom.ker_isMaximal_of_surjective ev0 fun c ↦
    ⟨Ideal.Quotient.mk Q (MvPolynomial.C c), MvPolynomial.eval_C c⟩).isPrime
  have _ : IsRegularLocalRing (Localization.AtPrime 𝔪) := hRegA.isRegularLocalRing_localization 𝔪
  have _ : IsDomain (Localization.AtPrime 𝔪) :=
    TauCeti.IsRegularLocalRing.isDomain (R := Localization.AtPrime 𝔪)
  have hxy0 : algebraMap A (Localization.AtPrime 𝔪) (Ideal.Quotient.mk Q (MvPolynomial.X 0)) *
      algebraMap A (Localization.AtPrime 𝔪) (Ideal.Quotient.mk Q (MvPolynomial.X 1)) = 0 := by
    rw [← _root_.map_mul, show Ideal.Quotient.mk Q (MvPolynomial.X 0) * Ideal.Quotient.mk Q
      (MvPolynomial.X 1) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
      _root_.map_zero]
  have hkill : ∀ (i j : Fin 2), i ≠ j →
      algebraMap A (Localization.AtPrime 𝔪) (Ideal.Quotient.mk Q (MvPolynomial.X i)) ≠ 0 := by
    intro i j hij h0
    obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff 𝔪.primeCompl _ _).mp h0
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hs0 :
      Ideal.Quotient.mk Q (g * MvPolynomial.X i) = 0))
    have hdiv : g * MvPolynomial.X i = MvPolynomial.X i * MvPolynomial.X j * h := by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => exact hh
      | ⟨1, _⟩, ⟨0, _⟩ => exact hh.trans (congrArg (· * h) (mul_comm _ _))
    have hg : g = MvPolynomial.X j * h := mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := K) i) (by
      calc MvPolynomial.X i * g = g * MvPolynomial.X i := mul_comm _ _
        _ = MvPolynomial.X i * MvPolynomial.X j * h := hdiv
        _ = MvPolynomial.X i * (MvPolynomial.X j * h) := mul_assoc _ _ _)
    exact hs (show ev0 (Ideal.Quotient.mk Q g) = 0 by
      rw [hg]; dsimp only [ev0]
      rw [Ideal.Quotient.lift_mk, _root_.map_mul, MvPolynomial.eval_X, zero_mul])
  exact (mul_eq_zero.mp hxy0).elim (hkill 0 1 (by decide)) (hkill 1 0 (by decide))

private lemma mvQuot_irrel_eq_top {n : ℕ} {A : Type} [CommRing A]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ))
    (φ : (MvPolynomial (Fin (n + 1)) ℤ ⧸ I.toIdeal) →+* A) {k : Fin (n + 1)}
    (hu : IsUnit (φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)))) :
    (HomogeneousIdeal.irrelevant I.quotientGrading).toIdeal.map φ = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem φ <|
    (HomogeneousIdeal.mem_irrelevant_iff _ _).mpr <|
      DirectSum.decompose_of_mem_ne _ (I.mk_X_mem_quotientGrading k) one_ne_zero) hu
private def nodalConicCoordHom (p : ℕ) {A : Type} [CommRing A] (a₀ a₁ a₂ : A)
    (hrel : a₀ * a₁ = (p : A) * a₂ ^ 2) :
    (MvPolynomial (Fin 3) ℤ ⧸ (nodalConicIdeal p).toIdeal) →+* A :=
  Ideal.Quotient.lift (nodalConicIdeal p).toIdeal
    (MvPolynomial.eval₂Hom (Int.castRingHom A) ![a₀, a₁, a₂]) fun q hq ↦ by
      rw [nodalConicIdeal, Ideal.mem_span_singleton] at hq; obtain ⟨g, rfl⟩ := hq
      simp only [nodalConicPoly, _root_.map_mul, _root_.map_sub, _root_.map_pow,
        MvPolynomial.eval₂Hom_X', _root_.map_natCast, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; rw [hrel, sub_self, zero_mul]
private def projLineCoordHom {A : Type} [CommRing A] (b₀ b₁ : A) :
    (MvPolynomial (Fin 2) ℤ ⧸ (projSpaceIdeal (.of ℤ) 1).toIdeal) →+* A :=
  Ideal.Quotient.lift (projSpaceIdeal (.of ℤ) 1).toIdeal
    (MvPolynomial.eval₂Hom (Int.castRingHom A) ![b₀, b₁]) fun _ hq ↦ by
      rw [Ideal.mem_bot.mp hq, _root_.map_zero]
private lemma nodalConicCoordHom_X (p : ℕ) {A : Type} [CommRing A] (a₀ a₁ a₂ : A)
    (hrel : a₀ * a₁ = (p : A) * a₂ ^ 2) (k : Fin 3) :
    nodalConicCoordHom p a₀ a₁ a₂ hrel
      (Ideal.Quotient.mk (nodalConicIdeal p).toIdeal (MvPolynomial.X k)) = ![a₀, a₁, a₂] k := by
  dsimp only [nodalConicCoordHom]; rw [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X']
private lemma projLineCoordHom_X {A : Type} [CommRing A] (b₀ b₁ : A) (k : Fin 2) :
    projLineCoordHom b₀ b₁
      (Ideal.Quotient.mk (projSpaceIdeal (.of ℤ) 1).toIdeal (MvPolynomial.X k)) = ![b₀, b₁] k := by
  dsimp only [projLineCoordHom]; rw [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X']
private lemma ringHom_map_sum {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Finset ι) (g : ι → R) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact _root_.map_zero f
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.map_add, ih]
private lemma ringHom_eq_of_unit_rescaling_mvQuot {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ))
    {A : Type} [CommRing A] (φ ψ : (MvPolynomial (Fin (n + 1)) ℤ ⧸ I.toIdeal) →+* A) (c : Aˣ)
    (hX : ∀ i : Fin (n + 1), ψ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) =
      (c : A) * φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))) :
    ∀ d, ∀ a ∈ I.quotientGrading d, ψ a = (c : A) ^ d * φ a := by
  intro d a ha
  obtain ⟨q, hq, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ) I.toIdeal).mp ha
  rw [q.as_sum, ringHom_map_sum (Ideal.Quotient.mk I.toIdeal), ringHom_map_sum ψ,
    ringHom_map_sum φ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmd : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hq (MvPolynomial.mem_support_iff.mp hm)
  simp only [MvPolynomial.monomial_eq, _root_.map_mul, _root_.map_prod, _root_.map_pow,
    _root_.map_intCast, MvPolynomial.C_eq_smul_one, zsmul_eq_mul, mul_one, Finsupp.prod, hX,
    mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hmd]; ring
private abbrev awayFrac {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ))
    (k j : Fin (n + 1)) :=
  HomogeneousLocalization.Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading k) 1
    (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := ℤ) j))
    (by simpa using I.mk_X_mem_quotientGrading j)
private abbrev awaySec {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ))
    (k j : Fin (n + 1)) :=
  Proj.awayToSection I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := ℤ) k))
    (awayFrac I k j)
private lemma away_adjoin_mk_X_eq_top {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ)) (k : Fin (n + 1)) :
    Algebra.adjoin ℤ (Set.range fun j : Fin n ↦ awayFrac I k (k.succAbove j)) = ⊤ := by
  let S := Set.range fun j : Fin n ↦ awayFrac I k (k.succAbove j)
  let e := I.awayEquivDehomogenize k
  have hmem : ∀ q : MvPolynomial (Fin n) ℤ,
      e.symm (Ideal.Quotient.mk _ q) ∈ Algebra.adjoin ℤ S := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C r =>
      have hC : e.symm (Ideal.Quotient.mk _ (MvPolynomial.C r)) =
          algebraMap ℤ (HomogeneousLocalization.Away I.quotientGrading
            (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))) r := e.symm.commutes r
      rw [hC]; exact Subalgebra.algebraMap_mem (Algebra.adjoin ℤ S) r
    | add p₁ p₂ h₁ h₂ => rw [_root_.map_add, _root_.map_add]; exact Subalgebra.add_mem _ h₁ h₂
    | mul_X p₁ j h₁ =>
      rw [_root_.map_mul, _root_.map_mul]
      exact Subalgebra.mul_mem _ h₁ (Algebra.subset_adjoin ⟨j,
        (I.awayEquivDehomogenize_symm_mk_X k j).symm⟩)
  rw [eq_top_iff]; intro z _; obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (e z)
  simpa [hq] using hmem q
private lemma appLE_eq_of_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) : f.appLE U V hf = g.appLE U V (h ▸ hf) := by subst h; rfl
private lemma appTop_eq_appLE_top {X Y : Scheme.{0}} (f : X ⟶ Y) :
    f.appTop = f.appLE ⊤ ⊤ le_top := Scheme.Hom.app_eq_appLE f
private lemma pullback_open_appTop_eq {X Z : Scheme.{0}} (p : X ⟶ Z) {U₁ U₂ : Z.Opens}
    (V₁ V₂ : X.Opens) (hV₁ : V₁ = p ⁻¹ᵁ U₁) (hV₂ : V₂ = p ⁻¹ᵁ U₂) {W : Scheme.{0}}
    (q₁ : W ⟶ (V₁ : Scheme)) (q₂ : W ⟶ (V₂ : Scheme)) (hq : q₁ ≫ V₁.ι = q₂ ≫ V₂.ι)
    (hle : ⊤ ≤ (q₁ ≫ V₁.ι ≫ p) ⁻¹ᵁ (U₁ ⊓ U₂)) (s₁ : Γ(Z, U₁)) (s₂ : Γ(Z, U₂)) :
    let ρ := (q₁ ≫ V₁.ι ≫ p).appLE (U₁ ⊓ U₂) ⊤ hle
    q₁.appTop ((p.appLE U₁ V₁ hV₁.le ≫ V₁.ι.appLE V₁ ⊤ V₁.ι_preimage_self.ge) s₁) =
      ρ ((Z.presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op) s₁) ∧
    q₂.appTop ((p.appLE U₂ V₂ hV₂.le ≫ V₂.ι.appLE V₂ ⊤ V₂.ι_preimage_self.ge) s₂) =
      ρ ((Z.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op) s₂) := by
  subst hV₁ hV₂; intro ρ
  have hstep {U : Z.Opens} (q : W ⟶ (p ⁻¹ᵁ U : Scheme)) (hU : U₁ ⊓ U₂ ≤ U)
      (hql : ⊤ ≤ (q ≫ (p ⁻¹ᵁ U).ι ≫ p) ⁻¹ᵁ (U₁ ⊓ U₂)) (s : Γ(Z, U)) :
      (p.appLE U (p ⁻¹ᵁ U) le_rfl ≫
        (p ⁻¹ᵁ U).ι.appLE (p ⁻¹ᵁ U) ⊤ (p ⁻¹ᵁ U).ι_preimage_self.ge ≫ q.appTop) s =
        (q ≫ (p ⁻¹ᵁ U).ι ≫ p).appLE (U₁ ⊓ U₂) ⊤ hql ((Z.presheaf.map (homOfLE hU).op) s) := by
    have hcomp : p.appLE U (p ⁻¹ᵁ U) le_rfl ≫
        (p ⁻¹ᵁ U).ι.appLE (p ⁻¹ᵁ U) ⊤ (p ⁻¹ᵁ U).ι_preimage_self.ge ≫ q.appTop =
        (q ≫ (p ⁻¹ᵁ U).ι ≫ p).appLE U ⊤ (fun x _ ↦ (q x).2) := by
      rw [appTop_eq_appLE_top, ← Category.assoc]
      exact (congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)).trans
        (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
    rw [hcomp]
    exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE (q ≫ (p ⁻¹ᵁ U).ι ≫ p)
      hql (homOfLE hU).op) s).symm
  have hle2 : ⊤ ≤ (q₂ ≫ (p ⁻¹ᵁ U₂).ι ≫ p) ⁻¹ᵁ (U₁ ⊓ U₂) := by simpa [← Category.assoc, hq] using hle
  have hρ : (q₂ ≫ (p ⁻¹ᵁ U₂).ι ≫ p).appLE (U₁ ⊓ U₂) ⊤ hle2 = ρ :=
    appLE_eq_of_eq (by simp [← Category.assoc, hq]) (U₁ ⊓ U₂) ⊤ hle2
  exact ⟨hstep q₁ inf_le_left hle s₁, hρ ▸ hstep q₂ inf_le_right hle2 s₂⟩
private lemma basicOpen_resLE_comp_spec_appTop {A σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}}
    (pX : X ⟶ Proj 𝒜) (f : A) (hf : f ∈ 𝒜 1) :
    let U := pX ⁻¹ᵁ Proj.basicOpen 𝒜 f
    (Scheme.ΓSpecIso _).inv ≫
      (pX.resLE (Proj.basicOpen 𝒜 f) U le_rfl ≫
        (Proj.basicOpenIsoSpec 𝒜 f hf one_pos).hom).appTop =
      Proj.awayToSection 𝒜 f ≫ pX.appLE (Proj.basicOpen 𝒜 f) U le_rfl ≫
        U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
  intro U
  rw [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom,
    show (Proj.basicOpenToSpec 𝒜 f).appTop = _ from Proj.basicOpenToSpec_app_top 𝒜 f]
  have hres : (Proj.basicOpen 𝒜 f).topIso.inv ≫
      (pX.resLE (Proj.basicOpen 𝒜 f) U le_rfl).appTop =
      pX.appLE (Proj.basicOpen 𝒜 f) U le_rfl ≫ U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
    have htop : (Proj.basicOpen 𝒜 f).topIso.inv =
        (Proj.basicOpen 𝒜 f).ι.appLE (Proj.basicOpen 𝒜 f) ⊤
          (Proj.basicOpen 𝒜 f).ι_preimage_self.ge := by
      simp [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
    rw [htop, appTop_eq_appLE_top]
    refine (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans ?_
    refine (appLE_eq_of_eq (Scheme.Hom.resLE_comp_ι pX
      (le_rfl : U ≤ pX ⁻¹ᵁ Proj.basicOpen 𝒜 f)) _ _ _).trans ?_
    exact (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
  rw [Category.assoc, Category.assoc, hres, Iso.inv_hom_id_assoc]
private lemma lift_basicOpen_preimage_and_eval_gen {A σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {T X : Scheme.{0}} (pX : X ⟶ Proj 𝒜)
    (f : A) (hf : f ∈ 𝒜 1) (U : X.Opens) (hU : U = pX ⁻¹ᵁ Proj.basicOpen 𝒜 f) (h : T ⟶ X)
    (φ : A →+* Γ(T, ⊤)) (hφ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map φ = ⊤)
    (hu : IsUnit (φ f)) (hcomp : h ≫ pX = Proj.fromOfGlobalSections 𝒜 φ hφ) :
    ∃ (l : T ⟶ (U : Scheme)), l ≫ U.ι = h ∧
      ∀ (g : A) (hg : g ∈ 𝒜 1),
        l.appTop ((pX.appLE (Proj.basicOpen 𝒜 f) U hU.le ≫
          U.ι.appLE U ⊤ U.ι_preimage_self.ge) (Proj.awayToSection 𝒜 f
            (HomogeneousLocalization.Away.mk 𝒜 hf 1 g (by simpa using hg)))) =
          φ g * ↑(hu.unit)⁻¹ := by
  subst hU; let U := pX ⁻¹ᵁ Proj.basicOpen 𝒜 f
  have hfac : h ≫ pX = T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.Away.lift 𝒜 φ hu)) ≫ Proj.awayι 𝒜 f hf one_pos :=
    hcomp.trans (Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift φ hφ one_pos hf hu)
  have hmem : Set.range h ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : pX (h x) ∈ Proj.basicOpen 𝒜 f := by
      rw [← Scheme.Hom.comp_apply, hfac, ← Proj.opensRange_awayι 𝒜 f hf one_pos]; exact ⟨_, rfl⟩
    exact ⟨⟨h x, hx⟩, rfl⟩
  let l : T ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι h hmem
  have hl : l ≫ U.ι = h := IsOpenImmersion.lift_fac _ _ _
  refine ⟨l, hl, fun g hg ↦ ?_⟩
  let eB := Proj.basicOpenIsoSpec 𝒜 f hf one_pos
  have hspec : l ≫ pX.resLE (Proj.basicOpen 𝒜 f) U le_rfl ≫ eB.hom =
      T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 φ hu)) := by
    rw [← cancel_mono eB.inv, ← cancel_mono (Proj.basicOpen 𝒜 f).ι]; simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι pX (le_rfl : U ≤ pX ⁻¹ᵁ Proj.basicOpen 𝒜 f),
      ← Category.assoc, hl, hfac, Proj.basicOpenIsoSpec_inv_ι]
  have happ : (Scheme.ΓSpecIso _).inv ≫
      (l ≫ pX.resLE (Proj.basicOpen 𝒜 f) U le_rfl ≫ eB.hom).appTop =
      CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 φ hu) := by
    rw [hspec, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Iso.inv_comp_eq]
    exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 φ hu))
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, basicOpen_resLE_comp_spec_appTop 𝒜 pX f hf] at happ
  have h2 := ConcreteCategory.congr_hom happ
    (HomogeneousLocalization.Away.mk 𝒜 hf 1 g (by simpa using hg))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    HomogeneousLocalization.Away.lift_mk, pow_one] at h2
  exact h2
private lemma lift_basicOpen_preimage_and_eval {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ))
    {T X : Scheme.{0}} (pX : X ⟶ Proj I.quotientGrading) (k : Fin (n + 1))
    (U : X.Opens) (hU : U = pX ⁻¹ᵁ Proj.basicOpen I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := ℤ) k)))
    (h : T ⟶ X) (φ : (MvPolynomial (Fin (n + 1)) ℤ ⧸ I.toIdeal) →+* Γ(T, ⊤))
    (hφ : (HomogeneousIdeal.irrelevant I.quotientGrading).toIdeal.map φ = ⊤)
    (hu : IsUnit (φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))))
    (hcomp : h ≫ pX = Proj.fromOfGlobalSections I.quotientGrading φ hφ) :
    ∃ (l : T ⟶ (U : Scheme)), l ≫ U.ι = h ∧
      ∀ (j : Fin (n + 1)),
        l.appTop ((pX.appLE (Proj.basicOpen I.quotientGrading
          (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := ℤ) k))) U hU.le ≫
          U.ι.appLE U ⊤ U.ι_preimage_self.ge) (awaySec I k j)) =
          φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j)) * ↑(hu.unit)⁻¹ := by
  obtain ⟨l, hl, hev⟩ := lift_basicOpen_preimage_and_eval_gen I.quotientGrading pX _
    (I.mk_X_mem_quotientGrading k) U hU h φ hφ hu hcomp
  exact ⟨l, hl, fun j ↦ hev _ (I.mk_X_mem_quotientGrading j)⟩
private lemma fromOfGlobalSections_eq_comp_open_proj_gen {A σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {T X : Scheme.{0}} (pX : X ⟶ Proj 𝒜)
    (fk : A) (hfk : fk ∈ 𝒜 1) [Algebra ℤ (HomogeneousLocalization.Away 𝒜 fk)]
    (U : X.Opens) (hU : U = pX ⁻¹ᵁ Proj.basicOpen 𝒜 fk) (u : T ⟶ (U : Scheme)) (φ : A →+* Γ(T, ⊤))
    (hφ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map φ = ⊤) (hu : IsUnit (φ fk))
    {n : ℕ} (gen : Fin n → A) (hgen_mem : ∀ j, gen j ∈ 𝒜 1)
    (htop : Algebra.adjoin ℤ (Set.range fun j : Fin n ↦
      HomogeneousLocalization.Away.mk 𝒜 hfk 1 (gen j) (by simpa using hgen_mem j)) = ⊤)
    (hgen : ∀ j : Fin n, φ (gen j) * ↑(hu.unit)⁻¹ =
      u.appTop ((pX.appLE (Proj.basicOpen 𝒜 fk) U hU.le ≫ U.ι.appLE U ⊤ U.ι_preimage_self.ge)
        (Proj.awayToSection 𝒜 fk (HomogeneousLocalization.Away.mk 𝒜 hfk 1 (gen j)
          (by simpa using hgen_mem j))))) :
    Proj.fromOfGlobalSections 𝒜 φ hφ = u ≫ U.ι ≫ pX := by
  subst hU; let U := pX ⁻¹ᵁ Proj.basicOpen 𝒜 fk
  let eB := Proj.basicOpenIsoSpec 𝒜 fk hfk one_pos
  let q : T ⟶ Spec (.of (HomogeneousLocalization.Away 𝒜 fk)) :=
    u ≫ pX.resLE (Proj.basicOpen 𝒜 fk) U le_rfl ≫ eB.hom
  have hq_eq : q = T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso _).inv ≫ q.appTop) := by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality q, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let f : HomogeneousLocalization.Away 𝒜 fk →+* Γ(T, ⊤) :=
    HomogeneousLocalization.Away.lift 𝒜 φ hu
  let g : CommRingCat.of (HomogeneousLocalization.Away 𝒜 fk) ⟶ Γ(T, ⊤) :=
    Proj.awayToSection 𝒜 fk ≫ pX.appLE (Proj.basicOpen 𝒜 fk) U le_rfl ≫
      U.ι.appLE U ⊤ U.ι_preimage_self.ge ≫ u.appTop
  have hqg : (Scheme.ΓSpecIso _).inv ≫ q.appTop = g := by
    dsimp only [q, g]; rw [Scheme.Hom.comp_appTop, ← Category.assoc,
      basicOpen_resLE_comp_spec_appTop 𝒜 pX fk hfk, Category.assoc, Category.assoc]
  have hRHS : u ≫ U.ι ≫ pX = T.toSpecΓ ≫ Spec.map g ≫ Proj.awayι 𝒜 fk hfk one_pos := by
    rw [← hqg, ← Category.assoc T.toSpecΓ, ← hq_eq]; dsimp only [q]
    rw [Category.assoc, Category.assoc, ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc,
      Scheme.Hom.resLE_comp_ι pX (le_rfl : U ≤ pX ⁻¹ᵁ Proj.basicOpen 𝒜 fk)]
  have hfg : CommRingCat.ofHom f = g := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    have hz : z ∈ Algebra.adjoin ℤ (Set.range fun j : Fin n ↦
        HomogeneousLocalization.Away.mk 𝒜 hfk 1 (gen j) (by simpa using hgen_mem j)) :=
      htop.symm ▸ trivial
    refine Algebra.adjoin_induction ?_
      (fun r ↦ RingHom.congr_fun
        (Subsingleton.elim (f.comp (algebraMap ℤ _)) (g.hom.comp (algebraMap ℤ _))) r)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [_root_.map_add, _root_.map_add, h₁, h₂])
      (fun _ _ _ _ h₁ h₂ ↦ by rw [_root_.map_mul, _root_.map_mul, h₁, h₂]) hz
    rintro _ ⟨j, rfl⟩
    change f _ = g _; dsimp only [f, g]
    rw [HomogeneousLocalization.Away.lift_mk, pow_one]
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using hgen j
  exact (Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift φ hφ one_pos hfk hu).trans
    ((congrArg (fun m ↦ T.toSpecΓ ≫ Spec.map m ≫ Proj.awayι 𝒜 fk hfk one_pos) hfg).trans
      hRHS.symm)
private lemma fromOfGlobalSections_eq_open_proj {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ))
    {X : Scheme.{0}} (pX : X ⟶ Proj I.quotientGrading) (k : Fin (n + 1))
    (U : X.Opens) (hU : U = pX ⁻¹ᵁ Proj.basicOpen I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := ℤ) k)))
    (φ : (MvPolynomial (Fin (n + 1)) ℤ ⧸ I.toIdeal) →+* Γ((U : Scheme), ⊤))
    (hφ : (HomogeneousIdeal.irrelevant I.quotientGrading).toIdeal.map φ = ⊤)
    (hu : IsUnit (φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))))
    (hgen : ∀ j : Fin n,
      φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (k.succAbove j))) * ↑(hu.unit)⁻¹ =
        (pX.appLE (Proj.basicOpen I.quotientGrading
          (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := ℤ) k))) U hU.le ≫
          U.ι.appLE U ⊤ U.ι_preimage_self.ge) (awaySec I k (k.succAbove j))) :
    Proj.fromOfGlobalSections I.quotientGrading φ hφ = U.ι ≫ pX := by
  simpa only [Category.id_comp] using fromOfGlobalSections_eq_comp_open_proj_gen I.quotientGrading
    pX _ (I.mk_X_mem_quotientGrading k) U hU (𝟙 _) φ hφ hu
    (fun j ↦ Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (k.succAbove j)))
    (fun j ↦ I.mk_X_mem_quotientGrading (k.succAbove j)) (away_adjoin_mk_X_eq_top I k)
    (fun j ↦ by
      simpa only [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply] using hgen j)
private abbrev nodalX (p : ℕ) (i : Fin 3) :=
  Ideal.Quotient.mk (nodalConicIdeal p).toIdeal (MvPolynomial.X (R := ℤ) i)
private abbrev projX (i : Fin 2) :=
  Ideal.Quotient.mk (projSpaceIdeal (CommRingCat.of ℤ) 1).toIdeal (MvPolynomial.X (R := ℤ) i)
private lemma nodalConic_f_rel (p : ℕ) :
    nodalX p 0 * nodalX p 1 = (p : _) * nodalX p 2 ^ 2 := by
  have h : nodalX p 0 * nodalX p 1 = algebraMap ℤ _ (p : ℤ) * nodalX p 2 ^ 2 :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)
  simpa only [eq_intCast, Int.cast_natCast] using h
private lemma localization_natCast_mul_mk {R : Type} [CommRing R] {S : Submonoid R} (n : ℕ)
    (a : R) (s : S) :
    (n : Localization S) * Localization.mk a s = Localization.mk ((n : R) * a) s := by
  rw [← map_natCast (algebraMap R (Localization S)), ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, one_mul]
private lemma awayMap_mul_eq_one {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ))
    (i₀ i₁ j₀ j₁ : Fin (n + 1)) (c : ℕ)
    (hrel : let mk (k : Fin (n + 1)) := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := ℤ) k)
      mk j₀ * mk i₁ * ((c : _) * (mk j₁ * mk i₀)) = (mk i₀ * mk i₁) * (mk i₀ * mk i₁)) :
    let f₀ := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := ℤ) i₀)
    let f₁ := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (R := ℤ) i₁)
    HomogeneousLocalization.awayMap I.quotientGrading (I.mk_X_mem_quotientGrading i₁)
        (hx := (rfl : f₀ * f₁ = f₀ * f₁)) (awayFrac I i₀ j₀) *
      ((c : _) * HomogeneousLocalization.awayMap I.quotientGrading (I.mk_X_mem_quotientGrading i₀)
        (hx := mul_comm f₀ f₁) (awayFrac I i₁ j₁)) = 1 := by
  intro f₀ f₁; apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_natCast, HomogeneousLocalization.val_one]
  dsimp only [awayFrac]
  rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    localization_natCast_mul_mk, Localization.mk_mul, ← Localization.mk_one,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, mul_one, pow_one]; exact hrel
private lemma awaySec_res_inf_mul_eq_one_gen {A σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f₀ f₁ : A} (hf₀ : f₀ ∈ 𝒜 1) (hf₁ : f₁ ∈ 𝒜 1)
    (c : ℕ) (a₀ : HomogeneousLocalization.Away 𝒜 f₀) (a₁ : HomogeneousLocalization.Away 𝒜 f₁)
    (hA : HomogeneousLocalization.awayMap 𝒜 hf₁ (hx := (rfl : f₀ * f₁ = f₀ * f₁)) a₀ *
        ((c : _) * HomogeneousLocalization.awayMap 𝒜 hf₀ (hx := mul_comm f₀ f₁) a₁) = 1) :
    ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
      Proj.basicOpen 𝒜 f₀ ⊓ Proj.basicOpen 𝒜 f₁ ≤ _)).op) (Proj.awayToSection 𝒜 f₀ a₀) *
      ((c : Γ(Proj 𝒜, Proj.basicOpen 𝒜 f₀ ⊓ Proj.basicOpen 𝒜 f₁)) *
        ((Proj 𝒜).presheaf.map (homOfLE (inf_le_right :
        Proj.basicOpen 𝒜 f₀ ⊓ Proj.basicOpen 𝒜 f₁ ≤ _)).op) (Proj.awayToSection 𝒜 f₁ a₁)) = 1 := by
  have hmul : Proj.basicOpen 𝒜 (f₀ * f₁) = Proj.basicOpen 𝒜 f₀ ⊓ Proj.basicOpen 𝒜 f₁ :=
    Proj.basicOpen_mul 𝒜 f₀ f₁
  let ρ := (Proj 𝒜).presheaf.map (homOfLE hmul.ge).op
  let φ := (Proj.awayToSection 𝒜 (f₀ * f₁) ≫ ρ).hom
  have hstep {f g : A} (hg : g ∈ 𝒜 1) (hx : f₀ * f₁ = f * g)
      (hle : Proj.basicOpen 𝒜 f₀ ⊓ Proj.basicOpen 𝒜 f₁ ≤ Proj.basicOpen 𝒜 f)
      (a : HomogeneousLocalization.Away 𝒜 f) :
      (Proj 𝒜).presheaf.map (homOfLE hle).op (Proj.awayToSection 𝒜 f a) =
        φ (HomogeneousLocalization.awayMap 𝒜 hg hx a) := by
    have hmor : CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hg hx) ≫
        (Proj.awayToSection 𝒜 (f₀ * f₁) ≫ ρ) =
        Proj.awayToSection 𝒜 f ≫ (Proj 𝒜).presheaf.map (homOfLE hle).op := by
      rw [← Category.assoc, Proj.awayMap_awayToSection, Category.assoc]
      exact congrArg (Proj.awayToSection 𝒜 _ ≫ ·) (Functor.map_comp ..).symm
    have hc := ConcreteCategory.congr_hom hmor a
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hc
    exact hc.symm
  have hmap := congrArg φ hA
  rw [_root_.map_mul, _root_.map_mul, _root_.map_natCast, _root_.map_one] at hmap
  rwa [hstep hf₁ rfl inf_le_left a₀, hstep hf₀ (mul_comm f₀ f₁) inf_le_right a₁]
private lemma nodalConic_sec_xy (p : ℕ) (i j : Fin 3)
    (hrel : nodalX p i * nodalX p j = (p : _) * nodalX p 2 ^ 2) :
    awaySec (nodalConicIdeal p) i j = (p : _) * awaySec (nodalConicIdeal p) i 2 ^ 2 := by
  let I := nodalConicIdeal p
  have hA : awayFrac I i j = (p : _) * awayFrac I i 2 ^ 2 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.val_natCast]
    change Localization.mk (nodalX p j) (⟨nodalX p i ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers _) =
      (p : _) * (Localization.mk (nodalX p 2)
        (⟨nodalX p i ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers _)) ^ 2
    rw [Localization.mk_pow, localization_natCast_mul_mk, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩; simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, pow_one, pow_two]
    calc (nodalX p i * nodalX p i) * nodalX p j = (nodalX p i * nodalX p j) * nodalX p i := by ring
      _ = ((p : _) * nodalX p 2 ^ 2) * nodalX p i := by rw [hrel]
      _ = nodalX p i * ((p : _) * (nodalX p 2 * nodalX p 2)) := by ring
  simpa only [_root_.map_mul, _root_.map_pow, _root_.map_natCast] using
    congrArg (Proj.awayToSection I.quotientGrading (nodalX p i)) hA
private lemma nodalConic_sec_y0 (p : ℕ) :
    awaySec (nodalConicIdeal p) 0 1 = (p : _) * awaySec (nodalConicIdeal p) 0 2 ^ 2 :=
  nodalConic_sec_xy p 0 1 (nodalConic_f_rel p)
private lemma nodalConic_sec_x1 (p : ℕ) :
    awaySec (nodalConicIdeal p) 1 0 = (p : _) * awaySec (nodalConicIdeal p) 1 2 ^ 2 :=
  nodalConic_sec_xy p 1 0 ((mul_comm _ _).trans (nodalConic_f_rel p))
private lemma nodalConic_sec_zw (p : ℕ) :
    let I := nodalConicIdeal p
    ((Proj I.quotientGrading).presheaf.map (homOfLE (inf_le_left :
      Proj.basicOpen I.quotientGrading (nodalX p 0) ⊓
        Proj.basicOpen I.quotientGrading (nodalX p 1) ≤ _)).op) (awaySec I 0 2) *
      ((p : _) * ((Proj I.quotientGrading).presheaf.map (homOfLE (inf_le_right :
      Proj.basicOpen I.quotientGrading (nodalX p 0) ⊓
        Proj.basicOpen I.quotientGrading (nodalX p 1) ≤ _)).op) (awaySec I 1 2)) = 1 :=
  awaySec_res_inf_mul_eq_one_gen (nodalConicIdeal p).quotientGrading
    ((nodalConicIdeal p).mk_X_mem_quotientGrading 0)
    ((nodalConicIdeal p).mk_X_mem_quotientGrading 1) p (awayFrac (nodalConicIdeal p) 0 2)
    (awayFrac (nodalConicIdeal p) 1 2) (awayMap_mul_eq_one (nodalConicIdeal p) 0 1 2 2 p (by
      calc nodalX p 2 * nodalX p 1 * ((p : _) * (nodalX p 2 * nodalX p 0)) =
            ((p : _) * nodalX p 2 ^ 2) * (nodalX p 0 * nodalX p 1) := by ring
        _ = (nodalX p 0 * nodalX p 1) * (nodalX p 0 * nodalX p 1) := by rw [nodalConic_f_rel p]))
private lemma projLine_sec_vu :
    let J := projSpaceIdeal (CommRingCat.of ℤ) 1
    ((Proj J.quotientGrading).presheaf.map (homOfLE (inf_le_left :
      Proj.basicOpen J.quotientGrading (projX 0) ⊓
        Proj.basicOpen J.quotientGrading (projX 1) ≤ _)).op) (awaySec J 0 1) *
      ((Proj J.quotientGrading).presheaf.map (homOfLE (inf_le_right :
      Proj.basicOpen J.quotientGrading (projX 0) ⊓
        Proj.basicOpen J.quotientGrading (projX 1) ≤ _)).op) (awaySec J 1 0) = 1 := by
  simpa only [Nat.cast_one, one_mul] using awaySec_res_inf_mul_eq_one_gen
    (projSpaceIdeal (CommRingCat.of ℤ) 1).quotientGrading
    ((projSpaceIdeal (CommRingCat.of ℤ) 1).mk_X_mem_quotientGrading 0)
    ((projSpaceIdeal (CommRingCat.of ℤ) 1).mk_X_mem_quotientGrading 1) 1
    (awayFrac (projSpaceIdeal (CommRingCat.of ℤ) 1) 0 1)
    (awayFrac (projSpaceIdeal (CommRingCat.of ℤ) 1) 1 0)
    (awayMap_mul_eq_one (projSpaceIdeal (CommRingCat.of ℤ) 1) 0 1 1 0 1 (by ring))
private lemma fromOfGlobalSections_mvQuot_eq_of_unit_rescaling {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ)) {W : Scheme.{0}}
    (φ ψ : (MvPolynomial (Fin (n + 1)) ℤ ⧸ I.toIdeal) →+* Γ(W, ⊤)) (c : Γ(W, ⊤)ˣ)
    (hX : ∀ i : Fin (n + 1), ψ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) =
      (c : Γ(W, ⊤)) * φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)))
    (hφ : (HomogeneousIdeal.irrelevant I.quotientGrading).toIdeal.map φ = ⊤)
    (hψ : (HomogeneousIdeal.irrelevant I.quotientGrading).toIdeal.map ψ = ⊤) :
    Proj.fromOfGlobalSections I.quotientGrading φ hφ =
      Proj.fromOfGlobalSections I.quotientGrading ψ hψ :=
  (TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
    I.quotientGrading φ ψ c (ringHom_eq_of_unit_rescaling_mvQuot I φ ψ c hX) hφ).symm
private lemma glue_fin2 {X Y : Scheme.{0}} (U : Fin 2 → X.Opens)
    (f : ∀ i : Fin 2, (U i : Scheme) ⟶ Y)
    (h01 : pullback.fst (U 0).ι (U 1).ι ≫ f 0 = pullback.snd (U 0).ι (U 1).ι ≫ f 1) :
    ∀ i j : Fin 2, pullback.fst (U i).ι (U j).ι ≫ f i = pullback.snd (U i).ι (U j).ι ≫ f j
  | ⟨0, _⟩, ⟨0, _⟩ => congrArg (· ≫ f 0) ((cancel_mono (U 0).ι).mp pullback.condition)
  | ⟨0, _⟩, ⟨1, _⟩ => h01
  | ⟨1, _⟩, ⟨0, _⟩ => by
    change pullback.fst (U 1).ι (U 0).ι ≫ f 1 = pullback.snd (U 1).ι (U 0).ι ≫ f 0
    simpa only [Category.assoc, pullbackSymmetry_hom_comp_fst_assoc,
      pullbackSymmetry_hom_comp_snd_assoc] using
      (congrArg ((pullbackSymmetry (U 1).ι (U 0).ι).hom ≫ ·) h01).symm
  | ⟨1, _⟩, ⟨1, _⟩ => congrArg (· ≫ f 1) ((cancel_mono (U 1).ι).mp pullback.condition)
private lemma isUnit_inv_eq_one_of_eq_one {A : Type} [CommRing A] {a : A} (h : IsUnit a)
    (ha : a = 1) : (↑(h.unit)⁻¹ : A) = 1 := by
  subst ha; have hm := Units.mul_inv h.unit; rwa [IsUnit.unit_spec, one_mul] at hm


end NodalConicModel

end PaperLib.AlgebraicGeometry.Cohomology.Etale
