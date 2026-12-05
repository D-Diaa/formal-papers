/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Automorphism
public import PaperLib.Geometry.Complex.FanoKStability.FubiniStudy
public import PaperLib.Geometry.Complex.KStability
public import PaperLib.Geometry.Complex.KahlerRicci.Einstein
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Fano Manifolds, Reductive Lie Algebras, Ricci Potentials, and Embedded Test Configurations

Foundations (under standard Lean axioms) for Fano K-stability and the Chen–Donaldson–Sun
correspondence:
- Reductive Lie algebras (`PaperLib.LieAlgebra.IsReductive`).
- Fano complex manifolds (`PaperLib.Geometry.Complex.IsFanoManifold`), Ricci potentials
  (`PaperLib.Geometry.Complex.IsRicciPotential`), and the Futaki functional
  (`PaperLib.Geometry.Complex.futakiFunctional`).
- Embedded pluri-anticanonical test configurations (vanishing homogeneous ideal, weighted initial
  ideal, Rees algebra, bi-graded weight multiplicities) and anticanonical Fano K-semistability and
  K-polystability (`PaperLib.Geometry.Complex.IsKSemistableFano`,
  `PaperLib.Geometry.Complex.IsKPolystableFano`).

## Main definitions

- `PaperLib.LieAlgebra.IsReductive`: Bourbaki reductivity (`radical = center`).
- `PaperLib.Geometry.Complex.IsFanoManifold`, `PaperLib.Geometry.Complex.IsRicciPotential`,
  `PaperLib.Geometry.Complex.futakiFunctional`.
- `PaperLib.Geometry.Complex.vanishingHomogeneousIdeal`,
  `PaperLib.Geometry.Complex.weightInitialPart`, `PaperLib.Geometry.Complex.weightInitialIdeal`,
  `PaperLib.Geometry.Complex.weightHomogenize`, `PaperLib.Geometry.Complex.reesIdeal`,
  `PaperLib.Geometry.Complex.reesAlgebra`, `PaperLib.Geometry.Complex.quotientGradedPiece`,
  `PaperLib.Geometry.Complex.biGradedPiece`, `PaperLib.Geometry.Complex.testConfigWeightMap`,
  `PaperLib.Geometry.Complex.IsProductTestConfig`,
  `PaperLib.Geometry.Complex.IsNormalAnticanonicalTestConfig`,
  `PaperLib.Geometry.Complex.IsKSemistableFano`, `PaperLib.Geometry.Complex.IsKPolystableFano`.

## Main results

- `PaperLib.LieAlgebra.isReductive_iff_radical_le_center`,
  `PaperLib.LieAlgebra.isReductive_of_isLieAbelian`,
  `PaperLib.LieAlgebra.isReductive_of_hasTrivialRadical`,
  `PaperLib.LieAlgebra.not_isReductive_of_exists_abelian_ideal_noncentral`.
- `PaperLib.Geometry.Complex.isFanoManifold_of_isKahlerEinstein_pos`,
  `PaperLib.Geometry.Complex.isRicciPotential_zero_iff`,
  `PaperLib.Geometry.Complex.isRicciPotential_zero_and_futakiFunctional_eq_zero`.
- `PaperLib.Geometry.Complex.eval_zero_weightHomogenize`,
  `PaperLib.Geometry.Complex.eval_one_weightHomogenize`,
  `PaperLib.Geometry.Complex.isProductTestConfig_zero`,
  `PaperLib.Geometry.Complex.IsKPolystableFano.isKSemistableFano`.

## References

- G. Tian (1997), "Kähler–Einstein metrics with positive scalar curvature", *Invent. Math.* **130**,
  no. 1, 1–37 (DOI: `10.1007/s002220050176`).
- S. K. Donaldson (2002), "Scalar curvature and stability of toric varieties", *J. Differential
  Geom.* **62**, no. 2, 289–349 (DOI: `10.4310/jdg/1090950195`).
- X. Chen, S. Donaldson, and S. Sun (2015), "Kähler–Einstein metrics on Fano manifolds. I",
  *J. Amer. Math. Soc.* **28**, no. 1, 183–197 (DOI: `10.1090/S0894-0347-2014-00799-2`).
- G. Székelyhidi (2014), *An Introduction to Extremal Kähler Metrics*, Graduate Studies in
  Mathematics **152**, AMS (DOI: `10.1090/gsm/152`).
- J. E. Humphreys (1972), *Introduction to Lie Algebras and Representation Theory*, GTM **9**,
  Springer (DOI: `10.1007/978-1-4612-6398-2`).
-/

public section
noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

/-! ### Part 1: Reductive Lie algebras (under standard Lean axioms) -/

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra

section Reductive

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie algebra `L` over `R` is **reductive** (Bourbaki) when `radical R L = center R L`. -/
def IsReductive : Prop := _root_.LieAlgebra.radical R L = _root_.LieAlgebra.center R L

/-- Definitional unfolding of `PaperLib.LieAlgebra.IsReductive`. -/
theorem isReductive_def :
    IsReductive R L = (_root_.LieAlgebra.radical R L = _root_.LieAlgebra.center R L) := (rfl)

/-- Characterization of `PaperLib.LieAlgebra.IsReductive`. -/
@[simp, grind =] theorem isReductive_iff :
    IsReductive R L ↔ _root_.LieAlgebra.radical R L = _root_.LieAlgebra.center R L := Iff.rfl

/-- Since `center R L ≤ radical R L`, `L` is reductive iff `radical R L ≤ center R L`. -/
theorem isReductive_iff_radical_le_center :
    IsReductive R L ↔ _root_.LieAlgebra.radical R L ≤ _root_.LieAlgebra.center R L :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (_root_.LieAlgebra.center_le_radical R L)⟩

/-- Every abelian Lie algebra is reductive. -/
theorem isReductive_of_isLieAbelian [IsLieAbelian L] : IsReductive R L := by
  rw [isReductive_iff, radical_eq_top_of_isSolvable, (isLieAbelian_iff_center_eq_top R L).mp ‹_›]

/-- Every Lie algebra with trivial solvable radical is reductive. -/
theorem isReductive_of_hasTrivialRadical [HasTrivialRadical R L] : IsReductive R L := by
  rw [isReductive_iff_radical_le_center, HasTrivialRadical.radical_eq_bot]; exact bot_le

/-- Every semisimple Lie algebra is reductive. -/
theorem isReductive_of_isSemisimple [IsSemisimple R L] : IsReductive R L :=
  isReductive_of_hasTrivialRadical R L

/-- Every simple Lie algebra is reductive. -/
theorem isReductive_of_isSimple [IsSimple R L] : IsReductive R L :=
  isReductive_of_hasTrivialRadical R L

variable {R L}

/-- If `L` contains a solvable Lie ideal not contained in its center, then `L` is not reductive. -/
theorem not_isReductive_of_exists_solvable_ideal_not_le_center
    (I : LieIdeal R L) [hI : IsSolvable I] (hnc : ¬ I ≤ _root_.LieAlgebra.center R L) :
    ¬ IsReductive R L := fun hred ↦ hnc (hred ▸ le_sSup hI)

/-- If `L` contains an abelian Lie ideal with a non-central element, then `L` is not reductive. -/
theorem not_isReductive_of_exists_abelian_ideal_noncentral
    (I : LieIdeal R L) [IsLieAbelian I] {x : L} (hx : x ∈ I) {y : L} (hyx : ⁅y, x⁆ ≠ 0) :
    ¬ IsReductive R L :=
  not_isReductive_of_exists_solvable_ideal_not_le_center I fun hle ↦
    hyx ((LieModule.mem_maxTrivSubmodule R L L x).mp (hle hx) y)

end Reductive

end PaperLib.LieAlgebra

/-! ### Part 2: Fano manifolds, Ricci potentials, and the Futaki functional -/

namespace PaperLib.Geometry.Complex

open PaperLib.AlgebraicGeometry PaperLib.SmoothAlmostComplexStructure

section FanoManifold

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- A Hausdorff complex manifold `M` is **Fano** if it is compact, connected, and its anticanonical
class $2\pi c_1(M)$ is represented by a Kähler form `σ` (`hσ.ricciClass = [σ]`). -/
def IsFanoManifold : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧
    ∃ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (hσ : σ.IsKahler E),
      hσ.ricciClass = deRhamCohomology.mk 𝓘(ℝ, E) 2
        ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩

/-- Definitional unfolding of `PaperLib.Geometry.Complex.IsFanoManifold`. -/
theorem isFanoManifold_def :
    IsFanoManifold E M = (CompactSpace M ∧ ConnectedSpace M ∧
      ∃ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (hσ : σ.IsKahler E),
        hσ.ricciClass = deRhamCohomology.mk 𝓘(ℝ, E) 2
          ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩) :=
  (rfl)

/-- Characterization of `PaperLib.Geometry.Complex.IsFanoManifold`. -/
theorem isFanoManifold_iff :
    IsFanoManifold E M ↔ CompactSpace M ∧ ConnectedSpace M ∧
      ∃ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (hσ : σ.IsKahler E),
        hσ.ricciClass = deRhamCohomology.mk 𝓘(ℝ, E) 2
          ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩ :=
  Iff.rfl

variable {E M}

/-- A compact connected Hausdorff complex manifold with a positive Kähler–Einstein form is Fano. -/
theorem isFanoManifold_of_isKahlerEinstein_pos [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {lam : ℝ} (hlam : 0 < lam)
    (hKE : IsKahlerEinstein hσ lam) : IsFanoManifold E M := by
  have hKE1 : IsKahlerEinstein (hσ.smul_of_pos hlam) 1 := by
    have h := (isKahlerEinstein_smul_of_pos hσ hlam lam).mpr hKE
    rwa [inv_mul_cancel₀ hlam.ne'] at h
  refine ⟨inferInstance, inferInstance, lam • σ, hσ.smul_of_pos hlam, ?_⟩
  simpa only [one_smul] using hKE1.ricciClass_eq

end FanoManifold

section RicciPotential

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- A smooth real function `f` is a **Ricci potential** for `σ` when `ρ_σ - σ = i∂∂bar f`. -/
def IsRicciPotential (hσ : σ.IsKahler E) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : Prop :=
  hσ.ricciForm - σ = realIDelDelBar E f

/-- Definitional unfolding of `PaperLib.Geometry.Complex.IsRicciPotential`. -/
theorem isRicciPotential_def (hσ : σ.IsKahler E) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsRicciPotential hσ f = (hσ.ricciForm - σ = realIDelDelBar E f) := (rfl)

/-- Characterization of `PaperLib.Geometry.Complex.IsRicciPotential`. -/
@[simp, grind =] theorem isRicciPotential_iff (hσ : σ.IsKahler E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsRicciPotential hσ f ↔ hσ.ricciForm - σ = realIDelDelBar E f := Iff.rfl

/-- Zero is a Ricci potential for `σ` iff `σ` is Kähler–Einstein with constant `1`. -/
theorem isRicciPotential_zero_iff (hσ : σ.IsKahler E) :
    IsRicciPotential hσ 0 ↔ IsKahlerEinstein hσ 1 := by
  rw [isRicciPotential_iff, isKahlerEinstein_iff, one_smul, map_zero, sub_eq_zero]

/-- Adding a constant to a Ricci potential preserves the Ricci-potential equation. -/
theorem isRicciPotential_add_const (hσ : σ.IsKahler E) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ) :
    IsRicciPotential hσ (f + ContMDiffMap.const c) ↔ IsRicciPotential hσ f := by
  rw [isRicciPotential_iff, isRicciPotential_iff, map_add, realIDelDelBar_const, add_zero]

end RicciPotential

section Futaki

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The **Futaki functional** `F(V) = ∫_M (df(V) - i · df(J_M V)) dV_σ ∈ ℂ` for a Kähler form `σ`
and smooth Ricci potential `f` on a compact complex manifold `M`. -/
def futakiFunctional (hσ : σ.IsKahler E) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (V : realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) : ℂ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  ∫ x, ((mvfderiv 𝓘(ℝ, E) f x.ofWithMetric (V.1 x.ofWithMetric) : ℂ) -
        Complex.I * (mvfderiv 𝓘(ℝ, E) f x.ofWithMetric
          (SmoothAlmostComplexStructure.ofComplexManifold E M x.ofWithMetric
            (V.1 x.ofWithMetric)) : ℂ))
    ∂riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)

/-- Definitional unfolding of `PaperLib.Geometry.Complex.futakiFunctional`. -/
theorem futakiFunctional_def (hσ : σ.IsKahler E) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (V : realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    futakiFunctional hσ f V =
      (have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
       ∫ x, ((mvfderiv 𝓘(ℝ, E) f x.ofWithMetric (V.1 x.ofWithMetric) : ℂ) -
             Complex.I * (mvfderiv 𝓘(ℝ, E) f x.ofWithMetric
               (SmoothAlmostComplexStructure.ofComplexManifold E M x.ofWithMetric
                 (V.1 x.ofWithMetric)) : ℂ))
         ∂riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) := (rfl)

/-- The Futaki functional vanishes identically when the Ricci potential is zero. -/
@[simp] theorem futakiFunctional_zero_left (hσ : σ.IsKahler E)
    (V : realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    futakiFunctional hσ 0 V = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  rw [futakiFunctional_def]; simp

/-- The Futaki functional vanishes identically for any constant Ricci potential. -/
@[simp] theorem futakiFunctional_const_left (hσ : σ.IsKahler E) (c : ℝ)
    (V : realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    futakiFunctional hσ (ContMDiffMap.const c) V = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  rw [futakiFunctional_def]
  have hzero (x : M) :
      mvfderiv 𝓘(ℝ, E) (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x = 0 :=
    mvfderiv_const (I := 𝓘(ℝ, E)) (x := x) (c := c)
  simp [hzero]

/-- The Futaki functional vanishes on the zero holomorphic vector field. -/
@[simp] theorem futakiFunctional_zero_right (hσ : σ.IsKahler E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : futakiFunctional hσ f 0 = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  rw [futakiFunctional_def]
  simp only [ZeroMemClass.coe_zero, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero,
    Complex.ofReal_zero, mul_zero, sub_self, integral_zero]

/-- On a canonical Kähler–Einstein manifold (`ρ_σ = σ`), `f = 0` is a Ricci potential and the
Futaki functional vanishes identically. -/
theorem isRicciPotential_zero_and_futakiFunctional_eq_zero [T2Space M]
    (hσ : σ.IsKahler E) (hKE : IsKahlerEinstein hσ 1) :
    IsRicciPotential hσ 0 ∧
      ∀ V : realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M),
        futakiFunctional hσ 0 V = 0 :=
  ⟨(isRicciPotential_zero_iff hσ).mpr hKE, fun V ↦ futakiFunctional_zero_left hσ V⟩

end Futaki

/-! ### Part 4: Embedded pluri-anticanonical test configurations & Fano K-polystability -/

section TestConfigurations

variable {M : Type*} {N : ℕ}

/-- Homogeneous vanishing ideal of `ι : M → ℂP^N` inside `ℂ[X_0, …, X_N]`. -/
def vanishingHomogeneousIdeal (ι : M → TauCeti.ComplexProjectiveSpace N) :
    Ideal (MvPolynomial (Fin (N + 1)) ℂ) :=
  Ideal.span { p : MvPolynomial (Fin (N + 1)) ℂ |
    (∃ d : ℕ, p.IsHomogeneous d) ∧
    ∀ v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1,
      TauCeti.ComplexProjectiveSpace.mk N v ∈ Set.range ι →
      MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℂ (Fin (N + 1))) j) p = 0 }

/-- Definitional unfolding of `PaperLib.Geometry.Complex.vanishingHomogeneousIdeal`. -/
theorem vanishingHomogeneousIdeal_def (ι : M → TauCeti.ComplexProjectiveSpace N) :
    vanishingHomogeneousIdeal ι = Ideal.span { p : MvPolynomial (Fin (N + 1)) ℂ |
      (∃ d : ℕ, p.IsHomogeneous d) ∧
      ∀ v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1,
        TauCeti.ComplexProjectiveSpace.mk N v ∈ Set.range ι →
        MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℂ (Fin (N + 1))) j) p = 0 } := (rfl)

/-- Maximal `w`-weight homogeneous part of `p ∈ ℂ[X_0, …, X_N]` for `w : Fin (N + 1) → ℤ`. -/
def weightInitialPart (w : Fin (N + 1) → ℤ) (p : MvPolynomial (Fin (N + 1)) ℂ) :
    MvPolynomial (Fin (N + 1)) ℂ :=
  match MvPolynomial.weightedTotalDegree' w p with
  | ⊥ => 0
  | (k : ℤ) => MvPolynomial.weightedHomogeneousComponent w k p

/-- Definitional unfolding of `PaperLib.Geometry.Complex.weightInitialPart`. -/
theorem weightInitialPart_def (w : Fin (N + 1) → ℤ) (p : MvPolynomial (Fin (N + 1)) ℂ) :
    weightInitialPart w p = match MvPolynomial.weightedTotalDegree' w p with
      | ⊥ => 0
      | (k : ℤ) => MvPolynomial.weightedHomogeneousComponent w k p := (rfl)

/-- The `w`-weighted initial part of the zero polynomial is `0`. -/
@[simp] theorem weightInitialPart_zero_right (w : Fin (N + 1) → ℤ) :
    weightInitialPart w (0 : MvPolynomial (Fin (N + 1)) ℂ) = 0 := by
  rw [weightInitialPart_def]
  cases MvPolynomial.weightedTotalDegree' w (0 : MvPolynomial (Fin (N + 1)) ℂ) <;> simp

/-- For the zero weight vector `w = 0`, the weighted initial part of `p` is `p` itself. -/
@[simp] theorem weightInitialPart_zero_left (p : MvPolynomial (Fin (N + 1)) ℂ) :
    weightInitialPart (0 : Fin (N + 1) → ℤ) p = p := by
  by_cases hp : p = 0
  · subst hp; exact weightInitialPart_zero_right 0
  · rw [weightInitialPart_def]
    have hdeg : MvPolynomial.weightedTotalDegree' (0 : Fin (N + 1) → ℤ) p = (0 : ℤ) := by
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hp
      refine le_antisymm (Finset.sup_le fun _ _ ↦ by simp [Finsupp.weight]) ?_
      simpa [MvPolynomial.weightedTotalDegree', Finsupp.weight] using
        Finset.le_sup (f := fun t ↦ (Finsupp.weight (0 : Fin (N + 1) → ℤ) t : WithBot ℤ)) hs
    rw [hdeg]; ext s; rw [MvPolynomial.coeff_weightedHomogeneousComponent]; simp [Finsupp.weight]

/-- The `w`-weighted initial ideal `in_w(I)` of `I ⊆ ℂ[X_0, …, X_N]`. -/
def weightInitialIdeal (w : Fin (N + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) :
    Ideal (MvPolynomial (Fin (N + 1)) ℂ) :=
  Ideal.span { q | ∃ p ∈ I, (∃ d : ℕ, p.IsHomogeneous d) ∧ q = weightInitialPart w p }

/-- Definitional unfolding of `PaperLib.Geometry.Complex.weightInitialIdeal`. -/
theorem weightInitialIdeal_def (w : Fin (N + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) :
    weightInitialIdeal w I =
      Ideal.span { q | ∃ p ∈ I, (∃ d : ℕ, p.IsHomogeneous d) ∧ q = weightInitialPart w p } := (rfl)

/-- For `w = 0`, `in_0(I_ι) = I_ι`. -/
@[simp] theorem weightInitialIdeal_zero_vanishingHomogeneousIdeal
    (ι : M → TauCeti.ComplexProjectiveSpace N) :
    weightInitialIdeal (0 : Fin (N + 1) → ℤ) (vanishingHomogeneousIdeal ι) =
      vanishingHomogeneousIdeal ι := by
  refine le_antisymm ?_ ?_
  · rw [weightInitialIdeal_def, Ideal.span_le]; rintro q ⟨p, hp, _, rfl⟩; simpa using hp
  · rw [vanishingHomogeneousIdeal_def, Ideal.span_le]; rintro p ⟨hd, hv⟩
    rw [weightInitialIdeal_def]
    exact Ideal.subset_span ⟨p, Ideal.subset_span ⟨hd, hv⟩, hd, by simp⟩

/-- The `t`-homogenization `∑_{s ∈ supp(p)} c_s X^s t^{k - w(s)} ∈ ℂ[X][t]` of `p`. -/
def weightHomogenize (w : Fin (N + 1) → ℤ) (p : MvPolynomial (Fin (N + 1)) ℂ) :
    Polynomial (MvPolynomial (Fin (N + 1)) ℂ) :=
  match MvPolynomial.weightedTotalDegree' w p with
  | ⊥ => 0
  | (k : ℤ) => ∑ s ∈ p.support,
      Polynomial.monomial (k - Finsupp.weight w s).toNat (MvPolynomial.monomial s (p.coeff s))

/-- Definitional unfolding of `PaperLib.Geometry.Complex.weightHomogenize`. -/
theorem weightHomogenize_def (w : Fin (N + 1) → ℤ) (p : MvPolynomial (Fin (N + 1)) ℂ) :
    weightHomogenize w p = match MvPolynomial.weightedTotalDegree' w p with
      | ⊥ => 0
      | (k : ℤ) => ∑ s ∈ p.support, Polynomial.monomial (k - Finsupp.weight w s).toNat
          (MvPolynomial.monomial s (p.coeff s)) := (rfl)

/-- Evaluating `weightHomogenize w p` at `t = 0` recovers `weightInitialPart w p`. -/
theorem eval_zero_weightHomogenize (w : Fin (N + 1) → ℤ) (p : MvPolynomial (Fin (N + 1)) ℂ) :
    Polynomial.eval 0 (weightHomogenize w p) = weightInitialPart w p := by
  rw [weightHomogenize_def, weightInitialPart_def]
  cases hdeg : MvPolynomial.weightedTotalDegree' w p with
  | bot => simp
  | coe k =>
    have heval : Polynomial.eval 0 (∑ s ∈ p.support, Polynomial.monomial
        (k - Finsupp.weight w s).toNat (MvPolynomial.monomial s (p.coeff s))) =
        ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) *
          (0 : MvPolynomial (Fin (N + 1)) ℂ) ^ (k - Finsupp.weight w s).toNat := by
      simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial] using
        map_sum (Polynomial.evalRingHom (0 : MvPolynomial (Fin (N + 1)) ℂ))
          (fun s ↦ Polynomial.monomial (k - Finsupp.weight w s).toNat
            (MvPolynomial.monomial s (p.coeff s))) p.support
    rw [heval]; ext s; rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_sum]
    by_cases hs : s ∈ p.support
    · rw [Finset.sum_eq_single s]
      · have hle : Finsupp.weight w s ≤ k := WithBot.coe_le_coe.mp (hdeg ▸
          Finset.le_sup (f := fun t ↦ (Finsupp.weight w t : WithBot ℤ)) hs)
        by_cases hwk : Finsupp.weight w s = k
        · simp [hwk]
        · simp [hwk, zero_pow (Nat.ne_of_gt (by omega : 0 < (k - Finsupp.weight w s).toNat))]
      · intro t _ hts; by_cases h0 : (k - Finsupp.weight w t).toNat = 0 <;>
          simp [h0, MvPolynomial.coeff_monomial, hts, zero_pow]
      · intro hns; exact (hns hs).elim
    · rw [Finset.sum_eq_zero]
      · simp [MvPolynomial.notMem_support_iff.mp hs]
      · intro t ht; have hts : t ≠ s := fun h ↦ hs (h ▸ ht)
        by_cases h0 : (k - Finsupp.weight w t).toNat = 0 <;>
          simp [h0, MvPolynomial.coeff_monomial, hts, zero_pow]

/-- Evaluating `weightHomogenize w p` at `t = 1` recovers `p`. -/
theorem eval_one_weightHomogenize (w : Fin (N + 1) → ℤ) (p : MvPolynomial (Fin (N + 1)) ℂ) :
    Polynomial.eval 1 (weightHomogenize w p) = p := by
  rw [weightHomogenize_def]
  cases hdeg : MvPolynomial.weightedTotalDegree' w p with
  | bot =>
    have hp0 : p = 0 := by
      by_contra hne; obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne
      have h1 : (Finsupp.weight w s : WithBot ℤ) ≤ MvPolynomial.weightedTotalDegree' w p :=
        Finset.le_sup (f := fun t ↦ (Finsupp.weight w t : WithBot ℤ)) hs
      rw [hdeg] at h1; exact absurd h1 (by simp)
    simp [hp0]
  | coe k =>
    have heval : Polynomial.eval 1 (∑ s ∈ p.support, Polynomial.monomial
        (k - Finsupp.weight w s).toNat (MvPolynomial.monomial s (p.coeff s))) =
        ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) := by
      simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one] using
        map_sum (Polynomial.evalRingHom (1 : MvPolynomial (Fin (N + 1)) ℂ))
          (fun s ↦ Polynomial.monomial (k - Finsupp.weight w s).toNat
            (MvPolynomial.monomial s (p.coeff s))) p.support
    rw [heval]; exact (MvPolynomial.as_sum p).symm

/-- The `t`-homogenized Rees ideal in `ℂ[X_0, …, X_N][t]`. -/
def reesIdeal (w : Fin (N + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) :
    Ideal (Polynomial (MvPolynomial (Fin (N + 1)) ℂ)) :=
  Ideal.span { f | ∃ p ∈ I, (∃ d : ℕ, p.IsHomogeneous d) ∧ f = weightHomogenize w p }

/-- Definitional unfolding of `PaperLib.Geometry.Complex.reesIdeal`. -/
theorem reesIdeal_def (w : Fin (N + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) :
    reesIdeal w I =
      Ideal.span { f | ∃ p ∈ I, (∃ d : ℕ, p.IsHomogeneous d) ∧ f = weightHomogenize w p } := (rfl)

/-- Homogeneous Rees algebra `ℂ[X_0, …, X_N][t] ⧸ reesIdeal w I` of the degeneration `(I, w)`. -/
abbrev reesAlgebra (w : Fin (N + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) :
    Type :=
  Polynomial (MvPolynomial (Fin (N + 1)) ℂ) ⧸ reesIdeal w I

/-- Degree-`m` graded summand of `ℂ[X_0, …, X_N] ⧸ I`. -/
def quotientGradedPiece (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (m : ℕ) :
    Submodule ℂ (MvPolynomial (Fin (N + 1)) ℂ ⧸ I) :=
  Submodule.map (Ideal.Quotient.mkₐ ℂ I).toLinearMap
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ m)

/-- Definitional unfolding of `PaperLib.Geometry.Complex.quotientGradedPiece`. -/
theorem quotientGradedPiece_def (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (m : ℕ) :
    quotientGradedPiece I m = Submodule.map (Ideal.Quotient.mkₐ ℂ I).toLinearMap
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ m) := (rfl)

/-- Bi-graded `(degree m, w-weight k)` summand of `ℂ[X_0, …, X_N] ⧸ I`. -/
def biGradedPiece (w : Fin (N + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ))
    (m : ℕ) (k : ℤ) : Submodule ℂ (MvPolynomial (Fin (N + 1)) ℂ ⧸ I) :=
  Submodule.map (Ideal.Quotient.mkₐ ℂ I).toLinearMap
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ m ⊓
      MvPolynomial.weightedHomogeneousSubmodule ℂ w k)

/-- Definitional unfolding of `PaperLib.Geometry.Complex.biGradedPiece`. -/
theorem biGradedPiece_def (w : Fin (N + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ))
    (m : ℕ) (k : ℤ) :
    biGradedPiece w I m k = Submodule.map (Ideal.Quotient.mkₐ ℂ I).toLinearMap
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ m ⊓
        MvPolynomial.weightedHomogeneousSubmodule ℂ w k) := (rfl)

private def maxAbsWeight (w : Fin (N + 1) → ℤ) : ℕ := Finset.univ.sup fun j ↦ (w j).natAbs

private lemma abs_weight_le_mul_maxAbsWeight (w : Fin (N + 1) → ℤ) (s : Fin (N + 1) →₀ ℕ) :
    |Finsupp.weight w s| ≤ ((s.sum fun _ n ↦ n) * maxAbsWeight w : ℕ) := by
  rw [show Finsupp.weight w s = ∑ j ∈ s.support, (s j : ℤ) * w j by
    simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum]]
  calc |∑ j ∈ s.support, (s j : ℤ) * w j|
      ≤ ∑ j ∈ s.support, |(s j : ℤ) * w j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ s.support, (s j : ℤ) * |w j| := Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ j ∈ s.support, (s j : ℤ) * (maxAbsWeight w : ℤ) := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (by
          rw [← Int.natCast_natAbs]
          exact_mod_cast Finset.le_sup (f := fun i ↦ (w i).natAbs) (Finset.mem_univ j))
          (Nat.cast_nonneg _)
    _ = ((s.sum fun _ n ↦ n) * maxAbsWeight w : ℕ) := by rw [← Finset.sum_mul]; simp [Finsupp.sum]

private lemma biGradedPiece_eq_bot_of_gt (w : Fin (N + 1) → ℤ)
    (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (m : ℕ) {k : ℤ}
    (hk : ((m * maxAbsWeight w : ℕ) : ℤ) < |k|) : biGradedPiece w I m k = ⊥ := by
  rw [biGradedPiece_def]
  have hbot : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ m ⊓
      MvPolynomial.weightedHomogeneousSubmodule ℂ w k = ⊥ := by
    rw [eq_bot_iff]; rintro p ⟨hm, hw⟩; rw [Submodule.mem_bot]; ext s
    simp only [AddMonoidAlgebra.coeff_zero]; by_contra hc
    have hdeg : s.sum (fun _ n ↦ n) = m := by
      simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using hm hc
    have hle := abs_weight_le_mul_maxAbsWeight w s; rw [hw hc, hdeg] at hle; linarith
  rw [hbot, Submodule.map_bot]

/-- Equivariant weight multiplicity map `m ↦ (k ↦ dim_ℂ (ℂ[X] ⧸ in_w(I_ι))_{m, k})`. -/
def testConfigWeightMap (ι : M → TauCeti.ComplexProjectiveSpace N) (w : Fin (N + 1) → ℤ)
    (m : ℕ) : ℤ →₀ ℕ :=
  Finsupp.onFinset
    (Finset.Icc (-((m * maxAbsWeight w : ℕ) : ℤ)) ((m * maxAbsWeight w : ℕ) : ℤ))
    (fun k ↦ Module.finrank ℂ
      (biGradedPiece w (weightInitialIdeal w (vanishingHomogeneousIdeal ι)) m k))
    (fun k hk ↦ by
      rw [Finset.mem_Icc]; by_contra hnot
      have hgt : ((m * maxAbsWeight w : ℕ) : ℤ) < |k| := by
        rcases lt_or_ge k 0 with hk0 | hk0
        · rw [abs_of_neg hk0]; omega
        · rw [abs_of_nonneg hk0]; omega
      exact hk (by rw [biGradedPiece_eq_bot_of_gt w _ m hgt]; exact finrank_bot ℂ _))

/-- Pointwise evaluation of `testConfigWeightMap ι w m k`. -/
@[simp] theorem testConfigWeightMap_apply (ι : M → TauCeti.ComplexProjectiveSpace N)
    (w : Fin (N + 1) → ℤ) (m : ℕ) (k : ℤ) :
    testConfigWeightMap ι w m k = Module.finrank ℂ
      (biGradedPiece w (weightInitialIdeal w (vanishingHomogeneousIdeal ι)) m k) := by
  simp [testConfigWeightMap]

/-- `(ι, w)` is a **product test configuration** when the special fiber graded coordinate ring is
isomorphic as a graded `ℂ`-algebra to the general fiber coordinate ring `ℂ[X] ⧸ I_ι`. -/
def IsProductTestConfig (ι : M → TauCeti.ComplexProjectiveSpace N) (w : Fin (N + 1) → ℤ) : Prop :=
  ∃ e : (MvPolynomial (Fin (N + 1)) ℂ ⧸ weightInitialIdeal w (vanishingHomogeneousIdeal ι)) ≃ₐ[ℂ]
      (MvPolynomial (Fin (N + 1)) ℂ ⧸ vanishingHomogeneousIdeal ι),
    ∀ m : ℕ, Submodule.map e.toLinearMap
      (quotientGradedPiece (weightInitialIdeal w (vanishingHomogeneousIdeal ι)) m) =
      quotientGradedPiece (vanishingHomogeneousIdeal ι) m

/-- Definitional unfolding of `PaperLib.Geometry.Complex.IsProductTestConfig`. -/
theorem isProductTestConfig_def (ι : M → TauCeti.ComplexProjectiveSpace N) (w : Fin (N + 1) → ℤ) :
    IsProductTestConfig ι w = (∃ e : (MvPolynomial (Fin (N + 1)) ℂ ⧸
          weightInitialIdeal w (vanishingHomogeneousIdeal ι)) ≃ₐ[ℂ]
        (MvPolynomial (Fin (N + 1)) ℂ ⧸ vanishingHomogeneousIdeal ι),
      ∀ m : ℕ, Submodule.map e.toLinearMap
        (quotientGradedPiece (weightInitialIdeal w (vanishingHomogeneousIdeal ι)) m) =
        quotientGradedPiece (vanishingHomogeneousIdeal ι) m) := (rfl)

/-- Characterization of `PaperLib.Geometry.Complex.IsProductTestConfig`. -/
theorem isProductTestConfig_iff (ι : M → TauCeti.ComplexProjectiveSpace N)
    (w : Fin (N + 1) → ℤ) :
    IsProductTestConfig ι w ↔ ∃ e : (MvPolynomial (Fin (N + 1)) ℂ ⧸
          weightInitialIdeal w (vanishingHomogeneousIdeal ι)) ≃ₐ[ℂ]
        (MvPolynomial (Fin (N + 1)) ℂ ⧸ vanishingHomogeneousIdeal ι),
      ∀ m : ℕ, Submodule.map e.toLinearMap
        (quotientGradedPiece (weightInitialIdeal w (vanishingHomogeneousIdeal ι)) m) =
        quotientGradedPiece (vanishingHomogeneousIdeal ι) m := Iff.rfl

/-- Every trivial-weight (`w = 0`) test configuration is a product test configuration. -/
theorem isProductTestConfig_zero (ι : M → TauCeti.ComplexProjectiveSpace N) :
    IsProductTestConfig ι (0 : Fin (N + 1) → ℤ) := by
  refine ⟨Ideal.quotientEquivAlgOfEq ℂ (weightInitialIdeal_zero_vanishingHomogeneousIdeal ι),
    fun m ↦ ?_⟩
  ext x; simp only [quotientGradedPiece_def, Submodule.mem_map]
  exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, h⟩ ↦ ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨_, ⟨p, hp, rfl⟩, h⟩⟩

end TestConfigurations

section FanoKStability

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- A pair `(ι, w)` is a **normal pluri-anticanonical test configuration** of exponent `r ≥ 1`
when `ι : M → ℂP^N` is a holomorphic embedding with `[ι^* ω_FS] = r • c_1(M)` and normal Rees
algebra `reesAlgebra w (vanishingHomogeneousIdeal ι)`. -/
def IsNormalAnticanonicalTestConfig (r N : ℕ) (ι : M → TauCeti.ComplexProjectiveSpace N)
    (w : Fin (N + 1) → ℤ) : Prop :=
  1 ≤ r ∧ Function.Injective ι ∧
  ∃ (hι : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) ∞ ι),
    (∀ x : M, Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) ι x)) ∧
    (∃ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (hσ : σ.IsKahler E),
      let hιℝ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) ∞ ι := by
        simpa only [modelWithCornersSelf_restrictScalars] using hι.restrictScalars ℝ
      deRhamCohomology.mk 𝓘(ℝ, E) 2
        ⟨SmoothForm.mpullback ι hιℝ
            (PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm N),
          (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp
            ((PaperLib.Geometry.Complex.ComplexProjectiveSpace.isClosed_fubiniStudyForm N).mpullback
              ι hιℝ))⟩ =
        (r : ℝ) • hσ.firstChernClass) ∧
    IsDomain (reesAlgebra w (vanishingHomogeneousIdeal ι)) ∧
    IsIntegrallyClosed (reesAlgebra w (vanishingHomogeneousIdeal ι))

/-- Definitional unfolding of `PaperLib.Geometry.Complex.IsNormalAnticanonicalTestConfig`. -/
theorem isNormalAnticanonicalTestConfig_def (r N : ℕ) (ι : M → TauCeti.ComplexProjectiveSpace N)
    (w : Fin (N + 1) → ℤ) :
    IsNormalAnticanonicalTestConfig E M r N ι w = (1 ≤ r ∧ Function.Injective ι ∧
      ∃ (hι : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) ∞ ι),
        (∀ x : M, Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) ι x)) ∧
        (∃ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (hσ : σ.IsKahler E),
          let hιℝ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) ∞ ι := by
            simpa only [modelWithCornersSelf_restrictScalars] using hι.restrictScalars ℝ
          deRhamCohomology.mk 𝓘(ℝ, E) 2
            ⟨SmoothForm.mpullback ι hιℝ
                (PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm N),
              (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp
                ((PaperLib.Geometry.Complex.ComplexProjectiveSpace.isClosed_fubiniStudyForm
                  N).mpullback ι hιℝ))⟩ =
            (r : ℝ) • hσ.firstChernClass) ∧
        IsDomain (reesAlgebra w (vanishingHomogeneousIdeal ι)) ∧
        IsIntegrallyClosed (reesAlgebra w (vanishingHomogeneousIdeal ι))) := (rfl)

/-- `M` is **K-semistable (anticanonical)** when every normal pluri-anticanonical test
configuration with equivariant weight asymptotics has `donaldsonFutakiInvariant ≥ 0`. -/
def IsKSemistableFano : Prop :=
  ∀ (r N : ℕ) (ι : M → TauCeti.ComplexProjectiveSpace N) (w : Fin (N + 1) → ℤ)
    (a₀ a₁ b₀ b₁ ν₁ : ℝ),
    IsNormalAnticanonicalTestConfig E M r N ι w →
    HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
      (testConfigWeightMap ι w) b₀ b₁ ν₁ →
    0 ≤ donaldsonFutakiInvariant a₀ a₁ b₀ b₁

/-- Definitional unfolding of `PaperLib.Geometry.Complex.IsKSemistableFano`. -/
theorem isKSemistableFano_def :
    IsKSemistableFano E M = (∀ (r N : ℕ) (ι : M → TauCeti.ComplexProjectiveSpace N)
      (w : Fin (N + 1) → ℤ) (a₀ a₁ b₀ b₁ ν₁ : ℝ), IsNormalAnticanonicalTestConfig E M r N ι w →
      HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
        (testConfigWeightMap ι w) b₀ b₁ ν₁ →
      0 ≤ donaldsonFutakiInvariant a₀ a₁ b₀ b₁) := (rfl)

/-- Characterization of `PaperLib.Geometry.Complex.IsKSemistableFano`. -/
theorem isKSemistableFano_iff :
    IsKSemistableFano E M ↔ ∀ (r N : ℕ) (ι : M → TauCeti.ComplexProjectiveSpace N)
      (w : Fin (N + 1) → ℤ) (a₀ a₁ b₀ b₁ ν₁ : ℝ), IsNormalAnticanonicalTestConfig E M r N ι w →
      HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
        (testConfigWeightMap ι w) b₀ b₁ ν₁ →
      0 ≤ donaldsonFutakiInvariant a₀ a₁ b₀ b₁ := Iff.rfl

/-- `M` is **K-polystable (anticanonical)** when it is K-semistable and every normal
pluri-anticanonical test configuration with `donaldsonFutakiInvariant = 0` is a product. -/
def IsKPolystableFano : Prop :=
  IsKSemistableFano E M ∧
  ∀ (r N : ℕ) (ι : M → TauCeti.ComplexProjectiveSpace N) (w : Fin (N + 1) → ℤ)
    (a₀ a₁ b₀ b₁ ν₁ : ℝ),
    IsNormalAnticanonicalTestConfig E M r N ι w →
    HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
      (testConfigWeightMap ι w) b₀ b₁ ν₁ →
    donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 0 → IsProductTestConfig ι w

/-- Definitional unfolding of `PaperLib.Geometry.Complex.IsKPolystableFano`. -/
theorem isKPolystableFano_def :
    IsKPolystableFano E M = (IsKSemistableFano E M ∧
      ∀ (r N : ℕ) (ι : M → TauCeti.ComplexProjectiveSpace N) (w : Fin (N + 1) → ℤ)
        (a₀ a₁ b₀ b₁ ν₁ : ℝ),
        IsNormalAnticanonicalTestConfig E M r N ι w →
        HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
          (testConfigWeightMap ι w) b₀ b₁ ν₁ →
        donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 0 →
        IsProductTestConfig ι w) := (rfl)

/-- Characterization of `PaperLib.Geometry.Complex.IsKPolystableFano`. -/
theorem isKPolystableFano_iff :
    IsKPolystableFano E M ↔ IsKSemistableFano E M ∧
      ∀ (r N : ℕ) (ι : M → TauCeti.ComplexProjectiveSpace N) (w : Fin (N + 1) → ℤ)
        (a₀ a₁ b₀ b₁ ν₁ : ℝ),
        IsNormalAnticanonicalTestConfig E M r N ι w →
        HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
          (testConfigWeightMap ι w) b₀ b₁ ν₁ →
        donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 0 →
        IsProductTestConfig ι w := Iff.rfl

end FanoKStability

/-- Every K-polystable Fano manifold is K-semistable. -/
theorem IsKPolystableFano.isKSemistableFano {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    (h : IsKPolystableFano E M) : IsKSemistableFano E M := h.1

end PaperLib.Geometry.Complex

end
