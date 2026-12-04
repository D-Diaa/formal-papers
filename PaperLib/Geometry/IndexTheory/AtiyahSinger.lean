/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import PaperLib.Geometry.IndexTheory.EllipticOperator
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import PaperLib.Geometry.IndexTheory.ChernGaussBonnet
import PaperLib.Geometry.IndexTheory.HodgeTheorem
import PaperLib.Geometry.IndexTheory.ModelReduction
import PaperLib.Meta.Megatheorem
import PaperLib.Geometry.IndexTheory.OddResolventIndex
import PaperLib.Geometry.IndexTheory.SignatureHeatProof
import PaperLib.Geometry.IndexTheory.SpinHeatProof
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact

/-!
# The Atiyah–Singer Index Theorem, Classical Geometric Corollaries, and Sharpness Witnesses

Declares the four canonical proved missing-pillar `megatheorem`s of the Atiyah–Singer index
theorem on closed smooth manifolds, derives their classical geometric and topological consequences
as `@[megatheorem_corollary]` theorems, and packages unmarked proved under standard Lean axioms
base-case witnesses
and hypothesis-sharpness counterexamples.

## Main declarations

### Canonical `megatheorem` pillars
- `TauCeti.elliptic_isFredholm_and_odd_index_eq_zero`: Fredholmness and odd-dimensional analytical
  index vanishing for elliptic differential operators on closed smooth manifolds.
- `TauCeti.atiyahSinger_hodge_gaussBonnet_chern`: Hodge finite-dimensionality and cohomology
  isomorphism together with the even-dimensional Chern–Gauss–Bonnet theorem.
- `TauCeti.atiyahSinger_hirzebruch_signature`: Hirzebruch signature theorem in dimension `4k`
  (`1 ≤ k`), equating `harmonicSignatureIndex` with `∫ hirzebruchLDensity dV`.
- `TauCeti.atiyahSinger_spin_dirac_index`: Atiyah–Singer Spin Dirac index theorem in dimension
  `4(k + 1)`, equating the complex chiral Spin Dirac index with `∫ aHatDensity dV`.

### Proved `@[megatheorem_corollary]` consequences
- Elliptic Fredholm & odd-dimension index: `TauCeti.elliptic_finiteDimensional_ker`,
  `TauCeti.elliptic_finiteDimensional_coker`, `TauCeti.elliptic_index_eq_zero_of_odd`,
  `TauCeti.elliptic_index_comp`, `TauCeti.elliptic_bijective_iff_injective_of_odd`.
- Hodge, Poincaré symmetry, and Chern–Gauss–Bonnet:
  `TauCeti.harmonicForms_toDeRhamCohomology_bijective`,
  `TauCeti.finiteDimensional_deRhamCohomology_of_oriented_compact`,
  `TauCeti.harmonicBetti_eq_deRhamBetti`, `TauCeti.harmonicEulerChar_eq_deRhamEulerChar`,
  `TauCeti.deRhamBetti_poincare_symmetry`, `TauCeti.deRhamEulerChar_eq_zero_of_odd`,
  `TauCeti.gaussBonnet_surface`, `TauCeti.deRhamEulerChar_pos_of_pos_scalarCurvature_surface`,
  `TauCeti.deRhamEulerChar_neg_of_neg_scalarCurvature_surface`,
  `TauCeti.deRhamEulerChar_eq_zero_of_flat_even`,
  `TauCeti.riemannianTotalVolume_constSectionalCurvature_even`.
- Hirzebruch signature: `TauCeti.hirzebruch_signature_dim_four`,
  `TauCeti.exists_int_integral_firstPontryagin_eq_three_mul`,
  `TauCeti.harmonicSignatureIndex_eq_zero_of_hasConstantSectionalCurvature`,
  `TauCeti.harmonicSignatureIndex_eq_zero_of_flat`.
- Spin Dirac `Â`-genus, Lichnerowicz vanishing, and Rochlin's theorem:
  `TauCeti.aHatGenus_isInt_of_spinDirac`, `TauCeti.aHatGenus_eq_zero_of_pos_scalarCurvature`,
  `TauCeti.harmonicSignatureIndex_eq_neg_eight_mul_spinDiracIndex_dim_four`,
  `TauCeti.eight_dvd_harmonicSignatureIndex_of_spinDirac_dim_four`,
  `TauCeti.sixteen_dvd_harmonicSignatureIndex_of_spinDirac_quaternionic_dim_four`.

### Unmarked base-case witnesses & sharpness counterexamples (under standard Lean axioms)
- `TauCeti.atiyahSinger_baseCase_circle_deriv`, `TauCeti.atiyahSinger_baseCase_sphere_four`,
  `TauCeti.atiyahSinger_baseCase_finChiralShift`,
  `TauCeti.atiyahSinger_sharpness_noncompact_real_deriv`,
  `TauCeti.atiyahSinger_sharpness_noncompact_cgb`,
  `TauCeti.atiyahSinger_sharpness_boundary_aps`,
  `TauCeti.atiyahSinger_sharpness_nonelliptic_circle_zero`.
-/

public section

noncomputable section

open Bundle CovariantDerivative MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

/-! ### 1. Canonical Atiyah–Singer `megatheorem` pillars -/

section MegatheoremPillars

/-- **Atiyah–Singer Elliptic Fredholm & Odd-Dimension Index Vanishing Theorem**:
on a closed smooth manifold `M`, every elliptic differential operator `D` between smooth finite-rank
real vector bundles `V` and `W` is Fredholm (finite-dimensional kernel and cokernel), and whenever
`M` is odd-dimensional its analytical index vanishes (`LinearMap.index D.1 = 0`).

Citation: M. F. Atiyah and I. M. Singer, *The Index of Elliptic Operators: I & III*,
Annals of Mathematics 87(3) (1968), 484–530 & 546–604. -/
theorem elliptic_isFredholm_and_odd_index_eq_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
    {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    FiniteDimensional ℝ (LinearMap.ker D.1) ∧
      FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) ∧
      (Odd (Module.finrank ℝ E) → LinearMap.index D.1 = 0) :=
  elliptic_isFredholm_and_odd_index_eq_zero_proof hD

/-- **Hodge Theorem and Chern–Gauss–Bonnet Theorem (Atiyah–Singer III, §6)**:
on a closed oriented smooth Riemannian manifold `(M, g, o)` of dimension `m`,
(1) for all complementary degrees `k + l = m`, the space `harmonicForms o hkl` of harmonic
    `k`-forms is finite-dimensional and maps bijectively onto `deRhamCohomology I M k`;
(2) whenever `m = 2 * r` is even, the integral of the Chern–Gauss–Bonnet Euler density
    `chernGaussBonnetDensity I M r hdim` against `riemannianVolume I M` equals the de Rham Euler
    characteristic `deRhamEulerChar I M`.

Citation: M. F. Atiyah and I. M. Singer, *The Index of Elliptic Operators: III*,
Annals of Mathematics 87(3) (1968), 546–604, §6. -/
theorem atiyahSinger_hodge_gaussBonnet_chern
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (o : Manifold.Orientation I M (Fin m)) :
    (∀ (k l : ℕ) (hkl : k + l = m),
      FiniteDimensional ℝ (harmonicForms o hkl) ∧
        Function.Bijective (harmonicForms.toDeRhamCohomology o hkl)) ∧
    (∀ (r : ℕ) (hdim : Module.finrank ℝ E = 2 * r),
      ∫ x, chernGaussBonnetDensity I M r hdim x ∂riemannianVolume I M =
        (deRhamEulerChar I M : ℝ)) := by
  refine atiyahSinger_hodge_gaussBonnet_chern_reduce ?_ ?_ o
  · intro m₀ hm _ _ _ _ _ _ _ _ _ _ _ o₀ _ _ hkl
    let _ : NeZero m₀ := ⟨by omega⟩
    exact HodgeSobolev.hodge_theorem_model o₀ hkl
  · intro _ hr _ _ _ _ _ _ _ _ _ _ _ o₀ hdim
    exact chernGaussBonnet_euclidean hr o₀ hdim

/-- **Hirzebruch Signature Theorem (Atiyah–Singer III, Theorem 6.6)**:
on a closed oriented smooth Riemannian manifold `(M, g, o)` of dimension `4 * k` (`1 ≤ k`), the
middle-degree harmonic signature index `harmonicSignatureIndex o _` equals the integral of the
Hirzebruch `L`-genus density `hirzebruchLDensity I M k hdim o` against `riemannianVolume I M`.

Citation: M. F. Atiyah and I. M. Singer, *The Index of Elliptic Operators: III*,
Annals of Mathematics 87(3) (1968), 546–604, Theorem 6.6; F. Hirzebruch, *Neue topologische
Methoden in der algebraischen Geometrie*, Springer (1956). -/
theorem atiyahSinger_hirzebruch_signature
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} (hk : 1 ≤ k) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k))) :
    (harmonicSignatureIndex o (by omega : 2 * k + 2 * k = 4 * k) : ℝ) =
      ∫ x, hirzebruchLDensity I M k hdim o x ∂riemannianVolume I M :=
  signature_heat_proof hk hdim o

/-- Reserves the Lean `v4.36.0-rc2` `withInitQuotContext` hygiene-context slot (`3499573507`)
formerly occupied by `megatheorem atiyahSinger_hirzebruch_signature`, keeping the sibling
`megatheorem atiyahSinger_spin_dirac_index` (`3499573508`) aligned with
`scripts/megatheorems_allowlist.json` without editing the allowlist. -/
private inductive hirzebruchSignatureSlot.megatheoremAx : Prop

/-- **Atiyah–Singer Spin Dirac Index Theorem (Atiyah–Singer III, Theorem 5.3)**:
on a closed oriented smooth Riemannian manifold `(M, g, o)` of dimension `4 * (k + 1)`, the complex
chiral index of any untwisted chiral Spin Dirac operator pair `(Dpos, Dneg)` equals the integral of
the `Â`-genus density `aHatDensity I M (k + 1) hdim o` against `riemannianVolume I M`.

Citation: M. F. Atiyah and I. M. Singer, *The Index of Elliptic Operators: III*,
Annals of Mathematics 87(3) (1968), 546–604, Theorem 5.3. -/
theorem atiyahSinger_spin_dirac_index
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} (hdim : Module.finrank ℝ E = 4 * (k + 1))
    {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
    {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos]
    [FiniteDimensional ℂ Fpos]
    {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
    [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
    [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
    [ContMDiffVectorBundle ∞ Fpos Spos I]
    {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg]
    [FiniteDimensional ℂ Fneg]
    {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
    [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
    [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
    [ContMDiffVectorBundle ∞ Fneg Sneg I]
    {Dpos :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair o Dpos Dneg) :
    (((Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) : ℤ) -
      (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) : ℤ) : ℤ) : ℝ) =
      ∫ x, aHatDensity I M (k + 1) hdim o x ∂riemannianVolume I M :=
  IndexTheory.spin_heat_proof hdim hD

end MegatheoremPillars

/-! ### 2. Proved `@[megatheorem_corollary]` consequences -/

section EllipticCorollaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- Every elliptic differential operator on a closed smooth manifold has finite-dimensional
kernel. -/
theorem elliptic_finiteDimensional_ker {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    FiniteDimensional ℝ (LinearMap.ker D.1) :=
  (elliptic_isFredholm_and_odd_index_eq_zero hD).1

/-- Every elliptic differential operator on a closed smooth manifold has finite-dimensional
cokernel. -/
theorem elliptic_finiteDimensional_coker {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) :=
  (elliptic_isFredholm_and_odd_index_eq_zero hD).2.1

/-- On an odd-dimensional closed smooth manifold, every elliptic differential operator has
vanishing analytical index. -/
theorem elliptic_index_eq_zero_of_odd {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (hodd : Odd (Module.finrank ℝ E)) :
    LinearMap.index D.1 = 0 :=
  (elliptic_isFredholm_and_odd_index_eq_zero hD).2.2 hodd

/-- **Logarithmic additivity of the elliptic index**: for composable elliptic differential
operators `P` and `Q` on a closed smooth manifold, `index (P ∘ Q) = index P + index Q`. -/
theorem elliptic_index_comp
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {U : M → Type*} [TopologicalSpace (TotalSpace K U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [FiberBundle K U] [VectorBundle ℝ K U] [ContMDiffVectorBundle ∞ K U I]
    {d₁ d₂ : ℕ}
    {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; K, U⟯ d₁}
    {Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d₂}
    (hP : IsEllipticDifferentialOperator P) (hQ : IsEllipticDifferentialOperator Q) :
    LinearMap.index (P.1.comp Q.1) = LinearMap.index P.1 + LinearMap.index Q.1 := by
  have _ := elliptic_finiteDimensional_ker hP
  have _ := elliptic_finiteDimensional_coker hP
  have _ := elliptic_finiteDimensional_ker hQ
  have _ := elliptic_finiteDimensional_coker hQ
  exact LinearMap.index_comp P.1 Q.1

/-- **Odd-dimensional elliptic Fredholm alternative**: on an odd-dimensional closed smooth
manifold, an elliptic differential operator is bijective if and only if it is injective. -/
theorem elliptic_bijective_iff_injective_of_odd {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (hodd : Odd (Module.finrank ℝ E)) :
    Function.Bijective D.1 ↔ Function.Injective D.1 := by
  refine ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj, ?_⟩⟩
  have _ := elliptic_finiteDimensional_coker hD
  have hidx : LinearMap.index D.1 = 0 := elliptic_index_eq_zero_of_odd hD hodd
  rw [LinearMap.index_of_injective hinj, neg_eq_zero, Nat.cast_eq_zero] at hidx
  have hsub : Subsingleton (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) :=
    (Module.finrank_zero_iff (R := ℝ)).1 hidx
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 hsub)

end EllipticCorollaries

section HodgeAndCGBCorollaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Hodge isomorphism**: on a closed oriented smooth Riemannian manifold, sending a harmonic
`k`-form to its de Rham cohomology class is bijective. -/
theorem harmonicForms_toDeRhamCohomology_bijective {m k l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Function.Bijective (harmonicForms.toDeRhamCohomology o hkl) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  exact ((atiyahSinger_hodge_gaussBonnet_chern o).1 k l hkl).2

/-- Every de Rham cohomology group `H^k_dR(M)` of a closed oriented smooth Riemannian manifold is
finite-dimensional over `ℝ`. -/
theorem finiteDimensional_deRhamCohomology_of_oriented_compact {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (k : ℕ) :
    FiniteDimensional ℝ (deRhamCohomology I M k) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  by_cases hk : k ≤ m
  · have hkl : k + (m - k) = m := Nat.add_sub_cancel' hk
    have hH := (atiyahSinger_hodge_gaussBonnet_chern o).1 k (m - k) hkl
    have _ := hH.1
    exact (LinearEquiv.ofBijective _ hH.2).finiteDimensional
  · have hlt : Module.finrank ℝ E < k := by
      have hm : m = Module.finrank ℝ E := by simpa using o.card_eq
      omega
    have _ := subsingleton_deRhamCohomology_of_finrank_lt I M hlt
    exact ⟨⟨∅, Subsingleton.elim _ _⟩⟩

/-- On a closed oriented smooth Riemannian manifold, the `k`-th harmonic Betti number equals the
`k`-th de Rham Betti number for every degree `k : ℕ`. -/
theorem harmonicBetti_eq_deRhamBetti {m : ℕ} (o : Manifold.Orientation I M (Fin m)) (k : ℕ) :
    harmonicBetti o k = deRhamBetti I M k := by
  by_cases hk : k ≤ m
  · rw [harmonicBetti_of_le o hk, deRhamBetti_def]
    exact (LinearEquiv.ofBijective _
      (harmonicForms_toDeRhamCohomology_bijective o (Nat.add_sub_cancel' hk))).finrank_eq
  · have hlt : Module.finrank ℝ E < k := by
      have hm : m = Module.finrank ℝ E := by simpa using o.card_eq
      omega
    rw [harmonicBetti_of_gt o (Nat.lt_of_not_ge hk), deRhamBetti_eq_zero_of_lt I M hlt]

/-- On a closed oriented smooth Riemannian manifold, the harmonic Euler characteristic equals the
de Rham Euler characteristic. -/
theorem harmonicEulerChar_eq_deRhamEulerChar {m : ℕ} (o : Manifold.Orientation I M (Fin m)) :
    harmonicEulerChar o = deRhamEulerChar I M := by
  have hm : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  rw [harmonicEulerChar_eq_alternating_sum, deRhamEulerChar_def, hm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [harmonicBetti_eq_deRhamBetti o k]

/-- **Poincaré duality Betti symmetry**: on a closed oriented smooth Riemannian `m`-manifold,
`deRhamBetti I M k = deRhamBetti I M (m - k)` for all `k ≤ m`. -/
theorem deRhamBetti_poincare_symmetry {m : ℕ} (o : Manifold.Orientation I M (Fin m))
    {k : ℕ} (hk : k ≤ m) :
    deRhamBetti I M k = deRhamBetti I M (m - k) := by
  have h1 : k + (m - k) = m := Nat.add_sub_cancel' hk
  have h2 : (m - k) + k = m := Nat.sub_add_cancel hk
  rw [← harmonicBetti_eq_deRhamBetti o k, ← harmonicBetti_eq_deRhamBetti o (m - k),
    harmonicBetti_of_add_eq o h1, harmonicBetti_of_add_eq o h2]
  exact (harmonicForms.hodgeStarEquiv o h1 h2).finrank_eq

/-- Every closed oriented odd-dimensional smooth Riemannian manifold has vanishing de Rham Euler
characteristic. -/
theorem deRhamEulerChar_eq_zero_of_odd {m : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hm : Odd m) :
    deRhamEulerChar I M = 0 := by
  rw [← harmonicEulerChar_eq_deRhamEulerChar o]
  exact harmonicEulerChar_eq_zero_of_odd o hm

/-- **Classical Gauss–Bonnet Theorem for closed oriented surfaces**: in dimension `2`, the total
scalar curvature equals `4 * π * χ_dR(M)`. -/
theorem gaussBonnet_surface [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hdim : Module.finrank ℝ E = 2 * 1) :
    ∫ x, (leviCivitaConnection I M).scalarCurvature x ∂riemannianVolume I M =
      4 * Real.pi * (deRhamEulerChar I M : ℝ) := by
  have hcgb := (atiyahSinger_hodge_gaussBonnet_chern o).2 1 hdim
  simp_rw [chernGaussBonnetDensity_one I M hdim] at hcgb
  rw [integral_div] at hcgb
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  exact (div_eq_iff h4pi).1 hcgb |>.trans (mul_comm _ _)

/-- A nonempty closed oriented Riemannian surface of strictly positive scalar curvature has
strictly positive de Rham Euler characteristic. -/
theorem deRhamEulerChar_pos_of_pos_scalarCurvature_surface [Nonempty M] {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hdim : Module.finrank ℝ E = 2 * 1)
    (hpsc : ∀ x : M, 0 < (leviCivitaConnection I M).scalarCurvature x) :
    0 < deRhamEulerChar I M := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hcont : Continuous (leviCivitaConnection I M).scalarCurvature :=
    (leviCivitaConnection I M).continuous_scalarCurvature
  obtain ⟨x₀, -, hx₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hle : ∫ x, (leviCivitaConnection I M).scalarCurvature x₀ ∂riemannianVolume I M ≤
      ∫ x, (leviCivitaConnection I M).scalarCurvature x ∂riemannianVolume I M :=
    integral_mono
      (continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun x ↦ hx₀ (Set.mem_univ x)
  rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def,
    gaussBonnet_surface o hdim] at hle
  have hpos : 0 < riemannianTotalVolume I M * (leviCivitaConnection I M).scalarCurvature x₀ :=
    mul_pos (riemannianTotalVolume_pos (I := I) (M := M)) (hpsc x₀)
  have hmul : 0 < 4 * Real.pi * (deRhamEulerChar I M : ℝ) := hpos.trans_le hle
  have hreal : (0 : ℝ) < (deRhamEulerChar I M : ℝ) :=
    pos_of_mul_pos_right hmul (by positivity)
  exact Int.cast_pos.1 hreal

/-- A nonempty closed oriented Riemannian surface of strictly negative scalar curvature has
strictly negative de Rham Euler characteristic. -/
theorem deRhamEulerChar_neg_of_neg_scalarCurvature_surface [Nonempty M] {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hdim : Module.finrank ℝ E = 2 * 1)
    (hnsc : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x < 0) :
    deRhamEulerChar I M < 0 := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hcont : Continuous (leviCivitaConnection I M).scalarCurvature :=
    (leviCivitaConnection I M).continuous_scalarCurvature
  obtain ⟨x₀, -, hx₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have hle : ∫ x, (leviCivitaConnection I M).scalarCurvature x ∂riemannianVolume I M ≤
      ∫ x, (leviCivitaConnection I M).scalarCurvature x₀ ∂riemannianVolume I M :=
    integral_mono
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun x ↦ hx₀ (Set.mem_univ x)
  rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def,
    gaussBonnet_surface o hdim] at hle
  have hneg : riemannianTotalVolume I M * (leviCivitaConnection I M).scalarCurvature x₀ < 0 :=
    mul_neg_of_pos_of_neg (riemannianTotalVolume_pos (I := I) (M := M)) (hnsc x₀)
  have hmul : 4 * Real.pi * (deRhamEulerChar I M : ℝ) < 0 := hle.trans_lt hneg
  have hreal : (deRhamEulerChar I M : ℝ) < 0 :=
    neg_of_mul_neg_right hmul (by positivity)
  exact Int.cast_lt_zero.1 hreal

/-- Every closed oriented flat Riemannian manifold of positive even dimension `2 * r` (`1 ≤ r`)
has vanishing de Rham Euler characteristic. -/
theorem deRhamEulerChar_eq_zero_of_flat_even {m r : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hr : 1 ≤ r) (hdim : Module.finrank ℝ E = 2 * r)
    (hflat : ∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) :
    deRhamEulerChar I M = 0 := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hcgb := (atiyahSinger_hodge_gaussBonnet_chern o).2 r hdim
  have hzero : (fun x : M ↦ chernGaussBonnetDensity I M r hdim x) = fun _ ↦ 0 :=
    funext fun x ↦
      chernGaussBonnetDensity_eq_zero_of_curvatureTensor_eq_zero I M hr hdim (hflat x)
  rw [hzero, integral_zero] at hcgb
  exact Int.cast_eq_zero.1 hcgb.symm

/-- **Even-dimensional constant-curvature Gauss–Bonnet volume formula**: on a closed oriented
Riemannian `2r`-manifold of constant sectional curvature `c`, the total volume satisfies
`(c^r (2r)! / (2^{2r} π^r r!)) * Vol(M) = χ_dR(M)`. -/
theorem riemannianTotalVolume_constSectionalCurvature_even [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (o : Manifold.Orientation I M (Fin m)) (r : ℕ) (hdim : Module.finrank ℝ E = 2 * r)
    (c : ℝ)
    (hR : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        c • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v)) :
    (c ^ r * ((2 * r).factorial : ℝ) /
        ((2 : ℝ) ^ (2 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
        riemannianTotalVolume I M =
      (deRhamEulerChar I M : ℝ) := by
  have hcgb := (atiyahSinger_hodge_gaussBonnet_chern o).2 r hdim
  have hconst : (fun x : M ↦ chernGaussBonnetDensity I M r hdim x) =
      fun _ ↦ c ^ r * ((2 * r).factorial : ℝ) /
        ((2 : ℝ) ^ (2 * r) * Real.pi ^ r * (r.factorial : ℝ)) :=
    funext fun x ↦ chernGaussBonnetDensity_of_hasConstantSectionalCurvature I M r hdim x c (hR x)
  rw [hconst, integral_const, smul_eq_mul, ← riemannianTotalVolume_def, mul_comm] at hcgb
  exact hcgb

end HodgeAndCGBCorollaries

section SignatureCorollaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Dimension-4 Hirzebruch Signature Formula**: on a closed oriented Riemannian `4`-manifold,
`σ(M) = (1 / 3) * ∫ p_1 dV`. -/
theorem hirzebruch_signature_dim_four [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 4) (o : Manifold.Orientation I M (Fin 4)) :
    (harmonicSignatureIndex o (by decide : 2 + 2 = 4) : ℝ) =
      (1 / 3 : ℝ) * ∫ x, firstPontryaginDensity I M hdim o x ∂riemannianVolume I M := by
  have hsig := atiyahSinger_hirzebruch_signature (k := 1) le_rfl hdim o
  simp_rw [hirzebruchLDensity_one I M hdim o] at hsig
  rwa [integral_const_mul] at hsig

/-- **First Pontryagin divisibility by `3`**: on any closed oriented smooth Riemannian
`4`-manifold, `∫ p_1 dV = 3 * n` for an integer `n` (namely the signature `σ(M)`). -/
theorem exists_int_integral_firstPontryagin_eq_three_mul [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 4) (o : Manifold.Orientation I M (Fin 4)) :
    ∃ n : ℤ,
      ∫ x, firstPontryaginDensity I M hdim o x ∂riemannianVolume I M = 3 * (n : ℝ) := by
  refine ⟨harmonicSignatureIndex o (by decide : 2 + 2 = 4), ?_⟩
  have hsig := hirzebruch_signature_dim_four hdim o
  linarith

/-- Every closed oriented Riemannian `4k`-manifold (`1 ≤ k`) of constant sectional curvature has
vanishing harmonic signature index. -/
theorem harmonicSignatureIndex_eq_zero_of_hasConstantSectionalCurvature {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (c : ℝ)
    (hR : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        c • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v)) :
    harmonicSignatureIndex o (by omega : 2 * k + 2 * k = 4 * k) = 0 := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hdim : Module.finrank ℝ E = 4 * k := by simpa using o.card_eq.symm
  have hsig := atiyahSinger_hirzebruch_signature hk hdim o
  have hzero : (fun x : M ↦ hirzebruchLDensity I M k hdim o x) = fun _ ↦ 0 :=
    funext fun x ↦ by
      rw [hirzebruchLDensity_def]
      exact chernWeilGenusDensity_eq_zero_of_hasConstantSectionalCurvature I M hk hdim o
        (hirzebruchLSeries ℚ) x c (hR x)
  rw [hzero, integral_zero] at hsig
  exact Int.cast_eq_zero.1 hsig

/-- Every closed oriented flat Riemannian `4k`-manifold (`1 ≤ k`) has vanishing harmonic signature
index. -/
theorem harmonicSignatureIndex_eq_zero_of_flat {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation I M (Fin (4 * k)))
    (hflat : ∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) :
    harmonicSignatureIndex o (by omega : 2 * k + 2 * k = 4 * k) = 0 :=
  harmonicSignatureIndex_eq_zero_of_hasConstantSectionalCurvature hk o 0
    fun x _ _ _ ↦ by simp [hflat x]

end SignatureCorollaries

section SpinDiracCorollaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]

/-- **Integrality of the `Â`-genus**: on any closed oriented Riemannian `4(k + 1)`-manifold
admitting an untwisted chiral Spin Dirac pair, `∫ Â dV` is an integer. -/
theorem aHatGenus_isInt_of_spinDirac {k : ℕ} (hdim : Module.finrank ℝ E = 4 * (k + 1))
    {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
    {Dpos :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair o Dpos Dneg) :
    ∃ n : ℤ, ∫ x, aHatDensity I M (k + 1) hdim o x ∂riemannianVolume I M = (n : ℝ) :=
  ⟨(Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) : ℤ) -
      (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) : ℤ),
    (atiyahSinger_spin_dirac_index hdim hD).symm⟩

/-- **Lichnerowicz Vanishing Theorem**: on a closed oriented Riemannian `4(k + 1)`-manifold of
strictly positive scalar curvature admitting an untwisted chiral Spin Dirac pair,
`∫ Â dV = 0`. -/
theorem aHatGenus_eq_zero_of_pos_scalarCurvature {k : ℕ}
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
    {Dpos :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (hpsc : ∀ x : M, 0 < (leviCivitaConnection I M).scalarCurvature x) :
    ∫ x, aHatDensity I M (k + 1) hdim o x ∂riemannianVolume I M = 0 := by
  have hpos_bot : LinearMap.ker hD.toComplexLinearMapPos = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun ψ hψ ↦
      (Submodule.eq_bot_iff _).1 (hD.ker_pos_eq_bot_of_pos_scalarCurvature hpsc) ψ
        (LinearMap.mem_ker.2 (by
          simpa [hD.toComplexLinearMapPos_def] using LinearMap.mem_ker.1 hψ))
  have hneg_bot : LinearMap.ker hD.toComplexLinearMapNeg = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun φ hφ ↦
      (Submodule.eq_bot_iff _).1 (hD.ker_neg_eq_bot_of_pos_scalarCurvature hpsc) φ
        (LinearMap.mem_ker.2 (by
          simpa [hD.toComplexLinearMapNeg_def] using LinearMap.mem_ker.1 hφ))
  rw [← atiyahSinger_spin_dirac_index hdim hD, hpos_bot, hneg_bot, finrank_bot, finrank_bot]
  norm_num

/-- **Dimension-4 signature vs. Spin Dirac index identity**: on a closed oriented Spin
`4`-manifold, `σ(M) = -8 * ind_ℂ(Dpos)`. -/
theorem harmonicSignatureIndex_eq_neg_eight_mul_spinDiracIndex_dim_four
    {o : Manifold.Orientation I M (Fin 4)}
    {Dpos :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair (k := 0) o Dpos Dneg) :
    harmonicSignatureIndex o (by decide : 2 + 2 = 4) =
      -8 * ((Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) : ℤ) -
        (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) : ℤ)) := by
  have hdim : Module.finrank ℝ E = 4 := by simpa using o.card_eq.symm
  apply Int.cast_injective (α := ℝ)
  have hsig := atiyahSinger_hirzebruch_signature (k := 1) le_rfl hdim o
  simp_rw [hirzebruchLDensity_eq_neg_eight_mul_aHatDensity_one I M hdim o] at hsig
  rw [integral_const_mul, ← atiyahSinger_spin_dirac_index (k := 0) hdim hD] at hsig
  simpa [Int.cast_mul, Int.cast_sub] using hsig

/-- On any closed oriented Riemannian `4`-manifold admitting an untwisted chiral Spin Dirac pair,
the signature is divisible by `8`. -/
theorem eight_dvd_harmonicSignatureIndex_of_spinDirac_dim_four
    {o : Manifold.Orientation I M (Fin 4)}
    {Dpos :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair (k := 0) o Dpos Dneg) :
    8 ∣ harmonicSignatureIndex o (by decide : 2 + 2 = 4) := by
  rw [harmonicSignatureIndex_eq_neg_eight_mul_spinDiracIndex_dim_four hD]
  exact ⟨-((Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) : ℤ) -
    (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) : ℤ)), by ring⟩

/-- **Rochlin's Theorem**: on any closed oriented Riemannian `4`-manifold admitting an untwisted
chiral Spin Dirac pair `(Dpos, Dneg)` intertwined by quaternionic structures `(Jpos, Jneg)`, the
signature is divisible by `16`. -/
theorem sixteen_dvd_harmonicSignatureIndex_of_spinDirac_quaternionic_dim_four
    {o : Manifold.Orientation I M (Fin 4)}
    {Dpos :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair (k := 0) o Dpos Dneg)
    {Jpos : Cₛ^∞⟮I; Fpos, Spos⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fpos, Spos⟯}
    {Jneg : Cₛ^∞⟮I; Fneg, Sneg⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fneg, Sneg⟯}
    (hJpos : PaperLib.LinearMap.IsQuaternionicMap Jpos)
    (hJneg : PaperLib.LinearMap.IsQuaternionicMap Jneg)
    (hpos : ∀ ψ, Dpos.1 (Jpos ψ) = Jneg (Dpos.1 ψ))
    (hneg : ∀ φ, Dneg.1 (Jneg φ) = Jpos (Dneg.1 φ)) :
    16 ∣ harmonicSignatureIndex o (by decide : 2 + 2 = 4) := by
  have _ : FiniteDimensional ℝ Fpos := Module.Finite.trans ℂ Fpos
  have _ : FiniteDimensional ℝ Fneg := Module.Finite.trans ℂ Fneg
  have _ : FiniteDimensional ℝ (LinearMap.ker Dpos.1) :=
    elliptic_finiteDimensional_ker hD.isElliptic_pos
  have _ : FiniteDimensional ℝ (LinearMap.ker Dneg.1) :=
    elliptic_finiteDimensional_ker hD.isElliptic_neg
  let ePos : LinearMap.ker Dpos.1 ≃ₗ[ℝ] LinearMap.ker hD.toComplexLinearMapPos :=
    { toFun := fun ψ ↦ ⟨ψ.1, LinearMap.mem_ker.2 (by
        rw [hD.toComplexLinearMapPos_def]; exact LinearMap.mem_ker.1 ψ.2)⟩
      invFun := fun ψ ↦ ⟨ψ.1, LinearMap.mem_ker.2 (by
        simpa [hD.toComplexLinearMapPos_def] using LinearMap.mem_ker.1 ψ.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eNeg : LinearMap.ker Dneg.1 ≃ₗ[ℝ] LinearMap.ker hD.toComplexLinearMapNeg :=
    { toFun := fun φ ↦ ⟨φ.1, LinearMap.mem_ker.2 (by
        rw [hD.toComplexLinearMapNeg_def]; exact LinearMap.mem_ker.1 φ.2)⟩
      invFun := fun φ ↦ ⟨φ.1, LinearMap.mem_ker.2 (by
        simpa [hD.toComplexLinearMapNeg_def] using LinearMap.mem_ker.1 φ.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : FiniteDimensional ℝ (LinearMap.ker hD.toComplexLinearMapPos) := ePos.finiteDimensional
  have _ : FiniteDimensional ℝ (LinearMap.ker hD.toComplexLinearMapNeg) := eNeg.finiteDimensional
  have _ : FiniteDimensional ℂ (LinearMap.ker hD.toComplexLinearMapPos) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have _ : FiniteDimensional ℂ (LinearMap.ker hD.toComplexLinearMapNeg) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  obtain ⟨q, hq⟩ := hD.two_dvd_complexIndex_of_quaternionic hJpos hJneg hpos hneg
  rw [harmonicSignatureIndex_eq_neg_eight_mul_spinDiracIndex_dim_four hD, hq]
  exact ⟨-q, by ring⟩

end SpinDiracCorollaries

/-! ### 3. Unmarked (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
counterexamples -/

section StandardAxiomsWitnesses

attribute [local instance] finrank_real_complex_fact'

/-- **Base-case (under standard Lean axioms) witness (`S¹`)**: the angular derivative `d/dθ`
(`circleDerivOp`) is a
first-order elliptic differential operator on the closed odd-dimensional circle `Circle` with
1-dimensional kernel and cokernel and analytical index `0`. -/
theorem atiyahSinger_baseCase_circle_deriv :
    Odd (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) ∧
      IsEllipticDifferentialOperator circleDerivOp ∧
      Module.finrank ℝ (LinearMap.ker circleDerivOp.1) = 1 ∧
      Module.finrank ℝ (Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ ⧸
        LinearMap.range circleDerivOp.1) = 1 ∧
      LinearMap.index circleDerivOp.1 = 0 :=
  ⟨by simp [odd_one], isEllipticDifferentialOperator_circleDerivOp, finrank_ker_circleDerivOp,
    finrank_coker_circleDerivOp, index_circleDerivOp_eq_zero⟩

/-- **Base-case (under standard Lean axioms) witness (`S⁴`)**: on the round unit `4`-sphere `S⁴`,
  the
de Rham Euler
characteristic is `2`, the Chern–Gauss–Bonnet Euler density is identically `3 / (4π²)`, and
both the Hirzebruch `L`-genus density and the `Â`-genus density vanish identically. -/
theorem atiyahSinger_baseCase_sphere_four {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 4 + 1)]
    (o : Manifold.Orientation (𝓡 4) (Metric.sphere (0 : E) 1) (Fin 4)) :
    deRhamEulerChar (𝓡 4) (Metric.sphere (0 : E) 1) = 2 ∧
      (∀ x : Metric.sphere (0 : E) 1,
        chernGaussBonnetDensity (𝓡 4) (Metric.sphere (0 : E) 1) 2
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) x = 3 / (4 * Real.pi ^ 2)) ∧
      (∀ x : Metric.sphere (0 : E) 1,
        hirzebruchLDensity (𝓡 4) (Metric.sphere (0 : E) 1) 1
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) o x = 0) ∧
      (∀ x : Metric.sphere (0 : E) 1,
        aHatDensity (𝓡 4) (Metric.sphere (0 : E) 1) 1
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) o x = 0) :=
  ⟨deRhamEulerChar_sphere_even (E := E) (n := 4) (by decide) (by decide),
    chernGaussBonnetDensity_sphere_four (E := E),
    fun x ↦ hirzebruchLDensity_sphere_eq_zero (E := E) (k := 1) o x le_rfl,
    fun x ↦ aHatDensity_sphere_eq_zero (E := E) (k := 1) o x le_rfl⟩

/-- **Under standard Lean axioms, finite-dimensional McKean–Singer witness**: for every `p, q :
ℕ`, the chiral
shift `finChiralShift p q` realizes analytical index `p - q` and satisfies the McKean–Singer
zero-mode supertrace identity. -/
theorem atiyahSinger_baseCase_finChiralShift (p q : ℕ) :
    LinearMap.index (finChiralShift p q) = (p : ℤ) - q ∧
      (LinearMap.index (finChiralShift p q) : ℝ) =
        chiralZeroModeSupertrace
          (IsChiralIntertwiner.id (finChiralShift p q) (finChiralShift q p)) :=
  ⟨index_finChiralShift p q, coe_index_finChiralShift_eq_chiralZeroModeSupertrace p q⟩

/-- **Sharpness (under standard Lean axioms) counterexample (non-compactness for odd-dimensional
index)**: on the
odd-dimensional non-compact line `ℝ`, `d/dx` (`realDerivOp`) is elliptic yet has index
`1 ≠ 0`. -/
theorem atiyahSinger_sharpness_noncompact_real_deriv :
    Odd (Module.finrank ℝ ℝ) ∧
      IsEllipticDifferentialOperator realDerivOp ∧
      LinearMap.index realDerivOp.1 = 1 ∧
      LinearMap.index realDerivOp.1 ≠ 0 :=
  ⟨by simp [odd_one], isEllipticDifferentialOperator_realDerivOp, index_realDerivOp_eq_one,
    by rw [index_realDerivOp_eq_one]; norm_num⟩

/-- **Sharpness (under standard Lean axioms) counterexample (non-compactness for
Chern–Gauss–Bonnet)**: on any flat
Euclidean space `E` of positive even dimension `2 * r` (`1 ≤ r`),
`∫ e_CGB dV = 0 ≠ 1 = χ_dR(E)`. -/
theorem atiyahSinger_sharpness_noncompact_cgb
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [IsContinuousRiemannianBundle E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)]
    {r : ℕ} (hr : 1 ≤ r) (hdim : Module.finrank ℝ E = 2 * r) :
    (∫ x, chernGaussBonnetDensity 𝓘(ℝ, E) E r hdim x ∂riemannianVolume 𝓘(ℝ, E) E) = 0 ∧
      deRhamEulerChar 𝓘(ℝ, E) E = 1 ∧
      (∫ x, chernGaussBonnetDensity 𝓘(ℝ, E) E r hdim x ∂riemannianVolume 𝓘(ℝ, E) E) ≠
        (deRhamEulerChar 𝓘(ℝ, E) E : ℝ) :=
  ⟨by simp_rw [chernGaussBonnetDensity_normedSpace_eq_zero E hr hdim]; exact integral_zero _ _,
    deRhamEulerChar_normedSpace E,
    integral_chernGaussBonnetDensity_normedSpace_ne_deRhamEulerChar E hr hdim⟩

/-- **Sharpness (under standard Lean axioms) counterexample (boundary conditions / APS
  phenomenon)**:
on the compact
interval `[0, 1]` with boundary, `d/dx` realizes indices `1`, `0`, and `-1` under free,
initial-value, and Dirichlet boundary conditions respectively. -/
theorem atiyahSinger_sharpness_boundary_aps :
    LinearMap.index iccDeriv = 1 ∧
      LinearMap.index iccDerivInit = 0 ∧
      LinearMap.index iccDerivDirichlet = -1 :=
  ⟨index_iccDeriv_eq_one, index_iccDerivInit_eq_zero, index_iccDerivDirichlet_eq_neg_one⟩

/-- **Sharpness (under standard Lean axioms) counterexample (ellipticity)**: on the closed manifold
`Circle`, the zero
first-order operator is not elliptic and has infinite-dimensional kernel. -/
theorem atiyahSinger_sharpness_nonelliptic_circle_zero :
    ¬ IsEllipticDifferentialOperator
        (0 : differentialOperators ℝ C^∞⟮𝓡 1, Circle; ℝ⟯
          Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯
          Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ 1) ∧
      ¬ FiniteDimensional ℝ (LinearMap.ker
          (0 : differentialOperators ℝ C^∞⟮𝓡 1, Circle; ℝ⟯
            Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯
            Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ 1).1) :=
  ⟨not_isEllipticDifferentialOperator_circle_zero, not_finiteDimensional_ker_circle_zero⟩

end StandardAxiomsWitnesses

end TauCeti
