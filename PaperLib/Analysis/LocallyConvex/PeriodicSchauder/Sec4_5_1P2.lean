/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P2.TwistedIntertwining

/-!
# Periodic Schauder Bases on $\mathbb{R}_{>0}$-Modulated LCA Groups: The Monogenic Case

Main assembly module for the monogenic periodic Schauder basis theory on an
$\mathbb{R}_{>0}$-modulated locally compact abelian group $(G, |\cdot|_G, \tau)$ with generator
$\gamma \in G$ satisfying $\log|\gamma|_G \neq 0$ and unitary character $\chi \in \widehat{G}$.
All results are proved unconditionally under standard Lean axioms:

1. **Periodization and isotypic projection operators ($\Phi_\gamma$, $\Phi_{\chi|_{G_1}}$,
   $\Phi_{\gamma,\chi}$, $\Psi_\gamma$)**:
   surjectivity and openness of $\Phi_\gamma$, idempotence and closed relatively open range of
   $\Phi_{\chi|_{G_1}}$ and $\Phi_{\gamma,\chi}$, and the exact kernel characterization
   $\ker(\Psi_\gamma) = \mathrm{range}(I - T_\gamma|_{H^0}) =
   \overline{\mathrm{range}(I - T_\gamma|_{H^0})}$.
2. **Quotient topological isomorphisms and character-fiber Schauder bases**:
   topological linear isomorphisms
   $H^0(\chi|_{G_1}, \mathcal{S}_E(G)) / \ker(\Psi_\gamma) \simeq_L
   \mathcal{S}_\chi(G/\gamma^{\mathbb{Z}}) \simeq_L \mathcal{S}_E(G) / \ker(\Phi_{\gamma,\chi})$,
   together with the absolute Schauder basis of $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$ and the
   unconditional strong-dual Schauder basis of $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})'_\beta$.
3. **Quotient character functionals, dual bases, and $\mathbb{T} \times \mathbb{R}_{>0}$**:
   descended character integration functionals $e'_\xi$ in the orthogonal
   $\ker(\Phi_{\gamma,\chi})^\perp$, biorthogonal primal basis elements $b_\xi$, unconditional
   strong-dual and absolute primal Schauder bases for every enumeration
   $\sigma : \mathbb{N} \simeq (\gamma^{\mathbb{Z}})^\perp_\chi$, topological freeness, and the
   canonical modulated group `PaperLib.PeriodicSchauder.Monogenic.modulatedCirclePosReal` on
   `Circle × ℝ≥0ˣ`.

## Main definitions

* `PaperLib.PeriodicSchauder.Monogenic.periodizeOnIsotypicQuotientEquiv`: topological linear
  isomorphism `H⁰(χ|_{G₁}, S_E(G)) ⧸ ker(Ψ_γ) ≃L[ℂ] S_χ(G / γ^ℤ)`.
* `PaperLib.PeriodicSchauder.Monogenic.periodizeIsotypicQuotientEquiv`: topological linear
  isomorphism `S_E(G) ⧸ ker(Φ_{γ,χ}) ≃L[ℂ] S_χ(G / γ^ℤ)`.
* `PaperLib.PeriodicSchauder.Monogenic.isotypicFiberCoordCLM`: Fourier coordinate functional
  `a_{χ,m}` restricted to `SmoothPeriodicModulated.isotypicSubspace M γ χ`.
* `PaperLib.PeriodicSchauder.Monogenic.quotientCharFunctional`: descended character integration
  functional `e'_ξ` on `ExpSchwartzModulated M ⧸ ker(Φ_{γ,χ})`.
* `PaperLib.PeriodicSchauder.Monogenic.quotientPeriodCharBasis`: unscaled primal basis element
  mapping onto the character `ξ` under `periodizeIsotypicQuotientEquiv`.
* `PaperLib.PeriodicSchauder.Monogenic.quotientDualBasisElem`: primal basis element biorthogonal to
  `quotientCharFunctional`.
* `PaperLib.PeriodicSchauder.Monogenic.annihilatorFiberEnum`: explicit bijection
  `ℕ ≃ M.annihilatorFiber γ χ`.
* `PaperLib.PeriodicSchauder.Monogenic.modulatedCirclePosReal`: canonical `ModulatedLCA`
  structure on `Circle × ℝ≥0ˣ` with compact kernel `Circle × {1}`.

## Main results

* `PaperLib.PeriodicSchauder.Monogenic.periodize_surjective_and_isOpenMap`: surjectivity and
  openness of `ExpSchwartzModulated.periodizeCLM`.
* `PaperLib.PeriodicSchauder.Monogenic.isotypicProj_properties`: idempotence, closed range, and
  relative openness of `ExpSchwartzModulated.isotypicProjCLM`.
* `PaperLib.PeriodicSchauder.Monogenic.periodizeIsotypic_properties`: intertwining, closed range,
  and relative openness of `ExpSchwartzModulated.periodizeIsotypicCLM`.
* `PaperLib.PeriodicSchauder.Monogenic.ker_periodizeOnIsotypic_eq_closure_diffOp`: exact kernel
  and closure identity on `ExpSchwartzModulated.isotypicSubspace M χ`.
* `PaperLib.PeriodicSchauder.Monogenic.isotypic_fiberCharElem_isAbsoluteBasis`,
  `PaperLib.PeriodicSchauder.Monogenic.isotypic_fiberFourierCoeff_isUnconditionalBasis_strongDual`:
  primal absolute and strong-dual unconditional Schauder bases on `S_χ(G / γ^ℤ)`.
* `PaperLib.PeriodicSchauder.Monogenic.charFunctionalCLM_mem_polarSubmodule_ker`: membership of
  `charFunctionalCLM M ξ.1` in `StrongDual.polarSubmodule ℂ (ker Φ_{γ,χ})`.
* `PaperLib.PeriodicSchauder.Monogenic.isBiorthogonal_quotientDualBasisElem`,
  `PaperLib.PeriodicSchauder.Monogenic.isUnconditionalBasis_strongDual_quotientCharFunctional`,
  `PaperLib.PeriodicSchauder.Monogenic.isAbsoluteBasis_quotientDualBasisElem`,
  `PaperLib.PeriodicSchauder.Monogenic.isUnconditionalBasis_strongDual_quotientCharFunctional_enum`,
  `PaperLib.PeriodicSchauder.Monogenic.isAbsoluteBasis_quotientDualBasisElem_enum`,
  `PaperLib.PeriodicSchauder.Monogenic.isTopologicallyFree_quotientCharFunctional`,
  `PaperLib.PeriodicSchauder.Monogenic.range_periodize_quotientPeriodCharBasis`:
  biorthogonality, strong-dual unconditional basis, primal absolute basis, topological freeness,
  and character-set bijection on the quotient space `ExpSchwartzModulated M ⧸ ker(Φ_{γ,χ})`.

## References

* [F. Trèves, *Topological vector spaces, distributions and kernels*][treves1967] (1967), Academic
  Press, New York-London, Ch. 19–22, MR225131.
* [N. Bourbaki, *Topological vector spaces. Chapters 1–5*][bourbaki1987] (1987), Springer-Verlag,
  Berlin, Ch. I–IV, doi:10.1007/978-3-642-61715-7, ISBN 3-540-13627-4, MR910295.
* [W. Rudin, *Functional analysis*][rudin1991] (1991), New York, NY: McGraw-Hill, Ch. 1–4, ISBN
  0-07-054236-8, Zbl 0867.46001.

## Tags

periodic schauder basis, modulated lca group, isotypic projection, strong dual, biorthogonal basis
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff NNReal
open scoped PaperLib.PeriodicSchauder.ModulatedLCA
open scoped PeriodicSchauder.Monogenic.SmoothPeriodicModulated

namespace PaperLib.PeriodicSchauder.Monogenic

open _root_.PeriodicSchauder.Monogenic

section MainTheorems

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### 1. Main Structural Properties of $\Phi_\gamma$, $\Phi_{\chi|_{G_1}}$, and
$\Phi_{\gamma,\chi}$ -/

omit [SecondCountableTopology G] in
/-- **Surjectivity and openness of the group periodization operator $\Phi_\gamma$**:
for any $\mathbb{R}_{>0}$-modulated LCA group $G$ and $\gamma \in G$ with $\log|\gamma|_G \neq 0$,
$\Phi_\gamma : \mathcal{S}_E(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$ is continuous, surjective,
and an open map. -/
theorem periodize_surjective_and_isOpenMap (M : ModulatedLCA G) {γ : G}
    [Fact (M.logNorm γ ≠ 0)] :
    Function.Surjective (ExpSchwartzModulated.periodizeCLM M (γ := γ)) ∧
      IsOpenMap (ExpSchwartzModulated.periodizeCLM M (γ := γ)) :=
  ⟨ExpSchwartzModulated.periodizeCLM_surjective M,
    ExpSchwartzModulated.periodizeCLM_isOpenMap M⟩

/-- **Structural properties of the compact isotypic projection $\Phi_{\chi|_{G_1}}$**:
it is a continuous idempotent endomorphism of $\mathcal{S}_E(G)$ with closed range equal to
$H^0(\chi|_{G_1}, \mathcal{S}_E(G))$ and is relatively open onto its range. -/
theorem isotypicProj_properties [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    (χ : PontryaginDual G) :
    (∀ φ : ExpSchwartzModulated M,
        ExpSchwartzModulated.isotypicProjCLM M χ (ExpSchwartzModulated.isotypicProjCLM M χ φ) =
          ExpSchwartzModulated.isotypicProjCLM M χ φ) ∧
      LinearMap.range (ExpSchwartzModulated.isotypicProjCLM M χ).toLinearMap =
        ExpSchwartzModulated.isotypicSubspace M χ ∧
      IsClosed (Set.range (ExpSchwartzModulated.isotypicProjCLM M χ)) ∧
      IsOpenMap (ExpSchwartzModulated.isotypicProjCLM M χ).toLinearMap.rangeRestrict :=
  ⟨ExpSchwartzModulated.isotypicProjCLM_idempotent χ,
    ExpSchwartzModulated.range_isotypicProjCLM_eq_isotypicSubspace χ,
    ExpSchwartzModulated.isClosed_range_isotypicProjCLM χ,
    ExpSchwartzModulated.isOpenMap_rangeRestrict_isotypicProjCLM χ⟩

/-- **Structural properties of $\Phi_{\gamma,\chi} = \Phi_\gamma \circ \Phi_{\chi|_{G_1}}$**:
it intertwines with $\Psi_\chi \circ \Phi_\gamma$, has closed range equal to
$\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$, and is relatively open onto its range. -/
theorem periodizeIsotypic_properties [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    {γ : G} [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    (∀ φ : ExpSchwartzModulated M,
        ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ φ =
          SmoothPeriodicModulated.isotypicProjCLM M χ
            (ExpSchwartzModulated.periodizeCLM M (γ := γ) φ)) ∧
      LinearMap.range (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap =
        SmoothPeriodicModulated.isotypicSubspace M γ χ ∧
      IsClosed (Set.range (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ)) ∧
      IsOpenMap
        (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap.rangeRestrict :=
  ⟨ExpSchwartzModulated.periodizeCLM_comp_isotypicProjCLM M (γ := γ) χ,
    ExpSchwartzModulated.range_periodizeIsotypicCLM_eq M (γ := γ) χ,
    ExpSchwartzModulated.isClosed_range_periodizeIsotypicCLM M (γ := γ) χ,
    ExpSchwartzModulated.isOpenMap_rangeRestrict_periodizeIsotypicCLM M (γ := γ) χ⟩

omit [SecondCountableTopology G] in
/-- **Kernel characterization on $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$**:
the kernel of $\Psi_\gamma = \Phi_\gamma|_{H^0(\chi|_{G_1}, \mathcal{S}_E(G))}$ equals both the
range and the closure of the range of the difference operator $\varphi \mapsto \varphi - T_\gamma
\varphi$ on $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$. -/
theorem ker_periodizeOnIsotypic_eq_closure_diffOp (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    LinearMap.ker (ExpSchwartzModulated.periodizeOnIsotypicCLM M (γ := γ) χ).toLinearMap =
        LinearMap.range (ExpSchwartzModulated.diffOpOnIsotypicCLM M γ χ).toLinearMap ∧
      closure (LinearMap.range (ExpSchwartzModulated.diffOpOnIsotypicCLM M γ χ).toLinearMap :
          Set (ExpSchwartzModulated.isotypicSubspace M χ)) =
        (LinearMap.ker (ExpSchwartzModulated.periodizeOnIsotypicCLM M (γ := γ) χ).toLinearMap :
          Set (ExpSchwartzModulated.isotypicSubspace M χ)) := by
  refine ⟨ExpSchwartzModulated.ker_periodizeOnIsotypicCLM_eq_range_diffOp M (γ := γ) χ, ?_⟩
  rw [ExpSchwartzModulated.closure_range_diffOpOnIsotypicCLM_eq M (γ := γ) χ,
    ExpSchwartzModulated.ker_periodizeOnIsotypicCLM_eq_range_diffOp M (γ := γ) χ]

/-! ### 2. Quotient Topological Isomorphisms -/

omit [SecondCountableTopology G] in
private lemma isOpenMap_rangeRestrict_periodizeOnIsotypicCLM (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsOpenMap
      (ExpSchwartzModulated.periodizeOnIsotypicCLM M (γ := γ) χ).toLinearMap.rangeRestrict := by
  have hsurj := ExpSchwartzModulated.periodizeOnIsotypicCLM_surjective M (γ := γ) χ
  let eTop : SmoothPeriodicModulated.isotypicSubspace M γ χ ≃ₜ
      LinearMap.range
        (ExpSchwartzModulated.periodizeOnIsotypicCLM M (γ := γ) χ).toLinearMap :=
    { toFun := fun y ↦ ⟨y, hsurj y⟩
      invFun := fun y ↦ y.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  have hfact :
      ⇑(ExpSchwartzModulated.periodizeOnIsotypicCLM M (γ := γ) χ).toLinearMap.rangeRestrict =
        ⇑eTop ∘ ⇑(ExpSchwartzModulated.periodizeOnIsotypicCLM M (γ := γ) χ) := by
    ext x
    rfl
  rw [hfact]
  exact eTop.isOpenMap.comp (ExpSchwartzModulated.periodizeOnIsotypicCLM_isOpenMap M (γ := γ) χ)

/-- **Topological linear isomorphism on the quotient of $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$**:
`H⁰(χ|_{G₁}, S_E(G)) ⧸ ker(Ψ_γ) ≃L[ℂ] S_χ(G / γ^ℤ)`. -/
noncomputable def periodizeOnIsotypicQuotientEquiv (M : ModulatedLCA G) {γ : G}
    [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    (ExpSchwartzModulated.isotypicSubspace M χ ⧸
        LinearMap.ker (ExpSchwartzModulated.periodizeOnIsotypicCLM M (γ := γ) χ).toLinearMap) ≃L[ℂ]
      SmoothPeriodicModulated.isotypicSubspace M γ χ :=
  have hsurj := ExpSchwartzModulated.periodizeOnIsotypicCLM_surjective M (γ := γ) χ
  let eRng :
      LinearMap.range (ExpSchwartzModulated.periodizeOnIsotypicCLM M (γ := γ) χ).toLinearMap ≃L[ℂ]
        SmoothPeriodicModulated.isotypicSubspace M γ χ :=
    { toFun := fun y ↦ y.1
      invFun := fun y ↦ ⟨y, hsurj y⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  (quotientRangeEquivOfIsOpenMap (ExpSchwartzModulated.periodizeOnIsotypicCLM M (γ := γ) χ)
    (isOpenMap_rangeRestrict_periodizeOnIsotypicCLM M (γ := γ) χ)).trans eRng

omit [SecondCountableTopology G] in
/-- Evaluation of `periodizeOnIsotypicQuotientEquiv` on a quotient coset. -/
@[simp, grind =]
theorem periodizeOnIsotypicQuotientEquiv_mk (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G)
    (ψ : ExpSchwartzModulated.isotypicSubspace M χ) :
    periodizeOnIsotypicQuotientEquiv M (γ := γ) χ
        (Submodule.Quotient.mk
          (p := LinearMap.ker
            (ExpSchwartzModulated.periodizeOnIsotypicCLM M (γ := γ) χ).toLinearMap)
          ψ) =
      ExpSchwartzModulated.periodizeOnIsotypicCLM M (γ := γ) χ ψ := by
  unfold periodizeOnIsotypicQuotientEquiv
  rfl

/-- **Topological linear isomorphism on the quotient of $\mathcal{S}_E(G)$**:
`S_E(G) ⧸ ker(Φ_{γ,χ}) ≃L[ℂ] S_χ(G / γ^ℤ)`. -/
noncomputable def periodizeIsotypicQuotientEquiv [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCA G) {γ : G} [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    (ExpSchwartzModulated M ⧸
        LinearMap.ker (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap) ≃L[ℂ]
      SmoothPeriodicModulated.isotypicSubspace M γ χ :=
  let eRng :
      LinearMap.range (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap ≃L[ℂ]
        SmoothPeriodicModulated.isotypicSubspace M γ χ :=
    { toLinearEquiv := LinearEquiv.ofEq _ _
        (ExpSchwartzModulated.range_periodizeIsotypicCLM_eq M (γ := γ) χ)
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  (quotientRangeEquivOfIsOpenMap (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ)
    (ExpSchwartzModulated.isOpenMap_rangeRestrict_periodizeIsotypicCLM M (γ := γ) χ)).trans eRng

/-- Evaluation of `periodizeIsotypicQuotientEquiv` on a quotient coset. -/
@[simp, grind =]
theorem periodizeIsotypicQuotientEquiv_mk [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) :
    (periodizeIsotypicQuotientEquiv M (γ := γ) χ
        (Submodule.Quotient.mk
          (p := LinearMap.ker (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap)
          φ) : SmoothPeriodicModulated M γ) =
      ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ φ := by
  unfold periodizeIsotypicQuotientEquiv
  rfl

/-! ### 3. Absolute and Strong-Dual Unconditional Schauder Bases on
$\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$ -/

/-- The coordinate functional `a_{χ,m}` restricted to the closed isotypic subspace
$\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$. -/
noncomputable def isotypicFiberCoordCLM (M : ModulatedLCA G) {γ : G}
    [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (m : ℤ) :
    StrongDual ℂ (SmoothPeriodicModulated.isotypicSubspace M γ χ) :=
  (SmoothPeriodic.fourierCoeffCLM (L := |M.logNorm γ|)
    (SmoothPeriodicModulated.signIndex M γ m)).comp
    (SmoothPeriodicModulated.isotypicEquivPeriodic M χ).toContinuousLinearMap

omit [SecondCountableTopology G] in
/-- Evaluation formula for `isotypicFiberCoordCLM` in terms of `SmoothPeriodic.fourierCoeff`. -/
@[grind =]
theorem isotypicFiberCoordCLM_apply (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)]
    (χ : PontryaginDual G) (m : ℤ) (f : SmoothPeriodicModulated.isotypicSubspace M γ χ) :
    isotypicFiberCoordCLM M (γ := γ) χ m f =
      SmoothPeriodic.fourierCoeff |M.logNorm γ| (SmoothPeriodicModulated.signIndex M γ m)
        (SmoothPeriodicModulated.isotypicEquivPeriodic M χ f) := by
  unfold isotypicFiberCoordCLM
  rfl

/-- Agreement of `isotypicFiberCoordCLM` with the ambient
`SmoothPeriodicModulated.fiberFourierCoeffCLM`. -/
theorem isotypicFiberCoordCLM_eq_fiberFourierCoeffCLM [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCA G) {γ : G} [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G)
    (m : ℤ) (f : SmoothPeriodicModulated.isotypicSubspace M γ χ) :
    isotypicFiberCoordCLM M (γ := γ) χ m f =
      SmoothPeriodicModulated.fiberFourierCoeffCLM M χ m f.1 :=
  (SmoothPeriodicModulated.fiberFourierCoeffCLM_of_mem M χ m f.2).symm

omit [SecondCountableTopology G] in
private lemma isotypicEquivPeriodic_symm_fourierMode (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (m : ℤ) :
    (SmoothPeriodicModulated.isotypicEquivPeriodic M χ).symm
        (SmoothPeriodic.fourierMode |M.logNorm γ| (SmoothPeriodicModulated.signIndex M γ m)) =
      SmoothPeriodicModulated.fiberCharElem M hγ.out χ m := by
  apply (SmoothPeriodicModulated.isotypicEquivPeriodic M χ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,
    SmoothPeriodicModulated.isotypicEquivPeriodic_fiberCharElem]

omit [SecondCountableTopology G] in
/-- **Absolute Schauder basis of $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$**:
the character fiber $E_\gamma(\chi|_{G_1}) = \{\xi_{\chi,m} \mid m \in \mathbb{Z}\}$ together
with the Fourier coefficient functionals `isotypicFiberCoordCLM M χ` forms an absolute Schauder
basis of $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$. -/
theorem isotypic_fiberCharElem_isAbsoluteBasis (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsAbsoluteBasis (SmoothPeriodicModulated.fiberCharElem M hγ.out χ)
      (isotypicFiberCoordCLM M (γ := γ) χ) := by
  have hreidx := (SmoothPeriodic.isAbsoluteBasis_fourierMode (L := |M.logNorm γ|)).reindex
    (SmoothPeriodicModulated.signIndexEquiv M γ)
  have htr := hreidx.map_equiv (SmoothPeriodicModulated.isotypicEquivPeriodic M χ).symm
  have hbasis : (fun m : ℤ ↦ (SmoothPeriodicModulated.isotypicEquivPeriodic M χ).symm
        (SmoothPeriodic.fourierMode |M.logNorm γ| (SmoothPeriodicModulated.signIndex M γ m))) =
      SmoothPeriodicModulated.fiberCharElem M hγ.out χ :=
    funext (isotypicEquivPeriodic_symm_fourierMode M χ)
  have hcoord : (fun m : ℤ ↦ ((SmoothPeriodic.fourierCoeffCLM (L := |M.logNorm γ|)
        (SmoothPeriodicModulated.signIndex M γ m)).comp
          (SmoothPeriodicModulated.isotypicEquivPeriodic M χ).symm.symm.toContinuousLinearMap)) =
      isotypicFiberCoordCLM M (γ := γ) χ := by
    funext m
    ext f
    rfl
  simpa only [Function.comp_apply, SmoothPeriodicModulated.signIndexEquiv_apply, hbasis, hcoord]
    using htr

omit [SecondCountableTopology G] in
/-- **Unconditional Schauder basis of the strong dual
$\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})'_\beta$**: the functionals
`isotypicFiberCoordCLM M χ m` form an unconditional Schauder basis of
`StrongDual ℂ (SmoothPeriodicModulated.isotypicSubspace M γ χ)` equipped with the strong
topology. -/
theorem isotypic_fiberFourierCoeff_isUnconditionalBasis_strongDual (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsUnconditionalBasis (isotypicFiberCoordCLM M (γ := γ) χ)
      (fun m ↦ evalStrongDualCLM (𝕜 := ℂ)
        (SmoothPeriodicModulated.fiberCharElem M hγ.out χ m)) := by
  have hreidx := (SmoothPeriodic.isUnconditionalBasis_strongDual_fourierCoeff
    (L := |M.logNorm γ|)).reindex (SmoothPeriodicModulated.signIndexEquiv M γ)
  have htr := hreidx.map_equiv
    (strongDualEquivOfEquiv (SmoothPeriodicModulated.isotypicEquivPeriodic M χ))
  have hbasis : (fun m : ℤ ↦
        strongDualEquivOfEquiv (SmoothPeriodicModulated.isotypicEquivPeriodic M χ)
          (SmoothPeriodic.fourierCoeffCLM (L := |M.logNorm γ|)
            (SmoothPeriodicModulated.signIndex M γ m))) =
      isotypicFiberCoordCLM M (γ := γ) χ := by
    funext m
    ext f
    rfl
  have heval : (fun m : ℤ ↦
        (evalStrongDualCLM (𝕜 := ℂ)
            (SmoothPeriodic.fourierMode |M.logNorm γ|
              (SmoothPeriodicModulated.signIndex M γ m))).comp
          (strongDualEquivOfEquiv
            (SmoothPeriodicModulated.isotypicEquivPeriodic M χ)).symm.toContinuousLinearMap) =
      fun m ↦ evalStrongDualCLM (𝕜 := ℂ) (SmoothPeriodicModulated.fiberCharElem M hγ.out χ m) := by
    funext m
    ext φ
    change φ ((SmoothPeriodicModulated.isotypicEquivPeriodic M χ).symm
        (SmoothPeriodic.fourierMode |M.logNorm γ| (SmoothPeriodicModulated.signIndex M γ m))) =
      φ (SmoothPeriodicModulated.fiberCharElem M hγ.out χ m)
    rw [isotypicEquivPeriodic_symm_fourierMode]
  simpa only [Function.comp_apply, SmoothPeriodicModulated.signIndexEquiv_apply, hbasis, heval]
    using htr

/-! ### 4. Quotient Strong-Dual and Primal Schauder Bases -/

omit [SecondCountableTopology G] in
private lemma fiberCharacter_fiberEquiv_symm (M : ModulatedLCA G) {γ : G}
    (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) :
    M.fiberCharacter γ χ ((M.fiberEquiv hγ χ).symm ξ) = ξ.1 :=
  congr_arg Subtype.val ((M.fiberEquiv hγ χ).apply_symm_apply ξ)

section QuotientBases

variable [MeasurableSpace G] [BorelSpace G]

/-- The **descended character integration functional**
$e'_\xi \in (\mathcal{S}_E(G) / \ker(\Phi_{\gamma,\chi}))'_\beta$ for every
$\xi \in (\gamma^{\mathbb{Z}})^\perp_\chi$, uniquely characterized by
$e'_\xi([\varphi]) = \int_G \varphi(g)\overline{\xi(g)}\,d\mu_G(g)$. -/
noncomputable def quotientCharFunctional (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) :
    StrongDual ℂ (ExpSchwartzModulated M ⧸
      LinearMap.ker (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap) :=
  let m : ℤ := (M.fiberEquiv hγ.out χ).symm ξ
  ((|M.logNorm γ| : ℝ) : ℂ) •
    ((isotypicFiberCoordCLM M (γ := γ) χ m).comp
      (periodizeIsotypicQuotientEquiv M (γ := γ) χ).toContinuousLinearMap)

/-- On every equivalence class `[\varphi]`, `quotientCharFunctional M χ ξ [φ]` evaluates identically
to `ExpSchwartzModulated.charFunctionalCLM M ξ φ = ∫_G φ(g) conj(ξ(g)) dμ_G(g)`. -/
@[simp, grind =]
theorem quotientCharFunctional_mk (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)]
    (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) (φ : ExpSchwartzModulated M) :
    quotientCharFunctional M (γ := γ) χ ξ
        (Submodule.Quotient.mk
          (p := LinearMap.ker (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap)
          φ) =
      ExpSchwartzModulated.charFunctionalCLM M ξ.1 φ := by
  set m : ℤ := (M.fiberEquiv hγ.out χ).symm ξ
  have hξ_eq : M.fiberCharacter γ χ m = ξ.1 := fiberCharacter_fiberEquiv_symm M hγ.out χ ξ
  change ((|M.logNorm γ| : ℝ) : ℂ) *
      isotypicFiberCoordCLM M (γ := γ) χ m
        (periodizeIsotypicQuotientEquiv M (γ := γ) χ
          (Submodule.Quotient.mk
            (p := LinearMap.ker
              (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap)
            φ)) =
    ExpSchwartzModulated.charFunctionalCLM M ξ.1 φ
  rw [isotypicFiberCoordCLM_eq_fiberFourierCoeffCLM, periodizeIsotypicQuotientEquiv_mk,
    ExpSchwartzModulated.periodizeIsotypicCLM_apply,
    ExpSchwartzModulated.periodizeCLM_comp_isotypicProjCLM]
  have hproj : SmoothPeriodicModulated.fiberFourierCoeffCLM M χ m
      (SmoothPeriodicModulated.isotypicProjCLM M χ
        (ExpSchwartzModulated.periodizeCLM M (γ := γ) φ)) =
      SmoothPeriodicModulated.fiberFourierCoeffCLM M χ m
        (ExpSchwartzModulated.periodizeCLM M (γ := γ) φ) := by
    rw [SmoothPeriodicModulated.fiberFourierCoeffCLM_apply,
      SmoothPeriodicModulated.fiberFourierCoeffCLM_apply]
    congr 2
    exact Subtype.ext (SmoothPeriodicModulated.isotypicProjCLM_idempotent M χ _)
  rw [hproj, ← hξ_eq, ExpSchwartzModulated.charFunctionalCLM_fiberCharacter_eq]

/-- Pulling back `quotientCharFunctional M χ ξ` along the quotient projection
`ExpSchwartzModulated M →L[ℂ] ExpSchwartzModulated M ⧸ ker(Φ_{γ,χ})` recovers
`ExpSchwartzModulated.charFunctionalCLM M ξ.1`, proving `charFunctionalCLM M ξ.1` lies in the
annihilator `StrongDual.polarSubmodule ℂ (ker Φ_{γ,χ})`. -/
theorem quotientCharFunctional_comp_mkQ (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) :
    (quotientCharFunctional M (γ := γ) χ ξ).comp
        (quotientMkQCLM
          (LinearMap.ker (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap)) =
      ExpSchwartzModulated.charFunctionalCLM M ξ.1 := by
  ext φ
  exact quotientCharFunctional_mk M (γ := γ) χ ξ φ

/-- Every character integration functional $e'_\xi$ ($\xi \in (\gamma^{\mathbb{Z}})^\perp_\chi$)
belongs to the orthogonal $\ker(\Phi_{\gamma,\chi})^\perp$ in
`StrongDual ℂ (ExpSchwartzModulated M)`. -/
theorem charFunctionalCLM_mem_polarSubmodule_ker (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) :
    ExpSchwartzModulated.charFunctionalCLM M ξ.1 ∈
      StrongDual.polarSubmodule ℂ
        (LinearMap.ker (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap) := by
  rw [← SetLike.mem_coe, ← range_mkQ_precomp_eq_polarSubmodule]
  exact ⟨quotientCharFunctional M (γ := γ) χ ξ, quotientCharFunctional_comp_mkQ M (γ := γ) χ ξ⟩

/-- The unscaled primal basis element in $\mathcal{S}_E(G) / \ker(\Phi_{\gamma,\chi})$ mapping
identically under $\Phi_{\gamma,\chi}$ onto the character element
$\xi \in E_\gamma(\chi|_{G_1}) \subset \mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$. -/
noncomputable def quotientPeriodCharBasis (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) :
    ExpSchwartzModulated M ⧸
      LinearMap.ker (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap :=
  (periodizeIsotypicQuotientEquiv M (γ := γ) χ).symm
    (SmoothPeriodicModulated.fiberCharElem M hγ.out χ ((M.fiberEquiv hγ.out χ).symm ξ))

/-- Characterization of `quotientPeriodCharBasis M χ ξ` as the preimage of
`SmoothPeriodicModulated.fiberCharElem M hγ.out χ ((M.fiberEquiv hγ.out χ).symm ξ)` under
`periodizeIsotypicQuotientEquiv M χ`. -/
theorem quotientPeriodCharBasis_eq_symm (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) :
    quotientPeriodCharBasis M (γ := γ) χ ξ =
      (periodizeIsotypicQuotientEquiv M (γ := γ) χ).symm
        (SmoothPeriodicModulated.fiberCharElem M hγ.out χ ((M.fiberEquiv hγ.out χ).symm ξ)) := by
  unfold quotientPeriodCharBasis
  rfl

/-- Under the induced map `periodizeIsotypicQuotientEquiv`, `quotientPeriodCharBasis M χ ξ` maps
identically to the character function `ξ ∈ S(G / γ^ℤ)`. -/
@[simp, grind =]
theorem periodizeIsotypicQuotientEquiv_quotientPeriodCharBasis (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) (g : G) :
    ((periodizeIsotypicQuotientEquiv M (γ := γ) χ
        (quotientPeriodCharBasis M (γ := γ) χ ξ) : SmoothPeriodicModulated M γ)) g =
      (ξ.1 g : ℂ) := by
  rw [quotientPeriodCharBasis_eq_symm, ContinuousLinearEquiv.apply_symm_apply,
    SmoothPeriodicModulated.coe_fiberCharElem, fiberCharacter_fiberEquiv_symm]

/-- The **biorthogonal dual basis element** in $\mathcal{S}_E(G) / \ker(\Phi_{\gamma,\chi})$
strictly biorthogonal to `quotientCharFunctional M χ ξ` (scaled by $|\log|\gamma|_G|^{-1}$ so that
$e'_\xi(b_\eta) = \delta_{\xi,\eta}$). -/
noncomputable def quotientDualBasisElem (M : ModulatedLCA G) {γ : G}
    [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) :
    ExpSchwartzModulated M ⧸
      LinearMap.ker (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap :=
  ((|M.logNorm γ|⁻¹ : ℝ) : ℂ) • quotientPeriodCharBasis M (γ := γ) χ ξ

/-- Rescaling relation expressing `quotientDualBasisElem M χ ξ` in terms of
`quotientPeriodCharBasis M χ ξ`. -/
theorem quotientDualBasisElem_eq_smul_quotientPeriodCharBasis (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) :
    quotientDualBasisElem M (γ := γ) χ ξ =
      ((|M.logNorm γ|⁻¹ : ℝ) : ℂ) • quotientPeriodCharBasis M (γ := γ) χ ξ := by
  unfold quotientDualBasisElem
  rfl

/-- Image of `quotientDualBasisElem M χ ξ` under the periodization operator: up to the fixed
nonzero period factor $|\log|\gamma|_G|^{-1}$, it maps identically to the character $\xi$. -/
@[simp, grind =]
theorem periodizeIsotypicQuotientEquiv_quotientDualBasisElem (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) (g : G) :
    ((periodizeIsotypicQuotientEquiv M (γ := γ) χ
        (quotientDualBasisElem M (γ := γ) χ ξ) : SmoothPeriodicModulated M γ)) g =
      ((|M.logNorm γ|⁻¹ : ℝ) : ℂ) * (ξ.1 g : ℂ) := by
  rw [quotientDualBasisElem_eq_smul_quotientPeriodCharBasis, map_smul, SetLike.val_smul,
    SmoothPeriodicModulated.coe_smul]
  exact congr_arg (((|M.logNorm γ|⁻¹ : ℝ) : ℂ) * ·)
    (periodizeIsotypicQuotientEquiv_quotientPeriodCharBasis M (γ := γ) χ ξ g)

/-- **Biorthogonality** of `quotientDualBasisElem` and `quotientCharFunctional`. -/
theorem isBiorthogonal_quotientDualBasisElem (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsBiorthogonal (quotientDualBasisElem M (γ := γ) χ)
      (quotientCharFunctional M (γ := γ) χ) := by
  have hL_pos : 0 < |M.logNorm γ| := abs_pos.mpr hγ.out
  have hL_ne : ((|M.logNorm γ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  have hbio := (isotypic_fiberCharElem_isAbsoluteBasis M (γ := γ) χ).biorthogonal
  refine ⟨fun ξ ↦ ?_, fun ξ η hξη ↦ ?_⟩
  · simp only [quotientCharFunctional, quotientDualBasisElem, quotientPeriodCharBasis,
      smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [hbio.apply_self ((M.fiberEquiv hγ.out χ).symm ξ), mul_one, Complex.ofReal_inv,
      inv_mul_cancel₀ hL_ne]
  · simp only [quotientCharFunctional, quotientDualBasisElem, quotientPeriodCharBasis,
      smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    have hne : (M.fiberEquiv hγ.out χ).symm ξ ≠ (M.fiberEquiv hγ.out χ).symm η :=
      (M.fiberEquiv hγ.out χ).symm.injective.ne hξη
    rw [hbio.apply_of_ne hne, mul_zero, mul_zero]

private lemma inv_mul_cancel_mul_complex {L : ℂ} (hL : L ≠ 0) (a b : ℂ) :
    (L⁻¹ * a) * (L * b) = a * b := by
  calc
    (L⁻¹ * a) * (L * b) = (L⁻¹ * L) * (a * b) := by ring
    _ = a * b := by rw [inv_mul_cancel₀ hL, one_mul]

private lemma mul_cancel_inv_complex {L : ℂ} (hL : L ≠ 0) (a : ℂ) :
    (L * a) * L⁻¹ = a := by
  calc
    (L * a) * L⁻¹ = (L * L⁻¹) * a := by ring
    _ = a := by rw [mul_inv_cancel₀ hL, one_mul]

private lemma mul_cancel_inv_real {L : ℝ} (hL : L ≠ 0) (a b : ℝ) :
    (L * a) * (L⁻¹ * b) = a * b := by
  calc
    (L * a) * (L⁻¹ * b) = (L * L⁻¹) * (a * b) := by ring
    _ = a * b := by rw [mul_inv_cancel₀ hL, one_mul]

/-- **Unconditional Schauder basis of the strong dual
$(\mathcal{S}_E(G) / \ker(\Phi_{\gamma,\chi}))'_\beta$** indexed by
$(\gamma^{\mathbb{Z}})^\perp_\chi$: the character integration functionals
`quotientCharFunctional M χ ξ` form an unconditional Schauder basis of the strong dual, with
biorthogonal dual functionals `evalStrongDualCLM (quotientDualBasisElem M χ ξ)`. -/
theorem isUnconditionalBasis_strongDual_quotientCharFunctional (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsUnconditionalBasis (quotientCharFunctional M (γ := γ) χ)
      (fun ξ ↦ evalStrongDualCLM (𝕜 := ℂ) (quotientDualBasisElem M (γ := γ) χ ξ)) := by
  -- Step 1: Transport the strong-dual unconditional basis from `S_χ(G / γ^ℤ)'_β`.
  have hL_ne : ((|M.logNorm γ| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_pos.mpr hγ.out).ne'
  have hbase := (isotypic_fiberFourierCoeff_isUnconditionalBasis_strongDual M (γ := γ) χ).reindex
    (M.fiberEquiv hγ.out χ).symm
  have htr := hbase.map_equiv (strongDualEquivOfEquiv (periodizeIsotypicQuotientEquiv M (γ := γ) χ))
  -- Step 2: Pair the biorthogonality check with cancellation of `|log|γ|_G|^±1` in partial sums.
  refine ⟨⟨fun ξ ↦ (isBiorthogonal_quotientDualBasisElem M (γ := γ) χ).apply_self ξ,
    fun ξ η hξη ↦ (isBiorthogonal_quotientDualBasisElem M (γ := γ) χ).apply_of_ne (Ne.symm hξη)⟩,
    fun φ ↦ ?_⟩
  have hterm : (fun ξ : M.annihilatorFiber γ χ ↦
        evalStrongDualCLM (𝕜 := ℂ) (quotientDualBasisElem M (γ := γ) χ ξ) φ •
          quotientCharFunctional M (γ := γ) χ ξ) =
      fun ξ : M.annihilatorFiber γ χ ↦
        ((evalStrongDualCLM (𝕜 := ℂ)
            (SmoothPeriodicModulated.fiberCharElem M hγ.out χ
              ((M.fiberEquiv hγ.out χ).symm ξ))).comp
          (strongDualEquivOfEquiv
            (periodizeIsotypicQuotientEquiv M (γ := γ) χ)).symm.toContinuousLinearMap) φ •
          (strongDualEquivOfEquiv (periodizeIsotypicQuotientEquiv M (γ := γ) χ)
            (isotypicFiberCoordCLM M (γ := γ) χ ((M.fiberEquiv hγ.out χ).symm ξ))) := by
    ext ξ q
    simp only [quotientCharFunctional, quotientDualBasisElem, quotientPeriodCharBasis,
      evalStrongDualCLM_apply, smul_apply, ContinuousLinearMap.comp_apply,
      strongDualEquivOfEquiv_apply, strongDualEquivOfEquiv_symm_apply, map_smul, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, Complex.ofReal_inv]
    exact inv_mul_cancel_mul_complex hL_ne _ _
  rw [hterm]
  exact htr.hasSum_expansion φ

/-- **Absolute Schauder basis of the quotient $\mathcal{S}_E(G) / \ker(\Phi_{\gamma,\chi})$**:
the biorthogonal primal basis `(quotientDualBasisElem M χ ξ)` (dual to `quotientCharFunctional`)
forms an absolute Schauder basis of $\mathcal{S}_E(G) / \ker(\Phi_{\gamma,\chi})$. -/
theorem isAbsoluteBasis_quotientDualBasisElem (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsAbsoluteBasis (quotientDualBasisElem M (γ := γ) χ)
      (quotientCharFunctional M (γ := γ) χ) := by
  -- Step 1: Transport the absolute Schauder basis from `S_χ(G / γ^ℤ)`.
  have hL_pos : 0 < |M.logNorm γ| := abs_pos.mpr hγ.out
  have hL_ne : ((|M.logNorm γ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  have hbase := (isotypic_fiberCharElem_isAbsoluteBasis M (γ := γ) χ).reindex
    (M.fiberEquiv hγ.out χ).symm
  have htr := hbase.map_equiv (periodizeIsotypicQuotientEquiv M (γ := γ) χ).symm
  -- Step 2: Match expansion terms and seminorm-weighted terms via `|log|γ|_G|^±1` cancellation.
  have hterm_smul : ∀ (q : ExpSchwartzModulated M ⧸
      LinearMap.ker (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap)
      (ξ : M.annihilatorFiber γ χ),
      quotientCharFunctional M (γ := γ) χ ξ q • quotientDualBasisElem M (γ := γ) χ ξ =
        ((isotypicFiberCoordCLM M (γ := γ) χ ((M.fiberEquiv hγ.out χ).symm ξ)).comp
          (periodizeIsotypicQuotientEquiv M (γ := γ) χ).symm.symm.toContinuousLinearMap) q •
        (periodizeIsotypicQuotientEquiv M (γ := γ) χ).symm
          (SmoothPeriodicModulated.fiberCharElem M hγ.out χ ((M.fiberEquiv hγ.out χ).symm ξ)) := by
    intro q ξ
    simp only [quotientCharFunctional, quotientDualBasisElem, quotientPeriodCharBasis,
      smul_apply, ContinuousLinearMap.comp_apply, smul_smul,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_symm, Complex.ofReal_inv]
    congr 1
    exact mul_cancel_inv_complex hL_ne _
  have hnorm_term : ∀ (p : Seminorm ℂ (ExpSchwartzModulated M ⧸
      LinearMap.ker (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap))
      (q : ExpSchwartzModulated M ⧸
      LinearMap.ker (ExpSchwartzModulated.periodizeIsotypicCLM M (γ := γ) χ).toLinearMap)
      (ξ : M.annihilatorFiber γ χ),
      ‖quotientCharFunctional M (γ := γ) χ ξ q‖ * p (quotientDualBasisElem M (γ := γ) χ ξ) =
        ‖((isotypicFiberCoordCLM M (γ := γ) χ ((M.fiberEquiv hγ.out χ).symm ξ)).comp
          (periodizeIsotypicQuotientEquiv M (γ := γ) χ).symm.symm.toContinuousLinearMap) q‖ *
        p ((periodizeIsotypicQuotientEquiv M (γ := γ) χ).symm
          (SmoothPeriodicModulated.fiberCharElem M hγ.out χ ((M.fiberEquiv hγ.out χ).symm ξ))) := by
    intro p q ξ
    simp only [quotientCharFunctional, quotientDualBasisElem, quotientPeriodCharBasis,
      smul_apply, ContinuousLinearMap.comp_apply, map_smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, abs_inv,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_symm, smul_eq_mul]
    exact mul_cancel_inv_real hL_pos.ne' _ _
  -- Step 3: Assemble the transported `IsAbsoluteBasis` structure.
  refine
    { biorthogonal := isBiorthogonal_quotientDualBasisElem M (γ := γ) χ
      hasSum_expansion := fun q ↦ by
        simp_rw [hterm_smul q]
        exact htr.hasSum_expansion q
      summable_seminorm := fun p hp q ↦ by
        simp_rw [hnorm_term p q]
        exact htr.summable_seminorm p hp q
      exists_seminorm_bound := fun p hp ↦ by
        obtain ⟨r, hr, hle⟩ := htr.exists_seminorm_bound p hp
        refine ⟨r, hr, fun q ↦ ?_⟩
        simp_rw [hnorm_term p q]
        exact hle q }

/-- **Unconditional strong-dual Schauder basis under any enumeration**:
for ANY enumeration $\sigma : \mathbb{N} \simeq (\gamma^{\mathbb{Z}})^\perp_\chi$, the sequence of
character integration functionals $(e'_{\sigma(n)})_{n \in \mathbb{N}}$ is an unconditional
Schauder basis of the strong dual $(\mathcal{S}_E(G) / \ker(\Phi_{\gamma,\chi}))'_\beta$. -/
theorem isUnconditionalBasis_strongDual_quotientCharFunctional_enum (M : ModulatedLCA G) {γ : G}
    [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G)
    (σ : ℕ ≃ M.annihilatorFiber γ χ) :
    IsUnconditionalBasis (quotientCharFunctional M (γ := γ) χ ∘ σ)
      (fun n ↦ evalStrongDualCLM (𝕜 := ℂ) (quotientDualBasisElem M (γ := γ) χ (σ n))) :=
  (isUnconditionalBasis_strongDual_quotientCharFunctional M (γ := γ) χ).reindex σ

/-- **Absolute primal quotient Schauder basis under any enumeration**:
for ANY enumeration $\sigma : \mathbb{N} \simeq (\gamma^{\mathbb{Z}})^\perp_\chi$, the dual basis
`(quotientDualBasisElem M χ (σ n))` is an absolute Schauder basis of
$\mathcal{S}_E(G) / \ker(\Phi_{\gamma,\chi})$. -/
theorem isAbsoluteBasis_quotientDualBasisElem_enum (M : ModulatedLCA G) {γ : G}
    [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G)
    (σ : ℕ ≃ M.annihilatorFiber γ χ) :
    IsAbsoluteBasis (quotientDualBasisElem M (γ := γ) χ ∘ σ)
      (quotientCharFunctional M (γ := γ) χ ∘ σ) :=
  (isAbsoluteBasis_quotientDualBasisElem M (γ := γ) χ).reindex σ

/-- **Topological freeness** of the character integration functionals
`quotientCharFunctional M χ` in the strong dual
$(\mathcal{S}_E(G) / \ker(\Phi_{\gamma,\chi}))'_\beta$. -/
theorem isTopologicallyFree_quotientCharFunctional (M : ModulatedLCA G) {γ : G}
    [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsTopologicallyFree ℂ (quotientCharFunctional M (γ := γ) χ) :=
  isTopologicallyFree_of_biorthogonal
    (isUnconditionalBasis_strongDual_quotientCharFunctional M (γ := γ) χ).biorthogonal

/-- **Bijective correspondence between the primal basis and $E_\gamma(\chi|_{G_1})$**:
under the induced topological isomorphism `periodizeIsotypicQuotientEquiv`, the image of
`quotientPeriodCharBasis M χ` is precisely the character set
`{f ∈ S_χ(G/γ^ℤ) | ∃ ξ ∈ (γ^ℤ)^⊥_χ, ∀ g, f g = ξ g}`. -/
theorem range_periodize_quotientPeriodCharBasis (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    Set.range (fun ξ : M.annihilatorFiber γ χ ↦
        (periodizeIsotypicQuotientEquiv M (γ := γ) χ
          (quotientPeriodCharBasis M (γ := γ) χ ξ) : SmoothPeriodicModulated M γ)) =
      Set.range (fun ξ : M.annihilatorFiber γ χ ↦
        SmoothPeriodicModulated.ofAnnihilatorChar M ξ.1 ξ.2.1) := by
  have hpt : ∀ ξ : M.annihilatorFiber γ χ,
      (periodizeIsotypicQuotientEquiv M (γ := γ) χ
          (quotientPeriodCharBasis M (γ := γ) χ ξ) : SmoothPeriodicModulated M γ) =
        SmoothPeriodicModulated.ofAnnihilatorChar M ξ.1 ξ.2.1 := fun ξ ↦ by
    refine DFunLike.ext _ _ fun g ↦ ?_
    rw [periodizeIsotypicQuotientEquiv_quotientPeriodCharBasis,
      SmoothPeriodicModulated.ofAnnihilatorChar_apply]
  ext f
  simp only [Set.mem_range]
  exact ⟨fun ⟨ξ, h⟩ ↦ ⟨ξ, (hpt ξ).symm.trans h⟩, fun ⟨ξ, h⟩ ↦ ⟨ξ, (hpt ξ).trans h⟩⟩

end QuotientBases

/-- **Countability of $(\gamma^{\mathbb{Z}})^\perp_\chi$**: explicit bijection
`ℕ ≃ M.annihilatorFiber γ χ`. -/
noncomputable def annihilatorFiberEnum (M : ModulatedLCA G) {γ : G}
    (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G) :
    ℕ ≃ M.annihilatorFiber γ χ :=
  Equiv.intEquivNat.symm.trans (M.fiberEquiv hγ χ)

omit [SecondCountableTopology G] in
/-- Evaluation formula for `annihilatorFiberEnum` via `M.fiberEquiv`. -/
@[simp, grind =]
theorem annihilatorFiberEnum_apply (M : ModulatedLCA G) {γ : G}
    (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G) (n : ℕ) :
    annihilatorFiberEnum M hγ χ n = M.fiberEquiv hγ χ (Equiv.intEquivNat.symm n) := by
  unfold annihilatorFiberEnum
  rfl

omit [SecondCountableTopology G] in
/-- Inverse evaluation formula for `annihilatorFiberEnum` via `Equiv.intEquivNat`. -/
@[simp, grind =]
theorem annihilatorFiberEnum_symm_apply (M : ModulatedLCA G) {γ : G}
    (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G) (ξ : M.annihilatorFiber γ χ) :
    (annihilatorFiberEnum M hγ χ).symm ξ = Equiv.intEquivNat ((M.fiberEquiv hγ χ).symm ξ) := by
  unfold annihilatorFiberEnum
  rfl

end MainTheorems

/-! ### 5. Canonical Modulated Group on $G = \mathbb{T} \times \mathbb{R}_{>0}$ -/

section CirclePosReal

/-- Non-degenerate $\mathbb{R}_{>0}$-modulated LCA group on $G = \mathbb{T} \times \mathbb{R}_{>0}$
(`Circle × ℝ≥0ˣ`) with nontrivial compact norm-one kernel $G_1 = \mathbb{T} \times \{1\}$. -/
@[expose] noncomputable def modulatedCirclePosReal : ModulatedLCA (Circle × ℝ≥0ˣ) :=
  ModulatedLCA.ofCompactProd Circle

/-- The module homomorphism of `modulatedCirclePosReal` is second-coordinate projection. -/
@[simp, grind =]
theorem modulatedCirclePosReal_norm (p : Circle × ℝ≥0ˣ) :
    modulatedCirclePosReal.norm p = p.2 := rfl

/-- The homomorphic section of `modulatedCirclePosReal` sends `t` to `(1, t)`. -/
@[simp, grind =]
theorem modulatedCirclePosReal_sectionHom_apply (t : ℝ≥0ˣ) :
    modulatedCirclePosReal.sectionHom t = (1, t) := rfl

/-- The logarithmic module of `modulatedCirclePosReal` at `(z, t)` equals `Real.log (t : ℝ)`. -/
@[simp, grind =]
theorem modulatedCirclePosReal_logNorm (p : Circle × ℝ≥0ˣ) :
    modulatedCirclePosReal.logNorm p = Real.log (p.2 : ℝ) := rfl

private def circleFstChar : PontryaginDual (Circle × ℝ≥0ˣ) where
  toFun p := p.1
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_fst

private noncomputable def circlePosRealGen : Circle × ℝ≥0ˣ :=
  (-1, Units.mk0 (2 : ℝ≥0) (by norm_num))

private theorem logNorm_circlePosRealGen_ne_zero :
    modulatedCirclePosReal.logNorm circlePosRealGen ≠ 0 := by
  change Real.log (2 : ℝ) ≠ 0
  exact ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))

-- Joint intended-domain non-vacuity sanity check on `G = Circle × ℝ≥0ˣ` with compact kernel
-- `G₁ ≃ Circle`, character `χ(z, t) = z`, and generator `γ = (-1, 2)`.
example :
    let mBorel : MeasurableSpace (Circle × ℝ≥0ˣ) := borel (Circle × ℝ≥0ˣ)
    let _ : @BorelSpace (Circle × ℝ≥0ˣ) _ mBorel := ⟨rfl⟩
    let _ : Fact (modulatedCirclePosReal.logNorm circlePosRealGen ≠ 0) :=
      ⟨logNorm_circlePosRealGen_ne_zero⟩
    let σ := annihilatorFiberEnum modulatedCirclePosReal logNorm_circlePosRealGen_ne_zero
      circleFstChar
    (Function.Surjective
        (ExpSchwartzModulated.periodizeCLM modulatedCirclePosReal (γ := circlePosRealGen)) ∧
      IsOpenMap
        (ExpSchwartzModulated.periodizeCLM modulatedCirclePosReal (γ := circlePosRealGen))) ∧
    IsUnconditionalBasis
      (quotientCharFunctional modulatedCirclePosReal (γ := circlePosRealGen) circleFstChar ∘ σ)
      (fun n ↦ evalStrongDualCLM (𝕜 := ℂ)
        (quotientDualBasisElem modulatedCirclePosReal (γ := circlePosRealGen) circleFstChar
          (σ n))) ∧
    IsAbsoluteBasis
      (quotientDualBasisElem modulatedCirclePosReal (γ := circlePosRealGen) circleFstChar ∘ σ)
      (quotientCharFunctional modulatedCirclePosReal (γ := circlePosRealGen) circleFstChar ∘ σ) ∧
    IsTopologicallyFree ℂ
      (quotientCharFunctional modulatedCirclePosReal (γ := circlePosRealGen) circleFstChar) ∧
    ((circleFstChar circlePosRealGen : ℂ) = -1) := by
  let mBorel : MeasurableSpace (Circle × ℝ≥0ˣ) := borel (Circle × ℝ≥0ˣ)
  let _ : @BorelSpace (Circle × ℝ≥0ˣ) _ mBorel := ⟨rfl⟩
  let _ : Fact (modulatedCirclePosReal.logNorm circlePosRealGen ≠ 0) :=
    ⟨logNorm_circlePosRealGen_ne_zero⟩
  refine ⟨periodize_surjective_and_isOpenMap modulatedCirclePosReal,
    isUnconditionalBasis_strongDual_quotientCharFunctional_enum modulatedCirclePosReal
      circleFstChar _,
    isAbsoluteBasis_quotientDualBasisElem_enum modulatedCirclePosReal circleFstChar _,
    isTopologicallyFree_quotientCharFunctional modulatedCirclePosReal circleFstChar,
    ?_⟩
  rfl

end CirclePosReal

end PaperLib.PeriodicSchauder.Monogenic
