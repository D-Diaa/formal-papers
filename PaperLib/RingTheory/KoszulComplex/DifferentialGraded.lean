module

public import PaperLib.RingTheory.KoszulComplex.ExternalProduct
public import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange

import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.Homotopy
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange

/-!
# Koszul Differential Graded Algebras with Algebra Coefficients and Exterior Quotients

This module builds on `PaperLib.RingTheory.KoszulComplex.ExternalProduct`,
`PaperLib.Algebra.KoszulTateResolutions.KoszulAlgebra`, and
`PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex` to develop the cohomology algebra of
the base-changed Koszul differential graded algebra `(isDGAlgebra_koszul φ).baseChange A` over a
commutative ring `R` (Weibel, *An Introduction to Homological Algebra*, Exercise 4.5.2;
Matsumura, *Commutative Ring Theory*, §16; Bruns–Herzog, *Cohen–Macaulay Rings*, §1.6):

1. **Algebra-coefficient Koszul cohomology**: for any commutative `R`-algebra `A`, the cohomology
   `A`-algebra of `(isDGAlgebra_koszul φ).baseChange A` is strictly graded-commutative and
   nonpositively graded, and `koszulBaseChangeCohomologyNegNatEquiv` identifies degree `-n` with
   `(koszulModuleComplex φ A).homology n` via the swap map `a ⊗ ω ↦ ω ⊗ a`, intertwining
   multiplication with `koszulHomologyExtProd` and `LinearMap.mul' R A`.
2. **Exterior-algebra identification modulo `I ⊇ range φ`**: when `LinearMap.range φ ≤ I`, the
   differential `(koszulDGDifferential φ).baseChange (R ⧸ I)` vanishes, giving graded
   `(R ⧸ I)`-algebra isomorphisms `koszulBaseChangeCohomologyQuotientEquiv` and
   `koszulSeqCohomologyQuotientEquiv`, plus degreewise `koszulSeqHomologyQuotientEquiv`, with
   explicit forward and inverse evaluation formulas on cycles and exterior generators.
3. **Concrete examples**: characteristic-`2` odd-square-zero nontriviality on
   `H^{-1}(![2]; ℤ ⧸ (2))`, rank-`2` strict anticommutativity on `H^*(![3, 3]; ℤ ⧸ (3))`, and
   unit-element vanishing on `H_*(![1]; ℤ)`.

## Main declarations

- `KoszulComplex.isStrictlyGradedCommutative_koszul_baseChange`,
  `KoszulComplex.isStrictlyGradedCommutative_koszul_baseChange_cohomology`,
  `KoszulComplex.isNonpositivelyGraded_koszul_baseChange_cohomology`,
  `KoszulComplex.koszulBaseChangeGradingNegNatEquiv`,
  `KoszulComplex.koszulBaseChangeCohomologyNegNatEquiv`,
  `KoszulComplex.coe_koszulBaseChangeCohomologyNegNatEquiv_symm_homologyπ`,
  `KoszulComplex.koszulBaseChangeCohomologyNegNatEquiv_mk_of_iCycles_eq`,
  `KoszulComplex.koszulBaseChangeCohomologyNegNatEquiv_mul`.
- `IsDGAlgebra.algEquivCohomologyOfEqZero`, `IsDGAlgebra.algEquivCohomologyOfEqZero_symm_mk`,
  `KoszulComplex.koszulDGDifferential_baseChange_quotient_eq_zero`,
  `KoszulComplex.map_exteriorAlgebra_baseChangeEquiv_exteriorPower`,
  `KoszulComplex.exteriorAlgebraMapEquiv`,
  `KoszulComplex.koszulBaseChangeCohomologyQuotientEquiv`,
  `KoszulComplex.koszulSeqCohomologyQuotientEquiv`,
  `KoszulComplex.koszulSeqCohomologyQuotientEquiv_symm_ι_mem`,
  `KoszulComplex.koszulSeqHomologyQuotientEquiv`.
- `KoszulComplex.exists_nontrivial_koszul_cohomology_char_two_sq_zero`,
  `KoszulComplex.exists_koszul_cohomology_strictly_anticommutative_mod_three`,
  `KoszulComplex.subsingleton_koszul_homology_int_one`.
-/

public section

noncomputable section

universe u v w

open CategoryTheory Limits
open scoped DirectSum TensorProduct

namespace KoszulComplex

open TauCeti PaperLib
open PaperLib.KoszulTate

section AlgebraCoefficients

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  (A : Type w) [CommRing A] [Algebra R A]

private def koszulXIso' (φ : Module.Dual R M) (N : Type w) [AddCommGroup N] [Module R N] (n : ℕ) :
    (koszulModuleComplex φ N).X n ≅ ModuleCat.of R (⋀[R]^n M ⊗[R] N) :=
  eqToIso (koszulModuleComplex_X φ N n)

private def koszulICycles' (φ : Module.Dual R M) {N : Type w} [AddCommGroup N] [Module R N]
    (n : ℕ) : (koszulModuleComplex φ N).cycles n →ₗ[R] (⋀[R]^n M ⊗[R] N) :=
  ((koszulModuleComplex φ N).iCycles n ≫ (koszulXIso' φ N n).hom).hom

private theorem cycles_ext_of_koszulICycles' (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ)
    {z₁ z₂ : (koszulModuleComplex φ N).cycles n}
    (h : koszulICycles' φ n z₁ = koszulICycles' φ n z₂) : z₁ = z₂ := by
  have hi : Function.Injective ((koszulModuleComplex φ N).iCycles n).hom :=
    (ModuleCat.mono_iff_injective ((koszulModuleComplex φ N).iCycles n)).mp inferInstance
  have hx : Function.Injective (koszulXIso' φ N n).hom.hom :=
    (ModuleCat.mono_iff_injective (koszulXIso' φ N n).hom).mp inferInstance
  exact hi (hx h)

private theorem homologyπ_surjective' (φ : Module.Dual R M)
    {N : Type w} [AddCommGroup N] [Module R N] (n : ℕ) :
    Function.Surjective ((koszulModuleComplex φ N).homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective ((koszulModuleComplex φ N).homologyπ n)).mp inferInstance

private theorem homologyMap_homologyπ_mapRight' (φ : Module.Dual R M)
    {N N' : Type w} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') (n : ℕ) (z : (koszulModuleComplex φ N).cycles n) :
    (HomologicalComplex.homologyMap (koszulModuleComplex.mapRight φ f) n).hom
        (((koszulModuleComplex φ N).homologyπ n).hom z) =
      ((koszulModuleComplex φ N').homologyπ n).hom
        ((HomologicalComplex.cyclesMap (koszulModuleComplex.mapRight φ f) n).hom z) := by
  have h := congrArg (fun g ↦ g.hom z)
    (HomologicalComplex.homologyπ_naturality (koszulModuleComplex.mapRight φ f) n)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h
  exact h

private theorem koszulICycles'_cyclesMap_mapRight (φ : Module.Dual R M)
    {N N' : Type w} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') (n : ℕ) (z : (koszulModuleComplex φ N).cycles n) :
    koszulICycles' φ n
        ((HomologicalComplex.cyclesMap (koszulModuleComplex.mapRight φ f) n).hom z) =
      LinearMap.lTensor (⋀[R]^n M) f (koszulICycles' φ n z) := by
  have h := congrArg (fun g ↦ (g ≫ (koszulXIso' φ N' n).hom).hom z)
    (HomologicalComplex.cyclesMap_i (koszulModuleComplex.mapRight φ f) n)
  rw [Category.assoc, Category.assoc, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply] at h
  refine h.trans ?_
  have hf : ((koszulModuleComplex.mapRight φ f).f n ≫ (koszulXIso' φ N' n).hom).hom
      (((koszulModuleComplex φ N).iCycles n).hom z) =
      LinearMap.lTensor (⋀[R]^n M) f (koszulICycles' φ n z) := by
    rw [koszulModuleComplex.mapRight_f]
    rfl
  exact hf

variable (R M) in
/-- The base-changed Koszul grading `p ↦ (koszulGrading R M p).baseChange A` on
`A ⊗[R] ExteriorAlgebra R M` is strictly graded-commutative. -/
theorem isStrictlyGradedCommutative_koszul_baseChange :
    IsStrictlyGradedCommutative (fun p ↦ (koszulGrading R M p).baseChange A) :=
  (isStrictlyGradedCommutative_koszulGrading R M).baseChange A

/-- **Koszul cohomology algebra with commutative-algebra coefficients**: for every commutative
`R`-algebra `A`, the cohomology `A`-algebra of `(isDGAlgebra_koszul φ).baseChange A` is strictly
graded-commutative. -/
theorem isStrictlyGradedCommutative_koszul_baseChange_cohomology (φ : Module.Dual R M) :
    IsStrictlyGradedCommutative ((isDGAlgebra_koszul φ).baseChange A).cohomologyGrading :=
  (isDGAlgebra_koszul φ).isStrictlyGradedCommutative_cohomologyGrading_baseChange A
    (isStrictlyGradedCommutative_koszulGrading R M)

/-- The cohomology `A`-algebra of `(isDGAlgebra_koszul φ).baseChange A` is nonpositively graded. -/
theorem isNonpositivelyGraded_koszul_baseChange_cohomology (φ : Module.Dual R M) :
    IsNonpositivelyGraded ((isDGAlgebra_koszul φ).baseChange A).cohomologyGrading :=
  ((isDGAlgebra_koszul φ).baseChange A).isNonpositivelyGraded_cohomologyGrading
    ((isNonpositivelyGraded_koszulGrading R M).baseChange A)

variable (R M) in
/-- Canonical `R`-linear isomorphism between the degree-`-n` piece of `A ⊗[R] ExteriorAlgebra R M`
and the `n`-th chain module `⋀[R]^n M ⊗[R] A` of `koszulModuleComplex φ A`. -/
def koszulBaseChangeGradingNegNatEquiv (n : ℕ) :
    ((koszulGrading R M (-(n : ℤ))).baseChange A) ≃ₗ[R] (⋀[R]^n M ⊗[R] A) :=
  ((LinearEquiv.ofBijective ((koszulGrading R M (-(n : ℤ))).toBaseChange A)
      (DirectSum.toBaseChange_bijective (koszulGrading R M) (-(n : ℤ)))).restrictScalars R).symm
    ≪≫ₗ TensorProduct.comm R A (koszulGrading R M (-(n : ℤ)))
    ≪≫ₗ (koszulGradingNegNatEquiv R M n).rTensor A

/-- On pure tensors `ω ⊗ₜ a`, the inverse of `koszulBaseChangeGradingNegNatEquiv` is `a ⊗ₜ ω`. -/
@[simp, grind =]
theorem coe_koszulBaseChangeGradingNegNatEquiv_symm_tmul (n : ℕ) (ω : ⋀[R]^n M) (a : A) :
    ((koszulBaseChangeGradingNegNatEquiv R M A n).symm (ω ⊗ₜ[R] a) :
        A ⊗[R] _root_.ExteriorAlgebra R M) = a ⊗ₜ[R] (ω : _root_.ExteriorAlgebra R M) := by
  change ((koszulGrading R M (-(n : ℤ))).toBaseChange A
      (a ⊗ₜ[R] (koszulGradingNegNatEquiv R M n).symm ω) : A ⊗[R] _root_.ExteriorAlgebra R M) = _
  rw [Submodule.coe_toBaseChange_tmul, coe_koszulGradingNegNatEquiv_symm_apply]

/-- On pure tensors `a ⊗ₜ ω`, `koszulBaseChangeGradingNegNatEquiv` swaps to `ω ⊗ₜ a`. -/
@[simp, grind =]
theorem koszulBaseChangeGradingNegNatEquiv_tmul (n : ℕ) (a : A) (ω : ⋀[R]^n M) :
    koszulBaseChangeGradingNegNatEquiv R M A n
        ⟨a ⊗ₜ[R] (ω : _root_.ExteriorAlgebra R M),
          Submodule.tmul_mem_baseChange_of_mem a
            ((koszulGrading_neg_natCast (R := R) (M := M) n).symm ▸ ω.2)⟩ =
      ω ⊗ₜ[R] a := by
  apply (koszulBaseChangeGradingNegNatEquiv R M A n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext (coe_koszulBaseChangeGradingNegNatEquiv_symm_tmul A n ω a).symm

private theorem comm_koszulChainEmbed_eq_symm_val (n : ℕ) (z : ⋀[R]^n M ⊗[R] A) :
    TensorProduct.comm R (_root_.ExteriorAlgebra R M) A (koszulChainEmbed R M A n z) =
      ((koszulBaseChangeGradingNegNatEquiv R M A n).symm z).1 := by
  induction z using TensorProduct.inductionOn with
  | tmul ω a =>
    rw [coe_koszulBaseChangeGradingNegNatEquiv_symm_tmul, koszulChainEmbed_tmul,
      TensorProduct.comm_tmul]
  | add z₁ z₂ ih₁ ih₂ => simp only [map_add, Submodule.coe_add, ih₁, ih₂]

private theorem comm_koszulChainEmbed_eq_val (n : ℕ)
    (u : ((koszulGrading R M (-(n : ℤ))).baseChange A)) :
    TensorProduct.comm R (_root_.ExteriorAlgebra R M) A
        (koszulChainEmbed R M A n (koszulBaseChangeGradingNegNatEquiv R M A n u)) = u.1 := by
  simpa only [LinearEquiv.symm_apply_apply] using
    comm_koszulChainEmbed_eq_symm_val A n (koszulBaseChangeGradingNegNatEquiv R M A n u)

private theorem comm_rTensor_koszulDGDifferential (φ : Module.Dual R M)
    (x : _root_.ExteriorAlgebra R M ⊗[R] A) :
    TensorProduct.comm R (_root_.ExteriorAlgebra R M) A
        (LinearMap.rTensor A (koszulDGDifferential φ) x) =
      (koszulDGDifferential φ).baseChange A
        (TensorProduct.comm R (_root_.ExteriorAlgebra R M) A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul y a => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private theorem koszulBaseChangeGradingNegNatEquiv_differential (φ : Module.Dual R M) (n : ℕ)
    (u : ((koszulGrading R M (-((n + 1 : ℕ) : ℤ))).baseChange A)) :
    koszulBaseChangeGradingNegNatEquiv R M A n
        ⟨(koszulDGDifferential φ).baseChange A u.1,
          (show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring) ▸
            ((isDGAlgebra_koszul φ).baseChange A).map_mem u.2⟩ =
      koszulModuleDifferential φ A n (koszulBaseChangeGradingNegNatEquiv R M A (n + 1) u) := by
  apply (koszulBaseChangeGradingNegNatEquiv R M A n).symm.injective
  rw [LinearEquiv.symm_apply_apply]; apply Subtype.ext
  have hval : ∀ z : ⋀[R]^(n + 1) M ⊗[R] A,
      (koszulDGDifferential φ).baseChange A
          ((koszulBaseChangeGradingNegNatEquiv R M A (n + 1)).symm z).1 =
        ((koszulBaseChangeGradingNegNatEquiv R M A n).symm
          (koszulModuleDifferential φ A n z)).1 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul ω a =>
      rw [koszulModuleDifferential_tmul, coe_koszulBaseChangeGradingNegNatEquiv_symm_tmul,
        coe_koszulBaseChangeGradingNegNatEquiv_symm_tmul, LinearMap.baseChange_tmul,
        coe_koszulDifferential_apply, koszulDGDifferential_def]
    | add _ _ ih₁ ih₂ => simp only [map_add, Submodule.coe_add, ih₁, ih₂]
  simpa only [LinearEquiv.symm_apply_apply] using
    hval (koszulBaseChangeGradingNegNatEquiv R M A (n + 1) u)

/-- Under the inverse of `koszulBaseChangeGradingNegNatEquiv`, every `n`-cycle of
`koszulModuleComplex φ A` maps to a cycle of `(isDGAlgebra_koszul φ).baseChange A`. -/
theorem koszulBaseChangeGradingNegNatEquiv_symm_iCycles_mem_cycles (φ : Module.Dual R M) (n : ℕ)
    (z : (koszulModuleComplex φ A).cycles n) :
    ((koszulBaseChangeGradingNegNatEquiv R M A n).symm
        (((koszulModuleComplex φ A).iCycles n).hom z)).1 ∈
      ((isDGAlgebra_koszul φ).baseChange A).cycles := by
  rw [((isDGAlgebra_koszul φ).baseChange A).mem_cycles]
  have h := congrArg (TensorProduct.comm R (_root_.ExteriorAlgebra R M) A)
    (koszulDGDifferential_rTensor_koszulChainEmbed_iCycles φ n z)
  rw [comm_rTensor_koszulDGDifferential,
    comm_koszulChainEmbed_eq_symm_val A n (((koszulModuleComplex φ A).iCycles n).hom z),
    map_zero] at h
  exact h

private def koszulBaseChangeCyclesProj (φ : Module.Dual R M) (n : ℕ) :
    ((isDGAlgebra_koszul φ).baseChange A).cycles →ₗ[R] (⋀[R]^n M ⊗[R] A) :=
  (koszulBaseChangeGradingNegNatEquiv R M A n).toLinearMap ∘ₗ
    (DirectSum.component A ℤ (fun p ↦ (koszulGrading R M p).baseChange A) (-(n : ℤ)) ∘ₗ
      (DirectSum.decomposeLinearEquiv (fun p ↦ (koszulGrading R M p).baseChange A)).toLinearMap ∘ₗ
      ((isDGAlgebra_koszul φ).baseChange A).cycles.val.toLinearMap).restrictScalars R

private theorem koszulBaseChangeCyclesProj_apply (φ : Module.Dual R M) (n : ℕ)
    (z : ((isDGAlgebra_koszul φ).baseChange A).cycles) :
    koszulBaseChangeCyclesProj A φ n z =
      koszulBaseChangeGradingNegNatEquiv R M A n
        (DirectSum.decompose (fun p ↦ (koszulGrading R M p).baseChange A) z.1 (-(n : ℤ))) := rfl

private def koszulBaseChangeCyclesToCycles (φ : Module.Dual R M) (n : ℕ) :
    ((isDGAlgebra_koszul φ).baseChange A).cycles →ₗ[R] (koszulModuleComplex φ A).cycles n :=
  koszulLiftCycles φ n (koszulBaseChangeCyclesProj A φ n) fun z ↦ by
    apply (TensorProduct.comm R (_root_.ExteriorAlgebra R M) A).injective
    rw [map_zero, comm_rTensor_koszulDGDifferential, koszulBaseChangeCyclesProj_apply,
      comm_koszulChainEmbed_eq_val]
    exact ((isDGAlgebra_koszul φ).baseChange A).isDGLeftModule.map_decompose_eq_zero
      (((isDGAlgebra_koszul φ).baseChange A).mem_cycles.mp z.2) (-(n : ℤ))

private theorem koszulICycles'_koszulBaseChangeCyclesToCycles (φ : Module.Dual R M) (n : ℕ)
    (zc : ((isDGAlgebra_koszul φ).baseChange A).cycles) :
    koszulICycles' φ n (koszulBaseChangeCyclesToCycles A φ n zc) =
      koszulBaseChangeGradingNegNatEquiv R M A n
        (DirectSum.decompose (fun p ↦ (koszulGrading R M p).baseChange A) zc.1 (-(n : ℤ))) :=
  iCycles_koszulLiftCycles φ n (koszulBaseChangeCyclesProj A φ n) _ zc

private def koszulBaseChangeCohToHomologyAux (φ : Module.Dual R M) (n : ℕ) :
    ((isDGAlgebra_koszul φ).baseChange A).Cohomology →+ (koszulModuleComplex φ A).homology n :=
  QuotientAddGroup.lift ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal.toAddSubgroup
    ((((koszulModuleComplex φ A).homologyπ n).hom ∘ₗ
      koszulBaseChangeCyclesToCycles A φ n).toAddMonoidHom)
    fun z hz ↦ by
      rw [Submodule.mem_toAddSubgroup, TwoSidedIdeal.mem_asIdeal,
        ((isDGAlgebra_koszul φ).baseChange A).mem_boundaries] at hz
      obtain ⟨w₀, hw₀⟩ := hz
      let w := DirectSum.decompose (fun p ↦ (koszulGrading R M p).baseChange A) w₀
        (-((n + 1 : ℕ) : ℤ))
      refine homologyπ_eq_zero_of_iCycles_eq_koszulModuleDifferential φ n
        (w := koszulBaseChangeGradingNegNatEquiv R M A (n + 1) w) ?_
      change koszulModuleDifferential φ A n _ =
        koszulICycles' φ n (koszulBaseChangeCyclesToCycles A φ n z)
      rw [koszulICycles'_koszulBaseChangeCyclesToCycles,
        ← koszulBaseChangeGradingNegNatEquiv_differential A φ n w]
      congr 1; apply Subtype.ext
      have hstep := ((isDGAlgebra_koszul φ).baseChange A).toIsNonUnitalDGAlgebra.map_decompose
        (-((n + 1 : ℕ) : ℤ)) w₀
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring, hw₀] at hstep
      exact hstep

private theorem koszulBaseChangeCohToHomologyAux_mk (φ : Module.Dual R M) (n : ℕ)
    (zc : ((isDGAlgebra_koszul φ).baseChange A).cycles) :
    koszulBaseChangeCohToHomologyAux A φ n
        (Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal zc) =
      ((koszulModuleComplex φ A).homologyπ n).hom (koszulBaseChangeCyclesToCycles A φ n zc) := rfl

private theorem dg_smul_mk {S B : Type*} [CommRing S] [Algebra R S]
    [Ring B] [Algebra S B] [Algebra R B] [IsScalarTower R S B]
    {ℬ : ℤ → Submodule S B} [GradedAlgebra ℬ] {d : B →ₗ[S] B} (h : IsDGAlgebra ℬ d)
    {p : ℤ} (r : R) (c : h.cohomologyGrading p) (zc : h.cycles)
    (hzc : Ideal.Quotient.mk h.boundaries.asIdeal zc = c.1) :
    (r • c : h.cohomologyGrading p).1 = Ideal.Quotient.mk h.boundaries.asIdeal (r • zc) :=
  (congrArg Subtype.val (algebraMap_smul S r c).symm).trans
    ((congrArg ((algebraMap R S r) • ·) hzc.symm).trans
      ((map_smul (Ideal.Quotient.mkₐ S h.boundaries.asIdeal) (algebraMap R S r) zc).symm.trans
        (congrArg (Ideal.Quotient.mk _) (algebraMap_smul S r zc))))

private def koszulBaseChangeCohToHomology (φ : Module.Dual R M) (n : ℕ) :
    ((isDGAlgebra_koszul φ).baseChange A).cohomologyGrading (-(n : ℤ)) →ₗ[R]
      (koszulModuleComplex φ A).homology n where
  toFun c := koszulBaseChangeCohToHomologyAux A φ n c.1
  map_add' c₁ c₂ := map_add (koszulBaseChangeCohToHomologyAux A φ n) c₁.1 c₂.1
  map_smul' r c := by
    obtain ⟨zc, hzc⟩ := Ideal.Quotient.mk_surjective c.1
    have hsmul := dg_smul_mk ((isDGAlgebra_koszul φ).baseChange A) r c zc hzc
    exact (congrArg (koszulBaseChangeCohToHomologyAux A φ n) hsmul).trans
      ((koszulBaseChangeCohToHomologyAux_mk A φ n (r • zc)).trans
        ((congrArg ((koszulModuleComplex φ A).homologyπ n).hom
            (map_smul (koszulBaseChangeCyclesToCycles A φ n) r zc)).trans
          ((map_smul ((koszulModuleComplex φ A).homologyπ n).hom r _).trans
            (congrArg (r • ·) ((koszulBaseChangeCohToHomologyAux_mk A φ n zc).symm.trans
              (congrArg (koszulBaseChangeCohToHomologyAux A φ n) hzc))))))

private def koszulCyclesToBaseChangeCycles (φ : Module.Dual R M) (n : ℕ) :
    (koszulModuleComplex φ A).cycles n →ₗ[R] ((isDGAlgebra_koszul φ).baseChange A).cycles where
  toFun z :=
    ⟨((koszulBaseChangeGradingNegNatEquiv R M A n).symm (koszulICycles' φ n z)).1,
      koszulBaseChangeGradingNegNatEquiv_symm_iCycles_mem_cycles A φ n z⟩
  map_add' z₁ z₂ := Subtype.ext (by simp only [map_add, Submodule.coe_add, Subalgebra.coe_add])
  map_smul' r z := Subtype.ext (by simp only [map_smul, RingHom.id_apply]; rfl)

private def koszulCyclesToBaseChangeCoh (φ : Module.Dual R M) (n : ℕ) :
    (koszulModuleComplex φ A).cycles n →ₗ[R]
      ((isDGAlgebra_koszul φ).baseChange A).cohomologyGrading (-(n : ℤ)) where
  toFun z :=
    ⟨Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal
        (koszulCyclesToBaseChangeCycles A φ n z),
      ((isDGAlgebra_koszul φ).baseChange A).mem_cohomologyGrading.mpr
        ⟨koszulCyclesToBaseChangeCycles A φ n z,
          ((koszulBaseChangeGradingNegNatEquiv R M A n).symm (koszulICycles' φ n z)).2, rfl⟩⟩
  map_add' z₁ z₂ := Subtype.ext (by simp only [map_add, Submodule.coe_add])
  map_smul' r z := Subtype.ext (by
    change Ideal.Quotient.mk _ (koszulCyclesToBaseChangeCycles A φ n (r • z)) =
      r • Ideal.Quotient.mk _ (koszulCyclesToBaseChangeCycles A φ n z)
    rw [map_smul]
    exact map_smul (Ideal.Quotient.mkₐ R ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal)
      r (koszulCyclesToBaseChangeCycles A φ n z))

private def koszulHomologyToBaseChangeCoh (φ : Module.Dual R M) (n : ℕ) :
    (koszulModuleComplex φ A).homology n →ₗ[R]
      ((isDGAlgebra_koszul φ).baseChange A).cohomologyGrading (-(n : ℤ)) :=
  koszulDescHomology φ n (koszulCyclesToBaseChangeCoh A φ n) fun z w hw ↦ by
    apply Subtype.ext
    change Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal
        (koszulCyclesToBaseChangeCycles A φ n z) = 0
    rw [((isDGAlgebra_koszul φ).baseChange A).quotientMk_eq_zero_iff,
      ((isDGAlgebra_koszul φ).baseChange A).mem_boundaries]
    refine ⟨((koszulBaseChangeGradingNegNatEquiv R M A (n + 1)).symm w).1, ?_⟩
    have hdiff := koszulBaseChangeGradingNegNatEquiv_differential A φ n
      ((koszulBaseChangeGradingNegNatEquiv R M A (n + 1)).symm w)
    rw [LinearEquiv.apply_symm_apply, hw] at hdiff
    have hsub := congrArg (fun x ↦ ((koszulBaseChangeGradingNegNatEquiv R M A n).symm x).1) hdiff
    rw [LinearEquiv.symm_apply_apply] at hsub
    exact hsub

private theorem koszulHomologyToBaseChangeCoh_homologyπ (φ : Module.Dual R M) (n : ℕ)
    (z : (koszulModuleComplex φ A).cycles n) :
    koszulHomologyToBaseChangeCoh A φ n (((koszulModuleComplex φ A).homologyπ n).hom z) =
      koszulCyclesToBaseChangeCoh A φ n z :=
  koszulDescHomology_homologyπ φ n (koszulCyclesToBaseChangeCoh A φ n) _ z

private theorem koszulBaseChangeCohToHomology_mk (φ : Module.Dual R M) (n : ℕ)
    (zc : ((isDGAlgebra_koszul φ).baseChange A).cycles)
    (hzc : Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal zc ∈
      ((isDGAlgebra_koszul φ).baseChange A).cohomologyGrading (-(n : ℤ))) :
    koszulBaseChangeCohToHomology A φ n ⟨Ideal.Quotient.mk _ zc, hzc⟩ =
      ((koszulModuleComplex φ A).homologyπ n).hom (koszulBaseChangeCyclesToCycles A φ n zc) :=
  rfl

private theorem koszulBaseChangeCoh_left_inv (φ : Module.Dual R M) (n : ℕ)
    (c : ((isDGAlgebra_koszul φ).baseChange A).cohomologyGrading (-(n : ℤ))) :
    koszulHomologyToBaseChangeCoh A φ n (koszulBaseChangeCohToHomology A φ n c) = c := by
  obtain ⟨zc, hzc, hmk⟩ := ((isDGAlgebra_koszul φ).baseChange A).mem_cohomologyGrading.mp c.2
  have hc_eq : c = ⟨Ideal.Quotient.mk _ zc, hmk.symm ▸ c.2⟩ := Subtype.ext hmk.symm
  refine (congrArg (fun d ↦ koszulHomologyToBaseChangeCoh A φ n
      (koszulBaseChangeCohToHomology A φ n d)) hc_eq).trans ?_
  refine (congrArg (koszulHomologyToBaseChangeCoh A φ n)
      (koszulBaseChangeCohToHomology_mk A φ n zc (hmk.symm ▸ c.2))).trans ?_
  refine (koszulHomologyToBaseChangeCoh_homologyπ A φ n _).trans ?_
  apply Subtype.ext
  refine (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)).trans hmk
  change ((koszulBaseChangeGradingNegNatEquiv R M A n).symm
      (koszulICycles' φ n (koszulBaseChangeCyclesToCycles A φ n zc))).1 = zc.1
  rw [koszulICycles'_koszulBaseChangeCyclesToCycles, LinearEquiv.symm_apply_apply,
    DirectSum.decompose_of_mem_same (fun p ↦ (koszulGrading R M p).baseChange A) hzc]

private theorem koszulBaseChangeCoh_right_inv (φ : Module.Dual R M) (n : ℕ)
    (y : (koszulModuleComplex φ A).homology n) :
    koszulBaseChangeCohToHomology A φ n (koszulHomologyToBaseChangeCoh A φ n y) = y := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective' φ n y
  refine (congrArg (koszulBaseChangeCohToHomology A φ n)
      (koszulHomologyToBaseChangeCoh_homologyπ A φ n z)).trans ?_
  refine (koszulBaseChangeCohToHomology_mk A φ n
      (koszulCyclesToBaseChangeCycles A φ n z) (koszulCyclesToBaseChangeCoh A φ n z).2).trans ?_
  apply congrArg ((koszulModuleComplex φ A).homologyπ n).hom
  apply cycles_ext_of_koszulICycles' φ n
  rw [koszulICycles'_koszulBaseChangeCyclesToCycles]
  have hval : (koszulCyclesToBaseChangeCycles A φ n z).1 =
      ((koszulBaseChangeGradingNegNatEquiv R M A n).symm (koszulICycles' φ n z)).1 := rfl
  have hdec : DirectSum.decompose (fun p ↦ (koszulGrading R M p).baseChange A)
      ((koszulBaseChangeGradingNegNatEquiv R M A n).symm (koszulICycles' φ n z)).1 (-(n : ℤ)) =
      (koszulBaseChangeGradingNegNatEquiv R M A n).symm (koszulICycles' φ n z) :=
    Subtype.ext (DirectSum.decompose_of_mem_same (fun p ↦ (koszulGrading R M p).baseChange A)
      ((koszulBaseChangeGradingNegNatEquiv R M A n).symm (koszulICycles' φ n z)).2)
  rw [hval, hdec, LinearEquiv.apply_symm_apply]

/-- **Degreewise comparison with coefficient Koszul homology**: for every commutative `R`-algebra
`A` and every `n : ℕ`, the degree-`-n` cohomology of `(isDGAlgebra_koszul φ).baseChange A` is
canonically `R`-linearly isomorphic to `(koszulModuleComplex φ A).homology n` via the degree-`-n`
swap `koszulBaseChangeGradingNegNatEquiv`. -/
def koszulBaseChangeCohomologyNegNatEquiv (φ : Module.Dual R M) (n : ℕ) :
    ((isDGAlgebra_koszul φ).baseChange A).cohomologyGrading (-(n : ℤ)) ≃ₗ[R]
      (koszulModuleComplex φ A).homology n :=
  { koszulBaseChangeCohToHomology A φ n with
    invFun := koszulHomologyToBaseChangeCoh A φ n
    left_inv := koszulBaseChangeCoh_left_inv A φ n
    right_inv := koszulBaseChangeCoh_right_inv A φ n }

/-- On a homology class `[z]`, the inverse of `koszulBaseChangeCohomologyNegNatEquiv` maps `[z]`
to the cohomology class of the swapped cycle `(koszulBaseChangeGradingNegNatEquiv).symm z`. -/
@[simp, grind =]
theorem coe_koszulBaseChangeCohomologyNegNatEquiv_symm_homologyπ (φ : Module.Dual R M) (n : ℕ)
    (z : (koszulModuleComplex φ A).cycles n) :
    ((koszulBaseChangeCohomologyNegNatEquiv A φ n).symm
        (((koszulModuleComplex φ A).homologyπ n).hom z) :
        ((isDGAlgebra_koszul φ).baseChange A).Cohomology) =
      Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal
        ⟨((koszulBaseChangeGradingNegNatEquiv R M A n).symm
            (((koszulModuleComplex φ A).iCycles n).hom z)).1,
          koszulBaseChangeGradingNegNatEquiv_symm_iCycles_mem_cycles A φ n z⟩ :=
  congrArg Subtype.val (koszulHomologyToBaseChangeCoh_homologyπ A φ n z)

/-- Forward evaluation of `koszulBaseChangeCohomologyNegNatEquiv` on the cohomology class of a
homogeneous degree-`-n` cycle `zc` whose swap image under `koszulBaseChangeGradingNegNatEquiv`
equals `iCycles z`. -/
theorem koszulBaseChangeCohomologyNegNatEquiv_mk_of_iCycles_eq (φ : Module.Dual R M) (n : ℕ)
    (zc : ((isDGAlgebra_koszul φ).baseChange A).cycles)
    (hzc : zc.1 ∈ (koszulGrading R M (-(n : ℤ))).baseChange A)
    (z : (koszulModuleComplex φ A).cycles n)
    (hz : ((koszulModuleComplex φ A).iCycles n).hom z =
      koszulBaseChangeGradingNegNatEquiv R M A n ⟨zc.1, hzc⟩) :
    koszulBaseChangeCohomologyNegNatEquiv A φ n
        ⟨Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal zc,
          ((isDGAlgebra_koszul φ).baseChange A).mem_cohomologyGrading.mpr ⟨zc, hzc, rfl⟩⟩ =
      ((koszulModuleComplex φ A).homologyπ n).hom z := by
  refine (koszulBaseChangeCohToHomology_mk A φ n zc _).trans ?_
  apply congrArg ((koszulModuleComplex φ A).homologyπ n).hom
  apply cycles_ext_of_koszulICycles' φ n
  rw [koszulICycles'_koszulBaseChangeCyclesToCycles]
  have hdec : DirectSum.decompose (fun p ↦ (koszulGrading R M p).baseChange A) zc.1 (-(n : ℤ)) =
      ⟨zc.1, hzc⟩ :=
    Subtype.ext (DirectSum.decompose_of_mem_same (fun p ↦ (koszulGrading R M p).baseChange A) hzc)
  rw [hdec]
  exact hz.symm

/-- Every homogeneous degree-`-n` cycle `zc` of `(isDGAlgebra_koszul φ).baseChange A` corresponds to
a unique `n`-cycle `z` of `koszulModuleComplex φ A` via `koszulBaseChangeGradingNegNatEquiv`, and
`koszulBaseChangeCohomologyNegNatEquiv` sends `[zc]` to `[z]`. -/
theorem koszulBaseChangeCohomologyNegNatEquiv_mk_exists_cycles (φ : Module.Dual R M) (n : ℕ)
    (zc : ((isDGAlgebra_koszul φ).baseChange A).cycles)
    (hzc : zc.1 ∈ (koszulGrading R M (-(n : ℤ))).baseChange A) :
    ∃! z : (koszulModuleComplex φ A).cycles n,
      ((koszulModuleComplex φ A).iCycles n).hom z =
        koszulBaseChangeGradingNegNatEquiv R M A n ⟨zc.1, hzc⟩ ∧
      koszulBaseChangeCohomologyNegNatEquiv A φ n
          ⟨Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal zc,
            ((isDGAlgebra_koszul φ).baseChange A).mem_cohomologyGrading.mpr ⟨zc, hzc, rfl⟩⟩ =
        ((koszulModuleComplex φ A).homologyπ n).hom z := by
  refine ⟨koszulBaseChangeCyclesToCycles A φ n zc, ?_, ?_⟩
  · have hz : ((koszulModuleComplex φ A).iCycles n).hom
          (koszulBaseChangeCyclesToCycles A φ n zc) =
        koszulBaseChangeGradingNegNatEquiv R M A n ⟨zc.1, hzc⟩ := by
      rw [show ((koszulModuleComplex φ A).iCycles n).hom
            (koszulBaseChangeCyclesToCycles A φ n zc) =
          koszulICycles' φ n (koszulBaseChangeCyclesToCycles A φ n zc) from rfl,
        koszulICycles'_koszulBaseChangeCyclesToCycles]
      exact congrArg (koszulBaseChangeGradingNegNatEquiv R M A n)
        (Subtype.ext (DirectSum.decompose_of_mem_same
          (fun p ↦ (koszulGrading R M p).baseChange A) hzc))
    exact ⟨hz, koszulBaseChangeCohomologyNegNatEquiv_mk_of_iCycles_eq A φ n zc hzc _ hz⟩
  · rintro z' ⟨hz', _⟩
    apply cycles_ext_of_koszulICycles' φ n
    rw [koszulICycles'_koszulBaseChangeCyclesToCycles]
    have hdec : DirectSum.decompose (fun p ↦ (koszulGrading R M p).baseChange A)
        zc.1 (-(n : ℤ)) = ⟨zc.1, hzc⟩ :=
      Subtype.ext (DirectSum.decompose_of_mem_same
        (fun p ↦ (koszulGrading R M p).baseChange A) hzc)
    rw [hdec]
    exact hz'

private theorem koszulBaseChangeCohToHomologyAux_mul (φ : Module.Dual R M) {p q : ℕ}
    {zc₁ zc₂ : ((isDGAlgebra_koszul φ).baseChange A).cycles}
    (h₁ : zc₁.1 ∈ (koszulGrading R M (-(p : ℤ))).baseChange A)
    (h₂ : zc₂.1 ∈ (koszulGrading R M (-(q : ℤ))).baseChange A) :
    koszulBaseChangeCohToHomologyAux A φ (p + q)
        (Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal zc₁ *
          Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal zc₂) =
      (HomologicalComplex.homologyMap
          (koszulModuleComplex.mapRight φ (LinearMap.mul' R A)) (p + q)).hom
        (koszulHomologyExtProd φ A A p q
          (koszulBaseChangeCohToHomologyAux A φ p (Ideal.Quotient.mk _ zc₁) ⊗ₜ[R]
            koszulBaseChangeCohToHomologyAux A φ q (Ideal.Quotient.mk _ zc₂))) := by
  have hmul := (map_mul (Ideal.Quotient.mk
    ((isDGAlgebra_koszul φ).baseChange A).boundaries.asIdeal) zc₁ zc₂).symm
  refine (congrArg (koszulBaseChangeCohToHomologyAux A φ (p + q)) hmul).trans ?_
  refine (koszulBaseChangeCohToHomologyAux_mk A φ (p + q) (zc₁ * zc₂)).trans ?_
  refine Eq.trans ?_
    (congrArg (HomologicalComplex.homologyMap
        (koszulModuleComplex.mapRight φ (LinearMap.mul' R A)) (p + q)).hom
      (congrArg (koszulHomologyExtProd φ A A p q)
        (congrArg₂ (· ⊗ₜ[R] ·)
          (koszulBaseChangeCohToHomologyAux_mk A φ p zc₁).symm
          (koszulBaseChangeCohToHomologyAux_mk A φ q zc₂).symm)))
  rw [koszulHomologyExtProd_homologyπ, homologyMap_homologyπ_mapRight']
  congr 1; apply cycles_ext_of_koszulICycles' φ (p + q)
  rw [koszulICycles'_koszulBaseChangeCyclesToCycles, koszulICycles'_cyclesMap_mapRight]
  have hwedge : koszulICycles' φ (p + q)
        (koszulCyclesWedge φ A A p q
          (koszulBaseChangeCyclesToCycles A φ p zc₁ ⊗ₜ[R]
            koszulBaseChangeCyclesToCycles A φ q zc₂)) =
      koszulModuleWedge R M A A p q
        (koszulICycles' φ p (koszulBaseChangeCyclesToCycles A φ p zc₁) ⊗ₜ[R]
          koszulICycles' φ q (koszulBaseChangeCyclesToCycles A φ q zc₂)) :=
    iCycles_koszulCyclesWedge φ _ _
  rw [hwedge, koszulICycles'_koszulBaseChangeCyclesToCycles,
    koszulICycles'_koszulBaseChangeCyclesToCycles]
  have hd₁ : DirectSum.decompose (fun r ↦ (koszulGrading R M r).baseChange A) zc₁.1 (-(p : ℤ)) =
      ⟨zc₁.1, h₁⟩ :=
    Subtype.ext (DirectSum.decompose_of_mem_same (fun r ↦ (koszulGrading R M r).baseChange A) h₁)
  have hd₂ : DirectSum.decompose (fun r ↦ (koszulGrading R M r).baseChange A) zc₂.1 (-(q : ℤ)) =
      ⟨zc₂.1, h₂⟩ :=
    Subtype.ext (DirectSum.decompose_of_mem_same (fun r ↦ (koszulGrading R M r).baseChange A) h₂)
  rw [hd₁, hd₂]
  let u₁ := koszulBaseChangeGradingNegNatEquiv R M A p ⟨zc₁.1, h₁⟩
  let u₂ := koszulBaseChangeGradingNegNatEquiv R M A q ⟨zc₂.1, h₂⟩
  let w := LinearMap.lTensor (⋀[R]^(p + q) M) (LinearMap.mul' R A)
    (koszulModuleWedge R M A A p q (u₁ ⊗ₜ[R] u₂))
  have hstep : ∀ (a₁ : ⋀[R]^p M ⊗[R] A) (a₂ : ⋀[R]^q M ⊗[R] A),
      ((koszulBaseChangeGradingNegNatEquiv R M A p).symm a₁).1 *
          ((koszulBaseChangeGradingNegNatEquiv R M A q).symm a₂).1 =
        ((koszulBaseChangeGradingNegNatEquiv R M A (p + q)).symm
          (LinearMap.lTensor (⋀[R]^(p + q) M) (LinearMap.mul' R A)
            (koszulModuleWedge R M A A p q (a₁ ⊗ₜ[R] a₂)))).1 := by
    intro a₁ a₂
    induction a₁ using TensorProduct.inductionOn with
    | tmul ω₁ r₁ =>
      induction a₂ using TensorProduct.inductionOn with
      | tmul ω₂ r₂ =>
        simp only [coe_koszulBaseChangeGradingNegNatEquiv_symm_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, koszulModuleWedge_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, exteriorPower.coe_wedge]
      | add b₁ b₂ ih₁ ih₂ =>
        simp only [map_add, Submodule.coe_add, mul_add, TensorProduct.tmul_add, ih₁, ih₂]
    | add b₁ b₂ ih₁ ih₂ =>
      simp only [map_add, Submodule.coe_add, add_mul, TensorProduct.add_tmul, ih₁, ih₂]
  have hprod : (zc₁ * zc₂).1 = ((koszulBaseChangeGradingNegNatEquiv R M A (p + q)).symm w).1 := by
    have h₁' : zc₁.1 = ((koszulBaseChangeGradingNegNatEquiv R M A p).symm u₁).1 := by
      simp only [u₁, LinearEquiv.symm_apply_apply]
    have h₂' : zc₂.1 = ((koszulBaseChangeGradingNegNatEquiv R M A q).symm u₂).1 := by
      simp only [u₂, LinearEquiv.symm_apply_apply]
    rw [Subalgebra.coe_mul, h₁', h₂']
    exact hstep u₁ u₂
  have hd₁₂ : DirectSum.decompose (fun r ↦ (koszulGrading R M r).baseChange A) (zc₁ * zc₂).1
        (-((p + q : ℕ) : ℤ)) = (koszulBaseChangeGradingNegNatEquiv R M A (p + q)).symm w := by
    rw [hprod]
    exact Subtype.ext (DirectSum.decompose_of_mem_same
      (fun r ↦ (koszulGrading R M r).baseChange A)
      ((koszulBaseChangeGradingNegNatEquiv R M A (p + q)).symm w).2)
  rw [hd₁₂, LinearEquiv.apply_symm_apply]

/-- **Multiplicative compatibility with the external product**: under
`koszulBaseChangeCohomologyNegNatEquiv`, multiplication in the cohomology `A`-algebra of
`(isDGAlgebra_koszul φ).baseChange A` coincides with the external product `koszulHomologyExtProd`
followed by multiplication `LinearMap.mul' R A : A ⊗[R] A →ₗ[R] A`. -/
theorem koszulBaseChangeCohomologyNegNatEquiv_mul (φ : Module.Dual R M) {p q : ℕ}
    (x : ((isDGAlgebra_koszul φ).baseChange A).cohomologyGrading (-(p : ℤ)))
    (y : ((isDGAlgebra_koszul φ).baseChange A).cohomologyGrading (-(q : ℤ))) :
    koszulBaseChangeCohomologyNegNatEquiv A φ (p + q)
        ⟨x.1 * y.1,
          (show -(p : ℤ) + -(q : ℤ) = -((p + q : ℕ) : ℤ) by push_cast; ring) ▸
            SetLike.mul_mem_graded x.2 y.2⟩ =
      (HomologicalComplex.homologyMap
          (koszulModuleComplex.mapRight φ (LinearMap.mul' R A)) (p + q)).hom
        (koszulHomologyExtProd φ A A p q
          (koszulBaseChangeCohomologyNegNatEquiv A φ p x ⊗ₜ[R]
            koszulBaseChangeCohomologyNegNatEquiv A φ q y)) :=
  (((isDGAlgebra_koszul φ).baseChange A).mem_cohomologyGrading.mp x.2).elim fun _ ⟨hzc₁, hmk₁⟩ ↦
    (((isDGAlgebra_koszul φ).baseChange A).mem_cohomologyGrading.mp y.2).elim fun _ ⟨hzc₂, hmk₂⟩ ↦
      (congrArg (koszulBaseChangeCohToHomologyAux A φ (p + q))
          (congrArg₂ (· * ·) hmk₁.symm hmk₂.symm)).trans
        ((koszulBaseChangeCohToHomologyAux_mul A φ hzc₁ hzc₂).trans
          (congrArg _ (congrArg _ (congrArg₂ (· ⊗ₜ[R] ·)
            (congrArg (koszulBaseChangeCohToHomologyAux A φ p) hmk₁)
            (congrArg (koszulBaseChangeCohToHomologyAux A φ q) hmk₂)))))

end AlgebraCoefficients

end KoszulComplex

namespace IsDGAlgebra

open TauCeti
open PaperLib.KoszulTate

/-- If `d = 0` on a graded `S`-algebra `(ℬ, d)`, then `B` is canonically `S`-algebra isomorphic
to the cohomology algebra `h.Cohomology`. -/
def algEquivCohomologyOfEqZero {S B : Type*} [CommRing S] [Ring B] [Algebra S B]
    {ℬ : ℤ → Submodule S B} [GradedAlgebra ℬ] {d : B →ₗ[S] B} (h : IsDGAlgebra ℬ d)
    (hd : d = 0) : B ≃ₐ[S] h.Cohomology :=
  hd ▸ algEquivCohomologyOfZero ℬ

/-- Evaluation of `IsDGAlgebra.algEquivCohomologyOfEqZero` as the quotient class of a cycle. -/
@[simp, grind =]
theorem algEquivCohomologyOfEqZero_apply {S B : Type*} [CommRing S] [Ring B]
    [Algebra S B] {ℬ : ℤ → Submodule S B} [GradedAlgebra ℬ] {d : B →ₗ[S] B}
    (h : IsDGAlgebra ℬ d) (hd : d = 0) (b : B) :
    algEquivCohomologyOfEqZero h hd b =
      Ideal.Quotient.mk h.boundaries.asIdeal ⟨b, h.mem_cycles.mpr (by rw [hd]; rfl)⟩ := by
  subst hd
  exact algEquivCohomologyOfZero_apply ℬ b

/-- Evaluation of the inverse of `IsDGAlgebra.algEquivCohomologyOfEqZero` on a cycle class. -/
@[simp, grind =]
theorem algEquivCohomologyOfEqZero_symm_mk {S B : Type*} [CommRing S] [Ring B]
    [Algebra S B] {ℬ : ℤ → Submodule S B} [GradedAlgebra ℬ] {d : B →ₗ[S] B}
    (h : IsDGAlgebra ℬ d) (hd : d = 0) (z : h.cycles) :
    (algEquivCohomologyOfEqZero h hd).symm (Ideal.Quotient.mk h.boundaries.asIdeal z) = z.1 := by
  have hz : Ideal.Quotient.mk h.boundaries.asIdeal z = algEquivCohomologyOfEqZero h hd z.1 := by
    rw [algEquivCohomologyOfEqZero_apply h hd z.1]
  rw [hz, AlgEquiv.symm_apply_apply]

/-- `IsDGAlgebra.algEquivCohomologyOfEqZero` matches the grading of `B` with `h.cohomologyGrading`
degreewise. -/
theorem map_algEquivCohomologyOfEqZero_eq_cohomologyGrading {S B : Type*} [CommRing S]
    [Ring B] [Algebra S B] {ℬ : ℤ → Submodule S B} [GradedAlgebra ℬ] {d : B →ₗ[S] B}
    (h : IsDGAlgebra ℬ d) (hd : d = 0) (p : ℤ) :
    (ℬ p).map (algEquivCohomologyOfEqZero h hd).toLinearMap = h.cohomologyGrading p := by
  subst hd
  exact map_algEquivCohomologyOfZero_eq_cohomologyGrading ℬ p

end IsDGAlgebra

namespace KoszulComplex

open TauCeti PaperLib
open PaperLib.KoszulTate

section QuotientExteriorAlgebra

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Whenever `LinearMap.range φ ≤ I`, the base-changed Koszul DG differential
`(koszulDGDifferential φ).baseChange (R ⧸ I)` vanishes identically. -/
theorem koszulDGDifferential_baseChange_quotient_eq_zero (φ : Module.Dual R M) {I : Ideal R}
    (hφI : LinearMap.range φ ≤ I) :
    (koszulDGDifferential φ).baseChange (R ⧸ I) = 0 := by
  apply LinearMap.restrictScalars_injective R; apply TensorProduct.ext'; intro s y
  change s ⊗ₜ[R] koszulDGDifferential φ y = 0
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r => rw [koszulDGDifferential_algebraMap, TensorProduct.tmul_zero]
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, TensorProduct.tmul_add, hy₁, hy₂, add_zero]
  | ι_mul y m hy =>
    have hleib := koszulDGDifferential_leibniz φ (ι_mem_koszulGrading m) y
    rw [koszulDGDifferential_ι, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
      at hleib
    have hfirst : s ⊗ₜ[R] (algebraMap R (_root_.ExteriorAlgebra R M) (φ m) * y) = 0 := by
      rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (hφI ⟨m, rfl⟩),
        zero_mul, TensorProduct.zero_tmul]
    have hsecond : s ⊗ₜ[R] (_root_.ExteriorAlgebra.ι R m * koszulDGDifferential φ y) = 0 := by
      have hmul : s ⊗ₜ[R] (_root_.ExteriorAlgebra.ι R m * koszulDGDifferential φ y) =
          ((1 : R ⧸ I) ⊗ₜ[R] _root_.ExteriorAlgebra.ι R m) * (s ⊗ₜ[R] koszulDGDifferential φ y) :=
        by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hmul, hy, mul_zero]
    change s ⊗ₜ[R] koszulDGDifferential φ (_root_.ExteriorAlgebra.ι R m * y) = 0
    rw [hleib, TensorProduct.tmul_add, TensorProduct.tmul_neg, hfirst, hsecond, neg_zero, add_zero]

variable (R M) in
/-- `ExteriorAlgebra.baseChangeEquiv R M S` identifies the base change of `⋀[R]^k M` with
`⋀[S]^k (S ⊗[R] M)` degreewise for every commutative `R`-algebra `S` and `k : ℕ`. -/
theorem map_exteriorAlgebra_baseChangeEquiv_exteriorPower (S : Type w) [CommRing S] [Algebra R S]
    (k : ℕ) :
    ((⋀[R]^k M).baseChange S).map (_root_.ExteriorAlgebra.baseChangeEquiv R M S).toLinearMap =
      ⋀[S]^k (S ⊗[R] M) := by
  rw [← _root_.ExteriorAlgebra.baseChangeEquiv_symm_map_exteriorPower S k, ← Submodule.map_comp,
    show (_root_.ExteriorAlgebra.baseChangeEquiv R M S).toLinearMap ∘ₗ
        (_root_.ExteriorAlgebra.baseChangeEquiv R M S).symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun x ↦ (_root_.ExteriorAlgebra.baseChangeEquiv R M S).apply_symm_apply x,
    Submodule.map_id]

/-- Functorial algebra equivalence on exterior algebras induced by a linear equivalence
of modules. -/
def exteriorAlgebraMapEquiv {S M₁ M₂ : Type*} [CommRing S] [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] (e : M₁ ≃ₗ[S] M₂) :
    _root_.ExteriorAlgebra S M₁ ≃ₐ[S] _root_.ExteriorAlgebra S M₂ :=
  AlgEquiv.ofAlgHom (_root_.ExteriorAlgebra.map e.toLinearMap)
    (_root_.ExteriorAlgebra.map e.symm.toLinearMap)
    (by rw [_root_.ExteriorAlgebra.map_comp_map, e.comp_symm, _root_.ExteriorAlgebra.map_id])
    (by rw [_root_.ExteriorAlgebra.map_comp_map, e.symm_comp, _root_.ExteriorAlgebra.map_id])

/-- Evaluation of `exteriorAlgebraMapEquiv` as `ExteriorAlgebra.map`. -/
theorem exteriorAlgebraMapEquiv_apply {S M₁ M₂ : Type*} [CommRing S] [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] (e : M₁ ≃ₗ[S] M₂) (x : _root_.ExteriorAlgebra S M₁) :
    exteriorAlgebraMapEquiv e x = _root_.ExteriorAlgebra.map e.toLinearMap x := by rfl

/-- The inverse of `exteriorAlgebraMapEquiv e` is `exteriorAlgebraMapEquiv e.symm`. -/
@[simp, grind =]
theorem exteriorAlgebraMapEquiv_symm {S M₁ M₂ : Type*} [CommRing S] [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] (e : M₁ ≃ₗ[S] M₂) :
    (exteriorAlgebraMapEquiv e).symm = exteriorAlgebraMapEquiv e.symm := by rfl

/-- Evaluation of `(exteriorAlgebraMapEquiv e).symm` as `ExteriorAlgebra.map`. -/
theorem exteriorAlgebraMapEquiv_symm_apply {S M₁ M₂ : Type*} [CommRing S] [AddCommGroup M₁]
    [Module S M₁] [AddCommGroup M₂] [Module S M₂] (e : M₁ ≃ₗ[S] M₂)
    (y : _root_.ExteriorAlgebra S M₂) :
    (exteriorAlgebraMapEquiv e).symm y = _root_.ExteriorAlgebra.map e.symm.toLinearMap y := by rfl

/-- Action of `exteriorAlgebraMapEquiv` on exterior generators. -/
@[simp, grind =]
theorem exteriorAlgebraMapEquiv_ι {S M₁ M₂ : Type*} [CommRing S] [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] (e : M₁ ≃ₗ[S] M₂) (m : M₁) :
    exteriorAlgebraMapEquiv e (_root_.ExteriorAlgebra.ι S m) =
      _root_.ExteriorAlgebra.ι S (e m) := by
  rw [exteriorAlgebraMapEquiv_apply, _root_.ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_coe]

/-- Action of `(exteriorAlgebraMapEquiv e).symm` on exterior generators. -/
theorem exteriorAlgebraMapEquiv_symm_ι {S M₁ M₂ : Type*} [CommRing S] [AddCommGroup M₁]
    [Module S M₁] [AddCommGroup M₂] [Module S M₂] (e : M₁ ≃ₗ[S] M₂) (m : M₂) :
    (exteriorAlgebraMapEquiv e).symm (_root_.ExteriorAlgebra.ι S m) =
      _root_.ExteriorAlgebra.ι S (e.symm m) := by
  rw [exteriorAlgebraMapEquiv_symm, exteriorAlgebraMapEquiv_ι]

/-- `exteriorAlgebraMapEquiv` preserves the identity equivalence. -/
@[simp, grind =]
theorem exteriorAlgebraMapEquiv_refl {S M₁ : Type*} [CommRing S] [AddCommGroup M₁] [Module S M₁] :
    exteriorAlgebraMapEquiv (LinearEquiv.refl S M₁) = AlgEquiv.refl := by
  ext x
  rw [exteriorAlgebraMapEquiv_apply, LinearEquiv.refl_toLinearMap, _root_.ExteriorAlgebra.map_id]
  rfl

/-- `exteriorAlgebraMapEquiv` respects composition of linear equivalences. -/
@[simp, grind =]
theorem exteriorAlgebraMapEquiv_trans {S M₁ M₂ M₃ : Type*} [CommRing S]
    [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module S M₂]
    [AddCommGroup M₃] [Module S M₃] (e₁ : M₁ ≃ₗ[S] M₂) (e₂ : M₂ ≃ₗ[S] M₃) :
    exteriorAlgebraMapEquiv (e₁.trans e₂) =
      (exteriorAlgebraMapEquiv e₁).trans (exteriorAlgebraMapEquiv e₂) := by
  ext x
  change _root_.ExteriorAlgebra.map (e₂.toLinearMap ∘ₗ e₁.toLinearMap) x =
    _root_.ExteriorAlgebra.map e₂.toLinearMap (_root_.ExteriorAlgebra.map e₁.toLinearMap x)
  rw [← _root_.ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

/-- `exteriorAlgebraMapEquiv e` preserves every exterior power `⋀[S]^k`. -/
theorem map_exteriorAlgebraMapEquiv_exteriorPower {S M₁ M₂ : Type*} [CommRing S] [AddCommGroup M₁]
    [Module S M₁] [AddCommGroup M₂] [Module S M₂] (e : M₁ ≃ₗ[S] M₂) (k : ℕ) :
    (⋀[S]^k M₁).map (exteriorAlgebraMapEquiv e).toLinearMap = ⋀[S]^k M₂ :=
  le_antisymm
    (Submodule.map_le_iff_le_comap.mpr fun x hx ↦
      show _root_.ExteriorAlgebra.map e.toLinearMap x ∈ ⋀[S]^k M₂ from
        (_root_.exteriorPower.coe_map e.toLinearMap ⟨x, hx⟩) ▸
          (_root_.exteriorPower.map k e.toLinearMap ⟨x, hx⟩).2)
    fun y hy ↦ ⟨(exteriorAlgebraMapEquiv e).symm y,
      show _root_.ExteriorAlgebra.map e.symm.toLinearMap y ∈ ⋀[S]^k M₁ from
        (_root_.exteriorPower.coe_map e.symm.toLinearMap ⟨y, hy⟩) ▸
          (_root_.exteriorPower.map k e.symm.toLinearMap ⟨y, hy⟩).2,
      AlgEquiv.apply_symm_apply _ y⟩

/-- **General exterior-algebra identification modulo `I ⊇ range φ`**: for any linear functional
`φ : Module.Dual R M` and ideal `I` with `LinearMap.range φ ≤ I`, the cohomology `(R ⧸ I)`-algebra
of `(isDGAlgebra_koszul φ).baseChange (R ⧸ I)` is isomorphic to
`ExteriorAlgebra (R ⧸ I) ((R ⧸ I) ⊗[R] M)`. -/
def koszulBaseChangeCohomologyQuotientEquiv (φ : Module.Dual R M) {I : Ideal R}
    (hφI : LinearMap.range φ ≤ I) :
    ((isDGAlgebra_koszul φ).baseChange (R ⧸ I)).Cohomology ≃ₐ[R ⧸ I]
      _root_.ExteriorAlgebra (R ⧸ I) ((R ⧸ I) ⊗[R] M) :=
  (_root_.IsDGAlgebra.algEquivCohomologyOfEqZero ((isDGAlgebra_koszul φ).baseChange (R ⧸ I))
      (koszulDGDifferential_baseChange_quotient_eq_zero φ hφI)).symm.trans
    (_root_.ExteriorAlgebra.baseChangeEquiv R M (R ⧸ I))

/-- Forward evaluation of `koszulBaseChangeCohomologyQuotientEquiv` on a cycle class. -/
@[simp, grind =]
theorem koszulBaseChangeCohomologyQuotientEquiv_mk (φ : Module.Dual R M) {I : Ideal R}
    (hφI : LinearMap.range φ ≤ I)
    (z : ((isDGAlgebra_koszul φ).baseChange (R ⧸ I)).cycles) :
    koszulBaseChangeCohomologyQuotientEquiv φ hφI
        (Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange (R ⧸ I)).boundaries.asIdeal z) =
      _root_.ExteriorAlgebra.baseChangeEquiv R M (R ⧸ I) z.1 := by
  dsimp only [koszulBaseChangeCohomologyQuotientEquiv, AlgEquiv.trans_apply]
  rw [_root_.IsDGAlgebra.algEquivCohomologyOfEqZero_symm_mk]

/-- Inverse evaluation of `koszulBaseChangeCohomologyQuotientEquiv` on an arbitrary exterior
element. -/
theorem koszulBaseChangeCohomologyQuotientEquiv_symm_apply (φ : Module.Dual R M) {I : Ideal R}
    (hφI : LinearMap.range φ ≤ I)
    (y : _root_.ExteriorAlgebra (R ⧸ I) ((R ⧸ I) ⊗[R] M)) :
    (koszulBaseChangeCohomologyQuotientEquiv φ hφI).symm y =
      Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange (R ⧸ I)).boundaries.asIdeal
        ⟨(_root_.ExteriorAlgebra.baseChangeEquiv R M (R ⧸ I)).symm y,
          ((isDGAlgebra_koszul φ).baseChange (R ⧸ I)).mem_cycles.mpr (by
            rw [koszulDGDifferential_baseChange_quotient_eq_zero φ hφI]; rfl)⟩ := by
  dsimp only [koszulBaseChangeCohomologyQuotientEquiv, AlgEquiv.symm_trans_apply,
    AlgEquiv.symm_symm]
  rw [_root_.IsDGAlgebra.algEquivCohomologyOfEqZero_apply]

/-- Inverse evaluation of `koszulBaseChangeCohomologyQuotientEquiv` on an exterior generator
`ι (s ⊗ₜ m)`. -/
@[simp, grind =]
theorem koszulBaseChangeCohomologyQuotientEquiv_symm_ι_tmul (φ : Module.Dual R M) {I : Ideal R}
    (hφI : LinearMap.range φ ≤ I) (s : R ⧸ I) (m : M) :
    (koszulBaseChangeCohomologyQuotientEquiv φ hφI).symm
        (_root_.ExteriorAlgebra.ι (R ⧸ I) (s ⊗ₜ[R] m)) =
      Ideal.Quotient.mk ((isDGAlgebra_koszul φ).baseChange (R ⧸ I)).boundaries.asIdeal
        ⟨s ⊗ₜ[R] _root_.ExteriorAlgebra.ι R m,
          ((isDGAlgebra_koszul φ).baseChange (R ⧸ I)).mem_cycles.mpr (by
            rw [koszulDGDifferential_baseChange_quotient_eq_zero φ hφI]; rfl)⟩ := by
  rw [koszulBaseChangeCohomologyQuotientEquiv_symm_apply]
  congr 1
  exact Subtype.ext (_root_.ExteriorAlgebra.baseChangeEquiv_symm_apply R M (R ⧸ I) s m)

/-- `koszulBaseChangeCohomologyQuotientEquiv` carries degree-`-k` cohomology onto
`⋀[R ⧸ I]^k ((R ⧸ I) ⊗[R] M)`. -/
theorem map_koszulBaseChangeCohomologyQuotientEquiv_cohomologyGrading (φ : Module.Dual R M)
    {I : Ideal R} (hφI : LinearMap.range φ ≤ I) (k : ℕ) :
    (((isDGAlgebra_koszul φ).baseChange (R ⧸ I)).cohomologyGrading (-(k : ℤ))).map
        (koszulBaseChangeCohomologyQuotientEquiv φ hφI).toLinearMap =
      ⋀[R ⧸ I]^k ((R ⧸ I) ⊗[R] M) := by
  let h0 := koszulDGDifferential_baseChange_quotient_eq_zero φ hφI
  let hB := (isDGAlgebra_koszul φ).baseChange (R ⧸ I)
  let e0 := _root_.IsDGAlgebra.algEquivCohomologyOfEqZero hB h0
  have h2 : (hB.cohomologyGrading (-(k : ℤ))).map e0.symm.toLinearMap =
      (koszulGrading R M (-(k : ℤ))).baseChange (R ⧸ I) := by
    rw [← _root_.IsDGAlgebra.map_algEquivCohomologyOfEqZero_eq_cohomologyGrading hB h0 (-(k : ℤ)),
      ← Submodule.map_comp,
      show e0.symm.toLinearMap ∘ₗ e0.toLinearMap = LinearMap.id from
        LinearMap.ext fun x ↦ e0.symm_apply_apply x, Submodule.map_id]
  change (hB.cohomologyGrading (-(k : ℤ))).map
      ((_root_.ExteriorAlgebra.baseChangeEquiv R M (R ⧸ I)).toLinearMap ∘ₗ e0.symm.toLinearMap) = _
  rw [Submodule.map_comp, h2, koszulGrading_neg_natCast,
    map_exteriorAlgebra_baseChangeEquiv_exteriorPower]

/-- **Exterior-algebra identification for a finite sequence**: if `x : Fin n → R` satisfies
`∀ i, x i ∈ I`, then the cohomology `(R ⧸ I)`-algebra of
`(isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)` is isomorphic as a graded `(R ⧸ I)`-algebra to
`ExteriorAlgebra (R ⧸ I) (Fin n → R ⧸ I)`. -/
def koszulSeqCohomologyQuotientEquiv {n : ℕ} (x : Fin n → R) {I : Ideal R}
    (hxI : ∀ i, x i ∈ I) :
    ((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).Cohomology ≃ₐ[R ⧸ I]
      _root_.ExteriorAlgebra (R ⧸ I) (Fin n → R ⧸ I) :=
  (koszulBaseChangeCohomologyQuotientEquiv (Fintype.linearCombination R x)
      (by rw [Fintype.range_linearCombination, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hxI i))
    |>.trans (exteriorAlgebraMapEquiv (TensorProduct.piScalarRight R (R ⧸ I) (R ⧸ I) (Fin n)))

/-- Forward evaluation of `koszulSeqCohomologyQuotientEquiv` on a cycle class. -/
@[simp, grind =]
theorem koszulSeqCohomologyQuotientEquiv_mk {n : ℕ} (x : Fin n → R) {I : Ideal R}
    (hxI : ∀ i, x i ∈ I)
    (z : ((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).cycles) :
    koszulSeqCohomologyQuotientEquiv x hxI
        (Ideal.Quotient.mk ((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).boundaries.asIdeal z) =
      exteriorAlgebraMapEquiv (TensorProduct.piScalarRight R (R ⧸ I) (R ⧸ I) (Fin n))
        (_root_.ExteriorAlgebra.baseChangeEquiv R (Fin n → R) (R ⧸ I) z.1) :=
  have hφI : LinearMap.range (Fintype.linearCombination R x) ≤ I := by
    rw [Fintype.range_linearCombination, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hxI i
  congrArg (exteriorAlgebraMapEquiv (TensorProduct.piScalarRight R (R ⧸ I) (R ⧸ I) (Fin n)))
    (koszulBaseChangeCohomologyQuotientEquiv_mk (Fintype.linearCombination R x) hφI z)

/-- When every entry of `x : Fin n → R` lies in `I`, every element of
`(R ⧸ I) ⊗[R] ExteriorAlgebra R (Fin n → R)` is a cycle of
`(isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)`. -/
theorem koszulSeq_baseChange_mem_cycles {n : ℕ} (x : Fin n → R) {I : Ideal R}
    (hxI : ∀ i, x i ∈ I) (a : (R ⧸ I) ⊗[R] _root_.ExteriorAlgebra R (Fin n → R)) :
    a ∈ ((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).cycles := by
  have hφI : LinearMap.range (Fintype.linearCombination R x) ≤ I := by
    rw [Fintype.range_linearCombination, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hxI i
  rw [((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).mem_cycles]
  change (koszulDGDifferential (Fintype.linearCombination R x)).baseChange (R ⧸ I) a = 0
  rw [koszulDGDifferential_baseChange_quotient_eq_zero _ hφI]
  rfl

/-- Inverse evaluation of `koszulSeqCohomologyQuotientEquiv` on an arbitrary exterior element. -/
theorem koszulSeqCohomologyQuotientEquiv_symm_apply {n : ℕ} (x : Fin n → R) {I : Ideal R}
    (hxI : ∀ i, x i ∈ I) (y : _root_.ExteriorAlgebra (R ⧸ I) (Fin n → R ⧸ I)) :
    (koszulSeqCohomologyQuotientEquiv x hxI).symm y =
      Ideal.Quotient.mk ((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).boundaries.asIdeal
        ⟨(_root_.ExteriorAlgebra.baseChangeEquiv R (Fin n → R) (R ⧸ I)).symm
            ((exteriorAlgebraMapEquiv
              (TensorProduct.piScalarRight R (R ⧸ I) (R ⧸ I) (Fin n))).symm y),
          koszulSeq_baseChange_mem_cycles x hxI _⟩ := by
  apply (koszulSeqCohomologyQuotientEquiv x hxI).injective
  rw [AlgEquiv.apply_symm_apply, koszulSeqCohomologyQuotientEquiv_mk,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- Inverse evaluation of `koszulSeqCohomologyQuotientEquiv` on a coordinate exterior generator
`ι (Pi.single i s)`. -/
@[simp, grind =]
theorem koszulSeqCohomologyQuotientEquiv_symm_ι_single {n : ℕ} (x : Fin n → R) {I : Ideal R}
    (hxI : ∀ i, x i ∈ I) (i : Fin n) (s : R ⧸ I) :
    (koszulSeqCohomologyQuotientEquiv x hxI).symm
        (_root_.ExteriorAlgebra.ι (R ⧸ I) (Pi.single i s)) =
      Ideal.Quotient.mk ((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).boundaries.asIdeal
        ⟨s ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (Pi.single i (1 : R)),
          koszulSeq_baseChange_mem_cycles x hxI _⟩ := by
  apply (koszulSeqCohomologyQuotientEquiv x hxI).injective
  rw [AlgEquiv.apply_symm_apply, koszulSeqCohomologyQuotientEquiv_mk]
  have h1 : _root_.ExteriorAlgebra.baseChangeEquiv R (Fin n → R) (R ⧸ I)
      (s ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (Pi.single i (1 : R))) =
      _root_.ExteriorAlgebra.ι (R ⧸ I) (s ⊗ₜ[R] Pi.single i (1 : R)) := by
    rw [← _root_.ExteriorAlgebra.baseChangeEquiv_symm_apply, AlgEquiv.apply_symm_apply]
  rw [h1, exteriorAlgebraMapEquiv_ι,
    ← TensorProduct.piScalarRight_symm_single R (R ⧸ I) (R ⧸ I) (Fin n) s i,
    LinearEquiv.apply_symm_apply]

/-- `koszulSeqCohomologyQuotientEquiv` carries degree-`-k` cohomology onto
`⋀[R ⧸ I]^k (Fin n → R ⧸ I)`. -/
theorem map_koszulSeqCohomologyQuotientEquiv_cohomologyGrading {n : ℕ} (x : Fin n → R)
    {I : Ideal R} (hxI : ∀ i, x i ∈ I) (k : ℕ) :
    (((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).cohomologyGrading (-(k : ℤ))).map
        (koszulSeqCohomologyQuotientEquiv x hxI).toLinearMap =
      ⋀[R ⧸ I]^k (Fin n → R ⧸ I) := by
  have hφI : LinearMap.range (Fintype.linearCombination R x) ≤ I := by
    rw [Fintype.range_linearCombination, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hxI i
  let f := koszulBaseChangeCohomologyQuotientEquiv (Fintype.linearCombination R x) hφI
  let g := exteriorAlgebraMapEquiv (TensorProduct.piScalarRight R (R ⧸ I) (R ⧸ I) (Fin n))
  let h := (isDGAlgebra_koszul (Fintype.linearCombination R x)).baseChange (R ⧸ I)
  change (h.cohomologyGrading (-(k : ℤ))).map (g.toLinearMap ∘ₗ f.toLinearMap) = _
  rw [Submodule.map_comp,
    map_koszulBaseChangeCohomologyQuotientEquiv_cohomologyGrading _ hφI k,
    map_exteriorAlgebraMapEquiv_exteriorPower]

/-- Pulling back any exterior degree-`1` generator under `(koszulSeqCohomologyQuotientEquiv x hxI)`
lands in the degree-`-1` cohomology submodule. -/
theorem koszulSeqCohomologyQuotientEquiv_symm_ι_mem {n : ℕ} (x : Fin n → R)
    {I : Ideal R} (hxI : ∀ i, x i ∈ I) (w : Fin n → R ⧸ I) :
    (koszulSeqCohomologyQuotientEquiv x hxI).symm (_root_.ExteriorAlgebra.ι (R ⧸ I) w) ∈
      ((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).cohomologyGrading (-1) := by
  have hmem : _root_.ExteriorAlgebra.ι (R ⧸ I) w ∈ ⋀[R ⧸ I]^1 (Fin n → R ⧸ I) := by
    rw [_root_.ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ w
  rw [← map_koszulSeqCohomologyQuotientEquiv_cohomologyGrading x hxI 1, Submodule.mem_map] at hmem
  obtain ⟨v, hv, hEv⟩ := hmem
  have hEq : (koszulSeqCohomologyQuotientEquiv x hxI).symm (_root_.ExteriorAlgebra.ι (R ⧸ I) w) =
      v := (koszulSeqCohomologyQuotientEquiv x hxI).injective
    (by rw [AlgEquiv.apply_symm_apply]; exact hEv.symm)
  simpa only [Nat.cast_one, hEq] using hv

/-- Degree-`k` `R`-linear isomorphism
`H_k(x; R ⧸ I) ≃ₗ[R] ⋀[R ⧸ I]^k (Fin n → R ⧸ I)` whenever `∀ i, x i ∈ I`. -/
def koszulSeqHomologyQuotientEquiv {n : ℕ} (x : Fin n → R) {I : Ideal R}
    (hxI : ∀ i, x i ∈ I) (k : ℕ) :
    (koszulModuleComplex (Fintype.linearCombination R x) (R ⧸ I)).homology k ≃ₗ[R]
      ⋀[R ⧸ I]^k (Fin n → R ⧸ I) :=
  (koszulBaseChangeCohomologyNegNatEquiv (R ⧸ I) (Fintype.linearCombination R x) k).symm ≪≫ₗ
    (((koszulSeqCohomologyQuotientEquiv x hxI).toLinearEquiv.submoduleMap
        (((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).cohomologyGrading (-(k : ℤ)))).trans
      (LinearEquiv.ofEq _ _
        (map_koszulSeqCohomologyQuotientEquiv_cohomologyGrading x hxI k))).restrictScalars R

/-- `koszulSeqHomologyQuotientEquiv` agrees with the restriction of
`koszulSeqCohomologyQuotientEquiv` via `koszulBaseChangeCohomologyNegNatEquiv`. -/
@[simp, grind =]
theorem coe_koszulSeqHomologyQuotientEquiv_apply {n : ℕ} (x : Fin n → R) {I : Ideal R}
    (hxI : ∀ i, x i ∈ I) (k : ℕ)
    (c : ((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).cohomologyGrading (-(k : ℤ))) :
    (koszulSeqHomologyQuotientEquiv x hxI k
        (koszulBaseChangeCohomologyNegNatEquiv (R ⧸ I) (Fintype.linearCombination R x) k c) :
        _root_.ExteriorAlgebra (R ⧸ I) (Fin n → R ⧸ I)) =
      koszulSeqCohomologyQuotientEquiv x hxI c.1 :=
  congrArg
    (fun (d : ((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).cohomologyGrading (-(k : ℤ))) ↦
      koszulSeqCohomologyQuotientEquiv x hxI d.1)
    ((koszulBaseChangeCohomologyNegNatEquiv (R ⧸ I)
      (Fintype.linearCombination R x) k).symm_apply_apply c)

/-- Cycle-level evaluation of `koszulSeqHomologyQuotientEquiv` on a homology class `homologyπ k`. -/
theorem coe_koszulSeqHomologyQuotientEquiv_homologyπ {n : ℕ} (x : Fin n → R) {I : Ideal R}
    (hxI : ∀ i, x i ∈ I) (k : ℕ)
    (z : (koszulModuleComplex (Fintype.linearCombination R x) (R ⧸ I)).cycles k) :
    (koszulSeqHomologyQuotientEquiv x hxI k
        (((koszulModuleComplex (Fintype.linearCombination R x) (R ⧸ I)).homologyπ k).hom z) :
        _root_.ExteriorAlgebra (R ⧸ I) (Fin n → R ⧸ I)) =
      exteriorAlgebraMapEquiv (TensorProduct.piScalarRight R (R ⧸ I) (R ⧸ I) (Fin n))
        (_root_.ExteriorAlgebra.baseChangeEquiv R (Fin n → R) (R ⧸ I)
          ((koszulBaseChangeGradingNegNatEquiv R (Fin n → R) (R ⧸ I) k).symm
            (((koszulModuleComplex (Fintype.linearCombination R x) (R ⧸ I)).iCycles k).hom z)).1)
        :=
  (congrArg (koszulSeqCohomologyQuotientEquiv x hxI)
    (coe_koszulBaseChangeCohomologyNegNatEquiv_symm_homologyπ (R ⧸ I)
      (Fintype.linearCombination R x) k z)).trans
    (koszulSeqCohomologyQuotientEquiv_mk x hxI _)

/-- The inverse of `koszulSeqCohomologyQuotientEquiv` carries every element of
`⋀[R ⧸ I]^k (Fin n → R ⧸ I)` into degree-`-k` cohomology. -/
theorem koszulSeqCohomologyQuotientEquiv_symm_mem_cohomologyGrading {n : ℕ} (x : Fin n → R)
    {I : Ideal R} (hxI : ∀ i, x i ∈ I) (k : ℕ)
    {ω : _root_.ExteriorAlgebra (R ⧸ I) (Fin n → R ⧸ I)}
    (hω : ω ∈ ⋀[R ⧸ I]^k (Fin n → R ⧸ I)) :
    (koszulSeqCohomologyQuotientEquiv x hxI).symm ω ∈
      ((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).cohomologyGrading (-(k : ℤ)) := by
  have hmem : ω ∈ (((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).cohomologyGrading
      (-(k : ℤ))).map (koszulSeqCohomologyQuotientEquiv x hxI).toLinearMap := by
    rw [map_koszulSeqCohomologyQuotientEquiv_cohomologyGrading]; exact hω
  obtain ⟨v, hv, hEv⟩ := Submodule.mem_map.mp hmem
  have hEq : (koszulSeqCohomologyQuotientEquiv x hxI).symm ω = v :=
    (koszulSeqCohomologyQuotientEquiv x hxI).injective
      (by rw [AlgEquiv.apply_symm_apply]; exact hEv.symm)
  rwa [hEq]

/-- Inverse evaluation of `koszulSeqHomologyQuotientEquiv` via
`koszulBaseChangeCohomologyNegNatEquiv` and `(koszulSeqCohomologyQuotientEquiv x hxI).symm`. -/
theorem koszulSeqHomologyQuotientEquiv_symm_apply {n : ℕ} (x : Fin n → R) {I : Ideal R}
    (hxI : ∀ i, x i ∈ I) (k : ℕ) (ω : ⋀[R ⧸ I]^k (Fin n → R ⧸ I)) :
    (koszulSeqHomologyQuotientEquiv x hxI k).symm ω =
      koszulBaseChangeCohomologyNegNatEquiv (R ⧸ I) (Fintype.linearCombination R x) k
        ⟨(koszulSeqCohomologyQuotientEquiv x hxI).symm ω.1,
          koszulSeqCohomologyQuotientEquiv_symm_mem_cohomologyGrading x hxI k ω.2⟩ := by
  let c : ((isDGAlgebra_koszulSeq x).baseChange (R ⧸ I)).cohomologyGrading (-(k : ℤ)) :=
    ⟨(koszulSeqCohomologyQuotientEquiv x hxI).symm ω.1,
      koszulSeqCohomologyQuotientEquiv_symm_mem_cohomologyGrading x hxI k ω.2⟩
  exact ((koszulSeqHomologyQuotientEquiv x hxI k).symm_apply_eq).mpr <| Subtype.ext <|
    ((coe_koszulSeqHomologyQuotientEquiv_apply x hxI k c).trans
      ((koszulSeqCohomologyQuotientEquiv x hxI).apply_symm_apply ω.1)).symm

end QuotientExteriorAlgebra

section Witnesses

/-- **Characteristic-`2` odd-square-zero nontrivial witness**: for `x = ![2]` in `ℤ` and
`I = Ideal.span {2}`, the cohomology algebra of `(isDGAlgebra_koszulSeq x).baseChange (ℤ ⧸ I)` has
a nonzero degree-`-1` class whose square is `0`, even though `2 = 0` in `ℤ ⧸ I`. -/
theorem exists_nontrivial_koszul_cohomology_char_two_sq_zero :
    let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let x : Fin 1 → ℤ := ![2]
    let h := (isDGAlgebra_koszulSeq x).baseChange (ℤ ⧸ I)
    Nontrivial ↥(h.cohomologyGrading (-1)) ∧
      ∃ u : h.Cohomology, u ∈ h.cohomologyGrading (-1) ∧ u ≠ 0 ∧ u * u = 0 := by
  intro I x h
  have hxI : ∀ i : Fin 1, x i ∈ I := fun i ↦ by fin_cases i; exact Ideal.subset_span rfl
  let E := koszulSeqCohomologyQuotientEquiv x hxI
  let e : Fin 1 → ℤ ⧸ I := fun _ ↦ 1
  let u : h.Cohomology := E.symm (_root_.ExteriorAlgebra.ι (ℤ ⧸ I) e)
  have hu_mem : u ∈ h.cohomologyGrading (-1) := koszulSeqCohomologyQuotientEquiv_symm_ι_mem x hxI e
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hι : _root_.ExteriorAlgebra.ι (ℤ ⧸ I) e = 0 := by simpa [u] using congrArg E hu0
    have hinv := congrArg (_root_.ExteriorAlgebra.ιInv (R := ℤ ⧸ I)) hι
    rw [_root_.ExteriorAlgebra.ι_leftInverse, map_zero] at hinv
    have hmem : (1 : ℤ) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hinv 0)
    rw [Ideal.mem_span_singleton] at hmem; omega
  have hsc := h.isStrictlyGradedCommutative_cohomologyGrading
    ((isStrictlyGradedCommutative_koszulGrading ℤ (Fin 1 → ℤ)).baseChange (ℤ ⧸ I))
  exact ⟨⟨⟨⟨u, hu_mem⟩, 0, fun heq ↦ hu_ne (congrArg Subtype.val heq)⟩⟩,
    u, hu_mem, hu_ne, hsc.mul_self_eq_zero_of_odd ⟨-1, by omega⟩ hu_mem⟩

/-- **Rank-`2` strictly anticommutative (non-commutative) witness**: for `x = ![3, 3]` in `ℤ` and
`I = Ideal.span {3}`, there exist degree-`-1` cohomology classes `u, v` with `u * v = -(v * u)`,
`u * v ≠ 0`, and `u * v ≠ v * u`. -/
theorem exists_koszul_cohomology_strictly_anticommutative_mod_three :
    let I : Ideal ℤ := Ideal.span {(3 : ℤ)}
    let x : Fin 2 → ℤ := ![3, 3]
    let h := (isDGAlgebra_koszulSeq x).baseChange (ℤ ⧸ I)
    ∃ u v : h.Cohomology,
      u ∈ h.cohomologyGrading (-1) ∧ v ∈ h.cohomologyGrading (-1) ∧
      u * v = -(v * u) ∧ u * v ≠ 0 ∧ u * v ≠ v * u := by
  intro I x h
  have hxI : ∀ i : Fin 2, x i ∈ I := fun i ↦ by fin_cases i <;> exact Ideal.subset_span rfl
  let E := koszulSeqCohomologyQuotientEquiv x hxI
  let e₀ : Fin 2 → ℤ ⧸ I := Pi.single 0 1; let e₁ : Fin 2 → ℤ ⧸ I := Pi.single 1 1
  let u : h.Cohomology := E.symm (_root_.ExteriorAlgebra.ι (ℤ ⧸ I) e₀)
  let v : h.Cohomology := E.symm (_root_.ExteriorAlgebra.ι (ℤ ⧸ I) e₁)
  have hu_mem : u ∈ h.cohomologyGrading (-1) := koszulSeqCohomologyQuotientEquiv_symm_ι_mem x hxI e₀
  have hv_mem : v ∈ h.cohomologyGrading (-1) := koszulSeqCohomologyQuotientEquiv_symm_ι_mem x hxI e₁
  have hanti : u * v = -(v * u) := by
    have hsc := h.isStrictlyGradedCommutative_cohomologyGrading
      ((isStrictlyGradedCommutative_koszulGrading ℤ (Fin 2 → ℤ)).baseChange (ℤ ⧸ I))
    simpa only [neg_mul_neg, one_mul, Int.negOnePow_one, Units.neg_smul, one_smul] using
      hsc.mul_comm_of_mem hu_mem hv_mem
  let F : ∀ k, (Fin 2 → ℤ ⧸ I) [⋀^Fin k]→ₗ[ℤ ⧸ I] (ℤ ⧸ I)
    | 2 => Matrix.detRowAlternating | _ => 0
  have hdet : _root_.ExteriorAlgebra.liftAlternating (R := ℤ ⧸ I) F
      (_root_.ExteriorAlgebra.ι (ℤ ⧸ I) e₀ * _root_.ExteriorAlgebra.ι (ℤ ⧸ I) e₁) = 1 := by
    rw [_root_.ExteriorAlgebra.liftAlternating_ι_mul, _root_.ExteriorAlgebra.liftAlternating_ι,
      AlternatingMap.curryLeft_apply_apply]
    have hM : Matrix.of (Matrix.vecCons e₀ ![e₁]) = (1 : Matrix (Fin 2) (Fin 2) (ℤ ⧸ I)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e₀, e₁]
    change Matrix.det (Matrix.of (Matrix.vecCons e₀ ![e₁])) = 1; rw [hM, Matrix.det_one]
  have huv_ne : u * v ≠ 0 := fun h0 ↦ by
    have hE0 : _root_.ExteriorAlgebra.ι (ℤ ⧸ I) e₀ * _root_.ExteriorAlgebra.ι (ℤ ⧸ I) e₁ = 0 := by
      simpa [u, v, map_mul] using congrArg E h0
    have hmem : (1 : ℤ) ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp (hdet.symm.trans (by rw [hE0, map_zero]))
    rw [Ideal.mem_span_singleton] at hmem; omega
  have huv_ne_vu : u * v ≠ v * u := fun heq ↦ by
    have h2 : u * v + u * v = 0 := (congrArg₂ (· + ·) hanti heq).trans (neg_add_cancel _)
    have hE2 : _root_.ExteriorAlgebra.ι (ℤ ⧸ I) e₀ * _root_.ExteriorAlgebra.ι (ℤ ⧸ I) e₁ +
        _root_.ExteriorAlgebra.ι (ℤ ⧸ I) e₀ * _root_.ExteriorAlgebra.ι (ℤ ⧸ I) e₁ = 0 := by
      simpa [u, v, map_add, map_mul] using congrArg E h2
    have hmap := congrArg (_root_.ExteriorAlgebra.liftAlternating (R := ℤ ⧸ I) F) hE2
    rw [map_add, hdet, map_zero, one_add_one_eq_two] at hmap
    have hmem : (2 : ℤ) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hmap
    rw [Ideal.mem_span_singleton] at hmem; omega
  exact ⟨u, v, hu_mem, hv_mem, hanti, huv_ne, huv_ne_vu⟩

/-- **Negative vanishing witness**: for the unit sequence `![1]` over `ℤ`, the ideal generated by
`range (Fintype.linearCombination ℤ ![1])` is `⊤`, so every Koszul homology group vanishes. -/
theorem subsingleton_koszul_homology_int_one (k : ℕ) :
    Subsingleton
      ((koszulModuleComplex (Fintype.linearCombination ℤ (![1] : Fin 1 → ℤ)) ℤ).homology k) :=
  koszulModuleComplex.subsingleton_homology_of_range_eq_top
    (by
      rw [Fintype.range_linearCombination, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨(0 : Fin 1), rfl⟩)
    k

end Witnesses

end KoszulComplex

end
