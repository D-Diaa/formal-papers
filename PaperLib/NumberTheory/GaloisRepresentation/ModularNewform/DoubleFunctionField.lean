module

public import Mathlib.Algebra.Module.End
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Parameter
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
public import TauCeti.RingTheory.LaurentSeries.Basic

import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.GeometricDegree
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated

/-!
# Transcendental Constant Field Extensions and the Double Function Field

Let `Ω` be an algebraically closed field, `F / Ω` an algebraic function field of one variable,
and `K / Ω` an arbitrary (possibly transcendental) field extension. This module develops the
double function field `DoubleField Ω K F := FractionRing (K ⊗[Ω] F)` viewed over `K`:

1. `IsDomain (K ⊗[Ω] F)`, `IsFunctionField K (DoubleField Ω K F)`, preservation of degrees over
   transcendental parameters, and swap symmetry `swapDF`.
2. Unique rational constant places `constPlace K hF Q` (via Laurent series embeddings
   `DoubleField Ω K F →+* LaurentSeries K`), constant conorm `constConorm K hF`, preservation
   of degrees, principal divisors, Riemann–Roch spaces (`L(Con D) = K · L(D)`), dimensions,
   exactness of constants (`IsIntegrallyClosedIn K (DoubleField Ω K F)`), and genus invariance
   (`genus K (DoubleField Ω K F) = genus Ω F`).
3. Dedekind structure of `K ⊗[Ω] F`, bijection `NonConstPlace Ω K F ≃ HeightOneSpectrum (K ⊗[Ω] F)`,
   factor-swap symmetry `swapNonConstPlace : NonConstPlace Ω M F ≃ NonConstPlace Ω F M`, left and
   right degrees `leftDeg`, `rightDeg`, and the prime correspondence field `PrimeCorrField v`.

## References
* M. Deuring, *Arithmetische Theorie der Korrespondenzen algebraischer Funktionenkörper I*,
  J. Reine Angew. Math. **177** (1937), 161–191.
* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField IntermediateField.algebraAdjoinAdjoin
  LaurentSeries TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

universe u

/-! ### 1. Double Function Fields and Swap Symmetry -/

section DoubleFieldBasics

/-- Degree-zero Picard group `Pic⁰(F / k)` as `(Divisor.degreeClass hF).ker`. -/
noncomputable abbrev PicZero {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) :=
  (Divisor.degreeClass hF).ker

/-- The double function field `Frac(K ⊗[Ω] F)`, viewed as a `K`-algebra via the left factor. -/
abbrev DoubleField (Ω K F : Type u) [Field Ω] [Field K] [Field F]
    [Algebra Ω K] [Algebra Ω F] : Type u :=
  FractionRing (K ⊗[Ω] F)

/-- Canonical right-factor `Ω`-algebra homomorphism `F →ₐ[Ω] DoubleField Ω K F`. -/
@[expose] noncomputable def includeRightDF (Ω K F : Type u) [Field Ω] [Field K] [Field F]
    [Algebra Ω K] [Algebra Ω F] : F →ₐ[Ω] DoubleField Ω K F :=
  (IsScalarTower.toAlgHom Ω (K ⊗[Ω] F) (DoubleField Ω K F)).comp
    Algebra.TensorProduct.includeRight

/-- Canonical left-factor `Ω`-algebra homomorphism `K →ₐ[Ω] DoubleField Ω K F`. -/
@[expose] noncomputable def includeLeftDF (Ω K F : Type u) [Field Ω] [Field K] [Field F]
    [Algebra Ω K] [Algebra Ω F] : K →ₐ[Ω] DoubleField Ω K F :=
  IsScalarTower.toAlgHom Ω K (DoubleField Ω K F)

@[simp]
theorem includeLeftDF_apply (Ω K F : Type u) [Field Ω] [Field K] [Field F]
    [Algebra Ω K] [Algebra Ω F] (c : K) :
    includeLeftDF Ω K F c = algebraMap K (DoubleField Ω K F) c := rfl

/-- Pure tensor product formula in `DoubleField Ω K F`. -/
theorem algebraMap_tmul_eq (Ω K F : Type u) [Field Ω] [Field K] [Field F]
    [Algebra Ω K] [Algebra Ω F] (c : K) (f : F) :
    algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) (c ⊗ₜ[Ω] f) =
      algebraMap K (DoubleField Ω K F) c * includeRightDF Ω K F f := by
  rw [IsScalarTower.algebraMap_apply K (K ⊗[Ω] F) (DoubleField Ω K F),
    Algebra.TensorProduct.algebraMap_apply]
  change algebraMap (K ⊗[Ω] F) _ (c ⊗ₜ[Ω] f) =
    algebraMap (K ⊗[Ω] F) _ (c ⊗ₜ[Ω] 1) * algebraMap (K ⊗[Ω] F) _ (1 ⊗ₜ[Ω] f)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Swap isomorphism `DoubleField Ω K F ≃ₐ[Ω] DoubleField Ω F K` exchanging left and right
factors. -/
@[expose] noncomputable def swapDF (Ω K F : Type u) [Field Ω] [Field K] [Field F]
    [Algebra Ω K] [Algebra Ω F] :
    DoubleField Ω K F ≃ₐ[Ω] DoubleField Ω F K :=
  let e : (K ⊗[Ω] F) ≃ₐ[Ω] (F ⊗[Ω] K) := Algebra.TensorProduct.comm Ω K F
  AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv) fun c ↦ by
    rw [IsScalarTower.algebraMap_apply Ω (K ⊗[Ω] F) (DoubleField Ω K F),
      IsScalarTower.algebraMap_apply Ω (F ⊗[Ω] K) (DoubleField Ω F K),
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg (algebraMap (F ⊗[Ω] K) (DoubleField Ω F K)) (e.commutes c)

theorem swapDF_includeLeft (Ω K F : Type u) [Field Ω] [Field K] [Field F]
    [Algebra Ω K] [Algebra Ω F] (x : K) :
    swapDF Ω K F (includeLeftDF Ω K F x) = includeRightDF Ω F K x := by
  change IsFractionRing.ringEquivOfRingEquiv (Algebra.TensorProduct.comm Ω K F).toRingEquiv
    (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) (x ⊗ₜ[Ω] 1)) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl

@[simp]
theorem swapDF_includeRight (Ω K F : Type u) [Field Ω] [Field K] [Field F]
    [Algebra Ω K] [Algebra Ω F] (y : F) :
    swapDF Ω K F (includeRightDF Ω K F y) = includeLeftDF Ω F K y := by
  change IsFractionRing.ringEquivOfRingEquiv (Algebra.TensorProduct.comm Ω K F).toRingEquiv
    (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) (1 ⊗ₜ[Ω] y)) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl

@[simp]
theorem swapDF_symm (Ω K F : Type u) [Field Ω] [Field K] [Field F]
    [Algebra Ω K] [Algebra Ω F] [IsDomain (K ⊗[Ω] F)] [IsDomain (F ⊗[Ω] K)] :
    (swapDF Ω K F).symm = swapDF Ω F K := by
  ext z; apply (swapDF Ω K F).injective; rw [AlgEquiv.apply_symm_apply]
  have hinv : ∀ u : F ⊗[Ω] K,
      swapDF Ω K F (swapDF Ω F K (algebraMap (F ⊗[Ω] K) (DoubleField Ω F K) u)) =
        algebraMap (F ⊗[Ω] K) (DoubleField Ω F K) u := fun u ↦ by
    change IsFractionRing.ringEquivOfRingEquiv (Algebra.TensorProduct.comm Ω K F).toRingEquiv
      (IsFractionRing.ringEquivOfRingEquiv (Algebra.TensorProduct.comm Ω F K).toRingEquiv
        (algebraMap (F ⊗[Ω] K) (DoubleField Ω F K) u)) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    refine congrArg (algebraMap (F ⊗[Ω] K) (DoubleField Ω F K)) ?_
    induction u using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  induction z using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, b⟩
    change Localization.mk a b = swapDF Ω K F (swapDF Ω F K (Localization.mk a b))
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div, map_div₀, map_div₀, hinv a, hinv b]

end DoubleFieldBasics

/-! ### 2. Linear Disjointness, Function-Field Structure, and Integral Closure -/

section LocalRightAlgebra

variable {Ω K F : Type u} [Field Ω] [Field K] [Field F] [Algebra Ω K] [Algebra Ω F]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

private theorem linearDisjoint_doubleField [IsDomain (K ⊗[Ω] F)] :
    (IsScalarTower.toAlgHom Ω K (DoubleField Ω K F)).fieldRange.LinearDisjoint F := by
  set A := K ⊗[Ω] F
  set E := DoubleField Ω K F
  let i := IsScalarTower.toAlgHom Ω A E
  have H := (Subalgebra.LinearDisjoint.include_range Ω K F).map i (IsFractionRing.injective A E)
  rw [IntermediateField.linearDisjoint_iff, AlgHom.fieldRange_toSubalgebra]
  simpa only [← AlgHom.range_comp,
    show i.comp Algebra.TensorProduct.includeLeft = IsScalarTower.toAlgHom Ω K E from
      AlgHom.toRingHom_injective (IsScalarTower.algebraMap_eq K A E).symm,
    show i.comp Algebra.TensorProduct.includeRight = IsScalarTower.toAlgHom Ω F E from
      AlgHom.toRingHom_injective (IsScalarTower.algebraMap_eq F A E).symm] using H

private theorem constantCompositum_doubleField [IsDomain (K ⊗[Ω] F)] :
    constantCompositum F K (DoubleField Ω K F) = ⊤ := by
  set A := K ⊗[Ω] F
  set E := DoubleField Ω K F
  rw [constantCompositum_def]
  have hs : (algebraMap A E).range =
      Subring.closure (Set.range (algebraMap F E) ∪ Set.range (algebraMap K E)) := by
    rw [RingHom.range_eq_map, ← Algebra.TensorProduct.closure_range_union_range_eq_top Ω K F,
      RingHom.map_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp,
      show (algebraMap A E) ∘ (Algebra.TensorProduct.includeLeft : K →ₐ[Ω] A) = algebraMap K E
        from funext fun x ↦ (IsScalarTower.algebraMap_apply K A E x).symm,
      show (algebraMap A E) ∘ (Algebra.TensorProduct.includeRight : F →ₐ[Ω] A) = algebraMap F E
        from funext fun x ↦ (IsScalarTower.algebraMap_apply F A E x).symm, Set.union_comm]
  apply IntermediateField.toSubfield_injective
  rw [IntermediateField.adjoin_toSubfield,
    ← IsFractionRing.ringHom_fieldRange_eq_of_comp_eq_of_range_eq
      (f := RingHom.id E) (g := algebraMap A E) rfl hs]
  exact RingHom.fieldRange_eq_top_iff.mpr Function.surjective_id

/-- `DoubleField Ω K F` is a one-variable algebraic function field over `K`. -/
theorem isFunctionField_doubleField (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] :
    IsFunctionField K (DoubleField Ω K F) :=
  hF.of_constantCompositum_eq_top_of_linearDisjoint linearDisjoint_doubleField
    constantCompositum_doubleField

/-- Extending constants to `DoubleField Ω K F` preserves the degree over a transcendental
parameter `x ∈ F`. -/
theorem finrank_over_adjoin_simple_doubleField [IsDomain (K ⊗[Ω] F)] (x : F)
    [FiniteDimensional Ω⟮x⟯ F] :
    Module.finrank K⟮includeRightDF Ω K F x⟯ (DoubleField Ω K F) = Module.finrank Ω⟮x⟯ F :=
  finrank_over_adjoin_simple_eq_of_linearDisjoint linearDisjoint_doubleField
    constantCompositum_doubleField x

/-- Transcendental elements of `F / Ω` remain transcendental over `K` in `DoubleField Ω K F`. -/
theorem transcendental_includeRightDF [IsDomain (K ⊗[Ω] F)] {x : F}
    (hx : Transcendental Ω x) : Transcendental K (includeRightDF Ω K F x) := by
  have hli :=
    (linearDisjoint_doubleField (Ω := Ω) (K := K) (F := F)).linearIndependent_algebraMap_comp
    (show LinearIndependent Ω (fun n : ℕ ↦ x ^ n) by
      rw [linearIndependent_iff']
      intro s g hsum i hi
      let p : Polynomial Ω := ∑ j ∈ s, Polynomial.monomial j (g j)
      have hp : Polynomial.aeval x p = 0 := by
        simpa [p, Polynomial.aeval_monomial, Algebra.smul_def] using hsum
      have hp0 : p = 0 := transcendental_iff.mp hx p hp
      have hc : p.coeff i = g i := by
        rw [← Polynomial.lcoeff_apply, show p = ∑ j ∈ s, Polynomial.monomial j (g j) from rfl,
          map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
        rw [Finset.sum_ite_eq', ite_eq_left hi]
      rw [← hc, hp0, Polynomial.coeff_zero])
  rw [transcendental_iff]
  intro p hp
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n ∈ p.support
  · have hsum : ∑ i ∈ p.support, p.coeff i • (algebraMap F (DoubleField Ω K F) (x ^ i)) = 0 := by
      have h1 : Polynomial.aeval (includeRightDF Ω K F x) p =
          ∑ i ∈ p.support, p.coeff i • (algebraMap F (DoubleField Ω K F) (x ^ i)) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, map_pow]
        rfl
      rw [← h1]
      exact hp
    exact linearIndependent_iff'.mp hli p.support (fun i ↦ p.coeff i) hsum n hn
  · exact Polynomial.notMem_support_iff.mp hn

/-- Any `Ω`-linearly independent family in `F` stays `K`-linearly independent in
`DoubleField Ω K F`. -/
theorem linearIndependent_includeRightDF [IsDomain (K ⊗[Ω] F)] {ι : Type*} {v : ι → F}
    (hv : LinearIndependent Ω v) :
    LinearIndependent K (fun i ↦ includeRightDF Ω K F (v i)) :=
  (linearDisjoint_doubleField (Ω := Ω) (K := K) (F := F)).linearIndependent_algebraMap_comp hv

private theorem trace_and_dualBasis_eq_of_basis_map {K₁ K₂ F₁ F₂ : Type u} [Field K₁] [Field K₂]
    [Field F₁] [Field F₂] [Algebra K₁ F₁] [Algebra K₂ F₂] [FiniteDimensional K₁ F₁]
    [FiniteDimensional K₂ F₂] [Algebra.IsSeparable K₁ F₁] [Algebra.IsSeparable K₂ F₂]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b₁ : Module.Basis ι K₁ F₁)
    (b₂ : Module.Basis ι K₂ F₂) (φ : F₁ →+* F₂) (ψ : K₁ →+* K₂)
    (hcomm : ∀ c : K₁, algebraMap K₂ F₂ (ψ c) = φ (algebraMap K₁ F₁ c))
    (hφb : ∀ i, b₂ i = φ (b₁ i)) (i : ι) :
    (Algebra.traceForm K₂ F₂).dualBasis (traceForm_nondegenerate K₂ F₂) b₂ i =
      φ ((Algebra.traceForm K₁ F₁).dualBasis (traceForm_nondegenerate K₁ F₁) b₁ i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have htr : ∀ u : F₁, Algebra.trace K₂ F₂ (φ u) = ψ (Algebra.trace K₁ F₁ u) := fun u ↦ by
    rw [Algebra.trace_eq_matrix_trace b₂, Algebra.trace_eq_matrix_trace b₁]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : φ u * b₂ j = ∑ k, ψ (b₁.repr (u * b₁ j) k) • b₂ k := by
      rw [hφb j, ← map_mul]
      conv_lhs => rw [← b₁.sum_repr (u * b₁ j)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm, hφb k]
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hmul, map_sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, b₂.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro k _ hkj
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, b₂.repr_self,
        Finsupp.single_eq_of_ne hkj.symm, smul_eq_mul, mul_zero]
    · intro h; exact (h (Finset.mem_univ j)).elim
  refine sub_eq_zero.mp ((traceForm_nondegenerate K₂ F₂).1 _ fun z ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ← b₂.sum_repr z]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  rw [LinearMap.BilinForm.apply_dualBasis_left, Algebra.traceForm_apply, hφb j, ← map_mul, htr]
  have hbij : Algebra.trace K₁ F₁
      ((Algebra.traceForm K₁ F₁).dualBasis (traceForm_nondegenerate K₁ F₁) b₁ i * b₁ j) =
      if j = i then 1 else 0 := by
    simpa [Algebra.traceForm_apply] using
      (Algebra.traceForm K₁ F₁).apply_dualBasis_left (traceForm_nondegenerate K₁ F₁) b₁ i j
  rw [hbij]; split_ifs <;> simp

private theorem integralClosure_le_span_dualBasis_aux {A K₀ L : Type u} [CommRing A] [Field K₀]
    [Field L] [IsIntegrallyClosed A] [Algebra A K₀] [Algebra A L] [Algebra K₀ L]
    [IsScalarTower A K₀ L] [IsFractionRing A K₀] [FiniteDimensional K₀ L]
    [Algebra.IsSeparable K₀ L] {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι K₀ L)
    (hb : ∀ i, IsIntegral A (b i)) {w : L} (hw : w ∈ integralClosure A L) :
    w ∈ Submodule.span A
      (Set.range <| (Algebra.traceForm K₀ L).dualBasis (traceForm_nondegenerate K₀ L) b) :=
  integralClosure_le_span_dualBasis b hb hw

/-- Every element of `DoubleField Ω K F` integral over `K[includeRightDF x]` (for a separating
transcendental `x ∈ F`) lies in the image of `K ⊗[Ω] F`. -/
theorem mem_range_algebraMap_of_isIntegral_adjoin [IsDomain (K ⊗[Ω] F)]
    {x : F} (hx : Transcendental Ω x) [FiniteDimensional Ω⟮x⟯ F] [Algebra.IsSeparable Ω⟮x⟯ F]
    {w : DoubleField Ω K F}
    (hw : w ∈ integralClosure (Algebra.adjoin K {includeRightDF Ω K F x}) (DoubleField Ω K F)) :
    w ∈ (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F)).range := by
  classical
  let E := DoubleField Ω K F
  let R := Algebra.adjoin Ω ({x} : Set F)
  let RK := Algebra.adjoin K ({includeRightDF Ω K F x} : Set E)
  have hxK : Transcendental K (includeRightDF Ω K F x) := transcendental_includeRightDF hx
  have hfinE : FiniteDimensional K⟮includeRightDF Ω K F x⟯ E := by
    have hEq := finrank_over_adjoin_simple_doubleField (Ω := Ω) (K := K) x
    have hpos : 0 < Module.finrank Ω⟮x⟯ F := Module.finrank_pos
    exact Module.finite_of_finrank_pos (hEq.symm ▸ hpos)
  have hPID_RK : IsPrincipalIdealRing RK :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental K _ hxK).surjective
  have hIC_RK : IsIntegrallyClosed RK := inferInstance
  obtain ⟨s, b, hb_int⟩ := FiniteDimensional.exists_is_basis_integral R Ω⟮x⟯ F
  let bC := constantExtensionBasisOfLinearDisjoint
    (linearDisjoint_doubleField (Ω := Ω) (K := K) (F := F))
    constantCompositum_doubleField Ω⟮x⟯ b
  have hsub : (constantCompositum Ω⟮x⟯ K E).toSubfield = K⟮includeRightDF Ω K F x⟯.toSubfield :=
    constantCompositum_adjoin_simple_toSubfield (k := Ω) (K := K) (F := F) (F' := E) x
  let eC : (IntermediateField.adjoin K (Set.range (algebraMap Ω⟮x⟯ E))) ≃+*
      K⟮includeRightDF Ω K F x⟯ :=
    RingEquiv.subfieldCongr ((IntermediateField.constantCompositum_toSubfield Ω⟮x⟯).symm.trans hsub)
  let b' : Module.Basis s K⟮includeRightDF Ω K F x⟯ E :=
    bC.mapCoeffs eC (fun _ _ ↦ rfl)
  have hb'_apply : ∀ i, b' i = includeRightDF Ω K F (b i) := fun i ↦
    (bC.mapCoeffs_apply eC (fun _ _ ↦ rfl) i).trans
      (constantExtensionBasisOfLinearDisjoint_apply _ _ _ _ i)
  have hmem_Kx : ∀ y : Ω⟮x⟯, algebraMap F E (y : F) ∈ K⟮includeRightDF Ω K F x⟯.toSubfield :=
    fun y ↦ by
      rw [← hsub]
      exact (constantCompositum Ω⟮x⟯ K E).algebraMap_mem y
  let ιC : Ω⟮x⟯ →+* K⟮includeRightDF Ω K F x⟯ :=
    ((algebraMap F E).comp (algebraMap Ω⟮x⟯ F)).codRestrict K⟮includeRightDF Ω K F x⟯.toSubring
      hmem_Kx
  have hcompC : (algebraMap K⟮includeRightDF Ω K F x⟯ E).comp ιC =
      (algebraMap F E).comp (algebraMap Ω⟮x⟯ F) := by ext y; rfl
  have hsepE : Algebra.IsSeparable K⟮includeRightDF Ω K F x⟯ E := by
    have hsep_bi : ∀ i, b' i ∈ separableClosure K⟮includeRightDF Ω K F x⟯ E := fun i ↦ by
      rw [mem_separableClosure_iff, hb'_apply i]
      have hfsep : (minpoly Ω⟮x⟯ (b i)).Separable := Algebra.IsSeparable.isSeparable Ω⟮x⟯ (b i)
      have hmin_dvd : minpoly K⟮includeRightDF Ω K F x⟯ (algebraMap F E (b i)) ∣
          (minpoly Ω⟮x⟯ (b i)).map ιC := by
        apply minpoly.dvd
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcompC, ← Polynomial.hom_eval₂]
        have hev : Polynomial.eval₂ (algebraMap Ω⟮x⟯ F) (b i) (minpoly Ω⟮x⟯ (b i)) = 0 :=
          minpoly.aeval Ω⟮x⟯ (b i)
        rw [hev, map_zero]
      exact (hfsep.map).of_dvd hmin_dvd
    refine ⟨fun z ↦ ?_⟩
    rw [← mem_separableClosure_iff, ← b'.sum_repr z]
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def]
    exact mul_mem ((separableClosure K⟮includeRightDF Ω K F x⟯ E).algebraMap_mem _) (hsep_bi i)
  have hb'_int : ∀ i, IsIntegral RK (b' i) := fun i ↦ by
    rw [hb'_apply i]
    let ιR : R →+* RK :=
      ((algebraMap F E).comp R.val.toRingHom).codRestrict RK.toSubring fun y ↦ by
        obtain ⟨y, hy⟩ := y
        induction hy using Algebra.adjoin_induction with
        | mem u hu =>
          rcases Set.mem_singleton_iff.mp hu with rfl
          exact Algebra.self_mem_adjoin_singleton K _
        | algebraMap c =>
          change algebraMap F E (algebraMap Ω F c) ∈ RK
          rw [← IsScalarTower.algebraMap_apply Ω F E, IsScalarTower.algebraMap_apply Ω K E]
          exact RK.algebraMap_mem _
        | add _ _ _ _ h1 h2 => simpa using add_mem h1 h2
        | mul _ _ _ _ h1 h2 => simpa using mul_mem h1 h2
    obtain ⟨p, hp_monic, hp_eval⟩ := hb_int i
    refine ⟨p.map ιR, hp_monic.map ιR, ?_⟩
    have hcomp : (algebraMap RK E).comp ιR = (algebraMap F E).comp (algebraMap R F) := by
      ext y; rfl
    rw [Polynomial.eval₂_map, hcomp]
    change Polynomial.eval₂ ((algebraMap F E).comp (algebraMap R F)) (algebraMap F E (b i)) p = 0
    rw [← Polynomial.hom_eval₂]
    have hev : Polynomial.eval₂ (algebraMap R F) (b i) p = 0 := hp_eval
    rw [hev, map_zero]
  let bd := (Algebra.traceForm Ω⟮x⟯ F).dualBasis (traceForm_nondegenerate Ω⟮x⟯ F) b
  let bd' := (Algebra.traceForm K⟮includeRightDF Ω K F x⟯ E).dualBasis
    (traceForm_nondegenerate K⟮includeRightDF Ω K F x⟯ E) b'
  have hbd'_eq : ∀ i, bd' i = includeRightDF Ω K F (bd i) := fun i ↦
    trace_and_dualBasis_eq_of_basis_map b b' (includeRightDF Ω K F).toRingHom ιC
      (fun c ↦ rfl) hb'_apply i
  have hmem : w ∈ Submodule.span RK (Set.range bd') :=
    integralClosure_le_span_dualBasis_aux (A := RK) (K₀ := K⟮includeRightDF Ω K F x⟯) (L := E)
      b' hb'_int hw
  refine Submodule.span_induction (p := fun y _ ↦ y ∈ (algebraMap (K ⊗[Ω] F) E).range)
    (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; rw [hbd'_eq i]; exact ⟨1 ⊗ₜ[Ω] bd i, rfl⟩)
    (zero_mem _) (fun _ _ _ _ hx hy ↦ add_mem hx hy)
    (fun r _ _ hy ↦ ?_) hmem
  have hr : (r : E) ∈ (algebraMap (K ⊗[Ω] F) E).range := by
    obtain ⟨r, hr⟩ := r
    induction hr using Algebra.adjoin_induction with
    | mem u hu => rcases Set.mem_singleton_iff.mp hu with rfl; exact ⟨1 ⊗ₜ[Ω] x, rfl⟩
    | algebraMap c =>
      exact ⟨c ⊗ₜ[Ω] 1, (IsScalarTower.algebraMap_apply K (K ⊗[Ω] F) E c).symm⟩
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  exact mul_mem hr hy

/-- Representation of any element of `K ⊗[Ω] F` in an `Ω`-basis of `K`. -/
private theorem exists_finsupp_tmul_ofVectorSpace (z : K ⊗[Ω] F) :
    ∃ f : Module.Basis.ofVectorSpaceIndex Ω K →₀ F,
      z = f.sum fun i y ↦ Module.Basis.ofVectorSpace Ω K i ⊗ₜ[Ω] y := by
  classical
  let b := Module.Basis.ofVectorSpace Ω K
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    refine ⟨(b.repr c).mapRange (fun a ↦ algebraMap Ω F a * y) (by simp), ?_⟩
    rw [Finsupp.sum_mapRange_index (by simp)]
    conv_lhs => rw [← b.linearCombination_repr c]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Algebra.smul_def, TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨fx, rfl⟩ := hx
    obtain ⟨fy, rfl⟩ := hy
    refine ⟨fx + fy, ?_⟩
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])]

end LocalRightAlgebra

/-! ### 3. Constant Places, Constant Conorm, Riemann–Roch Spaces, and Genus -/

section ConstantPlaces

variable {Ω K F : Type u} [Field Ω] [IsAlgClosed Ω] [Field K] [Field F]
  [Algebra Ω K] [Algebra Ω F]

/-- Over an algebraically closed field `Ω`, any function field `F / Ω` is geometrically reduced
with exact constant field `Ω`, so `K ⊗[Ω] F` is an integral domain for every extension `K / Ω`. -/
theorem isDomain_tensorProduct_of_isAlgClosed (hF : IsFunctionField Ω F) :
    IsDomain (K ⊗[Ω] F) := by
  have hex : IsIntegrallyClosedIn Ω F := isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hsep
  have _ : Algebra.IsGeometricallyReduced Ω F := isGeometricallyReduced_of_separating hx
  have _ : IsDomain (F ⊗[Ω] K) := isDomain_tensorProduct_of_isGeometricallyReduced hex K
  exact (Algebra.TensorProduct.comm Ω K F).toRingEquiv.isDomain_iff.mpr inferInstance

/-- Tensor-to-Laurent ring embedding `K ⊗[Ω] F →+* LaurentSeries K` at a place `Q` of `F / Ω`
with uniformizer `t`. -/
noncomputable def tensorToLaurent (hF : IsFunctionField Ω F) (Q : Place Ω F) {t : F}
    (ht : Q.ord t = 1) : (K ⊗[Ω] F) →+* LaurentSeries K :=
  let hQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  let φ : F →+* LaurentSeries K :=
    (HahnSeries.mapRingHom (algebraMap Ω K)).comp (Q.laurentSeriesExpansion hQ ht).toRingHom
  let ψ : K →+* LaurentSeries K := algebraMap K (LaurentSeries K)
  have hφΩ : ∀ c : Ω, φ (algebraMap Ω F c) = ψ (algebraMap Ω K c) := fun c ↦ by
    ext n
    simp only [φ, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, HahnSeries.mapRingHom_apply, HahnSeries.map_coeff]
    rw [← mul_one (algebraMap Ω (LaurentSeries Ω) c),
      ← mul_one (algebraMap K (LaurentSeries K) (algebraMap Ω K c)),
      TauCeti.LaurentSeries.coeff_algebraMap_mul, TauCeti.LaurentSeries.coeff_algebraMap_mul,
      HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  let bilin : K →ₗ[Ω] F →ₗ[Ω] LaurentSeries K :=
    { toFun := fun c ↦
        { toFun := fun f ↦ ψ c * φ f
          map_add' := fun f₁ f₂ ↦ by rw [map_add, mul_add]
          map_smul' := fun a f ↦ by
            ext n
            simp only [Algebra.smul_def, map_mul, RingHom.id_apply, hφΩ, ψ,
              TauCeti.LaurentSeries.coeff_algebraMap_mul, HahnSeries.coeff_smul]
            ring }
      map_add' := fun c₁ c₂ ↦ by ext f; simp [map_add, add_mul]
      map_smul' := fun a c ↦ by
        ext f n
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, map_mul,
          LinearMap.smul_apply, RingHom.id_apply, ψ, HahnSeries.coeff_smul]
        rw [mul_assoc, TauCeti.LaurentSeries.coeff_algebraMap_mul,
          TauCeti.LaurentSeries.coeff_algebraMap_mul] }
  let lin : (K ⊗[Ω] F) →ₗ[Ω] LaurentSeries K := TensorProduct.lift bilin
  { toFun := lin
    map_one' := by
      change lin (1 ⊗ₜ[Ω] 1) = 1
      simp [lin, bilin, ψ, φ]
    map_mul' := fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul c₁ f₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul c₂ f₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          simp only [lin, TensorProduct.lift.tmul, bilin, LinearMap.coe_mk, AddHom.coe_mk,
            map_mul]
          ring
        | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
      | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
    map_zero' := lin.map_zero
    map_add' := lin.map_add }

@[simp]
theorem tensorToLaurent_tmul (hF : IsFunctionField Ω F) (Q : Place Ω F) {t : F}
    (ht : Q.ord t = 1) (c : K) (f : F) :
    tensorToLaurent (K := K) hF Q ht (c ⊗ₜ[Ω] f) =
      algebraMap K (LaurentSeries K) c *
        HahnSeries.mapRingHom (algebraMap Ω K)
          (Q.laurentSeriesExpansion
            (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) ht f) := by
  simp [tensorToLaurent]

theorem tensorToLaurent_injective (hF : IsFunctionField Ω F) (Q : Place Ω F) {t : F}
    (ht : Q.ord t = 1) : Function.Injective (tensorToLaurent (K := K) hF Q ht) := by
  classical
  let hQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  let φ : F →ₐ[Ω] LaurentSeries Ω := Q.laurentSeriesExpansion hQ ht
  let b := Module.Basis.ofVectorSpace Ω K
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨f, rfl⟩ := exists_finsupp_tmul_ofVectorSpace (Ω := Ω) (K := K) (F := F) z
  have hcoeff : ∀ (n : ℤ) (i : Module.Basis.ofVectorSpaceIndex Ω K),
      (φ (f i)).coeff n = 0 := fun n i ↦ by
    have h0 : (tensorToLaurent (K := K) hF Q ht (f.sum fun j y ↦ b j ⊗ₜ[Ω] y)).coeff n = 0 := by
      rw [hz, HahnSeries.coeff_zero]
    rw [Finsupp.sum, map_sum, HahnSeries.coeff_sum] at h0
    have hsum : ∑ j ∈ f.support, (φ (f j)).coeff n • b j = 0 := by
      simpa only [tensorToLaurent_tmul, TauCeti.LaurentSeries.coeff_algebraMap_mul,
        HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, Algebra.smul_def, mul_comm] using h0
    by_cases hi : i ∈ f.support
    · exact linearIndependent_iff'.mp b.linearIndependent f.support
        (fun j ↦ (φ (f j)).coeff n) hsum i hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  have hf0 : ∀ i, f i = 0 := fun i ↦ by
    apply φ.injective
    ext n
    simpa using hcoeff n i
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hf0 i, TensorProduct.tmul_zero]

/-- Extension of `tensorToLaurent` to `DoubleField Ω K F →+* LaurentSeries K`. -/
@[expose] noncomputable def doubleToLaurent (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (Q : Place Ω F) {t : F} (ht : Q.ord t = 1) : DoubleField Ω K F →+* LaurentSeries K :=
  IsFractionRing.lift (tensorToLaurent_injective (K := K) hF Q ht)

@[simp]
theorem doubleToLaurent_algebraMap (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (Q : Place Ω F) {t : F} (ht : Q.ord t = 1) (z : K ⊗[Ω] F) :
    doubleToLaurent (K := K) hF Q ht (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) z) =
      tensorToLaurent (K := K) hF Q ht z :=
  IsFractionRing.lift_algebraMap _ z

@[simp]
theorem doubleToLaurent_includeLeft (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (Q : Place Ω F) {t : F} (ht : Q.ord t = 1) (c : K) :
    doubleToLaurent (K := K) hF Q ht (algebraMap K (DoubleField Ω K F) c) =
      algebraMap K (LaurentSeries K) c := by
  rw [IsScalarTower.algebraMap_apply K (K ⊗[Ω] F) (DoubleField Ω K F),
    Algebra.TensorProduct.algebraMap_apply, doubleToLaurent_algebraMap, tensorToLaurent_tmul]
  simp

@[simp]
theorem doubleToLaurent_includeRight (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (Q : Place Ω F) {t : F} (ht : Q.ord t = 1) (f : F) :
    doubleToLaurent (K := K) hF Q ht (includeRightDF Ω K F f) =
      HahnSeries.mapRingHom (algebraMap Ω K)
        (Q.laurentSeriesExpansion
          (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) ht f) := by
  change doubleToLaurent hF Q ht (algebraMap (K ⊗[Ω] F) _ (1 ⊗ₜ[Ω] f)) = _
  rw [doubleToLaurent_algebraMap, tensorToLaurent_tmul, map_one, one_mul]

/-- The unique constant place of `DoubleField Ω K F / K` lying over `Q : Place Ω F`. -/
@[expose] noncomputable def constPlace (K' : Type u) [Field K'] [Algebra Ω K']
    (hF : IsFunctionField Ω F) [IsDomain (K' ⊗[Ω] F)] (Q : Place Ω F) :
    Place K' (DoubleField Ω K' F) :=
  let t := (Q.exists_ne_zero_ord_eq 1).choose
  let ht : Q.ord t = 1 := (Q.exists_ne_zero_ord_eq 1).choose_spec.2
  let ι := doubleToLaurent (K := K') hF Q ht
  let w : Valuation (LaurentSeries K') ℤᵐ⁰ := Valued.v
  { valuation := w.comap ι
    valuation_surjective := fun γ ↦ by
      rcases eq_or_ne γ 0 with rfl | hγ
      · exact ⟨0, map_zero _⟩
      · obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
        refine ⟨includeRightDF Ω K' F t ^ (-Multiplicative.toAdd m), ?_⟩
        simp only [Valuation.comap_apply, map_zpow₀, ι, doubleToLaurent_includeRight,
          Place.laurentSeriesExpansion_uniformizer]
        have hsingle :
            HahnSeries.mapRingHom (algebraMap Ω K') (HahnSeries.single (1 : ℤ) (1 : Ω)) =
              HahnSeries.single (1 : ℤ) (1 : K') := by
          ext k
          simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, HahnSeries.coeff_single]
          split_ifs <;> simp
        change w (HahnSeries.mapRingHom (algebraMap Ω K') (HahnSeries.single (1 : ℤ) (1 : Ω))) ^
            (-Multiplicative.toAdd m) = _
        rw [hsingle]
        have hv : w (HahnSeries.single (1 : ℤ) (1 : K')) = WithZero.exp (-1) := by
          simpa using (_root_.LaurentSeries.valuation_single_zpow (K := K') 1)
        rw [hv, ← WithZero.exp_zsmul, smul_eq_mul]
        simp [WithZero.exp]
    isTrivialOn := ⟨fun c hc ↦ by
      simp only [Valuation.comap_apply, ι, doubleToLaurent_includeLeft]
      have hne : algebraMap K' (LaurentSeries K') c ≠ 0 := (map_ne_zero _).mpr hc
      rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hne]
      have hord : (algebraMap K' (LaurentSeries K') c).order = 0 := by
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
          HahnSeries.order_C]
      rw [hord, neg_zero, WithZero.exp_zero]⟩ }

@[simp]
theorem constPlace_valuation_includeRight (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (Q : Place Ω F) (f : F) :
    (constPlace K hF Q).valuation (includeRightDF Ω K F f) = Q.valuation f := by
  let t := (Q.exists_ne_zero_ord_eq 1).choose
  let ht : Q.ord t = 1 := (Q.exists_ne_zero_ord_eq 1).choose_spec.2
  change Valued.v (doubleToLaurent (K := K) hF Q ht (includeRightDF Ω K F f)) = Q.valuation f
  rw [doubleToLaurent_includeRight]
  exact (TauCeti.LaurentSeries.valuation_mapRingHom (algebraMap Ω K) _).trans
    (Q.valuation_laurentSeriesExpansion _ ht f)

@[simp]
theorem constPlace_ord_includeRight (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (Q : Place Ω F) (f : F) :
    (constPlace K hF Q).ord (includeRightDF Ω K F f) = Q.ord f := by
  rw [Place.ord_def, Place.ord_def, constPlace_valuation_includeRight]

/-- Every constant place `constPlace K hF Q` is rational over `K` (degree `1`). -/
@[simp]
theorem constPlace_degree (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (Q : Place Ω F) :
    (constPlace K hF Q).degree = 1 := by
  rw [Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one]
  intro z hz
  let t := (Q.exists_ne_zero_ord_eq 1).choose
  let ht : Q.ord t = 1 := (Q.exists_ne_zero_ord_eq 1).choose_spec.2
  let ι := doubleToLaurent (K := K) hF Q ht
  have hz' : Valued.v (ι z) ≤ 1 := (constPlace K hF Q).mem_integers_iff.mp hz
  obtain ⟨g, hg⟩ := (_root_.LaurentSeries.val_le_one_iff_eq_coe K (ι z)).mp hz'
  refine ⟨PowerSeries.constantCoeff g, ?_⟩
  change Valued.v (ι (z - algebraMap K (DoubleField Ω K F) (PowerSeries.constantCoeff g))) < 1
  rw [map_sub, doubleToLaurent_includeLeft, ← hg, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_eq, ← map_sub, TauCeti.LaurentSeries.valuation_coe_lt_one_iff]
  simp

theorem constPlace_injective (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] :
    Function.Injective (constPlace K hF) := fun Q₁ Q₂ h ↦ by
  apply Place.ext
  ext f
  rw [← constPlace_valuation_includeRight (K := K) hF Q₁ f,
    ← constPlace_valuation_includeRight (K := K) hF Q₂ f, h]

/-- Uniqueness of constant places: any place of `DoubleField Ω K F / K` that is nontrivial on `F`
equals `constPlace K hF Q` for a unique `Q : Place Ω F`. -/
theorem exists_constPlace_eq_of_not_mem_integers (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    {v : Place K (DoubleField Ω K F)} {f₀ : F} (hf₀ : includeRightDF Ω K F f₀ ∉ v.integers) :
    ∃ Q : Place Ω F, v = constPlace K hF Q := by
  classical
  have hE : IsFunctionField K (DoubleField Ω K F) := isFunctionField_doubleField hF
  let wF : Valuation F ℤᵐ⁰ := v.valuation.comap (includeRightDF Ω K F).toRingHom
  let A : ValuationSubring F := wF.valuationSubring
  have hΩ : ∀ c : Ω, algebraMap Ω F c ∈ A := fun c ↦ by
    change v.valuation (includeRightDF Ω K F (algebraMap Ω F c)) ≤ 1
    rw [AlgHom.commutes]
    exact v.mem_integers_iff.mp (v.algebraMap_mem_integers _)
  have hA : A ≠ ⊤ := fun htop ↦ hf₀ (by
    have hmem : f₀ ∈ A := by rw [htop]; trivial
    exact v.mem_integers_iff.mpr hmem)
  let Q : Place Ω F := Place.ofValuationSubring hF hΩ hA
  refine ⟨Q, ?_⟩
  obtain ⟨z, hz_eq⟩ := exists_setOf_mem_integers_eq_compl hF (Set.finite_singleton Q)
  have hzQ : z ∉ Q.integers := by
    have : Q ∉ {P : Place Ω F | z ∈ P.integers} := by rw [hz_eq]; simp
    exact this
  have hz_ne : z ≠ 0 := fun h ↦ hzQ (h ▸ Q.integers.zero_mem)
  have hzQ_neg : Q.ord z < 0 := by
    have hnot : ¬ (0 ≤ Q.ord z) := fun h ↦ hzQ (Q.mem_integers_iff_ord_nonneg.mpr h); omega
  have hz_tr : Transcendental Ω z := Valuation.transcendental_of_ne_one Ω z hz_ne
    (ne_of_gt (lt_of_not_ge (fun h ↦ hzQ (Q.mem_integers_iff.mpr h))))
  have _ : FiniteDimensional Ω⟮z⟯ F := hF.finiteDimensional_adjoin hz_tr
  have hz_trK : Transcendental K (includeRightDF Ω K F z) := transcendental_includeRightDF hz_tr
  have _ : FiniteDimensional K⟮includeRightDF Ω K F z⟯ (DoubleField Ω K F) :=
    hE.finiteDimensional_adjoin hz_trK
  let zu : Fˣ := Units.mk0 z hz_ne
  let zuE : (DoubleField Ω K F)ˣ := Units.map (includeRightDF Ω K F : F →* DoubleField Ω K F) zu
  have hzu_val : (zu : F) = z := rfl
  have hzuE_val : (zuE : DoubleField Ω K F) = includeRightDF Ω K F z := rfl
  have hdeg_poleF : Divisor.degree (Divisor.poles hF zu) = -Q.ord z := by
    have hsupp : (Divisor.poles hF zu).support ⊆ {Q} := fun P hP ↦ by
      rw [Finset.mem_singleton]; by_contra hPQ
      have hPz : z ∈ P.integers := by
        have : P ∈ ({Q} : Set (Place Ω F))ᶜ := hPQ; rw [← hz_eq] at this; exact this
      have h0 : 0 ≤ P.ord z := P.mem_integers_iff_ord_nonneg.mp hPz
      have hpos : (Divisor.poles hF zu).coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP
      rw [Divisor.coeff_poles, hzu_val] at hpos; exact hpos (max_eq_right (by omega))
    rw [Divisor.degree_eq_sum_support, Finset.sum_subset hsupp (fun P _ hP ↦ by
      simp [Finsupp.notMem_support_iff.mp hP]), Finset.sum_singleton,
      Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, Nat.cast_one, mul_one]
    change (Divisor.poles hF zu).coeff Q = -Q.ord z
    rw [Divisor.coeff_poles, hzu_val]; exact max_eq_left (by omega)
  have hdeg_poleE : Divisor.degree (Divisor.poles hE zuE) = -Q.ord z := by
    have h1 := Divisor.degree_poles hE zuE (hzuE_val.symm ▸ hz_trK)
    have h2 := Divisor.degree_poles hF zu (hzu_val.symm ▸ hz_tr)
    rw [hzuE_val] at h1; rw [hzu_val] at h2
    rw [h1, finrank_over_adjoin_simple_doubleField z, ← h2, hdeg_poleF]
  have hv_pole : 0 < (Divisor.poles hE zuE).coeff v := by
    have hvz : includeRightDF Ω K F z ∉ v.integers := fun h ↦ hzQ (by
      rw [Place.integers_ofValuationSubring]; exact v.mem_integers_iff.mp h)
    have hvneg : v.ord (includeRightDF Ω K F z) < 0 := by
      have hnot : ¬ (0 ≤ v.ord (includeRightDF Ω K F z)) :=
        fun h ↦ hvz (v.mem_integers_iff_ord_nonneg.mpr h); omega
    rw [Divisor.coeff_poles, hzuE_val]; omega
  by_contra hne
  have hc_mem : constPlace K hF Q ∈ (Divisor.poles hE zuE).support := by
    rw [Finsupp.mem_support_iff]; change (Divisor.poles hE zuE).coeff (constPlace K hF Q) ≠ 0
    rw [Divisor.coeff_poles, hzuE_val, constPlace_ord_includeRight]; omega
  have hv_mem : v ∈ (Divisor.poles hE zuE).support := Finsupp.mem_support_iff.mpr hv_pole.ne'
  have hge : ((Divisor.poles hE zuE).coeff (constPlace K hF Q)) * (constPlace K hF Q).degree +
      ((Divisor.poles hE zuE).coeff v) * v.degree ≤ Divisor.degree (Divisor.poles hE zuE) := by
    rw [Divisor.degree_eq_sum_support]
    have hsub : ({constPlace K hF Q, v} : Finset _) ⊆ (Divisor.poles hE zuE).support := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ hc_mem) fun hx ↦ (Finset.mem_singleton.mp hx) ▸ hv_mem
    have hnonneg : ∀ x ∈ (Divisor.poles hE zuE).support,
        0 ≤ (Divisor.poles hE zuE) x * (x.degree : ℤ) := fun x _ ↦
      mul_nonneg (by
        change 0 ≤ (Divisor.poles hE zuE).coeff x
        rw [Divisor.coeff_poles]; exact le_max_right _ _) (Nat.cast_nonneg _)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ ↦ hnonneg x hx)
    rwa [Finset.sum_pair (Ne.symm hne)] at hle
  have hv_deg : 1 ≤ v.degree :=
    have := v.finiteDimensional_residueField hE; v.one_le_degree
  rw [constPlace_degree, Nat.cast_one, mul_one, hdeg_poleE, Divisor.coeff_poles, hzuE_val,
    constPlace_ord_includeRight, max_eq_left (by omega)] at hge
  nlinarith

/-- A place of `DoubleField Ω K F / K` is a constant place iff it has a pole on `F`. -/
theorem mem_range_constPlace_iff (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (v : Place K (DoubleField Ω K F)) :
    v ∈ Set.range (constPlace K hF) ↔ ∃ f : F, includeRightDF Ω K F f ∉ v.integers := by
  constructor
  · rintro ⟨Q, rfl⟩
    obtain ⟨t, _, ht⟩ := Q.exists_ne_zero_ord_eq 1
    refine ⟨t⁻¹, fun h ↦ ?_⟩
    have h0 := (constPlace K hF Q).mem_integers_iff_ord_nonneg.mp h
    rw [constPlace_ord_includeRight, Q.ord_inv, ht] at h0; omega
  · rintro ⟨f, hf⟩; exact ⟨(exists_constPlace_eq_of_not_mem_integers hF hf).choose,
      (exists_constPlace_eq_of_not_mem_integers hF hf).choose_spec.symm⟩

/-- The constant conorm `Div(F / Ω) →+ Div(DoubleField Ω K F / K)` sending
`Q ↦ constPlace K hF Q`. -/
@[expose] noncomputable def constConorm (K' : Type u) [Field K'] [Algebra Ω K']
    (hF : IsFunctionField Ω F) [IsDomain (K' ⊗[Ω] F)] :
    Divisor Ω F →+ Divisor K' (DoubleField Ω K' F) :=
  Finsupp.mapDomain.addMonoidHom (constPlace K' hF)

@[simp]
theorem constConorm_ofPoint (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (Q : Place Ω F) :
    constConorm K hF (WeilDivisor.ofPoint Q) = WeilDivisor.ofPoint (constPlace K hF Q) := by
  rw [← one_zsmul (WeilDivisor.ofPoint Q), ← WeilDivisor.single_eq_zsmul_ofPoint,
    ← one_zsmul (WeilDivisor.ofPoint (constPlace K hF Q)), ← WeilDivisor.single_eq_zsmul_ofPoint]
  exact Finsupp.mapDomain_single

@[simp]
theorem coeff_constConorm_constPlace (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (D : Divisor Ω F) (Q : Place Ω F) :
    (constConorm K hF D).coeff (constPlace K hF Q) = D.coeff Q :=
  Finsupp.mapDomain_apply_of_injective (constPlace_injective hF) D Q

theorem coeff_constConorm_of_not_mem_range (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (D : Divisor Ω F) {v : Place K (DoubleField Ω K F)} (hv : v ∉ Set.range (constPlace K hF)) :
    (constConorm K hF D).coeff v = 0 :=
  Finsupp.mapDomain_of_notMem_range D v hv

@[simp]
theorem degree_constConorm (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (D : Divisor Ω F) :
    Divisor.degree (constConorm K hF D) = Divisor.degree D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp [h₁, h₂]
  | single Q n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, constConorm_ofPoint,
      Divisor.degree_zsmul, Divisor.degree_zsmul, Divisor.degree_ofPoint,
      Divisor.degree_ofPoint, constPlace_degree,
      Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]

/-- `constConorm` carries principal divisors of `F / Ω` to principal divisors of
`DoubleField Ω K F / K`. -/
theorem constConorm_principal (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (f : Fˣ) :
    constConorm K hF (Divisor.principal hF f) =
      Divisor.principal (isFunctionField_doubleField (K := K) hF)
        (Units.map (includeRightDF Ω K F : F →* DoubleField Ω K F) f) := by
  ext v
  by_cases hv : v ∈ Set.range (constPlace K hF)
  · rcases hv with ⟨Q, rfl⟩
    rw [coeff_constConorm_constPlace, Divisor.coeff_principal, Divisor.coeff_principal,
      Units.coe_map, MonoidHom.coe_ofClass, constPlace_ord_includeRight]
  · rw [coeff_constConorm_of_not_mem_range hF _ hv, Divisor.coeff_principal, Units.coe_map,
      MonoidHom.coe_ofClass]
    have hall : ∀ g : F, includeRightDF Ω K F g ∈ v.integers := by
      by_contra h; push Not at h
      exact hv ((mem_range_constPlace_iff hF v).mpr h)
    have h1 := v.mem_integers_iff_ord_nonneg.mp (hall (f : F))
    have h2 := v.mem_integers_iff_ord_nonneg.mp (hall ((f⁻¹ : Fˣ) : F))
    rw [Units.val_inv_eq_inv_val, map_inv₀, v.ord_inv] at h2
    omega

/-- **`L(constConorm D) = K · L(D)`**: Riemann–Roch spaces commute with arbitrary transcendental
constant field extensions over an algebraically closed base `Ω`. -/
theorem riemannRochSpace_constConorm (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (D : Divisor Ω F) :
    riemannRochSpace (constConorm K hF D) =
      Submodule.span K (includeRightDF Ω K F '' riemannRochSpace D) := by
  classical
  have hE : IsFunctionField K (DoubleField Ω K F) := isFunctionField_doubleField hF
  refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
    let _ := hsep
    have _ : FiniteDimensional Ω⟮x⟯ F := hF.finiteDimensional_adjoin hx
    let S : Finset (Place Ω F) := D.support.filter fun Q ↦ x ∈ Q.integers
    have hval : ∀ Q ∈ S, ∃ c : Ω, Q.valuation (x - algebraMap Ω F c) < 1 := fun Q hQ ↦
      (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one Q).mp
        (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) x (Finset.mem_filter.mp hQ).2
    choose c hc using hval
    let pF : F := ∏ Q ∈ S.attach, (x - algebraMap Ω F (c Q.1 Q.2)) ^ (D.coeff Q.1).toNat
    have hpF_ne : pF ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ ↦ pow_ne_zero _ fun h ↦
      hx (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap _)
    have hw_int : includeRightDF Ω K F pF * z ∈
        integralClosure (Algebra.adjoin K {includeRightDF Ω K F x}) (DoubleField Ω K F) := by
      rw [mem_integralClosure_adjoin_iff hE]
      intro v hvx
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      have hpE_ne : includeRightDF Ω K F pF ≠ 0 := (map_ne_zero _).mpr hpF_ne
      rw [Place.mem_integers_iff_ord_nonneg, v.ord_mul hpE_ne hz0]
      by_cases hv : v ∈ Set.range (constPlace K hF)
      · rcases hv with ⟨Q, rfl⟩
        have hQx : x ∈ Q.integers := by
          rw [Place.mem_integers_iff, ← constPlace_valuation_includeRight (K := K) hF Q x]
          exact (constPlace K hF Q).mem_integers_iff.mp hvx
        have hzQ : -(D.coeff Q) ≤ (constPlace K hF Q).ord z := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz (constPlace K hF Q)
          rwa [coeff_constConorm_constPlace] at this
        have hpQ : D.coeff Q ≤ Q.ord pF := by
          have hfactors : ∀ Q' ∈ S.attach,
              0 ≤ Q.ord ((x - algebraMap Ω F (c Q'.1 Q'.2)) ^ (D.coeff Q'.1).toNat) := fun Q' _ ↦
            Q.mem_integers_iff_ord_nonneg.mp (pow_mem (sub_mem hQx (Q.algebraMap_mem_integers _)) _)
          have hord_prod : Q.ord pF =
              ∑ Q' ∈ S.attach,
                Q.ord ((x - algebraMap Ω F (c Q'.1 Q'.2)) ^ (D.coeff Q'.1).toNat) :=
            Q.ord_prod (s := S.attach)
              (f := fun Q' ↦ (x - algebraMap Ω F (c Q'.1 Q'.2)) ^ (D.coeff Q'.1).toNat)
              fun Q' _ ↦ pow_ne_zero (D.coeff Q'.1).toNat fun h ↦
                hx (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap _)
          rw [hord_prod]
          by_cases hQS : Q ∈ S
          · have hmem : (⟨Q, hQS⟩ : {Q // Q ∈ S}) ∈ S.attach := Finset.mem_attach _ _
            have hle := Finset.single_le_sum hfactors hmem
            have h1 : 1 ≤ Q.ord (x - algebraMap Ω F (c Q hQS)) := by
              have hne' : x - algebraMap Ω F (c Q hQS) ≠ 0 := fun h ↦
                hx (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap _)
              have hpos := (Q.valuation_lt_one_iff_ord_pos hne').mp (hc Q hQS)
              omega
            have hpow : ((D.coeff Q).toNat : ℤ) ≤
                Q.ord ((x - algebraMap Ω F (c Q hQS)) ^ (D.coeff Q).toNat) := by
              rw [Q.ord_pow]; nlinarith
            have htoNat : D.coeff Q ≤ ((D.coeff Q).toNat : ℤ) := Int.self_le_toNat _
            linarith
          · have hD0 : D.coeff Q = 0 := by
              by_contra hne'
              exact hQS (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne', hQx⟩)
            rw [hD0]
            exact Finset.sum_nonneg hfactors
        rw [constPlace_ord_includeRight]
        linarith
      · have hall : ∀ f : F, includeRightDF Ω K F f ∈ v.integers := by
          by_contra h; push Not at h
          exact hv ((mem_range_constPlace_iff hF v).mpr h)
        have h1 : 0 ≤ v.ord (includeRightDF Ω K F pF) :=
          v.mem_integers_iff_ord_nonneg.mp (hall pF)
        have h2 : 0 ≤ v.ord z := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz v
          rwa [coeff_constConorm_of_not_mem_range hF D hv, neg_zero] at this
        linarith
    have hw_mem := mem_range_algebraMap_of_isIntegral_adjoin hx hw_int
    have hz_mem : z ∈ (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F)).range := by
      have hinv : includeRightDF Ω K F pF⁻¹ ∈ (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F)).range :=
        ⟨1 ⊗ₜ[Ω] pF⁻¹, rfl⟩
      have hprod := mul_mem hinv hw_mem
      have heq : includeRightDF Ω K F pF⁻¹ * (includeRightDF Ω K F pF * z) = z := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hpF_ne, map_one, one_mul]
      rwa [heq] at hprod
    obtain ⟨z₀, rfl⟩ := hz_mem
    let b := Module.Basis.ofVectorSpace Ω K
    obtain ⟨f, rfl⟩ := exists_finsupp_tmul_ofVectorSpace (Ω := Ω) (K := K) (F := F) z₀
    have hf_mem : ∀ i, f i ∈ riemannRochSpace D := fun i ↦ by
      rw [mem_riemannRochSpace_iff]
      intro Q
      let t := (Q.exists_ne_zero_ord_eq 1).choose
      let ht : Q.ord t = 1 := (Q.exists_ne_zero_ord_eq 1).choose_spec.2
      let hQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
      rw [← neg_neg (D.coeff Q), ← Place.mem_filtration_iff,
        Q.mem_filtration_iff_forall_laurentCoeff_eq_zero hQ ht]
      intro n hn
      have hzQ : Valued.v (doubleToLaurent (K := K) hF Q ht
          (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) (f.sum fun j y ↦ b j ⊗ₜ[Ω] y))) ≤
            WithZero.exp (D.coeff Q) := by
        have h := (mem_riemannRochSpace_iff.mp hz) (constPlace K hF Q)
        rwa [coeff_constConorm_constPlace] at h
      have hcoeff0 : (doubleToLaurent (K := K) hF Q ht
          (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F)
            (f.sum fun j y ↦ b j ⊗ₜ[Ω] y))).coeff n = 0 := by
        have h' : Valued.v (doubleToLaurent (K := K) hF Q ht
            (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F)
              (f.sum fun j y ↦ b j ⊗ₜ[Ω] y))) ≤ WithZero.exp (-(-(D.coeff Q))) := by
          simpa using hzQ
        exact (_root_.LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).mp h' n hn
      rw [doubleToLaurent_algebraMap, Finsupp.sum, map_sum, HahnSeries.coeff_sum] at hcoeff0
      have hsum : ∑ j ∈ f.support, (Q.laurentSeriesExpansion hQ ht (f j)).coeff n • b j = 0 := by
        simpa only [tensorToLaurent_tmul, TauCeti.LaurentSeries.coeff_algebraMap_mul,
          HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, Algebra.smul_def, mul_comm]
          using hcoeff0
      by_cases hi : i ∈ f.support
      · rw [Place.laurentCoeff_apply]
        exact linearIndependent_iff'.mp b.linearIndependent f.support
          (fun j ↦ (Q.laurentSeriesExpansion hQ ht (f j)).coeff n) hsum i hi
      · simp [Finsupp.notMem_support_iff.mp hi]
    rw [Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [algebraMap_tmul_eq, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f i, hf_mem i, rfl⟩)
  · rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, mem_riemannRochSpace_iff]
    intro v
    by_cases hv : v ∈ Set.range (constPlace K hF)
    · rcases hv with ⟨Q, rfl⟩
      rw [constPlace_valuation_includeRight, coeff_constConorm_constPlace]
      exact mem_riemannRochSpace_iff.mp hf Q
    · rw [coeff_constConorm_of_not_mem_range hF D hv, WithZero.exp_zero]
      have hall : ∀ g : F, includeRightDF Ω K F g ∈ v.integers := by
        by_contra h; push Not at h
        exact hv ((mem_range_constPlace_iff hF v).mpr h)
      exact v.mem_integers_iff.mp (hall f)

/-- `constConorm` preserves Riemann–Roch dimensions: `ℓ(constConorm D) = ℓ(D)`. -/
@[simp]
theorem dim_constConorm (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (D : Divisor Ω F) :
    (constConorm K hF D).dim = D.dim := by
  have _ := finiteDimensional_riemannRochSpace hF D
  let b := Module.finBasis Ω (riemannRochSpace D)
  have hli : LinearIndependent K (fun i ↦ includeRightDF Ω K F (b i)) :=
    linearIndependent_includeRightDF
      (b.linearIndependent.map' (riemannRochSpace D).subtype (Submodule.ker_subtype _))
  have hspan : Submodule.span K (includeRightDF Ω K F '' riemannRochSpace D) =
      Submodule.span K (Set.range fun i ↦ includeRightDF Ω K F (b i)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨f, hf, rfl⟩
      lift f to riemannRochSpace D using hf
      induction b.mem_span f using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => simpa using add_mem hx hy
      | smul a x _ hx =>
        rw [Submodule.coe_smul, Algebra.smul_def, map_mul, AlgHom.commutes]
        change algebraMap K (DoubleField Ω K F) (algebraMap Ω K a) * _ ∈ _
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hx
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨b i, (b i).2, rfl⟩
  rw [Divisor.dim_def, Divisor.dim_def, riemannRochSpace_constConorm, hspan,
    finrank_span_eq_card hli, Fintype.card_fin]

/-- `K` is the exact constant field of `DoubleField Ω K F`. -/
theorem isIntegrallyClosedIn_doubleField (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] :
    IsIntegrallyClosedIn K (DoubleField Ω K F) := by
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun z hz ↦ ?_
  have hz0 : z ∈ riemannRochSpace (0 : Divisor K (DoubleField Ω K F)) := by
    rw [mem_riemannRochSpace_iff]
    intro v
    rw [WeilDivisor.coeff_zero, WithZero.exp_zero, ← v.mem_integers_iff]
    exact v.mem_integers_of_isIntegral (fun c ↦ v.algebraMap_mem_integers c) hz.isIntegral
  rw [show (0 : Divisor K (DoubleField Ω K F)) = constConorm K hF 0 by simp,
    riemannRochSpace_constConorm] at hz0
  have h0 : Submodule.span K (includeRightDF Ω K F '' riemannRochSpace (0 : Divisor Ω F)) ≤
      (Algebra.ofId K (DoubleField Ω K F)).range.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have hfalg : IsAlgebraic Ω f :=
      mem_algebraicClosure_iff.mp ((mem_riemannRochSpace_zero_iff hF).mp hf)
    obtain ⟨c, rfl⟩ :=
      (isIntegrallyClosedIn_iff_forall_isAlgebraic.mp
        (isIntegrallyClosedIn_of_isAlgClosed (k := Ω) (A := F))) f hfalg
    exact ⟨algebraMap Ω K c, by
      change algebraMap K _ (algebraMap Ω K c) = _
      exact ((includeRightDF Ω K F).commutes c).symm⟩
  exact h0 hz0

/-- Extending constants to `DoubleField Ω K F` preserves the genus:
`genus K (DoubleField Ω K F) = genus Ω F`. -/
@[simp]
theorem genus_doubleField (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] :
    genus K (DoubleField Ω K F) = genus Ω F := by
  have hE : IsFunctionField K (DoubleField Ω K F) := isFunctionField_doubleField hF
  have hex : IsIntegrallyClosedIn Ω F := isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have _ := hF.finiteDimensional_adjoin hx
  set z := Units.mk0 x hx.ne_zero
  set B := Divisor.poles hF z
  set B' := constConorm K hF B
  have hdegB : Divisor.degree B = Module.finrank Ω⟮x⟯ F := Divisor.degree_poles hF z hx
  have hdegB' : Divisor.degree B' = Divisor.degree B := degree_constConorm hF B
  have hpos : 0 < Divisor.degree B := by
    rw [hdegB]
    exact_mod_cast Module.finrank_pos
  have hle : genus K (DoubleField Ω K F) ≤ genus Ω F := by
    refine genus_le fun D' ↦ ?_
    obtain ⟨l, hl⟩ : ∃ l : ℕ, Divisor.degree D' + genus K (DoubleField Ω K F) ≤
        l * Divisor.degree B' :=
      ⟨(Divisor.degree D' + genus K (DoubleField Ω K F)).toNat,
        by nlinarith [Int.self_le_toNat (Divisor.degree D' + genus K (DoubleField Ω K F))]⟩
    have hne : riemannRochSpace (l • B' - D') ≠ ⊥ := by
      refine (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hE _).1 ?_
      have := Divisor.degree_add_one_sub_genus_le_dim hE (l • B' - D')
      rw [Divisor.degree_sub, map_nsmul, nsmul_eq_mul] at this
      omega
    have hcomp := Divisor.dim_sub_degree_le_of_riemannRochSpace_ne_bot hE hne
    have hR := Divisor.degree_add_one_sub_dim_le_genus hF (l • B)
    have hdim : (l • B').dim = (l • B).dim := by
      rw [← map_nsmul, dim_constConorm]
    rw [map_nsmul, nsmul_eq_mul] at hcomp hR
    rw [hdegB'] at hcomp
    omega
  refine le_antisymm hle ?_
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF hex
  obtain ⟨l, hl⟩ : ∃ l : ℕ, c ≤ l * Divisor.degree B :=
    ⟨c.toNat, by nlinarith [Int.self_le_toNat c]⟩
  have hgen := hc (l • B) (by rwa [map_nsmul, nsmul_eq_mul])
  have hR := Divisor.degree_add_one_sub_dim_le_genus hE (l • B')
  have hdim : (l • B').dim = (l • B).dim := by rw [← map_nsmul, dim_constConorm]
  rw [map_nsmul, hdegB', hdim, ← map_nsmul] at hR
  exact_mod_cast (by linarith : (genus Ω F : ℤ) ≤ genus K (DoubleField Ω K F))

/-! ### 4. Dedekind Structure of `K ⊗[Ω] F` and Non-Constant Places -/

/-- An element of `DoubleField Ω K F` lies in the image of `K ⊗[Ω] F` if and only if it is
integral at every non-constant place. -/
theorem mem_range_algebraMap_tensorProduct_iff (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (z : DoubleField Ω K F) :
    z ∈ (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F)).range ↔
      ∀ v : Place K (DoubleField Ω K F), v ∉ Set.range (constPlace K hF) → z ∈ v.integers := by
  have hE : IsFunctionField K (DoubleField Ω K F) := isFunctionField_doubleField hF
  constructor
  · rintro ⟨a, rfl⟩ v hv
    have hall : ∀ f : F, includeRightDF Ω K F f ∈ v.integers := by
      by_contra h; push Not at h
      exact hv ((mem_range_constPlace_iff hF v).mpr h)
    induction a using TensorProduct.inductionOn with
    | tmul c f =>
      rw [algebraMap_tmul_eq]
      exact mul_mem (v.algebraMap_mem_integers c) (hall f)
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  · intro hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact zero_mem _
    have hfin : {v : Place K (DoubleField Ω K F) | v.ord z < 0}.Finite :=
      Place.finite_setOf_ord_neg hE z
    let S : Finset (Place Ω F) :=
      (hfin.preimage (constPlace_injective hF).injOn).toFinset
    let D : Divisor Ω F := ∑ Q ∈ S, (-(constPlace K hF Q).ord z) • WeilDivisor.ofPoint Q
    have hzD : z ∈ riemannRochSpace (constConorm K hF D) := by
      rw [mem_riemannRochSpace_iff_neg_le_ord hz0]
      intro v
      by_cases hv : v ∈ Set.range (constPlace K hF)
      · rcases hv with ⟨Q, rfl⟩
        rw [coeff_constConorm_constPlace]
        by_cases hneg : (constPlace K hF Q).ord z < 0
        · have hQS : Q ∈ S := (Set.Finite.mem_toFinset _).mpr hneg
          have hDQ : D.coeff Q = -((constPlace K hF Q).ord z) := by
            change (∑ Q' ∈ S, (-(constPlace K hF Q').ord z) • WeilDivisor.ofPoint Q') Q = _
            rw [Finsupp.finsetSum_apply]
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single Q]
            · change -(constPlace K hF Q).ord z * (WeilDivisor.ofPoint Q).coeff Q = _
              rw [WeilDivisor.coeff_ofPoint_self, mul_one]
            · intro Q' _ hne
              change -(constPlace K hF Q').ord z * (WeilDivisor.ofPoint Q').coeff Q = 0
              rw [WeilDivisor.coeff_ofPoint_of_ne hne.symm, mul_zero]
            · intro hnot; exact (hnot hQS).elim
          linarith
        · have hQnot : Q ∉ S := by simp [S, hneg]
          have hDQ : D.coeff Q = 0 := by
            change (∑ Q' ∈ S, (-(constPlace K hF Q').ord z) • WeilDivisor.ofPoint Q') Q = _
            rw [Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun Q' hQ' ↦ ?_
            have hne : Q ≠ Q' := fun h ↦ hQnot (h ▸ hQ')
            change (-(constPlace K hF Q').ord z) * (WeilDivisor.ofPoint Q').coeff Q = 0
            rw [WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
          omega
      · rw [coeff_constConorm_of_not_mem_range hF D hv, neg_zero]
        exact v.mem_integers_iff_ord_nonneg.mp (hz v hv)
    rw [riemannRochSpace_constConorm] at hzD
    refine Submodule.span_induction
      (p := fun y _ ↦ y ∈ (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F)).range)
      (fun y hy ↦ by obtain ⟨f, _, rfl⟩ := hy; exact ⟨1 ⊗ₜ[Ω] f, rfl⟩)
      (zero_mem _) (fun _ _ _ _ hx hy ↦ add_mem hx hy)
      (fun c _ _ hy ↦ by
        rw [Algebra.smul_def]
        exact mul_mem ⟨c ⊗ₜ[Ω] 1,
          (IsScalarTower.algebraMap_apply K (K ⊗[Ω] F) (DoubleField Ω K F) c).symm⟩ hy) hzD

private theorem isDedekindDomain_of_isLocalization_aux {A B : Type u} [CommRing A] [CommRing B]
    [IsDedekindDomain A] [IsDomain B] [Algebra A B] {M : Submonoid A}
    (hM : M ≤ nonZeroDivisors A) [IsLocalization M B] : IsDedekindDomain B :=
  IsLocalization.isDedekindDomain A hM B

/-- `K ⊗[Ω] F` is a Dedekind domain: it is isomorphic to a localization of the affine Dedekind
model `integralClosure K[x'] (DoubleField Ω K F)` at `O_F \ {0}`. -/
theorem isDedekindDomain_tensorProduct (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] :
    IsDedekindDomain (K ⊗[Ω] F) := by
  set E := DoubleField Ω K F
  have hE : IsFunctionField K E := isFunctionField_doubleField hF
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  set OF := integralClosure (Algebra.adjoin Ω ({x} : Set F)) F
  let _ : CommRing OF := Subalgebra.toCommRing OF
  have hFracOF : IsFractionRing OF F := isFractionRing_integralClosure_adjoin hF hx
  set RK := integralClosure (Algebra.adjoin K ({includeRightDF Ω K F x} : Set E)) E
  let _ : CommRing RK := Subalgebra.toCommRing RK
  have _ : IsDedekindDomain RK := isDedekindDomain_integralClosure_adjoin hE _
  set T := (algebraMap (K ⊗[Ω] F) E).range
  let eT : (K ⊗[Ω] F) ≃+* T :=
    RingEquiv.ofBijective ((algebraMap (K ⊗[Ω] F) E).rangeRestrict)
      ⟨fun a b h ↦ IsFractionRing.injective (K ⊗[Ω] F) E (congrArg Subtype.val h),
        (algebraMap (K ⊗[Ω] F) E).rangeRestrict_surjective⟩
  have hRKT : ∀ w : RK, (w : E) ∈ T := fun w ↦ by
    rw [mem_range_algebraMap_tensorProduct_iff hF]
    intro v hv
    have hx_int : includeRightDF Ω K F x ∈ v.integers := by
      by_contra h
      exact hv ((mem_range_constPlace_iff hF v).mpr ⟨x, h⟩)
    exact (mem_integralClosure_adjoin_iff hE).mp w.2 v hx_int
  let ι : RK →+* (K ⊗[Ω] F) := eT.symm.toRingHom.comp (RK.val.toRingHom.codRestrict T hRKT)
  let _ : Algebra RK (K ⊗[Ω] F) := ι.toAlgebra
  have hι_apply : ∀ w : RK, algebraMap (K ⊗[Ω] F) E (ι w) = (w : E) := fun w ↦
    congrArg Subtype.val (eT.apply_symm_apply ⟨(w : E), hRKT w⟩)
  have hι_inj : Function.Injective ι := fun a b hab ↦ Subtype.ext <| by
    have h := congrArg (algebraMap (K ⊗[Ω] F) E) hab
    rwa [hι_apply, hι_apply] at h
  have _ : FaithfulSMul RK (K ⊗[Ω] F) := (faithfulSMul_iff_algebraMap_injective RK _).mpr hι_inj
  have hOF_RK : ∀ a : OF, includeRightDF Ω K F a ∈ RK := fun a ↦ by
    rw [mem_integralClosure_adjoin_iff hE]
    intro v hvx
    by_cases hv : v ∈ Set.range (constPlace K hF)
    · rcases hv with ⟨Q, rfl⟩
      have hQx : x ∈ Q.integers := by
        rw [Place.mem_integers_iff, ← constPlace_valuation_includeRight (K := K) hF Q x]
        exact (constPlace K hF Q).mem_integers_iff.mp hvx
      have hQa : (a : F) ∈ Q.integers := (mem_integralClosure_adjoin_iff hF).mp a.2 Q hQx
      rw [Place.mem_integers_iff, constPlace_valuation_includeRight]
      exact Q.mem_integers_iff.mp hQa
    · by_contra h
      exact hv ((mem_range_constPlace_iff hF v).mpr ⟨a, h⟩)
  let j : OF →+* RK :=
    ((includeRightDF Ω K F).toRingHom.comp OF.val.toRingHom).codRestrict RK hOF_RK
  let M : Submonoid RK := (nonZeroDivisors OF).map j.toMonoidHom
  have hM_le : M ≤ nonZeroDivisors RK := by
    rintro _ ⟨a, ha, rfl⟩
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    exact mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
      have hval : includeRightDF Ω K F (a : F) = 0 := congrArg Subtype.val h0
      exact ha0 (Subtype.ext ((map_eq_zero _).mp hval))
  have hloc : IsLocalization M (K ⊗[Ω] F) := by
    refine ⟨?_, ?_, fun {a b} h ↦ ⟨1, by simpa using hι_inj h⟩⟩
    · rintro ⟨_, a, ha, rfl⟩
      have haF : (a : F) ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero ha (Subtype.ext h)
      refine isUnit_iff_exists_inv.mpr ⟨1 ⊗ₜ[Ω] (a : F)⁻¹, ?_⟩
      apply IsFractionRing.injective (K ⊗[Ω] F) E
      change algebraMap (K ⊗[Ω] F) E (ι (j a) * (1 ⊗ₜ[Ω] (a : F)⁻¹)) =
        algebraMap (K ⊗[Ω] F) E 1
      rw [map_mul, map_one, hι_apply]
      change includeRightDF Ω K F (a : F) * includeRightDF Ω K F (a : F)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ haF, map_one]
    · intro z
      have hex : ∃ (b : OF) (_ : b ∈ nonZeroDivisors OF),
          includeRightDF Ω K F (b : F) * algebraMap (K ⊗[Ω] F) E z ∈ RK := by
        induction z using TensorProduct.inductionOn with
        | tmul c f =>
          obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors OF) f
          refine ⟨b.1, b.2, ?_⟩
          have hbf : (b.1 : F) * f = (a : F) := by
            simpa [mul_comm, Subalgebra.algebraMap_apply] using hab
          rw [algebraMap_tmul_eq, mul_left_comm, ← map_mul, hbf]
          have hcRK : algebraMap K E c ∈ RK :=
            RK.algebraMap_mem (algebraMap K (Algebra.adjoin K ({includeRightDF Ω K F x} : Set E)) c)
          exact mul_mem hcRK (hOF_RK a)
        | add x y hx hy =>
          obtain ⟨bx, hbx, hrx⟩ := hx; obtain ⟨by_, hby, hry⟩ := hy
          refine ⟨bx * by_, mul_mem hbx hby, ?_⟩
          rw [map_add, mul_add]
          have h1 : includeRightDF Ω K F ((bx * by_ : OF) : F) * algebraMap (K ⊗[Ω] F) E x =
              includeRightDF Ω K F (by_ : F) *
                (includeRightDF Ω K F (bx : F) * algebraMap (K ⊗[Ω] F) E x) := by
            push_cast; rw [map_mul]; ring
          have h2 : includeRightDF Ω K F ((bx * by_ : OF) : F) * algebraMap (K ⊗[Ω] F) E y =
              includeRightDF Ω K F (bx : F) *
                (includeRightDF Ω K F (by_ : F) * algebraMap (K ⊗[Ω] F) E y) := by
            push_cast; rw [map_mul]; ring
          exact h1 ▸ h2 ▸ add_mem (mul_mem (hOF_RK by_) hrx) (mul_mem (hOF_RK bx) hry)
      obtain ⟨b, hb, hr⟩ := hex
      refine ⟨⟨⟨_, hr⟩, ⟨j b, ⟨b, hb, rfl⟩⟩⟩, ?_⟩
      apply IsFractionRing.injective (K ⊗[Ω] F) E
      change algebraMap (K ⊗[Ω] F) E (z * ι (j b)) = algebraMap (K ⊗[Ω] F) E (ι ⟨_, hr⟩)
      rw [map_mul, hι_apply, hι_apply]
      exact mul_comm _ _
  exact isDedekindDomain_of_isLocalization_aux hM_le

end ConstantPlaces

/-- Non-constant places of `DoubleField Ω K F / K` (equivalently places finite on `K ⊗[Ω] F`). -/
abbrev NonConstPlace (Ω K F : Type u) [Field Ω] [Field K] [Field F]
    [Algebra Ω K] [Algebra Ω F] [IsDomain (K ⊗[Ω] F)] : Type u :=
  {v : Place K (DoubleField Ω K F) // ∀ r : K ⊗[Ω] F,
    algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) r ∈ v.integers}

section NonConstPlaces

variable {Ω K F : Type u} [Field Ω] [IsAlgClosed Ω] [Field K] [Field F]
  [Algebra Ω K] [Algebra Ω F]

theorem mem_nonConstPlace_iff (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    (v : Place K (DoubleField Ω K F)) :
    (∀ r : K ⊗[Ω] F, algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) r ∈ v.integers) ↔
      v ∉ Set.range (constPlace K hF) := by
  rw [mem_range_constPlace_iff]; push Not
  refine ⟨fun h f ↦ h (1 ⊗ₜ[Ω] f), fun h r ↦ ?_⟩
  induction r using TensorProduct.inductionOn with
  | tmul c f => rw [algebraMap_tmul_eq]; exact mul_mem (v.algebraMap_mem_integers c) (h f)
  | add _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- Bijection between non-constant places of `DoubleField Ω K F / K` and height-one primes of
the Dedekind domain `K ⊗[Ω] F`. -/
@[expose] noncomputable def nonConstPlaceEquivPrime (hF : IsFunctionField Ω F)
    [IsDomain (K ⊗[Ω] F)] :
    NonConstPlace Ω K F ≃ IsDedekindDomain.HeightOneSpectrum (K ⊗[Ω] F) :=
  let _ : IsDedekindDomain (K ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  Place.heightOneSpectrumEquiv K (DoubleField Ω K F) (K ⊗[Ω] F)

/-- Symmetry of non-constant places: swapping the two factors gives a canonical bijection
`NonConstPlace Ω M F ≃ NonConstPlace Ω F M`. -/
@[expose] noncomputable def swapNonConstPlace {M : Type u} [Field M] [Algebra Ω M]
    (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] :
    NonConstPlace Ω M F ≃ NonConstPlace Ω F M :=
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let _ : IsDedekindDomain (F ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
  let eComm : (M ⊗[Ω] F) ≃+* (F ⊗[Ω] M) := (Algebra.TensorProduct.comm Ω M F).toRingEquiv
  let eSpec : IsDedekindDomain.HeightOneSpectrum (M ⊗[Ω] F) ≃
      IsDedekindDomain.HeightOneSpectrum (F ⊗[Ω] M) :=
    { toFun := fun p ↦
        { asIdeal := p.asIdeal.map eComm.toRingHom
          isPrime := Ideal.map_isPrime_of_equiv eComm
          ne_bot := fun h ↦ p.ne_bot ((Ideal.map_eq_bot_iff_of_injective eComm.injective).mp h) }
      invFun := fun q ↦
        { asIdeal := q.asIdeal.map eComm.symm.toRingHom
          isPrime := Ideal.map_isPrime_of_equiv eComm.symm
          ne_bot := fun h ↦
            q.ne_bot ((Ideal.map_eq_bot_iff_of_injective eComm.symm.injective).mp h) }
      left_inv := fun p ↦ IsDedekindDomain.HeightOneSpectrum.ext (by
        change (p.asIdeal.map eComm.toRingHom).map eComm.symm.toRingHom = p.asIdeal
        rw [Ideal.map_map, show eComm.symm.toRingHom.comp eComm.toRingHom = RingHom.id _ from
          RingHom.ext fun x ↦ eComm.symm_apply_apply x, Ideal.map_id])
      right_inv := fun q ↦ IsDedekindDomain.HeightOneSpectrum.ext (by
        change (q.asIdeal.map eComm.symm.toRingHom).map eComm.toRingHom = q.asIdeal
        rw [Ideal.map_map, show eComm.toRingHom.comp eComm.symm.toRingHom = RingHom.id _ from
          RingHom.ext fun x ↦ eComm.apply_symm_apply x, Ideal.map_id]) }
  (nonConstPlaceEquivPrime hF).trans (eSpec.trans (nonConstPlaceEquivPrime hM).symm)

theorem nonConstPlaceEquivPrime_swapNonConstPlace {M : Type u} [Field M] [Algebra Ω M]
    (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)]
    [IsDomain (F ⊗[Ω] M)] (v : NonConstPlace Ω M F) :
    let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
    let _ : IsDedekindDomain (F ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
    (nonConstPlaceEquivPrime hM (swapNonConstPlace hM hF v)).asIdeal =
      (nonConstPlaceEquivPrime hF v).asIdeal.map
        (Algebra.TensorProduct.comm Ω M F).toRingEquiv.toRingHom := by
  dsimp only [swapNonConstPlace]; simp [Equiv.apply_symm_apply]

/-- Swapping `NonConstPlace` preserves the valuation on `DoubleField` via `swapDF`. -/
theorem swapNonConstPlace_valuation {M : Type u} [Field M] [Algebra Ω M]
    (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (v : NonConstPlace Ω M F) (z : DoubleField Ω M F) :
    (swapNonConstPlace hM hF v).1.valuation (swapDF Ω M F z) = v.1.valuation z := by
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let _ : IsDedekindDomain (F ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
  let p := nonConstPlaceEquivPrime hF v
  let eComm : (M ⊗[Ω] F) ≃+* (F ⊗[Ω] M) := (Algebra.TensorProduct.comm Ω M F).toRingEquiv
  let q : IsDedekindDomain.HeightOneSpectrum (F ⊗[Ω] M) :=
    { asIdeal := p.asIdeal.map eComm.toRingHom
      isPrime := Ideal.map_isPrime_of_equiv eComm
      ne_bot := fun h ↦ p.ne_bot ((Ideal.map_eq_bot_iff_of_injective eComm.injective).mp h) }
  have hp : p = v.1.center v.2 := by
    dsimp [p, nonConstPlaceEquivPrime]
    exact Place.heightOneSpectrumEquiv_apply M (DoubleField Ω M F) v
  have hv : v.1 = Place.ofPrime (R := M ⊗[Ω] F) M (DoubleField Ω M F) p := by
    rw [hp]
    exact (Place.ofPrime_center (R := M ⊗[Ω] F) M (DoubleField Ω M F) v.1 v.2).symm
  have hsv : (swapNonConstPlace hM hF v).1 =
      Place.ofPrime (R := F ⊗[Ω] M) F (DoubleField Ω F M) q := by
    dsimp [swapNonConstPlace, nonConstPlaceEquivPrime]
    exact Place.coe_heightOneSpectrumEquiv_symm_apply F (DoubleField Ω F M) q
  have hon : ∀ a : M ⊗[Ω] F,
      (swapNonConstPlace hM hF v).1.valuation
          (swapDF Ω M F (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a)) =
        v.1.valuation (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a) := fun a ↦ by
    have hsw : swapDF Ω M F (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a) =
        algebraMap (F ⊗[Ω] M) (DoubleField Ω F M) (eComm a) :=
      IsFractionRing.ringEquivOfRingEquiv_algebraMap eComm a
    rw [hsw, hv, hsv, Place.valuation_ofPrime_algebraMap, Place.valuation_ofPrime_algebraMap]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have hea : eComm a ≠ 0 := (map_ne_zero_iff eComm.toRingHom eComm.injective).mpr ha
    rw [p.intValuation_eq_exp_neg_multiplicity ha, q.intValuation_eq_exp_neg_multiplicity hea]
    congr 2
    have hspan : Ideal.span {eComm a} = (Ideal.span {a}).map eComm.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    rw [hspan]
    have hdvd : ∀ n : ℕ, q.asIdeal ^ n ∣ (Ideal.span {a}).map eComm.toRingHom ↔
        p.asIdeal ^ n ∣ Ideal.span {a} := fun n ↦ by
      rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le]
      change (Ideal.span {a}).map eComm.toRingHom ≤ (p.asIdeal.map eComm.toRingHom) ^ n ↔ _
      rw [← Ideal.map_pow]
      exact ⟨fun h x hx ↦ by
        rcases (Ideal.mem_map_iff_of_surjective _ eComm.surjective).mp
          (h (Ideal.mem_map_of_mem _ hx)) with ⟨y, hy, hyx⟩
        exact eComm.injective hyx ▸ hy,
        fun h ↦ Ideal.map_mono h⟩
    exact_mod_cast multiplicity_eq_of_emultiplicity_eq (emultiplicity_eq_emultiplicity_iff.mpr hdvd)
  induction z using Localization.induction_on with
  | H pair =>
    rcases pair with ⟨a, b⟩
    change (swapNonConstPlace hM hF v).1.valuation (swapDF Ω M F (Localization.mk a b)) =
      v.1.valuation (Localization.mk a b)
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div, map_div₀, map_div₀, map_div₀,
      hon a, hon b]

@[simp]
theorem swapNonConstPlace_ord {M : Type u} [Field M] [Algebra Ω M]
    (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (v : NonConstPlace Ω M F) (z : DoubleField Ω M F) :
    (swapNonConstPlace hM hF v).1.ord (swapDF Ω M F z) = v.1.ord z := by
  rw [Place.ord_def, Place.ord_def, swapNonConstPlace_valuation]

@[simp]
theorem swapNonConstPlace_symm {M : Type u} [Field M] [Algebra Ω M]
    (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] :
    (swapNonConstPlace hM hF).symm = swapNonConstPlace hF hM := by
  ext v z
  have hinv : swapDF Ω F M (swapDF Ω M F z) = z := by
    rw [← swapDF_symm, AlgEquiv.symm_apply_apply]
  change ((swapNonConstPlace hM hF).symm v).1.valuation z =
    (swapNonConstPlace hF hM v).1.valuation z
  rw [← swapNonConstPlace_valuation hM hF ((swapNonConstPlace hM hF).symm v) z,
    Equiv.apply_symm_apply, ← swapNonConstPlace_valuation hF hM v (swapDF Ω M F z), hinv]

/-- Left degree `d₁(v) = [E_v : M]` of a prime correspondence `v : NonConstPlace Ω M F`. -/
@[expose] noncomputable def leftDeg {M : Type u} [Field M] [Algebra Ω M] [IsDomain (M ⊗[Ω] F)]
    (v : NonConstPlace Ω M F) : ℕ :=
  v.1.degree

/-- Right degree `d₂(v) = [E_v : F]` of a prime correspondence `v : NonConstPlace Ω M F`. -/
@[expose] noncomputable def rightDeg {M : Type u} [Field M] [Algebra Ω M]
    (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (v : NonConstPlace Ω M F) : ℕ :=
  (swapNonConstPlace hM hF v).1.degree

/-- The residue field `E_v = v.1.ResidueField` of a prime correspondence
`v : NonConstPlace Ω M F`, wrapped so `Algebra Ω` and `Algebra M` form a diamond-free tower. -/
@[expose] def PrimeCorrField {M : Type u} [Field M] [Algebra Ω M] [IsDomain (M ⊗[Ω] F)]
    (v : NonConstPlace Ω M F) : Type u :=
  v.1.ResidueField

namespace PrimeCorrField

variable {M : Type u} [Field M] [Algebra Ω M] [IsDomain (M ⊗[Ω] F)] (v : NonConstPlace Ω M F)

noncomputable instance instField : Field (PrimeCorrField v) :=
  inferInstanceAs (Field v.1.ResidueField)

noncomputable instance instAlgebraM : Algebra M (PrimeCorrField v) :=
  inferInstanceAs (Algebra M v.1.ResidueField)

noncomputable instance instAlgebraΩ : Algebra Ω (PrimeCorrField v) :=
  ((algebraMap M (PrimeCorrField v)).comp (algebraMap Ω M)).toAlgebra

@[expose] instance instIsScalarTowerΩM : IsScalarTower Ω M (PrimeCorrField v) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The canonical left embedding `M →ₐ[Ω] PrimeCorrField v`. -/
@[expose] noncomputable def leftHom : M →ₐ[Ω] PrimeCorrField v :=
  IsScalarTower.toAlgHom Ω M (PrimeCorrField v)

/-- The canonical right embedding `F →ₐ[Ω] PrimeCorrField v`. -/
@[expose] noncomputable def rightHom : F →ₐ[Ω] PrimeCorrField v where
  toRingHom := (v.1.residueHom v.2).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  commutes' c := by
    change v.1.residueHom v.2 (1 ⊗ₜ[Ω] algebraMap Ω F c) =
      algebraMap M v.1.ResidueField (algebraMap Ω M c)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      ← Algebra.algebraMap_eq_smul_one]
    exact (v.1.residueHom v.2).commutes (algebraMap Ω M c)

omit [IsAlgClosed Ω] in
theorem rightHom_apply (x : F) : rightHom v x = v.1.residueHom v.2 (1 ⊗ₜ[Ω] x) := rfl

omit [IsAlgClosed Ω] in
/-- `PrimeCorrField v` is a function field over `Ω` whenever `M / Ω` and `F / Ω` are. -/
theorem isFunctionField (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F) :
    IsFunctionField Ω (PrimeCorrField v) := by
  have _ : FiniteDimensional M (PrimeCorrField v) :=
    v.1.finiteDimensional_residueField (isFunctionField_doubleField hF)
  obtain ⟨x, hx⟩ := hM.exists_transcendental
  have _ : FiniteDimensional Ω⟮x⟯ M := hM.finiteDimensional_adjoin hx
  let ι := IsScalarTower.toAlgHom Ω M (PrimeCorrField v)
  have hx' : Transcendental Ω (ι x) := transcendental_iff.mpr fun p hp ↦
    transcendental_iff.mp hx p <| (algebraMap M (PrimeCorrField v)).injective <| by
      rw [map_zero, ← hp]; exact (Polynomial.aeval_algHom_apply ι x p).symm
  have hle : Ω⟮ι x⟯ = Ω⟮x⟯.map ι := by rw [IntermediateField.adjoin_map, Set.image_singleton]
  let e : Ω⟮x⟯ ≃ₐ[Ω] Ω⟮ι x⟯ := (Ω⟮x⟯.equivMap ι).trans (IntermediateField.equivOfEq hle.symm)
  let _ : Algebra Ω⟮ι x⟯ M := ((algebraMap Ω⟮x⟯ M).comp e.symm.toRingHom).toAlgebra
  have _ : IsScalarTower Ω⟮ι x⟯ M (PrimeCorrField v) := IsScalarTower.of_algebraMap_eq fun y ↦ by
    obtain ⟨z, rfl⟩ := e.surjective y; change _ = algebraMap M _ (algebraMap _ M (e.symm (e z)))
    rw [AlgEquiv.symm_apply_apply]; rfl
  have _ : FiniteDimensional Ω⟮ι x⟯ M := by
    let bM := Module.finBasis Ω⟮x⟯ M
    let f : (Fin (Module.finrank Ω⟮x⟯ M) → Ω⟮ι x⟯) →ₗ[Ω⟮ι x⟯] M :=
      { toFun := fun g ↦ ∑ i, g i • bM i
        map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
    refine Module.Finite.of_surjective f fun m ↦ ⟨fun i ↦ e (bM.repr m i), ?_⟩
    change ∑ i, e (bM.repr m i) • bM i = m; conv_rhs => rw [← bM.sum_repr m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change algebraMap Ω⟮x⟯ M (e.symm (e (bM.repr m i))) * bM i = bM.repr m i • bM i
    rw [AlgEquiv.symm_apply_apply, Algebra.smul_def]
  have _ : FiniteDimensional Ω⟮ι x⟯ (PrimeCorrField v) :=
    FiniteDimensional.trans Ω⟮ι x⟯ M (PrimeCorrField v)
  exact IsFunctionField.of_finiteDimensional_adjoin hx'

end PrimeCorrField

end NonConstPlaces

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
