module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialTrace
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Trace

import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Generator
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField

/-!
# Galois Trace Formula and Hecke Correspondence Equivariance on Regular Differentials

This module establishes the Galois-theoretic coset trace formula for the correspondence projection
`corComapLeft M n : ℳ(X₁(M)) →ₐ[ℂ] ℳ(X_Δ)` (`M ≥ 5`, `n ≥ 1`, `Δ = Γ₁(M) ∩ Γ⁰(n)`) and deduces
full Hecke and integral prime-to-`M ℓ` Hecke algebra equivariance on the Kodaira–Spencer regular
differentials `ω_F = cuspFormToRegularDiff hM F`, under standard Lean axioms:

1. **Polymorphic fixed-field Galois trace formula (`algebraMap_trace_fixedField_eq_sum_cosets`,
   `algHom_trace_eq_fixedField_sum_cosets`)**: for finite subgroups `G₂ ≤ G₁ ≤ Gal(L/k)` in
   characteristic `0`, the field trace `Tr_{L^{G₁}}^{L^{G₂}}` equals the sum over left coset
   representatives in `G₁ ⧸ G₂`.
2. **Principal level Galois action on `ℳ(X(N₀))` (`leftModAct`, `ker_leftModAct_eq_withCenter`,
   `finrank_ratFunc_meromorphicFunction_XFull`)**: for `N₀ ≥ 4`, `SL₂(ℤ)` acts on `ℳ(X(N₀))` with
   kernel `±Γ(N₀)`, identifying `ℳ(X₁(M))` and `ℳ(X_Δ)` with the fixed fields of `Γ₁(M)` and `Δ`
   inside `ℳ(X(M n))`.
3. **Hecke and integral Hecke algebra equivariance (`cotrace_cuspFormToRegularDiff`,
   `heckeAlgebraInt_cuspFormToRegularDiff`)**: for every `n ≥ 1` and every `F ∈ S₂(Γ₁(M))`,
   `heckeDiffOp hM n (ω_F) = ω_{T_n F}`; consequently, any `E₁ ∈ primeToLevelEllHeckeAlgebraInt M ℓ`
   with `E₁(f_M) = N₁ • f_M` induces a regular-differential operator `E₁^*` satisfying
   `E₁^*(ω_{f_M}) = N₁ • ω_{f_M}`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005),
  Chs. 5 and 7.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Chs. 3 and 6.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Chs. 3 and 4.
-/

public section

noncomputable section

open CongruenceSubgroup Filter Function HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup MulAction
  MulOpposite Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.ModularGroup
  TauCeti.UpperHalfPlane UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open scoped IntermediateField Manifold MatrixGroups ModularForm Pointwise

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential

/-! ### 1. Polymorphic Fixed-Field Galois Trace Formula -/

section PolymorphicGaloisTrace

/-- Transport of `Algebra.trace` across compatible ring equivalences of finite field extensions. -/
private theorem ringEquiv_trace_eq_trace_of_comm
    {F₁ F₂ K₁ K₂ : Type*} [Field F₁] [Field F₂] [Field K₁] [Field K₂]
    [Algebra F₁ F₂] [Algebra K₁ K₂] [FiniteDimensional F₁ F₂]
    (e₁ : F₁ ≃+* K₁) (e₂ : F₂ ≃+* K₂)
    (hcomm : ∀ a : F₁, e₂ (algebraMap F₁ F₂ a) = algebraMap K₁ K₂ (e₁ a)) (x : F₂) :
    e₁ (Algebra.trace F₁ F₂ x) = Algebra.trace K₁ K₂ (e₂ x) := by
  have hsmul : ∀ (a : F₁) (y : F₂), e₂ (a • y) = e₁ a • e₂ y := fun a y ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm]
  have hsmul_symm : ∀ (c : K₁) (z : K₂), e₂.symm (c • z) = e₁.symm c • e₂.symm z := fun c z ↦ by
    apply e₂.injective
    rw [e₂.apply_symm_apply, hsmul, e₁.apply_symm_apply, e₂.apply_symm_apply]
  let b := Module.finBasis F₁ F₂
  have hli : LinearIndependent K₁ (fun i ↦ e₂ (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : ∑ j, e₁.symm (g j) • b j = 0 := by
      have h1 := congrArg e₂.symm hg
      rw [map_sum, map_zero] at h1
      simpa only [hsmul_symm, e₂.symm_apply_apply] using h1
    have hi := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ e₁.symm (g j)) h0 i
    exact e₁.symm.injective (hi.trans (map_zero e₁.symm).symm)
  have hsp : ⊤ ≤ Submodule.span K₁ (Set.range (fun i ↦ e₂ (b i))) := by
    intro y _
    have hsum : e₂.symm y = ∑ i, b.repr (e₂.symm y) i • b i := (b.sum_repr (e₂.symm y)).symm
    have hy : y = ∑ i, e₁ (b.repr (e₂.symm y) i) • e₂ (b i) := by
      have := congrArg e₂ hsum
      rw [e₂.apply_symm_apply, map_sum] at this
      simpa only [hsmul] using this
    rw [hy]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' : Module.Basis (Fin (Module.finrank F₁ F₂)) K₁ K₂ := Module.Basis.mk hli hsp
  have hb'_apply : ∀ i, b' i = e₂ (b i) := fun i ↦ by simp [b']
  have hrepr : ∀ (z : F₂) (i : Fin (Module.finrank F₁ F₂)), b'.repr (e₂ z) i = e₁ (b.repr z i) := by
    intro z i
    have hz : e₂ z = ∑ j, e₁ (b.repr z j) • b' j := by
      have h1 := congrArg e₂ (b.sum_repr z).symm
      rw [map_sum] at h1
      simpa only [hsmul, hb'_apply] using h1
    rw [hz, map_sum]
    simp [b'.repr_self, Finsupp.single_apply]
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b',
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change e₁ (Algebra.leftMulMatrix b x i i) = Algebra.leftMulMatrix b' (e₂ x) i i
  rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change e₁ (b.repr (x * b i) i) = b'.repr (e₂ x * b' i) i
  rw [hb'_apply, ← map_mul, hrepr]

/-- Polymorphic equality of nested intermediate fields from matching degrees over a base field. -/
private theorem fieldRange_eq_fixedField_of_finrank_eq
    {k R F L : Type*} [Field k] [Field R] [Field F] [Field L]
    [Algebra k R] [Algebra k F] [Algebra k L]
    (ιL : R →ₐ[k] L) (ιF : R →ₐ[k] F) (φ : F →ₐ[k] L)
    (hcomp : φ.comp ιF = ιL)
    (G : Subgroup (L ≃ₐ[k] L)) [Finite G]
    (hle : φ.fieldRange ≤ IntermediateField.fixedField G)
    (hR_le : ιL.fieldRange ≤ IntermediateField.fixedField G)
    (d : ℕ) (hd : 0 < d)
    (hfinF : let _ : Algebra R F := ιF.toRingHom.toAlgebra; Module.finrank R F = d)
    (hfinL : let _ : Algebra R L := ιL.toRingHom.toAlgebra;
      Module.finrank R L = d * Nat.card G) :
    φ.fieldRange = IntermediateField.fixedField G := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Algebra R L := ιL.toRingHom.toAlgebra
  let _ : Algebra R F := ιF.toRingHom.toAlgebra
  have _ : FaithfulSMul G L := ⟨fun {g₁ g₂} h ↦ Subtype.ext (AlgEquiv.ext h)⟩
  have hcardG_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hfinLG : Module.finrank (IntermediateField.fixedField G) L = Fintype.card G :=
    FixedPoints.finrank_eq_card G L
  have _ : FiniteDimensional (IntermediateField.fixedField G) L :=
    Module.finite_of_finrank_pos (hfinLG.symm ▸ hcardG_pos)
  have _ : FiniteDimensional R L :=
    Module.finite_of_finrank_pos (by
      rw [hfinL, Nat.card_eq_fintype_card]; exact Nat.mul_pos hd hcardG_pos)
  let eR : R ≃ₐ[k] ιL.fieldRange := AlgEquiv.ofInjectiveField ιL
  have hK₀_le_φ : ιL.fieldRange ≤ φ.fieldRange := by
    rintro _ ⟨r, rfl⟩
    exact ⟨ιF r, congrArg (fun g : R →ₐ[k] L ↦ g r) hcomp⟩
  let _ : Algebra R φ.fieldRange :=
    ((IntermediateField.inclusion hK₀_le_φ).toRingHom.comp eR.toRingHom).toAlgebra
  let _ : Algebra R (IntermediateField.fixedField G) :=
    ((IntermediateField.inclusion hR_le).toRingHom.comp eR.toRingHom).toAlgebra
  let _ : Algebra φ.fieldRange (IntermediateField.fixedField G) :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let _ : IsScalarTower R φ.fieldRange (IntermediateField.fixedField G) :=
    IsScalarTower.of_algebraMap_eq' (by ext r; rfl)
  let _ : IsScalarTower R (IntermediateField.fixedField G) L :=
    IsScalarTower.of_algebraMap_eq' (by ext r; rfl)
  have hfin_φ : Module.finrank R φ.fieldRange = d := by
    let eφ : F ≃ₗ[R] φ.fieldRange :=
      { (AlgEquiv.ofInjectiveField φ).toAddEquiv with
        map_smul' := fun r f ↦ by
          apply Subtype.ext
          change φ (ιF r * f) = ιL r * φ f
          have hcomp_r : φ (ιF r) = ιL r := congrArg (fun g : R →ₐ[k] L ↦ g r) hcomp
          rw [map_mul, hcomp_r] }
    rw [← LinearEquiv.finrank_eq eφ]; exact hfinF
  have hfin_G : Module.finrank R (IntermediateField.fixedField G) = d := by
    have hmul := Module.finrank_mul_finrank R (IntermediateField.fixedField G) L
    rw [hfinL, hfinLG, Nat.card_eq_fintype_card] at hmul
    exact Nat.eq_of_mul_eq_mul_right hcardG_pos hmul
  have _ : FiniteDimensional R (IntermediateField.fixedField G) :=
    Module.finite_of_finrank_pos (hfin_G.symm ▸ hd)
  have _ : FiniteDimensional φ.fieldRange (IntermediateField.fixedField G) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have _ : Module.Free φ.fieldRange (IntermediateField.fixedField G) :=
    Module.Free.of_divisionRing _ _
  have hmul_φG := Module.finrank_mul_finrank R φ.fieldRange (IntermediateField.fixedField G)
  rw [hfin_φ, hfin_G] at hmul_φG
  have h1 : Module.finrank φ.fieldRange (IntermediateField.fixedField G) = 1 :=
    Nat.eq_of_mul_eq_mul_left hd (hmul_φG.trans (mul_one d).symm)
  apply le_antisymm hle
  intro x hx
  let S : Submodule φ.fieldRange (IntermediateField.fixedField G) :=
    LinearMap.range (Algebra.linearMap φ.fieldRange (IntermediateField.fixedField G))
  have hinj : Function.Injective
      (Algebra.linearMap φ.fieldRange (IntermediateField.fixedField G)) :=
    (algebraMap φ.fieldRange (IntermediateField.fixedField G)).injective
  have hS1 : Module.finrank φ.fieldRange S = 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
  have hStop : S = ⊤ := Submodule.eq_top_of_finrank_eq (hS1.trans h1.symm)
  obtain ⟨y, hy⟩ : (⟨x, hx⟩ : IntermediateField.fixedField G) ∈ S := hStop.symm ▸ trivial
  have hyx : (y : L) = x := congrArg Subtype.val hy
  exact hyx ▸ y.2

/-- Explicit coset decomposition bijection `(G ⧸ H) × H ≃ G` sending `(q, h) ↦ q.out * h`. -/
private def cosetProdEquiv {G : Type*} [Group G] (H : Subgroup G) : (G ⧸ H) × H ≃ G where
  toFun p := p.1.out * (p.2 : G)
  invFun g :=
    (QuotientGroup.mk g,
      ⟨(QuotientGroup.mk g : G ⧸ H).out⁻¹ * g,
        QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq (QuotientGroup.mk g)))⟩)
  left_inv := fun ⟨q, h⟩ ↦ by
    have hmk : QuotientGroup.mk (q.out * (h : G)) = q := by
      rw [← Quotient.out_eq q, QuotientGroup.eq]
      simp [mul_assoc]
    refine Prod.ext hmk ?_
    apply Subtype.ext
    simp [hmk]
  right_inv g := by simp

/-- **Polymorphic fixed-field Galois trace formula**: for finite subgroups `G₂ ≤ G₁ ≤ Gal(L/k)` in
characteristic `0`, the trace from `L^{G₂}` to `L^{G₁}` equals the sum over left cosets of `G₂` in
`G₁`. -/
theorem algebraMap_trace_fixedField_eq_sum_cosets
    {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]
    (G₁ G₂ : Subgroup (L ≃ₐ[k] L)) (hG : G₂ ≤ G₁)
    [Finite G₁] [Finite G₂] [Fintype (G₁ ⧸ G₂.subgroupOf G₁)]
    (x : IntermediateField.fixedField G₂) :
    let h12 : IntermediateField.fixedField G₁ ≤ IntermediateField.fixedField G₂ :=
      IntermediateField.fixedField_le hG
    let _ : Algebra (IntermediateField.fixedField G₁) (IntermediateField.fixedField G₂) :=
      (IntermediateField.inclusion h12).toRingHom.toAlgebra
    ((Algebra.trace (IntermediateField.fixedField G₁) (IntermediateField.fixedField G₂) x :
        IntermediateField.fixedField G₁) : L) =
      ∑ q : G₁ ⧸ G₂.subgroupOf G₁, ((q.out : G₁) : L ≃ₐ[k] L) (x : L) := by
  let _ : Fintype G₁ := Fintype.ofFinite G₁
  let _ : Fintype G₂ := Fintype.ofFinite G₂
  have h12 : IntermediateField.fixedField G₁ ≤ IntermediateField.fixedField G₂ :=
    IntermediateField.fixedField_le hG
  let _ : Algebra (IntermediateField.fixedField G₁) (IntermediateField.fixedField G₂) :=
    (IntermediateField.inclusion h12).toRingHom.toAlgebra
  let _ : IsScalarTower (IntermediateField.fixedField G₁) (IntermediateField.fixedField G₂) L :=
    IsScalarTower.of_algebraMap_eq' rfl
  have _ : FaithfulSMul G₁ L := ⟨fun {g₁ g₂} h ↦ Subtype.ext (AlgEquiv.ext h)⟩
  have _ : FaithfulSMul G₂ L := ⟨fun {g₁ g₂} h ↦ Subtype.ext (AlgEquiv.ext h)⟩
  have hfin₁_eq : Module.finrank (IntermediateField.fixedField G₁) L = Fintype.card G₁ :=
    FixedPoints.finrank_eq_card G₁ L
  have hfin₂_eq : Module.finrank (IntermediateField.fixedField G₂) L = Fintype.card G₂ :=
    FixedPoints.finrank_eq_card G₂ L
  have hcard₁_pos : 0 < Fintype.card G₁ := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard₂_pos : 0 < Fintype.card G₂ := Fintype.card_pos_iff.mpr ⟨1⟩
  have _ : FiniteDimensional (IntermediateField.fixedField G₁) L :=
    Module.finite_of_finrank_pos (hfin₁_eq.symm ▸ hcard₁_pos)
  have _ : FiniteDimensional (IntermediateField.fixedField G₂) L :=
    Module.finite_of_finrank_pos (hfin₂_eq.symm ▸ hcard₂_pos)
  have _ : FiniteDimensional (IntermediateField.fixedField G₁) (IntermediateField.fixedField G₂) :=
    FiniteDimensional.of_injective
      (IsScalarTower.toAlgHom (IntermediateField.fixedField G₁)
        (IntermediateField.fixedField G₂) L).toLinearMap
      (algebraMap (IntermediateField.fixedField G₂) L).injective
  let eG₁ : G₁ ≃* (L ≃ₐ[IntermediateField.fixedField G₁] L) :=
    FixedPoints.toAlgAutMulEquiv G₁ L
  have _ : IsGalois (IntermediateField.fixedField G₁) L :=
    IsGalois.of_card_aut_eq_finrank (IntermediateField.fixedField G₁) L (by
      rw [hfin₁_eq, ← Nat.card_eq_fintype_card, ← Nat.card_congr eG₁.toEquiv])
  have hlhs :
      (Algebra.trace (IntermediateField.fixedField G₁) L (x : L) : L) =
        (Fintype.card G₂ : L) *
          ((Algebra.trace (IntermediateField.fixedField G₁)
            (IntermediateField.fixedField G₂) x : IntermediateField.fixedField G₁) : L) := by
    have htr := Algebra.trace_trace (R := IntermediateField.fixedField G₁)
      (S := IntermediateField.fixedField G₂) (T := L) (x := (x : L))
    have hinner : Algebra.trace (IntermediateField.fixedField G₂) L (x : L) =
        Module.finrank (IntermediateField.fixedField G₂) L • x :=
      Algebra.trace_algebraMap (R := IntermediateField.fixedField G₂) (S := L) x
    rw [hinner, hfin₂_eq, map_nsmul] at htr
    have hmap := congrArg (algebraMap (IntermediateField.fixedField G₁) L) htr.symm
    rw [map_nsmul, nsmul_eq_mul] at hmap
    exact hmap
  have hrhs :
      (Algebra.trace (IntermediateField.fixedField G₁) L (x : L) : L) =
        (Fintype.card G₂ : L) *
          ∑ q : G₁ ⧸ G₂.subgroupOf G₁, ((q.out : G₁) : L ≃ₐ[k] L) (x : L) := by
    have hsum_aut : (Algebra.trace (IntermediateField.fixedField G₁) L (x : L) : L) =
        ∑ σ : (L ≃ₐ[IntermediateField.fixedField G₁] L), σ (x : L) :=
      trace_eq_sum_automorphisms (K := IntermediateField.fixedField G₁) (L := L) (x : L)
    rw [hsum_aut]
    have hsum_G₁ : ∑ σ : (L ≃ₐ[IntermediateField.fixedField G₁] L), σ (x : L) =
        ∑ g : G₁, (g : L ≃ₐ[k] L) (x : L) :=
      (Fintype.sum_equiv eG₁.toEquiv (fun g ↦ (g : L ≃ₐ[k] L) (x : L))
        (fun σ ↦ σ (x : L)) fun _ ↦ rfl).symm
    rw [hsum_G₁]
    let H := G₂.subgroupOf G₁
    have _ : Fintype H := Fintype.ofFinite H
    have hsplit := (Fintype.sum_equiv (cosetProdEquiv H)
      (fun p : (G₁ ⧸ H) × H ↦ ((cosetProdEquiv H p : G₁) : L ≃ₐ[k] L) (x : L))
      (fun g : G₁ ↦ (g : L ≃ₐ[k] L) (x : L)) (fun _ ↦ rfl)).symm
    rw [hsplit, Fintype.sum_prod_type]
    have hterm : ∀ (q : G₁ ⧸ H) (h : H),
        ((cosetProdEquiv H (q, h) : G₁) : L ≃ₐ[k] L) (x : L) =
          ((q.out : G₁) : L ≃ₐ[k] L) (x : L) := fun q h ↦ by
      change (((q.out : G₁) : L ≃ₐ[k] L) * ((h.1 : G₁) : L ≃ₐ[k] L)) (x : L) = _
      have hx_fix : ((h.1 : G₁) : L ≃ₐ[k] L) (x : L) = (x : L) :=
        (IntermediateField.mem_fixedField_iff G₂ (x : L)).mp x.2 _ h.2
      rw [AlgEquiv.mul_apply, hx_fix]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard_eq : Fintype.card H = Fintype.card G₂ := by
      refine Fintype.card_congr
        { toFun := fun h ↦ ⟨h.1.1, h.2⟩
          invFun := fun g ↦ ⟨⟨g.1, hG g.2⟩, g.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_eq]
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hcard₂_pos.ne') (hlhs.symm.trans hrhs)

/-- Transported fixed-field Galois trace formula for field embeddings `φ₁ : F₁ →ₐ[k] L` and
`φ₂ : F₂ →ₐ[k] L` factoring through `ι : F₁ →ₐ[k] F₂`. -/
theorem algHom_trace_eq_fixedField_sum_cosets
    {k F₁ F₂ L : Type*} [Field k] [CharZero k] [Field F₁] [Field F₂] [Field L]
    [Algebra k F₁] [Algebra k F₂] [Algebra k L]
    (ι : F₁ →ₐ[k] F₂) (φ₁ : F₁ →ₐ[k] L) (φ₂ : F₂ →ₐ[k] L)
    (hcomp : φ₂.comp ι = φ₁)
    (G₁ G₂ : Subgroup (L ≃ₐ[k] L)) (hG : G₂ ≤ G₁)
    [Finite G₁] [Finite G₂] [Fintype (G₁ ⧸ G₂.subgroupOf G₁)]
    (hK₁ : φ₁.fieldRange = IntermediateField.fixedField G₁)
    (hK₂ : φ₂.fieldRange = IntermediateField.fixedField G₂)
    (hfin : let _ : Algebra F₁ F₂ := ι.toRingHom.toAlgebra; FiniteDimensional F₁ F₂)
    (x : F₂) :
    let _ : Algebra F₁ F₂ := ι.toRingHom.toAlgebra
    φ₁ (Algebra.trace F₁ F₂ x) =
      ∑ q : G₁ ⧸ G₂.subgroupOf G₁, ((q.out : G₁) : L ≃ₐ[k] L) (φ₂ x) := by
  dsimp only
  let _ : Algebra F₁ F₂ := ι.toRingHom.toAlgebra
  have _ : FiniteDimensional F₁ F₂ := hfin
  have h12 : IntermediateField.fixedField G₁ ≤ IntermediateField.fixedField G₂ :=
    IntermediateField.fixedField_le hG
  let _ : Algebra (IntermediateField.fixedField G₁) (IntermediateField.fixedField G₂) :=
    (IntermediateField.inclusion h12).toRingHom.toAlgebra
  let e₁ : F₁ ≃+* IntermediateField.fixedField G₁ :=
    ((AlgEquiv.ofInjectiveField φ₁).trans (IntermediateField.equivOfEq hK₁)).toRingEquiv
  let e₂ : F₂ ≃+* IntermediateField.fixedField G₂ :=
    ((AlgEquiv.ofInjectiveField φ₂).trans (IntermediateField.equivOfEq hK₂)).toRingEquiv
  have he₁_val : ∀ a : F₁, (e₁ a : L) = φ₁ a := fun _ ↦ rfl
  have he₂_val : ∀ y : F₂, (e₂ y : L) = φ₂ y := fun _ ↦ rfl
  have hcomm : ∀ a : F₁, e₂ (algebraMap F₁ F₂ a) =
      algebraMap (IntermediateField.fixedField G₁) (IntermediateField.fixedField G₂) (e₁ a) := by
    intro a
    apply Subtype.ext
    change φ₂ (ι a) = φ₁ a
    exact congrArg (fun f : F₁ →ₐ[k] L ↦ f a) hcomp
  have htr := ringEquiv_trace_eq_trace_of_comm e₁ e₂ hcomm x
  rw [← he₁_val, htr]
  simpa only [he₂_val] using algebraMap_trace_fixedField_eq_sum_cosets G₁ G₂ hG (e₂ x)

end PolymorphicGaloisTrace

/-! ### 2. Principal Level Galois Action on `ℳ(X(N₀))` and Coset Trace on `ℳ(X_Δ)` -/

section PrincipalGaloisTrace

/-- Compactified principal modular curve `X(N₀)` for level `N₀`. -/
abbrev XFull (N₀ : ℕ) : Type := ((Gamma N₀).map sl2zToPSL2R).CompactifiedQuotient

lemma conjAct_sl2zToPSL2R_smul_Gamma (N₀ : ℕ) (γ : SL(2, ℤ)) :
    ConjAct.toConjAct (sl2zToPSL2R γ⁻¹) • ((Gamma N₀).map sl2zToPSL2R) =
      (Gamma N₀).map sl2zToPSL2R := by
  have hle : ∀ g : SL(2, ℤ),
      ConjAct.toConjAct (sl2zToPSL2R g) • ((Gamma N₀).map sl2zToPSL2R) ≤
        (Gamma N₀).map sl2zToPSL2R := fun g ↦ by
    rintro _ ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩
    refine ⟨g * δ * g⁻¹, ?_, by simp [ConjAct.smul_def, map_mul, map_inv]⟩
    exact (Gamma_normal N₀).conj_mem δ hδ g
  apply le_antisymm (hle γ⁻¹)
  intro x hx
  have h1 := hle γ (Subgroup.smul_mem_pointwise_smul x (ConjAct.toConjAct (sl2zToPSL2R γ)) _ hx)
  have h2 := Subgroup.smul_mem_pointwise_smul _ (ConjAct.toConjAct (sl2zToPSL2R γ⁻¹)) _ h1
  simpa [← mul_smul, ← map_mul] using h2

/-- Left action of `SL₂(ℤ)` on `ℳ(X(N₀))` by `ℂ`-algebra automorphisms:
`(leftModAct N₀ γ f) (ofQuotient ⟦z⟧) = f (ofQuotient ⟦γ⁻¹ • z⟧)`. -/
def leftModAct (N₀ : ℕ) :
    SL(2, ℤ) →* (RiemannSurface.MeromorphicFunction (XFull N₀) ≃ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (XFull N₀)) where
  toFun γ := Subgroup.compactifiedQuotientConjComap (conjAct_sl2zToPSL2R_smul_Gamma N₀ γ)
  map_one' := by
    change Subgroup.compactifiedQuotientConjComap (conjAct_sl2zToPSL2R_smul_Gamma N₀ 1) =
      AlgEquiv.refl
    exact Subgroup.compactifiedQuotientConjComap_of_mem
      (Γ := (Gamma N₀).map sl2zToPSL2R) (g := sl2zToPSL2R (1 : SL(2, ℤ))⁻¹)
      (by simp) (conjAct_sl2zToPSL2R_smul_Gamma N₀ 1)
  map_mul' γ₁ γ₂ := by
    have htr := Subgroup.compactifiedQuotientConjComap_trans
      (conjAct_sl2zToPSL2R_smul_Gamma N₀ γ₁) (conjAct_sl2zToPSL2R_smul_Gamma N₀ γ₂)
    have hmul : sl2zToPSL2R γ₂⁻¹ * sl2zToPSL2R γ₁⁻¹ = sl2zToPSL2R (γ₁ * γ₂)⁻¹ := by
      rw [← map_mul, _root_.mul_inv_rev]
    ext f x
    have h1 := congrArg (fun e : RiemannSurface.MeromorphicFunction (XFull N₀) ≃ₐ[ℂ]
        RiemannSurface.MeromorphicFunction (XFull N₀) ↦ e f x) htr
    simpa only [AlgEquiv.mul_apply, AlgEquiv.trans_apply, hmul] using h1

@[simp]
theorem leftModAct_apply_ofQuotient (N₀ : ℕ) (γ : SL(2, ℤ))
    (f : RiemannSurface.MeromorphicFunction (XFull N₀)) (z : ℍ) :
    leftModAct N₀ γ f (.ofQuotient (Quotient.mk _ z)) =
      f (.ofQuotient (Quotient.mk _ (γ⁻¹ • z))) := by
  rw [leftModAct, MonoidHom.coe_mk, OneHom.coe_mk,
    Subgroup.compactifiedQuotientConjComap_apply,
    Subgroup.compactifiedQuotientConj_ofQuotient,
    Subgroup.quotientConjHomeomorph_mk, UpperHalfPlane.sl2zToPSL2R_smul]

/-- Finite holomorphic `j`-covering `X(N₀) → OnePoint ℂ`. -/
def jXFull (N₀ : ℕ) [NeZero N₀] :
    RiemannSurface.FiniteHolomorphicMap (XFull N₀) (OnePoint ℂ) :=
  have _ : (Gamma N₀).FiniteIndex := inferInstance
  have _ : CompactSpace (XFull N₀) :=
    (Gamma N₀).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  jFiniteHolomorphicMap.comp
    (TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
      (Gamma N₀).map_sl2zToPSL2R_le_range_psl2zToPSL2R)

theorem coe_jXFull (N₀ : ℕ) [NeZero N₀] :
    ⇑(jXFull N₀) =
      jSphere ∘ compactifiedQuotientMap (Gamma N₀).map_sl2zToPSL2R_le_range_psl2zToPSL2R := by
  simp [jXFull, RiemannSurface.FiniteHolomorphicMap.coe_comp, coe_jFiniteHolomorphicMap,
    TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]

/-- `RatFunc ℂ →ₐ[ℂ] ℳ(X(N₀))` induced by `jXFull N₀`. -/
def ratFuncHomXFull (N₀ : ℕ) [NeZero N₀] :
    RatFunc ℂ →ₐ[ℂ] RiemannSurface.MeromorphicFunction (XFull N₀) :=
  (RiemannSurface.MeromorphicFunction.comapₐ (jXFull N₀) (jXFull N₀).holomorphic
    (jXFull N₀).nonconstant).comp RiemannSurface.MeromorphicFunction.ratFuncEquiv.toAlgHom

/-- Helper: there exists a point `z₀ ∈ ℍ` outside the `SL₂(ℤ)`-orbits of `i` and `ρ`. -/
private lemma exists_nonElliptic_point :
    ∃ z₀ : ℍ,
      Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) z₀ ∉ psl2zToPSL2R.range.ellipticOrbits ∧
      (∀ γ : SL(2, ℤ), γ • UpperHalfPlane.I ≠ z₀) ∧
      (∀ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ ≠ z₀) := by
  have hSL_count : Countable SL(2, ℤ) :=
    Function.Injective.countable (f := fun A : SL(2, ℤ) ↦ fun i j ↦ (A : Matrix _ _ ℤ) i j)
      fun A B h ↦ Subtype.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)
  let B : Set ℍ := (⋃ g : SL(2, ℤ), {g • UpperHalfPlane.I}) ∪
    (⋃ g : SL(2, ℤ), {g • UpperHalfPlane.ρ})
  have hB_count : B.Countable := (Set.countable_iUnion fun _ ↦ Set.countable_singleton _).union
    (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
  obtain ⟨t, ht⟩ : ((Set.univ : Set ℝ) \ ((fun z : ℍ ↦ (z : ℂ).re) '' B)).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h ↦
      Set.not_countable_univ ((hB_count.image _).mono (Set.sdiff_eq_empty.1 h))
  let z₀ : ℍ := ⟨t + Complex.I, by simp⟩
  have hz₀ : z₀ ∉ B := fun hz ↦ ht.2 ⟨z₀, hz, by simp [z₀]⟩
  have hI : ∀ γ : SL(2, ℤ), γ • UpperHalfPlane.I ≠ z₀ := fun γ h ↦
    hz₀ (Or.inl (Set.mem_iUnion.mpr ⟨γ, h.symm⟩))
  have hρ : ∀ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ ≠ z₀ := fun γ h ↦
    hz₀ (Or.inr (Set.mem_iUnion.mpr ⟨γ, h.symm⟩))
  refine ⟨z₀, ?_, hI, hρ⟩
  rw [ellipticOrbits_psl2zToPSL2RRange]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h1 | h1)
  · rw [Quotient.eq, orbitRel_apply, mem_orbit_iff] at h1
    obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ := h1
    induction g using QuotientGroup.induction_on with
    | H γ =>
      have hg' : sl2zToPSL2R γ • UpperHalfPlane.ρ = z₀ := by
        simpa only [Subgroup.mk_smul, psl2zToPSL2R_mk] using hg
      rw [UpperHalfPlane.sl2zToPSL2R_smul] at hg'
      exact hρ γ hg'
  · rw [Quotient.eq, orbitRel_apply, mem_orbit_iff] at h1
    obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ := h1
    induction g using QuotientGroup.induction_on with
    | H γ =>
      have hg' : sl2zToPSL2R γ • UpperHalfPlane.I = z₀ := by
        simpa only [Subgroup.mk_smul, psl2zToPSL2R_mk] using hg
      rw [UpperHalfPlane.sl2zToPSL2R_smul] at hg'
      exact hI γ hg'

/-- Pullback of `tateA N₀` and `tateB N₀` from `X₁(N₀)` to `X(N₀)`, together with their
`S`-conjugates, separates every non-elliptic interior point from all other `Γ(N₀)`-orbits
when `4 ≤ N₀`. -/
private theorem sep_XFull_of_nonElliptic {N₀ : ℕ} (hN₀ : 4 ≤ N₀) [NeZero N₀]
    {z₁ z₂ : ℍ}
    (hfree : Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) z₁ ∉ psl2zToPSL2R.range.ellipticOrbits)
    (hall : ∀ f : RiemannSurface.MeromorphicFunction (XFull N₀),
      f (.ofQuotient (Quotient.mk _ z₁)) = f (.ofQuotient (Quotient.mk _ z₂))) :
    (.ofQuotient (Quotient.mk _ z₁) : XFull N₀) = .ofQuotient (Quotient.mk _ z₂) := by
  have hle : (Gamma N₀).map sl2zToPSL2R ≤ (Gamma1 N₀).map sl2zToPSL2R :=
    Subgroup.map_mono (Gamma_le_Gamma1 N₀)
  let π : RiemannSurface.MeromorphicFunction (X1 N₀) →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (XFull N₀) :=
    Subgroup.compactifiedQuotientComap hle
  have hπ : ∀ (g : RiemannSurface.MeromorphicFunction (X1 N₀)) (w : ℍ),
      π g (.ofQuotient (Quotient.mk _ w)) = g (.ofQuotient (Quotient.mk _ w)) := fun g w ↦ by
    simp [π, Subgroup.compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient,
      TauCeti.Setoid.map_of_le_mk]
  have hAB1 : (.ofQuotient (Quotient.mk'' z₁) : X1 N₀) = .ofQuotient (Quotient.mk'' z₂) := by
    rw [← tateA_eq_and_tateB_eq_iff_ofQuotient_eq hN₀]
    exact ⟨by simpa only [hπ, Quotient.mk''_eq_mk] using hall (π (tateA N₀)),
      by simpa only [hπ, Quotient.mk''_eq_mk] using hall (π (tateB N₀))⟩
  have hABS : (.ofQuotient (Quotient.mk'' (_root_.ModularGroup.S⁻¹ • z₁)) : X1 N₀) =
      .ofQuotient (Quotient.mk'' (_root_.ModularGroup.S⁻¹ • z₂)) := by
    rw [← tateA_eq_and_tateB_eq_iff_ofQuotient_eq hN₀]
    have hA := hall (leftModAct N₀ _root_.ModularGroup.S (π (tateA N₀)))
    have hB := hall (leftModAct N₀ _root_.ModularGroup.S (π (tateB N₀)))
    simpa only [leftModAct_apply_ofQuotient, hπ, Quotient.mk''_eq_mk] using And.intro hA hB
  rw [CompactifiedQuotient.ofQuotient.injEq, Quotient.eq'', orbitRel_apply,
    mem_orbit_iff] at hAB1 hABS
  obtain ⟨⟨_, ⟨γ₁, hγ₁, rfl⟩⟩, h1⟩ := hAB1
  obtain ⟨⟨_, ⟨γ₂, hγ₂, rfl⟩⟩, h2⟩ := hABS
  change sl2zToPSL2R γ₁ • z₂ = z₁ at h1
  change sl2zToPSL2R γ₂ • (_root_.ModularGroup.S⁻¹ • z₂) = _root_.ModularGroup.S⁻¹ • z₁ at h2
  rw [UpperHalfPlane.sl2zToPSL2R_smul] at h1 h2
  have h1' : γ₁⁻¹ • z₁ = z₂ := by rw [← h1, inv_smul_smul]
  have hfix : (_root_.ModularGroup.S * γ₂ * _root_.ModularGroup.S⁻¹ * γ₁⁻¹) • z₁ = z₁ := by
    rw [mul_smul, h1', mul_smul, mul_smul, h2, smul_inv_smul]
  have hstab : stabilizer psl2zToPSL2R.range z₁ = ⊥ := by
    rwa [Subgroup.quotientMk_mem_ellipticOrbits_iff, mem_freeLocus, not_not] at hfree
  have hpsl1 : sl2zToPSL2R (_root_.ModularGroup.S * γ₂ * _root_.ModularGroup.S⁻¹ * γ₁⁻¹) = 1 := by
    have hmem : (⟨sl2zToPSL2R (_root_.ModularGroup.S * γ₂ * _root_.ModularGroup.S⁻¹ * γ₁⁻¹),
        ⟨QuotientGroup.mk _, psl2zToPSL2R_mk _⟩⟩ : psl2zToPSL2R.range) ∈
        stabilizer psl2zToPSL2R.range z₁ := by
      change sl2zToPSL2R (_root_.ModularGroup.S * γ₂ * _root_.ModularGroup.S⁻¹ * γ₁⁻¹) • z₁ = z₁
      rwa [UpperHalfPlane.sl2zToPSL2R_smul]
    rw [hstab, Subgroup.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hcent : _root_.ModularGroup.S * γ₂ * _root_.ModularGroup.S⁻¹ * γ₁⁻¹ ∈
      Subgroup.center SL(2, ℤ) := by
    rw [← sl2zToPSL2R_ker]; exact hpsl1
  have hconj_mem :
      _root_.ModularGroup.S⁻¹ * γ₁ * _root_.ModularGroup.S ∈ (Gamma1 N₀).withCenter := by
    have hS : _root_.ModularGroup.S⁻¹ * γ₁ * _root_.ModularGroup.S * γ₂⁻¹ ∈
        Subgroup.center SL(2, ℤ) := by
      have hinv : (_root_.ModularGroup.S * γ₂ * _root_.ModularGroup.S⁻¹ * γ₁⁻¹)⁻¹ ∈
          Subgroup.center SL(2, ℤ) := inv_mem hcent
      have hconj := (inferInstance : (Subgroup.center SL(2, ℤ)).Normal).conj_mem _ hinv
        _root_.ModularGroup.S⁻¹
      simpa [mul_assoc, _root_.mul_inv_rev] using hconj
    rw [Subgroup.mem_withCenter_iff]
    refine ⟨γ₂, hγ₂, _root_.ModularGroup.S⁻¹ * γ₁ * _root_.ModularGroup.S * γ₂⁻¹, hS, ?_⟩
    have hcomm := Subgroup.mem_center_iff.mp hS γ₂
    calc γ₂ * (_root_.ModularGroup.S⁻¹ * γ₁ * _root_.ModularGroup.S * γ₂⁻¹)
        = (_root_.ModularGroup.S⁻¹ * γ₁ * _root_.ModularGroup.S * γ₂⁻¹) * γ₂ := hcomm
      _ = _root_.ModularGroup.S⁻¹ * γ₁ * _root_.ModularGroup.S := by group
  have h10_zero : ((_root_.ModularGroup.S⁻¹ * γ₁ * _root_.ModularGroup.S : SL(2, ℤ)) 1 0 :
      ZMod N₀) = 0 := by
    have h10 : Gamma1 N₀ ≤ Gamma0 N₀ := fun g hg ↦
      Gamma0_mem.mpr ((Gamma1_mem N₀ g).mp hg).2.2
    have hle0 : (Gamma1 N₀).withCenter ≤ Gamma0 N₀ := withCenter_le_Gamma0 h10
    exact Gamma0_mem.mp (hle0 hconj_mem)
  have hS_inv : ((_root_.ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![0, 1], ![-1, 0]] := by
    have hprod : ((_root_.ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![0, 1], ![-1, 0]] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [_root_.ModularGroup.S]
    calc ((_root_.ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
        = ((_root_.ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * 1 :=
            (Matrix.mul_one _).symm
      _ = ((_root_.ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            (((_root_.ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
              Matrix.of ![![0, 1], ![-1, 0]]) := by rw [hprod]
      _ = (((_root_.ModularGroup.S⁻¹ * _root_.ModularGroup.S : SL(2, ℤ)) :
            Matrix (Fin 2) (Fin 2) ℤ)) * Matrix.of ![![0, 1], ![-1, 0]] := by
          rw [← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
      _ = Matrix.of ![![0, 1], ![-1, 0]] := by
          rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have h01_zero : ((γ₁ 0 1 : ℤ) : ZMod N₀) = 0 := by
    have hcalc : (((_root_.ModularGroup.S⁻¹ * γ₁ * _root_.ModularGroup.S : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) 1 0) = -(γ₁ 0 1) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hS_inv]
      simp [_root_.ModularGroup.S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hcalc, Int.cast_neg, neg_eq_zero] at h10_zero
    exact h10_zero
  have hγ₁_Gamma : γ₁ ∈ Gamma N₀ := by
    obtain ⟨h00, h11, h10⟩ := (Gamma1_mem N₀ γ₁).mp hγ₁
    rw [Gamma_mem]
    exact ⟨h00, h01_zero, h10, h11⟩
  rw [CompactifiedQuotient.ofQuotient.injEq, Quotient.eq, orbitRel_apply, mem_orbit_iff]
  exact ⟨⟨sl2zToPSL2R γ₁, Subgroup.mem_map_of_mem _ hγ₁_Gamma⟩, by
    change sl2zToPSL2R γ₁ • z₂ = z₁; rwa [UpperHalfPlane.sl2zToPSL2R_smul]⟩

/-- The kernel of `leftModAct N₀` is `(Gamma N₀).withCenter` for `4 ≤ N₀`. -/
theorem ker_leftModAct_eq_withCenter {N₀ : ℕ} (hN₀ : 4 ≤ N₀) [NeZero N₀] :
    (leftModAct N₀).ker = (Gamma N₀).withCenter := by
  apply le_antisymm
  · intro γ hγ
    obtain ⟨z₀, hfree, -, -⟩ := exists_nonElliptic_point
    have hall : ∀ f : RiemannSurface.MeromorphicFunction (XFull N₀),
        f (.ofQuotient (Quotient.mk _ z₀)) = f (.ofQuotient (Quotient.mk _ (γ⁻¹ • z₀))) := by
      intro f
      have h1 := congrArg (fun e : RiemannSurface.MeromorphicFunction (XFull N₀) ≃ₐ[ℂ]
          RiemannSurface.MeromorphicFunction (XFull N₀) ↦
        e f (.ofQuotient (Quotient.mk _ z₀))) hγ
      simpa only [AlgEquiv.one_apply, leftModAct_apply_ofQuotient] using h1.symm
    have heq := sep_XFull_of_nonElliptic hN₀ hfree hall
    rw [CompactifiedQuotient.ofQuotient.injEq, Quotient.eq, orbitRel_apply, mem_orbit_iff] at heq
    obtain ⟨⟨_, ⟨δ, hδ, rfl⟩⟩, hδz⟩ := heq
    change sl2zToPSL2R δ • (γ⁻¹ • z₀) = z₀ at hδz
    rw [UpperHalfPlane.sl2zToPSL2R_smul, ← mul_smul] at hδz
    have hstab : stabilizer psl2zToPSL2R.range z₀ = ⊥ := by
      rwa [Subgroup.quotientMk_mem_ellipticOrbits_iff, mem_freeLocus, not_not] at hfree
    have hpsl1 : sl2zToPSL2R (δ * γ⁻¹) = 1 := by
      have hmem : (⟨sl2zToPSL2R (δ * γ⁻¹), ⟨QuotientGroup.mk _, psl2zToPSL2R_mk _⟩⟩ :
          psl2zToPSL2R.range) ∈ stabilizer psl2zToPSL2R.range z₀ := by
        change sl2zToPSL2R (δ * γ⁻¹) • z₀ = z₀; rwa [UpperHalfPlane.sl2zToPSL2R_smul]
      rw [hstab, Subgroup.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    have hcent : δ * γ⁻¹ ∈ Subgroup.center SL(2, ℤ) := by rw [← sl2zToPSL2R_ker]; exact hpsl1
    have hγinv : γ⁻¹ ∈ (Gamma N₀).withCenter := by
      rw [Subgroup.mem_withCenter_iff]
      exact ⟨δ⁻¹, inv_mem hδ, δ * γ⁻¹, hcent, by group⟩
    exact inv_inv γ ▸ inv_mem hγinv
  · intro γ hγ
    rw [MonoidHom.mem_ker]
    have hpsl : sl2zToPSL2R γ⁻¹ ∈ (Gamma N₀).map sl2zToPSL2R := by
      obtain ⟨δ, hδ, z, hz, hdz⟩ := Subgroup.mem_withCenter_iff.mp (inv_mem hγ)
      refine ⟨δ, hδ, ?_⟩
      have hz0 : sl2zToPSL2R z = 1 := MonoidHom.mem_ker.mp (sl2zToPSL2R_ker.symm ▸ hz)
      rw [← hdz, map_mul, hz0, mul_one]
    exact Subgroup.compactifiedQuotientConjComap_of_mem hpsl
      (conjAct_sl2zToPSL2R_smul_Gamma N₀ γ)

/-- `[ℳ(X(N₀)) : ℂ(j)] = [SL₂(ℤ) : ±Γ(N₀)]` for `4 ≤ N₀`. -/
theorem finrank_ratFunc_meromorphicFunction_XFull {N₀ : ℕ} (hN₀ : 4 ≤ N₀) [NeZero N₀] :
    let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (XFull N₀)) :=
      (ratFuncHomXFull N₀).toRingHom.toAlgebra
    Module.finrank (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (XFull N₀)) =
      (Gamma N₀).withCenter.index := by
  dsimp only
  have _ : (Gamma N₀).FiniteIndex := inferInstance
  have _ : CompactSpace (XFull N₀) :=
    (Gamma N₀).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (XFull N₀)) :=
    (ratFuncHomXFull N₀).toRingHom.toAlgebra
  have hdeg : RiemannSurface.degree (jXFull N₀) = (Gamma N₀).withCenter.index := by
    have h1 : RiemannSurface.degree (jXFull N₀) =
        RiemannSurface.degree jFiniteHolomorphicMap *
          RiemannSurface.degree
            (TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
              (Gamma N₀).map_sl2zToPSL2R_le_range_psl2zToPSL2R) :=
      RiemannSurface.degree_comp _ _
    have hj1 : RiemannSurface.degree jFiniteHolomorphicMap = 1 := by
      rw [show RiemannSurface.degree jFiniteHolomorphicMap = RiemannSurface.degree jSphere from
        congrArg RiemannSurface.degree coe_jFiniteHolomorphicMap, degree_jSphere]
    rw [h1, hj1, one_mul, TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]
    exact Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R (Gamma N₀)
  rw [← hdeg]
  obtain ⟨z₀, -, hI₀, hρ₀⟩ := exists_nonElliptic_point
  let y₀ : OnePoint ℂ := (TauCeti.ModularForm.j z₀ : OnePoint ℂ)
  have hy₀_br : y₀ ∉ (jXFull N₀).branchValues := by
    intro hy
    unfold jXFull at hy
    rw [RiemannSurface.FiniteHolomorphicMap.branchValues_comp] at hy
    have hjbr : jFiniteHolomorphicMap.branchValues = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false,
        RiemannSurface.FiniteHolomorphicMap.mem_branchValues_iff]
      rintro ⟨u, -, hlt⟩
      have hle := RiemannSurface.localMultiplicity_le_degree jFiniteHolomorphicMap u
      have hdeg1 : RiemannSurface.degree jFiniteHolomorphicMap = 1 := by
        rw [show RiemannSurface.degree jFiniteHolomorphicMap = RiemannSurface.degree jSphere from
          congrArg RiemannSurface.degree coe_jFiniteHolomorphicMap, degree_jSphere]
      omega
    rw [hjbr, Set.union_empty] at hy
    rcases hy with ⟨u, hu, hju⟩
    rw [coe_jFiniteHolomorphicMap] at hju
    rcases TauCeti.Fuchsian.branchValues_subset_ellipticOrbits_union_cusps
      (Gamma N₀).map_sl2zToPSL2R_le_range_psl2zToPSL2R hu with ⟨q, hq, rfl⟩ | ⟨C, rfl⟩
    · rw [ellipticOrbits_psl2zToPSL2RRange] at hq
      rcases hq with rfl | rfl
      · have hj : TauCeti.ModularForm.j z₀ = TauCeti.ModularForm.j UpperHalfPlane.ρ := by
          have := hju.symm.trans (coe_jBiholomorph ▸ jBiholomorph_ρ)
          exact (OnePoint.coe_injective this).trans TauCeti.ModularForm.j_ρ.symm
        obtain ⟨g, hg⟩ := j_eq_j_iff.mp hj.symm
        exact hρ₀ g hg
      · have hj : TauCeti.ModularForm.j z₀ = TauCeti.ModularForm.j UpperHalfPlane.I := by
          have := hju.symm.trans (coe_jBiholomorph ▸ jBiholomorph_I)
          exact (OnePoint.coe_injective this).trans TauCeti.ModularForm.j_I.symm
        obtain ⟨g, hg⟩ := j_eq_j_iff.mp hj.symm
        exact hI₀ g hg
    · rw [jSphere_ofCusp] at hju
      exact OnePoint.coe_ne_infty _ hju.symm
  refine RiemannSurface.MeromorphicFunction.finrank_ratFunc_eq_degree_of_pairwise_separated_fiber
    (jXFull N₀) rfl hy₀_br fun x₁ hx₁ x₂ hx₂ hne ↦ ?_
  have hget (x : XFull N₀) (hx : x ∈ (jXFull N₀) ⁻¹' {y₀}) :
      ∃ z : ℍ, x = .ofQuotient (Quotient.mk _ z) ∧
        TauCeti.ModularForm.j z = TauCeti.ModularForm.j z₀ := by
    cases x with
    | ofCusp C =>
      rw [Set.mem_preimage, Set.mem_singleton_iff, coe_jXFull, Function.comp_apply,
        compactifiedQuotientMap_ofCusp, jSphere_ofCusp] at hx
      exact (OnePoint.coe_ne_infty _ hx.symm).elim
    | ofQuotient p =>
      induction p using Quotient.inductionOn with
      | h z =>
        rw [Set.mem_preimage, Set.mem_singleton_iff, coe_jXFull, Function.comp_apply,
          compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk,
          jSphere_ofQuotient, jQuotient_mk] at hx
        exact ⟨z, rfl, OnePoint.coe_injective hx⟩
  obtain ⟨z₁, rfl, hj₁⟩ := hget x₁ hx₁
  obtain ⟨z₂, rfl, -⟩ := hget x₂ hx₂
  by_contra! hall
  obtain ⟨g₀, hg₀⟩ := j_eq_j_iff.mp hj₁
  have hfree₁ : Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) z₁ ∉
      psl2zToPSL2R.range.ellipticOrbits := by
    rw [ellipticOrbits_psl2zToPSL2RRange]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h1 | h1)
    · rw [Quotient.eq, orbitRel_apply, mem_orbit_iff] at h1
      obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ := h1
      induction g using QuotientGroup.induction_on with
      | H γ =>
        have hg' : sl2zToPSL2R γ • UpperHalfPlane.ρ = z₁ := by
          simpa only [Subgroup.mk_smul, psl2zToPSL2R_mk] using hg
        rw [UpperHalfPlane.sl2zToPSL2R_smul] at hg'
        exact hρ₀ (g₀ * γ) (by rw [mul_smul, hg', hg₀])
    · rw [Quotient.eq, orbitRel_apply, mem_orbit_iff] at h1
      obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ := h1
      induction g using QuotientGroup.induction_on with
      | H γ =>
        have hg' : sl2zToPSL2R γ • UpperHalfPlane.I = z₁ := by
          simpa only [Subgroup.mk_smul, psl2zToPSL2R_mk] using hg
        rw [UpperHalfPlane.sl2zToPSL2R_smul] at hg'
        exact hI₀ (g₀ * γ) (by rw [mul_smul, hg', hg₀])
  exact hne (sep_XFull_of_nonElliptic hN₀ hfree₁ hall)

/-- Fixed-field identification `φ_H.fieldRange = fixedField (H.map (leftModAct N₀))` for any
subgroup `H ≤ SL₂(ℤ)` containing `Γ(N₀)` whose modular curve satisfies
`[ℳ(X(H)) : ℂ(j)] = [SL₂(ℤ) : ±H]`. -/
private theorem fieldRange_comap_eq_fixedField {N₀ : ℕ} (hN₀ : 4 ≤ N₀) [NeZero N₀]
    {H : Subgroup SL(2, ℤ)} (hΓH : Gamma N₀ ≤ H)
    (ιH : RatFunc ℂ →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction ((H.map sl2zToPSL2R).CompactifiedQuotient))
    (hcomp_R : (Subgroup.compactifiedQuotientComap (Subgroup.map_mono hΓH :
        (Gamma N₀).map sl2zToPSL2R ≤ H.map sl2zToPSL2R)).comp ιH = ratFuncHomXFull N₀)
    (hfinH :
      let _ : Algebra (RatFunc ℂ)
          (RiemannSurface.MeromorphicFunction ((H.map sl2zToPSL2R).CompactifiedQuotient)) :=
        ιH.toRingHom.toAlgebra
      Module.finrank (RatFunc ℂ)
        (RiemannSurface.MeromorphicFunction ((H.map sl2zToPSL2R).CompactifiedQuotient)) =
        H.withCenter.index) :
    (Subgroup.compactifiedQuotientComap (Subgroup.map_mono hΓH :
        (Gamma N₀).map sl2zToPSL2R ≤ H.map sl2zToPSL2R)).fieldRange =
      IntermediateField.fixedField (H.map (leftModAct N₀)) := by
  have _ : (Gamma N₀).FiniteIndex := inferInstance
  have _ : H.FiniteIndex := Subgroup.finiteIndex_of_le hΓH
  let L := RiemannSurface.MeromorphicFunction (XFull N₀)
  let φ : RiemannSurface.MeromorphicFunction ((H.map sl2zToPSL2R).CompactifiedQuotient) →ₐ[ℂ] L :=
    Subgroup.compactifiedQuotientComap (Subgroup.map_mono hΓH)
  let G := (leftModAct N₀).range
  let GH := H.map (leftModAct N₀)
  have hker : (leftModAct N₀).ker = (Gamma N₀).withCenter := ker_leftModAct_eq_withCenter hN₀
  have hG_fin : Finite G := by
    have _ : ((leftModAct N₀).ker).FiniteIndex := by
      rw [hker]; exact Subgroup.finiteIndex_of_le (Gamma N₀).le_withCenter
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (leftModAct N₀)).toEquiv
  have hGH_le_G : GH ≤ G := by rintro _ ⟨γ, -, rfl⟩; exact ⟨γ, rfl⟩
  have hGH_fin : Finite GH := Finite.Set.subset (G : Set _) hGH_le_G
  have hwc_le : (Gamma N₀).withCenter ≤ H.withCenter := by
    rw [Subgroup.withCenter_def, Subgroup.withCenter_def]
    exact sup_le_sup_right hΓH _
  have hcard_GH : Nat.card GH = (Gamma N₀).withCenter.relIndex H.withCenter := by
    let fH : H.withCenter →* GH :=
      { toFun := fun g ↦ ⟨leftModAct N₀ g.1, by
          obtain ⟨δ, hδ, z, hz, hdz⟩ := Subgroup.mem_withCenter_iff.mp g.2
          refine ⟨δ, hδ, ?_⟩
          have hz_ker : z ∈ (leftModAct N₀).ker := by
            rw [hker, Subgroup.mem_withCenter_iff]
            exact ⟨1, one_mem _, z, hz, one_mul z⟩
          rw [← hdz, map_mul, MonoidHom.mem_ker.mp hz_ker, mul_one]⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
    have hfH_surj : Function.Surjective fH := by
      rintro ⟨_, ⟨γ, hγ, rfl⟩⟩
      exact ⟨⟨γ, H.le_withCenter hγ⟩, rfl⟩
    have hfH_ker : fH.ker = (Gamma N₀).withCenter.subgroupOf H.withCenter := by
      ext ⟨γ, hγ⟩
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      change leftModAct N₀ γ = 1 ↔ γ ∈ (Gamma N₀).withCenter
      rw [← MonoidHom.mem_ker, hker]
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fH hfH_surj).toEquiv
    rw [← Subgroup.index_eq_card, hfH_ker] at h1
    exact h1.symm
  have hle_fix : φ.fieldRange ≤ IntermediateField.fixedField GH := by
    rintro _ ⟨f, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨γ, hγ, rfl⟩
    have hHconj : ConjAct.toConjAct (sl2zToPSL2R γ⁻¹) • (H.map sl2zToPSL2R) =
        H.map sl2zToPSL2R := by
      have hmem : sl2zToPSL2R γ⁻¹ ∈ H.map sl2zToPSL2R := Subgroup.mem_map_of_mem _ (inv_mem hγ)
      have hmem' : sl2zToPSL2R γ ∈ H.map sl2zToPSL2R := Subgroup.mem_map_of_mem _ hγ
      have hmem_inv : (sl2zToPSL2R γ)⁻¹ ∈ H.map sl2zToPSL2R := by rwa [← map_inv]
      ext x
      simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv,
        ConjAct.ofConjAct_toConjAct, inv_inv]
      exact ⟨fun h ↦ by
          have := mul_mem (mul_mem hmem h) hmem'
          simpa [map_inv, mul_assoc] using this,
        fun h ↦ mul_mem (mul_mem hmem' h) hmem_inv⟩
    have hcomm := Subgroup.compactifiedQuotientConjComap_compactifiedQuotientComap
      (conjAct_sl2zToPSL2R_smul_Gamma N₀ γ) hHconj (Subgroup.map_mono hΓH) (Subgroup.map_mono hΓH) f
    have htriv := Subgroup.compactifiedQuotientConjComap_of_mem
      (Subgroup.mem_map_of_mem sl2zToPSL2R (inv_mem hγ)) hHconj
    change Subgroup.compactifiedQuotientConjComap (conjAct_sl2zToPSL2R_smul_Gamma N₀ γ) (φ f) = φ f
    dsimp only [φ]
    rw [hcomm, htriv, AlgEquiv.coe_refl, id]
  have hR_le_GH : (ratFuncHomXFull N₀).fieldRange ≤ IntermediateField.fixedField GH := by
    rintro _ ⟨r, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨γ, -, rfl⟩
    have hj_inv : ∀ y : XFull N₀,
        jXFull N₀ (Subgroup.compactifiedQuotientConj (conjAct_sl2zToPSL2R_smul_Gamma N₀ γ) y) =
          jXFull N₀ y := fun y ↦ by
      cases y with
      | ofQuotient p =>
        induction p using Quotient.inductionOn with
        | h z =>
          rw [Subgroup.compactifiedQuotientConj_ofQuotient, Subgroup.quotientConjHomeomorph_mk,
            coe_jXFull, Function.comp_apply, Function.comp_apply,
            compactifiedQuotientMap_ofQuotient, compactifiedQuotientMap_ofQuotient,
            TauCeti.Setoid.map_of_le_mk, TauCeti.Setoid.map_of_le_mk, jSphere_ofQuotient,
            jSphere_ofQuotient]
          congr 1
          apply congrArg jQuotient
          rw [Quotient.eq'', orbitRel_apply, mem_orbit_iff]
          exact ⟨⟨sl2zToPSL2R γ⁻¹, ⟨QuotientGroup.mk γ⁻¹, psl2zToPSL2R_mk _⟩⟩, rfl⟩
      | ofCusp c =>
        rw [Subgroup.compactifiedQuotientConj_ofCusp, coe_jXFull, Function.comp_apply,
          Function.comp_apply, compactifiedQuotientMap_ofCusp, compactifiedQuotientMap_ofCusp,
          jSphere_ofCusp, jSphere_ofCusp]
    ext x
    change Subgroup.compactifiedQuotientConjComap (conjAct_sl2zToPSL2R_smul_Gamma N₀ γ)
      (ratFuncHomXFull N₀ r) x = (ratFuncHomXFull N₀ r) x
    rw [Subgroup.compactifiedQuotientConjComap_apply]
    simp only [ratFuncHomXFull, AlgHom.comp_apply, RiemannSurface.MeromorphicFunction.comapₐ_apply,
      RiemannSurface.MeromorphicFunction.comap_apply, hj_inv]
  have hH_pos : 0 < H.withCenter.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero
  have hfinL :
      let _ : Algebra (RatFunc ℂ) L := (ratFuncHomXFull N₀).toRingHom.toAlgebra
      Module.finrank (RatFunc ℂ) L = H.withCenter.index * Nat.card GH := by
    dsimp only
    rw [finrank_ratFunc_meromorphicFunction_XFull hN₀, hcard_GH, mul_comm]
    exact (Subgroup.relIndex_mul_index hwc_le).symm
  exact fieldRange_eq_fixedField_of_finrank_eq (ratFuncHomXFull N₀) ιH φ hcomp_R GH
    hle_fix hR_le_GH H.withCenter.index hH_pos hfinH hfinL

/-- **Coset Trace Evaluation on `ℳ(X_Δ) / ℳ(X₁(M))`**: at any `z ∈ ℍ` where `h` is finite on all
coset translates `γ⁻¹ • z` (`γ ∈ Γ₁(M) / Δ`), the trace `(Tr_{π₁} h)(z)` equals the sum of those
values. -/
theorem algebraTrace_corComapLeft_apply_ofQuotient {M : ℕ} [NeZero M] (hM : 5 ≤ M) (n : ℕ)
    [NeZero n] (h : RiemannSurface.MeromorphicFunction (X1Cor M n)) (z : ℍ)
    (c : ↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M) → ℂ)
    (hc : ∀ q : ↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M),
      h (.ofQuotient (Quotient.mk _ ((q.out : SL(2, ℤ))⁻¹ • z))) = (c q : OnePoint ℂ)) :
    let _ : Algebra (RiemannSurface.MeromorphicFunction (X1 M))
        (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
      (corComapLeft M n).toRingHom.toAlgebra
    let _ : Fintype (↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M)) :=
      Fintype.ofFinite _
    (Algebra.trace (RiemannSurface.MeromorphicFunction (X1 M))
        (RiemannSurface.MeromorphicFunction (X1Cor M n)) h)
      (.ofQuotient (Quotient.mk _ z)) =
      ((∑ q : ↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M), c q : ℂ) :
        OnePoint ℂ) := by
  dsimp only
  let _ : Algebra (RiemannSurface.MeromorphicFunction (X1 M))
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    (corComapLeft M n).toRingHom.toAlgebra
  let _ : Fintype (↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M)) :=
    Fintype.ofFinite _
  set N₀ : ℕ := M * n
  have _ : NeZero N₀ := ⟨Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne n)⟩
  have hN₀ : 4 ≤ N₀ := by
    have hn1 : 1 ≤ n := NeZero.one_le
    dsimp only [N₀]; nlinarith
  have hΓH₂ : Gamma N₀ ≤ gamma1InterUpper M n := Gamma_mul_le_gamma1InterUpper M n
  have hΓH₁ : Gamma N₀ ≤ Gamma1 M := hΓH₂.trans (gamma1InterUpper_le_Gamma1 M n)
  let φ₁ : RiemannSurface.MeromorphicFunction (X1 M) →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (XFull N₀) :=
    Subgroup.compactifiedQuotientComap (Subgroup.map_mono hΓH₁)
  let φ₂ : RiemannSurface.MeromorphicFunction (X1Cor M n) →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (XFull N₀) :=
    Subgroup.compactifiedQuotientComap (Subgroup.map_mono hΓH₂)
  have hcomp : φ₂.comp (corComapLeft M n) = φ₁ := by
    ext f x
    cases x with
    | ofQuotient p =>
      induction p using Quotient.inductionOn with
      | h w =>
        simp [φ₁, φ₂, Subgroup.compactifiedQuotientComap_apply,
          compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk]
    | ofCusp c =>
      simp [φ₁, φ₂, Subgroup.compactifiedQuotientComap_apply, corComapLeft_apply,
        compactifiedQuotientMap_ofCusp]
  let G₁ := (Gamma1 M).map (leftModAct N₀)
  let G₂ := (gamma1InterUpper M n).map (leftModAct N₀)
  have hG₂_le_G₁ : G₂ ≤ G₁ := Subgroup.map_mono (gamma1InterUpper_le_Gamma1 M n)
  have hG_fin : Finite (leftModAct N₀).range := by
    have _ : ((leftModAct N₀).ker).FiniteIndex := by
      rw [ker_leftModAct_eq_withCenter hN₀]
      exact Subgroup.finiteIndex_of_le (Gamma N₀).le_withCenter
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (leftModAct N₀)).toEquiv
  have _ : Finite G₁ := Finite.Set.subset ((leftModAct N₀).range : Set _)
    (by rintro _ ⟨γ, -, rfl⟩; exact ⟨γ, rfl⟩)
  have _ : Finite G₂ := Finite.Set.subset ((leftModAct N₀).range : Set _)
    (by rintro _ ⟨γ, -, rfl⟩; exact ⟨γ, rfl⟩)
  have _ : Fintype (G₁ ⧸ G₂.subgroupOf G₁) := Fintype.ofFinite _
  have hcomp_R1 : φ₁.comp (ratFuncHomX1 M) = ratFuncHomXFull N₀ := by
    ext r x
    have hj : jGamma1 M (compactifiedQuotientMap (Subgroup.map_mono hΓH₁) x) = jXFull N₀ x := by
      cases x with
      | ofQuotient p =>
        induction p using Quotient.inductionOn with
        | h w =>
          rw [coe_jGamma1, coe_jXFull, Function.comp_apply, Function.comp_apply,
            compactifiedQuotientMap_ofQuotient, compactifiedQuotientMap_ofQuotient,
            compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk,
            TauCeti.Setoid.map_of_le_mk, TauCeti.Setoid.map_of_le_mk]
      | ofCusp c =>
        rw [coe_jGamma1, coe_jXFull, Function.comp_apply, Function.comp_apply,
          compactifiedQuotientMap_ofCusp, compactifiedQuotientMap_ofCusp,
          compactifiedQuotientMap_ofCusp, jSphere_ofCusp, jSphere_ofCusp]
    simp only [AlgHom.comp_apply, φ₁, ratFuncHomXFull,
      Subgroup.compactifiedQuotientComap_apply, ratFuncHomX1_apply,
      RiemannSurface.MeromorphicFunction.comapₐ_apply,
      RiemannSurface.MeromorphicFunction.comap_apply, AlgEquiv.toAlgHom_apply, hj]
  have hcomp_R2 : φ₂.comp (ratFuncHomX1Cor M n) = ratFuncHomXFull N₀ := by
    rw [ratFuncHomX1Cor_eq_comp M n, ← AlgHom.comp_assoc, hcomp, hcomp_R1]
  have hK₁ : φ₁.fieldRange = IntermediateField.fixedField G₁ := by
    refine fieldRange_comap_eq_fixedField hN₀ hΓH₁ (ratFuncHomX1 M) hcomp_R1 ?_
    have h1 := finrank_ratFunc_meromorphicFunction_X1 hM
    have hdeg : RiemannSurface.degree (jGamma1 M) = (Gamma1 M).withCenter.index := by
      have hc : RiemannSurface.degree (jGamma1 M) =
          RiemannSurface.degree jFiniteHolomorphicMap *
            RiemannSurface.degree
              (TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
                (Gamma1 M).map_sl2zToPSL2R_le_range_psl2zToPSL2R) :=
        RiemannSurface.degree_comp _ _
      have hj1 : RiemannSurface.degree jFiniteHolomorphicMap = 1 := by
        rw [show RiemannSurface.degree jFiniteHolomorphicMap = RiemannSurface.degree jSphere from
          congrArg RiemannSurface.degree coe_jFiniteHolomorphicMap, degree_jSphere]
      rw [hc, hj1, one_mul, TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]
      exact Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R (Gamma1 M)
    exact h1.trans hdeg
  have hK₂ : φ₂.fieldRange = IntermediateField.fixedField G₂ := by
    refine fieldRange_comap_eq_fixedField hN₀ hΓH₂ (ratFuncHomX1Cor M n) hcomp_R2 ?_
    have h1 := finrank_ratFunc_meromorphicFunction_X1Cor hM n
    have hdeg : RiemannSurface.degree (jX1Cor M n) = (gamma1InterUpper M n).withCenter.index := by
      have hcoe_eq : (jX1Cor M n : X1Cor M n → OnePoint ℂ) =
          (jFiniteHolomorphicMap.comp
            (TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
              (gamma1InterUpper M n).map_sl2zToPSL2R_le_range_psl2zToPSL2R) :
            X1Cor M n → OnePoint ℂ) := by
        rw [coe_jX1Cor, RiemannSurface.FiniteHolomorphicMap.coe_comp, coe_jFiniteHolomorphicMap,
          TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]
      have hc := (congrArg RiemannSurface.degree hcoe_eq).trans (RiemannSurface.degree_comp _ _)
      have hj1 : RiemannSurface.degree jFiniteHolomorphicMap = 1 := by
        rw [show RiemannSurface.degree jFiniteHolomorphicMap = RiemannSurface.degree jSphere from
          congrArg RiemannSurface.degree coe_jFiniteHolomorphicMap, degree_jSphere]
      rw [hc, hj1, one_mul, TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]
      exact Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R (gamma1InterUpper M n)
    exact h1.trans hdeg
  have htr_L :
      φ₁ (Algebra.trace (RiemannSurface.MeromorphicFunction (X1 M))
          (RiemannSurface.MeromorphicFunction (X1Cor M n)) h) =
        ∑ q : G₁ ⧸ G₂.subgroupOf G₁,
          ((q.out : G₁) : RiemannSurface.MeromorphicFunction (XFull N₀) ≃ₐ[ℂ]
            RiemannSurface.MeromorphicFunction (XFull N₀)) (φ₂ h) :=
    algHom_trace_eq_fixedField_sum_cosets (corComapLeft M n) φ₁ φ₂ hcomp G₁ G₂ hG₂_le_G₁
      hK₁ hK₂ (finiteDimensional_corComapLeft hM n) h
  have hneg1 : (-1 : SL(2, ℤ)) ∉ Gamma1 M := fun h1 ↦ by
    have := Nat.le_of_dvd two_pos (neg_one_mem_Gamma1_iff.mp h1); omega
  let ψ : ↥(Gamma1 M) →* G₁ := (leftModAct N₀).subgroupMap (Gamma1 M)
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨_, ⟨γ, hγ, rfl⟩⟩; exact ⟨⟨γ, hγ⟩, rfl⟩
  have hψ_pre : ∀ γ : ↥(Gamma1 M), ψ γ ∈ G₂.subgroupOf G₁ ↔
      γ ∈ (gamma1InterUpper M n).subgroupOf (Gamma1 M) := by
    intro ⟨γ, hγ⟩
    constructor
    · rintro ⟨δ, hδ, hδγ⟩
      have hδγ' : leftModAct N₀ δ = leftModAct N₀ γ := hδγ
      have hker_mem : δ⁻¹ * γ ∈ (leftModAct N₀).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hδγ', inv_mul_cancel]
      rw [ker_leftModAct_eq_withCenter hN₀, Subgroup.mem_withCenter_iff] at hker_mem
      obtain ⟨α, hα, z, hz, hαz⟩ := hker_mem
      have hz_sign : z = 1 ∨ z = -1 := by
        rw [Matrix.SpecialLinearGroup.mem_center_iff] at hz
        obtain ⟨r, hr2, hrz⟩ := hz
        have hr : r ^ 2 = 1 := by simpa [Fintype.card_fin] using hr2
        rcases sq_eq_one_iff.mp hr with rfl | rfl
        · left; exact Subtype.ext (by simpa using hrz.symm)
        · right; exact Subtype.ext (by
            ext i j; have := congrFun (congrFun hrz.symm i) j
            fin_cases i <;> fin_cases j <;> simpa using this)
      rcases hz_sign with rfl | rfl
      · rw [mul_one] at hαz
        have h1 : γ = δ * α := by rw [hαz, mul_inv_cancel_left]
        change γ ∈ gamma1InterUpper M n
        rw [h1]
        exact mul_mem hδ (hΓH₂ hα)
      · exfalso
        have hmem1 : (-1 : SL(2, ℤ)) ∈ Gamma1 M := by
          have h1 : α⁻¹ * (δ⁻¹ * γ) = -1 := by rw [← hαz, inv_mul_cancel_left]
          rw [← h1]
          exact mul_mem (inv_mem (hΓH₁ hα))
            (mul_mem (inv_mem (gamma1InterUpper_le_Gamma1 M n hδ)) hγ)
        exact hneg1 hmem1
    · intro hγ2
      exact ⟨γ, hγ2, rfl⟩
  let fQ : (↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M)) →
      (G₁ ⧸ G₂.subgroupOf G₁) :=
    Quotient.lift (fun g : ↥(Gamma1 M) ↦ QuotientGroup.mk (ψ g)) fun g₁ g₂ hab ↦ by
      have h1 : g₁⁻¹ * g₂ ∈ (gamma1InterUpper M n).subgroupOf (Gamma1 M) :=
        QuotientGroup.leftRel_apply.mp hab
      apply QuotientGroup.eq.mpr
      simpa only [map_mul, map_inv] using (hψ_pre (g₁⁻¹ * g₂)).mpr h1
  let eQ : (↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M)) ≃
      (G₁ ⧸ G₂.subgroupOf G₁) :=
    Equiv.ofBijective fQ
      ⟨by
        intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn with
        | h g₁ =>
          induction q₂ using Quotient.inductionOn with
          | h g₂ =>
            change QuotientGroup.mk (ψ g₁) = QuotientGroup.mk (ψ g₂) at hq
            rw [QuotientGroup.eq] at hq ⊢
            have h1 : ψ (g₁⁻¹ * g₂) ∈ G₂.subgroupOf G₁ := by simpa [map_mul, map_inv] using hq
            exact (hψ_pre _).mp h1,
       by
        intro q
        induction q using Quotient.inductionOn with
        | h g =>
          obtain ⟨γ, rfl⟩ := hψ_surj g
          exact ⟨QuotientGroup.mk γ, rfl⟩⟩
  have htr_val :
      (Algebra.trace (RiemannSurface.MeromorphicFunction (X1 M))
          (RiemannSurface.MeromorphicFunction (X1Cor M n)) h)
        (.ofQuotient (Quotient.mk _ z)) =
      (∑ q : G₁ ⧸ G₂.subgroupOf G₁,
        ((q.out : G₁) : RiemannSurface.MeromorphicFunction (XFull N₀) ≃ₐ[ℂ]
          RiemannSurface.MeromorphicFunction (XFull N₀)) (φ₂ h))
        (.ofQuotient (Quotient.mk _ z)) := by
    have h1 := congrArg (fun f : RiemannSurface.MeromorphicFunction (XFull N₀) ↦
      f (.ofQuotient (Quotient.mk _ z))) htr_L
    simpa only [φ₁, Subgroup.compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient,
      TauCeti.Setoid.map_of_le_mk] using h1
  rw [htr_val]
  have hterm_val : ∀ q : G₁ ⧸ G₂.subgroupOf G₁,
      (((q.out : G₁) : RiemannSurface.MeromorphicFunction (XFull N₀) ≃ₐ[ℂ]
          RiemannSurface.MeromorphicFunction (XFull N₀)) (φ₂ h))
        (.ofQuotient (Quotient.mk _ z)) =
        (c (eQ.symm q) : OnePoint ℂ) := by
    intro q
    set q₀ := eQ.symm q
    have hq_eq : eQ q₀ = q := eQ.apply_symm_apply q
    have hmk_eq : QuotientGroup.mk (ψ q₀.out) = q := by
      rw [← hq_eq]
      conv_rhs => rw [← Quotient.out_eq q₀]
      rfl
    have hcos : (q.out : G₁)⁻¹ * ψ q₀.out ∈ G₂.subgroupOf G₁ :=
      QuotientGroup.eq.mp ((Quotient.out_eq q).trans hmk_eq.symm)
    obtain ⟨δ, hδ, hδ_eq⟩ := hcos
    have hq_act :
        ((q.out : G₁) : RiemannSurface.MeromorphicFunction (XFull N₀) ≃ₐ[ℂ]
          RiemannSurface.MeromorphicFunction (XFull N₀)) (φ₂ h) =
        leftModAct N₀ (q₀.out : SL(2, ℤ)) (φ₂ h) := by
      have h1 :
          ((q.out : G₁) : RiemannSurface.MeromorphicFunction (XFull N₀) ≃ₐ[ℂ]
            RiemannSurface.MeromorphicFunction (XFull N₀)) =
          leftModAct N₀ (q₀.out : SL(2, ℤ)) * (leftModAct N₀ δ)⁻¹ := by
        have h2 :
            ((q.out : G₁) : RiemannSurface.MeromorphicFunction (XFull N₀) ≃ₐ[ℂ]
              RiemannSurface.MeromorphicFunction (XFull N₀))⁻¹ *
              leftModAct N₀ (q₀.out : SL(2, ℤ)) =
            leftModAct N₀ δ := hδ_eq.symm
        calc ((q.out : G₁) : RiemannSurface.MeromorphicFunction (XFull N₀) ≃ₐ[ℂ]
              RiemannSurface.MeromorphicFunction (XFull N₀))
            = ((q.out : G₁) : _) * (leftModAct N₀ δ * (leftModAct N₀ δ)⁻¹) := by simp
          _ = (((q.out : G₁) : _) * leftModAct N₀ δ) * (leftModAct N₀ δ)⁻¹ := by rw [mul_assoc]
          _ = leftModAct N₀ (q₀.out : SL(2, ℤ)) * (leftModAct N₀ δ)⁻¹ := by
              rw [← h2, mul_inv_cancel_left]
      have hfix : (leftModAct N₀ δ)⁻¹ (φ₂ h) = φ₂ h := by
        have hmem : φ₂ h ∈ IntermediateField.fixedField G₂ := hK₂ ▸ ⟨h, rfl⟩
        exact (IntermediateField.mem_fixedField_iff G₂ (φ₂ h)).mp hmem _
          (inv_mem (Subgroup.mem_map_of_mem _ hδ))
      rw [h1, AlgEquiv.mul_apply, hfix]
    rw [hq_act, leftModAct_apply_ofQuotient]
    simp only [φ₂, Subgroup.compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient,
      TauCeti.Setoid.map_of_le_mk]
    exact hc q₀
  have hsum_eval : ∀ (s : Finset (G₁ ⧸ G₂.subgroupOf G₁)),
      (∑ q ∈ s, ((q.out : G₁) : RiemannSurface.MeromorphicFunction (XFull N₀) ≃ₐ[ℂ]
          RiemannSurface.MeromorphicFunction (XFull N₀)) (φ₂ h))
        (.ofQuotient (Quotient.mk _ z)) =
        ((∑ q ∈ s, c (eQ.symm q) : ℂ) : OnePoint ℂ) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe (hterm_val a) ih
  rw [hsum_eval Finset.univ]
  congr 1
  exact Fintype.sum_equiv eQ.symm (fun q ↦ c (eQ.symm q)) c (fun _ ↦ rfl)

end PrincipalGaloisTrace

/-! ### 3. Hecke Correspondence and Integral Hecke Algebra Equivariance on `ω_F` -/

section HeckeEquivariance

private lemma ratMap_natDiagGL_eq_corScaleGL (n : ℕ) [NeZero n] :
    Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)
        (HeckeRing.GLn.natDiagGL 2 ![1, n]) = corScaleGL n := by
  have hpos : ∀ i : Fin 2, 0 < (![1, n] : Fin 2 → ℕ) i := fun i ↦ by
    fin_cases i <;> simp [NeZero.pos n]
  apply Units.ext
  ext i j
  change algebraMap ℚ ℝ ((HeckeRing.GLn.natDiagGL 2 ![1, n] : Matrix (Fin 2) (Fin 2) ℚ) i j) =
    (corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ) i j
  rw [HeckeRing.GLn.natDiagGL_coe 2 ![1, n] hpos, corScaleGL_coe n]
  fin_cases i <;> fin_cases j <;> simp

/-- Trace of `translateQuotientJ M n F` along `corComapLeft M n` equals
`cuspFormQuotientJ M (heckeTCuspNat 2 n F)`. -/
theorem algebraTrace_translateQuotientJ {M : ℕ} [NeZero M] (hM : 5 ≤ M) (n : ℕ) [NeZero n]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    let _ : Algebra (RiemannSurface.MeromorphicFunction (X1 M))
        (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
      (corComapLeft M n).toRingHom.toAlgebra
    Algebra.trace (RiemannSurface.MeromorphicFunction (X1 M))
        (RiemannSurface.MeromorphicFunction (X1Cor M n)) (translateQuotientJ M n F) =
      cuspFormQuotientJ M (@heckeTCuspNat M _ 2 n _ F) := by
  dsimp only
  let _ : Algebra (RiemannSurface.MeromorphicFunction (X1 M))
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    (corComapLeft M n).toRingHom.toAlgebra
  apply meromorphicFunction_eq_of_eventually_atImInfty (cuspDatumInftyX1 M)
    (cuspDatumInftyX1_scaling M)
  have hE46_ev : ∀ᶠ z : ℍ in atImInfty, ModularForm.E₄ z ≠ 0 ∧ ModularForm.E₆ z ≠ 0 :=
    ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).eventually_ne one_ne_zero).and
      ((EisensteinSeries.tendsto_E_atImInfty (k := 6)).eventually_ne one_ne_zero)
  filter_upwards [hE46_ev] with z ⟨hE4, hE6⟩
  have hΔz : ModularForm.discriminant z ≠ 0 := by
    rw [← CuspForm.coe_discriminant]; exact ModularForm.discriminant_ne_zero z
  let denZ : ℂ := -(ModularForm.E₄ z ^ 2 * ModularForm.E₆ z / ModularForm.discriminant z)
  let Ftr : CuspForm (ConjAct.toConjAct (corScaleGL n)⁻¹ •
      (Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
    CuspForm.translate F (corScaleGL n)
  let c : ↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M) → ℂ := fun q ↦
    (((Ftr : ℍ → ℂ) ∣[(2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ (q.out : SL(2, ℤ))⁻¹)) z) / denZ
  have hc : ∀ q : ↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M),
      translateQuotientJ M n F (.ofQuotient (Quotient.mk _ ((q.out : SL(2, ℤ))⁻¹ • z))) =
        (c q : OnePoint ℂ) := by
    intro q
    set γ : SL(2, ℤ) := (q.out : SL(2, ℤ))⁻¹
    have h4 := sl2z_levelOne_smul_apply ModularForm.E₄ γ z
    have h6 := sl2z_levelOne_smul_apply ModularForm.E₆ γ z
    have hΔ := sl2z_levelOne_smul_apply CuspForm.discriminant γ z
    have hden_ne : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
    have h4ne : ModularForm.E₄ (γ • z) ≠ 0 := h4 ▸ mul_ne_zero (zpow_ne_zero _ hden_ne) hE4
    have h6ne : ModularForm.E₆ (γ • z) ≠ 0 := h6 ▸ mul_ne_zero (zpow_ne_zero _ hden_ne) hE6
    rw [translateQuotientJ_ofQuotient_mk_of_ne_zero M n F (γ • z) h4ne h6ne]
    congr 1
    have hdet1 : (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val = 1 := by simp
    have hdet_pos : 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ γ : Matrix (Fin 2) (Fin 2) ℝ).det) :=
      show 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val by rw [hdet1]; exact zero_lt_one
    have hslash : ((Ftr : ℍ → ℂ) ∣[(2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)) z =
        Ftr (γ • z) * (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ (-(2 : ℤ)) :=
      by
        rw [ModularForm.slash_apply_of_det_pos 2 hdet_pos, hdet1]
        simp [Matrix.SpecialLinearGroup.mapGL_smul]
    have hΔ' : ModularForm.discriminant (γ • z) =
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z ^ (12 : ℤ) *
          ModularForm.discriminant z := by simpa only [CuspForm.coe_discriminant] using hΔ
    dsimp only [c, denZ, γ]
    rw [hslash, h4, h6, hΔ', _root_.zpow_neg]
    norm_cast; field_simp [hden_ne, hE4, hE6, hΔz]; rfl
  let _ : Fintype (↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M)) :=
    Fintype.ofFinite _
  rw [algebraTrace_corComapLeft_apply_ofQuotient hM n (translateQuotientJ M n F) z c hc]
  rw [cuspFormQuotientJ_apply_ofQuotient_mk_of_ne_zero M _ z hE4 hE6]
  congr 1
  have _ : (ConjAct.toConjAct (corScaleGL n)⁻¹ •
      (Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)).IsFiniteRelIndex
      ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) := by
    rw [← ratMap_natDiagGL_eq_corScaleGL n]
    infer_instance
  have htr_coe : (@heckeTCuspNat M _ 2 n _ F : ℍ → ℂ) =
      (CuspForm.trace ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) Ftr : ℍ → ℂ) := by
    let Γ := (Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    have hcongr : ∀ (g₁ g₂ : GL (Fin 2) ℝ)
        [(ConjAct.toConjAct g₁⁻¹ • Γ).IsFiniteRelIndex Γ]
        [(ConjAct.toConjAct g₂⁻¹ • Γ).IsFiniteRelIndex Γ], g₁ = g₂ →
        (CuspForm.trace Γ (CuspForm.translate F g₁) : ℍ → ℂ) =
        (CuspForm.trace Γ (CuspForm.translate F g₂) : ℍ → ℂ) := by
      intro _ _ _ _ h; subst h; rfl
    exact (congrArg DFunLike.coe (TauCeti.heckeTCuspNat_eq_trace_translate M 2 n F)).trans
      (hcongr _ _ (ratMap_natDiagGL_eq_corScaleGL n))
  have hsum_div : ∑ q, c q =
      (∑ q : ↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M),
        ((Ftr : ℍ → ℂ) ∣[(2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ (q.out : SL(2, ℤ))⁻¹)) z) /
      denZ := by
    simp only [c, Finset.sum_div]
  rw [hsum_div]
  have hgoal_num :
      (∑ q : ↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M),
        ((Ftr : ℍ → ℂ) ∣[(2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ (q.out : SL(2, ℤ))⁻¹)) z) =
      @heckeTCuspNat M _ 2 n _ F z := by
    rw [show (@heckeTCuspNat M _ 2 n _ F) z =
        CuspForm.trace ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) Ftr z from
      congrFun htr_coe z, CuspForm.coe_trace]
    simp only [Finset.sum_apply]
    have hmapGL_inj :
        Function.Injective (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) → GL (Fin 2) ℝ) := by
      intro a b hab
      apply Subtype.ext; ext i j
      have h := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) i j) hab
      change (a i j : ℝ) = (b i j : ℝ) at h
      exact_mod_cast h
    let φ := (Gamma1 M).equivMapOfInjective (Matrix.SpecialLinearGroup.mapGL ℝ) hmapGL_inj
    have hmem_iff : ∀ g : Gamma1 M,
        g ∈ (gamma1InterUpper M n).subgroupOf (Gamma1 M) ↔
        φ g ∈ (ConjAct.toConjAct (corScaleGL n)⁻¹ •
          (Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf
          ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) := by
      rintro ⟨γ, hγ⟩
      simp only [Subgroup.mem_subgroupOf]
      constructor
      · exact fun hγ2 ↦ gamma1InterUpper_map_le_conj_corScaleGL M n ⟨γ, hγ2, rfl⟩
      · intro hmem
        rw [mem_gamma1InterUpper_iff]
        refine ⟨hγ, ?_⟩
        obtain ⟨_, ⟨δ, _hδ, rfl⟩, hconj⟩ := hmem
        have hconj' : corScaleGL n * Matrix.SpecialLinearGroup.mapGL ℝ γ * (corScaleGL n)⁻¹ =
            Matrix.SpecialLinearGroup.mapGL ℝ δ := by
          have h1 : (corScaleGL n)⁻¹ * Matrix.SpecialLinearGroup.mapGL ℝ δ * corScaleGL n =
              Matrix.SpecialLinearGroup.mapGL ℝ γ := by simpa [ConjAct.smul_def, φ] using hconj
          rw [← h1]; group
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        have hinv_coe : (((corScaleGL n)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
            Matrix.of ![![1, 0], ![0, (n : ℝ)⁻¹]] := by
          have hmul : (corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ) *
              Matrix.of ![![1, 0], ![0, (n : ℝ)⁻¹]] = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [corScaleGL_coe n, hn0]
          have h1 := congrArg
            ((((corScaleGL n)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * ·) hmul
          rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
            Units.val_one, Matrix.one_mul, Matrix.mul_one] at h1
          exact h1.symm
        have hmat := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) hconj'
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
          hinv_coe, corScaleGL_coe n] at hmat
        have h01 := congrFun (congrFun hmat 0) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue, ↓reduceIte, zero_ne_one, one_mul, zero_mul, add_zero, zero_add,
          mul_zero] at h01
        change (γ 0 1 : ℝ) * (n : ℝ)⁻¹ = (δ 0 1 : ℝ) at h01
        have hmul := congrArg (· * (n : ℝ)) h01
        rw [mul_assoc, inv_mul_cancel₀ hn0, mul_one] at hmul
        exact ⟨δ 0 1, by exact_mod_cast (by linarith : (γ 0 1 : ℝ) = (n : ℝ) * (δ 0 1 : ℝ))⟩
    let e : (↥(Gamma1 M) ⧸ (gamma1InterUpper M n).subgroupOf (Gamma1 M)) ≃
        (↥((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) ⧸
          (ConjAct.toConjAct (corScaleGL n)⁻¹ •
            (Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf
            ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ))) :=
      { toFun := Quotient.lift (fun g ↦ Quotient.mk _ (φ g)) fun g₁ g₂ h ↦
          Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
            simpa only [map_mul, map_inv] using
              (hmem_iff (g₁⁻¹ * g₂)).mp (QuotientGroup.leftRel_apply.mp h)
        invFun := Quotient.lift (fun g ↦ Quotient.mk _ (φ.symm g)) fun g₁ g₂ h ↦
          Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
            rw [← map_inv, ← map_mul]
            exact (hmem_iff _).mpr <| by
              simpa only [MulEquiv.apply_symm_apply] using QuotientGroup.leftRel_apply.mp h
        left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ by
          simp only [Quotient.lift_mk, MulEquiv.symm_apply_apply]
        right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ by
          simp only [Quotient.lift_mk, MulEquiv.apply_symm_apply] }
    let _ : Fintype (↥((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) ⧸
        (ConjAct.toConjAct (corScaleGL n)⁻¹ •
          (Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf
          ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ))) := Fintype.ofFinite _
    refine (Fintype.sum_equiv e _ _ fun q ↦ ?_).trans
      (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl)
    conv_rhs => rw [← Quotient.out_eq q]
    change ((Ftr : ℍ → ℂ) ∣[(2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ (q.out : SL(2, ℤ))⁻¹)) z =
      SlashInvariantForm.quotientFunc Ftr (QuotientGroup.mk (φ q.out)) z
    rw [SlashInvariantForm.quotientFunc_mk]
    simp only [φ, Subgroup.coe_equivMapOfInjective_apply, map_inv]
  rw [hgoal_num]
  dsimp only [denZ]
  field_simp [hE4, hE6, hΔz]

/-- **Hecke correspondence equivariance on `ω_F`**: for `M ≥ 5`, `n ≥ 1`, and any weight-2 cusp
form `F ∈ S₂(Γ₁(M))`, `heckeDiffOp hM n (ω_F) = ω_{T_n F}`. -/
theorem cotrace_cuspFormToRegularDiff {M : ℕ} [NeZero M] (hM : 5 ≤ M) (n : ℕ) [NeZero n]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    heckeDiffOp hM n (cuspFormToRegularDiff hM F) =
      cuspFormToRegularDiff hM (@heckeTCuspNat M _ 2 n _ F) := by
  have _ : CharZero (RiemannSurface.MeromorphicFunction (X1 M)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have hstep := corrDiffOp_mul_ofSeparating (isFunctionField_X1 hM)
    (isFunctionField_X1Cor hM n) isIntegrallyClosedIn_of_isAlgClosed
    (corComapLeft M n) (corComapRight M n)
    (finiteDimensional_corComapLeft hM n) (finiteDimensional_corComapRight hM n)
    (transcendental_jFuncX1 M)
    (isSeparable_adjoin_corComapLeft_jFuncX1 hM n)
    (isSeparable_adjoin_corComapRight_jFuncX1 hM n)
    (cuspFormQuotientJ M F)
  have _ := isSeparable_adjoin_corComapLeft_jFuncX1 hM n
  have htr :
      (let _ : Algebra (RiemannSurface.MeromorphicFunction (X1 M))
          (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
        (corComapLeft M n).toRingHom.toAlgebra
       Algebra.trace (RiemannSurface.MeromorphicFunction (X1 M))
          (RiemannSurface.MeromorphicFunction (X1Cor M n))
          (corComapRight M n (cuspFormQuotientJ M F) *
            derivativeOfSeparating (transcendental_corComapLeft_jFuncX1 M n)
              (corComapRight M n (jFuncX1 M)))) =
      cuspFormQuotientJ M (@heckeTCuspNat M _ 2 n _ F) := by
    rw [corComapRight_cuspFormQuotientJ_mul_deriv_eq_translateQuotientJ hM n F]
    exact algebraTrace_translateQuotientJ hM n F
  have h1 := (heckeDiffOp_apply hM n (cuspFormToRegularDiff hM F)).trans
    (congrArg _ (cuspFormToRegularDiff_apply hM F))
  have h2 := congrArg (fun g ↦ weilDifferentialSpaceMul (isFunctionField_X1 hM) g
    (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M))) htr
  exact ((h1.trans hstep).trans h2).trans
    (cuspFormToRegularDiff_apply hM (@heckeTCuspNat M _ 2 n _ F)).symm

/-- Specialization of `cotrace_cuspFormToRegularDiff` to prime index `q`. -/
theorem cotrace_cuspFormToRegularDiff_prime {M q : ℕ} [NeZero M] (hM : 5 ≤ M) (hq : q.Prime)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    @heckeDiffOp M hM q ⟨hq.ne_zero⟩ (cuspFormToRegularDiff hM F) =
      cuspFormToRegularDiff hM (@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩ F) :=
  @cotrace_cuspFormToRegularDiff M _ hM q ⟨hq.ne_zero⟩ F

/-- Polymorphic subalgebra of endomorphisms of `V` admitting a `W₀`-preserving lift on `W`
intertwining a `ℂ`-linear map `Φ : V →ₗ[ℂ] W`. -/
private def intertwinedLiftSubalgebra {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (W₀ : Submodule ℂ W) (Φ : V →ₗ[ℂ] W) :
    Subalgebra ℤ (Module.End ℂ V) where
  carrier := {S | ∃ S_diff : Module.End ℂ W,
    (∀ ω : W, ω ∈ W₀ → S_diff ω ∈ W₀) ∧ ∀ v : V, S_diff (Φ v) = Φ (S v)}
  mul_mem' := by
    rintro T₁ T₂ ⟨D₁, hreg₁, hF₁⟩ ⟨D₂, hreg₂, hF₂⟩
    refine ⟨D₁ * D₂, fun ω hω ↦ hreg₁ _ (hreg₂ ω hω), fun v ↦ ?_⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hF₂, hF₁]
  one_mem' := ⟨1, fun _ hω ↦ hω, fun _ ↦ rfl⟩
  add_mem' := by
    rintro T₁ T₂ ⟨D₁, hreg₁, hF₁⟩ ⟨D₂, hreg₂, hF₂⟩
    refine ⟨D₁ + D₂, fun ω hω ↦ W₀.add_mem (hreg₁ ω hω) (hreg₂ ω hω), fun v ↦ ?_⟩
    rw [LinearMap.add_apply, hF₁, hF₂, LinearMap.add_apply, map_add]
  zero_mem' := ⟨0, fun _ _ ↦ W₀.zero_mem, fun v ↦ by simp⟩
  algebraMap_mem' := fun r ↦ by
    refine ⟨(r : ℂ) • LinearMap.id, fun ω hω ↦ W₀.smul_mem (r : ℂ) hω, fun v ↦ ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, ← map_smul]
    congr 1
    change (r : ℂ) • v = (algebraMap ℤ (Module.End ℂ V) r) v
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Int.cast_smul_eq_zsmul]

/-- Polymorphic eigenvector transport across an intertwined `W₀`-preserving lift. -/
private theorem exists_intertwinedLift_of_eigenvector {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (W₀ : Submodule ℂ W) (Φ : V →ₗ[ℂ] W)
    {T : Module.End ℂ V} (hT : T ∈ intertwinedLiftSubalgebra W₀ Φ) (v : V) {c : ℂ}
    (heig : T v = c • v) :
    ∃ T_diff : Module.End ℂ W, (∀ ω : W, ω ∈ W₀ → T_diff ω ∈ W₀) ∧ T_diff (Φ v) = c • Φ v := by
  obtain ⟨T_diff, hreg, hF⟩ := hT
  exact ⟨T_diff, hreg, (hF v).trans (by rw [heig, map_smul])⟩

/-- **Full integral Hecke algebra lift to Weil differentials**: every
`T ∈ HidaFamily.fullHeckeAlgebraInt M 2` lifts to a `ℂ`-linear endomorphism `T_diff` of
`weilDifferentialSpace ℂ ℳ(X₁(M))` preserving everywhere-regular differentials and satisfying
`T_diff (ω_F) = ω_{T F}` for all `F ∈ S₂(Γ₁(M))`. -/
theorem exists_heckeDiffOp_of_mem_fullHeckeAlgebraInt {M : ℕ} [NeZero M] (hM : 5 ≤ M)
    {T : Module.End ℂ (CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)}
    (hT : T ∈ HidaFamily.fullHeckeAlgebraInt M 2) :
    ∃ T_diff : Module.End ℂ
        ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))),
      (∀ ω : ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))),
        (ω : Module.Dual ℂ _) ∈
          weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M))) →
        (T_diff ω : Module.Dual ℂ _) ∈
          weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) ∧
      (∀ F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        T_diff (cuspFormToRegularDiff hM F) = cuspFormToRegularDiff hM (T F)) := by
  let W₀ : Submodule ℂ ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))) :=
    (weilDifferentialFiltration
      (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M)))).comap
      (weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))).subtype
  have hle : HidaFamily.fullHeckeAlgebraInt M 2 ≤
      intertwinedLiftSubalgebra W₀ (cuspFormToRegularDiff hM) :=
    (HidaFamily.fullHeckeAlgebraInt_le_iff M 2 _).mpr
      ⟨fun q hq ↦ by
        have _ : NeZero q := ⟨hq.ne_zero⟩
        exact ⟨heckeDiffOp hM q, fun _ hω ↦ heckeDiffOp_mem_regular hM q hω,
          fun F ↦ cotrace_cuspFormToRegularDiff hM q F⟩,
       fun u ↦ ⟨diamondDiffOp M u, fun _ hω ↦ diamondDiffOp_mem_regular M u hω,
         fun F ↦ diamondDiffOp_cuspFormToRegularDiff hM u F⟩⟩
  exact hle hT

/-- **Integral prime-to-`M ℓ` Hecke algebra lift to Weil differentials**: every
`E₁ ∈ primeToLevelEllHeckeAlgebraInt M ℓ` lifts to a `ℂ`-linear endomorphism `E₁_diff` of
`weilDifferentialSpace ℂ ℳ(X₁(M))` preserving everywhere-regular differentials and satisfying
`E₁_diff (ω_F) = ω_{E₁ F}` for all `F ∈ S₂(Γ₁(M))`. -/
theorem exists_heckeDiffOp_of_mem_primeToLevelEllHeckeAlgebraInt {M ℓ : ℕ} [NeZero M] (hM : 5 ≤ M)
    (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ) :
    ∃ E₁_diff : Module.End ℂ
        ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))),
      (∀ ω : ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))),
        (ω : Module.Dual ℂ _) ∈
          weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M))) →
        (E₁_diff ω : Module.Dual ℂ _) ∈
          weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) ∧
      (∀ F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        E₁_diff (cuspFormToRegularDiff hM F) = cuspFormToRegularDiff hM (E₁.1 F)) :=
  exists_heckeDiffOp_of_mem_fullHeckeAlgebraInt hM (primeToLevelEllHeckeAlgebraInt_le_full M ℓ E₁.2)

/-- **Eigenform Hecke action on `ω_{f_M}`**: if `E₁ ∈ primeToLevelEllHeckeAlgebraInt M ℓ` satisfies
`E₁(f_M) = N₁ • f_M` on `S₂(Γ₁(M))`, then its induced differential operator `E₁_diff` preserves
regular differentials and satisfies `E₁_diff (ω_{f_M}) = N₁ • ω_{f_M}`. -/
theorem heckeAlgebraInt_cuspFormToRegularDiff {M ℓ : ℕ} [NeZero M] (hM : 5 ≤ M)
    (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ)
    (f_M : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {N₁ : ℕ} (heig : E₁.1 f_M = (N₁ : ℂ) • f_M) :
    ∃ E₁_diff : Module.End ℂ
        ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))),
      (∀ ω : ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))),
        (ω : Module.Dual ℂ _) ∈
          weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M))) →
        (E₁_diff ω : Module.Dual ℂ _) ∈
          weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) ∧
      E₁_diff (cuspFormToRegularDiff hM f_M) = (N₁ : ℂ) • cuspFormToRegularDiff hM f_M :=
  let W₀ : Submodule ℂ ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))) :=
    (weilDifferentialFiltration
      (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M)))).comap
      (weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))).subtype
  exists_intertwinedLift_of_eigenvector W₀ (cuspFormToRegularDiff hM)
    (exists_heckeDiffOp_of_mem_primeToLevelEllHeckeAlgebraInt hM E₁) f_M heig

end HeckeEquivariance

end PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
