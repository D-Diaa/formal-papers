/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.KoszulExt
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.FreeShortExact
public import TauCeti.RingTheory.Kaehler.Conormal
public import TauCeti.RingTheory.Regular.Cotangent

/-!
# Canonical Fundamental Local Isomorphism and Flat Base Change

Combining `KoszulExt.koszulExtTopEquiv` with the determinant isomorphism
`TauCeti.exteriorPower.shortExactEquivOfBasis` of the conormal short exact sequence
`0 → I/I² → B ⊗_A Ω[A⁄k] → Ω[B⁄k] → 0`, this module constructs the canonical `A`-linear
isomorphism

`fundamentalLocalEquiv : ⋀[B]^d Ω[B⁄k] ≃ₗ[A] Ext^r_A(B, ⋀[A]^{r+d} Ω[A⁄k])`

for a formally smooth `k`-algebra quotient `A → B` cut out by a weakly regular sequence
`f : Fin r → A`, and proves:

1. **Generator and basis independence** (`fundamentalLocalEquiv_eq_of_eq`): the matrix
   determinant `C.det` from changing weakly regular generators cancels identically without
   matrix inversion or localization.
2. **Flat base-change compatibility** (`fundamentalLocalEquiv_baseChange`): `fundamentalLocalEquiv`
   commutes with flat base change `ρ : A →ₐ[k] A'` via `Adjunction.extEquiv`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry.KoszulExt

universe u

section FundamentalLocal

variable {k : Type u} [CommRing k]

/-- The `B`-linear conormal differential map `(Fin r → B) →ₗ[B] B ⊗[A] Ω[A⁄k]` attached to
`f : Fin r → A`, sending `e_i ↦ 1 ⊗ₜ D(f i)`. -/
def dfMap {A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra A B] {r : ℕ} (f : Fin r → A) :
    (Fin r → B) →ₗ[B] B ⊗[A] KaehlerDifferential k A :=
  Fintype.linearCombination B (fun i ↦ (1 : B) ⊗ₜ[A] KaehlerDifferential.D k A (f i))

lemma dfMap_basis {A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra A B] {r : ℕ} (f : Fin r → A) (i : Fin r) :
    dfMap (k := k) (B := B) f (Pi.basisFun B (Fin r) i) =
      (1 : B) ⊗ₜ[A] KaehlerDifferential.D k A (f i) := by
  simp [dfMap]

private def cotangentEquivOfEq {R : Type u} [CommRing R] {I J : Ideal R} (h : I = J) :
    I.Cotangent ≃ₗ[R] J.Cotangent := by
  subst h
  exact LinearEquiv.refl R _

private lemma cotangentEquivOfEq_toCotangent {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I = J) (x : I) :
    cotangentEquivOfEq h (I.toCotangent x) = J.toCotangent ⟨x.1, h ▸ x.2⟩ := by
  subst h
  rfl

/-- For a weakly regular sequence `f` generating `I = ker(A → B)` with `A → B` surjective and
`B` formally smooth over `k`, `dfMap f` is injective and exact with `mapBaseChange`. -/
lemma dfMap_injective_and_exact {A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallySmooth k B]
    {r : ℕ} (f : Fin r → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hsurj : Function.Surjective (algebraMap A B))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f)) :
    Function.Injective (dfMap (k := k) (B := B) f) ∧
      Function.Exact (dfMap (k := k) (B := B) f) (KaehlerDifferential.mapBaseChange k A B) := by
  have hofList : Ideal.ofList (List.ofFn f) = RingHom.ker (algebraMap A B) := by
    rw [hker, Ideal.ofList]
    congr 1
    ext x
    simp [List.mem_ofFn]
  let eQ : (A ⧸ Ideal.ofList (List.ofFn f)) ≃+* B :=
    (Ideal.quotEquivOfEq hofList).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have heQ : ∀ a : A, eQ (Ideal.Quotient.mk _ a) = algebraMap A B a := fun a ↦ rfl
  let bC : Module.Basis (Fin (List.ofFn f).length) (A ⧸ Ideal.ofList (List.ofFn f))
      (Ideal.ofList (List.ofFn f)).Cotangent := hreg.cotangentBasis
  let eLen : Fin r ≃ Fin (List.ofFn f).length := finCongr (List.length_ofFn).symm
  let eCot : (Ideal.ofList (List.ofFn f)).Cotangent ≃ₗ[A]
      (RingHom.ker (algebraMap A B)).Cotangent :=
    cotangentEquivOfEq hofList
  let Φ : (Fin r → B) → (RingHom.ker (algebraMap A B)).Cotangent := fun v ↦
    eCot (bC.repr.symm (Finsupp.equivFunOnFinite.symm fun j ↦ eQ.symm (v (eLen.symm j))))
  have hΦbij : Function.Bijective Φ := by
    refine eCot.bijective.comp (bC.repr.symm.bijective.comp
      (Finsupp.equivFunOnFinite.symm.bijective.comp ?_))
    exact ⟨fun u v h ↦ funext fun i ↦ eQ.symm.injective (by
        have := congrFun h (eLen i)
        simpa using this),
      fun w ↦ ⟨fun i ↦ eQ (w (eLen i)), funext fun j ↦ by simp⟩⟩
  have hfactor : ∀ v : Fin r → B,
      KaehlerDifferential.kerCotangentToTensor k A B (Φ v) = dfMap (k := k) (B := B) f v := by
    intro v
    have hre : bC.repr.symm (Finsupp.equivFunOnFinite.symm fun j ↦ eQ.symm (v (eLen.symm j))) =
        ∑ i : Fin r, eQ.symm (v i) • bC (eLen i) := by
      rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ _ (by simp)]
      refine (Fintype.sum_equiv eLen _ _ fun i ↦ ?_).symm
      simp
    simp only [Φ, hre, map_sum, dfMap, Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨a, ha⟩ := hsurj (v i)
    have hq : eQ.symm (v i) = Ideal.Quotient.mk _ a := by
      rw [← ha, ← heQ a, RingEquiv.symm_apply_apply]
    rw [hq]
    change KaehlerDifferential.kerCotangentToTensor k A B (eCot (a • bC (eLen i))) = _
    rw [map_smul, map_smul, RingTheory.Sequence.IsWeaklyRegular.cotangentBasis_apply]
    have hget : (List.ofFn f)[eLen i] = f i := by simp [eLen]
    have hcot : eCot ((Ideal.ofList (List.ofFn f)).toCotangent
        ⟨(List.ofFn f)[eLen i], Ideal.subset_span (List.getElem_mem _)⟩) =
        (RingHom.ker (algebraMap A B)).toCotangent
          ⟨f i, by rw [← hofList]; exact Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩ := by
      dsimp only [eCot]
      rw [cotangentEquivOfEq_toCotangent]
      exact congrArg (RingHom.ker (algebraMap A B)).toCotangent (Subtype.ext hget)
    rw [hcot, KaehlerDifferential.kerCotangentToTensor_toCotangent, ← ha,
      TensorProduct.smul_tmul', Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  have hinj_cot : Function.Injective (KaehlerDifferential.kerCotangentToTensor k A B) :=
    KaehlerDifferential.kerCotangentToTensor_injective_of_formallySmooth hsurj
  have hex_cot := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange k A B hsurj
  refine ⟨fun v₁ v₂ h ↦ hΦbij.1 (hinj_cot (by rw [hfactor, hfactor, h])), fun ω ↦ ?_⟩
  rw [hex_cot ω]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := hΦbij.2 x
    exact ⟨v, (hfactor v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨Φ v, hfactor v⟩

/-- Base-change equivalence `(⋀[A]^m N) ⧸ (I • ⊤) ≃ₗ[A] ⋀[B]^m (B ⊗[A] N)` for a finite free
`A`-module `N` of rank `m` and a surjection `A → B` with kernel `I`, characterized by sending
`mk (ιMulti A m v) ↦ ιMulti B m (fun i ↦ 1 ⊗ₜ v i)`. -/
def baseChangeExteriorEquiv {A B N : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N]
    (hsurj : Function.Surjective (algebraMap A B))
    {m : ℕ} (bA : Module.Basis (Fin m) A N) :
    ((⋀[A]^m N) ⧸ (RingHom.ker (algebraMap A B) • (⊤ : Submodule A (⋀[A]^m N)))) ≃ₗ[A]
      ⋀[B]^m (B ⊗[A] N) := by
  let bB : Module.Basis (Fin m) B (B ⊗[A] N) := bA.baseChange B
  let eTopA : ⋀[A]^m N ≃ₗ[A] A := bA.exteriorPowerTopEquiv
  let eTopB : ⋀[B]^m (B ⊗[A] N) ≃ₗ[B] B := bB.exteriorPowerTopEquiv
  let eRing : (A ⧸ RingHom.ker (algebraMap A B)) ≃ₗ[A] B :=
    { toFun := RingHom.quotientKerEquivOfSurjective hsurj
      invFun := (RingHom.quotientKerEquivOfSurjective hsurj).symm
      left_inv := (RingHom.quotientKerEquivOfSurjective hsurj).left_inv
      right_inv := (RingHom.quotientKerEquivOfSurjective hsurj).right_inv
      map_add' := map_add _
      map_smul' := fun a x ↦ by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp [Algebra.smul_def] }
  let eQuot : ((⋀[A]^m N) ⧸ (RingHom.ker (algebraMap A B) • (⊤ : Submodule A (⋀[A]^m N)))) ≃ₗ[A]
      (A ⧸ RingHom.ker (algebraMap A B)) :=
    Submodule.Quotient.equiv _ _ eTopA (by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        refine Submodule.smul_induction_on hx ?_ ?_
        · intro r hr y _
          rw [map_smul, smul_eq_mul]
          exact Ideal.mul_mem_right _ _ hr
        · intro y₁ y₂ hy₁ hy₂
          rw [map_add]
          exact add_mem hy₁ hy₂
      · intro r hr
        refine ⟨r • eTopA.symm 1, Submodule.smul_mem_smul hr trivial, ?_⟩
        simp only [map_smul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, smul_eq_mul,
          mul_one])
  exact eQuot.trans (eRing.trans (eTopB.symm.restrictScalars A))

@[simp]
lemma baseChangeExteriorEquiv_mk_ιMulti {A B N : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N]
    (hsurj : Function.Surjective (algebraMap A B))
    {m : ℕ} (bA : Module.Basis (Fin m) A N) (v : Fin m → N) :
    baseChangeExteriorEquiv (B := B) hsurj bA (Submodule.Quotient.mk (exteriorPower.ιMulti A m v)) =
      exteriorPower.ιMulti B m (fun i ↦ (1 : B) ⊗ₜ[A] v i) := by
  let bB : Module.Basis (Fin m) B (B ⊗[A] N) := bA.baseChange B
  apply bB.exteriorPowerTopEquiv.injective
  simp only [baseChangeExteriorEquiv, bB, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, LinearEquiv.apply_symm_apply,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_coe, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti]
  change (RingHom.quotientKerEquivOfSurjective hsurj) (Ideal.Quotient.mk _ (bA.det v)) =
    bB.det (fun i ↦ (1 : B) ⊗ₜ[A] v i)
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk, Module.Basis.det_apply,
    Module.Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp [bB, Module.Basis.toMatrix_apply, Algebra.smul_def]

lemma baseChangeExteriorEquiv_eq {A B N : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N]
    (hsurj : Function.Surjective (algebraMap A B))
    {m : ℕ} (bA bA' : Module.Basis (Fin m) A N) :
    baseChangeExteriorEquiv (B := B) hsurj bA = baseChangeExteriorEquiv (B := B) hsurj bA' := by
  ext x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨a, rfl⟩ := bA.exists_smul_ιMulti_eq y
  rw [Submodule.Quotient.mk_smul, map_smul, map_smul,
    baseChangeExteriorEquiv_mk_ιMulti, baseChangeExteriorEquiv_mk_ιMulti]

/-- **The canonical fundamental local isomorphism**: for a surjection `A → B` of `k`-algebras
with `B` formally smooth over `k`, kernel generated by a weakly regular sequence `f : Fin r → A`,
and finite free bases of `Ω[A⁄k]` (rank `r + d`) and `Ω[B⁄k]` (rank `d`), this is the canonical
`A`-linear isomorphism `⋀^d Ω[B⁄k] ≃ₗ[A] Ext^r_A(B, ⋀^{r+d} Ω[A⁄k])`. -/
def fundamentalLocalEquiv {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallySmooth k B]
    {r d : ℕ} (f : Fin r → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hsurj : Function.Surjective (algebraMap A B))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f))
    (bA : Module.Basis (Fin (r + d)) A (KaehlerDifferential k A))
    (bB : Module.Basis (Fin d) B (KaehlerDifferential k B)) :
    (⋀[B]^d (KaehlerDifferential k B)) ≃ₗ[A]
      Abelian.Ext.{u} (ModuleCat.of A B)
        (ModuleCat.of A (⋀[A]^(r + d) (KaehlerDifferential k A))) r :=
  have hdf := dfMap_injective_and_exact (k := k) (B := B) f hreg hsurj hker
  let eTopI : (⋀[B]^r (Fin r → B)) ≃ₗ[B] B := (Pi.basisFun B (Fin r)).exteriorPowerTopEquiv
  let eTensor : (⋀[B]^d (KaehlerDifferential k B)) ≃ₗ[B]
      (⋀[B]^r (Fin r → B)) ⊗[B] (⋀[B]^d (KaehlerDifferential k B)) :=
    (TensorProduct.lid B _).symm.trans (TensorProduct.congr eTopI.symm (LinearEquiv.refl B _))
  let eDet : (⋀[B]^r (Fin r → B)) ⊗[B] (⋀[B]^d (KaehlerDifferential k B)) ≃ₗ[B]
      ⋀[B]^(r + d) (B ⊗[A] KaehlerDifferential k A) :=
    TauCeti.exteriorPower.shortExactEquivOfBasis hdf.1 hdf.2
      (KaehlerDifferential.mapBaseChange_surjective k A B hsurj)
      (Pi.basisFun B (Fin r)) bB
  let eBC := baseChangeExteriorEquiv (B := B) hsurj bA
  ((eTensor.trans eDet).restrictScalars A).trans
    (eBC.symm.trans (koszulExtTopEquiv (B := B) f hreg hsurj hker
      (ModuleCat.of A (⋀[A]^(r + d) (KaehlerDifferential k A)))))

/-- Explicit formula for `fundamentalLocalEquiv` on a wedge of lifts `z : Fin d → Ω[A⁄k]`. -/
lemma fundamentalLocalEquiv_apply_ιMulti {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallySmooth k B]
    {r d : ℕ} (f : Fin r → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hsurj : Function.Surjective (algebraMap A B))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f))
    (bA : Module.Basis (Fin (r + d)) A (KaehlerDifferential k A))
    (bB : Module.Basis (Fin d) B (KaehlerDifferential k B))
    (z : Fin d → KaehlerDifferential k A) :
    fundamentalLocalEquiv (k := k) f hreg hsurj hker bA bB
        (exteriorPower.ιMulti B d (fun j ↦ KaehlerDifferential.map k k A B (z j))) =
      koszulExtTopMap (B := B) f hreg hsurj hker
        (ModuleCat.of A (⋀[A]^(r + d) (KaehlerDifferential k A)))
        (exteriorPower.ιMulti A (r + d)
          (Fin.append (fun i ↦ KaehlerDifferential.D k A (f i)) z)) := by
  have hmap : (fun j ↦ KaehlerDifferential.map k k A B (z j)) =
      KaehlerDifferential.mapBaseChange k A B ∘ (fun j ↦ (1 : B) ⊗ₜ[A] z j) := by
    funext j
    simp
  simp only [fundamentalLocalEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    TensorProduct.lid_symm_apply, TensorProduct.congr_tmul,
    Module.Basis.exteriorPowerTopEquiv_symm_apply, one_smul, LinearEquiv.refl_apply]
  rw [hmap, TauCeti.exteriorPower.shortExactEquivOfBasis_tmul_ιMulti]
  have happ : Fin.append (dfMap (k := k) (B := B) f ∘ (Pi.basisFun B (Fin r)))
      (fun j ↦ (1 : B) ⊗ₜ[A] z j) =
      fun l ↦ (1 : B) ⊗ₜ[A] Fin.append (fun i ↦ KaehlerDifferential.D k A (f i)) z l := by
    funext l
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
    · simp [Fin.append_left, dfMap]
    · simp [Fin.append_right]
  rw [happ, ← baseChangeExteriorEquiv_mk_ιMulti (B := B) hsurj bA,
    LinearEquiv.symm_apply_apply, koszulExtTopEquiv_mk]

/-- **Generator and basis independence**: `fundamentalLocalEquiv` is completely independent of the
choice of weakly regular generators `f`, the basis `bA` of `Ω[A⁄k]`, and the basis `bB` of
`Ω[B⁄k]`. -/
theorem fundamentalLocalEquiv_eq_of_eq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallySmooth k B]
    {r d : ℕ} (f f' : Fin r → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hreg' : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f'))
    (hsurj : Function.Surjective (algebraMap A B))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f))
    (hker' : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f'))
    (bA bA' : Module.Basis (Fin (r + d)) A (KaehlerDifferential k A))
    (bB bB' : Module.Basis (Fin d) B (KaehlerDifferential k B)) :
    fundamentalLocalEquiv (k := k) f hreg hsurj hker bA bB =
      fundamentalLocalEquiv (k := k) f' hreg' hsurj hker' bA' bB' := by
  have hexC : ∀ j : Fin r, ∃ c : Fin r → A, f' j = ∑ i, c i * f i := fun j ↦ by
    have hj : f' j ∈ Ideal.span (Set.range f) := by
      rw [← hker, hker']; exact Ideal.subset_span ⟨j, rfl⟩
    rw [Ideal.mem_span_range_iff_exists_fun] at hj
    obtain ⟨c, hc⟩ := hj
    exact ⟨c, hc.symm⟩
  choose C hC using hexC
  let M : Matrix (Fin r) (Fin r) A := Matrix.of fun i j ↦ C j i
  have hM : ∀ j, f' j = ∑ i, M i j * f i := fun j ↦ hC j
  have hlift : ∀ j : Fin d, ∃ w : KaehlerDifferential k A,
      KaehlerDifferential.map k k A B w = bB j := fun j ↦ by
    have hsurjMap : Function.Surjective (KaehlerDifferential.map k k A B) := by
      intro ω
      obtain ⟨u, rfl⟩ := KaehlerDifferential.mapBaseChange_surjective k A B hsurj ω
      refine TensorProduct.inductionOn
        (motive := fun u ↦ ∃ w, KaehlerDifferential.map k k A B w =
          KaehlerDifferential.mapBaseChange k A B u)
        u (fun b x ↦ ?_)
        (fun _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂, map_add]⟩)
      obtain ⟨a, rfl⟩ := hsurj b
      exact ⟨a • x, by simp⟩
    exact hsurjMap (bB j)
  choose z hz using hlift
  ext η
  obtain ⟨c, rfl⟩ := bB.exists_smul_ιMulti_eq η
  obtain ⟨a, rfl⟩ := hsurj c
  have hsmul : algebraMap A B a • exteriorPower.ιMulti B d ⇑bB =
      a • exteriorPower.ιMulti B d ⇑bB := by rw [algebraMap_smul]
  rw [hsmul, map_smul, map_smul]
  congr 1
  have hzb : (⇑bB : Fin d → KaehlerDifferential k B) =
      fun j ↦ KaehlerDifferential.map k k A B (z j) := funext fun j ↦ (hz j).symm
  rw [hzb, fundamentalLocalEquiv_apply_ιMulti, fundamentalLocalEquiv_apply_ιMulti]
  rw [← koszulExtTopEquiv_mk (B := B) f hreg hsurj hker,
    ← koszulExtTopEquiv_mk (B := B) f' hreg' hsurj hker',
    koszulExtTopEquiv_change_of_generators f f' hreg hreg' hsurj hker hker' M hM]
  rw [← map_smul]
  congr 1
  apply (baseChangeExteriorEquiv (B := B) hsurj bA).injective
  rw [map_smul, baseChangeExteriorEquiv_mk_ιMulti, baseChangeExteriorEquiv_mk_ιMulti]
  have hdfM : ∀ j : Fin r,
      (1 : B) ⊗ₜ[A] KaehlerDifferential.D k A (f' j) =
        dfMap (k := k) (B := B) f (Matrix.toLin' (M.map (algebraMap A B))
          (Pi.basisFun B (Fin r) j)) := by
    intro j
    rw [hM j, map_sum, TensorProduct.tmul_sum]
    simp only [dfMap, Fintype.linearCombination_apply, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Pi.basisFun_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, ← algebraMap_smul B (M i j), ← algebraMap_smul B (f i)]
    have hfi : algebraMap A B (f i) = 0 := by
      rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span ⟨i, rfl⟩
    rw [hfi, zero_smul, add_zero]
    congr 1
    simp [Pi.single_apply]
  have hdf := dfMap_injective_and_exact (k := k) (B := B) f hreg hsurj hker
  let eDet := TauCeti.exteriorPower.shortExactEquivOfBasis hdf.1 hdf.2
    (KaehlerDifferential.mapBaseChange_surjective k A B hsurj)
    (Pi.basisFun B (Fin r)) bB
  have h1 : exteriorPower.ιMulti B (r + d)
      (fun l ↦ (1 : B) ⊗ₜ[A] Fin.append (fun i ↦ KaehlerDifferential.D k A (f' i)) z l) =
      eDet (exteriorPower.ιMulti B r
        (Matrix.toLin' (M.map (algebraMap A B)) ∘ (Pi.basisFun B (Fin r))) ⊗ₜ[B]
          exteriorPower.ιMulti B d
            (KaehlerDifferential.mapBaseChange k A B ∘ fun j ↦ (1 : B) ⊗ₜ[A] z j)) := by
    rw [TauCeti.exteriorPower.shortExactEquivOfBasis_tmul_ιMulti]
    congr 1
    funext l
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) l
    · simp only [Fin.append_left, Function.comp_apply]
      exact hdfM j
    · simp [Fin.append_right]
  have h2 : exteriorPower.ιMulti B (r + d)
      (fun l ↦ (1 : B) ⊗ₜ[A] Fin.append (fun i ↦ KaehlerDifferential.D k A (f i)) z l) =
      eDet (exteriorPower.ιMulti B r (Pi.basisFun B (Fin r)) ⊗ₜ[B]
        exteriorPower.ιMulti B d
          (KaehlerDifferential.mapBaseChange k A B ∘ fun j ↦ (1 : B) ⊗ₜ[A] z j)) := by
    rw [TauCeti.exteriorPower.shortExactEquivOfBasis_tmul_ιMulti]
    congr 1
    funext l
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) l
    · simp [Fin.append_left, dfMap]
    · simp [Fin.append_right]
  rw [h1, h2]
  have hdetB : exteriorPower.ιMulti B r
      (Matrix.toLin' (M.map (algebraMap A B)) ∘ (Pi.basisFun B (Fin r))) =
      algebraMap A B M.det • exteriorPower.ιMulti B r (Pi.basisFun B (Fin r)) := by
    rw [← exteriorPower.map_apply_ιMulti,
      (Pi.basisFun B (Fin r)).map_exteriorPower_top_eq_det_smul,
      LinearMap.det_toLin', LinearMap.smul_apply, LinearMap.id_apply]
    have hmd : (M.map (algebraMap A B)).det = algebraMap A B M.det :=
      (RingHom.map_det (algebraMap A B) M).symm
    rw [hmd]
  rw [hdetB, ← TensorProduct.smul_tmul', map_smul, algebraMap_smul]

/-- Helper equivalence `A' ⊗[A] (⋀[A]^j (Fin r → A)) ≃ₗ[A'] ⋀[A']^j (Fin r → A')` commuting with
the Koszul differential under scalar extension `Algebra A A'`. -/
private def extendKoszulTermEquiv {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A']
    (r j : ℕ) :
    (A' ⊗[A] (⋀[A]^j (Fin r → A))) ≃ₗ[A'] (⋀[A']^j (Fin r → A')) :=
  ((Pi.basisFun A (Fin r)).exteriorPower j |>.baseChange A').equiv
    ((Pi.basisFun A' (Fin r)).exteriorPower j) (Equiv.refl _)

private lemma extendKoszulTermEquiv_tmul_basis {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] (r j : ℕ) (s : Set.powersetCard (Fin r) j) :
    extendKoszulTermEquiv (A := A) (A' := A') r j
        ((1 : A') ⊗ₜ[A] ((Pi.basisFun A (Fin r)).exteriorPower j s)) =
      (Pi.basisFun A' (Fin r)).exteriorPower j s := by
  rw [← ((Pi.basisFun A (Fin r)).exteriorPower j).baseChange_apply A' s]
  simp only [extendKoszulTermEquiv, Module.Basis.equiv_apply, Equiv.refl_apply]

private lemma extendKoszulTermEquiv_tmul_ιMulti {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] (r : ℕ) :
    extendKoszulTermEquiv (A := A) (A' := A') r r
        ((1 : A') ⊗ₜ[A] exteriorPower.ιMulti A r (Pi.basisFun A (Fin r))) =
      exteriorPower.ιMulti A' r (Pi.basisFun A' (Fin r)) := by
  let sTop : Set.powersetCard (Fin r) r :=
    Set.powersetCard.ofCard (s := Finset.univ) (by simp)
  have hEq : (Set.powersetCard.ofFinEmbEquiv.symm sTop : Fin r → Fin r) = id :=
    (StrictMono.range_inj_of_wellFoundedLT (Set.powersetCard.ofFinEmbEquiv.symm sTop).strictMono
      strictMono_id).mp (by
        ext k
        rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
        change k ∈ (Finset.univ : Finset (Fin r)) ↔ k ∈ Set.range (id : Fin r → Fin r)
        simp)
  have htopA : (Pi.basisFun A (Fin r)).exteriorPower r sTop =
      exteriorPower.ιMulti A r (Pi.basisFun A (Fin r)) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    exact congrArg (exteriorPower.ιMulti A r)
      (funext fun j ↦ congrArg (Pi.basisFun A (Fin r)) (congrFun hEq j))
  have htopA' : (Pi.basisFun A' (Fin r)).exteriorPower r sTop =
      exteriorPower.ιMulti A' r (Pi.basisFun A' (Fin r)) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    exact congrArg (exteriorPower.ιMulti A' r)
      (funext fun j ↦ congrArg (Pi.basisFun A' (Fin r)) (congrFun hEq j))
  rw [← htopA, ← htopA']
  exact extendKoszulTermEquiv_tmul_basis r r sTop

private lemma extendKoszulTermEquiv_comm_d {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] {r : ℕ} (f : Fin r → A) (j : ℕ) (s : Set.powersetCard (Fin r) (j + 1)) :
    extendKoszulTermEquiv (A := A) (A' := A') r j
        ((1 : A') ⊗ₜ[A] (TauCeti.koszulDifferential (koszulFunctional f) j
          ((Pi.basisFun A (Fin r)).exteriorPower (j + 1) s))) =
      TauCeti.koszulDifferential (koszulFunctional (algebraMap A A' ∘ f)) j
        (extendKoszulTermEquiv (A := A) (A' := A') r (j + 1)
          ((1 : A') ⊗ₜ[A] ((Pi.basisFun A (Fin r)).exteriorPower (j + 1) s))) := by
  rw [extendKoszulTermEquiv_tmul_basis]
  let e : Fin (j + 1) ↪o Fin r := Set.powersetCard.ofFinEmbEquiv.symm s
  have hsA : (Pi.basisFun A (Fin r)).exteriorPower (j + 1) s =
      exteriorPower.ιMulti A (j + 1) (fun l ↦ Pi.basisFun A (Fin r) (e l)) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rfl
  have hsA' : (Pi.basisFun A' (Fin r)).exteriorPower (j + 1) s =
      exteriorPower.ιMulti A' (j + 1) (fun l ↦ Pi.basisFun A' (Fin r) (e l)) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rfl
  rw [hsA, hsA', TauCeti.koszulDifferential_ιMulti, TauCeti.koszulDifferential_ιMulti,
    TensorProduct.tmul_sum]
  change (extendKoszulTermEquiv (A := A) (A' := A') r j).toLinearMap (∑ _, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change extendKoszulTermEquiv (A := A) (A' := A') r j _ = _
  have hel : e l ∈ s.val :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (e l)).mp ⟨l, rfl⟩
  let sl : Set.powersetCard (Fin r) j :=
    Set.powersetCard.ofCard (s := s.val.erase (e l)) (by
      rw [Finset.card_erase_of_mem hel]
      have hcard : s.val.card = j + 1 := s.prop
      omega)
  have hmono_succ : StrictMono l.succAbove := by
    intro a b hab
    unfold Fin.succAbove
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have hEq : (Set.powersetCard.ofFinEmbEquiv.symm sl : Fin j → Fin r) = e ∘ l.succAbove :=
    (StrictMono.range_inj_of_wellFoundedLT (Set.powersetCard.ofFinEmbEquiv.symm sl).strictMono
      (e.strictMono.comp hmono_succ)).mp (by
        ext k
        rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
        change k ∈ s.val.erase (e l) ↔ k ∈ Set.range (e ∘ l.succAbove)
        have hmem_s : k ∈ s.val ↔ k ∈ Set.range e :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s k).symm
        rw [Finset.mem_erase, hmem_s]
        constructor
        · rintro ⟨hne, ⟨m, rfl⟩⟩
          have hml : m ≠ l := fun h ↦ hne (congrArg e h)
          obtain ⟨m', rfl⟩ := Fin.exists_succAbove_eq hml
          exact ⟨m', rfl⟩
        · rintro ⟨m', rfl⟩
          exact ⟨fun h ↦ Fin.succAbove_ne l m' (e.injective h), ⟨l.succAbove m', rfl⟩⟩)
  have hremA : exteriorPower.ιMulti A j (l.removeNth (fun m ↦ Pi.basisFun A (Fin r) (e m))) =
      (Pi.basisFun A (Fin r)).exteriorPower j sl := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    exact congrArg (exteriorPower.ιMulti A j)
      (funext fun m ↦ congrArg (Pi.basisFun A (Fin r)) (congrFun hEq m).symm)
  have hremA' : exteriorPower.ιMulti A' j (l.removeNth (fun m ↦ Pi.basisFun A' (Fin r) (e m))) =
      (Pi.basisFun A' (Fin r)).exteriorPower j sl := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    exact congrArg (exteriorPower.ιMulti A' j)
      (funext fun m ↦ congrArg (Pi.basisFun A' (Fin r)) (congrFun hEq m).symm)
  rw [hremA, hremA', koszulFunctional_basis, koszulFunctional_basis,
    ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    ← mul_one (algebraMap A A' _), ← smul_eq_mul, ← TensorProduct.smul_tmul',
    map_smul, extendKoszulTermEquiv_tmul_basis]
  simp [map_mul, map_pow]

/-- Helper isomorphism `(extendScalars ρ).obj (⋀[A]^j A^r) ≅ ⋀[A']^j (A')^r` in `ModuleCat A'`. -/
private def extendKoszulTermIso {A A' : Type u} [CommRing A] [CommRing A']
    (ρ : A →+* A') (r j : ℕ) :
    (ModuleCat.extendScalars.{u, u, u} ρ).obj (ModuleCat.of A (⋀[A]^j (Fin r → A))) ≅
      ModuleCat.of A' (⋀[A']^j (Fin r → A')) := by
  let _ : Algebra A A' := ρ.toAlgebra
  exact (extendKoszulTermEquiv (A := A) (A' := A') r j).toModuleIso

private lemma extendKoszulTermIso_hom_comm_d {A A' : Type u} [CommRing A] [CommRing A']
    (ρ : A →+* A') {r : ℕ} (f : Fin r → A) (j : ℕ) :
    (ModuleCat.extendScalars.{u, u, u} ρ).map
        (ModuleCat.ofHom (TauCeti.koszulDifferential (koszulFunctional f) j)) ≫
      (extendKoszulTermIso ρ r j).hom =
      (extendKoszulTermIso ρ r (j + 1)).hom ≫
        ModuleCat.ofHom (TauCeti.koszulDifferential (koszulFunctional (ρ ∘ f)) j) := by
  let _ : Algebra A A' := ρ.toAlgebra
  apply ModuleCat.hom_ext
  refine ((Pi.basisFun A (Fin r)).exteriorPower (j + 1) |>.baseChange A').ext fun s ↦ ?_
  rw [Module.Basis.baseChange_apply]
  exact extendKoszulTermEquiv_comm_d (A' := A') f j s

/-- **Flat base-change compatibility of `fundamentalLocalEquiv`**: for flat `ρ : A →+* A'`
and compatible `σ : B →+* B'` carrying `f` to a weakly regular generating sequence `ρ ∘ f` of
`ker(A' → B')`, `fundamentalLocalEquiv` commutes with the base-change morphisms on differentials
and the `Adjunction.extEquiv` of `extendScalars ρ ⊣ restrictScalars ρ`. -/
theorem fundamentalLocalEquiv_baseChange
    {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra k A'] [Algebra k B'] [Algebra A' B'] [IsScalarTower k A' B']
    [Algebra.FormallySmooth k B] [Algebra.FormallySmooth k B']
    (ρ : A →ₐ[k] A') (σ : B →ₐ[k] B')
    (hflat : ρ.toRingHom.Flat)
    (hcomm : ∀ a : A, σ (algebraMap A B a) = algebraMap A' B' (ρ a))
    {r d : ℕ} (f : Fin r → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hreg' : RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn (ρ ∘ f)))
    (hsurj : Function.Surjective (algebraMap A B))
    (hsurj' : Function.Surjective (algebraMap A' B'))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f))
    (hker' : RingHom.ker (algebraMap A' B') = Ideal.span (Set.range (ρ ∘ f)))
    (bA : Module.Basis (Fin (r + d)) A (KaehlerDifferential k A))
    (bB : Module.Basis (Fin d) B (KaehlerDifferential k B))
    (bA' : Module.Basis (Fin (r + d)) A' (KaehlerDifferential k A'))
    (bB' : Module.Basis (Fin d) B' (KaehlerDifferential k B')) :
    let _ : Algebra A A' := ρ.toRingHom.toAlgebra
    let _ : IsScalarTower k A A' := IsScalarTower.of_algebraMap_eq fun c ↦ (ρ.commutes c).symm
    have _ : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} ρ.toRingHom) :=
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
    have _ : (ModuleCat.extendScalars.{u, u, u} ρ.toRingHom).Additive :=
      Functor.additive_of_preserves_binary_products _
    let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρ.toRingHom
    let σA : ModuleCat.of A B ⟶
        (ModuleCat.restrictScalars.{u, u, u} ρ.toRingHom).obj (ModuleCat.of A' B') :=
      ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars.{u, u, u} ρ.toRingHom).obj (ModuleCat.of A' B'))
        { toFun := fun b ↦ σ b
          map_add' := fun b₁ b₂ ↦ map_add σ b₁ b₂
          map_smul' := fun a b ↦ by
            simp only [RingHom.id_apply]
            rw [Algebra.smul_def, map_mul, hcomm]
            exact (Algebra.smul_def (ρ a) (σ b)).symm }
    let eB : (ModuleCat.extendScalars.{u, u, u} ρ.toRingHom).obj (ModuleCat.of A B) ⟶
        ModuleCat.of A' B' :=
      (adj.homEquiv (ModuleCat.of A B) (ModuleCat.of A' B')).symm σA
    let mapΩA : ModuleCat.of A (⋀[A]^(r + d) (KaehlerDifferential k A)) ⟶
        (ModuleCat.restrictScalars.{u, u, u} ρ.toRingHom).obj
          (ModuleCat.of A' (⋀[A']^(r + d) (KaehlerDifferential k A'))) :=
      ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars.{u, u, u} ρ.toRingHom).obj
          (ModuleCat.of A' (⋀[A']^(r + d) (KaehlerDifferential k A'))))
        { toFun := fun x ↦ exteriorPower.map (r + d) (KaehlerDifferential.mapBaseChange k A A')
            ((TauCeti.exteriorPower.equivBaseChange A' (r + d)).symm ((1 : A') ⊗ₜ[A] x))
          map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add, map_add]; rfl
          map_smul' := fun a x ↦ by
            simp only [RingHom.id_apply]
            have htm : (1 : A') ⊗ₜ[A] (a • x) = ρ a • ((1 : A') ⊗ₜ[A] x) := by
              rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
                ← TensorProduct.smul_tmul']
              rfl
            rw [htm, map_smul, map_smul]
            rfl }
    ∀ (z : Fin d → KaehlerDifferential k A),
      (fundamentalLocalEquiv (k := k) f hreg hsurj hker bA bB
          (exteriorPower.ιMulti B d (fun j ↦ KaehlerDifferential.map k k A B (z j)))).comp
          (Ext.mk₀ mapΩA) (add_zero r) =
        adj.extEquiv
          ((Ext.mk₀ eB).comp
            (fundamentalLocalEquiv (k := k) (ρ ∘ f) hreg' hsurj' hker' bA' bB'
              (exteriorPower.ιMulti B' d
                (fun j ↦ KaehlerDifferential.map k k A' B'
                  (KaehlerDifferential.map k k A A' (z j)))))
            (zero_add r)) := by
  intro _ _ _ _ adj σA eB mapΩA z
  let F := ModuleCat.extendScalars.{u, u, u} ρ.toRingHom
  have hmem : ∀ i, f i ∈ RingHom.ker (algebraMap A B) := fun i ↦ by
    rw [hker]; exact Ideal.subset_span ⟨i, rfl⟩
  have hmem' : ∀ i, (ρ ∘ f) i ∈ RingHom.ker (algebraMap A' B') := fun i ↦ by
    rw [hker']; exact Ideal.subset_span ⟨i, rfl⟩
  let K := augmentedKoszulComplex (B := B) f hmem
  let K' := augmentedKoszulComplex (B := B') (ρ ∘ f) hmem'
  have hK := augmentedKoszulComplex_exactAt f hreg hsurj hker hmem
  have hK' := augmentedKoszulComplex_exactAt (ρ ∘ f) hreg' hsurj' hker' hmem'
  have hZ := isZero_augmentedKoszulComplex_of_gt f hmem (Nat.lt_succ_self r)
  have hZ' := isZero_augmentedKoszulComplex_of_gt (ρ ∘ f) hmem' (Nat.lt_succ_self r)
  let FK : ChainComplex (ModuleCat.{u} A') ℕ := (F.mapHomologicalComplex _).obj K
  have hFK : ∀ j, FK.ExactAt j := fun j ↦ ShortComplex.Exact.map (hK j) F
  have hFZ : IsZero (FK.X (r + 2)) := Functor.map_isZero F hZ
  have heB : ∀ b : B, eB.hom ((1 : A') ⊗ₜ[A] b) = σ b := fun b ↦ by
    have h1 : (adj.homEquiv (ModuleCat.of A B) (ModuleCat.of A' B') eB).hom b =
        eB.hom ((1 : A') ⊗ₜ[A] b) :=
      ModuleCat.extendRestrictScalarsAdj_homEquiv_apply eB b
    have h2 : adj.homEquiv (ModuleCat.of A B) (ModuleCat.of A' B') eB = σA :=
      (adj.homEquiv _ _).apply_symm_apply σA
    exact h1.symm.trans (congrArg (fun g ↦ g.hom b) h2)
  let φ : FK ⟶ K' :=
    ChainComplex.ofHom
      (fun j ↦ match j with
        | 0 => eB
        | j + 1 => (extendKoszulTermIso ρ.toRingHom r j).hom)
      (fun j ↦ match j with
        | 0 => by
          have hdFK : FK.d 1 0 =
              F.map (ModuleCat.ofHom (koszulAugment (A := A) (B := B) (r := r))) :=
            congrArg F.map (augmentedKoszulComplex_d_zero f hmem)
          have hdK' : K'.d 1 0 = ModuleCat.ofHom (koszulAugment (A := A') (B := B') (r := r)) :=
            augmentedKoszulComplex_d_zero (ρ ∘ f) hmem'
          have hmid : (extendKoszulTermIso ρ.toRingHom r 0).hom ≫
                ModuleCat.ofHom (koszulAugment (A := A') (B := B') (r := r)) =
              F.map (ModuleCat.ofHom (koszulAugment (A := A) (B := B) (r := r))) ≫ eB := by
            apply ModuleCat.hom_ext
            refine ((Pi.basisFun A (Fin r)).exteriorPower 0 |>.baseChange A').ext fun s ↦ ?_
            rw [Module.Basis.baseChange_apply]
            change koszulAugment (extendKoszulTermEquiv (A := A) (A' := A') r 0
                ((1 : A') ⊗ₜ[A] ((Pi.basisFun A (Fin r)).exteriorPower 0 s))) =
              eB.hom ((1 : A') ⊗ₜ[A] (koszulAugment ((Pi.basisFun A (Fin r)).exteriorPower 0 s)))
            rw [extendKoszulTermEquiv_tmul_basis, heB]
            have hs0 : (Pi.basisFun A (Fin r)).exteriorPower 0 s =
                (exteriorPower.zeroEquiv A (Fin r → A)).symm 1 := by
              rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
              apply (exteriorPower.zeroEquiv A (Fin r → A)).injective
              simp
            have hs0' : (Pi.basisFun A' (Fin r)).exteriorPower 0 s =
                (exteriorPower.zeroEquiv A' (Fin r → A')).symm 1 := by
              rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
              apply (exteriorPower.zeroEquiv A' (Fin r → A')).injective
              simp
            rw [hs0, hs0', koszulAugment_zeroEquiv_symm, koszulAugment_zeroEquiv_symm,
              map_one, map_one, map_one]
          exact (congrArg (fun d ↦ (extendKoszulTermIso ρ.toRingHom r 0).hom ≫ d) hdK').trans
            (hmid.trans (congrArg (fun d ↦ d ≫ eB) hdFK.symm))
        | j + 1 => by
          have hdFK : FK.d (j + 2) (j + 1) =
              F.map (ModuleCat.ofHom (TauCeti.koszulDifferential (koszulFunctional f) j)) :=
            congrArg F.map (augmentedKoszulComplex_d_succ f hmem j)
          have hdK' : K'.d (j + 2) (j + 1) =
              ModuleCat.ofHom (TauCeti.koszulDifferential (koszulFunctional (ρ ∘ f)) j) :=
            augmentedKoszulComplex_d_succ (ρ ∘ f) hmem' j
          exact (congrArg (fun d ↦ (extendKoszulTermIso ρ.toRingHom r (j + 1)).hom ≫ d) hdK').trans
            ((extendKoszulTermIso_hom_comm_d ρ.toRingHom f j).symm.trans
              (congrArg (fun d ↦ d ≫ (extendKoszulTermIso ρ.toRingHom r j).hom) hdFK.symm)))
  apply adj.extEquiv.symm.injective
  rw [AddEquiv.symm_apply_apply,
    fundamentalLocalEquiv_apply_ιMulti, fundamentalLocalEquiv_apply_ιMulti,
    koszulExtTopMap_apply, koszulExtTopMap_apply]
  rw [Adjunction.extEquiv_symm_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.comp_assoc _ _ _ (add_zero r) (add_zero 0) (add_zero r),
    Ext.comp_assoc _ _ _ (add_zero r) (add_zero 0) (add_zero r)]
  have htop := augmentedTopClass_mapExactFunctor F K hK r hZ
  have hnat := augmentedTopClass_naturality hFK hK' r hFZ hZ' φ
  let cFK : Abelian.Ext.{u} (F.obj (ModuleCat.of A B))
      (F.obj (ModuleCat.of A (⋀[A]^r (Fin r → A)))) r :=
    augmentedTopClass FK hFK r hFZ
  have htop' : Ext.mapExactFunctor F (koszulTopClass (B := B) f hreg hsurj hker) = cFK :=
    (congrArg (Ext.mapExactFunctor (X := ModuleCat.of A B)
        (Y := ModuleCat.of A (⋀[A]^r (Fin r → A))) F)
      (koszulTopClass_eq f hreg hsurj hker hmem)).trans (by exact htop)
  have hnat' : (Ext.mk₀ (X := F.obj (ModuleCat.of A B)) (Y := ModuleCat.of A' B') eB).comp
      (koszulTopClass (B := B') (ρ ∘ f) hreg' hsurj' hker') (zero_add r) =
    cFK.comp (Ext.mk₀ (X := F.obj (ModuleCat.of A (⋀[A]^r (Fin r → A))))
        (Y := ModuleCat.of A' (⋀[A']^r (Fin r → A')))
        (extendKoszulTermIso ρ.toRingHom r r).hom) (add_zero r) :=
    (congrArg (fun c ↦
        (Ext.mk₀ (X := F.obj (ModuleCat.of A B)) (Y := ModuleCat.of A' B') eB).comp
          c (zero_add r))
      (koszulTopClass_eq (ρ ∘ f) hreg' hsurj' hker' hmem')).trans hnat
  rw [htop', ← Ext.comp_assoc _ _ _ (zero_add r) (add_zero r) (by omega), hnat',
    Ext.comp_assoc _ _ _ (add_zero r) (add_zero 0) (add_zero r)]
  congr 1
  rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀]
  congr 1
  apply ModuleCat.hom_ext
  refine ((Pi.basisFun A (Fin r)).exteriorPower r |>.baseChange A').ext fun s ↦ ?_
  rw [Module.Basis.baseChange_apply]
  have hs : (Pi.basisFun A (Fin r)).exteriorPower r s =
      exteriorPower.ιMulti A r (Pi.basisFun A (Fin r)) := by
    let sTop : Set.powersetCard (Fin r) r :=
      Set.powersetCard.ofCard (s := Finset.univ) (by simp)
    have hse : s = sTop := Subtype.ext (Finset.eq_univ_of_card _ (by simp))
    rw [hse, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    have hEq : (Set.powersetCard.ofFinEmbEquiv.symm sTop : Fin r → Fin r) = id :=
      (StrictMono.range_inj_of_wellFoundedLT (Set.powersetCard.ofFinEmbEquiv.symm sTop).strictMono
        strictMono_id).mp (by
          ext k
          rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
          change k ∈ (Finset.univ : Finset (Fin r)) ↔ k ∈ Set.range (id : Fin r → Fin r)
          simp)
    exact congrArg (exteriorPower.ιMulti A r)
      (funext fun j ↦ congrArg (Pi.basisFun A (Fin r)) (congrFun hEq j))
  rw [hs]
  change (adj.counit.app _).hom ((F.map mapΩA).hom ((F.map (topWedgeCocycle _ _)).hom
      ((1 : A') ⊗ₜ[A] exteriorPower.ιMulti A r (Pi.basisFun A (Fin r))))) =
    (topWedgeCocycle _ _).hom (extendKoszulTermEquiv (A := A) (A' := A') r r
      ((1 : A') ⊗ₜ[A] exteriorPower.ιMulti A r (Pi.basisFun A (Fin r))))
  rw [extendKoszulTermEquiv_tmul_ιMulti, topWedgeCocycle_ιMulti]
  change (adj.counit.app _).hom
      ((1 : A') ⊗ₜ[A] (mapΩA.hom ((topWedgeCocycle _ _).hom
        (exteriorPower.ιMulti A r (Pi.basisFun A (Fin r)))))) = _
  rw [topWedgeCocycle_ιMulti]
  have hcounit := ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul
    (f := ρ.toRingHom)
    (ModuleCat.of A' (⋀[A']^(r + d) (KaehlerDifferential k A')))
    (mapΩA.hom (exteriorPower.ιMulti A (r + d)
      (Fin.append (fun i ↦ KaehlerDifferential.D k A (f i)) z)))
  refine hcounit.trans ?_
  change exteriorPower.map (r + d) (KaehlerDifferential.mapBaseChange k A A')
      ((TauCeti.exteriorPower.equivBaseChange A' (r + d)).symm
        ((1 : A') ⊗ₜ[A] exteriorPower.ιMulti A (r + d)
          (Fin.append (fun i ↦ KaehlerDifferential.D k A (f i)) z))) = _
  rw [TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul,
    exteriorPower.map_apply_ιMulti]
  congr 1
  funext l
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
  · simp [Fin.append_left, KaehlerDifferential.mapBaseChange_tmul]; rfl
  · simp [Fin.append_right, KaehlerDifferential.mapBaseChange_tmul]

end FundamentalLocal

end AlgebraicGeometry.KoszulExt

end
