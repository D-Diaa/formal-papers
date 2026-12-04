module

public import PaperLib.AlgebraicGeometry.FiniteEtale.TameKummer
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.FiniteMap
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.RatFunc
public import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Monomial

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.AlgebraicGeometry.Scheme.Place.Basic
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.FunctionField.Different.Basic
import TauCeti.RingTheory.DiscreteValuationRing.TamelyRamified
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Wild Artin–Schreier Curve Coverings, Projective Models, and Non-Tame Local Systems

Over a field `k` of prime characteristic `p`, this module develops the canonical wild finite étale
counterexample — the Artin–Schreier covering `y^p - y = x` over the affine line `𝔸¹_k` — and
proves its non-tameness at both the covering and sheaf levels:

1. **Ring-isomorphism transport & Artin–Schreier affine cover**:
   `isTamelyRamifiedWRT_of_ringEquiv`, `artinSchreierAffineLineCover`,
   `isFinite_etale_surjective_artinSchreierAffineLineCover`, and
   `isFractionRing_artinSchreierAlg` identifying the fraction field of
   `k[x][y]/(y^p - y - x)` with `TauCeti.ArtinSchreierMonomial.FunctionField k p 1`.
2. **Wild curve-covering non-tameness**:
   `not_isTamelyRamifiedWRT_infty_artinSchreier`,
   `not_isTameCurveCovering_artinSchreierAffineLineCover`, and
   `not_isTameFiniteEtaleCover_artinSchreierAffineLineCover`, using the two-chart projective model
   `ℙ¹_k` of `k(x)` and wild ramification `e = p` at `∞`.
3. **Projective Artin–Schreier model and smooth-proper graph factorization**:
   `artinSchreierProjectiveCover`, `isFinite_artinSchreierProjectiveCover`,
   `isProper_artinSchreierProjectiveCover`, and `artinSchreierProjectiveCover_graphFactorization`
   factoring the projective Artin–Schreier curve morphism through a closed immersion followed by a
   proper (and, over a perfect field `k`, smooth of relative dimension `1`) projection.
4. **Wild local system with finite monodromy**:
   `hasFiniteMonodromy_and_not_isTameLocalSystem_artinSchreier`, showing that the representable
   small étale sheaf of `artinSchreierAffineLineCover k p` on `𝔸¹_k` has finite monodromy
   (`HasFiniteMonodromy`) yet is NOT a tame local system (`¬ IsTameLocalSystem`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FiniteEtale

/-! ### 1. Ring-Isomorphism Transport and the Artin–Schreier Affine Line Cover -/

section ArtinSchreierAffine

/-- Transport `TauCeti.Algebra.IsTamelyRamifiedWRT` along compatible ring isomorphisms of the base
local ring and the target field. -/
theorem isTamelyRamifiedWRT_of_ringEquiv
    {A₁ A₂ L₁ L₂ : Type*} [CommRing A₁] [IsLocalRing A₁] [CommRing A₂] [IsLocalRing A₂]
    [Field L₁] [Field L₂] [Algebra A₁ L₁] [Algebra A₂ L₂]
    (eA : A₁ ≃+* A₂) (eL : L₁ ≃+* L₂)
    (hcomm : ∀ a : A₁, eL (algebraMap A₁ L₁ a) = algebraMap A₂ L₂ (eA a))
    (h : TauCeti.Algebra.IsTamelyRamifiedWRT A₁ L₁) :
    TauCeti.Algebra.IsTamelyRamifiedWRT A₂ L₂ := by
  let : Algebra A₁ A₂ := eA.toRingHom.toAlgebra
  let : Algebra A₁ L₂ := (eL.toRingHom.comp (algebraMap A₁ L₁)).toAlgebra
  have hTower₁ : IsScalarTower A₁ A₂ L₂ := .of_algebraMap_eq fun a ↦ hcomm a
  let eAlg : L₁ ≃ₐ[A₁] L₂ := { eL with commutes' := fun _ ↦ rfl }
  have hA₁L₂ : TauCeti.Algebra.IsTamelyRamifiedWRT A₁ L₂ :=
    (isTamelyRamifiedWRT_iff_of_algEquiv eAlg).mp h
  let B₁ := integralClosure A₁ L₂
  let B₂ := integralClosure A₂ L₂
  have hB_eq : ∀ x : L₂, _root_.IsIntegral A₁ x ↔ _root_.IsIntegral A₂ x := fun x ↦ by
    constructor
    · intro hx
      obtain ⟨p, hpm, hpe⟩ := hx
      refine ⟨p.map eA.toRingHom, hpm.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hmap : (algebraMap A₂ L₂).comp eA.toRingHom = algebraMap A₁ L₂ :=
        RingHom.ext fun a ↦ (hcomm a).symm
      rwa [hmap]
    · intro hx
      obtain ⟨p, hpm, hpe⟩ := hx
      refine ⟨p.map eA.symm.toRingHom, hpm.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hmap : (algebraMap A₁ L₂).comp eA.symm.toRingHom = algebraMap A₂ L₂ :=
        RingHom.ext fun a ↦ by
          change eL (algebraMap A₁ L₁ (eA.symm a)) = algebraMap A₂ L₂ a
          rw [hcomm (eA.symm a), eA.apply_symm_apply]
      rwa [hmap]
  let eB : B₁ ≃+* B₂ :=
    { toFun := fun x ↦ ⟨x.1, (hB_eq x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hB_eq x.1).mpr x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hB_comm : ∀ a : A₁, eB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (eA a) := fun a ↦
    Subtype.ext (hcomm a)
  rw [TauCeti.Algebra.isTamelyRamifiedWRT_def] at hA₁L₂ ⊢
  intro P₂ hP₂max hP₂over
  let P₁ : Ideal B₁ := P₂.comap eB.toRingHom
  have hP₁max : P₁.IsMaximal := Ideal.comap_isMaximal_of_surjective eB.toRingHom eB.surjective
  have hmaxA : (IsLocalRing.maximalIdeal A₁).map eA.toRingHom = IsLocalRing.maximalIdeal A₂ :=
    IsLocalRing.map_maximalIdeal_of_surjective eA.toRingHom eA.surjective
  have hP₁over : P₁.LiesOver (IsLocalRing.maximalIdeal A₁) := by
    refine ⟨Ideal.ext fun a ↦ ?_⟩
    change a ∈ IsLocalRing.maximalIdeal A₁ ↔ algebraMap A₁ B₁ a ∈ P₁
    have hmem : algebraMap A₁ B₁ a ∈ P₁ ↔ algebraMap A₂ B₂ (eA a) ∈ P₂ := by
      change eB (algebraMap A₁ B₁ a) ∈ P₂ ↔ _; rw [hB_comm a]
    rw [hmem]
    have h2 : algebraMap A₂ B₂ (eA a) ∈ P₂ ↔ eA a ∈ IsLocalRing.maximalIdeal A₂ := by
      have := hP₂over.over; exact (Ideal.ext_iff.mp this (eA a)).symm
    rw [h2, ← hmaxA, Ideal.mem_map_iff_of_surjective eA.toRingHom eA.surjective]
    exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨a', ha', heq⟩ ↦ eA.injective heq ▸ ha'⟩
  obtain ⟨hsep₁, hunit₁⟩ := hA₁L₂ P₁
  let eResA : (A₁ ⧸ IsLocalRing.maximalIdeal A₁) ≃+* (A₂ ⧸ IsLocalRing.maximalIdeal A₂) :=
    Ideal.quotientEquiv (IsLocalRing.maximalIdeal A₁) (IsLocalRing.maximalIdeal A₂) eA hmaxA.symm
  have hP₂map : P₂ = P₁.map eB.toRingHom :=
    (Ideal.map_comap_of_surjective eB.toRingHom eB.surjective P₂).symm
  let eResB : (B₁ ⧸ P₁) ≃+* (B₂ ⧸ P₂) := Ideal.quotientEquiv P₁ P₂ eB hP₂map
  have hRes_comm :
      (algebraMap (A₂ ⧸ IsLocalRing.maximalIdeal A₂) (B₂ ⧸ P₂)).comp eResA.toRingHom =
        eResB.toRingHom.comp (algebraMap (A₁ ⧸ IsLocalRing.maximalIdeal A₁) (B₁ ⧸ P₁)) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
    simp only [RingHom.comp_apply, eResA, eResB]
    change algebraMap (A₂ ⧸ IsLocalRing.maximalIdeal A₂) (B₂ ⧸ P₂)
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A₂) (eA a)) =
      Ideal.Quotient.mk P₂ (eB (algebraMap A₁ B₁ a))
    rw [hB_comm a]; rfl
  let : Field (A₁ ⧸ IsLocalRing.maximalIdeal A₁) := Ideal.Quotient.field _
  let : Field (A₂ ⧸ IsLocalRing.maximalIdeal A₂) := Ideal.Quotient.field _
  let : Field (B₁ ⧸ P₁) := Ideal.Quotient.field _
  let : Field (B₂ ⧸ P₂) := Ideal.Quotient.field _
  have hsep₂ : Algebra.IsSeparable (A₂ ⧸ IsLocalRing.maximalIdeal A₂) (B₂ ⧸ P₂) :=
    (Algebra.IsSeparable.iff_of_equiv_equiv eResA eResB hRes_comm).mp hsep₁
  have hram : P₂.ramificationIdx A₂ = P₁.ramificationIdx A₁ := by
    let : Algebra A₁ B₂ := (eB.toRingHom.comp (algebraMap A₁ B₁)).toAlgebra
    have : IsScalarTower A₁ A₂ B₂ := .of_algebraMap_eq fun a ↦ hB_comm a
    let eBAlg : B₁ ≃ₐ[A₁] B₂ := { eB with commutes' := fun _ ↦ rfl }
    have h1 : P₂.ramificationIdx A₂ = P₂.ramificationIdx A₁ :=
      Ideal.ramificationIdx_eq_of_surjective (R := A₁) (S := A₂) (T := B₂) eA.surjective P₂
    rw [h1, hP₂map]
    exact Ideal.ramificationIdx_map_algEquiv eBAlg P₁
  refine ⟨hsep₂, ?_⟩
  rw [hram]
  simpa only [map_natCast] using hunit₁.map eResA.toRingHom

/-- The affine Artin–Schreier covering `Spec(k[X][Y]/(Y^p - Y - X)) ⟶ Spec(k[X]) = 𝔸¹_k` in prime
characteristic `p`. -/
noncomputable def artinSchreierAffineLineCover (k : Type u) [Field k] (p : ℕ) :
    Spec (.of (TauCeti.ArtinSchreierAlg p (Polynomial.X : Polynomial k))) ⟶
      Spec (.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (Polynomial k) (TauCeti.ArtinSchreierAlg p (Polynomial.X : Polynomial k))))

/-- Over a field `k` of prime characteristic `p`, `artinSchreierAffineLineCover k p` is finite,
étale, and surjective. -/
theorem isFinite_etale_surjective_artinSchreierAffineLineCover (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    IsFinite (artinSchreierAffineLineCover k p) ∧
      Etale (artinSchreierAffineLineCover k p) ∧
      Surjective (artinSchreierAffineLineCover k p) := by
  let R := Polynomial k
  let A := TauCeti.ArtinSchreierAlg p (Polynomial.X : R)
  have hfin : IsFinite (artinSchreierAffineLineCover k p) := by
    rw [artinSchreierAffineLineCover, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have het : Etale (artinSchreierAffineLineCover k p) := by
    rw [artinSchreierAffineLineCover, HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr inferInstance
  have hsurj : Surjective (artinSchreierAffineLineCover k p) := by
    rw [artinSchreierAffineLineCover, AlgebraicGeometry.surjective_iff]
    have hinj : Function.Injective (algebraMap R A) := by
      refine AdjoinRoot.of.injective_of_monic_of_degree_pos
        (Polynomial.monic_artinSchreierPoly p (Polynomial.X : R)) ?_
      rw [Polynomial.degree_artinSchreierPoly]
      exact_mod_cast (Fact.out : p.Prime).pos
    have hint : (algebraMap R A).IsIntegral :=
      (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite R A)).to_isIntegral
    exact hint.comap_surjective hinj
  exact ⟨hfin, het, hsurj⟩

private lemma fact_not_dvd_one (p : ℕ) [Fact p.Prime] : Fact (¬ p ∣ 1) :=
  ⟨(Fact.out : p.Prime).not_dvd_one⟩

/-- Canonical `k[X]`-algebra embedding of the Artin–Schreier affine coordinate ring
`k[X][Y]/(Y^p - Y - X)` into the function field `TauCeti.ArtinSchreierMonomial.FunctionField k p 1`
sending `ϑ_X ↦ genY`. -/
noncomputable def artinSchreierAlgToFunctionField (k : Type u) [Field k] (p : ℕ) :
    TauCeti.ArtinSchreierAlg p (Polynomial.X : Polynomial k) →ₐ[Polynomial k]
      TauCeti.ArtinSchreierMonomial.FunctionField k p 1 :=
  AdjoinRoot.liftAlgHom (Polynomial.artinSchreierPoly p (Polynomial.X : Polynomial k))
    (Algebra.ofId (Polynomial k) (TauCeti.ArtinSchreierMonomial.FunctionField k p 1))
    (TauCeti.ArtinSchreierMonomial.genY k p 1) (by
      rw [Polynomial.artinSchreierPoly_def, Polynomial.eval₂_sub, Polynomial.eval₂_sub,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change TauCeti.ArtinSchreierMonomial.genY k p 1 ^ p -
          TauCeti.ArtinSchreierMonomial.genY k p 1 -
          algebraMap (Polynomial k) (TauCeti.ArtinSchreierMonomial.FunctionField k p 1)
            Polynomial.X = 0
      rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k)
            (TauCeti.ArtinSchreierMonomial.FunctionField k p 1),
        RatFunc.algebraMap_X]
      have h := TauCeti.ArtinSchreierMonomial.genY_pow_sub_genY k p 1
      rw [pow_one] at h
      rw [h, sub_self])

@[simp]
theorem artinSchreierAlgToFunctionField_root (k : Type u) [Field k] (p : ℕ) :
    artinSchreierAlgToFunctionField k p
        (TauCeti.artinSchreierRoot p (Polynomial.X : Polynomial k)) =
      TauCeti.ArtinSchreierMonomial.genY k p 1 := by
  rw [TauCeti.artinSchreierRoot_def]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The embedding `k[X][Y]/(Y^p - Y - X) → FunctionField k p 1` is injective; in particular,
`TauCeti.ArtinSchreierAlg p Polynomial.X` is an integral domain. -/
theorem artinSchreierAlgToFunctionField_injective (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    Function.Injective (artinSchreierAlgToFunctionField k p) := by
  have : Fact (¬ p ∣ 1) := fact_not_dvd_one p
  let R := Polynomial k
  let A := TauCeti.ArtinSchreierAlg p (Polynomial.X : R)
  let F := TauCeti.ArtinSchreierMonomial.FunctionField k p 1
  let emb := artinSchreierAlgToFunctionField k p
  let hA_monic : (Polynomial.artinSchreierPoly p (Polynomial.X : R)).Monic :=
    Polynomial.monic_artinSchreierPoly p (Polynomial.X : R)
  have hA_deg : (Polynomial.artinSchreierPoly p (Polynomial.X : R)).natDegree = p :=
    Polynomial.natDegree_artinSchreierPoly p (Polynomial.X : R)
  let bA : Module.Basis (Fin p) R A :=
    (AdjoinRoot.powerBasis' hA_monic).basis.reindex (finCongr hA_deg)
  have hbA_apply : ∀ i : Fin p,
      bA i = TauCeti.artinSchreierRoot p (Polynomial.X : R) ^ (i : ℕ) := fun i ↦ by
    simp only [bA, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
      TauCeti.artinSchreierRoot_def]
    rfl
  have hF_eq : TauCeti.ArtinSchreierMonomial.equationPolynomial k p 1 =
      Polynomial.artinSchreierPoly p (RatFunc.X : RatFunc k) := by
    rw [TauCeti.ArtinSchreierMonomial.equationPolynomial_def, pow_one,
      Polynomial.artinSchreierPoly_def]
  have hF_monic : (TauCeti.ArtinSchreierMonomial.equationPolynomial k p 1).Monic :=
    hF_eq ▸ Polynomial.monic_artinSchreierPoly p (RatFunc.X : RatFunc k)
  have hF_deg : (TauCeti.ArtinSchreierMonomial.equationPolynomial k p 1).natDegree = p :=
    hF_eq ▸ Polynomial.natDegree_artinSchreierPoly p (RatFunc.X : RatFunc k)
  let bF : Module.Basis (Fin p) (RatFunc k) F :=
    (AdjoinRoot.powerBasis' hF_monic).basis.reindex (finCongr hF_deg)
  have hbF_apply : ∀ i : Fin p, bF i = TauCeti.ArtinSchreierMonomial.genY k p 1 ^ (i : ℕ) :=
    fun i ↦ by
      simp only [bF, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
        AdjoinRoot.powerBasis'_gen, TauCeti.ArtinSchreierMonomial.genY_def]
      rfl
  have hemb_basis : ∀ i : Fin p, emb (bA i) = bF i := fun i ↦ by
    rw [hbA_apply, hbF_apply, map_pow, artinSchreierAlgToFunctionField_root]
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hsum : a = ∑ i : Fin p, bA.repr a i • bA i := (bA.sum_repr a).symm
  have hmap : ∑ i : Fin p, algebraMap R (RatFunc k) (bA.repr a i) • bF i = 0 := by
    calc ∑ i : Fin p, algebraMap R (RatFunc k) (bA.repr a i) • bF i
        = ∑ i : Fin p, emb (bA.repr a i • bA i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, hemb_basis, Algebra.smul_def, Algebra.smul_def,
              IsScalarTower.algebraMap_apply R (RatFunc k) F]
      _ = emb (∑ i : Fin p, bA.repr a i • bA i) := (map_sum emb _ _).symm
      _ = emb a := by rw [← hsum]
      _ = 0 := ha
  have hcoeff : ∀ i : Fin p, bA.repr a i = 0 := fun i ↦ by
    have h0 := Fintype.linearIndependent_iff.mp bF.linearIndependent
      (fun j ↦ algebraMap R (RatFunc k) (bA.repr a j)) hmap i
    exact IsFractionRing.injective R (RatFunc k) (by simpa using h0)
  rw [hsum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff i, zero_smul]

/-- The affine Artin–Schreier coordinate ring `k[X][Y]/(Y^p - Y - X)` is an integral domain. -/
theorem isDomain_artinSchreierAlg (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    IsDomain (TauCeti.ArtinSchreierAlg p (Polynomial.X : Polynomial k)) := by
  have : Fact (¬ p ∣ 1) := fact_not_dvd_one p
  exact (artinSchreierAlgToFunctionField_injective k p).isDomain
    (artinSchreierAlgToFunctionField k p).toRingHom

/-- The fraction field of `TauCeti.ArtinSchreierAlg p (Polynomial.X : Polynomial k)` is
`TauCeti.ArtinSchreierMonomial.FunctionField k p 1` via `artinSchreierAlgToFunctionField`. -/
theorem isFractionRing_artinSchreierAlg (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    have : Fact (¬ p ∣ 1) := ⟨(Fact.out : p.Prime).not_dvd_one⟩
    let : Algebra (TauCeti.ArtinSchreierAlg p (Polynomial.X : Polynomial k))
        (TauCeti.ArtinSchreierMonomial.FunctionField k p 1) :=
      (artinSchreierAlgToFunctionField k p).toRingHom.toAlgebra
    IsFractionRing (TauCeti.ArtinSchreierAlg p (Polynomial.X : Polynomial k))
      (TauCeti.ArtinSchreierMonomial.FunctionField k p 1) := by
  have : Fact (¬ p ∣ 1) := fact_not_dvd_one p
  let R := Polynomial k
  let A := TauCeti.ArtinSchreierAlg p (Polynomial.X : R)
  let F := TauCeti.ArtinSchreierMonomial.FunctionField k p 1
  let emb := artinSchreierAlgToFunctionField k p
  let : Algebra A F := emb.toRingHom.toAlgebra
  have : IsDomain A := isDomain_artinSchreierAlg k p
  have hinj : Function.Injective (algebraMap A F) := artinSchreierAlgToFunctionField_injective k p
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr hinj
  refine IsFractionRing.of_field A F fun z ↦ ?_
  have hF_eq : TauCeti.ArtinSchreierMonomial.equationPolynomial k p 1 =
      Polynomial.artinSchreierPoly p (RatFunc.X : RatFunc k) := by
    rw [TauCeti.ArtinSchreierMonomial.equationPolynomial_def, pow_one,
      Polynomial.artinSchreierPoly_def]
  have hF_monic : (TauCeti.ArtinSchreierMonomial.equationPolynomial k p 1).Monic :=
    hF_eq ▸ Polynomial.monic_artinSchreierPoly p (RatFunc.X : RatFunc k)
  have hF_deg : (TauCeti.ArtinSchreierMonomial.equationPolynomial k p 1).natDegree = p :=
    hF_eq ▸ Polynomial.natDegree_artinSchreierPoly p (RatFunc.X : RatFunc k)
  let bF : Module.Basis (Fin p) (RatFunc k) F :=
    (AdjoinRoot.powerBasis' hF_monic).basis.reindex (finCongr hF_deg)
  have hbF_apply : ∀ i : Fin p, bF i = TauCeti.ArtinSchreierMonomial.genY k p 1 ^ (i : ℕ) :=
    fun i ↦ by
      simp only [bF, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
        AdjoinRoot.powerBasis'_gen, TauCeti.ArtinSchreierMonomial.genY_def]
      rfl
  choose num den hden hfrac using fun i : Fin p ↦
    IsFractionRing.div_surjective (A := R) (bF.repr z i)
  let d : R := ∏ i : Fin p, den i
  have hd_mem : d ∈ nonZeroDivisors R :=
    Submonoid.prod_mem (nonZeroDivisors R) fun i _ ↦ hden i
  have hd_ne : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd_mem
  have hdF_ne : algebraMap A F (algebraMap R A d) ≠ 0 := by
    rw [map_ne_zero_iff _ hinj]
    have hR_inj : Function.Injective (algebraMap R A) := by
      refine AdjoinRoot.of.injective_of_monic_of_degree_pos
        (Polynomial.monic_artinSchreierPoly p (Polynomial.X : R)) ?_
      rw [Polynomial.degree_artinSchreierPoly]
      exact_mod_cast (Fact.out : p.Prime).pos
    exact (map_ne_zero_iff _ hR_inj).mpr hd_ne
  let c (i : Fin p) : R := num i * ∏ j ∈ Finset.univ.erase i, den j
  let xA : A := ∑ i : Fin p, algebraMap R A (c i) *
    TauCeti.artinSchreierRoot p (Polynomial.X : R) ^ (i : ℕ)
  refine ⟨xA, algebraMap R A d, ?_⟩
  rw [eq_div_iff hdF_ne]
  have hz_sum : z = ∑ i : Fin p, bF.repr z i • bF i := (bF.sum_repr z).symm
  have hcommR : ∀ r : R, algebraMap A F (algebraMap R A r) = algebraMap R F r := fun r ↦
    emb.commutes r
  calc z * algebraMap A F (algebraMap R A d)
      = (∑ i : Fin p, bF.repr z i • bF i) * algebraMap R F d := by rw [← hz_sum, hcommR]
    _ = ∑ i : Fin p, (bF.repr z i • bF i) * algebraMap R F d := Finset.sum_mul _ _ _
    _ = ∑ i : Fin p, algebraMap A F
          (algebraMap R A (c i) * TauCeti.artinSchreierRoot p (Polynomial.X : R) ^ (i : ℕ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, hcommR, Algebra.smul_def, hbF_apply]
        change (algebraMap (RatFunc k) F (bF.repr z i) *
            TauCeti.ArtinSchreierMonomial.genY k p 1 ^ (i : ℕ)) * algebraMap R F d =
          algebraMap R F (c i) * emb (TauCeti.artinSchreierRoot p (Polynomial.X : R)) ^ (i : ℕ)
        rw [artinSchreierAlgToFunctionField_root]
        have hden_ne : algebraMap R (RatFunc k) (den i) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective R (RatFunc k))).mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp (hden i))
        have hprod_d : d = den i * ∏ j ∈ Finset.univ.erase i, den j :=
          (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
        have hcoef : algebraMap (RatFunc k) F (bF.repr z i) * algebraMap R F d =
            algebraMap R F (c i) := by
          rw [← hfrac i, hprod_d, IsScalarTower.algebraMap_apply R (RatFunc k) F,
            IsScalarTower.algebraMap_apply R (RatFunc k) F, ← map_mul,
            map_mul (algebraMap R (RatFunc k)), div_mul_eq_mul_div,
            mul_comm (algebraMap R (RatFunc k) (den i)), ← mul_assoc,
            mul_div_cancel_right₀ _ hden_ne, ← map_mul]
        calc (algebraMap (RatFunc k) F (bF.repr z i) *
              TauCeti.ArtinSchreierMonomial.genY k p 1 ^ (i : ℕ)) * algebraMap R F d
            = (algebraMap (RatFunc k) F (bF.repr z i) * algebraMap R F d) *
              TauCeti.ArtinSchreierMonomial.genY k p 1 ^ (i : ℕ) := by ring
          _ = algebraMap R F (c i) * TauCeti.ArtinSchreierMonomial.genY k p 1 ^ (i : ℕ) := by
              rw [hcoef]
    _ = algebraMap A F xA := (map_sum (algebraMap A F) _ _).symm

end ArtinSchreierAffine

/-! ### 2. Wildness at Infinity and Non-Tameness of the Artin–Schreier Curve Covering -/

section ArtinSchreierWildness

private lemma ramificationIdx_centerIntegralClosure_eq {k F F' : Type*}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra F F'] [Algebra k F']
    [IsScalarTower k F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (P' : TauCeti.Place k F') :
    (P'.centerIntegralClosure k F).asIdeal.ramificationIdx (P'.restrict k F).integers =
      TauCeti.Place.ramificationIdx F P' := by
  have hS := TauCeti.Place.algebraMap_mem_integers_of_mem_integralClosure k F P'
  rw [TauCeti.Place.centerIntegralClosure_def]
  exact (TauCeti.Place.ramificationIdx_eq_ramificationIdx_center
    (R := (P'.restrict k F).integers) k F P' hS).symm

/-- Over a field `k` of prime characteristic `p`, the Artin–Schreier function field
`F = TauCeti.ArtinSchreierMonomial.FunctionField k p 1` is NOT tamely ramified with respect to the
valuation ring `(Place.infty k).integers` at infinity of `k(x)`. -/
theorem not_isTamelyRamifiedWRT_infty_artinSchreier (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    have : Fact (¬ p ∣ 1) := ⟨(Fact.out : p.Prime).not_dvd_one⟩
    ¬ TauCeti.Algebra.IsTamelyRamifiedWRT (TauCeti.Place.infty k).integers
        (TauCeti.ArtinSchreierMonomial.FunctionField k p 1) := by
  intro _ htame
  let Ainf := (TauCeti.Place.infty k).integers
  let F := TauCeti.ArtinSchreierMonomial.FunctionField k p 1
  obtain ⟨Pinf, hPinf_res, -, -⟩ :=
    TauCeti.ArtinSchreierMonomial.existsUnique_restrict_eq_infty k p 1
  have hram : TauCeti.Place.ramificationIdx (RatFunc k) Pinf = p :=
    TauCeti.ArtinSchreierMonomial.ramificationIdx_eq_of_restrict_eq_infty hPinf_res
  let Q₀ : Ideal (integralClosure (Pinf.restrict k (RatFunc k)).integers F) :=
    (Pinf.centerIntegralClosure k (RatFunc k)).asIdeal
  have hQ₀_max : Q₀.IsMaximal :=
    (Pinf.centerIntegralClosure k (RatFunc k)).isPrime.isMaximal
      (Pinf.centerIntegralClosure k (RatFunc k)).ne_bot
  let eA : (Pinf.restrict k (RatFunc k)).integers ≃+* Ainf :=
    RingEquiv.subringCongr (congrArg (fun P : TauCeti.Place k (RatFunc k) ↦ P.integers.toSubring)
      hPinf_res)
  have htame' : TauCeti.Algebra.IsTamelyRamifiedWRT (Pinf.restrict k (RatFunc k)).integers F :=
    isTamelyRamifiedWRT_of_ringEquiv eA.symm (RingEquiv.refl F) (fun a ↦ rfl) htame
  have hQ₀_over : Q₀.LiesOver (IsLocalRing.maximalIdeal (Pinf.restrict k (RatFunc k)).integers) :=
    TauCeti.Place.centerIntegralClosure_liesOver_maximalIdeal k (RatFunc k) Pinf
  have hunit : IsUnit ((Q₀.ramificationIdx (Pinf.restrict k (RatFunc k)).integers : ℕ) :
      (Pinf.restrict k (RatFunc k)).integers ⧸
        IsLocalRing.maximalIdeal (Pinf.restrict k (RatFunc k)).integers) :=
    (TauCeti.Algebra.isTamelyRamifiedWRT_def.mp htame' Q₀).2
  have hramQ : Q₀.ramificationIdx (Pinf.restrict k (RatFunc k)).integers = p :=
    (ramificationIdx_centerIntegralClosure_eq Pinf).trans hram
  rw [hramQ] at hunit
  have hchar : CharP ((Pinf.restrict k (RatFunc k)).integers ⧸
      IsLocalRing.maximalIdeal (Pinf.restrict k (RatFunc k)).integers) p := by
    let : Field ((Pinf.restrict k (RatFunc k)).integers ⧸
        IsLocalRing.maximalIdeal (Pinf.restrict k (RatFunc k)).integers) := Ideal.Quotient.field _
    exact charP_of_injective_algebraMap
      (algebraMap k (Pinf.restrict k (RatFunc k)).ResidueField).injective p
  have hp0 : ((p : ℕ) : (Pinf.restrict k (RatFunc k)).integers ⧸
      IsLocalRing.maximalIdeal (Pinf.restrict k (RatFunc k)).integers) = 0 :=
    CharP.cast_eq_zero _ p
  rw [hp0] at hunit
  exact not_isUnit_zero hunit

/-- Every nonzero element of an integral domain `A` integral over a commutative ring `R` has a
nonzero multiple in the image of `R`. -/
private lemma exists_nonzero_mul_eq_algebraMap_of_isIntegral {R A : Type*} [CommRing R]
    [Nontrivial R] [CommRing A] [IsDomain A] [Algebra R A] [Algebra.IsIntegral R A] {b : A}
    (hb : b ≠ 0) :
    ∃ r : R, r ≠ 0 ∧ ∃ c : A, b * c = algebraMap R A r := by
  obtain ⟨q, hq_monic, hq_eval⟩ := Algebra.IsIntegral.isIntegral (R := R) b
  have hq_ne : q ≠ 0 := hq_monic.ne_zero
  obtain ⟨n, q₀, hq_eq, hq₀_zero⟩ : ∃ n q₀, q = Polynomial.X ^ n * q₀ ∧ q₀.coeff 0 ≠ 0 := by
    set m := q.rootMultiplicity 0 with hm
    have hdvd : Polynomial.X ^ m ∣ q := by
      simpa [hm] using Polynomial.pow_rootMultiplicity_dvd q 0
    obtain ⟨q₀, hq₀⟩ := hdvd
    refine ⟨m, q₀, hq₀, fun h0 ↦ ?_⟩
    obtain ⟨t, ht⟩ := Polynomial.X_dvd_iff.mpr h0
    have hdvd1 : (Polynomial.X - Polynomial.C (0 : R)) ^ (m + 1) ∣ q :=
      ⟨t, by rw [map_zero, sub_zero, hq₀, ht, pow_succ]; ring⟩
    have hle := (Polynomial.le_rootMultiplicity_iff hq_ne).mpr hdvd1
    omega
  have hq₀_eval : Polynomial.aeval b q₀ = 0 := by
    have h1 : b ^ n * Polynomial.aeval b q₀ = 0 := by
      have h2 : Polynomial.aeval b q = 0 := hq_eval
      rw [hq_eq, map_mul, map_pow, Polynomial.aeval_X] at h2
      exact h2
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero n hb)
  have hdiv : q₀ = Polynomial.C (q₀.coeff 0) + Polynomial.X * q₀.divX := by
    rw [add_comm]; exact (Polynomial.X_mul_divX_add q₀).symm
  refine ⟨-q₀.coeff 0, neg_ne_zero.mpr hq₀_zero, Polynomial.aeval b q₀.divX, ?_⟩
  have h2 := congrArg (Polynomial.aeval b) hdiv
  rw [hq₀_eval, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at h2
  rw [map_neg]; linear_combination -h2

/-- Compatibility of the rational-function embedding into `κ(y₀)` with evaluation on `k[X]` along
the finite chart `𝔸¹_k ↪ ℙ¹_k`. -/
private lemma ratFunc_hom_poly_eq_eval (k : Type u) [Field k] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of (Polynomial k))) (y₀ : Z)
    (eChart : Spec (.of (Polynomial k)) ≅
      Spec (.of (TauCeti.holomorphyRing
        {P : TauCeti.Place k (RatFunc k) | (RatFunc.X : RatFunc k) ∈ P.integers})))
    (heChart : eChart =
      (Scheme.Spec.mapIso
        (twoChartModel.polynomialChartEquivRatFunc k).toRingEquiv.toCommRingCatIso.op).symm)
    (e : Spec (.of (Polynomial k)) ≅
      (twoChartModel.ιFinite (TauCeti.IsFunctionField.ratFunc k)
        (RatFunc.X_ne_zero (K := k))).opensRange.toScheme)
    (hcomp_eq : (g ≫ e.hom) ≫
      (twoChartModel.ιFinite (TauCeti.IsFunctionField.ratFunc k)
        (RatFunc.X_ne_zero (K := k))).opensRange.ι =
      g ≫ eChart.hom ≫
        twoChartModel.ιFinite (TauCeti.IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k)))
    (hgen_img : ((g ≫ e.hom) ≫
      (twoChartModel.ιFinite (TauCeti.IsFunctionField.ratFunc k)
        (RatFunc.X_ne_zero (K := k))).opensRange.ι) y₀ =
      genericPoint (twoChartModel (TauCeti.IsFunctionField.ratFunc k)
        (RatFunc.X_ne_zero (K := k))))
    (r : Polynomial k) :
    let letCbar := twoChartModel (TauCeti.IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
    let letιFin :=
      twoChartModel.ιFinite (TauCeti.IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
    let φ_FF : letCbar.functionField →+* Z.residueField y₀ :=
      (letCbar.residue (genericPoint letCbar) ≫ (letCbar.residueFieldCongr hgen_img.symm).hom ≫
        ((g ≫ e.hom) ≫ letιFin.opensRange.ι).residueFieldMap y₀).hom
    let eFF : letCbar.functionField ≃ₐ[k] RatFunc k :=
      twoChartModel.functionFieldEquiv RatFunc.transcendental_X
    φ_FF (eFF.symm (algebraMap (Polynomial k) (RatFunc k) r)) =
      ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ g.appTop ≫ Z.Γevaluation y₀) r := by
  intro letCbar letιFin φ_FF eFF
  let V : letCbar.Opens := letιFin ''ᵁ ⊤
  have hmemV : ((g ≫ e.hom) ≫ letιFin.opensRange.ι) y₀ ∈ V := by
    rw [hcomp_eq]; exact ⟨eChart.hom (g y₀), trivial, rfl⟩
  have hV_nonempty : Nonempty V := ⟨⟨((g ≫ e.hom) ≫ letιFin.opensRange.ι) y₀, hmemV⟩⟩
  let ePoly : Polynomial k ≃+* Γ(letCbar, V) :=
    (twoChartModel.polynomialChartEquivRatFunc k).toRingEquiv.trans
      (twoChartModel.finiteChartSectionsEquiv (TauCeti.IsFunctionField.ratFunc k)
        (RatFunc.X_ne_zero (K := k))).symm
  have h_eFF : eFF (letCbar.germToFunctionField V (ePoly r)) =
      algebraMap (Polynomial k) (RatFunc k) r := by
    rw [twoChartModel.functionFieldEquiv_germToFunctionField]
    simp only [ePoly, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, AlgEquiv.coe_toRingEquiv]
    exact twoChartModel.coe_polynomialChartEquivRatFunc_apply (k := k) r
  have h_lhs : φ_FF (eFF.symm (algebraMap (Polynomial k) (RatFunc k) r)) =
      φ_FF (letCbar.germToFunctionField V (ePoly r)) := by
    rw [← h_eFF, eFF.symm_apply_apply]
  rw [h_lhs]
  have h_eval : φ_FF (letCbar.germToFunctionField V (ePoly r)) =
      (letCbar.evaluation V (((g ≫ e.hom) ≫ letιFin.opensRange.ι) y₀) hmemV ≫
        ((g ≫ e.hom) ≫ letιFin.opensRange.ι).residueFieldMap y₀) (ePoly r) := by
    have hgerm_aux : ∀ {x₁ x₂ : letCbar} (hx : x₁ = x₂) (h1 : x₁ ∈ V) (h2 : x₂ ∈ V),
        letCbar.evaluation V x₁ h1 ≫ (letCbar.residueFieldCongr hx).hom =
          letCbar.evaluation V x₂ h2 := by
      rintro x _ rfl h1 h2; simp
    have hgerm : (letCbar.germToFunctionField V ≫ letCbar.residue (genericPoint letCbar)) ≫
        (letCbar.residueFieldCongr hgen_img.symm).hom =
        letCbar.evaluation V (((g ≫ e.hom) ≫ letιFin.opensRange.ι) y₀) hmemV := by
      have hmemG : genericPoint letCbar ∈ V := hgen_img ▸ hmemV
      have h1 : letCbar.germToFunctionField V ≫ letCbar.residue (genericPoint letCbar) =
          letCbar.evaluation V (genericPoint letCbar) hmemG :=
        letCbar.germ_residue (U := V) _ hmemG
      rw [h1]; exact hgerm_aux hgen_img.symm hmemG hmemV
    have hhom : letCbar.germToFunctionField V ≫ letCbar.residue (genericPoint letCbar) ≫
        (letCbar.residueFieldCongr hgen_img.symm).hom ≫
          ((g ≫ e.hom) ≫ letιFin.opensRange.ι).residueFieldMap y₀ =
        letCbar.evaluation V (((g ≫ e.hom) ≫ letιFin.opensRange.ι) y₀) hmemV ≫
          ((g ≫ e.hom) ≫ letιFin.opensRange.ι).residueFieldMap y₀ := by
      rw [← Category.assoc, ← Category.assoc, hgerm]
    exact ConcreteCategory.congr_hom hhom (ePoly r)
  rw [h_eval]
  have hleV : ⊤ ≤ ((g ≫ e.hom) ≫ letιFin.opensRange.ι) ⁻¹ᵁ V := by
    rw [hcomp_eq]; intro z _; exact ⟨eChart.hom (g z), trivial, rfl⟩
  have h_nat : letCbar.evaluation V (((g ≫ e.hom) ≫ letιFin.opensRange.ι) y₀) hmemV ≫
      ((g ≫ e.hom) ≫ letιFin.opensRange.ι).residueFieldMap y₀ =
      ((g ≫ e.hom) ≫ letιFin.opensRange.ι).appLE V ⊤ hleV ≫ Z.Γevaluation y₀ := by
    let φ := (g ≫ e.hom) ≫ letιFin.opensRange.ι
    have h1 := Scheme.evaluation_naturality φ y₀ hmemV
    have h2 : Z.presheaf.map (homOfLE hleV).op ≫ Z.Γevaluation y₀ =
        Z.evaluation (φ ⁻¹ᵁ V) y₀ hmemV := by
      simp only [Scheme.Γevaluation, Scheme.evaluation, ← Category.assoc]
      exact congrArg (· ≫ Z.residue y₀)
        (Z.presheaf.germ_res (homOfLE hleV) y₀ (show y₀ ∈ (⊤ : Z.Opens) from trivial))
    change letCbar.evaluation V (φ y₀) hmemV ≫ φ.residueFieldMap y₀ =
      (φ.app V ≫ Z.presheaf.map (homOfLE hleV).op) ≫ Z.Γevaluation y₀
    rw [h1, Category.assoc, h2]
  rw [h_nat]
  have happ : (((g ≫ e.hom) ≫ letιFin.opensRange.ι).appLE V ⊤ hleV) (ePoly r) =
      ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ g.appTop) r := by
    have hleV' : ⊤ ≤ (g ≫ eChart.hom ≫ letιFin) ⁻¹ᵁ V := fun z _ ↦ ⟨eChart.hom (g z), trivial, rfl⟩
    have hleFin : ⊤ ≤ letιFin ⁻¹ᵁ V := (Scheme.Hom.preimage_image_eq letιFin ⊤).ge
    have hleTop : ⊤ ≤ (g ≫ eChart.hom) ⁻¹ᵁ (⊤ : (Spec (.of _)).Opens) := fun _ _ ↦ trivial
    have hcomp_app : (g ≫ eChart.hom ≫ letιFin).appLE V ⊤ hleV' =
        letιFin.appLE V ⊤ hleFin ≫ (g ≫ eChart.hom).appLE ⊤ ⊤ hleTop :=
      (Scheme.Hom.appLE_comp_appLE (g ≫ eChart.hom) letιFin V ⊤ ⊤ hleFin hleTop).symm
    have hpre : ((g ≫ e.hom) ≫ letιFin.opensRange.ι).appLE V ⊤ hleV =
        (g ≫ eChart.hom ≫ letιFin).appLE V ⊤ hleV' := by congr 1
    have happTop_eq : (g ≫ eChart.hom).appLE ⊤ ⊤ hleTop = (g ≫ eChart.hom).appTop := by
      rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
      have hmap : Z.presheaf.map (homOfLE hleTop).op = 𝟙 Γ(Z, ⊤) :=
        Z.presheaf.map_id (op (⊤ : Z.Opens))
      exact (congrArg _ hmap).trans (Category.comp_id _)
    have h1 : ((g ≫ e.hom) ≫ letιFin.opensRange.ι).appLE V ⊤ hleV =
        ((letιFin.appIso ⊤).hom ≫ eChart.hom.appTop ≫ g.appTop) := by
      rw [hpre, hcomp_app, happTop_eq, Scheme.Hom.appIso_hom', Scheme.Hom.comp_appTop]
    rw [h1]
    change g.appTop (eChart.hom.appTop (((letιFin.appIso ⊤).hom) (ePoly r))) =
      g.appTop ((Scheme.ΓSpecIso (.of (Polynomial k))).inv r)
    congr 1
    have h2 : (letιFin.appIso ⊤).hom (ePoly r) =
        (Scheme.ΓSpecIso _).inv (twoChartModel.polynomialChartEquivRatFunc k r) := by
      have hdef := twoChartModel.finiteChartSectionsEquiv_apply
        (TauCeti.IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k)) (ePoly r)
      have hsym : twoChartModel.finiteChartSectionsEquiv (TauCeti.IsFunctionField.ratFunc k)
          (RatFunc.X_ne_zero (K := k)) (ePoly r) =
          twoChartModel.polynomialChartEquivRatFunc k r := RingEquiv.apply_symm_apply _ _
      rw [hsym] at hdef
      exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id _).symm.trans
        (congrArg (Scheme.ΓSpecIso _).inv hdef.symm)
    rw [h2]
    have hnat_eChart : (Scheme.ΓSpecIso _).inv ≫ eChart.hom.appTop =
        CommRingCat.ofHom (twoChartModel.polynomialChartEquivRatFunc k).symm.toRingHom ≫
          (Scheme.ΓSpecIso (.of (Polynomial k))).inv := by
      subst heChart
      exact (Scheme.ΓSpecIso_inv_naturality _).symm
    have h3 := ConcreteCategory.congr_hom hnat_eChart
      (twoChartModel.polynomialChartEquivRatFunc k r)
    have hcancel : (twoChartModel.polynomialChartEquivRatFunc k).symm.toRingEquiv.toRingHom
        (twoChartModel.polynomialChartEquivRatFunc k r) = r :=
      (twoChartModel.polynomialChartEquivRatFunc k).symm_apply_apply r
    simpa only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom, RingHom.coe_coe,
      hcancel] using h3
  exact congrArg (Z.Γevaluation y₀) happ

/-- Core non-tameness engine on `ℙ¹_k`: if `y₀ : Z` is a point of a scheme `Z` lying above the
generic point of `𝔸¹_k = Spec(k[X])` via `g : Z ⟶ Spec(k[X])`, such that the induced `k[X]`-map
extends to a ring hom `ArtinSchreierAlg p X →+* κ(y₀)`, then `¬ IsTameCurveCovering g`. -/
private theorem not_isTameCurveCovering_of_artinSchreier_hom (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of (Polynomial k)))
    (y₀ : Z) (hy₀ : g y₀ = ⟨⊥, Ideal.isPrime_bot⟩)
    (ψ : TauCeti.ArtinSchreierAlg p (Polynomial.X : Polynomial k) →+* Z.residueField y₀)
    (hψ : ∀ r : Polynomial k, ψ (algebraMap (Polynomial k) _ r) =
      ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ g.appTop ≫ Z.Γevaluation y₀) r) :
    ¬ IsTameCurveCovering g := by
  have : Fact (¬ p ∣ 1) := fact_not_dvd_one p
  let R := Polynomial k
  let A := TauCeti.ArtinSchreierAlg p (Polynomial.X : R)
  let F := TauCeti.ArtinSchreierMonomial.FunctionField k p 1
  let Ainf := (TauCeti.Place.infty k).integers
  have : IsDomain A := isDomain_artinSchreierAlg k p
  let Cbar : Scheme.{u} :=
    twoChartModel (TauCeti.IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
  let ιFin :=
    twoChartModel.ιFinite (TauCeti.IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
  let U : Cbar.Opens := ιFin.opensRange
  let eChart : Spec (.of R) ≅
      Spec (.of (TauCeti.holomorphyRing
        {P : TauCeti.Place k (RatFunc k) | (RatFunc.X : RatFunc k) ∈ P.integers})) :=
    (Scheme.Spec.mapIso
      (twoChartModel.polynomialChartEquivRatFunc k).toRingEquiv.toCommRingCatIso.op).symm
  let e : Spec (.of R) ≅ U.toScheme := eChart ≪≫ ιFin.isoOpensRange
  have hbd : HasEquicharRegularBoundary U :=
    hasEquicharRegularBoundary_of_over_field (k := k) U fun ξ _ ↦
      twoChartModel.isRegularLocalRing_stalk (ξ : Cbar)
  intro htame
  have hcodim := (isTameCurveCovering_iff g).mp htame Cbar U e hbd
  let ξinf : TauCeti.AlgebraicGeometry.CodimensionOnePoint Cbar :=
    (twoChartModel.equivPlace (hF := TauCeti.IsFunctionField.ratFunc k)
      (hx := RatFunc.X_ne_zero (K := k)) RatFunc.transcendental_X).symm (TauCeti.Place.infty k)
  have hξ_place : twoChartModel.equivPlace (hF := TauCeti.IsFunctionField.ratFunc k)
      (hx := RatFunc.X_ne_zero (K := k)) RatFunc.transcendental_X ξinf = TauCeti.Place.infty k :=
    Equiv.apply_symm_apply _ _
  have hξ_notMem : (ξinf : Cbar) ∉ U := by
    change (ξinf : Cbar) ∉ Set.range ιFin
    rw [twoChartModel.mem_range_ιFinite_iff RatFunc.transcendental_X ξinf, hξ_place]
    exact TauCeti.Place.X_notMem_integers_iff_eq_infty.mpr rfl
  have hcomp_eq : (g ≫ e.hom) ≫ U.ι = g ≫ eChart.hom ≫ ιFin := by
    simp only [e, Iso.trans_hom, Category.assoc]; rw [Scheme.Hom.isoOpensRange_hom_ι]
  have hgen_img : ((g ≫ e.hom) ≫ U.ι) y₀ = genericPoint Cbar := by
    rw [hcomp_eq]; change ιFin (eChart.hom (g y₀)) = genericPoint Cbar; rw [hy₀]
    have hbot : eChart.hom ⟨⊥, Ideal.isPrime_bot⟩ = ⟨⊥, Ideal.isPrime_bot⟩ := by
      apply PrimeSpectrum.ext; ext z
      change (twoChartModel.polynomialChartEquivRatFunc k).symm z ∈ (⊥ : Ideal R) ↔
        z ∈ (⊥ : Ideal _)
      simp
    rw [hbot]
    have hgen_img' : IsGenericPoint (ιFin ⟨⊥, Ideal.isPrime_bot⟩) (Set.univ : Set Cbar) := by
      rw [IsGenericPoint, Set.eq_univ_iff_forall]; intro x
      have hdense : Dense (Set.range ιFin) :=
        ιFin.isOpenEmbedding.isOpen_range.dense ⟨ιFin ⟨⊥, Ideal.isPrime_bot⟩, ⟨_, rfl⟩⟩
      have hsub : Set.range ιFin ⊆ closure {ιFin ⟨⊥, Ideal.isPrime_bot⟩} := by
        rintro _ ⟨q, rfl⟩
        let q₀ : Spec (.of (TauCeti.holomorphyRing
            {P : TauCeti.Place k (RatFunc k) | RatFunc.X ∈ P.integers})) := ⟨⊥, Ideal.isPrime_bot⟩
        have hq : q ∈ closure ({q₀} : Set _) :=
          (specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes q₀ q).mp bot_le))
        simpa only [Set.image_singleton] using
          image_closure_subset_closure_image ιFin.continuous ⟨q, hq, rfl⟩
      exact closure_minimal hsub isClosed_closure (hdense x)
    exact hgen_img'.eq (genericPoint_spec Cbar)
  have hspec : ((g ≫ e.hom) ≫ U.ι) y₀ ⤳ (ξinf : Cbar) := by
    rw [hgen_img]; exact genericPoint_specializes (ξinf : Cbar)
  rw [Scheme.Hom.isTamelyRamifiedInCodimOne_def] at hcodim
  have htame_stalk := hcodim ξinf hξ_notMem y₀ hspec
  have : IsDiscreteValuationRing (Cbar.presheaf.stalk (ξinf : Cbar)) :=
    inferInstance
  let eFF : Cbar.functionField ≃ₐ[k] RatFunc k :=
    twoChartModel.functionFieldEquiv RatFunc.transcendental_X
  have heStalk_mem : ∀ a : Cbar.presheaf.stalk (ξinf : Cbar),
      eFF (algebraMap (Cbar.presheaf.stalk (ξinf : Cbar)) Cbar.functionField a) ∈ Ainf := fun a ↦ by
    change eFF (algebraMap _ _ a) ∈ (TauCeti.Place.infty k).integers
    rw [← hξ_place, twoChartModel.mem_integers_equivPlace_iff RatFunc.transcendental_X ξinf]
    exact ⟨a, rfl⟩
  let eStalkHom : Cbar.presheaf.stalk (ξinf : Cbar) →+* Ainf :=
    (eFF.toRingHom.comp
      (algebraMap (Cbar.presheaf.stalk (ξinf : Cbar)) Cbar.functionField)).codRestrict
      Ainf.toSubring heStalk_mem
  have heStalk_bij : Function.Bijective eStalkHom := by
    refine ⟨fun a b hab ↦ IsFractionRing.injective (Cbar.presheaf.stalk (ξinf : Cbar))
        Cbar.functionField (eFF.injective (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨z, hz⟩
    change z ∈ (TauCeti.Place.infty k).integers at hz
    rw [← hξ_place, twoChartModel.mem_integers_equivPlace_iff RatFunc.transcendental_X ξinf] at hz
    obtain ⟨a, ha⟩ := hz
    exact ⟨a, Subtype.ext ha⟩
  let eStalk : Cbar.presheaf.stalk (ξinf : Cbar) ≃+* Ainf :=
    RingEquiv.ofBijective eStalkHom heStalk_bij
  let φ_res : Cbar.presheaf.stalk (ξinf : Cbar) →+* Z.residueField y₀ :=
    (Cbar.presheaf.stalkSpecializes hspec ≫ Cbar.residue _ ≫
      ((g ≫ e.hom) ≫ U.ι).residueFieldMap y₀).hom
  let φ_FF : Cbar.functionField →+* Z.residueField y₀ :=
    (Cbar.residue (genericPoint Cbar) ≫ (Cbar.residueFieldCongr hgen_img.symm).hom ≫
      ((g ≫ e.hom) ≫ U.ι).residueFieldMap y₀).hom
  have hφ_res_eq : ∀ a : Cbar.presheaf.stalk (ξinf : Cbar),
      φ_res a = φ_FF (algebraMap (Cbar.presheaf.stalk (ξinf : Cbar)) Cbar.functionField a) := by
    intro a
    have hsp_aux : ∀ {x₁ x₂ : Cbar} (hx : x₁ = x₂) (h1 : x₁ ⤳ (ξinf : Cbar))
        (h2 : x₂ ⤳ (ξinf : Cbar)),
        Cbar.presheaf.stalkSpecializes h2 ≫ Cbar.residue x₂ =
          Cbar.presheaf.stalkSpecializes h1 ≫ Cbar.residue x₁ ≫
            (Cbar.residueFieldCongr hx).hom := by rintro x _ rfl h1 h2; simp
    have hsp := hsp_aux hgen_img.symm (genericPoint_specializes (ξinf : Cbar)) hspec
    have hhom : Cbar.presheaf.stalkSpecializes hspec ≫ Cbar.residue _ ≫
        ((g ≫ e.hom) ≫ U.ι).residueFieldMap y₀ =
        Cbar.presheaf.stalkSpecializes (genericPoint_specializes (ξinf : Cbar)) ≫
          Cbar.residue (genericPoint Cbar) ≫ (Cbar.residueFieldCongr hgen_img.symm).hom ≫
          ((g ≫ e.hom) ≫ U.ι).residueFieldMap y₀ := by
      rw [← Category.assoc, hsp, Category.assoc, Category.assoc]
    exact ConcreteCategory.congr_hom hhom a
  let j_K : RatFunc k →+* Z.residueField y₀ := φ_FF.comp eFF.symm.toRingHom
  let : Algebra Ainf (Z.residueField y₀) := (j_K.comp Ainf.subtype).toAlgebra
  have htame_Ainf : TauCeti.Algebra.IsTamelyRamifiedWRT Ainf (Z.residueField y₀) := by
    let : Algebra (Cbar.presheaf.stalk (ξinf : Cbar)) (Z.residueField y₀) := φ_res.toAlgebra
    refine isTamelyRamifiedWRT_of_ringEquiv eStalk (RingEquiv.refl (Z.residueField y₀))
      (fun a ↦ ?_) htame_stalk
    change φ_res a = φ_FF (eFF.symm (eFF (algebraMap _ Cbar.functionField a)))
    rw [eFF.symm_apply_apply, hφ_res_eq]
  have hjK_poly : ∀ r : R, j_K (algebraMap R (RatFunc k) r) = ψ (algebraMap R A r) := fun r ↦ by
    rw [hψ r]
    exact ratFunc_hom_poly_eq_eval k g y₀ eChart rfl e hcomp_eq hgen_img r
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; intro a ha; by_contra ha_ne
    obtain ⟨r, hr_ne, c, hrc⟩ := exists_nonzero_mul_eq_algebraMap_of_isIntegral (R := R) ha_ne
    have hψr : ψ (algebraMap R A r) = 0 := by rw [← hrc, map_mul, ha, zero_mul]
    rw [← hjK_poly r] at hψr
    exact (map_ne_zero_iff _ (IsFractionRing.injective R (RatFunc k))).mpr hr_ne
      ((map_eq_zero_iff j_K j_K.injective).mp hψr)
  let : Algebra A F := (artinSchreierAlgToFunctionField k p).toRingHom.toAlgebra
  have : IsFractionRing A F := isFractionRing_artinSchreierAlg k p
  let j_F : F →+* Z.residueField y₀ := IsFractionRing.lift hψ_inj
  have hjF_comp : j_F.comp (algebraMap (RatFunc k) F) = j_K := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun r ↦ ?_)
    have hcomm : algebraMap (RatFunc k) F (algebraMap R (RatFunc k) r) =
        algebraMap A F (algebraMap R A r) := ((artinSchreierAlgToFunctionField k p).commutes r).symm
    change j_F (algebraMap (RatFunc k) F (algebraMap R (RatFunc k) r)) =
      j_K (algebraMap R (RatFunc k) r)
    rw [hcomm, IsFractionRing.lift_algebraMap, hjK_poly r]
  let : Algebra F (Z.residueField y₀) := j_F.toAlgebra
  have : IsScalarTower Ainf F (Z.residueField y₀) := .of_algebraMap_eq fun a ↦ by
    change j_K (a : RatFunc k) = j_F (algebraMap (RatFunc k) F (a : RatFunc k))
    exact (RingHom.congr_fun hjF_comp (a : RatFunc k)).symm
  exact not_isTamelyRamifiedWRT_infty_artinSchreier k p (htame_Ainf.tower_bot (RatFunc k))

/-- **Wild Artin–Schreier Curve Non-Tameness**: over any field `k` of prime characteristic `p`,
the Artin–Schreier cover `artinSchreierAffineLineCover k p` is NOT a curve-tested tame covering
(`¬ IsTameCurveCovering`). -/
theorem not_isTameCurveCovering_artinSchreierAffineLineCover (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    ¬ IsTameCurveCovering (artinSchreierAffineLineCover k p) := by
  let R := Polynomial k
  let A := TauCeti.ArtinSchreierAlg p (Polynomial.X : R)
  let f := artinSchreierAffineLineCover k p
  have : IsDomain A := isDomain_artinSchreierAlg k p
  let y₀ : Spec (.of A) := ⟨⊥, Ideal.isPrime_bot⟩
  have hf_y₀ : f y₀ = ⟨⊥, Ideal.isPrime_bot⟩ := by
    apply PrimeSpectrum.ext
    ext r
    change algebraMap R A r ∈ (⊥ : Ideal A) ↔ r ∈ (⊥ : Ideal R)
    simp only [Ideal.mem_bot]
    have hinj : Function.Injective (algebraMap R A) := by
      refine AdjoinRoot.of.injective_of_monic_of_degree_pos
        (Polynomial.monic_artinSchreierPoly p (Polynomial.X : R)) ?_
      rw [Polynomial.degree_artinSchreierPoly]
      exact_mod_cast (Fact.out : p.Prime).pos
    exact map_eq_zero_iff (algebraMap R A) hinj
  let ψ : A →+* (Spec (.of A)).residueField y₀ :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ (Spec (.of A)).Γevaluation y₀).hom
  have hψ : ∀ r : R, ψ (algebraMap R A r) =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ (Spec (.of A)).Γevaluation y₀) r := fun r ↦ by
    have hnat : CommRingCat.ofHom (algebraMap R A) ≫ (Scheme.ΓSpecIso (.of A)).inv =
        (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop :=
      Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))
    exact ConcreteCategory.congr_hom (congrArg (· ≫ (Spec (.of A)).Γevaluation y₀) hnat) r
  exact not_isTameCurveCovering_of_artinSchreier_hom k p f y₀ hf_y₀ ψ hψ

/-- **Wild Artin–Schreier Finite Étale Non-Tameness**: `artinSchreierAffineLineCover k p` is NOT a
curve-tested tame finite étale covering (`¬ IsTameFiniteEtaleCover`). -/
theorem not_isTameFiniteEtaleCover_artinSchreierAffineLineCover (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    ¬ IsTameFiniteEtaleCover (artinSchreierAffineLineCover k p) := by
  intro hf
  have hcurve := hf.isTameCurveCovering_pullback (𝟙 (Spec (.of (Polynomial k))))
  let ePb : Spec (.of (TauCeti.ArtinSchreierAlg p (Polynomial.X : Polynomial k))) ≅
      Limits.pullback (artinSchreierAffineLineCover k p) (𝟙 (Spec (.of (Polynomial k)))) :=
    (asIso (Limits.pullback.fst (artinSchreierAffineLineCover k p) (𝟙 _))).symm
  have hfac : ePb.hom ≫ Limits.pullback.snd (artinSchreierAffineLineCover k p) (𝟙 _) =
      artinSchreierAffineLineCover k p := by
    have h1 : Limits.pullback.fst (artinSchreierAffineLineCover k p) (𝟙 _) ≫
        artinSchreierAffineLineCover k p =
        Limits.pullback.snd (artinSchreierAffineLineCover k p) (𝟙 _) :=
      (Limits.pullback.condition (f := artinSchreierAffineLineCover k p) (g := 𝟙 _)).trans
        (Category.comp_id _)
    rw [← h1]; simp [ePb]
  have hcurve' : IsTameCurveCovering
      (ePb.hom ≫ Limits.pullback.snd (artinSchreierAffineLineCover k p) (𝟙 _)) :=
    (isTameCurveCovering_comp_iso_iff ePb _).mpr hcurve
  rw [hfac] at hcurve'
  exact not_isTameCurveCovering_artinSchreierAffineLineCover k p hcurve'

end ArtinSchreierWildness

/-! ### 3. Projective Artin–Schreier Model and Smooth-Proper Graph Factorization -/

section ProjectiveModel

/-- Nonzeroness of the coordinate `genX` in `TauCeti.ArtinSchreierMonomial.FunctionField k p 1`. -/
theorem genX_ne_zero (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    have : Fact (¬ p ∣ 1) := ⟨(Fact.out : p.Prime).not_dvd_one⟩
    TauCeti.ArtinSchreierMonomial.genX k p 1 ≠ 0 := by
  have : Fact (¬ p ∣ 1) := fact_not_dvd_one p
  rw [TauCeti.ArtinSchreierMonomial.genX_def]
  exact (map_ne_zero_iff _ (algebraMap (RatFunc k) _).injective).mpr (RatFunc.X_ne_zero (K := k))

/-- The projective Artin–Schreier curve morphism `Xbar ⟶ ℙ¹_k` on two-chart models corresponding
to `y^p - y = x` over a field `k` of prime characteristic `p`. -/
noncomputable def artinSchreierProjectiveCover (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    have : Fact (¬ p ∣ 1) := ⟨(Fact.out : p.Prime).not_dvd_one⟩
    twoChartModel (TauCeti.ArtinSchreierMonomial.isFunctionField k p 1) (genX_ne_zero k p) ⟶
      twoChartModel (TauCeti.IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k)) :=
  have : Fact (¬ p ∣ 1) := ⟨(Fact.out : p.Prime).not_dvd_one⟩
  twoChartModel.map (TauCeti.IsFunctionField.ratFunc k)
    (TauCeti.ArtinSchreierMonomial.isFunctionField k p 1)
    (RatFunc.X_ne_zero (K := k)) (genX_ne_zero k p)
    (TauCeti.ArtinSchreierMonomial.genX_def k p 1).symm

/-- `artinSchreierProjectiveCover k p` is a finite morphism of projective curves. -/
theorem isFinite_artinSchreierProjectiveCover (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    IsFinite (artinSchreierProjectiveCover k p) := by
  have : Fact (¬ p ∣ 1) := fact_not_dvd_one p
  exact twoChartModel.isFinite_map (TauCeti.IsFunctionField.ratFunc k)
    (TauCeti.ArtinSchreierMonomial.isFunctionField k p 1)
    (RatFunc.X_ne_zero (K := k)) (genX_ne_zero k p)
    (TauCeti.ArtinSchreierMonomial.genX_def k p 1).symm RatFunc.transcendental_X

/-- `artinSchreierProjectiveCover k p` is a proper morphism of projective curves. -/
theorem isProper_artinSchreierProjectiveCover (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    IsProper (artinSchreierProjectiveCover k p) := by
  have : IsFinite (artinSchreierProjectiveCover k p) := isFinite_artinSchreierProjectiveCover k p
  infer_instance

/-- **Graph Factorization through a Proper Projection**: over any field `k` of prime characteristic
`p`, `artinSchreierProjectiveCover k p : Xbar ⟶ Ybar` factors as a closed immersion `i : Xbar ⟶ P`
followed by a proper morphism `pr : P ⟶ Ybar` (namely `P = Ybar ×_{Spec k} Xbar`), which is
moreover smooth of relative dimension `1` whenever `k` is perfect. -/
theorem artinSchreierProjectiveCover_graphFactorization (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    have : Fact (¬ p ∣ 1) := ⟨(Fact.out : p.Prime).not_dvd_one⟩
    let Xbar :=
      twoChartModel (TauCeti.ArtinSchreierMonomial.isFunctionField k p 1) (genX_ne_zero k p)
    let Ybar :=
      twoChartModel (TauCeti.IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
    ∃ (P : Scheme.{u}) (i : Xbar ⟶ P) (pr : P ⟶ Ybar),
      i ≫ pr = artinSchreierProjectiveCover k p ∧
        IsClosedImmersion i ∧ IsProper pr ∧
          (PerfectField k → SmoothOfRelativeDimension 1 pr) := by
  have : Fact (¬ p ∣ 1) := fact_not_dvd_one p
  let Xbar :=
    twoChartModel (TauCeti.ArtinSchreierMonomial.isFunctionField k p 1) (genX_ne_zero k p)
  let Ybar :=
    twoChartModel (TauCeti.IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
  let f : Xbar ⟶ Ybar := artinSchreierProjectiveCover k p
  have hxtX : Transcendental k (TauCeti.ArtinSchreierMonomial.genX k p 1) := by
    rw [TauCeti.ArtinSchreierMonomial.genX_def]
    exact (transcendental_algebraMap_iff
      (algebraMap (RatFunc k) (TauCeti.ArtinSchreierMonomial.FunctionField k p 1)).injective).mpr
      RatFunc.transcendental_X
  have : IsProper (Xbar ↘ Spec (.of k)) := twoChartModel.isProper
  have : IsProper (Ybar ↘ Spec (.of k)) := twoChartModel.isProper
  have : IsSeparated (Ybar ↘ Spec (.of k)) := inferInstance
  have hf_over : f ≫ (Ybar ↘ Spec (.of k)) = Xbar ↘ Spec (.of k) :=
    (Scheme.Hom.isOver_iff (Spec (.of k))).mp (by
      dsimp only [f, artinSchreierProjectiveCover]; infer_instance)
  let P : Scheme.{u} := Limits.pullback (Ybar ↘ Spec (.of k)) (Xbar ↘ Spec (.of k))
  let i : Xbar ⟶ P := Limits.pullback.lift f (𝟙 Xbar) (by rw [Category.id_comp]; exact hf_over)
  let pr : P ⟶ Ybar := Limits.pullback.fst (Ybar ↘ Spec (.of k)) (Xbar ↘ Spec (.of k))
  have hfac : i ≫ pr = f := Limits.pullback.lift_fst _ _ _
  have hclosed : IsClosedImmersion i := by
    have hcomp : IsClosedImmersion (i ≫ Limits.pullback.snd (Ybar ↘ Spec (.of k))
        (Xbar ↘ Spec (.of k))) := by
      rw [Limits.pullback.lift_snd]
      infer_instance
    exact IsClosedImmersion.of_comp i (Limits.pullback.snd (Ybar ↘ Spec (.of k))
      (Xbar ↘ Spec (.of k)))
  refine ⟨P, i, pr, hfac, hclosed, inferInstance, fun _ ↦ ?_⟩
  have : SmoothOfRelativeDimension 1 (Xbar ↘ Spec (.of k)) :=
    twoChartModel.smoothOfRelativeDimension_one_of_perfectField hxtX
  infer_instance

end ProjectiveModel

/-! ### 4. Wild Local System with Finite Monodromy That Is Not Tame -/

section WildLocalSystem

private theorem fromSpecResidueField_appTop_comp_ΓSpecIso_hom {Z : Scheme.{u}} (z : Z) :
    (Z.fromSpecResidueField z).appTop ≫ (Scheme.ΓSpecIso (Z.residueField z)).hom =
      Z.Γevaluation z := by
  have h1 : (Z.fromSpecResidueField z).appTop =
      Z.presheaf.germ ⊤ z trivial ≫ Z.residue z ≫ (Scheme.ΓSpecIso (Z.residueField z)).inv := by
    rw [Scheme.fromSpecResidueField, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
    have hmap_id : (Spec (Z.presheaf.stalk z)).presheaf.map (homOfLE le_top).op = 𝟙 _ :=
      (Spec (Z.presheaf.stalk z)).presheaf.map_id (op ⊤)
    rw [Category.assoc, Category.assoc]
    congr 1
    rw [hmap_id, Category.id_comp, ← Scheme.ΓSpecIso_inv_naturality]
  rw [h1, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Z.germ_residue (U := ⊤) z trivial

private theorem hasFiniteMonodromy_artinSchreier_yoneda (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let X := Spec (.of (Polynomial k))
    let f := artinSchreierAffineLineCover k p
    have : Etale f := (isFinite_etale_surjective_artinSchreierAffineLineCover k p).2.1
    HasFiniteMonodromy (X.smallEtaleTopology.yoneda.obj (Scheme.Etale.mk f)) := by
  let R := Polynomial k
  let A := TauCeti.ArtinSchreierAlg p (Polynomial.X : R)
  let X := Spec (.of R)
  let Y := Spec (.of A)
  let f := artinSchreierAffineLineCover k p
  have hfin : IsFinite f := (isFinite_etale_surjective_artinSchreierAffineLineCover k p).1
  have het : Etale f := (isFinite_etale_surjective_artinSchreierAffineLineCover k p).2.1
  have hsurj : Surjective f := (isFinite_etale_surjective_artinSchreierAffineLineCover k p).2.2
  let U : X.Etale := Scheme.Etale.mk f
  rw [hasFiniteMonodromy_iff]
  refine ⟨Y, f, hfin, het, hsurj, ?_⟩
  let ϑ : A := TauCeti.artinSchreierRoot p (Polynomial.X : R)
  let p₁Ring : A →+* (ULift.{u} (ZMod p) → A) :=
    RingHom.pi fun c ↦ (TauCeti.artinSchreierAlgAut p (Polynomial.X : R) c.down).toRingHom
  let p₂Ring : A →+* (ULift.{u} (ZMod p) → A) := Pi.constRingHom (ULift.{u} (ZMod p)) A
  have hsqRing : p₁Ring.comp (algebraMap R A) = p₂Ring.comp (algebraMap R A) := by
    refine RingHom.ext fun r ↦ funext fun c ↦ ?_
    exact (TauCeti.artinSchreierAlgAut p (Polynomial.X : R) c.down).commutes r
  let q₁ : Spec (.of (ULift.{u} (ZMod p) → A)) ⟶ Y := Spec.map (CommRingCat.ofHom p₁Ring)
  let q₂ : Spec (.of (ULift.{u} (ZMod p) → A)) ⟶ Y := Spec.map (CommRingCat.ofHom p₂Ring)
  let eTr : TauCeti.ArtinSchreierAlg p (algebraMap R A Polynomial.X) ≃ₐ[A]
      TauCeti.ArtinSchreierAlg p (0 : A) :=
    (TauCeti.artinSchreierTranslateAlgEquiv p (a := (0 : A)) (b := algebraMap R A Polynomial.X)
      (r := ϑ) (by rw [sub_zero, TauCeti.artinSchreierRoot_pow_sub_self]))
  let eUlift : (ZMod p → A) ≃ₐ[A] (ULift.{u} (ZMod p) → A) :=
    AlgEquiv.piCongrLeft' A (fun _ ↦ A) Equiv.ulift.symm
  let eSplit : TauCeti.ArtinSchreierAlg p (algebraMap R A Polynomial.X) ≃ₐ[A]
      (ULift.{u} (ZMod p) → A) :=
    eTr.trans ((TauCeti.artinSchreierZeroAlgEquiv p).trans eUlift)
  let ϑA := TauCeti.artinSchreierRoot p (algebraMap R A Polynomial.X)
  have heSplit_root : ∀ c : ULift.{u} (ZMod p),
      eSplit ϑA c = ϑ + ZMod.cast c.down := fun c ↦ by
    simp only [eSplit, ϑA, AlgEquiv.trans_apply, eTr,
      TauCeti.artinSchreierTranslateAlgEquiv_apply_root, map_add, AlgEquiv.commutes]
    change (TauCeti.artinSchreierZeroAlgEquiv p (TauCeti.artinSchreierRoot p (0 : A)) c.down) +
      ϑ = ϑ + ZMod.cast c.down
    rw [TauCeti.artinSchreierZeroAlgEquiv_apply_root, add_comm]
  have hpo : IsPushout (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom p₁Ring) (CommRingCat.ofHom p₂Ring) := by
    refine IsPushout.of_isColimit (PushoutCocone.isColimitAux'
      (PushoutCocone.mk (CommRingCat.ofHom p₁Ring) (CommRingCat.ofHom p₂Ring)
        (CommRingCat.hom_ext hsqRing)) fun s ↦ ?_)
    let g₁ : A →+* s.pt := s.inl.hom
    let g₂ : A →+* s.pt := s.inr.hom
    have hcond : ∀ r : R, g₁ (algebraMap R A r) = g₂ (algebraMap R A r) := fun r ↦
      ConcreteCategory.congr_hom s.condition r
    let : Algebra A s.pt := g₂.toAlgebra
    have hroot : g₁ ϑ ^ p - g₁ ϑ = g₂ (algebraMap R A Polynomial.X) := by
      rw [← map_pow, ← map_sub, TauCeti.artinSchreierRoot_pow_sub_self, hcond]
    let liftA : TauCeti.ArtinSchreierAlg p (algebraMap R A Polynomial.X) →ₐ[A] s.pt :=
      AdjoinRoot.liftAlgHom (Polynomial.artinSchreierPoly p (algebraMap R A Polynomial.X))
        (Algebra.ofId A s.pt) (g₁ ϑ) (by
          change Polynomial.aeval (g₁ ϑ)
            (Polynomial.artinSchreierPoly p (algebraMap R A Polynomial.X)) = 0
          rw [Polynomial.aeval_artinSchreierPoly]
          exact sub_eq_zero.mpr hroot)
    let descAlg : (ULift.{u} (ZMod p) → A) →ₐ[A] s.pt := liftA.comp eSplit.symm.toAlgHom
    have hcomp_inr : CommRingCat.ofHom p₂Ring ≫ CommRingCat.ofHom descAlg.toRingHom = s.inr := by
      apply CommRingCat.hom_ext
      refine RingHom.ext fun a ↦ descAlg.commutes a
    have hcomp_inl : CommRingCat.ofHom p₁Ring ≫ CommRingCat.ofHom descAlg.toRingHom = s.inl := by
      apply CommRingCat.hom_ext
      let : Algebra R s.pt := (g₂.comp (algebraMap R A)).toAlgebra
      let lhsR : A →ₐ[R] s.pt :=
        { (descAlg.toRingHom.comp p₁Ring) with
          commutes' := fun r ↦ by
            change descAlg (p₁Ring (algebraMap R A r)) = g₂ (algebraMap R A r)
            have h1 : p₁Ring (algebraMap R A r) = p₂Ring (algebraMap R A r) :=
              RingHom.congr_fun hsqRing r
            rw [h1]; exact descAlg.commutes (algebraMap R A r) }
      let rhsR : A →ₐ[R] s.pt := { g₁ with commutes' := hcond }
      have hEqR : lhsR = rhsR := by
        refine AdjoinRoot.algHom_ext ?_
        rw [← TauCeti.artinSchreierRoot_def p (Polynomial.X : R)]
        change descAlg (p₁Ring ϑ) = g₁ ϑ
        have hp1_eq : p₁Ring ϑ = eSplit ϑA := by
          funext c
          rw [heSplit_root c]
          exact TauCeti.artinSchreierAlgAut_root p (Polynomial.X : R) c.down
        rw [hp1_eq]
        change liftA (eSplit.symm (eSplit ϑA)) = g₁ ϑ
        rw [eSplit.symm_apply_apply, show ϑA = AdjoinRoot.root _ from
          TauCeti.artinSchreierRoot_def p (algebraMap R A Polynomial.X)]
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
      exact congrArg AlgHom.toRingHom hEqR
    refine ⟨CommRingCat.ofHom descAlg.toRingHom, hcomp_inl, hcomp_inr, fun {m} hm₁ hm₂ ↦ ?_⟩
    apply CommRingCat.hom_ext
    let mAlg : (ULift.{u} (ZMod p) → A) →ₐ[A] s.pt :=
      { m.hom with commutes' := fun a ↦ ConcreteCategory.congr_hom hm₂ a }
    have hEqA : mAlg.comp eSplit.toAlgHom = liftA := by
      refine AdjoinRoot.algHom_ext ?_
      rw [← TauCeti.artinSchreierRoot_def p (algebraMap R A Polynomial.X)]
      change m.hom (eSplit ϑA) = liftA ϑA
      have hlift_root : liftA ϑA = g₁ ϑ := by
        rw [show ϑA = AdjoinRoot.root _ from
          TauCeti.artinSchreierRoot_def p (algebraMap R A Polynomial.X)]
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
      have hp1_eq : eSplit ϑA = p₁Ring ϑ := by
        funext c
        rw [heSplit_root c]
        exact (TauCeti.artinSchreierAlgAut_root p (Polynomial.X : R) c.down).symm
      rw [hp1_eq, hlift_root]
      exact ConcreteCategory.congr_hom hm₁ ϑ
    have hEqAlg : mAlg = descAlg := by
      ext v
      have h1 := AlgHom.congr_fun hEqA (eSplit.symm v)
      simpa [descAlg] using h1
    exact congrArg AlgHom.toRingHom hEqAlg
  have hpb : IsPullback q₁ q₂ f f := Scheme.Spec.map_isPullback hpo.op.flip
  have : Etale q₂ := etale_specMap_piConst
  let W : Y.Etale := Scheme.Etale.mk q₂
  have hisoEt : f.smallEtaleBaseChange.obj U ≅ W := by
    have hOver : (Scheme.Etale.forget Y).obj (f.smallEtaleBaseChange.obj U) ≅
        (Scheme.Etale.forget Y).obj W :=
      (f.smallEtaleBaseChangeCompForgetIso.app U) ≪≫
        CategoryTheory.Over.isoMk hpb.isoPullback.symm (by
          change hpb.isoPullback.inv ≫ q₂ = Limits.pullback.snd f f
          exact hpb.isoPullback_inv_snd)
    exact (Scheme.Etale.forgetFullyFaithful Y).preimageIso hOver
  exact Sheaf.isConstant_of_iso Y.smallEtaleTopology
    (smallEtalePullbackYonedaIso f U ≪≫
      Y.smallEtaleTopology.yoneda.mapIso hisoEt ≪≫ yonedaSpecPiIsoConstantSheaf)

private theorem nonempty_of_artinSchreier_const_pullback (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (hΩ : Spec (.of Ω) ⟶ Spec (.of (Polynomial k))) (M : Type u)
    (het : Etale (artinSchreierAffineLineCover k p))
    (eΩ : (Spec (.of Ω)).smallEtaleTopology.yoneda.obj
            (hΩ.smallEtaleBaseChange.obj (Scheme.Etale.mk (artinSchreierAffineLineCover k p))) ≅
          (constantSheaf (Spec (.of Ω)).smallEtaleTopology (Type u)).obj M) :
    Nonempty M := by
  let R := Polynomial k
  let A := TauCeti.ArtinSchreierAlg p (Polynomial.X : R)
  let X := Spec (.of R)
  let f := artinSchreierAffineLineCover k p
  let U : X.Etale := Scheme.Etale.mk f
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  let eM_pe : M ≅ PEmpty.{u + 1} := (Equiv.equivOfIsEmpty M PEmpty.{u + 1}).toIso
  let q0 : Spec (.of (PEmpty.{u + 1} → Ω)) ⟶ Spec (.of Ω) :=
    Spec.map (CommRingCat.ofHom (Pi.constRingHom PEmpty.{u + 1} Ω))
  have : Etale q0 := etale_specMap_piConst
  let W0 : (Spec (.of Ω)).Etale := Scheme.Etale.mk q0
  let eΩ0 : (Spec (.of Ω)).smallEtaleTopology.yoneda.obj (hΩ.smallEtaleBaseChange.obj U) ≅
      (Spec (.of Ω)).smallEtaleTopology.yoneda.obj W0 :=
    eΩ ≪≫ (constantSheaf (Spec (.of Ω)).smallEtaleTopology (Type u)).mapIso eM_pe ≪≫
      yonedaSpecPiIsoConstantSheaf.symm
  let TΩ : (Spec (.of Ω)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of Ω)))
  let rΩ : R →+* Ω :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ hΩ.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom
  let : Algebra R Ω := rΩ.toAlgebra
  let polyΩ : Polynomial Ω := Polynomial.X ^ p - Polynomial.X - Polynomial.C (rΩ Polynomial.X)
  have hdeg_pos : 0 < polyΩ.degree := by
    have h1 : polyΩ = Polynomial.artinSchreierPoly p (rΩ Polynomial.X) :=
      (Polynomial.artinSchreierPoly_def p (rΩ Polynomial.X)).symm
    rw [h1, Polynomial.degree_artinSchreierPoly]
    exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root polyΩ (ne_of_gt hdeg_pos)
  have hα_eval : Polynomial.eval₂ (Algebra.ofId R Ω) α
      (Polynomial.artinSchreierPoly p (Polynomial.X : R)) = 0 := by
    change Polynomial.aeval α (Polynomial.artinSchreierPoly p (Polynomial.X : R)) = 0
    rw [Polynomial.aeval_artinSchreierPoly]
    change α ^ p - α - rΩ Polynomial.X = 0
    simpa [polyΩ, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using hα
  let ψΩ : A →+* Ω :=
    (AdjoinRoot.liftAlgHom (Polynomial.artinSchreierPoly p (Polynomial.X : R))
      (Algebra.ofId R Ω) α hα_eval).toRingHom
  have hψΩ_comp : Spec.map (CommRingCat.ofHom ψΩ) ≫ f = hΩ := by
    have htop : (Spec.map (CommRingCat.ofHom ψΩ) ≫ f).appTop = hΩ.appTop := by
      rw [Scheme.Hom.comp_appTop, ← cancel_epi (Scheme.ΓSpecIso (.of R)).inv,
        ← cancel_mono (Scheme.ΓSpecIso (.of Ω)).hom]
      have h1 : (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫
          (Spec.map (CommRingCat.ofHom ψΩ)).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom =
          CommRingCat.ofHom (ψΩ.comp (algebraMap R A)) := by
        dsimp only [f, artinSchreierAffineLineCover]
        rw [← Category.assoc (f := (Scheme.ΓSpecIso (.of R)).inv),
          ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
          ← Category.assoc (f := (Scheme.ΓSpecIso (.of A)).inv),
          ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl
      rw [Category.assoc, Category.assoc, h1]
      apply CommRingCat.hom_ext
      refine RingHom.ext fun r ↦ ?_
      exact (AdjoinRoot.liftAlgHom (Polynomial.artinSchreierPoly p (Polynomial.X : R))
        (Algebra.ofId R Ω) α hα_eval).commutes r
    exact (ΓSpec.adjunction.homEquiv (Spec (.of Ω)) (op (.of R))).symm.injective <|
      Opposite.unop_injective (by
        change (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom ψΩ) ≫ f).appTop =
          (Scheme.ΓSpecIso (.of R)).inv ≫ hΩ.appTop
        rw [htop])
  let hPbΩ : Spec (.of Ω) ⟶ Limits.pullback f hΩ :=
    Limits.pullback.lift (Spec.map (CommRingCat.ofHom ψΩ)) (𝟙 (Spec (.of Ω)))
      (by rw [Category.id_comp]; exact hψΩ_comp)
  let sΩ_pb : (Scheme.Etale.forget (Spec (.of Ω))).obj TΩ ⟶
      CategoryTheory.Over.mk (Limits.pullback.snd f hΩ) :=
    CategoryTheory.Over.homMk hPbΩ (by
      change hPbΩ ≫ Limits.pullback.snd f hΩ = 𝟙 _
      exact Limits.pullback.lift_snd _ _ _)
  let sΩ_over : (Scheme.Etale.forget (Spec (.of Ω))).obj TΩ ⟶
      (Scheme.Etale.forget (Spec (.of Ω))).obj (hΩ.smallEtaleBaseChange.obj U) :=
    sΩ_pb ≫ (hΩ.smallEtaleBaseChangeCompForgetIso.app U).inv
  let sΩ_hom : TΩ ⟶ hΩ.smallEtaleBaseChange.obj U :=
    (Scheme.Etale.forgetFullyFaithful (Spec (.of Ω))).preimage sΩ_over
  let sΩ_sec := ((Spec (.of Ω)).smallEtaleTopology.yonedaEquiv
    ((Spec (.of Ω)).smallEtaleTopology.yoneda.map sΩ_hom))
  let s0_sec := eΩ0.hom.hom.app (op TΩ) sΩ_sec
  let s0_hom : TΩ ⟶ W0 :=
    ((Spec (.of Ω)).smallEtaleTopology.yonedaEquiv.symm s0_sec).hom.app (op TΩ) (𝟙 TΩ)
  let s0_left : Spec (.of Ω) ⟶ Spec (.of (PEmpty.{u + 1} → Ω)) :=
    ((Scheme.Etale.forget (Spec (.of Ω))).map s0_hom).left
  have hEmptySpec : IsEmpty (Spec (.of (PEmpty.{u + 1} → Ω))) :=
    ⟨fun x ↦ x.isPrime.ne_top (Subsingleton.elim _ _)⟩
  exact hEmptySpec.elim (s0_left ⟨⊥, Ideal.isPrime_bot⟩)

private theorem exists_section_of_yoneda_baseChange_iso_constantSheaf
    {Y X S : Scheme.{u}} (f : Y ⟶ X) [Etale f] (h : S ⟶ X) (M : Type u) (m₀ : M)
    (eS : S.smallEtaleTopology.yoneda.obj (h.smallEtaleBaseChange.obj (Scheme.Etale.mk f)) ≅
      (constantSheaf S.smallEtaleTopology (Type u)).obj M) :
    ∃ s : S ⟶ Y, s ≫ f = h := by
  let U : X.Etale := Scheme.Etale.mk f
  let TS : S.Etale := Scheme.Etale.mk (𝟙 S)
  have hTS : IsTerminal TS :=
    IsTerminal.isTerminalOfObj (Scheme.Etale.forget S) _ CategoryTheory.Over.mkIdTerminal
  let secS : (S.smallEtaleTopology.yoneda.obj (h.smallEtaleBaseChange.obj U)).obj.obj (op TS) :=
    ((constantSheafAdj S.smallEtaleTopology (Type u) hTS).homEquiv M _ eS.inv) m₀
  let sS_hom : TS ⟶ h.smallEtaleBaseChange.obj U :=
    (S.smallEtaleTopology.yonedaEquiv.symm secS).hom.app (op TS) (𝟙 TS)
  let sS_over : (Scheme.Etale.forget S).obj TS ⟶
      CategoryTheory.Over.mk (Limits.pullback.snd f h) :=
    (Scheme.Etale.forget S).map sS_hom ≫ (h.smallEtaleBaseChangeCompForgetIso.app U).hom
  let t : S ⟶ Limits.pullback f h := sS_over.left
  have h1 : t ≫ Limits.pullback.snd f h = 𝟙 S := CategoryTheory.Over.w sS_over
  refine ⟨t ≫ Limits.pullback.fst f h, ?_⟩
  rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, h1, Category.id_comp]

private theorem artinSchreier_hom_of_const_pullback_residueField (k : Type u) [Field k]
    (p : ℕ) {Z : Scheme.{u}} (g : Z ⟶ Spec (.of (Polynomial k)))
    (z : Z) (M : Type u) (m₀ : M)
    (het : Etale (artinSchreierAffineLineCover k p))
    (eK : (Spec (Z.residueField z)).smallEtaleTopology.yoneda.obj
            ((Z.fromSpecResidueField z ≫ g).smallEtaleBaseChange.obj
              (Scheme.Etale.mk (artinSchreierAffineLineCover k p))) ≅
          (constantSheaf (Spec (Z.residueField z)).smallEtaleTopology (Type u)).obj M) :
    ∃ ψ : TauCeti.ArtinSchreierAlg p (Polynomial.X : Polynomial k) →+* Z.residueField z,
      ∀ r : Polynomial k, ψ (algebraMap (Polynomial k) _ r) =
        ((Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ g.appTop ≫ Z.Γevaluation z) r := by
  let R := Polynomial k
  let A := TauCeti.ArtinSchreierAlg p (Polynomial.X : R)
  let f := artinSchreierAffineLineCover k p
  let K := Z.residueField z
  let iz : Spec K ⟶ Z := Z.fromSpecResidueField z
  obtain ⟨sK_toY, hsK_comm⟩ := exists_section_of_yoneda_baseChange_iso_constantSheaf
    f (iz ≫ g) M m₀ eK
  let ψK : A →+* K :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ sK_toY.appTop ≫ (Scheme.ΓSpecIso K).hom).hom
  refine ⟨ψK, fun r ↦ ?_⟩
  have htop : f.appTop ≫ sK_toY.appTop = g.appTop ≫ iz.appTop := by
    have h1 := congrArg Scheme.Hom.appTop hsK_comm
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h1
    exact h1
  have hf_nat : CommRingCat.ofHom (algebraMap R A) ≫ (Scheme.ΓSpecIso (.of A)).inv =
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop :=
    Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))
  have hiz : iz.appTop ≫ (Scheme.ΓSpecIso K).hom = Z.Γevaluation z :=
    fromSpecResidueField_appTop_comp_ΓSpecIso_hom z
  have h1 : CommRingCat.ofHom (algebraMap R A) ≫
      ((Scheme.ΓSpecIso (.of A)).inv ≫ sK_toY.appTop ≫ (Scheme.ΓSpecIso K).hom) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop ≫ Z.Γevaluation z := by
    rw [← Category.assoc, hf_nat, Category.assoc, ← Category.assoc f.appTop, htop, Category.assoc,
      hiz]
  exact ConcreteCategory.congr_hom h1 r

/-- Over any field `k` of prime characteristic `p`, the representable small étale sheaf `L` of the
Artin–Schreier affine line covering `artinSchreierAffineLineCover k p` on `𝔸¹_k = Spec(k[X])`
has finite monodromy (`HasFiniteMonodromy L`) and is NOT a tame local system
(`¬ IsTameLocalSystem L`). -/
theorem hasFiniteMonodromy_and_not_isTameLocalSystem_artinSchreier (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let X := Spec (.of (Polynomial k))
    let f := artinSchreierAffineLineCover k p
    have : Etale f := (isFinite_etale_surjective_artinSchreierAffineLineCover k p).2.1
    let L : Sheaf X.smallEtaleTopology (Type u) :=
      X.smallEtaleTopology.yoneda.obj (Scheme.Etale.mk f)
    HasFiniteMonodromy L ∧ ¬ IsTameLocalSystem L := by
  let R := Polynomial k
  let X := Spec (.of R)
  let f := artinSchreierAffineLineCover k p
  have het : Etale f := (isFinite_etale_surjective_artinSchreierAffineLineCover k p).2.1
  let U : X.Etale := Scheme.Etale.mk f
  let L : Sheaf X.smallEtaleTopology (Type u) := X.smallEtaleTopology.yoneda.obj U
  refine ⟨hasFiniteMonodromy_artinSchreier_yoneda k p, fun htame ↦ ?_⟩
  rw [isTameLocalSystem_iff] at htame
  obtain ⟨Z, g, hg_tame, hg_surj, hconst⟩ := htame
  obtain ⟨M, ⟨eM⟩⟩ := hconst.mem_essImage
  obtain ⟨z, hz⟩ := hg_surj.surj ⟨⊥, Ideal.isPrime_bot⟩
  let K := Z.residueField z
  let iz : Spec K ⟶ Z := Z.fromSpecResidueField z
  let Ω := AlgebraicClosure K
  let jΩ : Spec (.of Ω) ⟶ Spec K := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let eK_iso : (Spec K).smallEtaleTopology.yoneda.obj
      ((iz ≫ g).smallEtaleBaseChange.obj U) ≅
      (constantSheaf (Spec K).smallEtaleTopology (Type u)).obj M :=
    (smallEtalePullbackYonedaIso (iz ≫ g) U).symm ≪≫
      (smallEtalePullbackCompIso (Type u) iz g).app L ≪≫
      (iz.smallEtalePullback (Type u)).mapIso eM.symm ≪≫
      (smallEtalePullbackConstantSheafIso (Type u) iz).app M
  let eΩ_iso : (Spec (.of Ω)).smallEtaleTopology.yoneda.obj
      ((jΩ ≫ iz ≫ g).smallEtaleBaseChange.obj U) ≅
      (constantSheaf (Spec (.of Ω)).smallEtaleTopology (Type u)).obj M :=
    (smallEtalePullbackYonedaIso (jΩ ≫ iz ≫ g) U).symm ≪≫
      (smallEtalePullbackCompIso (Type u) jΩ (iz ≫ g)).app L ≪≫
      (jΩ.smallEtalePullback (Type u)).mapIso
        ((smallEtalePullbackYonedaIso (iz ≫ g) U) ≪≫ eK_iso) ≪≫
      (smallEtalePullbackConstantSheafIso (Type u) jΩ).app M
  obtain ⟨m₀⟩ := nonempty_of_artinSchreier_const_pullback k p (jΩ ≫ iz ≫ g) M het eΩ_iso
  obtain ⟨ψK, hψK⟩ := artinSchreier_hom_of_const_pullback_residueField k p g z M m₀ het eK_iso
  have hcurve := hg_tame.isTameCurveCovering_pullback (𝟙 X)
  let ePb : Z ≅ Limits.pullback g (𝟙 X) := (asIso (Limits.pullback.fst g (𝟙 X))).symm
  have hfac : ePb.hom ≫ Limits.pullback.snd g (𝟙 X) = g := by
    have h1 : Limits.pullback.fst g (𝟙 X) ≫ g = Limits.pullback.snd g (𝟙 X) :=
      (Limits.pullback.condition (f := g) (g := 𝟙 X)).trans (Category.comp_id _)
    rw [← h1]; simp [ePb]
  have hcurve' : IsTameCurveCovering (ePb.hom ≫ Limits.pullback.snd g (𝟙 X)) :=
    (isTameCurveCovering_comp_iso_iff ePb _).mpr hcurve
  rw [hfac] at hcurve'
  exact not_isTameCurveCovering_of_artinSchreier_hom k p g z hz ψK hψK hcurve'

end WildLocalSystem

end AlgebraicGeometry.FiniteEtale
