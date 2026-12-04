/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Etale
public import TauCeti.RingTheory.Kaehler.FormallyEtale
public import PaperLib.AlgebraicGeometry.TangentPositivity.PolyCartier

/-!
# Algebraic Cartier Quasi-Isomorphism for Étale Algebras

For any étale algebra `A` over `P = MvPolynomial (Fin n) k` (with `k` a prime field of
characteristic `p`), this module identifies
`A ⊗[P] FrobMod p k P (⋀[P]^q Ω[P⁄k]) ≃ₗ[A] FrobMod p k A (⋀[A]^q Ω[A⁄k])` via
`Scheme.Hom.isPullback_frobenius_of_etale`, transports the polynomial Cartier retraction from
`PolyCartier` to `A`, and proves `BoundedComplex.IsQuasiIso (cartierInvAComplex ...)`.
-/

public section

open CategoryTheory Opposite Limits TensorProduct
open scoped ExteriorAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

section EtaleCartier

variable (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k] [CharP k p]
  (hk : ∀ c : k, c ^ p = c) (n : ℕ)
  (A : Type u) [CommRing A] [Algebra k A] [Algebra (PolyRing k n) A]
  [IsScalarTower k (PolyRing k n) A] [Algebra.Etale (PolyRing k n) A]

/-- The induced `A`-basis of `⋀[A]^q Ω[A⁄k]` from étale coordinates `PolyRing k n → A`. -/
def etaleOmegaBasis (q : ℕ) :
    Module.Basis (Set.powersetCard (Fin n) q) A (⋀[A]^q Ω[A⁄k]) :=
  (TauCeti.kaehlerBasisOfFormallyEtale k (PolyRing k n) A
    (KaehlerDifferential.mvPolynomialBasis k (Fin n))).exteriorPower q

lemma subsingleton_exteriorPower_of_etale_poly (q : ℕ) (hq : n + 1 ≤ q) :
    Subsingleton (⋀[A]^q Ω[A⁄k]) := by
  let b := TauCeti.kaehlerBasisOfFormallyEtale k (PolyRing k n) A
    (KaehlerDifferential.mvPolynomialBasis k (Fin n))
  refine ⟨fun x y ↦ ?_⟩
  have h0 : ∀ z : ⋀[A]^q Ω[A⁄k], z = 0 := fun z ↦ by
    have _ : Module.Free A Ω[A⁄k] := Module.Free.of_basis b
    have _ : Module.Finite A Ω[A⁄k] := Module.Finite.of_basis b
    rcases subsingleton_or_nontrivial A with _ | _
    · rw [← one_smul A z, Subsingleton.elim (1 : A) 0, zero_smul]
    · refine exteriorPower.eq_zero_of_finrank_lt q ?_ z
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]; omega
  rw [h0 x, h0 y]

lemma extPowerMap_polyOmegaBasis (q : ℕ) (s : Set.powersetCard (Fin n) q) :
    extPowerMap k (PolyRing k n) (IsScalarTower.toAlgHom k (PolyRing k n) A) q
      (polyOmegaBasis k n q s) = etaleOmegaBasis k n A q s := by
  apply Subtype.ext
  rw [extPowerMap_coe, polyOmegaBasis_apply, exteriorPower.ιMulti_family_apply_coe,
    etaleOmegaBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_family]
  let f := IsScalarTower.toAlgHom k (PolyRing k n) A
  let bP := KaehlerDifferential.mvPolynomialBasis k (Fin n)
  let bA := TauCeti.kaehlerBasisOfFormallyEtale k (PolyRing k n) A bP
  have hι : ∀ (m : ℕ) (w : Fin m → Fin n),
      extAlgMap k (PolyRing k n) f (ExteriorAlgebra.ιMulti (PolyRing k n) m (bP ∘ w)) =
        ExteriorAlgebra.ιMulti A m (bA ∘ w) := by
    intro m w
    induction m with
    | zero =>
      simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil, map_one]
    | succ m ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul,
        show Matrix.vecTail (bP ∘ w) = bP ∘ Matrix.vecTail w from rfl, ih (Matrix.vecTail w),
        ExteriorAlgebra.ιMulti_succ_apply]
      congr 1
      dsimp only [Function.comp_apply, bP]
      rw [KaehlerDifferential.mvPolynomialBasis_apply, extAlgMap_ι_D]
      congr 1
      rw [TauCeti.kaehlerBasisOfFormallyEtale_apply, KaehlerDifferential.mvPolynomialBasis_apply,
        KaehlerDifferential.map_D]
      rfl
  exact hι q (Set.powersetCard.ofFinEmbEquiv.symm s)

/-- Base-change equivalence `A ⊗[P] ⋀[P]^q Ω[P⁄k] ≃ₗ[A] ⋀[A]^q Ω[A⁄k]` for étale `P → A`. -/
def omegaBaseChangeEquiv (q : ℕ) :
    (A ⊗[PolyRing k n] ⋀[PolyRing k n]^q Ω[PolyRing k n⁄k]) ≃ₗ[A] ⋀[A]^q Ω[A⁄k] :=
  ((polyOmegaBasis k n q).baseChange A).equiv (etaleOmegaBasis k n A q) (Equiv.refl _)

@[simp]
lemma omegaBaseChangeEquiv_tmul (q : ℕ) (a : A) (ω : ⋀[PolyRing k n]^q Ω[PolyRing k n⁄k]) :
    omegaBaseChangeEquiv k n A q (a ⊗ₜ[PolyRing k n] ω) =
      a • extPowerMap k (PolyRing k n) (IsScalarTower.toAlgHom k (PolyRing k n) A) q ω := by
  let f := IsScalarTower.toAlgHom k (PolyRing k n) A
  let bP := polyOmegaBasis k n q
  have h1 : ω = ∑ s, (bP.repr ω s) • bP s := (bP.sum_repr ω).symm
  rw [h1, TensorProduct.tmul_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm,
    show a * algebraMap (PolyRing k n) A (bP.repr ω s) =
      (a * algebraMap (PolyRing k n) A (bP.repr ω s)) • (1 : A) by rw [smul_eq_mul, mul_one],
    ← TensorProduct.smul_tmul', map_smul, extPowerMap_smul, smul_smul,
    ← Module.Basis.baseChange_apply A bP s, omegaBaseChangeEquiv, Module.Basis.equiv_apply,
    Equiv.refl_apply, extPowerMap_polyOmegaBasis]
  rfl

/-- For `A` étale over `P = k[X_1, ..., X_n]`, `A ⊗_P FrobMod p k P P ≃ₗ[A] FrobMod p k A A`,
sending `a ⊗ ⟨g⟩ ↦ ⟨a^p * algebraMap P A g⟩`. -/
def frobBaseChangeEquiv :
    (A ⊗[PolyRing k n] FrobMod p k (PolyRing k n) (PolyRing k n)) ≃ₗ[A] FrobMod p k A A :=
  let P := PolyRing k n
  let FP := FrobMod p k P P
  let FA := FrobMod p k A A
  let _ : Algebra P FA := ((algebraMap A FA).comp (algebraMap P A)).toAlgebra
  have _ : IsScalarTower P A FA := IsScalarTower.of_algebraMap_eq' rfl
  let φ₁ : A →ₐ[A] FA := Algebra.ofId A FA
  let φ₂ : FP →ₐ[P] FA :=
    { toFun x := FrobMod.mk (algebraMap P A x.val)
      map_one' := FrobMod.ext (map_one _)
      map_mul' x y := FrobMod.ext (map_mul _ x.val y.val)
      map_zero' := FrobMod.ext (map_zero _)
      map_add' x y := FrobMod.ext (map_add _ x.val y.val)
      commutes' g := FrobMod.ext (map_pow (algebraMap P A) g p) }
  let μ : (A ⊗[P] FP) →ₐ[A] FA := Algebra.TensorProduct.lift φ₁ φ₂ fun _ _ ↦ Commute.all _ _
  LinearEquiv.ofBijective μ.toLinearMap (by
    have hpP : (p : P) = 0 := by
      rw [← map_natCast (algebraMap k P), CharP.cast_eq_zero, map_zero]
    have hpA : (p : A) = 0 := by
      rw [← map_natCast (algebraMap k A), CharP.cast_eq_zero, map_zero]
    let f : Spec (.of A) ⟶ Spec (.of P) := Spec.map (CommRingCat.ofHom (algebraMap P A))
    have _ : Etale f := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
    have hP0 : (p : Γ(Spec (.of P), ⊤)) = 0 := by
      rw [← map_natCast (Scheme.ΓSpecIso (.of P)).inv.hom, hpP, map_zero]
    have hpb := Scheme.Hom.isPullback_frobenius_of_etale f p hP0
    have hFrobP : Spec.map (CommRingCat.ofHom (TauCeti.powRingHom P p hpP)) =
        (Spec (.of P)).frobenius p hP0 := Scheme.Spec_map_powRingHom (.of P) hpP
    have hFrobA : Spec.map (CommRingCat.ofHom (TauCeti.powRingHom A p hpA)) =
        (Spec (.of A)).frobenius p (Scheme.natCast_eq_zero_of_hom f hP0) :=
      Scheme.Spec_map_powRingHom (.of A) hpA
    rw [← hFrobP, ← hFrobA] at hpb
    let eP : FP ≃+* P :=
      { toFun := FrobMod.val, invFun := FrobMod.mk, left_inv _ := rfl, right_inv _ := rfl,
        map_mul' _ _ := rfl, map_add' _ _ := rfl }
    let eA : FA ≃+* A :=
      { toFun := FrobMod.val, invFun := FrobMod.mk, left_inv _ := rfl, right_inv _ := rfl,
        map_mul' _ _ := rfl, map_add' _ _ := rfl }
    let isoFP : Spec (.of P) ≅ Spec (.of FP) := Scheme.Spec.mapIso eP.toCommRingCatIso.op
    let isoFA : Spec (.of A) ≅ Spec (.of FA) := Scheme.Spec.mapIso eA.toCommRingCatIso.op
    have h1 : isoFA.inv ≫ Spec.map (CommRingCat.ofHom (TauCeti.powRingHom A p hpA)) =
        Spec.map (CommRingCat.ofHom φ₁.toRingHom) := by
      change Spec.map (CommRingCat.ofHom eA.symm.toRingHom) ≫ _ = _
      rw [← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      apply FrobMod.ext
      rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom,
        TauCeti.powRingHom_apply]
      exact (FrobMod.algebraMap_val a).symm
    have h2 : isoFP.inv ≫ Spec.map (CommRingCat.ofHom (TauCeti.powRingHom P p hpP)) =
        Spec.map (CommRingCat.ofHom (algebraMap P FP)) := by
      change Spec.map (CommRingCat.ofHom eP.symm.toRingHom) ≫ _ = _
      rw [← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro g
      apply FrobMod.ext
      rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom,
        TauCeti.powRingHom_apply]
      exact (FrobMod.algebraMap_val g).symm
    have h3 : isoFA.inv ≫ f = Spec.map (CommRingCat.ofHom φ₂.toRingHom) ≫ isoFP.inv := by
      change Spec.map (CommRingCat.ofHom eA.symm.toRingHom) ≫ _ =
        _ ≫ Spec.map (CommRingCat.ofHom eP.symm.toRingHom)
      rw [← Spec.map_comp, ← Spec.map_comp]; rfl
    have hpb' : IsPullback (Spec.map (CommRingCat.ofHom φ₁.toRingHom))
        (Spec.map (CommRingCat.ofHom φ₂.toRingHom))
        (Spec.map (CommRingCat.ofHom (algebraMap P A)))
        (Spec.map (CommRingCat.ofHom (algebraMap P FP))) :=
      hpb.of_iso' isoFA.symm (Iso.refl _) isoFP.symm (Iso.refl _)
        (by simpa using h1) (by simpa using h3) (by simp [f]) (by simpa using h2)
    let pbIso := AlgebraicGeometry.pullbackSpecIso P A FP
    have hSpecμ : Spec.map (CommRingCat.ofHom μ.toRingHom) =
        hpb'.isoPullback.hom ≫ pbIso.hom := by
      rw [← Iso.comp_inv_eq]
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
          IsPullback.isoPullback_hom_fst]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
        change μ (a ⊗ₜ[P] (1 : FP)) = φ₁ a; simp [μ]
      · rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
          IsPullback.isoPullback_hom_snd]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
        change μ ((1 : A) ⊗ₜ[P] x) = φ₂ x; simp [μ]
    have hIsoSpec : IsIso (Spec.map (CommRingCat.ofHom μ.toRingHom)) := by
      rw [hSpecμ]; infer_instance
    have _ : IsIso (Scheme.Spec.map (CommRingCat.ofHom μ.toRingHom).op) := hIsoSpec
    have hIsoOp : IsIso (CommRingCat.ofHom μ.toRingHom).op :=
      isIso_of_reflects_iso _ Scheme.Spec
    have hIsoHom : IsIso (CommRingCat.ofHom μ.toRingHom) :=
      isIso_of_op (CommRingCat.ofHom μ.toRingHom)
    exact (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom μ.toRingHom)).mp hIsoHom)

omit [IsScalarTower k (PolyRing k n) A] in
@[simp]
lemma frobBaseChangeEquiv_tmul (a : A)
    (x : FrobMod p k (PolyRing k n) (PolyRing k n)) :
    (frobBaseChangeEquiv p k n A (a ⊗ₜ[PolyRing k n] x)).val =
      a ^ p * algebraMap (PolyRing k n) A x.val := by
  dsimp only [frobBaseChangeEquiv]
  rfl

private def frobModBasisEquiv {B M : Type u} {ι : Type*} [Fintype ι] [CommRing B] [Algebra k B]
    [AddCommGroup M] [Module B M] (b : Module.Basis ι B M) :
    FrobMod p k B M ≃ₗ[B] (ι → FrobMod p k B B) where
  toFun m i := FrobMod.mk (b.repr m.val i)
  map_add' x y := funext fun i ↦ FrobMod.ext (by simp)
  map_smul' a x := funext fun i ↦ FrobMod.ext (by simp [FrobMod.smul_val])
  invFun c := FrobMod.mk (∑ i : ι, (c i).val • b i)
  left_inv m := FrobMod.ext (b.sum_repr m.val)
  right_inv c := funext fun i ↦ FrobMod.ext (by
    change b.repr (∑ j : ι, (c j).val • b j) i = (c i).val
    rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Finsupp.single_eq_of_ne hji.symm]
    · intro h; exact absurd (Finset.mem_univ i) h)

private def tensorPiEquiv {R S N : Type u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N] :
    (S ⊗[R] (ι → N)) ≃ₗ[S] (ι → (S ⊗[R] N)) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.AlgebraTensorModule.lift
      { toFun s :=
          { toFun f i := s ⊗ₜ[R] f i
            map_add' _ _ := funext fun _ ↦ TensorProduct.tmul_add _ _ _
            map_smul' r f := funext fun i ↦ by
              change s ⊗ₜ[R] (r • f i) = r • (s ⊗ₜ[R] f i)
              exact TensorProduct.tmul_smul r s (f i) }
        map_add' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ TensorProduct.add_tmul _ _ _
        map_smul' s₁ s₂ := LinearMap.ext fun _ ↦ funext fun _ ↦ by
          change (s₁ * s₂) ⊗ₜ[R] _ = s₁ • (s₂ ⊗ₜ[R] _)
          rw [TensorProduct.smul_tmul', smul_eq_mul] })
    { toFun g := ∑ i : ι, (LinearMap.single R (fun _ : ι ↦ N) i).baseChange S (g i)
      map_add' g₁ g₂ := by simp [Finset.sum_add_distrib]
      map_smul' s g := by simp [Finset.smul_sum] }
    (LinearMap.ext fun g ↦ funext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · refine TensorProduct.inductionOn (g i) ?_ ?_
        · intro s x
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.baseChange_tmul,
            LinearMap.single_apply, TensorProduct.AlgebraTensorModule.lift_tmul,
            Pi.single_eq_same (M := fun _ : ι ↦ N)]
        · intro x y hx hy; simp only [map_add, Pi.add_apply, hx, hy]
      · intro j _ hji
        refine TensorProduct.inductionOn (g j) ?_ ?_
        · intro s x
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.baseChange_tmul,
            LinearMap.single_apply, TensorProduct.AlgebraTensorModule.lift_tmul,
            Pi.single_eq_of_ne (M := fun _ : ι ↦ N) (Ne.symm hji), TensorProduct.tmul_zero]
        · intro x y hx hy; simp only [map_add, Pi.add_apply, hx, hy, add_zero]
      · intro h; exact absurd (Finset.mem_univ i) h)
    (TensorProduct.AlgebraTensorModule.ext fun s f ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      change ∑ i : ι, (s ⊗ₜ[R] Pi.single i (f i)) = s ⊗ₜ[R] f
      rw [← TensorProduct.tmul_sum]; congr 1; ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · exact Pi.single_eq_same (M := fun _ : ι ↦ N) i (f i)
      · intro j _ hji; exact Pi.single_eq_of_ne (M := fun _ : ι ↦ N) (Ne.symm hji) (f j)
      · intro h; exact absurd (Finset.mem_univ i) h)

private lemma tensorPiEquiv_tmul {R S N : Type u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N]
    (s : S) (f : ι → N) (i : ι) :
    tensorPiEquiv (R := R) (S := S) (s ⊗ₜ[R] f) i = s ⊗ₜ[R] f i := rfl

/-- Base-change equivalence
`A ⊗[P] FrobMod p k P (⋀[P]^q Ω[P⁄k]) ≃ₗ[A] FrobMod p k A (⋀[A]^q Ω[A⁄k])`. -/
def frobOmegaBaseChangeEquiv (q : ℕ) :
    (A ⊗[PolyRing k n] FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^q Ω[PolyRing k n⁄k])) ≃ₗ[A]
      FrobMod p k A (⋀[A]^q Ω[A⁄k]) := by
  let P := PolyRing k n
  let ι := Set.powersetCard (Fin n) q
  let e1 : (A ⊗[P] FrobMod p k P (⋀[P]^q Ω[P⁄k])) ≃ₗ[A]
      (A ⊗[P] (ι → FrobMod p k P P)) :=
    LinearEquiv.baseChange P A _ _ (frobModBasisEquiv p k (polyOmegaBasis k n q))
  let e2 : (A ⊗[P] (ι → FrobMod p k P P)) ≃ₗ[A] (ι → (A ⊗[P] FrobMod p k P P)) :=
    tensorPiEquiv
  let e3 : (ι → (A ⊗[P] FrobMod p k P P)) ≃ₗ[A] (ι → FrobMod p k A A) :=
    LinearEquiv.piCongrRight fun _ ↦ frobBaseChangeEquiv p k n A
  let e4 : (ι → FrobMod p k A A) ≃ₗ[A] FrobMod p k A (⋀[A]^q Ω[A⁄k]) :=
    (frobModBasisEquiv p k (etaleOmegaBasis k n A q)).symm
  exact e1.trans (e2.trans (e3.trans e4))

@[simp]
lemma frobOmegaBaseChangeEquiv_tmul (q : ℕ) (a : A)
    (ω : FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^q Ω[PolyRing k n⁄k])) :
    (frobOmegaBaseChangeEquiv p k n A q (a ⊗ₜ[PolyRing k n] ω)).val =
      (a ^ p) • extPowerMap k (PolyRing k n)
        (IsScalarTower.toAlgHom k (PolyRing k n) A) q ω.val := by
  let bP := polyOmegaBasis k n q
  have h1 : ω.val = ∑ s, (bP.repr ω.val s) • bP s := (bP.sum_repr ω.val).symm
  have hL : (frobOmegaBaseChangeEquiv p k n A q (a ⊗ₜ[PolyRing k n] ω)).val =
      ∑ s, (a ^ p * algebraMap (PolyRing k n) A (bP.repr ω.val s)) •
        etaleOmegaBasis k n A q s := by
    simp only [frobOmegaBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      LinearEquiv.piCongrRight_apply, frobModBasisEquiv, LinearEquiv.coe_symm_mk,
      LinearEquiv.coe_mk, tensorPiEquiv_tmul, FrobMod.val_mk, frobBaseChangeEquiv_tmul]
    rfl
  rw [hL]
  conv_rhs => rw [h1, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [extPowerMap_smul, extPowerMap_polyOmegaBasis, smul_smul]
  rfl

lemma frobExtDeriv_frobOmegaBaseChangeEquiv (q : ℕ)
    (z : A ⊗[PolyRing k n] FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^q Ω[PolyRing k n⁄k])) :
    frobExtDeriv p k A q (frobOmegaBaseChangeEquiv p k n A q z) =
      frobOmegaBaseChangeEquiv p k n A (q + 1)
        ((frobExtDeriv p k (PolyRing k n) q).baseChange A z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a ω =>
    apply FrobMod.ext
    have hpA : (p : A) = 0 := by
      rw [← map_natCast (algebraMap k A), CharP.cast_eq_zero, map_zero]
    rw [frobExtDeriv_val, frobOmegaBaseChangeEquiv_tmul, LinearMap.baseChange_tmul,
      frobOmegaBaseChangeEquiv_tmul, frobExtDeriv_val, extDeriv_pow_smul k A p hpA,
      extPowerMap_extDeriv]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The inverse Cartier map `C⁻¹ : ⋀[A]^q Ω[A⁄k] →ₗ[A] FrobMod p k A (⋀[A]^q Ω[A⁄k])`. -/
def cartierInvA (q : ℕ) : ⋀[A]^q Ω[A⁄k] →ₗ[A] FrobMod p k A (⋀[A]^q Ω[A⁄k]) :=
  (frobOmegaBaseChangeEquiv p k n A q).toLinearMap ∘ₗ (cartierInvP p k hk n q).baseChange A ∘ₗ
    (omegaBaseChangeEquiv k n A q).symm.toLinearMap

/-- The Cartier projection `C : FrobMod p k A (⋀[A]^q Ω[A⁄k]) →ₗ[A] ⋀[A]^q Ω[A⁄k]`. -/
def cartierProjA (q : ℕ) : FrobMod p k A (⋀[A]^q Ω[A⁄k]) →ₗ[A] ⋀[A]^q Ω[A⁄k] :=
  (omegaBaseChangeEquiv k n A q).toLinearMap ∘ₗ (cartierProjP p k hk n q).baseChange A ∘ₗ
    (frobOmegaBaseChangeEquiv p k n A q).symm.toLinearMap

/-- The contracting Cartier homotopy on an étale `P`-algebra `A`. -/
def cartierHomotopyA (q : ℕ) :
    FrobMod p k A (⋀[A]^(q + 1) Ω[A⁄k]) →ₗ[A] FrobMod p k A (⋀[A]^q Ω[A⁄k]) :=
  (frobOmegaBaseChangeEquiv p k n A q).toLinearMap ∘ₗ (cartierHomotopyP p k hk n q).baseChange A ∘ₗ
    (frobOmegaBaseChangeEquiv p k n A (q + 1)).symm.toLinearMap

lemma cartierInvA_basis (q : ℕ) (s : Set.powersetCard (Fin n) q) :
    (cartierInvA p k hk n A q (etaleOmegaBasis k n A q s)).val =
      (∏ r ∈ s.val, (algebraMap (PolyRing k n) A (MvPolynomial.X r)) ^ (p - 1)) •
        etaleOmegaBasis k n A q s := by
  have hsymm : (omegaBaseChangeEquiv k n A q).symm (etaleOmegaBasis k n A q s) =
      (1 : A) ⊗ₜ[PolyRing k n] polyOmegaBasis k n q s := by
    apply (omegaBaseChangeEquiv k n A q).injective
    rw [LinearEquiv.apply_symm_apply, omegaBaseChangeEquiv_tmul, one_smul,
      extPowerMap_polyOmegaBasis]
  simp only [cartierInvA, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm,
    LinearMap.baseChange_tmul, frobOmegaBaseChangeEquiv_tmul, one_pow, one_smul,
    cartierInvP_basis, extPowerMap_smul, extPowerMap_polyOmegaBasis]
  congr 1
  change algebraMap (PolyRing k n) A (∏ r ∈ s.val, (MvPolynomial.X r : PolyRing k n) ^ (p - 1)) = _
  rw [map_prod]; exact Finset.prod_congr rfl fun r _ ↦ map_pow _ _ _

lemma frobExtDeriv_cartierInvA (q : ℕ) (ω : ⋀[A]^q Ω[A⁄k]) :
    frobExtDeriv p k A q (cartierInvA p k hk n A q ω) = 0 := by
  simp only [cartierInvA, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [frobExtDeriv_frobOmegaBaseChangeEquiv, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    show frobExtDeriv p k (PolyRing k n) q ∘ₗ cartierInvP p k hk n q = 0 from
      LinearMap.ext (frobExtDeriv_cartierInvP p k hk n q),
    LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]

lemma cartierProjA_comp_frobExtDeriv (q : ℕ) (ω : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    cartierProjA p k hk n A (q + 1) (frobExtDeriv p k A q ω) = 0 := by
  obtain ⟨z, rfl⟩ := (frobOmegaBaseChangeEquiv p k n A q).surjective ω
  rw [frobExtDeriv_frobOmegaBaseChangeEquiv]
  simp only [cartierProjA, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    show cartierProjP p k hk n (q + 1) ∘ₗ frobExtDeriv p k (PolyRing k n) q = 0 from
      LinearMap.ext (cartierProjP_comp_frobExtDeriv p k hk n q),
    LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]

lemma cartierProjA_comp_cartierInvA (q : ℕ) (ω : ⋀[A]^q Ω[A⁄k]) :
    cartierProjA p k hk n A q (cartierInvA p k hk n A q ω) = ω := by
  simp only [cartierProjA, cartierInvA, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    show cartierProjP p k hk n q ∘ₗ cartierInvP p k hk n q = LinearMap.id from
      LinearMap.ext (cartierProjP_comp_cartierInvP p k hk n q),
    LinearMap.baseChange_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

lemma cartierA_homotopy_zero (ω : FrobMod p k A (⋀[A]^0 Ω[A⁄k])) :
    cartierHomotopyA p k hk n A 0 (frobExtDeriv p k A 0 ω) =
      ω - cartierInvA p k hk n A 0 (cartierProjA p k hk n A 0 ω) := by
  obtain ⟨z, rfl⟩ := (frobOmegaBaseChangeEquiv p k n A 0).surjective ω
  rw [frobExtDeriv_frobOmegaBaseChangeEquiv]
  simp only [cartierHomotopyA, cartierInvA, cartierProjA, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [← map_sub]; congr 1
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp only [LinearMap.baseChange_tmul, cartier_homotopy_zero, TensorProduct.tmul_sub]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

private lemma add_sub_add_eq {G : Type u} [AddCommGroup G]
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : G} (h₁ : a₁ + b₁ = c₁ - d₁) (h₂ : a₂ + b₂ = c₂ - d₂) :
    (a₁ + a₂) + (b₁ + b₂) = (c₁ + c₂) - (d₁ + d₂) := by
  rw [add_add_add_comm, h₁, h₂]; abel

lemma cartierA_homotopy_succ (q : ℕ) (ω : FrobMod p k A (⋀[A]^(q + 1) Ω[A⁄k])) :
    frobExtDeriv p k A q (cartierHomotopyA p k hk n A q ω) +
      cartierHomotopyA p k hk n A (q + 1) (frobExtDeriv p k A (q + 1) ω) =
      ω - cartierInvA p k hk n A (q + 1) (cartierProjA p k hk n A (q + 1) ω) := by
  obtain ⟨z, rfl⟩ := (frobOmegaBaseChangeEquiv p k n A (q + 1)).surjective ω
  simp only [cartierHomotopyA, cartierInvA, cartierProjA, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, frobExtDeriv_frobOmegaBaseChangeEquiv]
  rw [← map_add, ← map_sub]
  congr 1
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [LinearMap.baseChange_tmul, ← TensorProduct.tmul_add,
      cartier_homotopy_succ, TensorProduct.tmul_sub]
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add]
    exact add_sub_add_eq h₁ h₂

/-- The inverse Cartier morphism of bounded complexes
`⨁_q Ω^q_{A/k}[-q] → F_* Ω^•_{A/k}` for an étale `P`-algebra `A`. -/
def cartierInvAComplex :
    BoundedComplex.Hom
      (zeroDiffOmegaComplex k A (n + 1) (subsingleton_exteriorPower_of_etale_poly k n A))
      (frobDeRhamComplex p k A (n + 1) (subsingleton_exteriorPower_of_etale_poly k n A)) where
  f := cartierInvA p k hk n A
  comm q ω := (frobExtDeriv_cartierInvA p k hk n A q ω).trans (map_zero _).symm

/-- The Cartier projection morphism of bounded complexes
`F_* Ω^•_{A/k} → ⨁_q Ω^q_{A/k}[-q]` for an étale `P`-algebra `A`. -/
def cartierProjAComplex :
    BoundedComplex.Hom
      (frobDeRhamComplex p k A (n + 1) (subsingleton_exteriorPower_of_etale_poly k n A))
      (zeroDiffOmegaComplex k A (n + 1) (subsingleton_exteriorPower_of_etale_poly k n A)) where
  f := cartierProjA p k hk n A
  comm q ω := (cartierProjA_comp_frobExtDeriv p k hk n A q ω).symm

@[simp]
lemma cartierInvAComplex_f (q : ℕ) (ω : ⋀[A]^q Ω[A⁄k]) :
    (cartierInvAComplex p k hk n A).f q ω = cartierInvA p k hk n A q ω := by rfl

@[simp]
lemma cartierProjAComplex_f (q : ℕ) (ω : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    (cartierProjAComplex p k hk n A).f q ω = cartierProjA p k hk n A q ω := by rfl

/-- **Algebraic Cartier Quasi-Isomorphism**: for any étale `k[X_0, ..., X_{n-1}]`-algebra `A`
over a prime field `k` of characteristic `p`, `cartierInvAComplex` is a quasi-isomorphism. -/
theorem isQuasiIso_cartierInvAComplex :
    BoundedComplex.IsQuasiIso (cartierInvAComplex p k hk n A) := by
  intro q
  let C₀ := zeroDiffOmegaComplex k A (n + 1) (subsingleton_exteriorPower_of_etale_poly k n A)
  let C₁ := frobDeRhamComplex p k A (n + 1) (subsingleton_exteriorPower_of_etale_poly k n A)
  let i := cartierInvAComplex p k hk n A
  let r := cartierProjAComplex p k hk n A
  have hri : BoundedComplex.cohomMap r q ∘ₗ BoundedComplex.cohomMap i q = LinearMap.id := by
    apply LinearMap.ext; intro c
    refine Submodule.Quotient.induction_on _ c fun ⟨ω, hω⟩ ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    have hω0 : C₀.d q ω = 0 := LinearMap.mem_ker.mp hω
    have hmk : (Submodule.Quotient.mk ⟨ω, hω⟩ : C₀.cohom q) = C₀.cohomMk q ω hω0 := rfl
    rw [hmk, BoundedComplex.cohomMap_mk, BoundedComplex.cohomMap_mk]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (cartierProjA_comp_cartierInvA p k hk n A q ω))
  have hir : BoundedComplex.cohomMap i q ∘ₗ BoundedComplex.cohomMap r q = LinearMap.id := by
    rw [← BoundedComplex.cohomMap_comp, ← BoundedComplex.cohomMap_id C₁ q]
    exact (BoundedComplex.cohomMap_eq_of_homotopy (BoundedComplex.Hom.id C₁) (i.comp r)
      (cartierHomotopyA p k hk n A)
      (fun x ↦ (cartierA_homotopy_zero p k hk n A x).symm)
      (fun m x ↦ (cartierA_homotopy_succ p k hk n A m x).symm) q).symm
  exact
    ⟨Function.LeftInverse.injective (LinearMap.congr_fun hri),
     Function.RightInverse.surjective (LinearMap.congr_fun hir)⟩

end EtaleCartier

end

end AlgebraicGeometry
