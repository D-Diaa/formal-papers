/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.WeilFixed
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth

/-!
# Special Fiber Centralizer Morphism of `weilFixedAlg`

For a field `k`, a Chevalley datum `D`, and a rational point `x : Fin t.rank → ℚ` of denominator
`N = facetDenom x`, this module constructs the smooth centralizer Hopf algebra
`facetCentralizerAlg k D x` of the facet cocharacter `facetMuNHom k D x : μ_N → G_{D, k}` and the
canonical `k`-Hopf algebra morphism

`weilFixedSpecialToCentralizer k D x :`
`facetCentralizerAlg k D x →ₐc[k] k ⊗[O] weilFixedAlg k D x`,

together with its compatibility with reduction modulo `ϖ`
(`weilFixedSpecialToCentralizer_specialize`).

## Main declarations

- `muNUnitK`, `facetMuNHom`, `chevalleyBaseChangePointsEquiv_mapDomain_facetMuNHom`: canonical
  `N`-th root of unity and facet cocharacter `k`-Hopf algebra homomorphism.
- `facetCentralizerAlg`, `instSmoothFacetCentralizerAlg`: coordinate `k`-Hopf algebra of the
  smooth centralizer `Z_{G_{D, k}}(μ_N)` in arbitrary characteristic.
- `evZeroHom`, `weilFixedSpecialToCentralizer`, `weilFixedSpecialToCentralizer_specialize`:
  evaluation at `ϖ = 0`, special-fiber centralizer morphism, and specialization compatibility.
-/

public section

open CategoryTheory Multiplicative TensorProduct WithConv TauCeti TauCeti.DynkinType

namespace AlgebraicGeometry.Parahoric

universe u

variable {t : DynkinType} {ht : t.Valid}

/-! ### 1. Local Yoneda and Base-Change Smoothness Helpers -/

section Helpers

private noncomputable def bialgHomOfPointsHom' {R H₁ H₂ : Type u} [CommRing R]
    [CommRing H₁] [HopfAlgebra R H₁] [CommRing H₂] [HopfAlgebra R H₂]
    (Φ : ∀ (T : Type u) [CommRing T] [Algebra R T],
      WithConv (H₁ →ₐ[R] T) →* WithConv (H₂ →ₐ[R] T))
    (hnat : ∀ {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (φ : T →ₐ[R] T') (p : WithConv (H₁ →ₐ[R] T)),
      Φ T' (toConv (φ.comp p.ofConv)) = toConv (φ.comp (Φ T p).ofConv)) :
    H₂ →ₐc[R] H₁ :=
  let fAlg : H₂ →ₐ[R] H₁ := (Φ H₁ (toConv (AlgHom.id R H₁))).ofConv
  have hΦ : ∀ (T : Type u) [CommRing T] [Algebra R T] (p : WithConv (H₁ →ₐ[R] T)),
      Φ T p = toConv (p.ofConv.comp fAlg) := fun T _ _ p => by
    have h := hnat p.ofConv (toConv (AlgHom.id R H₁))
    rw [ofConv_toConv, AlgHom.comp_id, toConv_ofConv] at h
    exact h
  have hcounit : (Coalgebra.counit (R := R)).comp fAlg.toLinearMap =
      Coalgebra.counit (R := R) := by
    have h1 : toConv (Bialgebra.counitAlgHom R H₁) = (1 : WithConv (H₁ →ₐ[R] R)) := by
      apply WithConv.ofConv_injective; ext a; simp [AlgHom.convOne_apply]
    have h2 : toConv (Bialgebra.counitAlgHom R H₂) = (1 : WithConv (H₂ →ₐ[R] R)) := by
      apply WithConv.ofConv_injective; ext a; simp [AlgHom.convOne_apply]
    have h := hΦ R (1 : WithConv (H₁ →ₐ[R] R))
    rw [map_one, ← h1, ofConv_toConv, ← h2] at h
    have h' := congrArg WithConv.ofConv h
    rw [ofConv_toConv, ofConv_toConv] at h'
    ext a
    exact (AlgHom.congr_fun h' a).symm
  have hcomul : TensorProduct.map fAlg.toLinearMap fAlg.toLinearMap ∘ₗ
        Coalgebra.comul (R := R) (A := H₂) =
      Coalgebra.comul (R := R) (A := H₁) ∘ₗ fAlg.toLinearMap := by
    let iL : H₁ →ₐ[R] (H₁ ⊗[R] H₁) := Algebra.TensorProduct.includeLeft
    let iR : H₁ →ₐ[R] (H₁ ⊗[R] H₁) := Algebra.TensorProduct.includeRight
    have hl : (toConv iL * toConv iR).ofConv = Bialgebra.comulAlgHom R H₁ := by
      rw [AlgHom.convMul_def, ofConv_toConv, ofConv_toConv]
      have hid : (Algebra.TensorProduct.lmul' R (S := H₁ ⊗[R] H₁)).comp
          (Algebra.TensorProduct.map iL iR) = AlgHom.id R (H₁ ⊗[R] H₁) := by
        refine Algebra.TensorProduct.ext ?_ ?_ <;> ext a <;> simp [iL, iR]
      rw [← AlgHom.comp_assoc, hid, AlgHom.id_comp]
    have hr : (toConv (iL.comp fAlg) * toConv (iR.comp fAlg)).ofConv =
        (Algebra.TensorProduct.map fAlg fAlg).comp (Bialgebra.comulAlgHom R H₂) := by
      rw [AlgHom.convMul_def, ofConv_toConv, ofConv_toConv]
      have hmap : (Algebra.TensorProduct.lmul' R (S := H₁ ⊗[R] H₁)).comp
          (Algebra.TensorProduct.map (iL.comp fAlg) (iR.comp fAlg)) =
          Algebra.TensorProduct.map fAlg fAlg := by
        refine Algebra.TensorProduct.ext ?_ ?_ <;> ext a <;> simp [iL, iR]
      rw [← AlgHom.comp_assoc, hmap]
    have hmul := map_mul (Φ (H₁ ⊗[R] H₁)) (toConv iL) (toConv iR)
    rw [hΦ _ (toConv iL * toConv iR), hΦ _ (toConv iL), hΦ _ (toConv iR), hl,
      ofConv_toConv, ofConv_toConv] at hmul
    have h' := congrArg WithConv.ofConv hmul
    rw [ofConv_toConv, hr] at h'
    refine LinearMap.ext fun a => ?_
    exact (AlgHom.congr_fun h' a).symm
  { toLinearMap := fAlg.toLinearMap
    counit_comp := hcounit
    map_comp_comul := hcomul
    map_one' := fAlg.map_one
    map_mul' := fAlg.map_mul }

private theorem bialgHomOfPointsHom'_mapDomain {R H₁ H₂ : Type u} [CommRing R]
    [CommRing H₁] [HopfAlgebra R H₁] [CommRing H₂] [HopfAlgebra R H₂]
    (Φ : ∀ (T : Type u) [CommRing T] [Algebra R T],
      WithConv (H₁ →ₐ[R] T) →* WithConv (H₂ →ₐ[R] T))
    (hnat : ∀ {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (φ : T →ₐ[R] T') (p : WithConv (H₁ →ₐ[R] T)),
      Φ T' (toConv (φ.comp p.ofConv)) = toConv (φ.comp (Φ T p).ofConv))
    (T : Type u) [CommRing T] [Algebra R T] (p : WithConv (H₁ →ₐ[R] T)) :
    BialgHom.mapDomain (bialgHomOfPointsHom' Φ hnat) p = Φ T p := by
  have h := hnat p.ofConv (toConv (AlgHom.id R H₁))
  rw [ofConv_toConv, AlgHom.comp_id, toConv_ofConv] at h
  rw [h]
  apply WithConv.ofConv_injective
  apply DFunLike.ext
  intro a
  rw [BialgHom.mapDomain_apply_apply]
  rfl

private theorem ramified_lTensor_tmul'' (k : Type u) [CommRing k] (N : ℕ+)
    {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T']
    (φ : T →ₐ[PowerSeries k] T') (a : RamifiedPowerSeries k N) (b : T) :
    Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k N) (RamifiedPowerSeries k N) φ
        (a ⊗ₜ[PowerSeries k] b) =
      a ⊗ₜ[PowerSeries k] φ b := by
  simp

end Helpers

/-! ### 2. Facet Cocharacter Centralizer and Special Fiber Morphism -/

section SpecialFiber

/-- The canonical `N`-th root of unity in `Tˣ` attached to `ψ : k[μ_N] →ₐ[k] T`. -/
noncomputable def muNUnitK (k : Type u) [CommRing k] (N : ℕ+)
    {T : Type u} [CommRing T] [Algebra k T] (ψ : MuNAlg k N →ₐ[k] T) : Tˣ where
  val := ψ (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod N)) 1)
  inv := ψ (MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ZMod N)) 1)
  val_inv := by
    rw [← map_mul, MonoidAlgebra.single_mul_single, ← ofAdd_add, add_neg_cancel, mul_one,
      ofAdd_zero, ← MonoidAlgebra.one_def, map_one]
  inv_val := by
    rw [← map_mul, MonoidAlgebra.single_mul_single, ← ofAdd_add, neg_add_cancel, mul_one,
      ofAdd_zero, ← MonoidAlgebra.one_def, map_one]

/-- Coercion of `muNUnitK k N ψ` to `T` evaluates `ψ` at the generator `1 : ZMod N`. -/
@[simp]
theorem muNUnitK_val (k : Type u) [CommRing k] (N : ℕ+) {T : Type u} [CommRing T] [Algebra k T]
    (ψ : MuNAlg k N →ₐ[k] T) :
    ((muNUnitK k N ψ : Tˣ) : T) =
      ψ (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod N)) 1) := by
  rfl

private theorem muNUnitK_one (k : Type u) [CommRing k] (N : ℕ+)
    {T : Type u} [CommRing T] [Algebra k T] :
    muNUnitK k N (1 : WithConv (MuNAlg k N →ₐ[k] T)).ofConv = 1 := by
  ext
  change ((1 : WithConv (MuNAlg k N →ₐ[k] T)).ofConv)
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod N)) 1) = 1
  rw [AlgHom.convOne_apply]
  simp

private theorem muNUnitK_mul (k : Type u) [CommRing k] (N : ℕ+)
    {T : Type u} [CommRing T] [Algebra k T] (ψ₁ ψ₂ : WithConv (MuNAlg k N →ₐ[k] T)) :
    muNUnitK k N (ψ₁ * ψ₂).ofConv =
      muNUnitK k N ψ₁.ofConv * muNUnitK k N ψ₂.ofConv := by
  ext
  change (ψ₁ * ψ₂).ofConv (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod N)) 1) = _
  rw [AlgHom.convMul_apply]
  have hgl := (MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k)
    (Multiplicative.ofAdd (1 : ZMod N))).comul_eq_tmul_self
  rw [hgl, Algebra.TensorProduct.lift_tmul]
  rfl

private theorem muNUnitK_comp (k : Type u) [CommRing k] (N : ℕ+)
    {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') (ψ : MuNAlg k N →ₐ[k] T) :
    muNUnitK k N (φ.comp ψ) = Units.map φ.toRingHom (muNUnitK k N ψ) := by
  ext
  rfl

private noncomputable def facetMuNPointsHom (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra k T] :
    WithConv (MuNAlg k (facetDenom x) →ₐ[k] T) →*
      WithConv (chevalleyHopfAlgOver D k →ₐ[k] T) :=
  (chevalleyBaseChangePointsEquiv D k T).symm.toMonoidHom.comp
    { toFun := fun ψ => D.torusPoints T fun r =>
        (muNUnitK k (facetDenom x) ψ.ofConv) ^ facetCocharVec D x r
      map_one' := by
        simp only [muNUnitK_one, one_zpow]
        exact map_one (D.torusPoints T)
      map_mul' := fun ψ₁ ψ₂ => by
        rw [← map_mul]
        congr 1
        ext r
        simp [muNUnitK_mul, mul_zpow] }

private theorem facetMuNPointsHom_naturality (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) {T T' : Type u} [CommRing T] [Algebra k T]
    [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (ψ : WithConv (MuNAlg k (facetDenom x) →ₐ[k] T)) :
    facetMuNPointsHom k D x T' (toConv (φ.comp ψ.ofConv)) =
      toConv (φ.comp (facetMuNPointsHom k D x T ψ).ofConv) := by
  apply (chevalleyBaseChangePointsEquiv D k T').injective
  rw [chevalleyBaseChangePointsEquiv_naturality]
  simp only [facetMuNPointsHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    chevalleyPointsMap_torusPoints]
  refine congrArg (D.torusPoints T') (funext fun r => ?_)
  rw [map_zpow, muNUnitK_comp]
  rfl

/-- The coordinate `k`-Hopf algebra homomorphism `G_{D, k} →ₐc[k] k[μ_N]` dual to the facet
cocharacter `μ_N → G_{D, k}` with cocharacter vector `facetCocharVec D x`. -/
noncomputable def facetMuNHom (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    chevalleyHopfAlgOver D k →ₐc[k] MuNAlg k (facetDenom x) :=
  bialgHomOfPointsHom'
    (fun T _ _ => facetMuNPointsHom k D x T)
    (fun φ ψ => facetMuNPointsHom_naturality k D x φ ψ)

/-- On `T`-points, `facetMuNHom k D x` sends `ψ : MuNAlg k (facetDenom x) →ₐ[k] T` to the torus
element with coordinates `(muNUnitK k (facetDenom x) ψ.ofConv) ^ facetCocharVec D x r`. -/
theorem chevalleyBaseChangePointsEquiv_mapDomain_facetMuNHom (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra k T]
    (ψ : WithConv (MuNAlg k (facetDenom x) →ₐ[k] T)) :
    chevalleyBaseChangePointsEquiv D k T (BialgHom.mapDomain (facetMuNHom k D x) ψ) =
      D.torusPoints T fun r => (muNUnitK k (facetDenom x) ψ.ofConv) ^ facetCocharVec D x r := by
  have h := bialgHomOfPointsHom'_mapDomain
    (fun T _ _ => facetMuNPointsHom k D x T)
    (fun φ ψ => facetMuNPointsHom_naturality k D x φ ψ) T ψ
  change chevalleyBaseChangePointsEquiv D k T
      (BialgHom.mapDomain (bialgHomOfPointsHom' _ _) ψ) = _
  rw [h]
  simp [facetMuNPointsHom]

/-- Coordinate `k`-Hopf algebra of the centralizer `Z_{G_{D, k}}(μ_N)` of the facet cocharacter
`facetMuNHom k D x` (an `abbrev` to avoid quotient instance diamonds). -/
noncomputable abbrev facetCentralizerAlg (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : Type u :=
  chevalleyHopfAlgOver D k ⧸
    (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal

/-- **Smoothness of `facetCentralizerAlg k D x` over `k` in arbitrary characteristic.** -/
scoped instance instSmoothFacetCentralizerAlg (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    Algebra.Smooth k (facetCentralizerAlg k D x) := by
  have hfg : (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal.FG :=
    BialgHom.centralizerHopfIdeal_toIdeal_fg (facetMuNHom k D x)
  exact ⟨inferInstance, Algebra.FinitePresentation.quotient hfg⟩

/-- Evaluation at `ϖ = 0` on `k[[ϖ]] ⊗_{k[[t]]} T → T` for any `k`-algebra `T` viewed as a
`PowerSeries k`-algebra via `PowerSeries.constantCoeff`. -/
noncomputable def evZeroHom (k : Type u) [Field k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra k T] [Algebra (PowerSeries k) T]
    (hconst : ∀ a : PowerSeries k,
      algebraMap (PowerSeries k) T a = algebraMap k T (PowerSeries.constantCoeff a)) :
    (RamifiedPowerSeries k N ⊗[PowerSeries k] T) →ₐ[PowerSeries k] T :=
  let fL : RamifiedPowerSeries k N →ₐ[PowerSeries k] T :=
    { toRingHom := (algebraMap k T).comp
        ((PowerSeries.constantCoeff (R := k)).comp (ramifiedValRingEquiv k N).toRingHom)
      commutes' := fun a => by
        change algebraMap k T (PowerSeries.constantCoeff
            (ramifiedValRingEquiv k N (algebraMap (PowerSeries k) (RamifiedPowerSeries k N) a))) =
          algebraMap (PowerSeries k) T a
        rw [ramifiedValRingEquiv_apply, ramifiedVal_algebraMap, constantCoeff_powerSeriesRamify]
        exact (hconst a).symm }
  Algebra.TensorProduct.lift fL (AlgHom.id (PowerSeries k) T) (fun _ _ => Commute.all _ _)

/-- Action of `evZeroHom k N T hconst` on a pure tensor `a ⊗ₜ[PowerSeries k] b`. -/
@[simp]
theorem evZeroHom_tmul (k : Type u) [Field k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra k T] [Algebra (PowerSeries k) T]
    (hconst : ∀ a : PowerSeries k,
      algebraMap (PowerSeries k) T a = algebraMap k T (PowerSeries.constantCoeff a))
    (a : RamifiedPowerSeries k N) (b : T) :
    evZeroHom k N T hconst (a ⊗ₜ[PowerSeries k] b) =
      algebraMap k T (PowerSeries.constantCoeff a.val) * b := by
  simp [evZeroHom]

private theorem evZeroHom_comp_ramifyTwist (k : Type u) [Field k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra k T] [Algebra (PowerSeries k) T]
    (hconst : ∀ a : PowerSeries k,
      algebraMap (PowerSeries k) T a = algebraMap k T (PowerSeries.constantCoeff a))
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) :
    (evZeroHom k N T hconst).comp (ramifyTwist k N T ψ) = evZeroHom k N T hconst := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.toLinearMap_injective
    apply (ramifiedBasis k N).ext
    intro j
    simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeLeft_apply, ramifyTwist_tmul_basis, mul_one, evZeroHom_tmul]
    by_cases hj : j.1 = 0
    · rw [hj, pow_zero, mul_one]
    · have h0 : PowerSeries.constantCoeff (ramifiedBasis k N j).val = 0 := by
        rw [ramifiedBasis_apply, map_pow, PowerSeries.constantCoeff_X, zero_pow hj]
      rw [h0, map_zero, zero_mul]
  · ext b
    simp [evZeroHom_tmul]

private theorem evZeroHom_mem_centralizer (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra k T]
    (g : let _ : Algebra (PowerSeries k) T :=
        Algebra.compHom T (PowerSeries.constantCoeff (R := k))
      twistFixedSubgroup k D x T) :
    let _ : Algebra (PowerSeries k) T :=
      Algebra.compHom T (PowerSeries.constantCoeff (R := k))
    (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal ≤
      RingHom.ker ((chevalleyBaseChangePointsEquiv D k T).symm
        (chevalleyPointsMap D
          (evZeroHom k (facetDenom x) T (fun _ => rfl)).toRingHom g.1)).ofConv := by
  dsimp only
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let _ : Algebra (PowerSeries k) T := Algebra.compHom T (PowerSeries.constantCoeff (R := k))
  let _ : IsScalarTower (PowerSeries k) k T := IsScalarTower.of_algebraMap_eq' rfl
  let T' := T ⊗[k] MuNAlg k (facetDenom x)
  have hT'alg : ∀ a : PowerSeries k,
      algebraMap (PowerSeries k) T' a = algebraMap k T' (PowerSeries.constantCoeff a) := by
    intro a
    change (algebraMap k T (PowerSeries.constantCoeff a)) ⊗ₜ[k]
        (1 : MuNAlg k (facetDenom x)) =
      algebraMap k T' (PowerSeries.constantCoeff a)
    rw [Algebra.TensorProduct.algebraMap_apply]
  let p := (chevalleyBaseChangePointsEquiv D k T).symm
    (chevalleyPointsMap D (evZeroHom k (facetDenom x) T (fun _ => rfl)).toRingHom g.1)
  rw [BialgHom.centralizerHopfIdeal_le_ker_iff_commute_of_injective (facetMuNHom k D x) p
    (AlgHom.id k T') Function.injective_id, AlgHom.id_comp, AlgHom.id_comp]
  rw [commute_iff_eq]
  apply (chevalleyBaseChangePointsEquiv D k T').injective
  rw [map_mul, map_mul]
  have hL : chevalleyBaseChangePointsEquiv D k T'
      (AlgHom.mapValue (Algebra.TensorProduct.includeLeft (R := k) (S := k)
        (A := T) (B := MuNAlg k (facetDenom x))) p) =
      chevalleyPointsMap D
        (Algebra.TensorProduct.includeLeft (R := k) (S := k)
          (A := T) (B := MuNAlg k (facetDenom x))).toRingHom
        (chevalleyPointsMap D (evZeroHom k (facetDenom x) T (fun _ => rfl)).toRingHom g.1) := by
    have hnat := chevalleyBaseChangePointsEquiv_naturality D k
      (Algebra.TensorProduct.includeLeft (R := k) (S := k)
        (A := T) (B := MuNAlg k (facetDenom x))) p
    rw [MulEquiv.apply_symm_apply] at hnat
    rw [AlgHom.mapValue_apply]
    exact hnat
  have hR : chevalleyBaseChangePointsEquiv D k T'
      (BialgHom.mapDomain (facetMuNHom k D x)
        (toConv (Algebra.TensorProduct.includeRight (R := k)
          (A := T) (B := MuNAlg k (facetDenom x))))) =
      D.torusPoints T' fun r =>
        (muNUnitK k (facetDenom x) (Algebra.TensorProduct.includeRight (R := k) (A := T)
          (B := MuNAlg k (facetDenom x)))) ^ facetCocharVec D x r :=
    chevalleyBaseChangePointsEquiv_mapDomain_facetMuNHom k D x T' _
  rw [hL, hR]
  let incL_k : T →ₐ[PowerSeries k] T' :=
    { toRingHom :=
        (Algebra.TensorProduct.includeLeft (R := k) (S := k)
          (A := T) (B := MuNAlg k (facetDenom x))).toRingHom
      commutes' := fun a => by
        rw [hT'alg]
        change (algebraMap k T (PowerSeries.constantCoeff a)) ⊗ₜ[k]
            (1 : MuNAlg k (facetDenom x)) =
          algebraMap k T' (PowerSeries.constantCoeff a)
        rw [Algebra.TensorProduct.algebraMap_apply] }
  let muOToK : MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T' :=
    let gM : MuNChar (facetDenom x) →* T' :=
      (Algebra.TensorProduct.includeRight (R := k)
        (A := T) (B := MuNAlg k (facetDenom x))).toMonoidHom.comp
          (MonoidAlgebra.of k (MuNChar (facetDenom x)))
    { toRingHom := MonoidAlgebra.liftNCRingHom
        ((algebraMap k T').comp (PowerSeries.constantCoeff (R := k))) gM
        (fun _ _ => Commute.all _ _)
      commutes' := fun a => by
        rw [hT'alg]
        change MonoidAlgebra.liftNCRingHom _ _ _ (MonoidAlgebra.single 1 a) =
          algebraMap k T' (PowerSeries.constantCoeff a)
        rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
        rfl }
  let φ : (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) (facetDenom x)) →ₐ[PowerSeries k] T' :=
    Algebra.TensorProduct.lift incL_k muOToK (fun _ _ => Commute.all _ _)
  have hfix := (mem_twistFixedSubgroup_iff k D x T g.1).mp g.2
  have hpush := congrArg
    (chevalleyPointsMap D (Algebra.TensorProduct.lTensor
      (S := RamifiedPowerSeries k (facetDenom x))
      (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom)
    hfix
  have hnat_tw := twistAct_natural k D x φ
    (Algebra.TensorProduct.includeRight (R := PowerSeries k)
      (A := T) (B := MuNAlg (PowerSeries k) (facetDenom x)))
    (chevalleyPointsMap D (Algebra.TensorProduct.lTensor
      (S := RamifiedPowerSeries k (facetDenom x)) (RamifiedPowerSeries k (facetDenom x))
      (Algebra.TensorProduct.includeLeft (R := PowerSeries k) (S := PowerSeries k)
        (A := T) (B := MuNAlg (PowerSeries k) (facetDenom x)))).toRingHom
      g.1)
  rw [hnat_tw] at hpush
  have hφ_incR : φ.comp (Algebra.TensorProduct.includeRight (R := PowerSeries k)
      (A := T) (B := MuNAlg (PowerSeries k) (facetDenom x))) = muOToK := by
    ext a; simp [φ]
  have hcomp_lT : chevalleyPointsMap D (Algebra.TensorProduct.lTensor
        (S := RamifiedPowerSeries k (facetDenom x))
        (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom
      (chevalleyPointsMap D (Algebra.TensorProduct.lTensor
        (S := RamifiedPowerSeries k (facetDenom x)) (RamifiedPowerSeries k (facetDenom x))
        (Algebra.TensorProduct.includeLeft (R := PowerSeries k) (S := PowerSeries k)
          (A := T) (B := MuNAlg (PowerSeries k) (facetDenom x)))).toRingHom
        g.1) =
      chevalleyPointsMap D (Algebra.TensorProduct.lTensor
        (S := RamifiedPowerSeries k (facetDenom x))
        (RamifiedPowerSeries k (facetDenom x)) incL_k).toRingHom g.1 := by
    rw [← MonoidHom.comp_apply, ← chevalleyPointsMap_comp]
    refine congrArg (fun ψ => chevalleyPointsMap D ψ g.1) (RingHom.ext fun z => ?_)
    induction z using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add] at hu hv ⊢
      rw [hu, hv]
    | tmul a b => simp [φ]
  rw [hcomp_lT, hφ_incR] at hpush
  have hev := congrArg
    (chevalleyPointsMap D (evZeroHom k (facetDenom x) T' hT'alg).toRingHom) hpush
  rw [twistAct_apply, map_mul, map_mul, map_inv] at hev
  have hvanish : chevalleyPointsMap D (evZeroHom k (facetDenom x) T' hT'alg).toRingHom
      (chevalleyPointsMap D (ramifyTwist k (facetDenom x) T' muOToK).toRingHom
        (chevalleyPointsMap D
          (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
            (RamifiedPowerSeries k (facetDenom x)) incL_k).toRingHom g.1)) =
      chevalleyPointsMap D (evZeroHom k (facetDenom x) T' hT'alg).toRingHom
        (chevalleyPointsMap D
          (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
            (RamifiedPowerSeries k (facetDenom x)) incL_k).toRingHom g.1) := by
    rw [← MonoidHom.comp_apply, ← chevalleyPointsMap_comp]
    exact congrArg (fun ψ => chevalleyPointsMap D ψ _)
      (congrArg AlgHom.toRingHom (evZeroHom_comp_ramifyTwist k (facetDenom x) T' hT'alg muOToK))
  rw [hvanish] at hev
  have hev_g : chevalleyPointsMap D (evZeroHom k (facetDenom x) T' hT'alg).toRingHom
      (chevalleyPointsMap D (Algebra.TensorProduct.lTensor
        (S := RamifiedPowerSeries k (facetDenom x))
        (RamifiedPowerSeries k (facetDenom x)) incL_k).toRingHom g.1) =
      chevalleyPointsMap D
        (Algebra.TensorProduct.includeLeft (R := k) (S := k)
          (A := T) (B := MuNAlg k (facetDenom x))).toRingHom
        (chevalleyPointsMap D (evZeroHom k (facetDenom x) T (fun _ => rfl)).toRingHom g.1) := by
    rw [← MonoidHom.comp_apply, ← chevalleyPointsMap_comp, ← MonoidHom.comp_apply,
      ← chevalleyPointsMap_comp]
    refine congrArg (fun ψ => chevalleyPointsMap D ψ g.1) (RingHom.ext fun z => ?_)
    induction z using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hu hv ⊢
      rw [map_add, map_add, map_add, map_add, hu, hv]
    | tmul a b =>
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [ramified_lTensor_tmul'', evZeroHom_tmul, evZeroHom_tmul, map_mul, AlgHom.commutes]
      rfl
  have hev_δ : chevalleyPointsMap D (evZeroHom k (facetDenom x) T' hT'alg).toRingHom
      (facetTorusAt k D x T' muOToK) =
      D.torusPoints T' fun r =>
        (muNUnitK k (facetDenom x) (Algebra.TensorProduct.includeRight (R := k) (A := T)
          (B := MuNAlg k (facetDenom x)))) ^ facetCocharVec D x r := by
    rw [facetTorusAt_def, chevalleyPointsMap_torusPoints]
    refine congrArg (D.torusPoints T') (funext fun r => ?_)
    rw [map_zpow]
    congr 1
    apply Units.ext
    simp only [Units.coe_map, muNUnit_val, muNUnitK_val]
    change evZeroHom k (facetDenom x) T' hT'alg
        ((1 : RamifiedPowerSeries k (facetDenom x)) ⊗ₜ[PowerSeries k]
          muOToK (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (facetDenom x))) 1)) = _
    rw [evZeroHom_tmul, ramifiedVal_one, map_one, map_one, one_mul]
    simp [muOToK, MonoidAlgebra.liftNCRingHom_single]
    rfl
  rw [hev_g, hev_δ] at hev
  have := congrArg (fun z => (D.torusPoints T' fun r =>
      (muNUnitK k (facetDenom x) (Algebra.TensorProduct.includeRight (R := k) (A := T)
        (B := MuNAlg k (facetDenom x)))) ^ facetCocharVec D x r) * z) hev
  simpa [mul_assoc] using this

private noncomputable def specialMapToG (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra k T] :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    WithConv ((k ⊗[PowerSeries k] weilFixedAlg k D x) →ₐ[k] T) →*
      WithConv (chevalleyHopfAlgOver D k →ₐ[k] T) :=
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let _ : Algebra (PowerSeries k) T := Algebra.compHom T (PowerSeries.constantCoeff (R := k))
  let _ : IsScalarTower (PowerSeries k) k T := IsScalarTower.of_algebraMap_eq' rfl
  (chevalleyBaseChangePointsEquiv D k T).symm.toMonoidHom.comp <|
    (chevalleyPointsMap D (evZeroHom k (facetDenom x) T (fun _ => rfl)).toRingHom).comp <|
      (twistFixedSubgroup k D x T).subtype.comp <|
        (weilFixedPointsEquiv k D x T).toMonoidHom.comp
          (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := k)
            (A := weilFixedAlg k D x) (R := T)).symm.toMonoidHom

private theorem specialMapToG_ker (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra k T]
    (p : let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      WithConv ((k ⊗[PowerSeries k] weilFixedAlg k D x) →ₐ[k] T)) :
    (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal ≤
      RingHom.ker (specialMapToG k D x T p).ofConv :=
  evZeroHom_mem_centralizer k D x T _

private noncomputable def specialToCentralizerPointsHom (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra k T] :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    WithConv ((k ⊗[PowerSeries k] weilFixedAlg k D x) →ₐ[k] T) →*
      WithConv (facetCentralizerAlg k D x →ₐ[k] T) :=
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let I := (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal
  { toFun := fun p =>
      toConv (Ideal.Quotient.liftₐ I (specialMapToG k D x T p).ofConv fun y hy =>
        RingHom.mem_ker.mp (specialMapToG_ker k D x T p hy))
    map_one' := by
      apply WithConv.ofConv_injective
      apply Ideal.Quotient.algHom_ext k
      rw [ofConv_toConv, Ideal.Quotient.liftₐ_comp, map_one]
      apply DFunLike.ext
      intro a
      simp [AlgHom.convOne_apply]
    map_mul' := fun p₁ p₂ => by
      apply WithConv.ofConv_injective
      apply Ideal.Quotient.algHom_ext k
      let qB := Bialgebra.Quotient.mkBialgHom (R := k) I
      have hq : ∀ q : WithConv (facetCentralizerAlg k D x →ₐ[k] T),
          q.ofConv.comp (Ideal.Quotient.mkₐ k I) = (BialgHom.mapDomain qB q).ofConv := fun q => by
        apply DFunLike.ext
        intro a
        exact (BialgHom.mapDomain_apply_apply qB q a).symm
      rw [ofConv_toConv, Ideal.Quotient.liftₐ_comp, map_mul, hq, map_mul]
      apply congrArg WithConv.ofConv
      congr 1
      · apply WithConv.ofConv_injective
        exact (Ideal.Quotient.liftₐ_comp I
          (specialMapToG k D x T p₁).ofConv _).symm.trans (hq _)
      · apply WithConv.ofConv_injective
        exact (Ideal.Quotient.liftₐ_comp I
          (specialMapToG k D x T p₂).ofConv _).symm.trans (hq _) }

private theorem specialToCentralizerPointsHom_comp_mk (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra k T]
    (p : let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      WithConv ((k ⊗[PowerSeries k] weilFixedAlg k D x) →ₐ[k] T)) :
    (specialToCentralizerPointsHom k D x T p).ofConv.comp
        (Ideal.Quotient.mkₐ k (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal) =
      (specialMapToG k D x T p).ofConv := by
  change (Ideal.Quotient.liftₐ _ _ _).comp _ = _
  exact Ideal.Quotient.liftₐ_comp _ _ _

private theorem specialToCentralizerPointsHom_naturality (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) {T T' : Type u} [CommRing T] [Algebra k T]
    [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (p : let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      WithConv ((k ⊗[PowerSeries k] weilFixedAlg k D x) →ₐ[k] T)) :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    specialToCentralizerPointsHom k D x T' (toConv (φ.comp p.ofConv)) =
      toConv (φ.comp (specialToCentralizerPointsHom k D x T p).ofConv) := by
  dsimp only
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let _ : Algebra (PowerSeries k) T := Algebra.compHom T (PowerSeries.constantCoeff (R := k))
  let _ : IsScalarTower (PowerSeries k) k T := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra (PowerSeries k) T' := Algebra.compHom T' (PowerSeries.constantCoeff (R := k))
  let _ : IsScalarTower (PowerSeries k) k T' := IsScalarTower.of_algebraMap_eq' rfl
  apply WithConv.ofConv_injective
  apply Ideal.Quotient.algHom_ext k
  rw [ofConv_toConv, AlgHom.comp_assoc, specialToCentralizerPointsHom_comp_mk,
    specialToCentralizerPointsHom_comp_mk]
  have hEq : specialMapToG k D x T' (toConv (φ.comp p.ofConv)) =
      toConv (φ.comp (specialMapToG k D x T p).ofConv) := by
    apply (chevalleyBaseChangePointsEquiv D k T').injective
    rw [chevalleyBaseChangePointsEquiv_naturality]
    dsimp only [specialMapToG]
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Subgroup.coe_subtype, MulEquiv.apply_symm_apply]
    let φO : T →ₐ[PowerSeries k] T' :=
      { toRingHom := φ.toRingHom
        commutes' := fun a => by
          change φ (algebraMap k T (PowerSeries.constantCoeff a)) =
            algebraMap k T' (PowerSeries.constantCoeff a)
          exact φ.commutes _ }
    have hbc : (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := k)
        (A := weilFixedAlg k D x) (R := T')).symm (toConv (φ.comp p.ofConv)) =
        toConv (φO.comp ((AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := k)
          (A := weilFixedAlg k D x) (R := T)).symm p).ofConv) := by
      apply WithConv.ofConv_injective
      ext a
      simp [φO]
    rw [hbc, weilFixedPointsEquiv_naturality k D x φO, ← MonoidHom.comp_apply,
      ← chevalleyPointsMap_comp, ← MonoidHom.comp_apply, ← chevalleyPointsMap_comp]
    refine congrArg (fun ψ => chevalleyPointsMap D ψ _) (RingHom.ext fun z => ?_)
    induction z using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hu hv ⊢
      rw [map_add, map_add, map_add, map_add, hu, hv]
    | tmul a b =>
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [ramified_lTensor_tmul'', evZeroHom_tmul, evZeroHom_tmul, map_mul, φ.commutes]
      rfl
  exact congrArg WithConv.ofConv hEq

/-- **Special fiber morphism to the smooth centralizer**: canonical `k`-Hopf algebra homomorphism
`facetCentralizerAlg k D x →ₐc[k] k ⊗[PowerSeries k] weilFixedAlg k D x`. -/
noncomputable def weilFixedSpecialToCentralizer (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    facetCentralizerAlg k D x →ₐc[k] (k ⊗[PowerSeries k] weilFixedAlg k D x) :=
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  bialgHomOfPointsHom'
    (fun T _ _ => specialToCentralizerPointsHom k D x T)
    (fun φ p => specialToCentralizerPointsHom_naturality k D x φ p)

/-- **Specialization compatibility**: pulling back `powerSeriesSpecializeHom f` along
`weilFixedSpecialToCentralizer` corresponds to reduction modulo `ϖ` of the `PowerSeries k`-point
associated to `f`. -/
theorem weilFixedSpecialToCentralizer_specialize (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (f : weilFixedAlg k D x →ₐ[PowerSeries k] PowerSeries k) :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    chevalleyBaseChangePointsEquiv D k k
        (toConv (((powerSeriesSpecializeHom k (weilFixedAlg k D x) f).comp
          (weilFixedSpecialToCentralizer k D x).toAlgHom).comp
            (Ideal.Quotient.mkₐ k
              (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal))) =
      chevalleyPointsMap D (PowerSeries.constantCoeff (R := k))
        (chevalleyPointsMap D (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).toRingHom
          (weilFixedPointsEquiv k D x (PowerSeries k) (toConv f)).1) := by
  dsimp only
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let I := (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal
  let sp := powerSeriesSpecializeHom k (weilFixedAlg k D x) f
  have hdom : toConv ((sp.comp (weilFixedSpecialToCentralizer k D x).toAlgHom).comp
      (Ideal.Quotient.mkₐ k I)) = specialMapToG k D x k (toConv sp) := by
    have h := bialgHomOfPointsHom'_mapDomain
      (fun T _ _ => specialToCentralizerPointsHom k D x T)
      (fun φ p => specialToCentralizerPointsHom_naturality k D x φ p) k (toConv sp)
    apply WithConv.ofConv_injective
    rw [← specialToCentralizerPointsHom_comp_mk k D x k (toConv sp)]
    apply DFunLike.ext
    intro a
    change sp ((weilFixedSpecialToCentralizer k D x) (Ideal.Quotient.mk I a)) = _
    have ha := congrArg (fun q => q.ofConv (Ideal.Quotient.mk I a)) h
    rw [BialgHom.mapDomain_apply_apply] at ha
    exact ha
  rw [hdom]
  dsimp only [specialMapToG]
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Subgroup.coe_subtype, MulEquiv.apply_symm_apply]
  let instOk : Algebra (PowerSeries k) k :=
    Algebra.compHom k (PowerSeries.constantCoeff (R := k))
  let instTowerk : IsScalarTower (PowerSeries k) k k := IsScalarTower.of_algebraMap_eq' rfl
  let cHom : @AlgHom (PowerSeries k) (PowerSeries k) k _ _ _ _ instOk :=
    { toRingHom := PowerSeries.constantCoeff (R := k)
      commutes' := fun _ => rfl }
  have hsp : (@AlgHom.baseChangePointsMulEquiv (PowerSeries k) k (weilFixedAlg k D x) k
      _ _ _ _ _ _ _ instOk instTowerk).symm (toConv sp) =
      toConv (cHom.comp f) := by
    apply WithConv.ofConv_injective
    ext a
    change sp ((1 : k) ⊗ₜ[PowerSeries k] a) = PowerSeries.constantCoeff (f a)
    exact powerSeriesSpecializeHom_one_tmul k (weilFixedAlg k D x) f a
  rw [hsp]
  have hnat := @weilFixedPointsEquiv_naturality t ht k _ D x (PowerSeries k) k _ _ _ instOk
    cHom (toConv f)
  rw [ofConv_toConv] at hnat
  rw [hnat, ← MonoidHom.comp_apply, ← chevalleyPointsMap_comp, ← MonoidHom.comp_apply,
    ← chevalleyPointsMap_comp]
  refine congrArg (fun ψ => chevalleyPointsMap D ψ _) (RingHom.ext fun z => ?_)
  induction z using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add] at hu hv ⊢
    rw [hu, hv]
  | tmul a b =>
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.toRingHom_eq_coe]
    rw [ramified_lTensor_tmul'', evZeroHom_tmul, ramifiedPowerSeriesRidRingEquiv_tmul,
      map_mul, constantCoeff_powerSeriesRamify]
    change PowerSeries.constantCoeff a.val * PowerSeries.constantCoeff b =
      PowerSeries.constantCoeff b * PowerSeries.constantCoeff a.val
    rw [mul_comm]

end SpecialFiber

end AlgebraicGeometry.Parahoric
