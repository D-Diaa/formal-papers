/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.Dilatation
public import PaperLib.AlgebraicGeometry.ParahoricFlag.RamifiedWeil

/-!
# Generic Fiber and Integral Points of `weilFixedAlg`

For a field `k`, a Chevalley datum `D`, and a rational point `x : Fin t.rank → ℚ` of denominator
`N = facetDenom x`, this module establishes the generic-fiber isomorphism and integral-points
characterization of the smooth `PowerSeries k`-Hopf algebra `weilFixedAlg k D x`:

1. **Generic fiber isomorphism** (`weilFixedGenericFiberEquiv`):
   `LaurentSeries k ⊗[PowerSeries k] weilFixedAlg k D x ≃ₐc[LaurentSeries k] G_{D, k((t))}`
   constructed via twisted conjugation `h ↦ δ_ϖ * (1 ⊗ h) * δ_ϖ⁻¹`.
2. **Integral points characterization** (`weilFixed_integral_lift_iff`):
   a `LaurentSeries k`-point `h ∈ D.points (LaurentSeries k)` lifts to a `PowerSeries k`-point of
   `weilFixedAlg k D x` if and only if `facetConjMap k D x h ∈ (powerSeriesPointsMap k D).range`.

## Main declarations

- `chevalleyHopfAlgOver`, `instSmoothChevalleyHopfAlgOver`, `chevalleyBaseChangePointsEquiv`,
  `chevalleyBaseChangePointsEquiv_naturality`: bundled base-changed Chevalley Hopf algebra, its
  smoothness, and functorial `T`-point identification.
- `genericTorusShift`, `genericTwistEquiv`, `weilFixedGenericFiberEquiv`,
  `weilFixedGenericFiberEquiv_points_K`: generic torus shift, twisted-conjugation equivalence, and
  generic-fiber Hopf algebra isomorphism.
- `ramifiedLaurentHom`, `ramifiedLaurentHom_injective`,
  `chevalleyPointsMap_ramifiedLaurentHom_genericTwistEquiv`, `ramifiedPowerSeriesRidRingEquiv`,
  `ramifiedLaurentHom_lTensor_ofId`, `weilFixed_integral_lift_rid`,
  `weilFixed_integral_lift_iff`: compatibility with `facetConjMap` and integral-points criterion.
-/

public section

open CategoryTheory Multiplicative TensorProduct WithConv TauCeti TauCeti.DynkinType

namespace AlgebraicGeometry.Parahoric

universe u

variable {t : DynkinType} {ht : t.Valid}

/-! ### 1. Abstract Yoneda Helpers and Base-Changed Chevalley Points -/

section YonedaHelpers

private noncomputable def bialgHomOfPointsHom {R H₁ H₂ : Type u} [CommRing R]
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
    have ha := AlgHom.congr_fun h' a
    exact ha.symm
  { toLinearMap := fAlg.toLinearMap
    counit_comp := hcounit
    map_comp_comul := hcomul
    map_one' := fAlg.map_one
    map_mul' := fAlg.map_mul }

private theorem bialgHomOfPointsHom_mapDomain {R H₁ H₂ : Type u} [CommRing R]
    [CommRing H₁] [HopfAlgebra R H₁] [CommRing H₂] [HopfAlgebra R H₂]
    (Φ : ∀ (T : Type u) [CommRing T] [Algebra R T],
      WithConv (H₁ →ₐ[R] T) →* WithConv (H₂ →ₐ[R] T))
    (hnat : ∀ {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (φ : T →ₐ[R] T') (p : WithConv (H₁ →ₐ[R] T)),
      Φ T' (toConv (φ.comp p.ofConv)) = toConv (φ.comp (Φ T p).ofConv))
    (T : Type u) [CommRing T] [Algebra R T] (p : WithConv (H₁ →ₐ[R] T)) :
    BialgHom.mapDomain (bialgHomOfPointsHom Φ hnat) p = Φ T p := by
  have h := hnat p.ofConv (toConv (AlgHom.id R H₁))
  rw [ofConv_toConv, AlgHom.comp_id, toConv_ofConv] at h
  rw [h]
  apply WithConv.ofConv_injective
  ext a
  rw [BialgHom.mapDomain_apply_apply]
  rfl

private noncomputable def bialgEquivOfPointsMulEquiv {R H₁ H₂ : Type u} [CommRing R]
    [CommRing H₁] [HopfAlgebra R H₁] [CommRing H₂] [HopfAlgebra R H₂]
    (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
      WithConv (H₁ →ₐ[R] T) ≃* WithConv (H₂ →ₐ[R] T))
    (hnat : ∀ {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (φ : T →ₐ[R] T') (p : WithConv (H₁ →ₐ[R] T)),
      e T' (toConv (φ.comp p.ofConv)) = toConv (φ.comp (e T p).ofConv)) :
    H₁ ≃ₐc[R] H₂ :=
  let Φ : ∀ (T : Type u) [CommRing T] [Algebra R T],
      WithConv (H₁ →ₐ[R] T) →* WithConv (H₂ →ₐ[R] T) := fun T _ _ => (e T).toMonoidHom
  let Ψ : ∀ (T : Type u) [CommRing T] [Algebra R T],
      WithConv (H₂ →ₐ[R] T) →* WithConv (H₁ →ₐ[R] T) :=
    fun T _ _ => (e T).symm.toMonoidHom
  have hΦ : ∀ {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (φ : T →ₐ[R] T') (p : WithConv (H₁ →ₐ[R] T)),
      Φ T' (toConv (φ.comp p.ofConv)) = toConv (φ.comp (Φ T p).ofConv) := fun φ p => hnat φ p
  have hΨ : ∀ {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (φ : T →ₐ[R] T') (q : WithConv (H₂ →ₐ[R] T)),
      Ψ T' (toConv (φ.comp q.ofConv)) = toConv (φ.comp (Ψ T q).ofConv) :=
    fun φ q => by
      apply (e _).injective
      change (e _) ((e _).symm (toConv (φ.comp q.ofConv))) =
        (e _) (toConv (φ.comp ((e _).symm q).ofConv))
      rw [MulEquiv.apply_symm_apply, hnat, MulEquiv.apply_symm_apply]
  let f : H₂ →ₐc[R] H₁ := bialgHomOfPointsHom Φ hΦ
  let g : H₁ →ₐc[R] H₂ := bialgHomOfPointsHom Ψ hΨ
  BialgEquiv.ofBialgHom g f
    (by
      apply BialgHom.ext
      intro a
      have h1 : BialgHom.mapDomain (g.comp f) (toConv (AlgHom.id R H₂)) =
          toConv (AlgHom.id R H₂) := by
        rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
        have hg := bialgHomOfPointsHom_mapDomain Ψ hΨ H₂ (toConv (AlgHom.id R H₂))
        have hf := bialgHomOfPointsHom_mapDomain Φ hΦ H₂ (Ψ H₂ (toConv (AlgHom.id R H₂)))
        change (bialgHomOfPointsHom Φ hΦ).mapDomain
            ((bialgHomOfPointsHom Ψ hΨ).mapDomain (toConv (AlgHom.id R H₂))) = _
        rw [hg, hf]
        exact (e H₂).apply_symm_apply (toConv (AlgHom.id R H₂))
      have h := congrArg (fun p : WithConv (H₂ →ₐ[R] H₂) => p.ofConv a) h1
      rw [BialgHom.mapDomain_apply_apply] at h
      exact h)
    (by
      apply BialgHom.ext
      intro a
      have h1 : BialgHom.mapDomain (f.comp g) (toConv (AlgHom.id R H₁)) =
          toConv (AlgHom.id R H₁) := by
        rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
        have hf := bialgHomOfPointsHom_mapDomain Φ hΦ H₁ (toConv (AlgHom.id R H₁))
        have hg := bialgHomOfPointsHom_mapDomain Ψ hΨ H₁ (Φ H₁ (toConv (AlgHom.id R H₁)))
        change (bialgHomOfPointsHom Ψ hΨ).mapDomain
            ((bialgHomOfPointsHom Φ hΦ).mapDomain (toConv (AlgHom.id R H₁))) = _
        rw [hf, hg]
        exact (e H₁).symm_apply_apply (toConv (AlgHom.id R H₁))
      have h := congrArg (fun p : WithConv (H₁ →ₐ[R] H₁) => p.ofConv a) h1
      rw [BialgHom.mapDomain_apply_apply] at h
      exact h)

private theorem bialgEquivOfPointsMulEquiv_symm_mapDomain {R H₁ H₂ : Type u} [CommRing R]
    [CommRing H₁] [HopfAlgebra R H₁] [CommRing H₂] [HopfAlgebra R H₂]
    (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
      WithConv (H₁ →ₐ[R] T) ≃* WithConv (H₂ →ₐ[R] T))
    (hnat : ∀ {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (φ : T →ₐ[R] T') (p : WithConv (H₁ →ₐ[R] T)),
      e T' (toConv (φ.comp p.ofConv)) = toConv (φ.comp (e T p).ofConv))
    (T : Type u) [CommRing T] [Algebra R T] (p : WithConv (H₁ →ₐ[R] T)) :
    BialgHom.mapDomain (bialgEquivOfPointsMulEquiv e hnat).symm.toBialgHom p = e T p :=
  bialgHomOfPointsHom_mapDomain (fun S _ _ => (e S).toMonoidHom)
    (fun φ q => hnat φ q) T p

/-- Base change of `chevalleyHopfAlg D` to any commutative ring `R`, kept as a bundled
`CommHopfAlgCat R` object so its Hopf algebra instance is taken from the bundle (avoiding the
`HahnSeries.powerSeriesAlgebra` diamond on `LaurentSeries k`). -/
noncomputable def chevalleyHopfAlgOver (D : t.ChevalleyDatum ht) (R : Type u) [CommRing R] :
    _root_.CommHopfAlgCat.{u} R :=
  TauCeti.CommHopfAlgCat.baseChange (K := R) (chevalleyHopfAlg D)

/-- Unfolding identity expressing `chevalleyHopfAlgOver D R` as the base change of
`chevalleyHopfAlg D` along `ℤ → R`. -/
theorem chevalleyHopfAlgOver_def (D : t.ChevalleyDatum ht) (R : Type u) [CommRing R] :
    chevalleyHopfAlgOver D R =
      TauCeti.CommHopfAlgCat.baseChange (K := R) (chevalleyHopfAlg D) := by rfl

private theorem smooth_baseChange_commHopfAlgCat' {R : Type} [CommRing R]
    (H : _root_.CommHopfAlgCat.{0} R) (S : Type u) [CommRing S] [Algebra R S]
    [Algebra.Smooth R H] :
    Algebra.Smooth S (TauCeti.CommHopfAlgCat.baseChange (K := S) H) := by
  have hbase : Algebra.Smooth S (S ⊗[R] H) := Algebra.Smooth.baseChange R H S
  exact Algebra.Smooth.of_equiv (_root_.CommHopfAlgCat.baseChangeAlgEquiv (K := S) H).symm

/-- Smoothness of `chevalleyHopfAlgOver D R` over any commutative ring `R`. -/
instance instSmoothChevalleyHopfAlgOver (D : t.ChevalleyDatum ht) (R : Type u) [CommRing R] :
    Algebra.Smooth R (chevalleyHopfAlgOver D R) :=
  smooth_baseChange_commHopfAlgCat' (chevalleyHopfAlg D) R

/-- Identification of `T`-points of the base-changed Chevalley Hopf algebra
`chevalleyHopfAlgOver D R` with `D.points T`. -/
noncomputable def chevalleyBaseChangePointsEquiv (D : t.ChevalleyDatum ht)
    (R : Type u) [CommRing R] (T : Type u) [CommRing T] [Algebra R T] :
    WithConv (chevalleyHopfAlgOver D R →ₐ[R] T) ≃*
      D.points T :=
  (TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv (k := ℤ) (K := R)
      (A := CommAlgCat.of R T) (chevalleyHopfAlg D)).trans
    (D.pointsPresentation
      (CommAlgCat.restrictScalarsObj (algebraMap ℤ R) (CommAlgCat.of R T))).mulEquiv

/-- Expresses `chevalleyBaseChangePointsEquiv D R T` directly via
`TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv` and `D.pointsPresentation` after transporting
along `chevalleyHopfAlgOver_def D R`. -/
theorem chevalleyBaseChangePointsEquiv_eq_baseChange (D : t.ChevalleyDatum ht)
    (R : Type u) [CommRing R] (T : Type u) [CommRing T] [Algebra R T]
    (p : WithConv (chevalleyHopfAlgOver D R →ₐ[R] T)) :
    chevalleyBaseChangePointsEquiv D R T p =
      ((TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv (k := ℤ) (K := R)
          (A := CommAlgCat.of R T) (chevalleyHopfAlg D)).trans
        (D.pointsPresentation
          (CommAlgCat.restrictScalarsObj (algebraMap ℤ R) (CommAlgCat.of R T))).mulEquiv)
        (BialgHom.mapDomain (eqToIso (chevalleyHopfAlgOver_def D R)).inv.hom p) := by
  let p' : WithConv
      ((TauCeti.CommHopfAlgCat.baseChange (K := R) (chevalleyHopfAlg D) : Type u) →ₐ[R] T) := p
  have hid : BialgHom.mapDomain (eqToIso (chevalleyHopfAlgOver_def D R)).inv.hom p = p' := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    rw [BialgHom.mapDomain_apply_apply]
    change p'.ofConv ((eqToHom (rfl :
      TauCeti.CommHopfAlgCat.baseChange (K := R) (chevalleyHopfAlg D) =
      TauCeti.CommHopfAlgCat.baseChange (K := R) (chevalleyHopfAlg D))).hom x) = p'.ofConv x
    rw [eqToHom_refl]
    rfl
  rw [hid]
  rfl

/-- Naturality of `chevalleyBaseChangePointsEquiv D R` with respect to `R`-algebra homomorphisms
`φ : T →ₐ[R] T'`. -/
theorem chevalleyBaseChangePointsEquiv_naturality (D : t.ChevalleyDatum ht)
    (R : Type u) [CommRing R] {T T' : Type u} [CommRing T] [Algebra R T]
    [CommRing T'] [Algebra R T'] (φ : T →ₐ[R] T')
    (p : WithConv (chevalleyHopfAlgOver D R →ₐ[R] T)) :
    chevalleyBaseChangePointsEquiv D R T' (toConv (φ.comp p.ofConv)) =
      chevalleyPointsMap D φ.toRingHom (chevalleyBaseChangePointsEquiv D R T p) := by
  let A : CommAlgCat.{u} ℤ := CommAlgCat.restrictScalarsObj (algebraMap ℤ R) (CommAlgCat.of R T)
  let B : CommAlgCat.{u} ℤ :=
    CommAlgCat.restrictScalarsObj (algebraMap ℤ R) (CommAlgCat.of R T')
  apply (D.pointsPresentation B).mulEquiv.symm.injective
  apply WithConv.ofConv_injective
  apply DFunLike.ext
  intro h
  rw [pointsPresentation_mulEquiv_symm_map D (A := A) (B := B)]
  let p' : WithConv
      ((TauCeti.CommHopfAlgCat.baseChange (K := R) (chevalleyHopfAlg D) : Type u) →ₐ[R] T) := p
  have h1 : (D.pointsPresentation B).mulEquiv.symm
      (chevalleyBaseChangePointsEquiv D R T' (toConv (φ.comp p.ofConv))) =
      TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv (k := ℤ) (K := R)
        (A := CommAlgCat.of R T') (chevalleyHopfAlg D) (toConv (φ.comp p'.ofConv)) :=
    (D.pointsPresentation B).mulEquiv.symm_apply_apply _
  have h2 : (D.pointsPresentation A).mulEquiv.symm (chevalleyBaseChangePointsEquiv D R T p) =
      TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv (k := ℤ) (K := R)
        (A := CommAlgCat.of R T) (chevalleyHopfAlg D) p' :=
    (D.pointsPresentation A).mulEquiv.symm_apply_apply _
  rw [h1, h2, TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv_apply_apply,
    TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv_apply_apply]
  rfl

private theorem mem_points_of_injective_map' {D : t.ChevalleyDatum ht}
    {A B : Type u} [CommRing A] [CommRing B] {φ : A →+* B} (hφ : Function.Injective φ)
    {g₀ : Matrix.GeneralLinearGroup (Fin D.dim) A}
    (hg : Matrix.GeneralLinearGroup.map φ g₀ ∈ D.points B) :
    g₀ ∈ D.points A := by
  rw [D.mem_points_iff]
  intro y hy
  apply hφ
  rw [map_zero]
  have hnat := congrArg (fun p => p.ofConv y)
    (GeneralLinear.mapValue_pointsMulEquiv_symm_apply D.dim φ.toIntAlgHom g₀)
  rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply] at hnat
  exact hnat.trans ((D.mem_points_iff B _).mp hg y hy)

private theorem powerSeriesPointsMap_eq_chevalleyPointsMap (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (g : D.points (PowerSeries k)) :
    powerSeriesPointsMap k D g = chevalleyPointsMap D (HahnSeries.ofPowerSeries ℤ k) g :=
  Subtype.ext (by rw [coe_powerSeriesPointsMap, coe_chevalleyPointsMap])

private theorem ramified_lTensor_tmul' (k : Type u) [CommRing k] (N : ℕ+)
    {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T']
    (φ : T →ₐ[PowerSeries k] T') (a : RamifiedPowerSeries k N) (b : T) :
    Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k N) (RamifiedPowerSeries k N) φ
        (a ⊗ₜ[PowerSeries k] b) =
      a ⊗ₜ[PowerSeries k] φ b := by
  simp

end YonedaHelpers

/-! ### 2. Generic Fiber Isomorphism `weilFixedGenericFiberEquiv` -/

section GenericFiber

private theorem ramifyTwist_X_tmul_one (k : Type u) [CommRing k] (N : ℕ+)
    (S : Type u) [CommRing S] [Algebra (PowerSeries k) S]
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] S) :
    ramifyTwist k N S ψ
        ((⟨PowerSeries.X⟩ : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] (1 : S)) =
      ((⟨PowerSeries.X⟩ : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] (1 : S)) *
        ((1 : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] ((muNUnit k N ψ : Sˣ) : S)) := by
  have hmul : ((⟨PowerSeries.X⟩ : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] (1 : S)) *
      ((1 : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] ((muNUnit k N ψ : Sˣ) : S)) =
      (⟨PowerSeries.X⟩ : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k]
        ((muNUnit k N ψ : Sˣ) : S) := by
    have h := Algebra.TensorProduct.tmul_mul_tmul (R := PowerSeries k)
      (⟨PowerSeries.X⟩ : RamifiedPowerSeries k N) (1 : RamifiedPowerSeries k N)
      (1 : S) ((muNUnit k N ψ : Sˣ) : S)
    rw [mul_one, one_mul] at h
    exact h
  rw [hmul]
  by_cases hN : 1 < (N : ℕ)
  · have hX : (⟨PowerSeries.X⟩ : RamifiedPowerSeries k N) = ramifiedBasis k N ⟨1, hN⟩ := by
      apply ramifiedVal_ext
      rw [ramifiedBasis_apply, pow_one]
    rw [hX, ramifyTwist_tmul_basis, pow_one, mul_one]
  · have hN1 : (N : ℕ) = 1 := by have := N.pos; omega
    have hX : (⟨PowerSeries.X⟩ : RamifiedPowerSeries k N) =
        (PowerSeries.X : PowerSeries k) • (1 : RamifiedPowerSeries k N) := by
      apply ramifiedVal_ext
      rw [ramifiedVal_smul, ramifiedVal_one, mul_one, powerSeriesRamify_X, hN1, pow_one]
    have h10 : (1 : ZMod N) = 0 := by rw [← Nat.cast_one, ← hN1, ZMod.natCast_self]
    have hzeta : ((muNUnit k N ψ : Sˣ) : S) = 1 := by
      rw [muNUnit_val, h10, ofAdd_zero, ← MonoidAlgebra.one_def, map_one]
    rw [hzeta, hX, ← TensorProduct.smul_tmul', map_smul, ramifyTwist_includeRight]

private theorem ramifyTwist_unit_X_tmul_one (k : Type u) [CommRing k] (N : ℕ+)
    (S : Type u) [CommRing S] [Algebra (PowerSeries k) S]
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] S)
    (u : (RamifiedPowerSeries k N ⊗[PowerSeries k] S)ˣ)
    (hu : (u : RamifiedPowerSeries k N ⊗[PowerSeries k] S) =
      (⟨PowerSeries.X⟩ : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] (1 : S)) :
    Units.map (ramifyTwist k N S ψ).toRingHom.toMonoidHom u =
      u * Units.map
        (Algebra.TensorProduct.includeRight (R := PowerSeries k) (A := RamifiedPowerSeries k N)
          (B := S)).toRingHom.toMonoidHom
        (muNUnit k N ψ) := by
  apply Units.ext
  change ramifyTwist k N S ψ (u : RamifiedPowerSeries k N ⊗[PowerSeries k] S) =
    (u : RamifiedPowerSeries k N ⊗[PowerSeries k] S) *
      ((1 : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] ((muNUnit k N ψ : Sˣ) : S))
  rw [hu]
  exact ramifyTwist_X_tmul_one k N S ψ

private noncomputable def varpiUnit (k : Type u) [Field k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T] [Algebra (LaurentSeries k) T]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) T] :
    (RamifiedPowerSeries k N ⊗[PowerSeries k] T)ˣ where
  val := (⟨PowerSeries.X⟩ : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] (1 : T)
  inv := (⟨(PowerSeries.X : PowerSeries k) ^ ((N : ℕ) - 1)⟩ : RamifiedPowerSeries k N)
    ⊗ₜ[PowerSeries k] algebraMap (LaurentSeries k) T (HahnSeries.single (-1 : ℤ) (1 : k))
  val_inv := by
    have hmul := Algebra.TensorProduct.tmul_mul_tmul (R := PowerSeries k)
      (⟨PowerSeries.X⟩ : RamifiedPowerSeries k N)
      (⟨(PowerSeries.X : PowerSeries k) ^ ((N : ℕ) - 1)⟩ : RamifiedPowerSeries k N)
      (1 : T) (algebraMap (LaurentSeries k) T (HahnSeries.single (-1 : ℤ) (1 : k)))
    rw [hmul, one_mul]
    have hX : (⟨PowerSeries.X⟩ : RamifiedPowerSeries k N) *
        ⟨(PowerSeries.X : PowerSeries k) ^ ((N : ℕ) - 1)⟩ =
        (PowerSeries.X : PowerSeries k) • (1 : RamifiedPowerSeries k N) := by
      apply ramifiedVal_ext
      rw [ramifiedVal_mul, ramifiedVal_smul, ramifiedVal_one, mul_one, powerSeriesRamify_X,
        ← pow_succ']
      congr 1
      have := N.pos
      omega
    rw [hX, TensorProduct.smul_tmul, Algebra.smul_def,
      IsScalarTower.algebraMap_apply (PowerSeries k) (LaurentSeries k) T, ← map_mul]
    have h1 : algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X *
        HahnSeries.single (-1 : ℤ) (1 : k) = 1 := by
      change HahnSeries.ofPowerSeries ℤ k PowerSeries.X * HahnSeries.single (-1 : ℤ) (1 : k) = 1
      rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
        HahnSeries.single_zero_one]
    rw [h1, map_one, Algebra.TensorProduct.one_def]
  inv_val := by
    rw [mul_comm]
    have hmul := Algebra.TensorProduct.tmul_mul_tmul (R := PowerSeries k)
      (⟨PowerSeries.X⟩ : RamifiedPowerSeries k N)
      (⟨(PowerSeries.X : PowerSeries k) ^ ((N : ℕ) - 1)⟩ : RamifiedPowerSeries k N)
      (1 : T) (algebraMap (LaurentSeries k) T (HahnSeries.single (-1 : ℤ) (1 : k)))
    rw [hmul, one_mul]
    have hX : (⟨PowerSeries.X⟩ : RamifiedPowerSeries k N) *
        ⟨(PowerSeries.X : PowerSeries k) ^ ((N : ℕ) - 1)⟩ =
        (PowerSeries.X : PowerSeries k) • (1 : RamifiedPowerSeries k N) := by
      apply ramifiedVal_ext
      rw [ramifiedVal_mul, ramifiedVal_smul, ramifiedVal_one, mul_one, powerSeriesRamify_X,
        ← pow_succ']
      congr 1
      have := N.pos
      omega
    rw [hX, TensorProduct.smul_tmul, Algebra.smul_def,
      IsScalarTower.algebraMap_apply (PowerSeries k) (LaurentSeries k) T, ← map_mul]
    have h1 : algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X *
        HahnSeries.single (-1 : ℤ) (1 : k) = 1 := by
      change HahnSeries.ofPowerSeries ℤ k PowerSeries.X * HahnSeries.single (-1 : ℤ) (1 : k) = 1
      rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
        HahnSeries.single_zero_one]
    rw [h1, map_one, Algebra.TensorProduct.one_def]

/-- Torus element `δ_ϖ ∈ D.points (O_N ⊗[O] T)` over any `LaurentSeries k`-algebra `T`. -/
noncomputable def genericTorusShift (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    [Algebra (LaurentSeries k) T] [IsScalarTower (PowerSeries k) (LaurentSeries k) T] :
    D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T) :=
  D.torusPoints (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T) fun r =>
    (varpiUnit k (facetDenom x) T) ^ facetCocharVec D x r

private theorem genericTorusShift_natural (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [Algebra (LaurentSeries k) T] [IsScalarTower (PowerSeries k) (LaurentSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T'] [Algebra (LaurentSeries k) T']
    [IsScalarTower (PowerSeries k) (LaurentSeries k) T'] (φ : T →ₐ[PowerSeries k] T') :
    chevalleyPointsMap D
        (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
          (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom
        (genericTorusShift k D x T) =
      genericTorusShift k D x T' := by
  rw [genericTorusShift, chevalleyPointsMap_torusPoints, genericTorusShift]
  refine congrArg (D.torusPoints _) (funext fun r => ?_)
  rw [map_zpow]
  congr 1
  apply Units.ext
  change Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
      (RamifiedPowerSeries k (facetDenom x)) φ
      ((⟨PowerSeries.X⟩ : RamifiedPowerSeries k (facetDenom x)) ⊗ₜ[PowerSeries k]
        (1 : T)) = _
  simp [varpiUnit]

private theorem genericTorusShift_twist_and_commute (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (T : Type u) [CommRing T]
    [Algebra (PowerSeries k) T] [Algebra (LaurentSeries k) T]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) T] :
    let O := PowerSeries k
    let O_N := RamifiedPowerSeries k (facetDenom x)
    let R := MuNAlg O (facetDenom x)
    let inc : (O_N ⊗[O] T) →+* (O_N ⊗[O] (T ⊗[O] R)) :=
      (Algebra.TensorProduct.lTensor (S := O_N) O_N
        (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := T) (B := R))).toRingHom
    let δ := chevalleyPointsMap D inc (genericTorusShift k D x T)
    let δζ := facetTorusAt k D x (T ⊗[O] R) Algebra.TensorProduct.includeRight
    chevalleyPointsMap D (ramifyTwist k (facetDenom x) (T ⊗[O] R)
        Algebra.TensorProduct.includeRight).toRingHom δ = δ * δζ ∧
      Commute δ δζ := by
  dsimp only
  let O := PowerSeries k
  let O_N := RamifiedPowerSeries k (facetDenom x)
  let R := MuNAlg O (facetDenom x)
  let inc : (O_N ⊗[O] T) →+* (O_N ⊗[O] (T ⊗[O] R)) :=
    (Algebra.TensorProduct.lTensor (S := O_N) O_N
      (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := T) (B := R))).toRingHom
  let u : (O_N ⊗[O] (T ⊗[O] R))ˣ := Units.map inc.toMonoidHom (varpiUnit k (facetDenom x) T)
  have hu : (u : O_N ⊗[O] (T ⊗[O] R)) =
      (⟨PowerSeries.X⟩ : O_N) ⊗ₜ[O] (1 : T ⊗[O] R) := by
    change Algebra.TensorProduct.lTensor (S := O_N) O_N
      (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := T) (B := R))
      ((⟨PowerSeries.X⟩ : O_N) ⊗ₜ[O] (1 : T)) = _
    simp [Algebra.TensorProduct.one_def]
  have hδ : chevalleyPointsMap D inc (genericTorusShift k D x T) =
      D.torusPoints (O_N ⊗[O] (T ⊗[O] R)) (fun r => u ^ facetCocharVec D x r) := by
    rw [genericTorusShift, chevalleyPointsMap_torusPoints]
    refine congrArg (D.torusPoints _) (funext fun r => ?_)
    rw [map_zpow]
  constructor
  · rw [hδ, chevalleyPointsMap_torusPoints, facetTorusAt_def, ← map_mul]
    refine congrArg (D.torusPoints _) (funext fun r => ?_)
    rw [map_zpow, ramifyTwist_unit_X_tmul_one k (facetDenom x) (T ⊗[O] R) _ u hu, mul_zpow]
    rfl
  · rw [hδ, facetTorusAt_def]
    exact (Commute.all _ _).map (D.torusPoints (O_N ⊗[O] (T ⊗[O] R)))

private theorem ramifyTwist_comp_lTensor_includeLeft_includeRight (k : Type u) [CommRing k]
    (N : ℕ+) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T] :
    let O := PowerSeries k
    let O_N := RamifiedPowerSeries k N
    let R := MuNAlg O N
    let incR : T →ₐ[O] (O_N ⊗[O] T) := Algebra.TensorProduct.includeRight
    let inc : (O_N ⊗[O] T) →+* (O_N ⊗[O] (T ⊗[O] R)) :=
      (Algebra.TensorProduct.lTensor (S := O_N) O_N
        (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := T) (B := R))).toRingHom
    ((ramifyTwist k N (T ⊗[O] R) Algebra.TensorProduct.includeRight).toRingHom.comp inc).comp
        incR.toRingHom =
      inc.comp incR.toRingHom := by
  dsimp only
  refine RingHom.ext fun a => ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply]
  rw [ramified_lTensor_tmul', ramifyTwist_includeRight]

private theorem conj_twist_eq {G : Type*} [Group G] {δ δζ h' : G}
    (hcomm : Commute δ δζ) :
    δζ⁻¹ * (δ * δζ * h' * (δ * δζ)⁻¹) * δζ = δ * h' * δ⁻¹ := by
  rw [hcomm.eq, mul_inv_rev]
  group

private theorem conj_untwist_eq {G : Type*} [Group G] {δ δζ gI : G}
    (hcomm : Commute δ δζ) :
    (δ * δζ)⁻¹ * (δζ * gI * δζ⁻¹) * (δ * δζ) = δ⁻¹ * gI * δ := by
  rw [hcomm.eq, mul_inv_rev]
  group

private theorem conj_eq_of_inv_conj_eq {G : Type*} [Group G] {a b c : G}
    (h : a⁻¹ * b * a = c) : b = a * c * a⁻¹ := by
  rw [← h]
  group

private theorem conj_mul_self_inv {G : Type*} [Group G] (δ a b : G) :
    δ * (a * b) * δ⁻¹ = (δ * a * δ⁻¹) * (δ * b * δ⁻¹) := by
  group

private theorem chevalleyPointsMap_apply_comp2 {D : t.ChevalleyDatum ht}
    {R₀ R₁ R₂ : Type u} [CommRing R₀] [CommRing R₁] [CommRing R₂]
    {f₁ : R₁ →+* R₂} {f₂ : R₀ →+* R₁} (h : D.points R₀) :
    chevalleyPointsMap D f₁ (chevalleyPointsMap D f₂ h) =
      chevalleyPointsMap D (f₁.comp f₂) h := by
  rw [← MonoidHom.comp_apply, ← chevalleyPointsMap_comp]

private theorem chevalleyPointsMap_apply_comp3 {D : t.ChevalleyDatum ht}
    {R₀ R₁ R₂ R₃ : Type u} [CommRing R₀] [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {f₁ : R₂ →+* R₃} {f₂ : R₁ →+* R₂} {f₃ : R₀ →+* R₁} {g : R₀ →+* R₃}
    (hcomp : (f₁.comp f₂).comp f₃ = g) (h : D.points R₀) :
    chevalleyPointsMap D f₁ (chevalleyPointsMap D f₂ (chevalleyPointsMap D f₃ h)) =
      chevalleyPointsMap D g h := by
  rw [chevalleyPointsMap_apply_comp2, chevalleyPointsMap_apply_comp2, hcomp]

private theorem twist_conj_fixed {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (σ : H →* H) (δ : G) (h : G) (δζ : H)
    (hσδ : σ (φ δ) = φ δ * δζ)
    (hcomm : Commute (φ δ) δζ)
    (hσh : σ (φ h) = φ h) :
    δζ⁻¹ * σ (φ (δ * h * δ⁻¹)) * δζ = φ (δ * h * δ⁻¹) := by
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hσδ, hσh]
  exact conj_twist_eq hcomm

private theorem genericTwist_mem_twistFixedSubgroup (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (T : Type u) [CommRing T]
    [Algebra (PowerSeries k) T] [Algebra (LaurentSeries k) T]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) T] (h : D.points T) :
    genericTorusShift k D x T *
        chevalleyPointsMap D
          (Algebra.TensorProduct.includeRight (R := PowerSeries k)
            (A := RamifiedPowerSeries k (facetDenom x)) (B := T)).toRingHom h *
        (genericTorusShift k D x T)⁻¹ ∈
      twistFixedSubgroup k D x T := by
  rw [mem_twistFixedSubgroup_iff, twistAct_apply]
  obtain ⟨hσδ, hcomm⟩ := genericTorusShift_twist_and_commute k D x T
  have hσh := (chevalleyPointsMap_apply_comp3
    (ramifyTwist_comp_lTensor_includeLeft_includeRight k (facetDenom x) T) h).trans
    (chevalleyPointsMap_apply_comp2 h).symm
  exact twist_conj_fixed _ _ _ _ _ hσδ hcomm hσh

private noncomputable def genericTwistToSub (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    [Algebra (LaurentSeries k) T] [IsScalarTower (PowerSeries k) (LaurentSeries k) T] :
    D.points T →* twistFixedSubgroup k D x T where
  toFun h :=
    ⟨genericTorusShift k D x T *
        chevalleyPointsMap D
          (Algebra.TensorProduct.includeRight (R := PowerSeries k)
            (A := RamifiedPowerSeries k (facetDenom x)) (B := T)).toRingHom h *
        (genericTorusShift k D x T)⁻¹,
      genericTwist_mem_twistFixedSubgroup k D x T h⟩
  map_one' := by
    apply Subtype.ext
    change genericTorusShift k D x T *
        chevalleyPointsMap D _ (1 : D.points T) * (genericTorusShift k D x T)⁻¹ = 1
    rw [map_one, mul_one, mul_inv_cancel]
  map_mul' h₁ h₂ := by
    apply Subtype.ext
    change genericTorusShift k D x T * chevalleyPointsMap D _ (h₁ * h₂) *
        (genericTorusShift k D x T)⁻¹ =
      (genericTorusShift k D x T * chevalleyPointsMap D _ h₁ * (genericTorusShift k D x T)⁻¹) *
        (genericTorusShift k D x T * chevalleyPointsMap D _ h₂ * (genericTorusShift k D x T)⁻¹)
    rw [map_mul]
    exact conj_mul_self_inv _ _ _

private theorem genericTwistToSub_bijective (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    [Algebra (LaurentSeries k) T] [IsScalarTower (PowerSeries k) (LaurentSeries k) T] :
    Function.Bijective (genericTwistToSub k D x T) := by
  let incR := Algebra.TensorProduct.includeRight (R := PowerSeries k)
    (A := RamifiedPowerSeries k (facetDenom x)) (B := T)
  let inc := (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
    (RamifiedPowerSeries k (facetDenom x))
    (Algebra.TensorProduct.includeLeft (R := PowerSeries k) (S := PowerSeries k)
      (A := T) (B := MuNAlg (PowerSeries k) (facetDenom x)))).toRingHom
  constructor
  · intro h₁ h₂ heq
    have h1 : genericTorusShift k D x T * chevalleyPointsMap D incR.toRingHom h₁ *
        (genericTorusShift k D x T)⁻¹ =
        genericTorusShift k D x T * chevalleyPointsMap D incR.toRingHom h₂ *
        (genericTorusShift k D x T)⁻¹ := congrArg Subtype.val heq
    have h2 : chevalleyPointsMap D incR.toRingHom h₁ =
        chevalleyPointsMap D incR.toRingHom h₂ :=
      mul_left_cancel (mul_right_cancel h1)
    exact chevalleyPointsMap_injective D (includeRight_ramified_injective k (facetDenom x) T) h2
  · intro g
    let g' : D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T) :=
      (genericTorusShift k D x T)⁻¹ * g.1 * genericTorusShift k D x T
    have hg'_fix : chevalleyPointsMap D (ramifyTwist k (facetDenom x)
        (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) (facetDenom x))
        Algebra.TensorProduct.includeRight).toRingHom (chevalleyPointsMap D inc g') =
        chevalleyPointsMap D inc g' := by
      have hg := (mem_twistFixedSubgroup_iff k D x T g.1).mp g.2
      rw [twistAct_apply] at hg
      obtain ⟨hσδ, hcomm⟩ := genericTorusShift_twist_and_commute k D x T
      have hσg : chevalleyPointsMap D (ramifyTwist k (facetDenom x)
          (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) (facetDenom x))
          Algebra.TensorProduct.includeRight).toRingHom (chevalleyPointsMap D inc g.1) =
          facetTorusAt k D x (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) (facetDenom x))
            Algebra.TensorProduct.includeRight * chevalleyPointsMap D inc g.1 *
          (facetTorusAt k D x (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) (facetDenom x))
            Algebra.TensorProduct.includeRight)⁻¹ :=
        conj_eq_of_inv_conj_eq hg
      dsimp only [g']
      simp only [map_mul, map_inv]
      rw [hσδ, hσg]
      exact conj_untwist_eq hcomm
    have hentry : ∀ i j : Fin D.dim, ∃ a : T,
        ((g' : Matrix.GeneralLinearGroup (Fin D.dim)
            (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :
          Matrix (Fin D.dim) (Fin D.dim)
            (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) i j =
          (1 : RamifiedPowerSeries k (facetDenom x)) ⊗ₜ[PowerSeries k] a := by
      intro i j
      rw [← ramifyTwist_fixed_iff k (facetDenom x) T]
      have h := congrArg (fun z : D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k]
          (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) (facetDenom x))) => z.1.1 i j) hg'_fix
      rw [coe_chevalleyPointsMap, coe_chevalleyPointsMap, Matrix.GeneralLinearGroup.map_apply,
        Matrix.GeneralLinearGroup.map_apply] at h
      exact h
    have hentry_inv : ∀ i j : Fin D.dim, ∃ b : T,
        ((↑(g'⁻¹ : D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :
            Matrix.GeneralLinearGroup (Fin D.dim)
              (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :
          Matrix (Fin D.dim) (Fin D.dim)
            (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) i j =
          (1 : RamifiedPowerSeries k (facetDenom x)) ⊗ₜ[PowerSeries k] b := by
      intro i j
      rw [← ramifyTwist_fixed_iff k (facetDenom x) T]
      have hinv_fix : chevalleyPointsMap D (ramifyTwist k (facetDenom x)
          (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) (facetDenom x))
          Algebra.TensorProduct.includeRight).toRingHom (chevalleyPointsMap D inc g'⁻¹) =
          chevalleyPointsMap D inc g'⁻¹ := by
        rw [map_inv, map_inv, hg'_fix]
      have h := congrArg (fun z : D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k]
          (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) (facetDenom x))) => z.1.1 i j) hinv_fix
      rw [coe_chevalleyPointsMap, coe_chevalleyPointsMap, Matrix.GeneralLinearGroup.map_apply,
        Matrix.GeneralLinearGroup.map_apply] at h
      exact h
    let M : Matrix (Fin D.dim) (Fin D.dim) T := fun i j => (hentry i j).choose
    let M' : Matrix (Fin D.dim) (Fin D.dim) T := fun i j => (hentry_inv i j).choose
    have hM : M.map incR.toRingHom =
        ((g' : Matrix.GeneralLinearGroup (Fin D.dim)
            (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :
          Matrix (Fin D.dim) (Fin D.dim)
            (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :=
      Matrix.ext fun i j => (hentry i j).choose_spec.symm
    have hM' : M'.map incR.toRingHom =
        ((↑(g'⁻¹ : D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :
            Matrix.GeneralLinearGroup (Fin D.dim)
              (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :
          Matrix (Fin D.dim) (Fin D.dim)
            (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :=
      Matrix.ext fun i j => (hentry_inv i j).choose_spec.symm
    have hinj := includeRight_ramified_injective k (facetDenom x) T
    have hMM' : M * M' = 1 := by
      refine Matrix.ext fun i j => hinj ?_
      have h1 : ((M * M').map incR.toRingHom) i j =
          ((1 : Matrix (Fin D.dim) (Fin D.dim) T).map incR.toRingHom) i j := by
        rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
        exact congrArg (fun A : Matrix _ _ _ => A i j) g'.1.val_inv
      simpa only [incR, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply] using h1
    have hM'M : M' * M = 1 := by
      refine Matrix.ext fun i j => hinj ?_
      have h1 : ((M' * M).map incR.toRingHom) i j =
          ((1 : Matrix (Fin D.dim) (Fin D.dim) T).map incR.toRingHom) i j := by
        rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
        exact congrArg (fun A : Matrix _ _ _ => A i j) g'.1.inv_val
      simpa only [incR, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply] using h1
    let h₀ : Matrix.GeneralLinearGroup (Fin D.dim) T := ⟨M, M', hMM', hM'M⟩
    have hh₀_map : Matrix.GeneralLinearGroup.map incR.toRingHom h₀ = g'.1 :=
      Units.ext hM
    have hh₀_mem : h₀ ∈ D.points T := mem_points_of_injective_map' hinj (hh₀_map ▸ g'.2)
    refine ⟨⟨h₀, hh₀_mem⟩, Subtype.ext ?_⟩
    have hinc : chevalleyPointsMap D incR.toRingHom ⟨h₀, hh₀_mem⟩ = g' :=
      Subtype.ext (by rw [coe_chevalleyPointsMap]; exact hh₀_map)
    change genericTorusShift k D x T * chevalleyPointsMap D incR.toRingHom ⟨h₀, hh₀_mem⟩ *
      (genericTorusShift k D x T)⁻¹ = g.1
    rw [hinc]
    dsimp only [g']
    rw [mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left]

/-- Over any `LaurentSeries k`-algebra `T`, conjugation by `genericTorusShift` identifies
`D.points T` with `twistFixedSubgroup k D x T`. -/
noncomputable def genericTwistEquiv (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    [Algebra (LaurentSeries k) T] [IsScalarTower (PowerSeries k) (LaurentSeries k) T] :
    D.points T ≃* twistFixedSubgroup k D x T :=
  MulEquiv.ofBijective (genericTwistToSub k D x T) (genericTwistToSub_bijective k D x T)

/-- Evaluation of `genericTwistEquiv k D x T h` as conjugation of the right inclusion of `h` by
`genericTorusShift k D x T`. -/
@[simp]
theorem genericTwistEquiv_apply_coe (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    [Algebra (LaurentSeries k) T] [IsScalarTower (PowerSeries k) (LaurentSeries k) T]
    (h : D.points T) :
    (genericTwistEquiv k D x T h).1 =
      genericTorusShift k D x T *
        chevalleyPointsMap D
          (Algebra.TensorProduct.includeRight (R := PowerSeries k)
            (A := RamifiedPowerSeries k (facetDenom x)) (B := T)).toRingHom h *
        (genericTorusShift k D x T)⁻¹ := by
  simp [genericTwistEquiv, genericTwistToSub]

private theorem genericTwistEquiv_natural (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [Algebra (LaurentSeries k) T] [IsScalarTower (PowerSeries k) (LaurentSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T'] [Algebra (LaurentSeries k) T']
    [IsScalarTower (PowerSeries k) (LaurentSeries k) T'] (φ : T →ₐ[PowerSeries k] T')
    (h : D.points T) :
    (genericTwistEquiv k D x T' (chevalleyPointsMap D φ.toRingHom h)).1 =
      chevalleyPointsMap D
        (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
          (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom
        (genericTwistEquiv k D x T h).1 := by
  rw [genericTwistEquiv_apply_coe, genericTwistEquiv_apply_coe, map_mul, map_mul, map_inv,
    genericTorusShift_natural k D x φ, ← MonoidHom.comp_apply, ← chevalleyPointsMap_comp,
    ← MonoidHom.comp_apply, ← chevalleyPointsMap_comp]
  refine congrArg (fun z => genericTorusShift k D x T' * z * (genericTorusShift k D x T')⁻¹)
    (congrArg (fun ψ => chevalleyPointsMap D ψ h) (RingHom.ext fun a => by simp))

private noncomputable def genericFiberPointsEquiv (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (T : Type u) [CommRing T]
    [Algebra (LaurentSeries k) T] :
    WithConv ((LaurentSeries k ⊗[PowerSeries k] weilFixedAlg k D x) →ₐ[LaurentSeries k] T)
      ≃* WithConv (chevalleyHopfAlgOver D (LaurentSeries k) →ₐ[LaurentSeries k] T) :=
  let _ : Algebra (PowerSeries k) T :=
    Algebra.compHom T (algebraMap (PowerSeries k) (LaurentSeries k))
  let _ : IsScalarTower (PowerSeries k) (LaurentSeries k) T :=
    IsScalarTower.of_algebraMap_eq' rfl
  ((AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
        (A := weilFixedAlg k D x) (R := T)).symm.trans
      ((weilFixedPointsEquiv k D x T).trans (genericTwistEquiv k D x T).symm)).trans
    (chevalleyBaseChangePointsEquiv D (LaurentSeries k) T).symm

private theorem genericFiberPointsEquiv_naturality (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) {T T' : Type u} [CommRing T]
    [Algebra (LaurentSeries k) T] [CommRing T'] [Algebra (LaurentSeries k) T']
    (φ : T →ₐ[LaurentSeries k] T')
    (p : WithConv
      ((LaurentSeries k ⊗[PowerSeries k] weilFixedAlg k D x) →ₐ[LaurentSeries k] T)) :
    genericFiberPointsEquiv k D x T' (toConv (φ.comp p.ofConv)) =
      toConv (φ.comp (genericFiberPointsEquiv k D x T p).ofConv) := by
  let _ : Algebra (PowerSeries k) T :=
    Algebra.compHom T (algebraMap (PowerSeries k) (LaurentSeries k))
  let _ : IsScalarTower (PowerSeries k) (LaurentSeries k) T :=
    IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra (PowerSeries k) T' :=
    Algebra.compHom T' (algebraMap (PowerSeries k) (LaurentSeries k))
  let _ : IsScalarTower (PowerSeries k) (LaurentSeries k) T' :=
    IsScalarTower.of_algebraMap_eq' rfl
  let φO : T →ₐ[PowerSeries k] T' := φ.restrictScalars (PowerSeries k)
  apply (chevalleyBaseChangePointsEquiv D (LaurentSeries k) T').injective
  rw [chevalleyBaseChangePointsEquiv_naturality]
  apply (genericTwistEquiv k D x T').injective
  apply Subtype.ext
  have h1 : ∀ (S : Type u) [CommRing S] [Algebra (LaurentSeries k) S]
      (q : WithConv
        ((LaurentSeries k ⊗[PowerSeries k] weilFixedAlg k D x) →ₐ[LaurentSeries k] S)),
      let _ : Algebra (PowerSeries k) S :=
        Algebra.compHom S (algebraMap (PowerSeries k) (LaurentSeries k))
      let _ : IsScalarTower (PowerSeries k) (LaurentSeries k) S :=
        IsScalarTower.of_algebraMap_eq' rfl
      (genericTwistEquiv k D x S (chevalleyBaseChangePointsEquiv D (LaurentSeries k) S
        (genericFiberPointsEquiv k D x S q))).1 =
        (weilFixedPointsEquiv k D x S
          ((AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
            (A := weilFixedAlg k D x) (R := S)).symm q)).1 := fun S _ _ q => by
    dsimp only [genericFiberPointsEquiv]
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  have hφ : φ.toRingHom = φO.toRingHom := rfl
  rw [h1 T' (toConv (φ.comp p.ofConv)), hφ, genericTwistEquiv_natural k D x φO, h1 T p]
  have hbc : (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
      (A := weilFixedAlg k D x) (R := T')).symm (toConv (φ.comp p.ofConv)) =
      toConv (φO.comp ((AlgHom.baseChangePointsMulEquiv (k := PowerSeries k)
        (K := LaurentSeries k) (A := weilFixedAlg k D x) (R := T)).symm p).ofConv) := by
    apply WithConv.ofConv_injective
    apply DFunLike.ext
    intro a
    simp [φO]
  rw [hbc]
  exact weilFixedPointsEquiv_naturality k D x φO _

/-- **Generic fiber isomorphism of `weilFixedAlg k D x`**: over `LaurentSeries k`, the base change
of `weilFixedAlg k D x` is canonically isomorphic as a Hopf algebra to `G_{D, k((t))}`. -/
noncomputable def weilFixedGenericFiberEquiv (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    (LaurentSeries k ⊗[PowerSeries k] weilFixedAlg k D x) ≃ₐc[LaurentSeries k]
      chevalleyHopfAlgOver D (LaurentSeries k) :=
  bialgEquivOfPointsMulEquiv
    (fun T _ _ => genericFiberPointsEquiv k D x T)
    (fun φ p => genericFiberPointsEquiv_naturality k D x φ p)

/-- Evaluation of `weilFixedGenericFiberEquiv` on `LaurentSeries k`-points in terms of
`genericTwistEquiv` and `weilFixedPointsEquiv`. -/
theorem weilFixedGenericFiberEquiv_points_K (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ)
    (p : WithConv (weilFixedAlg k D x →ₐ[PowerSeries k] LaurentSeries k)) :
    (genericTwistEquiv k D x (LaurentSeries k)
        (chevalleyBaseChangePointsEquiv D (LaurentSeries k) (LaurentSeries k)
          (BialgHom.mapDomain (weilFixedGenericFiberEquiv k D x).symm.toBialgHom
            (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
              (A := weilFixedAlg k D x) (R := LaurentSeries k) p)))).1 =
      (weilFixedPointsEquiv k D x (LaurentSeries k) p).1 := by
  let pK := AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
    (A := weilFixedAlg k D x) (R := LaurentSeries k) p
  rw [weilFixedGenericFiberEquiv, bialgEquivOfPointsMulEquiv_symm_mapDomain]
  let K_comp : Type u := LaurentSeries k
  let instK : Algebra (PowerSeries k) K_comp :=
    Algebra.compHom (LaurentSeries k) (algebraMap (PowerSeries k) (LaurentSeries k))
  let instTower : IsScalarTower (PowerSeries k) (LaurentSeries k) K_comp :=
    IsScalarTower.of_algebraMap_eq' rfl
  let idKO : @AlgHom (PowerSeries k) K_comp (LaurentSeries k) _ _ _ instK _ :=
    { toRingHom := RingHom.id (LaurentSeries k)
      commutes' := fun _ => rfl }
  let q : WithConv
      (chevalleyHopfAlgOver D (LaurentSeries k) →ₐ[LaurentSeries k] LaurentSeries k) :=
    genericFiberPointsEquiv k D x (LaurentSeries k) pK
  have hnat_gt := @genericTwistEquiv_natural t ht k _ D x K_comp (LaurentSeries k) _ instK _
    instTower _ _ _ _ idKO (chevalleyBaseChangePointsEquiv D (LaurentSeries k) (LaurentSeries k) q)
  have hmap_id : chevalleyPointsMap D idKO.toRingHom
      (chevalleyBaseChangePointsEquiv D (LaurentSeries k) (LaurentSeries k) q) =
      chevalleyBaseChangePointsEquiv D (LaurentSeries k) (LaurentSeries k) q := by
    change chevalleyPointsMap D (RingHom.id (LaurentSeries k)) _ = _
    rw [chevalleyPointsMap_id, MonoidHom.id_apply]
  rw [hmap_id] at hnat_gt
  rw [hnat_gt]
  have hstep : (@genericTwistEquiv t ht k _ D x K_comp _ instK _ instTower
      (chevalleyBaseChangePointsEquiv D (LaurentSeries k) (LaurentSeries k) q)).1 =
      (@weilFixedPointsEquiv t ht k _ D x K_comp _ instK
        ((@AlgHom.baseChangePointsMulEquiv (PowerSeries k) (LaurentSeries k)
          (weilFixedAlg k D x) K_comp _ _ _ _ _ _ _ instK instTower).symm pK)).1 := by
    dsimp only [q, genericFiberPointsEquiv]
    rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.trans_apply]
    exact congrArg Subtype.val
      ((@genericTwistEquiv t ht k _ D x K_comp _ instK _ instTower).apply_symm_apply _)
  rw [hstep]
  have hcomp_p : toConv (idKO.comp
      ((@AlgHom.baseChangePointsMulEquiv (PowerSeries k) (LaurentSeries k)
        (weilFixedAlg k D x) K_comp _ _ _ _ _ _ _ instK instTower).symm pK).ofConv) = p := by
    apply WithConv.ofConv_injective
    apply DFunLike.ext
    intro a
    change (pK.ofConv ((1 : LaurentSeries k) ⊗ₜ[PowerSeries k] a)) = p.ofConv a
    simp [pK]
  have hnat_wf := @weilFixedPointsEquiv_naturality t ht k _ D x K_comp (LaurentSeries k) _ instK _ _
    idKO ((@AlgHom.baseChangePointsMulEquiv (PowerSeries k) (LaurentSeries k)
      (weilFixedAlg k D x) K_comp _ _ _ _ _ _ _ instK instTower).symm pK)
  rw [hcomp_p] at hnat_wf
  exact hnat_wf.symm

end GenericFiber

/-! ### 3. Compatibility with `facetConjMap` and Integral Points Characterization -/

section IntegralPoints

private structure RamifiedLaurent (k : Type u) [CommRing k] (_N : ℕ+) where
  ofLaurent ::
  val : LaurentSeries k

private def toLaurentEquiv (k : Type u) [CommRing k] (N : ℕ+) :
    RamifiedLaurent k N ≃ LaurentSeries k where
  toFun := RamifiedLaurent.val
  invFun := RamifiedLaurent.ofLaurent
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

private noncomputable instance instCommRingRamifiedLaurent (k : Type u) [CommRing k] (N : ℕ+) :
    CommRing (RamifiedLaurent k N) :=
  (toLaurentEquiv k N).commRing

private noncomputable def ramifiedLaurentValEquiv (k : Type u) [CommRing k] (N : ℕ+) :
    RamifiedLaurent k N ≃+* LaurentSeries k :=
  (toLaurentEquiv k N).ringEquiv

private noncomputable instance instAlgebraRamifiedLaurent (k : Type u) [CommRing k] (N : ℕ+) :
    Algebra (PowerSeries k) (RamifiedLaurent k N) :=
  (((ramifiedLaurentValEquiv k N).symm.toRingHom.comp (laurentRamify k N)).comp
    (HahnSeries.ofPowerSeries ℤ k)).toAlgebra

/-- Ring homomorphism `k[[ϖ]] ⊗_{k[[t]]} k((t)) →+* k((ϖ))` via `x ⊗ c ↦ x · ρ_N(c)`. -/
noncomputable def ramifiedLaurentHom (k : Type u) [CommRing k] (N : ℕ+) :
    (RamifiedPowerSeries k N ⊗[PowerSeries k] LaurentSeries k) →+* LaurentSeries k :=
  let f₁ : RamifiedPowerSeries k N →ₐ[PowerSeries k] RamifiedLaurent k N :=
    { toRingHom := (ramifiedLaurentValEquiv k N).symm.toRingHom.comp
        ((HahnSeries.ofPowerSeries ℤ k).comp (ramifiedValRingEquiv k N).toRingHom)
      commutes' := fun a => by
        apply (ramifiedLaurentValEquiv k N).injective
        change ramifiedLaurentValEquiv k N
            ((ramifiedLaurentValEquiv k N).symm
              (HahnSeries.ofPowerSeries ℤ k
                (ramifiedValRingEquiv k N
                  (algebraMap (PowerSeries k) (RamifiedPowerSeries k N) a)))) =
          ramifiedLaurentValEquiv k N
            ((ramifiedLaurentValEquiv k N).symm
              (laurentRamify k N (HahnSeries.ofPowerSeries ℤ k a)))
        rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
          ramifiedValRingEquiv_apply, ramifiedVal_algebraMap, ofPowerSeries_powerSeriesRamify] }
  let f₂ : LaurentSeries k →ₐ[PowerSeries k] RamifiedLaurent k N :=
    { toRingHom := (ramifiedLaurentValEquiv k N).symm.toRingHom.comp (laurentRamify k N)
      commutes' := fun _ => rfl }
  (ramifiedLaurentValEquiv k N).toRingHom.comp
    (Algebra.TensorProduct.lift f₁ f₂ (fun _ _ => Commute.all _ _)).toRingHom

/-- Action of `ramifiedLaurentHom k N` on a pure tensor `a ⊗ₜ[PowerSeries k] c`. -/
@[simp]
theorem ramifiedLaurentHom_tmul (k : Type u) [CommRing k] (N : ℕ+)
    (a : RamifiedPowerSeries k N) (c : LaurentSeries k) :
    ramifiedLaurentHom k N (a ⊗ₜ[PowerSeries k] c) =
      HahnSeries.ofPowerSeries ℤ k a.val * laurentRamify k N c := by
  simp [ramifiedLaurentHom]

/-- The ramified Laurent evaluation homomorphism `ramifiedLaurentHom k N` is injective. -/
theorem ramifiedLaurentHom_injective (k : Type u) [CommRing k] (N : ℕ+) :
    Function.Injective (ramifiedLaurentHom k N) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  let coordK (j : Fin N) :
      (RamifiedPowerSeries k N ⊗[PowerSeries k] LaurentSeries k) →ₗ[PowerSeries k]
        LaurentSeries k :=
    TensorProduct.lift (LinearMap.lsmul (PowerSeries k) (LaurentSeries k) ∘ₗ
      ((ramifiedBasis k N).coord j))
  have hdecomp : ∀ w : RamifiedPowerSeries k N ⊗[PowerSeries k] LaurentSeries k,
      w = ∑ j : Fin N, ramifiedBasis k N j ⊗ₜ[PowerSeries k] coordK j w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [← hu, ← hv]
    | tmul r c =>
      have hr := ((ramifiedBasis k N).sum_repr r).symm
      conv_lhs => rw [hr]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.smul_tmul]
      rfl
  rw [hdecomp z] at hz ⊢
  rw [map_sum] at hz
  refine Finset.sum_eq_zero fun j _ => ?_
  have hc0 : coordK j z = 0 := by
    ext m
    have hcoeff := congrArg (fun f : LaurentSeries k => f.coeff ((N : ℤ) * m + (j.1 : ℤ))) hz
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_sum] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · rw [ramifiedLaurentHom_tmul, ramifiedBasis_apply, map_pow, HahnSeries.ofPowerSeries_X,
        HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, HahnSeries.coeff_single_mul,
        one_mul, add_sub_cancel_right, laurentRamify_coeff_mul] at hcoeff
      exact hcoeff
    · intro l _ hlj
      rw [ramifiedLaurentHom_tmul, ramifiedBasis_apply, map_pow, HahnSeries.ofPowerSeries_X,
        HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, HahnSeries.coeff_single_mul,
        one_mul]
      apply laurentRamify_coeff_of_not_dvd
      rintro ⟨q, hq⟩
      apply hlj
      apply Fin.ext
      have hsub : (l.1 : ℤ) - (j.1 : ℤ) = (N : ℤ) * (m - q) := by linarith
      have hltl : (l.1 : ℤ) < (N : ℤ) := Nat.cast_lt.mpr l.2
      have hltj : (j.1 : ℤ) < (N : ℤ) := Nat.cast_lt.mpr j.2
      rcases lt_trichotomy (j.1 : ℤ) (l.1 : ℤ) with hlt | heq | hgt
      · have hle : (N : ℤ) ≤ (l.1 : ℤ) - (j.1 : ℤ) :=
          Int.le_of_dvd (by omega) ⟨m - q, hsub⟩
        omega
      · omega
      · have hle : (N : ℤ) ≤ (j.1 : ℤ) - (l.1 : ℤ) :=
          Int.le_of_dvd (by omega) ⟨q - m, by linarith⟩
        omega
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hc0, TensorProduct.tmul_zero]

/-- Compatibility of `genericTwistEquiv` over `LaurentSeries k` with `facetConjMap` under
`ramifiedLaurentHom`. -/
theorem chevalleyPointsMap_ramifiedLaurentHom_genericTwistEquiv (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (h : D.points (LaurentSeries k)) :
    chevalleyPointsMap D (ramifiedLaurentHom k (facetDenom x))
        (genericTwistEquiv k D x (LaurentSeries k) h).1 =
      facetConjMap k D x h := by
  rw [genericTwistEquiv_apply_coe, map_mul, map_mul, map_inv, facetConjMap_apply]
  have hδ : chevalleyPointsMap D (ramifiedLaurentHom k (facetDenom x))
      (genericTorusShift k D x (LaurentSeries k)) = facetTorusShift k D x := by
    have hunit : ∀ r : Fin t.rank,
        Units.map (ramifiedLaurentHom k (facetDenom x)).toMonoidHom
          (varpiUnit k (facetDenom x) (LaurentSeries k) ^ facetCocharVec D x r) =
          laurentUniformizer k ^ facetCocharVec D x r := fun r => by
      rw [map_zpow]
      congr 1
      apply Units.ext
      change ramifiedLaurentHom k (facetDenom x)
        ((⟨PowerSeries.X⟩ : RamifiedPowerSeries k (facetDenom x)) ⊗ₜ[PowerSeries k]
          (1 : LaurentSeries k)) = (laurentUniformizer k : LaurentSeries k)
      rw [ramifiedLaurentHom_tmul, map_one, mul_one, HahnSeries.ofPowerSeries_X]
      simpa using (laurentUniformizer_zpow k 1).symm
    rw [genericTorusShift, chevalleyPointsMap_torusPoints]
    simp only [hunit]
    apply Subtype.ext
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    rw [D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
      TauCeti.diagGL_coe, Matrix.diagonal_apply, coe_facetTorusShift_apply]
    split_ifs with hij
    · subst hij
      rw [TauCeti.torusCharacter_def]
      simp only [← zpow_mul, mul_comm (facetCocharVec D x _), Finset.prod_zpow_eq_zpow_sum]
      have hwt : ∑ r : Fin t.rank, D.coordinateWeight i r * facetCocharVec D x r =
          facetWeightInt D x i := by
        have hq : ((∑ r : Fin t.rank,
            D.coordinateWeight i r * facetCocharVec D x r : ℤ) : ℚ) =
            (facetWeightInt D x i : ℚ) := by
          rw [← facetDenom_mul_weightEval D x i]
          have hc := cocharRat_apply_weight D (facetCocharVec D x)
            ⟨D.weight i, D.weight_mem_weightLattice i⟩
          rw [cocharRat_facetCocharVec] at hc
          simp only [Pi.smul_apply, smul_eq_mul] at hc
          rw [Finset.mul_sum]
          calc ((∑ r : Fin t.rank, D.coordinateWeight i r * facetCocharVec D x r : ℤ) : ℚ)
              = ∑ r : Fin t.rank,
                  ((D.weightLatticeBasis.repr
                    ⟨D.weight i, D.weight_mem_weightLattice i⟩ r : ℤ) : ℚ) *
                    (facetCocharVec D x r : ℚ) := by
                simp only [Int.cast_sum, Int.cast_mul, D.coordinateWeight_def]
            _ = ∑ m : Fin t.rank,
                  (D.weight i m : ℚ) * (((facetDenom x : ℕ) : ℚ) * x m) := hc.symm
            _ = ∑ m : Fin t.rank, ((facetDenom x : ℕ) : ℚ) * ((D.weight i m : ℚ) * x m) :=
                Finset.sum_congr rfl fun m _ => by ring
        exact_mod_cast hq
      rw [hwt]
      exact laurentUniformizer_zpow k (facetWeightInt D x i)
    · rfl
  have hinc : chevalleyPointsMap D (ramifiedLaurentHom k (facetDenom x))
      (chevalleyPointsMap D
        (Algebra.TensorProduct.includeRight (R := PowerSeries k)
          (A := RamifiedPowerSeries k (facetDenom x)) (B := LaurentSeries k)).toRingHom h) =
      laurentRamifyPoints k D (facetDenom x) h := by
    rw [← MonoidHom.comp_apply, ← chevalleyPointsMap_comp]
    have hcomp : (ramifiedLaurentHom k (facetDenom x)).comp
        (Algebra.TensorProduct.includeRight (R := PowerSeries k)
          (A := RamifiedPowerSeries k (facetDenom x)) (B := LaurentSeries k)).toRingHom =
        laurentRamify k (facetDenom x) :=
      RingHom.ext fun c => by simp [ramifiedLaurentHom_tmul]
    rw [hcomp]
    exact Subtype.ext (by rw [coe_chevalleyPointsMap, coe_laurentRamifyPoints])
  rw [hδ, hinc]

/-- Canonical ring isomorphism `(O_N ⊗[O] O) ≃+* PowerSeries k` sending
`x ⊗ a ↦ ρ_N(a) · x`. -/
noncomputable def ramifiedPowerSeriesRidRingEquiv (k : Type u) [CommRing k] (N : ℕ+) :
    (RamifiedPowerSeries k N ⊗[PowerSeries k] PowerSeries k) ≃+* PowerSeries k :=
  (Algebra.TensorProduct.rid (PowerSeries k) (PowerSeries k)
      (RamifiedPowerSeries k N)).toRingEquiv.trans
    (ramifiedValRingEquiv k N)

/-- Action of `ramifiedPowerSeriesRidRingEquiv k N` on a pure tensor
`a ⊗ₜ[PowerSeries k] b`. -/
@[simp]
theorem ramifiedPowerSeriesRidRingEquiv_tmul (k : Type u) [CommRing k] (N : ℕ+)
    (a : RamifiedPowerSeries k N) (b : PowerSeries k) :
    ramifiedPowerSeriesRidRingEquiv k N (a ⊗ₜ[PowerSeries k] b) =
      powerSeriesRamify k N b * a.val := by
  simp [ramifiedPowerSeriesRidRingEquiv]

/-- Compatibility of `ramifiedLaurentHom k N` with `ramifiedPowerSeriesRidRingEquiv k N` along
the inclusion `PowerSeries k → LaurentSeries k`. -/
theorem ramifiedLaurentHom_lTensor_ofId (k : Type u) [CommRing k] (N : ℕ+)
    (z : RamifiedPowerSeries k N ⊗[PowerSeries k] PowerSeries k) :
    ramifiedLaurentHom k N
        (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k N) (RamifiedPowerSeries k N)
          (Algebra.ofId (PowerSeries k) (LaurentSeries k)) z) =
      HahnSeries.ofPowerSeries ℤ k (ramifiedPowerSeriesRidRingEquiv k N z) := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b =>
    rw [ramified_lTensor_tmul', ramifiedLaurentHom_tmul, ramifiedPowerSeriesRidRingEquiv_tmul,
      map_mul, ofPowerSeries_powerSeriesRamify, mul_comm]
    rfl

private theorem lTensor_map_ofId_injective (k : Type u) [Field k] (N : ℕ+) :
    let O := PowerSeries k
    let O_N := RamifiedPowerSeries k N
    let R := MuNAlg O N
    Function.Injective
      (Algebra.TensorProduct.lTensor (S := O_N) O_N
        (Algebra.TensorProduct.map (Algebra.ofId O (LaurentSeries k)) (AlgHom.id O R))) := by
  dsimp only
  let O := PowerSeries k
  let O_N := RamifiedPowerSeries k N
  let R := MuNAlg O N
  have hinj1 : Function.Injective (Algebra.ofId O (LaurentSeries k)).toLinearMap :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)
  have hflatR : Module.Flat O R := inferInstance
  have hinj2 : Function.Injective
      (LinearMap.rTensor R (Algebra.ofId O (LaurentSeries k)).toLinearMap) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hinj1
  have hflatON : Module.Flat O O_N := inferInstance
  have hinj3 : Function.Injective (LinearMap.lTensor O_N
      (LinearMap.rTensor R (Algebra.ofId O (LaurentSeries k)).toLinearMap)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hinj2
  have heq : (Algebra.TensorProduct.lTensor (S := O_N) O_N
      (Algebra.TensorProduct.map (Algebra.ofId O (LaurentSeries k)) (AlgHom.id O R)) :
        (O_N ⊗[O] (O ⊗[O] R)) → (O_N ⊗[O] (LaurentSeries k ⊗[O] R))) =
      LinearMap.lTensor O_N
        (LinearMap.rTensor R (Algebra.ofId O (LaurentSeries k)).toLinearMap) := by
    funext z
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => simp [map_add, hu, hv]
    | tmul a w =>
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
      | tmul b r => rfl
  rw [heq]
  exact hinj3

/-- If an integral point `f : weilFixedAlg k D x →ₐ[O] O` lifts the generic point attached to
`h ∈ D.points (LaurentSeries k)`, then its `PowerSeries k`-point maps to
`facetConjMap k D x h`. -/
theorem weilFixed_integral_lift_rid (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (h : D.points (LaurentSeries k))
    (f : weilFixedAlg k D x →ₐ[PowerSeries k] PowerSeries k)
    (hf : (Algebra.ofId (PowerSeries k) (LaurentSeries k)).comp f =
      ((weilFixedPointsEquiv k D x (LaurentSeries k)).symm
        (genericTwistEquiv k D x (LaurentSeries k) h)).ofConv) :
    powerSeriesPointsMap k D
        (chevalleyPointsMap D (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).toRingHom
          (weilFixedPointsEquiv k D x (PowerSeries k) (toConv f)).1) =
      facetConjMap k D x h := by
  have hnat := weilFixedPointsEquiv_naturality k D x
    (Algebra.ofId (PowerSeries k) (LaurentSeries k)) (toConv f)
  rw [ofConv_toConv, hf, toConv_ofConv, MulEquiv.apply_symm_apply] at hnat
  have h2 := congrArg (chevalleyPointsMap D (ramifiedLaurentHom k (facetDenom x))) hnat
  rw [chevalleyPointsMap_ramifiedLaurentHom_genericTwistEquiv] at h2
  rw [h2, powerSeriesPointsMap_eq_chevalleyPointsMap, ← MonoidHom.comp_apply,
    ← chevalleyPointsMap_comp, ← MonoidHom.comp_apply, ← chevalleyPointsMap_comp]
  have hcomp : (ramifiedLaurentHom k (facetDenom x)).comp
      (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
        (RamifiedPowerSeries k (facetDenom x))
        (Algebra.ofId (PowerSeries k) (LaurentSeries k))).toRingHom =
      (HahnSeries.ofPowerSeries ℤ k).comp
        (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).toRingHom :=
    RingHom.ext fun z => ramifiedLaurentHom_lTensor_ofId k (facetDenom x) z
  rw [hcomp]

/-- **Integral points characterization of `weilFixedAlg k D x`**: the generic point attached to
`h ∈ D.points (LaurentSeries k)` extends to a `PowerSeries k`-point of `weilFixedAlg k D x` if and
only if `facetConjMap k D x h ∈ (powerSeriesPointsMap k D).range`. -/
theorem weilFixed_integral_lift_iff (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (h : D.points (LaurentSeries k)) :
    (∃ f : weilFixedAlg k D x →ₐ[PowerSeries k] PowerSeries k,
        (Algebra.ofId (PowerSeries k) (LaurentSeries k)).comp f =
          ((weilFixedPointsEquiv k D x (LaurentSeries k)).symm
            (genericTwistEquiv k D x (LaurentSeries k) h)).ofConv) ↔
      facetConjMap k D x h ∈ (powerSeriesPointsMap k D).range := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, weilFixed_integral_lift_rid k D x h f hf⟩
  · rintro ⟨g_ps, hg_ps⟩
    let O := PowerSeries k
    let O_N := RamifiedPowerSeries k (facetDenom x)
    let R := MuNAlg O (facetDenom x)
    let g_O : D.points (O_N ⊗[O] O) :=
      chevalleyPointsMap D (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).symm.toRingHom g_ps
    have hg_K : chevalleyPointsMap D
        (Algebra.TensorProduct.lTensor (S := O_N) O_N (Algebra.ofId O (LaurentSeries k))).toRingHom
        g_O = (genericTwistEquiv k D x (LaurentSeries k) h).1 := by
      apply chevalleyPointsMap_injective D (ramifiedLaurentHom_injective k (facetDenom x))
      rw [chevalleyPointsMap_ramifiedLaurentHom_genericTwistEquiv, ← MonoidHom.comp_apply,
        ← chevalleyPointsMap_comp]
      have hcomp : (ramifiedLaurentHom k (facetDenom x)).comp
          (Algebra.TensorProduct.lTensor (S := O_N) O_N
            (Algebra.ofId O (LaurentSeries k))).toRingHom =
          (HahnSeries.ofPowerSeries ℤ k).comp
            (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).toRingHom :=
        RingHom.ext fun z => ramifiedLaurentHom_lTensor_ofId k (facetDenom x) z
      rw [hcomp, chevalleyPointsMap_comp, MonoidHom.comp_apply]
      have hcancel : chevalleyPointsMap D
          (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).toRingHom g_O = g_ps := by
        dsimp only [g_O]
        rw [← MonoidHom.comp_apply, ← chevalleyPointsMap_comp]
        have hid : (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).toRingHom.comp
            (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).symm.toRingHom =
            RingHom.id (PowerSeries k) := RingHom.ext fun a => by simp
        rw [hid, chevalleyPointsMap_id, MonoidHom.id_apply]
      rw [hcancel, ← powerSeriesPointsMap_eq_chevalleyPointsMap]
      exact hg_ps
    have hg_O_mem : g_O ∈ twistFixedSubgroup k D x O := by
      rw [mem_twistFixedSubgroup_iff]
      let φR : (O ⊗[O] R) →ₐ[O] (LaurentSeries k ⊗[O] R) :=
        Algebra.TensorProduct.map (Algebra.ofId O (LaurentSeries k)) (AlgHom.id O R)
      apply chevalleyPointsMap_injective D (lTensor_map_ofId_injective k (facetDenom x))
      have hnat_tw := twistAct_natural k D x φR
        (Algebra.TensorProduct.includeRight (R := O) (A := O) (B := R))
        (chevalleyPointsMap D (Algebra.TensorProduct.lTensor (S := O_N) O_N
          (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := O) (B := R))).toRingHom g_O)
      change chevalleyPointsMap D (Algebra.TensorProduct.lTensor (S := O_N) O_N φR).toRingHom
          (twistAct k D x (O ⊗[O] R) Algebra.TensorProduct.includeRight
            (chevalleyPointsMap D (Algebra.TensorProduct.lTensor (S := O_N) O_N
              (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := O) (B := R))).toRingHom
              g_O)) =
        chevalleyPointsMap D (Algebra.TensorProduct.lTensor (S := O_N) O_N φR).toRingHom
          (chevalleyPointsMap D (Algebra.TensorProduct.lTensor (S := O_N) O_N
            (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := O) (B := R))).toRingHom g_O)
      rw [hnat_tw]
      have hcomm_lT : (Algebra.TensorProduct.lTensor (S := O_N) O_N φR).toRingHom.comp
          (Algebra.TensorProduct.lTensor (S := O_N) O_N
            (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := O) (B := R))).toRingHom =
          (Algebra.TensorProduct.lTensor (S := O_N) O_N
            (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := LaurentSeries k)
              (B := R))).toRingHom.comp
            (Algebra.TensorProduct.lTensor (S := O_N) O_N
              (Algebra.ofId O (LaurentSeries k))).toRingHom := by
        refine RingHom.ext fun z => ?_
        induction z using TensorProduct.inductionOn with
        | add u v hu hv =>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hu hv ⊢
          rw [map_add, map_add, map_add, map_add, hu, hv]
        | tmul a b => simp [φR]
      have hcomp_eq : chevalleyPointsMap D
          (Algebra.TensorProduct.lTensor (S := O_N) O_N φR).toRingHom
          (chevalleyPointsMap D (Algebra.TensorProduct.lTensor (S := O_N) O_N
            (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := O) (B := R))).toRingHom
            g_O) =
          chevalleyPointsMap D (Algebra.TensorProduct.lTensor (S := O_N) O_N
            (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := LaurentSeries k)
              (B := R))).toRingHom
            (genericTwistEquiv k D x (LaurentSeries k) h).1 := by
        rw [← MonoidHom.comp_apply, ← chevalleyPointsMap_comp, hcomm_lT,
          chevalleyPointsMap_comp, MonoidHom.comp_apply, hg_K]
      rw [hcomp_eq]
      have hφR_incR : φR.comp
          (Algebra.TensorProduct.includeRight (R := O) (A := O) (B := R)) =
          Algebra.TensorProduct.includeRight (R := O) (A := LaurentSeries k) (B := R) := by
        ext r; simp [φR]
      rw [hφR_incR]
      exact (mem_twistFixedSubgroup_iff k D x (LaurentSeries k) _).mp
        (genericTwistEquiv k D x (LaurentSeries k) h).2
    let f : weilFixedAlg k D x →ₐ[O] O :=
      ((weilFixedPointsEquiv k D x O).symm ⟨g_O, hg_O_mem⟩).ofConv
    refine ⟨f, ?_⟩
    apply WithConv.toConv_injective
    rw [toConv_ofConv]
    apply (weilFixedPointsEquiv k D x (LaurentSeries k)).injective
    apply Subtype.ext
    rw [MulEquiv.apply_symm_apply]
    have hnat := weilFixedPointsEquiv_naturality k D x (Algebra.ofId O (LaurentSeries k)) (toConv f)
    rw [ofConv_toConv] at hnat
    rw [hnat]
    have hfO : (weilFixedPointsEquiv k D x O (toConv f)).1 = g_O := by
      dsimp only [f]
      rw [toConv_ofConv, MulEquiv.apply_symm_apply]
    rw [hfO]
    exact hg_K

end IntegralPoints

end AlgebraicGeometry.Parahoric
