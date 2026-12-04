module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ConormalLocallyFree
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NodalSmoothingTangent
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace

/-!
# Normal Sheaf Base Change and Generic Unobstructedness (Pillar 5b-2)

For the algebraized projective deformation `𝒳 = Proj (formalHomogIdeal L) ↪ ℙʳ_{k⟦t⟧}` with
locally complete intersection special fiber `i : X ↪ ℙʳ_k`, this module establishes:

1. **Base change of ideal, conormal, and normal sheaves** (`projIdealSheafBaseChangeIso`,
   `projConormalBaseChangeIso`, `projNormalBaseChangeIso`) along any `R → S` for which the chart
   ideals stay injective under `S ⊗[R] -` (in particular `S = k` and `S = Frac(k⟦t⟧)`).
2. **Vanishing of `H¹(𝒳_K, N_{𝒳_K/ℙʳ_K})` and generic unobstructedness**
   (`subsingleton_cohomology_one_normalSheaf_genericFiber`,
   `isUnobstructedInProjectiveSpace_genericFiber`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial PowerSeries Module IsLocalRing
open HomogeneousLocalization
open scoped _root_.AlgebraicGeometry TensorProduct MonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open _root_.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.BrillNoetherModuli

universe u

/-! ### Section 2: Base Change of Ideal, Conormal, and Normal Sheaves -/

section NormalBaseChange

variable {R : Type u} [CommRing R] {r : ℕ}

private lemma proj_awayι_congr {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {x y : A} (hxy : x = y) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) :
    Spec.map (eqToHom (congrArg (fun a => CommRingCat.of (Away 𝒜 a)) hxy)) ≫
      Proj.awayι 𝒜 x hx Nat.one_pos = Proj.awayι 𝒜 y hy Nat.one_pos := by
  subst hxy; simp

private lemma away_eqToHom_mk {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {x y : A} (hxy : x = y) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1)
    (m : ℕ) (a : A) (ha : a ∈ 𝒜 (m • 1)) :
    (eqToHom (congrArg (fun t => CommRingCat.of (Away 𝒜 t)) hxy) :
        CommRingCat.of (Away 𝒜 x) ⟶ CommRingCat.of (Away 𝒜 y))
      (Away.mk 𝒜 hx m a ha) = Away.mk 𝒜 hy m a ha := by
  subst hxy; rfl

/-- Compatibility of `projSpaceBaseChange` with the affine chart identifications
`projectiveSpaceChartIsoSpec`. -/
theorem projSpaceBaseChange_resLE_comp_chartIsoSpec (S : Type u) [CommRing S] [Algebra R S]
    (r : ℕ) (j : Fin (r + 1)) :
    (projSpaceBaseChange S r).resLE (projectiveSpaceBasicOpen R r j)
        (projectiveSpaceBasicOpen S r j)
        (projSpaceBaseChange_preimage_basicOpen S r j).ge ≫
      (projectiveSpaceChartIsoSpec R r j).hom =
    (projectiveSpaceChartIsoSpec S r j).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.map (algebraMap R S) : MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) S)) :=
  by
  let f := projSpaceBaseChangeGradedHom (R := R) S r
  let sR := Ideal.Quotient.mk
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)).toIdeal
    (MvPolynomial.X j)
  let sS := Ideal.Quotient.mk
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).toIdeal
    (MvPolynomial.X j)
  have hsR := (⊥ : HomogeneousIdeal
    (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)).mk_X_mem_quotientGrading j
  have hsS := (⊥ : HomogeneousIdeal
    (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).mk_X_mem_quotientGrading j
  have hf_sR : f sR = sS := by
    change Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap R S) (MvPolynomial.X j)) = _
    rw [MvPolynomial.map_X]
  let eq_f : CommRingCat.of (Away
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).quotientGrading
      (f sR)) ⟶ CommRingCat.of (Away
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).quotientGrading
      sS) :=
    eqToHom (congrArg (fun t => CommRingCat.of (Away
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).quotientGrading t))
      hf_sR)
  let map_f : CommRingCat.of (Away
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)).quotientGrading
      sR) ⟶ CommRingCat.of (Away
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).quotientGrading
      sS) :=
    CommRingCat.ofHom (Away.map f sR) ≫ eq_f
  have hring : ∀ z : Away
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)).quotientGrading sR,
      chartAwayEquivMvPolynomial S r j (map_f z) =
        MvPolynomial.map (algebraMap R S) (chartAwayEquivMvPolynomial R r j z) := fun z => by
    obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective _ hsR z
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
    have hpS : MvPolynomial.map (algebraMap R S) p ∈
        MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S (m • 1) :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp).map _)
    have haS : Ideal.Quotient.mk
          (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).toIdeal
          (MvPolynomial.map (algebraMap R S) p) ∈
        (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).quotientGrading
          (m • 1) :=
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hpS
    have hmap1 : Away.map f sR (Away.mk _ hsR m _ ha) =
        Away.mk _ (Graded.map_mem f hsR) m _ haS :=
      Away.map_mk f sR hsR m _ ha
    have hmap : map_f (Away.mk _ hsR m _ ha) = Away.mk _ hsS m _ haS := by
      change eq_f (Away.map f sR (Away.mk _ hsR m _ ha)) = _
      rw [hmap1]
      exact away_eqToHom_mk hf_sR (Graded.map_mem f hsR) hsS m _ haS
    rw [hmap, chartAwayEquivMvPolynomial_mk S r j, chartAwayEquivMvPolynomial_mk R r j]
    change (TauCeti.dehomogenize (R := S) j) (MvPolynomial.map (algebraMap R S) p) =
      MvPolynomial.map (algebraMap R S) ((TauCeti.dehomogenize (R := R) j) p)
    have hcomp : ((TauCeti.dehomogenize (R := S) j).toRingHom.comp
        (MvPolynomial.map (algebraMap R S))) =
        (MvPolynomial.map (algebraMap R S)).comp (TauCeti.dehomogenize (R := R) j).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
      · intro m
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, TauCeti.dehomogenize_X]
        by_cases hm : m = j
        · subst hm; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, map_one]
        · obtain ⟨idx, rfl⟩ := Fin.exists_succAbove_eq hm
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, MvPolynomial.map_X]
    exact RingHom.congr_fun hcomp p
  let awayR : Spec (.of (Away
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)).quotientGrading
      sR)) ⟶ projectiveSpace R r :=
    Proj.awayι _ sR hsR Nat.one_pos
  let awayS : Spec (.of (Away
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).quotientGrading
      sS)) ⟶ projectiveSpace S r :=
    Proj.awayι _ sS hsS Nat.one_pos
  let awayS_f : Spec (.of (Away
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).quotientGrading
      (f sR))) ⟶ projectiveSpace S r :=
    Proj.awayι _ (f sR) (Graded.map_mem f hsR) Nat.one_pos
  have haway' : awayS_f ≫ projSpaceBaseChange S r =
      Spec.map (CommRingCat.ofHom (Away.map f sR)) ≫ awayR :=
    Proj.awayι_comp_map f _ Nat.one_pos sR hsR
  have haway : awayS ≫ projSpaceBaseChange S r = Spec.map map_f ≫ awayR := by
    have heq : awayS = Spec.map eq_f ≫ awayS_f :=
      (proj_awayι_congr hf_sR (Graded.map_mem f hsR) hsS).symm
    rw [heq, Category.assoc, haway', ← Category.assoc, ← Spec.map_comp]
  have hinv_R : (projectiveSpaceChartIsoSpec R r j).inv ≫ (projectiveSpaceBasicOpen R r j).ι =
      Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial R r j).toRingHom) ≫ awayR := by
    change (Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial R r j).toRingHom) ≫
        (Proj.basicOpenIsoSpec _ sR hsR Nat.one_pos).inv) ≫
        (Proj.basicOpen _ sR).ι = _
    rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]; rfl
  have hinv_S : (projectiveSpaceChartIsoSpec S r j).inv ≫ (projectiveSpaceBasicOpen S r j).ι =
      Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial S r j).toRingHom) ≫ awayS := by
    change (Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial S r j).toRingHom) ≫
        (Proj.basicOpenIsoSpec _ sS hsS Nat.one_pos).inv) ≫
        (Proj.basicOpen _ sS).ι = _
    rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]; rfl
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    ← cancel_mono (projectiveSpaceBasicOpen R r j).ι, Category.assoc, Category.assoc,
    Scheme.Hom.resLE_comp_ι, ← Category.assoc, hinv_S, Category.assoc,
    haway, hinv_R, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ awayR) ?_
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hring))

/-- On standard chart `D₊(Z_j)`, the ring map of `projSpaceBaseChange S r` intertwines
`projSpaceChartRingEquiv` via `MvPolynomial.map (algebraMap R S)`. -/
theorem projSpaceBaseChange_app_projSpaceChartRingEquiv (S : Type u) [CommRing S] [Algebra R S]
    (r : ℕ) (j : Fin (r + 1)) (p : MvPolynomial (Fin r) R) :
    (projectiveSpace S r).presheaf.map
        (eqToHom (projSpaceBaseChange_preimage_basicOpen S r j).symm).op
        ((projSpaceBaseChange S r).app (projectiveSpaceBasicOpen R r j)
          (projSpaceChartRingEquiv R r j p)) =
      projSpaceChartRingEquiv S r j (MvPolynomial.map (algebraMap R S) p) := by
  let VR := projectiveSpaceBasicOpen R r j
  let VS := projectiveSpaceBasicOpen S r j
  have hpre : projSpaceBaseChange S r ⁻¹ᵁ VR = VS := projSpaceBaseChange_preimage_basicOpen S r j
  have hsq := congrArg (fun f =>
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) R))).inv ≫ f.appTop ≫ VS.topIso.hom)
    (projSpaceBaseChange_resLE_comp_chartIsoSpec S r j)
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at hsq
  have hresTop : ((projSpaceBaseChange S r).resLE VR VS hpre.ge).appTop =
      VR.topIso.hom ≫ (projSpaceBaseChange S r).appLE VR VS hpre.ge ≫ VS.topIso.inv :=
    Scheme.Hom.resLE_app_top (projSpaceBaseChange S r) hpre.ge
  rw [hresTop] at hsq
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hsq
  have hrhs :
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) R))).inv ≫
        (Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S) :
          MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) S))).appTop =
      CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)) ≫
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) S))).inv :=
    (Scheme.ΓSpecIso_inv_naturality _).symm
  rw [← Category.assoc _ (Spec.map _).appTop, hrhs, Category.assoc] at hsq
  have h1 := ConcreteCategory.congr_hom hsq p
  have hlhs :
      (projectiveSpace S r).presheaf.map (eqToHom hpre.symm).op
          ((projSpaceBaseChange S r).app VR (projSpaceChartRingEquiv R r j p)) =
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) R))).inv ≫
          (projectiveSpaceChartIsoSpec R r j).hom.appTop ≫
          VR.topIso.hom ≫ (projSpaceBaseChange S r).appLE VR VS hpre.ge) p := by
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Hom.appLE]
    have hVR :
        VR.topIso.hom ((projectiveSpaceChartIsoSpec R r j).hom.appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) R))).inv p)) =
          projSpaceChartRingEquiv R r j p := rfl
    rw [hVR]
    congr 2
  have hrhs_val :
      ((CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)) ≫
          (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) S))).inv ≫
          (projectiveSpaceChartIsoSpec S r j).hom.appTop ≫ VS.topIso.hom) p) =
        projSpaceChartRingEquiv S r j (MvPolynomial.map (algebraMap R S) p) := rfl
  exact hlhs.trans (h1.trans hrhs_val)

/-- For an ideal `I ◁ R[Y]`, if `S ⊗[R] I → S ⊗[R] R[Y]` is injective, then the multiplication map
`S[Y] ⊗[R[Y]] I → I · S[Y]` is bijective. -/
private lemma bijective_mvPoly_ideal_mul_of_injective_lTensor
    (S : Type u) [CommRing S] [Algebra R S] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R))
    (hinj : Function.Injective ((I.subtype.restrictScalars R).lTensor S)) :
    let P_R := MvPolynomial (Fin n) R
    let P_S := MvPolynomial (Fin n) S
    let _ : Algebra P_R P_S := (MvPolynomial.map (algebraMap R S)).toAlgebra
    let I_S : Ideal P_S := I.map (MvPolynomial.map (algebraMap R S))
    let μ : P_S ⊗[P_R] I →ₗ[P_S] I_S :=
      TensorProduct.AlgebraTensorModule.lift
        { toFun := fun q =>
            { toFun := fun x =>
                ⟨q * MvPolynomial.map (algebraMap R S) x.1,
                  Ideal.mul_mem_left _ q (Ideal.mem_map_of_mem _ x.2)⟩
              map_add' := fun x y => Subtype.ext (by simp [map_add, mul_add])
              map_smul' := fun p x => Subtype.ext (by
                change q * MvPolynomial.map (algebraMap R S) (p * x.1) =
                  MvPolynomial.map (algebraMap R S) p * (q * MvPolynomial.map (algebraMap R S) x.1)
                rw [map_mul]; ring) }
          map_add' := fun q₁ q₂ => LinearMap.ext fun x => Subtype.ext (by
            change (q₁ + q₂) * _ = q₁ * _ + q₂ * _; ring)
          map_smul' := fun q₁ q₂ => LinearMap.ext fun x => Subtype.ext (by
            change (q₁ * q₂) * _ = q₁ * (q₂ * _); ring) }
    Function.Bijective μ := by
  classical
  intro P_R P_S _ I_S μ
  have _ : IsScalarTower R P_R P_S := IsScalarTower.of_algebraMap_eq fun r => by
    change MvPolynomial.C (algebraMap R S r) =
      MvPolynomial.map (algebraMap R S) (MvPolynomial.C r)
    rw [MvPolynomial.map_C]
  constructor
  · -- Injectivity via `ψ : P_S ⊗[P_R] I →ₗ[R] S ⊗[R] I` and `MvPolynomial.algebraTensorAlgEquiv`.
    let eAlg : S ⊗[R] P_R ≃ₐ[S] P_S := MvPolynomial.algebraTensorAlgEquiv R S
    let act (p : P_R) : (S ⊗[R] I) →ₗ[R] (S ⊗[R] I) :=
      ((LinearMap.lsmul P_R I p).restrictScalars R).lTensor S
    let _ : Module P_R (S ⊗[R] I) :=
      { smul := fun p => act p
        one_smul := fun t => by
          refine TensorProduct.inductionOn t (fun s x => ?_) (fun a b ha hb => by
            change act 1 a = a at ha; change act 1 b = b at hb
            change act 1 (a + b) = a + b
            rw [map_add, ha, hb])
          change act 1 (s ⊗ₜ[R] x) = s ⊗ₜ[R] x
          simp only [act, LinearMap.lTensor_tmul]
          change s ⊗ₜ[R] ((1 : P_R) • x) = s ⊗ₜ[R] x; rw [one_smul]
        mul_smul := fun p₁ p₂ t => by
          refine TensorProduct.inductionOn t (fun s x => ?_) (fun a b ha hb => by
            change act (p₁ * p₂) a = act p₁ (act p₂ a) at ha
            change act (p₁ * p₂) b = act p₁ (act p₂ b) at hb
            change act (p₁ * p₂) (a + b) = act p₁ (act p₂ (a + b))
            rw [map_add, ha, hb, ← map_add, ← map_add])
          change act (p₁ * p₂) (s ⊗ₜ[R] x) = act p₁ (act p₂ (s ⊗ₜ[R] x))
          simp only [act, LinearMap.lTensor_tmul]
          change s ⊗ₜ[R] ((p₁ * p₂) • x) = s ⊗ₜ[R] (p₁ • (p₂ • x)); rw [mul_smul]
        smul_zero := fun p => map_zero (act p)
        smul_add := fun p x y => map_add (act p) x y
        add_smul := fun p₁ p₂ t => by
          refine TensorProduct.inductionOn t (fun s x => ?_) (fun a b ha hb => by
            change act (p₁ + p₂) a = act p₁ a + act p₂ a at ha
            change act (p₁ + p₂) b = act p₁ b + act p₂ b at hb
            change act (p₁ + p₂) (a + b) = act p₁ (a + b) + act p₂ (a + b)
            rw [map_add, ha, hb, map_add, map_add]; abel)
          change act (p₁ + p₂) (s ⊗ₜ[R] x) = act p₁ (s ⊗ₜ[R] x) + act p₂ (s ⊗ₜ[R] x)
          simp only [act, LinearMap.lTensor_tmul]
          change s ⊗ₜ[R] ((p₁ + p₂) • x) = s ⊗ₜ[R] (p₁ • x) + s ⊗ₜ[R] (p₂ • x)
          rw [add_smul, TensorProduct.tmul_add]
        zero_smul := fun t => by
          refine TensorProduct.inductionOn t (fun s x => ?_) (fun a b ha hb => by
            change act 0 a = 0 at ha; change act 0 b = 0 at hb
            change act 0 (a + b) = 0; rw [map_add, ha, hb, add_zero])
          change act 0 (s ⊗ₜ[R] x) = 0
          simp only [act, LinearMap.lTensor_tmul]
          change s ⊗ₜ[R] ((0 : P_R) • x) = 0; rw [zero_smul, TensorProduct.tmul_zero] }
    have hcoeff_add : ∀ (a b : P_S) (m : Fin n →₀ ℕ),
        (a + b).coeff m = a.coeff m + b.coeff m :=
      fun a b m => map_add (MvPolynomial.lcoeff S m) a b
    let ψ_bilin : P_S →ₗ[P_R] (I →ₗ[P_R] S ⊗[R] I) :=
      { toFun := fun q =>
          { toFun := fun x =>
              ∑ m ∈ q.support, q.coeff m ⊗ₜ[R] (MvPolynomial.monomial m (1 : R) • x)
            map_add' := fun x y => by
              simp only [smul_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
            map_smul' := fun p x => by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              change q.coeff m ⊗ₜ[R] (MvPolynomial.monomial m (1 : R) • (p • x)) =
                q.coeff m ⊗ₜ[R] (p • (MvPolynomial.monomial m (1 : R) • x))
              rw [smul_comm] }
        map_add' := fun q₁ q₂ => LinearMap.ext fun x => by
          have hsupp : (q₁ + q₂).support ⊆ q₁.support ∪ q₂.support := MvPolynomial.support_add
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [Finset.sum_subset hsupp (fun m _ hm => by
            rw [MvPolynomial.notMem_support_iff.mp hm, TensorProduct.zero_tmul])]
          simp_rw [hcoeff_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
          rw [← Finset.sum_subset Finset.subset_union_left (fun m _ hm => by
            rw [MvPolynomial.notMem_support_iff.mp hm, TensorProduct.zero_tmul])]
          rw [← Finset.sum_subset Finset.subset_union_right (fun m _ hm => by
            rw [MvPolynomial.notMem_support_iff.mp hm, TensorProduct.zero_tmul])]
        map_smul' := fun p q => LinearMap.ext fun x => by
          change ∑ m ∈ (MvPolynomial.map (algebraMap R S) p * q).support,
              (MvPolynomial.map (algebraMap R S) p * q).coeff m ⊗ₜ[R]
                (MvPolynomial.monomial m (1 : R) • x) =
            p • ∑ m ∈ q.support, q.coeff m ⊗ₜ[R] (MvPolynomial.monomial m (1 : R) • x)
          rw [Finset.smul_sum]
          have hrhs_eq : ∑ m ∈ q.support,
                p • (q.coeff m ⊗ₜ[R] (MvPolynomial.monomial m (1 : R) • x)) =
              ∑ m ∈ q.support,
                q.coeff m ⊗ₜ[R] (MvPolynomial.monomial m (1 : R) • (p • x)) :=
            Finset.sum_congr rfl fun m _ => by
              change q.coeff m ⊗ₜ[R] (p • (MvPolynomial.monomial m (1 : R) • x)) = _
              rw [smul_comm]
          rw [hrhs_eq]
          symm
          refine MvPolynomial.induction_on' p (fun d c => ?_) (fun p₁ p₂ hp₁ hp₂ => ?_)
          · have hmap : MvPolynomial.map (algebraMap R S) (MvPolynomial.monomial d c) =
                MvPolynomial.monomial d (algebraMap R S c) := MvPolynomial.map_monomial _ _ _
            rw [hmap]
            have hrhs : ∑ m ∈ (MvPolynomial.monomial d (algebraMap R S c) * q).support,
                  (MvPolynomial.monomial d (algebraMap R S c) * q).coeff m ⊗ₜ[R]
                    (MvPolynomial.monomial m (1 : R) • x) =
                ∑ m ∈ q.support,
                  (algebraMap R S c * q.coeff m) ⊗ₜ[R]
                    (MvPolynomial.monomial (d + m) (1 : R) • x) := by
              have hsub : (MvPolynomial.monomial d (algebraMap R S c) * q).support ⊆
                  q.support.image (d + ·) := by
                intro m hm
                rw [MvPolynomial.mem_support_iff] at hm
                rw [Finset.mem_image]
                by_contra hnone
                apply hm
                rw [MvPolynomial.coeff_monomial_mul']
                split_ifs with hle
                · have hne : m - d ∉ q.support := fun hmem =>
                    hnone ⟨m - d, hmem, add_tsub_cancel_of_le hle⟩
                  rw [MvPolynomial.notMem_support_iff.mp hne, mul_zero]
                · rfl
              rw [Finset.sum_subset hsub (fun m _ hm => by
                rw [MvPolynomial.notMem_support_iff.mp hm, TensorProduct.zero_tmul])]
              rw [Finset.sum_image (fun a _ b _ hab => add_left_cancel hab)]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [MvPolynomial.coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left]
            rw [hrhs]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hsm : algebraMap R S c * q.coeff m = c • q.coeff m :=
              (Algebra.smul_def c (q.coeff m)).symm
            rw [hsm, TensorProduct.smul_tmul]
            congr 1
            rw [smul_smul, MvPolynomial.monomial_mul_monomial, one_mul, add_comm m d]
            have hc : MvPolynomial.monomial (d + m) c =
                c • MvPolynomial.monomial (d + m) (1 : R) := by
              rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
            rw [hc, smul_assoc]
          · rw [map_add, add_mul]
            have hsupp : (MvPolynomial.map (algebraMap R S) p₁ * q +
                MvPolynomial.map (algebraMap R S) p₂ * q).support ⊆
                (MvPolynomial.map (algebraMap R S) p₁ * q).support ∪
                (MvPolynomial.map (algebraMap R S) p₂ * q).support :=
              MvPolynomial.support_add
            rw [Finset.sum_subset hsupp (fun m _ hm => by
              rw [MvPolynomial.notMem_support_iff.mp hm, TensorProduct.zero_tmul])]
            simp_rw [hcoeff_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
            rw [← Finset.sum_subset Finset.subset_union_left (fun m _ hm => by
              rw [MvPolynomial.notMem_support_iff.mp hm, TensorProduct.zero_tmul])]
            rw [← Finset.sum_subset Finset.subset_union_right (fun m _ hm => by
              rw [MvPolynomial.notMem_support_iff.mp hm, TensorProduct.zero_tmul])]
            rw [← hp₁, ← hp₂, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [add_smul, smul_add, TensorProduct.tmul_add] }
    let ψ : P_S ⊗[P_R] I →ₗ[P_R] S ⊗[R] I := TensorProduct.lift ψ_bilin
    let eCancel : S ⊗[R] I →ₗ[R] P_S ⊗[P_R] I :=
      TensorProduct.lift
        { toFun := fun s =>
            { toFun := fun x => MvPolynomial.C s ⊗ₜ[P_R] x
              map_add' := fun x y => TensorProduct.tmul_add _ x y
              map_smul' := fun c x => by
                change MvPolynomial.C s ⊗ₜ[P_R] (c • x) =
                  c • (MvPolynomial.C s ⊗ₜ[P_R] x)
                rw [← algebraMap_smul P_R c x, TensorProduct.tmul_smul, algebraMap_smul] }
          map_add' := fun s₁ s₂ => LinearMap.ext fun x => by
            change MvPolynomial.C (s₁ + s₂) ⊗ₜ[P_R] x = _
            rw [map_add, TensorProduct.add_tmul]
            rfl
          map_smul' := fun c s => LinearMap.ext fun x => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
            have hC : MvPolynomial.C (c • s) = c • (MvPolynomial.C s : P_S) := by
              rw [Algebra.smul_def, map_mul, Algebra.smul_def,
                IsScalarTower.algebraMap_apply R S P_S, MvPolynomial.algebraMap_eq]
            rw [hC, ← TensorProduct.smul_tmul'] }
    have hψ_inj : Function.Injective ψ := by
      have hleft : ∀ t : P_S ⊗[P_R] I, eCancel (ψ t) = t := fun t => by
        refine TensorProduct.inductionOn t (fun q x => ?_) (fun a b ha hb => by
          rw [map_add, map_add, ha, hb])
        change eCancel (∑ m ∈ q.support,
          q.coeff m ⊗ₜ[R] (MvPolynomial.monomial m (1 : R) • x)) = q ⊗ₜ[P_R] x
        rw [map_sum]
        have hterm : ∀ m ∈ q.support,
            eCancel (q.coeff m ⊗ₜ[R] (MvPolynomial.monomial m (1 : R) • x)) =
              MvPolynomial.monomial m (q.coeff m) ⊗ₜ[P_R] x := fun m _ => by
          change MvPolynomial.C (q.coeff m) ⊗ₜ[P_R] (MvPolynomial.monomial m (1 : R) • x) = _
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          congr 1
          rw [Algebra.smul_def]
          change MvPolynomial.map (algebraMap R S) (MvPolynomial.monomial m (1 : R)) *
            MvPolynomial.C (q.coeff m) = MvPolynomial.monomial m (q.coeff m)
          rw [MvPolynomial.map_monomial, map_one, mul_comm, ← MvPolynomial.smul_eq_C_mul,
            MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl hterm, ← TensorProduct.sum_tmul, ← MvPolynomial.as_sum q]
      exact Function.LeftInverse.injective hleft
    have hcomp : ∀ t : P_S ⊗[P_R] I,
        eAlg (((I.subtype.restrictScalars R).lTensor S) (ψ t)) = (μ t).1 := fun t => by
      refine TensorProduct.inductionOn t (fun q x => ?_) (fun a b ha hb => by
        rw [map_add, map_add, map_add, map_add, Submodule.coe_add, ha, hb])
      change eAlg (((I.subtype.restrictScalars R).lTensor S) (∑ m ∈ q.support,
        q.coeff m ⊗ₜ[R] (MvPolynomial.monomial m (1 : R) • x))) =
        q * MvPolynomial.map (algebraMap R S) x.1
      rw [map_sum, map_sum]
      have hterm : ∀ m ∈ q.support,
          eAlg (((I.subtype.restrictScalars R).lTensor S)
              (q.coeff m ⊗ₜ[R] (MvPolynomial.monomial m (1 : R) • x))) =
            MvPolynomial.monomial m (q.coeff m) * MvPolynomial.map (algebraMap R S) x.1 :=
        fun m _ => by
        change eAlg (q.coeff m ⊗ₜ[R] (MvPolynomial.monomial m (1 : R) * x.1)) = _
        rw [MvPolynomial.algebraTensorAlgEquiv_tmul, map_mul, MvPolynomial.map_monomial, map_one,
          ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← MvPolynomial.as_sum q]
    intro t₁ t₂ hμ
    apply hψ_inj
    apply hinj
    apply eAlg.injective
    rw [hcomp t₁, hcomp t₂, hμ]
  · -- Surjectivity of `μ`.
    rintro ⟨y, hy⟩
    refine Submodule.span_induction (p := fun y hy => ∃ t, μ t = ⟨y, hy⟩) ?_
      ⟨0, Subtype.ext (by simp)⟩
      (fun a b ha hb ⟨ta, hta⟩ ⟨tb, htb⟩ =>
        ⟨ta + tb, Subtype.ext (by
          rw [map_add, Submodule.coe_add, congrArg Subtype.val hta, congrArg Subtype.val htb])⟩)
      (fun q a ha ⟨ta, hta⟩ =>
        ⟨q • ta, Subtype.ext (by
          rw [map_smul, SetLike.val_smul, congrArg Subtype.val hta])⟩) hy
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(1 : P_S) ⊗ₜ[P_R] ⟨x, hx⟩, Subtype.ext (by change 1 * _ = _; rw [one_mul])⟩

/-- For any ideal `I ◁ k⟦t⟧[Y]` with `k⟦t⟧`-flat quotient, `I.subtype.lTensor k` is injective. -/
lemma injective_lTensor_subtype_of_flat_powerSeries
    {k : Type u} [Field k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) (PowerSeries k)))
    (hflat : Module.Flat (PowerSeries k) (MvPolynomial (Fin n) (PowerSeries k) ⧸ I)) :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    Function.Injective ((I.subtype.restrictScalars (PowerSeries k)).lTensor k) := by
  let R := PowerSeries k
  let P_R := MvPolynomial (Fin n) R
  let _ : Algebra R k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  have hreg : IsSMulRegular (P_R ⧸ I) (PowerSeries.X : R) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero)
  let κ := R ⧸ IsLocalRing.maximalIdeal R
  let eκ : κ ≃+* k := powerSeriesQuotMaximalEquiv k
  have heκ_alg : ∀ r : R, eκ (algebraMap R κ r) = algebraMap R k r := fun r => rfl
  let eκL : κ ≃ₗ[R] k :=
    { toFun := eκ
      invFun := eκ.symm
      left_inv := eκ.symm_apply_apply
      right_inv := eκ.apply_symm_apply
      map_add' := eκ.map_add
      map_smul' := fun r x => by
        change eκ (algebraMap R κ r * x) = algebraMap R k r * eκ x
        rw [map_mul, heκ_alg] }
  let eI : k ⊗[R] I ≃ₗ[R] I ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R I)) :=
    (TensorProduct.congr eκL.symm (LinearEquiv.refl R I)).trans
      (TensorProduct.quotTensorEquivQuotSMul I (IsLocalRing.maximalIdeal R))
  let eP : k ⊗[R] P_R ≃ₗ[R] P_R ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R P_R)) :=
    (TensorProduct.congr eκL.symm (LinearEquiv.refl R P_R)).trans
      (TensorProduct.quotTensorEquivQuotSMul P_R (IsLocalRing.maximalIdeal R))
  let qMap : (I ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R I))) →ₗ[R]
      (P_R ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R P_R))) :=
    Submodule.mapQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R I))
      (IsLocalRing.maximalIdeal R • (⊤ : Submodule R P_R)) (I.subtype.restrictScalars R) (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'', Submodule.map_top]
        exact Submodule.smul_mono le_rfl le_top)
  have hcomm : eP.toLinearMap.comp ((I.subtype.restrictScalars R).lTensor k) =
      qMap.comp eI.toLinearMap := by
    apply LinearMap.ext; intro t
    refine TensorProduct.inductionOn t (fun c x => ?_) (fun a b ha hb => by
      simp only [map_add, ha, hb])
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eκ.symm c)
    have hcr : eκ.symm c = Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r := hr.symm
    change eP (c ⊗ₜ[R] x.1) = qMap (eI (c ⊗ₜ[R] x))
    dsimp only [eP, eI, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    change (TensorProduct.quotTensorEquivQuotSMul P_R (IsLocalRing.maximalIdeal R))
        (eκ.symm c ⊗ₜ[R] x.1) =
      qMap ((TensorProduct.quotTensorEquivQuotSMul I (IsLocalRing.maximalIdeal R))
        (eκ.symm c ⊗ₜ[R] x))
    rw [hcr, TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
      TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
    dsimp only [qMap]
    exact (Submodule.mapQ_apply (IsLocalRing.maximalIdeal R • (⊤ : Submodule R I))
      (IsLocalRing.maximalIdeal R • (⊤ : Submodule R P_R))
      (I.subtype.restrictScalars R) (r • x)).symm
  have hq_inj : Function.Injective qMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hx0 : Submodule.Quotient.mk (p := IsLocalRing.maximalIdeal R • (⊤ : Submodule R P_R))
        x.1 = 0 := hz
    rw [Submodule.Quotient.mk_eq_zero,
      maximalIdeal_smul_top_eq_range_lsmul PowerSeries.irreducible_X] at hx0
    obtain ⟨b, hb⟩ := hx0
    have hbI : b ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply hreg
      have hX : (PowerSeries.X : R) • Ideal.Quotient.mk I b = Ideal.Quotient.mk I x.1 := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R P_R (P_R ⧸ I)]
        change Ideal.Quotient.mk I (algebraMap R P_R PowerSeries.X) * Ideal.Quotient.mk I b = _
        rw [← map_mul, ← Algebra.smul_def]
        exact congrArg (Ideal.Quotient.mk I) hb
      change (PowerSeries.X : R) • Ideal.Quotient.mk I b = (PowerSeries.X : R) • 0
      rw [smul_zero, hX, Ideal.Quotient.eq_zero_iff_mem]
      exact x.2
    rw [Submodule.Quotient.mk_eq_zero,
      maximalIdeal_smul_top_eq_range_lsmul PowerSeries.irreducible_X]
    exact ⟨⟨b, hbI⟩, Subtype.ext hb⟩
  intro _ x y hxy
  apply eI.injective
  apply hq_inj
  have h1 := congrArg (fun f => f x) (congrArg DFunLike.coe hcomm)
  have h2 := congrArg (fun f => f y) (congrArg DFunLike.coe hcomm)
  change eP (((I.subtype.restrictScalars R).lTensor k) x) = qMap (eI x) at h1
  change eP (((I.subtype.restrictScalars R).lTensor k) y) = qMap (eI y) at h2
  rw [← h1, ← h2, hxy]

private lemma mem_sections_congr {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {U V : Y.Opens} (h : U = V) (x : Γ(Y, U)) :
    x ∈ I.sections U ↔ Y.presheaf.map (eqToHom h.symm).op x ∈ I.sections V := by
  subst h; simp

/-- Pure-algebra tensor equivalence along compatible ring and semilinear module equivalences. -/
private lemma ringEquiv_tensor_equiv
    {P_R P_S A B : Type u} [CommRing P_R] [CommRing P_S] [Algebra P_R P_S]
    [CommRing A] [CommRing B] [Algebra A B]
    {M_R : Type u} [AddCommGroup M_R] [Module P_R M_R]
    {M_A : Type u} [AddCommGroup M_A] [Module A M_A]
    {Q : Type u} [AddCommGroup Q] [Module B Q]
    (eA : P_R ≃+* A) (eB : P_S ≃+* B)
    (hcomm : ∀ p : P_R, algebraMap A B (eA p) = eB (algebraMap P_R P_S p))
    (eM : M_R ≃+ M_A) (heM : ∀ (p : P_R) (x : M_R), eM (p • x) = eA p • eM x)
    (ePull : B ⊗[A] M_A ≃ₗ[B] Q) :
    ∃ e : P_S ⊗[P_R] M_R ≃+ Q,
      ∀ (q : P_S) (x : M_R), e (q ⊗ₜ[P_R] x) = ePull (eB q ⊗ₜ[A] eM x) := by
  let toFun : P_S ⊗[P_R] M_R →+ Q := by
    let _ : Module P_R Q := Module.compHom Q ((algebraMap A B).comp eA.toRingHom)
    let bil : P_S →ₗ[P_R] M_R →ₗ[P_R] Q :=
      { toFun := fun q =>
          { toFun := fun x => ePull (eB q ⊗ₜ[A] eM x)
            map_add' := fun x y => by rw [eM.map_add, TensorProduct.tmul_add, ePull.map_add]
            map_smul' := fun p x => by
              change ePull (eB q ⊗ₜ[A] eM (p • x)) = algebraMap A B (eA p) • ePull (eB q ⊗ₜ[A] eM x)
              rw [heM, ← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
                ← TensorProduct.smul_tmul', ePull.map_smul] }
        map_add' := fun q₁ q₂ => LinearMap.ext fun x => by
          change ePull (eB (q₁ + q₂) ⊗ₜ[A] eM x) =
            ePull (eB q₁ ⊗ₜ[A] eM x) + ePull (eB q₂ ⊗ₜ[A] eM x)
          rw [eB.map_add, TensorProduct.add_tmul, ePull.map_add]
        map_smul' := fun p q => LinearMap.ext fun x => by
          change ePull (eB (p • q) ⊗ₜ[A] eM x) =
            algebraMap A B (eA p) • ePull (eB q ⊗ₜ[A] eM x)
          rw [Algebra.smul_def, eB.map_mul, ← hcomm p, ← smul_eq_mul, ← TensorProduct.smul_tmul',
            ePull.map_smul] }
    exact (TensorProduct.lift bil).toAddMonoidHom
  let invPair : { f : Q →+ P_S ⊗[P_R] M_R //
      ∀ b w, f (ePull (b ⊗ₜ[A] w)) = eB.symm b ⊗ₜ[P_R] eM.symm w } := by
    let _ : Module A (P_S ⊗[P_R] M_R) := Module.compHom _ eA.symm.toRingHom
    let bil : B →ₗ[A] M_A →ₗ[A] P_S ⊗[P_R] M_R :=
      { toFun := fun b =>
          { toFun := fun s => eB.symm b ⊗ₜ[P_R] eM.symm s
            map_add' := fun x y => by rw [eM.symm.map_add, TensorProduct.tmul_add]
            map_smul' := fun r s => by
              have hsymm : eM.symm (r • s) = eA.symm r • eM.symm s :=
                eM.injective (by
                  rw [heM, eA.apply_symm_apply, eM.apply_symm_apply, eM.apply_symm_apply])
              change eB.symm b ⊗ₜ[P_R] eM.symm (r • s) = eA.symm r • (eB.symm b ⊗ₜ[P_R] eM.symm s)
              rw [hsymm, TensorProduct.tmul_smul] }
        map_add' := fun b₁ b₂ => LinearMap.ext fun s => by
          change eB.symm (b₁ + b₂) ⊗ₜ[P_R] eM.symm s =
            eB.symm b₁ ⊗ₜ[P_R] eM.symm s + eB.symm b₂ ⊗ₜ[P_R] eM.symm s
          rw [eB.symm.map_add, TensorProduct.add_tmul]
        map_smul' := fun r b => LinearMap.ext fun s => by
          have hsymm : eB.symm (r • b) = eA.symm r • eB.symm b := by
            apply eB.injective
            rw [Algebra.smul_def, Algebra.smul_def, eB.map_mul, eB.apply_symm_apply,
              eB.apply_symm_apply, ← hcomm, eA.apply_symm_apply]
          change eB.symm (r • b) ⊗ₜ[P_R] eM.symm s = eA.symm r • (eB.symm b ⊗ₜ[P_R] eM.symm s)
          rw [hsymm, TensorProduct.smul_tmul'] }
    refine ⟨(TensorProduct.lift bil).toAddMonoidHom.comp ePull.symm.toAddMonoidHom, fun b w => ?_⟩
    change TensorProduct.lift bil (ePull.symm (ePull (b ⊗ₜ[A] w))) = _
    rw [ePull.symm_apply_apply, TensorProduct.lift.tmul]
    rfl
  refine ⟨
    { toFun := toFun
      invFun := invPair.1
      left_inv := fun t => by
        refine TensorProduct.inductionOn t (fun q x => ?_) (fun a b ha hb => by
          rw [toFun.map_add, invPair.1.map_add, ha, hb])
        change invPair.1 (ePull (eB q ⊗ₜ[A] eM x)) = q ⊗ₜ[P_R] x
        rw [invPair.2, eB.symm_apply_apply, eM.symm_apply_apply]
      right_inv := fun s => by
        obtain ⟨t, rfl⟩ := ePull.surjective s
        refine TensorProduct.inductionOn t (fun b w => ?_) (fun a c ha hc => by
          rw [ePull.map_add, invPair.1.map_add, toFun.map_add, ha, hc])
        change toFun (invPair.1 (ePull (b ⊗ₜ[A] w))) = ePull (b ⊗ₜ[A] w)
        rw [invPair.2]
        change ePull (eB (eB.symm b) ⊗ₜ[A] eM (eM.symm w)) = ePull (b ⊗ₜ[A] w)
        rw [eB.apply_symm_apply, eM.apply_symm_apply]
      map_add' := toFun.map_add }, fun q x => rfl⟩

/-- Polymorphic abstract-scheme helper: if `g : Y' ⟶ Y` maps affine open `V` to affine open
`g ⁻¹ᵁ V` and under ring equivalences `P_R ≃+* Γ(Y, V)` and `P_S ≃+* Γ(Y', g ⁻¹ᵁ V)` the ideal
sheaves `I` and `I.comap g` correspond to `I_R` and `I_S` with bijective multiplication
`μ : P_S ⊗[P_R] I_R →ₗ[P_S] I_S`, then `(I.pullbackSheafHom g).app (g ⁻¹ᵁ V)` is bijective. -/
private lemma bijective_pullbackSheafHom_app_of_ringEquiv
    {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (I : Scheme.IdealSheafData Y)
    {V : Y.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen (g ⁻¹ᵁ V))
    {P_R P_S : Type u} [CommRing P_R] [CommRing P_S] [Algebra P_R P_S]
    (I_R : Ideal P_R) (I_S : Ideal P_S)
    (eVR : P_R ≃+* Γ(Y, V)) (eVS : P_S ≃+* Γ(Y', g ⁻¹ᵁ V))
    (hcomm : ∀ p : P_R, g.app V (eVR p) = eVS (algebraMap P_R P_S p))
    (hmemR : ∀ p : P_R, p ∈ I_R ↔ eVR p ∈ I.sections V)
    (hmemS : ∀ q : P_S, q ∈ I_S ↔ eVS q ∈ (I.comap g).sections (g ⁻¹ᵁ V))
    (μ : P_S ⊗[P_R] I_R →ₗ[P_S] I_S)
    (hμ_tmul : ∀ (q : P_S) (x : I_R), (μ (q ⊗ₜ[P_R] x)).1 = q * algebraMap P_R P_S x.1)
    (hμ_bij : Function.Bijective μ) :
    Function.Bijective ((I.pullbackSheafHom g).app (g ⁻¹ᵁ V)) := by
  let ιR (s : Γ(I.sheaf, V)) : Γ(Y, V) := Scheme.Modules.Hom.app I.sheafι V s
  have hιR_mk : ∀ (a : Γ(Y, V)) (ha : a ∈ I.sections V), ιR (I.sectionMk a ha) = a :=
    fun a ha => I.sheafι_app_sectionMk a ha
  have hιR_mem : ∀ s : Γ(I.sheaf, V), ιR s ∈ I.sections V := I.sheafι_app_mem V
  have hιR_inj : Function.Injective ιR := I.sheafι_app_injective V
  have hιR_add : ∀ s₁ s₂ : Γ(I.sheaf, V), ιR (s₁ + s₂) = ιR s₁ + ιR s₂ :=
    fun s₁ s₂ => map_add (Scheme.Modules.Hom.app I.sheafι V).hom s₁ s₂
  have hιR_smul : ∀ (r : Γ(Y, V)) (s : Γ(I.sheaf, V)), ιR (r • s) = r * ιR s :=
    fun r s => (Scheme.Modules.Hom.app_smul I.sheafι r s).trans (smul_eq_mul r (ιR s))
  let eIR : I_R ≃+ Γ(I.sheaf, V) :=
    { toFun := fun x => I.sectionMk (eVR x.1) ((hmemR x.1).mp x.2)
      invFun := fun s => ⟨eVR.symm (ιR s),
        (hmemR _).mpr (by rw [eVR.apply_symm_apply]; exact hιR_mem s)⟩
      left_inv := fun x => Subtype.ext (by
        change eVR.symm (ιR (I.sectionMk (eVR x.1) _)) = x.1
        rw [hιR_mk, eVR.symm_apply_apply])
      right_inv := fun s => hιR_inj (by
        change ιR (I.sectionMk (eVR (eVR.symm (ιR s))) _) = ιR s
        rw [hιR_mk, eVR.apply_symm_apply])
      map_add' := fun x y => hιR_inj (by
        change ιR (I.sectionMk (eVR (x.1 + y.1)) _) =
          ιR (I.sectionMk (eVR x.1) _ + I.sectionMk (eVR y.1) _)
        rw [hιR_add, hιR_mk, hιR_mk, hιR_mk, map_add]) }
  have heIR_smul : ∀ (p : P_R) (x : I_R), eIR (p • x) = eVR p • eIR x := fun p x =>
    hιR_inj (by
      rw [hιR_smul]
      change ιR (I.sectionMk (eVR (p * x.1)) _) = eVR p * ιR (I.sectionMk (eVR x.1) _)
      rw [hιR_mk, hιR_mk, map_mul])
  let ιS (s : Γ((I.comap g).sheaf, g ⁻¹ᵁ V)) : Γ(Y', g ⁻¹ᵁ V) :=
    Scheme.Modules.Hom.app (I.comap g).sheafι (g ⁻¹ᵁ V) s
  have hιS_mk : ∀ (a : Γ(Y', g ⁻¹ᵁ V)) (ha : a ∈ (I.comap g).sections (g ⁻¹ᵁ V)),
      ιS ((I.comap g).sectionMk a ha) = a :=
    fun a ha => (I.comap g).sheafι_app_sectionMk a ha
  have hιS_mem : ∀ s : Γ((I.comap g).sheaf, g ⁻¹ᵁ V), ιS s ∈ (I.comap g).sections (g ⁻¹ᵁ V) :=
    (I.comap g).sheafι_app_mem (g ⁻¹ᵁ V)
  have hιS_inj : Function.Injective ιS := (I.comap g).sheafι_app_injective (g ⁻¹ᵁ V)
  have hιS_add : ∀ s₁ s₂ : Γ((I.comap g).sheaf, g ⁻¹ᵁ V), ιS (s₁ + s₂) = ιS s₁ + ιS s₂ :=
    fun s₁ s₂ => map_add (Scheme.Modules.Hom.app (I.comap g).sheafι (g ⁻¹ᵁ V)).hom s₁ s₂
  have hιS_smul : ∀ (r : Γ(Y', g ⁻¹ᵁ V)) (s : Γ((I.comap g).sheaf, g ⁻¹ᵁ V)),
      ιS (r • s) = r * ιS s := fun r s =>
    (Scheme.Modules.Hom.app_smul (I.comap g).sheafι r s).trans (smul_eq_mul r (ιS s))
  let eIS : I_S ≃+ Γ((I.comap g).sheaf, g ⁻¹ᵁ V) :=
    { toFun := fun x => (I.comap g).sectionMk (eVS x.1) ((hmemS x.1).mp x.2)
      invFun := fun s => ⟨eVS.symm (ιS s),
        (hmemS _).mpr (by rw [eVS.apply_symm_apply]; exact hιS_mem s)⟩
      left_inv := fun x => Subtype.ext (by
        change eVS.symm (ιS ((I.comap g).sectionMk (eVS x.1) _)) = x.1
        rw [hιS_mk, eVS.symm_apply_apply])
      right_inv := fun s => hιS_inj (by
        change ιS ((I.comap g).sectionMk (eVS (eVS.symm (ιS s))) _) = ιS s
        rw [hιS_mk, eVS.apply_symm_apply])
      map_add' := fun x y => hιS_inj (by
        change ιS ((I.comap g).sectionMk (eVS (x.1 + y.1)) _) =
          ιS ((I.comap g).sectionMk (eVS x.1) _ + (I.comap g).sectionMk (eVS y.1) _)
        rw [hιS_add, hιS_mk, hιS_mk, hιS_mk, map_add]) }
  have heIS_smul : ∀ (q : P_S) (x : I_S), eIS (q • x) = eVS q • eIS x := fun q x =>
    hιS_inj (by
      rw [hιS_smul]
      change ιS ((I.comap g).sectionMk (eVS (q * x.1)) _) =
        eVS q * ιS ((I.comap g).sectionMk (eVS x.1) _)
      rw [hιS_mk, hιS_mk, map_mul])
  let _ : Algebra Γ(Y, V) Γ(Y', g ⁻¹ᵁ V) := (g.app V).hom.toAlgebra
  let eAlgIso := ModuleCat.extendScalarsAlgebraMapIso (S := Γ(Y', g ⁻¹ᵁ V))
    (ModuleCat.of Γ(Y, V) Γ(I.sheaf, V))
  let ePullAlg : Γ(Y', g ⁻¹ᵁ V) ⊗[Γ(Y, V)] Γ(I.sheaf, V) ≃ₗ[Γ(Y', g ⁻¹ᵁ V)]
      Γ((Scheme.Modules.pullback g).obj I.sheaf, g ⁻¹ᵁ V) :=
    eAlgIso.symm.toLinearEquiv.trans (g.pullbackSectionsEquiv I.sheaf hV hV')
  have hePullAlg_one : ∀ w : Γ(I.sheaf, V),
      ePullAlg ((1 : Γ(Y', g ⁻¹ᵁ V)) ⊗ₜ[Γ(Y, V)] w) = g.pullbackSections I.sheaf V w := fun w => by
    change g.pullbackSectionsEquiv I.sheaf hV hV'
        (eAlgIso.inv ((1 : Γ(Y', g ⁻¹ᵁ V)) ⊗ₜ[Γ(Y, V)] w)) = _
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
    exact g.pullbackSectionsEquiv_one_tmul I.sheaf hV hV' w
  obtain ⟨eTens, heTens⟩ := ringEquiv_tensor_equiv eVR eVS hcomm eIR heIR_smul ePullAlg
  have hcomp_eq : ∀ t : P_S ⊗[P_R] I_R,
      (I.pullbackSheafHom g).app (g ⁻¹ᵁ V) (eTens t) = eIS (μ t) := fun t => by
    refine TensorProduct.inductionOn t (fun q x => ?_) (fun a b ha hb => by
      rw [eTens.map_add, map_add ((I.pullbackSheafHom g).app (g ⁻¹ᵁ V)).hom,
        μ.map_add, eIS.map_add, ha, hb])
    have htmul : eVS q ⊗ₜ[Γ(Y, V)] eIR x =
        eVS q • ((1 : Γ(Y', g ⁻¹ᵁ V)) ⊗ₜ[Γ(Y, V)] eIR x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [heTens q x, htmul, ePullAlg.map_smul, Scheme.Modules.Hom.app_smul, hePullAlg_one,
      g.pullbackSections_apply I.sheaf V (eIR x),
      Scheme.IdealSheafData.pullbackSheafHom_app_unit_app]
    have hxS : algebraMap P_R P_S x.1 ∈ I_S := by
      have hg := Scheme.IdealSheafData.app_mem_sections_comap I g ((hmemR x.1).mp x.2)
      rw [hcomm x.1] at hg
      exact (hmemS _).mpr hg
    have h1 : (I.comap g).sectionMk (g.app V (Scheme.Modules.Hom.app I.sheafι V (eIR x)))
          (Scheme.IdealSheafData.app_mem_sections_comap I g (I.sheafι_app_mem V (eIR x))) =
        eIS ⟨algebraMap P_R P_S x.1, hxS⟩ := by
      apply hιS_inj
      rw [hιS_mk]
      change g.app V (ιR (I.sectionMk (eVR x.1) _)) = ιS ((I.comap g).sectionMk _ _)
      rw [hιR_mk, hιS_mk, hcomm x.1]
    rw [h1, ← heIS_smul]
    exact congrArg eIS (Subtype.ext (hμ_tmul q x).symm)
  have hcomp_bij : Function.Bijective
      (fun t => (I.pullbackSheafHom g).app (g ⁻¹ᵁ V) (eTens t)) := by
    have hfun : (fun t => (I.pullbackSheafHom g).app (g ⁻¹ᵁ V) (eTens t)) = eIS ∘ μ :=
      funext hcomp_eq
    rw [hfun]
    exact eIS.bijective.comp hμ_bij
  exact (Function.Bijective.of_comp_iff _ eTens.bijective).mp hcomp_bij

/-- Base change of the ideal sheaf `g_P^* ℐ ⟶ ℐ_S` along `projSpaceBaseChange S r` is an
isomorphism whenever every chart ideal remains injective under `S ⊗[R] -`. -/
theorem isIso_pullbackSheafHom_projSpaceBaseChange (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (hinj : ∀ j : Fin (r + 1), Function.Injective
      (((J.toIdeal.map (TauCeti.dehomogenize j)).subtype.restrictScalars R).lTensor S)) :
    IsIso ((projClosedImmersion J).ker.pullbackSheafHom (projSpaceBaseChange S r)) := by
  let g := projSpaceBaseChange (R := R) S r
  let i_R := projClosedImmersion J
  let i_S := projClosedImmersion (baseChangeHomogIdeal S J)
  have hker_comap : i_S.ker = i_R.ker.comap g :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback i_R
      (isPullback_projClosedImmersion_baseChange S J)
  let V_R : Fin (r + 1) → (projectiveSpace R r).Opens := projectiveSpaceBasicOpen R r
  let V_S : Fin (r + 1) → (projectiveSpace S r).Opens := projectiveSpaceBasicOpen S r
  have hpre : ∀ j : Fin (r + 1), g ⁻¹ᵁ V_R j = V_S j :=
    projSpaceBaseChange_preimage_basicOpen S r
  have hcov : ⨆ j : Fin (r + 1), g ⁻¹ᵁ V_R j = ⊤ := by
    simp_rw [hpre]; exact iSup_projectiveSpaceBasicOpen S r
  refine Scheme.Modules.Hom.isIso_of_bijective_app (i_R.ker.pullbackSheafHom g)
    (U := fun j => g ⁻¹ᵁ V_R j)
    (fun j => hpre j ▸ isAffineOpen_projectiveSpaceBasicOpen S r j) hcov fun j => ?_
  have hVR : IsAffineOpen (V_R j) := isAffineOpen_projectiveSpaceBasicOpen R r j
  have hVS : IsAffineOpen (V_S j) := isAffineOpen_projectiveSpaceBasicOpen S r j
  have hVpre : IsAffineOpen (g ⁻¹ᵁ V_R j) := hpre j ▸ hVS
  let P_R := MvPolynomial (Fin r) R
  let P_S := MvPolynomial (Fin r) S
  let _ : Algebra P_R P_S := (MvPolynomial.map (algebraMap R S)).toAlgebra
  let I_R : Ideal P_R := J.toIdeal.map (TauCeti.dehomogenize j)
  let I_S : Ideal P_S := I_R.map (MvPolynomial.map (algebraMap R S))
  have hI_S : (baseChangeHomogIdeal S J).toIdeal.map (TauCeti.dehomogenize j) = I_S :=
    baseChangeHomogIdeal_dehomogenize S J j
  let eVR : P_R ≃+* Γ(projectiveSpace R r, V_R j) := projSpaceChartRingEquiv R r j
  let eVS : P_S ≃+* Γ(projectiveSpace S r, V_S j) := projSpaceChartRingEquiv S r j
  let eV_pre : Γ(projectiveSpace S r, g ⁻¹ᵁ V_R j) ≃+* Γ(projectiveSpace S r, V_S j) :=
    ((projectiveSpace S r).presheaf.mapIso (eqToIso (hpre j).symm).op).commRingCatIsoToRingEquiv
  let eVS_pre : P_S ≃+* Γ(projectiveSpace S r, g ⁻¹ᵁ V_R j) := eVS.trans eV_pre.symm
  have hcomm_ring : ∀ p : P_R,
      g.app (V_R j) (eVR p) = eVS_pre (algebraMap P_R P_S p) := fun p => by
    apply eV_pre.injective
    change eV_pre (g.app (V_R j) (eVR p)) = eV_pre (eV_pre.symm (eVS _))
    rw [eV_pre.apply_symm_apply]
    exact projSpaceBaseChange_app_projSpaceChartRingEquiv S r j p
  have hmemR : ∀ p : P_R, p ∈ I_R ↔ eVR p ∈ i_R.ker.sections (V_R j) := fun p => by
    have hker := projClosedImmersion_ker_ideal J j
    rw [i_R.ker.sections_eq_ideal ⟨V_R j, hVR⟩, hker,
      Ideal.mem_map_iff_of_surjective eVR.toRingHom eVR.surjective]
    exact ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨q, hq, hqp⟩ => eVR.injective hqp ▸ hq⟩
  have hmemS : ∀ q : P_S, q ∈ I_S ↔ eVS_pre q ∈ (i_R.ker.comap g).sections (g ⁻¹ᵁ V_R j) :=
    fun q => by
    rw [← hker_comap, mem_sections_congr i_S.ker (hpre j)]
    have heq : (projectiveSpace S r).presheaf.map (eqToHom (hpre j).symm).op (eVS_pre q) =
        eVS q := eV_pre.apply_symm_apply (eVS q)
    rw [heq, i_S.ker.sections_eq_ideal ⟨V_S j, hVS⟩,
      projClosedImmersion_ker_ideal (baseChangeHomogIdeal S J) j, hI_S,
      Ideal.mem_map_iff_of_surjective eVS.toRingHom eVS.surjective]
    exact ⟨fun hq => ⟨q, hq, rfl⟩, fun ⟨q', hq', hqq'⟩ => eVS.injective hqq' ▸ hq'⟩
  let μ : P_S ⊗[P_R] I_R →ₗ[P_S] I_S :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun q =>
          { toFun := fun x =>
              ⟨q * MvPolynomial.map (algebraMap R S) x.1,
                Ideal.mul_mem_left _ q (Ideal.mem_map_of_mem _ x.2)⟩
            map_add' := fun x y => Subtype.ext (by simp [map_add, mul_add])
            map_smul' := fun p x => Subtype.ext (by
              change q * MvPolynomial.map (algebraMap R S) (p * x.1) =
                MvPolynomial.map (algebraMap R S) p * (q * MvPolynomial.map (algebraMap R S) x.1)
              rw [map_mul]; ring) }
        map_add' := fun q₁ q₂ => LinearMap.ext fun x => Subtype.ext (by
          change (q₁ + q₂) * _ = q₁ * _ + q₂ * _; ring)
        map_smul' := fun q₁ q₂ => LinearMap.ext fun x => Subtype.ext (by
          change (q₁ * q₂) * _ = q₁ * (q₂ * _); ring) }
  exact bijective_pullbackSheafHom_app_of_ringEquiv g i_R.ker hVR hVpre I_R I_S eVR eVS_pre
    hcomm_ring hmemR hmemS μ (fun _ _ => rfl)
    (bijective_mvPoly_ideal_mul_of_injective_lTensor S I_R (hinj j))

/-- Base-change isomorphism `g_P^* ℐ ≅ ℐ_S` of ideal sheaves for `Proj (R[Z]/J) ↪ ℙʳ_R`. -/
def projIdealSheafBaseChangeIso (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (hinj : ∀ j : Fin (r + 1), Function.Injective
      (((J.toIdeal.map (TauCeti.dehomogenize j)).subtype.restrictScalars R).lTensor S)) :
    (Scheme.Modules.pullback (projSpaceBaseChange S r)).obj (projClosedImmersion J).ker.sheaf ≅
      (projClosedImmersion (baseChangeHomogIdeal S J)).ker.sheaf :=
  have _ : IsIso ((projClosedImmersion J).ker.pullbackSheafHom (projSpaceBaseChange S r)) :=
    isIso_pullbackSheafHom_projSpaceBaseChange S J hinj
  asIso ((projClosedImmersion J).ker.pullbackSheafHom (projSpaceBaseChange S r)) ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.sheaf
      (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (projClosedImmersion J)
        (isPullback_projClosedImmersion_baseChange S J)).symm)

@[simp]
lemma projIdealSheafBaseChangeIso_hom (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (hinj : ∀ j : Fin (r + 1), Function.Injective
      (((J.toIdeal.map (TauCeti.dehomogenize j)).subtype.restrictScalars R).lTensor S)) :
    (projIdealSheafBaseChangeIso S J hinj).hom =
      (projClosedImmersion J).ker.pullbackSheafHom (projSpaceBaseChange S r) ≫
        eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (projClosedImmersion J)
            (isPullback_projClosedImmersion_baseChange S J)).symm) := by
  simp only [projIdealSheafBaseChangeIso, Iso.trans_hom, asIso_hom, eqToIso.hom]

/-- Abstract base-change isomorphism of conormal sheaves from a commuting square and ideal-sheaf
base-change isomorphism. -/
def conormalBaseChangeIsoOfComm {X Y X' Y' : Scheme.{u}}
    (i : X ⟶ Y) (i' : X' ⟶ Y') (gX : X' ⟶ X) (gY : Y' ⟶ Y)
    (hcomm : i' ≫ gY = gX ≫ i)
    (eI : (Scheme.Modules.pullback gY).obj i.ker.sheaf ≅ i'.ker.sheaf) :
    (Scheme.Modules.pullback gX).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≅
      (Scheme.Modules.pullback i').obj i'.ker.sheaf :=
  (Scheme.Modules.pullbackComp gX i).app i.ker.sheaf ≪≫
    (Scheme.Modules.pullbackCongr hcomm.symm).app i.ker.sheaf ≪≫
    ((Scheme.Modules.pullbackComp i' gY).app i.ker.sheaf).symm ≪≫
    (Scheme.Modules.pullback i').mapIso eI

@[simp]
lemma conormalBaseChangeIsoOfComm_hom {X Y X' Y' : Scheme.{u}}
    (i : X ⟶ Y) (i' : X' ⟶ Y') (gX : X' ⟶ X) (gY : Y' ⟶ Y)
    (hcomm : i' ≫ gY = gX ≫ i)
    (eI : (Scheme.Modules.pullback gY).obj i.ker.sheaf ≅ i'.ker.sheaf) :
    (conormalBaseChangeIsoOfComm i i' gX gY hcomm eI).hom =
      (Scheme.Modules.pullbackComp gX i).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackCongr hcomm.symm).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i' gY).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback i').map eI.hom := by
  simp only [conormalBaseChangeIsoOfComm, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom]

/-- If the conormal sheaf `i^* ℐ` is finite locally free, then so is `i.normalSheaf`. -/
lemma isFiniteLocallyFree_normalSheaf_of_conormal {X Y : Scheme.{u}} (i : X ⟶ Y)
    (hflf : Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback i).obj i.ker.sheaf)) :
    Scheme.Modules.isFiniteLocallyFree X i.normalSheaf := by
  let E : FiniteLocallyFreeSheaf X := ⟨(Scheme.Modules.pullback i).obj i.ker.sheaf, hflf⟩
  have h := (FiniteLocallyFreeSheaf.dual E).property
  rw [FiniteLocallyFreeSheaf.dual_obj] at h
  dsimp only [E] at h
  rwa [← Scheme.Hom.normalSheaf_def] at h

/-- Finite local freeness of conormal sheaves pulls back along any morphism with a conormal
base-change isomorphism. -/
lemma isFiniteLocallyFree_conormal_of_pullback {X Y X' Y' : Scheme.{u}}
    (i : X ⟶ Y) (i' : X' ⟶ Y') (gX : X' ⟶ X)
    (hflf : Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback i).obj i.ker.sheaf))
    (eCon : (Scheme.Modules.pullback gX).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≅
      (Scheme.Modules.pullback i').obj i'.ker.sheaf) :
    Scheme.Modules.isFiniteLocallyFree X' ((Scheme.Modules.pullback i').obj i'.ker.sheaf) := by
  let E : FiniteLocallyFreeSheaf X := ⟨(Scheme.Modules.pullback i).obj i.ker.sheaf, hflf⟩
  refine (Scheme.Modules.isFiniteLocallyFree X').prop_of_iso eCon ?_
  have h := ((FiniteLocallyFreeSheaf.pullback gX).obj E).property
  rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at h

/-- Polymorphic helper: pulling back `𝓗om(M, 𝒪_X)` along `g : X' ⟶ X` for finite locally free `M`
with `g^* M ≅ N` yields `g^* 𝓗om(M, 𝒪_X) ≅ 𝓗om(N, 𝒪_{X'})`. -/
def pullbackIhomUnitIsoOfIso {X X' : Scheme.{u}} (g : X' ⟶ X)
    (M : X.Modules) (N : X'.Modules)
    (hflf : Scheme.Modules.isFiniteLocallyFree X M)
    (e : (Scheme.Modules.pullback g).obj M ≅ N) :
    (Scheme.Modules.pullback g).obj ((ihom M).obj (𝟙_ X.Modules)) ≅
      (ihom N).obj (𝟙_ X'.Modules) :=
  let E : FiniteLocallyFreeSheaf X := ⟨M, hflf⟩
  let ePre : (ihom ((Scheme.Modules.pullback g).obj M)).obj (𝟙_ X'.Modules) ≅
      (ihom N).obj (𝟙_ X'.Modules) :=
    { hom := (MonoidalClosed.pre e.inv).app (𝟙_ X'.Modules)
      inv := (MonoidalClosed.pre e.hom).app (𝟙_ X'.Modules)
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]
        rfl }
  (Scheme.Modules.pullback g).mapIso (eqToIso (FiniteLocallyFreeSheaf.dual_obj E)).symm ≪≫
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g (FiniteLocallyFreeSheaf.dual E))).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree X').ι.mapIso
      (FiniteLocallyFreeSheaf.pullbackDualIso g E) ≪≫
    eqToIso ((FiniteLocallyFreeSheaf.dual_obj _).trans
      (congrArg (fun F : X'.Modules => (ihom F).obj (𝟙_ X'.Modules))
        (FiniteLocallyFreeSheaf.pullback_obj_obj g E))) ≪≫
    ePre

/-- Abstract base-change isomorphism of normal sheaves `g_X^* i.normalSheaf ≅ i'.normalSheaf`
from finite local freeness of `i^* ℐ` and a conormal base-change isomorphism. -/
def normalBaseChangeIsoOfConormal {X Y X' Y' : Scheme.{u}}
    (i : X ⟶ Y) (i' : X' ⟶ Y') (gX : X' ⟶ X)
    (hflf : Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback i).obj i.ker.sheaf))
    (eCon : (Scheme.Modules.pullback gX).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≅
      (Scheme.Modules.pullback i').obj i'.ker.sheaf) :
    (Scheme.Modules.pullback gX).obj i.normalSheaf ≅ i'.normalSheaf :=
  (Scheme.Modules.pullback gX).mapIso (eqToIso (Scheme.Hom.normalSheaf_def i)) ≪≫
    pullbackIhomUnitIsoOfIso gX _ _ hflf eCon ≪≫
    (eqToIso (Scheme.Hom.normalSheaf_def i')).symm

/-- Abstract conormal pullback isomorphism when `e ≫ i = i'` and `i'.ker = i.ker`. -/
def conormalPullbackIsoOfKerEq {X X' Y : Scheme.{u}}
    (e : X' ⟶ X) (i : X ⟶ Y) (i' : X' ⟶ Y) (h : e ≫ i = i') (hker : i'.ker = i.ker) :
    (Scheme.Modules.pullback e).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≅
      (Scheme.Modules.pullback i').obj i'.ker.sheaf :=
  (Scheme.Modules.pullbackComp e i).app i.ker.sheaf ≪≫
    (Scheme.Modules.pullbackCongr h).app i.ker.sheaf ≪≫
    (Scheme.Modules.pullback i').mapIso (eqToIso (congrArg Scheme.IdealSheafData.sheaf hker.symm))

/-- Base-change isomorphism of conormal sheaves
`g_X^* (i_R^* ℐ) ≅ i_S^* ℐ_S` for `Proj (R[Z]/J) ↪ ℙʳ_R`. -/
def projConormalBaseChangeIso (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (hinj : ∀ j : Fin (r + 1), Function.Injective
      (((J.toIdeal.map (TauCeti.dehomogenize j)).subtype.restrictScalars R).lTensor S)) :
    (Scheme.Modules.pullback (projBaseChangeMap S J)).obj
        ((Scheme.Modules.pullback (projClosedImmersion J)).obj
          (projClosedImmersion J).ker.sheaf) ≅
      (Scheme.Modules.pullback (projClosedImmersion (baseChangeHomogIdeal S J))).obj
        (projClosedImmersion (baseChangeHomogIdeal S J)).ker.sheaf :=
  conormalBaseChangeIsoOfComm (projClosedImmersion J)
    (projClosedImmersion (baseChangeHomogIdeal S J))
    (projBaseChangeMap S J) (projSpaceBaseChange S r)
    (projClosedImmersion_comp_projSpaceBaseChange S J)
    (projIdealSheafBaseChangeIso S J hinj)

/-- Base-change isomorphism of normal sheaves `g_X^* N_{𝒳/ℙʳ_R} ≅ N_{𝒳_S/ℙʳ_S}` when the conormal
sheaf of `Proj (R[Z]/J)` is finite locally free. -/
def projNormalBaseChangeIso (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (hflf : Scheme.Modules.isFiniteLocallyFree (Proj J.quotientGrading)
      ((Scheme.Modules.pullback (projClosedImmersion J)).obj
        (projClosedImmersion J).ker.sheaf))
    (hinj : ∀ j : Fin (r + 1), Function.Injective
      (((J.toIdeal.map (TauCeti.dehomogenize j)).subtype.restrictScalars R).lTensor S)) :
    (Scheme.Modules.pullback (projBaseChangeMap S J)).obj
        (projClosedImmersion J).normalSheaf ≅
      (projClosedImmersion (baseChangeHomogIdeal S J)).normalSheaf :=
  normalBaseChangeIsoOfConormal (projClosedImmersion J)
    (projClosedImmersion (baseChangeHomogIdeal S J)) (projBaseChangeMap S J) hflf
    (projConormalBaseChangeIso S J hinj)

end NormalBaseChange

/-! ### Section 3: Vanishing of `H¹(𝒳_K, N_{𝒳_K/ℙʳ_K})` and Generic Unobstructedness -/

section NormalCohomologyVanishing

/-- From `hker_eq : (projClosedImmersion J₀).ker = i.ker`, the special-fiber chart ideal
`J|_{Z_j = 1} mod t` equals the kernel of `projectiveSpaceChartHom` on chart `j`. -/
lemma specialFiber_dehomogenize_eq_ker_chartHom
    {k : Type u} [Field k] {r : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (PowerSeries k)))
    (hker_eq :
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      (projClosedImmersion (baseChangeHomogIdeal k J)).ker = i.ker)
    (j : Fin (r + 1)) :
    (J.toIdeal.map (TauCeti.dehomogenize j)).map
        (MvPolynomial.map (PowerSeries.constantCoeff (R := k))) =
      RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections j) := by
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let J₀ := baseChangeHomogIdeal k J
  let Sf := (projectiveSpaceUniversalFamily k r).pullback i
  let V := projectiveSpaceBasicOpen k r j
  have hV : IsAffineOpen V := isAffineOpen_projectiveSpaceBasicOpen k r j
  have hpre : i ⁻¹ᵁ V = Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j) := by
    have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k)
      Sf.sections Sf.isGeneratingSectionFamily j
    rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i] at h
  change (J.toIdeal.map (TauCeti.dehomogenize j)).map
      (MvPolynomial.map (algebraMap (PowerSeries k) k)) = _
  rw [← baseChangeHomogIdeal_dehomogenize k J j]
  ext p
  rw [RingHom.mem_ker, projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv_ring i j p]
  have hinj : Function.Injective (X.presheaf.map (eqToHom hpre.symm).op) :=
    (ConcreteCategory.bijective_of_isIso _).1
  rw [map_eq_zero_iff _ hinj]
  change p ∈ J₀.toIdeal.map (TauCeti.dehomogenize j) ↔
    projSpaceChartRingEquiv k r j p ∈ RingHom.ker (i.app V).hom
  rw [← Scheme.Hom.ker_apply i ⟨V, hV⟩, ← hker_eq, projClosedImmersion_ker_ideal J₀ j,
    Ideal.mem_map_iff_of_surjective (projSpaceChartRingEquiv k r j).toRingHom
      (projSpaceChartRingEquiv k r j).surjective]
  exact ⟨fun hp => ⟨p, hp, rfl⟩,
    fun ⟨q, hq, hqp⟩ => (projSpaceChartRingEquiv k r j).injective hqp ▸ hq⟩

/-- Vanishing of `H¹(𝒳_K, N_{𝒳_K/ℙʳ_K})` for any flat homogeneous ideal `J` over `k⟦t⟧` with
two-chart cover and LCI special fiber isomorphic to `i : X ↪ ℙʳ_k` with `H¹(X, N_{X/ℙʳ}) = 0`. -/
theorem subsingleton_cohomology_one_normalSheaf_of_ideal
    {k : Type u} [Field k] {r : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hN : Subsingleton (Scheme.Modules.Cohomology i.normalSheaf 1))
    (hreg₀ : IsLocallyRegularIdeal (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
      ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
      ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)))
    (hreg₁ : IsLocallyRegularIdeal (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
      ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
      ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)))
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (PowerSeries k)))
    (hflat : Flat (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k))))
    (hcov_X :
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ⊔
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1)) = ⊤)
    (hker_eq :
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      (projClosedImmersion (baseChangeHomogIdeal k J)).ker = i.ker) :
    let K := FractionRing (PowerSeries k)
    let J_K := baseChangeHomogIdeal K J
    Subsingleton (Scheme.Modules.Cohomology (projClosedImmersion J_K).normalSheaf 1) := by
  intro K J_K
  let R := PowerSeries k
  let J₀ := @baseChangeHomogIdeal R _ r k _ (PowerSeries.constantCoeff (R := k)).toAlgebra J
  let 𝒳 := Proj J.quotientGrading
  let 𝒳₀ := Proj J₀.quotientGrading
  have _ : Flat (𝒳 ↘ Spec (.of R)) := hflat
  -- Step 1: Finite local freeness of conormal and normal sheaves on `𝒳`.
  have hlci₀ : IsLocallyRegularIdeal
      ((J.toIdeal.map (TauCeti.dehomogenize 0)).map
        (MvPolynomial.map (PowerSeries.constantCoeff (R := k)))) := by
    rw [specialFiber_dehomogenize_eq_ker_chartHom i J hker_eq 0]; exact hreg₀
  have hlci₁ : IsLocallyRegularIdeal
      ((J.toIdeal.map (TauCeti.dehomogenize 1)).map
        (MvPolynomial.map (PowerSeries.constantCoeff (R := k)))) := by
    rw [specialFiber_dehomogenize_eq_ker_chartHom i J hker_eq 1]; exact hreg₁
  have hcon_flf : Scheme.Modules.isFiniteLocallyFree 𝒳
      ((Scheme.Modules.pullback (projClosedImmersion J)).obj
        (projClosedImmersion J).ker.sheaf) :=
    PaperLib.AlgebraicGeometry.BrillNoetherModuli.isFiniteLocallyFree_pullback_ker_sheaf_of_ideal
      (PowerSeries.constantCoeff (R := k))
      (fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩)
      (by
        ext f
        rw [RingHom.mem_ker, ← not_iff_not, IsLocalRing.notMem_maximalIdeal,
          PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero])
      J hflat {0, 1}
      (by rw [iSup_insert, iSup_singleton]; exact hcov_X)
      (by
        rintro j (rfl | rfl)
        · exact hlci₀
        · exact hlci₁)
  let M_N : 𝒳.Modules := (projClosedImmersion J).normalSheaf
  have hMN_flf : Scheme.Modules.isFiniteLocallyFree 𝒳 M_N :=
    isFiniteLocallyFree_normalSheaf_of_conormal (projClosedImmersion J) hcon_flf
  have _ : M_N.IsQuasicoherent :=
    let F : _root_.SheafOfModules 𝒳.ringCatSheaf := M_N
    have _ : F.IsLocallyFree := hMN_flf.1
    inferInstanceAs F.IsQuasicoherent
  have _ : M_N.IsFiniteType :=
    let F : _root_.SheafOfModules 𝒳.ringCatSheaf := M_N
    have _ : F.IsFinitePresentation := hMN_flf.2
    inferInstanceAs F.IsFiniteType
  have _ : Module.Finite R (Scheme.Modules.Cohomology M_N 1) :=
    moduleFinite_cohomology_proj J M_N 1
  -- Step 2: Base change of the normal sheaf to `k` and `K`.
  have hflat_ch : ∀ j : Fin (r + 1),
      Module.Flat R (MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize j)) := fun j => by
    let U_j := Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))
    have hfl : Flat (((projChartIsoSpec J j).inv ≫ U_j.ι) ≫ (𝒳 ↘ Spec (.of R))) := inferInstance
    rw [Category.assoc, projChartIsoSpec_hom_over J j, Flat.SpecMap_iff] at hfl
    exact RingHom.flat_algebraMap_iff.mp hfl
  have hinj_k :
      let _ : Algebra R k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      ∀ j : Fin (r + 1), Function.Injective
        (((J.toIdeal.map (TauCeti.dehomogenize j)).subtype.restrictScalars R).lTensor k) :=
    fun j => injective_lTensor_subtype_of_flat_powerSeries _ (hflat_ch j)
  have hinj_K : ∀ j : Fin (r + 1), Function.Injective
      (((J.toIdeal.map (TauCeti.dehomogenize j)).subtype.restrictScalars R).lTensor K) := fun j =>
    Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  let eBC0 := @projNormalBaseChangeIso R _ r k _
    (PowerSeries.constantCoeff (R := k)).toAlgebra J hcon_flf hinj_k
  let eBCK := projNormalBaseChangeIso K J hcon_flf hinj_K
  -- Step 3: Transport `H¹(X, i.normalSheaf) = 0` along `e_proj : 𝒳₀ ≅ X` to `j₀.normalSheaf`.
  let lift_hom : 𝒳₀ ⟶ X := IsClosedImmersion.lift i (projClosedImmersion J₀) hker_eq.symm.le
  have _ : IsIso lift_hom := IsClosedImmersion.isIso_lift i (projClosedImmersion J₀) hker_eq.symm
  let e_proj : 𝒳₀ ≅ X := asIso lift_hom
  have he_proj_i : e_proj.hom ≫ i = projClosedImmersion J₀ :=
    IsClosedImmersion.lift_fac i (projClosedImmersion J₀) hker_eq.symm.le
  have he_proj_over : e_proj.hom ≫ (X ↘ Spec (.of k)) = (𝒳₀ ↘ Spec (.of k)) := by
    rw [← comp_over i (Spec (.of k)), ← Category.assoc, he_proj_i,
      comp_over (projClosedImmersion J₀) (Spec (.of k))]
  let g0 := @projBaseChangeMap R _ r k _ (PowerSeries.constantCoeff (R := k)).toAlgebra J
  let eConBC0 := @projConormalBaseChangeIso R _ r k _
    (PowerSeries.constantCoeff (R := k)).toAlgebra J hinj_k
  have hcon0_flf : Scheme.Modules.isFiniteLocallyFree 𝒳₀
      ((Scheme.Modules.pullback (projClosedImmersion J₀)).obj
        (projClosedImmersion J₀).ker.sheaf) :=
    isFiniteLocallyFree_conormal_of_pullback (projClosedImmersion J) (projClosedImmersion J₀)
      g0 hcon_flf eConBC0
  have he_inv_j0 : e_proj.inv ≫ projClosedImmersion J₀ = i := by
    rw [← he_proj_i, Iso.inv_hom_id_assoc]
  have hconi_flf : Scheme.Modules.isFiniteLocallyFree X
      ((Scheme.Modules.pullback i).obj i.ker.sheaf) :=
    isFiniteLocallyFree_conormal_of_pullback (projClosedImmersion J₀) i e_proj.inv hcon0_flf
      (conormalPullbackIsoOfKerEq e_proj.inv (projClosedImmersion J₀) i he_inv_j0 hker_eq.symm)
  have _ : i.normalSheaf.IsQuasicoherent :=
    let F : _root_.SheafOfModules X.ringCatSheaf := i.normalSheaf
    have _ : F.IsLocallyFree := (isFiniteLocallyFree_normalSheaf_of_conormal i hconi_flf).1
    inferInstanceAs F.IsQuasicoherent
  let eNorm0 : (Scheme.Modules.pullback e_proj.hom).obj i.normalSheaf ≅
      (projClosedImmersion J₀).normalSheaf :=
    normalBaseChangeIsoOfConormal i (projClosedImmersion J₀) e_proj.hom hconi_flf
      (conormalPullbackIsoOfKerEq e_proj.hom i (projClosedImmersion J₀) he_proj_i hker_eq)
  have hsub_e : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback e_proj.hom).obj i.normalSheaf) 1) :=
    subsingleton_cohomology_one_pullback_of_iso_over e_proj he_proj_over i.normalSheaf hN
  have hsub₀ : Subsingleton (Scheme.Modules.Cohomology (projClosedImmersion J₀).normalSheaf 1) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eNorm0 1).toEquiv.subsingleton_congr.mp hsub_e
  have hU : IsAffineOpen
      (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0))) :=
    Proj.isAffineOpen_basicOpen J.quotientGrading _ (J.mk_X_mem_quotientGrading 0) one_pos
  have hV : IsAffineOpen
      (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1))) :=
    Proj.isAffineOpen_basicOpen J.quotientGrading _ (J.mk_X_mem_quotientGrading 1) one_pos
  exact subsingleton_cohomology_one_of_pullbacks
    (@isPullback_proj_baseChange R _ r k _ (PowerSeries.constantCoeff (R := k)).toAlgebra J)
    (isPullback_proj_baseChange K J) hU hV hcov_X M_N _ _ eBC0 eBCK hsub₀

/-- **Pillar 5b-2**: `H¹(𝒳_K, N_{𝒳_K/ℙʳ_K}) = 0` for the algebraized deformation
`Proj (formalHomogIdeal L)`. -/
theorem subsingleton_cohomology_one_normalSheaf_genericFiber
    {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    (hN : Subsingleton (Scheme.Modules.Cohomology i.normalSheaf 1))
    (hreg₀ : IsLocallyRegularIdeal (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
      ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
      ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)))
    (hreg₁ : IsLocallyRegularIdeal (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
      ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
      ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)))
    {ξ₀ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)).Cotangent →ₗ[_] _}
    {ξ₁ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)).Cotangent →ₗ[_] _}
    (L : GluedFormalCurveLift _ _ ξ₀ ξ₁) :
    let K := FractionRing (PowerSeries k)
    let J_K := baseChangeHomogIdeal K (formalHomogIdeal L)
    Subsingleton (Scheme.Modules.Cohomology (projClosedImmersion J_K).normalSheaf 1) := by
  have halg := formalCurveAlgebraization i hcov L
  exact subsingleton_cohomology_one_normalSheaf_of_ideal i hN hreg₀ hreg₁ (formalHomogIdeal L)
    halg.2.1 halg.2.2.2.2.2.1 (specialFiber_projClosedImmersion_ker_eq i hcov L)

/-- **Master Pillar 5b assembly**: unobstructedness of the generic fiber embedding
`projClosedImmersion J_K : 𝒳_K ↪ ℙʳ_K`. -/
theorem isUnobstructedInProjectiveSpace_genericFiber
    {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    (hunob : IsUnobstructedInProjectiveSpace k r i)
    (hreg₀ : IsLocallyRegularIdeal (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
      ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
      ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)))
    (hreg₁ : IsLocallyRegularIdeal (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
      ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
      ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)))
    {ξ₀ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)).Cotangent →ₗ[_] _}
    {ξ₁ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)).Cotangent →ₗ[_] _}
    (L : GluedFormalCurveLift _ _ ξ₀ ξ₁) :
    let K := FractionRing (PowerSeries k)
    let J_K := baseChangeHomogIdeal K (formalHomogIdeal L)
    IsUnobstructedInProjectiveSpace K r (projClosedImmersion J_K) :=
  ⟨subsingleton_cohomology_one_normalSheaf_genericFiber i hcov hunob.1 hreg₀ hreg₁ L,
   subsingleton_cohomology_one_pullback_projSpaceTangent_genericFiber i hcov hunob.2 L⟩

end NormalCohomologyVanishing

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
