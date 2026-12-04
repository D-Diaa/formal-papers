/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.KahlerCone
public import PaperLib.Geometry.Contact.SasakianCurvature
public import PaperLib.Geometry.Contact.ZamkovoyConnection
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

/-!
# Sasakian, Sasaki–Einstein, and Integrable Paracontact Hermitian Geometry

This module develops the Riemannian cone Ricci curvature formula, the Boyer–Galicki Kähler
Ricci-flat (Calabi–Yau) cone characterization of Sasaki–Einstein manifolds, `η`-Einstein Sasakian
manifolds and Tanno's `D`-homothetic parameter deformation law, Zamkovoy's integrability theorem
for paracontact Hermitian structures, and the division-free Ivanov–Vassilev–Zamkovoy conformal
paracontact curvature operator.

## Main declarations

* `PaperLib.SasakianGeometry.cone_ricciTensor_eq`,
  `PaperLib.SasakianGeometry.cone_ricciTensor_eq_zero_iff`,
  `PaperLib.SasakianGeometry.cone_curvatureTensor_eq_zero_iff`: exact Ricci curvature formula on the
  Riemannian cone `RiemannianCone I M`, characterizing Ricci-flat cones by the Einstein equation
  `Ric^M = (dim M - 1) g_M` and Riemann-flat cones by constant sectional curvature `+1`.
* `PaperLib.SasakianGeometry.IsSasakiEinstein`,
  `PaperLib.SasakianGeometry.einstein_const_eq_of_isSasakian`,
  `PaperLib.SasakianGeometry.scalarCurvature_of_isSasakiEinstein`,
  `PaperLib.SasakianGeometry.isSasakiEinstein_iff_isKahlerStructure_and_ricciFlat_cone`:
  Sasaki–Einstein structures, automatic determination of the Einstein constant `dim M - 1 = 2n`, and
  equivalence with Kähler Ricci-flat metric cones `C(M)`.
* `PaperLib.SasakianGeometry.isSasakiEinstein_stdSphereSasakianStructure`,
  `PaperLib.SasakianGeometry.not_isSasakiEinstein_standardCosymplecticR3`: canonical positive
  witness on odd unit spheres `S^{2n+1}` (with flat Calabi–Yau cone) and negative witness on
  cosymplectic `ℝ³`.
* `PaperLib.SasakianGeometry.IsEtaEinstein`,
  `PaperLib.SasakianGeometry.add_eq_of_isSasakian_of_isEtaEinstein`,
  `PaperLib.SasakianGeometry.tannoDHomotheticA`,
  `PaperLib.SasakianGeometry.existsUnique_pos_tannoDHomothetic_zero_b`: `η`-Einstein Sasakian
  identity `a + b = dim M - 1` and Tanno's `D`-homothetic deformation law achieving Sasaki–Einstein
  metrics precisely when `a > -2`.
* `PaperLib.SasakianGeometry.isIntegrable_of_isZamkovoyConnection`,
  `PaperLib.SasakianGeometry.IsParacontactEinstein`,
  `PaperLib.SasakianGeometry.clearedParacontactConformalOp`,
  `PaperLib.SasakianGeometry.paracontactConformalCurv`: Zamkovoy's integrability theorem,
  paracontact pseudo-Einstein scalar curvature `scal = 2 n c`, and trace-free fourth-order
  conformal paracontact curvature (vanishing identically in rank `n = 1` including on curved
  para-Sasakian algebras, and non-vanishing for `n ≥ 2`).

* C. P. Boyer and K. Galicki (2008), *Sasakian Geometry*, Oxford Mathematical Monographs, Chapter
  11.
* S. Tanno (1968), *The topology of contact Riemannian manifolds*, Illinois J. Math. 12, 700–717
  (`\label{sas-para:thm:eta-einstein-tanno}`).
* S. Zamkovoy (2009), *Canonical connections on paracontact manifolds*, Ann. Global Anal. Geom. 36,
  37–60 (`\label{sas-para:thm:zamkovoy-integrable}`).
* S. Ivanov, D. Vassilev, and S. Zamkovoy (2010), *Conformal paracontact curvature and the local
  flatness theorem*, Math. Z. 266, 441–473 (`\label{sas-para:thm:paracontact-conformal-curv}`).
-/

public section

open Bundle CovariantDerivative FiberBundle LieRinehartAlgebra Manifold TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.SasakianGeometry

/-! ### 1. Ricci Tensor and Flatness Criteria on the Riemannian Cone `C(M)` -/

section ConeRicci

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def coneBasisVec (p : RiemannianCone I M) :
    Unit ⊕ Fin (Module.finrank ℝ (TangentSpace I (coneBase p))) →
      TangentSpace (𝓘(ℝ).prod I) p
  | Sum.inl () => (coneTangentEquiv p).symm (1, 0)
  | Sum.inr i =>
    (coneTangentEquiv p).symm
      (0, (coneRadius p : ℝ)⁻¹ • stdOrthonormalBasis ℝ (TangentSpace I (coneBase p)) i)

omit [T2Space M] in
private lemma orthonormal_coneBasisVec (p : RiemannianCone I M) :
    Orthonormal ℝ (coneBasisVec p) := by
  classical
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I (coneBase p))
  let r : ℝ := coneRadius p
  have hr : r ≠ 0 := coneWarp_ne_zero (coneRadius p)
  rw [orthonormal_iff_ite]
  intro a b
  cases a with
  | inl u =>
    cases u
    cases b with
    | inl w =>
      cases w
      rw [ite_eq_left rfl, inner_cone_eq]
      simp [coneBasisVec]
    | inr j =>
      simp [coneBasisVec, inner_cone_eq]
  | inr i =>
    cases b with
    | inl w =>
      cases w
      simp [coneBasisVec, inner_cone_eq]
    | inr j =>
      rw [inner_cone_eq]
      simp only [coneBasisVec, ContinuousLinearEquiv.apply_symm_apply, mul_zero, zero_add,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hbij : inner ℝ (b₀ i) (b₀ j) = if i = j then 1 else 0 :=
        orthonormal_iff_ite.mp b₀.orthonormal i j
      change r ^ 2 * (r⁻¹ * (r⁻¹ * inner ℝ (b₀ i) (b₀ j))) =
        if (Sum.inr i : Unit ⊕ _) = Sum.inr j then 1 else 0
      rw [hbij]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        field_simp [hr]
      · have hsum_ne : (Sum.inr i : Unit ⊕ Fin (Module.finrank ℝ (TangentSpace I (coneBase p)))) ≠
            Sum.inr j := fun h ↦ hij (Sum.inr.inj h)
        simp [hij, hsum_ne]

/-- Orthonormal basis of `T_p C(M)` built from `∂/∂r` and `r⁻¹`-rescaled orthonormal tangent
vectors of `T_{coneBase p} M`. -/
private def coneOrthonormalBasis (p : RiemannianCone I M) :
    OrthonormalBasis (Unit ⊕ Fin (Module.finrank ℝ (TangentSpace I (coneBase p)))) ℝ
      (TangentSpace (𝓘(ℝ).prod I) p) := by
  have horth := orthonormal_coneBasisVec p
  have hcard : Fintype.card (Unit ⊕ Fin (Module.finrank ℝ (TangentSpace I (coneBase p)))) =
      Module.finrank ℝ (TangentSpace (𝓘(ℝ).prod I) p) := by
    have heq := (coneTangentEquiv p).toLinearEquiv.finrank_eq
    rw [heq, Module.finrank_prod, Module.finrank_self, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_fin]
  exact OrthonormalBasis.mk horth (by
    rw [← coe_basisOfOrthonormalOfCardEqFinrank horth hcard, Module.Basis.span_eq])

/-- **Riemannian Cone Ricci Formula**: for every point `p = (r, x)` on `RiemannianCone I M` and
tangent vectors `v₁, v₂ ∈ T_p C(M)` with horizontal components `u₁, u₂ ∈ T_x M`,
`Ric^{C(M)}(v₁, v₂) = Ric^M(u₁, u₂) - (dim M - 1) ⟪u₁, u₂⟫_M`. -/
theorem cone_ricciTensor_eq (p : RiemannianCone I M)
    (v₁ v₂ : TangentSpace (𝓘(ℝ).prod I) p) :
    (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).ricciTensor p v₁ v₂ =
      (leviCivitaConnection I M).ricciTensor (coneBase p)
          (coneTangentEquiv p v₁).2 (coneTangentEquiv p v₂).2 -
        ((Module.finrank ℝ E : ℝ) - 1) *
          inner ℝ (coneTangentEquiv p v₁).2 (coneTangentEquiv p v₂).2 := by
  let bC := coneOrthonormalBasis p
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I (coneBase p))
  let r : ℝ := coneRadius p
  have hr : r ≠ 0 := coneWarp_ne_zero (coneRadius p)
  set u₁ := (coneTangentEquiv p v₁).2
  set u₂ := (coneTangentEquiv p v₂).2
  rw [(leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).ricciTensor_eq_sum_inner p bC v₁ v₂,
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have hrad_bC : bC (Sum.inl ()) = coneRadialField p := by
    simp [bC, coneOrthonormalBasis, coneBasisVec, coneRadialField_def]
  have hrad : inner ℝ (bC (Sum.inl ()))
      ((leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).curvatureTensor p
        (bC (Sum.inl ())) v₁ v₂) = 0 := by
    rw [hrad_bC, cone_curvatureTensor_radial_left, inner_zero_right]
  rw [hrad, zero_add]
  have hhor_bC : ∀ i, bC (Sum.inr i) = (coneTangentEquiv p).symm (0, r⁻¹ • b₀ i) := fun i ↦ by
    simp [bC, coneOrthonormalBasis, coneBasisVec, b₀, r]
  have hterm : ∀ i,
      inner ℝ (bC (Sum.inr i))
        ((leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).curvatureTensor p
          (bC (Sum.inr i)) v₁ v₂) =
      inner ℝ (b₀ i) ((leviCivitaConnection I M).curvatureTensor (coneBase p) (b₀ i) u₁ u₂) -
        inner ℝ u₁ u₂ + inner ℝ u₂ (b₀ i) * inner ℝ (b₀ i) u₁ := by
    intro i
    rw [hhor_bC i, inner_cone_eq, cone_curvatureTensor_eq]
    simp only [ContinuousLinearEquiv.apply_symm_apply, zero_mul, zero_add]
    have hcurv_smul :
        (leviCivitaConnection I M).curvatureTensor (coneBase p) (r⁻¹ • b₀ i) u₁ u₂ -
          (inner ℝ u₁ u₂ • (r⁻¹ • b₀ i) - inner ℝ (r⁻¹ • b₀ i) u₂ • u₁) =
        r⁻¹ • ((leviCivitaConnection I M).curvatureTensor (coneBase p) (b₀ i) u₁ u₂ -
          (inner ℝ u₁ u₂ • b₀ i - inner ℝ (b₀ i) u₂ • u₁)) := by
      simp only [map_smul, LinearMap.smul_apply, inner_smul_left, RCLike.conj_to_real,
        smul_sub, smul_smul]
      congr 2; rw [mul_comm]
    rw [hcurv_smul]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hr_cancel : (coneRadius p : ℝ) ^ 2 * (r⁻¹ * (r⁻¹ *
        inner ℝ (b₀ i) ((leviCivitaConnection I M).curvatureTensor (coneBase p) (b₀ i) u₁ u₂ -
          (inner ℝ u₁ u₂ • b₀ i - inner ℝ (b₀ i) u₂ • u₁)))) =
        inner ℝ (b₀ i) ((leviCivitaConnection I M).curvatureTensor (coneBase p) (b₀ i) u₁ u₂ -
          (inner ℝ u₁ u₂ • b₀ i - inner ℝ (b₀ i) u₂ • u₁)) := by
      change r ^ 2 * (r⁻¹ * (r⁻¹ * _)) = _
      field_simp [hr]
    rw [hr_cancel, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right]
    have hnorm : inner ℝ (b₀ i) (b₀ i) = 1 := by simp
    rw [hnorm, real_inner_comm (b₀ i) u₂]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← (leviCivitaConnection I M).ricciTensor_eq_sum_inner (coneBase p) b₀ u₁ u₂,
    b₀.sum_inner_mul_inner u₂ u₁, real_inner_comm u₂ u₁]
  have hfin : Module.finrank ℝ (TangentSpace I (coneBase p)) = Module.finrank ℝ E := rfl
  rw [hfin]
  ring

/-- The radial vector field `∂/∂r` lies in the kernel of `Ric^{C(M)}`. -/
@[grind =]
theorem cone_ricciTensor_radial_left (p : RiemannianCone I M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).ricciTensor p
        (coneRadialField p) v = 0 := by
  rw [cone_ricciTensor_eq, coneTangentEquiv_coneRadialField]
  simp

@[grind =]
theorem cone_ricciTensor_radial_right (p : RiemannianCone I M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).ricciTensor p
        v (coneRadialField p) = 0 := by
  rw [cone_ricciTensor_eq, coneTangentEquiv_coneRadialField]
  simp

/-- **Ricci-Flat Cone Criterion**: the Riemannian cone `C(M)` is Ricci-flat (`Ric^{C(M)} = 0`) if
and only if `M` is Einstein with Einstein constant `dim M - 1`. -/
theorem cone_ricciTensor_eq_zero_iff :
    (∀ p : RiemannianCone I M,
        (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).ricciTensor p = 0) ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x u v =
          ((Module.finrank ℝ E : ℝ) - 1) * inner ℝ u v := by
  constructor
  · intro hflat x u v
    let r₀ : PosReal := ⟨1, zero_lt_one⟩
    let p : RiemannianCone I M := coneMk r₀ x
    have hp : coneBase p = x := coneBase_coneMk r₀ x
    let v₁ : TangentSpace (𝓘(ℝ).prod I) p := (coneTangentEquiv p).symm (0, hp.symm ▸ u)
    let v₂ : TangentSpace (𝓘(ℝ).prod I) p := (coneTangentEquiv p).symm (0, hp.symm ▸ v)
    have h0 : (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).ricciTensor p v₁ v₂ = 0 :=
      by simp [hflat p]
    rw [cone_ricciTensor_eq] at h0
    simp only [v₁, v₂, ContinuousLinearEquiv.apply_symm_apply] at h0
    cases hp
    linarith
  · intro heinst p
    ext v₁ v₂
    rw [LinearMap.zero_apply, LinearMap.zero_apply, cone_ricciTensor_eq, heinst]
    ring

/-- **Riemann-Flat Cone Criterion**: the Riemannian cone `C(M)` is Riemann-flat
(`R^{C(M)} = 0`) if and only if `M` has constant sectional curvature `+1`. -/
theorem cone_curvatureTensor_eq_zero_iff :
    (∀ p : RiemannianCone I M,
        (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).curvatureTensor p = 0) ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          inner ℝ v w • u - inner ℝ u w • v := by
  constructor
  · intro hflat x u v w
    let r₀ : PosReal := ⟨1, zero_lt_one⟩
    let p : RiemannianCone I M := coneMk r₀ x
    have hp : coneBase p = x := coneBase_coneMk r₀ x
    let v₁ : TangentSpace (𝓘(ℝ).prod I) p := (coneTangentEquiv p).symm (0, hp.symm ▸ u)
    let v₂ : TangentSpace (𝓘(ℝ).prod I) p := (coneTangentEquiv p).symm (0, hp.symm ▸ v)
    let v₃ : TangentSpace (𝓘(ℝ).prod I) p := (coneTangentEquiv p).symm (0, hp.symm ▸ w)
    have h0 : (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).curvatureTensor p
        v₁ v₂ v₃ = 0 := by simp [hflat p]
    have h1 := congrArg Prod.snd (cone_curvatureTensor_eq p v₁ v₂ v₃)
    rw [h0, map_zero] at h1
    simp only [v₁, v₂, v₃, ContinuousLinearEquiv.apply_symm_apply] at h1
    cases hp
    exact sub_eq_zero.mp h1.symm
  · intro hcurv p
    ext v₁ v₂ v₃
    apply (coneTangentEquiv p).injective
    simp only [LinearMap.zero_apply, map_zero, cone_curvatureTensor_eq, hcurv, sub_self]
    rfl

end ConeRicci

/-! ### 2. Sasaki–Einstein Geometry, `η`-Einstein Manifolds, and Tanno `D`-Homothety -/

section SasakiEinstein

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- An almost contact metric structure `S` on `M` is **Sasaki–Einstein** if `S` is Sasakian and
`M` is Einstein with `Ric(u, v) = (dim M - 1) ⟪u, v⟫` (`= 2n ⟪u, v⟫` when `dim M = 2n + 1`). -/
def IsSasakiEinstein (S : AlmostContactMetricStructure I M) : Prop :=
  S.IsSasakian ∧
    ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        ((Module.finrank ℝ E : ℝ) - 1) * inner ℝ u v

theorem isSasakiEinstein_iff (S : AlmostContactMetricStructure I M) :
    IsSasakiEinstein S ↔
      S.IsSasakian ∧
        ∀ (x : M) (u v : TangentSpace I x),
          (leviCivitaConnection I M).ricciTensor x u v =
            ((Module.finrank ℝ E : ℝ) - 1) * inner ℝ u v := Iff.rfl

/-- **Automatic Einstein Constant of a Sasakian Einstein Manifold**: if `M` is nonempty, `S` is
Sasakian, and `Ric = c • g`, then necessarily `c = dim M - 1` and `S` is Sasaki–Einstein. -/
theorem einstein_const_eq_of_isSasakian [Nonempty M] {S : AlmostContactMetricStructure I M}
    (hS : S.IsSasakian) {c : ℝ}
    (heinst : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v = c * inner ℝ u v) :
    c = (Module.finrank ℝ E : ℝ) - 1 ∧ IsSasakiEinstein S := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hξ := hS.ricciTensor_ξ x₀ (S.ξ x₀)
  rw [heinst x₀ (S.ξ x₀) (S.ξ x₀), S.inner_ξ_ξ x₀, S.η_ξ x₀, mul_one, mul_one] at hξ
  exact ⟨hξ, hS, fun x u v ↦ by rw [heinst, hξ]⟩

/-- Scalar curvature of a Sasaki–Einstein manifold equals `dim M * (dim M - 1)`
(`= (2n + 1) * 2n` when `dim M = 2n + 1`). -/
theorem scalarCurvature_of_isSasakiEinstein {S : AlmostContactMetricStructure I M}
    (hSE : IsSasakiEinstein S) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) := by
  have hric : (leviCivitaConnection I M).ricciTensor x =
      ((Module.finrank ℝ E : ℝ) - 1) • innerₗ (TangentSpace I x) := by
    ext u v
    simpa [innerₗ_apply_apply] using hSE.2 x u v
  simpa using (leviCivitaConnection I M).scalarCurvature_eq_of_ricciTensor_eq_smul_inner x
    ((Module.finrank ℝ E : ℝ) - 1) hric

/-- **Boyer–Galicki Fundamental Theorem of Sasaki–Einstein Geometry**: an almost contact metric
structure `S` on `M` is Sasaki–Einstein if and only if the Riemannian cone `(C(M), g_{C(M)}, I)`
is Kähler and Ricci-flat (Calabi–Yau cone). -/
theorem isSasakiEinstein_iff_isKahlerStructure_and_ricciFlat_cone
    (S : AlmostContactMetricStructure I M) :
    IsSasakiEinstein S ↔
      S.coneComplexStructure.IsKahlerStructure ∧
        ∀ p : RiemannianCone I M,
          (leviCivitaConnection (𝓘(ℝ).prod I) (RiemannianCone I M)).ricciTensor p = 0 := by
  rw [isSasakiEinstein_iff, S.isKahlerStructure_coneComplexStructure_iff,
    cone_ricciTensor_eq_zero_iff]

/-- Positive classical witness: for every `n : ℕ`, the standard Sasakian structure on the odd unit
sphere `S^{2n+1} ⊂ ℝ^{2n+2}` is Sasaki–Einstein. -/
theorem isSasakiEinstein_stdSphereSasakianStructure (n : ℕ) :
    IsSasakiEinstein (stdSphereSasakianStructure n) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 2))) = (2 * n + 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  refine ⟨isSasakian_stdSphereSasakianStructure n, fun p u v ↦ ?_⟩
  rw [TauCeti.ricciTensor_sphere]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) = 2 * n + 1 :=
    finrank_euclideanSpace_fin
  rw [hdim]

/-- For every `n : ℕ`, the Kähler cone `C(S^{2n+1})` is both Kähler and Riemann-flat (hence
Ricci-flat). -/
theorem isKahler_and_flat_cone_stdSphere (n : ℕ) :
    (stdSphereSasakianStructure n).coneComplexStructure.IsKahlerStructure ∧
      ∀ p : RiemannianCone (𝓡 (2 * n + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1),
        (leviCivitaConnection (𝓘(ℝ).prod (𝓡 (2 * n + 1)))
          (RiemannianCone (𝓡 (2 * n + 1))
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1))).curvatureTensor p = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 2))) = (2 * n + 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  exact ⟨isKahlerStructure_coneComplexStructure_stdSphere n,
    cone_curvatureTensor_eq_zero_iff.mpr fun p u v w ↦ TauCeti.curvatureTensor_sphere p u v w⟩

/-- Negative witness: the standard cosymplectic structure on `ℝ³` is not Sasaki–Einstein. -/
theorem not_isSasakiEinstein_standardCosymplecticR3 :
    ¬ IsSasakiEinstein standardCosymplecticR3 :=
  fun h ↦ not_isSasakian_standardCosymplecticR3 h.1

/-- An almost contact metric structure `S` is **`η`-Einstein** with constants `(a, b)` if
`Ric(u, v) = a ⟪u, v⟫ + b η(u) η(v)` everywhere on `M`. -/
def IsEtaEinstein (S : AlmostContactMetricStructure I M) (a b : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x u v = a * inner ℝ u v + b * (S.η x u * S.η x v)

theorem isEtaEinstein_iff (S : AlmostContactMetricStructure I M) (a b : ℝ) :
    IsEtaEinstein S a b ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x u v =
          a * inner ℝ u v + b * (S.η x u * S.η x v) := Iff.rfl

/-- `S` is Sasaki–Einstein if and only if `S` is Sasakian and `η`-Einstein with
`(a, b) = (dim M - 1, 0)`. -/
theorem isSasakiEinstein_iff_isSasakian_and_isEtaEinstein
    (S : AlmostContactMetricStructure I M) :
    IsSasakiEinstein S ↔ S.IsSasakian ∧ IsEtaEinstein S ((Module.finrank ℝ E : ℝ) - 1) 0 := by
  simp [IsSasakiEinstein, IsEtaEinstein]

/-- **Sasakian `η`-Einstein Identity**: on any nonempty Sasakian `η`-Einstein manifold with
constants `(a, b)`, evaluating along the Reeb field forces `a + b = dim M - 1`. -/
theorem add_eq_of_isSasakian_of_isEtaEinstein [Nonempty M] {S : AlmostContactMetricStructure I M}
    (hS : S.IsSasakian) {a b : ℝ} (hEta : IsEtaEinstein S a b) :
    a + b = (Module.finrank ℝ E : ℝ) - 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hξ := hS.ricciTensor_ξ x₀ (S.ξ x₀)
  rw [hEta x₀ (S.ξ x₀) (S.ξ x₀), S.inner_ξ_ξ x₀, S.η_ξ x₀] at hξ
  linarith

/-- Tanno's transformed `η`-Einstein horizontal coefficient `(a + 2 - 2 t) / t` under a
`D`-homothetic deformation of scale `t > 0`. -/
@[expose] def tannoDHomotheticA (a t : ℝ) : ℝ := (a + 2 - 2 * t) / t

/-- Tanno's transformed `η`-Einstein Reeb coefficient `2 n - (a + 2 - 2 t) / t` in dimension
`2n + 1` under a `D`-homothetic deformation of scale `t > 0`. -/
@[expose] def tannoDHomotheticB (n : ℕ) (a t : ℝ) : ℝ := (2 * n : ℝ) - tannoDHomotheticA a t

@[simp, grind =]
theorem tannoDHomotheticA_add_B (n : ℕ) (a t : ℝ) :
    tannoDHomotheticA a t + tannoDHomotheticB n a t = 2 * n := by
  simp [tannoDHomotheticB]

/-- **Tanno's `D`-Homothety Existence and Uniqueness Theorem (Tanno 1968)**: for any `n : ℕ` and
`a : ℝ`, there exists a positive scale `t > 0` annihilating `tannoDHomotheticB n a t` (hence
making `tannoDHomotheticA a t = 2n`) if and only if `-2 < a`, in which case `t = (a + 2)/(2n + 2)`
is unique. -/
theorem existsUnique_pos_tannoDHomothetic_zero_b (n : ℕ) (a : ℝ) :
    (∃! t : ℝ, 0 < t ∧ tannoDHomotheticB n a t = 0) ↔ -2 < a := by
  have h2n2 : (0 : ℝ) < (2 * n + 2 : ℝ) := by positivity
  constructor
  · rintro ⟨t, ⟨ht, hb⟩, _⟩
    rw [tannoDHomotheticB, sub_eq_zero, tannoDHomotheticA, eq_div_iff ht.ne'] at hb
    nlinarith
  · intro ha
    refine ⟨(a + 2) / (2 * n + 2), ⟨div_pos (by linarith) h2n2, ?_⟩, ?_⟩
    · have ht_ne : ((a + 2) / (2 * n + 2 : ℝ)) ≠ 0 := (div_pos (by linarith) h2n2).ne'
      rw [tannoDHomotheticB, sub_eq_zero, tannoDHomotheticA, eq_div_iff ht_ne]
      field_simp [h2n2.ne']
      ring
    · rintro t ⟨ht, hb⟩
      rw [tannoDHomotheticB, sub_eq_zero, tannoDHomotheticA, eq_div_iff ht.ne'] at hb
      rw [eq_div_iff h2n2.ne']
      linarith

/-- Sharpness of `-2 < a`: when `a ≤ -2`, no positive `D`-homothety `t > 0` can eliminate the
`η ⊗ η` torsion of `Ric` (`tannoDHomotheticB n a t ≠ 0`). -/
theorem tannoDHomotheticB_ne_zero_of_le_neg_two (n : ℕ) {a t : ℝ} (ha : a ≤ -2) (ht : 0 < t) :
    tannoDHomotheticB n a t ≠ 0 := by
  intro hb
  rw [tannoDHomotheticB, sub_eq_zero, tannoDHomotheticA, eq_div_iff ht.ne'] at hb
  nlinarith [show (0 : ℝ) ≤ (2 * n : ℝ) by positivity]

end SasakiEinstein

/-! ### 3. Zamkovoy Integrability and Conformal Paracontact Curvature -/

section ParacontactZamkovoy

/-- **Zamkovoy Integrability Theorem (Zamkovoy 2009)**: every paracontact Hermitian structure `S`
over a Lie–Rinehart ring `(A, L)` (`2` invertible in `A`) admitting a Zamkovoy canonical
connection `conn` is automatically formally integrable (`S.IsIntegrable`). -/
theorem isIntegrable_of_isZamkovoyConnection {R A L : Type*} [CommRing R] [CommRing A]
    [Invertible (2 : A)] [LieRing L] [Module R L] [Module A L]
    [LieRingModule L A] [LieRinehartRing A L]
    {S : ParacontactHermitian A L} {conn : Connection R A L L}
    (h : S.IsZamkovoyConnection conn) : S.IsIntegrable := by
  rw [S.isIntegrable_iff_nijenhuis_eq_zero]
  intro X Y hX hY
  have hIX : S.η (S.I X) = 0 := S.η_I X
  have hIY : S.η (S.I Y) = 0 := S.η_I Y
  have hbr : ∀ {U V : L}, S.η U = 0 → S.η V = 0 →
      ⁅U, V⁆ = conn U V - conn V U + (2 * S.ω U V) • S.ξ := by
    intro U V hU hV
    have ht := h.torsion_horiz U V hU hV
    rw [TauCeti.torsion_apply] at ht
    calc ⁅U, V⁆ = (conn U V - conn V U) - (conn U V - conn V U - ⁅U, V⁆) := by abel
      _ = conn U V - conn V U + (2 * S.ω U V) • S.ξ := by rw [ht, neg_smul, sub_neg_eq_add]
  have hηconn : ∀ (U : L) {V : L}, S.η V = 0 → S.η (conn U V) = 0 := by
    intro U V hV
    rw [← h.covDeriv_η U V, hV, lie_zero]
  have hIIconn : ∀ (U : L) {V : L}, S.η V = 0 → S.I (S.I (conn U V)) = conn U V := by
    intro U V hV
    rw [S.I_apply_I, hηconn U hV, zero_smul, add_zero]
  rw [S.nijenhuis_def, hbr hIX hIY, hbr hX hY, hbr hIX hY, hbr hX hIY, S.ω_I_I X Y]
  simp only [map_add, map_sub, map_smul, S.I_ξ, smul_zero, add_zero, h.covDeriv_I,
    mul_neg, neg_smul]
  rw [hIIconn Y hX, hIIconn X hY]
  abel

/-- **Paracontact Pseudo-Einstein Condition**: the Zamkovoy horizontal Ricci tensor satisfies
`F.ricci conn X Y = c * S.g X Y` for all horizontal `X, Y ∈ ker η`. -/
def IsParacontactEinstein {R A L : Type*} [CommRing R] [CommRing A]
    [LieRing L] [Module R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] {S : ParacontactHermitian A L} {n : ℕ}
    (F : S.AdaptedFrame n) (conn : Connection R A L L) (c : A) : Prop :=
  ∀ X Y : L, S.η X = 0 → S.η Y = 0 → F.ricci conn X Y = c * S.g X Y

theorem isParacontactEinstein_iff {R A L : Type*} [CommRing R] [CommRing A]
    [LieRing L] [Module R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] {S : ParacontactHermitian A L} {n : ℕ}
    (F : S.AdaptedFrame n) (conn : Connection R A L L) (c : A) :
    IsParacontactEinstein F conn c ↔
      ∀ X Y : L, S.η X = 0 → S.η Y = 0 → F.ricci conn X Y = c * S.g X Y := Iff.rfl

/-- On any paracontact pseudo-Einstein manifold of horizontal half-rank `n` with factor `c`, the
Zamkovoy scalar curvature equals `2 * n * c` (accounting for the neutral split signature
`g(eᵢ, eᵢ) = sign i`, `g(I eᵢ, I eᵢ) = -sign i`). -/
theorem scal_eq_of_isParacontactEinstein {R A L : Type*} [CommRing R] [CommRing A]
    [LieRing L] [Module R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] {S : ParacontactHermitian A L} {n : ℕ}
    {F : S.AdaptedFrame n} {conn : Connection R A L L} {c : A}
    (hPE : IsParacontactEinstein F conn c) : F.scal conn = 2 * (n : A) * c := by
  rw [F.scal_def, F.horizTrace_def]
  have hsum : ∀ i : Fin n,
      F.sign i * (F.ricci conn (F.e i) (F.e i) - F.ricci conn (S.I (F.e i)) (S.I (F.e i))) =
        2 * c := by
    intro i
    have he : S.η (F.e i) = 0 := F.η_e i
    have hIe : S.η (S.I (F.e i)) = 0 := S.η_I (F.e i)
    rw [hPE (F.e i) (F.e i) he he, hPE (S.I (F.e i)) (S.I (F.e i)) hIe hIe,
      F.g_e_self, F.g_Ie_self]
    calc F.sign i * (c * F.sign i - c * -F.sign i)
        = 2 * c * (F.sign i * F.sign i) := by ring
      _ = 2 * c := by rw [F.sign_sq i, mul_one]
  simp_rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `CurvedParaSasakianAlgebra α` with its canonical Zamkovoy connection is paracontact
pseudo-Einstein with factor `-2 * α`. -/
theorem isParacontactEinstein_curvedParaSasakianAlgebra (α : ℝ) :
    IsParacontactEinstein (R := ℝ) (CurvedParaSasakianAlgebra.canonicalFrame α)
      (CurvedParaSasakianAlgebra.canonicalConn α) (-2 * α) := by
  have hscal := CurvedParaSasakianAlgebra.scal_canonicalConn α
  intro X Y hX hY
  set S := CurvedParaSasakianAlgebra.structureCanonical α
  set F := CurvedParaSasakianAlgebra.canonicalFrame α
  set conn := CurvedParaSasakianAlgebra.canonicalConn α
  set e₀ := F.e 0
  set Ie₀ := S.I e₀
  have hs0 : F.sign 0 = 1 := rfl
  have hdecomp : ∀ Z : CurvedParaSasakianAlgebra α, S.η Z = 0 →
      Z = S.g Z e₀ • e₀ - S.g Z Ie₀ • Ie₀ := by
    intro Z hZ
    have hfull := F.decomp Z
    rw [Fin.sum_univ_one, hZ, zero_smul, sub_zero, hs0, one_smul] at hfull
    exact hfull
  rw [hdecomp X hX, hdecomp Y hY]
  have hZ := CurvedParaSasakianAlgebra.isZamkovoyConnection_canonicalConn α
  have hReI : F.ricci conn e₀ Ie₀ = 0 := by
    rw [F.ricci_apply, F.horizTrace_def, Fin.sum_univ_one]
    have h1 : S.curv conn e₀ e₀ Ie₀ e₀ = 0 := S.curv_self_left conn e₀ Ie₀ e₀
    have h2 : S.curv conn Ie₀ e₀ Ie₀ Ie₀ = 0 := by
      have hs := hZ.curv_skew_right Ie₀ e₀ Ie₀ Ie₀; linarith
    rw [h1, h2, sub_self, mul_zero]
  have hRIe : F.ricci conn Ie₀ e₀ = 0 := by
    rw [F.ricci_apply, F.horizTrace_def, Fin.sum_univ_one]
    have h1 : S.curv conn e₀ Ie₀ e₀ e₀ = 0 := by
      have hs := hZ.curv_skew_right e₀ Ie₀ e₀ e₀; linarith
    have h2 : S.curv conn Ie₀ Ie₀ e₀ Ie₀ = 0 := S.curv_self_left conn Ie₀ e₀ Ie₀
    rw [h1, h2, sub_self, mul_zero]
  have hRee_sub : F.ricci conn e₀ e₀ + F.ricci conn Ie₀ Ie₀ = 0 := by
    rw [F.ricci_apply, F.ricci_apply, F.horizTrace_def, F.horizTrace_def, Fin.sum_univ_one,
      Fin.sum_univ_one]
    have h1 : S.curv conn e₀ e₀ e₀ e₀ = 0 := S.curv_self_left conn e₀ e₀ e₀
    have h2 : S.curv conn Ie₀ Ie₀ Ie₀ Ie₀ = 0 := S.curv_self_left conn Ie₀ Ie₀ Ie₀
    have h3 : S.curv conn Ie₀ e₀ e₀ Ie₀ = S.curv conn e₀ Ie₀ Ie₀ e₀ := by
      linarith [S.curv_skew_left conn e₀ Ie₀ e₀ Ie₀, hZ.curv_skew_right e₀ Ie₀ Ie₀ e₀]
    rw [h1, h2, h3]
    ring
  have hRee : F.ricci conn e₀ e₀ = -2 * α := by
    rw [F.scal_def, F.horizTrace_def, Fin.sum_univ_one, hs0, one_mul] at hscal
    linarith
  have hRII : F.ricci conn Ie₀ Ie₀ = 2 * α := by linarith
  have hgee : S.g e₀ e₀ = 1 := (F.g_e_self 0).trans hs0
  have hgII : S.g Ie₀ Ie₀ = -1 := by rw [F.g_Ie_self 0, hs0]
  have hgeI : S.g e₀ Ie₀ = 0 := F.g_e_Ie 0 0
  have hgIe : S.g Ie₀ e₀ = 0 := by rw [S.g_symm, hgeI]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hRee, hRII, hReI, hRIe, hgee, hgII, hgeI, hgIe]
  ring

/-- Paracomplex Ricci trace `∑ γ, sign γ * T α β γ γ` for fourth-order paracontact tensors. -/
@[expose] def paracontactRicciTrace {A : Type*} [CommRing A] {n : ℕ} (sign : Fin n → A)
    (T : Fin n → Fin n → Fin n → Fin n → A) (α β : Fin n) : A :=
  ∑ γ : Fin n, sign γ * T α β γ γ

/-- Paracomplex scalar trace `∑ α, sign α * paracontactRicciTrace sign T α α`. -/
@[expose] def paracontactScalarTrace {A : Type*} [CommRing A] {n : ℕ} (sign : Fin n → A)
    (T : Fin n → Fin n → Fin n → Fin n → A) : A :=
  ∑ α : Fin n, sign α * paracontactRicciTrace sign T α α

/-- Diagonal split-Levi Kronecker symbol `sign α * δ_{α β}`. -/
@[expose]
def paracontactDelta {A : Type*} [CommRing A] {n : ℕ} (sign : Fin n → A) (α β : Fin n) : A :=
  if α = β then sign α else 0

@[simp, grind =]
theorem paracontactDelta_self {A : Type*} [CommRing A] {n : ℕ} (sign : Fin n → A) (α : Fin n) :
    paracontactDelta sign α α = sign α := by
  simp [paracontactDelta]

/-- **Division-Free Ivanov–Vassilev–Zamkovoy Conformal Paracontact Curvature Operator**
`(n + 1)(n + 2) C_{α β γ δ}` on split-signature bi-symmetric fourth-order tensors. -/
@[expose]
def clearedParacontactConformalOp {A : Type*} [CommRing A] {n : ℕ} (sign : Fin n → A)
    (T : Fin n → Fin n → Fin n → Fin n → A) (α β γ δ : Fin n) : A :=
  ((n + 1 : ℕ) : A) * ((n + 2 : ℕ) : A) * T α β γ δ -
    ((n + 1 : ℕ) : A) *
      (paracontactRicciTrace sign T α β * paracontactDelta sign γ δ +
        paracontactRicciTrace sign T γ β * paracontactDelta sign α δ +
        paracontactRicciTrace sign T α δ * paracontactDelta sign γ β +
        paracontactRicciTrace sign T γ δ * paracontactDelta sign α β) +
    paracontactScalarTrace sign T *
      (paracontactDelta sign α β * paracontactDelta sign γ δ +
        paracontactDelta sign α δ * paracontactDelta sign γ β)

/-- Exact trace-freeness of `clearedParacontactConformalOp` over any commutative ring `A`. -/
theorem paracontactRicciTrace_clearedParacontactConformalOp_eq_zero {A : Type*} [CommRing A]
    {n : ℕ} (sign : Fin n → A) (hsign : ∀ i : Fin n, sign i * sign i = 1)
    {T : Fin n → Fin n → Fin n → Fin n → A}
    (_hT1 : ∀ a b c d, T a b c d = T c b a d)
    (_hT2 : ∀ a b c d, T a b c d = T a d c b) (α β : Fin n) :
    paracontactRicciTrace sign (clearedParacontactConformalOp sign T) α β = 0 := by
  have hsum_h : ∑ γ : Fin n, sign γ * paracontactDelta sign γ γ = (n : A) := by
    simp_rw [paracontactDelta_self, hsign, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hsum_kr1 : ∀ (f : Fin n → A) (a : Fin n),
      ∑ γ : Fin n, sign γ * (f γ * paracontactDelta sign a γ) = f a := by
    intro f a
    have hite : ∀ γ : Fin n, sign γ * (f γ * paracontactDelta sign a γ) =
        if γ = a then sign a * sign a * f a else 0 := fun γ ↦ by
      by_cases h : γ = a
      · subst h; simp [paracontactDelta]; ring
      · simp [paracontactDelta, Ne.symm h, h]
    simp_rw [hite]
    simp [hsign a]
  have hsum_kr2 : ∀ (f : Fin n → A) (b : Fin n),
      ∑ γ : Fin n, sign γ * (f γ * paracontactDelta sign γ b) = f b := by
    intro f b
    have hsym : ∀ γ : Fin n, paracontactDelta sign γ b = paracontactDelta sign b γ := fun γ ↦ by
      by_cases h : γ = b
      · subst h; rfl
      · simp [paracontactDelta, h, Ne.symm h]
    simpa only [hsym] using hsum_kr1 f b
  unfold paracontactRicciTrace clearedParacontactConformalOp
  have hexp : ∀ γ : Fin n,
      sign γ * (((n + 1 : ℕ) : A) * ((n + 2 : ℕ) : A) * T α β γ γ -
        ((n + 1 : ℕ) : A) *
          (paracontactRicciTrace sign T α β * paracontactDelta sign γ γ +
            paracontactRicciTrace sign T γ β * paracontactDelta sign α γ +
            paracontactRicciTrace sign T α γ * paracontactDelta sign γ β +
            paracontactRicciTrace sign T γ γ * paracontactDelta sign α β) +
        paracontactScalarTrace sign T *
          (paracontactDelta sign α β * paracontactDelta sign γ γ +
            paracontactDelta sign α γ * paracontactDelta sign γ β)) =
      ((n + 1 : ℕ) : A) * ((n + 2 : ℕ) : A) * (sign γ * T α β γ γ) -
        ((n + 1 : ℕ) : A) * paracontactRicciTrace sign T α β *
          (sign γ * paracontactDelta sign γ γ) -
        ((n + 1 : ℕ) : A) *
          (sign γ * (paracontactRicciTrace sign T γ β * paracontactDelta sign α γ)) -
        ((n + 1 : ℕ) : A) *
          (sign γ * (paracontactRicciTrace sign T α γ * paracontactDelta sign γ β)) -
        ((n + 1 : ℕ) : A) * paracontactDelta sign α β *
          (sign γ * paracontactRicciTrace sign T γ γ) +
        paracontactScalarTrace sign T * paracontactDelta sign α β *
          (sign γ * paracontactDelta sign γ γ) +
        paracontactScalarTrace sign T *
          (sign γ * (paracontactDelta sign α γ * paracontactDelta sign γ β)) := fun γ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum_h, hsum_kr1 (fun γ ↦ paracontactRicciTrace sign T γ β) α,
    hsum_kr2 (fun γ ↦ paracontactRicciTrace sign T α γ) β,
    hsum_kr2 (fun γ ↦ paracontactDelta sign α γ) β]
  change ((n + 1 : ℕ) : A) * ((n + 2 : ℕ) : A) * paracontactRicciTrace sign T α β -
    ((n + 1 : ℕ) : A) * paracontactRicciTrace sign T α β * (n : A) -
    ((n + 1 : ℕ) : A) * paracontactRicciTrace sign T α β -
    ((n + 1 : ℕ) : A) * paracontactRicciTrace sign T α β -
    ((n + 1 : ℕ) : A) * paracontactDelta sign α β * paracontactScalarTrace sign T +
    paracontactScalarTrace sign T * paracontactDelta sign α β * (n : A) +
    paracontactScalarTrace sign T * paracontactDelta sign α β = 0
  push_cast
  ring

/-- In horizontal half-rank `n = 1` (`3`-dimensional paracontact manifolds), the fourth-order
conformal paracontact curvature operator vanishes identically. -/
@[simp, grind =]
theorem clearedParacontactConformalOp_one_eq_zero {A : Type*} [CommRing A] (sign : Fin 1 → A)
    (hsign : ∀ i : Fin 1, sign i * sign i = 1) (T : Fin 1 → Fin 1 → Fin 1 → Fin 1 → A)
    (α β γ δ : Fin 1) : clearedParacontactConformalOp sign T α β γ δ = 0 := by
  fin_cases α; fin_cases β; fin_cases γ; fin_cases δ
  simp only [clearedParacontactConformalOp, paracontactRicciTrace, paracontactScalarTrace,
    Fin.sum_univ_one, paracontactDelta_self]
  have hs := hsign 0
  push_cast
  linear_combination (2 * sign 0 * sign 0 - 6) * T 0 0 0 0 * hs

/-- Symmetrized paracomplex `(+, -)`-curvature tensor attached to an adapted paracontact frame
`F : S.AdaptedFrame n` and connection `conn`. -/
@[expose] def symmParacomplexCurv {R A L : Type*} [CommRing R] [CommRing A]
    [LieRing L] [Module R L] [Module A L] [LieRingModule L A]
    {S : ParacontactHermitian A L} {n : ℕ}
    (F : S.AdaptedFrame n) (conn : Connection R A L L) (α β γ δ : Fin n) : A :=
  (S.curv conn (F.e α) (S.I (F.e β)) (S.I (F.e γ)) (F.e δ) +
    S.curv conn (F.e γ) (S.I (F.e β)) (S.I (F.e α)) (F.e δ)) +
  (S.curv conn (F.e α) (S.I (F.e δ)) (S.I (F.e γ)) (F.e β) +
    S.curv conn (F.e γ) (S.I (F.e δ)) (S.I (F.e α)) (F.e β))

/-- **Ivanov–Vassilev–Zamkovoy Fourth-Order Conformal Paracontact Curvature** on an adapted frame
`F : S.AdaptedFrame n`. -/
@[expose] def paracontactConformalCurv {R A L : Type*} [CommRing R] [CommRing A]
    [LieRing L] [Module R L] [Module A L] [LieRingModule L A]
    {S : ParacontactHermitian A L} {n : ℕ}
    (F : S.AdaptedFrame n) (conn : Connection R A L L) : Fin n → Fin n → Fin n → Fin n → A :=
  clearedParacontactConformalOp F.sign (symmParacomplexCurv F conn)

theorem paracontactRicciTrace_paracontactConformalCurv_eq_zero {R A L : Type*} [CommRing R]
    [CommRing A] [LieRing L] [Module R L] [Module A L] [LieRingModule L A]
    {S : ParacontactHermitian A L} {n : ℕ}
    (F : S.AdaptedFrame n) (conn : Connection R A L L) (α β : Fin n) :
    paracontactRicciTrace F.sign (paracontactConformalCurv F conn) α β = 0 :=
  paracontactRicciTrace_clearedParacontactConformalOp_eq_zero F.sign F.sign_sq
    (T := symmParacomplexCurv F conn)
    (fun a b c d ↦ by simp only [symmParacomplexCurv]; ring)
    (fun a b c d ↦ by simp only [symmParacomplexCurv]; ring) α β

/-- On the `3`-dimensional curved para-Sasakian algebra `CurvedParaSasakianAlgebra α` (even when
`scal = -4 α ≠ 0`), the fourth-order conformal paracontact curvature vanishes identically. -/
@[simp, grind =]
theorem paracontactConformalCurv_curvedParaSasakianAlgebra (α : ℝ) (a b c d : Fin 1) :
    paracontactConformalCurv (R := ℝ) (CurvedParaSasakianAlgebra.canonicalFrame α)
      (CurvedParaSasakianAlgebra.canonicalConn α) a b c d = 0 :=
  clearedParacontactConformalOp_one_eq_zero
    (CurvedParaSasakianAlgebra.canonicalFrame α).sign
    (CurvedParaSasakianAlgebra.canonicalFrame α).sign_sq _ a b c d

end ParacontactZamkovoy

end PaperLib.SasakianGeometry
