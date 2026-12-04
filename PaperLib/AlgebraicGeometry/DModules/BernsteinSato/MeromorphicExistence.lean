module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.MeromorphicIdeal
public import Mathlib.Algebra.MvPolynomial.Funext

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Meromorphic Bernstein–Sato Structural Properties and Explicit Computations

Structural properties and explicit computations for `WeylAlgebra.meromorphicBSIdeal`,
`WeylAlgebra.meromorphicRatioBSIdeal`, and `WeylAlgebra.takeuchiMeromorphicBSIdeal` from
`PaperLib.AlgebraicGeometry.DModules.BernsteinSato.MeromorphicIdeal`:

- **Unit reductions**: when `IsUnit g`, both `meromorphicBSIdeal` and `meromorphicRatioBSIdeal`
  equal `bernsteinSatoIdeal`; when `IsUnit f`, `meromorphicBSIdeal` is `⊤`.
- **Univariate coprime existence**: for `[Subsingleton σ]` and `IsRelPrime f g` in characteristic
  zero, both `meromorphicBSIdeal` and `meromorphicRatioBSIdeal` are nonzero.
- **Specialization at `s = -1`**: if `f ≠ 0`, `g ≠ 0`, and `∀ k, ¬ f ∣ g ^ k`, then every
  `b ∈ meromorphicBSIdeal K σ α f g` vanishes at `-1` (`X + 1 ∣ meromorphicBSPolynomial`).
- **Separated variables**: `bernsteinSatoIdeal K σ₁ f` embeds into
  `meromorphicBSIdeal K (σ₁ ⊕ σ₂) α (rename Sum.inl f) (rename Sum.inr g)`, with equality
  whenever `g` has a nonvanishing point (in particular `g ≠ 0` over `[Infinite K]`).
- **Explicit witnesses**: `b^0_{x_i / x_j}(s) = s + 1` (`i ≠ j`), `ℐ^1_{x_i / x_i} = ⊥`, and
  `ℐ_{f / f, α} = ℐ_{f / f, α}^{\mathrm{mero}} = ⊤`.

## Main declarations

- `WeylAlgebra.meromorphicBSIdeal_of_isUnit_right`,
  `WeylAlgebra.meromorphicBSPolynomial_of_isUnit_right`,
  `WeylAlgebra.meromorphicRatioBSIdeal_of_isUnit_right`,
  `WeylAlgebra.meromorphicRatioBSPolynomial_of_isUnit_right`,
  `WeylAlgebra.meromorphicBSIdeal_of_isUnit_left`,
  `WeylAlgebra.meromorphicBSPolynomial_of_isUnit_left`,
  `WeylAlgebra.meromorphicBSIdeal_one_left`, `WeylAlgebra.meromorphicBSPolynomial_one_left`,
  `WeylAlgebra.meromorphicBSIdeal_ne_bot_of_isRelPrime`,
  `WeylAlgebra.meromorphicRatioBSIdeal_ne_bot_of_isRelPrime`.
- `WeylAlgebra.exists_mul_eq_eval_neg_one_smul_pow_of_mem_meromorphicBSIdeal`,
  `WeylAlgebra.eval_neg_one_eq_zero_of_mem_meromorphicBSIdeal`,
  `WeylAlgebra.X_add_one_dvd_of_mem_meromorphicBSIdeal`,
  `WeylAlgebra.X_add_one_dvd_meromorphicBSPolynomial`,
  `WeylAlgebra.eval_neg_one_eq_zero_of_isCoprime`.
- `WeylAlgebra.bernsteinSatoIdeal_le_meromorphicBSIdeal_separated`,
  `WeylAlgebra.meromorphicBSPolynomial_separated_dvd_bernsteinSatoPolynomial`,
  `WeylAlgebra.meromorphicBSIdeal_separated_eq_of_eval_ne_zero`,
  `WeylAlgebra.meromorphicBSIdeal_separated_eq`, `WeylAlgebra.meromorphicBSPolynomial_separated_eq`.
- `WeylAlgebra.meromorphicBSPolynomial_X_ne`, `WeylAlgebra.meromorphicBSIdeal_X_self_one_eq_bot`,
  `WeylAlgebra.meromorphicRatioBSIdeal_self_eq_top`,
  `WeylAlgebra.takeuchiMeromorphicBSIdeal_self_eq_top`,
  `WeylAlgebra.exists_nontrivial_meromorphicBS_witnesses`.
-/

public section

open scoped Polynomial

namespace WeylAlgebra

section SharedHelpers

private lemma isUnit_away_mul_left {S σ : Type*} [CommRing S] (a b : MvPolynomial σ S) :
    IsUnit (algebraMap (MvPolynomial σ S) (Localization.Away (a * b)) a) := by
  let s1 : Submonoid.powers (a * b) := ⟨a * b, Submonoid.mem_powers _⟩
  refine .of_mul_eq_one (IsLocalization.mk' _ b s1) ?_
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
  exact (IsLocalization.map_units (Localization.Away (a * b)) s1).mul_right_inj.mp
    (by change algebraMap _ _ (a * b) * _ = _; rw [IsLocalization.mk'_spec' _ _ s1, mul_one])

private lemma isUnit_away_mul_right {S σ : Type*} [CommRing S] (a b : MvPolynomial σ S) :
    IsUnit (algebraMap (MvPolynomial σ S) (Localization.Away (a * b)) b) := by
  rw [mul_comm]; exact isUnit_away_mul_left b a

private lemma algebraMap_f_mul_biLogDeriv₁ {S σ : Type*} [CommRing S] (f g : MvPolynomial σ S)
    (i : σ) :
    algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) f * biLogDeriv₁ S f g i =
      algebraMap _ _ (MvPolynomial.pderiv i f) := by
  let s1 : Submonoid.powers (f * g) := ⟨f * g, Submonoid.mem_powers _⟩
  rw [biLogDeriv₁_def, IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply (IsLocalization.map_units (Localization.Away (f * g)) s1).mul_right_inj.mp
  change algebraMap _ _ (f * g) * _ = _
  rw [IsLocalization.mk'_spec' _ _ s1, ← map_mul]; congr 1; ring

private lemma algebraMap_g_mul_biLogDeriv₂ {S σ : Type*} [CommRing S] (f g : MvPolynomial σ S)
    (i : σ) :
    algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) g * biLogDeriv₂ S f g i =
      algebraMap _ _ (MvPolynomial.pderiv i g) := by
  let s1 : Submonoid.powers (f * g) := ⟨f * g, Submonoid.mem_powers _⟩
  rw [biLogDeriv₂_def, IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply (IsLocalization.map_units (Localization.Away (f * g)) s1).mul_right_inj.mp
  change algebraMap _ _ (f * g) * _ = _
  rw [IsLocalization.mk'_spec' _ _ s1, ← map_mul]; congr 1; ring

private lemma away_locPderiv_comm {R σ₁ σ₂ : Type*} [CommRing R]
    {a : MvPolynomial σ₁ R} {b : MvPolynomial σ₂ R}
    (φ : Localization.Away a →+* Localization.Away b) (i₁ : σ₁) (i₂ : σ₂)
    (hbase : ∀ p : MvPolynomial σ₁ R,
      φ (locPderiv R a i₁ (algebraMap _ _ p)) = locPderiv R b i₂ (φ (algebraMap _ _ p))) :
    ∀ x, φ (locPderiv R a i₁ x) = locPderiv R b i₂ (φ x) := fun x ↦ by
  let _ : MulAction (Localization.Away a) (Localization.Away b) :=
    MulAction.compHom _ φ.toMonoidHom
  exact congrFun (IsLocalization.eq_of_leibniz (Submonoid.powers a)
    (δ₁ := fun z ↦ φ (locPderiv R a i₁ z)) (δ₂ := fun z ↦ locPderiv R b i₂ (φ z))
    (fun _ _ ↦ by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun _ _ ↦ by rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; rfl)
    hbase) x

private noncomputable def weylRenameAlgHom {R σ₁ σ₂ : Type*} [CommSemiring R] (f : σ₁ → σ₂)
    (hf : Function.Injective f) : WeylAlgebra R σ₁ →ₐ[R] WeylAlgebra R σ₂ :=
  lift R ⟨(fun i ↦ X R (f i), fun i ↦ D R (f i)),
    ⟨fun i j ↦ X_mul_X (f i) (f j), fun i j ↦ D_mul_D (f i) (f j),
     fun _ _ hij ↦ D_mul_X_of_ne (hf.ne hij), fun i ↦ D_mul_X_self (f i)⟩⟩

@[simp] private lemma weylRenameAlgHom_X {R σ₁ σ₂ : Type*} [CommSemiring R] (f : σ₁ → σ₂)
    (hf : Function.Injective f) (i : σ₁) : weylRenameAlgHom f hf (X R i) = X R (f i) := lift_X _ i

@[simp] private lemma weylRenameAlgHom_D {R σ₁ σ₂ : Type*} [CommSemiring R] (f : σ₁ → σ₂)
    (hf : Function.Injective f) (i : σ₁) : weylRenameAlgHom f hf (D R i) = D R (f i) := lift_D _ i

@[simp] private lemma weylRenameAlgHom_id {R σ : Type*} [CommSemiring R]
    (w : WeylAlgebra R σ) : weylRenameAlgHom id Function.injective_id w = w := by
  induction w using induction_on with
  | halg r => exact AlgHom.commutes _ r | hX _ => simp | hD _ => simp
  | hadd _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂] | hmul _ _ ih₁ ih₂ => rw [map_mul, ih₁, ih₂]

private lemma biTwistedToTwisted_weylSMul {R σ₁ σ₂ : Type*} [CommRing R]
    {ι : σ₁ → σ₂} (hι : Function.Injective ι) {s₁ s₂ : R}
    {f : MvPolynomial σ₁ R} {f' g' : MvPolynomial σ₂ R}
    (φ : Localization.Away (f' * g') →ₐ[R] Localization.Away f)
    (hX : ∀ i : σ₁,
      φ (algebraMap (MvPolynomial σ₂ R) (Localization.Away (f' * g')) (MvPolynomial.X (ι i))) =
        algebraMap (MvPolynomial σ₁ R) (Localization.Away f) (MvPolynomial.X i))
    (hder : ∀ i x, φ (locPderiv R (f' * g') (ι i) x) = locPderiv R f i (φ x))
    (hlog1 : ∀ i, φ (biLogDeriv₁ R f' g' (ι i)) = logDeriv R σ₁ f i)
    (hlog2 : ∀ i, biLogDeriv₂ R f' g' (ι i) = 0)
    (A : WeylAlgebra R σ₁) (u : BiTwistedLoc R σ₂ s₁ s₂ f' g') :
    (⟨φ (weylRenameAlgHom ι hι A • u).val⟩ : TwistedLoc R σ₁ s₁ f) = A • ⟨φ u.val⟩ := by
  induction A using induction_on generalizing u with
  | halg r => ext; rw [AlgHom.commutes, ← weyl_scalar_smul_biTwistedLoc, ← weyl_scalar_smul_eq,
      BiTwistedLoc.val_smul, TwistedLoc.val_smul, map_smul]
  | hX i =>
    ext; rw [weylRenameAlgHom_X, val_X_smul_biTwistedLoc, val_X_smul_twistedLoc, map_mul, hX]
  | hD i => ext; rw [weylRenameAlgHom_D, val_D_smul_biTwistedLoc, val_D_smul_twistedLoc, hlog2 i,
      mul_zero, smul_zero, add_zero, map_add, hder, map_smul, map_mul, hlog1 i, mul_comm (φ u.val)]
  | hadd _ _ ih₁ ih₂ => ext; rw [map_add, add_smul, BiTwistedLoc.val_add, map_add, add_smul,
      TwistedLoc.val_add, ← TwistedLoc.ext_iff.mp (ih₁ u), ← TwistedLoc.ext_iff.mp (ih₂ u)]
  | hmul _ _ ih₁ ih₂ => rw [map_mul, mul_smul, mul_smul, ih₁, ih₂]

private lemma twistedToBiTwisted_left_weylSMul {R σ₁ σ₂ : Type*} [CommRing R]
    {ι : σ₁ → σ₂} (hι : Function.Injective ι) {s₁ s₂ : R}
    {f : MvPolynomial σ₁ R} {f' g' : MvPolynomial σ₂ R}
    (ψ : Localization.Away f →ₐ[R] Localization.Away (f' * g'))
    (hX : ∀ i : σ₁,
      ψ (algebraMap (MvPolynomial σ₁ R) (Localization.Away f) (MvPolynomial.X i)) =
        algebraMap (MvPolynomial σ₂ R) (Localization.Away (f' * g')) (MvPolynomial.X (ι i)))
    (hder : ∀ i x, ψ (locPderiv R f i x) = locPderiv R (f' * g') (ι i) (ψ x))
    (hlog1 : ∀ i, ψ (logDeriv R σ₁ f i) = biLogDeriv₁ R f' g' (ι i))
    (hlog2 : ∀ i, biLogDeriv₂ R f' g' (ι i) = 0)
    (A : WeylAlgebra R σ₁) (u : TwistedLoc R σ₁ s₁ f) :
    (⟨ψ (A • u).val⟩ : BiTwistedLoc R σ₂ s₁ s₂ f' g') =
      weylRenameAlgHom ι hι A • ⟨ψ u.val⟩ := by
  induction A using induction_on generalizing u with
  | halg r => ext; rw [AlgHom.commutes, ← weyl_scalar_smul_eq, ← weyl_scalar_smul_biTwistedLoc,
      TwistedLoc.val_smul, BiTwistedLoc.val_smul, map_smul]
  | hX i =>
    ext; rw [weylRenameAlgHom_X, val_X_smul_twistedLoc, val_X_smul_biTwistedLoc, map_mul, hX]
  | hD i => ext; rw [weylRenameAlgHom_D, val_D_smul_twistedLoc, val_D_smul_biTwistedLoc, hlog2 i,
      mul_zero, smul_zero, add_zero, map_add, hder, map_smul, map_mul, hlog1 i, mul_comm (ψ u.val)]
  | hadd _ _ ih₁ ih₂ => ext; rw [map_add, add_smul, TwistedLoc.val_add, map_add, add_smul,
      BiTwistedLoc.val_add, ← BiTwistedLoc.ext_iff.mp (ih₁ u), ← BiTwistedLoc.ext_iff.mp (ih₂ u)]
  | hmul _ _ ih₁ ih₂ => rw [map_mul, mul_smul, mul_smul, ih₁, ih₂]

private lemma twistedToBiTwisted_right_weylSMul {R σ₁ σ₂ : Type*} [CommRing R]
    {ι : σ₁ → σ₂} (hι : Function.Injective ι) {s₁ s₂ : R}
    {g : MvPolynomial σ₁ R} {f' g' : MvPolynomial σ₂ R}
    (ψ : Localization.Away g →ₐ[R] Localization.Away (f' * g'))
    (hX : ∀ i : σ₁,
      ψ (algebraMap (MvPolynomial σ₁ R) (Localization.Away g) (MvPolynomial.X i)) =
        algebraMap (MvPolynomial σ₂ R) (Localization.Away (f' * g')) (MvPolynomial.X (ι i)))
    (hder : ∀ i x, ψ (locPderiv R g i x) = locPderiv R (f' * g') (ι i) (ψ x))
    (hkill : ∀ i x, s₁ • (x * biLogDeriv₁ R f' g' (ι i)) = 0)
    (hlog2 : ∀ i, ψ (logDeriv R σ₁ g i) = biLogDeriv₂ R f' g' (ι i))
    (B : WeylAlgebra R σ₁) (u : TwistedLoc R σ₁ s₂ g) :
    (⟨ψ (B • u).val⟩ : BiTwistedLoc R σ₂ s₁ s₂ f' g') =
      weylRenameAlgHom ι hι B • ⟨ψ u.val⟩ := by
  induction B using induction_on generalizing u with
  | halg r => ext; rw [AlgHom.commutes, ← weyl_scalar_smul_eq, ← weyl_scalar_smul_biTwistedLoc,
      TwistedLoc.val_smul, BiTwistedLoc.val_smul, map_smul]
  | hX i =>
    ext; rw [weylRenameAlgHom_X, val_X_smul_twistedLoc, val_X_smul_biTwistedLoc, map_mul, hX]
  | hD i => ext; rw [weylRenameAlgHom_D, val_D_smul_twistedLoc, val_D_smul_biTwistedLoc, hkill i,
      add_zero, map_add, hder, map_smul, map_mul, hlog2 i, mul_comm (ψ u.val)]
  | hadd _ _ ih₁ ih₂ => ext; rw [map_add, add_smul, TwistedLoc.val_add, map_add, add_smul,
      BiTwistedLoc.val_add, ← BiTwistedLoc.ext_iff.mp (ih₁ u), ← BiTwistedLoc.ext_iff.mp (ih₂ u)]
  | hmul _ _ ih₁ ih₂ => rw [map_mul, mul_smul, mul_smul, ih₁, ih₂]

private lemma ofMvPolynomialX_map_mem_parametricSubalgebra {K σ : Type*} [Field K]
    (p : MvPolynomial σ K) :
    ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) p) ∈
      parametricSubalgebra K σ :=
  (mem_parametricSubalgebra_iff K σ).mpr
    ⟨ofMvPolynomialX K[X] σ (MvPolynomial.map Polynomial.C p), by
      rw [polyToRatFuncWeylAlgHom_def, ← AlgHom.coe_toRingHom, coe_mapScalarsAlgHom,
        mapScalars_ofMvPolynomialX, MvPolynomial.map_map, RatFunc.algebraMap_comp_C,
        RatFunc.algebraMap_eq_C]⟩

private lemma map_ratFunc_comp_C_mero {K σ : Type*} [Field K] (p : MvPolynomial σ K) :
    MvPolynomial.map (algebraMap K[X] (RatFunc K)) (MvPolynomial.map Polynomial.C p) =
      MvPolynomial.map (algebraMap K (RatFunc K)) p := by
  rw [MvPolynomial.map_map, RatFunc.algebraMap_comp_C, RatFunc.algebraMap_eq_C]

private lemma algebraMap_neg_add_C_mero {K : Type*} [Field K] (α : K) :
    algebraMap K[X] (RatFunc K) (-(Polynomial.X + Polynomial.C α)) =
      -(RatFunc.X + algebraMap K (RatFunc K) α) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]

private lemma biTwisted_congr_mapScalars_algebraMap {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {s₁ s₂ : R} {s₁' s₂' : S} {f g : MvPolynomial σ R} {f' g' : MvPolynomial σ S}
    (hs₁ : φ s₁ = s₁') (hs₂ : φ s₂ = s₂') (hf : MvPolynomial.map φ f = f')
    (hg : MvPolynomial.map φ g = g') (p : MvPolynomial σ R) :
    BiTwistedLoc.congr hs₁ hs₂ hf hg (BiTwistedLoc.mapScalars φ ⟨algebraMap _ _ p⟩) =
      ⟨algebraMap _ _ (MvPolynomial.map φ p)⟩ := by
  subst hs₁; subst hs₂; subst hf; subst hg; ext; simp [BiTwistedLoc.congr_rfl]

private noncomputable def polyBiTwistedToParametric {K σ : Type*} [Field K] (α : K)
    (f g : MvPolynomial σ K) :
    BiTwistedLoc K[X] σ Polynomial.X (-(Polynomial.X + Polynomial.C α))
        (MvPolynomial.map Polynomial.C f) (MvPolynomial.map Polynomial.C g) →+
      ParametricMeromorphicModule K σ α f g :=
  (BiTwistedLoc.congr RatFunc.algebraMap_X (algebraMap_neg_add_C_mero α)
    (map_ratFunc_comp_C_mero f) (map_ratFunc_comp_C_mero g)).toAddMonoidHom.comp
    (BiTwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)))

private lemma polyBiTwistedToParametric_injective {K σ : Type*} [Field K] (α : K)
    (f g : MvPolynomial σ K) : Function.Injective (polyBiTwistedToParametric α f g) :=
  (BiTwistedLoc.congr _ _ _ _).injective.comp
    (BiTwistedLoc.mapScalars_injective (IsFractionRing.injective K[X] (RatFunc K)))

private lemma polyBiTwistedToParametric_weylSMul {K σ : Type*} [Field K] (α : K)
    (f g : MvPolynomial σ K) (P : WeylAlgebra K[X] σ) (u) :
    polyBiTwistedToParametric α f g (P • u) =
      polyToRatFuncWeylAlgHom K σ P • polyBiTwistedToParametric α f g u := by
  change BiTwistedLoc.congr _ _ _ _ (BiTwistedLoc.mapScalars _ (P • u)) = _
  rw [BiTwistedLoc.mapScalars_weylSMul, (BiTwistedLoc.congr _ _ _ _).map_smul,
    polyToRatFuncWeylAlgHom_def, ← coe_mapScalarsAlgHom]; rfl

private lemma polyBiTwistedToParametric_scalarSMul {K σ : Type*} [Field K] (α : K)
    (f g : MvPolynomial σ K) (c : K[X]) (u) :
    polyBiTwistedToParametric α f g (c • u) =
      algebraMap K[X] (RatFunc K) c • polyBiTwistedToParametric α f g u := by
  rw [weyl_scalar_smul_biTwistedLoc c, polyBiTwistedToParametric_weylSMul, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ),
    ← weyl_scalar_smul_biTwistedLoc]

private lemma polyBiTwistedToParametric_algebraMap {K σ : Type*} [Field K] (α : K)
    (f g : MvPolynomial σ K) (p : MvPolynomial σ K) :
    polyBiTwistedToParametric α f g ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C p)⟩ =
      ⟨algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) p)⟩ := by
  change BiTwistedLoc.congr _ _ _ _ (BiTwistedLoc.mapScalars _ _) = _
  rw [biTwisted_congr_mapScalars_algebraMap, map_ratFunc_comp_C_mero]

end SharedHelpers

section UnitAndUnivariateProperties

private lemma isUnit_mvPoly_eq_C {K σ : Type*} [Field K] {g : MvPolynomial σ K} (hg : IsUnit g) :
    ∃ c : K, IsUnit c ∧ g = MvPolynomial.C c :=
  MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hg

private lemma biTwistedUnitRightEquiv_isUnit {K σ : Type*} [Field K] (f : MvPolynomial σ K)
    {c : K} (hc0 : IsUnit c) :
    IsUnit ((Algebra.ofId (MvPolynomial σ (RatFunc K))
        (Localization.Away (MvPolynomial.map (algebraMap K (RatFunc K)) f)))
      (MvPolynomial.map (algebraMap K (RatFunc K)) f *
        MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.C c))) := by
  rw [Algebra.ofId_apply, map_mul, MvPolynomial.map_C]
  exact (IsLocalization.Away.algebraMap_isUnit _).mul
    (((hc0.map (algebraMap K (RatFunc K))).map MvPolynomial.C).map _)

private noncomputable def biTwistedUnitRightLoc {K σ : Type*} [Field K]
    (f : MvPolynomial σ K) {c : K} (hc0 : IsUnit c) :
    Localization.Away (MvPolynomial.map (algebraMap K (RatFunc K)) f *
        MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.C c)) →ₐ[
          MvPolynomial σ (RatFunc K)]
      Localization.Away (MvPolynomial.map (algebraMap K (RatFunc K)) f) :=
  IsLocalization.Away.liftAlgHom _ (biTwistedUnitRightEquiv_isUnit f hc0)

private noncomputable def biTwistedUnitRightEquiv {K σ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ K) {c : K} (hc0 : IsUnit c) :
    ParametricMeromorphicModule K σ α f (MvPolynomial.C c) ≃ₗ[WeylAlgebra (RatFunc K) σ]
      ParametricFsModule K σ f := by
  let fR := MvPolynomial.map (algebraMap K (RatFunc K)) f
  let gR : MvPolynomial σ (RatFunc K) :=
    MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.C c)
  let φ := biTwistedUnitRightLoc f hc0
  let ψ : Localization.Away fR →ₐ[MvPolynomial σ (RatFunc K)] Localization.Away (fR * gR) :=
    IsLocalization.Away.liftAlgHom fR (f := Algebra.ofId _ _) (isUnit_away_mul_left fR gR)
  have hleft : ∀ x, ψ (φ x) = x := fun x ↦ AlgHom.congr_fun
    (show ψ.comp φ = AlgHom.id (MvPolynomial σ (RatFunc K)) _ from
      IsLocalization.algHom_ext (Submonoid.powers (fR * gR)) <| AlgHom.ext fun p ↦ by
        change ψ (φ (algebraMap _ _ p)) = algebraMap _ _ p; rw [φ.commutes, ψ.commutes]) x
  have hright : ∀ y, φ (ψ y) = y := fun y ↦ AlgHom.congr_fun
    (show φ.comp ψ = AlgHom.id (MvPolynomial σ (RatFunc K)) _ from
      IsLocalization.algHom_ext (Submonoid.powers fR) <| AlgHom.ext fun p ↦ by
        change φ (ψ (algebraMap _ _ p)) = algebraMap _ _ p; rw [ψ.commutes, φ.commutes]) y
  have hder : ∀ i x, φ (locPderiv (RatFunc K) (fR * gR) i x) =
      locPderiv (RatFunc K) fR i (φ x) := fun i ↦
    away_locPderiv_comm φ.toRingHom i i fun p ↦ by
      change φ (locPderiv (RatFunc K) (fR * gR) i (algebraMap _ _ p)) =
        locPderiv (RatFunc K) fR i (φ (algebraMap _ _ p))
      rw [locPderiv_algebraMap, φ.commutes, φ.commutes, locPderiv_algebraMap]
  have hlog1 : ∀ i, φ (biLogDeriv₁ (RatFunc K) fR gR i) = logDeriv (RatFunc K) σ fR i :=
    fun i ↦ by
      let sf : Submonoid.powers fR := ⟨fR, Submonoid.mem_powers fR⟩
      apply (IsLocalization.map_units (Localization.Away fR) sf).mul_right_inj.mp
      change algebraMap _ _ fR * φ (biLogDeriv₁ (RatFunc K) fR gR i) = _
      rw [← φ.commutes fR, ← map_mul, algebraMap_f_mul_biLogDeriv₁, φ.commutes, φ.commutes,
        logDeriv_def, IsLocalization.mk'_spec' _ _ sf]
  have hlog2 : ∀ i, biLogDeriv₂ (RatFunc K) fR gR i = 0 := fun i ↦ by
    rw [biLogDeriv₂_def, show MvPolynomial.pderiv i gR = 0 by simp [gR], mul_zero,
      IsLocalization.mk'_zero]
  refine
    { toFun := fun u ↦ ⟨biTwistedUnitRightLoc f hc0 u.val⟩, invFun := fun v ↦ ⟨ψ v.val⟩
      left_inv := fun u ↦ BiTwistedLoc.ext (hleft u.val)
      right_inv := fun v ↦ TwistedLoc.ext (hright v.val)
      map_add' := fun _ _ ↦ TwistedLoc.ext (map_add φ _ _)
      map_smul' := fun w u ↦ ?_ }
  have hsm := biTwistedToTwisted_weylSMul Function.injective_id
    (φ.restrictScalars (RatFunc K)) (fun i ↦ φ.commutes (MvPolynomial.X i)) hder hlog1 hlog2 w u
  rwa [weylRenameAlgHom_id] at hsm

private lemma biTwistedUnitRightEquiv_apply {K σ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ K) {c : K} (hc0 : IsUnit c)
    (u : ParametricMeromorphicModule K σ α f (MvPolynomial.C c)) :
    (biTwistedUnitRightEquiv α f hc0 u).val = biTwistedUnitRightLoc f hc0 u.val := rfl

private lemma biTwistedUnitRightEquiv_meroGen {K σ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ K) {c : K} (hc0 : IsUnit c) :
    biTwistedUnitRightEquiv α f hc0 (meroGen K σ α f (MvPolynomial.C c)) = fsGen K σ f := by
  ext; rw [biTwistedUnitRightEquiv_apply, val_meroGen, map_one, val_fsGen]

private lemma biTwistedUnitRightEquiv_meroFGen {K σ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ K) {c : K} (hc0 : IsUnit c) :
    biTwistedUnitRightEquiv α f hc0 (meroFGen K σ α f (MvPolynomial.C c)) = fsShiftGen K σ f := by
  ext; rw [biTwistedUnitRightEquiv_apply, val_meroFGen, val_fsShiftGen]
  exact IsLocalization.Away.lift_eq _ (biTwistedUnitRightEquiv_isUnit f hc0) _

/-- **Right-unit reduction**: when `IsUnit g`,
`meromorphicBSIdeal K σ α f g = bernsteinSatoIdeal K σ f`. -/
theorem meromorphicBSIdeal_of_isUnit_right {K σ : Type*} [Field K] (α : K)
    {f g : MvPolynomial σ K} (hg : IsUnit g) :
    meromorphicBSIdeal K σ α f g = bernsteinSatoIdeal K σ f := by
  obtain ⟨c, hc0, rfl⟩ := isUnit_mvPoly_eq_C hg
  let E := biTwistedUnitRightEquiv α f hc0
  have hE0 := biTwistedUnitRightEquiv_meroGen α f hc0
  have hEF := biTwistedUnitRightEquiv_meroFGen α f hc0
  ext b; rw [mem_meromorphicBSIdeal_iff, mem_bernsteinSatoIdeal_iff]
  refine ⟨fun ⟨P, hP, hEq⟩ ↦ ⟨P, hP, ?_⟩, fun ⟨P, hP, hEq⟩ ↦ ⟨P, hP, E.injective ?_⟩⟩
  · have h1 := congrArg E hEq
    rwa [E.map_smul, hEF, weyl_scalar_smul_biTwistedLoc, E.map_smul, hE0,
      ← weyl_scalar_smul_eq] at h1
  · rwa [E.map_smul, hEF, weyl_scalar_smul_biTwistedLoc, E.map_smul, hE0, ← weyl_scalar_smul_eq]

/-- When `IsUnit g`, `meromorphicBSPolynomial K σ α f g = bernsteinSatoPolynomial K σ f`. -/
theorem meromorphicBSPolynomial_of_isUnit_right {K σ : Type*} [Field K] (α : K)
    {f g : MvPolynomial σ K} (hg : IsUnit g) :
    meromorphicBSPolynomial K σ α f g = bernsteinSatoPolynomial K σ f := by
  rw [meromorphicBSPolynomial_def, bernsteinSatoPolynomial_def,
    meromorphicBSIdeal_of_isUnit_right α hg]

/-- **Right-unit reduction for the ratio ideal**: when `IsUnit g`,
`meromorphicRatioBSIdeal K σ α f g = bernsteinSatoIdeal K σ f`. -/
theorem meromorphicRatioBSIdeal_of_isUnit_right {K σ : Type*} [Field K] (α : K)
    {f g : MvPolynomial σ K} (hg : IsUnit g) :
    meromorphicRatioBSIdeal K σ α f g = bernsteinSatoIdeal K σ f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc, rfl⟩ := isUnit_mvPoly_eq_C hg
    rintro b hb; rcases (mem_meromorphicRatioBSIdeal_iff).mp hb with ⟨P, hP, hEq⟩
    let cInvOp : WeylAlgebra (RatFunc K) σ := algebraMap K (WeylAlgebra (RatFunc K) σ) c⁻¹
    have hcInv_mem : cInvOp ∈ parametricSubalgebra K σ :=
      (mem_parametricSubalgebra_iff K σ).mpr
        ⟨algebraMap K (WeylAlgebra K[X] σ) c⁻¹, by simp [cInvOp]⟩
    have hF_eq : cInvOp • meroFGen K σ α f (MvPolynomial.C c) =
        meroRatioGen K σ α f (MvPolynomial.C c) := by
      have hg_smul := ofMvPolynomialX_map_g_smul_meroRatioGen K σ α f (MvPolynomial.C c)
      ext; dsimp only [cInvOp]
      rw [IsScalarTower.algebraMap_apply K (RatFunc K) (WeylAlgebra (RatFunc K) σ),
        ← weyl_scalar_smul_biTwistedLoc, BiTwistedLoc.val_smul,
        ← congrArg BiTwistedLoc.val hg_smul, val_ofMvPolynomialX_smul_biTwistedLoc,
        show algebraMap (MvPolynomial σ (RatFunc K)) (Localization.Away _)
          (MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.C c)) =
          algebraMap (RatFunc K) (Localization.Away _) (algebraMap K (RatFunc K) c) from by
            rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
              ← IsScalarTower.algebraMap_apply (RatFunc K) (MvPolynomial σ (RatFunc K)) _],
        ← Algebra.smul_def, smul_smul, ← map_mul (algebraMap K (RatFunc K)) c⁻¹ c,
        inv_mul_cancel₀ hc.ne_zero, map_one, one_smul]
    rw [← meromorphicBSIdeal_of_isUnit_right α hg]
    exact mem_meromorphicBSIdeal_iff.mpr
      ⟨P * cInvOp, mul_mem hP hcInv_mem, by rw [mul_smul, hF_eq, hEq]⟩
  · rw [← meromorphicBSIdeal_of_isUnit_right α hg]
    exact meromorphicBSIdeal_le_meromorphicRatioBSIdeal K σ α f g

/-- When `IsUnit g`, `meromorphicRatioBSPolynomial K σ α f g = bernsteinSatoPolynomial K σ f`. -/
theorem meromorphicRatioBSPolynomial_of_isUnit_right {K σ : Type*} [Field K] (α : K)
    {f g : MvPolynomial σ K} (hg : IsUnit g) :
    meromorphicRatioBSPolynomial K σ α f g = bernsteinSatoPolynomial K σ f := by
  rw [meromorphicRatioBSPolynomial_def, bernsteinSatoPolynomial_def,
    meromorphicRatioBSIdeal_of_isUnit_right α hg]

/-- **Left-unit reduction**: when `IsUnit f`, `meromorphicBSIdeal K σ α f g = ⊤`. -/
theorem meromorphicBSIdeal_of_isUnit_left {K σ : Type*} [Field K] (α : K)
    {f g : MvPolynomial σ K} (hf : IsUnit f) :
    meromorphicBSIdeal K σ α f g = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_meromorphicBSIdeal_iff]; rcases hf with ⟨u, rfl⟩
  refine ⟨ofMvPolynomialX (RatFunc K) σ
      (MvPolynomial.map (algebraMap K (RatFunc K)) ((u⁻¹ : (MvPolynomial σ K)ˣ) : _)),
    ofMvPolynomialX_map_mem_parametricSubalgebra _, ?_⟩
  ext
  rw [val_ofMvPolynomialX_smul_biTwistedLoc, val_meroFGen, BiTwistedLoc.val_smul, map_one,
    one_smul, val_meroGen, ← map_mul (algebraMap _ _),
    show MvPolynomial.map (algebraMap K (RatFunc K)) (u⁻¹ : (MvPolynomial σ K)ˣ) *
        MvPolynomial.map (algebraMap K (RatFunc K)) (u : MvPolynomial σ K) = 1 by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one],
    map_one]

/-- When `IsUnit f`, `meromorphicBSPolynomial K σ α f g = 1`. -/
theorem meromorphicBSPolynomial_of_isUnit_left {K σ : Type*} [Field K] (α : K)
    {f g : MvPolynomial σ K} (hf : IsUnit f) : meromorphicBSPolynomial K σ α f g = 1 :=
  (eq_meromorphicBSPolynomial_of_monic_of_span Polynomial.monic_one
    (Ideal.span_singleton_one.trans (meromorphicBSIdeal_of_isUnit_left α hf).symm)).symm

/-- When `f = 1`, `meromorphicBSIdeal K σ α 1 g = ⊤`. -/
theorem meromorphicBSIdeal_one_left (K σ : Type*) [Field K] (α : K) (g : MvPolynomial σ K) :
    meromorphicBSIdeal K σ α 1 g = ⊤ := meromorphicBSIdeal_of_isUnit_left α isUnit_one

/-- When `f = 1`, `meromorphicBSPolynomial K σ α 1 g = 1`. -/
theorem meromorphicBSPolynomial_one_left (K σ : Type*) [Field K] (α : K) (g : MvPolynomial σ K) :
    meromorphicBSPolynomial K σ α 1 g = 1 := meromorphicBSPolynomial_of_isUnit_left α isUnit_one

private lemma isCoprime_of_isRelPrime_subsingleton {K σ : Type*} [Field K] [Subsingleton σ]
    {f g : MvPolynomial σ K} (hrel : IsRelPrime f g) : IsCoprime f g := by
  by_cases hne : Nonempty σ
  · have _ : Unique σ := uniqueOfSubsingleton hne.some
    let e := MvPolynomial.uniqueAlgEquiv K σ
    have hrel' : IsRelPrime (e f) (e g) := fun z hz1 hz2 ↦ by
      have hz1' : e.symm z ∣ f := by simpa using map_dvd (e.symm : K[X] →+* MvPolynomial σ K) hz1
      have hz2' : e.symm z ∣ g := by simpa using map_dvd (e.symm : K[X] →+* MvPolynomial σ K) hz2
      simpa using (hrel hz1' hz2').map (e : MvPolynomial σ K →+* K[X])
    have hnz : ¬ (e f = 0 ∧ e g = 0) := fun ⟨hf0, hg0⟩ ↦
      not_isUnit_zero (hrel' (by rw [hf0]) (by rw [hg0]))
    have hcop'' := (EuclideanDomain.isCoprime_of_dvd hnz fun z hz _ hz1 hz2 ↦
      hz (hrel' hz1 hz2)).map (e.symm : K[X] →+* MvPolynomial σ K)
    rwa [RingHom.coe_coe, e.symm_apply_apply, e.symm_apply_apply] at hcop''
  · rw [not_nonempty_iff] at hne; let e := MvPolynomial.isEmptyAlgEquiv K σ
    have hcop' : IsCoprime (e f) (e g) := by
      by_cases hf0 : e f = 0
      · have hg0 : e g ≠ 0 := fun hg0 ↦ not_isUnit_zero <| hrel
          (by rw [← e.symm_apply_apply f, hf0, map_zero])
          (by rw [← e.symm_apply_apply g, hg0, map_zero])
        rw [hf0]; exact isCoprime_zero_left.mpr (IsUnit.mk0 _ hg0)
      · rcases IsUnit.mk0 (e f) hf0 with ⟨u, hu⟩
        exact ⟨(u⁻¹ : Kˣ), 0, by rw [← hu]; simp⟩
    have hcop'' := hcop'.map (e.symm : K →+* MvPolynomial σ K)
    rwa [RingHom.coe_coe, e.symm_apply_apply, e.symm_apply_apply] at hcop''

/-- **Univariate existence**: for `[Subsingleton σ]`, `IsRelPrime f g` implies
`meromorphicBSIdeal K σ α f g ≠ ⊥` in characteristic zero. -/
theorem meromorphicBSIdeal_ne_bot_of_isRelPrime {K σ : Type*} [Field K] [CharZero K]
    [Subsingleton σ] (α : K) {f g : MvPolynomial σ K} (hrel : IsRelPrime f g) :
    meromorphicBSIdeal K σ α f g ≠ ⊥ :=
  meromorphicBSIdeal_ne_bot_of_isCoprime α (isCoprime_of_isRelPrime_subsingleton hrel)

/-- **Univariate existence for the ratio ideal**: for `[Subsingleton σ]`, `IsRelPrime f g` implies
`meromorphicRatioBSIdeal K σ α f g ≠ ⊥` in characteristic zero. -/
theorem meromorphicRatioBSIdeal_ne_bot_of_isRelPrime {K σ : Type*} [Field K] [CharZero K]
    [Subsingleton σ] (α : K) {f g : MvPolynomial σ K} (hrel : IsRelPrime f g) :
    meromorphicRatioBSIdeal K σ α f g ≠ ⊥ :=
  meromorphicRatioBSIdeal_ne_bot_of_isCoprime α (isCoprime_of_isRelPrime_subsingleton hrel)

end UnitAndUnivariateProperties

section SpecializationNegOne

private noncomputable abbrev evalNegOneAlgHomMero (K : Type*) [Field K] : K[X] →ₐ[K] K :=
  Polynomial.aeval (-1 : K)

private lemma map_evalNegOne_comp_C_mero {K σ : Type*} [Field K] (p : MvPolynomial σ K) :
    MvPolynomial.map (evalNegOneAlgHomMero K).toRingHom (MvPolynomial.map Polynomial.C p) = p := by
  rw [MvPolynomial.map_map, show (evalNegOneAlgHomMero K).toRingHom.comp Polynomial.C =
    RingHom.id K from RingHom.ext fun r ↦ (evalNegOneAlgHomMero K).commutes r, MvPolynomial.map_id]

private lemma evalNegOne_X_mero (K : Type*) [Field K] :
    (evalNegOneAlgHomMero K).toRingHom Polynomial.X = (0 : K) - ((1 : ℕ) : K) := by
  change evalNegOneAlgHomMero K Polynomial.X = _; simp [evalNegOneAlgHomMero]

private lemma evalNegOne_s₂_mero {K : Type*} [Field K] (α : K) :
    (evalNegOneAlgHomMero K).toRingHom (-(Polynomial.X + Polynomial.C α)) = 1 - α := by
  simp [evalNegOneAlgHomMero]; ring

private noncomputable def twistedToBiTwistedZeroLeft {K σ : Type*} [Field K] (s₂ : K)
    (f g : MvPolynomial σ K) :
    TwistedLoc K σ s₂ g →ₗ[WeylAlgebra K σ] BiTwistedLoc K σ (0 : K) s₂ f g := by
  let ψ : Localization.Away g →ₐ[MvPolynomial σ K] Localization.Away (f * g) :=
    IsLocalization.Away.liftAlgHom g (f := Algebra.ofId _ _) (isUnit_away_mul_right f g)
  have hder : ∀ i x, ψ (locPderiv K g i x) = locPderiv K (f * g) i (ψ x) := fun i ↦
    away_locPderiv_comm ψ.toRingHom i i fun p ↦ by
      change ψ (locPderiv K g i (algebraMap _ _ p)) = locPderiv K (f * g) i (ψ (algebraMap _ _ p))
      rw [locPderiv_algebraMap, ψ.commutes, ψ.commutes, locPderiv_algebraMap]
  have hlog : ∀ i, ψ (logDeriv K σ g i) = biLogDeriv₂ K f g i := fun i ↦ by
    apply (isUnit_away_mul_right f g).mul_right_inj.mp
    rw [← ψ.commutes g, ← map_mul, logDeriv_def, IsLocalization.mk'_spec' _ _
      (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g), ψ.commutes, ψ.commutes,
      algebraMap_g_mul_biLogDeriv₂]
  refine
    { toFun := fun u ↦ ⟨ψ u.val⟩, map_add' := fun _ _ ↦ BiTwistedLoc.ext (map_add ψ _ _)
      map_smul' := fun w u ↦ ?_ }
  rw [RingHom.id_apply]
  have hsm := twistedToBiTwisted_right_weylSMul Function.injective_id (ψ.restrictScalars K)
    (fun i ↦ ψ.commutes (MvPolynomial.X i)) hder (fun _ _ ↦ zero_smul _ _) hlog w u
  rwa [weylRenameAlgHom_id] at hsm

/-- Specialization at `s = -1`: if `f ≠ 0`, `g ≠ 0`, and `b ∈ meromorphicBSIdeal K σ α f g`, then
there exist `k : ℕ` and `u : MvPolynomial σ K` with `f * u = b.eval (-1) • g ^ k`. -/
theorem exists_mul_eq_eval_neg_one_smul_pow_of_mem_meromorphicBSIdeal {K σ : Type*} [Field K]
    {α : K} {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0) {b : K[X]}
    (hb : b ∈ meromorphicBSIdeal K σ α f g) :
    ∃ (k : ℕ) (u : MvPolynomial σ K), f * u = b.eval (-1 : K) • g ^ k := by
  rcases (mem_meromorphicBSIdeal_iff).mp hb with ⟨_, hmem, hEq⟩
  rcases (mem_parametricSubalgebra_iff K σ).mp hmem with ⟨P, rfl⟩
  let fP := MvPolynomial.map Polynomial.C f; let gP := MvPolynomial.map Polynomial.C g
  have hpoly : P • (⟨algebraMap _ _ fP⟩ :
      BiTwistedLoc K[X] σ Polynomial.X (-(Polynomial.X + Polynomial.C α)) fP gP) =
      b • ⟨1⟩ := polyBiTwistedToParametric_injective α f g <| by
    have h1 : (⟨1⟩ : BiTwistedLoc K[X] σ Polynomial.X (-(Polynomial.X + Polynomial.C α)) fP gP) =
        ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C (1 : MvPolynomial σ K))⟩ := by ext; simp
    rw [polyBiTwistedToParametric_weylSMul, polyBiTwistedToParametric_algebraMap, ← meroFGen_def,
      hEq, polyBiTwistedToParametric_scalarSMul, h1, polyBiTwistedToParametric_algebraMap,
      map_one, map_one, ← meroGen_def]
  let φ_ev := (BiTwistedLoc.congr (evalNegOne_X_mero K) (evalNegOne_s₂_mero α)
    (map_evalNegOne_comp_C_mero f) (map_evalNegOne_comp_C_mero g)).toAddMonoidHom.comp
    (BiTwistedLoc.mapScalars (evalNegOneAlgHomMero K).toRingHom)
  have hφ_smul : ∀ (Q : WeylAlgebra K[X] σ) (v : BiTwistedLoc K[X] σ Polynomial.X
      (-(Polynomial.X + Polynomial.C α)) fP gP),
      φ_ev (Q • v) = mapScalars (evalNegOneAlgHomMero K).toRingHom Q • φ_ev v := fun Q v ↦ by
    change BiTwistedLoc.congr _ _ _ _ (BiTwistedLoc.mapScalars _ (Q • v)) = _
    rw [BiTwistedLoc.mapScalars_weylSMul, (BiTwistedLoc.congr _ _ _ _).map_smul]; rfl
  have hφ_fP : φ_ev ⟨algebraMap _ _ fP⟩ = ⟨algebraMap _ _ f⟩ := by
    change BiTwistedLoc.congr _ _ _ _ (BiTwistedLoc.mapScalars _ _) = _
    rw [biTwisted_congr_mapScalars_algebraMap, map_evalNegOne_comp_C_mero]
  have hφ_1 : φ_ev ⟨1⟩ = ⟨1⟩ := by
    have h1 : (⟨1⟩ : BiTwistedLoc K[X] σ Polynomial.X (-(Polynomial.X + Polynomial.C α)) fP gP) =
        ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C (1 : MvPolynomial σ K))⟩ := by ext; simp
    change BiTwistedLoc.congr _ _ _ _ (BiTwistedLoc.mapScalars _ _) = _
    rw [h1, biTwisted_congr_mapScalars_algebraMap, map_one, map_one, map_one]
  let P₀ : WeylAlgebra K σ := mapScalars (evalNegOneAlgHomMero K).toRingHom P
  have hev : P₀ • (⟨algebraMap _ _ f⟩ :
      BiTwistedLoc K σ ((0 : K) - ((1 : ℕ) : K)) (1 - α) f g) = b.eval (-1 : K) • ⟨1⟩ := by
    have h1 := congrArg φ_ev hpoly
    rwa [hφ_smul, hφ_fP, weyl_scalar_smul_biTwistedLoc b, hφ_smul, mapScalars_algebraMap,
      ← weyl_scalar_smul_biTwistedLoc, hφ_1,
      show (evalNegOneAlgHomMero K).toRingHom b = b.eval (-1 : K) from
        Polynomial.aeval_def (-1 : K) b] at h1
  let E := BiTwistedLoc.shiftFLinearEquiv (0 : K) (1 - α) f g 1
  have hEf : E ⟨1⟩ = ⟨algebraMap _ _ f⟩ := by
    ext; rw [BiTwistedLoc.val_shiftFLinearEquiv_apply, pow_one, mul_one]
  have hpull : P₀ • (⟨1⟩ : BiTwistedLoc K σ (0 : K) (1 - α) f g) =
      b.eval (-1 : K) • E.symm ⟨1⟩ := E.injective <| by
    rw [E.map_smul, hEf, hev, weyl_scalar_smul_biTwistedLoc (b.eval (-1 : K)) (E.symm ⟨1⟩),
      E.map_smul, E.apply_symm_apply, ← weyl_scalar_smul_biTwistedLoc]
  let ι := twistedToBiTwistedZeroLeft (1 - α) f g
  have hι1 : ι ⟨1⟩ = ⟨1⟩ := by ext; dsimp only [ι, twistedToBiTwistedZeroLeft]; exact map_one _
  obtain ⟨⟨u, y⟩, huy⟩ := IsLocalization.mk'_surjective (Submonoid.powers g)
    (P₀ • (⟨1⟩ : TwistedLoc K σ (1 - α) g)).val
  rcases y with ⟨_, k, rfl⟩
  let sfg : Submonoid.powers (f * g) := ⟨(f * g) ^ 1, pow_mem (Submonoid.mem_powers _) 1⟩
  have hval := congrArg BiTwistedLoc.val hpull
  rw [← hι1, ← ι.map_smul, BiTwistedLoc.val_smul, BiTwistedLoc.val_shiftFLinearEquiv_symm_apply,
    pow_one, mul_one] at hval
  have hval_mul := congrArg (fun z ↦ algebraMap (MvPolynomial σ K) (Localization.Away (f * g))
    ((f * g) * g ^ k) * z) hval
  have hlhs : algebraMap (MvPolynomial σ K) (Localization.Away (f * g)) ((f * g) * g ^ k) *
      (ι (P₀ • ⟨1⟩)).val =
      algebraMap (MvPolynomial σ K) (Localization.Away (f * g)) (f * g * u) := by
    have hψu : algebraMap (MvPolynomial σ K) (Localization.Away (f * g)) (g ^ k) *
        (ι (P₀ • ⟨1⟩)).val = algebraMap _ (Localization.Away (f * g)) u := by
      let ψ : Localization.Away g →ₐ[MvPolynomial σ K] Localization.Away (f * g) :=
        IsLocalization.Away.liftAlgHom g (f := Algebra.ofId _ _) (isUnit_away_mul_right f g)
      have hm := congrArg ψ (congrArg
        (fun x ↦ algebraMap (MvPolynomial σ K) (Localization.Away g) (g ^ k) * x) huy.symm)
      rw [IsLocalization.mk'_spec' (Localization.Away g) u (⟨g ^ k, k, rfl⟩ : Submonoid.powers g)]
        at hm
      dsimp only [ι, twistedToBiTwistedZeroLeft] at hm ⊢
      rwa [map_mul, ψ.commutes, ψ.commutes] at hm
    rw [map_mul, mul_assoc, hψu, ← map_mul]
  have hrhs : algebraMap (MvPolynomial σ K) (Localization.Away (f * g)) ((f * g) * g ^ k) *
      (b.eval (-1 : K) • IsLocalization.mk' (Localization.Away (f * g)) g sfg) =
      algebraMap (MvPolynomial σ K) (Localization.Away (f * g))
        (b.eval (-1 : K) • g ^ (k + 1)) := by
    have hsp := IsLocalization.mk'_spec' (Localization.Away (f * g)) g sfg
    change algebraMap _ _ ((f * g) ^ 1) * _ = _ at hsp; rw [pow_one] at hsp
    rw [Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (Localization.Away (f * g)),
      mul_left_comm (algebraMap _ _ ((f * g) * g ^ k)),
      map_mul (algebraMap (MvPolynomial σ K) _) (f * g) (g ^ k),
      mul_right_comm (algebraMap _ _ (f * g)) (algebraMap _ _ (g ^ k))
        (IsLocalization.mk' (Localization.Away (f * g)) g sfg),
      hsp, ← map_mul, ← map_mul, mul_comm g (g ^ k), ← pow_succ]
  rw [hlhs, hrhs] at hval_mul
  have hinj := IsLocalization.injective (Localization.Away (f * g))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hf hg)))
  have hpoly_eq : f * u * g = (b.eval (-1 : K) • g ^ k) * g := by
    calc f * u * g = f * g * u := by ring
      _ = b.eval (-1 : K) • g ^ (k + 1) := hinj hval_mul
      _ = (b.eval (-1 : K) • g ^ k) * g := by rw [pow_succ, smul_mul_assoc]
  exact ⟨k, u, mul_right_cancel₀ hg hpoly_eq⟩

/-- **Vanishing at `s = -1`**: if `f ≠ 0`, `g ≠ 0`, and `f` divides no power `g ^ k`, then
`b.eval (-1) = 0` for every `b ∈ meromorphicBSIdeal K σ α f g`. -/
theorem eval_neg_one_eq_zero_of_mem_meromorphicBSIdeal {K σ : Type*} [Field K] {α : K}
    {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0) (hndvd : ∀ k : ℕ, ¬ f ∣ g ^ k)
    {b : K[X]} (hb : b ∈ meromorphicBSIdeal K σ α f g) : b.eval (-1 : K) = 0 := by
  by_contra hne
  obtain ⟨k, u, hu⟩ := exists_mul_eq_eval_neg_one_smul_pow_of_mem_meromorphicBSIdeal hf hg hb
  refine hndvd k ⟨(b.eval (-1 : K))⁻¹ • u, ?_⟩
  have h1 := congrArg (fun p : MvPolynomial σ K ↦ (b.eval (-1 : K))⁻¹ • p) hu.symm
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, ← mul_smul_comm] at h1

/-- Every `b ∈ meromorphicBSIdeal K σ α f g` is divisible by `Polynomial.X + 1` whenever `f ≠ 0`,
`g ≠ 0`, and `f` divides no power `g ^ k`. -/
theorem X_add_one_dvd_of_mem_meromorphicBSIdeal {K σ : Type*} [Field K] {α : K}
    {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0) (hndvd : ∀ k : ℕ, ¬ f ∣ g ^ k)
    {b : K[X]} (hb : b ∈ meromorphicBSIdeal K σ α f g) : Polynomial.X + 1 ∣ b := by
  have hroot : b.IsRoot (-1 : K) := eval_neg_one_eq_zero_of_mem_meromorphicBSIdeal hf hg hndvd hb
  simpa [sub_neg_eq_add] using Polynomial.dvd_iff_isRoot.mpr hroot

/-- `Polynomial.X + 1` divides `meromorphicBSPolynomial K σ α f g` whenever `f ≠ 0`, `g ≠ 0`, and
`f` divides no power `g ^ k`. -/
theorem X_add_one_dvd_meromorphicBSPolynomial {K σ : Type*} [Field K] {α : K}
    {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0) (hndvd : ∀ k : ℕ, ¬ f ∣ g ^ k) :
    Polynomial.X + 1 ∣ meromorphicBSPolynomial K σ α f g :=
  X_add_one_dvd_of_mem_meromorphicBSIdeal hf hg hndvd meromorphicBSPolynomial_mem_meromorphicBSIdeal

/-- Under `IsCoprime f g` with `f ≠ 0`, `g ≠ 0`, and `¬ IsUnit f`, every
`b ∈ meromorphicBSIdeal K σ α f g` vanishes at `s = -1`. -/
theorem eval_neg_one_eq_zero_of_isCoprime {K σ : Type*} [Field K] {α : K}
    {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0) (hnf : ¬ IsUnit f) (hcop : IsCoprime f g)
    {b : K[X]} (hb : b ∈ meromorphicBSIdeal K σ α f g) : b.eval (-1 : K) = 0 :=
  eval_neg_one_eq_zero_of_mem_meromorphicBSIdeal hf hg
    (fun k hk ↦ hnf ((hcop.pow_right (n := k)).isUnit_of_dvd' dvd_rfl hk)) hb

end SpecializationNegOne

section SeparatedVariables

private lemma weylRenameAlgHom_ofMvPolynomialX {R σ₁ σ₂ : Type*} [CommRing R] (f : σ₁ → σ₂)
    (hf : Function.Injective f) (p : MvPolynomial σ₁ R) :
    weylRenameAlgHom f hf (ofMvPolynomialX R σ₁ p) =
      ofMvPolynomialX R σ₂ (MvPolynomial.rename f p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [AlgHom.commutes]
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p i ih => simp [map_mul, ih]

private lemma polyToRatFunc_weylRename {K σ₁ σ₂ : Type*} [Field K] (f : σ₁ → σ₂)
    (hf : Function.Injective f) (P : WeylAlgebra K[X] σ₁) :
    polyToRatFuncWeylAlgHom K σ₂ (weylRenameAlgHom f hf P) =
      weylRenameAlgHom f hf (polyToRatFuncWeylAlgHom K σ₁ P) := by
  induction P using induction_on with
  | halg p =>
    rw [(weylRenameAlgHom f hf).commutes, (polyToRatFuncWeylAlgHom K σ₂).commutes,
      (polyToRatFuncWeylAlgHom K σ₁).commutes,
      IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ₂),
      IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ₁),
      (weylRenameAlgHom f hf).commutes]
  | hX i => simp
  | hD i => simp
  | hadd _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | hmul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma pderiv_inl_rename_inl {R σ₁ σ₂ : Type*} [CommRing R] (i : σ₁)
    (p : MvPolynomial σ₁ R) :
    MvPolynomial.pderiv (Sum.inl i : σ₁ ⊕ σ₂) (MvPolynomial.rename Sum.inl p) =
      MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p j ih =>
    classical
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_mul,
      map_add, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_X]; by_cases hji : j = i <;> simp [hji]

private lemma pderiv_inl_rename_inr {R σ₁ σ₂ : Type*} [CommRing R] (i : σ₁)
    (q : MvPolynomial σ₂ R) :
    MvPolynomial.pderiv (Sum.inl i : σ₁ ⊕ σ₂) (MvPolynomial.rename Sum.inr q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C _ => simp | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X q j ih =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, ih,
      MvPolynomial.pderiv_X_of_ne (by simp), mul_zero, zero_mul, add_zero]

private lemma pderiv_inr_rename_inl {R σ₁ σ₂ : Type*} [CommRing R] (j : σ₂)
    (p : MvPolynomial σ₁ R) :
    MvPolynomial.pderiv (Sum.inr j : σ₁ ⊕ σ₂) (MvPolynomial.rename Sum.inl p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p i ih =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, ih,
      MvPolynomial.pderiv_X_of_ne (by simp), mul_zero, zero_mul, add_zero]

private lemma pderiv_inr_rename_inr {R σ₁ σ₂ : Type*} [CommRing R] (j : σ₂)
    (q : MvPolynomial σ₂ R) :
    MvPolynomial.pderiv (Sum.inr j : σ₁ ⊕ σ₂) (MvPolynomial.rename Sum.inr q) =
      MvPolynomial.rename Sum.inr (MvPolynomial.pderiv j q) := by
  induction q using MvPolynomial.induction_on with
  | C _ => simp | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X q k ih =>
    classical
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_mul,
      map_add, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_X]; by_cases hkj : k = j <;> simp [hkj]

private lemma sepLeftLoc_isUnit {K σ₁ σ₂ : Type*} [Field K]
    (f : MvPolynomial σ₁ K) (g : MvPolynomial σ₂ K) :
    IsUnit (((IsScalarTower.toAlgHom (RatFunc K) (MvPolynomial (σ₁ ⊕ σ₂) (RatFunc K))
        (Localization.Away
          (MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.rename Sum.inl f) *
            MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.rename Sum.inr g) :
            MvPolynomial (σ₁ ⊕ σ₂) (RatFunc K)))).comp
        (MvPolynomial.rename (Sum.inl : σ₁ → σ₁ ⊕ σ₂)))
      (MvPolynomial.map (algebraMap K (RatFunc K)) f)) := by
  change IsUnit (algebraMap (MvPolynomial (σ₁ ⊕ σ₂) (RatFunc K)) _
    (MvPolynomial.rename (Sum.inl : σ₁ → σ₁ ⊕ σ₂) (MvPolynomial.map (algebraMap K (RatFunc K)) f)))
  rw [← MvPolynomial.map_rename]; exact isUnit_away_mul_left _ _

private noncomputable def sepLeftLoc {K σ₁ σ₂ : Type*} [Field K]
    (f : MvPolynomial σ₁ K) (g : MvPolynomial σ₂ K) :
    Localization.Away (MvPolynomial.map (algebraMap K (RatFunc K)) f) →ₐ[RatFunc K]
      Localization.Away
        (MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.rename Sum.inl f) *
          MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.rename Sum.inr g) :
          MvPolynomial (σ₁ ⊕ σ₂) (RatFunc K)) :=
  IsLocalization.Away.liftAlgHom _ (sepLeftLoc_isUnit f g)

private lemma sepLeftLoc_algebraMap {K σ₁ σ₂ : Type*} [Field K]
    (f : MvPolynomial σ₁ K) (g : MvPolynomial σ₂ K) (p : MvPolynomial σ₁ (RatFunc K)) :
    sepLeftLoc f g (algebraMap _ _ p) =
      algebraMap _ _ (MvPolynomial.rename (Sum.inl : σ₁ → σ₁ ⊕ σ₂) p) :=
  IsLocalization.Away.lift_eq _ (sepLeftLoc_isUnit f g) p

private noncomputable def sepLeftEmbed {K σ₁ σ₂ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ₁ K) (g : MvPolynomial σ₂ K) :
    ParametricFsModule K σ₁ f →+
      ParametricMeromorphicModule K (σ₁ ⊕ σ₂) α
        (MvPolynomial.rename Sum.inl f) (MvPolynomial.rename Sum.inr g) where
  toFun u := ⟨sepLeftLoc f g u.val⟩
  map_add' _ _ := BiTwistedLoc.ext (map_add _ _ _)
  map_zero' := BiTwistedLoc.ext (map_zero _)

private lemma sepLeftEmbed_smul {K σ₁ σ₂ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ₁ K) (g : MvPolynomial σ₂ K)
    (w : WeylAlgebra (RatFunc K) σ₁) (u : ParametricFsModule K σ₁ f) :
    sepLeftEmbed α f g (w • u) =
      weylRenameAlgHom (Sum.inl : σ₁ → σ₁ ⊕ σ₂) Sum.inl_injective w •
        sepLeftEmbed α f g u := by
  let fR := MvPolynomial.map (algebraMap K (RatFunc K)) f
  let fR₁₂ := MvPolynomial.map (algebraMap K (RatFunc K))
    (MvPolynomial.rename Sum.inl f : MvPolynomial (σ₁ ⊕ σ₂) K)
  let gR₁₂ := MvPolynomial.map (algebraMap K (RatFunc K))
    (MvPolynomial.rename Sum.inr g : MvPolynomial (σ₁ ⊕ σ₂) K)
  let ψ := sepLeftLoc f g
  have hfR₁₂ : fR₁₂ = MvPolynomial.rename Sum.inl fR := MvPolynomial.map_rename _ _ _
  have hgR₁₂ : gR₁₂ = MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap K (RatFunc K)) g) :=
    MvPolynomial.map_rename _ _ _
  have hder : ∀ i x, ψ (locPderiv (RatFunc K) fR i x) =
      locPderiv (RatFunc K) (fR₁₂ * gR₁₂) (Sum.inl i) (ψ x) := fun i ↦
    away_locPderiv_comm ψ.toRingHom i (Sum.inl i) fun p ↦ by
      change ψ (locPderiv (RatFunc K) fR i (algebraMap _ _ p)) =
        locPderiv (RatFunc K) (fR₁₂ * gR₁₂) (Sum.inl i) (ψ (algebraMap _ _ p))
      rw [locPderiv_algebraMap, sepLeftLoc_algebraMap, sepLeftLoc_algebraMap,
        locPderiv_algebraMap, pderiv_inl_rename_inl]
  have hlog1 : ∀ i, ψ (logDeriv (RatFunc K) σ₁ fR i) =
      biLogDeriv₁ (RatFunc K) fR₁₂ gR₁₂ (Sum.inl i) := fun i ↦ by
    apply (isUnit_away_mul_left fR₁₂ gR₁₂).mul_right_inj.mp
    have hm : ψ (algebraMap _ _ fR) * ψ (logDeriv (RatFunc K) σ₁ fR i) =
        algebraMap _ _ (MvPolynomial.pderiv (Sum.inl i) fR₁₂) := by
      rw [← map_mul ψ, logDeriv_def, IsLocalization.mk'_spec' _ _
        (⟨fR, Submonoid.mem_powers fR⟩ : Submonoid.powers fR), sepLeftLoc_algebraMap, hfR₁₂,
        pderiv_inl_rename_inl]
    conv_lhs =>
      rw [show algebraMap (MvPolynomial (σ₁ ⊕ σ₂) (RatFunc K)) (Localization.Away (fR₁₂ * gR₁₂))
          fR₁₂ = ψ (algebraMap _ _ fR) by rw [sepLeftLoc_algebraMap, ← hfR₁₂], hm]
    rw [algebraMap_f_mul_biLogDeriv₁]
  have hlog2 : ∀ i, biLogDeriv₂ (RatFunc K) fR₁₂ gR₁₂ (Sum.inl i) = 0 := fun i ↦ by
    rw [biLogDeriv₂_def, hgR₁₂, pderiv_inl_rename_inr, mul_zero, IsLocalization.mk'_zero]
  exact twistedToBiTwisted_left_weylSMul (ι := (Sum.inl : σ₁ → σ₁ ⊕ σ₂)) Sum.inl_injective ψ
    (fun i ↦ by rw [sepLeftLoc_algebraMap, MvPolynomial.rename_X]) hder hlog1 hlog2 w u

/-- **Separated-variable inclusion**: for `f : MvPolynomial σ₁ K` and `g : MvPolynomial σ₂ K`,
`bernsteinSatoIdeal K σ₁ f` is contained in the meromorphic Bernstein–Sato ideal of
`MvPolynomial.rename Sum.inl f` and `MvPolynomial.rename Sum.inr g` on `σ₁ ⊕ σ₂`. -/
theorem bernsteinSatoIdeal_le_meromorphicBSIdeal_separated {K σ₁ σ₂ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ₁ K) (g : MvPolynomial σ₂ K) :
    bernsteinSatoIdeal K σ₁ f ≤
      meromorphicBSIdeal K (σ₁ ⊕ σ₂) α (MvPolynomial.rename Sum.inl f)
        (MvPolynomial.rename Sum.inr g) := by
  let ι := sepLeftEmbed α f g
  rintro b hb
  rcases (mem_bernsteinSatoIdeal_iff (K := K) (σ := σ₁)).mp hb with ⟨_, hmem, hEq⟩
  rcases (mem_parametricSubalgebra_iff K σ₁).mp hmem with ⟨P, rfl⟩
  let Pinl := weylRenameAlgHom (Sum.inl : σ₁ → σ₁ ⊕ σ₂) Sum.inl_injective P
  refine mem_meromorphicBSIdeal_iff.mpr ⟨polyToRatFuncWeylAlgHom K (σ₁ ⊕ σ₂) Pinl,
    (mem_parametricSubalgebra_iff K (σ₁ ⊕ σ₂)).mpr ⟨Pinl, rfl⟩, ?_⟩
  dsimp only [Pinl]; rw [polyToRatFunc_weylRename]
  have h1 := congrArg ι hEq
  have hι_gen : ι (fsGen K σ₁ f) =
      meroGen K (σ₁ ⊕ σ₂) α (MvPolynomial.rename Sum.inl f) (MvPolynomial.rename Sum.inr g) := by
    ext; change sepLeftLoc f g (fsGen K σ₁ f).val = _; rw [val_fsGen, val_meroGen, map_one]
  have hι_fgen : ι (fsShiftGen K σ₁ f) =
      meroFGen K (σ₁ ⊕ σ₂) α (MvPolynomial.rename Sum.inl f) (MvPolynomial.rename Sum.inr g) := by
    ext; change sepLeftLoc f g (fsShiftGen K σ₁ f).val = _
    rw [val_fsShiftGen, val_meroFGen, sepLeftLoc_algebraMap, MvPolynomial.map_rename]
  rw [sepLeftEmbed_smul, hι_fgen] at h1
  rw [h1, weyl_scalar_smul_eq, sepLeftEmbed_smul, AlgHom.commutes,
    ← weyl_scalar_smul_biTwistedLoc, hι_gen]

/-- Consequently, `meromorphicBSPolynomial` of separated variables divides
`bernsteinSatoPolynomial`. -/
theorem meromorphicBSPolynomial_separated_dvd_bernsteinSatoPolynomial {K σ₁ σ₂ : Type*} [Field K]
    [CharZero K] [Finite σ₁] (α : K) (f : MvPolynomial σ₁ K) (g : MvPolynomial σ₂ K) :
    meromorphicBSPolynomial K (σ₁ ⊕ σ₂) α (MvPolynomial.rename Sum.inl f)
        (MvPolynomial.rename Sum.inr g) ∣ bernsteinSatoPolynomial K σ₁ f :=
  (meromorphicBSPolynomial_dvd_iff _).mpr
    (bernsteinSatoIdeal_le_meromorphicBSIdeal_separated α f g
      (bernsteinSatoPolynomial_mem_bernsteinSatoIdeal f))

private lemma commute_weylRename_inl_inr {R σ₁ σ₂ : Type*} [CommRing R]
    (A : WeylAlgebra R σ₁) (B : WeylAlgebra R σ₂) :
    Commute (weylRenameAlgHom (Sum.inl : σ₁ → σ₁ ⊕ σ₂) Sum.inl_injective A)
      (weylRenameAlgHom (Sum.inr : σ₂ → σ₁ ⊕ σ₂) Sum.inr_injective B) := by
  have hgen : ∀ (a : WeylAlgebra R (σ₁ ⊕ σ₂)),
      (∀ j, Commute a (X R (Sum.inr j))) → (∀ j, Commute a (D R (Sum.inr j))) →
      Commute a (weylRenameAlgHom (Sum.inr : σ₂ → σ₁ ⊕ σ₂) Sum.inr_injective B) := fun a hX hD ↦ by
    induction B using induction_on with
    | halg r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
    | hX j => simpa using hX j
    | hD j => simpa using hD j
    | hadd _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add_right ih₂
    | hmul _ _ ih₁ ih₂ => rw [map_mul]; exact ih₁.mul_right ih₂
  induction A using induction_on with
  | halg r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | hX i =>
    refine hgen _ (fun j ↦ ?_) (fun j ↦ ?_) <;> simp only [weylRenameAlgHom_X, Commute, SemiconjBy]
    · exact X_mul_X (k := R) (Sum.inl i) (Sum.inr j)
    · exact (D_mul_X_of_ne (k := R) (show (Sum.inr j : σ₁ ⊕ σ₂) ≠ Sum.inl i by simp)).symm
  | hD i =>
    refine hgen _ (fun j ↦ ?_) (fun j ↦ ?_) <;> simp only [weylRenameAlgHom_D, Commute, SemiconjBy]
    · exact D_mul_X_of_ne (k := R) (show (Sum.inl i : σ₁ ⊕ σ₂) ≠ Sum.inr j by simp)
    · exact D_mul_D (k := R) (Sum.inl i) (Sum.inr j)
  | hadd _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add_left ih₂
  | hmul _ _ ih₁ ih₂ => rw [map_mul]; exact ih₁.mul_left ih₂

private lemma weylAlgebra_sum_decomp {R σ₁ σ₂ : Type*} [CommRing R]
    (P : WeylAlgebra R (σ₁ ⊕ σ₂)) :
    ∃ (n : ℕ) (A : Fin n → WeylAlgebra R σ₁) (B : Fin n → WeylAlgebra R σ₂),
      P = ∑ k : Fin n,
        weylRenameAlgHom Sum.inl Sum.inl_injective (A k) *
          weylRenameAlgHom Sum.inr Sum.inr_injective (B k) := by
  induction P using induction_on with
  | halg r => exact ⟨1, fun _ ↦ algebraMap R _ r, fun _ ↦ 1, by simp⟩
  | hX x =>
    rcases x with i | j
    · exact ⟨1, fun _ ↦ X R i, fun _ ↦ 1, by simp⟩
    · exact ⟨1, fun _ ↦ 1, fun _ ↦ X R j, by simp⟩
  | hD x =>
    rcases x with i | j
    · exact ⟨1, fun _ ↦ D R i, fun _ ↦ 1, by simp⟩
    · exact ⟨1, fun _ ↦ 1, fun _ ↦ D R j, by simp⟩
  | hadd _ _ ih₁ ih₂ =>
    obtain ⟨n₁, A₁, B₁, rfl⟩ := ih₁; obtain ⟨n₂, A₂, B₂, rfl⟩ := ih₂
    refine ⟨n₁ + n₂, Fin.append A₁ A₂, Fin.append B₁ B₂, ?_⟩
    rw [Fin.sum_univ_add]; congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by simp
  | hmul _ _ ih₁ ih₂ =>
    obtain ⟨n₁, A₁, B₁, rfl⟩ := ih₁; obtain ⟨n₂, A₂, B₂, rfl⟩ := ih₂
    let e := finProdFinEquiv (m := n₁) (n := n₂)
    refine ⟨n₁ * n₂, fun k ↦ A₁ (e.symm k).1 * A₂ (e.symm k).2,
      fun k ↦ B₁ (e.symm k).1 * B₂ (e.symm k).2, ?_⟩
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, mul_assoc, mul_assoc]
    congr 1; rw [← mul_assoc, ← mul_assoc]; congr 1
    exact (commute_weylRename_inl_inr (A₂ (e.symm k).2) (B₁ (e.symm k).1)).symm

private noncomputable def sepEvalMv {K : Type*} (σ₁ : Type*) {σ₂ : Type*} [Field K] (y₀ : σ₂ → K) :
    MvPolynomial (σ₁ ⊕ σ₂) K[X] →ₐ[K[X]] MvPolynomial σ₁ K[X] :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (Polynomial.C (y₀ j))))

private lemma sepEvalMv_inl {K σ₁ σ₂ : Type*} [Field K] (y₀ : σ₂ → K) (p : MvPolynomial σ₁ K[X]) :
    sepEvalMv σ₁ y₀ (MvPolynomial.rename Sum.inl p) = p := by
  change (sepEvalMv σ₁ y₀ |>.comp (MvPolynomial.rename Sum.inl)) p = AlgHom.id K[X] _ p
  exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp [sepEvalMv]) p

private lemma sepEvalMv_inr {K : Type*} (σ₁ : Type*) {σ₂ : Type*} [Field K] (y₀ : σ₂ → K)
    (q : MvPolynomial σ₂ K[X]) :
    sepEvalMv σ₁ y₀ (MvPolynomial.rename Sum.inr q) =
      MvPolynomial.C (MvPolynomial.eval (fun j ↦ Polynomial.C (y₀ j)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [sepEvalMv]
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X _ j ih => rw [map_mul, MvPolynomial.rename_X, map_mul, ih]; simp [sepEvalMv]

private lemma eval_C_map_C {K σ₂ : Type*} [Field K] (y₀ : σ₂ → K) (g : MvPolynomial σ₂ K) :
    MvPolynomial.eval (fun j ↦ Polynomial.C (y₀ j)) (MvPolynomial.map Polynomial.C g) =
      Polynomial.C (MvPolynomial.eval y₀ g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂] | mul_X _ j ih => simp [ih]

private lemma pderiv_sepEvalMv {K σ₁ σ₂ : Type*} [Field K] (y₀ : σ₂ → K) (i : σ₁)
    (p : MvPolynomial (σ₁ ⊕ σ₂) K[X]) :
    sepEvalMv σ₁ y₀ (MvPolynomial.pderiv (Sum.inl i) p) =
      MvPolynomial.pderiv i (sepEvalMv σ₁ y₀ p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p x ih =>
    conv_rhs => rw [map_mul]
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih]
    rcases x with a | b
    · classical
      simp only [sepEvalMv, MvPolynomial.aeval_X, Sum.elim_inl, MvPolynomial.pderiv_X]
      by_cases ha : a = i <;> simp [ha]
    · simp [sepEvalMv, MvPolynomial.pderiv_X_of_ne]

private lemma sepEvalLoc_isUnit {K σ₁ σ₂ : Type*} [Field K] (f : MvPolynomial σ₁ K)
    {g : MvPolynomial σ₂ K} {y₀ : σ₂ → K} (hgy₀ : MvPolynomial.eval y₀ g ≠ 0) :
    IsUnit (((IsScalarTower.toAlgHom K[X] (MvPolynomial σ₁ K[X])
        (Localization.Away (MvPolynomial.map Polynomial.C f : MvPolynomial σ₁ K[X]))).comp
        (sepEvalMv σ₁ y₀))
      (MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inl f) *
        MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inr g))) := by
  let fP := MvPolynomial.map Polynomial.C f
  simp only [map_mul, AlgHom.comp_apply, MvPolynomial.map_rename, sepEvalMv_inl, sepEvalMv_inr,
    eval_C_map_C, ← MvPolynomial.algebraMap_eq, IsScalarTower.toAlgHom_apply]
  exact (IsLocalization.Away.algebraMap_isUnit fP).mul
    (((IsUnit.mk0 _ hgy₀).map Polynomial.C).map (algebraMap K[X] (Localization.Away fP)))

private noncomputable def sepEvalLoc {K σ₁ σ₂ : Type*} [Field K] (f : MvPolynomial σ₁ K)
    {g : MvPolynomial σ₂ K} {y₀ : σ₂ → K} (hgy₀ : MvPolynomial.eval y₀ g ≠ 0) :
    Localization.Away
        (MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inl f) *
          MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inr g) :
          MvPolynomial (σ₁ ⊕ σ₂) K[X]) →ₐ[K[X]]
      Localization.Away (MvPolynomial.map Polynomial.C f : MvPolynomial σ₁ K[X]) :=
  IsLocalization.Away.liftAlgHom _ (sepEvalLoc_isUnit f hgy₀)

private lemma sepEvalLoc_algebraMap {K σ₁ σ₂ : Type*} [Field K] (f : MvPolynomial σ₁ K)
    {g : MvPolynomial σ₂ K} {y₀ : σ₂ → K} (hgy₀ : MvPolynomial.eval y₀ g ≠ 0)
    (p : MvPolynomial (σ₁ ⊕ σ₂) K[X]) :
    sepEvalLoc f hgy₀ (algebraMap _ _ p) = algebraMap _ _ (sepEvalMv σ₁ y₀ p) :=
  IsLocalization.Away.lift_eq _ (sepEvalLoc_isUnit f hgy₀) p

private noncomputable def sepEvalBi {K σ₁ σ₂ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ₁ K) {g : MvPolynomial σ₂ K} {y₀ : σ₂ → K}
    (hgy₀ : MvPolynomial.eval y₀ g ≠ 0) :
    BiTwistedLoc K[X] (σ₁ ⊕ σ₂) Polynomial.X (-(Polynomial.X + Polynomial.C α))
        (MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inl f))
        (MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inr g)) →+
      TwistedLoc K[X] σ₁ Polynomial.X (MvPolynomial.map Polynomial.C f) where
  toFun u := ⟨sepEvalLoc f hgy₀ u.val⟩
  map_add' _ _ := TwistedLoc.ext (map_add _ _ _)
  map_zero' := TwistedLoc.ext (map_zero _)

private lemma sepEvalBi_smul {K σ₁ σ₂ : Type*} [Field K] (α : K) (f : MvPolynomial σ₁ K)
    {g : MvPolynomial σ₂ K} {y₀ : σ₂ → K} (hgy₀ : MvPolynomial.eval y₀ g ≠ 0)
    (A : WeylAlgebra K[X] σ₁) (u) :
    sepEvalBi α f hgy₀
        (weylRenameAlgHom (Sum.inl : σ₁ → σ₁ ⊕ σ₂) Sum.inl_injective A • u) =
      A • sepEvalBi α f hgy₀ u := by
  let fP := MvPolynomial.map Polynomial.C f
  let fP₁₂ := MvPolynomial.map Polynomial.C
    (MvPolynomial.rename Sum.inl f : MvPolynomial (σ₁ ⊕ σ₂) K)
  let gP₁₂ := MvPolynomial.map Polynomial.C
    (MvPolynomial.rename Sum.inr g : MvPolynomial (σ₁ ⊕ σ₂) K)
  let evLoc := sepEvalLoc f hgy₀
  have hder : ∀ i x, evLoc (locPderiv K[X] (fP₁₂ * gP₁₂) (Sum.inl i) x) =
      locPderiv K[X] fP i (evLoc x) := fun i ↦
    away_locPderiv_comm evLoc.toRingHom (Sum.inl i) i fun p ↦ by
      change evLoc (locPderiv K[X] (fP₁₂ * gP₁₂) (Sum.inl i) (algebraMap _ _ p)) =
        locPderiv K[X] fP i (evLoc (algebraMap _ _ p))
      rw [locPderiv_algebraMap, sepEvalLoc_algebraMap, sepEvalLoc_algebraMap,
        locPderiv_algebraMap, pderiv_sepEvalMv]
  have hlog₁ : ∀ i, evLoc (biLogDeriv₁ K[X] fP₁₂ gP₁₂ (Sum.inl i)) =
      logDeriv K[X] σ₁ fP i := fun i ↦ by
    let sfP : Submonoid.powers fP := ⟨fP, Submonoid.mem_powers fP⟩
    apply (IsLocalization.map_units (Localization.Away fP) sfP).mul_right_inj.mp
    have hm : evLoc (algebraMap _ _ fP₁₂) * evLoc (biLogDeriv₁ K[X] fP₁₂ gP₁₂ (Sum.inl i)) =
        algebraMap _ _ (MvPolynomial.pderiv i fP) := by
      rw [← map_mul evLoc, algebraMap_f_mul_biLogDeriv₁, sepEvalLoc_algebraMap, pderiv_sepEvalMv,
        MvPolynomial.map_rename, sepEvalMv_inl]
    conv_lhs =>
      rw [show algebraMap (MvPolynomial σ₁ K[X]) (Localization.Away fP) fP =
          evLoc (algebraMap _ _ fP₁₂) by
            rw [sepEvalLoc_algebraMap, show fP₁₂ = MvPolynomial.rename Sum.inl fP from
              MvPolynomial.map_rename _ _ _, sepEvalMv_inl], hm]
    rw [logDeriv_def, IsLocalization.mk'_spec' _ _ sfP]
  have hlog₂ : ∀ i, biLogDeriv₂ K[X] fP₁₂ gP₁₂ (Sum.inl i) = 0 := fun i ↦ by
    rw [biLogDeriv₂_def, show gP₁₂ = MvPolynomial.rename Sum.inr (MvPolynomial.map Polynomial.C g)
      from MvPolynomial.map_rename _ _ _, pderiv_inl_rename_inr, mul_zero, IsLocalization.mk'_zero]
  exact biTwistedToTwisted_weylSMul (ι := (Sum.inl : σ₁ → σ₁ ⊕ σ₂)) Sum.inl_injective evLoc
    (fun i ↦ by rw [sepEvalLoc_algebraMap]; simp [sepEvalMv]) hder hlog₁ hlog₂ A u

private lemma sepRightLoc_isUnit {K σ₁ σ₂ : Type*} [Field K]
    (f : MvPolynomial σ₁ K) (g : MvPolynomial σ₂ K) :
    IsUnit (((IsScalarTower.toAlgHom K[X] (MvPolynomial (σ₁ ⊕ σ₂) K[X])
        (Localization.Away
          (MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inl f) *
            MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inr g) :
            MvPolynomial (σ₁ ⊕ σ₂) K[X]))).comp
        (MvPolynomial.rename (Sum.inr : σ₂ → σ₁ ⊕ σ₂)))
      (MvPolynomial.map Polynomial.C g)) := by
  change IsUnit (algebraMap (MvPolynomial (σ₁ ⊕ σ₂) K[X]) _
    (MvPolynomial.rename (Sum.inr : σ₂ → σ₁ ⊕ σ₂) (MvPolynomial.map Polynomial.C g)))
  rw [← MvPolynomial.map_rename]; exact isUnit_away_mul_right _ _

private noncomputable def sepRightLoc {K σ₁ σ₂ : Type*} [Field K]
    (f : MvPolynomial σ₁ K) (g : MvPolynomial σ₂ K) :
    Localization.Away (MvPolynomial.map Polynomial.C g : MvPolynomial σ₂ K[X]) →ₐ[K[X]]
      Localization.Away
        (MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inl f) *
          MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inr g) :
          MvPolynomial (σ₁ ⊕ σ₂) K[X]) :=
  IsLocalization.Away.liftAlgHom _ (sepRightLoc_isUnit f g)

private lemma sepRightLoc_algebraMap {K σ₁ σ₂ : Type*} [Field K] (f : MvPolynomial σ₁ K)
    (g : MvPolynomial σ₂ K) (q : MvPolynomial σ₂ K[X]) :
    sepRightLoc f g (algebraMap _ _ q) =
      algebraMap _ _ (MvPolynomial.rename (Sum.inr : σ₂ → σ₁ ⊕ σ₂) q) :=
  IsLocalization.Away.lift_eq _ (sepRightLoc_isUnit f g) q

private noncomputable def sepRightEmbed {K σ₁ σ₂ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ₁ K) (g : MvPolynomial σ₂ K) :
    TwistedLoc K[X] σ₂ (-(Polynomial.X + Polynomial.C α)) (MvPolynomial.map Polynomial.C g) →+
      BiTwistedLoc K[X] (σ₁ ⊕ σ₂) Polynomial.X (-(Polynomial.X + Polynomial.C α))
        (MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inl f))
        (MvPolynomial.map Polynomial.C (MvPolynomial.rename Sum.inr g)) where
  toFun u := ⟨sepRightLoc f g u.val⟩
  map_add' _ _ := BiTwistedLoc.ext (map_add _ _ _)
  map_zero' := BiTwistedLoc.ext (map_zero _)

private lemma sepRightEmbed_smul {K σ₁ σ₂ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ₁ K) (g : MvPolynomial σ₂ K) (B : WeylAlgebra K[X] σ₂) (u) :
    sepRightEmbed α f g (B • u) =
      weylRenameAlgHom (Sum.inr : σ₂ → σ₁ ⊕ σ₂) Sum.inr_injective B • sepRightEmbed α f g u := by
  let fP₁₂ := MvPolynomial.map Polynomial.C
    (MvPolynomial.rename Sum.inl f : MvPolynomial (σ₁ ⊕ σ₂) K)
  let gP := MvPolynomial.map Polynomial.C g
  let gP₁₂ := MvPolynomial.map Polynomial.C
    (MvPolynomial.rename Sum.inr g : MvPolynomial (σ₁ ⊕ σ₂) K)
  let ψ₂ := sepRightLoc f g
  have hder₂ : ∀ j x, ψ₂ (locPderiv K[X] gP j x) =
      locPderiv K[X] (fP₁₂ * gP₁₂) (Sum.inr j) (ψ₂ x) := fun j ↦
    away_locPderiv_comm ψ₂.toRingHom j (Sum.inr j) fun q ↦ by
      change ψ₂ (locPderiv K[X] gP j (algebraMap _ _ q)) =
        locPderiv K[X] (fP₁₂ * gP₁₂) (Sum.inr j) (ψ₂ (algebraMap _ _ q))
      rw [locPderiv_algebraMap, sepRightLoc_algebraMap, sepRightLoc_algebraMap,
        locPderiv_algebraMap, pderiv_inr_rename_inr]
  have hlog₁ : ∀ (j : σ₂) (x : Localization.Away (fP₁₂ * gP₁₂)),
      (Polynomial.X : K[X]) • (x * biLogDeriv₁ K[X] fP₁₂ gP₁₂ (Sum.inr j)) = 0 := by
    intro j x
    have hpd : MvPolynomial.pderiv (Sum.inr j) fP₁₂ = 0 := by
      rw [show fP₁₂ = MvPolynomial.rename Sum.inl (MvPolynomial.map Polynomial.C f)
        from MvPolynomial.map_rename _ _ _, pderiv_inr_rename_inl]
    rw [biLogDeriv₁_def, hpd, mul_zero, IsLocalization.mk'_zero, mul_zero, smul_zero]
  have hlog₂ : ∀ j, ψ₂ (logDeriv K[X] σ₂ gP j) =
      biLogDeriv₂ K[X] fP₁₂ gP₁₂ (Sum.inr j) := fun j ↦ by
    apply (isUnit_away_mul_right fP₁₂ gP₁₂).mul_right_inj.mp
    have hm : ψ₂ (algebraMap _ _ gP) * ψ₂ (logDeriv K[X] σ₂ gP j) =
        algebraMap _ _ (MvPolynomial.pderiv (Sum.inr j) gP₁₂) := by
      rw [← map_mul ψ₂, logDeriv_def,
        IsLocalization.mk'_spec' _ _ (⟨gP, Submonoid.mem_powers gP⟩ : Submonoid.powers gP),
        sepRightLoc_algebraMap, show gP₁₂ = MvPolynomial.rename Sum.inr gP from
          MvPolynomial.map_rename _ _ _, pderiv_inr_rename_inr]
    conv_lhs =>
      rw [show algebraMap (MvPolynomial (σ₁ ⊕ σ₂) K[X]) (Localization.Away (fP₁₂ * gP₁₂)) gP₁₂ =
          ψ₂ (algebraMap _ _ gP) by rw [sepRightLoc_algebraMap, ← MvPolynomial.map_rename], hm]
    rw [algebraMap_g_mul_biLogDeriv₂]
  change (⟨ψ₂ (B • u).val⟩ : BiTwistedLoc K[X] (σ₁ ⊕ σ₂) _ _ _ _) =
    weylRenameAlgHom _ _ B • ⟨ψ₂ u.val⟩
  exact twistedToBiTwisted_right_weylSMul (ι := (Sum.inr : σ₂ → σ₁ ⊕ σ₂)) Sum.inr_injective ψ₂
    (fun j ↦ by rw [sepRightLoc_algebraMap, MvPolynomial.rename_X]) hder₂ hlog₁ hlog₂ B u

private lemma sepEval_right_eq_scalar {K σ₁ σ₂ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ₁ K) {g : MvPolynomial σ₂ K} {y₀ : σ₂ → K}
    (hgy₀ : MvPolynomial.eval y₀ g ≠ 0)
    (v : TwistedLoc K[X] σ₂ (-(Polynomial.X + Polynomial.C α)) (MvPolynomial.map Polynomial.C g)) :
    ∃ r : K[X], sepEvalBi α f hgy₀ (sepRightEmbed α f g v) = r • ⟨1⟩ := by
  let gP := MvPolynomial.map Polynomial.C g; let fP := MvPolynomial.map Polynomial.C f
  obtain ⟨⟨q, y⟩, hqy⟩ := IsLocalization.mk'_surjective (Submonoid.powers gP) v.val
  rcases y with ⟨_, m, rfl⟩
  let y₀P : σ₂ → K[X] := fun j ↦ Polynomial.C (y₀ j)
  let r : K[X] := MvPolynomial.eval y₀P q * (Polynomial.C (MvPolynomial.eval y₀ g)⁻¹) ^ m
  refine ⟨r, ?_⟩; ext
  rw [TwistedLoc.val_smul, Algebra.smul_def, mul_one,
    IsScalarTower.algebraMap_apply K[X] (MvPolynomial σ₁ K[X]) (Localization.Away fP)]
  have hmul_g : algebraMap (MvPolynomial σ₂ K[X]) (Localization.Away gP) (gP ^ m) * v.val =
      algebraMap _ _ q := by
    rw [← hqy, IsLocalization.mk'_spec' (Localization.Away gP) q
      (⟨gP ^ m, m, rfl⟩ : Submonoid.powers gP)]
  have hmap := congrArg (fun z ↦ sepEvalLoc f hgy₀ (sepRightLoc f g z)) hmul_g
  have hev_gP : sepEvalLoc f hgy₀ (sepRightLoc f g (algebraMap _ _ gP)) =
      algebraMap K[X] (Localization.Away fP) (Polynomial.C (MvPolynomial.eval y₀ g)) := by
    rw [sepRightLoc_algebraMap, sepEvalLoc_algebraMap, sepEvalMv_inr, eval_C_map_C,
      ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K[X] (MvPolynomial σ₁ K[X]) (Localization.Away fP)]
  have hev_q : sepEvalLoc f hgy₀ (sepRightLoc f g (algebraMap _ _ q)) =
      algebraMap K[X] (Localization.Away fP) (MvPolynomial.eval y₀P q) := by
    rw [sepRightLoc_algebraMap, sepEvalLoc_algebraMap, sepEvalMv_inr,
      ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K[X] (MvPolynomial σ₁ K[X]) (Localization.Away fP)]
  simp only [map_mul, map_pow] at hmap; rw [hev_gP, hev_q, ← map_pow] at hmap
  have hcu : IsUnit (algebraMap K[X] (Localization.Away fP)
      (Polynomial.C (MvPolynomial.eval y₀ g) ^ m)) :=
    (((IsUnit.mk0 _ hgy₀).map Polynomial.C).pow m).map (algebraMap K[X] (Localization.Away fP))
  refine hcu.mul_right_inj.mp ?_
  rw [← IsScalarTower.algebraMap_apply K[X] (MvPolynomial σ₁ K[X]) (Localization.Away fP)]
  change algebraMap K[X] (Localization.Away fP) (Polynomial.C (MvPolynomial.eval y₀ g) ^ m) *
      sepEvalLoc f hgy₀ (sepRightLoc f g v.val) =
    algebraMap K[X] (Localization.Away fP) (Polynomial.C (MvPolynomial.eval y₀ g) ^ m) *
      algebraMap K[X] (Localization.Away fP) r
  dsimp only [r]
  rw [hmap, ← map_mul, mul_left_comm, ← mul_pow, ← map_mul, mul_inv_cancel₀ hgy₀, map_one,
    one_pow, mul_one]

/-- **Separated-variable equality** at any nonvanishing point `y₀` of `g`:
`meromorphicBSIdeal K (σ₁ ⊕ σ₂) α (rename Sum.inl f) (rename Sum.inr g)` equals
`bernsteinSatoIdeal K σ₁ f`. -/
theorem meromorphicBSIdeal_separated_eq_of_eval_ne_zero {K σ₁ σ₂ : Type*} [Field K] (α : K)
    (f : MvPolynomial σ₁ K) {g : MvPolynomial σ₂ K} {y₀ : σ₂ → K}
    (hgy₀ : MvPolynomial.eval y₀ g ≠ 0) :
    meromorphicBSIdeal K (σ₁ ⊕ σ₂) α (MvPolynomial.rename Sum.inl f)
        (MvPolynomial.rename Sum.inr g) =
      bernsteinSatoIdeal K σ₁ f := by
  refine le_antisymm ?_ (bernsteinSatoIdeal_le_meromorphicBSIdeal_separated α f g)
  let fP := MvPolynomial.map Polynomial.C f
  let fP₁₂ := MvPolynomial.map Polynomial.C
    (MvPolynomial.rename Sum.inl f : MvPolynomial (σ₁ ⊕ σ₂) K)
  let gP₁₂ := MvPolynomial.map Polynomial.C
    (MvPolynomial.rename Sum.inr g : MvPolynomial (σ₁ ⊕ σ₂) K)
  rintro b hb; rcases (mem_meromorphicBSIdeal_iff).mp hb with ⟨_, hmem, hEq⟩
  rcases (mem_parametricSubalgebra_iff K (σ₁ ⊕ σ₂)).mp hmem with ⟨P, rfl⟩
  have hpoly : P • (⟨algebraMap _ _ fP₁₂⟩ : BiTwistedLoc K[X] (σ₁ ⊕ σ₂) Polynomial.X
      (-(Polynomial.X + Polynomial.C α)) fP₁₂ gP₁₂) = b • ⟨1⟩ :=
    polyBiTwistedToParametric_injective α _ _ <| by
      have h1 : (⟨1⟩ : BiTwistedLoc K[X] (σ₁ ⊕ σ₂) Polynomial.X (-(Polynomial.X + Polynomial.C α))
          fP₁₂ gP₁₂) =
          ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C (1 : MvPolynomial (σ₁ ⊕ σ₂) K))⟩ :=
        BiTwistedLoc.ext (by simp)
      rw [polyBiTwistedToParametric_weylSMul, polyBiTwistedToParametric_algebraMap, ← meroFGen_def,
        hEq, polyBiTwistedToParametric_scalarSMul, h1, polyBiTwistedToParametric_algebraMap,
        map_one, map_one, ← meroGen_def]
  obtain ⟨n, A, B, rfl⟩ := weylAlgebra_sum_decomp P
  have hterm : ∀ k : Fin n, ∃ r : K[X],
      sepEvalBi α f hgy₀
          ((weylRenameAlgHom (Sum.inl : σ₁ → σ₁ ⊕ σ₂) Sum.inl_injective (A k) *
            weylRenameAlgHom (Sum.inr : σ₂ → σ₁ ⊕ σ₂) Sum.inr_injective (B k)) •
            ⟨algebraMap _ _ fP₁₂⟩) = (r • A k) • ⟨algebraMap _ _ fP⟩ := fun k ↦ by
    have hf1 : (⟨algebraMap _ _ fP₁₂⟩ : BiTwistedLoc K[X] (σ₁ ⊕ σ₂) Polynomial.X
        (-(Polynomial.X + Polynomial.C α)) fP₁₂ gP₁₂) =
        weylRenameAlgHom (Sum.inl : σ₁ → σ₁ ⊕ σ₂) Sum.inl_injective
          (ofMvPolynomialX K[X] σ₁ fP) • sepRightEmbed α f g ⟨1⟩ := by
      have hf_ren : fP₁₂ = MvPolynomial.rename Sum.inl fP := MvPolynomial.map_rename _ _ _
      ext; rw [weylRenameAlgHom_ofMvPolynomialX, val_ofMvPolynomialX_smul_biTwistedLoc, ← hf_ren]
      change _ = _ * sepRightLoc f g 1; rw [map_one, mul_one]
    obtain ⟨r, hr⟩ := sepEval_right_eq_scalar α f hgy₀ (B k • ⟨1⟩)
    refine ⟨r, ?_⟩
    rw [mul_smul, hf1, ← mul_smul (weylRenameAlgHom Sum.inr Sum.inr_injective (B k)),
      (commute_weylRename_inl_inr (ofMvPolynomialX K[X] σ₁ fP) (B k)).symm.eq, mul_smul,
      ← sepRightEmbed_smul, sepEvalBi_smul, sepEvalBi_smul, hr, weyl_scalar_smul_eq r ⟨1⟩,
      ← mul_smul (ofMvPolynomialX K[X] σ₁ fP), ← Algebra.commutes r (ofMvPolynomialX K[X] σ₁ fP),
      mul_smul, ← mul_smul (A k), ← Algebra.commutes r (A k), ← Algebra.smul_def]
    refine congrArg ((r • A k) • ·) ?_; ext; rw [val_ofMvPolynomialX_smul_twistedLoc, mul_one]
  choose rk hrk using hterm
  let Atot : WeylAlgebra K[X] σ₁ := ∑ k : Fin n, rk k • A k
  have hpoly₁ : Atot • (⟨algebraMap _ _ fP⟩ : TwistedLoc K[X] σ₁ Polynomial.X fP) = b • ⟨1⟩ := by
    have h1 := congrArg (sepEvalBi α f hgy₀) hpoly
    rw [Finset.sum_smul, map_sum, Finset.sum_congr rfl fun k _ ↦ hrk k, ← Finset.sum_smul] at h1
    rwa [show sepEvalBi α f hgy₀ (b • ⟨1⟩) = b • ⟨1⟩ from by
      ext; change sepEvalLoc f hgy₀ ((b • (⟨1⟩ : BiTwistedLoc K[X] (σ₁ ⊕ σ₂) _ _ _ _)).val) = _
      rw [BiTwistedLoc.val_smul, Algebra.smul_def, mul_one,
        IsScalarTower.algebraMap_apply K[X] (MvPolynomial (σ₁ ⊕ σ₂) K[X])
          (Localization.Away (fP₁₂ * gP₁₂)),
        ← IsScalarTower.algebraMap_apply K[X] (MvPolynomial (σ₁ ⊕ σ₂) K[X])
          (Localization.Away (fP₁₂ * gP₁₂)),
        AlgHom.commutes, TwistedLoc.val_smul, Algebra.smul_def, mul_one,
        IsScalarTower.algebraMap_apply K[X] (MvPolynomial σ₁ K[X]) (Localization.Away fP)]] at h1
  refine mem_bernsteinSatoIdeal_iff.mpr
    ⟨polyToRatFuncWeylAlgHom K σ₁ Atot, (mem_parametricSubalgebra_iff K σ₁).mpr ⟨Atot, rfl⟩, ?_⟩
  let τ := (TwistedLoc.congr RatFunc.algebraMap_X (map_ratFunc_comp_C_mero f)).toAddMonoidHom.comp
    (TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)))
  have hτ_smul : ∀ (Q : WeylAlgebra K[X] σ₁) (v : TwistedLoc K[X] σ₁ Polynomial.X fP),
      τ (Q • v) = polyToRatFuncWeylAlgHom K σ₁ Q • τ v := fun Q v ↦ by
    change TwistedLoc.congr _ _ (TwistedLoc.mapScalars _ (Q • v)) = _
    rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul,
      polyToRatFuncWeylAlgHom_def, ← coe_mapScalarsAlgHom]; rfl
  have hτ_f : τ ⟨algebraMap _ _ fP⟩ = fsShiftGen K σ₁ f := by
    have hm : TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)) (s := Polynomial.X) (f := fP)
        ⟨algebraMap _ _ fP⟩ = ⟨algebraMap (MvPolynomial σ₁ (RatFunc K)) _
          (MvPolynomial.map (algebraMap K[X] (RatFunc K)) fP)⟩ := by
      ext; rw [TwistedLoc.val_mapScalars]; exact IsLocalization.map_eq _ _
    change TwistedLoc.congr _ _ (TwistedLoc.mapScalars _ ⟨algebraMap _ _ fP⟩) = _
    rw [hm, TwistedLoc.congr_algebraMap]; ext; rw [map_ratFunc_comp_C_mero, val_fsShiftGen]
  have hτ_1 : τ ⟨1⟩ = fsGen K σ₁ f := by
    change TwistedLoc.congr _ _ (TwistedLoc.mapScalars _ ⟨1⟩) = _
    rw [show TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)) (s := Polynomial.X) (f := fP)
      ⟨1⟩ = ⟨algebraMap (MvPolynomial σ₁ (RatFunc K)) _ 1⟩ from
        TwistedLoc.ext (by rw [TwistedLoc.val_mapScalars, map_one, map_one]),
      TwistedLoc.congr_algebraMap]; ext; rw [map_one, val_fsGen]
  have h2 := congrArg τ hpoly₁
  rwa [hτ_smul, hτ_f, weyl_scalar_smul_eq b, hτ_smul, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ₁),
    ← weyl_scalar_smul_eq, hτ_1] at h2

/-- **Separated-variable equality** over an infinite field: for `g ≠ 0`,
`meromorphicBSIdeal K (σ₁ ⊕ σ₂) α (rename Sum.inl f) (rename Sum.inr g)` equals
`bernsteinSatoIdeal K σ₁ f`. -/
theorem meromorphicBSIdeal_separated_eq {K σ₁ σ₂ : Type*} [Field K] [Infinite K] (α : K)
    (f : MvPolynomial σ₁ K) {g : MvPolynomial σ₂ K} (hg : g ≠ 0) :
    meromorphicBSIdeal K (σ₁ ⊕ σ₂) α (MvPolynomial.rename Sum.inl f)
        (MvPolynomial.rename Sum.inr g) =
      bernsteinSatoIdeal K σ₁ f := by
  have hy₀ : ∃ y₀ : σ₂ → K, MvPolynomial.eval y₀ g ≠ 0 := by
    by_contra h; push Not at h; exact hg (MvPolynomial.funext h)
  exact meromorphicBSIdeal_separated_eq_of_eval_ne_zero α f hy₀.choose_spec

/-- Consequently, `meromorphicBSPolynomial` of separated variables equals
`bernsteinSatoPolynomial` when `g ≠ 0` over an infinite field. -/
theorem meromorphicBSPolynomial_separated_eq {K σ₁ σ₂ : Type*} [Field K] [Infinite K] (α : K)
    (f : MvPolynomial σ₁ K) {g : MvPolynomial σ₂ K} (hg : g ≠ 0) :
    meromorphicBSPolynomial K (σ₁ ⊕ σ₂) α (MvPolynomial.rename Sum.inl f)
        (MvPolynomial.rename Sum.inr g) =
      bernsteinSatoPolynomial K σ₁ f := by
  rw [meromorphicBSPolynomial_def, bernsteinSatoPolynomial_def,
    meromorphicBSIdeal_separated_eq α f hg]

end SeparatedVariables

section ExplicitWitnesses

/-- For distinct coordinate variables `i ≠ j`,
`meromorphicBSPolynomial K σ α (X i) (X j) = X + 1`. -/
theorem meromorphicBSPolynomial_X_ne {K σ : Type*} [Field K] (α : K) {i j : σ} (hij : i ≠ j) :
    meromorphicBSPolynomial K σ α (MvPolynomial.X i) (MvPolynomial.X j) = Polynomial.X + 1 := by
  refine (eq_meromorphicBSPolynomial_of_monic_of_span (Polynomial.monic_X_add_C 1) ?_).symm
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem, mem_meromorphicBSIdeal_iff]
    refine ⟨D (RatFunc K) i, (mem_parametricSubalgebra_iff K σ).mpr ⟨D K[X] i, by simp⟩, ?_⟩
    ext
    let fR := MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.X i)
    let gR := MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.X j)
    have hfR : fR = MvPolynomial.X i := MvPolynomial.map_X _ _
    have hgR : gR = MvPolynomial.X j := MvPolynomial.map_X _ _
    have hder : locPderiv (RatFunc K) (fR * gR) i (algebraMap _ _ fR) = 1 := by
      rw [locPderiv_algebraMap, hfR, MvPolynomial.pderiv_X_self, map_one]
    have hlog1 : algebraMap (MvPolynomial σ (RatFunc K)) (Localization.Away (fR * gR)) fR *
        biLogDeriv₁ (RatFunc K) fR gR i = 1 := by
      rw [algebraMap_f_mul_biLogDeriv₁, hfR, MvPolynomial.pderiv_X_self, map_one]
    have hlog2 : biLogDeriv₂ (RatFunc K) fR gR i = 0 := by
      rw [biLogDeriv₂_def, hgR, MvPolynomial.pderiv_X_of_ne hij.symm, mul_zero,
        IsLocalization.mk'_zero]
    rw [val_D_smul_biTwistedLoc, val_meroFGen, hder, hlog1, hlog2, mul_zero, smul_zero, add_zero,
      BiTwistedLoc.val_smul, val_meroGen, Polynomial.C_1, map_add, map_one, RatFunc.algebraMap_X,
      add_smul, one_smul, add_comm]
  · intro b hb; rw [Ideal.mem_span_singleton]
    refine X_add_one_dvd_of_mem_meromorphicBSIdeal (MvPolynomial.X_ne_zero (R := K) i)
      (MvPolynomial.X_ne_zero (R := K) j) (fun k hk ↦ ?_) hb
    classical
    have hdvd := map_dvd (MvPolynomial.eval (fun a ↦ if a = i then (0 : K) else 1)) hk
    simp only [MvPolynomial.eval_X, ↓reduceIte, map_pow, hij.symm, one_pow, zero_dvd_iff] at hdvd
    exact one_ne_zero hdvd

private lemma X_self_one_smul_dvd {K σ : Type*} [Field K] (i : σ) (P : WeylAlgebra (RatFunc K) σ)
    (q : MvPolynomial σ (RatFunc K)) :
    ∃ q' : MvPolynomial σ (RatFunc K),
      (P • (⟨algebraMap _ _ (MvPolynomial.X i * q)⟩ :
        ParametricMeromorphicModule K σ 1 (MvPolynomial.X i) (MvPolynomial.X i))).val =
        algebraMap _ _ (MvPolynomial.X i * q') := by
  let fR := MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.X i)
  have hfR : fR = MvPolynomial.X i := MvPolynomial.map_X _ _
  induction P using induction_on generalizing q with
  | halg r => exact ⟨r • q, by
      rw [← weyl_scalar_smul_biTwistedLoc, BiTwistedLoc.val_smul, Algebra.smul_def,
        IsScalarTower.algebraMap_apply (RatFunc K) (MvPolynomial σ (RatFunc K))
          (Localization.Away _), ← map_mul (algebraMap (MvPolynomial σ (RatFunc K)) _),
        ← Algebra.smul_def, ← mul_smul_comm]⟩
  | hX j => exact ⟨MvPolynomial.X j * q, by
      rw [val_X_smul_biTwistedLoc, MvPolynomial.map_X, ← map_mul]; congr 1; ring⟩
  | hD j =>
    refine ⟨MvPolynomial.pderiv j q, ?_⟩
    have hlog1 : algebraMap (MvPolynomial σ (RatFunc K)) (Localization.Away (fR * fR))
        (MvPolynomial.X i * q) * biLogDeriv₁ (RatFunc K) fR fR j =
        algebraMap _ _ (q * MvPolynomial.pderiv j (MvPolynomial.X i)) := by
      rw [← hfR, map_mul, mul_comm (algebraMap _ _ fR), mul_assoc, algebraMap_f_mul_biLogDeriv₁,
        hfR, ← map_mul]
    have hlog2 : biLogDeriv₂ (RatFunc K) fR fR j = biLogDeriv₁ (RatFunc K) fR fR j := by
      rw [biLogDeriv₂_def, biLogDeriv₁_def, mul_comm fR]
    rw [val_D_smul_biTwistedLoc, locPderiv_algebraMap, hlog2, hlog1, add_assoc, ← add_smul,
      map_one, show RatFunc.X + -(RatFunc.X + (1 : RatFunc K)) = (-1 : RatFunc K) by ring,
      neg_one_smul, MvPolynomial.pderiv_mul, map_add, mul_comm (MvPolynomial.pderiv j _),
      add_comm (algebraMap _ _ (q * _)), add_assoc, add_neg_cancel, add_zero]
  | hadd P₁ P₂ ih₁ ih₂ =>
    obtain ⟨q₁, h₁⟩ := ih₁ q; obtain ⟨q₂, h₂⟩ := ih₂ q
    exact ⟨q₁ + q₂, by rw [add_smul, BiTwistedLoc.val_add, h₁, h₂, ← map_add, mul_add]⟩
  | hmul P₁ P₂ ih₁ ih₂ =>
    obtain ⟨q₂, h₂⟩ := ih₂ q
    rw [mul_smul, show P₂ • (⟨algebraMap _ _ (MvPolynomial.X i * q)⟩ :
      ParametricMeromorphicModule K σ 1 (MvPolynomial.X i) (MvPolynomial.X i)) =
      ⟨algebraMap _ _ (MvPolynomial.X i * q₂)⟩ from BiTwistedLoc.ext h₂]; exact ih₁ q₂

/-- For `α = 1` and `f = g = X i`, `meromorphicBSIdeal K σ 1 (X i) (X i) = ⊥`. -/
theorem meromorphicBSIdeal_X_self_one_eq_bot (K σ : Type*) [Field K] (i : σ) :
    meromorphicBSIdeal K σ 1 (MvPolynomial.X i) (MvPolynomial.X i) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro b hb; rcases (mem_meromorphicBSIdeal_iff).mp hb with ⟨P, _, hEq⟩
  have hval := congrArg BiTwistedLoc.val hEq
  rw [show meroFGen K σ 1 (MvPolynomial.X i) (MvPolynomial.X i) =
    ⟨algebraMap _ _ (MvPolynomial.X i * (1 : MvPolynomial σ (RatFunc K)))⟩ from
    BiTwistedLoc.ext (by rw [val_meroFGen, mul_one, MvPolynomial.map_X])] at hval
  obtain ⟨q', hq'⟩ := X_self_one_smul_dvd i P 1
  rw [hq', BiTwistedLoc.val_smul, val_meroGen, Algebra.smul_def, mul_one,
    IsScalarTower.algebraMap_apply (RatFunc K) (MvPolynomial σ (RatFunc K))
      (Localization.Away _)] at hval
  let fR := MvPolynomial.map (algebraMap K (RatFunc K)) (MvPolynomial.X i)
  have hne : fR * fR ≠ 0 :=
    (show fR = MvPolynomial.X i from MvPolynomial.map_X _ _) ▸ mul_ne_zero (by simp) (by simp)
  have hpoly := congrArg (MvPolynomial.eval (0 : σ → RatFunc K))
    (IsLocalization.injective (Localization.Away (fR * fR))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hne)) hval)
  simp only [map_mul, MvPolynomial.eval_X, Pi.zero_apply, zero_mul, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval_C] at hpoly
  exact RatFunc.algebraMap_injective K (hpoly.symm.trans (map_zero _).symm)

/-- For `f = g`, `meromorphicRatioBSIdeal K σ α f f = ⊤`. -/
theorem meromorphicRatioBSIdeal_self_eq_top (K σ : Type*) [Field K] (α : K)
    (f : MvPolynomial σ K) : meromorphicRatioBSIdeal K σ α f f = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_meromorphicRatioBSIdeal_iff]; refine ⟨1, one_mem _, ?_⟩
  rw [one_smul, map_one, one_smul]; ext; rw [val_meroRatioGen, val_meroGen]
  let fR := MvPolynomial.map (algebraMap K (RatFunc K)) f
  let sfg : Submonoid.powers (fR * fR) := ⟨fR * fR, Submonoid.mem_powers _⟩
  apply (IsLocalization.map_units (Localization.Away (fR * fR)) sfg).mul_right_inj.mp
  change algebraMap _ _ (fR * fR) * _ = _; rw [IsLocalization.mk'_spec' _ (fR ^ 2) sfg, mul_one, sq]

/-- For `f = g`, `takeuchiMeromorphicBSIdeal K σ α f f = ⊤`. -/
theorem takeuchiMeromorphicBSIdeal_self_eq_top (K σ : Type*) [Field K] (α : K)
    (f : MvPolynomial σ K) : takeuchiMeromorphicBSIdeal K σ α f f = ⊤ :=
  eq_top_iff.mpr ((meromorphicRatioBSIdeal_self_eq_top K σ α f).ge.trans
    (meromorphicRatioBSIdeal_le_takeuchiMeromorphicBSIdeal K σ α f f))

/-- Concrete `[Nontrivial]` witnesses on `ℚ` and `Fin 2` separating the three meromorphic
Bernstein–Sato polynomials (`b^0_{x_0/x_1}(s) = s + 1`, `b^1_{x_0/x_0}(s) = 0`, and
`b_{x_0/x_0, 1}^{\mathrm{mero}}(s) = b_{x_0/x_0, 1}(s) = 1`). -/
theorem exists_nontrivial_meromorphicBS_witnesses :
    meromorphicBSPolynomial ℚ (Fin 2) 0 (MvPolynomial.X 0) (MvPolynomial.X 1) =
        Polynomial.X + 1 ∧
      meromorphicBSPolynomial ℚ (Fin 2) 1 (MvPolynomial.X 0) (MvPolynomial.X 0) = 0 ∧
      takeuchiMeromorphicBSPolynomial ℚ (Fin 2) 1 (MvPolynomial.X 0) (MvPolynomial.X 0) = 1 ∧
      meromorphicRatioBSPolynomial ℚ (Fin 2) 1 (MvPolynomial.X 0) (MvPolynomial.X 0) = 1 :=
  ⟨meromorphicBSPolynomial_X_ne 0 (by decide),
    meromorphicBSPolynomial_eq_zero_iff.mpr (meromorphicBSIdeal_X_self_one_eq_bot ℚ (Fin 2) 0),
    (eq_takeuchiMeromorphicBSPolynomial_of_monic_of_span Polynomial.monic_one <|
      Ideal.span_singleton_one.trans
        (takeuchiMeromorphicBSIdeal_self_eq_top ℚ (Fin 2) 1 _).symm).symm,
    (eq_meromorphicRatioBSPolynomial_of_monic_of_span Polynomial.monic_one <|
      Ideal.span_singleton_one.trans (meromorphicRatioBSIdeal_self_eq_top ℚ (Fin 2) 1 _).symm).symm⟩

end ExplicitWitnesses

end WeylAlgebra
