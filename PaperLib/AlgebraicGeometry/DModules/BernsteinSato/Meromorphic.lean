module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Existence

import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Bi-Twisted Localized `D`-Modules and Parametric Meromorphic Modules

This module develops rank-one bi-twisted localized `D`-modules
`WeylAlgebra.BiTwistedLoc S σ s₁ s₂ f g` over `Localization.Away (f * g)` modeling
`u · f^{s₁} g^{s₂}` with logarithmic connection `∇_i = ∂_i + s₁ (∂_i f / f) + s₂ (∂_i g / g)`,
scalar functoriality, congruence, factor-swap, unit-reduction, exponent-shift equivalences (`f^k`,
`g^{-k}`, `(f / g)^k`), common-factor localization maps, the pole-order holonomic filtration
`biTwistedPoleFiltration`, and the parametric meromorphic `D`-module
`WeylAlgebra.ParametricMeromorphicModule K σ α f g` modeling `f^s g^{-(s + α)}` over
`WeylAlgebra (RatFunc K) σ` with its generators and finiteness properties.

## Main declarations

- `WeylAlgebra.BiTwistedLoc`, `WeylAlgebra.biLogDeriv₁`, `WeylAlgebra.biLogDeriv₂`,
  `WeylAlgebra.biTwistedConn`, `WeylAlgebra.isWeylPair_biTwisted`,
  `WeylAlgebra.toBiTwistedLocEndAlgHom`, `WeylAlgebra.biTwistedLocZeroLinearEquiv`.
- `WeylAlgebra.BiTwistedLoc.mapScalars`, `WeylAlgebra.BiTwistedLoc.mapScalars_weylSMul`,
  `WeylAlgebra.BiTwistedLoc.mapScalars_injective`, `WeylAlgebra.BiTwistedLoc.congr`,
  `WeylAlgebra.BiTwistedLoc.swapLinearEquiv`, `WeylAlgebra.BiTwistedLoc.unitRightLinearEquiv`,
  `WeylAlgebra.BiTwistedLoc.shiftFLinearEquiv`, `WeylAlgebra.BiTwistedLoc.shiftGInvLinearEquiv`,
  `WeylAlgebra.BiTwistedLoc.shiftRatioLinearEquiv`, `WeylAlgebra.BiTwistedLoc.commonFactorMap`.
- `WeylAlgebra.biTwistedPoleFiltration`,
  `WeylAlgebra.isBernsteinFiltration_biTwistedPoleFiltration`,
  `WeylAlgebra.iSup_biTwistedPoleFiltration_eq_top`, `WeylAlgebra.isHolonomic_biTwistedLoc`.
- `WeylAlgebra.ParametricMeromorphicModule`, `WeylAlgebra.meroGen`, `WeylAlgebra.meroFGen`,
  `WeylAlgebra.meroFPowGen`, `WeylAlgebra.meroGPowGen`, `WeylAlgebra.meroRatioGen`,
  `WeylAlgebra.meroRatioPowGen`, `WeylAlgebra.isHolonomic_parametricMeromorphicModule`,
  `WeylAlgebra.isNoetherian_parametricMeromorphicModule`,
  `WeylAlgebra.isArtinian_parametricMeromorphicModule`,
  `WeylAlgebra.moduleFinite_parametricMeromorphicModule`,
  `WeylAlgebra.nontrivial_parametricMeromorphicModule`.
-/

public section

namespace WeylAlgebra

section BiTwistedLocCarrier

/-- Rank-one bi-twisted localized module over `Localization.Away (f * g)` at parameters `s₁ s₂ : S`,
modeling formal elements `u · f^{s₁} g^{s₂}`. -/
@[ext] structure BiTwistedLoc (S σ : Type*) [CommRing S] (s₁ s₂ : S)
    (f g : MvPolynomial σ S) where
  /-- Underlying localized rational function coefficient in `Localization.Away (f * g)`. -/
  val : Localization.Away (f * g)

variable {S σ : Type*} [CommRing S] {s₁ s₂ : S} {f g : MvPolynomial σ S}

/-- Additive commutative group structure on `BiTwistedLoc S σ s₁ s₂ f g`. -/
noncomputable instance instAddCommGroupBiTwistedLoc :
    AddCommGroup (BiTwistedLoc S σ s₁ s₂ f g) where
  add u v := ⟨u.val + v.val⟩; zero := ⟨0⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul z u := ⟨z • u.val⟩
  add_assoc u v w := BiTwistedLoc.ext (add_assoc u.val v.val w.val)
  zero_add u := BiTwistedLoc.ext (zero_add u.val); add_zero u := BiTwistedLoc.ext (add_zero u.val)
  nsmul_zero u := BiTwistedLoc.ext (zero_smul ℕ u.val)
  nsmul_succ n u := BiTwistedLoc.ext (succ_nsmul u.val n)
  sub_eq_add_neg u v := BiTwistedLoc.ext (sub_eq_add_neg u.val v.val)
  zsmul_zero' u := BiTwistedLoc.ext (zero_smul ℤ u.val)
  zsmul_succ' n u := BiTwistedLoc.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := BiTwistedLoc.ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := BiTwistedLoc.ext (neg_add_cancel u.val)
  add_comm u v := BiTwistedLoc.ext (add_comm u.val v.val)

/-- Underlying zero of `BiTwistedLoc`. -/
@[simp, grind =] theorem BiTwistedLoc.val_zero : (0 : BiTwistedLoc S σ s₁ s₂ f g).val = 0 := by rfl

/-- Underlying sum of `BiTwistedLoc`. -/
@[simp, grind =] theorem BiTwistedLoc.val_add (u v : BiTwistedLoc S σ s₁ s₂ f g) :
    (u + v).val = u.val + v.val := by rfl

/-- Underlying negation of `BiTwistedLoc`. -/
@[simp, grind =] theorem BiTwistedLoc.val_neg (u : BiTwistedLoc S σ s₁ s₂ f g) :
    (-u).val = -u.val := by rfl

/-- Underlying difference of `BiTwistedLoc`. -/
@[simp, grind =] theorem BiTwistedLoc.val_sub (u v : BiTwistedLoc S σ s₁ s₂ f g) :
    (u - v).val = u.val - v.val := by rfl

/-- Scalar module structure on `BiTwistedLoc S σ s₁ s₂ f g`. -/
noncomputable instance instModuleScalarBiTwistedLoc {R : Type*} [CommSemiring R]
    [Module R (Localization.Away (f * g))] : Module R (BiTwistedLoc S σ s₁ s₂ f g) where
  smul r u := ⟨r • u.val⟩; one_smul u := BiTwistedLoc.ext (one_smul R u.val)
  mul_smul a b u := BiTwistedLoc.ext (mul_smul a b u.val)
  smul_zero a := BiTwistedLoc.ext (smul_zero a); zero_smul u := BiTwistedLoc.ext (zero_smul R u.val)
  smul_add a u v := BiTwistedLoc.ext (smul_add a u.val v.val)
  add_smul a b u := BiTwistedLoc.ext (add_smul a b u.val)

/-- Underlying scalar multiple in `BiTwistedLoc`. -/
@[simp, grind =] theorem BiTwistedLoc.val_smul {R : Type*} [CommSemiring R]
    [Module R (Localization.Away (f * g))] (r : R) (u : BiTwistedLoc S σ s₁ s₂ f g) :
    (r • u).val = r • u.val := by rfl

/-- Scalar tower compatibility on `BiTwistedLoc`. -/
instance instIsScalarTowerScalarBiTwistedLoc {R T : Type*} [CommSemiring R] [CommSemiring T]
    [SMul R T] [Module R (Localization.Away (f * g))] [Module T (Localization.Away (f * g))]
    [IsScalarTower R T (Localization.Away (f * g))] :
    IsScalarTower R T (BiTwistedLoc S σ s₁ s₂ f g) :=
  ⟨fun r t u ↦ BiTwistedLoc.ext (smul_assoc r t u.val)⟩

/-- `BiTwistedLoc` is subsingleton when `Localization.Away (f * g)` is. -/
instance instSubsingletonBiTwistedLoc [Subsingleton (Localization.Away (f * g))] :
    Subsingleton (BiTwistedLoc S σ s₁ s₂ f g) :=
  ⟨fun u v ↦ BiTwistedLoc.ext (Subsingleton.elim u.val v.val)⟩

/-- `BiTwistedLoc` is nontrivial when `Localization.Away (f * g)` is. -/
instance instNontrivialBiTwistedLoc [Nontrivial (Localization.Away (f * g))] :
    Nontrivial (BiTwistedLoc S σ s₁ s₂ f g) :=
  let ⟨a, b, hab⟩ := exists_pair_ne (Localization.Away (f * g))
  ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg BiTwistedLoc.val h)⟩⟩
end BiTwistedLocCarrier

section BiTwistedConnection

variable (S : Type*) {σ : Type*} [CommRing S] (s₁ s₂ : S) (f g : MvPolynomial σ S)

/-- First logarithmic derivative `(∂_i f) / f = (g ∂_i f) / (f * g)`. -/
noncomputable def biLogDeriv₁ (i : σ) : Localization.Away (f * g) :=
  IsLocalization.mk' _ (g * MvPolynomial.pderiv i f) ⟨f * g, Submonoid.mem_powers (f * g)⟩

/-- Definitional expansion of `WeylAlgebra.biLogDeriv₁`. -/
theorem biLogDeriv₁_def (i : σ) : biLogDeriv₁ S f g i =
    IsLocalization.mk' _ (g * MvPolynomial.pderiv i f) ⟨f * g, Submonoid.mem_powers _⟩ := by rfl

/-- Second logarithmic derivative `(∂_i g) / g = (f ∂_i g) / (f * g)`. -/
noncomputable def biLogDeriv₂ (i : σ) : Localization.Away (f * g) :=
  IsLocalization.mk' _ (f * MvPolynomial.pderiv i g) ⟨f * g, Submonoid.mem_powers (f * g)⟩

/-- Definitional expansion of `WeylAlgebra.biLogDeriv₂`. -/
theorem biLogDeriv₂_def (i : σ) : biLogDeriv₂ S f g i =
    IsLocalization.mk' _ (f * MvPolynomial.pderiv i g) ⟨f * g, Submonoid.mem_powers _⟩ := by rfl

private lemma away_mul_mk'_eq {h p q r : MvPolynomial σ S} (heq : p * q = h * r) :
    algebraMap (MvPolynomial σ S) (Localization.Away h) p *
      IsLocalization.mk' (Localization.Away h) q ⟨h, Submonoid.mem_powers h⟩ =
      algebraMap (MvPolynomial σ S) (Localization.Away h) r := by
  let sh : Submonoid.powers h := ⟨h, Submonoid.mem_powers h⟩
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply (IsLocalization.map_units (Localization.Away h) sh).mul_right_inj.mp
  change algebraMap _ _ h * _ = algebraMap _ _ h * _
  rw [IsLocalization.mk'_spec' _ _ sh, ← map_mul, heq]

private lemma isUnit_algebraMap_left_away_mul :
    IsUnit (algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) f) :=
  .of_mul_eq_one (IsLocalization.mk' _ g ⟨f * g, Submonoid.mem_powers _⟩)
    ((away_mul_mk'_eq S (by ring : f * g = (f * g) * 1)).trans (map_one _))

private lemma isUnit_algebraMap_right_away_mul :
    IsUnit (algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) g) :=
  .of_mul_eq_one (IsLocalization.mk' _ f ⟨f * g, Submonoid.mem_powers _⟩)
    ((away_mul_mk'_eq S (by ring : g * f = (f * g) * 1)).trans (map_one _))

private lemma algebraMap_f_mul_biLogDeriv₁ (i : σ) :
    algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) f * biLogDeriv₁ S f g i =
      algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) (MvPolynomial.pderiv i f) :=
  away_mul_mk'_eq S (by ring)

private lemma algebraMap_g_mul_biLogDeriv₂ (i : σ) :
    algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) g * biLogDeriv₂ S f g i =
      algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) (MvPolynomial.pderiv i g) :=
  away_mul_mk'_eq S (by ring)

private lemma locPderiv_unit_quot_comm {h p : MvPolynomial σ S}
    (hp : IsUnit (algebraMap (MvPolynomial σ S) (Localization.Away h) p))
    {v : σ → Localization.Away h}
    (hv : ∀ k : σ, algebraMap (MvPolynomial σ S) (Localization.Away h) p * v k =
      algebraMap (MvPolynomial σ S) (Localization.Away h) (MvPolynomial.pderiv k p))
    (i j : σ) : locPderiv S h i (v j) = locPderiv S h j (v i) := by
  apply (map_pow (algebraMap (MvPolynomial σ S) (Localization.Away h)) p 2 ▸
    hp.pow 2).mul_right_inj.mp
  have hsq : ∀ a b : σ, algebraMap _ _ (p ^ 2) * locPderiv S h a (v b) =
      algebraMap _ _ (p * MvPolynomial.pderiv a (MvPolynomial.pderiv b p) -
        MvPolynomial.pderiv b p * MvPolynomial.pderiv a p) := fun a b ↦ by
    have hleib : algebraMap _ _ p * locPderiv S h a (v b) +
        v b * algebraMap _ _ (MvPolynomial.pderiv a p) =
        algebraMap _ _ (MvPolynomial.pderiv a (MvPolynomial.pderiv b p)) := by
      simpa only [Derivation.leibniz, locPderiv_algebraMap, smul_eq_mul] using
        congrArg (locPderiv S h a) (hv b)
    rw [sq, map_mul, mul_assoc, eq_sub_of_add_eq hleib, mul_sub, ← map_mul, map_sub]
    congr 1; rw [← mul_assoc (algebraMap _ _ p) (v b), hv b, ← map_mul]
  rw [hsq i j, hsq j i, MvPolynomial.pderiv_comm i j p,
    mul_comm (MvPolynomial.pderiv j p) (MvPolynomial.pderiv i p)]

/-- Bi-twisted logarithmic connection on `Localization.Away (f * g)`. -/
noncomputable def biTwistedConn (i : σ) : Module.End S (Localization.Away (f * g)) where
  toFun u := locPderiv S (f * g) i u + s₁ • (u * biLogDeriv₁ S f g i) +
    s₂ • (u * biLogDeriv₂ S f g i)
  map_add' u v := by simp only [map_add, add_mul, smul_add]; abel
  map_smul' r u := by simp only [RingHom.id_apply, Derivation.map_smul, smul_mul_assoc,
    smul_comm s₁ r, smul_comm s₂ r, smul_add]

/-- Definitional expansion of `WeylAlgebra.biTwistedConn`. -/
theorem biTwistedConn_def (i : σ) (u : Localization.Away (f * g)) :
    biTwistedConn S s₁ s₂ f g i u = locPderiv S (f * g) i u +
      s₁ • (u * biLogDeriv₁ S f g i) + s₂ • (u * biLogDeriv₂ S f g i) := by rfl

/-- Evaluation of `WeylAlgebra.biTwistedConn`. -/
@[simp, grind =] theorem biTwistedConn_apply (i : σ) (u : Localization.Away (f * g)) :
    biTwistedConn S s₁ s₂ f g i u = locPderiv S (f * g) i u +
      s₁ • (u * biLogDeriv₁ S f g i) + s₂ • (u * biLogDeriv₂ S f g i) := by rfl

/-- Coordinate multiplications and `biTwistedConn S s₁ s₂ f g` form a Weyl pair. -/
theorem isWeylPair_biTwisted :
    IsWeylPair (fun i : σ ↦ LinearMap.mulLeft S
        (algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) (MvPolynomial.X i)))
      (biTwistedConn S s₁ s₂ f g) := by
  have hL := isWeylPair_localizationAway S (f * g)
  refine ⟨hL.1, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · ext u; simp only [mul_apply_eq_comp, biTwistedConn_apply, map_add, Derivation.leibniz,
      smul_eq_mul, Algebra.smul_def, Derivation.map_algebraMap]
    have h0 := LinearMap.congr_fun (hL.2.1 i j) u
    simp only [mul_apply_eq_comp, Derivation.coeFn_coe] at h0
    rw [h0, locPderiv_unit_quot_comm S (isUnit_algebraMap_left_away_mul S f g)
        (algebraMap_f_mul_biLogDeriv₁ S f g) i j,
      locPderiv_unit_quot_comm S (isUnit_algebraMap_right_away_mul S f g)
        (algebraMap_g_mul_biLogDeriv₂ S f g) i j]; ring
  · ext u; simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, biTwistedConn_apply,
      Derivation.leibniz, locPderiv_algebraMap, MvPolynomial.pderiv_X_of_ne hij.symm,
      map_zero, smul_eq_mul, Algebra.smul_def]; ring
  · ext u; simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.mulLeft_apply, biTwistedConn_apply, Derivation.leibniz, locPderiv_algebraMap,
      MvPolynomial.pderiv_X_self, map_one, smul_eq_mul, Algebra.smul_def]; ring

private noncomputable def biTwistedMulXEnd (i : σ) :
    Module.End S (BiTwistedLoc S σ s₁ s₂ f g) where
  toFun u := ⟨algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) (MvPolynomial.X i) * u.val⟩
  map_add' u v := BiTwistedLoc.ext (mul_add _ u.val v.val)
  map_smul' r u := BiTwistedLoc.ext (mul_smul_comm r _ u.val)

private noncomputable def biTwistedConnEnd (i : σ) :
    Module.End S (BiTwistedLoc S σ s₁ s₂ f g) where
  toFun u := ⟨biTwistedConn S s₁ s₂ f g i u.val⟩
  map_add' u v := BiTwistedLoc.ext (map_add (biTwistedConn S s₁ s₂ f g i) u.val v.val)
  map_smul' r u := BiTwistedLoc.ext ((biTwistedConn S s₁ s₂ f g i).map_smul r u.val)

variable (σ) in
/-- Canonical `S`-algebra homomorphism `WeylAlgebra S σ →ₐ[S] Module.End S (BiTwistedLoc ...)`. -/
noncomputable def toBiTwistedLocEndAlgHom :
    WeylAlgebra S σ →ₐ[S] Module.End S (BiTwistedLoc S σ s₁ s₂ f g) :=
  lift S ⟨(biTwistedMulXEnd S s₁ s₂ f g, biTwistedConnEnd S s₁ s₂ f g), by
    have hw := isWeylPair_biTwisted S s₁ s₂ f g
    exact ⟨fun i j ↦ LinearMap.ext fun u ↦ BiTwistedLoc.ext (LinearMap.congr_fun (hw.1 i j) u.val),
      fun i j ↦ LinearMap.ext fun u ↦ BiTwistedLoc.ext (LinearMap.congr_fun (hw.2.1 i j) u.val),
      fun _ _ h ↦ LinearMap.ext fun u ↦ BiTwistedLoc.ext (LinearMap.congr_fun (hw.2.2.1 h) u.val),
      fun i ↦ LinearMap.ext fun u ↦ BiTwistedLoc.ext (LinearMap.congr_fun (hw.2.2.2 i) u.val)⟩⟩

/-- Left `WeylAlgebra S σ`-scalar action on `BiTwistedLoc S σ s₁ s₂ f g`. -/
noncomputable instance instSMulWeylAlgebraBiTwistedLoc :
    SMul (WeylAlgebra S σ) (BiTwistedLoc S σ s₁ s₂ f g) :=
  ⟨fun w u ↦ toBiTwistedLocEndAlgHom S σ s₁ s₂ f g w u⟩

/-- Left `WeylAlgebra S σ`-module structure on `BiTwistedLoc S σ s₁ s₂ f g`. -/
noncomputable instance instModuleWeylAlgebraBiTwistedLoc :
    Module (WeylAlgebra S σ) (BiTwistedLoc S σ s₁ s₂ f g) :=
  Module.compHom (BiTwistedLoc S σ s₁ s₂ f g) (toBiTwistedLocEndAlgHom S σ s₁ s₂ f g).toRingHom

/-- Scalar tower compatibility `IsScalarTower R (WeylAlgebra S σ) (BiTwistedLoc S σ s₁ s₂ f g)`. -/
instance instIsScalarTowerBiTwistedLoc {R : Type*} [CommSemiring R] [Algebra R S] :
    IsScalarTower R (WeylAlgebra S σ) (BiTwistedLoc S σ s₁ s₂ f g) where
  smul_assoc r w u := by
    change toBiTwistedLocEndAlgHom S σ s₁ s₂ f g (r • w) u =
      r • toBiTwistedLocEndAlgHom S σ s₁ s₂ f g w u
    rw [← smul_one_smul S r w, map_smul, LinearMap.smul_apply, BiTwistedLoc.ext_iff,
      BiTwistedLoc.val_smul, BiTwistedLoc.val_smul, smul_one_smul]

variable {S s₁ s₂ f g}

/-- Applying `toBiTwistedLocEndAlgHom` agrees with the `WeylAlgebra S σ`-scalar action. -/
@[simp, grind =] theorem toBiTwistedLocEndAlgHom_apply (w : WeylAlgebra S σ)
    (u : BiTwistedLoc S σ s₁ s₂ f g) :
    toBiTwistedLocEndAlgHom S σ s₁ s₂ f g w u = w • u := by rfl

/-- Scalar action of `c : S` agrees with `algebraMap S (WeylAlgebra S σ) c`. -/
theorem weyl_scalar_smul_biTwistedLoc (c : S) (u : BiTwistedLoc S σ s₁ s₂ f g) :
    c • u = algebraMap S (WeylAlgebra S σ) c • u := by
  rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

/-- Underlying localized coefficient of `X S i • u` in `BiTwistedLoc S σ s₁ s₂ f g`. -/
@[simp, grind =] theorem val_X_smul_biTwistedLoc (i : σ) (u : BiTwistedLoc S σ s₁ s₂ f g) :
    (X S i • u).val =
      algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) (MvPolynomial.X i) * u.val := by
  change (toBiTwistedLocEndAlgHom S σ s₁ s₂ f g (X S i) u).val = _
  rw [toBiTwistedLocEndAlgHom, lift_X]; rfl

/-- Underlying localized coefficient of `D S i • u` in `BiTwistedLoc S σ s₁ s₂ f g`. -/
@[simp, grind =] theorem val_D_smul_biTwistedLoc (i : σ) (u : BiTwistedLoc S σ s₁ s₂ f g) :
    (D S i • u).val = locPderiv S (f * g) i u.val + s₁ • (u.val * biLogDeriv₁ S f g i) +
      s₂ • (u.val * biLogDeriv₂ S f g i) := by
  change (toBiTwistedLocEndAlgHom S σ s₁ s₂ f g (D S i) u).val = _
  rw [toBiTwistedLocEndAlgHom, lift_D]; rfl

/-- Underlying localized coefficient of `ofMvPolynomialX S σ p • u` in `BiTwistedLoc`. -/
@[simp, grind =] theorem val_ofMvPolynomialX_smul_biTwistedLoc (p : MvPolynomial σ S)
    (u : BiTwistedLoc S σ s₁ s₂ f g) :
    (ofMvPolynomialX S σ p • u).val =
      algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) p * u.val := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [ofMvPolynomialX_C, ← weyl_scalar_smul_biTwistedLoc, BiTwistedLoc.val_smul,
      ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply S (MvPolynomial σ S) (Localization.Away (f * g)),
      Algebra.smul_def]
  | add _ _ ih₁ ih₂ => rw [map_add, add_smul, BiTwistedLoc.val_add, ih₁, ih₂, map_add, add_mul]
  | mul_X p i ih => rw [mul_comm p (MvPolynomial.X i), map_mul, ofMvPolynomialX_X, mul_smul,
      val_X_smul_biTwistedLoc, ih, map_mul, mul_assoc]

/-- Quotient-rule formula for `D S i` acting on `⟨h / (f * g)^k⟩` in `BiTwistedLoc`. -/
theorem val_D_smul_biTwistedLoc_mk'_pow (i : σ) (h : MvPolynomial σ S) (k : ℕ) :
    (D S i • (⟨IsLocalization.mk' (Localization.Away (f * g)) h
      ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩⟩ :
        BiTwistedLoc S σ s₁ s₂ f g)).val =
      IsLocalization.mk' (Localization.Away (f * g))
        ((f * g) * MvPolynomial.pderiv i h + s₁ • (h * (g * MvPolynomial.pderiv i f)) +
          s₂ • (h * (f * MvPolynomial.pderiv i g)) - k • (h * MvPolynomial.pderiv i (f * g)))
        ⟨(f * g) ^ (k + 1), pow_mem (Submonoid.mem_powers (f * g)) (k + 1)⟩ := by
  let L := Localization.Away (f * g)
  let sk : Submonoid.powers (f * g) := ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers _) k⟩
  let sk' : Submonoid.powers (f * g) := ⟨(f * g) ^ k, k, rfl⟩
  let sk1 : Submonoid.powers (f * g) :=
    ⟨(f * g) ^ (k + 1), pow_mem (Submonoid.mem_powers _) (k + 1)⟩
  let sk1' : Submonoid.powers (f * g) := ⟨(f * g) ^ (k + 1), k + 1, rfl⟩
  let s1 : Submonoid.powers (f * g) := ⟨f * g, Submonoid.mem_powers _⟩
  rw [val_D_smul_biTwistedLoc]
  change locPderiv S (f * g) i (IsLocalization.mk' L h sk') +
    s₁ • (IsLocalization.mk' L h sk * biLogDeriv₁ S f g i) +
    s₂ • (IsLocalization.mk' L h sk * biLogDeriv₂ S f g i) = _
  rw [locPderiv_mk'_pow, biLogDeriv₁_def, biLogDeriv₂_def]
  apply (IsLocalization.map_units L sk1).mul_right_inj.mp
  change algebraMap _ L ((f * g) ^ (k + 1)) * _ = algebraMap _ L ((f * g) ^ (k + 1)) * _
  rw [mul_add, mul_add, IsLocalization.mk'_spec' L _ sk1, IsLocalization.mk'_spec' L _ sk1',
    mul_smul_comm, mul_smul_comm]
  have hmul : ∀ q : MvPolynomial σ S, algebraMap _ L ((f * g) ^ (k + 1)) *
      (IsLocalization.mk' L h sk * IsLocalization.mk' L q s1) =
      algebraMap _ L (h * q) := fun q ↦ by
    rw [show algebraMap _ L ((f * g) ^ (k + 1)) *
        (IsLocalization.mk' L h sk * IsLocalization.mk' L q s1) =
        (algebraMap _ L ((f * g) ^ k) * IsLocalization.mk' L h sk) *
          (algebraMap _ L (f * g) * IsLocalization.mk' L q s1) by rw [pow_succ', map_mul]; ring,
      IsLocalization.mk'_spec' L h sk, IsLocalization.mk'_spec' L q s1, ← map_mul]
  have hsmul : ∀ (s : S) (q : MvPolynomial σ S), s • algebraMap (MvPolynomial σ S) L q =
      algebraMap _ L (s • q) := fun s q ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply S (MvPolynomial σ S),
      ← RingHom.map_mul]
  rw [hmul, hmul, hsmul, hsmul, map_sub, map_sub, map_add, map_add]; abel

variable (S σ f g) in
/-- At `(s₁, s₂) = (0, 0)`, `BiTwistedLoc S σ 0 0 f g ≃ₗ Localization.Away (f * g)`. -/
noncomputable def biTwistedLocZeroLinearEquiv :
    BiTwistedLoc S σ (0 : S) (0 : S) f g ≃ₗ[WeylAlgebra S σ] Localization.Away (f * g) where
  toFun u := u.val; invFun x := ⟨x⟩; left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' w u := by
    change (w • u).val = w • u.val
    induction w using induction_on generalizing u with
    | halg r => rw [← weyl_scalar_smul_biTwistedLoc, Algebra.algebraMap_eq_smul_one, smul_assoc,
        one_smul, BiTwistedLoc.val_smul]
    | hX _ | hD _ => simp
    | hadd _ _ ih₁ ih₂ => rw [add_smul, BiTwistedLoc.val_add, ih₁, ih₂, add_smul]
    | hmul _ _ ih₁ ih₂ => rw [mul_smul, ih₁, ih₂, mul_smul]

/-- Forward application of `biTwistedLocZeroLinearEquiv`. -/
@[simp, grind =] theorem biTwistedLocZeroLinearEquiv_apply
    (u : BiTwistedLoc S σ (0 : S) (0 : S) f g) :
    biTwistedLocZeroLinearEquiv S σ f g u = u.val := by rfl

/-- Inverse application of `biTwistedLocZeroLinearEquiv`. -/
@[simp, grind =] theorem biTwistedLocZeroLinearEquiv_symm_apply (x : Localization.Away (f * g)) :
    (biTwistedLocZeroLinearEquiv S σ f g).symm x = ⟨x⟩ := by rfl

end BiTwistedConnection

section BiTwistedFunctorialityAndShifts

variable {S σ : Type*} [CommRing S]

private lemma ringHom_locPderiv {R : Type*} [CommRing R] (φ : R →+* S) {a : MvPolynomial σ R}
    {b : MvPolynomial σ S} (ψ : Localization.Away a →+* Localization.Away b)
    (hψ : ∀ p : MvPolynomial σ R, ψ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.map φ p))
    (i : σ) (z : Localization.Away a) : ψ (locPderiv R a i z) = locPderiv S b i (ψ z) := by
  let _ : MulAction (Localization.Away a) (Localization.Away b) := MulAction.compHom _ ψ.toMonoidHom
  exact congrFun (IsLocalization.eq_of_leibniz (Submonoid.powers a)
    (δ₁ := fun x ↦ ψ (locPderiv R a i x)) (δ₂ := fun x ↦ locPderiv S b i (ψ x))
    (fun _ _ ↦ by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun _ _ ↦ by rw [map_mul, Derivation.leibniz]; rfl)
    (fun p ↦ by rw [locPderiv_algebraMap, hψ, hψ, locPderiv_algebraMap, MvPolynomial.pderiv_map])) z

private lemma ringHom_smul {R : Type*} [CommRing R] (φ : R →+* S) {a : MvPolynomial σ R}
    {b : MvPolynomial σ S} (ψ : Localization.Away a →+* Localization.Away b)
    (hψ : ∀ p : MvPolynomial σ R, ψ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.map φ p))
    (r : R) (z : Localization.Away a) : ψ (r • z) = φ r • ψ z := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul,
    IsScalarTower.algebraMap_apply R (MvPolynomial σ R), MvPolynomial.algebraMap_eq, hψ,
    MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply S (MvPolynomial σ S)]

private lemma biTwisted_ringHom_weylSMul {R : Type*} [CommRing R] (φ : R →+* S)
    {s₁ s₂ : R} {s₁' s₂' : S} {f g : MvPolynomial σ R} {f' g' : MvPolynomial σ S}
    (ψ : Localization.Away (f * g) →+* Localization.Away (f' * g'))
    (hψ : ∀ p : MvPolynomial σ R, ψ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.map φ p))
    (hd : ∀ i : σ, φ s₁ • ψ (biLogDeriv₁ R f g i) + φ s₂ • ψ (biLogDeriv₂ R f g i) =
      s₁' • biLogDeriv₁ S f' g' i + s₂' • biLogDeriv₂ S f' g' i)
    (P : WeylAlgebra R σ) (u : BiTwistedLoc R σ s₁ s₂ f g) :
    (⟨ψ (P • u).val⟩ : BiTwistedLoc S σ s₁' s₂' f' g') =
      WeylAlgebra.mapScalars φ P • ⟨ψ u.val⟩ := by
  induction P using induction_on generalizing u with
  | halg r => ext; rw [← weyl_scalar_smul_biTwistedLoc, WeylAlgebra.mapScalars_algebraMap,
      ← weyl_scalar_smul_biTwistedLoc, BiTwistedLoc.val_smul, BiTwistedLoc.val_smul,
      ringHom_smul φ ψ hψ]
  | hX i => ext; rw [val_X_smul_biTwistedLoc, WeylAlgebra.mapScalars_X, val_X_smul_biTwistedLoc,
      map_mul, hψ, MvPolynomial.map_X]
  | hD i => ext; rw [val_D_smul_biTwistedLoc, WeylAlgebra.mapScalars_D, val_D_smul_biTwistedLoc,
      map_add, map_add, ringHom_locPderiv φ ψ hψ, ringHom_smul φ ψ hψ, ringHom_smul φ ψ hψ,
      map_mul, map_mul, ← mul_smul_comm, ← mul_smul_comm, ← mul_smul_comm, ← mul_smul_comm,
      add_assoc, add_assoc, ← mul_add, ← mul_add, hd i]
  | hadd _ _ ih₁ ih₂ =>
    ext; rw [add_smul, BiTwistedLoc.val_add, map_add, map_add, add_smul, BiTwistedLoc.val_add,
      ← BiTwistedLoc.ext_iff.mp (ih₁ u), ← BiTwistedLoc.ext_iff.mp (ih₂ u)]
  | hmul _ _ ih₁ ih₂ => rw [mul_smul, ih₁, ih₂, map_mul, mul_smul]

private noncomputable def biAwayMap {R : Type*} [CommRing R] (φ : R →+* S)
    (f g : MvPolynomial σ R) :
    Localization.Away (f * g) →+*
      Localization.Away (MvPolynomial.map φ f * MvPolynomial.map φ g) :=
  IsLocalization.map (M := Submonoid.powers (f * g))
    (T := Submonoid.powers (MvPolynomial.map φ f * MvPolynomial.map φ g))
    (Localization.Away (MvPolynomial.map φ f * MvPolynomial.map φ g)) (MvPolynomial.map φ)
    (Submonoid.powers_le.mpr (show MvPolynomial.map φ (f * g) ∈ _ by
      rw [map_mul]; exact Submonoid.mem_powers _))

private lemma biAwayMap_algebraMap {R : Type*} [CommRing R] (φ : R →+* S)
    (f g p : MvPolynomial σ R) :
    biAwayMap φ f g (algebraMap _ (Localization.Away (f * g)) p) =
      algebraMap _ (Localization.Away (MvPolynomial.map φ f * MvPolynomial.map φ g))
        (MvPolynomial.map φ p) :=
  IsLocalization.map_eq (M := Submonoid.powers (f * g))
    (T := Submonoid.powers (MvPolynomial.map φ f * MvPolynomial.map φ g)) _ p

/-- Functorial scalar-change additive map on `BiTwistedLoc` along `φ : R →+* S`. -/
noncomputable def BiTwistedLoc.mapScalars {R : Type*} [CommRing R] (φ : R →+* S) {s₁ s₂ : R}
    {f g : MvPolynomial σ R} :
    BiTwistedLoc R σ s₁ s₂ f g →+
      BiTwistedLoc S σ (φ s₁) (φ s₂) (MvPolynomial.map φ f) (MvPolynomial.map φ g) where
  toFun u := ⟨biAwayMap φ f g u.val⟩
  map_zero' := BiTwistedLoc.ext (map_zero _)
  map_add' u v := BiTwistedLoc.ext (map_add _ u.val v.val)

/-- Underlying localized coefficient of `BiTwistedLoc.mapScalars φ ⟨1⟩` is `1`. -/
@[simp, grind =] theorem BiTwistedLoc.val_mapScalars_one {R : Type*} [CommRing R]
    (φ : R →+* S) {s₁ s₂ : R} {f g : MvPolynomial σ R} :
    (BiTwistedLoc.mapScalars φ (⟨1⟩ : BiTwistedLoc R σ s₁ s₂ f g)).val = 1 :=
  map_one (biAwayMap φ f g)

/-- Underlying localized coefficient of `BiTwistedLoc.mapScalars φ` on `⟨algebraMap _ _ p⟩`. -/
@[simp, grind =] theorem BiTwistedLoc.val_mapScalars_algebraMap {R : Type*} [CommRing R]
    (φ : R →+* S) {s₁ s₂ : R} {f g : MvPolynomial σ R} (p : MvPolynomial σ R) :
    (BiTwistedLoc.mapScalars φ (⟨algebraMap _ _ p⟩ : BiTwistedLoc R σ s₁ s₂ f g)).val =
      algebraMap _ _ (MvPolynomial.map φ p) := biAwayMap_algebraMap φ f g p

/-- Underlying localized coefficient of `BiTwistedLoc.mapScalars φ` on `⟨h / (f * g)⟩`. -/
@[simp, grind =] theorem BiTwistedLoc.val_mapScalars_mk' {R : Type*} [CommRing R]
    (φ : R →+* S) {s₁ s₂ : R} {f g : MvPolynomial σ R} (h : MvPolynomial σ R) :
    (BiTwistedLoc.mapScalars φ (⟨IsLocalization.mk' (Localization.Away (f * g)) h
      ⟨f * g, Submonoid.mem_powers (f * g)⟩⟩ : BiTwistedLoc R σ s₁ s₂ f g)).val =
      IsLocalization.mk' (Localization.Away (MvPolynomial.map φ f * MvPolynomial.map φ g))
        (MvPolynomial.map φ h)
        ⟨_, Submonoid.mem_powers (MvPolynomial.map φ f * MvPolynomial.map φ g)⟩ := by
  let s1 : Submonoid.powers (f * g) := ⟨f * g, Submonoid.mem_powers _⟩
  let s1' : Submonoid.powers (MvPolynomial.map φ f * MvPolynomial.map φ g) :=
    ⟨_, Submonoid.mem_powers _⟩
  refine (IsLocalization.map_units _ s1').mul_right_inj.mp ?_
  calc algebraMap _ _ s1'.1 * biAwayMap φ f g (IsLocalization.mk' _ h s1)
      = biAwayMap φ f g (algebraMap _ _ (f * g) * IsLocalization.mk' _ h s1) := by
          rw [map_mul (biAwayMap φ f g), biAwayMap_algebraMap, map_mul (MvPolynomial.map φ)]
    _ = algebraMap _ _ (MvPolynomial.map φ h) := by
          rw [IsLocalization.mk'_spec' _ h s1, biAwayMap_algebraMap]
    _ = _ := (IsLocalization.mk'_spec' _ _ s1').symm

/-- Underlying localized coefficient of `BiTwistedLoc.mapScalars φ` on `⟨h / (f * g)^k⟩`. -/
@[simp, grind =] theorem BiTwistedLoc.val_mapScalars_mk'_pow {R : Type*} [CommRing R]
    (φ : R →+* S) {s₁ s₂ : R} {f g : MvPolynomial σ R} (h : MvPolynomial σ R) (k : ℕ) :
    (BiTwistedLoc.mapScalars φ (⟨IsLocalization.mk' (Localization.Away (f * g)) h
      ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩⟩ :
        BiTwistedLoc R σ s₁ s₂ f g)).val =
      IsLocalization.mk' (Localization.Away (MvPolynomial.map φ f * MvPolynomial.map φ g))
        (MvPolynomial.map φ h) ⟨_ ^ k,
          pow_mem (Submonoid.mem_powers (MvPolynomial.map φ f * MvPolynomial.map φ g)) k⟩ := by
  let sk : Submonoid.powers (f * g) := ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers _) k⟩
  let sk' : Submonoid.powers (MvPolynomial.map φ f * MvPolynomial.map φ g) :=
    ⟨_ ^ k, pow_mem (Submonoid.mem_powers _) k⟩
  refine (IsLocalization.map_units _ sk').mul_right_inj.mp ?_
  calc algebraMap _ _ sk'.1 * biAwayMap φ f g (IsLocalization.mk' _ h sk)
      = biAwayMap φ f g (algebraMap _ _ ((f * g) ^ k) * IsLocalization.mk' _ h sk) := by
          rw [map_mul (biAwayMap φ f g), biAwayMap_algebraMap, map_pow (MvPolynomial.map φ),
            map_mul (MvPolynomial.map φ)]
    _ = algebraMap _ _ (MvPolynomial.map φ h) := by
          rw [IsLocalization.mk'_spec' _ h sk, biAwayMap_algebraMap]
    _ = _ := (IsLocalization.mk'_spec' _ _ sk').symm

/-- `BiTwistedLoc.mapScalars φ` is injective whenever `φ : R →+* S` is injective. -/
theorem BiTwistedLoc.mapScalars_injective {R : Type*} [CommRing R] {φ : R →+* S}
    (hφ : Function.Injective φ) {s₁ s₂ : R} {f g : MvPolynomial σ R} :
    Function.Injective (BiTwistedLoc.mapScalars φ (s₁ := s₁) (s₂ := s₂) (f := f) (g := g)) := by
  refine (injective_iff_map_eq_zero (BiTwistedLoc.mapScalars φ)).mpr fun u hu ↦ ?_
  obtain ⟨⟨p, y⟩, hpy⟩ := IsLocalization.mk'_surjective (Submonoid.powers (f * g)) u.val
  rcases y with ⟨_, k, rfl⟩
  have hu' : u = ⟨IsLocalization.mk' _ p ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers _) k⟩⟩ :=
    BiTwistedLoc.ext hpy.symm
  rw [hu'] at hu ⊢
  have h0 := congrArg BiTwistedLoc.val hu
  rw [BiTwistedLoc.val_mapScalars_mk'_pow, BiTwistedLoc.val_zero,
    IsLocalization.mk'_eq_zero_iff] at h0
  rcases h0 with ⟨⟨_, l, rfl⟩, hmp⟩
  change ((MvPolynomial.map φ f * MvPolynomial.map φ g) ^ l) * MvPolynomial.map φ p = 0 at hmp
  have hmp' : MvPolynomial.map φ ((f * g) ^ l * p) = MvPolynomial.map φ 0 := by
    simpa only [map_mul, map_pow, map_zero] using hmp
  ext; rw [BiTwistedLoc.val_zero, IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨(f * g) ^ l, pow_mem (Submonoid.mem_powers (f * g)) l⟩,
    MvPolynomial.map_injective φ hφ hmp'⟩

/-- `BiTwistedLoc.mapScalars φ` intertwines Weyl algebra actions along
`WeylAlgebra.mapScalars φ`. -/
theorem BiTwistedLoc.mapScalars_weylSMul {R : Type*} [CommRing R] (φ : R →+* S) {s₁ s₂ : R}
    {f g : MvPolynomial σ R} (P : WeylAlgebra R σ) (u : BiTwistedLoc R σ s₁ s₂ f g) :
    BiTwistedLoc.mapScalars φ (P • u) =
      WeylAlgebra.mapScalars φ P • BiTwistedLoc.mapScalars φ u :=
  biTwisted_ringHom_weylSMul φ (biAwayMap φ f g) (biAwayMap_algebraMap φ f g) (fun i ↦ by
    have hd1 : biAwayMap φ f g (biLogDeriv₁ R f g i) =
        biLogDeriv₁ S (MvPolynomial.map φ f) (MvPolynomial.map φ g) i :=
      (isUnit_algebraMap_left_away_mul S (MvPolynomial.map φ f)
        (MvPolynomial.map φ g)).mul_right_inj.mp (by
        calc algebraMap _ _ (MvPolynomial.map φ f) * biAwayMap φ f g (biLogDeriv₁ R f g i)
            = biAwayMap φ f g (algebraMap _ _ f * biLogDeriv₁ R f g i) := by
                rw [map_mul, biAwayMap_algebraMap]
          _ = _ := by rw [algebraMap_f_mul_biLogDeriv₁, biAwayMap_algebraMap,
                ← MvPolynomial.pderiv_map, ← algebraMap_f_mul_biLogDeriv₁])
    have hd2 : biAwayMap φ f g (biLogDeriv₂ R f g i) =
        biLogDeriv₂ S (MvPolynomial.map φ f) (MvPolynomial.map φ g) i :=
      (isUnit_algebraMap_right_away_mul S (MvPolynomial.map φ f)
        (MvPolynomial.map φ g)).mul_right_inj.mp (by
        calc algebraMap _ _ (MvPolynomial.map φ g) * biAwayMap φ f g (biLogDeriv₂ R f g i)
            = biAwayMap φ f g (algebraMap _ _ g * biLogDeriv₂ R f g i) := by
                rw [map_mul, biAwayMap_algebraMap]
          _ = _ := by rw [algebraMap_g_mul_biLogDeriv₂, biAwayMap_algebraMap,
                ← MvPolynomial.pderiv_map, ← algebraMap_g_mul_biLogDeriv₂])
    rw [hd1, hd2]) P u

/-- Canonical `WeylAlgebra S σ`-linear congruence isomorphism on `BiTwistedLoc`. -/
noncomputable def BiTwistedLoc.congr {s₁ s₁' s₂ s₂' : S} (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂')
    {f f' g g' : MvPolynomial σ S} (hf : f = f') (hg : g = g') :
    BiTwistedLoc S σ s₁ s₂ f g ≃ₗ[WeylAlgebra S σ] BiTwistedLoc S σ s₁' s₂' f' g' :=
  hs₁ ▸ hs₂ ▸ hf ▸ hg ▸ LinearEquiv.refl (WeylAlgebra S σ) (BiTwistedLoc S σ s₁ s₂ f g)

/-- Definitional expansion of `WeylAlgebra.BiTwistedLoc.congr`. -/
theorem BiTwistedLoc.congr_def {s₁ s₁' s₂ s₂' : S} (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂')
    {f f' g g' : MvPolynomial σ S} (hf : f = f') (hg : g = g') :
    BiTwistedLoc.congr hs₁ hs₂ hf hg =
      (hs₁ ▸ hs₂ ▸ hf ▸ hg ▸ LinearEquiv.refl (WeylAlgebra S σ) (BiTwistedLoc S σ s₁ s₂ f g)) := by
  rfl

/-- Congruence `BiTwistedLoc.congr rfl rfl rfl rfl` acts as the identity. -/
@[simp, grind =] theorem BiTwistedLoc.congr_rfl (s₁ s₂ : S) (f g : MvPolynomial σ S)
    (u : BiTwistedLoc S σ s₁ s₂ f g) :
    BiTwistedLoc.congr (rfl : s₁ = s₁) (rfl : s₂ = s₂) (rfl : f = f) (rfl : g = g) u = u := by rfl

/-- Action of `BiTwistedLoc.congr` on polynomial elements. -/
theorem BiTwistedLoc.congr_algebraMap {s₁ s₁' s₂ s₂' : S} (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂')
    {f f' g g' : MvPolynomial σ S} (hf : f = f') (hg : g = g') (p : MvPolynomial σ S) :
    BiTwistedLoc.congr hs₁ hs₂ hf hg ⟨algebraMap _ _ p⟩ = ⟨algebraMap _ _ p⟩ := by
  subst hs₁; subst hs₂; subst hf; subst hg; rfl

/-- Action of `BiTwistedLoc.congr` on fractions `⟨h / (f * g)⟩`. -/
theorem BiTwistedLoc.congr_mk' {s₁ s₁' s₂ s₂' : S} (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂')
    {f f' g g' : MvPolynomial σ S} (hf : f = f') (hg : g = g') (h : MvPolynomial σ S) :
    BiTwistedLoc.congr hs₁ hs₂ hf hg
        ⟨IsLocalization.mk' _ h ⟨f * g, Submonoid.mem_powers (f * g)⟩⟩ =
      ⟨IsLocalization.mk' _ h ⟨f' * g', Submonoid.mem_powers (f' * g')⟩⟩ := by
  subst hs₁; subst hs₂; subst hf; subst hg; rfl

/-- Action of `BiTwistedLoc.congr` on higher-pole fractions `⟨h / (f * g)^k⟩`. -/
theorem BiTwistedLoc.congr_mk'_pow {s₁ s₁' s₂ s₂' : S} (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂')
    {f f' g g' : MvPolynomial σ S} (hf : f = f') (hg : g = g') (h : MvPolynomial σ S) (k : ℕ) :
    BiTwistedLoc.congr hs₁ hs₂ hf hg
        ⟨IsLocalization.mk' _ h ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩⟩ =
      ⟨IsLocalization.mk' _ h ⟨(f' * g') ^ k, pow_mem (Submonoid.mem_powers (f' * g')) k⟩⟩ := by
  subst hs₁; subst hs₂; subst hf; subst hg; rfl

private lemma biTwisted_algHom_weylSMul {s₁ s₂ s₁' s₂' : S} {f g f' g' : MvPolynomial σ S}
    (ψ : Localization.Away (f * g) →ₐ[MvPolynomial σ S] Localization.Away (f' * g'))
    (hd : ∀ i : σ, s₁ • ψ (biLogDeriv₁ S f g i) + s₂ • ψ (biLogDeriv₂ S f g i) =
      s₁' • biLogDeriv₁ S f' g' i + s₂' • biLogDeriv₂ S f' g' i)
    (w : WeylAlgebra S σ) (u : BiTwistedLoc S σ s₁ s₂ f g) :
    (⟨ψ (w • u).val⟩ : BiTwistedLoc S σ s₁' s₂' f' g') = w • ⟨ψ u.val⟩ := by
  simpa only [WeylAlgebra.mapScalars_id, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] using
    biTwisted_ringHom_weylSMul (RingHom.id S) ψ.toRingHom
      (fun p ↦ by rw [MvPolynomial.map_id]; exact ψ.commutes p)
      (fun i ↦ by
        simpa only [RingHom.id_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hd i)
      w u

private noncomputable def awayEqAlgEquiv {a b : MvPolynomial σ S} (hab : a = b) :
    Localization.Away a ≃ₐ[MvPolynomial σ S] Localization.Away b :=
  hab ▸ AlgEquiv.refl

/-- Factor-swap `WeylAlgebra S σ`-linear equivalence exchanging `(s₁, f)` and `(s₂, g)`. -/
noncomputable def BiTwistedLoc.swapLinearEquiv (s₁ s₂ : S) (f g : MvPolynomial σ S) :
    BiTwistedLoc S σ s₁ s₂ f g ≃ₗ[WeylAlgebra S σ] BiTwistedLoc S σ s₂ s₁ g f where
  toFun u := ⟨awayEqAlgEquiv (mul_comm f g) u.val⟩
  invFun v := ⟨(awayEqAlgEquiv (mul_comm f g)).symm v.val⟩
  left_inv u := BiTwistedLoc.ext ((awayEqAlgEquiv (mul_comm f g)).symm_apply_apply u.val)
  right_inv v := BiTwistedLoc.ext ((awayEqAlgEquiv (mul_comm f g)).apply_symm_apply v.val)
  map_add' u v := BiTwistedLoc.ext (map_add (awayEqAlgEquiv (mul_comm f g)) u.val v.val)
  map_smul' := biTwisted_algHom_weylSMul (awayEqAlgEquiv (mul_comm f g)).toAlgHom fun i ↦ by
    let e := awayEqAlgEquiv (mul_comm f g)
    have hd1 : e (biLogDeriv₁ S f g i) = biLogDeriv₂ S g f i :=
      (isUnit_algebraMap_right_away_mul S g f).mul_right_inj.mp (by
        calc algebraMap _ _ f * e (biLogDeriv₁ S f g i)
            = e (algebraMap _ _ f * biLogDeriv₁ S f g i) := by rw [map_mul e, e.commutes]
          _ = _ := by rw [algebraMap_f_mul_biLogDeriv₁, e.commutes, ← algebraMap_g_mul_biLogDeriv₂])
    have hd2 : e (biLogDeriv₂ S f g i) = biLogDeriv₁ S g f i :=
      (isUnit_algebraMap_left_away_mul S g f).mul_right_inj.mp (by
        calc algebraMap _ _ g * e (biLogDeriv₂ S f g i)
            = e (algebraMap _ _ g * biLogDeriv₂ S f g i) := by rw [map_mul e, e.commutes]
          _ = _ := by rw [algebraMap_g_mul_biLogDeriv₂, e.commutes, ← algebraMap_f_mul_biLogDeriv₁])
    change s₁ • e _ + s₂ • e _ = _; rw [hd1, hd2, add_comm]

/-- `BiTwistedLoc.swapLinearEquiv` fixes polynomial elements `⟨algebraMap _ _ p⟩`. -/
@[simp, grind =] theorem BiTwistedLoc.swapLinearEquiv_algebraMap (s₁ s₂ : S)
    (f g p : MvPolynomial σ S) :
    BiTwistedLoc.swapLinearEquiv s₁ s₂ f g ⟨algebraMap _ _ p⟩ = ⟨algebraMap _ _ p⟩ :=
  BiTwistedLoc.ext ((awayEqAlgEquiv (mul_comm f g)).commutes p)

/-- The inverse of `BiTwistedLoc.swapLinearEquiv s₁ s₂ f g` is `swapLinearEquiv s₂ s₁ g f`. -/
@[simp, grind =] theorem BiTwistedLoc.swapLinearEquiv_symm (s₁ s₂ : S)
    (f g : MvPolynomial σ S) :
    (BiTwistedLoc.swapLinearEquiv s₁ s₂ f g).symm = BiTwistedLoc.swapLinearEquiv s₂ s₁ g f := by
  have he : (awayEqAlgEquiv (mul_comm f g)).symm.toAlgHom =
      (awayEqAlgEquiv (mul_comm g f)).toAlgHom :=
    IsLocalization.algHom_ext (Submonoid.powers (g * f))
      (AlgHom.ext fun p ↦ ((awayEqAlgEquiv (mul_comm f g)).symm.commutes _).trans
        ((awayEqAlgEquiv (mul_comm g f)).commutes _).symm)
  ext v; exact AlgHom.congr_fun he v.val

/-- Unit reduction `BiTwistedLoc S σ s₁ s₂ f 1 ≃ₗ[WeylAlgebra S σ] TwistedLoc S σ s₁ f`. -/
noncomputable def BiTwistedLoc.unitRightLinearEquiv (s₁ s₂ : S) (f : MvPolynomial σ S) :
    BiTwistedLoc S σ s₁ s₂ f 1 ≃ₗ[WeylAlgebra S σ] TwistedLoc S σ s₁ f where
  toFun u := ⟨awayEqAlgEquiv (mul_one f) u.val⟩
  invFun v := ⟨(awayEqAlgEquiv (mul_one f)).symm v.val⟩
  left_inv u := BiTwistedLoc.ext ((awayEqAlgEquiv (mul_one f)).symm_apply_apply u.val)
  right_inv v := TwistedLoc.ext ((awayEqAlgEquiv (mul_one f)).apply_symm_apply v.val)
  map_add' u v := TwistedLoc.ext (map_add (awayEqAlgEquiv (mul_one f)) u.val v.val)
  map_smul' w u := by
    let e := awayEqAlgEquiv (mul_one f)
    have hc : ∀ p, e.toRingHom (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.map (.id S) p) :=
      fun p ↦ by rw [MvPolynomial.map_id]; exact e.commutes p
    change (⟨e (w • u).val⟩ : TwistedLoc S σ s₁ f) = w • ⟨e u.val⟩
    induction w using induction_on generalizing u with
    | halg r => ext; rw [← weyl_scalar_smul_biTwistedLoc, ← weyl_scalar_smul_eq,
        BiTwistedLoc.val_smul, TwistedLoc.val_smul]; exact ringHom_smul (.id S) e.toRingHom hc r _
    | hX i => ext; rw [val_X_smul_biTwistedLoc, val_X_smul_twistedLoc, map_mul e, e.commutes]
    | hD i =>
      let sf : Submonoid.powers f := ⟨f, Submonoid.mem_powers f⟩
      have hd1 : e (biLogDeriv₁ S f 1 i) = logDeriv S σ f i :=
        (IsLocalization.map_units (Localization.Away f) sf).mul_right_inj.mp (by
          calc algebraMap _ _ f * e (biLogDeriv₁ S f 1 i)
              = e (algebraMap _ _ f * biLogDeriv₁ S f 1 i) := by rw [map_mul e, e.commutes]
            _ = algebraMap _ _ f * logDeriv S σ f i := by
                rw [algebraMap_f_mul_biLogDeriv₁, e.commutes, logDeriv_def]
                exact (IsLocalization.mk'_spec' (Localization.Away f) _ sf).symm)
      have hd2 : biLogDeriv₂ S f 1 i = 0 := by
        rw [biLogDeriv₂_def, MvPolynomial.pderiv_one, mul_zero, IsLocalization.mk'_zero]
      ext; rw [val_D_smul_biTwistedLoc, val_D_smul_twistedLoc, hd2, mul_zero, smul_zero, add_zero,
        map_add e, show e (locPderiv S (f * 1) i u.val) = locPderiv S f i (e u.val) from
          ringHom_locPderiv (.id S) e.toRingHom hc i u.val,
        show e (s₁ • (u.val * biLogDeriv₁ S f 1 i)) = s₁ • e (u.val * biLogDeriv₁ S f 1 i) from
          ringHom_smul (.id S) e.toRingHom hc s₁ _, map_mul e, hd1,
        mul_comm (e u.val) (logDeriv S σ f i)]
    | hadd _ _ ih₁ ih₂ =>
      ext; rw [add_smul, BiTwistedLoc.val_add, map_add e, add_smul, TwistedLoc.val_add,
        ← TwistedLoc.ext_iff.mp (ih₁ u), ← TwistedLoc.ext_iff.mp (ih₂ u)]
    | hmul _ _ ih₁ ih₂ => rw [mul_smul, ih₁, ih₂, mul_smul]

/-- `BiTwistedLoc.unitRightLinearEquiv` fixes polynomial elements `⟨algebraMap _ _ p⟩`. -/
@[simp, grind =] theorem BiTwistedLoc.unitRightLinearEquiv_algebraMap (s₁ s₂ : S)
    (f p : MvPolynomial σ S) :
    BiTwistedLoc.unitRightLinearEquiv s₁ s₂ f ⟨algebraMap _ _ p⟩ = ⟨algebraMap _ _ p⟩ :=
  TwistedLoc.ext ((awayEqAlgEquiv (mul_one f)).commutes p)

/-- `(BiTwistedLoc.unitRightLinearEquiv).symm` fixes polynomial elements `⟨algebraMap _ _ p⟩`. -/
@[simp, grind =] theorem BiTwistedLoc.unitRightLinearEquiv_symm_algebraMap (s₁ s₂ : S)
    (f p : MvPolynomial σ S) :
    (BiTwistedLoc.unitRightLinearEquiv s₁ s₂ f).symm ⟨algebraMap _ _ p⟩ = ⟨algebraMap _ _ p⟩ :=
  BiTwistedLoc.ext ((awayEqAlgEquiv (mul_one f)).symm.commutes p)

private lemma away_pow_mul_mk'_pow_eq_one {h p q : MvPolynomial σ S} (hpq : p * q = h) (k : ℕ) :
    algebraMap (MvPolynomial σ S) (Localization.Away h) (p ^ k) *
      IsLocalization.mk' (Localization.Away h) (q ^ k) ⟨h ^ k, pow_mem (Submonoid.mem_powers h) k⟩ =
      1 := by
  let sk : Submonoid.powers h := ⟨h ^ k, pow_mem (Submonoid.mem_powers h) k⟩
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply (IsLocalization.map_units (Localization.Away h) sk).mul_right_inj.mp
  change algebraMap _ _ (h ^ k) * _ = algebraMap _ _ (h ^ k) * 1
  rw [IsLocalization.mk'_spec' _ _ sk, mul_one, ← mul_pow, hpq]

private lemma pderiv_pow_eq_log (h p : MvPolynomial σ S) {v : Localization.Away h} (i : σ)
    (hv : algebraMap _ _ p * v = algebraMap (MvPolynomial σ S) (Localization.Away h)
      (MvPolynomial.pderiv i p)) (k : ℕ) :
    algebraMap (MvPolynomial σ S) (Localization.Away h) (MvPolynomial.pderiv i (p ^ k)) =
      (k : S) • (algebraMap _ _ (p ^ k) * v) := by
  rcases k with _ | k; · simp
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, map_nsmul, map_mul, pow_succ',
    map_mul, Nat.cast_smul_eq_nsmul]; congr 1; rw [← hv]; ring

private noncomputable def biTwistedMulEquiv {s₁ s₂ s₁' s₂' : S} {f g : MvPolynomial σ S}
    (u₀ v₀ : Localization.Away (f * g)) (huv : u₀ * v₀ = 1)
    (hd : ∀ i : σ, locPderiv S (f * g) i u₀ + s₁' • (u₀ * biLogDeriv₁ S f g i) +
      s₂' • (u₀ * biLogDeriv₂ S f g i) =
      s₁ • (u₀ * biLogDeriv₁ S f g i) + s₂ • (u₀ * biLogDeriv₂ S f g i)) :
    BiTwistedLoc S σ s₁ s₂ f g ≃ₗ[WeylAlgebra S σ] BiTwistedLoc S σ s₁' s₂' f g where
  toFun u := ⟨u₀ * u.val⟩; invFun v := ⟨v₀ * v.val⟩
  left_inv u := BiTwistedLoc.ext (by dsimp only; rw [← mul_assoc, mul_comm v₀ u₀, huv, one_mul])
  right_inv v := BiTwistedLoc.ext (by dsimp only; rw [← mul_assoc, huv, one_mul])
  map_add' u v := BiTwistedLoc.ext (mul_add u₀ u.val v.val)
  map_smul' w u := by
    change (⟨u₀ * (w • u).val⟩ : BiTwistedLoc S σ s₁' s₂' f g) = w • ⟨u₀ * u.val⟩
    induction w using induction_on generalizing u with
    | halg r => ext; rw [← weyl_scalar_smul_biTwistedLoc, ← weyl_scalar_smul_biTwistedLoc,
        BiTwistedLoc.val_smul, BiTwistedLoc.val_smul, mul_smul_comm]
    | hX i => ext; simp only [val_X_smul_biTwistedLoc]; ring
    | hD i =>
      ext; simp only [val_D_smul_biTwistedLoc, Derivation.leibniz, smul_eq_mul]
      calc u₀ * (locPderiv S (f * g) i u.val + s₁ • (u.val * biLogDeriv₁ S f g i) +
              s₂ • (u.val * biLogDeriv₂ S f g i))
          = u₀ * locPderiv S (f * g) i u.val + u.val * (s₁ • (u₀ * biLogDeriv₁ S f g i) +
              s₂ • (u₀ * biLogDeriv₂ S f g i)) := by simp only [Algebra.smul_def]; ring
        _ = _ := by rw [← hd i]; simp only [Algebra.smul_def]; ring
    | hadd _ _ ih₁ ih₂ =>
      ext; rw [add_smul, BiTwistedLoc.val_add, mul_add, add_smul, BiTwistedLoc.val_add,
        ← BiTwistedLoc.ext_iff.mp (ih₁ u), ← BiTwistedLoc.ext_iff.mp (ih₂ u)]
    | hmul _ _ ih₁ ih₂ => rw [mul_smul, ih₁, ih₂, mul_smul]

/-- Multiplication by `f^k` gives a `WeylAlgebra S σ`-linear equivalence from
`BiTwistedLoc S σ s₁ s₂ f g` to `BiTwistedLoc S σ (s₁ - k) s₂ f g`. -/
noncomputable def BiTwistedLoc.shiftFLinearEquiv (s₁ s₂ : S) (f g : MvPolynomial σ S) (k : ℕ) :
    BiTwistedLoc S σ s₁ s₂ f g ≃ₗ[WeylAlgebra S σ] BiTwistedLoc S σ (s₁ - (k : S)) s₂ f g :=
  biTwistedMulEquiv (algebraMap _ _ (f ^ k))
    (IsLocalization.mk' _ (g ^ k) ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩)
    (away_pow_mul_mk'_pow_eq_one rfl k) fun i ↦ by
      rw [locPderiv_algebraMap, pderiv_pow_eq_log (f * g) f i
        (algebraMap_f_mul_biLogDeriv₁ S f g i), sub_smul]; abel

/-- Underlying localized coefficient of `BiTwistedLoc.shiftFLinearEquiv`. -/
@[simp, grind =] theorem BiTwistedLoc.val_shiftFLinearEquiv_apply (s₁ s₂ : S)
    (f g : MvPolynomial σ S) (k : ℕ) (u : BiTwistedLoc S σ s₁ s₂ f g) :
    (BiTwistedLoc.shiftFLinearEquiv s₁ s₂ f g k u).val =
      algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) (f ^ k) * u.val := by rfl

/-- Underlying localized coefficient of `(BiTwistedLoc.shiftFLinearEquiv).symm`. -/
@[simp, grind =] theorem BiTwistedLoc.val_shiftFLinearEquiv_symm_apply (s₁ s₂ : S)
    (f g : MvPolynomial σ S) (k : ℕ) (v : BiTwistedLoc S σ (s₁ - (k : S)) s₂ f g) :
    ((BiTwistedLoc.shiftFLinearEquiv s₁ s₂ f g k).symm v).val =
      IsLocalization.mk' (Localization.Away (f * g)) (g ^ k)
        ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩ * v.val := by rfl

/-- Multiplication by `g^{-k}` gives
`BiTwistedLoc S σ s₁ s₂ f g ≃ₗ BiTwistedLoc S σ s₁ (s₂ + k) f g`. -/
noncomputable def BiTwistedLoc.shiftGInvLinearEquiv (s₁ s₂ : S) (f g : MvPolynomial σ S) (k : ℕ) :
    BiTwistedLoc S σ s₁ s₂ f g ≃ₗ[WeylAlgebra S σ] BiTwistedLoc S σ s₁ (s₂ + (k : S)) f g :=
  biTwistedMulEquiv
    (IsLocalization.mk' _ (f ^ k) ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩)
    (algebraMap _ _ (g ^ k))
    ((mul_comm _ _).trans (away_pow_mul_mk'_pow_eq_one (mul_comm g f) k)) fun i ↦ by
      let u₀ := IsLocalization.mk' (Localization.Away (f * g)) (f ^ k)
        ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩
      have hinv : algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) (g ^ k) * u₀ = 1 :=
        away_pow_mul_mk'_pow_eq_one (mul_comm g f) k
      have hder : locPderiv S (f * g) i u₀ = -((k : S) • (u₀ * biLogDeriv₂ S f g i)) := by
        apply (IsUnit.of_mul_eq_one _ hinv).mul_right_inj.mp
        have hl := congrArg (locPderiv S (f * g) i) hinv
        rw [Derivation.map_one_eq_zero, Derivation.leibniz, locPderiv_algebraMap, smul_eq_mul,
          smul_eq_mul, pderiv_pow_eq_log (f * g) g i (algebraMap_g_mul_biLogDeriv₂ S f g i)] at hl
        rw [eq_neg_of_add_eq_zero_left hl, mul_neg]; congr 1; simp only [Algebra.smul_def]; ring
      rw [hder, add_smul]; abel

/-- Underlying localized coefficient of `BiTwistedLoc.shiftGInvLinearEquiv`. -/
@[simp, grind =] theorem BiTwistedLoc.val_shiftGInvLinearEquiv_apply (s₁ s₂ : S)
    (f g : MvPolynomial σ S) (k : ℕ) (u : BiTwistedLoc S σ s₁ s₂ f g) :
    (BiTwistedLoc.shiftGInvLinearEquiv s₁ s₂ f g k u).val =
      IsLocalization.mk' (Localization.Away (f * g)) (f ^ k)
        ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩ * u.val := by rfl

/-- Underlying localized coefficient of `(BiTwistedLoc.shiftGInvLinearEquiv).symm`. -/
@[simp, grind =] theorem BiTwistedLoc.val_shiftGInvLinearEquiv_symm_apply (s₁ s₂ : S)
    (f g : MvPolynomial σ S) (k : ℕ) (v : BiTwistedLoc S σ s₁ (s₂ + (k : S)) f g) :
    ((BiTwistedLoc.shiftGInvLinearEquiv s₁ s₂ f g k).symm v).val =
      algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) (g ^ k) * v.val := by rfl

/-- Multiplication by `(f / g)^k` gives
`BiTwistedLoc S σ s₁ s₂ f g ≃ₗ BiTwistedLoc S σ (s₁ - k) (s₂ + k) f g`. -/
noncomputable def BiTwistedLoc.shiftRatioLinearEquiv (s₁ s₂ : S) (f g : MvPolynomial σ S) (k : ℕ) :
    BiTwistedLoc S σ s₁ s₂ f g ≃ₗ[WeylAlgebra S σ]
      BiTwistedLoc S σ (s₁ - (k : S)) (s₂ + (k : S)) f g :=
  (BiTwistedLoc.shiftFLinearEquiv s₁ s₂ f g k).trans
    (BiTwistedLoc.shiftGInvLinearEquiv (s₁ - (k : S)) s₂ f g k)

/-- Definitional expansion of `WeylAlgebra.BiTwistedLoc.shiftRatioLinearEquiv`. -/
theorem BiTwistedLoc.shiftRatioLinearEquiv_def (s₁ s₂ : S) (f g : MvPolynomial σ S) (k : ℕ) :
    BiTwistedLoc.shiftRatioLinearEquiv s₁ s₂ f g k =
      (BiTwistedLoc.shiftFLinearEquiv s₁ s₂ f g k).trans
        (BiTwistedLoc.shiftGInvLinearEquiv (s₁ - (k : S)) s₂ f g k) := by rfl

/-- Underlying localized coefficient of `BiTwistedLoc.shiftRatioLinearEquiv`. -/
@[simp, grind =] theorem BiTwistedLoc.val_shiftRatioLinearEquiv_apply (s₁ s₂ : S)
    (f g : MvPolynomial σ S) (k : ℕ) (u : BiTwistedLoc S σ s₁ s₂ f g) :
    (BiTwistedLoc.shiftRatioLinearEquiv s₁ s₂ f g k u).val =
      IsLocalization.mk' (Localization.Away (f * g)) (f ^ k)
        ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩ *
        (algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) (f ^ k) * u.val) := by rfl

/-- Underlying localized coefficient of `(BiTwistedLoc.shiftRatioLinearEquiv).symm`. -/
@[simp, grind =] theorem BiTwistedLoc.val_shiftRatioLinearEquiv_symm_apply (s₁ s₂ : S)
    (f g : MvPolynomial σ S) (k : ℕ)
    (v : BiTwistedLoc S σ (s₁ - (k : S)) (s₂ + (k : S)) f g) :
    ((BiTwistedLoc.shiftRatioLinearEquiv s₁ s₂ f g k).symm v).val =
      IsLocalization.mk' (Localization.Away (f * g)) (g ^ k)
        ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩ *
        (algebraMap (MvPolynomial σ S) (Localization.Away (f * g)) (g ^ k) * v.val) := by rfl

private noncomputable def commonFactorAwayAlgHom (d f₀ g₀ : MvPolynomial σ S) :
    Localization.Away (f₀ * g₀) →ₐ[MvPolynomial σ S] Localization.Away ((d * f₀) * (d * g₀)) :=
  IsLocalization.Away.liftAlgHom (f₀ * g₀) (f := Algebra.ofId (MvPolynomial σ S) _)
    (.of_mul_eq_one (IsLocalization.mk' _ (d * d) ⟨(d * f₀) * (d * g₀), Submonoid.mem_powers _⟩)
      ((away_mul_mk'_eq S (by ring : (f₀ * g₀) * (d * d) = ((d * f₀) * (d * g₀)) * 1)).trans
        (map_one _)))

variable (S σ) in
/-- Common-factor localization map `BiTwistedLoc S σ s (-s) f₀ g₀ →ₗ[WeylAlgebra S σ]
BiTwistedLoc S σ s (-s) (d * f₀) (d * g₀)`. -/
noncomputable def BiTwistedLoc.commonFactorMap (s : S) (d f₀ g₀ : MvPolynomial σ S) :
    BiTwistedLoc S σ s (-s) f₀ g₀ →ₗ[WeylAlgebra S σ]
      BiTwistedLoc S σ s (-s) (d * f₀) (d * g₀) where
  toFun u := ⟨commonFactorAwayAlgHom d f₀ g₀ u.val⟩
  map_add' u v := BiTwistedLoc.ext (map_add (commonFactorAwayAlgHom d f₀ g₀) u.val v.val)
  map_smul' := biTwisted_algHom_weylSMul (commonFactorAwayAlgHom d f₀ g₀) fun i ↦ by
    let ψ := commonFactorAwayAlgHom d f₀ g₀
    let δd : Localization.Away ((d * f₀) * (d * g₀)) :=
      IsLocalization.mk' _ (f₀ * (d * g₀) * MvPolynomial.pderiv i d)
        ⟨(d * f₀) * (d * g₀), Submonoid.mem_powers _⟩
    have hd_spec : algebraMap (MvPolynomial σ S) _ d * δd =
        algebraMap (MvPolynomial σ S) _ (MvPolynomial.pderiv i d) := away_mul_mk'_eq S (by ring)
    have hprod : ∀ (p : MvPolynomial σ S) (v : Localization.Away ((d * f₀) * (d * g₀))),
        algebraMap _ _ p * v = algebraMap _ _ (MvPolynomial.pderiv i p) →
        algebraMap _ _ (d * p) * (δd + v) = algebraMap _ _ (MvPolynomial.pderiv i (d * p)) :=
      fun p v hv ↦ by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
          ← hd_spec, ← hv]; ring
    have hd1 : biLogDeriv₁ S (d * f₀) (d * g₀) i = δd + ψ (biLogDeriv₁ S f₀ g₀ i) :=
      (isUnit_algebraMap_left_away_mul S (d * f₀) (d * g₀)).mul_right_inj.mp
        ((algebraMap_f_mul_biLogDeriv₁ S _ _ i).trans (hprod f₀ _ (by
          calc algebraMap _ _ f₀ * ψ (biLogDeriv₁ S f₀ g₀ i)
              = ψ (algebraMap _ _ f₀ * biLogDeriv₁ S f₀ g₀ i) := by rw [map_mul, ψ.commutes]
            _ = _ := by rw [algebraMap_f_mul_biLogDeriv₁, ψ.commutes])).symm)
    have hd2 : biLogDeriv₂ S (d * f₀) (d * g₀) i = δd + ψ (biLogDeriv₂ S f₀ g₀ i) :=
      (isUnit_algebraMap_right_away_mul S (d * f₀) (d * g₀)).mul_right_inj.mp
        ((algebraMap_g_mul_biLogDeriv₂ S _ _ i).trans (hprod g₀ _ (by
          calc algebraMap _ _ g₀ * ψ (biLogDeriv₂ S f₀ g₀ i)
              = ψ (algebraMap _ _ g₀ * biLogDeriv₂ S f₀ g₀ i) := by rw [map_mul, ψ.commutes]
            _ = _ := by rw [algebraMap_g_mul_biLogDeriv₂, ψ.commutes])).symm)
    change s • ψ _ + (-s) • ψ _ = _; rw [hd1, hd2, smul_add, smul_add, neg_smul, neg_smul]; abel

/-- `BiTwistedLoc.commonFactorMap` sends `⟨1⟩` to `⟨1⟩`. -/
@[simp, grind =] theorem BiTwistedLoc.val_commonFactorMap_one (s : S) (d f₀ g₀ : MvPolynomial σ S) :
    (BiTwistedLoc.commonFactorMap S σ s d f₀ g₀ ⟨1⟩).val = 1 :=
  map_one (commonFactorAwayAlgHom d f₀ g₀)

/-- `BiTwistedLoc.commonFactorMap` fixes polynomial elements `⟨algebraMap _ _ p⟩`. -/
@[simp, grind =] theorem BiTwistedLoc.val_commonFactorMap_algebraMap (s : S)
    (d f₀ g₀ p : MvPolynomial σ S) :
    (BiTwistedLoc.commonFactorMap S σ s d f₀ g₀ ⟨algebraMap _ _ p⟩).val = algebraMap _ _ p :=
  (commonFactorAwayAlgHom d f₀ g₀).commutes p

/-- `BiTwistedLoc.commonFactorMap` preserves the canonical meromorphic ratio generator. -/
theorem BiTwistedLoc.commonFactorMap_ratio (s : S) (d f₀ g₀ : MvPolynomial σ S) :
    BiTwistedLoc.commonFactorMap S σ s d f₀ g₀
      ⟨IsLocalization.mk' (Localization.Away (f₀ * g₀)) (f₀ ^ 2)
        ⟨f₀ * g₀, Submonoid.mem_powers (f₀ * g₀)⟩⟩ =
      ⟨IsLocalization.mk' (Localization.Away ((d * f₀) * (d * g₀))) ((d * f₀) ^ 2)
        ⟨(d * f₀) * (d * g₀), Submonoid.mem_powers ((d * f₀) * (d * g₀))⟩⟩ := by
  let ψ := commonFactorAwayAlgHom d f₀ g₀
  let s1 : Submonoid.powers (f₀ * g₀) := ⟨f₀ * g₀, Submonoid.mem_powers _⟩
  let s1' : Submonoid.powers ((d * f₀) * (d * g₀)) := ⟨_, Submonoid.mem_powers _⟩
  ext; refine (IsLocalization.map_units _ s1').mul_right_inj.mp ?_
  have hfg : algebraMap _ _ (f₀ * g₀) * ψ (IsLocalization.mk' _ (f₀ ^ 2) s1) =
      algebraMap _ _ (f₀ ^ 2) := by
    rw [← ψ.commutes (f₀ * g₀), ← map_mul, IsLocalization.mk'_spec' _ (f₀ ^ 2) s1, ψ.commutes]
  calc algebraMap _ _ s1'.1 * ψ (IsLocalization.mk' _ (f₀ ^ 2) s1)
      = (algebraMap _ _ d * algebraMap _ _ d) *
          (algebraMap _ _ (f₀ * g₀) * ψ (IsLocalization.mk' _ (f₀ ^ 2) s1)) := by
          change algebraMap _ _ ((d * f₀) * (d * g₀)) * _ = _; simp only [map_mul]; ring
    _ = algebraMap _ _ ((d * f₀) ^ 2) := by rw [hfg, ← map_mul, ← map_mul]; congr 1; ring
    _ = _ := (IsLocalization.mk'_spec' _ _ s1').symm
end BiTwistedFunctorialityAndShifts

section PoleFiltrationAndParametricMeromorphic

private lemma totalDegree_biTwisted_num_le {S σ : Type*} [CommRing S] (s₁ s₂ : S)
    (f g : MvPolynomial σ S) (i : σ) {h : MvPolynomial σ S} {k : ℕ}
    (hh : h.totalDegree ≤ (f.totalDegree + g.totalDegree + 1) * k) :
    ((f * g) * MvPolynomial.pderiv i h + s₁ • (h * (g * MvPolynomial.pderiv i f)) +
      s₂ • (h * (f * MvPolynomial.pderiv i g)) -
      k • (h * MvPolynomial.pderiv i (f * g))).totalDegree ≤
      (f.totalDegree + g.totalDegree + 1) * (k + 1) := by
  have hexp : (f.totalDegree + g.totalDegree + 1) * (k + 1) =
      (f.totalDegree + g.totalDegree + 1) * k + f.totalDegree + g.totalDegree + 1 := by ring
  have hfg_deg := MvPolynomial.totalDegree_mul f g
  have h1 : ((f * g) * MvPolynomial.pderiv i h).totalDegree ≤
      (f.totalDegree + g.totalDegree + 1) * (k + 1) :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (by have := (MvPolynomial.totalDegree_pderiv_le i h).trans (tsub_le_self.trans hh); omega)
  have h2 : (s₁ • (h * (g * MvPolynomial.pderiv i f))).totalDegree ≤
      (f.totalDegree + g.totalDegree + 1) * (k + 1) :=
    (MvPolynomial.totalDegree_smul_le s₁ _).trans ((MvPolynomial.totalDegree_mul h _).trans (by
      have := (MvPolynomial.totalDegree_mul g _).trans
        (add_le_add le_rfl ((MvPolynomial.totalDegree_pderiv_le i f).trans tsub_le_self)); omega))
  have h3 : (s₂ • (h * (f * MvPolynomial.pderiv i g))).totalDegree ≤
      (f.totalDegree + g.totalDegree + 1) * (k + 1) :=
    (MvPolynomial.totalDegree_smul_le s₂ _).trans ((MvPolynomial.totalDegree_mul h _).trans (by
      have := (MvPolynomial.totalDegree_mul f _).trans
        (add_le_add le_rfl ((MvPolynomial.totalDegree_pderiv_le i g).trans tsub_le_self)); omega))
  have h4 : (-(k • (h * MvPolynomial.pderiv i (f * g)))).totalDegree ≤
      (f.totalDegree + g.totalDegree + 1) * (k + 1) := by
    rw [MvPolynomial.totalDegree_neg]
    have hp := (MvPolynomial.totalDegree_pderiv_le i (f * g)).trans (tsub_le_self.trans hfg_deg)
    exact (MvPolynomial.totalDegree_smul_le k _).trans
      (((MvPolynomial.totalDegree_mul h _).trans (add_le_add hh hp)).trans (by omega))
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)) h4)

private lemma choose_add_le_pow_mul_pow_mero (m k n : ℕ) :
    ((m + 1) * k + n).choose n ≤ (m + 1) ^ n * (k + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : ((m + 1) * k + n + 1).choose (n + 1) * (n + 1) =
        ((m + 1) * k + n + 1) * ((m + 1) * k + n).choose n := by
      simpa [Nat.add_assoc] using (Nat.add_one_mul_choose_eq ((m + 1) * k + n) n).symm
    have hineq : (m + 1) * k + n + 1 ≤ (m + 1) * (k + 1) * (n + 1) := by
      calc (m + 1) * k + n + 1 = (m + 1) * k + (n + 1) := by omega
        _ ≤ (m + 1) * k * (n + 1) + (m + 1) * (n + 1) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
            (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
        _ = (m + 1) * (k + 1) * (n + 1) := by ring
    exact Nat.le_of_mul_le_mul_right (hrec.trans_le ((Nat.mul_le_mul hineq ih).trans_eq
      (by rw [pow_succ, pow_succ]; ring))) (Nat.succ_pos n)

private noncomputable def biTwistedPoleNumMap (S σ : Type*) [CommRing S] (s₁ s₂ : S)
    (f g : MvPolynomial σ S) (k : ℕ) : MvPolynomial σ S →ₗ[S] BiTwistedLoc S σ s₁ s₂ f g where
  toFun h := ⟨IsLocalization.mk' (Localization.Away (f * g)) h
    ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩⟩
  map_add' h₁ h₂ := BiTwistedLoc.ext <|
    (IsLocalization.map_units (Localization.Away (f * g))
      ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩).mul_right_inj.mp
      (by rw [BiTwistedLoc.val_add, mul_add, IsLocalization.mk'_spec', IsLocalization.mk'_spec',
        IsLocalization.mk'_spec', map_add])
  map_smul' r h := BiTwistedLoc.ext <| by
    rw [RingHom.id_apply, BiTwistedLoc.val_smul, Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply S (MvPolynomial σ S) (Localization.Away (f * g)),
      IsLocalization.mul_mk'_eq_mk'_of_mul]

/-- Pole-order subspace filtration on `BiTwistedLoc S σ s₁ s₂ f g`. -/
noncomputable def biTwistedPoleFiltration (S σ : Type*) [CommRing S] (s₁ s₂ : S)
    (f g : MvPolynomial σ S) (k : ℕ) : Submodule S (BiTwistedLoc S σ s₁ s₂ f g) :=
  (MvPolynomial.restrictTotalDegree σ S ((f.totalDegree + g.totalDegree + 1) * k)).map
    (biTwistedPoleNumMap S σ s₁ s₂ f g k)

/-- Set characterization of `biTwistedPoleFiltration`. -/
theorem biTwistedPoleFiltration_def (S σ : Type*) [CommRing S] (s₁ s₂ : S)
    (f g : MvPolynomial σ S) (k : ℕ) :
    (biTwistedPoleFiltration S σ s₁ s₂ f g k : Set (BiTwistedLoc S σ s₁ s₂ f g)) =
      {u | ∃ h : MvPolynomial σ S, h.totalDegree ≤ (f.totalDegree + g.totalDegree + 1) * k ∧
        u = ⟨IsLocalization.mk' (Localization.Away (f * g)) h
          ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩⟩} := by
  ext u; exact ⟨fun ⟨h, hh, hu⟩ ↦ ⟨h, (MvPolynomial.mem_restrictTotalDegree σ _ h).mp hh, hu.symm⟩,
    fun ⟨h, hh, hu⟩ ↦ ⟨h, (MvPolynomial.mem_restrictTotalDegree σ _ h).mpr hh, hu.symm⟩⟩

/-- Membership characterization for `biTwistedPoleFiltration`. -/
@[grind =] theorem mem_biTwistedPoleFiltration_iff {S σ : Type*} [CommRing S] {s₁ s₂ : S}
    {f g : MvPolynomial σ S} {k : ℕ} {u : BiTwistedLoc S σ s₁ s₂ f g} :
    u ∈ biTwistedPoleFiltration S σ s₁ s₂ f g k ↔
      ∃ h : MvPolynomial σ S, h.totalDegree ≤ (f.totalDegree + g.totalDegree + 1) * k ∧
        u = ⟨IsLocalization.mk' (Localization.Away (f * g)) h
          ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers (f * g)) k⟩⟩ :=
  Set.ext_iff.mp (biTwistedPoleFiltration_def S σ s₁ s₂ f g k) u

private lemma mk'_pow_mul_fg_step {S σ : Type*} [CommRing S] (p h : MvPolynomial σ S) (k : ℕ) :
    IsLocalization.mk' (Localization.Away p) (p * h)
        ⟨p ^ (k + 1), pow_mem (Submonoid.mem_powers p) (k + 1)⟩ =
      IsLocalization.mk' (Localization.Away p) h ⟨p ^ k, pow_mem (Submonoid.mem_powers p) k⟩ := by
  let pk : Submonoid.powers p := ⟨p ^ k, pow_mem (Submonoid.mem_powers p) k⟩
  let pk1 : Submonoid.powers p := ⟨p ^ (k + 1), pow_mem (Submonoid.mem_powers p) (k + 1)⟩
  apply (IsLocalization.map_units (Localization.Away p) pk1).mul_right_inj.mp
  change algebraMap _ _ (p ^ (k + 1)) * _ = algebraMap _ _ (p ^ (k + 1)) * _
  rw [IsLocalization.mk'_spec' _ _ pk1, map_mul, ← IsLocalization.mk'_spec' _ h pk, pow_succ',
    map_mul, mul_assoc]

/-- `biTwistedPoleFiltration` is a `bernsteinFiltration S σ`-module filtration. -/
theorem isBernsteinFiltration_biTwistedPoleFiltration (S σ : Type*) [CommRing S] (s₁ s₂ : S)
    (f g : MvPolynomial σ S) :
    IsBernsteinFiltration S σ (biTwistedPoleFiltration S σ s₁ s₂ f g) := by
  have hfg := MvPolynomial.totalDegree_mul f g
  refine IsBernsteinFiltration.of_generators (monotone_nat_of_le_succ fun k u hu ↦ ?_)
    (fun i k u hu ↦ ?_) (fun i k u hu ↦ ?_)
  · have hexp : (f.totalDegree + g.totalDegree + 1) * (k + 1) =
        (f.totalDegree + g.totalDegree + 1) * k + f.totalDegree + g.totalDegree + 1 := by ring
    rcases mem_biTwistedPoleFiltration_iff.mp hu with ⟨h, hh, rfl⟩
    exact mem_biTwistedPoleFiltration_iff.mpr ⟨(f * g) * h,
      (MvPolynomial.totalDegree_mul _ h).trans (by omega),
      BiTwistedLoc.ext (mk'_pow_mul_fg_step (f * g) h k).symm⟩
  · have hexp : (f.totalDegree + g.totalDegree + 1) * (k + 1) =
        (f.totalDegree + g.totalDegree + 1) * k + f.totalDegree + g.totalDegree + 1 := by ring
    rcases mem_biTwistedPoleFiltration_iff.mp hu with ⟨h, hh, rfl⟩
    have hX : (MvPolynomial.X i : MvPolynomial σ S).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : S)).trans (by simp)
    have hXh := (MvPolynomial.totalDegree_mul (MvPolynomial.X i) h).trans (add_le_add hX hh)
    refine mem_biTwistedPoleFiltration_iff.mpr ⟨(f * g) * (MvPolynomial.X i * h),
      (MvPolynomial.totalDegree_mul _ _).trans (by omega), BiTwistedLoc.ext ?_⟩
    rw [val_X_smul_biTwistedLoc, IsLocalization.mul_mk'_eq_mk'_of_mul]
    exact (mk'_pow_mul_fg_step (f * g) (MvPolynomial.X i * h) k).symm
  · rcases mem_biTwistedPoleFiltration_iff.mp hu with ⟨h, hh, rfl⟩
    exact mem_biTwistedPoleFiltration_iff.mpr ⟨_, totalDegree_biTwisted_num_le s₁ s₂ f g i hh,
      BiTwistedLoc.ext (val_D_smul_biTwistedLoc_mk'_pow i h k)⟩

/-- Exhaustivity `(⨆ k, biTwistedPoleFiltration S σ s₁ s₂ f g k) = ⊤`. -/
theorem iSup_biTwistedPoleFiltration_eq_top (S σ : Type*) [CommRing S] (s₁ s₂ : S)
    (f g : MvPolynomial σ S) :
    (⨆ k : ℕ, biTwistedPoleFiltration S σ s₁ s₂ f g k) = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  obtain ⟨⟨h, y⟩, huv⟩ := IsLocalization.mk'_surjective (Submonoid.powers (f * g)) u.val
  rcases y.2 with ⟨l, hl⟩
  let k := max l h.totalDegree
  refine Submodule.mem_iSup_of_mem k
    ⟨(f * g) ^ (k - l) * h, (MvPolynomial.mem_restrictTotalDegree σ _ _).mpr ?_, ?_⟩
  · have hp := (MvPolynomial.totalDegree_pow (f * g) (k - l)).trans
      (Nat.mul_le_mul_left (k - l) (MvPolynomial.totalDegree_mul f g))
    exact (MvPolynomial.totalDegree_mul _ _).trans
      ((add_le_add hp (le_max_right l h.totalDegree)).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le k l)) k).trans_eq (by ring)))
  · ext; have huv' : IsLocalization.mk' (Localization.Away (f * g)) h y = u.val := huv
    let pk : Submonoid.powers (f * g) := ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers _) k⟩
    change IsLocalization.mk' (Localization.Away (f * g)) ((f * g) ^ (k - l) * h) pk = u.val
    rw [← huv']
    apply (IsLocalization.map_units (Localization.Away (f * g)) pk).mul_right_inj.mp
    change algebraMap _ _ ((f * g) ^ k) * _ = algebraMap _ _ ((f * g) ^ k) * _
    rw [IsLocalization.mk'_spec' _ _ pk, map_mul,
      ← IsLocalization.mk'_spec' (Localization.Away (f * g)) h y, ← mul_assoc, ← map_mul,
      ← hl, ← pow_add, Nat.sub_add_cancel (le_max_left l h.totalDegree)]

/-- `BiTwistedLoc F σ s₁ s₂ f g` is a holonomic left `WeylAlgebra F σ`-module. -/
theorem isHolonomic_biTwistedLoc (F σ : Type*) [Field F] [Fintype σ] (s₁ s₂ : F)
    (f g : MvPolynomial σ F) : IsHolonomic F σ (BiTwistedLoc F σ s₁ s₂ f g) := by
  refine (isHolonomic_iff F σ _).mpr ⟨biTwistedPoleFiltration F σ s₁ s₂ f g,
    (isHolonomicFiltration_iff F σ _).mpr
      ⟨isBernsteinFiltration_biTwistedPoleFiltration F σ s₁ s₂ f g,
        iSup_biTwistedPoleFiltration_eq_top F σ s₁ s₂ f g,
        fun k ↦ Module.Finite.map _ (biTwistedPoleNumMap F σ s₁ s₂ f g k),
        (f.totalDegree + g.totalDegree + 1) ^ Fintype.card σ, 0, fun k _ ↦ ?_⟩⟩
  let sur : MvPolynomial.restrictTotalDegree σ F ((f.totalDegree + g.totalDegree + 1) * k) →ₗ[F]
      biTwistedPoleFiltration F σ s₁ s₂ f g k :=
    (biTwistedPoleNumMap F σ s₁ s₂ f g k).restrict (fun h hh ↦ ⟨h, hh, rfl⟩)
  have hsur : Function.Surjective sur := by rintro ⟨_, ⟨h, hh, rfl⟩⟩; exact ⟨⟨h, hh⟩, rfl⟩
  exact ((LinearMap.finrank_le_finrank_of_surjective hsur).trans_eq
    (TauCeti.finrank_restrictTotalDegree σ F ((f.totalDegree + g.totalDegree + 1) * k))).trans
    (choose_add_le_pow_mul_pow_mero (f.totalDegree + g.totalDegree) k (Fintype.card σ))

section ParametricMeromorphicDefs

variable (K σ : Type*) [Field K] (α : K) (f g : MvPolynomial σ K)

/-- The parametric meromorphic `D`-module `𝓜_{f / g}^α` modeling `f^s g^{-(s + α)}`. -/
abbrev ParametricMeromorphicModule : Type _ :=
  BiTwistedLoc (RatFunc K) σ RatFunc.X (-(RatFunc.X + algebraMap K (RatFunc K) α))
    (MvPolynomial.map (algebraMap K (RatFunc K)) f)
    (MvPolynomial.map (algebraMap K (RatFunc K)) g)

/-- Formal base generator `e_α := f^s g^{-(s + α)} = ⟨1⟩`. -/
noncomputable def meroGen : ParametricMeromorphicModule K σ α f g := ⟨1⟩

/-- Definitional expansion of `WeylAlgebra.meroGen`. -/
theorem meroGen_def : meroGen K σ α f g = ⟨1⟩ := by rfl

/-- Underlying localized coefficient of `meroGen`. -/
@[simp, grind =] theorem val_meroGen : (meroGen K σ α f g).val = 1 := by rfl

/-- Numerator-shifted generator `f · e_α`. -/
noncomputable def meroFGen : ParametricMeromorphicModule K σ α f g :=
  ⟨algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) f)⟩

/-- Definitional expansion of `WeylAlgebra.meroFGen`. -/
theorem meroFGen_def : meroFGen K σ α f g =
    ⟨algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) f)⟩ := by rfl

/-- Underlying localized coefficient of `meroFGen`. -/
@[simp, grind =] theorem val_meroFGen : (meroFGen K σ α f g).val =
    algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) f) := by rfl

/-- Numerator-power generator `f^k · e_α`. -/
noncomputable def meroFPowGen (k : ℕ) : ParametricMeromorphicModule K σ α f g :=
  ⟨algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ k)⟩

/-- Definitional expansion of `WeylAlgebra.meroFPowGen`. -/
theorem meroFPowGen_def (k : ℕ) : meroFPowGen K σ α f g k =
    ⟨algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ k)⟩ := by rfl

/-- Underlying localized coefficient of `meroFPowGen`. -/
@[simp, grind =] theorem val_meroFPowGen (k : ℕ) : (meroFPowGen K σ α f g k).val =
    algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ k) := by rfl

/-- `meroFPowGen` at `0` equals `meroGen`. -/
@[simp, grind =] theorem meroFPowGen_zero : meroFPowGen K σ α f g 0 = meroGen K σ α f g := by
  ext; rw [val_meroFPowGen, pow_zero, map_one, val_meroGen]

/-- `meroFPowGen` at `1` equals `meroFGen`. -/
@[simp, grind =] theorem meroFPowGen_one : meroFPowGen K σ α f g 1 = meroFGen K σ α f g := by
  ext; simp

/-- Multiplying `meroFPowGen k` by `f` yields `meroFPowGen (k + 1)`. -/
theorem ofMvPolynomialX_map_smul_meroFPowGen (k : ℕ) :
    ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) f) •
      meroFPowGen K σ α f g k = meroFPowGen K σ α f g (k + 1) := by
  ext; rw [val_ofMvPolynomialX_smul_biTwistedLoc, val_meroFPowGen, val_meroFPowGen,
    pow_succ', map_mul]

/-- Denominator-power generator `g^k · e_α`. -/
noncomputable def meroGPowGen (k : ℕ) : ParametricMeromorphicModule K σ α f g :=
  ⟨algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) g ^ k)⟩

/-- Definitional expansion of `WeylAlgebra.meroGPowGen`. -/
theorem meroGPowGen_def (k : ℕ) : meroGPowGen K σ α f g k =
    ⟨algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) g ^ k)⟩ := by rfl

/-- Underlying localized coefficient of `meroGPowGen`. -/
@[simp, grind =] theorem val_meroGPowGen (k : ℕ) : (meroGPowGen K σ α f g k).val =
    algebraMap _ _ (MvPolynomial.map (algebraMap K (RatFunc K)) g ^ k) := by rfl

/-- `meroGPowGen` at `0` equals `meroGen`. -/
@[simp, grind =] theorem meroGPowGen_zero : meroGPowGen K σ α f g 0 = meroGen K σ α f g := by
  ext; rw [val_meroGPowGen, pow_zero, map_one, val_meroGen]

/-- Multiplying `meroGPowGen k` by `g` yields `meroGPowGen (k + 1)`. -/
theorem ofMvPolynomialX_map_smul_meroGPowGen (k : ℕ) :
    ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) g) •
      meroGPowGen K σ α f g k = meroGPowGen K σ α f g (k + 1) := by
  ext; rw [val_ofMvPolynomialX_smul_biTwistedLoc, val_meroGPowGen, val_meroGPowGen,
    pow_succ', map_mul]

/-- Meromorphic ratio generator `(f / g) · e_α = (f^2 / (f * g)) · e_α`. -/
noncomputable def meroRatioGen : ParametricMeromorphicModule K σ α f g :=
  ⟨IsLocalization.mk' _ (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ 2)
    ⟨_, Submonoid.mem_powers (MvPolynomial.map (algebraMap K (RatFunc K)) f *
      MvPolynomial.map (algebraMap K (RatFunc K)) g)⟩⟩

/-- Definitional expansion of `WeylAlgebra.meroRatioGen`. -/
theorem meroRatioGen_def : meroRatioGen K σ α f g =
    ⟨IsLocalization.mk' _ (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ 2)
      ⟨_, Submonoid.mem_powers (MvPolynomial.map (algebraMap K (RatFunc K)) f *
        MvPolynomial.map (algebraMap K (RatFunc K)) g)⟩⟩ := by rfl

/-- Underlying localized coefficient of `meroRatioGen`. -/
@[simp, grind =] theorem val_meroRatioGen : (meroRatioGen K σ α f g).val =
    IsLocalization.mk' _ (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ 2)
      ⟨_, Submonoid.mem_powers (MvPolynomial.map (algebraMap K (RatFunc K)) f *
        MvPolynomial.map (algebraMap K (RatFunc K)) g)⟩ := by rfl

/-- Multiplying `meroRatioGen` by `g` yields `meroFGen`. -/
theorem ofMvPolynomialX_map_g_smul_meroRatioGen :
    ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) g) •
      meroRatioGen K σ α f g = meroFGen K σ α f g := by
  ext; rw [val_ofMvPolynomialX_smul_biTwistedLoc, val_meroRatioGen, val_meroFGen]
  exact away_mul_mk'_eq (RatFunc K) (by ring)

/-- Higher ratio-power generator `(f / g)^j · e_α = (f^{2 j} / (f * g)^j) · e_α`. -/
noncomputable def meroRatioPowGen (j : ℕ) : ParametricMeromorphicModule K σ α f g :=
  ⟨IsLocalization.mk' _ (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ (2 * j))
    ⟨_ ^ j, pow_mem (Submonoid.mem_powers (MvPolynomial.map (algebraMap K (RatFunc K)) f *
      MvPolynomial.map (algebraMap K (RatFunc K)) g)) j⟩⟩

/-- Definitional expansion of `WeylAlgebra.meroRatioPowGen`. -/
theorem meroRatioPowGen_def (j : ℕ) : meroRatioPowGen K σ α f g j =
    ⟨IsLocalization.mk' _ (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ (2 * j))
      ⟨_ ^ j, pow_mem (Submonoid.mem_powers (MvPolynomial.map (algebraMap K (RatFunc K)) f *
        MvPolynomial.map (algebraMap K (RatFunc K)) g)) j⟩⟩ := by rfl

/-- Underlying localized coefficient of `meroRatioPowGen`. -/
@[simp, grind =] theorem val_meroRatioPowGen (j : ℕ) : (meroRatioPowGen K σ α f g j).val =
    IsLocalization.mk' _ (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ (2 * j))
      ⟨_ ^ j, pow_mem (Submonoid.mem_powers (MvPolynomial.map (algebraMap K (RatFunc K)) f *
        MvPolynomial.map (algebraMap K (RatFunc K)) g)) j⟩ := by rfl

/-- `meroRatioPowGen` at `0` equals `meroGen`. -/
@[simp, grind =] theorem meroRatioPowGen_zero :
    meroRatioPowGen K σ α f g 0 = meroGen K σ α f g := by
  let fgR := MvPolynomial.map (algebraMap K (RatFunc K)) f *
    MvPolynomial.map (algebraMap K (RatFunc K)) g
  let s0 : Submonoid.powers fgR := ⟨fgR ^ 0, pow_mem (Submonoid.mem_powers fgR) 0⟩
  ext; rw [val_meroRatioPowGen, mul_zero, pow_zero, val_meroGen]
  refine (IsLocalization.map_units (Localization.Away fgR) s0).mul_right_inj.mp ?_
  change algebraMap _ _ (fgR ^ 0) * _ = algebraMap _ _ (fgR ^ 0) * 1
  rw [IsLocalization.mk'_spec' _ _ s0, pow_zero, map_one, mul_one]

/-- `meroRatioPowGen` at `1` equals `meroRatioGen`. -/
@[simp, grind =] theorem meroRatioPowGen_one :
    meroRatioPowGen K σ α f g 1 = meroRatioGen K σ α f g := by
  let fR := MvPolynomial.map (algebraMap K (RatFunc K)) f
  let gR := MvPolynomial.map (algebraMap K (RatFunc K)) g
  let s1 : Submonoid.powers (fR * gR) := ⟨fR * gR, Submonoid.mem_powers (fR * gR)⟩
  let s1' : Submonoid.powers (fR * gR) := ⟨_, pow_mem (Submonoid.mem_powers (fR * gR)) 1⟩
  ext; rw [val_meroRatioPowGen, mul_one, val_meroRatioGen]
  refine (IsLocalization.map_units (Localization.Away (fR * gR)) s1).mul_right_inj.mp ?_
  have hs := IsLocalization.mk'_spec' (Localization.Away (fR * gR)) (fR ^ 2) s1'
  change algebraMap _ _ ((fR * gR) ^ 1) * _ = _ at hs; rw [pow_one] at hs
  exact hs.trans (IsLocalization.mk'_spec' _ (fR ^ 2) s1).symm

/-- Multiplying `meroRatioPowGen j` by `g^j` yields `meroFPowGen j`. -/
theorem ofMvPolynomialX_map_g_pow_smul_meroRatioPowGen (j : ℕ) :
    ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) g ^ j) •
      meroRatioPowGen K σ α f g j = meroFPowGen K σ α f g j := by
  let fR := MvPolynomial.map (algebraMap K (RatFunc K)) f
  let gR := MvPolynomial.map (algebraMap K (RatFunc K)) g
  let sj : Submonoid.powers (fR * gR) := ⟨(fR * gR) ^ j, pow_mem (Submonoid.mem_powers _) j⟩
  ext; rw [val_ofMvPolynomialX_smul_biTwistedLoc, val_meroRatioPowGen, val_meroFPowGen,
    IsLocalization.mul_mk'_eq_mk'_of_mul]
  refine (IsLocalization.map_units (Localization.Away (fR * gR)) sj).mul_right_inj.mp ?_
  calc algebraMap _ (Localization.Away (fR * gR)) ((fR * gR) ^ j) *
          IsLocalization.mk' _ (gR ^ j * fR ^ (2 * j)) sj
      = algebraMap _ _ ((fR * gR) ^ j * fR ^ j) :=
          (IsLocalization.mk'_spec' _ _ sj).trans (congrArg _ (by rw [mul_pow, pow_mul']; ring))
    _ = algebraMap _ _ ((fR * gR) ^ j) * algebraMap _ _ (fR ^ j) := map_mul _ _ _

/-- Holonomicity of `ParametricMeromorphicModule K σ α f g`. -/
theorem isHolonomic_parametricMeromorphicModule [Fintype σ] :
    IsHolonomic (RatFunc K) σ (ParametricMeromorphicModule K σ α f g) :=
  isHolonomic_biTwistedLoc (RatFunc K) σ _ _ _ _

/-- `ParametricMeromorphicModule K σ α f g` is Noetherian in characteristic zero. -/
theorem isNoetherian_parametricMeromorphicModule [CharZero K] [Finite σ] :
    IsNoetherian (WeylAlgebra (RatFunc K) σ) (ParametricMeromorphicModule K σ α f g) := by
  cases nonempty_fintype σ; exact (isHolonomic_parametricMeromorphicModule K σ α f g).isNoetherian

/-- `ParametricMeromorphicModule K σ α f g` is Artinian in characteristic zero. -/
theorem isArtinian_parametricMeromorphicModule [CharZero K] [Finite σ] :
    IsArtinian (WeylAlgebra (RatFunc K) σ) (ParametricMeromorphicModule K σ α f g) := by
  cases nonempty_fintype σ; exact (isHolonomic_parametricMeromorphicModule K σ α f g).isArtinian

/-- `ParametricMeromorphicModule K σ α f g` is finitely generated in characteristic zero. -/
theorem moduleFinite_parametricMeromorphicModule [CharZero K] [Finite σ] :
    Module.Finite (WeylAlgebra (RatFunc K) σ) (ParametricMeromorphicModule K σ α f g) := by
  cases nonempty_fintype σ; exact (isHolonomic_parametricMeromorphicModule K σ α f g).moduleFinite

variable {K σ α f g} in
/-- `ParametricMeromorphicModule K σ α f g` is nontrivial whenever `f ≠ 0` and `g ≠ 0`. -/
theorem nontrivial_parametricMeromorphicModule (hf : f ≠ 0) (hg : g ≠ 0) :
    Nontrivial (ParametricMeromorphicModule K σ α f g) := by
  let φ : MvPolynomial σ K →+* MvPolynomial σ (RatFunc K) :=
    MvPolynomial.map (algebraMap K (RatFunc K))
  have hinj : Function.Injective φ := MvPolynomial.map_injective _ (RingHom.injective _)
  have hfg : φ f * φ g ≠ 0 :=
    mul_ne_zero (fun h ↦ hf (hinj (h.trans (map_zero φ).symm)))
      (fun h ↦ hg (hinj (h.trans (map_zero φ).symm)))
  have hloc := IsLocalization.injective (Localization.Away (φ f * φ g))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hfg))
  let _ : Nontrivial (Localization.Away (φ f * φ g)) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (hloc ((map_one _).trans (h.trans (map_zero _).symm)))⟩⟩
  exact inferInstance
end ParametricMeromorphicDefs
end PoleFiltrationAndParametricMeromorphic
end WeylAlgebra
