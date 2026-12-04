module

public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Basic
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.FiniteLength
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Multiplicity
public import TauCeti.RingTheory.Derivation.Localization

import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Weyl Algebra Scalar Base Change, Localization Modules, and Twisted Logarithmic Modules

This module develops functorial scalar base change for Weyl algebras (`WeylAlgebra.mapScalars`,
`WeylAlgebra.mapScalarsAlgHom`), the left `WeylAlgebra R σ`-module structure on the localization
`Localization.Away f` via extended partial derivations (`WeylAlgebra.locPderiv`), and rank-one
twisted logarithmic `D`-modules `WeylAlgebra.TwistedLoc S σ s f` modeling `u · f^s` with
logarithmic connection `∇_i = ∂_i + s (∂_i f / f)`, together with scalar-change functoriality,
congruence, and power-shift linear equivalences.

## Main declarations

- `WeylAlgebra.mapScalarsAlgHom`, `WeylAlgebra.mapScalars`, `WeylAlgebra.mapScalars_comp`:
  functorial base change of Weyl algebras along ring homomorphisms.
- `WeylAlgebra.locPderiv`, `WeylAlgebra.locPderiv_mk'_pow`,
  `WeylAlgebra.isWeylPair_localizationAway`, `WeylAlgebra.toLocalizationEndAlgHom`,
  `WeylAlgebra.instModuleLocalizationAway`, `WeylAlgebra.mvPolyToLocalizationLinearMap`:
  canonical left `WeylAlgebra R σ`-module structure on `Localization.Away f`.
- `WeylAlgebra.TwistedLoc`, `WeylAlgebra.logDeriv`, `WeylAlgebra.twistedMulX`,
  `WeylAlgebra.twistedConn`, `WeylAlgebra.isWeylPair_twisted`,
  `WeylAlgebra.toTwistedLocEndAlgHom`, `WeylAlgebra.instModuleWeylAlgebraTwistedLoc`,
  `WeylAlgebra.twistedLocZeroLinearEquiv`: rank-one twisted logarithmic `D`-module `u · f^s`.
- `WeylAlgebra.TwistedLoc.mapScalars`, `WeylAlgebra.TwistedLoc.mapScalars_weylSMul`,
  `WeylAlgebra.TwistedLoc.congr`, `WeylAlgebra.TwistedLoc.congr_algebraMap`,
  `WeylAlgebra.TwistedLoc.congr_mapScalars_pow`, `WeylAlgebra.TwistedLoc.shiftPowLinearEquiv`:
  functoriality, congruence, and integer-shift equivalences on `TwistedLoc`.
-/

public section

namespace WeylAlgebra

section ScalarBaseChange

/-- Canonical `R`-algebra map `WeylAlgebra R σ →ₐ[R] WeylAlgebra S σ` preserving `X` and `D`. -/
def mapScalarsAlgHom (R S σ : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] :
    WeylAlgebra R σ →ₐ[R] WeylAlgebra S σ := lift R ⟨(X S, D S), isWeylPair_X_D S σ⟩

/-- Definitional expansion of `WeylAlgebra.mapScalarsAlgHom`. -/
theorem mapScalarsAlgHom_def (R S σ : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] :
    mapScalarsAlgHom R S σ = lift R ⟨(X S, D S), isWeylPair_X_D S σ⟩ := by rfl

/-- Scalar base change `mapScalarsAlgHom R S σ` sends coordinate generator `X R i` to `X S i`. -/
@[simp, grind =] theorem mapScalarsAlgHom_X (R S σ : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (i : σ) : mapScalarsAlgHom R S σ (X R i) = X S i := lift_X _ i

/-- Scalar base change `mapScalarsAlgHom R S σ` sends differential generator `D R i` to `D S i`. -/
@[simp, grind =] theorem mapScalarsAlgHom_D (R S σ : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (i : σ) : mapScalarsAlgHom R S σ (D R i) = D S i := lift_D _ i

/-- Functorial ring homomorphism `WeylAlgebra R σ →+* WeylAlgebra S σ` induced by `φ : R →+* S`. -/
def mapScalars {R S σ : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) :
    WeylAlgebra R σ →+* WeylAlgebra S σ :=
  let _ : Algebra R S := φ.toAlgebra; (mapScalarsAlgHom R S σ).toRingHom

/-- Definitional expansion of `WeylAlgebra.mapScalars`. -/
theorem mapScalars_def {R S σ : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) :
    mapScalars (σ := σ) φ =
      (let _ : Algebra R S := φ.toAlgebra; (mapScalarsAlgHom R S σ).toRingHom) := by rfl

/-- Functorial scalar base change `mapScalars φ` commutes with `algebraMap` on base scalars. -/
@[simp, grind =] theorem mapScalars_algebraMap {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (r : R) : mapScalars (σ := σ) φ (algebraMap R (WeylAlgebra R σ) r) =
      algebraMap S (WeylAlgebra S σ) (φ r) := by
  let _ : Algebra R S := φ.toAlgebra; exact (mapScalarsAlgHom R S σ).commutes r

/-- Functorial scalar base change `mapScalars φ` sends `X R i` to `X S i`. -/
@[simp, grind =] theorem mapScalars_X {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (i : σ) : mapScalars φ (X R i) = X S i := by
  let _ : Algebra R S := φ.toAlgebra; exact lift_X (k := R) ⟨(X S, D S), isWeylPair_X_D S σ⟩ i

/-- Functorial scalar base change `mapScalars φ` sends `D R i` to `D S i`. -/
@[simp, grind =] theorem mapScalars_D {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (i : σ) : mapScalars φ (D R i) = D S i := by
  let _ : Algebra R S := φ.toAlgebra; exact lift_D (k := R) ⟨(X S, D S), isWeylPair_X_D S σ⟩ i

/-- Scalar base change `mapScalars φ` acts on `ofMvPolynomialX` via `MvPolynomial.map φ`. -/
@[simp, grind =] theorem mapScalars_ofMvPolynomialX {R S σ : Type*} [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (p : MvPolynomial σ R) :
    mapScalars φ (ofMvPolynomialX R σ p) = ofMvPolynomialX S σ (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on <;> simp_all

/-- The underlying ring hom of `mapScalarsAlgHom R S σ` equals `mapScalars (algebraMap R S)`. -/
@[simp, grind =] theorem coe_mapScalarsAlgHom (R S σ : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] : (mapScalarsAlgHom R S σ : WeylAlgebra R σ →+* WeylAlgebra S σ) =
      mapScalars (algebraMap R S) := by
  ext w; induction w using induction_on with
  | halg r => rw [AlgHom.coe_toRingHom, AlgHom.commutes, mapScalars_algebraMap,
      IsScalarTower.algebraMap_apply R S (WeylAlgebra S σ)]
  | hX _ | hD _ => simp
  | hadd _ _ ih₁ ih₂ =>
    rw [AlgHom.coe_toRingHom, map_add, map_add, ← AlgHom.coe_toRingHom, ih₁, ih₂]
  | hmul _ _ ih₁ ih₂ =>
    rw [AlgHom.coe_toRingHom, map_mul, map_mul, ← AlgHom.coe_toRingHom, ih₁, ih₂]

/-- Functoriality of `mapScalars` on the identity ring homomorphism `RingHom.id R`. -/
@[simp] theorem mapScalars_id (R σ : Type*) [CommSemiring R] :
    mapScalars (σ := σ) (RingHom.id R) = RingHom.id (WeylAlgebra R σ) := by
  ext w; induction w using induction_on <;> simp_all

/-- Functoriality of `mapScalars` under ring-homomorphism composition. -/
theorem mapScalars_comp {R S T σ : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    (ψ : S →+* T) (φ : R →+* S) :
    mapScalars (σ := σ) (ψ.comp φ) = (mapScalars ψ).comp (mapScalars φ) := by
  ext w; induction w using induction_on <;> simp_all

end ScalarBaseChange

section LocalizationModule

variable (R : Type*) [CommRing R] {σ : Type*} (f : MvPolynomial σ R)

/-- Extension of `MvPolynomial.pderiv i` to an `R`-derivation on `Localization.Away f`. -/
noncomputable def locPderiv (i : σ) : Derivation R (Localization.Away f) (Localization.Away f) :=
  ((Algebra.linearMap (MvPolynomial σ R) (Localization.Away f)).compDer
    (MvPolynomial.pderiv i)).extendOfIsLocalization (Submonoid.powers f)

/-- Definitional expansion of `WeylAlgebra.locPderiv`. -/
theorem locPderiv_def (i : σ) :
    locPderiv R f i = ((Algebra.linearMap (MvPolynomial σ R) (Localization.Away f)).compDer
      (MvPolynomial.pderiv i)).extendOfIsLocalization (Submonoid.powers f) := by rfl

/-- On polynomial elements, `locPderiv R f i` agrees with `MvPolynomial.pderiv i`. -/
@[simp, grind =] theorem locPderiv_algebraMap (i : σ) (g : MvPolynomial σ R) :
    locPderiv R f i (algebraMap (MvPolynomial σ R) (Localization.Away f) g) =
      algebraMap (MvPolynomial σ R) (Localization.Away f) (MvPolynomial.pderiv i g) := by
  simp [locPderiv]

/-- Quotient rule `∂_i(g / f^k) = (f ∂_i g - k • (g ∂_i f)) / f^{k + 1}`. -/
theorem locPderiv_mk'_pow (i : σ) (g : MvPolynomial σ R) (k : ℕ) :
    locPderiv R f i
        (IsLocalization.mk' (Localization.Away f) g (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) =
      IsLocalization.mk' (Localization.Away f)
        (f * MvPolynomial.pderiv i g - k • (g * MvPolynomial.pderiv i f))
        (⟨f ^ (k + 1), k + 1, rfl⟩ : Submonoid.powers f) := by
  set L := Localization.Away f
  let sk : Submonoid.powers f := ⟨f ^ k, k, rfl⟩
  let sk1 : Submonoid.powers f := ⟨f ^ (k + 1), k + 1, rfl⟩
  have hrel := IsLocalization.mk'_spec' L g sk
  have hder := congrArg (locPderiv R f i) hrel
  rw [Derivation.leibniz, locPderiv_algebraMap, locPderiv_algebraMap,
    Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hder
  apply (IsLocalization.map_units L sk1).mul_right_inj.mp
  change algebraMap (MvPolynomial σ R) L (f ^ (k + 1)) * _ =
    algebraMap (MvPolynomial σ R) L (f ^ (k + 1)) * IsLocalization.mk' L _ sk1
  rw [IsLocalization.mk'_spec' L _ sk1, pow_succ', map_mul, mul_assoc,
    eq_sub_of_add_eq hder, mul_sub, map_sub, ← map_mul]; congr 1
  rcases k with _ | k
  · simp
  · rw [map_nsmul, map_nsmul, mul_smul_comm, mul_smul_comm, Nat.add_sub_cancel]; congr 1
    rw [show algebraMap (MvPolynomial σ R) L f * (IsLocalization.mk' L g sk *
        algebraMap (MvPolynomial σ R) L (f ^ k * MvPolynomial.pderiv i f)) =
        (algebraMap (MvPolynomial σ R) L (f ^ (k + 1)) * IsLocalization.mk' L g sk) *
          algebraMap (MvPolynomial σ R) L (MvPolynomial.pderiv i f) by
      rw [pow_succ', map_mul, map_mul]; ring, hrel, map_mul]

private lemma locPderiv_comm (i j : σ) (u : Localization.Away f) :
    locPderiv R f i (locPderiv R f j u) = locPderiv R f j (locPderiv R f i u) := by
  let D_ij : Derivation R (Localization.Away f) (Localization.Away f) :=
    ⁅locPderiv R f i, locPderiv R f j⁆
  have hzero : (D_ij : Localization.Away f → Localization.Away f) = 0 :=
    IsLocalization.eq_of_leibniz (Submonoid.powers f) (δ₁ := D_ij) (δ₂ := 0)
      (fun x y ↦ D_ij.leibniz x y) (fun _ _ ↦ by simp) (fun p ↦ by
        change locPderiv R f i (locPderiv R f j (algebraMap _ _ p)) -
          locPderiv R f j (locPderiv R f i (algebraMap _ _ p)) = 0
        simp [MvPolynomial.pderiv_comm i j p])
  exact sub_eq_zero.mp (congrFun hzero u)

/-- Coordinate multiplications and `locPderiv R f i` form a Weyl pair on `Localization.Away f`. -/
theorem isWeylPair_localizationAway :
    IsWeylPair (fun i : σ ↦ LinearMap.mulLeft R
        (algebraMap (MvPolynomial σ R) (Localization.Away f) (MvPolynomial.X i)))
      (fun i : σ ↦ (locPderiv R f i).toLinearMap) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ LinearMap.ext (locPderiv_comm R f i j),
    fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · ext u; simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply]; exact mul_left_comm _ _ u
  · ext u; simp [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne hij.symm]
  · ext u; simp [Derivation.leibniz]

/-- Canonical `R`-algebra map `WeylAlgebra R σ →ₐ[R] Module.End R (Localization.Away f)`. -/
noncomputable def toLocalizationEndAlgHom :
    WeylAlgebra R σ →ₐ[R] Module.End R (Localization.Away f) :=
  lift R ⟨(fun i ↦ LinearMap.mulLeft R
      (algebraMap (MvPolynomial σ R) (Localization.Away f) (MvPolynomial.X i)),
    fun i ↦ (locPderiv R f i).toLinearMap), isWeylPair_localizationAway R f⟩

/-- Definitional expansion of `WeylAlgebra.toLocalizationEndAlgHom`. -/
theorem toLocalizationEndAlgHom_def :
    toLocalizationEndAlgHom R f = lift R ⟨(fun i ↦ LinearMap.mulLeft R
      (algebraMap (MvPolynomial σ R) (Localization.Away f) (MvPolynomial.X i)),
      fun i ↦ (locPderiv R f i).toLinearMap), isWeylPair_localizationAway R f⟩ := by rfl

/-- `toLocalizationEndAlgHom R f` sends `X R i` to left multiplication by `MvPolynomial.X i`. -/
@[simp, grind =] theorem toLocalizationEndAlgHom_X (i : σ) :
    toLocalizationEndAlgHom R f (X R i) = LinearMap.mulLeft R
      (algebraMap (MvPolynomial σ R) (Localization.Away f) (MvPolynomial.X i)) := lift_X _ i

/-- `toLocalizationEndAlgHom R f` sends `D R i` to the derivation `locPderiv R f i`. -/
@[simp, grind =] theorem toLocalizationEndAlgHom_D (i : σ) :
    toLocalizationEndAlgHom R f (D R i) = (locPderiv R f i).toLinearMap := lift_D _ i

/-- Canonical left `WeylAlgebra R σ`-scalar action on `Localization.Away f`. -/
noncomputable instance instSMulLocalizationAway :
    SMul (WeylAlgebra R σ) (Localization.Away f) where smul w u := toLocalizationEndAlgHom R f w u

/-- Canonical left `WeylAlgebra R σ`-module structure on `Localization.Away f`. -/
noncomputable instance instModuleLocalizationAway :
    Module (WeylAlgebra R σ) (Localization.Away f) :=
  Module.compHom (Localization.Away f) (toLocalizationEndAlgHom R f).toRingHom

/-- Scalar tower compatibility `IsScalarTower R (WeylAlgebra R σ) (Localization.Away f)`. -/
instance instIsScalarTowerLocalizationAway :
    IsScalarTower R (WeylAlgebra R σ) (Localization.Away f) where
  smul_assoc r w u := by
    change toLocalizationEndAlgHom R f (r • w) u = r • toLocalizationEndAlgHom R f w u
    rw [map_smul, LinearMap.smul_apply]

variable {R f}

/-- Action of the coordinate generator `X R i` on `Localization.Away f`. -/
@[simp, grind =] theorem X_smul_localizationAway (i : σ) (u : Localization.Away f) :
    X R i • u = algebraMap (MvPolynomial σ R) (Localization.Away f) (MvPolynomial.X i) * u := by
  change toLocalizationEndAlgHom R f (X R i) u = _; simp

/-- Action of the differential generator `D R i` on `Localization.Away f` via `locPderiv`. -/
@[simp, grind =] theorem D_smul_localizationAway (i : σ) (u : Localization.Away f) :
    D R i • u = locPderiv R f i u := by change toLocalizationEndAlgHom R f (D R i) u = _; simp

/-- Action of `ofMvPolynomialX R σ p` on `Localization.Away f` is multiplication by `p`. -/
@[simp, grind =] theorem ofMvPolynomialX_smul_localizationAway (p : MvPolynomial σ R)
    (u : Localization.Away f) :
    ofMvPolynomialX R σ p • u = algebraMap (MvPolynomial σ R) (Localization.Away f) p * u := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [ofMvPolynomialX_C, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul,
      ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (Localization.Away f), Algebra.smul_def]
  | add _ _ ih₁ ih₂ => rw [map_add, add_smul, ih₁, ih₂, map_add, add_mul]
  | mul_X p i ih => rw [mul_comm p (MvPolynomial.X i), map_mul, ofMvPolynomialX_X, mul_smul, ih,
      X_smul_localizationAway, map_mul, mul_assoc]

variable (R f) in
/-- Canonical `WeylAlgebra R σ`-linear localization map
`MvPolynomial σ R →ₗ[WeylAlgebra R σ] Localization.Away f`. -/
noncomputable def mvPolyToLocalizationLinearMap :
    MvPolynomial σ R →ₗ[WeylAlgebra R σ] Localization.Away f where
  toFun := algebraMap (MvPolynomial σ R) (Localization.Away f); map_add' := map_add _
  map_smul' w g := by
    change algebraMap _ _ (w • g) = w • algebraMap _ _ g
    induction w using induction_on generalizing g with
    | halg r =>
      rw [show algebraMap R (WeylAlgebra R σ) r • g = r • g by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul],
        show algebraMap R (WeylAlgebra R σ) r •
            algebraMap (MvPolynomial σ R) (Localization.Away f) g =
            r • algebraMap (MvPolynomial σ R) (Localization.Away f) g by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul],
        Algebra.smul_def, Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (Localization.Away f)]
    | hX _ | hD _ => simp
    | hadd _ _ ih₁ ih₂ => rw [add_smul, map_add, ih₁, ih₂, add_smul]
    | hmul _ _ ih₁ ih₂ => rw [mul_smul, ih₁, ih₂, mul_smul]

/-- Definitional expansion of `WeylAlgebra.mvPolyToLocalizationLinearMap`. -/
theorem mvPolyToLocalizationLinearMap_def :
    (mvPolyToLocalizationLinearMap R f : MvPolynomial σ R → Localization.Away f) =
      algebraMap (MvPolynomial σ R) (Localization.Away f) := by rfl

/-- Evaluation of `mvPolyToLocalizationLinearMap R f` on a polynomial `g`. -/
@[simp, grind =] theorem mvPolyToLocalizationLinearMap_apply (g : MvPolynomial σ R) :
    mvPolyToLocalizationLinearMap R f g =
      algebraMap (MvPolynomial σ R) (Localization.Away f) g := by rfl

end LocalizationModule

section TwistedLocModule

/-- Rank-one twisted localized module over `Localization.Away f` at parameter `s : S`, modeling
elements `u · f^s` (`u : Localization.Away f`) with logarithmic connection `∂_i + s (∂_i f / f)`. -/
@[ext] structure TwistedLoc (S σ : Type*) [CommRing S] (s : S) (f : MvPolynomial σ S) where
  /-- Underlying localized rational function coefficient in `Localization.Away f`. -/
  val : Localization.Away f

section CarrierInstances

variable {S σ : Type*} [CommRing S] {s : S} {f : MvPolynomial σ S}

/-- Additive commutative group structure on `TwistedLoc S σ s f`. -/
noncomputable instance instAddCommGroupTwistedLoc : AddCommGroup (TwistedLoc S σ s f) where
  add u v := ⟨u.val + v.val⟩; zero := ⟨0⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul z u := ⟨z • u.val⟩
  add_assoc u v w := TwistedLoc.ext (add_assoc u.val v.val w.val)
  zero_add u := TwistedLoc.ext (zero_add u.val); add_zero u := TwistedLoc.ext (add_zero u.val)
  nsmul_zero u := TwistedLoc.ext (zero_smul ℕ u.val)
  nsmul_succ n u := TwistedLoc.ext (succ_nsmul u.val n)
  sub_eq_add_neg u v := TwistedLoc.ext (sub_eq_add_neg u.val v.val)
  zsmul_zero' u := TwistedLoc.ext (zero_smul ℤ u.val)
  zsmul_succ' n u := TwistedLoc.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := TwistedLoc.ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := TwistedLoc.ext (neg_add_cancel u.val)
  add_comm u v := TwistedLoc.ext (add_comm u.val v.val)

/-- The underlying localized coefficient of `0 : TwistedLoc S σ s f` is `0`. -/
@[simp, grind =] theorem TwistedLoc.val_zero : (0 : TwistedLoc S σ s f).val = 0 := by rfl

/-- The underlying localized coefficient of a sum `u + v` in `TwistedLoc S σ s f`. -/
@[simp, grind =] theorem TwistedLoc.val_add (u v : TwistedLoc S σ s f) :
    (u + v).val = u.val + v.val := by rfl

/-- The underlying localized coefficient of the negation `-u` in `TwistedLoc S σ s f`. -/
@[simp, grind =] theorem TwistedLoc.val_neg (u : TwistedLoc S σ s f) : (-u).val = -u.val := by rfl

/-- The underlying localized coefficient of a difference `u - v` in `TwistedLoc S σ s f`. -/
@[simp, grind =] theorem TwistedLoc.val_sub (u v : TwistedLoc S σ s f) :
    (u - v).val = u.val - v.val := by rfl

/-- Module structure over any scalar semiring `R` acting on `Localization.Away f`. -/
noncomputable instance instModuleScalarTwistedLoc {R : Type*} [CommSemiring R]
    [Module R (Localization.Away f)] : Module R (TwistedLoc S σ s f) where
  smul r u := ⟨r • u.val⟩; one_smul u := TwistedLoc.ext (one_smul R u.val)
  mul_smul a b u := TwistedLoc.ext (mul_smul a b u.val); smul_zero a := TwistedLoc.ext (smul_zero a)
  smul_add a u v := TwistedLoc.ext (smul_add a u.val v.val)
  add_smul a b u := TwistedLoc.ext (add_smul a b u.val)
  zero_smul u := TwistedLoc.ext (zero_smul R u.val)

/-- The underlying localized coefficient of a scalar multiple `r • u` in `TwistedLoc S σ s f`. -/
@[simp, grind =] theorem TwistedLoc.val_smul {R : Type*} [CommSemiring R]
    [Module R (Localization.Away f)] (r : R) (u : TwistedLoc S σ s f) :
    (r • u).val = r • u.val := by rfl

/-- Scalar tower compatibility on `TwistedLoc S σ s f` inherited from `Localization.Away f`. -/
instance instIsScalarTowerScalarTwistedLoc {R T : Type*} [CommSemiring R] [CommSemiring T]
    [SMul R T] [Module R (Localization.Away f)] [Module T (Localization.Away f)]
    [IsScalarTower R T (Localization.Away f)] : IsScalarTower R T (TwistedLoc S σ s f) where
  smul_assoc r t u := TwistedLoc.ext (smul_assoc r t u.val)

end CarrierInstances

section TwistedOperators

variable (S σ : Type*) [CommRing S] (s : S) (f : MvPolynomial σ S)

/-- The `i`-th logarithmic derivative `(∂_i f) / f` in `Localization.Away f`. -/
noncomputable def logDeriv (i : σ) : Localization.Away f :=
  IsLocalization.mk' (Localization.Away f) (MvPolynomial.pderiv i f) ⟨f, Submonoid.mem_powers f⟩

/-- Definitional expansion of `WeylAlgebra.logDeriv`. -/
theorem logDeriv_def (i : σ) : logDeriv S σ f i =
    IsLocalization.mk' (Localization.Away f) (MvPolynomial.pderiv i f)
      ⟨f, Submonoid.mem_powers f⟩ := by rfl

/-- Coordinate multiplication operator `u ↦ X_i * u` on `TwistedLoc S σ s f`. -/
noncomputable def twistedMulX (i : σ) : Module.End S (TwistedLoc S σ s f) where
  toFun u := ⟨algebraMap (MvPolynomial σ S) (Localization.Away f) (MvPolynomial.X i) * u.val⟩
  map_add' u v := TwistedLoc.ext (mul_add _ u.val v.val)
  map_smul' r u := TwistedLoc.ext (mul_smul_comm r _ u.val)

/-- Definitional expansion of `WeylAlgebra.twistedMulX`. -/
theorem twistedMulX_def (i : σ) (u : TwistedLoc S σ s f) : twistedMulX S σ s f i u =
    ⟨algebraMap (MvPolynomial σ S) (Localization.Away f) (MvPolynomial.X i) * u.val⟩ := by rfl

/-- Underlying localized coefficient of `twistedMulX S σ s f i u`. -/
@[simp, grind =] theorem val_twistedMulX_apply (i : σ) (u : TwistedLoc S σ s f) :
    (twistedMulX S σ s f i u).val =
      algebraMap (MvPolynomial σ S) (Localization.Away f) (MvPolynomial.X i) * u.val := by rfl

/-- Twisted logarithmic connection `∇_i(u) = ∂_i u + s • ((∂_i f / f) * u)` on
`TwistedLoc S σ s f`. -/
noncomputable def twistedConn (i : σ) : Module.End S (TwistedLoc S σ s f) where
  toFun u := ⟨locPderiv S f i u.val + s • (logDeriv S σ f i * u.val)⟩
  map_add' _ _ := TwistedLoc.ext <| by
    simp only [TwistedLoc.val_add, map_add, mul_add, smul_add]; abel
  map_smul' r _ := TwistedLoc.ext <| by simp only [RingHom.id_apply, TwistedLoc.val_smul,
    Derivation.map_smul, mul_smul_comm, smul_comm s r, smul_add]

/-- Definitional expansion of `WeylAlgebra.twistedConn`. -/
theorem twistedConn_def (i : σ) (u : TwistedLoc S σ s f) :
    twistedConn S σ s f i u = ⟨locPderiv S f i u.val + s • (logDeriv S σ f i * u.val)⟩ := by rfl

/-- Underlying localized coefficient of `twistedConn S σ s f i u`. -/
@[simp, grind =] theorem val_twistedConn_apply (i : σ) (u : TwistedLoc S σ s f) :
    (twistedConn S σ s f i u).val = locPderiv S f i u.val + s • (logDeriv S σ f i * u.val) := by rfl

private lemma logDeriv_comm (i j : σ) :
    locPderiv S f i (logDeriv S σ f j) = locPderiv S f j (logDeriv S σ f i) := by
  let sf : Submonoid.powers f := ⟨f, Submonoid.mem_powers f⟩
  let sf2 : Submonoid.powers f := ⟨f ^ 2, 2, rfl⟩
  have hspec : ∀ k : σ, algebraMap (MvPolynomial σ S) (Localization.Away f) f * logDeriv S σ f k =
      algebraMap (MvPolynomial σ S) (Localization.Away f) (MvPolynomial.pderiv k f) :=
    fun k ↦ IsLocalization.mk'_spec' (Localization.Away f) (MvPolynomial.pderiv k f) sf
  apply (IsLocalization.map_units (Localization.Away f) sf2).mul_right_inj.mp
  change algebraMap _ _ (f ^ 2) * locPderiv S f i (logDeriv S σ f j) =
    algebraMap _ _ (f ^ 2) * locPderiv S f j (logDeriv S σ f i)
  have hsq : ∀ i k : σ, algebraMap _ _ (f ^ 2) * locPderiv S f i (logDeriv S σ f k) =
      algebraMap _ _ (f * MvPolynomial.pderiv i (MvPolynomial.pderiv k f) -
        MvPolynomial.pderiv k f * MvPolynomial.pderiv i f) := fun i k ↦ by
    have hleib : algebraMap _ _ f * locPderiv S f i (logDeriv S σ f k) +
        logDeriv S σ f k * algebraMap _ _ (MvPolynomial.pderiv i f) =
        algebraMap _ _ (MvPolynomial.pderiv i (MvPolynomial.pderiv k f)) := by
      simpa only [Derivation.leibniz, locPderiv_algebraMap, smul_eq_mul] using
        congrArg (locPderiv S f i) (hspec k)
    rw [sq, map_mul, mul_assoc, eq_sub_of_add_eq hleib, mul_sub, ← map_mul, map_sub]
    congr 1; rw [← mul_assoc (algebraMap _ _ f) (logDeriv S σ f k), hspec k, ← map_mul]
  rw [hsq i j, hsq j i, MvPolynomial.pderiv_comm i j f,
    mul_comm (MvPolynomial.pderiv j f) (MvPolynomial.pderiv i f)]

/-- `twistedMulX` and `twistedConn` form a Weyl pair in `Module.End S (TwistedLoc S σ s f)`. -/
theorem isWeylPair_twisted : IsWeylPair (twistedMulX S σ s f) (twistedConn S σ s f) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · ext u; exact mul_left_comm _ _ u.val
  · ext u; simp only [mul_apply_eq_comp, val_twistedConn_apply, map_add, Derivation.leibniz,
      smul_eq_mul, mul_add, Algebra.smul_def, Derivation.map_algebraMap]
    rw [locPderiv_comm S f i j u.val, logDeriv_comm S σ f i j]; ring
  · ext u; simp only [mul_apply_eq_comp, val_twistedConn_apply, val_twistedMulX_apply,
      Derivation.leibniz, locPderiv_algebraMap, MvPolynomial.pderiv_X_of_ne hij.symm,
      map_zero, smul_eq_mul, Algebra.smul_def]; ring
  · ext u; simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, TwistedLoc.val_add,
      val_twistedConn_apply, val_twistedMulX_apply, Derivation.leibniz, locPderiv_algebraMap,
      MvPolynomial.pderiv_X_self, map_one, smul_eq_mul, Algebra.smul_def]; ring

/-- Canonical `S`-algebra map `WeylAlgebra S σ →ₐ[S] Module.End S (TwistedLoc S σ s f)`. -/
noncomputable def toTwistedLocEndAlgHom :
    WeylAlgebra S σ →ₐ[S] Module.End S (TwistedLoc S σ s f) :=
  lift S ⟨(twistedMulX S σ s f, twistedConn S σ s f), isWeylPair_twisted S σ s f⟩

/-- Definitional expansion of `WeylAlgebra.toTwistedLocEndAlgHom`. -/
theorem toTwistedLocEndAlgHom_def : toTwistedLocEndAlgHom S σ s f =
    lift S ⟨(twistedMulX S σ s f, twistedConn S σ s f), isWeylPair_twisted S σ s f⟩ := by rfl

/-- `toTwistedLocEndAlgHom S σ s f` sends `X S i` to `twistedMulX S σ s f i`. -/
@[simp, grind =] theorem toTwistedLocEndAlgHom_X (i : σ) :
    toTwistedLocEndAlgHom S σ s f (X S i) = twistedMulX S σ s f i := lift_X _ i

/-- `toTwistedLocEndAlgHom S σ s f` sends `D S i` to `twistedConn S σ s f i`. -/
@[simp, grind =] theorem toTwistedLocEndAlgHom_D (i : σ) :
    toTwistedLocEndAlgHom S σ s f (D S i) = twistedConn S σ s f i := lift_D _ i

/-- Left `WeylAlgebra S σ`-scalar action on `TwistedLoc S σ s f`. -/
noncomputable instance instSMulWeylAlgebraTwistedLoc :
    SMul (WeylAlgebra S σ) (TwistedLoc S σ s f) where smul w u := toTwistedLocEndAlgHom S σ s f w u

/-- Left `WeylAlgebra S σ`-module structure on `TwistedLoc S σ s f`. -/
noncomputable instance instModuleWeylAlgebraTwistedLoc :
    Module (WeylAlgebra S σ) (TwistedLoc S σ s f) :=
  Module.compHom (TwistedLoc S σ s f) (toTwistedLocEndAlgHom S σ s f).toRingHom

/-- Scalar tower compatibility `IsScalarTower R (WeylAlgebra S σ) (TwistedLoc S σ s f)`. -/
instance instIsScalarTowerWeylAlgebraTwistedLoc {R : Type*} [CommSemiring R] [Algebra R S] :
    IsScalarTower R (WeylAlgebra S σ) (TwistedLoc S σ s f) where
  smul_assoc r w u := by
    change toTwistedLocEndAlgHom S σ s f (r • w) u = r • toTwistedLocEndAlgHom S σ s f w u
    rw [← smul_one_smul S r w, map_smul, LinearMap.smul_apply, TwistedLoc.ext_iff,
      TwistedLoc.val_smul, TwistedLoc.val_smul, smul_one_smul]

variable {S σ s f}

/-- Scalar action of `c : S` on `TwistedLoc S σ s f` agrees with the `WeylAlgebra S σ`-action of
`algebraMap S (WeylAlgebra S σ) c`. -/
theorem weyl_scalar_smul_eq (c : S) (u : TwistedLoc S σ s f) :
    c • u = algebraMap S (WeylAlgebra S σ) c • u := by
  rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

/-- Underlying localized coefficient of `X S i • u` in `TwistedLoc S σ s f`. -/
@[simp, grind =] theorem val_X_smul_twistedLoc (i : σ) (u : TwistedLoc S σ s f) :
    (X S i • u).val =
      algebraMap (MvPolynomial σ S) (Localization.Away f) (MvPolynomial.X i) * u.val := by
  change (toTwistedLocEndAlgHom S σ s f (X S i) u).val = _; simp

/-- Underlying localized coefficient of `D S i • u` in `TwistedLoc S σ s f`. -/
@[simp, grind =] theorem val_D_smul_twistedLoc (i : σ) (u : TwistedLoc S σ s f) :
    (D S i • u).val = locPderiv S f i u.val + s • (logDeriv S σ f i * u.val) := by
  change (toTwistedLocEndAlgHom S σ s f (D S i) u).val = _; simp

/-- Underlying localized coefficient of `ofMvPolynomialX S σ p • u` in `TwistedLoc S σ s f`. -/
@[simp, grind =] theorem val_ofMvPolynomialX_smul_twistedLoc (p : MvPolynomial σ S)
    (u : TwistedLoc S σ s f) : (ofMvPolynomialX S σ p • u).val =
      algebraMap (MvPolynomial σ S) (Localization.Away f) p * u.val := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [ofMvPolynomialX_C, ← weyl_scalar_smul_eq, TwistedLoc.val_smul,
      ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply S (MvPolynomial σ S) (Localization.Away f), Algebra.smul_def]
  | add _ _ ih₁ ih₂ => rw [map_add, add_smul, TwistedLoc.val_add, ih₁, ih₂, map_add, add_mul]
  | mul_X p i ih => rw [mul_comm p (MvPolynomial.X i), map_mul, ofMvPolynomialX_X, mul_smul,
      val_X_smul_twistedLoc, ih, map_mul, mul_assoc]

/-- Quotient-rule formula for `D S i` acting on `⟨g / f^k⟩` in `TwistedLoc S σ s f`. -/
theorem val_D_smul_twistedLoc_mk'_pow (i : σ) (g : MvPolynomial σ S) (k : ℕ) :
    (D S i • (⟨IsLocalization.mk' (Localization.Away f) g
      (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)⟩ : TwistedLoc S σ s f)).val =
      IsLocalization.mk' (Localization.Away f)
        (f * MvPolynomial.pderiv i g + s • (g * MvPolynomial.pderiv i f) -
          k • (g * MvPolynomial.pderiv i f))
        (⟨f ^ (k + 1), k + 1, rfl⟩ : Submonoid.powers f) := by
  set L := Localization.Away f
  let sk : Submonoid.powers f := ⟨f ^ k, k, rfl⟩
  let sk1 : Submonoid.powers f := ⟨f ^ (k + 1), k + 1, rfl⟩
  let sf : Submonoid.powers f := ⟨f, Submonoid.mem_powers f⟩
  rw [val_D_smul_twistedLoc, locPderiv_mk'_pow, logDeriv_def]
  apply (IsLocalization.map_units L sk1).mul_right_inj.mp
  change algebraMap (MvPolynomial σ S) L (f ^ (k + 1)) * _ =
    algebraMap (MvPolynomial σ S) L (f ^ (k + 1)) * _
  rw [mul_add, IsLocalization.mk'_spec' L _ sk1, IsLocalization.mk'_spec' L _ sk1, mul_smul_comm]
  have hmul : algebraMap (MvPolynomial σ S) L (f ^ (k + 1)) *
      (IsLocalization.mk' L (MvPolynomial.pderiv i f) sf * IsLocalization.mk' L g sk) =
      algebraMap (MvPolynomial σ S) L (g * MvPolynomial.pderiv i f) := by
    rw [show algebraMap (MvPolynomial σ S) L (f ^ (k + 1)) *
        (IsLocalization.mk' L (MvPolynomial.pderiv i f) sf * IsLocalization.mk' L g sk) =
        (algebraMap (MvPolynomial σ S) L f * IsLocalization.mk' L (MvPolynomial.pderiv i f) sf) *
          (algebraMap (MvPolynomial σ S) L (f ^ k) * IsLocalization.mk' L g sk) by
      rw [pow_succ', map_mul]; ring,
      IsLocalization.mk'_spec' L _ sf, IsLocalization.mk'_spec' L g sk, ← map_mul, mul_comm]
  have hsmul : s • algebraMap (MvPolynomial σ S) L (g * MvPolynomial.pderiv i f) =
      algebraMap (MvPolynomial σ S) L (s • (g * MvPolynomial.pderiv i f)) := by
    rw [Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply S (MvPolynomial σ S) L, ← RingHom.map_mul]
  rw [hmul, hsmul, RingHom.map_sub, RingHom.map_sub, RingHom.map_add]; abel

variable (S σ f) in
/-- At `s = 0`, `TwistedLoc S σ 0 f` is `WeylAlgebra S σ`-linearly isomorphic to
`Localization.Away f`. -/
noncomputable def twistedLocZeroLinearEquiv :
    TwistedLoc S σ (0 : S) f ≃ₗ[WeylAlgebra S σ] Localization.Away f where
  toFun u := u.val; invFun x := ⟨x⟩; left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' w u := by
    change (w • u).val = w • u.val
    induction w using induction_on generalizing u with
    | halg r => rw [← weyl_scalar_smul_eq, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul,
        TwistedLoc.val_smul]
    | hX _ | hD _ => simp
    | hadd _ _ ih₁ ih₂ => rw [add_smul, TwistedLoc.val_add, ih₁, ih₂, add_smul]
    | hmul _ _ ih₁ ih₂ => rw [mul_smul, ih₁, ih₂, mul_smul]

/-- Forward application of `twistedLocZeroLinearEquiv S σ f` extracts `u.val`. -/
@[simp, grind =] theorem twistedLocZeroLinearEquiv_apply (u : TwistedLoc S σ (0 : S) f) :
    twistedLocZeroLinearEquiv S σ f u = u.val := by rfl

/-- Inverse application of `twistedLocZeroLinearEquiv S σ f` wraps `x` into `TwistedLoc`. -/
@[simp, grind =] theorem twistedLocZeroLinearEquiv_symm_apply (x : Localization.Away f) :
    (twistedLocZeroLinearEquiv S σ f).symm x = ⟨x⟩ := by rfl

end TwistedOperators

section TwistedFunctoriality

private lemma awayMap_algebraMap {S S' σ : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') (f p : MvPolynomial σ S) :
    Localization.awayMap (MvPolynomial.map φ) f (algebraMap _ (Localization.Away f) p) =
      algebraMap _ (Localization.Away (MvPolynomial.map φ f)) (MvPolynomial.map φ p) :=
  IsLocalization.map_eq _ p

private lemma awayMap_locPderiv {S S' σ : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') (f : MvPolynomial σ S) (i : σ) (u : Localization.Away f) :
    Localization.awayMap (MvPolynomial.map φ) f (locPderiv S f i u) =
      locPderiv S' (MvPolynomial.map φ f) i (Localization.awayMap (MvPolynomial.map φ) f u) := by
  let ψ := Localization.awayMap (MvPolynomial.map φ) f
  let _ : MulAction (Localization.Away f) (Localization.Away (MvPolynomial.map φ f)) :=
    MulAction.compHom _ ψ.toMonoidHom
  exact congrFun (IsLocalization.eq_of_leibniz (Submonoid.powers f)
    (δ₁ := fun z ↦ ψ (locPderiv S f i z))
    (δ₂ := fun z ↦ locPderiv S' (MvPolynomial.map φ f) i (ψ z))
    (fun _ _ ↦ by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun _ _ ↦ by rw [map_mul, Derivation.leibniz]; rfl)
    (fun p ↦ by rw [locPderiv_algebraMap, awayMap_algebraMap, awayMap_algebraMap,
      locPderiv_algebraMap, MvPolynomial.pderiv_map])) u

private lemma awayMap_logDeriv {S S' σ : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') (f : MvPolynomial σ S) (i : σ) :
    Localization.awayMap (MvPolynomial.map φ) f (logDeriv S σ f i) =
      logDeriv S' σ (MvPolynomial.map φ f) i := by
  let sf : Submonoid.powers f := ⟨f, Submonoid.mem_powers f⟩
  let sf' : Submonoid.powers (MvPolynomial.map φ f) :=
    ⟨MvPolynomial.map φ f, Submonoid.mem_powers _⟩
  apply (IsLocalization.map_units (Localization.Away (MvPolynomial.map φ f)) sf').mul_right_inj.mp
  change algebraMap _ _ (MvPolynomial.map φ f) * Localization.awayMap _ f (logDeriv S σ f i) =
    algebraMap _ _ (MvPolynomial.map φ f) * logDeriv S' σ (MvPolynomial.map φ f) i
  calc
    algebraMap _ _ (MvPolynomial.map φ f) * Localization.awayMap _ f (logDeriv S σ f i)
      = Localization.awayMap _ f (algebraMap _ _ f * logDeriv S σ f i) := by
        rw [map_mul, awayMap_algebraMap]
    _ = algebraMap _ _ (MvPolynomial.pderiv i (MvPolynomial.map φ f)) := by
        rw [logDeriv_def, IsLocalization.mk'_spec' _ _ sf, awayMap_algebraMap,
          MvPolynomial.pderiv_map]
    _ = algebraMap _ _ (MvPolynomial.map φ f) * logDeriv S' σ (MvPolynomial.map φ f) i := by
        rw [logDeriv_def, IsLocalization.mk'_spec' _ _ sf']

/-- Functoriality of `TwistedLoc` along `φ : S →+* S'`. -/
noncomputable def TwistedLoc.mapScalars {S S' σ : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') {s : S} {f : MvPolynomial σ S} :
    TwistedLoc S σ s f →+ TwistedLoc S' σ (φ s) (MvPolynomial.map φ f) where
  toFun u := ⟨Localization.awayMap (MvPolynomial.map φ) f u.val⟩
  map_zero' := TwistedLoc.ext (map_zero _); map_add' u v := TwistedLoc.ext (map_add _ u.val v.val)

/-- Definitional expansion of `WeylAlgebra.TwistedLoc.mapScalars`. -/
theorem TwistedLoc.mapScalars_def {S S' σ : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') {s : S} {f : MvPolynomial σ S} (u : TwistedLoc S σ s f) :
    TwistedLoc.mapScalars φ u = ⟨Localization.awayMap (MvPolynomial.map φ) f u.val⟩ := by rfl

/-- Underlying localized coefficient of `TwistedLoc.mapScalars φ u`. -/
@[simp, grind =] theorem TwistedLoc.val_mapScalars {S S' σ : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') {s : S} {f : MvPolynomial σ S} (u : TwistedLoc S σ s f) :
    (TwistedLoc.mapScalars φ u).val = Localization.awayMap (MvPolynomial.map φ) f u.val := by rfl

/-- `TwistedLoc.mapScalars φ` intertwines Weyl algebra actions along `WeylAlgebra.mapScalars φ`. -/
theorem TwistedLoc.mapScalars_weylSMul {S S' σ : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') {s : S} {f : MvPolynomial σ S} (P : WeylAlgebra S σ)
    (u : TwistedLoc S σ s f) :
    TwistedLoc.mapScalars φ (P • u) = WeylAlgebra.mapScalars φ P • TwistedLoc.mapScalars φ u := by
  induction P using induction_on generalizing u with
  | halg r =>
    ext; rw [← weyl_scalar_smul_eq, mapScalars_algebraMap, ← weyl_scalar_smul_eq,
      TwistedLoc.val_mapScalars, TwistedLoc.val_smul, TwistedLoc.val_smul,
      TwistedLoc.val_mapScalars, Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply S (MvPolynomial σ S) (Localization.Away f),
      awayMap_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply S' (MvPolynomial σ S')]
  | hX i => ext; rw [val_mapScalars, val_X_smul_twistedLoc, mapScalars_X, val_X_smul_twistedLoc,
      val_mapScalars, map_mul, awayMap_algebraMap, MvPolynomial.map_X]
  | hD i => ext; rw [val_mapScalars, val_D_smul_twistedLoc, mapScalars_D, val_D_smul_twistedLoc,
      val_mapScalars, map_add, awayMap_locPderiv, Algebra.smul_def, Algebra.smul_def,
      map_mul, map_mul, awayMap_logDeriv,
      IsScalarTower.algebraMap_apply S (MvPolynomial σ S) (Localization.Away f),
      awayMap_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply S' (MvPolynomial σ S')]
  | hadd _ _ ih₁ ih₂ => rw [add_smul, map_add, ih₁, ih₂, map_add, add_smul]
  | hmul _ _ ih₁ ih₂ => rw [mul_smul, ih₁, ih₂, map_mul, mul_smul]

/-- Canonical `WeylAlgebra S σ`-linear congruence isomorphism on `TwistedLoc`. -/
noncomputable def TwistedLoc.congr {S σ : Type*} [CommRing S] {s₁ s₂ : S} (hs : s₁ = s₂)
    {f₁ f₂ : MvPolynomial σ S} (hf : f₁ = f₂) :
    TwistedLoc S σ s₁ f₁ ≃ₗ[WeylAlgebra S σ] TwistedLoc S σ s₂ f₂ :=
  hs ▸ hf ▸ LinearEquiv.refl (WeylAlgebra S σ) (TwistedLoc S σ s₁ f₁)

/-- Definitional expansion of `WeylAlgebra.TwistedLoc.congr`. -/
theorem TwistedLoc.congr_def {S σ : Type*} [CommRing S] {s₁ s₂ : S} (hs : s₁ = s₂)
    {f₁ f₂ : MvPolynomial σ S} (hf : f₁ = f₂) : TwistedLoc.congr hs hf =
      (hs ▸ hf ▸ LinearEquiv.refl (WeylAlgebra S σ) (TwistedLoc S σ s₁ f₁)) := by rfl

/-- Congruence `TwistedLoc.congr rfl rfl` acts as the identity on `TwistedLoc S σ s f`. -/
@[simp, grind =] theorem TwistedLoc.congr_rfl {S σ : Type*} [CommRing S] (s : S)
    (f : MvPolynomial σ S) (u : TwistedLoc S σ s f) :
    TwistedLoc.congr (rfl : s = s) (rfl : f = f) u = u := by rfl

/-- Action of `TwistedLoc.congr` on polynomial elements `⟨algebraMap _ _ p⟩`. -/
theorem TwistedLoc.congr_algebraMap {S σ : Type*} [CommRing S] {s₁ s₂ : S} (hs : s₁ = s₂)
    {f₁ f₂ : MvPolynomial σ S} (hf : f₁ = f₂) (p : MvPolynomial σ S) :
    TwistedLoc.congr hs hf ⟨algebraMap _ _ p⟩ = ⟨algebraMap _ _ p⟩ := by subst hs; subst hf; rfl

/-- Action of `TwistedLoc.congr` composed with `TwistedLoc.mapScalars` on powers `f ^ m`. -/
theorem TwistedLoc.congr_mapScalars_pow {S S' σ : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') {s : S} {s' : S'} (hs : φ s = s') {f : MvPolynomial σ S}
    {f' : MvPolynomial σ S'} (hf : MvPolynomial.map φ f = f') (m : ℕ) :
    TwistedLoc.congr hs hf (TwistedLoc.mapScalars φ (s := s) (f := f)
      ⟨algebraMap _ _ (f ^ m)⟩) = ⟨algebraMap _ _ (f' ^ m)⟩ := by
  have hm : TwistedLoc.mapScalars φ (s := s) (f := f) ⟨algebraMap _ _ (f ^ m)⟩ =
      ⟨algebraMap _ _ (MvPolynomial.map φ f ^ m)⟩ :=
    TwistedLoc.ext ((IsLocalization.map_eq _ _).trans (by rw [map_pow]))
  rw [hm, TwistedLoc.congr_algebraMap, hf]

/-- Multiplication by `f^k` gives a `WeylAlgebra S σ`-linear equivalence from `TwistedLoc S σ s f`
to `TwistedLoc S σ (s - k) f`. -/
noncomputable def TwistedLoc.shiftPowLinearEquiv {S σ : Type*} [CommRing S] (s : S)
    (f : MvPolynomial σ S) (k : ℕ) :
    TwistedLoc S σ s f ≃ₗ[WeylAlgebra S σ] TwistedLoc S σ (s - (k : S)) f where
  toFun u := ⟨algebraMap (MvPolynomial σ S) (Localization.Away f) (f ^ k) * u.val⟩
  invFun v := ⟨IsLocalization.mk' (Localization.Away f) 1
    (⟨f ^ k, k, rfl⟩ : Submonoid.powers f) * v.val⟩
  left_inv u := TwistedLoc.ext <| by
    let sk : Submonoid.powers f := ⟨f ^ k, k, rfl⟩
    change IsLocalization.mk' _ 1 sk * (algebraMap _ _ (f ^ k) * u.val) = u.val
    rw [← mul_assoc, mul_comm _ (algebraMap _ _ (f ^ k)), IsLocalization.mk'_spec' _ 1 sk,
      map_one, one_mul]
  right_inv v := TwistedLoc.ext <| by
    let sk : Submonoid.powers f := ⟨f ^ k, k, rfl⟩
    change algebraMap _ _ (f ^ k) * (IsLocalization.mk' _ 1 sk * v.val) = v.val
    rw [← mul_assoc, IsLocalization.mk'_spec' _ 1 sk, map_one, one_mul]
  map_add' u v := TwistedLoc.ext (mul_add _ u.val v.val)
  map_smul' w u := by
    change (⟨algebraMap _ _ (f ^ k) * (w • u).val⟩ : TwistedLoc S σ (s - k) f) =
      w • ⟨algebraMap _ _ (f ^ k) * u.val⟩
    induction w using induction_on generalizing u with
    | halg r => ext; rw [← weyl_scalar_smul_eq, ← weyl_scalar_smul_eq, TwistedLoc.val_smul,
        TwistedLoc.val_smul, mul_smul_comm]
    | hX _ => ext; simp only [val_X_smul_twistedLoc]; ring
    | hD i =>
      ext; simp only [val_D_smul_twistedLoc]
      let sf : Submonoid.powers f := ⟨f, Submonoid.mem_powers f⟩
      have hpow_der : algebraMap (MvPolynomial σ S) (Localization.Away f)
          (MvPolynomial.pderiv i (f ^ k)) =
          (k : S) • (algebraMap (MvPolynomial σ S) (Localization.Away f) (f ^ k) *
            logDeriv S σ f i) := by
        rcases k with _ | k
        · simp
        · rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, map_nsmul, map_mul,
            pow_succ', map_mul, Nat.cast_smul_eq_nsmul]; congr 1
          rw [← IsLocalization.mk'_spec' (Localization.Away f) (MvPolynomial.pderiv i f) sf,
            ← logDeriv_def]; ring
      rw [Derivation.leibniz, locPderiv_algebraMap, smul_eq_mul, smul_eq_mul, hpow_der,
        Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_sub]; ring
    | hadd _ _ ih₁ ih₂ => rw [add_smul, add_smul, ← ih₁, ← ih₂]; ext; exact mul_add _ _ _
    | hmul _ _ ih₁ ih₂ => rw [mul_smul, ih₁, ih₂, mul_smul]

/-- Underlying localized coefficient of `TwistedLoc.shiftPowLinearEquiv s f k u`. -/
@[simp, grind =] theorem TwistedLoc.val_shiftPowLinearEquiv_apply {S σ : Type*} [CommRing S] (s : S)
    (f : MvPolynomial σ S) (k : ℕ) (u : TwistedLoc S σ s f) :
    (TwistedLoc.shiftPowLinearEquiv s f k u).val =
      algebraMap (MvPolynomial σ S) (Localization.Away f) (f ^ k) * u.val := by rfl

/-- Underlying localized coefficient of `(TwistedLoc.shiftPowLinearEquiv s f k).symm v`. -/
@[simp, grind =] theorem TwistedLoc.val_shiftPowLinearEquiv_symm_apply {S σ : Type*} [CommRing S]
    (s : S) (f : MvPolynomial σ S) (k : ℕ) (v : TwistedLoc S σ (s - (k : S)) f) :
    ((TwistedLoc.shiftPowLinearEquiv s f k).symm v).val =
      IsLocalization.mk' (Localization.Away f) 1
        (⟨f ^ k, k, rfl⟩ : Submonoid.powers f) * v.val := by rfl

end TwistedFunctoriality

end TwistedLocModule

end WeylAlgebra
