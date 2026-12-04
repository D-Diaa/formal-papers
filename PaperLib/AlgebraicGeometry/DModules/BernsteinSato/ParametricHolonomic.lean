module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.TwistedLoc
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Parametric `f^s`-Modules and Holonomicity of Localized and Parametric `D`-Modules

This module defines the parametric `f^s`-module `WeylAlgebra.ParametricFsModule K σ f` over
`WeylAlgebra (RatFunc K) σ`, its generators `fsGen`, `fsShiftGen`, `fsPowGen`, the parametric
operator subalgebra `WeylAlgebra.parametricSubalgebra`, the Bernstein–Sato ideal
`WeylAlgebra.bernsteinSatoIdeal`, and the Bernstein–Sato polynomial
`WeylAlgebra.bernsteinSatoPolynomial`, and establishes pole-order holonomic filtrations and
holonomicity (hence Noetherianity, Artinianity, and finite generation in characteristic zero) for
`TwistedLoc F σ s f`, `Localization.Away f`, and `ParametricFsModule K σ f`.

## Main declarations

- `WeylAlgebra.ParametricFsModule`, `WeylAlgebra.fsGen`, `WeylAlgebra.fsShiftGen`,
  `WeylAlgebra.fsPowGen`, `WeylAlgebra.ofMvPolynomialX_map_smul_fsPowGen`: parametric `f^s`-module
  and its power generators.
- `WeylAlgebra.polyToRatFuncWeylAlgHom`, `WeylAlgebra.parametricSubalgebra`,
  `WeylAlgebra.parametricSubalgebra_eq_adjoin`, `WeylAlgebra.bernsteinSatoIdeal`,
  `WeylAlgebra.bernsteinSatoPolynomial`: parametric operator subalgebra, Bernstein–Sato ideal, and
  Bernstein–Sato polynomial.
- `WeylAlgebra.isHolonomic_twistedLoc`, `WeylAlgebra.locPoleFiltration`,
  `WeylAlgebra.isHolonomicFiltration_locPoleFiltration`, `WeylAlgebra.isHolonomic_localizationAway`,
  `WeylAlgebra.isNoetherian_localizationAway`, `WeylAlgebra.isArtinian_localizationAway`,
  `WeylAlgebra.moduleFinite_localizationAway`: pole-order holonomic filtration and finiteness
  properties for `Localization.Away f`.
- `WeylAlgebra.parametricPoleFiltration`,
  `WeylAlgebra.isHolonomicFiltration_parametricPoleFiltration`,
  `WeylAlgebra.isHolonomic_parametricFsModule`, `WeylAlgebra.isNoetherian_parametricFsModule`,
  `WeylAlgebra.isArtinian_parametricFsModule`, `WeylAlgebra.moduleFinite_parametricFsModule`:
  pole-order holonomic filtration and finiteness properties for `ParametricFsModule K σ f`.
-/

public section

open scoped Polynomial

namespace WeylAlgebra

section ParametricFsDefs

variable (K σ : Type*) [Field K]

/-- The parametric `f^s`-module `𝓜_f` over `WeylAlgebra (RatFunc K) σ`, realized as
`TwistedLoc (RatFunc K) σ RatFunc.X (MvPolynomial.map (algebraMap K (RatFunc K)) f)`. -/
abbrev ParametricFsModule (f : MvPolynomial σ K) : Type _ :=
  TwistedLoc (RatFunc K) σ RatFunc.X (MvPolynomial.map (algebraMap K (RatFunc K)) f)

/-- Formal generator `f^s := ⟨1⟩` of `ParametricFsModule K σ f`. -/
noncomputable def fsGen (f : MvPolynomial σ K) : ParametricFsModule K σ f := ⟨1⟩

/-- Definitional expansion of `WeylAlgebra.fsGen`. -/
theorem fsGen_def (f : MvPolynomial σ K) : fsGen K σ f = ⟨1⟩ := by rfl

/-- The underlying localized coefficient of `fsGen K σ f` is `1`. -/
@[simp, grind =] theorem val_fsGen (f : MvPolynomial σ K) : (fsGen K σ f).val = 1 := by rfl

/-- Shifted generator `f^{s + 1} := f • f^s` of `ParametricFsModule K σ f`. -/
noncomputable def fsShiftGen (f : MvPolynomial σ K) : ParametricFsModule K σ f :=
  ⟨algebraMap (MvPolynomial σ (RatFunc K)) _ (MvPolynomial.map (algebraMap K (RatFunc K)) f)⟩

/-- Definitional expansion of `WeylAlgebra.fsShiftGen`. -/
theorem fsShiftGen_def (f : MvPolynomial σ K) : fsShiftGen K σ f =
    ⟨algebraMap (MvPolynomial σ (RatFunc K)) _
      (MvPolynomial.map (algebraMap K (RatFunc K)) f)⟩ := by rfl

/-- The underlying localized coefficient of `fsShiftGen K σ f` is the image of `f`. -/
@[simp, grind =] theorem val_fsShiftGen (f : MvPolynomial σ K) : (fsShiftGen K σ f).val =
    algebraMap (MvPolynomial σ (RatFunc K)) _
      (MvPolynomial.map (algebraMap K (RatFunc K)) f) := by rfl

/-- Higher-power generator `f^{s + k} := f^k • f^s` (`k : ℕ`) of `ParametricFsModule K σ f`. -/
noncomputable def fsPowGen (f : MvPolynomial σ K) (k : ℕ) : ParametricFsModule K σ f :=
  ⟨algebraMap (MvPolynomial σ (RatFunc K)) _ (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ k)⟩

/-- Definitional expansion of `WeylAlgebra.fsPowGen`. -/
theorem fsPowGen_def (f : MvPolynomial σ K) (k : ℕ) : fsPowGen K σ f k =
    ⟨algebraMap (MvPolynomial σ (RatFunc K)) _
      (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ k)⟩ := by rfl

/-- The underlying localized coefficient of `fsPowGen K σ f k` is the image of `f ^ k`. -/
@[simp, grind =] theorem val_fsPowGen (f : MvPolynomial σ K) (k : ℕ) : (fsPowGen K σ f k).val =
    algebraMap (MvPolynomial σ (RatFunc K)) _
      (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ k) := by rfl

/-- The zeroth power generator `fsPowGen K σ f 0` equals `fsGen K σ f`. -/
@[simp, grind =] theorem fsPowGen_zero (f : MvPolynomial σ K) :
    fsPowGen K σ f 0 = fsGen K σ f := by ext; rw [val_fsPowGen, pow_zero, map_one, val_fsGen]

/-- The first power generator `fsPowGen K σ f 1` equals `fsShiftGen K σ f`. -/
@[simp, grind =] theorem fsPowGen_one (f : MvPolynomial σ K) :
    fsPowGen K σ f 1 = fsShiftGen K σ f := by ext; simp

/-- Action of `ofMvPolynomialX (RatFunc K) σ (map f)` shifts `fsPowGen K σ f k` to `k + 1`. -/
theorem ofMvPolynomialX_map_smul_fsPowGen (f : MvPolynomial σ K) (k : ℕ) :
    ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) f) •
      fsPowGen K σ f k = fsPowGen K σ f (k + 1) := by
  ext; rw [val_ofMvPolynomialX_smul_twistedLoc, val_fsPowGen, val_fsPowGen, pow_succ', map_mul]

/-- Canonical `K[X]`-algebra map `WeylAlgebra K[X] σ →ₐ[K[X]] WeylAlgebra (RatFunc K) σ`. -/
noncomputable def polyToRatFuncWeylAlgHom :
    WeylAlgebra K[X] σ →ₐ[K[X]] WeylAlgebra (RatFunc K) σ := mapScalarsAlgHom K[X] (RatFunc K) σ

/-- Definitional expansion of `WeylAlgebra.polyToRatFuncWeylAlgHom`. -/
theorem polyToRatFuncWeylAlgHom_def :
    polyToRatFuncWeylAlgHom K σ = mapScalarsAlgHom K[X] (RatFunc K) σ := by rfl

/-- `polyToRatFuncWeylAlgHom K σ` sends coordinate generator `X K[X] i` to `X (RatFunc K) i`. -/
@[simp, grind =] theorem polyToRatFuncWeylAlgHom_X (i : σ) :
    polyToRatFuncWeylAlgHom K σ (X K[X] i) = X (RatFunc K) i :=
  mapScalarsAlgHom_X K[X] (RatFunc K) σ i

/-- `polyToRatFuncWeylAlgHom K σ` sends differential generator `D K[X] i` to `D (RatFunc K) i`. -/
@[simp, grind =] theorem polyToRatFuncWeylAlgHom_D (i : σ) :
    polyToRatFuncWeylAlgHom K σ (D K[X] i) = D (RatFunc K) i :=
  mapScalarsAlgHom_D K[X] (RatFunc K) σ i

/-- The parametric operator `K[X]`-subalgebra `W_σ(K)[s] ⊆ WeylAlgebra (RatFunc K) σ`. -/
noncomputable def parametricSubalgebra : Subalgebra K[X] (WeylAlgebra (RatFunc K) σ) :=
  (polyToRatFuncWeylAlgHom K σ).range

/-- Definitional expansion of `WeylAlgebra.parametricSubalgebra`. -/
theorem parametricSubalgebra_def :
    parametricSubalgebra K σ = (polyToRatFuncWeylAlgHom K σ).range := by rfl

/-- Membership characterization for `parametricSubalgebra K σ`. -/
@[grind =] theorem mem_parametricSubalgebra_iff {Q : WeylAlgebra (RatFunc K) σ} :
    Q ∈ parametricSubalgebra K σ ↔ ∃ P : WeylAlgebra K[X] σ, polyToRatFuncWeylAlgHom K σ P = Q :=
  Iff.rfl

/-- Coordinate generators `X (RatFunc K) i` belong to `parametricSubalgebra K σ`. -/
theorem X_mem_parametricSubalgebra (i : σ) : X (RatFunc K) i ∈ parametricSubalgebra K σ :=
  ⟨X K[X] i, polyToRatFuncWeylAlgHom_X K σ i⟩

/-- Differential generators `D (RatFunc K) i` belong to `parametricSubalgebra K σ`. -/
theorem D_mem_parametricSubalgebra (i : σ) : D (RatFunc K) i ∈ parametricSubalgebra K σ :=
  ⟨D K[X] i, polyToRatFuncWeylAlgHom_D K σ i⟩

/-- `parametricSubalgebra K σ` equals the `K[X]`-subalgebra generated by `WeylAlgebra K σ`. -/
theorem parametricSubalgebra_eq_adjoin :
    parametricSubalgebra K σ = Algebra.adjoin K[X]
      (Set.range (mapScalars (algebraMap K (RatFunc K)) :
        WeylAlgebra K σ →+* WeylAlgebra (RatFunc K) σ)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨P, rfl⟩; change polyToRatFuncWeylAlgHom K σ P ∈ _
    induction P using induction_on with
    | halg p => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ p
    | hX i => rw [polyToRatFuncWeylAlgHom_X, ← mapScalars_X (algebraMap K (RatFunc K)) i]
              exact Algebra.subset_adjoin ⟨X K i, rfl⟩
    | hD i => rw [polyToRatFuncWeylAlgHom_D, ← mapScalars_D (algebraMap K (RatFunc K)) i]
              exact Algebra.subset_adjoin ⟨D K i, rfl⟩
    | hadd _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | hmul _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂
  · rw [Algebra.adjoin_le_iff]; rintro _ ⟨w, rfl⟩; refine ⟨mapScalars Polynomial.C w, ?_⟩
    change (polyToRatFuncWeylAlgHom K σ : WeylAlgebra K[X] σ →+* WeylAlgebra (RatFunc K) σ)
      (mapScalars Polynomial.C w) = mapScalars (algebraMap K (RatFunc K)) w
    rw [polyToRatFuncWeylAlgHom_def, coe_mapScalarsAlgHom]
    exact (RingHom.congr_fun (mapScalars_comp (σ := σ) (algebraMap K[X] (RatFunc K))
      (Polynomial.C : K →+* K[X])) w).symm

/-- The Bernstein–Sato ideal `ℐ_f ⊆ K[X]` of `f : MvPolynomial σ K`. -/
noncomputable def bernsteinSatoIdeal (f : MvPolynomial σ K) : Ideal K[X] where
  carrier := {b : K[X] | ∃ P ∈ parametricSubalgebra K σ,
    P • fsShiftGen K σ f = algebraMap K[X] (RatFunc K) b • fsGen K σ f}
  add_mem' := by rintro b₁ b₂ ⟨P₁, hP₁, hb₁⟩ ⟨P₂, hP₂, hb₂⟩
                 exact ⟨P₁ + P₂, add_mem hP₁ hP₂, by rw [add_smul, hb₁, hb₂, map_add, add_smul]⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' q b := by
    rintro ⟨P, hP, hb⟩; refine ⟨q • P, Subalgebra.smul_mem _ hP q, ?_⟩
    rw [smul_assoc, hb, smul_eq_mul, map_mul]; ext
    rw [TwistedLoc.val_smul, TwistedLoc.val_smul, TwistedLoc.val_smul, val_fsGen,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply K[X] (RatFunc K), map_mul, mul_assoc]

/-- Definitional expansion of `WeylAlgebra.bernsteinSatoIdeal`. -/
theorem bernsteinSatoIdeal_def (f : MvPolynomial σ K) : (bernsteinSatoIdeal K σ f : Set K[X]) =
    {b : K[X] | ∃ P ∈ parametricSubalgebra K σ,
      P • fsShiftGen K σ f = algebraMap K[X] (RatFunc K) b • fsGen K σ f} := by rfl

variable {K σ} in
/-- Membership characterization for `bernsteinSatoIdeal K σ f` via functional equations. -/
@[grind =] theorem mem_bernsteinSatoIdeal_iff {f : MvPolynomial σ K} {b : K[X]} :
    b ∈ bernsteinSatoIdeal K σ f ↔ ∃ P ∈ parametricSubalgebra K σ,
      P • fsShiftGen K σ f = algebraMap K[X] (RatFunc K) b • fsGen K σ f := Iff.rfl

/-- The Bernstein–Sato polynomial (`b`-function) `b_f(s) ∈ K[X]` of `f : MvPolynomial σ K`. -/
noncomputable def bernsteinSatoPolynomial (f : MvPolynomial σ K) : K[X] :=
  let g := Submodule.IsPrincipal.generator (bernsteinSatoIdeal K σ f)
  g * Polynomial.C g.leadingCoeff⁻¹

/-- Definitional expansion of `WeylAlgebra.bernsteinSatoPolynomial`. -/
theorem bernsteinSatoPolynomial_def (f : MvPolynomial σ K) : bernsteinSatoPolynomial K σ f =
    let g := Submodule.IsPrincipal.generator (bernsteinSatoIdeal K σ f)
    g * Polynomial.C g.leadingCoeff⁻¹ := by rfl

end ParametricFsDefs

section HolonomicityLocalizedAndParametric

private def powElem {M : Type*} [Monoid M] (f : M) (k : ℕ) : Submonoid.powers f := ⟨f ^ k, k, rfl⟩

private lemma totalDegree_map_eq_of_injective {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective p hφ]

private lemma totalDegree_twisted_num_le {S σ : Type*} [CommRing S] (s : S) (f : MvPolynomial σ S)
    (i : σ) {g : MvPolynomial σ S} {k : ℕ} (hg : g.totalDegree ≤ (f.totalDegree + 1) * k) :
    (f * MvPolynomial.pderiv i g + s • (g * MvPolynomial.pderiv i f) -
      k • (g * MvPolynomial.pderiv i f)).totalDegree ≤ (f.totalDegree + 1) * (k + 1) := by
  have hexp : (f.totalDegree + 1) * (k + 1) = (f.totalDegree + 1) * k + f.totalDegree + 1 := by ring
  have h1 : (f * MvPolynomial.pderiv i g).totalDegree ≤ (f.totalDegree + 1) * (k + 1) := by
    have hpg := (MvPolynomial.totalDegree_pderiv_le i g).trans (tsub_le_self.trans hg)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hgf : (g * MvPolynomial.pderiv i f).totalDegree ≤ (f.totalDegree + 1) * (k + 1) := by
    have hpf := (MvPolynomial.totalDegree_pderiv_le i f).trans tsub_le_self
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have h2 := (MvPolynomial.totalDegree_smul_le s _).trans hgf
  have h3 : (-(k • (g * MvPolynomial.pderiv i f))).totalDegree ≤ (f.totalDegree + 1) * (k + 1) := by
    rw [MvPolynomial.totalDegree_neg]; exact (MvPolynomial.totalDegree_smul_le k _).trans hgf
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)

private lemma choose_add_le_pow_mul_pow (m k n : ℕ) :
    ((m + 1) * k + n).choose n ≤ (m + 1) ^ n * (k + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : ((m + 1) * k + n + 1).choose (n + 1) * (n + 1) =
        ((m + 1) * k + n + 1) * ((m + 1) * k + n).choose n := by
      simpa [Nat.add_assoc] using (Nat.add_one_mul_choose_eq ((m + 1) * k + n) n).symm
    have hineq : (m + 1) * k + n + 1 ≤ (m + 1) * (k + 1) * (n + 1) := by
      have h1 := Nat.le_mul_of_pos_right ((m + 1) * k) (Nat.succ_pos n)
      have h2 := Nat.le_mul_of_pos_left (n + 1) (Nat.succ_pos m)
      calc (m + 1) * k + n + 1 = (m + 1) * k + (n + 1) := by omega
        _ ≤ (m + 1) * k * (n + 1) + (m + 1) * (n + 1) := Nat.add_le_add h1 h2
        _ = (m + 1) * (k + 1) * (n + 1) := by ring
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos n)
    calc ((m + 1) * k + n + 1).choose (n + 1) * (n + 1)
        = ((m + 1) * k + n + 1) * ((m + 1) * k + n).choose n := hrec
      _ ≤ ((m + 1) * (k + 1) * (n + 1)) * ((m + 1) ^ n * (k + 1) ^ n) := Nat.mul_le_mul hineq ih
      _ = ((m + 1) ^ (n + 1) * (k + 1) ^ (n + 1)) * (n + 1) := by rw [pow_succ, pow_succ]; ring

private noncomputable def locPoleNumMap (R σ : Type*) [CommRing R] (f : MvPolynomial σ R)
    (k : ℕ) : MvPolynomial σ R →ₗ[R] Localization.Away f where
  toFun g := IsLocalization.mk' (Localization.Away f) g (powElem f k)
  map_add' g₁ g₂ := (IsLocalization.map_units (Localization.Away f) (powElem f k)).mul_right_inj.mp
    (by rw [mul_add, IsLocalization.mk'_spec', IsLocalization.mk'_spec',
      IsLocalization.mk'_spec', map_add])
  map_smul' r g := by rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
    IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (Localization.Away f),
    IsLocalization.mul_mk'_eq_mk'_of_mul]

private noncomputable def twistedPoleNumMap (S σ : Type*) [CommRing S] (s : S)
    (f : MvPolynomial σ S) (k : ℕ) : MvPolynomial σ S →ₗ[S] TwistedLoc S σ s f where
  toFun g := ⟨locPoleNumMap S σ f k g⟩
  map_add' g₁ g₂ := TwistedLoc.ext ((locPoleNumMap S σ f k).map_add g₁ g₂)
  map_smul' r g := TwistedLoc.ext ((locPoleNumMap S σ f k).map_smul r g)

private noncomputable def twistedPoleFiltration (S σ : Type*) [CommRing S] (s : S)
    (f : MvPolynomial σ S) (k : ℕ) : Submodule S (TwistedLoc S σ s f) :=
  (MvPolynomial.restrictTotalDegree σ S ((f.totalDegree + 1) * k)).map
    (twistedPoleNumMap S σ s f k)

private lemma mem_twistedPoleFiltration_iff {S σ : Type*} [CommRing S] {s : S}
    {f : MvPolynomial σ S} {k : ℕ} {u : TwistedLoc S σ s f} :
    u ∈ twistedPoleFiltration S σ s f k ↔
      ∃ g : MvPolynomial σ S, g.totalDegree ≤ (f.totalDegree + 1) * k ∧
        u = ⟨IsLocalization.mk' (Localization.Away f) g
          (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)⟩ := by
  change (∃ g ∈ MvPolynomial.restrictTotalDegree σ S ((f.totalDegree + 1) * k),
    twistedPoleNumMap S σ s f k g = u) ↔ _
  exact ⟨fun ⟨g, hg, hu⟩ ↦ ⟨g, (MvPolynomial.mem_restrictTotalDegree σ _ g).mp hg, hu.symm⟩,
    fun ⟨g, hg, hu⟩ ↦ ⟨g, (MvPolynomial.mem_restrictTotalDegree σ _ g).mpr hg, hu.symm⟩⟩

private lemma mk'_pow_mul_f_step {R σ : Type*} [CommRing R] (f g : MvPolynomial σ R) (k : ℕ) :
    IsLocalization.mk' (Localization.Away f) (f * g) (powElem f (k + 1)) =
      IsLocalization.mk' (Localization.Away f) g (powElem f k) := by
  apply (IsLocalization.map_units (Localization.Away f) (powElem f (k + 1))).mul_right_inj.mp
  rw [IsLocalization.mk'_spec']
  have hspec := IsLocalization.mk'_spec' (Localization.Away f) g (powElem f k)
  change algebraMap _ _ (f * g) = algebraMap _ _ (f ^ (k + 1)) * _
  change algebraMap _ _ (f ^ k) * _ = algebraMap _ _ g at hspec
  rw [map_mul, ← hspec, pow_succ', map_mul, mul_assoc]

private lemma isBernsteinFiltration_twistedPoleFiltration (S σ : Type*) [CommRing S] (s : S)
    (f : MvPolynomial σ S) : IsBernsteinFiltration S σ (twistedPoleFiltration S σ s f) := by
  have hstep : ∀ k : ℕ, twistedPoleFiltration S σ s f k ≤ twistedPoleFiltration S σ s f (k + 1) :=
    fun k u hu ↦ by
      rcases mem_twistedPoleFiltration_iff.mp hu with ⟨g, hg, rfl⟩
      refine mem_twistedPoleFiltration_iff.mpr
        ⟨f * g, (MvPolynomial.totalDegree_mul f g).trans ?_,
          TwistedLoc.ext (mk'_pow_mul_f_step f g k).symm⟩
      have : (f.totalDegree + 1) * (k + 1) = f.totalDegree + (f.totalDegree + 1) * k + 1 := by ring
      omega
  refine IsBernsteinFiltration.of_generators (monotone_nat_of_le_succ hstep)
    (fun i k u hu ↦ ?_) (fun i k u hu ↦ ?_)
  · rcases mem_twistedPoleFiltration_iff.mp hu with ⟨g, hg, rfl⟩
    refine mem_twistedPoleFiltration_iff.mpr ⟨f * (MvPolynomial.X i * g), ?_, ?_⟩
    · have hX : (MvPolynomial.X i : MvPolynomial σ S).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : S)).trans (by simp)
      have hXg := (MvPolynomial.totalDegree_mul (MvPolynomial.X i) g).trans (add_le_add hX hg)
      exact (MvPolynomial.totalDegree_mul _ _).trans
        ((add_le_add le_rfl hXg).trans_eq (by ring))
    · ext; rw [val_X_smul_twistedLoc, IsLocalization.mul_mk'_eq_mk'_of_mul]
      exact (mk'_pow_mul_f_step f (MvPolynomial.X i * g) k).symm
  · rcases mem_twistedPoleFiltration_iff.mp hu with ⟨g, hg, rfl⟩
    exact mem_twistedPoleFiltration_iff.mpr
      ⟨f * MvPolynomial.pderiv i g + s • (g * MvPolynomial.pderiv i f) -
        k • (g * MvPolynomial.pderiv i f), totalDegree_twisted_num_le s f i hg,
        TwistedLoc.ext (val_D_smul_twistedLoc_mk'_pow i g k)⟩

private lemma iSup_twistedPoleFiltration_eq_top (S σ : Type*) [CommRing S] (s : S)
    (f : MvPolynomial σ S) : (⨆ k : ℕ, twistedPoleFiltration S σ s f k) = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  obtain ⟨⟨g, y⟩, huv⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) u.val
  rcases y.2 with ⟨l, hl⟩
  let k := max l g.totalDegree
  have hlk : l ≤ k := le_max_left l g.totalDegree
  refine Submodule.mem_iSup_of_mem k
    ⟨f ^ (k - l) * g, (MvPolynomial.mem_restrictTotalDegree σ _ _).mpr ?_, ?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans <|
      (add_le_add (MvPolynomial.totalDegree_pow f (k - l)) le_rfl).trans <|
        (add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le k l))
          (le_max_right l g.totalDegree)).trans_eq (by ring)
  · ext; have huv' : IsLocalization.mk' (Localization.Away f) g y = u.val := huv
    change IsLocalization.mk' (Localization.Away f) (f ^ (k - l) * g) (powElem f k) = u.val
    rw [← huv']
    let pk := powElem f k
    apply (IsLocalization.map_units (Localization.Away f) pk).mul_right_inj.mp
    have h1 := IsLocalization.mk'_spec' (Localization.Away f) (f ^ (k - l) * g) pk
    have h2 := IsLocalization.mk'_spec' (Localization.Away f) g y
    change algebraMap _ _ (f ^ k) * IsLocalization.mk' _ (f ^ (k - l) * g) pk =
      algebraMap _ _ (f ^ k) * IsLocalization.mk' _ g y
    change algebraMap _ _ (f ^ k) * IsLocalization.mk' _ (f ^ (k - l) * g) pk =
      algebraMap _ _ (f ^ (k - l) * g) at h1
    have hfk : f ^ k = f ^ (k - l) * (y : MvPolynomial σ S) := by
      rw [← hl, ← pow_add, Nat.sub_add_cancel hlk]
    rw [h1, map_mul, ← h2, ← mul_assoc, ← map_mul, ← hfk]

private lemma moduleFinite_twistedPoleFiltration (S σ : Type*) [CommRing S] [Finite σ] (s : S)
    (f : MvPolynomial σ S) (k : ℕ) : Module.Finite S (twistedPoleFiltration S σ s f k) :=
  Module.Finite.map _ (twistedPoleNumMap S σ s f k)

private lemma finrank_twistedPoleFiltration_le_choose (F σ : Type*) [Field F] [Fintype σ] (s : F)
    (f : MvPolynomial σ F) (k : ℕ) :
    Module.finrank F (twistedPoleFiltration F σ s f k) ≤
      ((f.totalDegree + 1) * k + Fintype.card σ).choose (Fintype.card σ) := by
  let S_deg := MvPolynomial.restrictTotalDegree σ F ((f.totalDegree + 1) * k)
  let sur : S_deg →ₗ[F] twistedPoleFiltration F σ s f k :=
    (twistedPoleNumMap F σ s f k).restrict (fun g hg ↦ ⟨g, hg, rfl⟩)
  have hsur : Function.Surjective sur := by rintro ⟨_, ⟨g, hg, rfl⟩⟩; exact ⟨⟨g, hg⟩, rfl⟩
  exact (LinearMap.finrank_le_finrank_of_surjective hsur).trans_eq
    (TauCeti.finrank_restrictTotalDegree σ F ((f.totalDegree + 1) * k))

private lemma isHolonomicFiltration_twistedPoleFiltration (F σ : Type*) [Field F] [Fintype σ]
    (s : F) (f : MvPolynomial σ F) : IsHolonomicFiltration F σ (twistedPoleFiltration F σ s f) :=
  (isHolonomicFiltration_iff F σ _).mpr
    ⟨isBernsteinFiltration_twistedPoleFiltration F σ s f,
      iSup_twistedPoleFiltration_eq_top F σ s f, moduleFinite_twistedPoleFiltration F σ s f,
      (f.totalDegree + 1) ^ Fintype.card σ, 0, fun k _ ↦
        (finrank_twistedPoleFiltration_le_choose F σ s f k).trans
          (choose_add_le_pow_mul_pow f.totalDegree k (Fintype.card σ))⟩

/-- `TwistedLoc F σ s f` is a holonomic left `WeylAlgebra F σ`-module over any field `F` and
finite index set `σ`. -/
theorem isHolonomic_twistedLoc (F σ : Type*) [Field F] [Fintype σ] (s : F)
    (f : MvPolynomial σ F) : IsHolonomic F σ (TwistedLoc F σ s f) :=
  (isHolonomic_iff F σ _).mpr
    ⟨twistedPoleFiltration F σ s f, isHolonomicFiltration_twistedPoleFiltration F σ s f⟩

/-- Pole-order subspace filtration `Γ_k(Localization.Away f)` on `Localization.Away f`. -/
noncomputable def locPoleFiltration (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) (k : ℕ) :
    Submodule R (Localization.Away f) :=
  (MvPolynomial.restrictTotalDegree σ R ((f.totalDegree + 1) * k)).map (locPoleNumMap R σ f k)

/-- Set characterization of `WeylAlgebra.locPoleFiltration`. -/
theorem locPoleFiltration_def (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) (k : ℕ) :
    (locPoleFiltration R σ f k : Set (Localization.Away f)) =
      {u | ∃ g : MvPolynomial σ R, g.totalDegree ≤ (f.totalDegree + 1) * k ∧
        u = IsLocalization.mk' (Localization.Away f) g
          (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)} := by
  ext u; exact ⟨fun ⟨g, hg, hu⟩ ↦ ⟨g, (MvPolynomial.mem_restrictTotalDegree σ _ g).mp hg, hu.symm⟩,
    fun ⟨g, hg, hu⟩ ↦ ⟨g, (MvPolynomial.mem_restrictTotalDegree σ _ g).mpr hg, hu.symm⟩⟩

/-- Membership characterization for the pole-order filtration `locPoleFiltration R σ f k`. -/
@[grind =] theorem mem_locPoleFiltration_iff {R σ : Type*} [CommRing R]
    {f : MvPolynomial σ R} {k : ℕ} {u : Localization.Away f} :
    u ∈ locPoleFiltration R σ f k ↔
      ∃ g : MvPolynomial σ R, g.totalDegree ≤ (f.totalDegree + 1) * k ∧
        u = IsLocalization.mk' (Localization.Away f) g
          (⟨f ^ k, k, rfl⟩ : Submonoid.powers f) := Set.ext_iff.mp (locPoleFiltration_def R σ f k) u

private lemma locPoleFiltration_eq_map (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) (k : ℕ) :
    locPoleFiltration R σ f k = (twistedPoleFiltration R σ (0 : R) f k).map
      ((twistedLocZeroLinearEquiv R σ f).restrictScalars R).toLinearMap := by
  ext u; rw [mem_locPoleFiltration_iff, Submodule.mem_map]
  exact ⟨fun ⟨g, hg, hu⟩ ↦ ⟨⟨u⟩, mem_twistedPoleFiltration_iff.mpr ⟨g, hg, TwistedLoc.ext hu⟩,
      twistedLocZeroLinearEquiv_apply ⟨u⟩⟩,
    by rintro ⟨v, hv, rfl⟩; rcases mem_twistedPoleFiltration_iff.mp hv with ⟨g, hg, rfl⟩
       exact ⟨g, hg, twistedLocZeroLinearEquiv_apply _⟩⟩

/-- `locPoleFiltration R σ f` is a `bernsteinFiltration R σ`-module filtration on
`Localization.Away f`. -/
theorem isBernsteinFiltration_locPoleFiltration (R σ : Type*) [CommRing R]
    (f : MvPolynomial σ R) : IsBernsteinFiltration R σ (locPoleFiltration R σ f) := by
  have hΓ := isBernsteinFiltration_twistedPoleFiltration R σ (0 : R) f
  refine (isBernsteinFiltration_iff R σ _).mpr ⟨fun k l hkl ↦ ?_, fun p q a ha u hu ↦ ?_⟩
  · rw [locPoleFiltration_eq_map, locPoleFiltration_eq_map]; exact Submodule.map_mono (hΓ.mono hkl)
  · rw [locPoleFiltration_eq_map] at hu ⊢; rcases hu with ⟨v, hv, rfl⟩
    exact ⟨a • v, hΓ.smul_mem ha hv, (twistedLocZeroLinearEquiv R σ f).map_smul a v⟩

/-- Exhaustivity `(⨆ k, locPoleFiltration R σ f k) = ⊤`. -/
theorem iSup_locPoleFiltration_eq_top (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) :
    (⨆ k : ℕ, locPoleFiltration R σ f k) = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  have hu : (⟨u⟩ : TwistedLoc R σ (0 : R) f) ∈ ⨆ k, twistedPoleFiltration R σ (0 : R) f k :=
    iSup_twistedPoleFiltration_eq_top R σ (0 : R) f ▸ Submodule.mem_top
  rw [Submodule.mem_iSup_of_directed _
    (isBernsteinFiltration_twistedPoleFiltration R σ 0 f).mono.directed_le] at hu
  obtain ⟨k, hk⟩ := hu
  exact Submodule.mem_iSup_of_mem k (by
    rw [locPoleFiltration_eq_map]; exact ⟨⟨u⟩, hk, twistedLocZeroLinearEquiv_apply ⟨u⟩⟩)

/-- Binomial dimension bound `finrank K (locPoleFiltration K σ f k) ≤ ((m + 1) k + n).choose n`. -/
theorem finrank_locPoleFiltration_le_choose (K σ : Type*) [Field K] [Fintype σ]
    (f : MvPolynomial σ K) (k : ℕ) :
    Module.finrank K (locPoleFiltration K σ f k) ≤
      ((f.totalDegree + 1) * k + Fintype.card σ).choose (Fintype.card σ) := by
  rw [locPoleFiltration_eq_map, ((twistedPoleFiltration K σ (0 : K) f k).equivMapOfInjective
    ((twistedLocZeroLinearEquiv K σ f).restrictScalars K).toLinearMap
    (twistedLocZeroLinearEquiv K σ f).injective).symm.finrank_eq]
  exact finrank_twistedPoleFiltration_le_choose K σ (0 : K) f k

/-- Polynomial dimension bound
`finrank K (locPoleFiltration K σ f k) ≤ (f.totalDegree + 1)^n * (k + 1)^n`. -/
theorem finrank_locPoleFiltration_le_pow (K σ : Type*) [Field K] [Fintype σ]
    (f : MvPolynomial σ K) (k : ℕ) :
    Module.finrank K (locPoleFiltration K σ f k) ≤
      (f.totalDegree + 1) ^ Fintype.card σ * (k + 1) ^ Fintype.card σ :=
  (finrank_locPoleFiltration_le_choose K σ f k).trans
    (choose_add_le_pow_mul_pow f.totalDegree k (Fintype.card σ))

/-- `locPoleFiltration K σ f` is a holonomic filtration on `Localization.Away f`. -/
theorem isHolonomicFiltration_locPoleFiltration (K σ : Type*) [Field K] [Fintype σ]
    (f : MvPolynomial σ K) : IsHolonomicFiltration K σ (locPoleFiltration K σ f) := by
  refine (isHolonomicFiltration_iff K σ _).mpr
    ⟨isBernsteinFiltration_locPoleFiltration K σ f, iSup_locPoleFiltration_eq_top K σ f,
      fun k ↦ ?_, (f.totalDegree + 1) ^ Fintype.card σ, 0,
      fun k _ ↦ finrank_locPoleFiltration_le_pow K σ f k⟩
  have _ := moduleFinite_twistedPoleFiltration K σ (0 : K) f k
  rw [locPoleFiltration_eq_map]
  exact Module.Finite.map (twistedPoleFiltration K σ (0 : K) f k)
    ((twistedLocZeroLinearEquiv K σ f).restrictScalars K).toLinearMap

/-- **Bernstein's holonomicity theorem for `Localization.Away f`**. -/
theorem isHolonomic_localizationAway (K σ : Type*) [Field K] [Fintype σ]
    (f : MvPolynomial σ K) : IsHolonomic K σ (Localization.Away f) :=
  (isHolonomic_iff K σ _).mpr
    ⟨locPoleFiltration K σ f, isHolonomicFiltration_locPoleFiltration K σ f⟩

/-- `Localization.Away f` is Noetherian over `WeylAlgebra K σ` in characteristic zero. -/
theorem isNoetherian_localizationAway (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (f : MvPolynomial σ K) : IsNoetherian (WeylAlgebra K σ) (Localization.Away f) := by
  cases nonempty_fintype σ; exact (isHolonomic_localizationAway K σ f).isNoetherian

/-- `Localization.Away f` is Artinian over `WeylAlgebra K σ` in characteristic zero. -/
theorem isArtinian_localizationAway (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (f : MvPolynomial σ K) : IsArtinian (WeylAlgebra K σ) (Localization.Away f) := by
  cases nonempty_fintype σ; exact (isHolonomic_localizationAway K σ f).isArtinian

/-- `Localization.Away f` is finitely generated over `WeylAlgebra K σ` in characteristic zero. -/
theorem moduleFinite_localizationAway (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (f : MvPolynomial σ K) : Module.Finite (WeylAlgebra K σ) (Localization.Away f) := by
  cases nonempty_fintype σ; exact (isHolonomic_localizationAway K σ f).moduleFinite

/-- Pole-order subspace filtration `Γ_k(𝓜_f)` on `ParametricFsModule K σ f` over `RatFunc K`. -/
noncomputable def parametricPoleFiltration (K σ : Type*) [Field K] (f : MvPolynomial σ K)
    (k : ℕ) : Submodule (RatFunc K) (ParametricFsModule K σ f) :=
  twistedPoleFiltration (RatFunc K) σ RatFunc.X (MvPolynomial.map (algebraMap K (RatFunc K)) f) k

/-- Membership characterization for `parametricPoleFiltration K σ f k`. -/
@[grind =] theorem mem_parametricPoleFiltration_iff {K σ : Type*} [Field K]
    {f : MvPolynomial σ K} {k : ℕ} {u : ParametricFsModule K σ f} :
    u ∈ parametricPoleFiltration K σ f k ↔
      ∃ g : MvPolynomial σ (RatFunc K), g.totalDegree ≤ (f.totalDegree + 1) * k ∧
        u = ⟨IsLocalization.mk' _ g
          (⟨MvPolynomial.map (algebraMap K (RatFunc K)) f ^ k, k, rfl⟩ :
            Submonoid.powers (MvPolynomial.map (algebraMap K (RatFunc K)) f))⟩ := by
  change u ∈ twistedPoleFiltration _ _ _ _ k ↔ _
  rw [mem_twistedPoleFiltration_iff,
    totalDegree_map_eq_of_injective (RingHom.injective (algebraMap K (RatFunc K))) f]

/-- Set characterization of `WeylAlgebra.parametricPoleFiltration`. -/
theorem parametricPoleFiltration_def (K σ : Type*) [Field K] (f : MvPolynomial σ K) (k : ℕ) :
    (parametricPoleFiltration K σ f k : Set (ParametricFsModule K σ f)) =
      {u | ∃ g : MvPolynomial σ (RatFunc K), g.totalDegree ≤ (f.totalDegree + 1) * k ∧
        u = ⟨IsLocalization.mk' _ g
          (⟨MvPolynomial.map (algebraMap K (RatFunc K)) f ^ k, k, rfl⟩ :
            Submonoid.powers (MvPolynomial.map (algebraMap K (RatFunc K)) f))⟩} :=
  Set.ext fun _ ↦ mem_parametricPoleFiltration_iff

/-- `parametricPoleFiltration K σ f` is a `bernsteinFiltration (RatFunc K) σ`-module filtration. -/
theorem isBernsteinFiltration_parametricPoleFiltration (K σ : Type*) [Field K]
    (f : MvPolynomial σ K) :
    IsBernsteinFiltration (RatFunc K) σ (parametricPoleFiltration K σ f) :=
  isBernsteinFiltration_twistedPoleFiltration (RatFunc K) σ RatFunc.X _

/-- Exhaustivity `(⨆ k, parametricPoleFiltration K σ f k) = ⊤`. -/
theorem iSup_parametricPoleFiltration_eq_top (K σ : Type*) [Field K] (f : MvPolynomial σ K) :
    (⨆ k : ℕ, parametricPoleFiltration K σ f k) = ⊤ :=
  iSup_twistedPoleFiltration_eq_top (RatFunc K) σ RatFunc.X _

/-- Binomial dimension bound for `parametricPoleFiltration K σ f k` over `RatFunc K`. -/
theorem finrank_parametricPoleFiltration_le_choose (K σ : Type*) [Field K] [Fintype σ]
    (f : MvPolynomial σ K) (k : ℕ) :
    Module.finrank (RatFunc K) (parametricPoleFiltration K σ f k) ≤
      ((f.totalDegree + 1) * k + Fintype.card σ).choose (Fintype.card σ) := by
  have hb := finrank_twistedPoleFiltration_le_choose (RatFunc K) σ RatFunc.X
    (MvPolynomial.map (algebraMap K (RatFunc K)) f) k
  rwa [totalDegree_map_eq_of_injective (RingHom.injective (algebraMap K (RatFunc K))) f] at hb

/-- `parametricPoleFiltration K σ f` is a holonomic filtration over `WeylAlgebra (RatFunc K) σ`. -/
theorem isHolonomicFiltration_parametricPoleFiltration (K σ : Type*) [Field K] [Fintype σ]
    (f : MvPolynomial σ K) :
    IsHolonomicFiltration (RatFunc K) σ (parametricPoleFiltration K σ f) :=
  isHolonomicFiltration_twistedPoleFiltration (RatFunc K) σ RatFunc.X _

/-- **Holonomicity of the parametric `f^s`-module `ParametricFsModule K σ f`**. -/
theorem isHolonomic_parametricFsModule (K σ : Type*) [Field K] [Fintype σ]
    (f : MvPolynomial σ K) : IsHolonomic (RatFunc K) σ (ParametricFsModule K σ f) :=
  isHolonomic_twistedLoc (RatFunc K) σ RatFunc.X _

/-- `ParametricFsModule K σ f` is Noetherian over `WeylAlgebra (RatFunc K) σ` in char zero. -/
theorem isNoetherian_parametricFsModule (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (f : MvPolynomial σ K) :
    IsNoetherian (WeylAlgebra (RatFunc K) σ) (ParametricFsModule K σ f) := by
  cases nonempty_fintype σ; exact (isHolonomic_parametricFsModule K σ f).isNoetherian

/-- `ParametricFsModule K σ f` is Artinian over `WeylAlgebra (RatFunc K) σ` in char zero. -/
theorem isArtinian_parametricFsModule (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (f : MvPolynomial σ K) :
    IsArtinian (WeylAlgebra (RatFunc K) σ) (ParametricFsModule K σ f) := by
  cases nonempty_fintype σ; exact (isHolonomic_parametricFsModule K σ f).isArtinian

/-- `ParametricFsModule K σ f` is finitely generated over `WeylAlgebra (RatFunc K) σ`. -/
theorem moduleFinite_parametricFsModule (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (f : MvPolynomial σ K) :
    Module.Finite (WeylAlgebra (RatFunc K) σ) (ParametricFsModule K σ f) := by
  cases nonempty_fintype σ; exact (isHolonomic_parametricFsModule K σ f).moduleFinite

end HolonomicityLocalizedAndParametric

end WeylAlgebra
