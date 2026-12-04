/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.AddInv
public import TauCeti.RingTheory.FormalGroup.Curve.Basic
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
public import TauCeti.RingTheory.PowerSeries.Cartier

import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Cartier's Curve Theory and Cartier Operators

This module develops Cartier's theory of centered curves on one-dimensional formal group laws,
functorial pushforward along formal group homomorphisms and isomorphisms, and the homothety,
Verschiebung, and Frobenius operators on curves together with their commutation relations and
naturality.

## Main definitions

- `PaperLib.FormalGroup.Curve.identity`: the generic curve `T` on a formal group law `F`.
- `PaperLib.FormalGroupIso.mapCurveEquiv`: functorial pushforward of centered curves along a formal
  group isomorphism, bundled as an additive equivalence `F.Curve ≃+ G.Curve`.
- `PaperLib.FormalGroup.Curve.homothety`, `PaperLib.FormalGroup.Curve.verschiebung`,
  `PaperLib.FormalGroup.Curve.additiveFrobenius`: homothety `[c]`, Verschiebung `Vₙ`, and additive
  Frobenius `Fₙ` on curves over arbitrary commutative rings.
- `PaperLib.FormalGroup.Curve.logEquiv`, `PaperLib.FormalGroup.Curve.frobenius`: logarithmic
  linearization of curves and the curve Frobenius `Fₙ` over `ℚ`-algebras.

## Main results

- `PaperLib.FormalGroup.Curve.map_comp`, `PaperLib.FormalGroupHom.mapCurve_comp`,
  `PaperLib.FormalGroupIso.mapCurveEquiv_trans`: base-change and pushforward functoriality for
  centered curves.
- `PaperLib.FormalGroup.Curve.homothety_comp_verschiebung`,
  `PaperLib.FormalGroup.Curve.additiveFrobenius_comp_verschiebung`,
  `PaperLib.FormalGroup.Curve.additiveFrobenius_comp_homothety`,
  `PaperLib.FormalGroup.Curve.additiveFrobenius_comp_verschiebung_of_coprime`: Cartier operator
  commutation identities over commutative rings.
- `PaperLib.FormalGroup.instIsCommOfAlgebraRat`: commutativity of one-dimensional formal group laws
  over `ℚ`-algebras.
- `PaperLib.FormalGroup.Curve.frobenius_mul`,
  `PaperLib.FormalGroup.Curve.frobenius_comp_verschiebung`,
  `PaperLib.FormalGroup.Curve.frobenius_comp_homothety`,
  `PaperLib.FormalGroup.Curve.frobenius_comp_verschiebung_of_coprime`,
  `PaperLib.FormalGroupHom.mapCurve_frobenius`: Cartier operator relations and naturality of the
  curve Frobenius over `ℚ`-algebras.

## References

- M. Hazewinkel, *Formal Groups and Applications*, AMS Chelsea Publishing, 2012,
  doi:10.1090/chel/375.
- A. Fröhlich, *Formal Groups*, Lecture Notes in Mathematics 74, Springer, 1968,
  doi:10.1007/bfb0074373.
- J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81 (1965),
  380–387, doi:10.2307/1970622.
- Y. I. Manin, *Theory of commutative formal groups over fields of finite characteristic*,
  Russian Math. Surveys 18 (1963), 1–83.
-/

public section

noncomputable section

namespace PaperLib

/-! ### Centered curves on a formal group law -/

namespace FormalGroup

open _root_.FormalGroup (𝔾ₐ addInvX_𝔾ₐ)

section CurveBasic

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

namespace Curve

open _root_.FormalGroup.Curve

variable {F : _root_.FormalGroup R}

/-- The degree-`0` coefficient of any centered curve vanishes. -/
theorem coeff_zero (γ : F.Curve) : PowerSeries.coeff 0 γ.toPowerSeries = 0 :=
  γ.coeff_zero_toPowerSeries

/-- Unfold `FormalGroup.Curve.toPoint`. -/
theorem toPoint_def (γ : F.Curve) : γ.toPoint = ⟨γ.toPowerSeries, γ.hasSubst⟩ :=
  Subtype.ext γ.val_toPoint

/-- The zero curve has underlying power series `0`. -/
theorem zero_toPowerSeries : (0 : F.Curve).toPowerSeries = 0 :=
  toPowerSeries_zero

/-- The underlying power series of `γ₁ + γ₂` is `F(γ₁(T), γ₂(T))`. -/
theorem add_toPowerSeries (γ₁ γ₂ : F.Curve) :
    (γ₁ + γ₂).toPowerSeries = F.toPowerSeries.subst ![γ₁.toPowerSeries, γ₂.toPowerSeries] :=
  toPowerSeries_add γ₁ γ₂

/-- The underlying power series of `-γ` is `F.addInvX(γ(T))`. -/
theorem neg_toPowerSeries (γ : F.Curve) :
    (-γ).toPowerSeries = PowerSeries.subst γ.toPowerSeries F.addInvX :=
  toPowerSeries_neg γ

/-- Unfold subtraction of centered curves on `F`. -/
theorem sub_toPowerSeries (γ₁ γ₂ : F.Curve) :
    (γ₁ - γ₂).toPowerSeries = (γ₁ + -γ₂).toPowerSeries :=
  toPowerSeries_sub γ₁ γ₂

/-- `FormalGroup.Curve.toPoint` preserves subtraction. -/
@[simp, grind =] theorem toPoint_sub (γ₁ γ₂ : F.Curve) :
    (γ₁ - γ₂).toPoint = γ₁.toPoint - γ₂.toPoint := by
  rw [sub_eq_add_neg, sub_eq_add_neg, toPoint_add, toPoint_neg]

/-- `FormalGroup.Curve.toPoint` preserves natural-number scalar multiplication. -/
@[simp, grind =] theorem toPoint_nsmul (n : ℕ) (γ : F.Curve) : (n • γ).toPoint = n • γ.toPoint := by
  simpa only [toPointHom_apply] using (toPointHom F).map_nsmul n γ

/-- `FormalGroup.Curve.toPoint` preserves integer scalar multiplication. -/
@[simp, grind =] theorem toPoint_zsmul (n : ℤ) (γ : F.Curve) : (n • γ).toPoint = n • γ.toPoint := by
  simpa only [toPointHom_apply] using (toPointHom F).map_zsmul n γ

/-- On the additive formal group law `𝔾ₐ`, curve addition is ordinary power-series addition. -/
theorem add_toPowerSeries_𝔾ₐ (γ₁ γ₂ : (𝔾ₐ (R := R)).Curve) :
    (γ₁ + γ₂).toPowerSeries = γ₁.toPowerSeries + γ₂.toPowerSeries :=
  toPowerSeries_add_𝔾ₐ γ₁ γ₂

/-- On the additive formal group law `𝔾ₐ`, curve negation is ordinary power-series negation. -/
theorem neg_toPowerSeries_𝔾ₐ (γ : (𝔾ₐ (R := R)).Curve) :
    (-γ).toPowerSeries = -γ.toPowerSeries := by
  rw [neg_toPowerSeries, addInvX_𝔾ₐ, ← PowerSeries.coe_substAlgHom γ.hasSubst, map_neg,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X γ.hasSubst]

/-- On `𝔾ₐ`, natural-number multiples of a curve act by ordinary power-series `ℕ`-scaling. -/
theorem nsmul_toPowerSeries_𝔾ₐ (n : ℕ) (γ : (𝔾ₐ (R := R)).Curve) :
    (n • γ).toPowerSeries = n • γ.toPowerSeries := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, add_toPowerSeries_𝔾ₐ, ih, succ_nsmul]

/-- On `𝔾ₐ`, integer multiples of a curve act by ordinary power-series `ℤ`-scaling. -/
theorem zsmul_toPowerSeries_𝔾ₐ (n : ℤ) (γ : (𝔾ₐ (R := R)).Curve) :
    (n • γ).toPowerSeries = n • γ.toPowerSeries := by
  cases n with
  | ofNat n => simpa using nsmul_toPowerSeries_𝔾ₐ n γ
  | negSucc n => rw [negSucc_zsmul, neg_toPowerSeries_𝔾ₐ, nsmul_toPowerSeries_𝔾ₐ, negSucc_zsmul]

variable (F) in
/-- The generic (identity) centered curve `γ₀(T) = T` on a formal group law `F`. -/
def identity : F.Curve := ⟨PowerSeries.X, PowerSeries.constantCoeff_X⟩

/-- Unfold `PaperLib.FormalGroup.Curve.identity`. -/
theorem identity_def (F : _root_.FormalGroup R) :
    identity F = ⟨PowerSeries.X, PowerSeries.constantCoeff_X⟩ := by rfl

/-- The underlying power series of `Curve.identity F` is `PowerSeries.X`. -/
@[simp, grind =] theorem identity_toPowerSeries (F : _root_.FormalGroup R) :
    (identity F).toPowerSeries = PowerSeries.X := by rfl

/-- `Curve.identity F` embeds as the tautological point `F.tautologicalPoint`. -/
@[simp, grind =] theorem toPoint_identity (F : _root_.FormalGroup R) :
    (identity F).toPoint = F.tautologicalPoint := Subtype.ext (by simp)

/-- Unfold `FormalGroup.Curve.map` on the underlying power series. -/
theorem map_def (φ : R →+* S) (γ : F.Curve) :
    map φ γ = ⟨γ.toPowerSeries.map φ,
      toPowerSeries_map φ γ ▸ (map φ γ).constantCoeff_toPowerSeries⟩ :=
  _root_.FormalGroup.Curve.ext (toPowerSeries_map φ γ)

/-- Base change of a curve acts coefficientwise on its underlying power series. -/
theorem map_toPowerSeries (φ : R →+* S) (γ : F.Curve) :
    (map φ γ).toPowerSeries = γ.toPowerSeries.map φ :=
  toPowerSeries_map φ γ

/-- Base change sends the identity curve on `F` to the identity curve on `F.map φ`. -/
@[simp, grind =] theorem map_identity (φ : R →+* S) : map φ (identity F) = identity (F.map φ) := by
  ext1; simp

/-- Successive base changes of centered curves agree with base change along the composite. -/
theorem map_comp (φ : R →+* S) (ψ : S →+* T) :
    (map (ψ.comp φ) : F.Curve →+ (F.map (ψ.comp φ)).Curve) = (map ψ).comp (map φ) :=
  AddMonoidHom.ext fun γ ↦ (map_map φ ψ γ).symm

end Curve

end CurveBasic

end FormalGroup

namespace FormalGroupHom

open TauCeti (FormalGroupHom)
open TauCeti.FormalGroupHom

section MapCurve

variable {R S : Type*} [CommRing R] [CommRing S] {F G H : _root_.FormalGroup R}

/-- Unfold `TauCeti.FormalGroupHom.mapCurve`. -/
theorem mapCurve_def (f : FormalGroupHom F G) (γ : F.Curve) :
    f.mapCurve γ = ⟨PowerSeries.subst γ.toPowerSeries f.toPowerSeries,
      toPowerSeries_mapCurve f γ ▸ (f.mapCurve γ).constantCoeff_toPowerSeries⟩ :=
  _root_.FormalGroup.Curve.ext (toPowerSeries_mapCurve f γ)

/-- The underlying power series of `f.mapCurve γ` is `f(γ(T))`. -/
theorem mapCurve_toPowerSeries (f : FormalGroupHom F G) (γ : F.Curve) :
    (f.mapCurve γ).toPowerSeries = PowerSeries.subst γ.toPowerSeries f.toPowerSeries :=
  toPowerSeries_mapCurve f γ

/-- Curve pushforward agrees with `FormalGroupHom.applyPoint` under `Curve.toPoint`. -/
@[simp, grind =] theorem toPoint_mapCurve (f : FormalGroupHom F G) (γ : F.Curve) :
    (f.mapCurve γ).toPoint = f.applyPoint γ.toPoint := Subtype.ext (by simp)

/-- Pushforward along `FormalGroupHom.id F` is the identity endomorphism of `F.Curve`. -/
@[simp, grind =] theorem mapCurve_id (F : _root_.FormalGroup R) :
    (TauCeti.FormalGroupHom.id F).mapCurve = AddMonoidHom.id F.Curve :=
  AddMonoidHom.ext id_mapCurve

/-- Pushforward of curves is functorial with respect to composition of homomorphisms. -/
@[simp, grind =] theorem mapCurve_comp (g : FormalGroupHom G H) (f : FormalGroupHom F G) :
    (g.comp f).mapCurve = g.mapCurve.comp f.mapCurve :=
  AddMonoidHom.ext (comp_mapCurve g f)

/-- Pushing forward the identity curve along `f` recovers the curve given by `f.toPowerSeries`. -/
@[simp, grind =] theorem mapCurve_identity (f : FormalGroupHom F G) :
    f.mapCurve (PaperLib.FormalGroup.Curve.identity F) =
      ⟨f.toPowerSeries, f.zero_constantCoeff⟩ := by
  ext1; simp [PowerSeries.X_subst]

end MapCurve

end FormalGroupHom

namespace FormalGroupIso

open TauCeti (FormalGroupIso)

section MapCurve

variable {R : Type*} [CommRing R] {F G H : _root_.FormalGroup R}

/-- Pushforward of centered curves along a formal group isomorphism `e : F ≅ G`, bundled as an
additive equivalence `F.Curve ≃+ G.Curve`. -/
def mapCurveEquiv (e : FormalGroupIso F G) : F.Curve ≃+ G.Curve where
  toFun := e.toHom.mapCurve
  invFun := e.invHom.mapCurve
  left_inv γ := by
    simpa only [← AddMonoidHom.comp_apply, ← PaperLib.FormalGroupHom.mapCurve_comp,
      e.invHom_comp_toHom, PaperLib.FormalGroupHom.mapCurve_id] using
      AddMonoidHom.id_apply F.Curve γ
  right_inv γ := by
    simpa only [← AddMonoidHom.comp_apply, ← PaperLib.FormalGroupHom.mapCurve_comp,
      e.toHom_comp_invHom, PaperLib.FormalGroupHom.mapCurve_id] using
      AddMonoidHom.id_apply G.Curve γ
  map_add' := map_add e.toHom.mapCurve

/-- Unfold `PaperLib.FormalGroupIso.mapCurveEquiv` to its forward curve homomorphism. -/
theorem mapCurveEquiv_def (e : FormalGroupIso F G) :
    (mapCurveEquiv e).toAddMonoidHom = e.toHom.mapCurve := by rfl

/-- Applying `mapCurveEquiv e` applies `e.toHom.mapCurve`. -/
@[simp, grind =] theorem mapCurveEquiv_apply (e : FormalGroupIso F G) (γ : F.Curve) :
    mapCurveEquiv e γ = e.toHom.mapCurve γ := by rfl

/-- Applying the inverse of `mapCurveEquiv` applies `e.invHom.mapCurve`. -/
theorem mapCurveEquiv_symm_apply (e : FormalGroupIso F G) (γ : G.Curve) :
    (mapCurveEquiv e).symm γ = e.invHom.mapCurve γ := by rfl

/-- The inverse of `mapCurveEquiv e` equals `mapCurveEquiv e.symm`. -/
@[simp, grind =] theorem mapCurveEquiv_symm (e : FormalGroupIso F G) :
    (mapCurveEquiv e).symm = mapCurveEquiv e.symm := by
  ext γ : 1; simp [mapCurveEquiv_symm_apply]

/-- The curve equivalence of `FormalGroupIso.refl F` is `AddEquiv.refl F.Curve`. -/
@[simp, grind =] theorem mapCurveEquiv_refl (F : _root_.FormalGroup R) :
    mapCurveEquiv (TauCeti.FormalGroupIso.refl F) = AddEquiv.refl F.Curve := by
  ext γ : 1; simp

/-- The curve equivalence of a composition of isomorphisms is the composite equivalence. -/
@[simp, grind =] theorem mapCurveEquiv_trans (e₁ : FormalGroupIso F G) (e₂ : FormalGroupIso G H) :
    mapCurveEquiv (e₁.trans e₂) = (mapCurveEquiv e₁).trans (mapCurveEquiv e₂) := by
  ext γ : 1; simp

end MapCurve

end FormalGroupIso

/-! ### Cartier operators on curves and their identities -/

namespace FormalGroup.Curve

open _root_.FormalGroup (𝔾ₐ)

section CartierOpsRing

variable {R : Type*} [CommRing R]

/-- Substituting a centered one-variable series `h(T)` into the curve variable is an additive
endomorphism of `F.Curve`. -/
private def substVar (F : _root_.FormalGroup R) (h : PowerSeries R) (hh : h.constantCoeff = 0) :
    F.Curve →+ F.Curve where
  toFun γ :=
    { toPowerSeries := PowerSeries.subst h γ.toPowerSeries
      constantCoeff_toPowerSeries :=
        PowerSeries.constantCoeff_subst_eq_zero hh _ γ.constantCoeff_toPowerSeries }
  map_zero' := by ext1; simp
  map_add' γ₁ γ₂ := _root_.FormalGroup.Curve.ext <| by
    have ha :=
      PowerSeries.hasSubst_pair γ₁.constantCoeff_toPowerSeries γ₂.constantCoeff_toPowerSeries
    have hh' : PowerSeries.HasSubst h := .of_constantCoeff_zero' hh
    have hv : (fun i ↦ MvPowerSeries.subst (fun _ : Unit ↦ h)
        (![γ₁.toPowerSeries, γ₂.toPowerSeries] i)) =
        ![PowerSeries.subst h γ₁.toPowerSeries, PowerSeries.subst h γ₂.toPowerSeries] :=
      funext fun i ↦ by fin_cases i <;> rfl
    simpa only [add_toPowerSeries, PowerSeries.subst_def, hv] using
      MvPowerSeries.subst_comp_subst_apply ha hh'.const F.toPowerSeries

/-- The homothety operator `[c]` on `F.Curve`, sending `γ(T)` to `γ(c T)`. -/
def homothety (F : _root_.FormalGroup R) (c : R) : F.Curve →+ F.Curve where
  toFun γ :=
    { toPowerSeries := PowerSeries.rescale c γ.toPowerSeries
      constantCoeff_toPowerSeries := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
          one_mul, coeff_zero γ] }
  map_zero' := by ext1; simp
  map_add' γ₁ γ₂ := _root_.FormalGroup.Curve.ext <| by
    have hsub := map_add (substVar F (c • PowerSeries.X) (by simp)) γ₁ γ₂
    simpa only [substVar, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← PowerSeries.rescale_eq_subst]
      using congrArg _root_.FormalGroup.Curve.toPowerSeries hsub

/-- Unfold `PaperLib.FormalGroup.Curve.homothety` on the underlying power series. -/
theorem homothety_toPowerSeries (F : _root_.FormalGroup R) (c : R) (γ : F.Curve) :
    (homothety F c γ).toPowerSeries = PowerSeries.rescale c γ.toPowerSeries := by rfl

/-- The `n`-th coefficient of the homothety `[c] γ` is `c ^ n * coeff n γ`. -/
@[simp, grind =] theorem coeff_homothety (F : _root_.FormalGroup R) (c : R) (γ : F.Curve)
    (n : ℕ) :
    PowerSeries.coeff n (homothety F c γ).toPowerSeries =
      c ^ n * PowerSeries.coeff n γ.toPowerSeries := PowerSeries.coeff_rescale _ c n

/-- Homothety by `1` is the identity endomorphism of `F.Curve`. -/
@[simp, grind =] theorem homothety_one (F : _root_.FormalGroup R) :
    homothety F 1 = AddMonoidHom.id F.Curve := by ext γ n; simp

/-- Homothety by `0` is the zero endomorphism of `F.Curve`. -/
@[simp, grind =] theorem homothety_zero (F : _root_.FormalGroup R) : homothety F 0 = 0 := by
  ext γ n; rcases eq_or_ne n 0 with rfl | hn <;> simp [*]

/-- Homothety is multiplicative: `[a * b] = [a] ∘ [b]` on `F.Curve`. -/
theorem homothety_mul (F : _root_.FormalGroup R) (a b : R) :
    homothety F (a * b) = (homothety F a).comp (homothety F b) := by
  ext γ n; simp [mul_pow, mul_assoc]

/-- Composing homotheties on a curve multiplies their scalars: `[a] ([b] γ) = [a * b] γ`. -/
@[simp, grind =] theorem homothety_homothety (F : _root_.FormalGroup R) (a b : R) (γ : F.Curve) :
    homothety F a (homothety F b γ) = homothety F (a * b) γ :=
  (DFunLike.congr_fun (homothety_mul F a b) γ).symm

/-- The Verschiebung operator `Vₙ` (`n ≠ 0`) on `F.Curve`, sending `γ(T)` to `γ(Tⁿ)`. -/
def verschiebung (F : _root_.FormalGroup R) (n : ℕ) (hn : n ≠ 0) : F.Curve →+ F.Curve where
  toFun γ :=
    { toPowerSeries := PowerSeries.expand n hn γ.toPowerSeries
      constantCoeff_toPowerSeries := by
        rw [PowerSeries.constantCoeff_expand, γ.constantCoeff_toPowerSeries] }
  map_zero' := by ext1; simp
  map_add' γ₁ γ₂ := _root_.FormalGroup.Curve.ext <| by
    have hsub := map_add (substVar F (PowerSeries.X ^ n) (by simp [hn])) γ₁ γ₂
    simpa only [substVar, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← PowerSeries.expand_apply n hn]
      using congrArg _root_.FormalGroup.Curve.toPowerSeries hsub

/-- Unfold `PaperLib.FormalGroup.Curve.verschiebung` on the underlying power series. -/
theorem verschiebung_toPowerSeries (F : _root_.FormalGroup R) (n : ℕ) (hn : n ≠ 0) (γ : F.Curve) :
    (verschiebung F n hn γ).toPowerSeries = PowerSeries.expand n hn γ.toPowerSeries := by rfl

/-- The `k`-th coefficient of `Vₙ γ` is `coeff (k / n) γ` when `n ∣ k` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_verschiebung (F : _root_.FormalGroup R) (n : ℕ) (hn : n ≠ 0) (γ : F.Curve) (k : ℕ) :
    PowerSeries.coeff k (verschiebung F n hn γ).toPowerSeries =
      if n ∣ k then PowerSeries.coeff (k / n) γ.toPowerSeries else 0 :=
  PowerSeries.coeff_expand n hn γ.toPowerSeries

/-- The `(n * k)`-th coefficient of `Vₙ γ` is the `k`-th coefficient of `γ`. -/
theorem coeff_verschiebung_mul (F : _root_.FormalGroup R) (n : ℕ) (hn : n ≠ 0) (γ : F.Curve)
    (k : ℕ) :
    PowerSeries.coeff (n * k) (verschiebung F n hn γ).toPowerSeries =
      PowerSeries.coeff k γ.toPowerSeries := PowerSeries.coeff_expand_mul n hn _ k

/-- The Verschiebung operator `V₁` is the identity endomorphism of `F.Curve`. -/
@[simp, grind =] theorem verschiebung_one (F : _root_.FormalGroup R) :
    verschiebung F 1 one_ne_zero = AddMonoidHom.id F.Curve := by ext γ k; simp

/-- Verschiebung operators compose multiplicatively: `Vₘ ∘ Vₙ = V_{m * n}`. -/
theorem verschiebung_mul (F : _root_.FormalGroup R) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (verschiebung F m hm).comp (verschiebung F n hn) =
      verschiebung F (m * n) (mul_ne_zero hm hn) := by
  ext γ : 1
  exact _root_.FormalGroup.Curve.ext (PowerSeries.expand_mul m hm n hn γ.toPowerSeries).symm

/-- Commutation of homothety and Verschiebung: `[c] ∘ Vₙ = Vₙ ∘ [cⁿ]`. -/
theorem homothety_comp_verschiebung (F : _root_.FormalGroup R) (c : R) (n : ℕ) (hn : n ≠ 0) :
    (homothety F c).comp (verschiebung F n hn) =
      (verschiebung F n hn).comp (homothety F (c ^ n)) := by
  ext γ : 1
  exact _root_.FormalGroup.Curve.ext (PowerSeries.rescale_expand n hn c γ.toPowerSeries)

/-- The additive Frobenius operator `Fₙ` on `(𝔾ₐ (R := R)).Curve`, sending `γ(T) = ∑ₖ cₖ Tᵏ` to
`∑_{k ≥ 1} n c_{n k} Tᵏ = n • cartier R n 0 γ`. -/
def additiveFrobenius (n : ℕ) : (𝔾ₐ (R := R)).Curve →+ (𝔾ₐ (R := R)).Curve where
  toFun γ :=
    { toPowerSeries := n • PowerSeries.cartier R n 0 γ.toPowerSeries
      constantCoeff_toPowerSeries := by
        rw [map_nsmul, PowerSeries.constantCoeff_cartier, coeff_zero γ, smul_zero] }
  map_zero' := by ext1; simp
  map_add' γ₁ γ₂ := _root_.FormalGroup.Curve.ext <| by
    simp only [add_toPowerSeries_𝔾ₐ, map_add, smul_add]

/-- Unfold `PaperLib.FormalGroup.Curve.additiveFrobenius` on the underlying power series. -/
theorem additiveFrobenius_toPowerSeries (n : ℕ) (γ : (𝔾ₐ (R := R)).Curve) :
    (additiveFrobenius n γ).toPowerSeries = n • PowerSeries.cartier R n 0 γ.toPowerSeries := by
  rfl

/-- The `k`-th coefficient of `additiveFrobenius n γ` is `n • coeff (n * k) γ`. -/
@[simp, grind =] theorem coeff_additiveFrobenius (n : ℕ) (γ : (𝔾ₐ (R := R)).Curve) (k : ℕ) :
    PowerSeries.coeff k (additiveFrobenius n γ).toPowerSeries =
      n • PowerSeries.coeff (n * k) γ.toPowerSeries := by simp [additiveFrobenius_toPowerSeries]

/-- The additive Frobenius operator `F₁` is the identity endomorphism of `(𝔾ₐ (R := R)).Curve`. -/
@[simp, grind =] theorem additiveFrobenius_one :
    additiveFrobenius (R := R) 1 = AddMonoidHom.id (𝔾ₐ (R := R)).Curve := by ext γ k; simp

/-- The additive Frobenius operator `F₀` is the zero endomorphism of `(𝔾ₐ (R := R)).Curve`. -/
@[simp, grind =] theorem additiveFrobenius_zero : additiveFrobenius (R := R) 0 = 0 := by
  ext γ k; simp

/-- Additive Frobenius operators compose multiplicatively: `Fₘ ∘ Fₙ = F_{m * n}`. -/
theorem additiveFrobenius_mul (m n : ℕ) :
    (additiveFrobenius (R := R) m).comp (additiveFrobenius n) = additiveFrobenius (m * n) := by
  ext γ k; simp [mul_left_comm, mul_assoc]

/-- Composing additive Frobenius with Verschiebung of the same index gives multiplication by `n`:
`Fₙ ∘ Vₙ = n • id` on `(𝔾ₐ (R := R)).Curve`. -/
theorem additiveFrobenius_comp_verschiebung (n : ℕ) (hn : n ≠ 0) :
    (additiveFrobenius (R := R) n).comp (verschiebung 𝔾ₐ n hn) =
      n • AddMonoidHom.id (𝔾ₐ (R := R)).Curve := by
  ext γ k
  rw [AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, nsmul_toPowerSeries_𝔾ₐ]
  simp [Nat.pos_of_ne_zero hn]

/-- Commutation of additive Frobenius and homothety: `Fₙ ∘ [c] = [cⁿ] ∘ Fₙ`. -/
theorem additiveFrobenius_comp_homothety (n : ℕ) (c : R) :
    (additiveFrobenius (R := R) n).comp (homothety 𝔾ₐ c) =
      (homothety 𝔾ₐ (c ^ n)).comp (additiveFrobenius n) := by
  ext γ k; simp [← pow_mul, mul_left_comm]

/-- Coprime Frobenius and Verschiebung operators commute on `(𝔾ₐ (R := R)).Curve`: if
`gcd(m, n) = 1` and `m ≠ 0`, then `Fₙ ∘ Vₘ = Vₘ ∘ Fₙ`. -/
theorem additiveFrobenius_comp_verschiebung_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n)
    (hm : m ≠ 0) :
    (additiveFrobenius (R := R) n).comp (verschiebung 𝔾ₐ m hm) =
      (verschiebung 𝔾ₐ m hm).comp (additiveFrobenius n) := by
  ext γ k
  simp only [AddMonoidHom.comp_apply, coeff_additiveFrobenius, coeff_verschiebung]
  by_cases hmk : m ∣ k
  · simp [hmk, dvd_mul_of_dvd_right hmk n, Nat.mul_div_assoc n hmk]
  · simp [hmk, show ¬ m ∣ n * k from fun h ↦ hmk (hmn.dvd_of_dvd_mul_left h)]

end CartierOpsRing

end FormalGroup.Curve

namespace FormalGroupHom

open TauCeti (FormalGroupHom)
open TauCeti.FormalGroupHom

section NaturalityRing

variable {R : Type*} [CommRing R] {F G : _root_.FormalGroup R}

/-- Pushforward of curves commutes with homothety: `f_*(γ(c T)) = (f_* γ)(c T)`. -/
theorem mapCurve_homothety (f : FormalGroupHom F G) (c : R) (γ : F.Curve) :
    f.mapCurve (PaperLib.FormalGroup.Curve.homothety F c γ) =
      PaperLib.FormalGroup.Curve.homothety G c (f.mapCurve γ) :=
  _root_.FormalGroup.Curve.ext <| by
    simp only [mapCurve_toPowerSeries, PaperLib.FormalGroup.Curve.homothety_toPowerSeries,
      PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply γ.hasSubst (.smul_X' c)]

/-- Bundled naturality of homothety with respect to `mapCurve`. -/
theorem mapCurve_comp_homothety (f : FormalGroupHom F G) (c : R) :
    f.mapCurve.comp (PaperLib.FormalGroup.Curve.homothety F c) =
      (PaperLib.FormalGroup.Curve.homothety G c).comp f.mapCurve :=
  AddMonoidHom.ext (mapCurve_homothety f c)

/-- Pushforward of curves commutes with Verschiebung: `f_*(γ(Tⁿ)) = (f_* γ)(Tⁿ)`. -/
theorem mapCurve_verschiebung (f : FormalGroupHom F G) (n : ℕ) (hn : n ≠ 0) (γ : F.Curve) :
    f.mapCurve (PaperLib.FormalGroup.Curve.verschiebung F n hn γ) =
      PaperLib.FormalGroup.Curve.verschiebung G n hn (f.mapCurve γ) :=
  _root_.FormalGroup.Curve.ext <| by
    rw [toPowerSeries_mapCurve, PaperLib.FormalGroup.Curve.verschiebung_toPowerSeries,
      PaperLib.FormalGroup.Curve.verschiebung_toPowerSeries, toPowerSeries_mapCurve]
    exact (PowerSeries.expand_subst n hn γ.hasSubst f.toPowerSeries).symm

/-- Bundled naturality of Verschiebung with respect to `mapCurve`. -/
theorem mapCurve_comp_verschiebung (f : FormalGroupHom F G) (n : ℕ) (hn : n ≠ 0) :
    f.mapCurve.comp (PaperLib.FormalGroup.Curve.verschiebung F n hn) =
      (PaperLib.FormalGroup.Curve.verschiebung G n hn).comp f.mapCurve :=
  AddMonoidHom.ext (mapCurve_verschiebung f n hn)

end NaturalityRing

end FormalGroupHom

namespace FormalGroup

open _root_.FormalGroup (𝔾ₐ)

/-- Every one-dimensional formal group law over a `ℚ`-algebra is commutative, being strictly
isomorphic to `𝔾ₐ` via its formal logarithm. -/
scoped instance instIsCommOfAlgebraRat {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : _root_.FormalGroup K) :
    F.IsComm := by
  let φ : TauCeti.FormalCoordinate K := ⟨F.log, F.constantCoeff_log, by simp⟩
  have hF : F = φ⁻¹ • 𝔾ₐ := by
    rw [← F.logHom.smul_eq (φ := φ) F.logHom_toPowerSeries, inv_smul_smul]
  exact hF ▸ _root_.FormalGroup.instIsCommSMul _ _

namespace Curve

section CartierOpsRatAlgebra

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Over a `ℚ`-algebra `K`, the formal logarithm induces an additive equivalence
`F.Curve ≃+ (𝔾ₐ (R := K)).Curve` sending `γ(T)` to `log_F(γ(T))`. -/
def logEquiv (F : _root_.FormalGroup K) : F.Curve ≃+ (𝔾ₐ (R := K)).Curve :=
  PaperLib.FormalGroupIso.mapCurveEquiv F.logIso

/-- Unfold `PaperLib.FormalGroup.Curve.logEquiv`. -/
theorem logEquiv_def (F : _root_.FormalGroup K) :
    logEquiv F = PaperLib.FormalGroupIso.mapCurveEquiv F.logIso := by rfl

/-- The underlying power series of `logEquiv F γ` is `F.log(γ(T))`. -/
@[simp, grind =] theorem logEquiv_toPowerSeries (F : _root_.FormalGroup K) (γ : F.Curve) :
    (logEquiv F γ).toPowerSeries = PowerSeries.subst γ.toPowerSeries F.log := by simp [logEquiv_def]

/-- The underlying power series of `(logEquiv F).symm γ` is `F.exp(γ(T))`. -/
@[simp, grind =]
theorem logEquiv_symm_toPowerSeries (F : _root_.FormalGroup K) (γ : (𝔾ₐ (R := K)).Curve) :
    ((logEquiv F).symm γ).toPowerSeries = PowerSeries.subst γ.toPowerSeries F.exp := by
  simp [logEquiv_def]

/-- `logEquiv F` maps the identity curve on `F` to the formal logarithm curve `F.log`. -/
@[simp, grind =] theorem logEquiv_identity (F : _root_.FormalGroup K) :
    logEquiv F (identity F) = ⟨F.log, F.constantCoeff_log⟩ := by ext1; simp [PowerSeries.X_subst]

/-- On the additive formal group law `𝔾ₐ`, `logEquiv 𝔾ₐ` is the identity equivalence. -/
@[simp, grind =] theorem logEquiv_𝔾ₐ :
    logEquiv (𝔾ₐ (R := K)) = AddEquiv.refl (𝔾ₐ (R := K)).Curve := by
  ext γ : 1; exact _root_.FormalGroup.Curve.ext (by simp [PowerSeries.subst_X γ.hasSubst])

/-- Logarithmic linearization commutes with homothety on curves. -/
theorem logEquiv_homothety (F : _root_.FormalGroup K) (c : K) (γ : F.Curve) :
    logEquiv F (homothety F c γ) = homothety 𝔾ₐ c (logEquiv F γ) :=
  PaperLib.FormalGroupHom.mapCurve_homothety F.logIso.toHom c γ

/-- Logarithmic linearization commutes with Verschiebung on curves. -/
theorem logEquiv_verschiebung (F : _root_.FormalGroup K) (n : ℕ) (hn : n ≠ 0) (γ : F.Curve) :
    logEquiv F (verschiebung F n hn γ) = verschiebung 𝔾ₐ n hn (logEquiv F γ) :=
  PaperLib.FormalGroupHom.mapCurve_verschiebung F.logIso.toHom n hn γ

/-- The curve Frobenius operator `Fₙ` on `F.Curve` over a `ℚ`-algebra `K`, transported from
`additiveFrobenius n` along `logEquiv F` so that `log_F(Fₙ γ) = Fₙ(log_F(γ))`. -/
def frobenius (F : _root_.FormalGroup K) (n : ℕ) : F.Curve →+ F.Curve :=
  (logEquiv F).symm.toAddMonoidHom.comp ((additiveFrobenius n).comp (logEquiv F).toAddMonoidHom)

/-- Unfold `PaperLib.FormalGroup.Curve.frobenius`. -/
theorem frobenius_def (F : _root_.FormalGroup K) (n : ℕ) :
    frobenius F n = (logEquiv F).symm.toAddMonoidHom.comp
      ((additiveFrobenius n).comp (logEquiv F).toAddMonoidHom) := by rfl

/-- Logarithmic linearization intertwines curve Frobenius with `additiveFrobenius`. -/
@[simp, grind =] theorem logEquiv_frobenius (F : _root_.FormalGroup K) (n : ℕ) (γ : F.Curve) :
    logEquiv F (frobenius F n γ) = additiveFrobenius n (logEquiv F γ) := by simp [frobenius_def]

/-- On `𝔾ₐ`, the curve Frobenius operator `frobenius 𝔾ₐ n` coincides with `additiveFrobenius n`. -/
@[simp, grind =]
theorem frobenius_𝔾ₐ (n : ℕ) : frobenius (𝔾ₐ (R := K)) n = additiveFrobenius n := by
  ext γ : 1; apply (logEquiv (𝔾ₐ (R := K))).injective; rw [logEquiv_frobenius]; simp

/-- Over a `ℚ`-algebra, the curve Frobenius `F₁` is the identity endomorphism of `F.Curve`. -/
@[simp, grind =] theorem frobenius_one (F : _root_.FormalGroup K) :
    frobenius F 1 = AddMonoidHom.id F.Curve := by ext γ : 1; apply (logEquiv F).injective; simp

/-- Over a `ℚ`-algebra, the curve Frobenius `F₀` is the zero endomorphism of `F.Curve`. -/
@[simp, grind =] theorem frobenius_zero (F : _root_.FormalGroup K) : frobenius F 0 = 0 := by
  ext γ : 1; apply (logEquiv F).injective; simp

/-- Curve Frobenius operators compose multiplicatively: `Fₘ ∘ Fₙ = F_{m * n}`. -/
theorem frobenius_mul (F : _root_.FormalGroup K) (m n : ℕ) :
    (frobenius F m).comp (frobenius F n) = frobenius F (m * n) := by
  ext γ : 1; apply (logEquiv F).injective
  simpa only [AddMonoidHom.comp_apply, logEquiv_frobenius] using
    DFunLike.congr_fun (additiveFrobenius_mul (R := K) m n) (logEquiv F γ)

/-- Composing curve Frobenius with Verschiebung of the same index gives multiplication by `n`:
`Fₙ ∘ Vₙ = n • id` on `F.Curve`. -/
theorem frobenius_comp_verschiebung (F : _root_.FormalGroup K) (n : ℕ) (hn : n ≠ 0) :
    (frobenius F n).comp (verschiebung F n hn) = n • AddMonoidHom.id F.Curve := by
  ext γ : 1; apply (logEquiv F).injective
  simpa only [AddMonoidHom.comp_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, map_nsmul,
    logEquiv_frobenius, logEquiv_verschiebung] using
    DFunLike.congr_fun (additiveFrobenius_comp_verschiebung (R := K) n hn) (logEquiv F γ)

/-- Commutation of curve Frobenius and homothety: `Fₙ ∘ [c] = [cⁿ] ∘ Fₙ` on `F.Curve`. -/
theorem frobenius_comp_homothety (F : _root_.FormalGroup K) (n : ℕ) (c : K) :
    (frobenius F n).comp (homothety F c) = (homothety F (c ^ n)).comp (frobenius F n) := by
  ext γ : 1; apply (logEquiv F).injective
  simpa only [AddMonoidHom.comp_apply, logEquiv_frobenius, logEquiv_homothety] using
    DFunLike.congr_fun (additiveFrobenius_comp_homothety n c) (logEquiv F γ)

/-- Coprime Frobenius and Verschiebung operators commute on `F.Curve`: if `gcd(m, n) = 1` and
`m ≠ 0`, then `Fₙ ∘ Vₘ = Vₘ ∘ Fₙ`. -/
theorem frobenius_comp_verschiebung_of_coprime (F : _root_.FormalGroup K) {m n : ℕ}
    (hmn : Nat.Coprime m n) (hm : m ≠ 0) :
    (frobenius F n).comp (verschiebung F m hm) = (verschiebung F m hm).comp (frobenius F n) := by
  ext γ : 1; apply (logEquiv F).injective
  simpa only [AddMonoidHom.comp_apply, logEquiv_frobenius, logEquiv_verschiebung] using
    DFunLike.congr_fun (additiveFrobenius_comp_verschiebung_of_coprime (R := K) hmn hm)
      (logEquiv F γ)

end CartierOpsRatAlgebra

end Curve

end FormalGroup

namespace FormalGroupHom

open TauCeti (FormalGroupHom)

section NaturalityFrobenius

variable {K : Type*} [CommRing K] [Algebra ℚ K] {F G : _root_.FormalGroup K}

/-- Under `logEquiv`, pushing a curve forward along `f : F → G` scales its logarithm by `f'(0)`. -/
theorem toPowerSeries_logEquiv_mapCurve (f : FormalGroupHom F G) (γ : F.Curve) :
    (PaperLib.FormalGroup.Curve.logEquiv G (f.mapCurve γ)).toPowerSeries =
      PowerSeries.coeff 1 f.toPowerSeries •
        (PaperLib.FormalGroup.Curve.logEquiv F γ).toPowerSeries := by
  rw [PaperLib.FormalGroup.Curve.logEquiv_toPowerSeries, mapCurve_toPowerSeries,
    ← PowerSeries.subst_comp_subst_apply f.hasSubst γ.hasSubst, f.subst_log,
    PowerSeries.subst_smul γ.hasSubst, PaperLib.FormalGroup.Curve.logEquiv_toPowerSeries]

/-- Pushforward of curves along a homomorphism `f : F → G` over a `ℚ`-algebra commutes with the
curve Frobenius `Fₙ`. -/
theorem mapCurve_frobenius (f : FormalGroupHom F G) (n : ℕ) (γ : F.Curve) :
    f.mapCurve (PaperLib.FormalGroup.Curve.frobenius F n γ) =
      PaperLib.FormalGroup.Curve.frobenius G n (f.mapCurve γ) := by
  apply (PaperLib.FormalGroup.Curve.logEquiv G).injective
  apply _root_.FormalGroup.Curve.ext
  rw [toPowerSeries_logEquiv_mapCurve f, PaperLib.FormalGroup.Curve.logEquiv_frobenius,
    PaperLib.FormalGroup.Curve.logEquiv_frobenius,
    PaperLib.FormalGroup.Curve.additiveFrobenius_toPowerSeries,
    PaperLib.FormalGroup.Curve.additiveFrobenius_toPowerSeries,
    toPowerSeries_logEquiv_mapCurve f, map_smul, smul_comm]

/-- Bundled naturality of the curve Frobenius `Fₙ` with respect to `mapCurve`. -/
theorem mapCurve_comp_frobenius (f : FormalGroupHom F G) (n : ℕ) :
    f.mapCurve.comp (PaperLib.FormalGroup.Curve.frobenius F n) =
      (PaperLib.FormalGroup.Curve.frobenius G n).comp f.mapCurve :=
  AddMonoidHom.ext (mapCurve_frobenius f n)

end NaturalityFrobenius

end FormalGroupHom

end PaperLib

end
