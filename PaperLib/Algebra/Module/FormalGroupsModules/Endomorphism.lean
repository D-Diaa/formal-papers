module

public import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Ideal
public import TauCeti.RingTheory.FormalGroup.ZSMul

import TauCeti.RingTheory.FormalGroup.Hom.Additive

/-!
# Homomorphism Groups, Endomorphism Rings, Tangent Maps, and Point Actions of Formal Groups

This module develops the algebraic structure of homomorphisms and endomorphisms of one-dimensional
formal group laws over commutative rings, building on `Mathlib.RingTheory.FormalGroup.Basic` and
`TauCeti.RingTheory.FormalGroup`:

1. **Homomorphism group**: `Zero` for arbitrary `F, G`, `AddCommGroup` when `[G.IsComm]`, and
   functorial base change `PaperLib.FormalGroupHom.mapAddMonoidHom`.
2. **Endomorphism ring**: bilinearity of composition, `MonoidWithZero` for arbitrary `F`, `Ring`
   when `[F.IsComm]`, and base change `PaperLib.FormalGroupHom.endMapRingHom`.
3. **Automorphism units**: `PaperLib.FormalGroupHom.isUnit_iff_isUnit_coeff_one` and
   `PaperLib.FormalGroupIso.unitsEquiv`.
4. **Tangent map**: linear coefficient `PaperLib.FormalGroupHom.tangent` and bundled homomorphisms
   `PaperLib.FormalGroupHom.tangentAddMonoidHom`, `PaperLib.FormalGroupHom.tangentRingHom`.
5. **Faithfulness and commutativity**: injectivity of the tangent map and commutativity of
   endomorphism rings under `[HasUniqueDiv R]`, together with the ring isomorphism
   `PaperLib.FormalGroup.additiveEndRingEquiv` (private witnesses over `ℤ` and
   `Polynomial (ZMod 2)` are verified internally).
6. **Point evaluation**: functorial actions on power-series, topologically nilpotent, and ideal
   points.

## Main definitions

- `PaperLib.FormalGroupHom.instZero`, `PaperLib.FormalGroupHom.instAddCommGroup`,
  `PaperLib.FormalGroupHom.mapAddMonoidHom`
- `PaperLib.FormalGroupHom.instMonoidWithZero`, `PaperLib.FormalGroupHom.instRing`,
  `PaperLib.FormalGroupHom.instCommRing`, `PaperLib.FormalGroupHom.endMapRingHom`
- `PaperLib.FormalGroupIso.unitsEquiv`
- `PaperLib.FormalGroupHom.tangent`, `PaperLib.FormalGroupHom.tangentAddMonoidHom`,
  `PaperLib.FormalGroupHom.tangentRingHom`
- `PaperLib.FormalGroup.additiveSMulHom`, `PaperLib.FormalGroup.additiveEndRingEquiv`
- `PaperLib.FormalGroupHom.evalPointAddMonoidHom`, `PaperLib.FormalGroupHom.endPointRingHom`,
  `PaperLib.FormalGroupHom.evalTopNilpotentPointAddMonoidHom`,
  `PaperLib.FormalGroupHom.endTopNilpotentPointRingHom`,
  `PaperLib.FormalGroupHom.evalIdealPointAddMonoidHom`,
  `PaperLib.FormalGroupHom.endIdealPointRingHom`

## Main results

- `PaperLib.FormalGroupHom.add_comp`, `PaperLib.FormalGroupHom.comp_add`,
  `PaperLib.FormalGroupHom.nsmul_eq_nsmulHom_comp`,
  `PaperLib.FormalGroupHom.zsmul_eq_zsmulHom_comp`
- `PaperLib.FormalGroupHom.isUnit_iff_isUnit_coeff_one`,
  `PaperLib.FormalGroupHom.isUnit_iff_isUnit_tangent`
- `PaperLib.FormalGroupHom.eq_zero_of_tangent_eq_zero`,
  `PaperLib.FormalGroupHom.tangent_injective`,
  `PaperLib.FormalGroupHom.mul_comm_of_hasUniqueDiv`

## References

- M. Hazewinkel, *Formal Groups and Applications*, 2nd ed., AMS Chelsea Publishing, 2012,
  ISBN 978-0-8218-5349-8, DOI 10.1090/chel/375.
- A. Fröhlich, *Formal Groups*, Lecture Notes in Mathematics 74, Springer, 1968,
  ISBN 3-540-04244-X, DOI 10.1007/bfb0074373.
- J. Lubin and J. Tate, *Formal Complex Multiplication in Local Fields*, Annals of Mathematics
  81 (1965), no. 2, 380–387, DOI 10.2307/1970622.
-/

public section

open MvPowerSeries

namespace PaperLib.FormalGroup

/-- The bundled natural-number endomorphism acts by natural scalar multiplication on points. -/
@[simp]
theorem nsmulHom_applyPoint {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm] {σ : Type*}
    (x : F.Point σ) (n : ℕ) : (F.nsmulHom n).applyPoint x = n • x :=
  Subtype.ext (by simp [F.subst_nsmulSeries])

end PaperLib.FormalGroup

namespace PaperLib.FormalGroupHom

open TauCeti (FormalGroupHom FormalGroupIso)

/-! ### Zero homomorphism and additive group structure -/

section HomGroup

variable {R S : Type*} [CommRing R] [CommRing S] {F G H : FormalGroup R}

private theorem ext_tautologicalPoint {f g : FormalGroupHom F G}
    (h : f.applyPoint F.tautologicalPoint = g.applyPoint F.tautologicalPoint) : f = g := by
  ext1
  simpa [TauCeti.FormalGroupHom.applyPoint_val, PowerSeries.X_subst] using congrArg Subtype.val h

/-- Applying a homomorphism of formal group laws commutes with formal negation of points. -/
@[simp] theorem applyPoint_neg (f : FormalGroupHom F G) {σ : Type*} (x : F.Point σ) :
    f.applyPoint (-x) = -f.applyPoint x := by
  simpa only [TauCeti.FormalGroupHom.toAddMonoidHom_apply] using
    _root_.map_neg (f.toAddMonoidHom σ) x

/-- Applying a homomorphism of formal group laws commutes with formal subtraction of points. -/
@[simp] theorem applyPoint_sub (f : FormalGroupHom F G) {σ : Type*} (x y : F.Point σ) :
    f.applyPoint (x - y) = f.applyPoint x - f.applyPoint y := by
  simpa only [TauCeti.FormalGroupHom.toAddMonoidHom_apply] using
    _root_.map_sub (f.toAddMonoidHom σ) x y

/-- The zero homomorphism between formal group laws (`toPowerSeries = 0`). -/
scoped instance instZero : Zero (FormalGroupHom F G) where
  zero :=
    { toPowerSeries := 0
      zero_constantCoeff := by simp
      hom := (FormalGroup.homDefect_eq_zero_iff F G).mp FormalGroup.homDefect_zero }

/-- The underlying power series of the zero homomorphism is `0`. -/
@[simp, grind =] theorem zero_toPowerSeries : (0 : FormalGroupHom F G).toPowerSeries = 0 := rfl

/-- Post-composing with the zero homomorphism gives `0`. -/
@[simp]
theorem zero_comp (f : FormalGroupHom F G) : (0 : FormalGroupHom G H).comp f = 0 := by ext; simp

/-- Pre-composing with the zero homomorphism gives `0`. -/
@[simp] theorem comp_zero (g : FormalGroupHom G H) : g.comp (0 : FormalGroupHom F G) = 0 := by
  ext; simp [PowerSeries.subst_zero_of_constantCoeff_zero g.zero_constantCoeff]

/-- Evaluating the zero homomorphism on any power-series point gives `0`. -/
@[simp]
theorem zero_applyPoint {σ : Type*} (x : F.Point σ) : (0 : FormalGroupHom F G).applyPoint x = 0 :=
  Subtype.ext (by simp)

/-- The induced additive map of the zero homomorphism on power-series points is `0`. -/
@[simp] theorem toAddMonoidHom_zero (σ : Type*) :
    (0 : FormalGroupHom F G).toAddMonoidHom σ = 0 := by ext x; simp

/-- Base change sends the zero homomorphism to the zero homomorphism. -/
@[simp] theorem map_zero (φ : R →+* S) : (0 : FormalGroupHom F G).map φ = 0 := by ext : 1; simp

private theorem subst_add_series {σ : Type*} (f g : FormalGroupHom F G) (y : F.Point σ) :
    PowerSeries.subst y.val (G.toPowerSeries.subst ![f.toPowerSeries, g.toPowerSeries]) =
      (f.applyPoint y + g.applyPoint y).val := by
  rw [PowerSeries.subst_def,
    subst_comp_subst_apply (PowerSeries.hasSubst_pair f.zero_constantCoeff g.zero_constantCoeff)
      y.prop.const, FormalGroup.add_apply]
  congr 1; funext i
  fin_cases i <;> simp [TauCeti.FormalGroupHom.applyPoint_val, PowerSeries.subst_def]

private theorem subst_neg_series {σ : Type*} (f : FormalGroupHom F G) (y : F.Point σ) :
    PowerSeries.subst y.val (PowerSeries.subst f.toPowerSeries G.addInvX) =
      (-f.applyPoint y).val := by
  rw [PowerSeries.subst_comp_subst_apply f.hasSubst y.prop, FormalGroup.neg_apply,
    TauCeti.FormalGroupHom.applyPoint_val]

private noncomputable def coordPoint (F : FormalGroup R) (i : Fin 2) : F.Point (Fin 2) :=
  ⟨X i, PowerSeries.HasSubst.X i⟩

private theorem val_coordPoint (F : FormalGroup R) (i : Fin 2) : (coordPoint F i).val = X i := rfl

private theorem add_coordPoint_val (F : FormalGroup R) :
    (coordPoint F 0 + coordPoint F 1).val = F.toPowerSeries := by
  rw [FormalGroup.add_apply]
  trans subst X F.toPowerSeries
  · congr 1; funext i; fin_cases i <;> rfl
  · rw [subst_self, _root_.id]

/-- Formal addition `(f + g)(X) = G(f(X), g(X))` into a commutative formal group law. -/
noncomputable scoped instance instAdd [G.IsComm] : Add (FormalGroupHom F G) where
  add f g :=
    { toPowerSeries := G.toPowerSeries.subst ![f.toPowerSeries, g.toPowerSeries]
      zero_constantCoeff :=
        constantCoeff_subst_eq_zero
          (PowerSeries.hasSubst_pair f.zero_constantCoeff g.zero_constantCoeff)
          (fun i ↦ by fin_cases i; exacts [f.zero_constantCoeff, g.zero_constantCoeff])
          G.zero_constantCoeff
      hom := by
        rw [← add_coordPoint_val F, subst_add_series, TauCeti.FormalGroupHom.applyPoint_add,
          TauCeti.FormalGroupHom.applyPoint_add, add_add_add_comm, FormalGroup.add_apply]
        congr 1; funext i
        rw [PowerSeries.toMvPowerSeries_eq_subst, ← val_coordPoint F i]
        fin_cases i
        · exact (subst_add_series f g (coordPoint F 0)).symm
        · exact (subst_add_series f g (coordPoint F 1)).symm }

/-- The underlying series of `f + g` is `G(f(X), g(X))`. -/
@[simp, grind =] theorem add_toPowerSeries [G.IsComm] (f g : FormalGroupHom F G) :
    (f + g).toPowerSeries = G.toPowerSeries.subst ![f.toPowerSeries, g.toPowerSeries] := rfl

/-- Evaluating `f + g` on a power-series point adds the evaluations in `G.Point σ`. -/
@[simp] theorem add_applyPoint [G.IsComm] (f g : FormalGroupHom F G) {σ : Type*} (x : F.Point σ) :
    (f + g).applyPoint x = f.applyPoint x + g.applyPoint x :=
  Subtype.ext (by rw [TauCeti.FormalGroupHom.applyPoint_val]; exact subst_add_series f g x)

/-- Formal negation of a homomorphism into a commutative formal group law: `(-f)(X) = i_G(f(X))`. -/
noncomputable scoped instance instNeg [G.IsComm] : Neg (FormalGroupHom F G) where
  neg f :=
    { toPowerSeries := PowerSeries.subst f.toPowerSeries G.addInvX
      zero_constantCoeff :=
        PowerSeries.constantCoeff_subst_eq_zero f.zero_constantCoeff _ G.constantCoeff_addInvX
      hom := by
        rw [← add_coordPoint_val F, subst_neg_series, TauCeti.FormalGroupHom.applyPoint_add,
          neg_add, FormalGroup.add_apply]
        congr 1; funext i
        rw [PowerSeries.toMvPowerSeries_eq_subst, ← val_coordPoint F i]
        fin_cases i
        · exact (subst_neg_series f (coordPoint F 0)).symm
        · exact (subst_neg_series f (coordPoint F 1)).symm }

/-- The underlying series of `-f` is `i_G(f(X))`. -/
@[simp, grind =] theorem neg_toPowerSeries [G.IsComm] (f : FormalGroupHom F G) :
    (-f).toPowerSeries = PowerSeries.subst f.toPowerSeries G.addInvX := rfl

/-- Evaluating `-f` on a power-series point negates the evaluation in `G.Point σ`. -/
@[simp] theorem neg_applyPoint [G.IsComm] (f : FormalGroupHom F G) {σ : Type*} (x : F.Point σ) :
    (-f).applyPoint x = -f.applyPoint x :=
  Subtype.ext (by rw [TauCeti.FormalGroupHom.applyPoint_val]; exact subst_neg_series f x)

/-- Formal subtraction of homomorphisms into a commutative formal group law: `f - g = f + (-g)`. -/
noncomputable scoped instance instSub [G.IsComm] : Sub (FormalGroupHom F G) where
  sub f g := f + -g

/-- For commutative `G`, the underlying series of `f - g` is `G(f(X), i_G(g(X)))`. -/
theorem sub_toPowerSeries [G.IsComm] (f g : FormalGroupHom F G) : (f - g).toPowerSeries =
      G.toPowerSeries.subst ![f.toPowerSeries, PowerSeries.subst g.toPowerSeries G.addInvX] := rfl

/-- Homomorphisms from `F` into a commutative formal group law `G` form an abelian group. -/
noncomputable scoped instance instAddCommGroup [G.IsComm] :
    AddCommGroup (FormalGroupHom F G) where
  add_assoc f g h := by exact ext_tautologicalPoint (by simp [add_assoc])
  zero_add f := by exact ext_tautologicalPoint (by simp)
  add_zero f := by exact ext_tautologicalPoint (by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel f := by exact ext_tautologicalPoint (by simp)
  add_comm f g := by exact ext_tautologicalPoint (by simp [add_comm])

/-- Evaluating `f - g` on a power-series point subtracts the evaluations in `G.Point σ`. -/
@[simp] theorem sub_applyPoint [G.IsComm] (f g : FormalGroupHom F G) {σ : Type*} (x : F.Point σ) :
    (f - g).applyPoint x = f.applyPoint x - g.applyPoint x := by
  rw [sub_eq_add_neg, add_applyPoint, neg_applyPoint, ← sub_eq_add_neg]

/-- Base change preserves formal addition of homomorphisms. -/
@[simp] theorem map_add [G.IsComm] (f g : FormalGroupHom F G) (φ : R →+* S) :
    (f + g).map φ = f.map φ + g.map φ := by
  ext : 1
  simp only [TauCeti.FormalGroupHom.map_toPowerSeries, add_toPowerSeries,
    FormalGroup.map_toPowerSeries]
  change MvPowerSeries.map φ (subst ![f.toPowerSeries, g.toPowerSeries] G.toPowerSeries) = _
  rw [MvPowerSeries.map_subst (PowerSeries.hasSubst_pair f.zero_constantCoeff g.zero_constantCoeff)]
  congr 1; funext i; fin_cases i <;> rfl

/-- Base change of homomorphisms into a commutative formal group law as an `AddMonoidHom`. -/
@[expose] noncomputable def mapAddMonoidHom [G.IsComm] (φ : R →+* S) :
    FormalGroupHom F G →+ FormalGroupHom (F.map φ) (G.map φ) where
  toFun f := f.map φ
  map_zero' := map_zero φ
  map_add' f g := map_add f g φ

/-- Applying `mapAddMonoidHom φ` agrees with `TauCeti.FormalGroupHom.map φ`. -/
@[simp] theorem mapAddMonoidHom_apply [G.IsComm] (φ : R →+* S) (f : FormalGroupHom F G) :
    mapAddMonoidHom φ f = f.map φ := rfl

/-- Base change preserves formal negation of homomorphisms. -/
@[simp] theorem map_neg [G.IsComm] (f : FormalGroupHom F G) (φ : R →+* S) : (-f).map φ = -f.map φ :=
  _root_.map_neg (mapAddMonoidHom φ) f

/-- Base change preserves formal subtraction of homomorphisms. -/
@[simp] theorem map_sub [G.IsComm] (f g : FormalGroupHom F G) (φ : R →+* S) :
    (f - g).map φ = f.map φ - g.map φ := _root_.map_sub (mapAddMonoidHom φ) f g

/-- Base change along the identity ring homomorphism is the identity additive homomorphism. -/
@[simp] theorem mapAddMonoidHom_id [G.IsComm] : (mapAddMonoidHom (F := F) (G := G) (RingHom.id R) :
      FormalGroupHom F G →+ FormalGroupHom F G) = AddMonoidHom.id (FormalGroupHom F G) := by
  ext f : 1; exact TauCeti.FormalGroupHom.map_ringHomId f

/-- Successive base changes agree with base change along the composite ring homomorphism. -/
@[simp]
theorem mapAddMonoidHom_comp {T : Type*} [CommRing T] [G.IsComm] (φ : R →+* S) (ψ : S →+* T) :
    ((mapAddMonoidHom (F := F.map φ) (G := G.map φ) ψ).comp
        (mapAddMonoidHom (F := F) (G := G) φ) :
      FormalGroupHom F G →+ FormalGroupHom (F.map (ψ.comp φ)) (G.map (ψ.comp φ))) =
      mapAddMonoidHom (ψ.comp φ) := by ext f : 1; exact TauCeti.FormalGroupHom.map_map f φ ψ

end HomGroup

/-! ### Bilinearity of composition and the endomorphism ring -/

section EndRing

variable {R S : Type*} [CommRing R] [CommRing S] {F G H : FormalGroup R}

/-- Right composition distributes over formal addition of homomorphisms into a commutative `H`. -/
theorem add_comp [H.IsComm] (g₁ g₂ : FormalGroupHom G H) (f : FormalGroupHom F G) :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f := ext_tautologicalPoint (by simp)

/-- For commutative `G`, `h.comp (f₁ + f₂)` has series `H(h(f₁(X)), h(f₂(X)))` without `[H.IsComm]`.
-/
theorem comp_add_toPowerSeries [G.IsComm] (h : FormalGroupHom G H) (f₁ f₂ : FormalGroupHom F G) :
    (h.comp (f₁ + f₂)).toPowerSeries =
      H.toPowerSeries.subst ![(h.comp f₁).toPowerSeries, (h.comp f₂).toPowerSeries] := by
  have hval := congrArg Subtype.val
    (TauCeti.FormalGroupHom.comp_applyPoint h (f₁ + f₂) F.tautologicalPoint)
  rw [add_applyPoint, TauCeti.FormalGroupHom.applyPoint_add, FormalGroup.add_apply] at hval
  simpa only [TauCeti.FormalGroupHom.applyPoint_val, FormalGroup.val_tautologicalPoint,
    PowerSeries.X_subst, TauCeti.FormalGroupHom.comp_toPowerSeries] using hval

/-- Left composition distributes over formal addition when both `G` and `H` are commutative. -/
theorem comp_add [G.IsComm] [H.IsComm] (h : FormalGroupHom G H) (f₁ f₂ : FormalGroupHom F G) :
    h.comp (f₁ + f₂) = h.comp f₁ + h.comp f₂ := ext_tautologicalPoint (by simp)

/-- Right composition commutes with formal negation into a commutative `H`. -/
theorem neg_comp [H.IsComm] (g : FormalGroupHom G H) (f : FormalGroupHom F G) :
    (-g).comp f = -(g.comp f) := ext_tautologicalPoint (by simp)

/-- For commutative `G`, `h.comp (-f)` has series `i_H(h(f(X)))` without requiring `[H.IsComm]`. -/
theorem comp_neg_toPowerSeries [G.IsComm] (h : FormalGroupHom G H) (f : FormalGroupHom F G) :
    (h.comp (-f)).toPowerSeries = PowerSeries.subst (h.comp f).toPowerSeries H.addInvX := by
  have hval := congrArg Subtype.val
    (TauCeti.FormalGroupHom.comp_applyPoint h (-f) F.tautologicalPoint)
  rw [neg_applyPoint, applyPoint_neg, FormalGroup.neg_apply] at hval
  simpa only [TauCeti.FormalGroupHom.applyPoint_val, FormalGroup.val_tautologicalPoint,
    PowerSeries.X_subst, TauCeti.FormalGroupHom.comp_toPowerSeries] using hval

/-- Left composition commutes with formal negation when both `G` and `H` are commutative. -/
theorem comp_neg [G.IsComm] [H.IsComm] (h : FormalGroupHom G H) (f : FormalGroupHom F G) :
    h.comp (-f) = -(h.comp f) := ext_tautologicalPoint (by simp)

/-- Right composition distributes over formal subtraction into a commutative `H`. -/
theorem sub_comp [H.IsComm] (g₁ g₂ : FormalGroupHom G H) (f : FormalGroupHom F G) :
    (g₁ - g₂).comp f = g₁.comp f - g₂.comp f := ext_tautologicalPoint (by simp)

/-- Left composition distributes over formal subtraction when both `G` and `H` are commutative. -/
theorem comp_sub [G.IsComm] [H.IsComm] (h : FormalGroupHom G H) (f₁ f₂ : FormalGroupHom F G) :
    h.comp (f₁ - f₂) = h.comp f₁ - h.comp f₂ := ext_tautologicalPoint (by simp)

/-- Evaluating `n • f` at a power-series point multiplies the evaluation by `n`. -/
@[simp] theorem nsmul_applyPoint [G.IsComm] (n : ℕ) (f : FormalGroupHom F G) {σ : Type*}
    (x : F.Point σ) : (n • f).applyPoint x = n • f.applyPoint x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_applyPoint, ih]

/-- Evaluating `z • f` at a power-series point multiplies the evaluation by `z`. -/
@[simp] theorem zsmul_applyPoint [G.IsComm] (z : ℤ) (f : FormalGroupHom F G) {σ : Type*}
    (x : F.Point σ) : (z • f).applyPoint x = z • f.applyPoint x := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩ <;> simp

/-- For commutative `G`, `n • f` in `FormalGroupHom F G` equals `(G.nsmulHom n).comp f`. -/
theorem nsmul_eq_nsmulHom_comp [G.IsComm] (n : ℕ) (f : FormalGroupHom F G) :
    n • f = (G.nsmulHom n).comp f := ext_tautologicalPoint (by simp)

/-- For commutative `G`, `z • f` in `FormalGroupHom F G` equals `(G.zsmulHom z).comp f`. -/
theorem zsmul_eq_zsmulHom_comp [G.IsComm] (z : ℤ) (f : FormalGroupHom F G) :
    z • f = (G.zsmulHom z).comp f := ext_tautologicalPoint (by simp)

/-- The multiplicative identity endomorphism of `F` is `TauCeti.FormalGroupHom.id F`. -/
noncomputable scoped instance instOne : One (FormalGroupHom F F) where
  one := TauCeti.FormalGroupHom.id F

/-- Unfold `(1 : FormalGroupHom F F)` as `TauCeti.FormalGroupHom.id F`. -/
theorem one_def : (1 : FormalGroupHom F F) = TauCeti.FormalGroupHom.id F := rfl

/-- The underlying power series of `(1 : FormalGroupHom F F)` is `X`. -/
@[simp, grind =] theorem one_toPowerSeries :
    (1 : FormalGroupHom F F).toPowerSeries = PowerSeries.X :=
  TauCeti.FormalGroupHom.id_toPowerSeries F

/-- Evaluating `1` on a power-series point is the identity. -/
@[simp] theorem one_applyPoint {σ : Type*} (x : F.Point σ) :
    (1 : FormalGroupHom F F).applyPoint x = x := TauCeti.FormalGroupHom.id_applyPoint x

/-- Multiplication of endomorphisms of `F` is composition: `(g * f)(X) = g(f(X))`. -/
noncomputable scoped instance instMul : Mul (FormalGroupHom F F) where
  mul g f := g.comp f

/-- Unfold multiplication of endomorphisms as composition. -/
theorem mul_def (g f : FormalGroupHom F F) : g * f = g.comp f := rfl

/-- The underlying power series of `g * f` is `g(f(X))`. -/
@[simp, grind =] theorem mul_toPowerSeries (g f : FormalGroupHom F F) :
    (g * f).toPowerSeries = PowerSeries.subst f.toPowerSeries g.toPowerSeries :=
  TauCeti.FormalGroupHom.comp_toPowerSeries g f

/-- Evaluating `g * f` on a power-series point applies `f` and then `g`. -/
@[simp] theorem mul_applyPoint (g f : FormalGroupHom F F) {σ : Type*} (x : F.Point σ) :
    (g * f).applyPoint x = g.applyPoint (f.applyPoint x) :=
  TauCeti.FormalGroupHom.comp_applyPoint g f x

/-- Endomorphisms of any formal group law `F` form a `MonoidWithZero` under composition. -/
noncomputable scoped instance instMonoidWithZero : MonoidWithZero (FormalGroupHom F F) where
  mul_assoc := TauCeti.FormalGroupHom.comp_assoc
  one_mul := TauCeti.FormalGroupHom.id_comp
  mul_one := TauCeti.FormalGroupHom.comp_id
  zero_mul := zero_comp
  mul_zero := comp_zero

/-- The underlying power series of `f ^ (n + 1)` is obtained by substituting `f` into `f ^ n`. -/
theorem pow_succ_toPowerSeries (f : FormalGroupHom F F) (n : ℕ) :
    (f ^ (n + 1)).toPowerSeries = PowerSeries.subst f.toPowerSeries (f ^ n).toPowerSeries := by
  rw [_root_.pow_succ, mul_toPowerSeries]

/-- Endomorphisms of a commutative formal group law `F` form a `Ring`. -/
noncomputable scoped instance instRing [F.IsComm] : Ring (FormalGroupHom F F) :=
  { instAddCommGroup, instMonoidWithZero with
    left_distrib := comp_add
    right_distrib := add_comp
    natCast := F.nsmulHom
    natCast_zero := by ext; simp
    natCast_succ := fun n ↦ by ext; simp [FormalGroup.nsmulSeries_succ]
    intCast := F.zsmulHom
    intCast_ofNat := fun n ↦ by ext1; simp [Nat.cast]
    intCast_negSucc := fun n ↦ by
      ext1
      rw [FormalGroup.zsmulHom_toPowerSeries, Int.negSucc_eq, FormalGroup.zsmulSeries_neg,
        ← Nat.cast_add_one, FormalGroup.zsmulSeries_natCast]
      simp [Nat.cast] }

/-- The natural-number cast in `FormalGroupHom F F` is `F.nsmulHom`. -/
@[simp] theorem natCast_eq_nsmulHom [F.IsComm] (n : ℕ) :
    (n : FormalGroupHom F F) = F.nsmulHom n := rfl

/-- The integer cast in `FormalGroupHom F F` is `F.zsmulHom`. -/
@[simp] theorem intCast_eq_zsmulHom [F.IsComm] (z : ℤ) :
    (z : FormalGroupHom F F) = F.zsmulHom z := rfl

/-- Base change of endomorphisms of a commutative formal group law along `φ : R →+* S`. -/
@[expose] noncomputable def endMapRingHom [F.IsComm] (φ : R →+* S) :
    FormalGroupHom F F →+* FormalGroupHom (F.map φ) (F.map φ) where
  toFun f := f.map φ
  map_one' := TauCeti.FormalGroupHom.map_id φ
  map_mul' g f := TauCeti.FormalGroupHom.map_comp g f φ
  map_zero' := map_zero φ
  map_add' f g := map_add f g φ

/-- Applying `endMapRingHom φ` agrees with `TauCeti.FormalGroupHom.map φ`. -/
@[simp] theorem endMapRingHom_apply [F.IsComm] (φ : R →+* S) (f : FormalGroupHom F F) :
    endMapRingHom φ f = f.map φ := rfl

/-- Base change of endomorphisms along `RingHom.id R` is the identity ring homomorphism. -/
@[simp] theorem endMapRingHom_id [F.IsComm] : (endMapRingHom (F := F) (RingHom.id R) :
      FormalGroupHom F F →+* FormalGroupHom F F) = RingHom.id (FormalGroupHom F F) := by
  ext f : 1; exact TauCeti.FormalGroupHom.map_ringHomId f

/-- Successive base changes of endomorphism rings agree with base change along the composite. -/
@[simp] theorem endMapRingHom_comp {T : Type*} [CommRing T] [F.IsComm] (φ : R →+* S) (ψ : S →+* T) :
    ((endMapRingHom (F := F.map φ) ψ).comp (endMapRingHom (F := F) φ) :
      FormalGroupHom F F →+* FormalGroupHom (F.map (ψ.comp φ)) (F.map (ψ.comp φ))) =
      endMapRingHom (ψ.comp φ) := by ext f : 1; exact TauCeti.FormalGroupHom.map_map f φ ψ

end EndRing

/-! ### Units of the endomorphism monoid and automorphisms -/

section AutUnits

variable {R : Type*} [CommRing R] {F : FormalGroup R}

/-- An endomorphism of `F` is a unit iff its linear coefficient is a unit in `R`. -/
theorem isUnit_iff_isUnit_coeff_one (f : FormalGroupHom F F) :
    IsUnit f ↔ IsUnit (PowerSeries.coeff 1 f.toPowerSeries) := by
  constructor
  · rintro ⟨u, rfl⟩
    have h₁ : PowerSeries.subst u.inv.toPowerSeries u.val.toPowerSeries = PowerSeries.X := by
      simpa only [mul_toPowerSeries, one_toPowerSeries] using
        congrArg TauCeti.FormalGroupHom.toPowerSeries u.val_inv
    have h₂ : PowerSeries.subst u.val.toPowerSeries u.inv.toPowerSeries = PowerSeries.X := by
      simpa only [mul_toPowerSeries, one_toPowerSeries] using
        congrArg TauCeti.FormalGroupHom.toPowerSeries u.inv_val
    simpa only [TauCeti.FormalGroupIso.ofSubstEqX_toHom] using
      (TauCeti.FormalGroupIso.ofSubstEqX u.val u.inv h₁ h₂).isUnit_coeff_one
  · intro hf
    let e := f.toIso hf
    exact ⟨⟨e.toHom, e.invHom, e.toHom_comp_invHom, e.invHom_comp_toHom⟩,
      TauCeti.FormalGroupHom.toIso_toHom f hf⟩

end AutUnits

end PaperLib.FormalGroupHom

namespace PaperLib.FormalGroupIso

open TauCeti (FormalGroupHom FormalGroupIso)
open scoped PaperLib.FormalGroupHom

section UnitsEquiv

variable {R : Type*} [CommRing R] {F : FormalGroup R}

/-- Explicit equivalence between `(FormalGroupHom F F)ˣ` and `FormalGroupIso F F`. Because
`e₁.trans e₂` applies `e₁` first (`toHom = e₂.toHom.comp e₁.toHom`), multiplication corresponds to
reversed `trans` (`unitsEquiv_mul`). -/
@[expose] noncomputable def unitsEquiv : (FormalGroupHom F F)ˣ ≃ FormalGroupIso F F where
  toFun u :=
    TauCeti.FormalGroupIso.ofSubstEqX u.val u.inv
      (by simpa only [PaperLib.FormalGroupHom.mul_toPowerSeries,
            PaperLib.FormalGroupHom.one_toPowerSeries] using
          congrArg TauCeti.FormalGroupHom.toPowerSeries u.val_inv)
      (by simpa only [PaperLib.FormalGroupHom.mul_toPowerSeries,
            PaperLib.FormalGroupHom.one_toPowerSeries] using
          congrArg TauCeti.FormalGroupHom.toPowerSeries u.inv_val)
  invFun e := ⟨e.toHom, e.invHom, e.toHom_comp_invHom, e.invHom_comp_toHom⟩
  left_inv u := Units.ext (TauCeti.FormalGroupIso.ofSubstEqX_toHom u.val u.inv _ _)
  right_inv e :=
    TauCeti.FormalGroupIso.ext (TauCeti.FormalGroupIso.ofSubstEqX_toHom e.toHom e.invHom _ _)

/-- The forward homomorphism of `unitsEquiv u` is `u.val`. -/
@[simp] theorem unitsEquiv_apply_toHom (u : (FormalGroupHom F F)ˣ) : (unitsEquiv u).toHom = u.val :=
  TauCeti.FormalGroupIso.ofSubstEqX_toHom u.val u.inv _ _

/-- The inverse homomorphism of `unitsEquiv u` is `↑u⁻¹`. -/
@[simp] theorem unitsEquiv_apply_invHom (u : (FormalGroupHom F F)ˣ) :
    (unitsEquiv u).invHom = ↑u⁻¹ := TauCeti.FormalGroupIso.ofSubstEqX_invHom u.val u.inv _ _

/-- The underlying endomorphism of `unitsEquiv.symm e` is `e.toHom`. -/
@[simp] theorem unitsEquiv_symm_apply_val (e : FormalGroupIso F F) :
    (unitsEquiv.symm e : FormalGroupHom F F) = e.toHom := rfl

/-- The underlying inverse endomorphism of `unitsEquiv.symm e` is `e.invHom`. -/
@[simp] theorem unitsEquiv_symm_apply_coe_inv (e : FormalGroupIso F F) :
    (↑(unitsEquiv.symm e)⁻¹ : FormalGroupHom F F) = e.invHom := rfl

/-- `unitsEquiv` sends the identity unit `1` to `TauCeti.FormalGroupIso.refl F`. -/
@[simp] theorem unitsEquiv_one :
    unitsEquiv (1 : (FormalGroupHom F F)ˣ) = TauCeti.FormalGroupIso.refl F := by
  apply TauCeti.FormalGroupIso.ext; simp [PaperLib.FormalGroupHom.one_def]

/-- `unitsEquiv` sends `u⁻¹` to `(unitsEquiv u).symm`. -/
@[simp] theorem unitsEquiv_inv (u : (FormalGroupHom F F)ˣ) :
    unitsEquiv u⁻¹ = (unitsEquiv u).symm := by apply TauCeti.FormalGroupIso.ext; simp

/-- `unitsEquiv` anti-intertwines unit multiplication with diagrammatic
`TauCeti.FormalGroupIso.trans`: `unitsEquiv (u * v) = (unitsEquiv v).trans (unitsEquiv u)`. -/
@[simp] theorem unitsEquiv_mul (u v : (FormalGroupHom F F)ˣ) :
    unitsEquiv (u * v) = (unitsEquiv v).trans (unitsEquiv u) := by
  apply TauCeti.FormalGroupIso.ext; simp [PaperLib.FormalGroupHom.mul_def]

end UnitsEquiv

end PaperLib.FormalGroupIso

namespace PaperLib.FormalGroupHom

open TauCeti (FormalGroupHom FormalGroupIso)

/-! ### The tangent map -/

section Tangent

variable {R S : Type*} [CommRing R] [CommRing S] {F G H : FormalGroup R}

/-- The **tangent map** `f'(0) = PowerSeries.coeff 1 f.toPowerSeries` of `f`. -/
@[expose] noncomputable def tangent (f : FormalGroupHom F G) : R :=
  PowerSeries.coeff 1 f.toPowerSeries

/-- Unfold `PaperLib.FormalGroupHom.tangent` as the degree-`1` power-series coefficient. -/
theorem tangent_def (f : FormalGroupHom F G) :
    tangent f = PowerSeries.coeff 1 f.toPowerSeries := rfl

/-- The tangent of the zero homomorphism is `0`. -/
@[simp, grind =] theorem tangent_zero : tangent (0 : FormalGroupHom F G) = 0 := _root_.map_zero _

/-- The tangent of `TauCeti.FormalGroupHom.id F` is `1`. -/
@[simp, grind =] theorem tangent_id : tangent (TauCeti.FormalGroupHom.id F) = 1 := by
  simp [tangent_def]

/-- The tangent of `(1 : FormalGroupHom F F)` is `1`. -/
@[simp, grind =] theorem tangent_one : tangent (1 : FormalGroupHom F F) = 1 := by
  simp [tangent_def]

/-- The tangent map turns composition into multiplication in `R`. -/
@[simp, grind =] theorem tangent_comp (g : FormalGroupHom G H) (f : FormalGroupHom F G) :
    tangent (g.comp f) = tangent g * tangent f := g.coeff_one_comp f

/-- The tangent map turns endomorphism multiplication into multiplication in `R`. -/
@[simp, grind =] theorem tangent_mul (g f : FormalGroupHom F F) :
    tangent (g * f) = tangent g * tangent f := tangent_comp g f

/-- The tangent map preserves formal addition of homomorphisms. -/
@[simp, grind =] theorem tangent_add [G.IsComm] (f g : FormalGroupHom F G) :
    tangent (f + g) = tangent f + tangent g := by
  have hf : ((1 : ℕ) : ℕ∞) ≤ MvPowerSeries.order (f.toPowerSeries - 0) := by
    rw [sub_zero, Nat.cast_one]
    exact MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr f.zero_constantCoeff
  have hg : ((1 : ℕ) : ℕ∞) ≤ MvPowerSeries.order (g.toPowerSeries - 0) := by
    rw [sub_zero, Nat.cast_one]
    exact MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr g.zero_constantCoeff
  have h00 : (![(0 : PowerSeries R), 0] : Fin 2 → PowerSeries R) = 0 := by
    funext i; fin_cases i <;> rfl
  have h := G.coeff_subst_sub_subst_of_degree_le (n := 1) f.zero_constantCoeff (_root_.map_zero _)
    g.zero_constantCoeff (_root_.map_zero _) hf hg (e := Finsupp.single () 1)
    (by rw [Finsupp.degree_single])
  rw [h00, MvPowerSeries.subst_zero_of_constantCoeff_zero G.zero_constantCoeff, sub_zero,
    sub_zero, sub_zero] at h
  exact h

/-- The tangent map commutes with formal negation. -/
@[simp, grind =]
theorem tangent_neg [G.IsComm] (f : FormalGroupHom F G) : tangent (-f) = -tangent f := by
  rw [tangent_def, neg_toPowerSeries, PowerSeries.coeff_one_subst f.zero_constantCoeff]
  simp [tangent_def]

/-- The tangent map preserves formal subtraction. -/
@[simp, grind =] theorem tangent_sub [G.IsComm] (f g : FormalGroupHom F G) :
    tangent (f - g) = tangent f - tangent g := by
  rw [sub_eq_add_neg, tangent_add, tangent_neg, ← sub_eq_add_neg]

/-- The tangent of `f ^ n` is `(tangent f) ^ n`, without assuming commutativity of `F`. -/
@[simp] theorem tangent_pow (f : FormalGroupHom F F) (n : ℕ) :
    tangent (f ^ n) = tangent f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [_root_.pow_succ, _root_.pow_succ, tangent_mul, ih]

/-- The tangent of `F.nsmulHom n` is `(n : R)`. -/
@[simp]
theorem tangent_nsmulHom [F.IsComm] (n : ℕ) : tangent (F.nsmulHom n) = n := by simp [tangent_def]

/-- The tangent of `F.zsmulHom z` is `(z : R)`. -/
@[simp]
theorem tangent_zsmulHom [F.IsComm] (z : ℤ) : tangent (F.zsmulHom z) = z := by simp [tangent_def]

/-- Base change along `φ : R →+* S` applies `φ` to the tangent scalar. -/
@[simp] theorem tangent_map (f : FormalGroupHom F G) (φ : R →+* S) :
    tangent (f.map φ) = φ (tangent f) := by simp [tangent_def]

/-- An endomorphism of `F` is a unit if and only if its tangent scalar is a unit in `R`. -/
theorem isUnit_iff_isUnit_tangent (f : FormalGroupHom F F) : IsUnit f ↔ IsUnit (tangent f) :=
  isUnit_iff_isUnit_coeff_one f

/-- When `G` is commutative, the tangent map bundled as `FormalGroupHom F G →+ R`. -/
@[expose] noncomputable def tangentAddMonoidHom [G.IsComm] : FormalGroupHom F G →+ R where
  toFun := tangent
  map_zero' := tangent_zero
  map_add' := tangent_add

/-- Applying `tangentAddMonoidHom` computes `PaperLib.FormalGroupHom.tangent`. -/
@[simp] theorem tangentAddMonoidHom_apply [G.IsComm] (f : FormalGroupHom F G) :
    tangentAddMonoidHom f = tangent f := rfl

/-- When `F` is commutative, the tangent map on endomorphisms as `FormalGroupHom F F →+* R`. -/
@[expose] noncomputable def tangentRingHom [F.IsComm] : FormalGroupHom F F →+* R where
  toFun := tangent
  map_one' := tangent_one
  map_mul' := tangent_mul
  map_zero' := tangent_zero
  map_add' := tangent_add

/-- Applying `tangentRingHom` computes `PaperLib.FormalGroupHom.tangent`. -/
@[simp] theorem tangentRingHom_apply [F.IsComm] (f : FormalGroupHom F F) :
    tangentRingHom f = tangent f := rfl

end Tangent

/-! ### Faithfulness of the tangent map over torsion-free rings -/

section TangentFaithful

variable {R : Type*} [CommRing R] {F G : FormalGroup R}

/-- Over a commutative ring without additive torsion (`[HasUniqueDiv R]`), a homomorphism of formal
group laws with zero tangent map is zero. Neither `F` nor `G` needs to be commutative. -/
theorem eq_zero_of_tangent_eq_zero [HasUniqueDiv R] {f : FormalGroupHom F G}
    (hf : tangent f = 0) : f = 0 := by
  have hd := f.derivative_eq_zero_iff.mpr hf
  ext (_ | n)
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, f.zero_constantCoeff]
  · apply nsmul_right_injective (Nat.succ_ne_zero n)
    have hn := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, _root_.map_zero] at hn
    simpa [nsmul_eq_mul, mul_comm] using hn

/-- Over `[HasUniqueDiv R]`, `tangent f = 0` if and only if `f = 0`. -/
@[simp] theorem tangent_eq_zero_iff [HasUniqueDiv R] {f : FormalGroupHom F G} :
    tangent f = 0 ↔ f = 0 := ⟨eq_zero_of_tangent_eq_zero, fun h ↦ by simp [h]⟩

/-- Over `[HasUniqueDiv R]`, `tangent : FormalGroupHom F G → R` is injective when `[G.IsComm]`. -/
theorem tangent_injective [G.IsComm] [HasUniqueDiv R] :
    Function.Injective (tangent (F := F) (G := G)) := fun _ _ hfg ↦
  sub_eq_zero.mp (eq_zero_of_tangent_eq_zero (by rw [tangent_sub, hfg, sub_self]))

/-- Over `[HasUniqueDiv R]`, endomorphisms of a commutative formal group law commute. -/
theorem mul_comm_of_hasUniqueDiv [F.IsComm] [HasUniqueDiv R] (f g : FormalGroupHom F F) :
    f * g = g * f := tangent_injective (by rw [tangent_mul, tangent_mul, mul_comm])

/-- Over `[HasUniqueDiv R]`, `FormalGroupHom F F` is a `CommRing` when `[F.IsComm]`. -/
noncomputable scoped instance instCommRing [F.IsComm] [HasUniqueDiv R] :
    CommRing (FormalGroupHom F F) := { instRing with mul_comm := mul_comm_of_hasUniqueDiv }

end TangentFaithful

end PaperLib.FormalGroupHom

namespace PaperLib.FormalGroup

open _root_.FormalGroup (𝔾ₐ 𝔾ₐ_toPowerSeries)
open scoped PaperLib.FormalGroupHom

section AdditiveEnd

variable {R : Type*} [CommRing R]

/-- Scalar multiplication by `c : R` as an endomorphism `c • X` of `𝔾ₐ`. -/
@[expose] noncomputable def additiveSMulHom (c : R) :
    TauCeti.FormalGroupHom (𝔾ₐ (R := R)) 𝔾ₐ where
  toPowerSeries := c • PowerSeries.X
  zero_constantCoeff := by simp
  hom := by
    refine TauCeti.FormalGroupHom.hom_additive_iff.mpr ?_
    have hF : PowerSeries.HasSubst (𝔾ₐ (R := R)).toPowerSeries :=
      .of_constantCoeff_zero (𝔾ₐ (R := R)).zero_constantCoeff
    rw [PowerSeries.subst_smul hF, PowerSeries.subst_X hF,
      PowerSeries.subst_smul (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_smul (PowerSeries.HasSubst.X 1),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 1), 𝔾ₐ_toPowerSeries, smul_add]

/-- The underlying power series of `additiveSMulHom c` is `c • X`. -/
@[simp, grind =] theorem additiveSMulHom_toPowerSeries (c : R) :
    (additiveSMulHom c).toPowerSeries = c • PowerSeries.X := rfl

private theorem additiveSMulHom_toPowerSeries_eq_C_mul_X (c : R) :
    (additiveSMulHom c).toPowerSeries = PowerSeries.C c * PowerSeries.X := by
  rw [additiveSMulHom_toPowerSeries, Algebra.smul_def, PowerSeries.algebraMap_eq]

/-- The tangent scalar of `additiveSMulHom c` is `c`. -/
@[simp, grind =] theorem tangent_additiveSMulHom (c : R) :
    PaperLib.FormalGroupHom.tangent (additiveSMulHom c) = c := by
  simp [PaperLib.FormalGroupHom.tangent_def]

/-- Over `[HasUniqueDiv R]`, the tangent map gives a canonical ring isomorphism
`TauCeti.FormalGroupHom (𝔾ₐ (R := R)) 𝔾ₐ ≃+* R` with inverse `c ↦ c • X`. -/
@[expose] noncomputable def additiveEndRingEquiv [HasUniqueDiv R] :
    TauCeti.FormalGroupHom (𝔾ₐ (R := R)) 𝔾ₐ ≃+* R where
  toFun := PaperLib.FormalGroupHom.tangent
  invFun := additiveSMulHom
  left_inv f := by ext1; exact f.toPowerSeries_eq_coeff_one_smul_X.symm
  right_inv := tangent_additiveSMulHom
  map_mul' := PaperLib.FormalGroupHom.tangent_mul
  map_add' := PaperLib.FormalGroupHom.tangent_add

/-- Applying `additiveEndRingEquiv` computes `PaperLib.FormalGroupHom.tangent`. -/
@[simp] theorem additiveEndRingEquiv_apply [HasUniqueDiv R]
    (f : TauCeti.FormalGroupHom (𝔾ₐ (R := R)) 𝔾ₐ) :
    additiveEndRingEquiv f = PaperLib.FormalGroupHom.tangent f := rfl

/-- The inverse of `additiveEndRingEquiv` sends `c : R` to the series `c • X`. -/
@[simp] theorem additiveEndRingEquiv_symm_apply_toPowerSeries [HasUniqueDiv R] (c : R) :
    (additiveEndRingEquiv.symm c).toPowerSeries = c • PowerSeries.X := rfl

private theorem additiveEnd_int_comm_witness :
    ∃ f g : TauCeti.FormalGroupHom (𝔾ₐ (R := ℤ)) 𝔾ₐ,
      f ≠ 0 ∧ g ≠ 0 ∧ f ≠ g ∧ PaperLib.FormalGroupHom.tangent (f + g) = 5 ∧
      PaperLib.FormalGroupHom.tangent (f * g) = 6 ∧ f * g = g * f := by
  let f : TauCeti.FormalGroupHom (𝔾ₐ (R := ℤ)) 𝔾ₐ := (additiveEndRingEquiv (R := ℤ)).symm 2
  let g : TauCeti.FormalGroupHom (𝔾ₐ (R := ℤ)) 𝔾ₐ := (additiveEndRingEquiv (R := ℤ)).symm 3
  have hf : PaperLib.FormalGroupHom.tangent f = 2 :=
    (additiveEndRingEquiv (R := ℤ)).apply_symm_apply 2
  have hg : PaperLib.FormalGroupHom.tangent g = 3 :=
    (additiveEndRingEquiv (R := ℤ)).apply_symm_apply 3
  refine ⟨f, g, fun h0 ↦ by simp [h0] at hf, fun h0 ↦ by simp [h0] at hg,
    fun hfg ↦ by simp [hfg, hg] at hf, by simp [hf, hg], by simp [hf, hg], mul_comm f g⟩

private theorem additiveEnd_noncomm_poly_zmod_two_witness :
    ∃ f g : TauCeti.FormalGroupHom (𝔾ₐ (R := Polynomial (ZMod 2))) 𝔾ₐ,
      f.toPowerSeries = PowerSeries.X ^ 2 ∧
      g.toPowerSeries = PowerSeries.C Polynomial.X * PowerSeries.X ∧
      (f * g).toPowerSeries = PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 2 ∧
      (g * f).toPowerSeries = PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 ∧
      f * g ≠ g * f ∧ f ≠ 0 ∧ PaperLib.FormalGroupHom.tangent f = 0 := by
  have htwoA : (2 : Polynomial (ZMod 2)) = 0 := by
    change ((2 : ℕ) : Polynomial (ZMod 2)) = 0
    rw [← Polynomial.C_eq_natCast, show ((2 : ℕ) : ZMod 2) = 0 from rfl, map_zero]
  have htwoMv : (2 : MvPowerSeries (Fin 2) (Polynomial (ZMod 2))) = 0 := by
    rw [← map_ofNat (MvPowerSeries.C : Polynomial (ZMod 2) →+* _) 2, htwoA, map_zero]
  let f : TauCeti.FormalGroupHom (𝔾ₐ (R := Polynomial (ZMod 2))) 𝔾ₐ :=
    { toPowerSeries := PowerSeries.X ^ 2
      zero_constantCoeff := by simp
      hom := TauCeti.FormalGroupHom.hom_additive_iff.mpr <| by
        have hF : PowerSeries.HasSubst (𝔾ₐ (R := Polynomial (ZMod 2))).toPowerSeries :=
          .of_constantCoeff_zero (𝔾ₐ (R := Polynomial (ZMod 2))).zero_constantCoeff
        rw [PowerSeries.subst_pow hF, PowerSeries.subst_X hF,
          PowerSeries.subst_pow (PowerSeries.HasSubst.X 0),
          PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
          PowerSeries.subst_pow (PowerSeries.HasSubst.X 1),
          PowerSeries.subst_X (PowerSeries.HasSubst.X 1), 𝔾ₐ_toPowerSeries, add_sq, htwoMv,
          zero_mul, zero_mul, _root_.add_zero] }
  have hf_ps : f.toPowerSeries = PowerSeries.X ^ 2 := rfl
  let g : TauCeti.FormalGroupHom (𝔾ₐ (R := Polynomial (ZMod 2))) 𝔾ₐ :=
    additiveSMulHom Polynomial.X
  have hg_ps : g.toPowerSeries = PowerSeries.C Polynomial.X * PowerSeries.X :=
    additiveSMulHom_toPowerSeries_eq_C_mul_X Polynomial.X
  have hfg_series :
      (f * g).toPowerSeries = PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 2 := by
    rw [PaperLib.FormalGroupHom.mul_toPowerSeries, hf_ps, PowerSeries.subst_pow g.hasSubst,
      PowerSeries.subst_X g.hasSubst, hg_ps, mul_pow, ← map_pow]
  have hgf_series :
      (g * f).toPowerSeries = PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 := by
    rw [PaperLib.FormalGroupHom.mul_toPowerSeries, hg_ps, PowerSeries.subst_mul f.hasSubst,
      PowerSeries.subst_C, PowerSeries.subst_X f.hasSubst, hf_ps]; rfl
  refine ⟨f, g, hf_ps, hg_ps, hfg_series, hgf_series, fun hfg ↦ ?_, fun hf0 ↦ ?_, ?_⟩
  · have hc := congrArg (fun k ↦ (PowerSeries.coeff 2 k.toPowerSeries).coeff 1) hfg
    rw [hfg_series, hgf_series, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hc
    simp [PowerSeries.coeff_X_pow] at hc
  · have hc := congrArg (fun k ↦ PowerSeries.coeff 2 k.toPowerSeries) hf0
    simp [hf_ps, PowerSeries.coeff_X_pow] at hc
  · simp [PaperLib.FormalGroupHom.tangent_def, hf_ps, PowerSeries.coeff_X_pow]

end AdditiveEnd

end PaperLib.FormalGroup

namespace PaperLib.FormalGroupHom

open TauCeti (FormalGroupHom FormalGroupIso)

/-! ### Point evaluation homomorphisms -/

section PointEval

variable {R : Type*} [CommRing R] {F G H : FormalGroup R}

/-- When `G` is commutative, evaluation on `F.Point σ →+ G.Point σ` as an `AddMonoidHom`. -/
@[expose] noncomputable def evalPointAddMonoidHom [G.IsComm] (σ : Type*) :
    FormalGroupHom F G →+ (F.Point σ →+ G.Point σ) where
  toFun f := f.toAddMonoidHom σ
  map_zero' := toAddMonoidHom_zero σ
  map_add' f g := AddMonoidHom.ext fun x ↦ by simp

/-- Applying `evalPointAddMonoidHom σ` gives `TauCeti.FormalGroupHom.toAddMonoidHom σ`. -/
@[simp] theorem evalPointAddMonoidHom_apply [G.IsComm] (σ : Type*) (f : FormalGroupHom F G) :
    evalPointAddMonoidHom σ f = f.toAddMonoidHom σ := rfl

/-- When `F` is commutative, the endomorphism ring action on `F.Point σ`. -/
@[expose] noncomputable def endPointRingHom [F.IsComm] (σ : Type*) :
    FormalGroupHom F F →+* Module.End ℤ (F.Point σ) where
  toFun f := (f.toAddMonoidHom σ).toIntLinearMap
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g f := LinearMap.ext fun x ↦ by simp
  map_zero' := LinearMap.ext fun x ↦ by simp
  map_add' f g := LinearMap.ext fun x ↦ by simp

/-- Evaluating `endPointRingHom σ f` at `x : F.Point σ` applies `f.applyPoint x`. -/
@[simp]
theorem endPointRingHom_apply [F.IsComm] (σ : Type*) (f : FormalGroupHom F F) (x : F.Point σ) :
    endPointRingHom σ f x = f.applyPoint x := TauCeti.FormalGroupHom.toAddMonoidHom_apply f x

section TopNilpotent

section TopNilpotentBasic

variable (A : Type*) [CommRing A] [Algebra R A] [UniformSpace A] [IsUniformAddGroup A]
  [CompleteSpace A] [T2Space A] [IsTopologicalRing A] [IsLinearTopology A A]

/-- Evaluating `(1 : FormalGroupHom F F)` on topologically nilpotent points is the identity. -/
@[simp] theorem toTopNilpotentPointHom_one :
    (1 : FormalGroupHom F F).toTopNilpotentPointHom A = AddMonoidHom.id _ :=
  TauCeti.FormalGroupHom.toTopNilpotentPointHom_id

/-- Evaluating `g * f` on topologically nilpotent points composes the induced maps. -/
@[simp] theorem toTopNilpotentPointHom_mul (g f : FormalGroupHom F F) :
    (g * f).toTopNilpotentPointHom A =
      (g.toTopNilpotentPointHom A).comp (f.toTopNilpotentPointHom A) :=
  TauCeti.FormalGroupHom.toTopNilpotentPointHom_comp g f

/-- Evaluating `0` on topologically nilpotent points gives `0`. -/
@[simp] theorem toTopNilpotentPointHom_zero :
    (0 : FormalGroupHom F G).toTopNilpotentPointHom A = 0 := by
  let : UniformSpace R := ⊥
  ext x; simp [TauCeti.FormalGroupHom.val_toTopNilpotentPointHom, PowerSeries.eval₂]

end TopNilpotentBasic

section TopNilpotentComm

variable [G.IsComm] (A : Type*) [CommRing A] [Algebra R A] [UniformSpace A] [IsUniformAddGroup A]
  [CompleteSpace A] [T2Space A] [IsTopologicalRing A] [IsLinearTopology A A]

/-- Evaluating `f + g` on topologically nilpotent points adds the induced point maps. -/
@[simp] theorem toTopNilpotentPointHom_add (f g : FormalGroupHom F G) :
    (f + g).toTopNilpotentPointHom A =
      f.toTopNilpotentPointHom A + g.toTopNilpotentPointHom A := by
  let : UniformSpace R := ⊥
  ext x
  simp only [AddMonoidHom.add_apply, TauCeti.FormalGroupHom.val_toTopNilpotentPointHom,
    add_toPowerSeries, FormalGroup.TopNilpotentPoint.val_add_eq_eval₂, PowerSeries.eval₂]
  exact eval₂_subst_finTwo f.hasSubst g.hasSubst (PowerSeries.hasEval x.hasEval) G.toPowerSeries

/-- When `G` is commutative, evaluation on `TopNilpotentPoint A` as an `AddMonoidHom`. -/
@[expose] noncomputable def evalTopNilpotentPointAddMonoidHom :
    FormalGroupHom F G →+ (F.TopNilpotentPoint A →+ G.TopNilpotentPoint A) where
  toFun f := f.toTopNilpotentPointHom A
  map_zero' := toTopNilpotentPointHom_zero A
  map_add' := toTopNilpotentPointHom_add A

/-- Applying `evalTopNilpotentPointAddMonoidHom A` gives `toTopNilpotentPointHom A`. -/
@[simp] theorem evalTopNilpotentPointAddMonoidHom_apply (f : FormalGroupHom F G) :
    evalTopNilpotentPointAddMonoidHom A f = f.toTopNilpotentPointHom A := rfl

/-- Evaluating `-f` on topologically nilpotent points negates the induced point map. -/
@[simp] theorem toTopNilpotentPointHom_neg (f : FormalGroupHom F G) :
    (-f).toTopNilpotentPointHom A = -f.toTopNilpotentPointHom A :=
  _root_.map_neg (evalTopNilpotentPointAddMonoidHom A) f

/-- Evaluating `f - g` on topologically nilpotent points subtracts the induced point maps. -/
@[simp] theorem toTopNilpotentPointHom_sub (f g : FormalGroupHom F G) :
    (f - g).toTopNilpotentPointHom A =
      f.toTopNilpotentPointHom A - g.toTopNilpotentPointHom A :=
  _root_.map_sub (evalTopNilpotentPointAddMonoidHom A) f g

end TopNilpotentComm

section TopNilpotentEnd

variable [F.IsComm] (A : Type*) [CommRing A] [Algebra R A] [UniformSpace A] [IsUniformAddGroup A]
  [CompleteSpace A] [T2Space A] [IsTopologicalRing A] [IsLinearTopology A A]

/-- When `F` is commutative, the endomorphism ring action on `F.TopNilpotentPoint A`. -/
@[expose] noncomputable def endTopNilpotentPointRingHom :
    FormalGroupHom F F →+* Module.End ℤ (F.TopNilpotentPoint A) where
  toFun f := (f.toTopNilpotentPointHom A).toIntLinearMap
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g f := LinearMap.ext fun x ↦ by simp
  map_zero' := LinearMap.ext fun x ↦ by simp
  map_add' f g := LinearMap.ext fun x ↦ by simp

/-- Evaluating `endTopNilpotentPointRingHom A f` at `x` applies `f.toTopNilpotentPointHom A x`. -/
@[simp]
theorem endTopNilpotentPointRingHom_apply (f : FormalGroupHom F F) (x : F.TopNilpotentPoint A) :
    endTopNilpotentPointRingHom A f x = f.toTopNilpotentPointHom A x := rfl

end TopNilpotentEnd

section IdealPoint

variable {A : Type*} [CommRing A] [Algebra R A] [UniformSpace A] [IsUniformAddGroup A]
  [CompleteSpace A] [T2Space A] [IsTopologicalRing A] [IsLinearTopology A A]

/-- `TauCeti.FormalGroupHom.id F` induces the identity additive map on `I`-valued points. -/
@[simp] theorem toIdealPointHom_id (I : Ideal A) [Fact (IsAdic I)] :
    (TauCeti.FormalGroupHom.id F).toIdealPointHom I = AddMonoidHom.id (F.idealPointSubgroup I) := by
  ext1 x; apply Subtype.ext; simp

/-- `(1 : FormalGroupHom F F)` induces the identity additive map on `I`-valued points. -/
@[simp] theorem toIdealPointHom_one (I : Ideal A) [Fact (IsAdic I)] :
    (1 : FormalGroupHom F F).toIdealPointHom I = AddMonoidHom.id (F.idealPointSubgroup I) :=
  toIdealPointHom_id I

/-- Composition of formal group homomorphisms induces composition on `I`-valued points. -/
@[simp] theorem toIdealPointHom_comp (g : FormalGroupHom G H) (f : FormalGroupHom F G)
    (I : Ideal A) [Fact (IsAdic I)] :
    (g.comp f).toIdealPointHom I = (g.toIdealPointHom I).comp (f.toIdealPointHom I) := by
  ext1 x; apply Subtype.ext; simp

/-- Multiplication of endomorphisms induces composition on `I`-valued points. -/
@[simp] theorem toIdealPointHom_mul (g f : FormalGroupHom F F) (I : Ideal A) [Fact (IsAdic I)] :
    (g * f).toIdealPointHom I = (g.toIdealPointHom I).comp (f.toIdealPointHom I) :=
  toIdealPointHom_comp g f I

/-- The zero homomorphism induces the zero map on `I`-valued points. -/
@[simp] theorem toIdealPointHom_zero (I : Ideal A) [Fact (IsAdic I)] :
    (0 : FormalGroupHom F G).toIdealPointHom I = 0 := by ext1 x; apply Subtype.ext; simp

/-- Formal addition of homomorphisms induces addition of maps on `I`-valued points. -/
@[simp] theorem toIdealPointHom_add [G.IsComm] (f g : FormalGroupHom F G)
    (I : Ideal A) [Fact (IsAdic I)] :
    (f + g).toIdealPointHom I = f.toIdealPointHom I + g.toIdealPointHom I := by
  ext1 x; apply Subtype.ext; simp

/-- For commutative `G` and adic `I`, evaluation on `idealPointSubgroup I` as an `AddMonoidHom`. -/
@[expose] noncomputable def evalIdealPointAddMonoidHom [G.IsComm] (I : Ideal A) [Fact (IsAdic I)] :
    FormalGroupHom F G →+ (F.idealPointSubgroup I →+ G.idealPointSubgroup I) where
  toFun f := f.toIdealPointHom I
  map_zero' := toIdealPointHom_zero I
  map_add' f g := toIdealPointHom_add f g I

/-- Applying `evalIdealPointAddMonoidHom I` gives `toIdealPointHom I`. -/
@[simp] theorem evalIdealPointAddMonoidHom_apply [G.IsComm] (I : Ideal A) [Fact (IsAdic I)]
    (f : FormalGroupHom F G) :
    evalIdealPointAddMonoidHom I f = f.toIdealPointHom I := rfl

/-- Formal negation of a homomorphism induces negation on `I`-valued points. -/
@[simp]
theorem toIdealPointHom_neg [G.IsComm] (f : FormalGroupHom F G) (I : Ideal A) [Fact (IsAdic I)] :
    (-f).toIdealPointHom I = -f.toIdealPointHom I := _root_.map_neg (evalIdealPointAddMonoidHom I) f

/-- Formal subtraction of homomorphisms induces subtraction on `I`-valued points. -/
@[simp] theorem toIdealPointHom_sub [G.IsComm] (f g : FormalGroupHom F G)
    (I : Ideal A) [Fact (IsAdic I)] :
    (f - g).toIdealPointHom I = f.toIdealPointHom I - g.toIdealPointHom I :=
  _root_.map_sub (evalIdealPointAddMonoidHom I) f g

/-- For commutative `F` and adic `I`, the endomorphism ring action on `F.idealPointSubgroup I`. -/
@[expose] noncomputable def endIdealPointRingHom [F.IsComm] (I : Ideal A) [Fact (IsAdic I)] :
    FormalGroupHom F F →+* Module.End ℤ (F.idealPointSubgroup I) where
  toFun f := (f.toIdealPointHom I).toIntLinearMap
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g f := LinearMap.ext fun x ↦ by simp
  map_zero' := LinearMap.ext fun x ↦ by simp
  map_add' f g := LinearMap.ext fun x ↦ by simp

/-- Evaluating `endIdealPointRingHom I f` at `x` applies `f.toIdealPointHom I x`. -/
@[simp] theorem endIdealPointRingHom_apply [F.IsComm] (I : Ideal A) [Fact (IsAdic I)]
    (f : FormalGroupHom F F) (x : F.idealPointSubgroup I) :
    endIdealPointRingHom I f x = f.toIdealPointHom I x := rfl

end IdealPoint

end TopNilpotent

end PointEval

end PaperLib.FormalGroupHom
