module

public import PaperLib.FieldTheory.FunctionField.Cartier
public import PaperLib.FieldTheory.FunctionField.FrobeniusPullback

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PaperLib.FieldTheory.Separable.SeparatingElement
import TauCeti.FieldTheory.FunctionField.Differential.Independence
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Kaehler.Separable

/-!
# Separating Elements, Kähler–Weil Differentials, Frobenius Pullbacks, and Cartier Exactness

This module establishes the interoperability bridge connecting separating elements,
inverse-Frobenius constant field extensions `F^{(n)} / K^{p^{-n}}`, iterated Frobenius pullbacks
`F_n = K · F^{p^n}`, Kähler differentials `Ω[F⁄K]`, Weil differentials `Ω_F`, and the Cartier
operator `C` over both imperfect and perfect base fields in prime characteristic `p`.

## Main declarations

* `PaperLib.FieldTheory.WeilGapFrobeniusInterop.perfectClosureMap_frobeniusIter_simp`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.perfectClosureMap_frobenius_iterate`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.perfectClosureMap_mem_frobConstantExt`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.frobConstantExtEquiv_perfectClosureMap`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.perfectClosureMap_injective`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.invFrobFieldEquiv_symm_pow_eq_of`:
  interoperability of `perfectClosureMap`, `invFrobField`, and `frobConstantExt`.
* `PaperLib.FieldTheory.WeilGapFrobeniusInterop.transcendental_frobConstantExt_algebraMap`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.isSeparable_frobConstantExt_of_separating`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.isIntegrallyClosedIn_frobConstantExt`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.invFrobField_separatingBasis_dimension`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.invFrobField_weilDifferentialSpace_dimension`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.frobeniusPullback_separating_kaehler_dimension`:
  transport of separating elements, exact constant fields, and one-dimensional differential spaces
  across `invFrobField`, `frobConstantExt`, and `frobeniusPullback`.
* `PaperLib.FieldTheory.WeilGapFrobeniusInterop.kaehlerD_pow_char_eq_zero`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.kaehlerD_eq_zero_of_mem_frobeniusPullback`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.kaehlerMap_frobeniusPullback_eq_zero`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.ker_kaehlerD_eq_frobeniusPullback_one`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.adjoin_frobeniusPullback_eq_top_of_separating`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.frobeniusPullbackSeparatingBasis`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.existsUnique_frobeniusPullback_expansion`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.frobeniusPullback_one_eq_fieldRange_frobenius`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.separatingPBasis_expansion_kaehlerD`:
  vanishing of Kähler differentials on `frobeniusPullback` (including imperfect base fields),
  `p^n`-power bases over `F_n`, and separating `p`-basis differential expansions.
* `PaperLib.FieldTheory.WeilGapFrobeniusInterop.kaehlerToWeil_frobeniusExact_vanishing`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.weilCartier_kaehlerToWeil_D_eq_zero`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.weilCartier_weilDifferentialOfSeparating_eq_zero`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.mem_ker_kaehlerCartier_iff_exists_D`,
  `PaperLib.FieldTheory.WeilGapFrobeniusInterop.mem_ker_weilCartier_iff_exists_kaehlerToWeil_D`:
  vanishing of the Kähler–Weil comparison on `frobeniusPullback` differentials and exactness
  characterization `ker C = dF` on Kähler and Weil differentials.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace PaperLib.FieldTheory.WeilGapFrobeniusInterop

open Module KaehlerDifferential TauCeti _root_.FunctionField
open scoped IntermediateField

/-! ### 1. Interoperability of `perfectClosureMap`, `invFrobField`, and `frobConstantExt` -/

section PerfectClosureInterop

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]

/-- `FunctionField.perfectClosureMap` commutes with `iterateFrobenius`. -/
@[simp]
theorem perfectClosureMap_frobeniusIter_simp (n : ℕ) (c : PerfectClosure K p) :
    FunctionField.perfectClosureMap K F p (iterateFrobenius (PerfectClosure K p) p n c) =
      iterateFrobenius (PerfectClosure F p) p n (FunctionField.perfectClosureMap K F p c) :=
  (FunctionField.perfectClosureMap K F p).map_iterateFrobenius p c n

/-- `FunctionField.perfectClosureMap` commutes with `(frobenius _ p)^[n]`. -/
theorem perfectClosureMap_frobenius_iterate (n : ℕ) (c : PerfectClosure K p) :
    FunctionField.perfectClosureMap K F p ((frobenius (PerfectClosure K p) p)^[n] c) =
      (frobenius (PerfectClosure F p) p)^[n] (FunctionField.perfectClosureMap K F p c) :=
  (FunctionField.perfectClosureMap K F p).map_iterate_frobenius p c n

/-- `FunctionField.perfectClosureMap` maps `invFrobField K p n` into `frobConstantExt K F p n`. -/
theorem perfectClosureMap_mem_frobConstantExt {n : ℕ} {c : PerfectClosure K p}
    (hc : c ∈ FunctionField.invFrobField K p n) :
    FunctionField.perfectClosureMap K F p c ∈ FunctionField.frobConstantExt K F p n := by
  let _ := FunctionField.invFrobFieldAlgebraPerfectClosure K F p n
  rw [FunctionField.frobConstantExt_def]
  exact TauCeti.algebraMap_mem_constantCompositum F
    (FunctionField.invFrobField K p n) (PerfectClosure F p) ⟨c, hc⟩

/-- Under `frobConstantExtEquiv K F p n`, the image of `c ∈ invFrobField K p n` along
`perfectClosureMap` corresponds to the image of `invFrobFieldEquiv K p n c` in
`frobeniusPullback K F p n`. -/
theorem frobConstantExtEquiv_perfectClosureMap (n : ℕ) {c : PerfectClosure K p}
    (hc : c ∈ FunctionField.invFrobField K p n) :
    FunctionField.frobConstantExtEquiv K F p n
        ⟨FunctionField.perfectClosureMap K F p c,
          perfectClosureMap_mem_frobConstantExt K F p hc⟩ =
      algebraMap K (FunctionField.frobeniusPullback K F p n)
        (FunctionField.invFrobFieldEquiv K p n ⟨c, hc⟩) := by
  exact FunctionField.frobConstantExtEquiv_algebraMap_invFrobField K F p n ⟨c, hc⟩

/-- `FunctionField.perfectClosureMap` is injective for any field extension `F / K`. -/
theorem perfectClosureMap_injective :
    Function.Injective (FunctionField.perfectClosureMap K F p) :=
  (FunctionField.perfectClosureMap K F p).injective

/-- Raising `(invFrobFieldEquiv K p n).symm a` to the `p ^ n`-th power inside `PerfectClosure K p`
recovers `PerfectClosure.of K p a`. -/
theorem invFrobFieldEquiv_symm_pow_eq_of (n : ℕ) (a : K) :
    ((FunctionField.invFrobFieldEquiv K p n).symm a : PerfectClosure K p) ^ p ^ n =
      PerfectClosure.of K p a := by
  rw [← FunctionField.of_invFrobFieldEquiv, RingEquiv.apply_symm_apply]

end PerfectClosureInterop

/-! ### 2. Separating bases & differential dimensions on `invFrobField` & `frobeniusPullback` -/

section SeparatingAndDimension

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- If `x : F` is transcendental over `K`, then its image in `frobConstantExt K F p n` remains
transcendental over `invFrobField K p n`. -/
theorem transcendental_frobConstantExt_algebraMap (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]
    (n : ℕ) {x : F} (hx : Transcendental K x) :
    Transcendental (FunctionField.invFrobField K p n)
      (algebraMap F (FunctionField.frobConstantExt K F p n) x) :=
  ((transcendental_algebraMap_iff
    (algebraMap F (FunctionField.frobConstantExt K F p n)).injective).mpr hx).extendScalars
    (FunctionField.invFrobField K p n)

/-- If `F` is separable over `K⟮x⟯`, then `frobConstantExt K F p n` is separable over
`(invFrobField K p n)⟮algebraMap F _ x⟯`. -/
theorem isSeparable_frobConstantExt_of_separating (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]
    (n : ℕ) {x : F} [Algebra.IsSeparable K⟮x⟯ F] :
    Algebra.IsSeparable
      (FunctionField.invFrobField K p n)⟮algebraMap F (FunctionField.frobConstantExt K F p n) x⟯
      (FunctionField.frobConstantExt K F p n) := by
  have hsep := TauCeti.isSeparable_adjoin_image_of_constantCompositum_eq_top (k := K) (S := {x})
    (FunctionField.constantCompositum_frobConstantExt_eq_top K F p n)
  rwa [Set.image_singleton] at hsep

/-- Exactness of the constant field passes from `K / F` to
`invFrobField K p n / frobConstantExt K F p n` via `frobConstantExtEquiv`. -/
theorem isIntegrallyClosedIn_frobConstantExt (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]
    (hex : IsIntegrallyClosedIn K F) (n : ℕ) :
    IsIntegrallyClosedIn (FunctionField.invFrobField K p n)
      (FunctionField.frobConstantExt K F p n) := by
  refine (FunctionField.isIntegrallyClosedIn_frobeniusPullback p hex n).of_ringEquiv
    (FunctionField.invFrobFieldEquiv K p n).symm
    (FunctionField.frobConstantExtEquiv K F p n).symm fun c ↦ ?_
  apply (FunctionField.frobConstantExtEquiv K F p n).injective
  rw [RingEquiv.apply_symm_apply, FunctionField.frobConstantExtEquiv_algebraMap_invFrobField,
    RingEquiv.apply_symm_apply]

/-- When `x : F` is separating for `F / K`, the Kähler differential module
`Ω[frobConstantExt K F p n ⁄ invFrobField K p n]` is one-dimensional over
`frobConstantExt K F p n`. -/
theorem invFrobField_separatingBasis_dimension (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]
    {x : F} (hx : Transcendental K x) [Algebra.IsSeparable K⟮x⟯ F] (n : ℕ) :
    Module.finrank (FunctionField.frobConstantExt K F p n)
      Ω[FunctionField.frobConstantExt K F p n ⁄ FunctionField.invFrobField K p n] = 1 := by
  have hx' := transcendental_frobConstantExt_algebraMap p n hx
  have _ := isSeparable_frobConstantExt_of_separating (K := K) p n (x := x)
  exact TauCeti.finrank_kaehlerDifferential_eq_one_of_separating hx'

/-- When `F / K` is a function field with exact constant field `K`, the Weil differential space
of `frobConstantExt K F p n / invFrobField K p n` is one-dimensional. -/
theorem invFrobField_weilDifferentialSpace_dimension (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]
    (hF : TauCeti.IsFunctionField K F) (hex : IsIntegrallyClosedIn K F) (n : ℕ) :
    let _ := TauCeti.weilDifferentialSpaceModule
      (FunctionField.isFunctionField_frobConstantExt K F p hF n)
    Module.finrank (FunctionField.frobConstantExt K F p n)
      ↥(TauCeti.weilDifferentialSpace (FunctionField.invFrobField K p n)
        (FunctionField.frobConstantExt K F p n)) = 1 :=
  TauCeti.finrank_weilDifferentialSpace (FunctionField.isFunctionField_frobConstantExt K F p hF n)
    (isIntegrallyClosedIn_frobConstantExt p hex n)

/-- If `x : F` is transcendental over `K`, then `x ^ (p ^ n)` inside `frobeniusPullback K F p n`
is transcendental over `K`. -/
theorem transcendental_pow_frobeniusPullback (p : ℕ) [Fact p.Prime] [CharP F p]
    {x : F} (hx : Transcendental K x) (n : ℕ) :
    Transcendental K
      (⟨x ^ p ^ n, FunctionField.pow_mem_frobeniusPullback K F p n x⟩ :
        FunctionField.frobeniusPullback K F p n) := by
  intro halg
  apply hx
  have hpow : IsAlgebraic K (x ^ p ^ n) :=
    halg.algHom (IsScalarTower.toAlgHom K (FunctionField.frobeniusPullback K F p n) F)
  exact (hpow.isIntegral.of_pow (by have := (Fact.out : p.Prime).pos; positivity)).isAlgebraic

/-- If `x : F` is separating for `F / K`, then `x ^ (p ^ n)` is separating for
`frobeniusPullback K F p n / K`, via transport across `frobConstantExtEquiv`. -/
theorem isSeparable_frobeniusPullback_pow_of_separating (p : ℕ) [Fact p.Prime] [CharP F p]
    {x : F} [Algebra.IsSeparable K⟮x⟯ F] (n : ℕ) :
    Algebra.IsSeparable
      K⟮(⟨x ^ p ^ n, FunctionField.pow_mem_frobeniusPullback K F p n x⟩ :
        FunctionField.frobeniusPullback K F p n)⟯
      (FunctionField.frobeniusPullback K F p n) := by
  let _ : CharP K p := (Algebra.charP_iff K F p).mpr inferInstance
  let Kn := FunctionField.invFrobField K p n
  let Fext := FunctionField.frobConstantExt K F p n
  let Fn := FunctionField.frobeniusPullback K F p n
  let σ : Kn ≃+* K := FunctionField.invFrobFieldEquiv K p n
  let τ : Fext ≃+* Fn := FunctionField.frobConstantExtEquiv K F p n
  let x' : Fext := algebraMap F Fext x
  let y : Fn := ⟨x ^ p ^ n, FunctionField.pow_mem_frobeniusPullback K F p n x⟩
  have hτ_x : τ x' = y :=
    Subtype.ext (FunctionField.coe_frobConstantExtEquiv_algebraMap K F p n x)
  have hτ_alg (c : Kn) : τ (algebraMap Kn Fext c) = algebraMap K Fn (σ c) :=
    FunctionField.frobConstantExtEquiv_algebraMap_invFrobField K F p n c
  have hτ_symm_alg (c : K) : τ.symm (algebraMap K Fn c) = algebraMap Kn Fext (σ.symm c) :=
    τ.symm_apply_eq.mpr (by rw [hτ_alg, σ.apply_symm_apply])
  have hfwd : ∀ z ∈ Kn⟮x'⟯, τ z ∈ K⟮y⟯ := by
    let S : Subfield Fext := (K⟮y⟯).toSubfield.comap τ.toRingHom
    have hS : ∀ c : Kn, algebraMap Kn Fext c ∈ S := fun c ↦ by
      change τ (algebraMap Kn Fext c) ∈ K⟮y⟯
      rw [hτ_alg]; exact K⟮y⟯.algebraMap_mem _
    have hle : Kn⟮x'⟯ ≤ S.toIntermediateField hS :=
      IntermediateField.adjoin_simple_le_iff.mpr <| by
        change τ x' ∈ K⟮y⟯; rw [hτ_x]; exact IntermediateField.mem_adjoin_simple_self K y
    exact fun z hz ↦ hle hz
  have hbwd : ∀ w ∈ K⟮y⟯, τ.symm w ∈ Kn⟮x'⟯ := by
    let T : Subfield Fn := (Kn⟮x'⟯).toSubfield.comap τ.symm.toRingHom
    have hT : ∀ c : K, algebraMap K Fn c ∈ T := fun c ↦ by
      change τ.symm (algebraMap K Fn c) ∈ Kn⟮x'⟯
      rw [hτ_symm_alg]; exact Kn⟮x'⟯.algebraMap_mem _
    have hle : K⟮y⟯ ≤ T.toIntermediateField hT :=
      IntermediateField.adjoin_simple_le_iff.mpr <| by
        change τ.symm y ∈ Kn⟮x'⟯
        rw [← hτ_x, τ.symm_apply_apply]
        exact IntermediateField.mem_adjoin_simple_self Kn x'
    exact fun w hw ↦ hle hw
  let eSub : Kn⟮x'⟯ ≃+* K⟮y⟯ :=
    { toFun := fun z ↦ ⟨τ z.1, hfwd z.1 z.2⟩
      invFun := fun w ↦ ⟨τ.symm w.1, hbwd w.1 w.2⟩
      left_inv := fun z ↦ Subtype.ext (τ.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (τ.apply_symm_apply w.1)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (τ.map_mul z₁.1 z₂.1)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (τ.map_add z₁.1 z₂.1) }
  have _ := isSeparable_frobConstantExt_of_separating (K := K) p n (x := x)
  exact Algebra.IsSeparable.of_equiv_equiv eSub τ (RingHom.ext fun _ ↦ rfl)

/-- If `x : F` is separating for `F / K`, then `Ω[frobeniusPullback K F p n ⁄ K]` is
one-dimensional over `frobeniusPullback K F p n`. -/
theorem frobeniusPullback_separating_kaehler_dimension (p : ℕ) [Fact p.Prime] [CharP F p]
    {x : F} (hx : Transcendental K x) [Algebra.IsSeparable K⟮x⟯ F] (n : ℕ) :
    Module.finrank (FunctionField.frobeniusPullback K F p n)
      Ω[FunctionField.frobeniusPullback K F p n ⁄ K] = 1 := by
  have _ := isSeparable_frobeniusPullback_pow_of_separating (K := K) p n (x := x)
  exact TauCeti.finrank_kaehlerDifferential_eq_one_of_separating
    (transcendental_pow_frobeniusPullback p hx n)

end SeparatingAndDimension

/-! ### 3. Vanishing of Kähler differentials on `frobeniusPullback` & `p`-basis expansions -/

section KaehlerFrobeniusAndBasis

/-- In characteristic `p`, `D K F (f ^ p) = 0`. -/
theorem kaehlerD_pow_char_eq_zero {K F : Type*} [CommRing K] [CommRing F] [Algebra K F]
    (p : ℕ) [CharP F p] (f : F) : KaehlerDifferential.D K F (f ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]

/-- In characteristic `p`, `D K F (f ^ p ^ n) = 0` for all `1 ≤ n`. -/
theorem kaehlerD_pow_char_pow_eq_zero {K F : Type*} [CommRing K] [CommRing F] [Algebra K F]
    (p : ℕ) [CharP F p] {n : ℕ} (hn : 1 ≤ n) (f : F) :
    KaehlerDifferential.D K F (f ^ p ^ n) = 0 := by
  have hpow : f ^ p ^ n = (f ^ p ^ (n - 1)) ^ p := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, kaehlerD_pow_char_eq_zero]

/-- For `1 ≤ n`, the universal `K`-derivation `D K F` vanishes on `frobeniusPullback K F p n`
(even when `K` is imperfect). -/
theorem kaehlerD_eq_zero_of_mem_frobeniusPullback {K F : Type*} [Field K] [Field F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {n : ℕ} (hn : 1 ≤ n)
    {y : F} (hy : y ∈ FunctionField.frobeniusPullback K F p n) :
    KaehlerDifferential.D K F y = 0 := by
  let Z : Subfield F :=
    { carrier := {z : F | KaehlerDifferential.D K F z = 0}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun ha hb ↦ by simp_all
      neg_mem' := fun ha ↦ by simp_all
      mul_mem' := fun ha hb ↦ by simp_all [Derivation.leibniz]
      inv_mem' := fun a ha ↦ by simp_all [Derivation.leibniz_inv] }
  let kerD : IntermediateField K F := Z.toIntermediateField fun c ↦ by simp [Z]
  have hle : FunctionField.frobeniusPullback K F p n ≤ kerD := by
    rw [FunctionField.frobeniusPullback_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    change KaehlerDifferential.D K F (z ^ p ^ n) = 0
    exact kaehlerD_pow_char_pow_eq_zero p hn z
  exact hle hy

/-- For `1 ≤ n`, the natural map `Ω[frobeniusPullback K F p n ⁄ K] → Ω[F ⁄ K]` is zero. -/
theorem kaehlerMap_frobeniusPullback_eq_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {n : ℕ} (hn : 1 ≤ n) :
    KaehlerDifferential.map K K (FunctionField.frobeniusPullback K F p n) F = 0 := by
  refine LinearMap.ext_on (KaehlerDifferential.span_range_derivation K _) ?_
  rintro _ ⟨y, rfl⟩
  rw [KaehlerDifferential.map_D, LinearMap.zero_apply]
  exact kaehlerD_eq_zero_of_mem_frobeniusPullback p hn y.2

private theorem adjoin_frobeniusPullback_one_eq_top_aux {K F : Type*} [Field K] [Field F]
    [Algebra K F] (p : ℕ) [Fact p.Prime] [CharP F p] [Algebra.IsGeometricallyReduced K F]
    (hF : TauCeti.IsFunctionField K F) {w : F}
    (hw : w ∉ FunctionField.frobeniusPullback K F p 1) :
    (FunctionField.frobeniusPullback K F p 1)⟮w⟯ = ⊤ := by
  set F1 := FunctionField.frobeniusPullback K F p 1
  have _ : FiniteDimensional F1 F := FunctionField.finiteDimensional_frobeniusPullback p hF 1
  have hdeg : Module.finrank F1 F = p := FunctionField.finrank_frobeniusPullback_one p hF
  have hmul : Module.finrank F1 F1⟮w⟯ * Module.finrank F1⟮w⟯ F = p :=
    (Module.finrank_mul_finrank F1 F1⟮w⟯ F).trans hdeg
  have hne1 : Module.finrank F1 F1⟮w⟯ ≠ 1 := fun h1 ↦ by
    have hbot : F1⟮w⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
    have hw_bot : w ∈ (⊥ : IntermediateField F1 F) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self F1 w
    obtain ⟨u, hu⟩ := IntermediateField.mem_bot.mp hw_bot
    exact hw (hu ▸ u.2)
  have hdvd : Module.finrank F1 F1⟮w⟯ ∣ p := ⟨Module.finrank F1⟮w⟯ F, hmul.symm⟩
  rw [((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd).resolve_left hne1] at hmul
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp
    (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (hmul.trans (mul_one p).symm))

/-- Over any geometrically reduced function field `F / K` (even when `K` is imperfect), the kernel
of `D K F` is precisely the first Frobenius pullback `F_1 = K · F^p`. -/
theorem ker_kaehlerD_eq_frobeniusPullback_one {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra.IsGeometricallyReduced K F] (hF : TauCeti.IsFunctionField K F)
    (p : ℕ) [Fact p.Prime] [CharP F p] (y : F) :
    KaehlerDifferential.D K F y = 0 ↔ y ∈ FunctionField.frobeniusPullback K F p 1 := by
  refine ⟨fun hDy ↦ ?_, fun hy ↦ kaehlerD_eq_zero_of_mem_frobeniusPullback p le_rfl hy⟩
  by_contra hy_not
  set F1 := FunctionField.frobeniusPullback K F p 1
  have htop : F1⟮y⟯ = ⊤ := adjoin_frobeniusPullback_one_eq_top_aux p hF hy_not
  have hD_all : ∀ z : F, KaehlerDifferential.D K F z = 0 := fun z ↦ by
    have hz : z ∈ F1⟮y⟯ := htop.symm ▸ IntermediateField.mem_top
    induction hz using IntermediateField.adjoin_induction with
    | mem w hw =>
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact hDy
    | algebraMap a => exact kaehlerD_eq_zero_of_mem_frobeniusPullback p le_rfl a.2
    | add a b _ _ ha hb => simp [map_add, ha, hb]
    | mul a b _ _ ha hb => simp [Derivation.leibniz, ha, hb]
    | inv a _ ha => simp [Derivation.leibniz_inv, ha]
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
  let _ := hsep
  exact TauCeti.D_ne_zero_of_separating hx (hD_all x)

/-- Adjoining any separating element `x : F` to `frobeniusPullback K F p n` recovers `F` for
every `n : ℕ`. -/
theorem adjoin_frobeniusPullback_eq_top_of_separating {K F : Type*} [Field K] [Field F]
    [Algebra K F] (p : ℕ) [ExpChar F p] {x : F} [Algebra.IsSeparable K⟮x⟯ F] (n : ℕ) :
    (FunctionField.frobeniusPullback K F p n)⟮x⟯ = ⊤ := by
  set Fn := FunctionField.frobeniusPullback K F p n
  have hK_le : K⟮x⟯ ≤ (Fn⟮x⟯).restrictScalars K :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self Fn x)
  let _ : Algebra K⟮x⟯ Fn⟮x⟯ := (IntermediateField.inclusion hK_le).toAlgebra
  have _ : IsScalarTower K⟮x⟯ Fn⟮x⟯ F := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsSeparable Fn⟮x⟯ F :=
    Algebra.isSeparable_tower_top_of_isSeparable K⟮x⟯ Fn⟮x⟯ F
  have _ : IsPurelyInseparable Fn⟮x⟯ F := IsPurelyInseparable.tower_top Fn Fn⟮x⟯ F
  apply IntermediateField.finrank_eq_one_iff_eq_top.mp
  have hbij := IsPurelyInseparable.bijective_algebraMap_of_isSeparable Fn⟮x⟯ F
  exact ((AlgEquiv.ofBijective (Algebra.ofId Fn⟮x⟯ F) hbij).toLinearEquiv.finrank_eq).symm.trans
    (Module.finrank_self Fn⟮x⟯)

/-- If `x : F` is separating for `F / K`, then `[F : frobeniusPullback K F p n] = p ^ n` for all
`n : ℕ`. -/
theorem finrank_frobeniusPullback_of_separating {K F : Type*} [Field K] [Field F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {x : F} (hx : Transcendental K x)
    [Algebra.IsSeparable K⟮x⟯ F] (n : ℕ) :
    Module.finrank (FunctionField.frobeniusPullback K F p n) F = p ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, FunctionField.frobeniusPullback_zero]
    exact IntermediateField.finrank_eq_one_iff_eq_top.mpr rfl
  | succ n ih =>
    let Fn := FunctionField.frobeniusPullback K F p n
    let xn : Fn := ⟨x ^ p ^ n, FunctionField.pow_mem_frobeniusPullback K F p n x⟩
    have hxn_tr : Transcendental K xn := transcendental_pow_frobeniusPullback p hx n
    have _ := isSeparable_frobeniusPullback_pow_of_separating (K := K) p n (x := x)
    let F1 := FunctionField.frobeniusPullback K Fn p 1
    have hxn_not : xn ∉ F1 := fun hmem ↦
      TauCeti.D_ne_zero_of_separating hxn_tr
        (kaehlerD_eq_zero_of_mem_frobeniusPullback p le_rfl hmem)
    have htop : F1⟮xn⟯ = ⊤ := adjoin_frobeniusPullback_eq_top_of_separating p 1
    have hxp : xn ^ p ∈ F1 := by
      simpa only [pow_one] using FunctionField.pow_mem_frobeniusPullback K Fn p 1 xn
    let a : F1 := ⟨xn ^ p, hxp⟩
    have ha_not_pow : ∀ c : F1, c ^ p ≠ a := fun c hc ↦ by
      have hpow : (c : Fn) ^ p = xn ^ p := congrArg Subtype.val hc
      have hsub : ((c : Fn) - xn) ^ p = 0 := by rw [sub_pow_char, hpow, sub_self]
      have hcx : (c : Fn) = xn := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      exact hxn_not (hcx ▸ c.2)
    have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C a) :=
      irreducible_X_pow_sub_C_of_prime Fact.out ha_not_pow
    have hmonic : (Polynomial.X ^ p - Polynomial.C a).Monic :=
      Polynomial.monic_X_pow_sub_C a (Fact.out : p.Prime).ne_zero
    have haeval : Polynomial.aeval xn (Polynomial.X ^ p - Polynomial.C a) = 0 := by simp [a]
    have hmin : minpoly F1 xn = Polynomial.X ^ p - Polynomial.C a :=
      (minpoly.eq_of_irreducible_of_monic hirr haeval hmonic).symm
    have hxn_int : IsIntegral F1 xn := ⟨Polynomial.X ^ p - Polynomial.C a, hmonic, haeval⟩
    have hstep : Module.finrank F1 Fn = p := by
      rw [← IntermediateField.finrank_top' (F := F1) (E := Fn), ← htop,
        IntermediateField.adjoin.finrank hxn_int, hmin, Polynomial.natDegree_X_pow_sub_C]
    have hle : FunctionField.frobeniusPullback K F p (n + 1) ≤ Fn :=
      FunctionField.frobeniusPullback_antitone K F p (Nat.le_succ n)
    have hrel : IntermediateField.relfinrank (FunctionField.frobeniusPullback K F p (n + 1)) Fn =
        p := by
      rw [← FunctionField.map_val_frobeniusPullback p n 1]
      have htopFn : Fn = (⊤ : IntermediateField K Fn).map Fn.val := by
        rw [← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
      conv_lhs => rhs; rw [htopFn]
      rw [IntermediateField.relfinrank_map_map, IntermediateField.relfinrank_top_right]
      exact hstep
    rw [← IntermediateField.relfinrank_mul_finrank_top hle, hrel, ih, pow_succ']

/-- The power basis `1, x, …, x^{p^n - 1}` of `F` over `frobeniusPullback K F p n` attached to a
separating element `x`. -/
noncomputable def frobeniusPullbackSeparatingBasis {K F : Type*} [Field K] [Field F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {x : F} (hx : Transcendental K x)
    [Algebra.IsSeparable K⟮x⟯ F] (n : ℕ) :
    Basis (Fin (p ^ n)) (FunctionField.frobeniusPullback K F p n) F :=
  have hdeg : Module.finrank (FunctionField.frobeniusPullback K F p n) F = p ^ n :=
    finrank_frobeniusPullback_of_separating p hx n
  let _ := Module.finite_of_finrank_pos (hdeg.symm ▸ pow_pos (Fact.out : p.Prime).pos n)
  let pb := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral x)
    (adjoin_frobeniusPullback_eq_top_of_separating p n)
  pb.basis.reindex (finCongr (pb.finrank.symm.trans hdeg))

/-- Evaluation of `frobeniusPullbackSeparatingBasis` at `s : Fin (p ^ n)` is `x ^ (s : ℕ)`. -/
@[simp, grind =]
theorem frobeniusPullbackSeparatingBasis_apply {K F : Type*} [Field K] [Field F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {x : F} (hx : Transcendental K x)
    [Algebra.IsSeparable K⟮x⟯ F] (n : ℕ) (s : Fin (p ^ n)) :
    frobeniusPullbackSeparatingBasis p hx n s = x ^ (s : ℕ) := by
  simp [frobeniusPullbackSeparatingBasis]

/-- Every element `z : F` has a unique expansion `z = ∑ s : Fin (p ^ n), (c s : F) * x ^ s` with
coefficients `c s ∈ frobeniusPullback K F p n`. -/
theorem existsUnique_frobeniusPullback_expansion {K F : Type*} [Field K] [Field F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {x : F} (hx : Transcendental K x)
    [Algebra.IsSeparable K⟮x⟯ F] (n : ℕ) (z : F) :
    ∃! c : Fin (p ^ n) → FunctionField.frobeniusPullback K F p n,
      z = ∑ s : Fin (p ^ n), (c s : F) * x ^ (s : ℕ) := by
  let b := frobeniusPullbackSeparatingBasis p hx n
  refine ⟨fun s ↦ b.repr z s, ?_, fun c hc ↦ ?_⟩
  · dsimp only
    conv_lhs => rw [← b.sum_repr z]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [frobeniusPullbackSeparatingBasis_apply, Algebra.smul_def,
        IntermediateField.algebraMap_apply]
  · dsimp only at hc
    funext s
    have hsum : ∑ i : Fin (p ^ n), c i • b i = z := by
      rw [hc]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [frobeniusPullbackSeparatingBasis_apply, Algebra.smul_def,
          IntermediateField.algebraMap_apply]
    have hrepr := congrArg (fun v ↦ b.repr v s) hsum
    rw [Basis.repr_sum_self] at hrepr
    exact hrepr

/-- Over a perfect base field `k` of characteristic `p`, the first Frobenius pullback
`frobeniusPullback k F p 1` has underlying subfield equal to `(frobenius F p).fieldRange`. -/
theorem frobeniusPullback_one_eq_fieldRange_frobenius {k F : Type*} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP F p] :
    (FunctionField.frobeniusPullback k F p 1).toSubfield = (frobenius F p).fieldRange := by
  apply le_antisymm
  · have hk : ∀ c : k, algebraMap k F c ∈ (frobenius F p).fieldRange := fun c ↦ by
      obtain ⟨d, hd⟩ := surjective_frobenius k p c
      exact ⟨algebraMap k F d, by rw [← RingHom.map_frobenius, hd]⟩
    change FunctionField.frobeniusPullback k F p 1 ≤
      (frobenius F p).fieldRange.toIntermediateField hk
    rw [FunctionField.frobeniusPullback_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    exact ⟨z, by simp [frobenius_def]⟩
  · rintro _ ⟨z, rfl⟩
    change z ^ p ∈ FunctionField.frobeniusPullback k F p 1
    simpa only [pow_one] using FunctionField.pow_mem_frobeniusPullback k F p 1 z

/-- Membership characterization of `frobeniusPullback k F p 1` over a perfect field `k`. -/
theorem mem_frobeniusPullback_one_iff_mem_fieldRange_frobenius {k F : Type*} [Field k]
    [PerfectField k] [Field F] [Algebra k F] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP F p]
    (y : F) :
    y ∈ FunctionField.frobeniusPullback k F p 1 ↔ y ∈ (frobenius F p).fieldRange :=
  SetLike.ext_iff.mp (frobeniusPullback_one_eq_fieldRange_frobenius p) y

/-- Explicit formula for `D k F z` in terms of the separating `p`-basis expansion of `z`:
`D k F z = (∑ s : Fin p, (φ_s)^p * s * x^(s-1)) • D k F x`. -/
theorem separatingPBasis_expansion_kaehlerD {k F : Type*} [Field k] [PerfectField k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} [Algebra.IsSeparable k⟮x⟯ F] (z : F) :
    KaehlerDifferential.D k F z =
      (∑ s : Fin p, (PaperLib.FunctionField.separatingPBasisCoeff hF p (x := x) z s) ^ p *
        ((s : ℕ) : F) * x ^ ((s : ℕ) - 1)) • KaehlerDifferential.D k F x := by
  let _ : CharP F p := charP_of_injective_algebraMap' k p
  conv_lhs => rw [← PaperLib.FunctionField.sum_separatingPBasisCoeff_pow_mul_eq hF p (x := x) z]
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Derivation.leibniz, kaehlerD_pow_char_eq_zero p, smul_zero, add_zero,
    Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul, mul_assoc]

end KaehlerFrobeniusAndBasis

/-! ### 4. Kähler–Weil Frobenius vanishing & Cartier exact-differential characterization -/

section KaehlerWeilCartierBridge

/-- Over an arbitrary base field `K` of prime characteristic `p`, the Kähler–Weil comparison
annihilates `D K F y` whenever `y ∈ frobeniusPullback K F p n` with `1 ≤ n`. -/
theorem kaehlerToWeil_frobeniusExact_vanishing {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hF : TauCeti.IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (p : ℕ) [Fact p.Prime] [CharP F p] {x : F} (hx : Transcendental K x)
    [Algebra.IsSeparable K⟮x⟯ F] {n : ℕ} (hn : 1 ≤ n)
    {y : F} (hy : y ∈ FunctionField.frobeniusPullback K F p n) :
    TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
      (KaehlerDifferential.D K F y) = 0 := by
  let _ := TauCeti.weilDifferentialSpaceModule hF
  rw [kaehlerD_eq_zero_of_mem_frobeniusPullback p hn hy, map_zero]

/-- Corollary of `kaehlerToWeil_frobeniusExact_vanishing`: the Kähler–Weil comparison annihilates
`D K F (f ^ p)` for every `f : F`. -/
theorem kaehlerToWeil_frobeniusExact_vanishing_pow_char {K F : Type*} [Field K] [Field F]
    [Algebra K F] (hF : TauCeti.IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (p : ℕ) [CharP F p] {x : F} (hx : Transcendental K x) [Algebra.IsSeparable K⟮x⟯ F]
    (f : F) :
    TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
      (KaehlerDifferential.D K F (f ^ p)) = 0 := by
  let _ := TauCeti.weilDifferentialSpaceModule hF
  rw [kaehlerD_pow_char_eq_zero, map_zero]

/-- Over a perfect base field `k` of characteristic `p`, `weilCartier p` annihilates the image
of every exact Kähler differential `D k F z` under the Kähler–Weil comparison. -/
theorem weilCartier_kaehlerToWeil_D_eq_zero {k F : Type*} [Field k] [PerfectField k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (z : F) :
    PaperLib.FunctionField.weilCartier p
      (TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
        (KaehlerDifferential.D k F z)) = 0 := by
  rw [← PaperLib.FunctionField.kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier,
    PaperLib.FunctionField.kaehlerCartier_D_eq_zero, map_zero]

/-- Over a perfect base field `k` of characteristic `p`, `weilCartier p` annihilates the
separating Weil differential `weilDifferentialOfSeparating` and every basis vector of
`weilDifferentialBasisOfSeparating`. -/
theorem weilCartier_weilDifferentialOfSeparating_eq_zero {k F : Type*} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] :
    PaperLib.FunctionField.weilCartier p (TauCeti.weilDifferentialOfSeparating hF hx) = 0 ∧
      ∀ i : Unit,
        PaperLib.FunctionField.weilCartier p
          (TauCeti.weilDifferentialBasisOfSeparating hF hex hx i) = 0 := by
  let _ := TauCeti.weilDifferentialSpaceModule hF
  have h0 :
      PaperLib.FunctionField.weilCartier p (TauCeti.weilDifferentialOfSeparating hF hx) = 0 := by
    rw [← TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self hF hex hx]
    exact weilCartier_kaehlerToWeil_D_eq_zero hF hex p hx x
  refine ⟨h0, fun i ↦ ?_⟩
  rw [TauCeti.weilDifferentialBasisOfSeparating_apply]
  exact h0

/-- **Cartier exactness on Kähler differentials**: `kaehlerCartier hF hex p ω = 0` if and only if
`ω = D k F z` for some `z : F`. -/
theorem mem_ker_kaehlerCartier_iff_exists_D {k F : Type*} [Field k] [PerfectField k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] (ω : Ω[F⁄k]) :
    PaperLib.FunctionField.kaehlerCartier hF hex p ω = 0 ↔
      ∃ z : F, ω = KaehlerDifferential.D k F z := by
  refine ⟨fun hker ↦ ?_,
    fun ⟨z, hz⟩ ↦ hz ▸ PaperLib.FunctionField.kaehlerCartier_D_eq_zero hF hex p z⟩
  let _ : CharP F p := charP_of_injective_algebraMap' k p
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hsep
  let φ : F := (TauCeti.kaehlerBasisOfSeparating hx).coord () ω
  have hω : φ • KaehlerDifferential.D k F x = ω := by
    have h := (TauCeti.kaehlerBasisOfSeparating hx).sum_repr ω
    rwa [Fintype.sum_unique, TauCeti.kaehlerBasisOfSeparating_apply] at h
  rw [← hω, PaperLib.FunctionField.kaehlerCartier_smul_D_ofSeparating hF hex p hx φ] at hker
  have hsmax : PaperLib.FunctionField.separatingPBasisCoeff hF p (x := x) φ
      ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ = 0 :=
    (smul_eq_zero.mp hker).resolve_right (TauCeti.D_ne_zero_of_separating hx)
  let term : Fin p → F := fun s ↦
    if (s : ℕ) = p - 1 then 0
    else (PaperLib.FunctionField.separatingPBasisCoeff hF p (x := x) φ s) ^ p *
      (((s : ℕ) + 1 : ℕ) : F)⁻¹ * x ^ ((s : ℕ) + 1)
  refine ⟨∑ s : Fin p, term s, ?_⟩
  have hterm (s : Fin p) : KaehlerDifferential.D k F (term s) =
      ((PaperLib.FunctionField.separatingPBasisCoeff hF p (x := x) φ s) ^ p * x ^ (s : ℕ)) •
        KaehlerDifferential.D k F x := by
    by_cases hs : (s : ℕ) = p - 1
    · have hs_eq : s = ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ := Fin.ext hs
      simp only [term, hs, ↓reduceIte, map_zero]
      rw [hs_eq, hsmax, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul, zero_smul]
    · simp only [term, hs, ↓reduceIte]
      have hne0 : (((s : ℕ) + 1 : ℕ) : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F p]
        have hlt : (s : ℕ) + 1 < p := by
          have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
          have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp1
          have hlt' : (s : ℕ) < p - 1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt s.isLt) hs
          linarith
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos (s : ℕ)) hlt
      have hDpow : KaehlerDifferential.D k F
          ((PaperLib.FunctionField.separatingPBasisCoeff hF p (x := x) φ s) ^ p) = 0 :=
        kaehlerD_pow_char_eq_zero p _
      have hDinv : KaehlerDifferential.D k F (((s : ℕ) + 1 : ℕ) : F)⁻¹ = 0 := by
        rw [← map_natCast (algebraMap k F) ((s : ℕ) + 1),
          ← map_inv₀ (algebraMap k F) (((s : ℕ) + 1 : ℕ) : k), Derivation.map_algebraMap]
      rw [mul_assoc, (KaehlerDifferential.D k F).leibniz, hDpow, smul_zero, add_zero,
        (KaehlerDifferential.D k F).leibniz, hDinv, smul_zero, add_zero, Derivation.leibniz_pow,
        Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul, smul_smul]
      exact congrArg (· • KaehlerDifferential.D k F x) (by field_simp [hne0])
  rw [map_sum, Finset.sum_congr rfl fun s _ ↦ hterm s, ← Finset.sum_smul,
    PaperLib.FunctionField.sum_separatingPBasisCoeff_pow_mul_eq, hω]

/-- **Cartier exactness on Weil differentials**: `weilCartier p η = 0` if and only if `η` is
the Kähler–Weil comparison image of an exact differential `D k F z`. -/
theorem mem_ker_weilCartier_iff_exists_kaehlerToWeil_D {k F : Type*} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (η : ↥(TauCeti.weilDifferentialSpace k F)) :
    PaperLib.FunctionField.weilCartier p η = 0 ↔
      ∃ z : F,
        η = TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
          (KaehlerDifferential.D k F z) := by
  let _ := TauCeti.weilDifferentialSpaceModule hF
  let e := TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
  have he : PaperLib.FunctionField.weilCartier p η = 0 ↔
      PaperLib.FunctionField.kaehlerCartier hF hex p (e.symm η) = 0 := by
    have hcomm :=
      PaperLib.FunctionField.kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier
        hF hex p hx (e.symm η)
    rw [LinearEquiv.apply_symm_apply] at hcomm
    rw [← hcomm, map_eq_zero_iff e e.injective]
  rw [he, mem_ker_kaehlerCartier_iff_exists_D hF hex p]
  refine exists_congr fun z ↦ ⟨fun hz ↦ ?_, fun hη ↦ ?_⟩
  · rw [← hz]; exact (LinearEquiv.apply_symm_apply e η).symm
  · rw [hη, LinearEquiv.symm_apply_apply]

/-- Independence of `kaehlerToWeil_frobeniusExact_vanishing` from the choice of separating
element: if `x` and `y` are both separating for `F / K`, the two Kähler–Weil comparisons agree
and both annihilate `D K F w` for `w ∈ frobeniusPullback K F p n` (`1 ≤ n`). -/
theorem kaehlerToWeil_frobeniusExact_vanishing_independent {K F : Type*} [Field K] [Field F]
    [Algebra K F] (hF : TauCeti.IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (p : ℕ) [Fact p.Prime] [CharP F p]
    {x y : F} (hx : Transcendental K x) [Algebra.IsSeparable K⟮x⟯ F]
    (hy : Transcendental K y) [Algebra.IsSeparable K⟮y⟯ F]
    {n : ℕ} (hn : 1 ≤ n) {w : F} (hw : w ∈ FunctionField.frobeniusPullback K F p n) :
    TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
      (KaehlerDifferential.D K F w) =
      TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hy
        (KaehlerDifferential.D K F w) ∧
    TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hy
      (KaehlerDifferential.D K F w) = 0 := by
  refine ⟨?_, kaehlerToWeil_frobeniusExact_vanishing hF hex p hy hn hw⟩
  rw [TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating_eq hF hex hx hy]

/-- Over a perfect base field `k`, vanishing of `D k F y`, membership in
`frobeniusPullback k F p 1`, and membership in `(frobenius F p).fieldRange` are equivalent. -/
theorem ker_kaehlerD_iff_mem_fieldRange_frobenius_of_perfectField {k F : Type*} [Field k]
    [PerfectField k] [Field F] [Algebra k F] (hF : TauCeti.IsFunctionField k F)
    (p : ℕ) [Fact p.Prime] [CharP F p] (y : F) :
    KaehlerDifferential.D k F y = 0 ↔
      y ∈ FunctionField.frobeniusPullback k F p 1 ∧ y ∈ (frobenius F p).fieldRange := by
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hsep
  have _ : Algebra.IsGeometricallyReduced k F :=
    (Algebra.isSeparatingElement_iff.mpr ⟨hx, hsep⟩).isGeometricallyReduced
  have h1 : KaehlerDifferential.D k F y = 0 ↔ y ∈ (frobenius F p).fieldRange :=
    hF.D_eq_zero_iff_mem_fieldRange_frobenius p y
  have h2 : KaehlerDifferential.D k F y = 0 ↔ y ∈ FunctionField.frobeniusPullback k F p 1 :=
    ker_kaehlerD_eq_frobeniusPullback_one hF p y
  exact ⟨fun h ↦ ⟨h2.mp h, h1.mp h⟩, fun h ↦ h2.mpr h.1⟩

/-- Submodule equality `ker (kaehlerCartier hF hex p) = dF` inside `Ω[F⁄k]`. -/
theorem ker_kaehlerCartier_eq_range_D {k F : Type*} [Field k] [PerfectField k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    LinearMap.ker (PaperLib.FunctionField.kaehlerCartier hF hex p) =
      LinearMap.range (KaehlerDifferential.D k F).toLinearMap := by
  ext ω
  rw [LinearMap.mem_ker, mem_ker_kaehlerCartier_iff_exists_D hF hex p, LinearMap.mem_range]
  exact exists_congr fun _ ↦ eq_comm

end KaehlerWeilCartierBridge

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- `RatFunc k` is separable algebraic over `k⟮RatFunc.X⟯` for every base field `k`. -/
theorem ratFunc_isSeparable_adjoin_X (k : Type*) [Field k] :
    Algebra.IsSeparable k⟮(RatFunc.X : RatFunc k)⟯ (RatFunc k) :=
  (RatFunc.isSeparatingElement_X k).isSeparable_adjoin

/-- On `RatFunc k`, adjoining `RatFunc.X` to `frobeniusPullback k (RatFunc k) p n` still gives
`⊤`. -/
theorem frobeniusPullback_ratFunc_adjoin_X_eq_top (k : Type*) [Field k] (p : ℕ) [ExpChar k p]
    (n : ℕ) :
    have _ : ExpChar (RatFunc k) p := expChar_of_injective_algebraMap (algebraMap k _).injective p
    (FunctionField.frobeniusPullback k (RatFunc k) p n)⟮(RatFunc.X : RatFunc k)⟯ = ⊤ :=
  IntermediateField.adjoin_eq_top_of_adjoin_eq_top k (RatFunc.adjoin_X (K := k))

/-- Concrete `[Nontrivial]` witness over `k = ZMod 2` and `F = RatFunc (ZMod 2)`:
`kaehlerToWeil_frobeniusExact_vanishing` kills `D (ZMod 2) F (X ^ 2)`, `kaehlerCartier` kills
`D (ZMod 2) F X`, `kaehlerCartier (X • D (ZMod 2) F X) = D (ZMod 2) F X ≠ 0`, and
`finrank Ω[frobConstantExt k F 2 1 ⁄ invFrobField k 2 1] = 1`. -/
private theorem ratFunc_zmod_frobenius_cartier_witness :
    let k := ZMod 2
    let F := RatFunc k
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : CharP F 2 := charP_of_injective_algebraMap (algebraMap k F).injective 2
    let hF := TauCeti.IsFunctionField.ratFunc k
    let hex := TauCeti.isIntegrallyClosedIn_ratFunc (k := k)
    let hx := RatFunc.transcendental_X (K := k)
    have : Algebra.IsSeparable k⟮(RatFunc.X : F)⟯ F := ratFunc_isSeparable_adjoin_X k
    Nontrivial F ∧
      TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
        (KaehlerDifferential.D k F ((RatFunc.X : F) ^ 2)) = 0 ∧
      PaperLib.FunctionField.kaehlerCartier hF hex 2
        (KaehlerDifferential.D k F (RatFunc.X : F)) = 0 ∧
      PaperLib.FunctionField.kaehlerCartier hF hex 2
        ((RatFunc.X : F) • KaehlerDifferential.D k F (RatFunc.X : F)) =
          KaehlerDifferential.D k F (RatFunc.X : F) ∧
      KaehlerDifferential.D k F (RatFunc.X : F) ≠ 0 ∧
      Module.finrank (FunctionField.frobConstantExt k F 2 1)
        Ω[FunctionField.frobConstantExt k F 2 1 ⁄ FunctionField.invFrobField k 2 1] = 1 := by
  intro k F _ _ hF hex hx _
  refine ⟨inferInstance, ?_, ?_, ?_, RatFunc.D_X_ne_zero k, ?_⟩
  · exact kaehlerToWeil_frobeniusExact_vanishing hF hex 2 hx le_rfl
      (by simpa only [pow_one] using FunctionField.pow_mem_frobeniusPullback k F 2 1 RatFunc.X)
  · exact PaperLib.FunctionField.kaehlerCartier_D_eq_zero hF hex 2 RatFunc.X
  · rw [PaperLib.FunctionField.kaehlerCartier_smul_D_ofSeparating hF hex 2 hx RatFunc.X]
    have hcoeff : PaperLib.FunctionField.separatingPBasisCoeff hF 2
        (x := (RatFunc.X : F)) (RatFunc.X : F) ⟨2 - 1, by decide⟩ = 1 := by
      have hidx : (⟨2 - 1, by decide⟩ : Fin 2) = ⟨1, by norm_num⟩ := Fin.ext (by norm_num)
      rw [hidx]
      simpa only [pow_one, ↓reduceIte] using
        PaperLib.FunctionField.separatingPBasisCoeff_pow_x hF 2 (x := (RatFunc.X : F))
          ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
    rw [hcoeff, one_smul]
  · exact invFrobField_separatingBasis_dimension 2 hx 1

/-- Concrete `[Nontrivial]` witness over the imperfect field `K = RatFunc (ZMod 2)` and
`F = RatFunc K`: `K` is not perfect, `D K F (X ^ 2) = 0`, its Kähler–Weil image vanishes,
`[F : frobeniusPullback K F 2 1] = 2`, and
`finrank Ω[frobConstantExt K F 2 1 ⁄ invFrobField K 2 1] = 1`. -/
private theorem imperfect_ratFunc_frobeniusPullback_witness :
    let K := RatFunc (ZMod 2)
    let F := RatFunc K
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
    have : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
    let hF := TauCeti.IsFunctionField.ratFunc K
    let hex := TauCeti.isIntegrallyClosedIn_ratFunc (k := K)
    let hx := RatFunc.transcendental_X (K := K)
    have : Algebra.IsSeparable K⟮(RatFunc.X : F)⟯ F := ratFunc_isSeparable_adjoin_X K
    Nontrivial K ∧
      Nontrivial F ∧
      ¬ PerfectField K ∧
      KaehlerDifferential.D K F ((RatFunc.X : F) ^ 2) = 0 ∧
      TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
        (KaehlerDifferential.D K F ((RatFunc.X : F) ^ 2)) = 0 ∧
      Module.finrank (FunctionField.frobeniusPullback K F 2 1) F = 2 ∧
      Module.finrank (FunctionField.frobConstantExt K F 2 1)
        Ω[FunctionField.frobConstantExt K F 2 1 ⁄ FunctionField.invFrobField K 2 1] = 1 := by
  intro K F _ _ _ hF hex hx _
  refine ⟨inferInstance, inferInstance, ?_, kaehlerD_pow_char_eq_zero 2 RatFunc.X, ?_, ?_, ?_⟩
  · intro hperf
    obtain ⟨y, hy⟩ := surjective_frobenius K 2 (RatFunc.X : K)
    have hD : KaehlerDifferential.D (ZMod 2) K (RatFunc.X : K) = 0 := by
      rw [← hy, frobenius_def, kaehlerD_pow_char_eq_zero 2 y]
    exact RatFunc.D_X_ne_zero (ZMod 2) hD
  · exact kaehlerToWeil_frobeniusExact_vanishing_pow_char hF hex 2 hx RatFunc.X
  · simpa only [pow_one] using finrank_frobeniusPullback_of_separating 2 hx 1
  · exact invFrobField_separatingBasis_dimension 2 hx 1

end Witnesses

end PaperLib.FieldTheory.WeilGapFrobeniusInterop

end
