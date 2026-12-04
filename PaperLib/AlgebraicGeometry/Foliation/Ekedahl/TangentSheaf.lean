module

public import PaperLib.AlgebraicGeometry.Foliation.RankJacobson
public import PaperLib.AlgebraicGeometry.Foliation.SchemeCocycle
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Basic

import PaperLib.AlgebraicGeometry.Differential.JacobiZariski

/-!
# Scheme Tangent Subsheaves, `p`-Closed Foliations, and Generic-Fiber Saturation

Let `f : X ⟶ S` be a morphism of schemes, and in the geometric case `S = Spec (.of k)` let `X` be
an integral `k`-scheme or normal `k`-variety over a field `k`. This module develops the
sheaf-level foundation for Ekedahl's theory of foliations and `p`-closed foliations on schemes:

1. **Local module structure, open restriction, `p`-th power, and affine/generic charts on
   `Scheme.Hom.TangentDerivation`**:
   - Global sections `Γ(X, ⊤)` act `Γ(X, ⊤)`-linearly on `f.TangentDerivation`, so
     `(U.ι ≫ f).TangentDerivation` is naturally a `Γ(X, U)`-module via
     `U.topSectionIso : Γ(X, U) ≅ Γ(U, ⊤)`.
   - Open restriction `restrictLE` along `V ≤ U` preserves module operations, Lie brackets
     `⁅∂₁, ∂₂⁆`, and characteristic-`p` `p`-th powers `powChar p`, and satisfies sheaf locality on
     open covers.
   - Over an affine open `U` mapping into an affine open `V` of `S`,
     `(U.ι ≫ f).TangentDerivation` identifies `Γ(X, U)`-linearly with
     `Derivation Γ(S, V) Γ(X, U) Γ(X, U)` (`affineAppLEEquiv`), specializing over `S = Spec (.of k)`
     to `affineEquiv`; on an integral `k`-scheme, nonempty open tangent derivations extend uniquely
     and injectively to `Derivation k X.functionField X.functionField` (`toFunctionField`).

## Main declarations

* `AlgebraicGeometry.Scheme.Opens.topSectionIso`: canonical ring isomorphism `Γ(X, U) ≅ Γ(U, ⊤)`.
* `AlgebraicGeometry.Scheme.Hom.Derivation.restrictLE`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.powChar`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.affineAppLEEquiv`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.affineEquiv`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.toFunctionField`: local restriction, `p`-power, affine
  chart equivalences, and generic-point extension of tangent derivations.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry

namespace Scheme.Opens

variable {X : Scheme.{u}}

/-- Canonical ring isomorphism `Γ(X, U) ≅ Γ(U, ⊤)` for an open subscheme `U : X.Opens`. -/
noncomputable def topSectionIso (U : X.Opens) : Γ(X, U) ≅ Γ(U, ⊤) :=
  U.sectionIso le_rfl ≪≫ U.toScheme.presheaf.mapIso (eqToIso (by simp : U.ι ⁻¹ᵁ U = ⊤)).symm.op

/-- Compatibility of `U.topSectionIso` (`Γ(X, U) ≅ Γ(U, ⊤)`) with `U.sectionIso hW` on `W ≤ U`. -/
theorem map_topSectionIso_hom (U : X.Opens) {W : X.Opens} (hW : W ≤ U) (r : Γ(X, U)) :
    U.toScheme.presheaf.map (U.ι ⁻¹ᵁ W).leTop.op (U.topSectionIso.hom r) =
      (U.sectionIso hW).hom (X.presheaf.map (homOfLE hW).op r) := by
  dsimp only [topSectionIso]
  rw [Iso.trans_hom, CommRingCat.comp_apply, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom,
    eqToIso.inv, ← CommRingCat.comp_apply, ← U.toScheme.presheaf.map_comp, ← op_comp]
  have hhom : (U.ι ⁻¹ᵁ W).leTop ≫ eqToHom (by simp : U.ι ⁻¹ᵁ U = ⊤).symm =
      homOfLE (U.ι.preimage_mono hW) := Subsingleton.elim _ _
  rw [hhom, sectionIso_hom, sectionIso_hom]
  exact (ConcreteCategory.congr_hom (U.ι.naturality (homOfLE hW).op) r).symm

end Scheme.Opens

namespace Scheme.Hom.Derivation

section LocalModuleAndRestrict

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- Global-section scalar multiplication on relative tangent derivations. -/
noncomputable instance instModuleGlobalSectionsUnit : Module Γ(X, ⊤) f.TangentDerivation :=
  instModuleGlobalSections (f := f) (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules))

/-- Evaluating `(r • D).unitD` on `a : Γ(X, W)` multiplies `D.unitD a` by `r|_W`. -/
@[simp, grind =] theorem globalSections_smul_unitD (r : Γ(X, ⊤)) (D : f.TangentDerivation)
    {W : X.Opens} (a : Γ(X, W)) :
    (r • D).unitD a = X.presheaf.map W.leTop.op r * D.unitD a :=
  globalSections_smul_d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) r D a

/-- `Γ(X, U)`-module structure on local tangent derivations `(U.ι ≫ f).TangentDerivation`. -/
noncomputable instance instModuleLocalSections (U : X.Opens) :
    Module Γ(X, U) (U.ι ≫ f).TangentDerivation :=
  Module.compHom (U.ι ≫ f).TangentDerivation U.topSectionIso.hom.hom

/-- Evaluating `(r • ν).evalOpen hW a` multiplies `ν.evalOpen hW a` by `r|_W`. -/
@[simp, grind =] theorem smul_evalOpen {U : X.Opens} (r : Γ(X, U))
    (ν : (U.ι ≫ f).TangentDerivation) {W : X.Opens} (hW : W ≤ U) (a : Γ(X, W)) :
    (r • ν).evalOpen hW a = X.presheaf.map (homOfLE hW).op r * ν.evalOpen hW a := by
  change (U.topSectionIso.hom r • ν).evalOpen hW a = _
  rw [evalOpen_def, globalSections_smul_unitD, U.map_topSectionIso_hom hW r, map_mul,
    Iso.hom_inv_id_apply, evalOpen_def]

/-- Two local tangent derivations on `U` are equal if their `evalOpen` maps agree on all `W ≤ U`. -/
theorem ext_evalOpen {U : X.Opens} {ν₁ ν₂ : (U.ι ≫ f).TangentDerivation}
    (h : ∀ {W : X.Opens} (hW : W ≤ U) (a : Γ(X, W)), ν₁.evalOpen hW a = ν₂.evalOpen hW a) :
    ν₁ = ν₂ := by
  refine ext (M := (SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf : (U : Scheme.{u}).Modules))
    fun {W'} b ↦ ?_
  have hW : U.ι ''ᵁ W' ≤ U := (U.ι.image_le_opensRange W').trans (by rw [U.opensRange_ι])
  have hpre : U.ι ⁻¹ᵁ U.ι ''ᵁ W' = W' := U.ι.preimage_image_eq W'
  let bX : Γ(X, U.ι ''ᵁ W') := (U.sectionIso hW).inv (U.toScheme.presheaf.map (eqToHom hpre).op b)
  have hb : (U.sectionIso hW).hom bX = U.toScheme.presheaf.map (eqToHom hpre).op b :=
    Iso.inv_hom_id_apply (U.sectionIso hW) _
  have heq : ν₁.unitD ((U.sectionIso hW).hom bX) = ν₂.unitD ((U.sectionIso hW).hom bX) := by
    apply (U.sectionIso hW).commRingCatIsoToRingEquiv.symm.injective
    exact (evalOpen_def ν₁ hW bX).symm.trans ((h hW bX).trans (evalOpen_def ν₂ hW bX))
  rw [hb, ν₁.unitD_map (eqToHom hpre), ν₂.unitD_map (eqToHom hpre)] at heq
  exact (ConcreteCategory.bijective_of_isIso (U.toScheme.presheaf.map (eqToHom hpre).op)).1 heq

/-- A local tangent derivation on `U` vanishes on sections pulled back along `f.appLE`. -/
@[simp, grind =] theorem evalOpen_appLE {U : X.Opens} (ν : (U.ι ≫ f).TangentDerivation)
    {V₀ : S.Opens} {W : X.Opens} (hW : W ≤ U) (e : W ≤ f ⁻¹ᵁ V₀) (s : Γ(S, V₀)) :
    ν.evalOpen hW (f.appLE V₀ W e s) = 0 := by
  rw [evalOpen_def, Scheme.Opens.sectionIso_hom, ← U.ι.appLE_eq_app (U := W),
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE U.ι f V₀ W (U.ι ⁻¹ᵁ W) e le_rfl]
  exact (congrArg (U.sectionIso hW).inv
    (ν.d_appLE (M := (SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf : (U : Scheme.{u}).Modules))
      (U.ι.preimage_mono e) s)).trans (map_zero _)

/-- Restrict a local tangent derivation on `U` to a smaller open `V ≤ U`. -/
noncomputable def restrictLE {U V : X.Opens} (hVU : V ≤ U)
    (ν : (U.ι ≫ f).TangentDerivation) : (V.ι ≫ f).TangentDerivation where
  d {W'} :=
    let hW : V.ι ''ᵁ W'.unop ≤ U :=
      (V.ι.image_le_opensRange W'.unop).trans (by rw [V.opensRange_ι]; exact hVU)
    ((V.ι.appIso W'.unop).hom.hom.toAddMonoidHom.comp (ν.evalOpen hW)).comp
      (V.ι.appIso W'.unop).inv.hom.toAddMonoidHom
  d_mul {W'} a b := by
    have hW : V.ι ''ᵁ W'.unop ≤ U :=
      (V.ι.image_le_opensRange W'.unop).trans (by rw [V.opensRange_ι]; exact hVU)
    change (V.ι.appIso W'.unop).hom (ν.evalOpen hW ((V.ι.appIso W'.unop).inv (a * b))) =
      a * (V.ι.appIso W'.unop).hom (ν.evalOpen hW ((V.ι.appIso W'.unop).inv b)) +
        b * (V.ι.appIso W'.unop).hom (ν.evalOpen hW ((V.ι.appIso W'.unop).inv a))
    rw [map_mul, ν.evalOpen_mul, map_add, map_mul, map_mul, Iso.inv_hom_id_apply,
      Iso.inv_hom_id_apply]
  d_map {W₁ W₂} i a := by
    have hW₁ : V.ι ''ᵁ W₁.unop ≤ U :=
      (V.ι.image_le_opensRange W₁.unop).trans (by rw [V.opensRange_ι]; exact hVU)
    have hinv := ConcreteCategory.congr_hom (V.ι.appIso_inv_naturality i) a
    have hhom := ConcreteCategory.congr_hom (V.ι.appIso_hom_naturality i)
      (ν.evalOpen hW₁ ((V.ι.appIso W₁.unop).inv a))
    simp only [CommRingCat.comp_apply] at hinv hhom
    exact (congrArg (V.ι.appIso W₂.unop).hom
      ((congrArg (ν.evalOpen _) hinv).trans
        (ν.evalOpen_map (V.ι.opensFunctor.map i.unop).le hW₁ _).symm)).trans hhom
  d_app {V₀} s := by
    let W' : V.toScheme.Opens := V.ι ⁻¹ᵁ f ⁻¹ᵁ V₀.unop
    have hW : V.ι ''ᵁ W' ≤ U :=
      (V.ι.image_le_opensRange W').trans (by rw [V.opensRange_ι]; exact hVU)
    have hcomp : (V.ι ≫ f).app V₀.unop s = V.ι.app (f ⁻¹ᵁ V₀.unop) (f.app V₀.unop s) := rfl
    have hinv : (V.ι.appIso W').inv (V.ι.app (f ⁻¹ᵁ V₀.unop) (f.app V₀.unop s)) =
        f.appLE V₀.unop (V.ι ''ᵁ W') (V.ι.image_preimage_le _) s :=
      (ConcreteCategory.congr_hom (V.ι.app_appIso_inv (f ⁻¹ᵁ V₀.unop)) (f.app V₀.unop s)).trans rfl
    change (V.ι.appIso W').hom (ν.evalOpen hW ((V.ι.appIso W').inv ((V.ι ≫ f).app V₀.unop s))) = 0
    rw [hcomp, hinv, ν.evalOpen_appLE hW (V.ι.image_preimage_le _), map_zero]

/-- Evaluating `restrictLE hVU ν` on `W ≤ V` agrees with `ν.evalOpen (hW.trans hVU)`. -/
@[simp, grind =] theorem evalOpen_restrictLE {U V W : X.Opens} (hVU : V ≤ U) (hW : W ≤ V)
    (ν : (U.ι ≫ f).TangentDerivation) (a : Γ(X, W)) :
    (restrictLE hVU ν).evalOpen hW a = ν.evalOpen (hW.trans hVU) a := by
  let W' : V.toScheme.Opens := V.ι ⁻¹ᵁ W
  have hWW' : V.ι ''ᵁ W' = W := V.ι_image_preimage_eq hW
  have hd : (restrictLE hVU ν).unitD ((V.sectionIso hW).hom a) =
      (V.ι.appIso W').hom (ν.evalOpen (hWW'.le.trans (hW.trans hVU))
        ((V.ι.appIso W').inv ((V.sectionIso hW).hom a))) := rfl
  rw [evalOpen_def, hd, Scheme.Opens.sectionIso_def, Iso.trans_hom, Iso.trans_inv,
    CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.hom_inv_id_apply, Iso.hom_inv_id_apply,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.op_hom, Iso.op_inv, eqToIso.hom, eqToIso.inv,
    Subsingleton.elim (eqToHom hWW') (homOfLE hWW'.le),
    Subsingleton.elim (eqToHom hWW'.symm) (homOfLE hWW'.ge),
    ← ν.evalOpen_map hWW'.le (hW.trans hVU) a, ← CommRingCat.comp_apply,
    ← X.presheaf.map_comp, ← op_comp, homOfLE_comp,
    Subsingleton.elim (homOfLE (hWW'.ge.trans hWW'.le)) (𝟙 W), op_id, X.presheaf.map_id,
    CommRingCat.id_apply]

/-- Restricting along `le_rfl` is the identity on local tangent derivations. -/
@[simp, grind =] theorem restrictLE_rfl {U : X.Opens} (ν : (U.ι ≫ f).TangentDerivation) :
    restrictLE (le_rfl : U ≤ U) ν = ν :=
  ext_evalOpen fun hW a ↦ evalOpen_restrictLE le_rfl hW ν a

/-- Restriction `restrictLE` is transitive along `W ≤ V ≤ U`. -/
@[simp, grind =] theorem restrictLE_restrictLE {U V W : X.Opens} (hWV : W ≤ V) (hVU : V ≤ U)
    (ν : (U.ι ≫ f).TangentDerivation) :
    restrictLE hWV (restrictLE hVU ν) = restrictLE (hWV.trans hVU) ν :=
  ext_evalOpen fun _ _ ↦ by simp

/-- Restriction preserves `0`. -/
@[simp, grind =] theorem restrictLE_zero {U V : X.Opens} (hVU : V ≤ U) :
    restrictLE hVU (0 : (U.ι ≫ f).TangentDerivation) = 0 :=
  ext_evalOpen fun _ _ ↦ by simp

/-- Restriction preserves addition. -/
@[simp, grind =] theorem restrictLE_add {U V : X.Opens} (hVU : V ≤ U)
    (ν₁ ν₂ : (U.ι ≫ f).TangentDerivation) :
    restrictLE hVU (ν₁ + ν₂) = restrictLE hVU ν₁ + restrictLE hVU ν₂ :=
  ext_evalOpen fun _ _ ↦ by simp

/-- Restriction preserves negation. -/
@[simp, grind =] theorem restrictLE_neg {U V : X.Opens} (hVU : V ≤ U)
    (ν : (U.ι ≫ f).TangentDerivation) :
    restrictLE hVU (-ν) = -restrictLE hVU ν :=
  ext_evalOpen fun _ _ ↦ by simp

/-- Restriction preserves subtraction. -/
@[simp, grind =] theorem restrictLE_sub {U V : X.Opens} (hVU : V ≤ U)
    (ν₁ ν₂ : (U.ι ≫ f).TangentDerivation) :
    restrictLE hVU (ν₁ - ν₂) = restrictLE hVU ν₁ - restrictLE hVU ν₂ :=
  ext_evalOpen fun _ _ ↦ by simp

/-- Restriction is semilinear over `X.presheaf.map (homOfLE hVU).op`. -/
@[simp, grind =] theorem restrictLE_smul {U V : X.Opens} (hVU : V ≤ U) (r : Γ(X, U))
    (ν : (U.ι ≫ f).TangentDerivation) :
    restrictLE hVU (r • ν) = X.presheaf.map (homOfLE hVU).op r • restrictLE hVU ν :=
  ext_evalOpen fun hW a ↦ by
    rw [evalOpen_restrictLE, smul_evalOpen, smul_evalOpen, evalOpen_restrictLE,
      ← CommRingCat.comp_apply, ← X.presheaf.map_comp, ← op_comp, homOfLE_comp]

/-- Restriction preserves the commutator Lie bracket `⁅ν₁, ν₂⁆`. -/
@[simp, grind =] theorem restrictLE_lie {U V : X.Opens} (hVU : V ≤ U)
    (ν₁ ν₂ : (U.ι ≫ f).TangentDerivation) :
    restrictLE hVU ⁅ν₁, ν₂⁆ = ⁅restrictLE hVU ν₁, restrictLE hVU ν₂⁆ :=
  ext_evalOpen fun _ _ ↦ by simp

end LocalModuleAndRestrict

section PowChar

variable {X S : Scheme.{u}} {f : X ⟶ S}

private theorem iterate_unitD_mul (D : f.TangentDerivation) (m : ℕ) {W : X.Opens} (a b : Γ(X, W)) :
    (D.unitD (W := W))^[m] (a * b) =
      ∑ ij ∈ Finset.antidiagonal m,
        m.choose ij.1 • ((D.unitD (W := W))^[ij.1] a * (D.unitD (W := W))^[ij.2] b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j ↦ (D.unitD (W := W))^[i] a * (D.unitD (W := W))^[j] b) m,
      Function.iterate_succ_apply', ih, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [map_nsmul, D.unitD_mul, nsmul_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply', m.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hij).symm]
    ac_rfl

/-- The `p`-fold iterate of a relative tangent derivation `D : f.TangentDerivation` on a scheme `X`
in prime characteristic `p` (`hX : (p : Γ(X, ⊤)) = 0`). -/
noncomputable def powChar (p : ℕ) [hp : Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (D : f.TangentDerivation) : f.TangentDerivation where
  d {W} := ((D.unitD (W := W.unop)).toIntLinearMap ^ p).toAddMonoidHom
  d_mul {W} a b := by
    let W₀ : X.Opens := W.unop
    have hp_it (x : Γ(X, W₀)) :
        ((D.unitD (W := W₀)).toIntLinearMap ^ p) x = (D.unitD (W := W₀))^[p] x :=
      _root_.pow_apply_eq_iterate (D.unitD (W := W₀)).toIntLinearMap p x
    have hgoal : (D.unitD (W := W₀))^[p] (a * b) =
        a * (D.unitD (W := W₀))^[p] b + b * (D.unitD (W := W₀))^[p] a := by
      rw [iterate_unitD_mul D p a b]
      have hpW : (p : Γ(X, W₀)) = 0 := Scheme.natCast_app_eq_zero hX W₀
      have hne : ((p, 0) : ℕ × ℕ) ≠ (0, p) := fun h ↦ hp.1.ne_zero (Prod.ext_iff.mp h).1
      have hsub : ({(p, 0), (0, p)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal p := by
        intro ij hij; rcases Finset.mem_insert.mp hij with rfl | h0
        · simp
        · rw [Finset.mem_singleton.mp h0]; simp
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne, Nat.choose_self, Nat.choose_zero_right, one_smul, one_smul,
          Function.iterate_zero_apply, Function.iterate_zero_apply, mul_comm _ b, add_comm]
      · intro ij hij hnot
        have hij_sum : ij.1 + ij.2 = p := Finset.mem_antidiagonal.mp hij
        have hk0 : 0 < ij.1 := by
          by_contra h0
          exact hnot (by simp only [Finset.mem_insert, Finset.mem_singleton]; right; ext <;> omega)
        have hkp : ij.1 < p := by
          by_contra h1
          exact hnot (by simp only [Finset.mem_insert, Finset.mem_singleton]; left; ext <;> omega)
        obtain ⟨c, hc⟩ := hp.out.dvd_choose_pow hk0.ne' (n := 1) (by rw [pow_one]; exact hkp.ne)
        rw [pow_one] at hc
        rw [← Nat.cast_smul_eq_nsmul Γ(X, W₀), hc, Nat.cast_mul, hpW, zero_mul, zero_smul]
    change ((D.unitD (W := W₀)).toIntLinearMap ^ p) (a * b) =
      a * ((D.unitD (W := W₀)).toIntLinearMap ^ p) b +
        b * ((D.unitD (W := W₀)).toIntLinearMap ^ p) a
    rw [hp_it (a * b), hp_it b, hp_it a]
    exact hgoal
  d_map {W₁ W₂} i a := by
    have hconj : Function.Semiconj (fun x ↦ X.presheaf.map i x)
        (fun x ↦ D.unitD (W := W₁.unop) x) (fun x ↦ D.unitD (W := W₂.unop) x) :=
      fun x ↦ (D.unitD_map i.unop x).symm
    exact (_root_.pow_apply_eq_iterate (D.unitD (W := W₂.unop)).toIntLinearMap p _).trans <|
      (hconj.iterate_right p a).symm.trans
        (congrArg (X.presheaf.map i)
          (_root_.pow_apply_eq_iterate (D.unitD (W := W₁.unop)).toIntLinearMap p a).symm)
  d_app {V₀} s := by
    refine (_root_.pow_apply_eq_iterate (D.unitD (W := f ⁻¹ᵁ V₀.unop)).toIntLinearMap p _).trans ?_
    change (D.unitD (W := f ⁻¹ᵁ V₀.unop))^[p] (f.app V₀.unop s) = 0
    rw [← Nat.sub_add_cancel hp.1.pos, Function.iterate_succ_apply, D.unitD_app s]
    exact Function.iterate_fixed (map_zero _) (p - 1)

/-- Sectionwise evaluation of `(D.powChar p hX).unitD` as the `p`-th iterate of `D.unitD`. -/
@[simp, grind =] theorem powChar_unitD (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (D : f.TangentDerivation) {W : X.Opens} (a : Γ(X, W)) :
    (D.powChar p hX).unitD a = (D.unitD (W := W))^[p] a :=
  _root_.pow_apply_eq_iterate (D.unitD (W := W)).toIntLinearMap p a

/-- Local chart evaluation `evalOpen` of `(ν.powChar p hU)` is the `p`-th iterate of
`ν.evalOpen`. -/
@[simp, grind =] theorem powChar_evalOpen {U : X.Opens} (p : ℕ) [Fact p.Prime]
    (hU : (p : Γ(U, ⊤)) = 0) (ν : (U.ι ≫ f).TangentDerivation) {W : X.Opens} (hW : W ≤ U)
    (a : Γ(X, W)) :
    (ν.powChar p hU).evalOpen hW a = (ν.evalOpen hW)^[p] a := by
  rw [evalOpen_def, powChar_unitD]
  have hconj : Function.Semiconj (fun b ↦ (U.sectionIso hW).inv b)
      (fun b ↦ ν.unitD (W := U.ι ⁻¹ᵁ W) b) (fun b ↦ ν.evalOpen hW b) := fun b ↦ by
    dsimp only; rw [evalOpen_def, Iso.inv_hom_id_apply]
  exact (hconj.iterate_right p ((U.sectionIso hW).hom a)).trans
    (congrArg (ν.evalOpen hW)^[p] (Iso.hom_inv_id_apply (U.sectionIso hW) a))

/-- Open restriction `restrictLE` commutes with `powChar`. -/
@[simp, grind =] theorem restrictLE_powChar {U V : X.Opens} (hVU : V ≤ U) (p : ℕ) [Fact p.Prime]
    (hU : (p : Γ(U, ⊤)) = 0) (hV : (p : Γ(V, ⊤)) = 0) (ν : (U.ι ≫ f).TangentDerivation) :
    restrictLE hVU (ν.powChar p hU) = (restrictLE hVU ν).powChar p hV :=
  ext_evalOpen fun hW a ↦ by
    rw [evalOpen_restrictLE, powChar_evalOpen, powChar_evalOpen]
    have hsc : Function.Semiconj id (ν.evalOpen (hW.trans hVU))
        ((restrictLE hVU ν).evalOpen hW) :=
      fun x ↦ (evalOpen_restrictLE hVU hW ν x).symm
    exact hsc.iterate_right p a

end PowChar

section LocalityAndCharts

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- Sheaf locality for local tangent derivations on an open cover `V i ≤ U` (`⨆ i, V i = U`). -/
theorem eq_of_restrictLE_eq_of_iSup_eq {U : X.Opens} {ι : Type*} {V : ι → X.Opens}
    (hVU : ∀ i, V i ≤ U) (hcov : (⨆ i, V i) = U) {ν₁ ν₂ : (U.ι ≫ f).TangentDerivation}
    (h : ∀ i, restrictLE (hVU i) ν₁ = restrictLE (hVU i) ν₂) :
    ν₁ = ν₂ := by
  refine ext_evalOpen fun {W} hW a ↦ X.IsSheaf.section_ext fun x hxW ↦ ?_
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hcov.symm ▸ hW hxW)
  refine ⟨W ⊓ V i, inf_le_left, ⟨hxW, hxi⟩, ?_⟩
  rw [ν₁.evalOpen_map inf_le_left hW, ν₂.evalOpen_map inf_le_left hW,
    ← evalOpen_restrictLE (hVU i) inf_le_right ν₁, ← evalOpen_restrictLE (hVU i) inf_le_right ν₂,
    h i]

/-- On an empty open `U = ⊥`, `(U.ι ≫ f).TangentDerivation` is a subsingleton. -/
theorem subsingleton_of_eq_bot {U : X.Opens} (hU : U = ⊥) :
    Subsingleton (U.ι ≫ f).TangentDerivation where
  allEq _ _ := ext_evalOpen fun {W} hW _ ↦ by
    cases eq_bot_iff.mpr (hU ▸ hW); exact X.IsSheaf.section_ext fun _ hx ↦ False.elim hx

/-- On an affine open `U`, local tangent derivations are determined by `evalOpen le_rfl` on
`Γ(X, U)`. -/
theorem ext_evalOpen_self_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U)
    {ν₁ ν₂ : (U.ι ≫ f).TangentDerivation}
    (h : ∀ a : Γ(X, U), ν₁.evalOpen le_rfl a = ν₂.evalOpen le_rfl a) :
    ν₁ = ν₂ := by
  refine ext_evalOpen fun {W} hW s ↦ X.IsSheaf.section_ext fun x hxW ↦ ?_
  obtain ⟨r, hrW, hxr⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ (hW hxW)
  refine ⟨X.basicOpen r, hrW, hxr, ?_⟩
  rw [ν₁.evalOpen_map hrW hW, ν₂.evalOpen_map hrW hW]
  have _ : IsLocalization.Away r Γ(X, X.basicOpen r) := hU.isLocalization_basicOpen r
  refine congrFun (IsLocalization.eq_of_leibniz (.powers r)
    (T := Γ(X, X.basicOpen r)) (N := Γ(X, X.basicOpen r))
    (δ₁ := ν₁.evalOpen (X.basicOpen_le r)) (δ₂ := ν₂.evalOpen (X.basicOpen_le r))
    (ν₁.evalOpen_mul (X.basicOpen_le r)) (ν₂.evalOpen_mul (X.basicOpen_le r)) fun a ↦ ?_) _
  change ν₁.evalOpen (X.basicOpen_le r) (X.presheaf.map (homOfLE (X.basicOpen_le r)).op a) =
    ν₂.evalOpen (X.basicOpen_le r) (X.presheaf.map (homOfLE (X.basicOpen_le r)).op a)
  rw [← ν₁.evalOpen_map (X.basicOpen_le r) le_rfl, ← ν₂.evalOpen_map (X.basicOpen_le r) le_rfl, h a]

/-- Over an affine open `U` of `X` mapping into an affine open `V` of `S`, local relative tangent
derivations `(U.ι ≫ f).TangentDerivation` identify `Γ(X, U)`-linearly with algebraic derivations
`Derivation Γ(S, V) Γ(X, U) Γ(X, U)` (with respect to `(f.appLE V U e).hom.toAlgebra`). -/
noncomputable def affineAppLEEquiv {V : S.Opens} (hV : IsAffineOpen V)
    {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
    (U.ι ≫ f).TangentDerivation ≃ₗ[Γ(X, U)] _root_.Derivation Γ(S, V) Γ(X, U) Γ(X, U) :=
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  let toDer (ν : (U.ι ≫ f).TangentDerivation) : _root_.Derivation Γ(S, V) Γ(X, U) Γ(X, U) :=
    { toLinearMap :=
        { toFun := ν.evalOpen le_rfl
          map_add' := map_add (ν.evalOpen le_rfl)
          map_smul' := fun r a ↦ by
            change ν.evalOpen le_rfl (f.appLE V U e r * a) =
              f.appLE V U e r * ν.evalOpen le_rfl a
            rw [ν.evalOpen_mul le_rfl, ν.evalOpen_appLE le_rfl e r, mul_zero, add_zero] }
      map_one_eq_zero' := ν.evalOpen_one le_rfl
      leibniz' := ν.evalOpen_mul le_rfl }
  have _ : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let hIso : U.toScheme ≅ Spec Γ(X, U) := hU.isoSpec
  have hsq : hIso.hom ≫ (Spec.algebraMap Γ(S, V) Γ(X, U) ≫ hV.fromSpec) = (U.ι ≫ f) ≫ 𝟙 S := by
    change hIso.hom ≫ (Spec.map (f.appLE V U e) ≫ hV.fromSpec) = (U.ι ≫ f) ≫ 𝟙 S
    rw [Category.comp_id, IsAffineOpen.SpecMap_appLE_fromSpec f hV hU e,
      ← Category.assoc, hU.isoSpec_hom_fromSpec]
  let unitSpec : (Spec Γ(X, U)).Modules := SheafOfModules.unit (Spec Γ(X, U)).ringCatSheaf
  let fromDer (D : _root_.Derivation Γ(S, V) Γ(X, U) Γ(X, U)) : (U.ι ≫ f).TangentDerivation :=
    let D₁ : (Spec.algebraMap Γ(S, V) Γ(X, U) ≫ hV.fromSpec).TangentDerivation :=
      ofComp (M := unitSpec) (Spec.algebraMap Γ(S, V) Γ(X, U)) hV.fromSpec (ofSpecDerivation D)
    { d := fun {W'} ↦
        ((hIso.hom.appIso W'.unop).hom.hom.toAddMonoidHom.comp D₁.unitD).comp
          (hIso.hom.appIso W'.unop).inv.hom.toAddMonoidHom
      d_mul := fun {W'} a b ↦ by
        change (hIso.hom.appIso W'.unop).hom (D₁.unitD ((hIso.hom.appIso W'.unop).inv (a * b))) =
          a * (hIso.hom.appIso W'.unop).hom (D₁.unitD ((hIso.hom.appIso W'.unop).inv b)) +
            b * (hIso.hom.appIso W'.unop).hom (D₁.unitD ((hIso.hom.appIso W'.unop).inv a))
        rw [map_mul, D₁.unitD_mul, map_add, map_mul, map_mul, Iso.inv_hom_id_apply,
          Iso.inv_hom_id_apply]
      d_map := fun {W₁ W₂} i a ↦ by
        have hinv := ConcreteCategory.congr_hom (hIso.hom.appIso_inv_naturality i) a
        have hhom := ConcreteCategory.congr_hom (hIso.hom.appIso_hom_naturality i)
          (D₁.unitD ((hIso.hom.appIso W₁.unop).inv a))
        simp only [CommRingCat.comp_apply] at hinv hhom
        change (hIso.hom.appIso W₂.unop).hom
            (D₁.unitD ((hIso.hom.appIso W₂.unop).inv (U.toScheme.presheaf.map i a))) =
          U.toScheme.presheaf.map i
            ((hIso.hom.appIso W₁.unop).hom (D₁.unitD ((hIso.hom.appIso W₁.unop).inv a)))
        exact (congrArg (hIso.hom.appIso W₂.unop).hom
          ((congrArg D₁.unitD hinv).trans
            (D₁.unitD_map (hIso.hom.opensFunctor.map i.unop) _))).trans hhom
      d_app := fun {V₀} s ↦ by
        have h0 : D₁.unitD ((hIso.hom.appIso ((U.ι ≫ f) ⁻¹ᵁ V₀.unop)).inv
            ((U.ι ≫ f).app V₀.unop s)) = 0 := by
          rw [unitD_def, ← restrict_d (M := unitSpec) hsq D₁]
          exact (restrict (M := unitSpec) hsq D₁).d_app s
        change (hIso.hom.appIso ((U.ι ≫ f) ⁻¹ᵁ V₀.unop)).hom
          (D₁.unitD ((hIso.hom.appIso ((U.ι ≫ f) ⁻¹ᵁ V₀.unop)).inv
            ((U.ι ≫ f).app V₀.unop s))) = 0
        rw [h0, map_zero] }
  have htop_hom (b : Γ(X, U)) :
      (hIso.hom.appIso (U.ι ⁻¹ᵁ U)).inv ((U.sectionIso le_rfl).hom b) =
        (Spec Γ(X, U)).presheaf.map (hIso.hom ''ᵁ (U.ι ⁻¹ᵁ U)).leTop.op
          ((Scheme.ΓSpecIso Γ(X, U)).inv b) := by
    let W' : U.toScheme.Opens := U.ι ⁻¹ᵁ U
    apply (hIso.hom.appIso W').commRingCatIsoToRingEquiv.injective
    change (hIso.hom.appIso W').hom _ = (hIso.hom.appIso W').hom _
    rw [Iso.inv_hom_id_apply, Scheme.Opens.sectionIso_hom, ← U.ι.appLE_eq_app,
      ← U.ΓSpecIso_inv_comp_toSpecΓ_appLE W', CommRingCat.comp_apply]
    have hm := ConcreteCategory.congr_hom
      (U.toSpecΓ.map_appLE (U' := ⊤) (U := hIso.hom ''ᵁ W') (V := W')
        (hIso.hom.preimage_image_eq W').ge (hIso.hom ''ᵁ W').leTop.op)
      ((Scheme.ΓSpecIso Γ(X, U)).inv b)
    rw [CommRingCat.comp_apply] at hm
    exact hm.symm.trans (ConcreteCategory.congr_hom (Scheme.Hom.appIso_hom' hIso.hom W').symm _)
  have hright (D : _root_.Derivation Γ(S, V) Γ(X, U) Γ(X, U)) : toDer (fromDer D) = D := by
    ext a
    change (fromDer D).evalOpen le_rfl a = D a
    let W' : U.toScheme.Opens := U.ι ⁻¹ᵁ U
    have hfd : (fromDer D).unitD ((U.sectionIso le_rfl).hom a) =
        (hIso.hom.appIso W').hom
          ((ofSpecDerivation D).unitD ((hIso.hom.appIso W').inv ((U.sectionIso le_rfl).hom a))) :=
      congrArg (hIso.hom.appIso W').hom
        (ofComp_d (M := unitSpec) (Spec.algebraMap Γ(S, V) Γ(X, U)) hV.fromSpec (ofSpecDerivation D)
          ((hIso.hom.appIso W').inv ((U.sectionIso le_rfl).hom a)))
    have hud : (ofSpecDerivation D).unitD ((Spec Γ(X, U)).presheaf.map (hIso.hom ''ᵁ W').leTop.op
          ((Scheme.ΓSpecIso Γ(X, U)).inv a)) =
        (Spec Γ(X, U)).presheaf.map (hIso.hom ''ᵁ W').leTop.op
          ((ofSpecDerivation D).unitD ((Scheme.ΓSpecIso Γ(X, U)).inv a)) :=
      (ofSpecDerivation D).unitD_map (hIso.hom ''ᵁ W').leTop _
    have htop_inv : (ofSpecDerivation D).unitD (W := (⊤ : (Spec Γ(X, U)).Opens))
        ((Scheme.ΓSpecIso Γ(X, U)).inv a) = (Scheme.ΓSpecIso Γ(X, U)).inv (D a) :=
      ofSpecDerivation_unitD_top_inv D a
    rw [evalOpen_def, hfd, htop_hom a, hud, htop_inv, ← htop_hom (D a),
      Iso.inv_hom_id_apply, Iso.hom_inv_id_apply]
  { toFun := toDer
    map_add' := fun ν₁ ν₂ ↦ by ext a; exact add_evalOpen ν₁ ν₂ le_rfl a
    map_smul' := fun r ν ↦ by
      ext a; change (r • ν).evalOpen le_rfl a = r * ν.evalOpen le_rfl a
      rw [smul_evalOpen, Subsingleton.elim (homOfLE (le_rfl : U ≤ U)) (𝟙 U), op_id,
        X.presheaf.map_id, CommRingCat.id_apply]
    invFun := fromDer
    left_inv := fun ν ↦ ext_evalOpen_self_of_isAffineOpen hU fun a ↦
      congrArg (· a) (hright (toDer ν))
    right_inv := hright }

/-- Evaluating `affineAppLEEquiv hV hU e ν` at `a : Γ(X, U)` gives `ν.evalOpen le_rfl a`. -/
@[simp] theorem affineAppLEEquiv_apply {V : S.Opens} (hV : IsAffineOpen V)
    {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V)
    (ν : (U.ι ≫ f).TangentDerivation) (a : Γ(X, U)) :
    let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
    (affineAppLEEquiv hV hU e ν : _root_.Derivation Γ(S, V) Γ(X, U) Γ(X, U)) a =
      ν.evalOpen le_rfl a := by rfl

/-- Evaluating `(affineAppLEEquiv hV hU e).symm D` via `evalOpen le_rfl` recovers `D a`. -/
@[simp] theorem evalOpen_affineAppLEEquiv_symm {V : S.Opens} (hV : IsAffineOpen V)
    {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V)
    (D : let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
      _root_.Derivation Γ(S, V) Γ(X, U) Γ(X, U)) (a : Γ(X, U)) :
    let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
    ((affineAppLEEquiv (f := f) hV hU e).symm D).evalOpen le_rfl a = D a := by
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  rw [← affineAppLEEquiv_apply hV hU e, LinearEquiv.apply_symm_apply]

end LocalityAndCharts

section BaseRingAndFunctionField

/-- Over an affine base `Spec (.of k)` and an affine open `U` of `X`, local tangent derivations
`(U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation` identify `Γ(X, U)`-linearly with
`Derivation k Γ(X, U) Γ(X, U)` (with respect to `X.baseRingToStructurePresheaf k`). -/
noncomputable def affineEquiv (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {U : X.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
    (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation ≃ₗ[Γ(X, U)]
      _root_.Derivation k Γ(X, U) Γ(X, U) :=
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  let _ : Algebra Γ(Spec (.of k), ⊤) Γ(X, U) :=
    ((X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.toAlgebra
  have halg (c : k) : algebraMap k Γ(X, U) c =
      algebraMap Γ(Spec (.of k), ⊤) Γ(X, U) ((Scheme.ΓSpecIso (.of k)).inv c) := by
    change ((X.baseRingToStructurePresheaf k).app (op U)) c = _
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply]; rfl
  have hbar (b : Γ(Spec (.of k), ⊤)) :
      algebraMap Γ(Spec (.of k), ⊤) Γ(X, U) b =
        algebraMap k Γ(X, U) ((Scheme.ΓSpecIso (.of k)).hom b) := by
    rw [halg, Iso.hom_inv_id_apply]
  (affineAppLEEquiv (f := (X ↘ Spec (.of k))) (isAffineOpen_top _) hU le_top).trans
    { toFun := fun D ↦
        { toLinearMap :=
            { toFun := D, map_add' := D.map_add
              map_smul' := fun c a ↦ by
                change D (algebraMap k Γ(X, U) c * a) = algebraMap k Γ(X, U) c * D a
                rw [halg, ← Algebra.smul_def, D.map_smul, Algebra.smul_def] }
          map_one_eq_zero' := D.map_one_eq_zero, leibniz' := D.leibniz }
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun D ↦
        { toLinearMap :=
            { toFun := D, map_add' := D.map_add
              map_smul' := fun b a ↦ by
                change D (algebraMap Γ(Spec (.of k), ⊤) Γ(X, U) b * a) =
                  algebraMap Γ(Spec (.of k), ⊤) Γ(X, U) b * D a
                rw [hbar, ← Algebra.smul_def, D.map_smul, Algebra.smul_def] }
          map_one_eq_zero' := D.map_one_eq_zero, leibniz' := D.leibniz }
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }

/-- Evaluating `affineEquiv k hU ν` at `a : Γ(X, U)` gives `ν.evalOpen le_rfl a`. -/
@[simp] theorem affineEquiv_apply (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {U : X.Opens} (hU : IsAffineOpen U)
    (ν : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation) (a : Γ(X, U)) :
    let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
    (affineEquiv k hU ν : _root_.Derivation k Γ(X, U) Γ(X, U)) a = ν.evalOpen le_rfl a := by rfl

/-- Evaluating `(affineEquiv k hU).symm D` via `evalOpen le_rfl` recovers `D a`. -/
@[simp] theorem evalOpen_affineEquiv_symm (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {U : X.Opens} (hU : IsAffineOpen U)
    (D : let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
      _root_.Derivation k Γ(X, U) Γ(X, U)) (a : Γ(X, U)) :
    let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
    ((affineEquiv k hU).symm D).evalOpen le_rfl a = D a := by
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  rw [← affineEquiv_apply k hU, LinearEquiv.apply_symm_apply]

section FunctionFieldHelpers

private abbrev addStructurePresheaf (X : Scheme.{u}) :
    TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat :=
  X.presheaf ⋙ forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat.{u}

private noncomputable def secFunctionField {X : Scheme.{u}} [IsIntegral X] {S : Scheme.{u}}
    {f : X ⟶ S} {U : X.Opens} [hU : Nonempty U] (ν : (U.ι ≫ f).TangentDerivation)
    (W : X.Opens) (hηW : genericPoint X ∈ W) : Γ(X, W) →+ X.functionField :=
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨hU.some.1, trivial, hU.some.2⟩
  (X.presheaf.germ (W ⊓ U) (genericPoint X) ⟨hηW, hηU⟩).hom.toAddMonoidHom.comp
    ((ν.evalOpen (inf_le_right : W ⊓ U ≤ U)).comp
      (X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op).hom.toAddMonoidHom)

private theorem secFunctionField_res {X : Scheme.{u}} [IsIntegral X] {S : Scheme.{u}}
    {f : X ⟶ S} {U : X.Opens} [Nonempty U] (ν : (U.ι ≫ f).TangentDerivation)
    {W₁ W₂ : X.Opens} (i : W₁ ⟶ W₂) (hη₁ : genericPoint X ∈ W₁) (a : Γ(X, W₂)) :
    secFunctionField ν W₁ hη₁ (X.presheaf.map i.op a) =
      secFunctionField ν W₂ (i.le hη₁) a := by
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
      ⟨‹Nonempty U›.some.1, trivial, ‹Nonempty U›.some.2⟩
  have hle : W₁ ⊓ U ≤ W₂ ⊓ U := inf_le_inf_right U i.le
  change X.presheaf.germ (W₁ ⊓ U) (genericPoint X) ⟨hη₁, hηU⟩ (ν.evalOpen inf_le_right
      (X.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ U ≤ W₁)).op (X.presheaf.map i.op a))) = _
  have hmap : X.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ U ≤ W₁)).op (X.presheaf.map i.op a) =
      X.presheaf.map (homOfLE hle).op
        (X.presheaf.map (homOfLE (inf_le_left : W₂ ⊓ U ≤ W₂)).op a) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← X.presheaf.map_comp,
      ← X.presheaf.map_comp, ← op_comp, ← op_comp,
      Subsingleton.elim (homOfLE (inf_le_left : W₁ ⊓ U ≤ W₁) ≫ i)
        (homOfLE hle ≫ homOfLE (inf_le_left : W₂ ⊓ U ≤ W₂))]
  rw [hmap, ← ν.evalOpen_map hle inf_le_right,
    X.presheaf.germ_res_apply (homOfLE hle) (genericPoint X) ⟨hη₁, hηU⟩]; rfl

private noncomputable def dAddFunctionField {X : Scheme.{u}} [IsIntegral X] {S : Scheme.{u}}
    {f : X ⟶ S} {U : X.Opens} [Nonempty U] (ν : (U.ι ≫ f).TangentDerivation) :
    X.functionField →+ X.functionField :=
  (TopCat.Presheaf.stalkLiftAddHom (addStructurePresheaf X) (genericPoint X)
    (secFunctionField ν) (secFunctionField_res ν)).comp
    (preservesColimitIso
      (forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat.{u})
      ((OpenNhds.inclusion (genericPoint X)).op ⋙ X.presheaf)).hom.hom

private theorem dAddFunctionField_germ {X : Scheme.{u}} [IsIntegral X] {S : Scheme.{u}}
    {f : X ⟶ S} {U : X.Opens} [Nonempty U] (ν : (U.ι ≫ f).TangentDerivation)
    {W : X.Opens} (hW : W ≤ U) (hηW : genericPoint X ∈ W) (a : Γ(X, W)) :
    dAddFunctionField ν (X.presheaf.germ W (genericPoint X) hηW a) =
      X.presheaf.germ W (genericPoint X) hηW (ν.evalOpen hW a) := by
  have h := ConcreteCategory.congr_hom
    (ι_preservesColimitIso_hom
      (forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat.{u})
      ((OpenNhds.inclusion (genericPoint X)).op ⋙ X.presheaf) (op ⟨W, hηW⟩)) a
  refine (congrArg _ h).trans <|
    (TopCat.Presheaf.stalkLiftAddHom_germ (addStructurePresheaf X) (genericPoint X)
      (secFunctionField ν) (secFunctionField_res ν) W hηW a).trans ?_
  change X.presheaf.germ (W ⊓ U) (genericPoint X) ⟨hηW, hW hηW⟩
    (ν.evalOpen inf_le_right (X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op a)) = _
  rw [← X.presheaf.germ_res_apply (homOfLE (le_inf le_rfl hW)) (genericPoint X) hηW,
    ν.evalOpen_map (le_inf le_rfl hW) inf_le_right, ← CommRingCat.comp_apply, ← X.presheaf.map_comp,
    ← op_comp, Subsingleton.elim (homOfLE (le_inf le_rfl hW) ≫ homOfLE inf_le_left) (𝟙 W),
    op_id, X.presheaf.map_id, CommRingCat.id_apply]

/-- Extend a local tangent derivation `ν` on a nonempty open `U` of an integral `k`-scheme `X` to a
`k`-derivation of the function field `X.functionField`, acting on germs at `genericPoint X`. -/
noncomputable def toFunctionField (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {U : X.Opens} [hU : Nonempty U]
    (ν : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation) :
    _root_.Derivation k X.functionField X.functionField :=
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨hU.some.1, trivial, hU.some.2⟩
  have hdAdd_leib (x y : X.functionField) :
      dAddFunctionField ν (x * y) = x * dAddFunctionField ν y + y * dAddFunctionField ν x := by
    obtain ⟨W₁, hη₁, a₁, rfl⟩ := X.presheaf.exists_germ_eq x
    obtain ⟨W₂, hW₂₁, hη₂, a₂, rfl⟩ := X.presheaf.exists_le_germ_eq y hη₁
    have hηW : genericPoint X ∈ W₂ ⊓ U := ⟨hη₂, hηU⟩
    rw [← X.presheaf.germ_res_apply (homOfLE (inf_le_left.trans hW₂₁ : W₂ ⊓ U ≤ W₁)) _ hηW,
      ← X.presheaf.germ_res_apply (homOfLE (inf_le_left : W₂ ⊓ U ≤ W₂)) _ hηW,
      ← map_mul, dAddFunctionField_germ ν inf_le_right hηW,
      dAddFunctionField_germ ν inf_le_right hηW, dAddFunctionField_germ ν inf_le_right hηW,
      ν.evalOpen_mul, map_add, map_mul, map_mul]
  { toLinearMap :=
      { toFun := dAddFunctionField ν
        map_add' := map_add (dAddFunctionField ν)
        map_smul' := fun c x ↦ by
          change dAddFunctionField ν (algebraMap k X.functionField c * x) =
            algebraMap k X.functionField c * dAddFunctionField ν x
          rw [hdAdd_leib]
          have hc0 : dAddFunctionField ν (algebraMap k X.functionField c) = 0 := by
            rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
              Scheme.baseRingToFunctionField_eq_comp_appLE k X U, RingHom.comp_apply]
            exact (dAddFunctionField_germ ν le_rfl hηU _).trans
              ((congrArg _ (ν.evalOpen_appLE le_rfl le_top _)).trans (map_zero _))
          rw [hc0, mul_zero, add_zero] }
    map_one_eq_zero' := by
      change dAddFunctionField ν 1 = 0
      rw [← (X.presheaf.germ U (genericPoint X) hηU).hom.map_one,
        dAddFunctionField_germ ν le_rfl hηU, ν.evalOpen_one, map_zero]
    leibniz' := hdAdd_leib }

/-- On any nonempty open `W ≤ U`, `ν.toFunctionField k` commutes with `X.germToFunctionField W` and
`ν.evalOpen hW`. -/
@[simp, grind =] theorem toFunctionField_germToFunctionField (k : Type u) [CommRing k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] {U : X.Opens} [Nonempty U]
    (ν : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation)
    {W : X.Opens} (hW : W ≤ U) [hW_ne : Nonempty W] (a : Γ(X, W)) :
    ν.toFunctionField k (X.germToFunctionField W a) =
      X.germToFunctionField W (ν.evalOpen hW a) :=
  dAddFunctionField_germ ν hW
    (((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨hW_ne.some.1, trivial, hW_ne.some.2⟩) a

private theorem functionField_derivation_ext (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {U : X.Opens} [hU : Nonempty U]
    {D₁ D₂ : _root_.Derivation k X.functionField X.functionField}
    (h : ∀ {W : X.Opens}, W ≤ U → ∀ [Nonempty W] (a : Γ(X, W)),
      D₁ (X.germToFunctionField W a) = D₂ (X.germToFunctionField W a)) :
    D₁ = D₂ := by
  obtain ⟨x, hxU⟩ := hU
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  have _ : Nonempty W := ⟨⟨x, hxW⟩⟩
  have _ : IsFractionRing Γ(X, W) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X W hW
  ext z
  exact congrFun (IsLocalization.eq_of_leibniz Γ(X, W)⁰
    (T := X.functionField) (N := X.functionField)
    (δ₁ := D₁) (δ₂ := D₂) D₁.leibniz D₂.leibniz fun a ↦ h hWU a) z

/-- Extending to `X.functionField` is injective on nonempty opens of an integral `k`-scheme. -/
theorem toFunctionField_injective (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {U : X.Opens} [Nonempty U] :
    Function.Injective (toFunctionField k (X := X) (U := U)) := fun ν₁ ν₂ h ↦
  ext_evalOpen fun {W} hW a ↦ by
    by_cases hW_ne : Nonempty W
    · apply X.germToFunctionField_injective W
      rw [← toFunctionField_germToFunctionField k ν₁ hW,
        ← toFunctionField_germToFunctionField k ν₂ hW, h]
    · obtain rfl : W = ⊥ :=
        Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hW_ne ⟨⟨x, hx⟩⟩)
      exact X.IsSheaf.section_ext fun _ hx ↦ False.elim hx

/-- `toFunctionField` commutes with open restriction `restrictLE` between nonempty opens. -/
@[simp, grind =] theorem toFunctionField_restrictLE (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {U V : X.Opens} (hVU : V ≤ U) [Nonempty U] [Nonempty V]
    (ν : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation) :
    (restrictLE hVU ν).toFunctionField k = ν.toFunctionField k :=
  functionField_derivation_ext k (U := V) fun hW _ a ↦ by
    rw [toFunctionField_germToFunctionField k (restrictLE hVU ν) hW,
      toFunctionField_germToFunctionField k ν (hW.trans hVU), evalOpen_restrictLE]

/-- `toFunctionField` maps `0` to `0`. -/
@[simp, grind =] theorem toFunctionField_zero (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {U : X.Opens} [Nonempty U] :
    (0 : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation).toFunctionField k = 0 :=
  functionField_derivation_ext k (U := U) fun hW _ a ↦ by
    rw [toFunctionField_germToFunctionField k _ hW, zero_evalOpen, map_zero, zero_apply]

/-- `toFunctionField` is additive. -/
@[simp, grind =] theorem toFunctionField_add (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {U : X.Opens} [Nonempty U]
    (ν₁ ν₂ : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation) :
    (ν₁ + ν₂).toFunctionField k = ν₁.toFunctionField k + ν₂.toFunctionField k :=
  functionField_derivation_ext k (U := U) fun hW _ a ↦ by
    rw [toFunctionField_germToFunctionField k _ hW, add_apply,
      toFunctionField_germToFunctionField k _ hW, toFunctionField_germToFunctionField k _ hW,
      add_evalOpen, map_add]

/-- `toFunctionField` is semilinear over `X.germToFunctionField U`. -/
@[simp, grind =] theorem toFunctionField_smul (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {U : X.Opens} [Nonempty U]
    (r : Γ(X, U)) (ν : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation) :
    (r • ν).toFunctionField k = X.germToFunctionField U r • ν.toFunctionField k :=
  functionField_derivation_ext k (U := U) fun hW _ a ↦ by
    rw [toFunctionField_germToFunctionField k _ hW, smul_apply, smul_eq_mul,
      toFunctionField_germToFunctionField k _ hW, smul_evalOpen, map_mul]
    exact congrArg (· * _) (X.presheaf.germ_res_apply (homOfLE hW) (genericPoint X) _ r)

/-- `toFunctionField` preserves the commutator Lie bracket `⁅ν₁, ν₂⁆`. -/
@[simp, grind =] theorem toFunctionField_lie (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] {U : X.Opens} [Nonempty U]
    (ν₁ ν₂ : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation) :
    ⁅ν₁, ν₂⁆.toFunctionField k = ⁅ν₁.toFunctionField k, ν₂.toFunctionField k⁆ :=
  functionField_derivation_ext k (U := U) fun hW _ a ↦ by
    rw [toFunctionField_germToFunctionField k _ hW, lie_evalOpen, map_sub,
      _root_.Derivation.commutator_apply, toFunctionField_germToFunctionField k _ hW,
      toFunctionField_germToFunctionField k _ hW, toFunctionField_germToFunctionField k _ hW,
      toFunctionField_germToFunctionField k _ hW]

/-- `toFunctionField` intertwines `powChar p hU` with `Derivation.powExpChar p`. -/
@[simp, grind =] theorem toFunctionField_powChar (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] (p : ℕ) [Fact p.Prime] [ExpChar X.functionField p]
    {U : X.Opens} [Nonempty U] (hU : (p : Γ(U, ⊤)) = 0)
    (ν : (U.ι ≫ (X ↘ Spec (.of k))).TangentDerivation) :
    (ν.powChar p hU).toFunctionField k = (ν.toFunctionField k).powExpChar p :=
  functionField_derivation_ext k (U := U) fun hW _ a ↦ by
    rw [toFunctionField_germToFunctionField k _ hW, powChar_evalOpen,
      _root_.Derivation.powExpChar_apply]
    exact (Function.Semiconj.iterate_right
      (fun t ↦ (toFunctionField_germToFunctionField k ν hW t).symm :
        Function.Semiconj ⇑(X.germToFunctionField _).hom ⇑(ν.evalOpen hW)
          ⇑(ν.toFunctionField k)) p a)

end FunctionFieldHelpers

end BaseRingAndFunctionField

end Scheme.Hom.Derivation

end AlgebraicGeometry
