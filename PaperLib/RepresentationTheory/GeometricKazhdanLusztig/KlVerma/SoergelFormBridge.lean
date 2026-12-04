/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelFormLoc
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelLefschetz
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelSupport
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelCodim

/-!
# Left–Right Form Comparison (Lemma 0) and Real Hodge–Riemann Bridge

Provides `bsRightForm`, left–right Frobenius compatibility (`frobLeftRightSwapIso`,
`bsLeftFrobIso`, `bsRightForm_cons_eq_frobLeftLeftForm`), **Lemma 0**
(`bs_adjoint_right_iff_left`), and the real Hodge–Riemann bridge (`InvariantForm.toGradedFormSpace`,
`regularForm_satisfiesHR`, `exists_pos_satisfiesHR_frobTensorRight`,
`satisfiesHR_of_selfAdj_idempotent`).
-/

@[expose] public section

namespace SoergelBimodule

open CategoryTheory RootPairing TauCeti SoergelKV
open LinearMap (BilinForm)
open scoped DirectSum

universe uι uF uM uN

/-! ### Left–Right Frobenius Compatibility -/

section LeftRightCompat

variable {ι : Type uι} {F : Type uF} {M : Type uM} {N : Type uN}
  [Field F] [AddCommGroup M] [AddCommGroup N] [Module F M] [Module F N] [CharZero F]
  (P : RootPairing ι F M N)

omit [AddCommGroup M] [Module F M] [CharZero F] in
private theorem hom_apply_eq {B C : GradedRBimodule F N} {f g : B ⟶ C} (h : f = g) (x : B) :
    f x = g x := congrArg (fun k : B ⟶ C ↦ k x) h

omit [AddCommGroup M] [Module F M] [CharZero F] in
private theorem iso_hom_inv_apply {B C : GradedRBimodule F N} (e : B ≅ C) (x : B) :
    e.inv (e.hom x) = x := hom_apply_eq e.hom_inv_id x

omit [AddCommGroup M] [Module F M] [CharZero F] in
private theorem iso_inv_hom_apply {B C : GradedRBimodule F N} (e : B ≅ C) (y : C) :
    e.hom (e.inv y) = y := hom_apply_eq e.inv_hom_id y

omit [AddCommGroup M] [Module F M] [CharZero F] in
private theorem iso_hom_injective {B C : GradedRBimodule F N} (e : B ≅ C) :
    Function.Injective e.hom := fun x y h ↦
  (iso_hom_inv_apply e x).symm.trans ((congrArg e.inv h).trans (iso_hom_inv_apply e y))

omit [AddCommGroup M] [Module F M] [CharZero F] in
private theorem invariantForm_ext {B : GradedRBimodule F N} {ω₁ ω₂ : InvariantForm B}
    (h : ∀ x y : B, ω₁.toFun x y = ω₂.toFun x y) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂; congr 1; funext x y; exact h x y

/-- Canonical double-opposite isomorphism `B.opBim.opBim ≅ B`. -/
def opBimOpIso (B : GradedRBimodule F N) : B.opBim.opBim ≅ B where
  hom :=
    { toLinearMap :=
        { toFun := fun x ↦ ofOp (ofOp x)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_lsmul' := fun _ _ ↦ rfl
      map_rsmul' := fun _ _ ↦ rfl
      map_piece' := fun hx ↦ hx }
  inv :=
    { toLinearMap :=
        { toFun := fun x ↦ toOp (toOp x)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_lsmul' := fun _ _ ↦ rfl
      map_rsmul' := fun _ _ ↦ rfl
      map_piece' := fun hx ↦ hx }
  hom_inv_id := GradedRBimoduleHom.hom_ext fun _ ↦ rfl
  inv_hom_id := GradedRBimoduleHom.hom_ext fun _ ↦ rfl

/-- Functoriality of `frobTensorRight` on morphisms. -/
noncomputable def frobRightMap {B C : GradedRBimodule F N} (i : ι) (f : B ⟶ C) :
    frobTensorRight P B i ⟶ frobTensorRight P C i where
  toLinearMap :=
    { toFun := fun x ↦ frobRightMk P i (f (frobRightFst P x)) (f (frobRightSnd P x))
      map_add' := fun _ _ ↦ Prod.ext (f.map_add _ _) (f.map_add _ _)
      map_smul' := fun c _ ↦ Prod.ext (f.map_smul c _) (f.map_smul c _) }
  map_lsmul' r _ := Prod.ext (f.map_lsmul r _) (f.map_lsmul r _)
  map_rsmul' x _ := Prod.ext
    (by change f (B.rsmul _ _ + B.rsmul _ _) = C.rsmul (f _) _ + C.rsmul (f _) _
        rw [f.map_add, f.map_rsmul, f.map_rsmul]; rfl)
    (by change f (B.rsmul _ _ + B.rsmul _ _) = C.rsmul (f _) _ + C.rsmul (f _) _
        rw [f.map_add, f.map_rsmul, f.map_rsmul]; rfl)
  map_piece' {k x} hx := by
    have hx' := (frob_piece_iff P B i k x).mp hx
    exact (frob_piece_iff P C i k _).mpr ⟨f.map_piece hx'.1, f.map_piece hx'.2⟩

/-- Functoriality of `frobTensorRight` on isomorphisms. -/
noncomputable def frobRightIso {B C : GradedRBimodule F N} (i : ι) (e : B ≅ C) :
    frobTensorRight P B i ≅ frobTensorRight P C i where
  hom := frobRightMap P i e.hom
  inv := frobRightMap P i e.inv
  hom_inv_id := GradedRBimoduleHom.hom_ext fun x ↦ Prod.ext
    (congrArg (fun g : B ⟶ B ↦ g (frobRightFst P x)) e.hom_inv_id)
    (congrArg (fun g : B ⟶ B ↦ g (frobRightSnd P x)) e.hom_inv_id)
  inv_hom_id := GradedRBimoduleHom.hom_ext fun x ↦ Prod.ext
    (congrArg (fun g : C ⟶ C ↦ g (frobRightFst P x)) e.inv_hom_id)
    (congrArg (fun g : C ⟶ C ↦ g (frobRightSnd P x)) e.inv_hom_id)

/-- Functoriality of `frobTensorLeft` on morphisms. -/
noncomputable def frobLeftMap {B C : GradedRBimodule F N} (i : ι) (f : B ⟶ C) :
    frobTensorLeft P i B ⟶ frobTensorLeft P i C := opBimHom (frobRightMap P i (opBimHom f))

/-- Functoriality of `frobTensorLeft` on isomorphisms. -/
noncomputable def frobLeftIso {B C : GradedRBimodule F N} (i : ι) (e : B ≅ C) :
    frobTensorLeft P i B ≅ frobTensorLeft P i C := opBimIso (frobRightIso P i (opBimIso e))

theorem frobRightForm_pullback_frobRightMap {B C : GradedRBimodule F N} (i : ι)
    (f : B ⟶ C) (ω : InvariantForm C) :
    (InvariantForm.frobTensorRightForm P ω i).pullback (frobRightMap P i f) =
      InvariantForm.frobTensorRightForm P (ω.pullback f) i := invariantForm_ext fun _ _ ↦ rfl

theorem frobLeftLeftForm_pullback_frobLeftMap {B C : GradedRBimodule F N} (i : ι)
    (f : B ⟶ C) (ω : InvariantForm C) :
    (ω.frobLeftLeftForm P i).pullback (frobLeftMap P i f) =
      (ω.pullback f).frobLeftLeftForm P i := invariantForm_ext fun _ _ ↦ rfl

/-- Commutativity isomorphism `frobTensorLeft P i (frobTensorRight P B j) ≅
frobTensorRight P (frobTensorLeft P i B) j`. -/
noncomputable def frobLeftRightSwapIso (i j : ι) (B : GradedRBimodule F N) :
    frobTensorLeft P i (frobTensorRight P B j) ≅ frobTensorRight P (frobTensorLeft P i B) j where
  hom :=
    { toLinearMap :=
        { toFun := fun x ↦ frobRightMk P j
            (frobLeftMk P i (frobRightFst P (frobLeftFst P x)) (frobRightFst P (frobLeftSnd P x)))
            (frobLeftMk P i (frobRightSnd P (frobLeftFst P x)) (frobRightSnd P (frobLeftSnd P x)))
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_lsmul' := fun _ _ ↦ rfl
      map_rsmul' := fun _ _ ↦ rfl
      map_piece' := fun {k x} hx ↦ by
        have hx' := (frobLeft_piece_iff P i k x).mp hx
        have h1 := (frob_piece_iff P B j (k + 1) (frobLeftFst P x)).mp hx'.1
        have h2 := (frob_piece_iff P B j (k + -1) (frobLeftSnd P x)).mp hx'.2
        refine (frob_piece_iff P (frobTensorLeft P i B) j k _).mpr
          ⟨(frobLeft_piece_iff P i (k + 1) _).mpr ⟨h1.1, by
            rw [show k + 1 + -1 = k + -1 + 1 by omega]; exact h2.1⟩,
          (frobLeft_piece_iff P i (k + -1) _).mpr ⟨by
            rw [show k + -1 + 1 = k + 1 + -1 by omega]; exact h1.2, h2.2⟩⟩ }
  inv :=
    { toLinearMap :=
        { toFun := fun x ↦ frobLeftMk P i
            (frobRightMk P j (frobLeftFst P (frobRightFst P x)) (frobLeftFst P (frobRightSnd P x)))
            (frobRightMk P j (frobLeftSnd P (frobRightFst P x)) (frobLeftSnd P (frobRightSnd P x)))
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_lsmul' := fun _ _ ↦ rfl
      map_rsmul' := fun _ _ ↦ rfl
      map_piece' := fun {k x} hx ↦ by
        have hx' := (frob_piece_iff P (frobTensorLeft P i B) j k x).mp hx
        have h1 := (frobLeft_piece_iff P i (k + 1) (frobRightFst P x)).mp hx'.1
        have h2 := (frobLeft_piece_iff P i (k + -1) (frobRightSnd P x)).mp hx'.2
        refine (frobLeft_piece_iff P i k _).mpr
          ⟨(frob_piece_iff P B j (k + 1) _).mpr ⟨h1.1, by
            rw [show k + 1 + -1 = k + -1 + 1 by omega]; exact h2.1⟩,
          (frob_piece_iff P B j (k + -1) _).mpr ⟨by
            rw [show k + -1 + 1 = k + 1 + -1 by omega]; exact h1.2, h2.2⟩⟩ }
  hom_inv_id := GradedRBimoduleHom.hom_ext fun _ ↦ rfl
  inv_hom_id := GradedRBimoduleHom.hom_ext fun _ ↦ rfl

theorem frobLeftRight_form_comm (i j : ι) {B : GradedRBimodule F N} (ω : InvariantForm B) :
    ((ω.frobLeftLeftForm P i).frobTensorRightForm P j).pullback
        (frobLeftRightSwapIso P i j B).hom =
      (ω.frobTensorRightForm P j).frobLeftLeftForm P i := by
  refine invariantForm_ext fun x y ↦ ?_
  set a₁ := frobRightFst P (frobLeftFst P x); set a₂ := frobRightSnd P (frobLeftFst P x)
  set b₁ := frobRightFst P (frobLeftSnd P x); set b₂ := frobRightSnd P (frobLeftSnd P x)
  set c₁ := frobRightFst P (frobLeftFst P y); set c₂ := frobRightSnd P (frobLeftFst P y)
  set d₁ := frobRightFst P (frobLeftSnd P y); set d₂ := frobRightSnd P (frobLeftSnd P y)
  change ((demazureOp P i).demazure (ω.toFun a₁ c₂) +
      halfCoroot P i * (demazureOp P i).demazure (ω.toFun a₁ d₂ + ω.toFun b₁ c₂) +
      halfCoroot P i ^ 2 * (demazureOp P i).demazure (ω.toFun b₁ d₂)) +
    ((demazureOp P i).demazure (ω.toFun a₂ c₁) +
      halfCoroot P i * (demazureOp P i).demazure (ω.toFun a₂ d₁ + ω.toFun b₂ c₁) +
      halfCoroot P i ^ 2 * (demazureOp P i).demazure (ω.toFun b₂ d₁)) =
    (demazureOp P i).demazure (ω.toFun a₁ c₂ + ω.toFun a₂ c₁) +
    halfCoroot P i * (demazureOp P i).demazure ((ω.toFun a₁ d₂ + ω.toFun a₂ d₁) +
      (ω.toFun b₁ c₂ + ω.toFun b₂ c₁)) +
    halfCoroot P i ^ 2 * (demazureOp P i).demazure (ω.toFun b₁ d₂ + ω.toFun b₂ d₁)
  simp only [map_add, mul_add]; ring

private theorem demazureOp_lin_mul_lin (i : ι) (a₁ b₁ a₂ b₂ : soergelRing F N)
    (ha₁ : a₁ ∈ invariantsSubalgebra P i) (hb₁ : b₁ ∈ invariantsSubalgebra P i)
    (ha₂ : a₂ ∈ invariantsSubalgebra P i) (hb₂ : b₂ ∈ invariantsSubalgebra P i) :
    (demazureOp P i).demazure ((a₁ + b₁ * halfCoroot P i) * (a₂ + b₂ * halfCoroot P i)) =
      a₁ * b₂ + b₁ * a₂ := by
  have h1 : (a₁ + b₁ * halfCoroot P i) * (a₂ + b₂ * halfCoroot P i) =
      (a₁ * a₂ + b₁ * b₂ * halfCoroot P i ^ 2) + (a₁ * b₂ + b₁ * a₂) * halfCoroot P i := by ring
  rw [h1]
  have hinv1 : a₁ * a₂ + b₁ * b₂ * halfCoroot P i ^ 2 ∈ invariantsSubalgebra P i :=
    (invariantsSubalgebra P i).add_mem ((invariantsSubalgebra P i).mul_mem ha₁ ha₂)
      ((invariantsSubalgebra P i).mul_mem ((invariantsSubalgebra P i).mul_mem hb₁ hb₂)
        (by rw [sq]; exact halfCoroot_sq_mem_invariants P i))
  have hinv2 : a₁ * b₂ + b₁ * a₂ ∈ invariantsSubalgebra P i :=
    (invariantsSubalgebra P i).add_mem ((invariantsSubalgebra P i).mul_mem ha₁ hb₂)
      ((invariantsSubalgebra P i).mul_mem hb₁ ha₂)
  exact (frobenius_decomp_unique P i hinv1 hinv2).1

/-- Base compatibility on `wallBimodule P i`: pulling back `frobLeftLeftForm` on
`frobTensorLeft P i R` along `(wallOpIso P i).inv ≫
opBimHom (frobRightMap P i (regularOpIso F N).inv)` yields `frobTensorRightForm` on
`wallBimodule P i`. -/
theorem wallOpIso_form_eq (i : ι) :
    ((InvariantForm.regularForm F N).frobLeftLeftForm P i).pullback
        ((wallOpIso P i).inv ≫ opBimHom (frobRightMap P i (regularOpIso F N).inv)) =
      InvariantForm.frobTensorRightForm P (InvariantForm.regularForm F N) i := by
  refine invariantForm_ext fun p q ↦ ?_
  set f₁ : soergelRing F N := regToRing (frobRightFst P p)
  set f₂ : soergelRing F N := regToRing (frobRightSnd P p)
  set g₁ : soergelRing F N := regToRing (frobRightFst P q)
  set g₂ : soergelRing F N := regToRing (frobRightSnd P q)
  set a₁ := (demazureOp P i).demazure (f₁ * halfCoroot P i); set c₁ := (demazureOp P i).demazure f₁
  set b₁ := (demazureOp P i).demazure (f₂ * halfCoroot P i); set d₁ := (demazureOp P i).demazure f₂
  set a₂ := (demazureOp P i).demazure (g₁ * halfCoroot P i); set c₂ := (demazureOp P i).demazure g₁
  set b₂ := (demazureOp P i).demazure (g₂ * halfCoroot P i); set d₂ := (demazureOp P i).demazure g₂
  have hinv := demazureOp_mem_invariants P i
  change (demazureOp P i).demazure ((a₁ + b₁ * halfCoroot P i) * (a₂ + b₂ * halfCoroot P i)) +
    halfCoroot P i * (demazureOp P i).demazure
      ((a₁ + b₁ * halfCoroot P i) * (c₂ + d₂ * halfCoroot P i) +
       (c₁ + d₁ * halfCoroot P i) * (a₂ + b₂ * halfCoroot P i)) +
    halfCoroot P i ^ 2 *
      (demazureOp P i).demazure ((c₁ + d₁ * halfCoroot P i) * (c₂ + d₂ * halfCoroot P i)) =
    f₁ * g₂ + f₂ * g₁
  rw [map_add, demazureOp_lin_mul_lin P i a₁ b₁ a₂ b₂ (hinv _) (hinv _) (hinv _) (hinv _),
    demazureOp_lin_mul_lin P i a₁ b₁ c₂ d₂ (hinv _) (hinv _) (hinv _) (hinv _),
    demazureOp_lin_mul_lin P i c₁ d₁ a₂ b₂ (hinv _) (hinv _) (hinv _) (hinv _),
    demazureOp_lin_mul_lin P i c₁ d₁ c₂ d₂ (hinv _) (hinv _) (hinv _) (hinv _)]
  have hf₁ := frobenius_decomp P i f₁; have hf₂ := frobenius_decomp P i f₂
  have hg₁ := frobenius_decomp P i g₁; have hg₂ := frobenius_decomp P i g₂
  change f₁ = a₁ + c₁ * halfCoroot P i at hf₁; change f₂ = b₁ + d₁ * halfCoroot P i at hf₂
  change g₁ = a₂ + c₂ * halfCoroot P i at hg₁; change g₂ = b₂ + d₂ * halfCoroot P i at hg₂
  rw [hf₁, hf₂, hg₁, hg₂]; ring

/-- Naturality of `tensorWallRightIso` with respect to morphisms `f : B ⟶ C`. -/
theorem tensorWallRightIso_naturality {B C : GradedRBimodule F N} (i : ι) (f : B ⟶ C) :
    tensorMap f (𝟙 (wallBimodule P i)) ≫ (tensorWallRightIso P C i).hom =
      (tensorWallRightIso P B i).hom ≫ frobRightMap P i f :=
  tensorBimodule_hom_ext fun b _ ↦ Prod.ext (f.map_rsmul b _).symm (f.map_rsmul b _).symm

/-- Canonical isomorphism `frobTensorLeft P i.1 (bottSamelson P b l) ≅
bottSamelson P b (l ++ [i])`, built inductively using `frobLeftRightSwapIso`. -/
noncomputable def bsLeftFrobIso (b : P.Base) (i : b.support) :
    (l : List b.support) →
      frobTensorLeft P i.1 (bottSamelson P b l) ≅ bottSamelson P b (l ++ [i])
  | [] =>
    let e0 : frobTensorLeft P i.1 (regularBimodule F N) ≅ wallBimodule P i.1 :=
      (opBimIso (frobRightIso P i.1 (regularOpIso F N))).trans (wallOpIso P i.1)
    let e1 : wallBimodule P i.1 ≅ bottSamelson P b [i] :=
      (tensorWallRightIso P (regularBimodule F N) i.1).symm
    e0.trans e1
  | j :: l =>
    (frobLeftIso P i.1 (tensorWallRightIso P (bottSamelson P b l) j.1)).trans <|
      (frobLeftRightSwapIso P i.1 j.1 (bottSamelson P b l)).trans <|
        (frobRightIso P j.1 (bsLeftFrobIso b i l)).trans <|
          (tensorWallRightIso P (bottSamelson P b (l ++ [i])) j.1).symm

/-- Pulling back `bottSamelsonForm P b (l ++ [i])` along `bsLeftFrobIso` yields
`frobLeftLeftForm` of `bottSamelsonForm P b l`. -/
theorem frobLeftLeftForm_bottSamelson_eq (b : P.Base) (i : b.support) (l : List b.support) :
    (InvariantForm.bottSamelsonForm P b (l ++ [i])).pullback (bsLeftFrobIso P b i l).hom =
      (InvariantForm.bottSamelsonForm P b l).frobLeftLeftForm P i.1 := by
  induction l with
  | nil =>
    let ψ : wallBimodule P i.1 ≅ frobTensorLeft P i.1 (regularBimodule F N) :=
      (wallOpIso P i.1).symm.trans (opBimIso (frobRightIso P i.1 (regularOpIso F N))).symm
    have hinv : (bsLeftFrobIso P b i []).hom ≫
        (tensorWallRightIso P (regularBimodule F N) i.1).hom = ψ.inv := by
      refine GradedRBimoduleHom.hom_ext fun x ↦ ?_
      change (tensorWallRightIso P (regularBimodule F N) i.1).hom
        ((tensorWallRightIso P (regularBimodule F N) i.1).inv (ψ.inv x)) = ψ.inv x
      exact hom_apply_eq (tensorWallRightIso P (regularBimodule F N) i.1).inv_hom_id (ψ.inv x)
    have h1 := wallOpIso_form_eq P i.1
    refine invariantForm_ext fun x y ↦ ?_
    have hxy : (tensorWallRightIso P (regularBimodule F N) i.1).hom
        ((bsLeftFrobIso P b i []).hom x) = ψ.inv x := hom_apply_eq hinv x
    have hyy : (tensorWallRightIso P (regularBimodule F N) i.1).hom
        ((bsLeftFrobIso P b i []).hom y) = ψ.inv y := hom_apply_eq hinv y
    change (InvariantForm.frobTensorRightForm P (InvariantForm.regularForm F N) i.1).toFun
      ((tensorWallRightIso P (regularBimodule F N) i.1).hom ((bsLeftFrobIso P b i []).hom x))
      ((tensorWallRightIso P (regularBimodule F N) i.1).hom ((bsLeftFrobIso P b i []).hom y)) = _
    rw [hxy, hyy, ← h1]
    change ((InvariantForm.regularForm F N).frobLeftLeftForm P i.1).toFun
      (ψ.hom (ψ.inv x)) (ψ.hom (ψ.inv y)) = _
    rw [iso_inv_hom_apply ψ x, iso_inv_hom_apply ψ y]; rfl
  | cons j l ih =>
    have hstep : (bsLeftFrobIso P b i (j :: l)).hom ≫
        (tensorWallRightIso P (bottSamelson P b (l ++ [i])) j.1).hom =
        frobLeftMap P i.1 (tensorWallRightIso P (bottSamelson P b l) j.1).hom ≫
          (frobLeftRightSwapIso P i.1 j.1 (bottSamelson P b l)).hom ≫
            frobRightMap P j.1 (bsLeftFrobIso P b i l).hom := by
      refine GradedRBimoduleHom.hom_ext fun x ↦ ?_
      exact iso_inv_hom_apply (tensorWallRightIso P (bottSamelson P b (l ++ [i])) j.1) _
    refine invariantForm_ext fun x y ↦ ?_
    have h1 := hom_apply_eq hstep x; have h2 := hom_apply_eq hstep y
    change (InvariantForm.frobTensorRightForm P
        (InvariantForm.bottSamelsonForm P b (l ++ [i])) j.1).toFun
      (((bsLeftFrobIso P b i (j :: l)).hom ≫
        (tensorWallRightIso P (bottSamelson P b (l ++ [i])) j.1).hom) x)
      (((bsLeftFrobIso P b i (j :: l)).hom ≫
        (tensorWallRightIso P (bottSamelson P b (l ++ [i])) j.1).hom) y) = _
    rw [h1, h2]
    have hform : InvariantForm.frobLeftLeftForm P i.1
          (InvariantForm.bottSamelsonForm P b (j :: l)) =
        (((InvariantForm.frobTensorRightForm P
            (InvariantForm.bottSamelsonForm P b (l ++ [i])) j.1).pullback
          (frobRightMap P j.1 (bsLeftFrobIso P b i l).hom)).pullback
          (frobLeftRightSwapIso P i.1 j.1 (bottSamelson P b l)).hom).pullback
          (frobLeftMap P i.1 (tensorWallRightIso P (bottSamelson P b l) j.1).hom) := by
      rw [frobRightForm_pullback_frobRightMap, ih, frobLeftRight_form_comm,
        frobLeftLeftForm_pullback_frobLeftMap]; rfl
    rw [hform]; rfl

/-- Coherence between `tensorWallLeftIso ≫ bsLeftFrobIso` and `bottSamelsonAppendIso`. -/
theorem tensorWallLeftIso_comp_bsLeftFrobIso (b : P.Base) (i : b.support) (l : List b.support) :
    (tensorWallLeftIso P i.1 (bottSamelson P b l)).hom ≫ (bsLeftFrobIso P b i l).hom =
      (tensorIso (tensorLeftUnitor (wallBimodule P i.1)).symm
        (Iso.refl (bottSamelson P b l))).hom ≫
        (bottSamelsonAppendIso P b [i] l).hom := by
  induction l with
  | nil =>
    refine tensorBimodule_hom_ext fun p r ↦ ?_
    apply iso_hom_injective (tensorWallRightIso P (regularBimodule F N) i.1)
    let L : tensorBimodule (wallBimodule P i.1) (regularBimodule F N) ⟶
        frobTensorRight P (regularBimodule F N) i.1 :=
      (tensorWallLeftIso P i.1 (regularBimodule F N)).hom ≫ (bsLeftFrobIso P b i []).hom ≫
        (tensorWallRightIso P (regularBimodule F N) i.1).hom
    let R : tensorBimodule (wallBimodule P i.1) (regularBimodule F N) ⟶
        frobTensorRight P (regularBimodule F N) i.1 :=
      (tensorIso (tensorLeftUnitor (wallBimodule P i.1)).symm
          (Iso.refl (regularBimodule F N))).hom ≫
        (bottSamelsonAppendIso P b [i] []).hom ≫
        (tensorWallRightIso P (regularBimodule F N) i.1).hom
    have htm : tmul (wallBimodule P i.1) (regularBimodule F N) p r =
        (tensorBimodule (wallBimodule P i.1) (regularBimodule F N)).rsmul
          (tmul (wallBimodule P i.1) (regularBimodule F N) p (ringToReg 1)) (regToRing r) := by
      change tmul _ _ p r = tmul _ _ p ((regularBimodule F N).rsmul (ringToReg 1) (regToRing r))
      have hr1 : (regularBimodule F N).rsmul (ringToReg 1) (regToRing r) = r := by
        change regToRing r * (1 : soergelRing F N) = regToRing r; exact mul_one _
      rw [hr1]; rfl
    change L (tmul _ _ p r) = R (tmul _ _ p r)
    rw [htm, L.map_rsmul, R.map_rsmul]
    congr 1
    have hcomp : (bsLeftFrobIso P b i []).hom ≫
        (tensorWallRightIso P (regularBimodule F N) i.1).hom =
        opBimHom (frobRightMap P i.1 (regularOpIso F N).hom) ≫ (wallOpIso P i.1).hom :=
      GradedRBimoduleHom.hom_ext fun _ ↦
        iso_inv_hom_apply (tensorWallRightIso P (regularBimodule F N) i.1) _
    have hstep := hom_apply_eq hcomp ((tensorWallLeftIso P i.1 (regularBimodule F N)).hom
      (tmul (wallBimodule P i.1) (regularBimodule F N) p (ringToReg 1)))
    change (tensorWallRightIso P (regularBimodule F N) i.1).hom
      ((bsLeftFrobIso P b i []).hom _) = _ at hstep
    change (tensorWallRightIso P (regularBimodule F N) i.1).hom
      ((bsLeftFrobIso P b i []).hom
        ((tensorWallLeftIso P i.1 (regularBimodule F N)).hom
          (tmul (wallBimodule P i.1) (regularBimodule F N) p (ringToReg 1)))) = _
    rw [hstep]
    have h1 : (tensorWallLeftIso P i.1 (regularBimodule F N)).hom
        (tmul (wallBimodule P i.1) (regularBimodule F N) p (ringToReg 1)) =
        frobLeftMk P i.1 (frobRightFst P ((wallOpIso P i.1).hom (toOp p)))
          (frobRightSnd P ((wallOpIso P i.1).hom (toOp p))) :=
      Prod.ext (by change regToRing _ * 1 = regToRing _; exact mul_one _)
        (by change regToRing _ * 1 = regToRing _; exact mul_one _)
    rw [h1]
    have hL : (opBimHom (frobRightMap P i.1 (regularOpIso F N).hom) ≫ (wallOpIso P i.1).hom)
        (frobLeftMk P i.1 (frobRightFst P ((wallOpIso P i.1).hom (toOp p)))
          (frobRightSnd P ((wallOpIso P i.1).hom (toOp p)))) = p :=
      congrArg ofOp (iso_hom_inv_apply (wallOpIso P i.1) (toOp p))
    have hR : R (tmul (wallBimodule P i.1) (regularBimodule F N) p (ringToReg 1)) = p := by
      change (tensorWallRightIso P (regularBimodule F N) i.1).hom
        ((tensorBimodule (regularBimodule F N) (wallBimodule P i.1)).rsmul
          (tmul (regularBimodule F N) (wallBimodule P i.1) (ringToReg 1) p) 1) = p
      rw [(tensorBimodule (regularBimodule F N) (wallBimodule P i.1)).rsmul_one]
      exact Prod.ext (by change regToRing _ * 1 = regToRing _; exact mul_one _)
        (by change regToRing _ * 1 = regToRing _; exact mul_one _)
    exact hL.trans hR.symm
  | cons j l ih =>
    refine tensorBimodule_hom_ext fun p x ↦ ?_
    induction x using tensorBimodule_induction with
    | ht c q =>
      have hcomm : (tensorWallLeftIso P i.1 (bottSamelson P b (j :: l))).hom
          (tmul (wallBimodule P i.1) (bottSamelson P b (j :: l)) p (tmul _ _ c q)) =
          (frobLeftIso P i.1 (tensorWallRightIso P (bottSamelson P b l) j.1)).inv
            ((frobLeftRightSwapIso P i.1 j.1 (bottSamelson P b l)).inv
              (frobRightMk P j
                ((tensorWallLeftIso P i.1 (bottSamelson P b l)).hom
                  (tmul (wallBimodule P i.1) (bottSamelson P b l) p
                    ((bottSamelson P b l).rsmul c (regToRing (frobRightFst P q)))))
                ((tensorWallLeftIso P i.1 (bottSamelson P b l)).hom
                  (tmul (wallBimodule P i.1) (bottSamelson P b l) p
                    ((bottSamelson P b l).rsmul c (regToRing (frobRightSnd P q))))))) := by
        apply iso_hom_injective (frobLeftIso P i.1 (tensorWallRightIso P (bottSamelson P b l) j.1))
        rw [iso_inv_hom_apply (frobLeftIso P i.1 (tensorWallRightIso P (bottSamelson P b l) j.1))]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          exact ((bottSamelson P b l).lsmul_rsmul_comm _ _ c).symm
      change (bsLeftFrobIso P b i (j :: l)).hom
        ((tensorWallLeftIso P i.1 (bottSamelson P b (j :: l))).hom
          (tmul (wallBimodule P i.1) (bottSamelson P b (j :: l)) p (tmul _ _ c q))) = _
      rw [hcomm]
      have hsimp : (bsLeftFrobIso P b i (j :: l)).hom
          ((frobLeftIso P i.1 (tensorWallRightIso P (bottSamelson P b l) j.1)).inv
            ((frobLeftRightSwapIso P i.1 j.1 (bottSamelson P b l)).inv
              (frobRightMk P j
                ((tensorWallLeftIso P i.1 (bottSamelson P b l)).hom
                  (tmul _ _ p ((bottSamelson P b l).rsmul c (regToRing (frobRightFst P q)))))
                ((tensorWallLeftIso P i.1 (bottSamelson P b l)).hom
                  (tmul _ _ p ((bottSamelson P b l).rsmul c (regToRing (frobRightSnd P q)))))))) =
          (tensorWallRightIso P (bottSamelson P b (l ++ [i])) j.1).inv
            (frobRightMk P j
              ((bsLeftFrobIso P b i l).hom ((tensorWallLeftIso P i.1 (bottSamelson P b l)).hom
                (tmul _ _ p ((bottSamelson P b l).rsmul c (regToRing (frobRightFst P q))))))
              ((bsLeftFrobIso P b i l).hom ((tensorWallLeftIso P i.1 (bottSamelson P b l)).hom
                (tmul _ _ p ((bottSamelson P b l).rsmul c (regToRing (frobRightSnd P q))))))) := by
        change (tensorWallRightIso P (bottSamelson P b (l ++ [i])) j.1).inv
          (frobRightMap P j.1 (bsLeftFrobIso P b i l).hom
            ((frobLeftRightSwapIso P i.1 j.1 (bottSamelson P b l)).hom
              ((frobLeftIso P i.1 (tensorWallRightIso P (bottSamelson P b l) j.1)).hom _))) = _
        rw [iso_inv_hom_apply (frobLeftIso P i.1
            (tensorWallRightIso P (bottSamelson P b l) j.1)),
          iso_inv_hom_apply (frobLeftRightSwapIso P i.1 j.1 (bottSamelson P b l))]
        rfl
      rw [hsimp]
      apply iso_hom_injective (tensorWallRightIso P (bottSamelson P b (l ++ [i])) j.1)
      rw [iso_inv_hom_apply (tensorWallRightIso P (bottSamelson P b (l ++ [i])) j.1)]
      let G : tensorBimodule (wallBimodule P i.1) (bottSamelson P b l) ⟶
          bottSamelson P b (l ++ [i]) :=
        (tensorIso (tensorLeftUnitor (wallBimodule P i.1)).symm (Iso.refl _)).hom ≫
          (bottSamelsonAppendIso P b [i] l).hom
      have hih₁ := hom_apply_eq ih (tmul (wallBimodule P i.1) (bottSamelson P b l) p
        ((bottSamelson P b l).rsmul c (regToRing (frobRightFst P q))))
      have hih₂ := hom_apply_eq ih (tmul (wallBimodule P i.1) (bottSamelson P b l) p
        ((bottSamelson P b l).rsmul c (regToRing (frobRightSnd P q))))
      change (bsLeftFrobIso P b i l).hom
        ((tensorWallLeftIso P i.1 (bottSamelson P b l)).hom _) = G _ at hih₁ hih₂
      rw [hih₁, hih₂]
      refine Prod.ext ?_ ?_
      · change G ((tensorBimodule (wallBimodule P i.1) (bottSamelson P b l)).rsmul
          (tmul _ _ p c) (regToRing (frobRightFst P q))) = _
        rw [G.map_rsmul]; rfl
      · change G ((tensorBimodule (wallBimodule P i.1) (bottSamelson P b l)).rsmul
          (tmul _ _ p c) (regToRing (frobRightSnd P q))) = _
        rw [G.map_rsmul]; rfl
    | hadd x₁ x₂ h₁ h₂ =>
      let F₁ := (tensorWallLeftIso P i.1 (bottSamelson P b (j :: l))).hom ≫
        (bsLeftFrobIso P b i (j :: l)).hom
      let F₂ := (tensorIso (tensorLeftUnitor (wallBimodule P i.1)).symm
        (Iso.refl (bottSamelson P b (j :: l)))).hom ≫ (bottSamelsonAppendIso P b [i] (j :: l)).hom
      let x₁' : bottSamelson P b (j :: l) := x₁; let x₂' : bottSamelson P b (j :: l) := x₂
      have hta := tmul_add_right (wallBimodule P i.1) (bottSamelson P b (j :: l)) p x₁' x₂'
      change F₁ (tmul (wallBimodule P i.1) (bottSamelson P b (j :: l)) p (x₁' + x₂')) =
        F₂ (tmul (wallBimodule P i.1) (bottSamelson P b (j :: l)) p (x₁' + x₂'))
      rw [hta, F₁.map_add, F₂.map_add]
      exact congrArg₂ (· + ·) h₁ h₂

/-- **Inductive formula for `bsRightForm`**: `bsRightForm P b (i :: l)` pulls back to
`(bsRightForm P b l).frobLeftLeftForm P i.1`. -/
theorem bsRightForm_cons_eq_frobLeftLeftForm (b : P.Base) (i : b.support) (l : List b.support) :
    (bsRightForm P b (i :: l)).pullback
        (opBimHom (frobRightMap P i.1 (opBimOpIso (bottSamelson P b l)).hom) ≫
          opBimHom (tensorWallRightIso P (bottSamelson P b l) i.1).inv) =
      (bsRightForm P b l).frobLeftLeftForm P i.1 := by
  let ιMap : frobTensorLeft P i.1 (bottSamelson P b l).opBim ⟶ (bottSamelson P b (i :: l)).opBim :=
    opBimHom (frobRightMap P i.1 (opBimOpIso (bottSamelson P b l)).hom) ≫
      opBimHom (tensorWallRightIso P (bottSamelson P b l) i.1).inv
  have hcomp : ιMap ≫ (bottSamelsonOpIso P b (i :: l)).hom =
      frobLeftMap P i.1 (bottSamelsonOpIso P b l).hom ≫
        (bsLeftFrobIso P b i l.reverse).hom ≫
          (eqToIso (congrArg (bottSamelson P b) (List.reverse_cons).symm)).hom := by
    have h1 : ιMap ≫
        (tensorOpIso (bottSamelson P b l) (wallBimodule P i.1)).hom ≫
        (tensorIso (wallOpIso P i.1) (bottSamelsonOpIso P b l)).hom =
        frobLeftMap P i.1 (bottSamelsonOpIso P b l).hom ≫
          (tensorWallLeftIso P i.1 (bottSamelson P b l.reverse)).inv := by
      refine GradedRBimoduleHom.hom_ext fun x ↦ ?_
      have hL : (ιMap ≫ (tensorOpIso (bottSamelson P b l) (wallBimodule P i.1)).hom ≫
          (tensorIso (wallOpIso P i.1) (bottSamelsonOpIso P b l)).hom) x =
          tmul (wallBimodule P i.1) (bottSamelson P b l.reverse)
            ((wallOpIso P i.1).hom (toOp (frobRightMk P i.1 (ringToReg 1) (ringToReg 0))))
            ((bottSamelsonOpIso P b l).hom (frobLeftFst P x)) +
          tmul (wallBimodule P i.1) (bottSamelson P b l.reverse)
            ((wallOpIso P i.1).hom (toOp (frobRightMk P i.1 (ringToReg 0) (ringToReg 1))))
            ((bottSamelsonOpIso P b l).hom (frobLeftSnd P x)) := by
        change tensorMap (wallOpIso P i.1).hom (bottSamelsonOpIso P b l).hom
          ((tensorOpIso (bottSamelson P b l) (wallBimodule P i.1)).hom
            (toOp (tmul (bottSamelson P b l) (wallBimodule P i.1) (ofOp (frobLeftFst P x))
                (frobRightMk P i.1 (ringToReg 1) (ringToReg 0)) +
              tmul (bottSamelson P b l) (wallBimodule P i.1) (ofOp (frobLeftSnd P x))
                (frobRightMk P i.1 (ringToReg 0) (ringToReg 1))))) = _
        rw [show toOp (tmul (bottSamelson P b l) (wallBimodule P i.1) (ofOp (frobLeftFst P x))
              (frobRightMk P i.1 (ringToReg 1) (ringToReg 0)) +
            tmul (bottSamelson P b l) (wallBimodule P i.1) (ofOp (frobLeftSnd P x))
              (frobRightMk P i.1 (ringToReg 0) (ringToReg 1))) =
            toOp (tmul (bottSamelson P b l) (wallBimodule P i.1) (ofOp (frobLeftFst P x))
              (frobRightMk P i.1 (ringToReg 1) (ringToReg 0))) +
            toOp (tmul (bottSamelson P b l) (wallBimodule P i.1) (ofOp (frobLeftSnd P x))
              (frobRightMk P i.1 (ringToReg 0) (ringToReg 1))) from rfl,
          map_add, map_add]; rfl
      have hR : (frobLeftMap P i.1 (bottSamelsonOpIso P b l).hom ≫
          (tensorWallLeftIso P i.1 (bottSamelson P b l.reverse)).inv) x =
          tmul (wallBimodule P i.1) (bottSamelson P b l.reverse)
            ((wallOpIso P i.1).hom (toOp (frobRightMk P i.1 (ringToReg 1) (ringToReg 0))))
            ((bottSamelsonOpIso P b l).hom (frobLeftFst P x)) +
          tmul (wallBimodule P i.1) (bottSamelson P b l.reverse)
            ((wallOpIso P i.1).hom (toOp (frobRightMk P i.1 (ringToReg 0) (ringToReg 1))))
            ((bottSamelsonOpIso P b l).hom (frobLeftSnd P x)) := by
        let y := frobLeftMap P i.1 (bottSamelsonOpIso P b l).hom x
        change (tensorOpIso (wallBimodule P i.1) (bottSamelson P b l.reverse)).inv
          ((tensorIso (Iso.refl (bottSamelson P b l.reverse).opBim) (wallOpIso P i.1)).inv
            (tmul (bottSamelson P b l.reverse).opBim (wallBimodule P i.1) (toOp (frobLeftFst P y))
                (frobRightMk P i.1 (ringToReg 1) (ringToReg 0)) +
              tmul (bottSamelson P b l.reverse).opBim (wallBimodule P i.1) (toOp (frobLeftSnd P y))
                (frobRightMk P i.1 (ringToReg 0) (ringToReg 1)))) = _
        rw [map_add, map_add]; rfl
      exact hL.trans hR.symm
    calc ιMap ≫ (bottSamelsonOpIso P b (i :: l)).hom
        = ((ιMap ≫ (tensorOpIso (bottSamelson P b l) (wallBimodule P i.1)).hom ≫
            (tensorIso (wallOpIso P i.1) (bottSamelsonOpIso P b l)).hom) ≫
            ((tensorIso (tensorLeftUnitor (wallBimodule P i.1)).symm
              (Iso.refl (bottSamelson P b l.reverse))).hom ≫
              (bottSamelsonAppendIso P b [i] l.reverse).hom)) ≫
            (eqToIso (congrArg (bottSamelson P b) (List.reverse_cons).symm)).hom :=
          GradedRBimoduleHom.hom_ext fun _ ↦ rfl
      _ = ((frobLeftMap P i.1 (bottSamelsonOpIso P b l).hom ≫
            (tensorWallLeftIso P i.1 (bottSamelson P b l.reverse)).inv) ≫
            ((tensorWallLeftIso P i.1 (bottSamelson P b l.reverse)).hom ≫
              (bsLeftFrobIso P b i l.reverse).hom)) ≫
            (eqToIso (congrArg (bottSamelson P b) (List.reverse_cons).symm)).hom := by
          rw [h1, ← tensorWallLeftIso_comp_bsLeftFrobIso]
      _ = _ := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hcast : ∀ {l₁ l₂ : List b.support} (h : l₁ = l₂),
      (InvariantForm.bottSamelsonForm P b l₂).pullback
        (eqToIso (congrArg (bottSamelson P b) h)).hom =
      InvariantForm.bottSamelsonForm P b l₁ := by
    rintro l₁ _ rfl; exact invariantForm_ext fun _ _ ↦ rfl
  refine invariantForm_ext fun x y ↦ ?_
  have h1 := hom_apply_eq hcomp x; have h2 := hom_apply_eq hcomp y
  change (InvariantForm.bottSamelsonForm P b (i :: l).reverse).toFun
    ((ιMap ≫ (bottSamelsonOpIso P b (i :: l)).hom) x)
    ((ιMap ≫ (bottSamelsonOpIso P b (i :: l)).hom) y) = _
  rw [h1, h2]
  have hform : (bsRightForm P b l).frobLeftLeftForm P i.1 =
      (((InvariantForm.bottSamelsonForm P b (i :: l).reverse).pullback
        (eqToIso (congrArg (bottSamelson P b) (List.reverse_cons).symm)).hom).pullback
        (bsLeftFrobIso P b i l.reverse).hom).pullback
        (frobLeftMap P i.1 (bottSamelsonOpIso P b l).hom) := by
    rw [hcast (List.reverse_cons).symm, frobLeftLeftForm_bottSamelson_eq,
      frobLeftLeftForm_pullback_frobLeftMap]; rfl
  rw [hform]; rfl

end LeftRightCompat

/-! ### Localization Comparison (Lemma 0) -/

section LemmaZero

variable {ι : Type uι} {F : Type uF} {M : Type uM} {N : Type uN}
  [Field F] [AddCommGroup M] [AddCommGroup N] [Module F M] [Module F N] [CharZero F]
  [Finite ι] (P : RootPairing ι F M N) [P.IsCrystallographic] [P.IsReduced]

/-- The Coxeter sign `(-1)^{ℓ(w)} ∈ F` for `w : P.weylGroup` relative to base `b : P.Base`. -/
noncomputable def coxeterSign (b : P.Base) (w : P.weylGroup) : F :=
  (-1 : F) ^ (TauCeti.weylCoxeterSystem P b).length w

@[simp] theorem coxeterSign_one (b : P.Base) : coxeterSign P b 1 = 1 := by simp [coxeterSign]

theorem coxeterSign_ne_zero (b : P.Base) (w : P.weylGroup) : coxeterSign P b w ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

theorem coxeterSign_mul_simple (b : P.Base) (w : P.weylGroup) (i : b.support) :
    coxeterSign P b (w * RootPairing.weylGroup.ofIdx P i.1) = -coxeterSign P b w := by
  let cs := TauCeti.weylCoxeterSystem P b
  rw [← weylCoxeterSystem_simple P b i]; dsimp only [coxeterSign]
  rcases cs.length_mul_simple w i with h | h
  · rw [h, pow_succ]; ring
  · rw [← h, pow_succ]; ring

omit [AddCommGroup M] [Module F M] [CharZero F] [Finite ι] [P.IsCrystallographic]
  [P.IsReduced] in
private theorem exists_denom_locLeft {B : GradedRBimodule F N} (v : LocLeft B) :
    ∃ (d : soergelRing F N), d ≠ 0 ∧ ∃ z : B,
      (algebraMap (soergelRing F N) (soergelFrac F N) d) • v = locMap B z := by
  refine TensorProduct.inductionOn (motive := fun v : LocLeft B ↦
      ∃ (d : soergelRing F N), d ≠ 0 ∧ ∃ z : B,
        (algebraMap (soergelRing F N) (soergelFrac F N) d) • v = locMap B z) v ?_ ?_
  · intro k x
    obtain ⟨a, d, hd_mem, hd⟩ := IsFractionRing.div_surjective (A := soergelRing F N) k
    have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd_mem
    let x' : B := x
    refine ⟨d, hd0, B.lsmul a x', ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← hd, mul_div_cancel₀ _ fun h0 ↦
        hd0 ((IsFractionRing.injective (soergelRing F N) (soergelFrac F N)) (by simpa using h0)),
      locMap_lsmul]
    change algebraMap (soergelRing F N) (soergelFrac F N) a ⊗ₜ[soergelRing F N] x =
      (algebraMap (soergelRing F N) (soergelFrac F N) a) •
        ((1 : soergelFrac F N) ⊗ₜ[soergelRing F N] x)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · intro v₁ v₂ ih₁ ih₂
    rcases ih₁ with ⟨d₁, hd₁, z₁, hz₁⟩; rcases ih₂ with ⟨d₂, hd₂, z₂, hz₂⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, B.lsmul d₂ z₁ + B.lsmul d₁ z₂, ?_⟩
    rw [locMap_add, locMap_lsmul, locMap_lsmul, ← hz₁, ← hz₂, map_mul, smul_add,
      ← mul_smul, ← mul_smul, mul_comm (algebraMap _ _ d₂) (algebraMap _ _ d₁)]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem ne_mul_ofIdx (w : P.weylGroup) (i : ι) :
    w ≠ w * RootPairing.weylGroup.ofIdx P i := fun h ↦ by
  have hs1 : RootPairing.weylGroup.ofIdx P i = 1 := by simpa using congrArg (w⁻¹ * ·) h.symm
  have hΛ := weylAlgEquiv_ofIdx_halfCoroot P i
  rw [hs1, weylAlgEquiv_one] at hΛ
  have h2 : (2 : F) • halfCoroot P i = 0 := by rw [two_smul]; linear_combination hΛ
  have h0 : halfCoroot P i = 0 := by
    have := congrArg ((2 : F)⁻¹ • ·) h2
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, smul_zero] at this
  exact one_ne_zero (by rw [← demazureOp_halfCoroot P i, h0, map_zero])

omit [AddCommGroup M] [Module F M] [CharZero F] [Finite ι] [P.IsCrystallographic]
  [P.IsReduced] in
private theorem form_sum_left {B : GradedRBimodule F N} (ω : InvariantForm B)
    {α : Type*} (s : Finset α) (u : α → B) (v : B) :
    ω.toFun (∑ a ∈ s, u a) v = ∑ a ∈ s, ω.toFun (u a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ω.zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ω.add_left, ih]

omit [AddCommGroup M] [Module F M] [CharZero F] [Finite ι] [P.IsCrystallographic]
  [P.IsReduced] in
private theorem form_sum_right {B : GradedRBimodule F N} (ω : InvariantForm B)
    {α : Type*} (s : Finset α) (u : B) (v : α → B) :
    ω.toFun u (∑ a ∈ s, v a) = ∑ a ∈ s, ω.toFun u (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ω.zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ω.add_right, ih]

omit [CharZero F] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem exists_lsmul_eigen_decomp {B : GradedRBimodule F N}
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (x : B) :
    ∃ (d : soergelRing F N), d ≠ 0 ∧ ∃ (S : Finset P.weylGroup) (xs : P.weylGroup → B),
      B.lsmul d x = ∑ w ∈ S, xs w ∧ ∀ w ∈ S, locMap B (xs w) ∈ eigenspace P B w := by
  classical
  have hx : locMap B x ∈ ⨆ w : P.weylGroup, eigenspace P B w := by
    rw [hW]; trivial
  rw [Submodule.mem_iSup_iff_exists_dfinsupp] at hx
  obtain ⟨f, hf⟩ := hx
  choose d hd z hz using fun w : P.weylGroup ↦ exists_denom_locLeft (B := B) (f w).1
  let D : soergelRing F N := ∏ w ∈ f.support, d w
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ ↦ hd w
  let xs : P.weylGroup → B := fun w ↦ B.lsmul (∏ u ∈ f.support.erase w, d u) (z w)
  refine ⟨D, hD, f.support, xs, ?_, ?_⟩
  · refine locMap_injective_of_isLeftTorsionFree hT ?_
    have hms : locMap B (toLeftMod (∑ w ∈ f.support, xs w)) =
        ∑ w ∈ f.support, locMap B (toLeftMod (xs w)) :=
      map_sum (locMap B) (fun w ↦ toLeftMod (xs w)) f.support
    rw [locMap_lsmul, ← hf, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
    change (algebraMap (soergelRing F N) (soergelFrac F N) D) •
      ∑ w ∈ f.support, (f w).1 = locMap B (toLeftMod (∑ w ∈ f.support, xs w))
    rw [Finset.smul_sum, hms]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hsplit : D = (∏ u ∈ f.support.erase w, d u) * d w :=
      (Finset.prod_erase_mul f.support d hw).symm
    change (algebraMap (soergelRing F N) (soergelFrac F N) D) • (f w).1 =
      locMap B (B.lsmul (∏ u ∈ f.support.erase w, d u) (z w))
    rw [hsplit, map_mul, mul_smul, hz w, locMap_lsmul]
  · intro w hw
    have hsplit : D = (∏ u ∈ f.support.erase w, d u) * d w :=
      (Finset.prod_erase_mul f.support d hw).symm
    change locMap B (B.lsmul (∏ u ∈ f.support.erase w, d u) (z w)) ∈ eigenspace P B w
    rw [locMap_lsmul, ← hz w, ← mul_smul, ← map_mul, ← hsplit]
    exact (eigenspace P B w).smul_mem _ (f w).2

omit [CharZero F] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem rsmul_eq_lsmul_weyl_of_mem_eigenspace {B : GradedRBimodule F N}
    (hT : IsLeftTorsionFree B) {w : P.weylGroup} {x : B}
    (hx : locMap B x ∈ eigenspace P B w) (r : soergelRing F N) :
    B.rsmul x r = B.lsmul (weylAlgEquiv P w r) x :=
  locMap_injective_of_isLeftTorsionFree hT (by rw [← locRsmul_locMap, hx r, locMap_lsmul])

omit [CharZero F] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem toFun_eq_zero_of_ne_eigenspace {B : GradedRBimodule F N}
    (hT : IsLeftTorsionFree B) (ω : InvariantForm B) {w₁ w₂ : P.weylGroup} (hne : w₁ ≠ w₂)
    {x y : B} (hx : locMap B x ∈ eigenspace P B w₁)
    (hy : locMap B y ∈ eigenspace P B w₂) :
    ω.toFun x y = 0 := by
  have hdiff : ∃ r : soergelRing F N, weylAlgEquiv P w₁ r ≠ weylAlgEquiv P w₂ r := by
    by_contra hall
    push Not at hall
    apply hne
    apply weylCoweightEquiv_injective P
    ext v
    have h := hall (SymmetricAlgebra.ι F N v)
    rw [weylAlgEquiv_ι, weylAlgEquiv_ι] at h
    exact SymmetricAlgebra.ι_injective F N h
  obtain ⟨r, hr⟩ := hdiff
  have heq : weylAlgEquiv P w₁ r * ω.toFun x y = weylAlgEquiv P w₂ r * ω.toFun x y := by
    rw [← ω.lsmul_left, ← rsmul_eq_lsmul_weyl_of_mem_eigenspace P hT hx, ω.rsmul_adj,
      rsmul_eq_lsmul_weyl_of_mem_eigenspace P hT hy, ω.lsmul_right]
  have hmul : (weylAlgEquiv P w₁ r - weylAlgEquiv P w₂ r) * ω.toFun x y = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hr)

omit [CharZero F] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem rightForm_eq_zero_of_ne_eigenspace {B : GradedRBimodule F N}
    (hT : IsLeftTorsionFree B) (ω : InvariantForm B.opBim) {w₁ w₂ : P.weylGroup} (hne : w₁ ≠ w₂)
    {x y : B} (hx : locMap B x ∈ eigenspace P B w₁)
    (hy : locMap B y ∈ eigenspace P B w₂) :
    ω.toFun (toOp x) (toOp y) = 0 := by
  have hdiff : ∃ r : soergelRing F N, weylAlgEquiv P w₁⁻¹ r ≠ weylAlgEquiv P w₂⁻¹ r := by
    by_contra hall
    push Not at hall
    apply hne
    have hinv : w₁⁻¹ = w₂⁻¹ := by
      apply weylCoweightEquiv_injective P
      ext v
      have h := hall (SymmetricAlgebra.ι F N v)
      rw [weylAlgEquiv_ι, weylAlgEquiv_ι] at h
      exact SymmetricAlgebra.ι_injective F N h
    exact inv_injective hinv
  obtain ⟨r, hr⟩ := hdiff
  have h1 : B.lsmul r x = B.rsmul x (weylAlgEquiv P w₁⁻¹ r) := by
    rw [rsmul_eq_lsmul_weyl_of_mem_eigenspace P hT hx, ← weylAlgEquiv_mul, mul_inv_cancel,
      weylAlgEquiv_one]
  have h2 : B.lsmul r y = B.rsmul y (weylAlgEquiv P w₂⁻¹ r) := by
    rw [rsmul_eq_lsmul_weyl_of_mem_eigenspace P hT hy, ← weylAlgEquiv_mul, mul_inv_cancel,
      weylAlgEquiv_one]
  have heq : weylAlgEquiv P w₁⁻¹ r * ω.toFun (toOp x) (toOp y) =
      weylAlgEquiv P w₂⁻¹ r * ω.toFun (toOp x) (toOp y) := by
    rw [← ω.lsmul_left, opBim_lsmul, ofOp_toOp, ← h1]
    have hadj := ω.rsmul_adj r (toOp x) (toOp y)
    rw [opBim_rsmul, opBim_rsmul, ofOp_toOp, ofOp_toOp] at hadj
    rw [hadj, h2]
    change ω.toFun (toOp x) (B.opBim.lsmul (weylAlgEquiv P w₂⁻¹ r) (toOp y)) = _
    rw [ω.lsmul_right]
  have hmul : (weylAlgEquiv P w₁⁻¹ r - weylAlgEquiv P w₂⁻¹ r) * ω.toFun (toOp x) (toOp y) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hr)

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem eq_or_eq_mul_ofIdx_of_invariants {w u : P.weylGroup} {i : ι}
    (hinv : ∀ z ∈ invariantsSubalgebra P i, weylAlgEquiv P u z = weylAlgEquiv P w z) :
    u = w ∨ u = w * RootPairing.weylGroup.ofIdx P i := by
  let g : P.weylGroup := w⁻¹ * u
  have hg_inv : ∀ z ∈ invariantsSubalgebra P i, weylAlgEquiv P g z = z := fun z hz ↦ by
    change weylAlgEquiv P (w⁻¹ * u) z = z
    rw [weylAlgEquiv_mul, hinv z hz, ← weylAlgEquiv_mul, inv_mul_cancel, weylAlgEquiv_one]
  have hΛ2 : (weylAlgEquiv P g (halfCoroot P i)) ^ 2 = (halfCoroot P i) ^ 2 := by
    rw [← map_pow, hg_inv (halfCoroot P i ^ 2) (by rw [sq]; exact halfCoroot_sq_mem_invariants P i)]
  have hΛpm : weylAlgEquiv P g (halfCoroot P i) = halfCoroot P i ∨
      weylAlgEquiv P g (halfCoroot P i) = -halfCoroot P i := by
    have hmul : (weylAlgEquiv P g (halfCoroot P i) - halfCoroot P i) *
        (weylAlgEquiv P g (halfCoroot P i) + halfCoroot P i) = 0 := by
      linear_combination hΛ2
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases hΛpm with hplus | hminus
  · left
    have hg1 : g = 1 := by
      apply weylCoweightEquiv_injective P; ext v
      apply SymmetricAlgebra.ι_injective F N
      rw [← weylAlgEquiv_ι, weylCoweightEquiv_one]
      change weylAlgEquiv P g (SymmetricAlgebra.ι F N v) = SymmetricAlgebra.ι F N v
      have hdec := frobenius_decomp P i (SymmetricAlgebra.ι F N v)
      conv_lhs => rw [hdec]
      rw [map_add, map_mul (weylAlgEquiv P g), hg_inv _ (demazureOp_mem_invariants P i _),
        hg_inv _ (demazureOp_mem_invariants P i _), hplus]
      exact hdec.symm
    have : w * g = w := by rw [hg1, mul_one]
    simpa [g] using this
  · right
    have hgs : g = RootPairing.weylGroup.ofIdx P i := by
      apply weylCoweightEquiv_injective P; ext v
      apply SymmetricAlgebra.ι_injective F N
      rw [← weylAlgEquiv_ι, ← weylAlgEquiv_ι]
      have hdec := frobenius_decomp P i (SymmetricAlgebra.ι F N v)
      conv_lhs => rw [hdec]
      conv_rhs => rw [hdec]
      rw [map_add, map_mul (weylAlgEquiv P g), map_add,
        map_mul (weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i)),
        hg_inv _ (demazureOp_mem_invariants P i _),
        hg_inv _ (demazureOp_mem_invariants P i _), hminus,
        (mem_invariantsSubalgebra P i _).mp (demazureOp_mem_invariants P i _),
        (mem_invariantsSubalgebra P i _).mp (demazureOp_mem_invariants P i _),
        weylAlgEquiv_ofIdx_halfCoroot]
    have : w * g = w * RootPairing.weylGroup.ofIdx P i := by rw [hgs]
    simpa [g] using this

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem frobRight_eigen_split {C : GradedRBimodule F N}
    (hT : IsLeftTorsionFree C) (hW : HasWeylSupport P C) {i : ι} {w : P.weylGroup}
    {x : frobTensorRight P C i} (hx : locMap _ x ∈ eigenspace P (frobTensorRight P C i) w) :
    frobRightFst P x = C.lsmul (weylAlgEquiv P w (halfCoroot P i)) (frobRightSnd P x) ∧
    ∃ (d : soergelRing F N), d ≠ 0 ∧ ∃ (bp bm : C),
      locMap C bp ∈ eigenspace P C w ∧
      locMap C bm ∈ eigenspace P C (w * RootPairing.weylGroup.ofIdx P i) ∧
      C.lsmul d (frobRightSnd P x) = bp + bm := by
  classical
  have hTfrob : IsLeftTorsionFree (frobTensorRight P C i) :=
    fun r y hr hy ↦ Prod.ext (hT r (frobRightFst P y) hr (congrArg Prod.fst hy))
      (hT r (frobRightSnd P y) hr (congrArg Prod.snd hy))
  have hrsmul : ∀ r, (frobTensorRight P C i).rsmul x r =
      (frobTensorRight P C i).lsmul (weylAlgEquiv P w r) x :=
    rsmul_eq_lsmul_weyl_of_mem_eigenspace P hTfrob hx
  have hfst : frobRightFst P x =
      C.lsmul (weylAlgEquiv P w (halfCoroot P i)) (frobRightSnd P x) := by
    have hΛ := congrArg Prod.snd (hrsmul (halfCoroot P i))
    have h0 : (demazureOp P i).demazure (halfCoroot P i * halfCoroot P i) = 0 :=
      demazureOp_eq_zero_of_mem_invariants P i (halfCoroot_sq_mem_invariants P i)
    have h1 : (demazureOp P i).demazure (halfCoroot P i) = 1 := demazureOp_halfCoroot P i
    change C.rsmul (frobRightFst P x) ((demazureOp P i).demazure (halfCoroot P i)) +
        C.rsmul (frobRightSnd P x) ((demazureOp P i).demazure (halfCoroot P i * halfCoroot P i)) =
      C.lsmul (weylAlgEquiv P w (halfCoroot P i)) (frobRightSnd P x) at hΛ
    rwa [h0, h1, C.rsmul_one, C.rsmul_zero, add_zero] at hΛ
  refine ⟨hfst, ?_⟩
  obtain ⟨d, hd, S, xs, hsum, heig⟩ := exists_lsmul_eigen_decomp P hT hW (frobRightSnd P x)
  have hinv_b : ∀ z ∈ invariantsSubalgebra P i,
      C.rsmul (frobRightSnd P x) z =
        C.lsmul (weylAlgEquiv P w z) (frobRightSnd P x) := fun z hz ↦ by
    have h := congrArg Prod.snd (hrsmul z)
    rw [frob_rsmul_inv P C i x hz] at h
    exact h
  have hzero : ∀ u ∈ S, u ≠ w → u ≠ w * RootPairing.weylGroup.ofIdx P i → xs u = 0 := by
    intro u hu huw huws
    have hnot : ¬ (∀ z ∈ invariantsSubalgebra P i, weylAlgEquiv P u z = weylAlgEquiv P w z) :=
      fun hall ↦ (eq_or_eq_mul_ofIdx_of_invariants P hall).elim huw huws
    push Not at hnot
    obtain ⟨z, hz, hne⟩ := hnot
    have heq : ∑ v ∈ S, locMap C (C.lsmul (weylAlgEquiv P v z - weylAlgEquiv P w z)
        (xs v)) = 0 := by
      have h0 : ∑ v ∈ S, C.lsmul (weylAlgEquiv P v z - weylAlgEquiv P w z) (xs v) = 0 := by
        have h1 : ∑ v ∈ S, C.lsmul (weylAlgEquiv P v z) (xs v) =
            ∑ v ∈ S, C.rsmul (xs v) z := Finset.sum_congr rfl fun v hv ↦
          (rsmul_eq_lsmul_weyl_of_mem_eigenspace P hT (heig v hv) z).symm
        have h2 : ∀ T : Finset P.weylGroup,
            ∑ v ∈ T, C.rsmul (xs v) z = C.rsmul (∑ v ∈ T, xs v) z := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => simp [C.rsmul_zero_left]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, C.rsmul_add, ih]
        have h3 : ∀ T : Finset P.weylGroup,
            ∑ v ∈ T, C.lsmul (weylAlgEquiv P w z) (xs v) =
            C.lsmul (weylAlgEquiv P w z) (∑ v ∈ T, xs v) := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => simp [C.lsmul_zero_right]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, C.lsmul_add, ih]
        have h4 : ∑ v ∈ S, C.lsmul (weylAlgEquiv P v z - weylAlgEquiv P w z) (xs v) =
            (∑ v ∈ S, C.lsmul (weylAlgEquiv P v z) (xs v)) -
            (∑ v ∈ S, C.lsmul (weylAlgEquiv P w z) (xs v)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [sub_eq_add_neg, C.add_lsmul, ← neg_one_mul, C.lsmul_mul, ← map_one (algebraMap F _),
            ← map_neg, C.lsmul_algebraMap', neg_one_smul, sub_eq_add_neg]
        rw [h4, h1, h2 S, h3 S, ← hsum, ← C.lsmul_rsmul_comm, hinv_b z hz, ← C.lsmul_mul,
          mul_comm d, C.lsmul_mul, sub_self]
      have hms : ∑ v ∈ S, locMap C (C.lsmul (weylAlgEquiv P v z - weylAlgEquiv P w z) (xs v)) =
          locMap C (∑ v ∈ S, toLeftMod
            (C.lsmul (weylAlgEquiv P v z - weylAlgEquiv P w z) (xs v))) :=
        (map_sum (locMap C)
          (fun v ↦ toLeftMod (C.lsmul (weylAlgEquiv P v z - weylAlgEquiv P w z) (xs v))) S).symm
      have h0' : (∑ v ∈ S, toLeftMod
          (C.lsmul (weylAlgEquiv P v z - weylAlgEquiv P w z) (xs v))) = 0 := h0
      rw [hms, h0', map_zero]
    have hterm : locMap C (C.lsmul (weylAlgEquiv P u z - weylAlgEquiv P w z) (xs u)) = 0 := by
      have hind := (iSupIndep_def.mp (eigenspace_iSupIndep P C)) u
      have hmem1 : locMap C (C.lsmul (weylAlgEquiv P u z - weylAlgEquiv P w z) (xs u)) ∈
          eigenspace P C u := by
        rw [locMap_lsmul]; exact (eigenspace P C u).smul_mem _ (heig u hu)
      have hmem2 : -locMap C (C.lsmul (weylAlgEquiv P u z - weylAlgEquiv P w z) (xs u)) ∈
          ⨆ (v : P.weylGroup) (_ : v ≠ u), eigenspace P C v := by
        have hsplit := Finset.add_sum_erase S
          (fun v ↦ locMap C (C.lsmul (weylAlgEquiv P v z - weylAlgEquiv P w z) (xs v))) hu
        rw [heq] at hsplit
        rw [eq_neg_of_add_eq_zero_left hsplit, neg_neg]
        refine Submodule.sum_mem _ fun v hv ↦ ?_
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
        refine Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem hvu ?_)
        rw [locMap_lsmul]; exact (eigenspace P C v).smul_mem _ (heig v hvS)
      exact Submodule.disjoint_def.mp hind _ hmem1 (by simpa using Submodule.neg_mem _ hmem2)
    have h0 : C.lsmul (weylAlgEquiv P u z - weylAlgEquiv P w z) (xs u) = 0 :=
      locMap_injective_of_isLeftTorsionFree hT (hterm.trans (map_zero _).symm)
    exact hT _ _ (sub_ne_zero.mpr hne) h0
  let s := RootPairing.weylGroup.ofIdx P i
  let bp : C := if w ∈ S then xs w else 0
  let bm : C := if w * s ∈ S then xs (w * s) else 0
  refine ⟨d, hd, bp, bm, ?_, ?_, ?_⟩
  · by_cases hw : w ∈ S
    · simp only [bp, hw, ↓reduceIte]; exact heig w hw
    · simp [bp, hw]
  · by_cases hws : w * s ∈ S
    · simp only [bm, hws, ↓reduceIte]; exact heig (w * s) hws
    · simp [bm, hws]
  · rw [hsum]
    have hne_s : w ≠ w * s := ne_mul_ofIdx P w i
    have hsub : ∑ u ∈ S, xs u =
        (∑ u ∈ S.filter (fun u ↦ u = w ∨ u = w * s), xs u) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ S) fun u hu hnot ↦ ?_
      simp only [Finset.mem_filter, not_and, not_or] at hnot
      exact hzero u hu (hnot hu).1 (hnot hu).2
    rw [hsub]
    by_cases hw : w ∈ S <;> by_cases hws : w * s ∈ S
    · have hfilt : S.filter (fun u ↦ u = w ∨ u = w * s) = {w, w * s} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ h.elim (fun e ↦ ⟨e ▸ hw, Or.inl e⟩)
          (fun e ↦ ⟨e ▸ hws, Or.inr e⟩)⟩
      rw [hfilt, Finset.sum_pair hne_s]; simp [bp, bm, hw, hws]
    · have hfilt : S.filter (fun u ↦ u = w ∨ u = w * s) = {w} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.elim id (fun e ↦ absurd (e ▸ h.1) hws), fun e ↦ ⟨e ▸ hw, Or.inl e⟩⟩
      rw [hfilt, Finset.sum_singleton]; simp [bp, bm, hw, hws]
    · have hfilt : S.filter (fun u ↦ u = w ∨ u = w * s) = {w * s} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.elim (fun e ↦ absurd (e ▸ h.1) hw) id, fun e ↦ ⟨e ▸ hws, Or.inr e⟩⟩
      rw [hfilt, Finset.sum_singleton]; simp [bp, bm, hw, hws]
    · have hfilt : S.filter (fun u ↦ u = w ∨ u = w * s) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_or]
        intro hu; exact ⟨fun e ↦ hw (e ▸ hu), fun e ↦ hws (e ▸ hu)⟩
      rw [hfilt, Finset.sum_empty]; simp [bp, bm, hw, hws]

/-- **Localization form identity**: on `w`-eigen-elements of `bottSamelson P b l`, the right form
`bsRightForm` equals `coxeterSign P b w` times `weylAlgEquiv P w⁻¹` applied to the left form
`bottSamelsonForm`. -/
theorem bsRightForm_eq_coxeterSign_weylInv_bsLeftForm (b : P.Base) (l : List b.support)
    (w : P.weylGroup) {x y : bottSamelson P b l}
    (hx : locMap _ x ∈ eigenspace P (bottSamelson P b l) w)
    (hy : locMap _ y ∈ eigenspace P (bottSamelson P b l) w) :
    (bsRightForm P b l).toFun (toOp x) (toOp y) =
      coxeterSign P b w •
        weylAlgEquiv P w⁻¹ ((InvariantForm.bottSamelsonForm P b l).toFun x y) := by
  induction l generalizing w with
  | nil =>
    by_cases hw : w = 1
    · subst hw
      rw [coxeterSign_one, one_smul, inv_one, weylAlgEquiv_one]; rfl
    · have hx0 : x = (0 : regularBimodule F N) := by
        have hT := isLeftTorsionFree_of_isGradedFree
          (isGradedFree_of_isSoergelBimodule P (IsSoergelBimodule.bottSamelson (b := b) []))
        have heq := rsmul_eq_lsmul_weyl_of_mem_eigenspace P hT hx
        have hdiff : ∃ r : soergelRing F N, weylAlgEquiv P w r ≠ r := by
          by_contra hall; push Not at hall; apply hw
          apply weylCoweightEquiv_injective P; ext v
          have h := hall (SymmetricAlgebra.ι F N v)
          rw [weylAlgEquiv_ι] at h; simpa using SymmetricAlgebra.ι_injective F N h
        obtain ⟨r, hr⟩ := hdiff
        have h0 : (weylAlgEquiv P w r - r) * regToRing x = 0 := by
          have h := heq r; change r * regToRing x = weylAlgEquiv P w r * regToRing x at h
          linear_combination -h
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hr)
      rw [show x = 0 from hx0, show toOp (0 : bottSamelson P b []) = 0 from rfl,
        (bsRightForm P b []).zero_left, (InvariantForm.bottSamelsonForm P b []).zero_left,
        map_zero, smul_zero]
  | cons i l ih =>
    let C := bottSamelson P b l
    let e := tensorWallRightIso P C i.1
    have hTC : IsLeftTorsionFree C := isLeftTorsionFree_of_isGradedFree
      (isGradedFree_of_isSoergelBimodule P (IsSoergelBimodule.bottSamelson l))
    have hWC : HasWeylSupport P C :=
      hasWeylSupport_of_isSoergelBimodule P (IsSoergelBimodule.bottSamelson l)
    let x' : frobTensorRight P C i.1 := e.hom x
    let y' : frobTensorRight P C i.1 := e.hom y
    have hx' : locMap _ x' ∈ eigenspace P (frobTensorRight P C i.1) w :=
      (locMapHom_locMap e.hom x).symm ▸ locMapHom_mem_eigenspace P e.hom hx
    have hy' : locMap _ y' ∈ eigenspace P (frobTensorRight P C i.1) w :=
      (locMapHom_locMap e.hom y).symm ▸ locMapHom_mem_eigenspace P e.hom hy
    obtain ⟨hfst_x, d₁, hd₁, b1p, b1m, hb1p, hb1m, hsplit₁⟩ := frobRight_eigen_split P hTC hWC hx'
    obtain ⟨hfst_y, d₂, hd₂, b2p, b2m, hb2p, hb2m, hsplit₂⟩ := frobRight_eigen_split P hTC hWC hy'
    set s := RootPairing.weylGroup.ofIdx P i.1
    set Λ := halfCoroot P i.1
    let ωL := InvariantForm.bottSamelsonForm P b l
    let ωR := bsRightForm P b l
    have hL_eq : (InvariantForm.bottSamelsonForm P b (i :: l)).toFun x y =
        (InvariantForm.frobTensorRightForm P ωL i.1).toFun x' y' := rfl
    let x'' : frobTensorLeft P i.1 C.opBim :=
      frobLeftMk P i.1 (toOp (frobRightFst P x')) (toOp (frobRightSnd P x'))
    let y'' : frobTensorLeft P i.1 C.opBim :=
      frobLeftMk P i.1 (toOp (frobRightFst P y')) (toOp (frobRightSnd P y'))
    have hR_eq : (bsRightForm P b (i :: l)).toFun (toOp x) (toOp y) =
        (ωR.frobLeftLeftForm P i.1).toFun x'' y'' := by
      have hpull := bsRightForm_cons_eq_frobLeftLeftForm P b i l
      rw [← iso_hom_inv_apply e x, ← iso_hom_inv_apply e y]
      exact (congrFun (congrFun (congrArg InvariantForm.toFun hpull) x'') y'')
    rw [hL_eq, hR_eq]
    have hd_ne : weylAlgEquiv P w⁻¹ (d₁ * d₂) ≠ 0 :=
      (map_ne_zero_iff _ (weylAlgEquiv P w⁻¹).injective).mpr (mul_ne_zero hd₁ hd₂)
    apply mul_left_cancel₀ hd_ne
    have hne_ws : w ≠ w * s := ne_mul_ofIdx P w i.1
    have hL_lhs : weylAlgEquiv P w⁻¹ (d₁ * d₂) *
        (coxeterSign P b w • weylAlgEquiv P w⁻¹
          ((InvariantForm.frobTensorRightForm P ωL i.1).toFun x' y')) =
        (2 : F) • (Λ * (coxeterSign P b w • weylAlgEquiv P w⁻¹ (ωL.toFun b1p b2p) +
          coxeterSign P b w • weylAlgEquiv P w⁻¹ (ωL.toFun b1m b2m))) := by
      have h1 : (InvariantForm.frobTensorRightForm P ωL i.1).toFun x' y' =
          (2 : F) • (weylAlgEquiv P w Λ * ωL.toFun (frobRightSnd P x') (frobRightSnd P y')) := by
        change ωL.toFun (frobRightFst P x') (frobRightSnd P y') +
          ωL.toFun (frobRightSnd P x') (frobRightFst P y') = _
        rw [hfst_x, hfst_y, ωL.lsmul_left, ωL.lsmul_right, two_smul]
      have h2 : d₁ * d₂ * ωL.toFun (frobRightSnd P x') (frobRightSnd P y') =
          ωL.toFun b1p b2p + ωL.toFun b1m b2m := by
        rw [mul_assoc, ← ωL.lsmul_right, ← ωL.lsmul_left, hsplit₁, hsplit₂,
          ωL.add_left, ωL.add_right, ωL.add_right,
          toFun_eq_zero_of_ne_eigenspace P hTC ωL hne_ws hb1p hb2m,
          toFun_eq_zero_of_ne_eigenspace P hTC ωL hne_ws.symm hb1m hb2p, add_zero, zero_add]
      rw [h1, map_smul, map_mul (weylAlgEquiv P w⁻¹) (weylAlgEquiv P w Λ), ← weylAlgEquiv_mul,
        inv_mul_cancel, weylAlgEquiv_one, mul_smul_comm, mul_smul_comm,
        show weylAlgEquiv P w⁻¹ (d₁ * d₂) * (Λ *
            weylAlgEquiv P w⁻¹ (ωL.toFun (frobRightSnd P x') (frobRightSnd P y'))) =
          Λ * weylAlgEquiv P w⁻¹ (d₁ * d₂ * ωL.toFun (frobRightSnd P x') (frobRightSnd P y')) by
          rw [map_mul (weylAlgEquiv P w⁻¹) (d₁ * d₂)]; ring,
        h2, map_add, smul_comm (coxeterSign P b w) (2 : F), ← mul_smul_comm, smul_add]
    rw [hL_lhs]
    have hihp := ih w hb1p hb2p
    have hihm := ih (w * s) hb1m hb2m
    have hss : s * s = 1 := by
      dsimp only [s]; rw [← weylCoxeterSystem_simple P b i]
      exact (weylCoxeterSystem P b).simple_mul_simple_self i
    have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hss
    have hws_inv : (w * s)⁻¹ = s * w⁻¹ := by rw [mul_inv_rev, hs_inv]
    have hminus_term : -weylAlgEquiv P s (ωR.toFun (toOp b1m) (toOp b2m)) =
        coxeterSign P b w • weylAlgEquiv P w⁻¹ (ωL.toFun b1m b2m) := by
      have h2 := congrArg (weylAlgEquiv P s) hihm
      rw [coxeterSign_mul_simple, neg_smul, map_neg, map_smul, hws_inv, ← weylAlgEquiv_mul,
        ← mul_assoc, hss, one_mul] at h2
      rw [h2, neg_neg]
    rw [← hihp, ← hminus_term]
    have hTfrob : IsLeftTorsionFree (frobTensorRight P C i.1) :=
      fun r z hr hz ↦ Prod.ext (hTC r (frobRightFst P z) hr (congrArg Prod.fst hz))
        (hTC r (frobRightSnd P z) hr (congrArg Prod.snd hz))
    have hmul_x : (frobTensorLeft P i.1 C.opBim).lsmul (weylAlgEquiv P w⁻¹ d₁) x'' =
        frobLeftMk P i.1 (toOp (C.lsmul d₁ (frobRightFst P x')))
          (toOp (C.lsmul d₁ (frobRightSnd P x'))) := by
      have h := rsmul_eq_lsmul_weyl_of_mem_eigenspace P hTfrob hx' (weylAlgEquiv P w⁻¹ d₁)
      rw [← weylAlgEquiv_mul, mul_inv_cancel, weylAlgEquiv_one] at h
      exact Prod.ext (congrArg (fun z ↦ toOp (frobRightFst P z)) h)
        (congrArg (fun z ↦ toOp (frobRightSnd P z)) h)
    have hmul_y : (frobTensorLeft P i.1 C.opBim).lsmul (weylAlgEquiv P w⁻¹ d₂) y'' =
        frobLeftMk P i.1 (toOp (C.lsmul d₂ (frobRightFst P y')))
          (toOp (C.lsmul d₂ (frobRightSnd P y'))) := by
      have h := rsmul_eq_lsmul_weyl_of_mem_eigenspace P hTfrob hy' (weylAlgEquiv P w⁻¹ d₂)
      rw [← weylAlgEquiv_mul, mul_inv_cancel, weylAlgEquiv_one] at h
      exact Prod.ext (congrArg (fun z ↦ toOp (frobRightFst P z)) h)
        (congrArg (fun z ↦ toOp (frobRightSnd P z)) h)
    have hscale : weylAlgEquiv P w⁻¹ (d₁ * d₂) *
        (ωR.frobLeftLeftForm P i.1).toFun x'' y'' =
        (ωR.frobLeftLeftForm P i.1).toFun
          (frobLeftMk P i.1 (toOp (C.lsmul d₁ (frobRightFst P x')))
            (toOp (C.lsmul d₁ (frobRightSnd P x'))))
          (frobLeftMk P i.1 (toOp (C.lsmul d₂ (frobRightFst P y')))
            (toOp (C.lsmul d₂ (frobRightSnd P y')))) := by
      rw [map_mul, mul_assoc, ← (ωR.frobLeftLeftForm P i.1).lsmul_right,
        ← (ωR.frobLeftLeftForm P i.1).lsmul_left, hmul_x, hmul_y]
    rw [hscale]
    have ha₁ : C.lsmul d₁ (frobRightFst P x') = C.rsmul b1p Λ - C.rsmul b1m Λ := by
      rw [hfst_x, ← C.lsmul_mul, mul_comm d₁, C.lsmul_mul, hsplit₁, C.lsmul_add,
        rsmul_eq_lsmul_weyl_of_mem_eigenspace P hTC hb1p Λ,
        rsmul_eq_lsmul_weyl_of_mem_eigenspace P hTC hb1m Λ,
        weylAlgEquiv_mul, weylAlgEquiv_ofIdx_halfCoroot, map_neg,
        show C.lsmul (-weylAlgEquiv P w Λ) b1m = -C.lsmul (weylAlgEquiv P w Λ) b1m by
          rw [← neg_one_mul, C.lsmul_mul, ← map_one (algebraMap F _), ← map_neg,
            C.lsmul_algebraMap', neg_one_smul], sub_neg_eq_add]
    have ha₂ : C.lsmul d₂ (frobRightFst P y') = C.rsmul b2p Λ - C.rsmul b2m Λ := by
      rw [hfst_y, ← C.lsmul_mul, mul_comm d₂, C.lsmul_mul, hsplit₂, C.lsmul_add,
        rsmul_eq_lsmul_weyl_of_mem_eigenspace P hTC hb2p Λ,
        rsmul_eq_lsmul_weyl_of_mem_eigenspace P hTC hb2m Λ,
        weylAlgEquiv_mul, weylAlgEquiv_ofIdx_halfCoroot, map_neg,
        show C.lsmul (-weylAlgEquiv P w Λ) b2m = -C.lsmul (weylAlgEquiv P w Λ) b2m by
          rw [← neg_one_mul, C.lsmul_mul, ← map_one (algebraMap F _), ← map_neg,
            C.lsmul_algebraMap', neg_one_smul], sub_neg_eq_add]
    have hortho₁ : ωR.toFun (toOp b1p) (toOp b2m) = 0 :=
      rightForm_eq_zero_of_ne_eigenspace P hTC ωR hne_ws hb1p hb2m
    have hortho₂ : ωR.toFun (toOp b1m) (toOp b2p) = 0 :=
      rightForm_eq_zero_of_ne_eigenspace P hTC ωR hne_ws.symm hb1m hb2p
    set fp := ωR.toFun (toOp b1p) (toOp b2p)
    set fm := ωR.toFun (toOp b1m) (toOp b2m)
    have hAA : ωR.toFun (toOp (C.lsmul d₁ (frobRightFst P x')))
        (toOp (C.lsmul d₂ (frobRightFst P y'))) = Λ ^ 2 * fp + Λ ^ 2 * fm := by
      rw [ha₁, ha₂, sub_eq_add_neg, sub_eq_add_neg]
      change ωR.toFun (C.opBim.lsmul Λ (toOp b1p) + -C.opBim.lsmul Λ (toOp b1m))
        (C.opBim.lsmul Λ (toOp b2p) + -C.opBim.lsmul Λ (toOp b2m)) = _
      rw [ωR.add_left, ωR.add_right, ωR.add_right, ωR.neg_left, ωR.neg_right, ωR.neg_right,
        ωR.neg_left, ωR.lsmul_left, ωR.lsmul_left, ωR.lsmul_left, ωR.lsmul_left,
        ωR.lsmul_right, ωR.lsmul_right, ωR.lsmul_right, ωR.lsmul_right, hortho₁, hortho₂]
      ring
    have hAB : ωR.toFun (toOp (C.lsmul d₁ (frobRightFst P x')))
        (toOp (C.lsmul d₂ (frobRightSnd P y'))) +
        ωR.toFun (toOp (C.lsmul d₁ (frobRightSnd P x')))
        (toOp (C.lsmul d₂ (frobRightFst P y'))) =
        (2 : F) • (Λ * fp) - (2 : F) • (Λ * fm) := by
      rw [ha₁, ha₂, hsplit₁, hsplit₂, sub_eq_add_neg, sub_eq_add_neg]
      change ωR.toFun (C.opBim.lsmul Λ (toOp b1p) + -C.opBim.lsmul Λ (toOp b1m))
          (toOp b2p + toOp b2m) +
        ωR.toFun (toOp b1p + toOp b1m)
          (C.opBim.lsmul Λ (toOp b2p) + -C.opBim.lsmul Λ (toOp b2m)) = _
      rw [ωR.add_left, ωR.add_left, ωR.add_right, ωR.add_right, ωR.add_right, ωR.add_right,
        ωR.neg_left, ωR.neg_left, ωR.neg_right, ωR.neg_right,
        ωR.lsmul_left, ωR.lsmul_left, ωR.lsmul_left, ωR.lsmul_left,
        ωR.lsmul_right, ωR.lsmul_right, ωR.lsmul_right, ωR.lsmul_right,
        hortho₁, hortho₂, two_smul, two_smul]
      ring
    have hBB : ωR.toFun (toOp (C.lsmul d₁ (frobRightSnd P x')))
        (toOp (C.lsmul d₂ (frobRightSnd P y'))) = fp + fm := by
      rw [hsplit₁, hsplit₂]
      change ωR.toFun (toOp b1p + toOp b1m) (toOp b2p + toOp b2m) = _
      rw [ωR.add_left, ωR.add_right, ωR.add_right, hortho₁, hortho₂]; ring
    change (demazureOp P i.1).demazure (ωR.toFun (toOp (C.lsmul d₁ (frobRightFst P x')))
        (toOp (C.lsmul d₂ (frobRightFst P y')))) +
      Λ * (demazureOp P i.1).demazure (ωR.toFun (toOp (C.lsmul d₁ (frobRightFst P x')))
        (toOp (C.lsmul d₂ (frobRightSnd P y'))) +
        ωR.toFun (toOp (C.lsmul d₁ (frobRightSnd P x')))
        (toOp (C.lsmul d₂ (frobRightFst P y')))) +
      Λ ^ 2 * (demazureOp P i.1).demazure (ωR.toFun (toOp (C.lsmul d₁ (frobRightSnd P x')))
        (toOp (C.lsmul d₂ (frobRightSnd P y')))) = _
    rw [hAA, hAB, hBB]
    have hΛ2_inv : Λ ^ 2 ∈ invariantsSubalgebra P i.1 := by
      rw [sq]; exact halfCoroot_sq_mem_invariants P i.1
    have hdecp := frobenius_decomp P i.1 fp
    have hdecm := frobenius_decomp P i.1 fm
    have hs_fm : weylAlgEquiv P s fm =
        (demazureOp P i.1).demazure (fm * Λ) - (demazureOp P i.1).demazure fm * Λ := by
      conv_lhs => rw [hdecm]
      rw [map_add, map_mul (weylAlgEquiv P s),
        (mem_invariantsSubalgebra P i.1 _).mp (demazureOp_mem_invariants P i.1 _),
        (mem_invariantsSubalgebra P i.1 _).mp (demazureOp_mem_invariants P i.1 _),
        weylAlgEquiv_ofIdx_halfCoroot]
      ring
    rw [map_add, map_sub, map_add, demazureOp_smul, demazureOp_smul,
      demazureOp_mul_of_mem_invariants P i.1 hΛ2_inv,
      demazureOp_mul_of_mem_invariants P i.1 hΛ2_inv,
      mul_comm Λ fp, mul_comm Λ fm, two_smul, two_smul, two_smul, hs_fm]
    have hkey := congrArg (2 * Λ * ·) hdecp
    linear_combination -hkey

/-- **Lemma 0 (`bs_adjoint_right_iff_left`)**: a pair of Bott–Samelson bimodule morphisms
`f : BS(l₁) ⟶ BS(l₂)` and `g : BS(l₂) ⟶ BS(l₁)` are adjoint with respect to the canonical
left-`R`-bilinear forms `bottSamelsonForm` if and only if they are adjoint with respect to the
canonical right-`R`-bilinear forms `bsRightForm`. -/
theorem bs_adjoint_right_iff_left (b : P.Base) (l₁ l₂ : List b.support)
    (f : bottSamelson P b l₁ ⟶ bottSamelson P b l₂)
    (g : bottSamelson P b l₂ ⟶ bottSamelson P b l₁) :
    (∀ x y, (InvariantForm.bottSamelsonForm P b l₂).toFun (f x) y =
        (InvariantForm.bottSamelsonForm P b l₁).toFun x (g y)) ↔
      (∀ x y, (bsRightForm P b l₂).toFun (toOp (f x)) (toOp y) =
        (bsRightForm P b l₁).toFun (toOp x) (toOp (g y))) := by
  let B₁ := bottSamelson P b l₁; let B₂ := bottSamelson P b l₂
  have hT₁ : IsLeftTorsionFree B₁ := isLeftTorsionFree_of_isGradedFree
    (isGradedFree_of_isSoergelBimodule P (IsSoergelBimodule.bottSamelson l₁))
  have hT₂ : IsLeftTorsionFree B₂ := isLeftTorsionFree_of_isGradedFree
    (isGradedFree_of_isSoergelBimodule P (IsSoergelBimodule.bottSamelson l₂))
  have hW₁ : HasWeylSupport P B₁ :=
    hasWeylSupport_of_isSoergelBimodule P (IsSoergelBimodule.bottSamelson l₁)
  have hW₂ : HasWeylSupport P B₂ :=
    hasWeylSupport_of_isSoergelBimodule P (IsSoergelBimodule.bottSamelson l₂)
  have hTop : ∀ l : List b.support, IsLeftTorsionFree (bottSamelson P b l).opBim := fun l ↦ by
    have hTrev := isLeftTorsionFree_of_isGradedFree
      (isGradedFree_of_isSoergelBimodule P (IsSoergelBimodule.bottSamelson l.reverse))
    intro r x hr hx
    apply iso_hom_injective (bottSamelsonOpIso P b l); rw [map_zero]
    exact hTrev r _ hr (by rw [← (bottSamelsonOpIso P b l).hom.map_lsmul, hx, map_zero])
  have hWop : ∀ l : List b.support, HasWeylSupport P (bottSamelson P b l).opBim := fun l ↦
    hasWeylSupport_of_iso P (bottSamelsonOpIso P b l).symm
      (hasWeylSupport_of_isSoergelBimodule P (IsSoergelBimodule.bottSamelson l.reverse))
  have hop_eig : ∀ {B : GradedRBimodule F N} (hTBop : IsLeftTorsionFree B.opBim)
      {w : P.weylGroup} {z : B},
      locMap B.opBim (toOp z) ∈ eigenspace P B.opBim w →
        locMap B z ∈ eigenspace P B w⁻¹ := fun {B} hTBop {w z} hz r ↦ by
    have h := rsmul_eq_lsmul_weyl_of_mem_eigenspace P hTBop hz (weylAlgEquiv P w⁻¹ r)
    change B.lsmul (weylAlgEquiv P w⁻¹ r) z =
      B.rsmul z (weylAlgEquiv P w (weylAlgEquiv P w⁻¹ r)) at h
    rw [← weylAlgEquiv_mul, mul_inv_cancel, weylAlgEquiv_one] at h
    rw [locRsmul_locMap, ← h, locMap_lsmul]
  constructor
  · intro hL x y
    obtain ⟨d₁, hd₁, S₁, xs, hsum₁, heig₁⟩ :=
      exists_lsmul_eigen_decomp P (hTop l₁) (hWop l₁) (toOp x)
    obtain ⟨d₂, hd₂, S₂, ys, hsum₂, heig₂⟩ :=
      exists_lsmul_eigen_decomp P (hTop l₂) (hWop l₂) (toOp y)
    apply mul_left_cancel₀ (mul_ne_zero hd₁ hd₂)
    have hmulL : d₁ * d₂ * (bsRightForm P b l₂).toFun (toOp (f x)) (toOp y) =
        ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂, (bsRightForm P b l₂).toFun (toOp (f (ofOp (xs w₁)))) (ys w₂) := by
      rw [mul_assoc, ← (bsRightForm P b l₂).lsmul_right, ← (bsRightForm P b l₂).lsmul_left,
        show B₂.opBim.lsmul d₁ (toOp (f x)) = (opBimHom f) (B₁.opBim.lsmul d₁ (toOp x)) from
          ((opBimHom f).map_lsmul d₁ (toOp x)).symm,
        hsum₁, hsum₂, map_sum, form_sum_left]
      exact Finset.sum_congr rfl fun w₁ _ ↦ form_sum_right _ S₂ _ _
    have hmulR : d₁ * d₂ * (bsRightForm P b l₁).toFun (toOp x) (toOp (g y)) =
        ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂, (bsRightForm P b l₁).toFun (xs w₁) (toOp (g (ofOp (ys w₂)))) := by
      rw [mul_assoc, ← (bsRightForm P b l₁).lsmul_right, ← (bsRightForm P b l₁).lsmul_left,
        show B₁.opBim.lsmul d₂ (toOp (g y)) = (opBimHom g) (B₂.opBim.lsmul d₂ (toOp y)) from
          ((opBimHom g).map_lsmul d₂ (toOp y)).symm,
        hsum₁, hsum₂, map_sum, form_sum_left]
      exact Finset.sum_congr rfl fun w₁ _ ↦ form_sum_right _ S₂ _ _
    rw [hmulL, hmulR]
    refine Finset.sum_congr rfl fun w₁ hw₁ ↦ Finset.sum_congr rfl fun w₂ hw₂ ↦ ?_
    have hx_e : locMap B₁ (ofOp (xs w₁)) ∈ eigenspace P B₁ w₁⁻¹ :=
      hop_eig (hTop l₁) (heig₁ w₁ hw₁)
    have hy_e : locMap B₂ (ofOp (ys w₂)) ∈ eigenspace P B₂ w₂⁻¹ :=
      hop_eig (hTop l₂) (heig₂ w₂ hw₂)
    have hfx_e : locMap B₂ (f (ofOp (xs w₁))) ∈ eigenspace P B₂ w₁⁻¹ := by
      have h := locMapHom_mem_eigenspace P f hx_e
      change locMapHom f (locMap (bottSamelson P b l₁) (ofOp (xs w₁))) ∈ _ at h
      rwa [locMapHom_locMap] at h
    have hgy_e : locMap B₁ (g (ofOp (ys w₂))) ∈ eigenspace P B₁ w₂⁻¹ := by
      have h := locMapHom_mem_eigenspace P g hy_e
      change locMapHom g (locMap (bottSamelson P b l₂) (ofOp (ys w₂))) ∈ _ at h
      rwa [locMapHom_locMap] at h
    change (bsRightForm P b l₂).toFun (toOp (f (ofOp (xs w₁)))) (toOp (ofOp (ys w₂))) =
      (bsRightForm P b l₁).toFun (toOp (ofOp (xs w₁))) (toOp (g (ofOp (ys w₂))))
    by_cases heq : w₁ = w₂
    · subst heq
      rw [bsRightForm_eq_coxeterSign_weylInv_bsLeftForm P b l₂ w₁⁻¹ hfx_e hy_e,
        bsRightForm_eq_coxeterSign_weylInv_bsLeftForm P b l₁ w₁⁻¹ hx_e hgy_e, hL]
    · have hinv_ne : w₁⁻¹ ≠ w₂⁻¹ := fun h ↦ heq (inv_injective h)
      rw [rightForm_eq_zero_of_ne_eigenspace P hT₂ (bsRightForm P b l₂) hinv_ne hfx_e hy_e,
        rightForm_eq_zero_of_ne_eigenspace P hT₁ (bsRightForm P b l₁) hinv_ne hx_e hgy_e]
  · intro hR x y
    obtain ⟨d₁, hd₁, S₁, xs, hsum₁, heig₁⟩ := exists_lsmul_eigen_decomp P hT₁ hW₁ x
    obtain ⟨d₂, hd₂, S₂, ys, hsum₂, heig₂⟩ := exists_lsmul_eigen_decomp P hT₂ hW₂ y
    apply mul_left_cancel₀ (mul_ne_zero hd₁ hd₂)
    have hmulL : d₁ * d₂ * (InvariantForm.bottSamelsonForm P b l₂).toFun (f x) y =
        ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂,
          (InvariantForm.bottSamelsonForm P b l₂).toFun (f (xs w₁)) (ys w₂) := by
      rw [mul_assoc, ← (InvariantForm.bottSamelsonForm P b l₂).lsmul_right,
        ← (InvariantForm.bottSamelsonForm P b l₂).lsmul_left, ← f.map_lsmul, hsum₁, hsum₂,
        map_sum, form_sum_left]
      exact Finset.sum_congr rfl fun w₁ _ ↦ form_sum_right _ S₂ _ _
    have hmulR : d₁ * d₂ * (InvariantForm.bottSamelsonForm P b l₁).toFun x (g y) =
        ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂,
          (InvariantForm.bottSamelsonForm P b l₁).toFun (xs w₁) (g (ys w₂)) := by
      rw [mul_assoc, ← (InvariantForm.bottSamelsonForm P b l₁).lsmul_right,
        ← (InvariantForm.bottSamelsonForm P b l₁).lsmul_left, ← g.map_lsmul, hsum₁, hsum₂,
        map_sum, form_sum_left]
      exact Finset.sum_congr rfl fun w₁ _ ↦ form_sum_right _ S₂ _ _
    rw [hmulL, hmulR]
    refine Finset.sum_congr rfl fun w₁ hw₁ ↦ Finset.sum_congr rfl fun w₂ hw₂ ↦ ?_
    have hfx_e : locMap B₂ (f (xs w₁)) ∈ eigenspace P B₂ w₁ := by
      have h := locMapHom_mem_eigenspace P f (heig₁ w₁ hw₁)
      change locMapHom f (locMap (bottSamelson P b l₁) (xs w₁)) ∈ _ at h
      rwa [locMapHom_locMap] at h
    have hgy_e : locMap B₁ (g (ys w₂)) ∈ eigenspace P B₁ w₂ := by
      have h := locMapHom_mem_eigenspace P g (heig₂ w₂ hw₂)
      change locMapHom g (locMap (bottSamelson P b l₂) (ys w₂)) ∈ _ at h
      rwa [locMapHom_locMap] at h
    by_cases heq : w₁ = w₂
    · subst heq
      have h1 := bsRightForm_eq_coxeterSign_weylInv_bsLeftForm P b l₂ w₁ hfx_e (heig₂ w₁ hw₂)
      have h2 := bsRightForm_eq_coxeterSign_weylInv_bsLeftForm P b l₁ w₁ (heig₁ w₁ hw₁) hgy_e
      have h3 : coxeterSign P b w₁ • weylAlgEquiv P w₁⁻¹
            ((InvariantForm.bottSamelsonForm P b l₂).toFun (f (xs w₁)) (ys w₁)) =
          coxeterSign P b w₁ • weylAlgEquiv P w₁⁻¹
            ((InvariantForm.bottSamelsonForm P b l₁).toFun (xs w₁) (g (ys w₁))) := by
        rw [← h1, ← h2, hR]
      exact (weylAlgEquiv P w₁⁻¹).injective (smul_right_injective _ (coxeterSign_ne_zero P b w₁) h3)
    · rw [toFun_eq_zero_of_ne_eigenspace P hT₂ (InvariantForm.bottSamelsonForm P b l₂) heq
          hfx_e (heig₂ w₂ hw₂),
        toFun_eq_zero_of_ne_eigenspace P hT₁ (InvariantForm.bottSamelsonForm P b l₁) heq
          (heig₁ w₁ hw₁) hgy_e]

end LemmaZero

/-! ### Real Hodge–Riemann Bridge -/

section RealBridge

variable {N : Type uN} [AddCommGroup N] [Module ℝ N]

/-- Package `(leftSpec B, leftSpecGrading B, ω.specBilin)` as a `GradedFormSpace (leftSpec B)`. -/
noncomputable def InvariantForm.toGradedFormSpace {B : GradedRBimodule ℝ N} (ω : InvariantForm B) :
    GradedFormSpace (leftSpec B) where
  grading := leftSpecGrading B; form := ω.specBilin; form_symm := ω.specBilin_symm
  form_deg_zero := fun hx hy hpq ↦ ω.specBilin_deg_zero hx hy hpq

/-- Degree-`+2` Lefschetz operator on `leftSpec B` given by right multiplication by `ι y`. -/
noncomputable def leftSpecLefschetz (B : GradedRBimodule ℝ N) (y : N) :
    leftSpec B →ₗ[ℝ] leftSpec B := leftSpecRsmul B (SymmetricAlgebra.ι ℝ N y)

@[simp] theorem leftSpecLefschetz_mk (B : GradedRBimodule ℝ N) (y : N) (b : B) :
    leftSpecLefschetz B y (leftSpecMk B b) = leftSpecMk B (B.rsmul b (SymmetricAlgebra.ι ℝ N y)) :=
  rfl

theorem isLefschetzOp_leftSpecLefschetz {B : GradedRBimodule ℝ N} (ω : InvariantForm B) (y : N) :
    IsLefschetzOp ω.toGradedFormSpace (leftSpecLefschetz B y) where
  deg_two := fun hv ↦ leftSpecRsmul_mem_piece (ι_mem_soergelGrading_two ℝ N y) hv
  selfAdj := fun u v ↦ ω.specBilin_rsmul_adj _ u v

/-- Base case: `regularForm ℝ N` satisfies Hodge–Riemann at degree `0` for any `y : N`. -/
theorem regularForm_satisfiesHR (y : N) :
    SatisfiesHR (InvariantForm.regularForm ℝ N).toGradedFormSpace 0
      (leftSpecLefschetz (regularBimodule ℝ N) y) := by
  have hL := isLefschetzOp_leftSpecLefschetz (InvariantForm.regularForm ℝ N) y
  have hpiece : ∀ k : ℤ, k ≠ 0 →
      (InvariantForm.regularForm ℝ N).toGradedFormSpace.piece k = ⊥ := fun k hk ↦ by
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨r, hr, rfl⟩ := mem_leftSpecGrading_piece_iff.mp hv
    rw [leftSpecMk_eq_zero_iff]
    have hr' := mem_regularBimodule_piece_iff.mp hr
    by_cases hpos : 0 < k
    · have hr1 : r = (regularBimodule ℝ N).lsmul (regToRing r) (ringToReg 1) :=
        (mul_one (regToRing r)).symm
      rw [hr1]
      exact mem_leftAugSub_lsmul (mem_soergelAugIdeal_of_pos hpos hr') (ringToReg 1)
    · have hneg : k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk
      have hr0 : regToRing r = 0 := by
        have h := soergelGrading_eq_bot_of_neg ℝ N hneg
        rw [h, Submodule.mem_bot] at hr'; exact hr'
      rw [show r = 0 from hr0]; exact Submodule.zero_mem _
  have hhl : SatisfiesHL (InvariantForm.regularForm ℝ N).toGradedFormSpace
      (leftSpecLefschetz (regularBimodule ℝ N) y) :=
    { form_nondegenerate := InvariantForm.regularForm_specBilin_nondegenerate
      isLefschetz := hL
      bijective_pow := fun k ↦ by
        refine ⟨?_, ?_⟩
        · rw [injective_iff_map_eq_zero]
          intro u hu
          by_cases hk : k = 0
          · subst hk
            apply Subtype.ext
            have h := congrArg Subtype.val hu
            rw [coe_lefschetzPow, pow_zero] at h
            exact h
          · apply Subtype.ext
            have hbot := hpiece (-(k : ℤ)) (by omega)
            have hu' : u.1 ∈ (⊥ : Submodule ℝ _) := hbot ▸ u.2
            exact (Submodule.mem_bot ℝ).mp hu'
        · intro v
          by_cases hk : k = 0
          · subst hk
            have h0 : ((0 : ℕ) : ℤ) = -(0 : ℕ) := by norm_num
            refine ⟨⟨v.1, h0 ▸ v.2⟩, Subtype.ext ?_⟩
            rw [coe_lefschetzPow, pow_zero]; rfl
          · refine ⟨0, Subtype.ext ?_⟩
            rw [map_zero, Submodule.coe_zero]
            have hbot := hpiece (k : ℤ) (by omega)
            have hv' : v.1 ∈ (⊥ : Submodule ℝ _) := hbot ▸ v.2
            exact ((Submodule.mem_bot ℝ).mp hv').symm }
  refine ⟨fun m hm ↦ hpiece m fun h0 ↦ hm (by subst h0; exact ⟨0, by omega⟩), hhl,
    fun k _ x _ hne ↦ ?_⟩
  by_cases hk : k = 0
  · subst hk
    have hc : leftSpecRegularEquiv x.1 ≠ 0 := fun h0 ↦ hne <| Subtype.ext <|
      leftSpecRegularEquiv.injective (by simp [h0])
    change 0 < (-1 : ℝ) ^ (((0 : ℤ) - (0 : ℤ)) / 2) *
      (InvariantForm.regularForm ℝ N).specBilin ((leftSpecLefschetz _ y ^ 0) x.1) x.1
    rw [pow_zero, one_apply_eq_self, InvariantForm.regularForm_specBilin_eq]
    simp only [sub_self, Int.zero_ediv, zpow_zero, one_mul]
    exact mul_self_pos.mpr hc
  · exfalso
    have hbot := hpiece (-(k : ℤ)) (by omega)
    have hx' : x.1 ∈ (⊥ : Submodule ℝ _) := hbot ▸ x.2
    exact hne (Subtype.ext ((Submodule.mem_bot ℝ).mp hx'))

/-- **Wall-crossing Hodge–Riemann perturbation**: if `(B, ω, d, y₀)` satisfies Hodge–Riemann
with `P.root' i y₀ = 0`, then for all sufficiently small `ε > 0`, `frobTensorRight P B i` with
`frobTensorRightForm P ω i` satisfies Hodge–Riemann at degree `d + 1` for
`y₀ + ε • ((2 : ℝ)⁻¹ • P.coroot i)`. -/
theorem exists_pos_satisfiesHR_frobTensorRight {ι : Type uι} {M : Type uM}
    [AddCommGroup M] [Module ℝ M] (P : RootPairing ι ℝ M N)
    {B : GradedRBimodule ℝ N} [FiniteDimensional ℝ (leftSpec B)]
    (ω : InvariantForm B) {d : ℕ} (i : ι) {y₀ : N} (hy₀ : P.root' i y₀ = 0)
    (hHR₀ : SatisfiesHR ω.toGradedFormSpace d (leftSpecLefschetz B y₀)) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      SatisfiesHR (InvariantForm.frobTensorRightForm P ω i).toGradedFormSpace (d + 1)
        (leftSpecLefschetz (frobTensorRight P B i) (y₀ + ε • ((2 : ℝ)⁻¹ • P.coroot i))) := by
  let Q : leftSpec B →ₗ[ℝ] leftSpec B := leftSpecRsmul B (halfCoroot P i ^ 2)
  have hQdeg : ∀ {k : ℤ} {v : leftSpec B}, v ∈ ω.toGradedFormSpace.piece k →
      Q v ∈ ω.toGradedFormSpace.piece (k + 4) := fun {k v} hv ↦ by
    have hΛ2 : halfCoroot P i ^ 2 ∈ soergelGrading ℝ N 4 := by
      rw [sq]; exact SetLike.GradedMul.mul_mem (A := soergelGrading ℝ N)
        (halfCoroot_mem_soergelGrading_two P i) (halfCoroot_mem_soergelGrading_two P i)
    exact leftSpecRsmul_mem_piece hΛ2 hv
  have hQadj : ∀ u v : leftSpec B, ω.toGradedFormSpace.form (Q u) v =
      ω.toGradedFormSpace.form u (Q v) := fun u v ↦ ω.specBilin_rsmul_adj _ u v
  obtain ⟨ε₀, hε₀, hpert⟩ := exists_pos_hodgeRiemann_frobRight_perturb hHR₀ hQdeg hQadj
  let e := leftSpecFrobRightEquiv P B i
  have _ : FiniteDimensional ℝ (leftSpec (frobTensorRight P B i)) := e.symm.finiteDimensional
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hdeg : ∀ (k : ℤ) (v : leftSpec (frobTensorRight P B i)),
      e v ∈ (frobRightSpace ω.toGradedFormSpace).piece k ↔
        v ∈ (InvariantForm.frobTensorRightForm P ω i).toGradedFormSpace.piece k := fun k v ↦ by
    rw [mem_frobRightSpace_piece_iff]; exact (leftSpecFrobRightEquiv_mem_piece_iff P B i k v).symm
  have hform : ∀ u v, (frobRightSpace ω.toGradedFormSpace).form (e u) (e v) =
      (InvariantForm.frobTensorRightForm P ω i).toGradedFormSpace.form u v := fun u v ↦
    (InvariantForm.frobTensorRightForm_specBilin_eq P ω i u v).symm
  have hop : ∀ v, e (leftSpecLefschetz (frobTensorRight P B i)
        (y₀ + ε • ((2 : ℝ)⁻¹ • P.coroot i)) v) =
      frobRightPerturbOp (leftSpecLefschetz B y₀) Q ε (e v) := fun v ↦ by
    have hroot : P.root' i (y₀ + ε • ((2 : ℝ)⁻¹ • P.coroot i)) = ε := by
      rw [map_add, hy₀, zero_add, map_smul, map_smul, P.root_coroot_two]; simp [smul_eq_mul]
    have havg : (2 : ℝ)⁻¹ • ((y₀ + ε • ((2 : ℝ)⁻¹ • P.coroot i)) +
        P.coreflection i (y₀ + ε • ((2 : ℝ)⁻¹ • P.coroot i))) = y₀ := by
      rw [map_add, map_smul, map_smul, P.coreflection_apply_self, P.coreflection_apply, hy₀,
        zero_smul, sub_zero, smul_neg, smul_neg, add_assoc, add_neg_cancel_comm_assoc,
        ← two_smul ℝ y₀, smul_smul]; norm_num
    have h := leftSpecFrobRightEquiv_rsmul_ι P B i (y₀ + ε • ((2 : ℝ)⁻¹ • P.coroot i)) v
    rw [hroot, havg] at h; exact h
  exact (satisfiesHR_of_equiv e hdeg hform hop).mpr (hpert ε hε)

private theorem leftSpecMap_decompose {B : GradedRBimodule ℝ N} (e : B ⟶ B)
    (k : ℤ) (u : leftSpec B) :
    (DirectSum.decompose (leftSpecGrading B).piece (leftSpecMap e u) k : leftSpec B) =
      leftSpecMap e (DirectSum.decompose (leftSpecGrading B).piece u k : leftSpec B) := by
  classical
  have hsum := DirectSum.sum_support_decompose (leftSpecGrading B).piece u
  have h1 := congrArg
    (fun v ↦ (DirectSum.decompose (leftSpecGrading B).piece (leftSpecMap e v) k : leftSpec B))
    hsum
  rw [map_sum, decompose_finset_sum_val (leftSpecGrading B)] at h1
  rw [← h1]
  by_cases hk : k ∈ (DirectSum.decompose (leftSpecGrading B).piece u).support
  · rw [Finset.sum_eq_single k]
    · simp only [DirectSum.decompose_of_mem_same (leftSpecGrading B).piece
        (leftSpecMap_mem_piece e (DirectSum.decompose (leftSpecGrading B).piece u k).2)]
    · intro p _ hpk
      simp only [DirectSum.decompose_of_mem_ne (leftSpecGrading B).piece
        (leftSpecMap_mem_piece e (DirectSum.decompose (leftSpecGrading B).piece u p).2) hpk]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero fun p hp ↦ by
      have hne : p ≠ k := fun h ↦ hk (h ▸ hp)
      simp only [DirectSum.decompose_of_mem_ne (leftSpecGrading B).piece
        (leftSpecMap_mem_piece e (DirectSum.decompose (leftSpecGrading B).piece u p).2) hne]]
    have hz : DirectSum.decompose (leftSpecGrading B).piece u k = 0 := by
      simpa [DFinsupp.mem_support_iff] using hk
    rw [hz, Submodule.coe_zero, map_zero]

theorem isHomogeneous_range_leftSpecMap {B : GradedRBimodule ℝ N} (e : B ⟶ B) :
    DirectSum.SetLike.IsHomogeneous (leftSpecGrading B).piece
      (LinearMap.range (leftSpecMap e)) := fun k _ ⟨u, hu⟩ ↦ by
  rw [← hu]
  exact ⟨(DirectSum.decompose (leftSpecGrading B).piece u k : leftSpec B),
    (leftSpecMap_decompose e k u).symm⟩

theorem leftSpecLefschetz_mem_range_leftSpecMap {B : GradedRBimodule ℝ N} (e : B ⟶ B) (y : N) :
    ∀ u ∈ LinearMap.range (leftSpecMap e),
      leftSpecLefschetz B y u ∈ LinearMap.range (leftSpecMap e) := fun _ ⟨u, hu⟩ ↦ by
  rw [← hu]
  exact ⟨leftSpecLefschetz B y u, leftSpecMap_rsmul e (SymmetricAlgebra.ι ℝ N y) u⟩

/-- **Self-adjoint idempotent inheritance**: if `e : B ⟶ B` is an `ω`-self-adjoint idempotent
(`e ≫ e = e` and `ω (e x) y = ω x (e y)`), and `(B, ω, d, y)` satisfies Hodge–Riemann, then the
image summand `LinearMap.range (leftSpecMap e)` satisfies Hodge–Riemann at degree `d`. -/
theorem satisfiesHR_of_selfAdj_idempotent {B : GradedRBimodule ℝ N}
    [FiniteDimensional ℝ (leftSpec B)] (ω : InvariantForm B) {d : ℕ} {y : N}
    (hHR : SatisfiesHR ω.toGradedFormSpace d (leftSpecLefschetz B y))
    (e : B ⟶ B) (hidem : e ≫ e = e) (hsadj : ∀ x z : B, ω.toFun (e x) z = ω.toFun x (e z)) :
    SatisfiesHR (ω.toGradedFormSpace.submodule (LinearMap.range (leftSpecMap e))
        (isHomogeneous_range_leftSpecMap e)) d
      ((leftSpecLefschetz B y).restrict (leftSpecLefschetz_mem_range_leftSpecMap e y)) := by
  let f := leftSpecMap e
  have hff : ∀ v, f (f v) = f v := fun v ↦ by
    obtain ⟨x, rfl⟩ := leftSpecMk_surjective B v
    simp only [f, leftSpecMap_mk]
    exact congrArg (leftSpecMk B) (hom_apply_eq hidem x)
  have hf_adj : ∀ u v, ω.toGradedFormSpace.form (f u) v = ω.toGradedFormSpace.form u (f v) := by
    intro u v
    obtain ⟨x, rfl⟩ := leftSpecMk_surjective B u
    obtain ⟨z, rfl⟩ := leftSpecMk_surjective B v
    simp only [f, leftSpecMap_mk]
    change soergelAug ℝ N (ω.toFun (e x) z) = soergelAug ℝ N (ω.toFun x (e z))
    rw [hsadj x z]
  let W' := LinearMap.ker f
  have hW : DirectSum.SetLike.IsHomogeneous ω.toGradedFormSpace.grading.piece W' := fun k v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    change leftSpecMap e (DirectSum.decompose (leftSpecGrading B).piece v k : leftSpec B) = 0
    rw [← leftSpecMap_decompose e k v, hv]
    simp
  have hcompl : IsCompl (LinearMap.range f) W' := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro _ ⟨u, rfl⟩ hker
      rw [LinearMap.mem_ker] at hker; rw [← hff u, hker]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [(add_sub_cancel (f v) v).symm]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ (by rw [LinearMap.mem_ker, map_sub, hff v, sub_self])
  have hortho : ∀ u ∈ LinearMap.range f, ∀ w ∈ W', ω.toGradedFormSpace.form u w = 0 := by
    rintro _ ⟨u, rfl⟩ w hw
    rw [LinearMap.mem_ker] at hw; rw [hf_adj, hw, map_zero]
  have hLW : ∀ w ∈ W', leftSpecLefschetz B y w ∈ W' := fun w hw ↦ by
    rw [LinearMap.mem_ker] at hw ⊢
    change f (leftSpecRsmul B (SymmetricAlgebra.ι ℝ N y) w) = 0
    rw [leftSpecMap_rsmul e (SymmetricAlgebra.ι ℝ N y) w, hw, map_zero]
  exact satisfiesHR_submodule_of_isCompl hHR (isHomogeneous_range_leftSpecMap e) hW hcompl
    hortho (leftSpecLefschetz_mem_range_leftSpecMap e y) hLW

end RealBridge

end SoergelBimodule
