module

public import TauCeti.CategoryTheory.DG.HomComplexData
public import TauCeti.CategoryTheory.DG.QuasiEquivalence
public import TauCeti.CategoryTheory.DG.HomotopyCategory
public import PaperLib.CategoryTheory.DG.Cohomology.Basic
public import PaperLib.CategoryTheory.DG.QuasiEquivalence
public import PaperLib.AlgebraicTopology.DGNerve.Limits
public import PaperLib.AlgebraicTopology.DGNerve.QuasiEquivalence
public import PaperLib.AlgebraicTopology.DGNerve.HomotopyPullback
public import PaperLib.AlgebraicTopology.DGNerve.HomotopyLimits

/-!
# Tabuada Fibrations and Strict-to-Homotopy Pullback Comparison for DG Categories

Defines `IsTabuadaFibration` for differential graded functors, proves that the canonical inclusion
from the strict pullback into the mapping-cocone homotopy pullback is a quasi-equivalence whenever
one leg is a Tabuada fibration, and constructs concrete non-degenerate witnesses on two-object
differential graded categories and `dgNerve` under standard Lean axioms.

## Main declarations
- `CategoryTheory.EnrichedFunctor.IsTabuadaFibration`,
  `CategoryTheory.EnrichedFunctor.isTabuadaFibration_def`,
  `CategoryTheory.EnrichedFunctor.isTabuadaFibration_iff`,
  `CategoryTheory.EnrichedFunctor.strictToHomotopyPullbackDG`,
  `CategoryTheory.EnrichedFunctor.strictToHomotopyPullbackDG_obj`,
  `CategoryTheory.EnrichedFunctor.strictToHomotopyPullbackDG_dgMap`,
  `CategoryTheory.EnrichedFunctor.isQuasiEquivalence_strictToHomotopyPullbackDG`.
- `CategoryTheory.EnrichedFunctor.dgNerve_homotopyPullbackDG_witness`.
-/

public section

open CategoryTheory Limits Opposite Simplicial TauCeti

universe v u u₁ u₂ u₃

namespace CategoryTheory.EnrichedFunctor

/-! ### 1. Private transport and cohomology helpers -/

section Helpers

variable {R : Type v} [CommRing R]

section BasicHelpers
variable {D : Type u} [DGCategory R D]
private def dgHomCast {U U' V V' : D} (hU : U = U') (hV : V = V') {n : ℤ} :
    DGHom R n U V ≃ₗ[R] DGHom R n U' V' := hU ▸ hV ▸ LinearEquiv.refl R _

private lemma dgHomCast_rfl {U V : D} {n : ℤ} (f : DGHom R n U V) :
    dgHomCast (rfl : U = U) (rfl : V = V) f = f := rfl

private lemma dgHomCast_d {U U' V V' : D} (hU : U = U') (hV : V = V') {a b : ℤ}
    (f : DGHom R a U V) : dgHomCast hU hV (((dgHomComplex R U V).d a b).hom f) =
      ((dgHomComplex R U' V').d a b).hom (dgHomCast hU hV f) := by subst hU hV; rfl

private lemma dgHomCast_dgComp {U U' V V' W W' : D} (hU : U = U') (hV : V = V') (hW : W = W')
    {p q n : ℤ} (h : p + q = n) (f : DGHom R p U V) (g : DGHom R q V W) :
    dgHomCast hU hW (dgComp R f g h) =
      dgComp R (dgHomCast hU hV f) (dgHomCast hV hW g) h := by subst hU hV hW; rfl

private lemma dgHomCast_trans {U₁ U₂ U₃ V₁ V₂ V₃ : D} (hU₁ : U₁ = U₂) (hU₂ : U₂ = U₃)
    (hV₁ : V₁ = V₂) (hV₂ : V₂ = V₃) {n : ℤ} (f : DGHom R n U₁ V₁) :
    dgHomCast hU₂ hV₂ (dgHomCast hU₁ hV₁ f) =
      dgHomCast (hU₁.trans hU₂) (hV₁.trans hV₂) f := by subst hU₁ hU₂ hV₁ hV₂; rfl

private lemma dgHomCast_add {U U' V V' : D} (hU : U = U') (hV : V = V') {n : ℤ}
    (x y : DGHom R n U V) :
    dgHomCast hU hV (x + y) = dgHomCast hU hV x + dgHomCast hU hV y := map_add _ x y

private lemma dgHomCast_sub {U U' V V' : D} (hU : U = U') (hV : V = V') {n : ℤ}
    (x y : DGHom R n U V) :
    dgHomCast hU hV (x - y) = dgHomCast hU hV x - dgHomCast hU hV y := map_sub _ x y

private lemma dgHomCast_eq_of_heq {U U' V V' : D} (hU : U = U') (hV : V = V') {n : ℤ}
    {x : DGHom R n U V} {y : DGHom R n U' V'} (hxy : HEq x y) :
    dgHomCast hU hV x = y := by subst hU hV; exact eq_of_heq hxy

private lemma dgHomotopyEquiv_cast_hom_eq {U U' V V' : D} (hU : U = U') (hV : V = V')
    (e : DGHomotopyEquiv R U V) : (e.cast hU hV).hom = dgHomCast hU hV e.hom := by subst hU hV; rfl

private lemma dgHomComplex_d_eq_castDeg {U V : D} {a b : ℤ} (hab : a + 1 = b)
    (x : DGHom R a U V) : ((dgHomComplex R U V).d a b).hom x =
      castDeg R hab (dgDifferential R a x) := by subst hab; exact (castDeg_self R rfl _).symm

private lemma castDeg_injective {U V : D} {p p' : ℤ} (hp : p = p') :
    Function.Injective (castDeg R (X := U) (Y := V) hp) := by
  subst hp; intro x y h; simpa only [castDeg_self] using h

private lemma castDeg_dgComp {X Y Z : D} {p q n n' : ℤ} (f : DGHom R p X Y) (g : DGHom R q Y Z)
    (h : p + q = n) (hn : n = n') :
    castDeg R hn (dgComp R f g h) = dgComp R f g (h.trans hn) := by subst hn; simp [castDeg_self]

private lemma castDeg_d {U V : D} {a b b' : ℤ} (h : b = b') (x : DGHom R a U V) :
    castDeg R h (((dgHomComplex R U V).d a b).hom x) =
      ((dgHomComplex R U V).d a b').hom x := by subst h; simp [castDeg_self]

private lemma dgComp_ofEq_left {U V W : D} (h : U = V) {k : ℤ} (x : DGHom R k V W) :
    dgComp R (DGHomotopyEquiv.ofEq R h).hom x (zero_add k) = dgHomCast h.symm rfl x := by
  subst h; simp [dgId_dgComp, dgHomCast_rfl]

private lemma homOf_ofEq {U V : D} (h : U = V) :
    DGHomotopyCategory.homOf R (DGHomotopyEquiv.ofEq R h).hom
      (DGHomotopyEquiv.ofEq R h).hom_mem_dgCycles =
    eqToHom (congrArg (DGHomotopyCategory.of R) h) := by
  subst h; exact DGHomotopyCategory.homOf_dgId R U

private lemma dgHomotopyCat_homOf_cast {U U' V V' : D} (hU : U = U') (hV : V = V')
    (f : DGHom R 0 U V) (hf : f ∈ dgCycles R U V) :
    DGHomotopyCategory.homOf R (dgHomCast hU hV f) ((mem_dgCycles R).mpr (by
      subst hU hV; exact (mem_dgCycles R).mp hf)) =
      eqToHom (congrArg (DGHomotopyCategory.of R) hU.symm) ≫
        DGHomotopyCategory.homOf R f hf ≫ eqToHom (congrArg (DGHomotopyCategory.of R) hV) := by
  subst hU hV; simp [dgHomCast_rfl]

private lemma sub_dgComp {X Y Z : D} {p q n : ℤ} (f₁ f₂ : DGHom R p X Y) (g : DGHom R q Y Z)
    (h : p + q = n) : dgComp R (f₁ - f₂) g h = dgComp R f₁ g h - dgComp R f₂ g h := by
  rw [sub_eq_add_neg, add_dgComp, ← neg_one_smul R f₂, smul_dgComp, neg_one_smul, ← sub_eq_add_neg]

private lemma dgComp_sub {X Y Z : D} {p q n : ℤ} (f : DGHom R p X Y) (g₁ g₂ : DGHom R q Y Z)
    (h : p + q = n) : dgComp R f (g₁ - g₂) h = dgComp R f g₁ h - dgComp R f g₂ h := by
  rw [sub_eq_add_neg, dgComp_add, ← neg_one_smul R g₂, dgComp_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma d_eq_zero_of_dgDifferential_eq_zero {U V : D} {a b : ℤ} {x : DGHom R a U V}
    (hx : dgDifferential R a x = 0) : ((dgHomComplex R U V).d a b).hom x = 0 := by
  by_cases hab : a + 1 = b
  · rw [dgHomComplex_d_eq_castDeg hab x, hx, map_zero]
  · rw [HomologicalComplex.shape _ a b (by simpa [ComplexShape.up_Rel] using hab)]; rfl

private lemma dgDifferential_eq_zero_of_d_sub_one_eq {U V : D} {n : ℤ} {x : DGHom R (n - 1) U V}
    (hx : ((dgHomComplex R U V).d (n - 1) n).hom x = 0) : dgDifferential R (n - 1) x = 0 := by
  apply castDeg_injective (sub_add_cancel n 1)
  rw [map_zero, ← dgHomComplex_d_eq_castDeg (sub_add_cancel n 1), hx]

private lemma d_d_apply_zero {U V : D} {a b c : ℤ} (x : DGHom R a U V) :
    ((dgHomComplex R U V).d b c).hom (((dgHomComplex R U V).d a b).hom x) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((dgHomComplex R U V).d_comp_d a b c)) x

private lemma d_dgComp_cycle_right {X Y Z : D} {p n p' n' : ℤ} (hp : p + 1 = p') (hn : n + 1 = n')
    (f : DGHom R p X Y) {g : DGHom R 0 Y Z} (hg : dgDifferential R 0 g = 0) (h : p + 0 = n) :
    ((dgHomComplex R X Z).d n n').hom (dgComp R f g h) =
      dgComp R (((dgHomComplex R X Y).d p p').hom f) g (by omega) := by
  rw [dgHomComplex_d_dgComp R hp (rfl : (0 : ℤ) + 1 = 1) hn f g h,
    d_eq_zero_of_dgDifferential_eq_zero hg, dgComp_zero, smul_zero, add_zero]

private lemma d_dgComp_cycle_left {X Y Z : D} {q n q' n' : ℤ} (hq : q + 1 = q') (hn : n + 1 = n')
    {f : DGHom R 0 X Y} (hf : dgDifferential R 0 f = 0) (g : DGHom R q Y Z) (h : 0 + q = n) :
    ((dgHomComplex R X Z).d n n').hom (dgComp R f g h) =
      dgComp R f (((dgHomComplex R Y Z).d q q').hom g) (by omega) := by
  rw [dgHomComplex_d_dgComp R (rfl : (0 : ℤ) + 1 = 1) hq hn f g h,
    d_eq_zero_of_dgDifferential_eq_zero hf, zero_dgComp, zero_add, Int.negOnePow_zero, one_smul]
end BasicHelpers
private lemma dgMap_sub {C : Type u₁} {D : Type u₂} [DGCategory R C] [DGCategory R D]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) {X Y : C} (n : ℤ)
    (x y : DGHom R n X Y) : F.dgMap n (x - y) = F.dgMap n x - F.dgMap n y := map_sub _ x y

private lemma dgCompEq_obj {C₁ C₂ D D' : Type*} [DGCategory R C₁] [DGCategory R C₂]
    [DGCategory R D] [DGCategory R D']
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D}
    {H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D D'}
    {G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ C₂}
    {F' : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D'}
    (h : F.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G.comp (CochainComplex (ModuleCat.{v} R) ℤ) F') (X : C₁) :
    H.obj (F.obj X) = F'.obj (G.obj X) :=
  (EnrichedFunctor.comp_obj _ F H X).symm.trans
    ((congrArg (fun K ↦ K.obj X) h).trans (EnrichedFunctor.comp_obj _ G F' X))

private lemma dgHomCast_dgCompEq_dgMap {C₁ C₂ D D' : Type*} [DGCategory R C₁] [DGCategory R C₂]
    [DGCategory R D] [DGCategory R D']
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D}
    {H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D D'}
    {G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ C₂}
    {F' : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D'}
    (h : F.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G.comp (CochainComplex (ModuleCat.{v} R) ℤ) F') {X Y : C₁} (k : ℤ) (a : DGHom R k X Y) :
    dgHomCast (dgCompEq_obj h X) (dgCompEq_obj h Y) (H.dgMap k (F.dgMap k a)) =
      F'.dgMap k (G.dgMap k a) := by
  have heq : ∀ {K₁ K₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D'},
      K₁ = K₂ → HEq (K₁.dgMap k a) (K₂.dgMap k a) := by rintro K₁ _ rfl; rfl
  exact dgHomCast_eq_of_heq _ _ ((heq_of_eq (EnrichedFunctor.comp_dgMap F H a).symm).trans
    ((heq h).trans (heq_of_eq (EnrichedFunctor.comp_dgMap G F' a))))

private lemma dgHomotopyEquiv_cast_map_toIso {C : Type u₁} {D : Type u₂} [DGCategory R C]
    [DGCategory R D] (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    {U U' V : C} (hU : U = U') (e : DGHomotopyEquiv R U V) :
    ((e.cast hU rfl).map F).toIso.hom =
        eqToHom (congrArg (fun Z ↦ DGHomotopyCategory.of R (F.obj Z)) hU.symm) ≫
          (e.map F).toIso.hom ∧
      ((e.cast hU rfl).map F).toIso.inv = (e.map F).toIso.inv ≫
        eqToHom (congrArg (fun Z ↦ DGHomotopyCategory.of R (F.obj Z)) hU) := by
  subst hU
  simp only [DGHomotopyEquiv.cast_rfl, eqToHom_refl, Category.id_comp, Category.comp_id, and_self]

section HomotopyPullbackCompHelpers
variable {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃} [DGCategory R C₁] [DGCategory R C₂]
  [DGCategory R D] {F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D}
  {F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D}
  {X Y Z : HomotopyPullbackDGObj F₁ F₂}
private def hpFst {n : ℤ} (u : DGHom R n X Y) := u.1

private def hpSnd {n : ℤ} (u : DGHom R n X Y) := u.2.1

private def hpThd {n : ℤ} (u : DGHom R n X Y) := u.2.2

private def hpMk {n : ℤ} (a : DGHom R n X.fst Y.fst) (b : DGHom R n X.snd Y.snd)
    (c : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)) : DGHom R n X Y := (a, b, c)

private lemma hpMk_fst {n : ℤ} (a : DGHom R n X.fst Y.fst) (b : DGHom R n X.snd Y.snd)
    (c : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)) : hpFst (hpMk a b c) = a := rfl

private lemma hpMk_snd {n : ℤ} (a : DGHom R n X.fst Y.fst) (b : DGHom R n X.snd Y.snd)
    (c : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)) : hpSnd (hpMk a b c) = b := rfl

private lemma hpMk_thd {n : ℤ} (a : DGHom R n X.fst Y.fst) (b : DGHom R n X.snd Y.snd)
    (c : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)) : hpThd (hpMk a b c) = c := rfl

private lemma hp_ext {n : ℤ} {u v : DGHom R n X Y} (h1 : hpFst u = hpFst v)
    (h2 : hpSnd u = hpSnd v) (h3 : hpThd u = hpThd v) : u = v := Prod.ext h1 (Prod.ext h2 h3)

private lemma hp_zero_fst {n : ℤ} : hpFst (0 : DGHom R n X Y) = 0 := rfl

private lemma hp_zero_snd {n : ℤ} : hpSnd (0 : DGHom R n X Y) = 0 := rfl

private lemma hp_zero_thd {n : ℤ} : hpThd (0 : DGHom R n X Y) = 0 := rfl

private lemma hp_sub_fst {n : ℤ} (u v : DGHom R n X Y) : hpFst (u - v) = hpFst u - hpFst v := rfl

private lemma hp_sub_snd {n : ℤ} (u v : DGHom R n X Y) : hpSnd (u - v) = hpSnd u - hpSnd v := rfl

private lemma hp_sub_thd {n : ℤ} (u v : DGHom R n X Y) : hpThd (u - v) = hpThd u - hpThd v := rfl

private lemma hp_d_fst (n : ℤ) (u : DGHom R n X Y) :
    hpFst (dgDifferential R n u) = dgDifferential R n (hpFst u) :=
  by rw [hpFst, homotopyPullback_dgDifferential]; rfl

private lemma hp_d_snd (n : ℤ) (u : DGHom R n X Y) :
    hpSnd (dgDifferential R n u) = dgDifferential R n (hpSnd u) :=
  by rw [hpSnd, homotopyPullback_dgDifferential]; rfl

private lemma hp_d_thd (n : ℤ) (u : DGHom R n X Y) :
    hpThd (dgDifferential R n u) = dgComp R (F₁.dgMap n (hpFst u)) Y.equiv.hom (by omega) -
      dgComp R X.equiv.hom (F₂.dgMap n (hpSnd u)) (by omega) -
      ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d (n - 1) (n + 1 - 1)).hom (hpThd u) :=
  by rw [hpThd, homotopyPullback_dgDifferential]; rfl

private lemma hp_id_fst : hpFst (dgId R X) = dgId R X.fst := by rw [hpFst, homotopyPullback_dgId]

private lemma hp_id_snd : hpSnd (dgId R X) = dgId R X.snd := by rw [hpSnd, homotopyPullback_dgId]

private lemma hp_id_thd : hpThd (dgId R X) = 0 := by rw [hpThd, homotopyPullback_dgId]

private lemma hp_comp_fst {p q n : ℤ} (u : DGHom R p X Y) (v : DGHom R q Y Z) (h : p + q = n) :
    hpFst (dgComp R u v h) = dgComp R (hpFst u) (hpFst v) h :=
  by rw [hpFst, homotopyPullback_dgComp]; rfl

private lemma hp_comp_snd {p q n : ℤ} (u : DGHom R p X Y) (v : DGHom R q Y Z) (h : p + q = n) :
    hpSnd (dgComp R u v h) = dgComp R (hpSnd u) (hpSnd v) h :=
  by rw [hpSnd, homotopyPullback_dgComp]; rfl

private lemma hp_comp_thd {p q n : ℤ} (u : DGHom R p X Y) (v : DGHom R q Y Z) (h : p + q = n) :
    hpThd (dgComp R u v h) = p.negOnePow • dgComp R (F₁.dgMap p (hpFst u)) (hpThd v) (by omega) +
      dgComp R (hpThd u) (F₂.dgMap q (hpSnd v)) (by omega) :=
  by rw [hpThd, homotopyPullback_dgComp]; rfl

private lemma hp_d_sub_one_fst {n : ℤ} (u : DGHom R (n - 1) X Y) :
    hpFst (((dgHomComplex R X Y).d (n - 1) n).hom u) =
      ((dgHomComplex R X.fst Y.fst).d (n - 1) n).hom (hpFst u) :=
  by rw [hpFst, homotopyPullback_d_sub_one]; rfl

private lemma hp_d_sub_one_snd {n : ℤ} (u : DGHom R (n - 1) X Y) :
    hpSnd (((dgHomComplex R X Y).d (n - 1) n).hom u) =
      ((dgHomComplex R X.snd Y.snd).d (n - 1) n).hom (hpSnd u) :=
  by rw [hpSnd, homotopyPullback_d_sub_one]; rfl

private lemma hp_d_sub_one_thd {n : ℤ} (u : DGHom R (n - 1) X Y) :
    hpThd (((dgHomComplex R X Y).d (n - 1) n).hom u) =
      dgComp R (F₁.dgMap (n - 1) (hpFst u)) Y.equiv.hom (by omega) -
        dgComp R X.equiv.hom (F₂.dgMap (n - 1) (hpSnd u)) (by omega) -
        ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d (n - 1 - 1) (n - 1)).hom (hpThd u) :=
  by rw [hpThd, homotopyPullback_d_sub_one]; rfl
end HomotopyPullbackCompHelpers

private lemma isIso_homologyMap_ofDGMap_cycles {C : Type u₁} {D : Type u₂} [DGCategory R C]
    [DGCategory R D] (obj : C → D)
    (map : {X Y : C} → (n : ℤ) → DGHom R n X Y →ₗ[R] DGHom R n (obj X) (obj Y))
    (hd : ∀ {X Y : C} (n : ℤ) (f : DGHom R n X Y),
      map (n + 1) (dgDifferential R n f) = dgDifferential R n (map n f))
    (hid : ∀ X : C, map 0 (dgId R X) = dgId R (obj X))
    (hcomp : ∀ {X Y Z : C} {p q n : ℤ} (f : DGHom R p X Y) (g : DGHom R q Y Z) (h : p + q = n),
      map n (dgComp R f g h) = dgComp R (map p f) (map q g) h)
    {X Y : C} (n : ℤ)
    (hinj : ∀ (f : DGHom R n X Y), dgDifferential R n f = 0 →
      (∃ u : DGHom R (n - 1) (obj X) (obj Y),
        ((dgHomComplex R (obj X) (obj Y)).d (n - 1) n).hom u = map n f) →
      ∃ v : DGHom R (n - 1) X Y, ((dgHomComplex R X Y).d (n - 1) n).hom v = f)
    (hsurj : ∀ (g : DGHom R n (obj X) (obj Y)), dgDifferential R n g = 0 →
      ∃ (f : DGHom R n X Y), dgDifferential R n f = 0 ∧ ∃ u : DGHom R (n - 1) (obj X) (obj Y),
        ((dgHomComplex R (obj X) (obj Y)).d (n - 1) n).hom u = map n f - g) :
    IsIso (HomologicalComplex.homologyMap
      ((EnrichedFunctor.ofDGMap obj map hd hid hcomp).map X Y) n) := by
  let F := EnrichedFunctor.ofDGMap obj map hd hid hcomp
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun c₁ c₂ hc ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨f₁, hf₁, rfl⟩ := exists_dgCohomologyClass_eq R c₁
    obtain ⟨f₂, hf₂, rfl⟩ := exists_dgCohomologyClass_eq R c₂
    rw [dgCohomologyClass_eq_iff, mem_dgBoundariesDeg]
    rw [homologyMap_dgCohomologyClass, homologyMap_dgCohomologyClass,
      dgCohomologyClass_eq_iff, mem_dgBoundariesDeg] at hc
    obtain ⟨u, hu⟩ := hc
    refine hinj (f₁ - f₂) (by
      rw [map_sub, (mem_dgCyclesDeg R).mp hf₁, (mem_dgCyclesDeg R).mp hf₂, sub_self]) ⟨u, ?_⟩
    rw [← EnrichedFunctor.dgMap_ofDGMap obj map hd hid hcomp n (f₁ - f₂), map_sub]
    exact hu.trans (by rw [← F.dgMap_apply, ← F.dgMap_apply])
  · obtain ⟨g, hg, rfl⟩ := exists_dgCohomologyClass_eq R c
    obtain ⟨f, hf, u, hu⟩ := hsurj g ((mem_dgCyclesDeg R).mp hg)
    refine ⟨dgCohomologyClass R n f ((mem_dgCyclesDeg R).mpr hf), ?_⟩
    rw [homologyMap_dgCohomologyClass, dgCohomologyClass_eq_iff, mem_dgBoundariesDeg]
    exact ⟨u, hu.trans (by
      rw [← EnrichedFunctor.dgMap_ofDGMap obj map hd hid hcomp n f, ← F.dgMap_apply]; rfl)⟩

private lemma dgMap_boundary_of_isQuasiFullyFaithful {C : Type u₁} {D : Type u₂} [DGCategory R C]
    [DGCategory R D] {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (hF : F.IsQuasiFullyFaithful) {X Y : C} {n : ℤ} {f : DGHom R n X Y}
    (hf : dgDifferential R n f = 0) (hb : ∃ u : DGHom R (n - 1) (F.obj X) (F.obj Y),
      ((dgHomComplex R (F.obj X) (F.obj Y)).d (n - 1) n).hom u = F.dgMap n f) :
    ∃ v : DGHom R (n - 1) X Y, ((dgHomComplex R X Y).d (n - 1) n).hom v = f := by
  have hzero : (HomologicalComplex.homologyMap (F.map X Y) n).hom
      (dgCohomologyClass R n f ((mem_dgCyclesDeg R).mpr hf)) = 0 := by
    rw [homologyMap_dgCohomologyClass, dgCohomologyClass_eq_zero_iff, mem_dgBoundariesDeg]
    simpa [F.dgMap_apply] using hb
  exact (mem_dgBoundariesDeg R).mp ((dgCohomologyClass_eq_zero_iff R _).mp
    (((ConcreteCategory.isIso_iff_bijective _).mp (hF.isIso_homologyMap X Y n)).1
      (hzero.trans (map_zero _).symm)))

private lemma exists_cycle_dgMap_sub_boundary_of_isQuasiFullyFaithful {C : Type u₁} {D : Type u₂}
    [DGCategory R C] [DGCategory R D]
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D} (hF : F.IsQuasiFullyFaithful)
    {X Y : C} {n : ℤ} {g : DGHom R n (F.obj X) (F.obj Y)} (hg : dgDifferential R n g = 0) :
    ∃ (f : DGHom R n X Y), dgDifferential R n f = 0 ∧ ∃ u : DGHom R (n - 1) (F.obj X) (F.obj Y),
      ((dgHomComplex R (F.obj X) (F.obj Y)).d (n - 1) n).hom u = g - F.dgMap n f := by
  have hsurj := ((ConcreteCategory.isIso_iff_bijective _).mp (hF.isIso_homologyMap X Y n)).2
  obtain ⟨c, hc⟩ := hsurj (dgCohomologyClass R n g ((mem_dgCyclesDeg R).mpr hg))
  obtain ⟨f, hf, rfl⟩ := exists_dgCohomologyClass_eq R c
  rw [homologyMap_dgCohomologyClass] at hc
  obtain ⟨u, hu⟩ := (mem_dgBoundariesDeg R).mp ((dgCohomologyClass_eq_iff R _ _).mp hc.symm)
  exact ⟨f, (mem_dgCyclesDeg R).mp hf, u, hu.trans (by rw [F.dgMap_apply])⟩

end Helpers

/-! ### 3. Tabuada fibrations and strict-to-homotopy pullback comparison -/

section TabuadaFibration

variable {R : Type v} [CommRing R]

/-- A differential graded functor `F : C → D` is a **Tabuada fibration** if it is degreewise
surjective on every Hom complex and satisfies isomorphism lifting in `H⁰` (every differential
graded homotopy equivalence in `D` with target `F.obj Y` lifts to a differential graded homotopy
equivalence in `C` with target `Y` agreeing with `e` in `H⁰(D)`). -/
structure IsTabuadaFibration {C : Type u₁} {D : Type u₂} [DGCategory R C] [DGCategory R D]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) : Prop where
  /-- Degreewise surjectivity on every Hom complex. -/
  surjective_dgMap : ∀ (X Y : C) (n : ℤ), Function.Surjective (F.dgMap (X := X) (Y := Y) n)
  /-- Isomorphism lifting in `H⁰`. -/
  lift_homotopyEquiv : ∀ (Y : C) (U : D) (e : DGHomotopyEquiv R U (F.obj Y)),
    ∃ (X : C) (hX : F.obj X = U) (e' : DGHomotopyEquiv R X Y),
      DGHomotopyCategory.homOf R (F.dgMap 0 e'.hom) (F.dgMap_mem_dgCycles e'.hom_mem_dgCycles) =
        eqToHom (congrArg (DGHomotopyCategory.of R) hX) ≫
          DGHomotopyCategory.homOf R e.hom e.hom_mem_dgCycles

/-- Definitional characterization of `IsTabuadaFibration`. -/
theorem isTabuadaFibration_def {C : Type u₁} {D : Type u₂} [DGCategory R C] [DGCategory R D]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.IsTabuadaFibration ↔
      (∀ (X Y : C) (n : ℤ), Function.Surjective (F.dgMap (X := X) (Y := Y) n)) ∧
      (∀ (Y : C) (U : D) (e : DGHomotopyEquiv R U (F.obj Y)),
        ∃ (X : C) (hX : F.obj X = U) (e' : DGHomotopyEquiv R X Y),
          DGHomotopyCategory.homOf R (F.dgMap 0 e'.hom) (F.dgMap_mem_dgCycles e'.hom_mem_dgCycles) =
            eqToHom (congrArg (DGHomotopyCategory.of R) hX) ≫
              DGHomotopyCategory.homOf R e.hom e.hom_mem_dgCycles) :=
  ⟨fun h ↦ ⟨h.surjective_dgMap, h.lift_homotopyEquiv⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- `F` is a Tabuada fibration iff it is degreewise surjective on hom-complexes and lifts homotopy
equivalences in `H⁰`. -/
@[simp, grind =] theorem isTabuadaFibration_iff {C : Type u₁} {D : Type u₂} [DGCategory R C]
    [DGCategory R D] (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.IsTabuadaFibration ↔
      (∀ (X Y : C) (n : ℤ), Function.Surjective (F.dgMap (X := X) (Y := Y) n)) ∧
      (∀ (Y : C) (U : D) (e : DGHomotopyEquiv R U (F.obj Y)),
        ∃ (X : C) (hX : F.obj X = U) (e' : DGHomotopyEquiv R X Y),
          DGHomotopyCategory.homOf R (F.dgMap 0 e'.hom) (F.dgMap_mem_dgCycles e'.hom_mem_dgCycles) =
            eqToHom (congrArg (DGHomotopyCategory.of R) hX) ≫
              DGHomotopyCategory.homOf R e.hom e.hom_mem_dgCycles) :=
  isTabuadaFibration_def F

section StrictComparison

variable {C₁ C₂ D : Type u} [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
  (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
  (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D)

private noncomputable def evalPullbackIsLimit {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K₁ ⟶ K₃) (ψ : K₂ ⟶ K₃) (d : ℤ) :=
  isLimitOfHasPullbackOfPreservesLimit
    (HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) d) φ ψ

private def strictSpanHom {M : ModuleCat.{v} R} (x : M) : ModuleCat.of R R ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)

private lemma strictSpanHom_comp {M N : ModuleCat.{v} R} (x : M) (f : M ⟶ N) :
    strictSpanHom x ≫ f = strictSpanHom (f.hom x) := by ext; simp [strictSpanHom]

private lemma strictSpanHom_injective {M : ModuleCat.{v} R} {x y : M}
    (h : strictSpanHom x = strictSpanHom y) : x = y := by
  simpa [strictSpanHom] using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : R)

private noncomputable def complexPullbackLift {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K₁ ⟶ K₃) (ψ : K₂ ⟶ K₃) {d : ℤ} (u : K₁.X d) (v : K₂.X d)
    (huv : (φ.f d).hom u = (ψ.f d).hom v) : (Limits.pullback φ ψ).X d :=
  (PullbackCone.IsLimit.lift (evalPullbackIsLimit φ ψ d) (strictSpanHom u) (strictSpanHom v)
    (by simp [strictSpanHom_comp, huv])).hom (1 : R)

private lemma complexPullbackLift_fst {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K₁ ⟶ K₃) (ψ : K₂ ⟶ K₃) {d : ℤ} (u : K₁.X d) (v : K₂.X d)
    (huv : (φ.f d).hom u = (ψ.f d).hom v) :
    ((Limits.pullback.fst φ ψ).f d).hom (complexPullbackLift φ ψ u v huv) = u := by
  have h := PullbackCone.IsLimit.lift_fst (evalPullbackIsLimit φ ψ d) (strictSpanHom u)
    (strictSpanHom v) (by simp [strictSpanHom_comp, huv])
  simpa [complexPullbackLift,
    strictSpanHom] using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) 1

private lemma complexPullbackLift_snd {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K₁ ⟶ K₃) (ψ : K₂ ⟶ K₃) {d : ℤ} (u : K₁.X d) (v : K₂.X d)
    (huv : (φ.f d).hom u = (ψ.f d).hom v) :
    ((Limits.pullback.snd φ ψ).f d).hom (complexPullbackLift φ ψ u v huv) = v := by
  have h := PullbackCone.IsLimit.lift_snd (evalPullbackIsLimit φ ψ d) (strictSpanHom u)
    (strictSpanHom v) (by simp [strictSpanHom_comp, huv])
  simpa [complexPullbackLift,
    strictSpanHom] using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) 1

private lemma complexPullback_ext {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    {φ : K₁ ⟶ K₃} {ψ : K₂ ⟶ K₃} {d : ℤ} {w₁ w₂ : (Limits.pullback φ ψ).X d}
    (h₁ : ((Limits.pullback.fst φ ψ).f d).hom w₁ = ((Limits.pullback.fst φ ψ).f d).hom w₂)
    (h₂ : ((Limits.pullback.snd φ ψ).f d).hom w₁ = ((Limits.pullback.snd φ ψ).f d).hom w₂) :
    w₁ = w₂ :=
  strictSpanHom_injective (PullbackCone.IsLimit.hom_ext (evalPullbackIsLimit φ ψ d)
    (by change _ ≫ (Limits.pullback.fst φ ψ).f d = _ ≫ _; simp [strictSpanHom_comp, h₁])
    (by change _ ≫ (Limits.pullback.snd φ ψ).f d = _ ≫ _; simp [strictSpanHom_comp, h₂]))

private noncomputable def strictFst : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
    (EnrichedCat.PullbackVCatObj F₁ F₂) C₁ :=
  EnrichedCat.pullbackFst (V := CochainComplex (ModuleCat.{v} R) ℤ)
    (A := EnrichedCat.of _ C₁) (B := EnrichedCat.of _ C₂) (C := EnrichedCat.of _ D) F₁ F₂

private noncomputable def strictSnd : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
    (EnrichedCat.PullbackVCatObj F₁ F₂) C₂ :=
  EnrichedCat.pullbackSnd (V := CochainComplex (ModuleCat.{v} R) ℤ)
    (A := EnrichedCat.of _ C₁) (B := EnrichedCat.of _ C₂) (C := EnrichedCat.of _ D) F₁ F₂

private noncomputable abbrev strictFstHom {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} (n : ℤ) :
    DGHom R n X Y →ₗ[R] DGHom R n X.fst Y.fst := (strictFst F₁ F₂).dgMap n

private noncomputable abbrev strictSndHom {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} (n : ℤ) :
    DGHom R n X Y →ₗ[R] DGHom R n X.snd Y.snd := (strictSnd F₁ F₂).dgMap n

private lemma strictFst_dgMap {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} (n : ℤ)
    (w : DGHom R n X Y) : strictFstHom F₁ F₂ n w = ((pullback.fst (F₁.map X.fst Y.fst)
      (F₂.map X.snd Y.snd ≫ eqToHom (EnrichedCat.pullbackHomEq X Y))).f n).hom w :=
  ((strictFst F₁ F₂).dgMap_apply w).trans (congrArg (fun φ ↦ (φ.f n).hom w)
    (EnrichedCat.pullbackFst_map (V := CochainComplex (ModuleCat.{v} R) ℤ)
      (A := EnrichedCat.of _ C₁) (B := EnrichedCat.of _ C₂) (C := EnrichedCat.of _ D) F₁ F₂ X Y))

private lemma strictSnd_dgMap {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} (n : ℤ)
    (w : DGHom R n X Y) : strictSndHom F₁ F₂ n w = ((pullback.snd (F₁.map X.fst Y.fst)
      (F₂.map X.snd Y.snd ≫ eqToHom (EnrichedCat.pullbackHomEq X Y))).f n).hom w :=
  ((strictSnd F₁ F₂).dgMap_apply w).trans (congrArg (fun φ ↦ (φ.f n).hom w)
    (EnrichedCat.pullbackSnd_map (V := CochainComplex (ModuleCat.{v} R) ℤ)
      (A := EnrichedCat.of _ C₁) (B := EnrichedCat.of _ C₂) (C := EnrichedCat.of _ D) F₁ F₂ X Y))

private lemma strictFstHom_d {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} (a b : ℤ)
    (w : DGHom R a X Y) : strictFstHom F₁ F₂ b (((dgHomComplex R X Y).d a b).hom w) =
      ((dgHomComplex R X.fst Y.fst).d a b).hom (strictFstHom F₁ F₂ a w) :=
  (strictFst F₁ F₂).dgMap_d a b w

private lemma strictSndHom_d {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} (a b : ℤ)
    (w : DGHom R a X Y) : strictSndHom F₁ F₂ b (((dgHomComplex R X Y).d a b).hom w) =
      ((dgHomComplex R X.snd Y.snd).d a b).hom (strictSndHom F₁ F₂ a w) :=
  (strictSnd F₁ F₂).dgMap_d a b w

private lemma strictFstHom_dgDifferential {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} (n : ℤ)
    (w : DGHom R n X Y) : strictFstHom F₁ F₂ (n + 1) (dgDifferential R n w) =
      dgDifferential R n (strictFstHom F₁ F₂ n w) :=
  (strictFst F₁ F₂).dgMap_dgDifferential w

private lemma strictSndHom_dgDifferential {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} (n : ℤ)
    (w : DGHom R n X Y) : strictSndHom F₁ F₂ (n + 1) (dgDifferential R n w) =
      dgDifferential R n (strictSndHom F₁ F₂ n w) :=
  (strictSnd F₁ F₂).dgMap_dgDifferential w

private lemma strict_dgMap_compat {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} {n : ℤ}
    (w : DGHom R n X Y) :
    dgComp R (F₁.dgMap n (strictFstHom F₁ F₂ n w)) (DGHomotopyEquiv.ofEq R Y.eq).hom (add_zero n) =
      dgComp R (DGHomotopyEquiv.ofEq R X.eq).hom (F₂.dgMap n (strictSndHom F₁ F₂ n w))
        (zero_add n) := by
  have hcond := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun φ ↦ φ.f n)
    (pullback.condition (f := F₁.map X.fst Y.fst)
      (g := F₂.map X.snd Y.snd ≫ eqToHom (EnrichedCat.pullbackHomEq X Y))))) w
  have hcond' : ((F₁.map X.fst Y.fst).f n).hom (((pullback.fst (F₁.map X.fst Y.fst)
        (F₂.map X.snd Y.snd ≫ eqToHom (EnrichedCat.pullbackHomEq X Y))).f n).hom w) =
      ((eqToHom (EnrichedCat.pullbackHomEq X Y)).f n).hom (((F₂.map X.snd Y.snd).f n).hom
        (((pullback.snd (F₁.map X.fst Y.fst) (F₂.map X.snd Y.snd ≫
          eqToHom (EnrichedCat.pullbackHomEq X Y))).f n).hom w)) := by
    simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using hcond
  have h1 : F₁.dgMap n (strictFstHom F₁ F₂ n w) =
      ((eqToHom (EnrichedCat.pullbackHomEq X Y)).f n).hom (F₂.dgMap n (strictSndHom F₁ F₂ n w)) :=
    (F₁.dgMap_apply _).trans ((congrArg ((F₁.map X.fst Y.fst).f n).hom
      (strictFst_dgMap F₁ F₂ n w)).trans (hcond'.trans (congrArg
      ((eqToHom (EnrichedCat.pullbackHomEq X Y)).f n).hom ((congrArg ((F₂.map X.snd Y.snd).f n).hom
      (strictSnd_dgMap F₁ F₂ n w).symm).trans (F₂.dgMap_apply _).symm))))
  have heq : ∀ {U₁ U₂ V₁ V₂ : D} (hU : U₁ = U₂) (hV : V₁ = V₂) (a : DGHom R n U₂ V₂),
      dgComp R (((eqToHom (congrArg₂ (· ⟶[CochainComplex (ModuleCat.{v} R) ℤ] ·)
          hU.symm hV.symm)).f n).hom a) (DGHomotopyEquiv.ofEq R hV).hom (add_zero n) =
        dgComp R (DGHomotopyEquiv.ofEq R hU).hom a (zero_add n) := by
    intro U₁ U₂ V₁ V₂ hU hV a; subst hU hV; simp [dgComp_dgId, dgId_dgComp]
  exact (congrArg (fun x ↦ dgComp R x (DGHomotopyEquiv.ofEq R Y.eq).hom (add_zero n)) h1).trans
    (heq X.eq Y.eq (F₂.dgMap n (strictSndHom F₁ F₂ n w)))

private lemma dgHomCast_eq_dgComp_ofEq {U₁ U₂ V₁ V₂ : D} (hU : U₁ = U₂) (hV : V₁ = V₂)
    {n : ℤ} (a : DGHom R n U₁ V₁) (b : DGHom R n U₂ V₂) :
    dgComp R a (DGHomotopyEquiv.ofEq R hV).hom (add_zero n) =
      dgComp R (DGHomotopyEquiv.ofEq R hU).hom b (zero_add n) ↔
    a = ((eqToHom (congrArg₂ (· ⟶[CochainComplex (ModuleCat.{v} R) ℤ] ·)
      hU.symm hV.symm)).f n).hom b := by subst hU hV; simp [dgComp_dgId, dgId_dgComp]

private noncomputable def strictPullbackLift {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} {n : ℤ}
    (a : DGHom R n X.fst Y.fst) (b : DGHom R n X.snd Y.snd)
    (hab : dgComp R (F₁.dgMap n a) (DGHomotopyEquiv.ofEq R Y.eq).hom (add_zero n) =
      dgComp R (DGHomotopyEquiv.ofEq R X.eq).hom (F₂.dgMap n b) (zero_add n)) : DGHom R n X Y :=
  complexPullbackLift (F₁.map X.fst Y.fst)
    (F₂.map X.snd Y.snd ≫ eqToHom (EnrichedCat.pullbackHomEq X Y)) a b (by
      have h1 := (dgHomCast_eq_dgComp_ofEq X.eq Y.eq (F₁.dgMap n a) (F₂.dgMap n b)).mp hab
      rw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply] at h1
      simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using h1)

private lemma strictPullbackLift_fst {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} {n : ℤ}
    (a : DGHom R n X.fst Y.fst) (b : DGHom R n X.snd Y.snd)
    (hab : dgComp R (F₁.dgMap n a) (DGHomotopyEquiv.ofEq R Y.eq).hom (add_zero n) =
      dgComp R (DGHomotopyEquiv.ofEq R X.eq).hom (F₂.dgMap n b) (zero_add n)) :
    strictFstHom F₁ F₂ n (strictPullbackLift F₁ F₂ a b hab) = a :=
  (strictFst_dgMap F₁ F₂ n _).trans (complexPullbackLift_fst _ _ a b _)

private lemma strictPullbackLift_snd {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} {n : ℤ}
    (a : DGHom R n X.fst Y.fst) (b : DGHom R n X.snd Y.snd)
    (hab : dgComp R (F₁.dgMap n a) (DGHomotopyEquiv.ofEq R Y.eq).hom (add_zero n) =
      dgComp R (DGHomotopyEquiv.ofEq R X.eq).hom (F₂.dgMap n b) (zero_add n)) :
    strictSndHom F₁ F₂ n (strictPullbackLift F₁ F₂ a b hab) = b :=
  (strictSnd_dgMap F₁ F₂ n _).trans (complexPullbackLift_snd _ _ a b _)

private lemma strictPullback_ext {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} {n : ℤ}
    {w₁ w₂ : DGHom R n X Y} (h1 : strictFstHom F₁ F₂ n w₁ = strictFstHom F₁ F₂ n w₂)
    (h2 : strictSndHom F₁ F₂ n w₁ = strictSndHom F₁ F₂ n w₂) : w₁ = w₂ :=
  complexPullback_ext
    ((strictFst_dgMap F₁ F₂ n w₁).symm.trans (h1.trans (strictFst_dgMap F₁ F₂ n w₂)))
    ((strictSnd_dgMap F₁ F₂ n w₁).symm.trans (h2.trans (strictSnd_dgMap F₁ F₂ n w₂)))

private noncomputable abbrev strictToHomotopyPullbackDGObj
    (X : EnrichedCat.PullbackVCatObj F₁ F₂) : HomotopyPullbackDGObj F₁ F₂ :=
  ⟨X.fst, X.snd, DGHomotopyEquiv.ofEq R X.eq⟩

private noncomputable def strictToHomotopyPullbackDGLinear
    {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} (n : ℤ) : DGHom R n X Y →ₗ[R]
      DGHom R n (strictToHomotopyPullbackDGObj F₁ F₂ X)
        (strictToHomotopyPullbackDGObj F₁ F₂ Y) where
  toFun w := hpMk (strictFstHom F₁ F₂ n w) (strictSndHom F₁ F₂ n w) 0
  map_add' w₁ w₂ := hp_ext (map_add _ w₁ w₂) (map_add _ w₁ w₂)
    (by change (0 : DGHom R (n - 1) _ _) = 0 + 0; exact (add_zero 0).symm)
  map_smul' r w := hp_ext (map_smul _ r w) (map_smul _ r w)
    (by change (0 : DGHom R (n - 1) _ _) = r • 0; exact (smul_zero r).symm)

private lemma strictToHomotopyPullbackDGLinear_fst {X Y : EnrichedCat.PullbackVCatObj F₁ F₂}
    (n : ℤ) (w : DGHom R n X Y) :
    hpFst (strictToHomotopyPullbackDGLinear F₁ F₂ n w) = strictFstHom F₁ F₂ n w := rfl

private lemma strictToHomotopyPullbackDGLinear_snd {X Y : EnrichedCat.PullbackVCatObj F₁ F₂}
    (n : ℤ) (w : DGHom R n X Y) :
    hpSnd (strictToHomotopyPullbackDGLinear F₁ F₂ n w) = strictSndHom F₁ F₂ n w := rfl

private lemma strictToHomotopyPullbackDGLinear_thd {X Y : EnrichedCat.PullbackVCatObj F₁ F₂}
    (n : ℤ) (w : DGHom R n X Y) : hpThd (strictToHomotopyPullbackDGLinear F₁ F₂ n w) = 0 := rfl

private lemma strictToHomotopyPullbackDGLinear_d {X Y : EnrichedCat.PullbackVCatObj F₁ F₂}
    (n : ℤ) (w : DGHom R n X Y) :
    strictToHomotopyPullbackDGLinear F₁ F₂ (n + 1) (dgDifferential R n w) =
      dgDifferential R n (strictToHomotopyPullbackDGLinear F₁ F₂ n w) := by
  refine hp_ext ?_ ?_ ?_
  · rw [strictToHomotopyPullbackDGLinear_fst, hp_d_fst, strictToHomotopyPullbackDGLinear_fst]
    exact strictFstHom_dgDifferential F₁ F₂ n w
  · rw [strictToHomotopyPullbackDGLinear_snd, hp_d_snd, strictToHomotopyPullbackDGLinear_snd]
    exact strictSndHom_dgDifferential F₁ F₂ n w
  · rw [strictToHomotopyPullbackDGLinear_thd, hp_d_thd, strictToHomotopyPullbackDGLinear_fst,
      strictToHomotopyPullbackDGLinear_snd, strictToHomotopyPullbackDGLinear_thd, map_zero,
      sub_zero]
    apply castDeg_injective (add_sub_cancel_right n 1)
    rw [map_zero, map_sub, castDeg_dgComp, castDeg_dgComp, strict_dgMap_compat F₁ F₂ w, sub_self]

private lemma strictToHomotopyPullbackDGLinear_id (X : EnrichedCat.PullbackVCatObj F₁ F₂) :
    strictToHomotopyPullbackDGLinear F₁ F₂ 0 (dgId R X) =
      dgId R (strictToHomotopyPullbackDGObj F₁ F₂ X) :=
  hp_ext (by rw [strictToHomotopyPullbackDGLinear_fst,
    hp_id_fst]; exact (strictFst F₁ F₂).dgMap_dgId X)
    (by rw [strictToHomotopyPullbackDGLinear_snd, hp_id_snd]; exact (strictSnd F₁ F₂).dgMap_dgId X)
    (by rw [strictToHomotopyPullbackDGLinear_thd, hp_id_thd])

private lemma strictToHomotopyPullbackDGLinear_comp {X Y Z : EnrichedCat.PullbackVCatObj F₁ F₂}
    {p q n : ℤ} (u : DGHom R p X Y) (v : DGHom R q Y Z) (h : p + q = n) :
    strictToHomotopyPullbackDGLinear F₁ F₂ n (dgComp R u v h) =
      dgComp R (strictToHomotopyPullbackDGLinear F₁ F₂ p u)
        (strictToHomotopyPullbackDGLinear F₁ F₂ q v) h := by
  refine hp_ext ?_ ?_ ?_
  · rw [strictToHomotopyPullbackDGLinear_fst, hp_comp_fst, strictToHomotopyPullbackDGLinear_fst,
      strictToHomotopyPullbackDGLinear_fst]; exact (strictFst F₁ F₂).dgMap_dgComp u v h
  · rw [strictToHomotopyPullbackDGLinear_snd, hp_comp_snd, strictToHomotopyPullbackDGLinear_snd,
      strictToHomotopyPullbackDGLinear_snd]; exact (strictSnd F₁ F₂).dgMap_dgComp u v h
  · rw [strictToHomotopyPullbackDGLinear_thd, hp_comp_thd, strictToHomotopyPullbackDGLinear_thd,
      strictToHomotopyPullbackDGLinear_thd, dgComp_zero, zero_dgComp, smul_zero, add_zero]

/-- Canonical comparison differential graded functor from the strict pullback
`EnrichedCat.PullbackVCatObj F₁ F₂` into the mapping-cocone homotopy pullback
`HomotopyPullbackDGObj F₁ F₂`. -/
noncomputable def strictToHomotopyPullbackDG :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (EnrichedCat.PullbackVCatObj F₁ F₂) (HomotopyPullbackDGObj F₁ F₂) :=
  EnrichedFunctor.ofDGMap (strictToHomotopyPullbackDGObj F₁ F₂)
    (fun {_ _} n ↦ strictToHomotopyPullbackDGLinear F₁ F₂ n)
    (fun {_ _} n w ↦ strictToHomotopyPullbackDGLinear_d F₁ F₂ n w)
    (fun X ↦ strictToHomotopyPullbackDGLinear_id F₁ F₂ X)
    (fun {_ _ _ _ _ _} u v h ↦ strictToHomotopyPullbackDGLinear_comp F₁ F₂ u v h)

/-- Object action of `strictToHomotopyPullbackDG`. -/
@[simp, grind =] theorem strictToHomotopyPullbackDG_obj (X : EnrichedCat.PullbackVCatObj F₁ F₂) :
    (strictToHomotopyPullbackDG F₁ F₂).obj X = ⟨X.fst, X.snd, DGHomotopyEquiv.ofEq R X.eq⟩ := by
  rw [strictToHomotopyPullbackDG, EnrichedFunctor.ofDGMap_obj]

/-- Morphism action of `strictToHomotopyPullbackDG`. -/
@[simp, grind =] theorem strictToHomotopyPullbackDG_dgMap
    {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} (n : ℤ) (w : DGHom R n X Y) :
    (strictToHomotopyPullbackDG F₁ F₂).dgMap n w =
      (strictToHomotopyPullbackDG_obj F₁ F₂ X).symm ▸
        (strictToHomotopyPullbackDG_obj F₁ F₂ Y).symm ▸
        (((EnrichedCat.pullbackFst (V := CochainComplex (ModuleCat.{v} R) ℤ)
            (A := EnrichedCat.of _ C₁) (B := EnrichedCat.of _ C₂) (C := EnrichedCat.of _ D)
            F₁ F₂).dgMap n w,
          (EnrichedCat.pullbackSnd (V := CochainComplex (ModuleCat.{v} R) ℤ)
            (A := EnrichedCat.of _ C₁) (B := EnrichedCat.of _ C₂) (C := EnrichedCat.of _ D)
            F₁ F₂).dgMap n w, 0) :
          DGHom R n
            (⟨X.fst, X.snd, DGHomotopyEquiv.ofEq R X.eq⟩ : HomotopyPullbackDGObj F₁ F₂)
            (⟨Y.fst, Y.snd, DGHomotopyEquiv.ofEq R Y.eq⟩ : HomotopyPullbackDGObj F₁ F₂)) := by
  refine (EnrichedFunctor.dgMap_ofDGMap (strictToHomotopyPullbackDGObj F₁ F₂)
    (fun {_ _} k ↦ strictToHomotopyPullbackDGLinear F₁ F₂ k)
    (fun {_ _} k u ↦ strictToHomotopyPullbackDGLinear_d F₁ F₂ k u)
    (strictToHomotopyPullbackDGLinear_id F₁ F₂)
    (fun {_ _ _ _ _ _} u v h ↦ strictToHomotopyPullbackDGLinear_comp F₁ F₂ u v h) n w).trans ?_
  have hx : strictToHomotopyPullbackDG_obj F₁ F₂ X = rfl := rfl
  have hy : strictToHomotopyPullbackDG_obj F₁ F₂ Y = rfl := rfl
  rw [hx, hy]; rfl

private lemma strictToHomotopyPullbackDG_inj (hF₂ : IsTabuadaFibration F₂)
    {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} {n : ℤ} (w : DGHom R n X Y)
    (hu_ex : ∃ u : DGHom R (n - 1) (strictToHomotopyPullbackDGObj F₁ F₂ X)
        (strictToHomotopyPullbackDGObj F₁ F₂ Y),
      ((dgHomComplex R _ _).d (n - 1) n).hom u = strictToHomotopyPullbackDGLinear F₁ F₂ n w) :
    ∃ v : DGHom R (n - 1) X Y, ((dgHomComplex R X Y).d (n - 1) n).hom v = w := by
  obtain ⟨u, hu⟩ := hu_ex
  have hu1 : ((dgHomComplex R X.fst Y.fst).d (n - 1) n).hom (hpFst u) = strictFstHom F₁ F₂ n w :=
    by rw [← strictToHomotopyPullbackDGLinear_fst (F₁ := F₁) (F₂ := F₂) n w, ← hu, hp_d_sub_one_fst]
  have hu2 : ((dgHomComplex R X.snd Y.snd).d (n - 1) n).hom (hpSnd u) = strictSndHom F₁ F₂ n w :=
    by rw [← strictToHomotopyPullbackDGLinear_snd (F₁ := F₁) (F₂ := F₂) n w, ← hu, hp_d_sub_one_snd]
  have hu3 : dgComp R (F₁.dgMap (n - 1) (hpFst u)) (DGHomotopyEquiv.ofEq R Y.eq).hom (by omega) -
      dgComp R (DGHomotopyEquiv.ofEq R X.eq).hom (F₂.dgMap (n - 1) (hpSnd u)) (by omega) -
      ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom (hpThd u) = 0 := by
    rw [← strictToHomotopyPullbackDGLinear_thd (F₁ := F₁) (F₂ := F₂) n w, ← hu, hp_d_sub_one_thd]
  obtain ⟨γ, hγ⟩ := hF₂.surjective_dgMap X.snd Y.snd (n - 1 - 1) (dgHomCast X.eq rfl (hpThd u))
  let b := hpSnd u + ((dgHomComplex R X.snd Y.snd).d (n - 1 - 1) (n - 1)).hom γ
  have hcompat : dgComp R (F₁.dgMap (n - 1) (hpFst u)) (DGHomotopyEquiv.ofEq R Y.eq).hom
      (add_zero (n - 1)) = dgComp R (DGHomotopyEquiv.ofEq R X.eq).hom (F₂.dgMap (n - 1) b)
      (zero_add (n - 1)) := by
    have hF2γ : dgComp R (DGHomotopyEquiv.ofEq R X.eq).hom (F₂.dgMap (n - 1)
        (((dgHomComplex R X.snd Y.snd).d (n - 1 - 1) (n - 1)).hom γ)) (zero_add (n - 1)) =
        ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom (hpThd u) := by
      rw [dgComp_ofEq_left X.eq, F₂.dgMap_d, dgHomCast_d, hγ, dgHomCast_trans, dgHomCast_rfl]
    rw [map_add, dgComp_add, hF2γ]; exact eq_of_sub_eq_zero (by rw [← hu3]; abel)
  refine ⟨strictPullbackLift F₁ F₂ (hpFst u) b hcompat, strictPullback_ext F₁ F₂ ?_ ?_⟩
  · rw [strictFstHom_d, strictPullbackLift_fst, hu1]
  · rw [strictSndHom_d, strictPullbackLift_snd]; simp only [b, map_add, d_d_apply_zero, add_zero,
    hu2]

private lemma strictToHomotopyPullbackDG_surj (hF₂ : IsTabuadaFibration F₂)
    {X Y : EnrichedCat.PullbackVCatObj F₁ F₂} {n : ℤ}
    (g : DGHom R n (strictToHomotopyPullbackDGObj F₁ F₂ X)
        (strictToHomotopyPullbackDGObj F₁ F₂ Y)) (hg : dgDifferential R n g = 0) :
    ∃ (w : DGHom R n X Y), dgDifferential R n w = 0 ∧
      ∃ u : DGHom R (n - 1) (strictToHomotopyPullbackDGObj F₁ F₂ X)
          (strictToHomotopyPullbackDGObj F₁ F₂ Y),
        ((dgHomComplex R _ _).d (n - 1) n).hom u =
          strictToHomotopyPullbackDGLinear F₁ F₂ n w - g := by
  have hg1 : dgDifferential R n (hpFst g) = 0 := (hp_d_fst n g).symm.trans (congrArg hpFst hg)
  have hg2 : dgDifferential R n (hpSnd g) = 0 := (hp_d_snd n g).symm.trans (congrArg hpSnd hg)
  have hg3 : ((dgHomComplex R _ _).d (n - 1) n).hom (hpThd g) =
      dgComp R (F₁.dgMap n (hpFst g)) (DGHomotopyEquiv.ofEq R Y.eq).hom (add_zero n) -
      dgComp R (DGHomotopyEquiv.ofEq R X.eq).hom (F₂.dgMap n (hpSnd g)) (zero_add n) := by
    have h4 := congrArg (castDeg R (add_sub_cancel_right n 1))
      ((hp_d_thd n g).symm.trans (congrArg hpThd hg))
    rw [hp_zero_thd, map_zero, map_sub, map_sub, castDeg_dgComp, castDeg_dgComp, castDeg_d] at h4
    exact (sub_eq_zero.mp h4).symm
  obtain ⟨γ, hγ⟩ := hF₂.surjective_dgMap X.snd Y.snd (n - 1) (dgHomCast X.eq rfl (hpThd g))
  let b := hpSnd g + ((dgHomComplex R X.snd Y.snd).d (n - 1) n).hom γ
  have hcompat : dgComp R (F₁.dgMap n (hpFst g)) (DGHomotopyEquiv.ofEq R Y.eq).hom (add_zero n) =
      dgComp R (DGHomotopyEquiv.ofEq R X.eq).hom (F₂.dgMap n b) (zero_add n) := by
    have hF2γ : dgComp R (DGHomotopyEquiv.ofEq R X.eq).hom (F₂.dgMap n
        (((dgHomComplex R X.snd Y.snd).d (n - 1) n).hom γ)) (zero_add n) =
        ((dgHomComplex R _ _).d (n - 1) n).hom (hpThd g) := by
      rw [dgComp_ofEq_left X.eq, F₂.dgMap_d, dgHomCast_d, hγ, dgHomCast_trans, dgHomCast_rfl]
    rw [map_add, dgComp_add, hF2γ, hg3]; abel
  let w : DGHom R n X Y := strictPullbackLift F₁ F₂ (hpFst g) b hcompat
  have hwd : dgDifferential R n w = 0 := by
    refine strictPullback_ext F₁ F₂ ?_ ?_
    · rw [strictFstHom_dgDifferential, strictPullbackLift_fst, hg1, map_zero]
    · rw [strictSndHom_dgDifferential, strictPullbackLift_snd, map_zero]
      simp only [b, map_add, hg2, zero_add]; exact d_d_apply_zero γ
  refine ⟨w, hwd, hpMk 0 γ 0, hp_ext ?_ ?_ ?_⟩
  · rw [hp_d_sub_one_fst, hpMk_fst, map_zero, hp_sub_fst, strictToHomotopyPullbackDGLinear_fst,
      strictPullbackLift_fst, sub_self]
  · rw [hp_d_sub_one_snd, hpMk_snd, hp_sub_snd, strictToHomotopyPullbackDGLinear_snd,
      strictPullbackLift_snd]; simp [b]
  · rw [hp_d_sub_one_thd, hpMk_fst, hpMk_snd, hpMk_thd, hp_sub_thd,
      strictToHomotopyPullbackDGLinear_thd, map_zero, map_zero, zero_dgComp, zero_sub, sub_zero,
      dgComp_ofEq_left X.eq, hγ, dgHomCast_trans, dgHomCast_rfl, zero_sub]

/-- Whenever `F₂` is a Tabuada fibration, the canonical comparison functor from the strict pullback
to the mapping-cocone homotopy pullback is a quasi-equivalence. -/
theorem isQuasiEquivalence_strictToHomotopyPullbackDG (hF₂ : IsTabuadaFibration F₂) :
    (strictToHomotopyPullbackDG F₁ F₂).IsQuasiEquivalence := by
  rw [isQuasiEquivalence_iff_forall]
  refine ⟨?_, ?_⟩
  · rw [strictToHomotopyPullbackDG, isQuasiFullyFaithful_iff_isIso_homologyMap]
    exact fun X Y n ↦ isIso_homologyMap_ofDGMap_cycles (strictToHomotopyPullbackDGObj F₁ F₂)
      (fun {_ _} k ↦ strictToHomotopyPullbackDGLinear F₁ F₂ k)
      (fun {_ _} k w ↦ strictToHomotopyPullbackDGLinear_d F₁ F₂ k w)
      (fun Z ↦ strictToHomotopyPullbackDGLinear_id F₁ F₂ Z)
      (fun {_ _ _ _ _ _} u v h ↦ strictToHomotopyPullbackDGLinear_comp F₁ F₂ u v h) n
      (fun w _ hu ↦ strictToHomotopyPullbackDG_inj F₁ F₂ hF₂ w hu)
      (fun g hg ↦ strictToHomotopyPullbackDG_surj F₁ F₂ hF₂ g hg)
  · intro Y
    obtain ⟨X₂, hX₂, e', he'⟩ := hF₂.lift_homotopyEquiv Y.snd (F₁.obj Y.fst) Y.equiv
    let X : EnrichedCat.PullbackVCatObj F₁ F₂ := ⟨Y.fst, X₂, hX₂.symm⟩
    have hsq : DGHomotopyCategory.homOf R (F₁.dgMap 0 (dgId R Y.fst))
          (F₁.dgMap_mem_dgCycles ((mem_dgCycles R).mpr (dgDifferential_dgId R Y.fst))) ≫
        DGHomotopyCategory.homOf R Y.equiv.hom Y.equiv.hom_mem_dgCycles =
        DGHomotopyCategory.homOf R (DGHomotopyEquiv.ofEq R hX₂.symm).hom
          (DGHomotopyEquiv.ofEq R hX₂.symm).hom_mem_dgCycles ≫
        DGHomotopyCategory.homOf R (F₂.dgMap 0 e'.hom)
          (F₂.dgMap_mem_dgCycles e'.hom_mem_dgCycles) := by
      rw [homOf_ofEq hX₂.symm, he', ← Category.assoc, eqToHom_trans, eqToHom_refl]
      simp only [Category.id_comp, F₁.dgMap_dgId, DGHomotopyCategory.homOf_dgId]
    rw [DGHomotopyCategory.homOf_comp, DGHomotopyCategory.homOf_comp,
      DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries] at hsq
    obtain ⟨η₀, hη₀⟩ := hsq; rw [dgCompZero_def, dgCompZero_def] at hη₀
    let φ : DGHom R 0 (strictToHomotopyPullbackDGObj F₁ F₂ X) Y := hpMk (dgId R Y.fst) e'.hom η₀
    have hφ : φ ∈ dgCycles R (strictToHomotopyPullbackDGObj F₁ F₂ X) Y := by
      rw [mem_dgCycles]; refine hp_ext ?_ ?_ ?_
      · rw [hp_d_fst, hpMk_fst, hp_zero_fst]; exact dgDifferential_dgId R Y.fst
      · rw [hp_d_snd, hpMk_snd, hp_zero_snd]; exact e'.hom_closed
      · rw [hp_d_thd, hpMk_fst, hpMk_snd, hpMk_thd, hp_zero_thd]
        change _ - _ - dgDifferential R (-1) η₀ = 0; rw [hη₀, sub_self]
    have h1iso : IsIso (DGHomotopyCategory.homOf R (hpFst φ)
        ((mem_dgCycles R).mpr (dgDifferential_dgId R Y.fst))) := by
      rw [show DGHomotopyCategory.homOf R (hpFst φ) _ = 𝟙 (DGHomotopyCategory.of R Y.fst) from
        DGHomotopyCategory.homOf_dgId R Y.fst]; exact IsIso.id _
    have h2iso : IsIso (DGHomotopyCategory.homOf R (hpSnd φ) e'.hom_mem_dgCycles) :=
      show IsIso e'.toIso.hom from inferInstance
    exact ⟨X, ⟨eqToIso (congrArg (DGHomotopyCategory.of R)
      (strictToHomotopyPullbackDG_obj F₁ F₂ X)) ≪≫
      @asIso _ _ _ _ _ (isIso_homOf_homotopyPullbackDG_of_isIso_fst_snd F₁ F₂ φ hφ h1iso h2iso)⟩⟩

end StrictComparison
end TabuadaFibration

/-! ### 4. Concrete non-degenerate witnesses on two-object differential graded categories -/

section ConcreteWitness

private noncomputable abbrev singleComplex (R : Type v) [CommRing R] (k : ℤ) :
    CochainComplex (ModuleCat.{v} R) ℤ :=
  (HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.up ℤ) k).obj (ModuleCat.of R R)

private def zeroComplex (R : Type v) [CommRing R] : CochainComplex (ModuleCat.{v} R) ℤ where
  X _ := ModuleCat.of R PUnit; d _ _ := 0; shape _ _ _ := rfl; d_comp_d' _ _ _ _ _ := zero_comp

private noncomputable def singleEquiv {R : Type v} [CommRing R] {k d : ℤ} (h : d = k) :
    (singleComplex R k).X d ≃ₗ[R] R :=
  (((singleComplex R k).XIsoOfEq h).trans
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k (ModuleCat.of R R))).toLinearEquiv

private lemma subsingleton_singleComplex_of_ne {R : Type v} [CommRing R] {k d : ℤ} (h : d ≠ k) :
    Subsingleton ((singleComplex R k).X d) := by
  let hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) k (ModuleCat.of R R) d h
  refine ⟨fun x y ↦ ?_⟩
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hz.eq_of_tgt
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)))) (1 : R)
  change (LinearMap.toSpanSingleton R ((singleComplex R k).X d) x) (1 : R) =
    (LinearMap.toSpanSingleton R ((singleComplex R k).X d) y) (1 : R) at h1
  simpa only [LinearMap.toSpanSingleton_apply, one_smul] using h1

private instance instSubsingletonZeroComplex {R : Type v} [CommRing R] (d : ℤ) :
    Subsingleton ((zeroComplex R).X d) := inferInstanceAs (Subsingleton PUnit)

private noncomputable def mulSingle {R : Type v} [CommRing R] {k₁ k₂ k₃ p q n : ℤ}
    (hk : k₁ + k₂ = k₃) (hpq : p + q = n) :
    (singleComplex R k₁).X p →ₗ[R] (singleComplex R k₂).X q →ₗ[R] (singleComplex R k₃).X n :=
  if hp : p = k₁ then if hq : q = k₂ then
    LinearMap.mk₂ R
      (fun a b ↦ (singleEquiv (by omega : n = k₃)).symm (singleEquiv hp a * singleEquiv hq b))
      (fun _ _ _ ↦ by rw [map_add, add_mul, map_add])
      (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc, map_smul])
      (fun _ _ _ ↦ by rw [map_add, mul_add, map_add])
      (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm, map_smul])
  else 0 else 0

private lemma mulSingle_assoc {R : Type v} [CommRing R] {k₁ k₂ k₃ pqk qrk k₄ p q r pq qr n : ℤ}
    (h12 : k₁ + k₂ = pqk) (h23 : k₂ + k₃ = qrk) (h123 : k₁ + k₂ + k₃ = k₄)
    (hpq : p + q = pq) (hqr : q + r = qr) (hpqr : p + q + r = n)
    (a : (singleComplex R k₁).X p) (b : (singleComplex R k₂).X q) (c : (singleComplex R k₃).X r) :
    mulSingle (by omega : pqk + k₃ = k₄) (by omega : pq + r = n) (mulSingle h12 hpq a b) c =
      mulSingle (by omega : k₁ + qrk = k₄) (by omega : p + qr = n) a (mulSingle h23 hqr b c) := by
  by_cases hn : n = k₄
  · by_cases hp : p = k₁
    · by_cases hq : q = k₂
      · simp [mulSingle, hp, hq, (by omega : r = k₃), (by omega : pq = pqk),
          (by omega : qr = qrk), mul_assoc]
      · by_cases hqrk : qr = qrk <;> simp [mulSingle, hp, hq, hqrk]
    · simp [mulSingle, hp]
  · exact @Subsingleton.elim _ (subsingleton_singleComplex_of_ne hn) _ _

private lemma mulSingle_id_left {R : Type v} [CommRing R] {k q : ℤ} (g : (singleComplex R k).X q) :
    mulSingle (zero_add k) (zero_add q) ((singleEquiv (R := R) rfl).symm 1) g = g := by
  by_cases hq : q = k
  · simp [mulSingle, hq]
  · exact @Subsingleton.elim _ (subsingleton_singleComplex_of_ne hq) _ _

private lemma mulSingle_id_right {R : Type v} [CommRing R] {k p : ℤ} (f : (singleComplex R k).X p) :
    mulSingle (add_zero k) (add_zero p) f ((singleEquiv (R := R) rfl).symm 1) = f := by
  by_cases hp : p = k
  · simp [mulSingle, hp]
  · exact @Subsingleton.elim _ (subsingleton_singleComplex_of_ne hp) _ _

private noncomputable def witnessOne : (singleComplex ℤ 0).X 0 := (singleEquiv rfl).symm 1

@[ext] private structure WitnessCodiscreteDG : Type where val : Bool deriving DecidableEq

private noncomputable def witnessCodiscreteDGData : DGCategoryData ℤ WitnessCodiscreteDG where
  hom _ _ := singleComplex ℤ 0
  comp _ _ _ h := mulSingle (zero_add 0) h
  id _ := witnessOne
  d_comp _ _ _ := by
    simp [singleComplex, HomologicalComplex.single_obj_d, Units.smul_def, zsmul_zero]
  comp_assoc hpq hqr h f g k := mulSingle_assoc _ _ (by omega) hpq hqr h f g k
  id_comp g := mulSingle_id_left g
  comp_id f := mulSingle_id_right f

private noncomputable instance instDGCategoryWitnessCodiscreteDG :
    DGCategory ℤ WitnessCodiscreteDG := witnessCodiscreteDGData.toDGCategory

@[ext] private structure WitnessDiscreteDG : Type where val : Bool deriving DecidableEq

private instance instNontrivialWitnessDiscreteDG : Nontrivial WitnessDiscreteDG :=
  ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg WitnessDiscreteDG.val h)⟩⟩

private noncomputable def witnessDiscreteDGData : DGCategoryData ℤ WitnessDiscreteDG where
  hom X Y := match X.val, Y.val with
    | false, false => singleComplex ℤ 0
    | true, true => singleComplex ℤ 0
    | _, _ => zeroComplex ℤ
  comp {X Y Z} _ _ _ h := match X, Y, Z with
    | ⟨false⟩, ⟨false⟩, ⟨false⟩ => mulSingle (zero_add 0) h
    | ⟨true⟩, ⟨true⟩, ⟨true⟩ => mulSingle (zero_add 0) h
    | _, _, _ => 0
  id X := match X with
    | ⟨false⟩ => witnessOne
    | ⟨true⟩ => witnessOne
  d_comp {X Y Z _ _ _} _ _ _ := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> rcases Z with ⟨_ | _⟩ <;>
      simp [singleComplex, HomologicalComplex.single_obj_d, Units.smul_def, zsmul_zero]
  comp_assoc {W X Y Z _ _ _ _ _ _} hpq hqr h f g k := by
    rcases W with ⟨_ | _⟩ <;> rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
      rcases Z with ⟨_ | _⟩ <;> dsimp only <;>
      try exact mulSingle_assoc _ _ (by omega) hpq hqr h f g k
    all_goals simp
  id_comp {X Y _} g := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> dsimp only <;>
      try exact mulSingle_id_left g
    all_goals exact Subsingleton.elim _ _
  comp_id {X Y _} f := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> dsimp only <;>
      try exact mulSingle_id_right f
    all_goals exact Subsingleton.elim _ _

private noncomputable instance instDGCategoryWitnessDiscreteDG :
    DGCategory ℤ WitnessDiscreteDG := witnessDiscreteDGData.toDGCategory

@[ext] private structure WitnessPosDegDG : Type where val : Bool deriving DecidableEq

private instance instNontrivialWitnessPosDegDG : Nontrivial WitnessPosDegDG :=
  ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg WitnessPosDegDG.val h)⟩⟩

private noncomputable def witnessPosDegDGData : DGCategoryData ℤ WitnessPosDegDG where
  hom X Y := match X.val, Y.val with
    | false, false => singleComplex ℤ 0
    | true, true => singleComplex ℤ 0
    | false, true => singleComplex ℤ 1
    | true, false => zeroComplex ℤ
  comp {X Y Z} _ _ _ h := match X, Y, Z with
    | ⟨false⟩, ⟨false⟩, ⟨false⟩ => mulSingle (zero_add 0) h
    | ⟨true⟩, ⟨true⟩, ⟨true⟩ => mulSingle (zero_add 0) h
    | ⟨false⟩, ⟨false⟩, ⟨true⟩ => mulSingle (zero_add 1) h
    | ⟨false⟩, ⟨true⟩, ⟨true⟩ => mulSingle (add_zero 1) h
    | _, _, _ => 0
  id X := match X with
    | ⟨false⟩ => witnessOne
    | ⟨true⟩ => witnessOne
  d_comp {X Y Z _ _ _} _ _ _ := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> rcases Z with ⟨_ | _⟩ <;>
      simp [singleComplex, HomologicalComplex.single_obj_d, Units.smul_def, zsmul_zero]
  comp_assoc {W X Y Z _ _ _ _ _ _} hpq hqr h f g k := by
    rcases W with ⟨_ | _⟩ <;> rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
      rcases Z with ⟨_ | _⟩ <;> dsimp only <;>
      try exact mulSingle_assoc _ _ (by omega) hpq hqr h f g k
    all_goals simp
  id_comp {X Y _} g := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> dsimp only <;>
      try exact mulSingle_id_left g
    exact Subsingleton.elim _ _
  comp_id {X Y _} f := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> dsimp only <;>
      try exact mulSingle_id_right f
    exact Subsingleton.elim _ _

private noncomputable instance instDGCategoryWitnessPosDegDG :
    DGCategory ℤ WitnessPosDegDG := witnessPosDegDGData.toDGCategory

private noncomputable def witnessSharpPosDegLinear {X Y : WitnessPosDegDG} (n : ℤ) :
    DGHom ℤ n X Y →ₗ[ℤ] DGHom ℤ n (⟨X.val⟩ : WitnessDiscreteDG) ⟨Y.val⟩ :=
  match X, Y with
  | ⟨false⟩, ⟨false⟩ => LinearMap.id
  | ⟨true⟩, ⟨true⟩ => LinearMap.id
  | ⟨true⟩, ⟨false⟩ => LinearMap.id
  | ⟨false⟩, ⟨true⟩ => 0

private lemma witnessSharpPosDegLinear_d {X Y : WitnessPosDegDG} (n : ℤ) (f : DGHom ℤ n X Y) :
    witnessSharpPosDegLinear (n + 1) (dgDifferential ℤ n f) =
      dgDifferential ℤ n (witnessSharpPosDegLinear n f) := by
  rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> rfl

private lemma witnessSharpPosDegLinear_id (X : WitnessPosDegDG) :
    witnessSharpPosDegLinear 0 (dgId ℤ X) = dgId ℤ (⟨X.val⟩ : WitnessDiscreteDG) := by
  rcases X with ⟨_ | _⟩ <;>
    rw [witnessPosDegDGData.dgId_toDGCategory, witnessDiscreteDGData.dgId_toDGCategory] <;> rfl

private lemma witnessSharpPosDegLinear_comp {X Y Z : WitnessPosDegDG} {p q n : ℤ}
    (f : DGHom ℤ p X Y) (g : DGHom ℤ q Y Z) (h : p + q = n) :
    witnessSharpPosDegLinear n (dgComp ℤ f g h) =
      dgComp ℤ (witnessSharpPosDegLinear p f) (witnessSharpPosDegLinear q g) h := by
  rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> rcases Z with ⟨_ | _⟩ <;>
    rw [witnessPosDegDGData.dgComp_toDGCategory, witnessDiscreteDGData.dgComp_toDGCategory] <;>
    dsimp [witnessSharpPosDegLinear, witnessPosDegDGData, witnessDiscreteDGData] <;> rfl

private noncomputable def witnessSharpPosDegFunctor :
    EnrichedFunctor (CochainComplex (ModuleCat.{0} ℤ) ℤ) WitnessPosDegDG WitnessDiscreteDG :=
  EnrichedFunctor.ofDGMap (fun X ↦ ⟨X.val⟩) (fun {_ _} n ↦ witnessSharpPosDegLinear n)
    witnessSharpPosDegLinear_d witnessSharpPosDegLinear_id witnessSharpPosDegLinear_comp

private lemma witnessSharpPosDegFunctor_obj (X : WitnessPosDegDG) :
    witnessSharpPosDegFunctor.obj X = ⟨X.val⟩ := EnrichedFunctor.ofDGMap_obj _ _ _ _ _ X

private lemma witnessSharpPosDeg_dgMap_eq {X Y : WitnessPosDegDG} (n : ℤ) (x : DGHom ℤ n X Y)
    (y : DGHom ℤ n (witnessSharpPosDegFunctor.obj X) (witnessSharpPosDegFunctor.obj Y))
    (h : witnessSharpPosDegLinear n x = y) : witnessSharpPosDegFunctor.dgMap n x = y :=
  (EnrichedFunctor.dgMap_ofDGMap _ _ _ _ _ n x).trans h

private lemma witnessPos_closed_false (a : (singleComplex ℤ 0).X 0)
    (h : dgDifferential ℤ (X := (⟨false⟩ : WitnessDiscreteDG)) (Y := ⟨false⟩) 0 a = 0) :
    dgDifferential ℤ (X := (⟨false⟩ : WitnessPosDegDG)) (Y := ⟨false⟩) 0 a = 0 :=
  ((witnessPosDegDGData.dgDifferential_toDGCategory (X := ⟨false⟩) (Y := ⟨false⟩) 0 a).trans
    (witnessDiscreteDGData.dgDifferential_toDGCategory
      (X := ⟨false⟩) (Y := ⟨false⟩) 0 a).symm).trans h

private lemma witnessPos_closed_true (a : (singleComplex ℤ 0).X 0)
    (h : dgDifferential ℤ (X := (⟨true⟩ : WitnessDiscreteDG)) (Y := ⟨true⟩) 0 a = 0) :
    dgDifferential ℤ (X := (⟨true⟩ : WitnessPosDegDG)) (Y := ⟨true⟩) 0 a = 0 :=
  ((witnessPosDegDGData.dgDifferential_toDGCategory (X := ⟨true⟩) (Y := ⟨true⟩) 0 a).trans
    (witnessDiscreteDGData.dgDifferential_toDGCategory
      (X := ⟨true⟩) (Y := ⟨true⟩) 0 a).symm).trans h

private lemma witnessPos_d_eq_false (x : (singleComplex ℤ 0).X (-1)) (a c : (singleComplex ℤ 0).X 0)
    (h : dgDifferential ℤ (X := (⟨false⟩ : WitnessDiscreteDG)) (Y := ⟨false⟩) (-1) x =
      dgComp ℤ (X := (⟨false⟩ : WitnessDiscreteDG)) (Y := ⟨false⟩) (Z := ⟨false⟩)
        a c (zero_add 0) - dgId ℤ (⟨false⟩ : WitnessDiscreteDG)) :
    dgDifferential ℤ (X := (⟨false⟩ : WitnessPosDegDG)) (Y := ⟨false⟩) (-1) x =
      dgComp ℤ (X := (⟨false⟩ : WitnessPosDegDG)) (Y := ⟨false⟩) (Z := ⟨false⟩)
        a c (zero_add 0) - dgId ℤ (⟨false⟩ : WitnessPosDegDG) :=
  (witnessPosDegDGData.dgDifferential_toDGCategory (X := ⟨false⟩) (Y := ⟨false⟩) (-1) x).trans
    (((witnessDiscreteDGData.dgDifferential_toDGCategory (X := ⟨false⟩) (Y := ⟨false⟩)
      (-1) x).symm.trans (h.trans (congrArg₂ (· - ·) (witnessDiscreteDGData.dgComp_toDGCategory
      (X := ⟨false⟩) (Y := ⟨false⟩) (Z := ⟨false⟩) a c (zero_add 0))
      (witnessDiscreteDGData.dgId_toDGCategory (⟨false⟩ : WitnessDiscreteDG))))).trans
      (congrArg₂ (· - ·) (witnessPosDegDGData.dgComp_toDGCategory (X := ⟨false⟩) (Y := ⟨false⟩)
        (Z := ⟨false⟩) a c (zero_add 0)).symm
        (witnessPosDegDGData.dgId_toDGCategory (⟨false⟩ : WitnessPosDegDG)).symm))

private lemma witnessPos_d_eq_true (x : (singleComplex ℤ 0).X (-1)) (a c : (singleComplex ℤ 0).X 0)
    (h : dgDifferential ℤ (X := (⟨true⟩ : WitnessDiscreteDG)) (Y := ⟨true⟩) (-1) x =
      dgComp ℤ (X := (⟨true⟩ : WitnessDiscreteDG)) (Y := ⟨true⟩) (Z := ⟨true⟩)
        a c (zero_add 0) - dgId ℤ (⟨true⟩ : WitnessDiscreteDG)) :
    dgDifferential ℤ (X := (⟨true⟩ : WitnessPosDegDG)) (Y := ⟨true⟩) (-1) x =
      dgComp ℤ (X := (⟨true⟩ : WitnessPosDegDG)) (Y := ⟨true⟩) (Z := ⟨true⟩)
        a c (zero_add 0) - dgId ℤ (⟨true⟩ : WitnessPosDegDG) :=
  (witnessPosDegDGData.dgDifferential_toDGCategory (X := ⟨true⟩) (Y := ⟨true⟩) (-1) x).trans
    (((witnessDiscreteDGData.dgDifferential_toDGCategory (X := ⟨true⟩) (Y := ⟨true⟩)
      (-1) x).symm.trans (h.trans (congrArg₂ (· - ·) (witnessDiscreteDGData.dgComp_toDGCategory
      (X := ⟨true⟩) (Y := ⟨true⟩) (Z := ⟨true⟩) a c (zero_add 0))
      (witnessDiscreteDGData.dgId_toDGCategory (⟨true⟩ : WitnessDiscreteDG))))).trans
      (congrArg₂ (· - ·) (witnessPosDegDGData.dgComp_toDGCategory (X := ⟨true⟩) (Y := ⟨true⟩)
        (Z := ⟨true⟩) a c (zero_add 0)).symm
        (witnessPosDegDGData.dgId_toDGCategory (⟨true⟩ : WitnessPosDegDG)).symm))

private noncomputable def witnessLiftDiag (b : Bool)
    (e : DGHomotopyEquiv ℤ (⟨b⟩ : WitnessDiscreteDG) ⟨b⟩) :
    DGHomotopyEquiv ℤ (⟨b⟩ : WitnessPosDegDG) ⟨b⟩ :=
  match b, e with
  | false, e => ⟨e.hom, e.inv, e.homotopyLeft, e.homotopyRight,
      witnessPos_closed_false e.hom e.hom_closed, witnessPos_closed_false e.inv e.inv_closed,
      witnessPos_d_eq_false e.homotopyLeft e.hom e.inv e.d_homotopyLeft,
      witnessPos_d_eq_false e.homotopyRight e.inv e.hom e.d_homotopyRight⟩
  | true, e => ⟨e.hom, e.inv, e.homotopyLeft, e.homotopyRight,
      witnessPos_closed_true e.hom e.hom_closed, witnessPos_closed_true e.inv e.inv_closed,
      witnessPos_d_eq_true e.homotopyLeft e.hom e.inv e.d_homotopyLeft,
      witnessPos_d_eq_true e.homotopyRight e.inv e.hom e.d_homotopyRight⟩

private noncomputable def witnessCodiscreteEquiv (X Y : WitnessCodiscreteDG) (u : ℤˣ) :
    DGHomotopyEquiv ℤ X Y := by
  let f : DGHom ℤ 0 X Y := (u : ℤ) • witnessOne
  let g : DGHom ℤ 0 Y X := (u⁻¹ : ℤˣ).val • witnessOne
  have hsd : Subsingleton ((singleComplex ℤ 0).X (0 + 1)) :=
    subsingleton_singleComplex_of_ne (R := ℤ) (k := 0) (d := 0 + 1) (by decide)
  have hmul : ∀ (a b : ℤˣ), mulSingle (R := ℤ) (zero_add 0) (zero_add 0)
      ((a : ℤ) • witnessOne) ((b : ℤ) • witnessOne) = ((a * b : ℤˣ) : ℤ) • witnessOne :=
    fun a b ↦ by simp [mulSingle, witnessOne, ← mul_zsmul]
  have hfg : dgComp ℤ f g (zero_add 0) = dgId ℤ X := by
    rw [witnessCodiscreteDGData.dgComp_toDGCategory, witnessCodiscreteDGData.dgId_toDGCategory]
    exact (hmul u u⁻¹).trans (by simp [witnessCodiscreteDGData])
  have hgf : dgComp ℤ g f (zero_add 0) = dgId ℤ Y := by
    rw [witnessCodiscreteDGData.dgComp_toDGCategory, witnessCodiscreteDGData.dgId_toDGCategory]
    exact (hmul u⁻¹ u).trans (by simp [witnessCodiscreteDGData])
  exact ⟨f, g, 0, 0, @Subsingleton.elim _ hsd _ _, @Subsingleton.elim _ hsd _ _,
    by rw [map_zero, hfg, sub_self], by rw [map_zero, hgf, sub_self]⟩

private lemma witnessCodiscreteEquiv_hom (X Y : WitnessCodiscreteDG) (u : ℤˣ) :
    (witnessCodiscreteEquiv X Y u).hom = ((u : ℤ) • witnessOne : (singleComplex ℤ 0).X 0) := rfl

private lemma witnessLiftDiag_homOf (b : Bool) (U : WitnessDiscreteDG)
    (e : DGHomotopyEquiv ℤ U (witnessSharpPosDegFunctor.obj ⟨b⟩)) (hUY : U = ⟨b⟩) :
    ∃ (X : WitnessPosDegDG) (hX : witnessSharpPosDegFunctor.obj X = U)
      (e' : DGHomotopyEquiv ℤ X ⟨b⟩),
      DGHomotopyCategory.homOf ℤ (witnessSharpPosDegFunctor.dgMap 0 e'.hom)
        (witnessSharpPosDegFunctor.dgMap_mem_dgCycles e'.hom_mem_dgCycles) =
        eqToHom (congrArg (DGHomotopyCategory.of ℤ) hX) ≫
          DGHomotopyCategory.homOf ℤ e.hom e.hom_mem_dgCycles := by
  subst hUY
  let hobj : witnessSharpPosDegFunctor.obj ⟨b⟩ = ⟨b⟩ := rfl
  let e₀ : DGHomotopyEquiv ℤ (⟨b⟩ : WitnessDiscreteDG) ⟨b⟩ := e.cast rfl hobj
  refine ⟨⟨b⟩, hobj, witnessLiftDiag b e₀, ?_⟩
  have hdg := (witnessSharpPosDeg_dgMap_eq 0 (witnessLiftDiag b e₀).hom e₀.hom
    (by cases b <;> rfl)).trans (dgHomotopyEquiv_cast_hom_eq rfl hobj e)
  have hcongr : ∀ {A B : WitnessDiscreteDG} {x y : DGHom ℤ 0 A B} (hx) (hy), x = y →
      DGHomotopyCategory.homOf ℤ x hx = DGHomotopyCategory.homOf ℤ y hy := by
    rintro A B x y hx hy rfl; rfl
  have hcast := dgHomotopyCat_homOf_cast (rfl : (⟨b⟩ : WitnessDiscreteDG) = ⟨b⟩) hobj e.hom
    e.hom_mem_dgCycles
  have hlhs : eqToHom (congrArg (DGHomotopyCategory.of ℤ) (rfl : (⟨b⟩ : WitnessDiscreteDG) =
      ⟨b⟩).symm) ≫
      DGHomotopyCategory.homOf ℤ e.hom e.hom_mem_dgCycles ≫
      eqToHom (congrArg (DGHomotopyCategory.of ℤ) hobj) =
      DGHomotopyCategory.homOf ℤ e.hom e.hom_mem_dgCycles := by
    rw [eqToHom_refl, Category.id_comp]
    change DGHomotopyCategory.homOf ℤ e.hom e.hom_mem_dgCycles ≫ 𝟙 _ = _
    exact Category.comp_id _
  have hrhs : eqToHom (congrArg (DGHomotopyCategory.of ℤ) hobj) ≫
      DGHomotopyCategory.homOf ℤ e.hom e.hom_mem_dgCycles =
      DGHomotopyCategory.homOf ℤ e.hom e.hom_mem_dgCycles := by
    change 𝟙 _ ≫ _ = _; exact Category.id_comp _
  exact (hcongr _ _ hdg).trans (hcast.trans (hlhs.trans hrhs.symm))

private lemma isTabuadaFibration_witnessSharpPosDegFunctor :
    IsTabuadaFibration witnessSharpPosDegFunctor := by
  refine ⟨fun X Y n y ↦ ?_, fun Y U e ↦ ?_⟩
  · rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩
    · exact ⟨(y : (singleComplex ℤ 0).X n), witnessSharpPosDeg_dgMap_eq n _ y rfl⟩
    · exact ⟨0, witnessSharpPosDeg_dgMap_eq n 0 y
        (@Subsingleton.elim _ (inferInstanceAs (Subsingleton ((zeroComplex ℤ).X n))) _ _)⟩
    · exact ⟨(y : (zeroComplex ℤ).X n), witnessSharpPosDeg_dgMap_eq n _ y rfl⟩
    · exact ⟨(y : (singleComplex ℤ 0).X n), witnessSharpPosDeg_dgMap_eq n _ y rfl⟩
  · have hUY : U = ⟨Y.val⟩ := by
      by_contra hne
      have h0 : dgComp ℤ e.hom e.inv (zero_add 0) = 0 := by
        rw [witnessDiscreteDGData.dgComp_toDGCategory]
        rcases U with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
          [exact (hne rfl).elim; rfl; rfl; exact (hne rfl).elim]
      have hbd : dgDifferential ℤ (-1) e.homotopyLeft = 0 := by
        have hsub : Subsingleton (DGHom ℤ (-1) U U) := by
          rcases U with ⟨_ | _⟩ <;>
            exact subsingleton_singleComplex_of_ne (R := ℤ) (k := 0) (d := -1) (by decide)
        rw [@Subsingleton.elim _ hsub e.homotopyLeft 0, map_zero]
      have hid0 : dgId ℤ U = 0 := by
        have h := e.d_homotopyLeft; rw [hbd, h0, zero_sub] at h; exact neg_eq_zero.mp h.symm
      rw [witnessDiscreteDGData.dgId_toDGCategory] at hid0
      rcases U with ⟨_ | _⟩ <;> exact (one_ne_zero : (1 : ℤ) ≠ 0) (by
        dsimp [witnessDiscreteDGData] at hid0
        have h1 := congrArg (singleEquiv (R := ℤ) (k := 0) (d := 0) rfl)
          (show (witnessOne : (singleComplex ℤ 0).X 0) = 0 from hid0)
        rw [map_zero] at h1; simp [witnessOne] at h1)
    rcases Y with ⟨_ | _⟩
    · exact witnessLiftDiag_homOf false U e hUY
    · exact witnessLiftDiag_homOf true U e hUY

private lemma not_isQuasiEquivalence_witnessSharpPosDegFunctor :
    ¬ witnessSharpPosDegFunctor.IsQuasiEquivalence := by
  intro hq
  have hinj := ((ConcreteCategory.isIso_iff_bijective _).mp
    (hq.isQuasiFullyFaithful.isIso_homologyMap ⟨false⟩ ⟨true⟩ 1)).1
  let x : DGHom ℤ 1 (⟨false⟩ : WitnessPosDegDG) ⟨true⟩ :=
    (singleEquiv (R := ℤ) (k := 1) (d := 1) rfl).symm 1
  have hx : dgDifferential ℤ 1 x = 0 := @Subsingleton.elim _
    (subsingleton_singleComplex_of_ne (R := ℤ) (k := 1) (d := 1 + 1) (by decide)) _ _
  have hzero : (HomologicalComplex.homologyMap (witnessSharpPosDegFunctor.map ⟨false⟩ ⟨true⟩)
      1).hom (dgCohomologyClass ℤ 1 x ((mem_dgCyclesDeg ℤ).mpr hx)) = 0 := by
    rw [homologyMap_dgCohomologyClass, ← witnessSharpPosDegFunctor.dgMap_apply,
      witnessSharpPosDeg_dgMap_eq 1 x (0 : DGHom ℤ 1 _ _) rfl]
    exact dgCohomologyClass_zero ℤ 1 _ _
  obtain ⟨u, hu⟩ := (mem_dgBoundariesDeg ℤ).mp ((dgCohomologyClass_eq_zero_iff ℤ _).mp
    (hinj (hzero.trans (map_zero _).symm)))
  have hu0 : u = 0 := @Subsingleton.elim _
    (subsingleton_singleComplex_of_ne (R := ℤ) (k := 1) (d := 1 - 1) (by decide)) _ _
  rw [hu0, map_zero] at hu
  have h1 := congrArg (singleEquiv (R := ℤ) (k := 1) (d := 1) rfl) hu.symm
  change singleEquiv _ x = singleEquiv _ (0 : (singleComplex ℤ 1).X 1) at h1
  rw [show singleEquiv (R := ℤ) (k := 1) (d := 1) rfl x = 1 from
    LinearEquiv.apply_symm_apply _ 1, map_zero] at h1
  exact one_ne_zero h1

/-- Concrete non-degenerate witness for homotopy pullbacks, path objects, Tabuada fibrations, and
differential graded nerves:
1. Complementary single-object full subcategories of a codiscrete two-object differential graded
   category yield quasi-equivalent inclusions `F₁, F₂` whose strict pullback has an empty `dgNerve`,
   while their mapping-cocone homotopy pullback has a nontrivial `dgNerve` (with distinct
   `0`-simplices from `±1`) and maps by a quasi-equivalence (inducing a fully faithful and
   essentially surjective map of differential graded nerves) to `pathDG`.
2. There exists a surjective-on-objects Tabuada fibration between nontrivial two-object differential
   graded categories that is not a quasi-equivalence, yet its strict-to-homotopy pullback
   comparison functor is a quasi-equivalence. -/
theorem dgNerve_homotopyPullbackDG_witness :
    ∃ (C : Type) (_ : DGCategory ℤ C) (P₁ P₂ : C → Prop),
      let F₁ := DGFullSubcategory.inclusion (R := ℤ) (P := P₁)
      let F₂ := DGFullSubcategory.inclusion (R := ℤ) (P := P₂)
      let Φ := homotopyPullbackDGMap
        (F₁ := F₁) (F₂ := F₂)
        (F₁' := EnrichedFunctor.id _ C) (F₂' := EnrichedFunctor.id _ C)
        (G₁ := F₁) (G₂ := F₂) (H := EnrichedFunctor.id _ C) rfl rfl
      (∃ X, P₁ X) ∧ (∃ Y, P₂ Y) ∧ (∀ X, ¬ (P₁ X ∧ P₂ X)) ∧
      F₁.IsQuasiEquivalence ∧ F₂.IsQuasiEquivalence ∧
      IsEmpty ((dgNerve ℤ (EnrichedCat.PullbackVCatObj F₁ F₂)) _⦋0⦌) ∧
      Nontrivial ((dgNerve ℤ (HomotopyPullbackDGObj F₁ F₂)) _⦋0⦌) ∧
      Φ.IsQuasiEquivalence ∧
      SSet.IsFullyFaithful Φ.mapDGNerve ∧
      SSet.IsEssentiallySurjective Φ.mapDGNerve ∧
      ∃ (A B : Type) (_ : DGCategory ℤ A) (_ : DGCategory ℤ B)
        (G : EnrichedFunctor (CochainComplex (ModuleCat.{0} ℤ) ℤ) A B),
        Nontrivial A ∧ Nontrivial B ∧ Function.Surjective G.obj ∧
        IsTabuadaFibration G ∧ ¬ G.IsQuasiEquivalence ∧
        (strictToHomotopyPullbackDG (EnrichedFunctor.id _ B) G).IsQuasiEquivalence := by
  refine ⟨WitnessCodiscreteDG, instDGCategoryWitnessCodiscreteDG,
    (fun X ↦ X = ⟨false⟩), (fun X ↦ X = ⟨true⟩), ?_⟩
  dsimp only
  let F₁ := DGFullSubcategory.inclusion (R := ℤ) (P := fun X : WitnessCodiscreteDG ↦ X = ⟨false⟩)
  let F₂ := DGFullSubcategory.inclusion (R := ℤ) (P := fun X : WitnessCodiscreteDG ↦ X = ⟨true⟩)
  let Φ := homotopyPullbackDGMap (F₁ := F₁) (F₂ := F₂)
    (F₁' := EnrichedFunctor.id _ WitnessCodiscreteDG)
    (F₂' := EnrichedFunctor.id _ WitnessCodiscreteDG)
    (G₁ := F₁) (G₂ := F₂) (H := EnrichedFunctor.id _ WitnessCodiscreteDG) rfl rfl
  have hF₁ : F₁.IsQuasiEquivalence := DGFullSubcategory.isQuasiEquivalence_inclusion_iff.mpr
    fun Y ↦ ⟨⟨false⟩, rfl, ⟨(witnessCodiscreteEquiv ⟨false⟩ Y 1).toIso⟩⟩
  have hF₂ : F₂.IsQuasiEquivalence := DGFullSubcategory.isQuasiEquivalence_inclusion_iff.mpr
    fun Y ↦ ⟨⟨true⟩, rfl, ⟨(witnessCodiscreteEquiv ⟨true⟩ Y 1).toIso⟩⟩
  have hΦ : Φ.IsQuasiEquivalence := isQuasiEquivalence_homotopyPullbackDGMap
    (H := EnrichedFunctor.id _ WitnessCodiscreteDG) rfl rfl hF₁ hF₂ isQuasiEquivalence_id
  refine ⟨⟨⟨false⟩, rfl⟩, ⟨⟨true⟩, rfl⟩, fun X ⟨h₁, h₂⟩ ↦ Bool.false_ne_true (congrArg
    WitnessCodiscreteDG.val (h₁.symm.trans h₂)), hF₁, hF₂, ⟨fun s ↦ ?_⟩, ⟨?_⟩, hΦ,
    hΦ.isFullyFaithful_mapDGNerve, hΦ.isEssentiallySurjective_mapDGNerve,
    WitnessPosDegDG, WitnessDiscreteDG, instDGCategoryWitnessPosDegDG,
    instDGCategoryWitnessDiscreteDG, witnessSharpPosDegFunctor, inferInstance, inferInstance,
    fun b ↦ ⟨⟨b.val⟩, witnessSharpPosDegFunctor_obj ⟨b.val⟩⟩,
    isTabuadaFibration_witnessSharpPosDegFunctor,
    not_isQuasiEquivalence_witnessSharpPosDegFunctor, isQuasiEquivalence_strictToHomotopyPullbackDG
      (EnrichedFunctor.id _ WitnessDiscreteDG) witnessSharpPosDegFunctor
      isTabuadaFibration_witnessSharpPosDegFunctor⟩
  · let x := dgNerveEquiv ℤ (EnrichedCat.PullbackVCatObj F₁ F₂) s
    have heq : x.fst.obj = x.snd.obj :=
      (DGFullSubcategory.inclusion_obj (R := ℤ) x.fst).symm.trans
        (x.eq.trans (DGFullSubcategory.inclusion_obj (R := ℤ) x.snd))
    exact Bool.false_ne_true (congrArg WitnessCodiscreteDG.val
      (x.fst.property.symm.trans (heq.trans x.snd.property)))
  · let F₁obj0 : TauCeti.DGFullSubcategory (fun X : WitnessCodiscreteDG ↦ X = ⟨false⟩) :=
      ⟨⟨false⟩, rfl⟩
    let F₂obj0 : TauCeti.DGFullSubcategory (fun X : WitnessCodiscreteDG ↦ X = ⟨true⟩) :=
      ⟨⟨true⟩, rfl⟩
    let hfalse : F₁.obj F₁obj0 = ⟨false⟩ := DGFullSubcategory.inclusion_obj (R := ℤ) F₁obj0
    let htrue : F₂.obj F₂obj0 = ⟨true⟩ := DGFullSubcategory.inclusion_obj (R := ℤ) F₂obj0
    let p₁ : HomotopyPullbackDGObj F₁ F₂ := ⟨F₁obj0, F₂obj0,
      (witnessCodiscreteEquiv ⟨false⟩ ⟨true⟩ 1).cast hfalse.symm htrue.symm⟩
    let p₂ : HomotopyPullbackDGObj F₁ F₂ := ⟨F₁obj0, F₂obj0,
      (witnessCodiscreteEquiv ⟨false⟩ ⟨true⟩ (-1)).cast hfalse.symm htrue.symm⟩
    refine ⟨(dgNerveEquiv ℤ _).symm p₁, (dgNerveEquiv ℤ _).symm p₂, fun h ↦ ?_⟩
    have hp : p₁ = p₂ := (dgNerveEquiv ℤ _).symm.injective h
    have hhom : ((1 : ℤ) • witnessOne : (singleComplex ℤ 0).X 0) = (-1 : ℤ) • witnessOne := by
      have hpeq := congrArg (fun p : HomotopyPullbackDGObj F₁ F₂ ↦ p.equiv.hom) hp
      change ((witnessCodiscreteEquiv ⟨false⟩ ⟨true⟩ 1).cast hfalse.symm htrue.symm).hom =
        ((witnessCodiscreteEquiv ⟨false⟩ ⟨true⟩ (-1)).cast hfalse.symm htrue.symm).hom at hpeq
      rw [dgHomotopyEquiv_cast_hom_eq, dgHomotopyEquiv_cast_hom_eq] at hpeq
      have hinj := (dgHomCast hfalse.symm htrue.symm).injective hpeq
      change ((1 : ℤ) : ℤ) • witnessOne = ((-1 : ℤ) : ℤ) • witnessOne at hinj
      exact hinj
    have h1 := congrArg (singleEquiv (R := ℤ) (k := 0) (d := 0) rfl) hhom
    simp only [map_zsmul, show singleEquiv (R := ℤ) (k := 0) (d := 0) rfl witnessOne = 1 from
      LinearEquiv.apply_symm_apply _ 1, smul_eq_mul, mul_one] at h1
    omega

end ConcreteWitness

end CategoryTheory.EnrichedFunctor
