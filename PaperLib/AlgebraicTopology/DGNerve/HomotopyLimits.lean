module

public import TauCeti.CategoryTheory.DG.HomComplexData
public import TauCeti.CategoryTheory.DG.QuasiEquivalence
public import TauCeti.CategoryTheory.DG.HomotopyCategory
public import PaperLib.CategoryTheory.DG.Cohomology.Basic
public import PaperLib.CategoryTheory.DG.QuasiEquivalence
public import PaperLib.AlgebraicTopology.DGNerve.Limits
public import PaperLib.AlgebraicTopology.DGNerve.QuasiEquivalence
public import PaperLib.AlgebraicTopology.DGNerve.HomotopyPullback

/-!
# Quasi-Equivalence Invariance for Homotopy Pullbacks of DG Categories

Building on `HomotopyPullbackDGObj` and `pathDG` from
`PaperLib.AlgebraicTopology.DGNerve.HomotopyPullback`, this module establishes functoriality and
quasi-equivalence invariance of mapping-cocone homotopy pullbacks of differential graded categories
under standard Lean axioms.

## Main declarations
- `CategoryTheory.EnrichedFunctor.homotopyPullbackDGMap`,
  `CategoryTheory.EnrichedFunctor.homotopyPullbackDGMap_obj`,
  `CategoryTheory.EnrichedFunctor.homotopyPullbackDGMap_obj_fst`,
  `CategoryTheory.EnrichedFunctor.homotopyPullbackDGMap_obj_snd`,
  `CategoryTheory.EnrichedFunctor.isQuasiEquivalence_homotopyPullbackDGMap`.
-/

public section

open CategoryTheory Limits Opposite Simplicial TauCeti

universe v u u₁ u₂ u₃ u₁' u₂' u₃'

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

/-! ### 2. Functoriality and quasi-equivalence invariance of homotopy pullbacks -/

section HomotopyPullbackMap

variable {R : Type v} [CommRing R] {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
  {C₁' : Type u₁'} {C₂' : Type u₂'} {D' : Type u₃'}
  [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
  [DGCategory R C₁'] [DGCategory R C₂'] [DGCategory R D']
  {F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D}
  {F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D}
  {F₁' : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁' D'}
  {F₂' : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂' D'}
  {G₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ C₁'}
  {G₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ C₂'}
  {H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D D'}

section MapDef
variable
  (h₁ : F₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
    G₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₁')
  (h₂ : F₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
    G₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₂')

private noncomputable abbrev dc₁ (Z : C₁) : H.obj (F₁.obj Z) = F₁'.obj (G₁.obj Z) :=
  dgCompEq_obj h₁ Z

private noncomputable abbrev dc₂ (Z : C₂) : H.obj (F₂.obj Z) = F₂'.obj (G₂.obj Z) :=
  dgCompEq_obj h₂ Z

private noncomputable def homotopyPullbackDGMapEquiv (X : HomotopyPullbackDGObj F₁ F₂) :
    DGHomotopyEquiv R (F₁'.obj (G₁.obj X.fst)) (F₂'.obj (G₂.obj X.snd)) :=
  (X.equiv.map H).cast (dc₁ h₁ X.fst) (dc₂ h₂ X.snd)

private noncomputable abbrev mEq := homotopyPullbackDGMapEquiv h₁ h₂

private lemma homotopyPullbackDGMapEquiv_hom (X : HomotopyPullbackDGObj F₁ F₂) :
    (mEq h₁ h₂ X).hom = dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ X.snd) (H.dgMap 0 X.equiv.hom) :=
  (dgHomotopyEquiv_cast_hom_eq _ _ (X.equiv.map H)).trans (by rw [DGHomotopyEquiv.map_hom])

private lemma dgHomCast_dgComp_F₁ {X Y : HomotopyPullbackDGObj F₁ F₂} {k n : ℤ}
    (h : k + 0 = n) (a : DGHom R k X.fst Y.fst) :
    dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap n (dgComp R (F₁.dgMap k a) Y.equiv.hom h)) =
      dgComp R (F₁'.dgMap k (G₁.dgMap k a)) (mEq h₁ h₂ Y).hom h := by
  rw [H.dgMap_dgComp, dgHomCast_dgComp (dc₁ h₁ X.fst) (dc₁ h₁ Y.fst) (dc₂ h₂ Y.snd),
    dgHomCast_dgCompEq_dgMap h₁ k a, homotopyPullbackDGMapEquiv_hom]

private lemma dgHomCast_dgComp_F₂ {X Y : HomotopyPullbackDGObj F₁ F₂} {k n : ℤ}
    (h : 0 + k = n) (b : DGHom R k X.snd Y.snd) :
    dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap n (dgComp R X.equiv.hom (F₂.dgMap k b) h)) =
      dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap k (G₂.dgMap k b)) h := by
  rw [H.dgMap_dgComp, dgHomCast_dgComp (dc₁ h₁ X.fst) (dc₂ h₂ X.snd) (dc₂ h₂ Y.snd),
    dgHomCast_dgCompEq_dgMap h₂ k b, homotopyPullbackDGMapEquiv_hom]

private noncomputable abbrev homotopyPullbackDGMapObj
    (X : HomotopyPullbackDGObj F₁ F₂) : HomotopyPullbackDGObj F₁' F₂' :=
  ⟨G₁.obj X.fst, G₂.obj X.snd, mEq h₁ h₂ X⟩

private noncomputable abbrev mObj := homotopyPullbackDGMapObj h₁ h₂

private noncomputable def homotopyPullbackDGMapLinear {X Y : HomotopyPullbackDGObj F₁ F₂} (n : ℤ) :
    DGHom R n X Y →ₗ[R] DGHom R n (mObj h₁ h₂ X) (mObj h₁ h₂ Y) where
  toFun u := hpMk (G₁.dgMap n (hpFst u)) (G₂.dgMap n (hpSnd u))
    (dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1) (hpThd u)))
  map_add' u v := hp_ext (map_add _ (hpFst u) (hpFst v)) (map_add _ (hpSnd u) (hpSnd v))
    (by change dgHomCast _ _ (H.dgMap _ (hpThd u + hpThd v)) = _; rw [map_add, map_add]; rfl)
  map_smul' r u := hp_ext (map_smul _ r (hpFst u)) (map_smul _ r (hpSnd u))
    (by change dgHomCast _ _ (H.dgMap _ (r • hpThd u)) = _; rw [map_smul, map_smul]; rfl)

private noncomputable abbrev mLin {X Y : HomotopyPullbackDGObj F₁ F₂} (n : ℤ) :=
  homotopyPullbackDGMapLinear h₁ h₂ (X := X) (Y := Y) n

private lemma homotopyPullbackDGMapLinear_fst {X Y : HomotopyPullbackDGObj F₁ F₂} (n : ℤ)
    (u : DGHom R n X Y) : hpFst (mLin h₁ h₂ n u) = G₁.dgMap n (hpFst u) := rfl

private lemma homotopyPullbackDGMapLinear_snd {X Y : HomotopyPullbackDGObj F₁ F₂} (n : ℤ)
    (u : DGHom R n X Y) : hpSnd (mLin h₁ h₂ n u) = G₂.dgMap n (hpSnd u) := rfl

private lemma homotopyPullbackDGMapLinear_thd {X Y : HomotopyPullbackDGObj F₁ F₂} (n : ℤ)
    (u : DGHom R n X Y) :
    hpThd (mLin h₁ h₂ n u) = dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1) (hpThd u)) :=
  rfl

private lemma homotopyPullbackDGMapLinear_d {X Y : HomotopyPullbackDGObj F₁ F₂} (n : ℤ)
    (u : DGHom R n X Y) : mLin h₁ h₂ (n + 1) (dgDifferential R n u) =
      dgDifferential R n (mLin h₁ h₂ n u) := by
  refine hp_ext ?_ ?_ ?_
  · rw [homotopyPullbackDGMapLinear_fst, hp_d_fst, hp_d_fst, homotopyPullbackDGMapLinear_fst]
    exact G₁.dgMap_dgDifferential (hpFst u)
  · rw [homotopyPullbackDGMapLinear_snd, hp_d_snd, hp_d_snd, homotopyPullbackDGMapLinear_snd]
    exact G₂.dgMap_dgDifferential (hpSnd u)
  · rw [homotopyPullbackDGMapLinear_thd, hp_d_thd, hp_d_thd, homotopyPullbackDGMapLinear_fst,
      homotopyPullbackDGMapLinear_snd, homotopyPullbackDGMapLinear_thd]
    dsimp only [homotopyPullbackDGMapObj]
    rw [dgMap_sub, dgMap_sub, dgHomCast_sub, dgHomCast_sub, dgHomCast_dgComp_F₁ h₁ h₂ _ (hpFst u),
      dgHomCast_dgComp_F₂ h₁ h₂ _ (hpSnd u), H.dgMap_d (n - 1) (n + 1 - 1), dgHomCast_d]

private lemma homotopyPullbackDGMapLinear_id (X : HomotopyPullbackDGObj F₁ F₂) :
    mLin h₁ h₂ 0 (dgId R X) = dgId R (mObj h₁ h₂ X) :=
  hp_ext (by rw [homotopyPullbackDGMapLinear_fst, hp_id_fst, hp_id_fst]; exact G₁.dgMap_dgId X.fst)
    (by rw [homotopyPullbackDGMapLinear_snd, hp_id_snd, hp_id_snd]; exact G₂.dgMap_dgId X.snd)
    (by rw [homotopyPullbackDGMapLinear_thd, hp_id_thd, hp_id_thd, map_zero, map_zero])

private lemma homotopyPullbackDGMapLinear_comp {X Y Z : HomotopyPullbackDGObj F₁ F₂} {p q n : ℤ}
    (u : DGHom R p X Y) (v : DGHom R q Y Z) (h : p + q = n) :
    mLin h₁ h₂ n (dgComp R u v h) = dgComp R (mLin h₁ h₂ p u) (mLin h₁ h₂ q v) h := by
  refine hp_ext ?_ ?_ ?_
  · rw [homotopyPullbackDGMapLinear_fst, hp_comp_fst, hp_comp_fst,
      homotopyPullbackDGMapLinear_fst, homotopyPullbackDGMapLinear_fst]
    exact G₁.dgMap_dgComp (hpFst u) (hpFst v) h
  · rw [homotopyPullbackDGMapLinear_snd, hp_comp_snd, hp_comp_snd,
      homotopyPullbackDGMapLinear_snd, homotopyPullbackDGMapLinear_snd]
    exact G₂.dgMap_dgComp (hpSnd u) (hpSnd v) h
  · rw [homotopyPullbackDGMapLinear_thd, hp_comp_thd, hp_comp_thd,
      homotopyPullbackDGMapLinear_fst, homotopyPullbackDGMapLinear_thd,
      homotopyPullbackDGMapLinear_snd, homotopyPullbackDGMapLinear_thd]
    simp only [map_add, Units.smul_def, map_zsmul, H.dgMap_dgComp,
      dgHomCast_dgComp (dc₁ h₁ X.fst) (dc₁ h₁ Y.fst) (dc₂ h₂ Z.snd),
      dgHomCast_dgComp (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (dc₂ h₂ Z.snd),
      dgHomCast_dgCompEq_dgMap h₁ p (hpFst u), dgHomCast_dgCompEq_dgMap h₂ q (hpSnd v)]

section HomLemmas
variable {X Y : HomotopyPullbackDGObj F₁ F₂} {n : ℤ}
private lemma inj_lhs_step
    {u1 : DGHom R (n - 1) (G₁.obj X.fst) (G₁.obj Y.fst)}
    {u2 : DGHom R (n - 1) (G₂.obj X.snd) (G₂.obj Y.snd)}
    {u3 : DGHom R (n - 1 - 1) (F₁'.obj (G₁.obj X.fst)) (F₂'.obj (G₂.obj Y.snd))}
    {a : DGHom R (n - 1) X.fst Y.fst} {b : DGHom R (n - 1) X.snd Y.snd}
    {s₁ : DGHom R (n - 1 - 1) (G₁.obj X.fst) (G₁.obj Y.fst)}
    {s₂ : DGHom R (n - 1 - 1) (G₂.obj X.snd) (G₂.obj Y.snd)}
    (hsu1 : u1 - G₁.dgMap (n - 1) a = ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom s₁)
    (hsu2 : u2 - G₂.dgMap (n - 1) b = ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom s₂) :
    ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom
        (dgComp R (F₁'.dgMap (n - 1 - 1) s₁) (mEq h₁ h₂ Y).hom (by omega) -
          dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1 - 1) s₂) (by omega) - u3) =
      dgComp R (F₁'.dgMap (n - 1) u1 - F₁'.dgMap (n - 1) (G₁.dgMap (n - 1) a))
          (mEq h₁ h₂ Y).hom (by omega) - dgComp R (mEq h₁ h₂ X).hom
          (F₂'.dgMap (n - 1) u2 - F₂'.dgMap (n - 1) (G₂.dgMap (n - 1) b)) (by omega) -
        ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom u3 := by
  have h1 : ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom (F₁'.dgMap (n - 1 - 1) s₁) =
      F₁'.dgMap (n - 1) u1 - F₁'.dgMap (n - 1) (G₁.dgMap (n - 1) a) := by
    rw [← F₁'.dgMap_d, ← hsu1, dgMap_sub]
  have h2 : ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom (F₂'.dgMap (n - 1 - 1) s₂) =
      F₂'.dgMap (n - 1) u2 - F₂'.dgMap (n - 1) (G₂.dgMap (n - 1) b) := by
    rw [← F₂'.dgMap_d, ← hsu2, dgMap_sub]
  rw [map_sub, map_sub, d_dgComp_cycle_right (sub_add_cancel (n - 1) 1) (sub_add_cancel (n - 1) 1)
      _ (mEq h₁ h₂ Y).hom_closed _, d_dgComp_cycle_left (sub_add_cancel (n - 1) 1)
      (sub_add_cancel (n - 1) 1) (mEq h₁ h₂ X).hom_closed _ _, h1, h2]

private lemma inj_lhs {f3 : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)}
    {u1 : DGHom R (n - 1) (G₁.obj X.fst) (G₁.obj Y.fst)}
    {u2 : DGHom R (n - 1) (G₂.obj X.snd) (G₂.obj Y.snd)}
    {u3 : DGHom R (n - 1 - 1) (F₁'.obj (G₁.obj X.fst)) (F₂'.obj (G₂.obj Y.snd))}
    {a : DGHom R (n - 1) X.fst Y.fst} {b : DGHom R (n - 1) X.snd Y.snd}
    {s₁ : DGHom R (n - 1 - 1) (G₁.obj X.fst) (G₁.obj Y.fst)}
    {s₂ : DGHom R (n - 1 - 1) (G₂.obj X.snd) (G₂.obj Y.snd)}
    (hu3 : dgComp R (F₁'.dgMap (n - 1) u1) (mEq h₁ h₂ Y).hom (by omega) -
        dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1) u2) (by omega) -
        ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom u3 =
      dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1) f3))
    (hsu1 : u1 - G₁.dgMap (n - 1) a = ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom s₁)
    (hsu2 : u2 - G₂.dgMap (n - 1) b = ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom s₂) :
    ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom
        (dgComp R (F₁'.dgMap (n - 1 - 1) s₁) (mEq h₁ h₂ Y).hom (by omega) -
          dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1 - 1) s₂) (by omega) - u3) =
      dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1) f3) -
        (dgComp R (F₁'.dgMap (n - 1) (G₁.dgMap (n - 1) a)) (mEq h₁ h₂ Y).hom (by omega) -
         dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1) (G₂.dgMap (n - 1) b)) (by omega)) := by
  have hdu3 : ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom u3 =
      (dgComp R (F₁'.dgMap (n - 1) u1) (mEq h₁ h₂ Y).hom (by omega) -
        dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1) u2) (by omega)) -
        dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1) f3) := by rw [← hu3]; abel
  rw [inj_lhs_step h₁ h₂ hsu1 hsu2, sub_dgComp, dgComp_sub, hdu3]; abel

private lemma inj_rhs (f3 : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd))
    (a : DGHom R (n - 1) X.fst Y.fst) (b : DGHom R (n - 1) X.snd Y.snd) :
    dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1)
      (f3 - (dgComp R (F₁.dgMap (n - 1) a) Y.equiv.hom (by omega) -
        dgComp R X.equiv.hom (F₂.dgMap (n - 1) b) (by omega)))) =
      dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1) f3) -
        (dgComp R (F₁'.dgMap (n - 1) (G₁.dgMap (n - 1) a)) (mEq h₁ h₂ Y).hom (by omega) -
         dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1) (G₂.dgMap (n - 1) b)) (by omega)) := by
  rw [dgMap_sub, dgHomCast_sub, dgMap_sub, dgHomCast_sub,
    dgHomCast_dgComp_F₁ h₁ h₂ (by omega : (n - 1) + 0 = n - 1) a,
    dgHomCast_dgComp_F₂ h₁ h₂ (by omega : 0 + (n - 1) = n - 1) b]

private lemma homotopyPullbackDGMap_inj (hG₁ : G₁.IsQuasiFullyFaithful)
    (hG₂ : G₂.IsQuasiFullyFaithful) (hH : H.IsQuasiFullyFaithful)
    (f : DGHom R n X Y) (hf : dgDifferential R n f = 0)
    (hu_ex : ∃ u : DGHom R (n - 1) (mObj h₁ h₂ X) (mObj h₁ h₂ Y),
      ((dgHomComplex R _ _).d (n - 1) n).hom u = mLin h₁ h₂ n f) :
    ∃ v : DGHom R (n - 1) X Y, ((dgHomComplex R X Y).d (n - 1) n).hom v = f := by
  obtain ⟨u, hu⟩ := hu_ex
  have hf1 : dgDifferential R n (hpFst f) = 0 := (hp_d_fst n f).symm.trans (congrArg hpFst hf)
  have hf2 : dgDifferential R n (hpSnd f) = 0 := (hp_d_snd n f).symm.trans (congrArg hpSnd hf)
  have hf3 : ((dgHomComplex R _ _).d (n - 1) (n + 1 - 1)).hom (hpThd f) =
      dgComp R (F₁.dgMap n (hpFst f)) Y.equiv.hom (by omega) -
        dgComp R X.equiv.hom (F₂.dgMap n (hpSnd f)) (by omega) :=
    (sub_eq_zero.mp ((hp_d_thd n f).symm.trans (congrArg hpThd hf))).symm
  have hu1 : ((dgHomComplex R _ _).d (n - 1) n).hom (hpFst u) = G₁.dgMap n (hpFst f) := by
    rw [← homotopyPullbackDGMapLinear_fst h₁ h₂, ← hu, hp_d_sub_one_fst]
  have hu2 : ((dgHomComplex R _ _).d (n - 1) n).hom (hpSnd u) = G₂.dgMap n (hpSnd f) := by
    rw [← homotopyPullbackDGMapLinear_snd h₁ h₂, ← hu, hp_d_sub_one_snd]
  have hu3 : dgComp R (F₁'.dgMap (n - 1) (hpFst u)) (mEq h₁ h₂ Y).hom (by omega) -
      dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1) (hpSnd u)) (by omega) -
      ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom (hpThd u) =
      dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1) (hpThd f)) := by
    rw [← homotopyPullbackDGMapLinear_thd h₁ h₂, ← hu, hp_d_sub_one_thd]
  obtain ⟨a₀, ha₀⟩ := dgMap_boundary_of_isQuasiFullyFaithful hG₁ hf1 ⟨hpFst u, hu1⟩
  obtain ⟨b₀, hb₀⟩ := dgMap_boundary_of_isQuasiFullyFaithful hG₂ hf2 ⟨hpSnd u, hu2⟩
  have hda₀ : dgDifferential R (n - 1) (hpFst u - G₁.dgMap (n - 1) a₀) = 0 :=
    dgDifferential_eq_zero_of_d_sub_one_eq (by rw [map_sub, hu1, ← G₁.dgMap_d, ha₀, sub_self])
  have hdb₀ : dgDifferential R (n - 1) (hpSnd u - G₂.dgMap (n - 1) b₀) = 0 :=
    dgDifferential_eq_zero_of_d_sub_one_eq (by rw [map_sub, hu2, ← G₂.dgMap_d, hb₀, sub_self])
  obtain ⟨a₁, ha₁d, s₁, hs₁⟩ := exists_cycle_dgMap_sub_boundary_of_isQuasiFullyFaithful hG₁ hda₀
  obtain ⟨b₁, hb₁d, s₂, hs₂⟩ := exists_cycle_dgMap_sub_boundary_of_isQuasiFullyFaithful hG₂ hdb₀
  let a := a₀ + a₁; let b := b₀ + b₁
  have ha : ((dgHomComplex R X.fst Y.fst).d (n - 1) n).hom a = hpFst f := by
    rw [map_add, ha₀, d_eq_zero_of_dgDifferential_eq_zero ha₁d, add_zero]
  have hb : ((dgHomComplex R X.snd Y.snd).d (n - 1) n).hom b = hpSnd f := by
    rw [map_add, hb₀, d_eq_zero_of_dgDifferential_eq_zero hb₁d, add_zero]
  have hsu1 : hpFst u - G₁.dgMap (n - 1) a = ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom s₁ :=
    by rw [hs₁, map_add]; abel
  have hsu2 : hpSnd u - G₂.dgMap (n - 1) b = ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom s₂ :=
    by rw [hs₂, map_add]; abel
  let w : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd) := hpThd f -
    (dgComp R (F₁.dgMap (n - 1) a) Y.equiv.hom (by omega) -
      dgComp R X.equiv.hom (F₂.dgMap (n - 1) b) (by omega))
  have hwd : dgDifferential R (n - 1) w = 0 := by
    have hEq : n - 1 + 1 = n + 1 - 1 := by omega
    apply castDeg_injective hEq; rw [map_zero, ← dgHomComplex_d_eq_castDeg hEq]; dsimp only [w]
    rw [map_sub, map_sub, d_dgComp_cycle_right (sub_add_cancel n 1) hEq _ Y.equiv.hom_closed _,
      d_dgComp_cycle_left (sub_add_cancel n 1) hEq X.equiv.hom_closed _ _,
      ← F₁.dgMap_d, ← F₂.dgMap_d, ha, hb, hf3, sub_self]
  have hHw : ∃ t : DGHom R (n - 1 - 1) (H.obj (F₁.obj X.fst)) (H.obj (F₂.obj Y.snd)),
      ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom t = H.dgMap (n - 1) w := by
    refine ⟨dgHomCast (dc₁ h₁ X.fst).symm (dc₂ h₂ Y.snd).symm
      (dgComp R (F₁'.dgMap (n - 1 - 1) s₁) (mEq h₁ h₂ Y).hom (by omega) -
        dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1 - 1) s₂) (by omega) - hpThd u), ?_⟩
    apply (dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd)).injective
    rw [dgHomCast_d, dgHomCast_trans, dgHomCast_rfl]
    exact (inj_lhs h₁ h₂ hu3 hsu1 hsu2).trans (inj_rhs h₁ h₂ (hpThd f) a b).symm
  obtain ⟨c, hc⟩ := dgMap_boundary_of_isQuasiFullyFaithful hH hwd hHw
  refine ⟨hpMk a b (-c), hp_ext ?_ ?_ ?_⟩
  · rw [hp_d_sub_one_fst, hpMk_fst]; exact ha
  · rw [hp_d_sub_one_snd, hpMk_snd]; exact hb
  · rw [hp_d_sub_one_thd, hpMk_fst, hpMk_snd, hpMk_thd, map_neg, hc]; simp only [w]; abel

private lemma surj_thd_lhs
    {g1 : DGHom R n (G₁.obj X.fst) (G₁.obj Y.fst)} {g2 : DGHom R n (G₂.obj X.snd) (G₂.obj Y.snd)}
    {g3 : DGHom R (n - 1) (F₁'.obj (G₁.obj X.fst)) (F₂'.obj (G₂.obj Y.snd))}
    {α : DGHom R n X.fst Y.fst} {β : DGHom R n X.snd Y.snd}
    {u₁ : DGHom R (n - 1) (G₁.obj X.fst) (G₁.obj Y.fst)}
    {u₂ : DGHom R (n - 1) (G₂.obj X.snd) (G₂.obj Y.snd)}
    (hg3 : ((dgHomComplex R _ _).d (n - 1) n).hom g3 =
      dgComp R (F₁'.dgMap n g1) (mEq h₁ h₂ Y).hom (add_zero n) -
        dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap n g2) (zero_add n))
    (hu₁ : ((dgHomComplex R _ _).d (n - 1) n).hom u₁ = g1 - G₁.dgMap n α)
    (hu₂ : ((dgHomComplex R _ _).d (n - 1) n).hom u₂ = g2 - G₂.dgMap n β) :
    ((dgHomComplex R _ _).d (n - 1) n).hom (g3 - dgComp R (F₁'.dgMap (n - 1) u₁)
        (mEq h₁ h₂ Y).hom (by omega) +
        dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1) u₂) (by omega)) =
      dgComp R (F₁'.dgMap n (G₁.dgMap n α)) (mEq h₁ h₂ Y).hom (add_zero n) -
        dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap n (G₂.dgMap n β)) (zero_add n) := by
  have h1 : ((dgHomComplex R _ _).d (n - 1) n).hom (F₁'.dgMap (n - 1) u₁) =
      F₁'.dgMap n g1 - F₁'.dgMap n (G₁.dgMap n α) := by rw [← F₁'.dgMap_d, hu₁, dgMap_sub]
  have h2 : ((dgHomComplex R _ _).d (n - 1) n).hom (F₂'.dgMap (n - 1) u₂) =
      F₂'.dgMap n g2 - F₂'.dgMap n (G₂.dgMap n β) := by rw [← F₂'.dgMap_d, hu₂, dgMap_sub]
  rw [map_add, map_sub, hg3, d_dgComp_cycle_right (sub_add_cancel n 1) (sub_add_cancel n 1) _
      (mEq h₁ h₂ Y).hom_closed _, d_dgComp_cycle_left (sub_add_cancel n 1) (sub_add_cancel n 1)
      (mEq h₁ h₂ X).hom_closed _ _, h1, h2, sub_dgComp, dgComp_sub]; abel

private lemma surj_thd_rhs (α : DGHom R n X.fst Y.fst) (β : DGHom R n X.snd Y.snd) :
    dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap n (dgComp R (F₁.dgMap n α) Y.equiv.hom
        (add_zero n) - dgComp R X.equiv.hom (F₂.dgMap n β) (zero_add n))) =
      dgComp R (F₁'.dgMap n (G₁.dgMap n α)) (mEq h₁ h₂ Y).hom (add_zero n) -
        dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap n (G₂.dgMap n β)) (zero_add n) := by
  rw [dgMap_sub, dgHomCast_sub, dgHomCast_dgComp_F₁ h₁ h₂ (add_zero n) α,
    dgHomCast_dgComp_F₂ h₁ h₂ (zero_add n) β]

private lemma surj_zeta_closed
    {ξ' : DGHom R (n - 1) (F₁'.obj (G₁.obj X.fst)) (F₂'.obj (G₂.obj Y.snd))}
    {z : DGHom R n (F₁.obj X.fst) (F₂.obj Y.snd)}
    {η₀ : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)}
    (hdξ' : ((dgHomComplex R _ _).d (n - 1) n).hom ξ' =
      dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap n z))
    (hη₀ : ((dgHomComplex R _ _).d (n - 1) n).hom η₀ = z) :
    dgDifferential R (n - 1)
      (dgHomCast (dc₁ h₁ X.fst).symm (dc₂ h₂ Y.snd).symm ξ' - H.dgMap (n - 1) η₀) = 0 := by
  refine dgDifferential_eq_zero_of_d_sub_one_eq
    ((dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd)).injective ?_)
  have hη : dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd)
      (((dgHomComplex R _ _).d (n - 1) n).hom (H.dgMap (n - 1) η₀)) =
      dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap n (((dgHomComplex R _ _).d (n - 1) n).hom
        η₀)) := congrArg (dgHomCast _ _) (H.dgMap_d (n - 1) n η₀).symm
  rw [map_zero, map_sub, map_sub, dgHomCast_d, dgHomCast_trans, dgHomCast_rfl, hdξ', hη, hη₀,
    sub_self]

private lemma surj_thd_witness
    {g3 : DGHom R (n - 1) (F₁'.obj (G₁.obj X.fst)) (F₂'.obj (G₂.obj Y.snd))}
    {u₁ : DGHom R (n - 1) (G₁.obj X.fst) (G₁.obj Y.fst)}
    {u₂ : DGHom R (n - 1) (G₂.obj X.snd) (G₂.obj Y.snd)}
    {η₀ η₁ : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)}
    {v₀ : DGHom R (n - 1 - 1) (H.obj (F₁.obj X.fst)) (H.obj (F₂.obj Y.snd))}
    (hv₀ : ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom v₀ =
      (dgHomCast (dc₁ h₁ X.fst).symm (dc₂ h₂ Y.snd).symm (g3 - dgComp R (F₁'.dgMap (n - 1) u₁)
        (mEq h₁ h₂ Y).hom (by omega) + dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1) u₂)
        (by omega)) - H.dgMap (n - 1) η₀) - H.dgMap (n - 1) η₁) :
    dgComp R (F₁'.dgMap (n - 1) (-u₁)) (mEq h₁ h₂ Y).hom (by omega) -
      dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1) (-u₂)) (by omega) -
      ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom
        (dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) v₀) =
      dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1) (η₀ + η₁)) - g3 := by
  let A := dgComp R (F₁'.dgMap (n - 1) u₁) (mEq h₁ h₂ Y).hom (add_zero (n - 1))
  let B := dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1) u₂) (zero_add (n - 1))
  let C₀ := dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1) η₀)
  let C₁ := dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1) η₁)
  have hL : ((dgHomComplex R _ _).d (n - 1 - 1) (n - 1)).hom
      (dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) v₀) = (g3 - A + B) - C₀ - C₁ := by
    rw [← dgHomCast_d, hv₀, dgHomCast_sub, dgHomCast_sub, dgHomCast_trans, dgHomCast_rfl]
  have hR : dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap (n - 1) (η₀ + η₁)) = C₀ + C₁ := by
    rw [map_add (H.dgMap (n - 1)), dgHomCast_add]
  have hn₁ : dgComp R (F₁'.dgMap (n - 1) (-u₁)) (mEq h₁ h₂ Y).hom (add_zero (n - 1)) = -A := by
    rw [map_neg (F₁'.dgMap (n - 1)), neg_dgComp]
  have hn₂ : dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1) (-u₂)) (zero_add (n - 1)) = -B := by
    rw [map_neg (F₂'.dgMap (n - 1)), dgComp_neg]
  have lhs_eq := congrArg₂ (· - ·) (congrArg₂ (· - ·) hn₁ hn₂) hL
  have rhs_eq := congrArg (· - g3) hR
  exact lhs_eq.trans ((by abel : (-A - -B) - ((g3 - A + B) - C₀ - C₁) = (C₀ + C₁) - g3).trans
    rhs_eq.symm)

private lemma homotopyPullbackDGMap_surj (hG₁ : G₁.IsQuasiFullyFaithful)
    (hG₂ : G₂.IsQuasiFullyFaithful) (hH : H.IsQuasiFullyFaithful)
    (g : DGHom R n (mObj h₁ h₂ X) (mObj h₁ h₂ Y)) (hg : dgDifferential R n g = 0) :
    ∃ (f : DGHom R n X Y), dgDifferential R n f = 0 ∧
      ∃ u : DGHom R (n - 1) (mObj h₁ h₂ X) (mObj h₁ h₂ Y),
        ((dgHomComplex R _ _).d (n - 1) n).hom u = mLin h₁ h₂ n f - g := by
  have hg1 : dgDifferential R n (hpFst g) = 0 := (hp_d_fst n g).symm.trans (congrArg hpFst hg)
  have hg2 : dgDifferential R n (hpSnd g) = 0 := (hp_d_snd n g).symm.trans (congrArg hpSnd hg)
  have hg3 : ((dgHomComplex R (F₁'.obj (G₁.obj X.fst)) (F₂'.obj (G₂.obj Y.snd))).d (n - 1) n).hom
      (hpThd g) = dgComp R (F₁'.dgMap n (hpFst g)) (mEq h₁ h₂ Y).hom (add_zero n) -
      dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap n (hpSnd g)) (zero_add n) := by
    have h4 := congrArg (castDeg R (add_sub_cancel_right n 1))
      ((hp_d_thd n g).symm.trans (congrArg hpThd hg))
    rw [hp_zero_thd, map_zero, map_sub, map_sub, castDeg_dgComp, castDeg_dgComp, castDeg_d] at h4
    exact (sub_eq_zero.mp h4).symm
  obtain ⟨α, hαd, u₁, hu₁⟩ := exists_cycle_dgMap_sub_boundary_of_isQuasiFullyFaithful hG₁ hg1
  obtain ⟨β, hβd, u₂, hu₂⟩ := exists_cycle_dgMap_sub_boundary_of_isQuasiFullyFaithful hG₂ hg2
  let z : DGHom R n (F₁.obj X.fst) (F₂.obj Y.snd) :=
    dgComp R (F₁.dgMap n α) Y.equiv.hom (add_zero n) -
      dgComp R X.equiv.hom (F₂.dgMap n β) (zero_add n)
  have hzd : dgDifferential R n z = 0 := by
    simp only [z, map_sub, dgDifferential_dgComp, ← F₁.dgMap_dgDifferential,
      ← F₂.dgMap_dgDifferential, hαd, hβd, X.equiv.hom_closed, Y.equiv.hom_closed,
      map_zero, zero_dgComp, dgComp_zero, smul_zero, add_zero, sub_self]
  let ξ' : DGHom R (n - 1) (F₁'.obj (G₁.obj X.fst)) (F₂'.obj (G₂.obj Y.snd)) :=
    hpThd g - dgComp R (F₁'.dgMap (n - 1) u₁) (mEq h₁ h₂ Y).hom (by omega) +
      dgComp R (mEq h₁ h₂ X).hom (F₂'.dgMap (n - 1) u₂) (by omega)
  have hdξ' : ((dgHomComplex R _ _).d (n - 1) n).hom ξ' =
      dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) (H.dgMap n z) :=
    (surj_thd_lhs h₁ h₂ hg3 hu₁ hu₂).trans (surj_thd_rhs h₁ h₂ α β).symm
  have hHz_bd : ∃ t : DGHom R (n - 1) (H.obj (F₁.obj X.fst)) (H.obj (F₂.obj Y.snd)),
      ((dgHomComplex R _ _).d (n - 1) n).hom t = H.dgMap n z := by
    refine ⟨dgHomCast (dc₁ h₁ X.fst).symm (dc₂ h₂ Y.snd).symm ξ', ?_⟩
    apply (dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd)).injective
    rw [dgHomCast_d, dgHomCast_trans, dgHomCast_rfl, hdξ']
  obtain ⟨η₀, hη₀⟩ := dgMap_boundary_of_isQuasiFullyFaithful hH hzd hHz_bd
  obtain ⟨η₁, hη₁d, v₀, hv₀⟩ := exists_cycle_dgMap_sub_boundary_of_isQuasiFullyFaithful hH
    (surj_zeta_closed h₁ h₂ hdξ' hη₀)
  have hdη : ((dgHomComplex R _ _).d (n - 1) (n + 1 - 1)).hom (η₀ + η₁) =
      ((dgHomComplex R _ _).d (n - 1) (n + 1 - 1)).hom η₀ := by
    rw [map_add, d_eq_zero_of_dgDifferential_eq_zero hη₁d, add_zero]
  refine ⟨hpMk α β (η₀ + η₁), hp_ext ?_ ?_ ?_,
    hpMk (-u₁) (-u₂) (dgHomCast (dc₁ h₁ X.fst) (dc₂ h₂ Y.snd) v₀), hp_ext ?_ ?_ ?_⟩
  · rw [hp_d_fst, hpMk_fst, hp_zero_fst]; exact hαd
  · rw [hp_d_snd, hpMk_snd, hp_zero_snd]; exact hβd
  · rw [hp_d_thd, hpMk_fst, hpMk_snd, hpMk_thd, hp_zero_thd, hdη]
    apply castDeg_injective (add_sub_cancel_right n 1)
    rw [map_zero, map_sub, map_sub, castDeg_dgComp, castDeg_dgComp, castDeg_d, hη₀]
    simp only [z, sub_self]
  · rw [hp_d_sub_one_fst, hpMk_fst, hp_sub_fst, homotopyPullbackDGMapLinear_fst, hpMk_fst,
      map_neg, hu₁]; abel
  · rw [hp_d_sub_one_snd, hpMk_snd, hp_sub_snd, homotopyPullbackDGMapLinear_snd, hpMk_snd,
      map_neg, hu₂]; abel
  · rw [hp_d_sub_one_thd, hpMk_fst, hpMk_snd, hpMk_thd, hp_sub_thd,
      homotopyPullbackDGMapLinear_thd, hpMk_thd]; exact surj_thd_witness h₁ h₂ hv₀
end HomLemmas
end MapDef

/-- Differential graded functor induced between mapping-cocone homotopy pullbacks by a strict
morphism of cospans `(G₁, G₂, H)` satisfying `F₁ ≫ H = G₁ ≫ F₁'` and `F₂ ≫ H = G₂ ≫ F₂'`. -/
noncomputable def homotopyPullbackDGMap
    (h₁ : F₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₁')
    (h₂ : F₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₂') :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (HomotopyPullbackDGObj F₁ F₂) (HomotopyPullbackDGObj F₁' F₂') :=
  EnrichedFunctor.ofDGMap (homotopyPullbackDGMapObj h₁ h₂)
    (fun {_ _} n ↦ homotopyPullbackDGMapLinear h₁ h₂ n)
    (fun {_ _} n u ↦ homotopyPullbackDGMapLinear_d h₁ h₂ n u)
    (fun X ↦ homotopyPullbackDGMapLinear_id h₁ h₂ X)
    (fun {_ _ _ _ _ _} u v h ↦ homotopyPullbackDGMapLinear_comp h₁ h₂ u v h)

/-- Object action of `homotopyPullbackDGMap`. -/
@[simp, grind =] theorem homotopyPullbackDGMap_obj
    (h₁ : F₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₁')
    (h₂ : F₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₂')
    (X : HomotopyPullbackDGObj F₁ F₂) :
    (homotopyPullbackDGMap h₁ h₂).obj X = ⟨G₁.obj X.fst, G₂.obj X.snd, (X.equiv.map H).cast
      (congrArg (fun K ↦ K.obj X.fst) h₁) (congrArg (fun K ↦ K.obj X.snd) h₂)⟩ := by
  rw [homotopyPullbackDGMap, EnrichedFunctor.ofDGMap_obj]; rfl

/-- First component of `homotopyPullbackDGMap` on objects. -/
theorem homotopyPullbackDGMap_obj_fst
    (h₁ : F₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₁')
    (h₂ : F₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₂')
    (X : HomotopyPullbackDGObj F₁ F₂) :
    ((homotopyPullbackDGMap h₁ h₂).obj X).fst = G₁.obj X.fst := by rw [homotopyPullbackDGMap_obj]

/-- Second component of `homotopyPullbackDGMap` on objects. -/
theorem homotopyPullbackDGMap_obj_snd
    (h₁ : F₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₁')
    (h₂ : F₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₂')
    (X : HomotopyPullbackDGObj F₁ F₂) :
    ((homotopyPullbackDGMap h₁ h₂).obj X).snd = G₂.obj X.snd := by rw [homotopyPullbackDGMap_obj]

/-- Quasi-equivalence invariance of the mapping-cocone homotopy pullback: if `G₁`, `G₂`, and `H`
are quasi-equivalences in a strict morphism of cospans `(G₁, G₂, H)`, then the induced
differential graded functor `homotopyPullbackDGMap h₁ h₂` is a quasi-equivalence. -/
theorem isQuasiEquivalence_homotopyPullbackDGMap
    (h₁ : F₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₁')
    (h₂ : F₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₂')
    (hG₁ : G₁.IsQuasiEquivalence) (hG₂ : G₂.IsQuasiEquivalence) (hH : H.IsQuasiEquivalence) :
    (homotopyPullbackDGMap h₁ h₂).IsQuasiEquivalence := by
  rw [homotopyPullbackDGMap, isQuasiEquivalence_iff_forall]
  let Φ := homotopyPullbackDGMap h₁ h₂
  refine ⟨?_, ?_⟩
  · rw [isQuasiFullyFaithful_iff_isIso_homologyMap]
    exact fun X Y n ↦ isIso_homologyMap_ofDGMap_cycles (homotopyPullbackDGMapObj h₁ h₂)
      (fun {_ _} k ↦ homotopyPullbackDGMapLinear h₁ h₂ k)
      (fun {_ _} k u ↦ homotopyPullbackDGMapLinear_d h₁ h₂ k u)
      (fun Z ↦ homotopyPullbackDGMapLinear_id h₁ h₂ Z)
      (fun {_ _ _ _ _ _} u v h ↦ homotopyPullbackDGMapLinear_comp h₁ h₂ u v h) n
      (fun f hf hu ↦ homotopyPullbackDGMap_inj h₁ h₂
        hG₁.isQuasiFullyFaithful hG₂.isQuasiFullyFaithful hH.isQuasiFullyFaithful f hf hu)
      (fun g hg ↦ homotopyPullbackDGMap_surj h₁ h₂
        hG₁.isQuasiFullyFaithful hG₂.isQuasiFullyFaithful hH.isQuasiFullyFaithful g hg)
  · intro Y'
    obtain ⟨X₁, ⟨iso₁⟩⟩ := hG₁.essentiallySurjective Y'.fst
    obtain ⟨X₂, ⟨iso₂⟩⟩ := hG₂.essentiallySurjective Y'.snd
    obtain ⟨e₁, _⟩ := DGHomotopyEquiv.exists_of_iso iso₁
    obtain ⟨e₂, _⟩ := DGHomotopyEquiv.exists_of_iso iso₂
    let hX1 := dgCompEq_obj h₁ X₁; let hX2 := dgCompEq_obj h₂ X₂
    let isoD' : DGHomotopyCategory.of R (H.obj (F₁.obj X₁)) ≅
        DGHomotopyCategory.of R (H.obj (F₂.obj X₂)) :=
      eqToIso (congrArg (DGHomotopyCategory.of R) hX1) ≪≫ (e₁.map F₁').toIso ≪≫ Y'.equiv.toIso ≪≫
      (e₂.map F₂').toIso.symm ≪≫ eqToIso (congrArg (DGHomotopyCategory.of R) hX2.symm)
    let _ : H.mapDGHomotopyCategory.Full := hH.isQuasiFullyFaithful.full_mapDGHomotopyCategory
    have : H.mapDGHomotopyCategory.Faithful :=
      hH.isQuasiFullyFaithful.faithful_mapDGHomotopyCategory
    obtain ⟨e, he⟩ := DGHomotopyEquiv.exists_of_iso (H.mapDGHomotopyCategory.preimageIso isoD')
    let X : HomotopyPullbackDGObj F₁ F₂ := ⟨X₁, X₂, e⟩
    have hΦobj : Φ.obj X = homotopyPullbackDGMapObj h₁ h₂ X :=
      EnrichedFunctor.ofDGMap_obj _ _ _ _ _ X
    have hΦfst : (Φ.obj X).fst = G₁.obj X₁ := congrArg HomotopyPullbackDGObj.fst hΦobj
    have hΦsnd : (Φ.obj X).snd = G₂.obj X₂ := congrArg HomotopyPullbackDGObj.snd hΦobj
    let hX1' := hX1.trans (congrArg F₁'.obj hΦfst.symm)
    let hX2' := hX2.trans (congrArg F₂'.obj hΦsnd.symm)
    let e₁' := e₁.cast hΦfst.symm rfl; let e₂' := e₂.cast hΦsnd.symm rfl
    have hH_e : DGHomotopyCategory.homOf R (Φ.obj X).equiv.hom (Φ.obj X).equiv.hom_mem_dgCycles =
        ((e₁'.map F₁').toIso ≪≫ Y'.equiv.toIso ≪≫ (e₂'.map F₂').toIso.symm).hom := by
      have hmap : H.mapDGHomotopyCategory.map e.toIso.hom = isoD'.hom := by
        rw [he]; exact H.mapDGHomotopyCategory.map_preimage isoD'.hom
      rw [DGHomotopyEquiv.toIso_hom, H.mapDGHomotopyCategory_map_homOf] at hmap
      have heq_hom : ∀ {A B : HomotopyPullbackDGObj F₁' F₂'} (hab : A = B),
          A.equiv.hom = dgHomCast (congrArg (fun Z ↦ F₁'.obj Z.fst) hab.symm)
            (congrArg (fun Z ↦ F₂'.obj Z.snd) hab.symm) B.equiv.hom := by
        intro A B hab; subst hab; simp [dgHomCast_rfl]
      have hΦhom : (Φ.obj X).equiv.hom = dgHomCast hX1' hX2' (H.dgMap 0 e.hom) := by
        refine (heq_hom hΦobj).trans ?_; dsimp only [homotopyPullbackDGMapObj]
        rw [homotopyPullbackDGMapEquiv_hom, dgHomCast_trans]
      have h1' : DGHomotopyCategory.homOf R (Φ.obj X).equiv.hom (Φ.obj X).equiv.hom_mem_dgCycles =
          eqToHom (congrArg (DGHomotopyCategory.of R) hX1'.symm) ≫
            DGHomotopyCategory.homOf R (H.dgMap 0 e.hom) (H.dgMap_mem_dgCycles e.hom_mem_dgCycles) ≫
            eqToHom (congrArg (DGHomotopyCategory.of R) hX2') := by
        simpa [hΦhom] using dgHomotopyCat_homOf_cast hX1' hX2' (H.dgMap 0 e.hom)
          (H.dgMap_mem_dgCycles e.hom_mem_dgCycles)
      rw [h1', hmap]
      simp only [isoD', CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom,
        eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
      rw [← Category.assoc, ← (dgHomotopyEquiv_cast_map_toIso F₁' hΦfst.symm e₁).1]
      congr 2; rw [eqToHom_trans]; exact (dgHomotopyEquiv_cast_map_toIso F₂' hΦsnd.symm e₂).2.symm
    have hsq : DGHomotopyCategory.homOf R (F₁'.dgMap 0 e₁'.hom)
          (F₁'.dgMap_mem_dgCycles e₁'.hom_mem_dgCycles) ≫
        DGHomotopyCategory.homOf R Y'.equiv.hom Y'.equiv.hom_mem_dgCycles =
        DGHomotopyCategory.homOf R (Φ.obj X).equiv.hom (Φ.obj X).equiv.hom_mem_dgCycles ≫
        DGHomotopyCategory.homOf R (F₂'.dgMap 0 e₂'.hom)
          (F₂'.dgMap_mem_dgCycles e₂'.hom_mem_dgCycles) := by
      change (e₁'.map F₁').toIso.hom ≫ _ = _ ≫ (e₂'.map F₂').toIso.hom
      rw [hH_e, ← DGHomotopyEquiv.toIso_hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [DGHomotopyCategory.homOf_comp, DGHomotopyCategory.homOf_comp,
      DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries] at hsq
    obtain ⟨η₀, hη₀⟩ := hsq; rw [dgCompZero_def, dgCompZero_def] at hη₀
    let φ : DGHom R 0 (Φ.obj X) Y' := hpMk e₁'.hom e₂'.hom η₀
    have hφ : φ ∈ dgCycles R (Φ.obj X) Y' := by
      rw [mem_dgCycles]; refine hp_ext ?_ ?_ ?_
      · rw [hp_d_fst, hpMk_fst, hp_zero_fst]; exact e₁'.hom_closed
      · rw [hp_d_snd, hpMk_snd, hp_zero_snd]; exact e₂'.hom_closed
      · rw [hp_d_thd, hpMk_fst, hpMk_snd, hpMk_thd, hp_zero_thd]
        change _ - _ - dgDifferential R (-1) η₀ = 0; rw [hη₀, sub_self]
    have h1iso : IsIso (DGHomotopyCategory.homOf R (hpFst φ) e₁'.hom_mem_dgCycles) :=
      show IsIso (e₁'.toIso.hom) from inferInstance
    have h2iso : IsIso (DGHomotopyCategory.homOf R (hpSnd φ) e₂'.hom_mem_dgCycles) :=
      show IsIso (e₂'.toIso.hom) from inferInstance
    exact ⟨X, ⟨@asIso _ _ _ _ _
      (isIso_homOf_homotopyPullbackDG_of_isIso_fst_snd F₁' F₂' φ hφ h1iso h2iso)⟩⟩

end HomotopyPullbackMap


end CategoryTheory.EnrichedFunctor
