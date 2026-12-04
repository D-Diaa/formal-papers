module

public import PaperLib.NumberTheory.Selmer.HeightPairing
public import PaperLib.NumberTheory.Selmer.SingularQuotient
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Rubin-Style Height Formulae

This module develops Rubin-style sum and single-place height formulae via Bockstein-normalized
derivatives on top of `PaperLib.NumberTheory.Selmer.HeightPairing` and
`PaperLib.NumberTheory.Selmer.SingularQuotient`, together with concrete nontrivial examples over
`ℤ[X]`:

1. **Local singular compatibility and Rubin-style formulae (`LocalSingularAndRubin`)**:
   * `NumberTheory.poitouTateSelmerPairing_singularQuotientDelta`: compatibility of
     `poitouTateSelmerPairing ∘ singularQuotientDelta` with the sum of `localSingularPairing`.
   * `NumberTheory.exists_bocksteinNormalizedDeriv`, `NumberTheory.bocksteinDeriv`,
     `NumberTheory.bocksteinDeriv_spec`, `NumberTheory.bocksteinDeriv_eq_of_subsingleton_h0`:
     Bockstein-normalized derivative `D z̃` and uniqueness under `H^0(Ũ_p / t) = 0`.
   * `NumberTheory.rubinStyle_sum_formula`, `NumberTheory.rubinStyle_single_place_formula`:
     Rubin-style sum and single-place height formulae expressing `selmerHeightPairing` via
     `localSingularPairing`.
2. **Concrete examples (`Witnesses`)**:
   * `NumberTheory.exists_nontrivial_rubinStyle_single_place_poly_int`,
     `NumberTheory.exists_not_rubinStyle_single_place_poly_int`.
-/

open CategoryTheory CategoryTheory.Limits

namespace NumberTheory

section Helpers

universe u v

private lemma castX_d {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{v} R) ℤ) {a b c : ℤ}
    (h : a = b) (x : K.X a) : (K.d b c).hom ((K.XIsoOfEq h).hom.hom x) = (K.d a c).hom x := by
  subst h; rfl
private lemma d_castX {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{v} R) ℤ) {a b c : ℤ}
    (h : b = c) (x : K.X a) : (K.XIsoOfEq h).hom.hom ((K.d a b).hom x) = (K.d a c).hom x := by
  subst h; rfl
private lemma d_eq_castX_d {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{v} R) ℤ)
    {a b c : ℤ} (h : b = c) (x : K.X a) :
    (K.d a b).hom x = (K.XIsoOfEq h.symm).hom.hom ((K.d a c).hom x) := by subst h; rfl
private lemma castX_castX {R : Type u} [Ring R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
    {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) (x : K.X a) :
    (K.XIsoOfEq h₂).hom.hom ((K.XIsoOfEq h₁).hom.hom x) =
      (K.XIsoOfEq (h₁.trans h₂)).hom.hom x := by subst h₁ h₂; rfl
private lemma castX_self {R : Type u} [Ring R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
    {a : ℤ} (h : a = a) (x : K.X a) : (K.XIsoOfEq h).hom.hom x = x := rfl
private lemma hom_castX {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ L) {a b : ℤ} (h : a = b) (x : K.X a) :
    (φ.f b).hom ((K.XIsoOfEq h).hom.hom x) = (L.XIsoOfEq h).hom.hom ((φ.f a).hom x) := by
  subst h; rfl
private lemma map_u_smul {R : Type u} [Ring R] {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma cup_castX_left {R : Type u} [CommRing R] {A B C : CochainComplex (ModuleCat.{v} R) ℤ}
    (cup : ∀ p q : ℤ, A.X p →ₗ[R] B.X q →ₗ[R] C.X (p + q)) {p p' q : ℤ} (hp : p = p')
    (x : A.X p) (y : B.X q) :
    cup p' q ((A.XIsoOfEq hp).hom.hom x) y =
      (C.XIsoOfEq (by omega : p + q = p' + q)).hom.hom (cup p q x y) := by subst hp; rfl
private lemma cup_castX_right {R : Type u} [CommRing R] {A B C : CochainComplex (ModuleCat.{v} R) ℤ}
    (cup : ∀ p q : ℤ, A.X p →ₗ[R] B.X q →ₗ[R] C.X (p + q)) {p q q' : ℤ} (hq : q = q')
    (x : A.X p) (y : B.X q) :
    cup p q' x ((B.XIsoOfEq hq).hom.hom y) =
      (C.XIsoOfEq (by omega : p + q = p + q')).hom.hom (cup p q x y) := by subst hq; rfl
private lemma hCast_homologyπ_cyclesMk {R : Type u} [Ring R]
    {K : CochainComplex (ModuleCat.{v} R) ℤ} {a b : ℤ} (h : a = b) (x : K.X a)
    (hx : (K.d a (a + 1)).hom x = 0)
    (hx' : (K.d b (b + 1)).hom ((K.XIsoOfEq h).hom.hom x) = 0 := by subst h; exact hx) :
    (eqToHom (congrArg (fun k : ℤ ↦ K.homology k) h)).hom
        ((K.homologyπ a).hom (K.moduleCatCyclesMk x (a + 1) (by simp) hx)) =
      (K.homologyπ b).hom
        (K.moduleCatCyclesMk ((K.XIsoOfEq h).hom.hom x) (b + 1) (by simp) hx') := by subst h; rfl
private lemma cyclesMk_eq_of_eq {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{v} R) ℤ)
    {i j₁ j₂ : ℤ} (h₁ : (ComplexShape.up ℤ).next i = j₁)
    (h₂ : (ComplexShape.up ℤ).next i = j₂) (x : K.X i)
    (hx₁ : (K.d i j₁).hom x = 0) (hx₂ : (K.d i j₂).hom x = 0) :
    K.moduleCatCyclesMk x j₁ h₁ hx₁ = K.moduleCatCyclesMk x j₂ h₂ hx₂ := by subst h₁ h₂; rfl
private lemma hom_comm_apply {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ L) (i j : ℤ) (x : K.X i) :
    (L.d i j).hom ((φ.f i).hom x) = (φ.f j).hom ((K.d i j).hom x) :=
  HomologicalComplex.Hom.comm_apply φ i j x
private lemma quotMk_d {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℤ} {t : R}
    {i j : ℤ} (x : K.X i) :
    ((quotComplex K t).d i j).hom (quotMk x : (quotComplex K t).X i) = quotMk ((K.d i j).hom x) :=
  rfl
private lemma quotMk_add {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
    {t : R} {i : ℤ} (x y : K.X i) :
    (quotMk x : (quotComplex K t).X i) + quotMk y = quotMk (x + y) := rfl
private lemma quotMk_eq_zero_iff {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
    {t : R} {i : ℤ} (x : K.X i) :
    (quotMk x : (quotComplex K t).X i) = 0 ↔ ∃ y : K.X i, t • y = x :=
  Submodule.Quotient.mk_eq_zero _
private lemma quotMk_eq_iff {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
    {t : R} {i : ℤ} (x y : K.X i) :
    (quotMk x : (quotComplex K t).X i) = quotMk y ↔ ∃ w : K.X i, t • w = x - y :=
  Submodule.Quotient.eq _
private lemma quot_castX_mk {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (t : R) {a b : ℤ} (h : a = b) (x : K.X a) :
    ((quotComplex K t).XIsoOfEq h).hom.hom (quotMk x) = quotMk ((K.XIsoOfEq h).hom.hom x) := by
  subst h; rfl
private lemma quotMap_quotMk {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ L) (t : R) {i : ℤ} (x : K.X i) :
    ((quotComplexMap φ t).f i).hom (quotMk x) = quotMk ((φ.f i).hom x) := rfl
private lemma selmerFst_castX {R : Type u} [Ring R] {ι : Type}
    {Cglob : CochainComplex (ModuleCat.{v} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) {a b : ℤ} (h : a = b)
    (x : (selmerComplex res g).X a) :
    selmerFst (((selmerComplex res g).XIsoOfEq h).hom.hom x) =
      (Cglob.XIsoOfEq h).hom.hom (selmerFst x) := by subst h; rfl
private lemma selmerLam_castX {R : Type u} [Ring R] {ι : Type}
    {Cglob : CochainComplex (ModuleCat.{v} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) {a b : ℤ} (h : a = b)
    (x : (selmerComplex res g).X a) (v : ι) :
    selmerLam (((selmerComplex res g).XIsoOfEq h).hom.hom x) v =
      ((Cloc v).XIsoOfEq (by omega : a - 1 = b - 1)).hom.hom (selmerLam x v) := by subst h; rfl
private lemma selmerFst_add {R : Type u} [Ring R] {ι : Type}
    {Cglob : CochainComplex (ModuleCat.{v} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v} {i : ℤ}
    (x y : (selmerComplex res g).X i) : selmerFst (x + y) = selmerFst x + selmerFst y := rfl
private lemma selmerSnd_add {R : Type u} [Ring R] {ι : Type}
    {Cglob : CochainComplex (ModuleCat.{v} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v} {i : ℤ}
    (x y : (selmerComplex res g).X i) (v : ι) :
    selmerSnd (x + y) v = selmerSnd x v + selmerSnd y v := rfl
private lemma selmerLam_add {R : Type u} [Ring R] {ι : Type}
    {Cglob : CochainComplex (ModuleCat.{v} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v} {i : ℤ}
    (x y : (selmerComplex res g).X i) (v : ι) :
    selmerLam (x + y) v = selmerLam x v + selmerLam y v := rfl

end Helpers

end NumberTheory

public section

namespace NumberTheory

universe u v

section LocalSingularAndRubin

variable {R : Type u} [CommRing R] {ι : Type}
  {CglobDual Cglob Eglob : CochainComplex (ModuleCat.{v} R) ℤ}
  {UDual ClocDual U Cloc Eloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
  {D : Type v} [AddCommGroup D] [Module R D]

section BocksteinDerivAndFormula

private lemma bocksteinDeriv_lift_data {Cglob : CochainComplex (ModuleCat.{v} R) ℤ}
    {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) (t : R)
    (htG : ∀ k : ℤ, Function.Injective (fun x : Cglob.X k ↦ t • x))
    (z_f : selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) 1)
    (ztilde : (quotComplex Cglob (t ^ 2)).homology 1)
    (hz : (HomologicalComplex.homologyMap (quotSqToQuotProj Cglob t) 1).hom ztilde =
      (selmerToGlob (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t) 1).hom z_f)
    (z₀ : (selmerComplex res g).X 1) (a₀ : (selmerComplex res g).X 2)
    (hza : ((selmerComplex res g).d 1 2).hom z₀ = t • a₀)
    (hz₀ : quotSelmerFwd res g t 1 (quotMk z₀) =
      (selmerComplex (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t)).iCycles 1
        (Classical.choose ((selmerComplex (fun v ↦ quotComplexMap (res v) t)
          (fun v ↦ quotComplexMap (g v) t)).moduleCat_homologyπ_surjective 1 z_f)))
    (z₁ : Cglob.X 1)
    (hz₁_q : (quotMk z₁ : (quotComplex Cglob (t ^ 2)).X 1) =
      (quotComplex Cglob (t ^ 2)).iCycles 1
        (Classical.choose ((quotComplex Cglob (t ^ 2)).moduleCat_homologyπ_surjective 1 ztilde)))
    (hz₁_d : ((quotComplex Cglob (t ^ 2)).d 1 2).hom (quotMk z₁) = 0)
    (hcz_eq : (selmerComplex (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t)).homologyπ 1
        (Classical.choose ((selmerComplex (fun v ↦ quotComplexMap (res v) t)
          (fun v ↦ quotComplexMap (g v) t)).moduleCat_homologyπ_surjective 1 z_f)) = z_f)
    (hcz1_eq : (quotComplex Cglob (t ^ 2)).homologyπ 1
        (Classical.choose ((quotComplex Cglob (t ^ 2)).moduleCat_homologyπ_surjective 1 ztilde)) =
      ztilde) :
    ∃ (B : Cglob.X 0) (η : Cglob.X 1) (c₁ : Cglob.X 2),
      ((Cglob.d 1 2).hom z₁ = (t ^ 2) • c₁) ∧
      (z₁ = selmerFst z₀ + (Cglob.d 0 1).hom B + t • η) ∧
      (selmerFst a₀ + (Cglob.d 1 2).hom η = t • c₁) := by
  let Sq := selmerComplex (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t)
  let cz := Classical.choose (Sq.moduleCat_homologyπ_surjective 1 z_f)
  let cz1 := Classical.choose ((quotComplex Cglob (t ^ 2)).moduleCat_homologyπ_surjective 1 ztilde)
  obtain ⟨c₁, hc₁⟩ :=
    (mem_quotSubmodule_iff (t ^ 2) _).1 ((Submodule.Quotient.mk_eq_zero _).1 hz₁_d)
  have hfz : ((quotComplex Cglob t).d 1 2).hom (quotMk (selmerFst z₀)) = 0 := by
    have h := congrArg selmerFst hza; rw [selmerFst_d (by omega) z₀] at h
    rw [quotMk_d, h, quotMk_eq_zero_iff]; exact ⟨selmerFst a₀, rfl⟩
  have hz₁_qt : ((quotComplex Cglob t).d 1 2).hom (quotMk z₁) = 0 := by
    rw [quotMk_d, ← hc₁, sq, mul_smul, quotMk_eq_zero_iff]; exact ⟨t • c₁, rfl⟩
  have hdiff : ((quotComplex Cglob t).homologyπ 1).hom ((quotComplex Cglob t).moduleCatCyclesMk
      (quotMk (z₁ - selmerFst z₀)) 2 (by simp) (by
        change ((quotComplex Cglob t).d 1 2).hom (quotMk z₁ - quotMk (selmerFst z₀)) = 0
        rw [map_sub, hz₁_qt, hfz, sub_zero])) = 0 := by
    have hcz1_m : cz1 =
        (quotComplex Cglob (t ^ 2)).moduleCatCyclesMk (quotMk z₁) 2 (by simp) hz₁_d :=
      (quotComplex Cglob (t ^ 2)).moduleCat_iCycles_injective 1
        (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk, hz₁_q])
    have hz_fwd : (Sq.d 1 2).hom (quotSelmerFwd res g t 1 (quotMk z₀)) = 0 := by
      rw [hz₀, Sq.moduleCat_d_iCycles_apply]
    have hid : cz = Sq.moduleCatCyclesMk (quotSelmerFwd res g t 1 (quotMk z₀)) 2 (by simp)
        hz_fwd :=
      Sq.moduleCat_iCycles_injective 1 (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk, hz₀])
    have h1 := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (quotSqToQuotProj Cglob t)
      (quotMk z₁) 2 (by simp) hz₁_d
    have h2 : (selmerToGlob (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t) 1).hom ((Sq.homologyπ 1).hom cz) =
        ((quotComplex Cglob t).homologyπ 1).hom ((quotComplex Cglob t).moduleCatCyclesMk
          (quotMk (selmerFst z₀)) 2 (by simp) hfz) := by
      rw [hid]; exact selmerToGlob_homologyπ _ _ 1 _ hz_fwd hfz
    have hz' : (HomologicalComplex.homologyMap (quotSqToQuotProj Cglob t) 1).hom
        (((quotComplex Cglob (t ^ 2)).homologyπ 1).hom cz1) =
        (selmerToGlob (fun v ↦ quotComplexMap (res v) t)
          (fun v ↦ quotComplexMap (g v) t) 1).hom ((Sq.homologyπ 1).hom cz) := by
      rw [hcz1_eq, hcz_eq]; exact hz
    rw [hcz1_m, h1, h2, ← sub_eq_zero, ← map_sub] at hz'
    convert hz' using 2; apply (quotComplex Cglob t).moduleCat_iCycles_injective
    simp only [map_sub, HomologicalComplex.iCycles_moduleCatCyclesMk]; rfl
  rw [(quotComplex Cglob t).moduleCat_homologyπ_eq_zero_iff (m := 0) (by simp)] at hdiff
  obtain ⟨Bq, hBq⟩ := hdiff
  obtain ⟨B, rfl⟩ := Submodule.Quotient.mk_surjective _ Bq
  have hB_eq : quotMk ((Cglob.d 0 1).hom B) =
      (quotMk (z₁ - selmerFst z₀) : (quotComplex Cglob t).X 1) := by
    have hi := congrArg ((quotComplex Cglob t).iCycles 1).hom hBq
    change ((quotComplex Cglob t).iCycles 1).hom
        (((quotComplex Cglob t).toCycles 0 1).hom (quotMk B)) =
      ((quotComplex Cglob t).iCycles 1).hom
        ((quotComplex Cglob t).moduleCatCyclesMk (quotMk (z₁ - selmerFst z₀)) 2 (by simp) _) at hi
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk] at hi
    exact hi
  obtain ⟨η, hη⟩ := (quotMk_eq_iff (z₁ - selmerFst z₀) ((Cglob.d 0 1).hom B)).1 hB_eq.symm
  have hz₁_rel : z₁ = selmerFst z₀ + (Cglob.d 0 1).hom B + t • η := by
    rw [← sub_eq_zero]; calc _ = (z₁ - selmerFst z₀ - (Cglob.d 0 1).hom B) - t • η := by abel
      _ = 0 := sub_eq_zero.mpr hη.symm
  have haη : selmerFst a₀ + (Cglob.d 1 2).hom η = t • c₁ := htG 2 (by
    dsimp; rw [smul_add, ← mul_smul, ← sq, hc₁]
    have hza_f := congrArg selmerFst hza; rw [selmerFst_d (by omega) z₀] at hza_f
    have hta : selmerFst (t • a₀) = t • selmerFst a₀ := rfl; rw [hta] at hza_f
    rw [← hza_f, ← map_smul, ← map_add, ← add_zero ((Cglob.d 1 2).hom (selmerFst z₀ + t • η)),
      ← HomologicalComplex.d_comp_d_apply Cglob 0 1 2 B, ← map_add]
    congr 1; rw [hz₁_rel]; abel)
  exact ⟨B, η, c₁, hc₁.symm, hz₁_rel, haη⟩

private lemma bocksteinDeriv_cycle_and_sq {Cglob : CochainComplex (ModuleCat.{v} R) ℤ}
    {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) (t : R)
    (htL : ∀ v k, Function.Injective (fun x : (Cloc v).X k ↦ t • x))
    {z₀ : (selmerComplex res g).X 1} {a₀ : (selmerComplex res g).X 2}
    (hza : ((selmerComplex res g).d 1 2).hom z₀ = t • a₀)
    (ha₀ : ((selmerComplex res g).d 2 3).hom a₀ = 0)
    {z₁ : Cglob.X 1} {B : Cglob.X 0} {η : Cglob.X 1} {c₁ : Cglob.X 2}
    (hz₁_rel : z₁ = selmerFst z₀ + (Cglob.d 0 1).hom B + t • η)
    (haη : selmerFst a₀ + (Cglob.d 1 2).hom η = t • c₁) :
    let d₀ : ∀ v : ι, (singularQuotientComplex (g v)).X 1 := fun v ↦
      singMk (g v) (-(selmerSnd a₀ v))
        (((res v).f 1).hom η - ((Cloc v).XIsoOfEq (by omega : (2 : ℤ) - 1 = 1)).hom.hom
          (selmerLam a₀ v))
    let Kq := piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t))
    let dz_c : Kq.X 1 := fun v ↦
      singMk (quotComplexMap (g v) t) (quotMk (singFst (d₀ v))) (quotMk (singSnd (d₀ v)))
    (∀ v : ι, ((singularQuotientComplex (quotComplexMap (g v) t)).d 1 2).hom (dz_c v) = 0) ∧
    (∀ v : ι,
      ((piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) (t ^ 2)))).d 0 1).hom
        (fun v ↦ singMk _ (quotMk (selmerSnd z₀ v))
          (quotMk (((Cloc v).XIsoOfEq (by omega : (1 : ℤ) - 1 = 0)).hom.hom (selmerLam z₀ v) -
            ((res v).f 0).hom B))) v =
      ((singularQuotientToSq g t).f 1).hom dz_c v -
        ((globToSingularChain (fun v ↦ quotComplexMap (res v) (t ^ 2))
          (fun v ↦ quotComplexMap (g v) (t ^ 2))).f 1).hom (quotMk z₁) v) := by
  intro d₀ Kq dz_c
  have hlam_z₀ : ∀ v : ι, ((Cloc v).d 0 1).hom (selmerLam z₀ v) =
      ((g v).f 1).hom (selmerSnd z₀ v) - ((res v).f 1).hom (selmerFst z₀) -
        t • ((Cloc v).XIsoOfEq (by omega : (2 : ℤ) - 1 = 1)).hom.hom (selmerLam a₀ v) := fun v ↦ by
    have h := congrArg ((Cloc v).XIsoOfEq (by omega : (2 : ℤ) - 1 = 1)).hom.hom
      (congrFun (congrArg selmerLam hza) v)
    have hta : selmerLam (t • a₀) v = t • selmerLam a₀ v := rfl
    rw [selmerLam_d (by omega) z₀ v, hta, castX_castX, castX_self, map_smul] at h
    rw [← h]; abel
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · change ((singularQuotientComplex (quotComplexMap (g v) t)).d 1 (1 + 1)).hom _ = 0
    rw [singularQuotientComplex_d_eq_zero_iff]; refine ⟨?_, ?_⟩
    · change quotMk (((U v).d 2 3).hom (-(selmerSnd a₀ v))) = 0
      have hda := ((selmerComplex_d_eq_zero_iff res g 2 a₀).1 ha₀).2.1 v
      change ((U v).d 2 3).hom (selmerSnd a₀ v) = 0 at hda
      rw [map_neg, hda, neg_zero]; rfl
    · change quotMk (((Cloc v).d 1 2).hom (singSnd (d₀ v))) =
        quotMk (((g v).f 2).hom (-(selmerSnd a₀ v)))
      rw [eq_comm, quotMk_eq_iff]; refine ⟨-(((res v).f 2).hom c₁), ?_⟩
      have hlam_d := congrArg ((Cloc v).d 1 2).hom (hlam_z₀ v)
      have hdz₀ := congrArg selmerFst hza; rw [selmerFst_d (by omega) z₀] at hdz₀
      have hdsnd := congrFun (congrArg selmerSnd hza) v; rw [selmerSnd_d (by omega) z₀ v] at hdsnd
      have hta_f : selmerFst (t • a₀) = t • selmerFst a₀ := rfl
      have hta_s : selmerSnd (t • a₀) v = t • selmerSnd a₀ v := rfl
      rw [HomologicalComplex.d_comp_d_apply, map_sub, map_sub, hom_comm_apply, hom_comm_apply,
        hdz₀, hdsnd, hta_f, hta_s, map_smul, map_smul, map_smul] at hlam_d
      have h1 := congrArg (fun x ↦ t • ((res v).f 2).hom x) haη
      rw [map_add, smul_add, map_smul, ← hom_comm_apply] at h1
      have hd_cancel : ((Cloc v).d 1 2).hom (singSnd (d₀ v)) =
          t • ((res v).f 2).hom c₁ + ((g v).f 2).hom (-(selmerSnd a₀ v)) := htL v 2 (by
        dsimp [d₀]
        rw [map_sub, smul_sub, smul_add, map_neg, smul_neg]
        have hlam_d' : t • ((Cloc v).d 1 2).hom (selmerLam a₀ v) =
            t • ((g v).f 2).hom (selmerSnd a₀ v) - t • ((res v).f 2).hom (selmerFst a₀) := by
          rw [castX_self] at hlam_d; exact (sub_eq_zero.mp hlam_d.symm).symm
        rw [hlam_d']
        have ht1 : t • ((Cloc v).d 1 2).hom (((res v).f 1).hom η) =
            t • (t • ((res v).f 2).hom c₁) - ((res v).f 2).hom (t • selmerFst a₀) := by
          rw [← h1, map_smul]; abel
        rw [ht1, map_smul]; abel)
      rw [hd_cancel, map_neg, smul_neg]; abel
  · have hdz_v : (dz_c : ∀ v : ι, _) v =
        singMk (quotComplexMap (g v) t) (quotMk (singFst (d₀ v))) (quotMk (singSnd (d₀ v))) := rfl
    let b0 : (piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) (t ^ 2)))).X 0 :=
      fun v ↦ singMk _ (quotMk (selmerSnd z₀ v))
        (quotMk (((Cloc v).XIsoOfEq (by omega : (1 : ℤ) - 1 = 0)).hom.hom (selmerLam z₀ v) -
          ((res v).f 0).hom B))
    change ((piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) (t ^ 2)))).d 0
        (0 + 1)).hom b0 v = _
    rw [piComplex_d_apply, singularQuotientToSq_f_apply, globToSingularChain_f_apply, hdz_v,
      singFst_singMk, singSnd_singMk, quotToQuotSqIn_f_apply, quotToQuotSqIn_f_apply,
      quotMap_quotMk]
    refine singularQuotient_X_ext ?_ ?_
    · change singFst
          (((singularQuotientComplex (quotComplexMap (g v) (t ^ 2))).d 0 (0 + 1)).hom (b0 v)) =
          quotMk (t • singFst (d₀ v)) - 0
      rw [singularQuotientComplex_d_apply, singFst_singMk]
      have hdsnd := congrFun (congrArg selmerSnd hza) v; rw [selmerSnd_d (by omega) z₀ v] at hdsnd
      have hta_s : selmerSnd (t • a₀) v = t • selmerSnd a₀ v := rfl
      rw [hta_s] at hdsnd; change quotMk (-(((U v).d 1 2).hom (selmerSnd z₀ v))) = quotMk _ - 0
      rw [hdsnd, sub_zero]; congr 1; dsimp [d₀]; rw [smul_neg]
    · change singSnd
          (((singularQuotientComplex (quotComplexMap (g v) (t ^ 2))).d 0 (0 + 1)).hom (b0 v)) =
          quotMk (t • singSnd (d₀ v)) - quotMk (((res v).f 1).hom z₁)
      rw [singularQuotientComplex_d_apply, singFst_singMk, singSnd_singMk]
      have hcast_lam : ((Cloc v).d 0 1).hom (((Cloc v).XIsoOfEq
          (by omega : (1 : ℤ) - 1 = 0)).hom.hom (selmerLam z₀ v)) =
          ((Cloc v).d 0 1).hom (selmerLam z₀ v) := by
        rw [castX_self]
      change -(quotMk (((g v).f 1).hom (selmerSnd z₀ v))) +
          quotMk (((Cloc v).d 0 1).hom (_ - ((res v).f 0).hom B)) = quotMk _ - quotMk _
      rw [map_sub, hom_comm_apply, hcast_lam, hz₁_rel, map_add, map_add, map_smul, hlam_z₀ v]
      change quotMk (-_ + _) = quotMk (_ - _)
      congr 1; dsimp [d₀]; rw [smul_sub]; abel

/-- Existence of a Bockstein-normalized derivative `D z̃ ∈ H¹(∏ v, Ũ_v(g mod t))` for any Selmer
class `z_f` whose global projection lifts to `H¹(Cglob / t²)`. -/
theorem exists_bocksteinNormalizedDeriv (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (t : R)
    (htG : ∀ k : ℤ, Function.Injective (fun x : Cglob.X k ↦ t • x))
    (htU : ∀ v k, Function.Injective (fun x : (U v).X k ↦ t • x))
    (htL : ∀ v k, Function.Injective (fun x : (Cloc v).X k ↦ t • x))
    (z_f : selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) 1)
    (ztilde : (quotComplex Cglob (t ^ 2)).homology 1)
    (hz : (HomologicalComplex.homologyMap (quotSqToQuotProj Cglob t) 1).hom ztilde =
      (selmerToGlob (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t) 1).hom z_f) :
    ∃ Dz : (piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t))).homology 1,
      (HomologicalComplex.homologyMap (singularQuotientToSq g t) 1).hom Dz =
        (globToSingular (fun v ↦ quotComplexMap (res v) (t ^ 2))
          (fun v ↦ quotComplexMap (g v) (t ^ 2)) 1).hom ztilde ∧
      (selmerBockstein res g t htG htU htL 1).hom z_f =
        -((singularQuotientDelta (fun v ↦ quotComplexMap (res v) t)
          (fun v ↦ quotComplexMap (g v) t) 1).hom Dz) := by
  let Sq := selmerComplex (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t)
  let cz := Classical.choose (Sq.moduleCat_homologyπ_surjective 1 z_f)
  have hcz_eq : (Sq.homologyπ 1).hom cz = z_f :=
    Classical.choose_spec (Sq.moduleCat_homologyπ_surjective 1 z_f)
  obtain ⟨z₀, a₀_raw, hza_raw, ha₀_raw, hz₀⟩ := quotSelmer_lift_cycle t res g htG htU htL 1 cz
  let a₀ : (selmerComplex res g).X 2 := a₀_raw
  have hza : ((selmerComplex res g).d 1 2).hom z₀ = t • a₀ := hza_raw
  have ha₀ : ((selmerComplex res g).d 2 3).hom a₀ = 0 := ha₀_raw
  let cz1 := Classical.choose ((quotComplex Cglob (t ^ 2)).moduleCat_homologyπ_surjective 1 ztilde)
  have hcz1_eq : ((quotComplex Cglob (t ^ 2)).homologyπ 1).hom cz1 = ztilde :=
    Classical.choose_spec ((quotComplex Cglob (t ^ 2)).moduleCat_homologyπ_surjective 1 ztilde)
  obtain ⟨z₁, hz₁_eq⟩ := Submodule.Quotient.mk_surjective _
    ((quotComplex Cglob (t ^ 2)).iCycles 1 cz1)
  have hz₁_q : (quotMk z₁ : (quotComplex Cglob (t ^ 2)).X 1) =
      (quotComplex Cglob (t ^ 2)).iCycles 1 cz1 := hz₁_eq
  have hz₁_d : ((quotComplex Cglob (t ^ 2)).d 1 2).hom (quotMk z₁) = 0 := by
    rw [hz₁_q]; exact (quotComplex Cglob (t ^ 2)).moduleCat_d_iCycles_apply 1 2 cz1
  obtain ⟨B, η, c₁, _, hz₁_rel, haη⟩ :=
    bocksteinDeriv_lift_data res g t htG z_f ztilde hz z₀ a₀ hza hz₀ z₁ hz₁_q hz₁_d hcz_eq hcz1_eq
  let d₀ : ∀ v : ι, (singularQuotientComplex (g v)).X 1 := fun v ↦
    singMk (g v) (-(selmerSnd a₀ v))
      (((res v).f 1).hom η - ((Cloc v).XIsoOfEq (by omega : (2 : ℤ) - 1 = 1)).hom.hom
        (selmerLam a₀ v))
  let Kq := piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t))
  let dz_c : Kq.X 1 :=
    fun v ↦ singMk (quotComplexMap (g v) t) (quotMk (singFst (d₀ v))) (quotMk (singSnd (d₀ v)))
  obtain ⟨hd₀_cyc, hsq_v⟩ :=
    bocksteinDeriv_cycle_and_sq res g t htL hza ha₀ hz₁_rel haη
  have hdz_c : (Kq.d 1 2).hom dz_c = 0 := funext hd₀_cyc
  let Dz := (Kq.homologyπ 1).hom (Kq.moduleCatCyclesMk dz_c (1 + 1) (by simp) hdz_c)
  refine ⟨Dz, ?_, ?_⟩
  · have hcz1 : cz1 = (quotComplex Cglob (t ^ 2)).moduleCatCyclesMk (quotMk z₁) (1 + 1) (by simp)
        (by simpa using hz₁_d) :=
      (quotComplex Cglob (t ^ 2)).moduleCat_iCycles_injective 1
        (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk, hz₁_q])
    rw [← hcz1_eq, hcz1]; dsimp only [Dz, Kq]
    rw [globToSingular_homologyπ _ _ 1 (quotMk z₁) (by simpa using hz₁_d)
        (by rw [HomologicalComplex.Hom.comm_apply, show (1 : ℤ) + 1 = 2 from rfl, hz₁_d,
          map_zero]),
      HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk, ← sub_eq_zero, ← map_sub]
    let Ksq := piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) (t ^ 2)))
    rw [Ksq.moduleCat_homologyπ_eq_zero_iff (m := 0) (by simp)]
    let b0 : Ksq.X 0 := fun v ↦ singMk _ (quotMk (selmerSnd z₀ v))
      (quotMk (((Cloc v).XIsoOfEq (by omega : (1 : ℤ) - 1 = 0)).hom.hom (selmerLam z₀ v) -
        ((res v).f 0).hom B))
    refine ⟨b0, Ksq.moduleCat_iCycles_injective 1 ?_⟩
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, map_sub,
      HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact funext hsq_v
  · have hcz_m : cz = Sq.moduleCatCyclesMk (quotSelmerFwd res g t 1 (quotMk z₀)) (1 + 1) (by simp)
        (by rw [hz₀, Sq.moduleCat_d_iCycles_apply]) :=
      Sq.moduleCat_iCycles_injective 1 (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk, hz₀])
    have haq_sel : (Sq.d 2 3).hom (quotSelmerFwd res g t 2 (quotMk a₀)) = 0 := by
      have hq : ((quotComplex (selmerComplex res g) t).d 2 3).hom (quotMk a₀) = 0 := by
        rw [quotMk_d, ha₀]; rfl
      change (Sq.d 2 3).hom (((quotSelmerComplexIso res g t).hom.f 2).hom (quotMk a₀)) = 0
      rw [HomologicalComplex.Hom.comm_apply, hq, map_zero]
    have hs_sel : ((selmerComplex (fun v ↦ quotComplexMap (res v) t)
          (fun v ↦ quotComplexMap (g v) t)).d (1 + 1) (1 + 1 + 1)).hom
        (selmerMk _ _ 0 (fun v ↦ singFst (dz_c v))
          (fun v ↦ ((quotComplex (Cloc v) t).XIsoOfEq (by omega : (1 : ℤ) = 1 + 1 - 1)).hom.hom
            (singSnd (dz_c v)))) = 0 := by
      dsimp only [dz_c]; simp only [singFst_singMk, singSnd_singMk]
      rw [selmerComplex_d_eq_zero_iff]; refine ⟨map_zero _, fun v ↦ ?_, fun v ↦ ?_⟩
      · exact ((singularQuotientComplex_d_eq_zero_iff _ 1 _).1 (hd₀_cyc v)).1
      · have h2 := ((singularQuotientComplex_d_eq_zero_iff _ 1 _).1 (hd₀_cyc v)).2
        rw [singSnd_singMk, singFst_singMk] at h2
        change ((quotComplex (Cloc v) t).d 1 2).hom (quotMk (singSnd (d₀ v))) =
          ((quotComplexMap (g v) t).f 2).hom (quotMk (singFst (d₀ v))) at h2
        rw [selmerFst_selmerMk, selmerSnd_selmerMk, selmerLam_selmerMk, map_zero, castX_d]
        change 0 = ((quotComplexMap (g v) t).f 2).hom (quotMk (singFst (d₀ v))) -
          ((quotComplex (Cloc v) t).d 1 2).hom (quotMk (singSnd (d₀ v)))
        rw [h2, sub_self]
    rw [← hcz_eq, hcz_m]
    have hsb := selmerBockstein_homologyπ res g t htG htU htL 1 z₀ a₀ hza
      (by rw [hz₀, Sq.moduleCat_d_iCycles_apply]) ha₀ haq_sel
    dsimp only [Sq] at hsb ⊢
    rw [hsb,
      singularQuotientDelta_homologyπ _ _ 1 dz_c hdz_c hs_sel,
      ← add_eq_zero_iff_eq_neg, ← map_add, Sq.moduleCat_homologyπ_eq_zero_iff (m := 1) (by simp)]
    refine ⟨quotSelmerFwd res g t 1 (quotMk (selmerMk res g (-η) 0 0)),
      Sq.moduleCat_iCycles_injective (1 + 1) ?_⟩
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, map_add,
      HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
    refine selmerComplex_X_ext ?_ ?_ ?_
    · rw [selmerFst_d (by simp), selmerFst_quotSelmerFwd_quotMk, selmerFst_selmerMk,
        selmerFst_add, selmerFst_quotSelmerFwd_quotMk, selmerFst_selmerMk, add_zero, quotMk_d,
        map_neg, quotMk_eq_iff]
      exact ⟨-c₁, by rw [smul_neg, ← haη]; abel⟩
    · funext v; rw [selmerSnd_d (by simp), selmerSnd_quotSelmerFwd_quotMk, selmerSnd_selmerMk,
        selmerSnd_add, selmerSnd_quotSelmerFwd_quotMk, selmerSnd_selmerMk, quotMk_d,
        Pi.zero_apply, map_zero]
      dsimp only [dz_c, d₀]; rw [singFst_singMk]
      change (0 : (quotComplex (U v) t).X 2) = quotMk (selmerSnd a₀ v) + quotMk (-(selmerSnd a₀ v))
      rw [quotMk_add, add_neg_cancel]; rfl
    · funext v; rw [selmerLam_d (by simp), selmerLam_quotSelmerFwd_quotMk,
        selmerSnd_quotSelmerFwd_quotMk, selmerFst_quotSelmerFwd_quotMk,
        selmerSnd_selmerMk, selmerFst_selmerMk, selmerLam_selmerMk, quotMap_quotMk,
        quotMap_quotMk, quotMk_d, selmerLam_add, selmerLam_quotSelmerFwd_quotMk, selmerLam_selmerMk]
      have h0U : (0 : ∀ v : ι, (U v).X 1) v = 0 := rfl
      have h0L : (0 : ∀ v : ι, (Cloc v).X (1 - 1)) v = 0 := rfl
      have h_lhs : (quotMk (((g v).f 1).hom 0) : (quotComplex (Cloc v) t).X 1) -
          quotMk (((res v).f 1).hom (-η)) -
          quotMk (((Cloc v).d (1 - 1) 1).hom 0) = quotMk (((res v).f 1).hom η) := by
        rw [map_zero, map_zero, map_neg]
        change (0 : (quotComplex (Cloc v) t).X 1) - -quotMk (((res v).f 1).hom η) - 0 = _
        abel
      rw [h0U, h0L, h_lhs]
      dsimp only [dz_c, d₀]; rw [singSnd_singMk, quot_castX_mk, quot_castX_mk, quotMk_add]
      congr 1; simp only [singSnd_singMk, castX_self]
      let x : (Cloc v).X 1 := selmerLam a₀ v
      change ((res v).f 1).hom η = x + (((res v).f 1).hom η - x); abel

/-- Noncomputable choice of Bockstein-normalized derivative `D z̃`. -/
@[expose]
noncomputable def bocksteinDeriv (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (t : R) (htG : ∀ k : ℤ, Function.Injective (fun x : Cglob.X k ↦ t • x))
    (htU : ∀ v k, Function.Injective (fun x : (U v).X k ↦ t • x))
    (htL : ∀ v k, Function.Injective (fun x : (Cloc v).X k ↦ t • x))
    (z_f : selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) 1)
    (ztilde : (quotComplex Cglob (t ^ 2)).homology 1)
    (hz : (HomologicalComplex.homologyMap (quotSqToQuotProj Cglob t) 1).hom ztilde =
      (selmerToGlob (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t) 1).hom z_f) :
    (piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t))).homology 1 :=
  Classical.choose (exists_bocksteinNormalizedDeriv res g t htG htU htL z_f ztilde hz)

/-- Specification of `bocksteinDeriv`: lifting `ztilde` to the singular quotient mod `t` and
expressing the Selmer Bockstein image via minus the singular connecting homomorphism. -/
theorem bocksteinDeriv_spec (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (t : R) (htG : ∀ k : ℤ, Function.Injective (fun x : Cglob.X k ↦ t • x))
    (htU : ∀ v k, Function.Injective (fun x : (U v).X k ↦ t • x))
    (htL : ∀ v k, Function.Injective (fun x : (Cloc v).X k ↦ t • x))
    (z_f : selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) 1)
    (ztilde : (quotComplex Cglob (t ^ 2)).homology 1)
    (hz : (HomologicalComplex.homologyMap (quotSqToQuotProj Cglob t) 1).hom ztilde =
      (selmerToGlob (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t) 1).hom z_f) :
    (HomologicalComplex.homologyMap (singularQuotientToSq g t) 1).hom
        (bocksteinDeriv res g t htG htU htL z_f ztilde hz) =
      (globToSingular (fun v ↦ quotComplexMap (res v) (t ^ 2))
        (fun v ↦ quotComplexMap (g v) (t ^ 2)) 1).hom ztilde ∧
    (selmerBockstein res g t htG htU htL 1).hom z_f =
      -((singularQuotientDelta (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t) 1).hom
          (bocksteinDeriv res g t htG htU htL z_f ztilde hz)) :=
  Classical.choose_spec (exists_bocksteinNormalizedDeriv res g t htG htU htL z_f ztilde hz)

/-- Uniqueness of the `p`-th component of any class satisfying the lift equation of
`bocksteinDeriv_spec` when `H^0(Ũ_p / t) = 0`. -/
theorem bocksteinDeriv_eq_of_subsingleton_h0 (g : ∀ v : ι, U v ⟶ Cloc v) (t : R) (p : ι)
    (htU : ∀ k, Function.Injective (fun x : (U p).X k ↦ t • x))
    (htL : ∀ k, Function.Injective (fun x : (Cloc p).X k ↦ t • x))
    (h0 : Subsingleton ((singularQuotientComplex (quotComplexMap (g p) t)).homology 0))
    {D₁ D₂ : (piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t))).homology 1}
    (heq : (HomologicalComplex.homologyMap (singularQuotientToSq g t) 1).hom D₁ =
      (HomologicalComplex.homologyMap (singularQuotientToSq g t) 1).hom D₂) :
    piComplexHomologyEquiv _ 1 D₁ p = piComplexHomologyEquiv _ 1 D₂ p := by
  let Kp := singularQuotientComplex (g p)
  have htKp : ∀ k : ℤ, Function.Injective (fun x : Kp.X k ↦ t • x) := fun k x y hxy ↦
    singularQuotient_X_ext (htU (k + 1) (congrArg singFst hxy)) (htL k (congrArg singSnd hxy))
  have hex := quotSqComplex_homology_exact Kp t htKp 0
  have hinj : Function.Injective (HomologicalComplex.homologyMap (quotToQuotSqIn Kp t) 1).hom := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    obtain ⟨y, hy⟩ := (hex x).1 hx
    have hinj0 : Function.Injective
        (HomologicalComplex.homologyMap (quotSingularIso (g p) t).hom 0).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    have hsub0 : Subsingleton ((quotComplex Kp t).homology 0) :=
      @Function.Injective.subsingleton ((quotComplex Kp t).homology 0) _ _ hinj0 h0
    rw [@Subsingleton.elim _ hsub0 y 0, map_zero] at hy
    exact hy.symm
  have hproj : ∀ D, (HomologicalComplex.homologyMap (quotToQuotSqIn Kp t) 1).hom
      ((HomologicalComplex.homologyMap (quotSingularIso (g p) t).inv 1).hom
        (piComplexHomologyEquiv _ 1 D p)) =
      (HomologicalComplex.homologyMap (quotSingularIso (g p) (t ^ 2)).inv 1).hom
        (piComplexHomologyEquiv _ 1
          ((HomologicalComplex.homologyMap (singularQuotientToSq g t) 1).hom D) p) := fun D ↦ by
    simp only [piComplexHomologyEquiv_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ← HomologicalComplex.homologyMap_comp]
    have hmap : (piComplexProj (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t)) p ≫
          (quotSingularIso (g p) t).inv) ≫ quotToQuotSqIn Kp t =
        (singularQuotientToSq g t ≫
          piComplexProj (fun v ↦ singularQuotientComplex (quotComplexMap (g v) (t ^ 2))) p) ≫
          (quotSingularIso (g p) (t ^ 2)).inv := by
      refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext
        (LinearMap.ext fun q ↦ ?_)
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
      have h_rhs : ((piComplexProj (fun v ↦ singularQuotientComplex (quotComplexMap (g v)
          (t ^ 2))) p).f k).hom (((singularQuotientToSq g t).f k).hom q) =
          ((quotSingularIso (g p) (t ^ 2)).hom.f k).hom (((quotToQuotSqIn Kp t).f k).hom
            (((quotSingularIso (g p) t).inv.f k).hom
              (((piComplexProj (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t))
                p).f k).hom q))) := rfl
      have hid : ∀ y : (quotComplex Kp (t ^ 2)).X k,
          ((quotSingularIso (g p) (t ^ 2)).inv.f k).hom
            (((quotSingularIso (g p) (t ^ 2)).hom.f k).hom y) = y := fun y ↦ by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
          Iso.hom_inv_id, HomologicalComplex.id_f, ModuleCat.id_apply]
      rw [h_rhs, hid]
    exact congrArg (fun (φ : piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t)) ⟶
      quotComplex Kp (t ^ 2)) ↦ (HomologicalComplex.homologyMap φ 1).hom D) hmap
  have hinv := hinj ((hproj D₁).trans (by rw [heq]; exact (hproj D₂).symm))
  exact ((ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap
    (quotSingularIso (g p) t).inv 1)).1 inferInstance) hinv

end BocksteinDerivAndFormula

section RubinFormulae

variable [Fintype ι]
  (resDual : ∀ v : ι, CglobDual ⟶ ClocDual v) (gDual : ∀ v : ι, UDual v ⟶ ClocDual v)
  (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
  (cupGlob : ∀ p q : ℤ, CglobDual.X p →ₗ[R] Cglob.X q →ₗ[R] Eglob.X (p + q))
  (cupLoc : ∀ (v : ι) (p q : ℤ),
    (ClocDual v).X p →ₗ[R] (Cloc v).X q →ₗ[R] (Eloc v).X (p + q))
  (resE : ∀ v : ι, Eglob ⟶ Eloc v) (inv : ∀ v : ι, (Eloc v).X 2 →ₗ[R] D)
  (hglobLeibniz : ∀ (p q : ℤ) (x : CglobDual.X p) (y : Cglob.X q),
    (Eglob.d (p + q) (p + q + 1)).hom (cupGlob p q x y) =
      (Eglob.XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
          (cupGlob (p + 1) q ((CglobDual.d p (p + 1)).hom x) y) +
        p.negOnePow • (Eglob.XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
          (cupGlob p (q + 1) x ((Cglob.d q (q + 1)).hom y)))
  (hlocLeibniz : ∀ (v : ι) (p q : ℤ) (x : (ClocDual v).X p) (y : (Cloc v).X q),
    ((Eloc v).d (p + q) (p + q + 1)).hom (cupLoc v p q x y) =
      ((Eloc v).XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
          (cupLoc v (p + 1) q (((ClocDual v).d p (p + 1)).hom x) y) +
        p.negOnePow • ((Eloc v).XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
          (cupLoc v p (q + 1) x (((Cloc v).d q (q + 1)).hom y)))
  (hresCup : ∀ (v : ι) (p q : ℤ) (x : CglobDual.X p) (y : Cglob.X q),
    ((resE v).f (p + q)).hom (cupGlob p q x y) =
      cupLoc v p q (((resDual v).f p).hom x) (((res v).f q).hom y))
  (horth : ∀ (v : ι) (p q : ℤ) (x : (UDual v).X p) (y : (U v).X q),
    cupLoc v p q (((gDual v).f p).hom x) (((g v).f q).hom y) = 0)
  (hinv_d : ∀ (v : ι) (b : (Eloc v).X 1), inv v (((Eloc v).d 1 2).hom b) = 0)
  (hrec : ∀ c : Eglob.X 2, (Eglob.d 2 3).hom c = 0 → ∑ v : ι, inv v (((resE v).f 2).hom c) = 0)
  (hcob3 : ∀ c : Eglob.X 3, (Eglob.d 3 4).hom c = 0 → ∃ b : Eglob.X 2, (Eglob.d 2 3).hom b = c)

/-- Compatibility between `poitouTateSelmerPairing ∘ singularQuotientDelta` and the sum of local
singular pairings `localSingularPairing`. -/
theorem poitouTateSelmerPairing_singularQuotientDelta
    (i : ℤ) (d : (piComplex (fun v ↦ singularQuotientComplex (gDual v))).homology i)
    (z : selmerH res g (2 - i)) :
    poitouTateSelmerPairing resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz hlocLeibniz
        hresCup horth hinv_d hrec hcob3 (i + 1) ((singularQuotientDelta resDual gDual i).hom d)
        ((eqToHom (congrArg (fun k : ℤ ↦ selmerH res g k) (by omega : 2 - i = 3 - (i + 1)))).hom
          z) =
      ∑ v : ι, localSingularPairing gDual g cupLoc inv hlocLeibniz horth hinv_d v i
        (piComplexHomologyEquiv _ i d v) ((selmerToLocalCond res g v (2 - i)).hom z) := by
  let K := piComplex (fun v ↦ singularQuotientComplex (gDual v))
  obtain ⟨cd, rfl⟩ := K.moduleCat_homologyπ_surjective i d
  obtain ⟨cz, rfl⟩ := (selmerComplex res g).moduleCat_homologyπ_surjective (2 - i) z
  let uc : ∀ v : ι, (singularQuotientComplex (gDual v)).X i := K.iCycles i cd
  let z₀ := (selmerComplex res g).iCycles (2 - i) cz
  have huc : (K.d i (i + 1)).hom (uc : K.X i) = 0 := K.moduleCat_d_iCycles_apply i (i + 1) cd
  have hz₀ : ((selmerComplex res g).d (2 - i) (2 - i + 1)).hom z₀ = 0 :=
    (selmerComplex res g).moduleCat_d_iCycles_apply (2 - i) (2 - i + 1) cz
  have hcd_eq : (K.homologyπ i).hom cd =
      (K.homologyπ i).hom (K.moduleCatCyclesMk (uc : K.X i) (i + 1) (by simp) huc) := by
    congr 1
    exact K.moduleCat_iCycles_injective i (HomologicalComplex.iCycles_moduleCatCyclesMk ..).symm
  have hcz_eq : ((selmerComplex res g).homologyπ (2 - i)).hom cz =
      ((selmerComplex res g).homologyπ (2 - i)).hom
        ((selmerComplex res g).moduleCatCyclesMk z₀ (2 - i + 1) (by simp) hz₀) := by
    congr 1
    exact (selmerComplex res g).moduleCat_iCycles_injective (2 - i)
      (HomologicalComplex.iCycles_moduleCatCyclesMk ..).symm
  let z₀' := ((selmerComplex res g).XIsoOfEq (by omega : 2 - i = 3 - (i + 1))).hom.hom z₀
  have hz₀' : ((selmerComplex res g).d (3 - (i + 1)) (3 - (i + 1) + 1)).hom z₀' = 0 := by
    dsimp [z₀']; rw [castX_d, ← d_castX (selmerComplex res g)
      (by omega : 2 - i + 1 = 3 - (i + 1) + 1), hz₀, map_zero]
  have hs_d : ((selmerComplex resDual gDual).d (i + 1) (i + 1 + 1)).hom
      (selmerMk resDual gDual 0 (fun v ↦ singFst (uc v))
        (fun v ↦ ((ClocDual v).XIsoOfEq (by omega : i = i + 1 - 1)).hom.hom (singSnd (uc v)))) =
      0 := by
    rw [selmerComplex_d_eq_zero_iff]; refine ⟨map_zero _, fun v ↦ ?_, fun v ↦ ?_⟩
    · exact ((singularQuotientComplex_d_eq_zero_iff _ i (uc v)).1 (congrFun huc v)).1
    · rw [selmerFst_selmerMk, selmerSnd_selmerMk, selmerLam_selmerMk, map_zero, castX_d,
        ((singularQuotientComplex_d_eq_zero_iff _ i (uc v)).1 (congrFun huc v)).2, sub_self]
  rw [hcd_eq, hcz_eq, singularQuotientDelta_homologyπ resDual gDual i uc huc hs_d,
    hCast_homologyπ_cyclesMk (by omega : 2 - i = 3 - (i + 1)) z₀ hz₀ hz₀',
    poitouTateSelmerPairing_homologyπ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i + 1) _ _ _ _ 0 (by
      rw [map_zero, selmerFst_selmerMk, map_zero, LinearMap.zero_apply, map_zero])]
  rw [poitouTateRaw_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hucv : ((singularQuotientComplex (gDual v)).d i (i + 1)).hom (uc v) = 0 := congrFun huc v
  have hzv : ((U v).d (2 - i) (2 - i + 1)).hom (selmerSnd z₀ v) = 0 :=
    ((selmerComplex_d_eq_zero_iff res g (2 - i) z₀).1 hz₀).2.1 v
  rw [piComplexHomologyEquiv_apply, HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
    selmerToLocalCond_homologyπ res g v (2 - i) z₀ hz₀]
  have hproj : ((piComplexProj (fun v ↦ singularQuotientComplex (gDual v)) v).f i).hom uc =
      uc v := rfl
  have harg : ((singularQuotientComplex (gDual v)).homologyπ i).hom
      ((singularQuotientComplex (gDual v)).moduleCatCyclesMk
        (((piComplexProj (fun v ↦ singularQuotientComplex (gDual v)) v).f i).hom uc)
        (i + 1) (by simp) (by rw [hproj]; exact hucv)) =
      ((singularQuotientComplex (gDual v)).homologyπ i).hom
        ((singularQuotientComplex (gDual v)).moduleCatCyclesMk (uc v) (i + 1) (by simp) hucv) :=
    congrArg ((singularQuotientComplex (gDual v)).homologyπ i).hom
      ((singularQuotientComplex (gDual v)).moduleCat_iCycles_injective i
        (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
          HomologicalComplex.iCycles_moduleCatCyclesMk, hproj]))
  rw [harg, localSingularPairing_homologyπ gDual g cupLoc inv hlocLeibniz horth hinv_d v i (uc v)
    hucv (selmerSnd z₀ v) hzv]
  have hz_rel := ((selmerComplex_d_eq_zero_iff res g (2 - i) z₀).1 hz₀).2.2 v
  have huc_rel := ((singularQuotientComplex_d_eq_zero_iff (gDual v) i (uc v)).1 hucv).2
  have hcob := hinv_d v ((i + 1).negOnePow • ((Eloc v).XIsoOfEq
    (by omega : i + (2 - i - 1) = 1)).hom.hom
      (cupLoc v i (2 - i - 1) (singSnd (uc v)) (selmerLam z₀ v)))
  rw [map_u_smul, map_u_smul, castX_d, ← d_castX (Eloc v) (by omega : i + (2 - i - 1) + 1 = 2),
    hlocLeibniz, huc_rel, map_add, map_add, map_u_smul, map_u_smul, smul_add, smul_smul,
    Int.negOnePow_succ i, neg_mul, Int.units_mul_self] at hcob
  simp only [Units.neg_smul, one_smul, castX_castX] at hcob
  rw [d_eq_castX_d (Cloc v) (by omega : 2 - i - 1 + 1 = 2 - i),
    cup_castX_right (cupLoc v) (by omega : 2 - i = 2 - i - 1 + 1), castX_castX] at hcob
  rw [← sub_zero (inv v _), ← hcob, Int.negOnePow_succ i, Units.neg_smul,
    ← map_u_smul (inv v), ← map_neg (inv v), ← map_neg (inv v), ← map_add (inv v),
    ← map_sub (inv v)]; congr 1
  simp only [selmerFst_castX, selmerLam_castX, selmerLam_selmerMk, selmerSnd_selmerMk, hom_castX,
    map_zero, add_zero, cup_castX_left (cupLoc v) (by omega : i = i + 1 - 1),
    cup_castX_right (cupLoc v) (by omega : 2 - i = 3 - (i + 1)),
    cup_castX_right (cupLoc v) (by omega : 2 - i - 1 = 3 - (i + 1) - 1), castX_castX]
  rw [hz_rel, map_sub, map_sub]; abel

section RubinHeight

variable
  (t : R) (htGD : ∀ k : ℤ, Function.Injective (fun x : CglobDual.X k ↦ t • x))
  (htUD : ∀ v k, Function.Injective (fun x : (UDual v).X k ↦ t • x))
  (htLD : ∀ v k, Function.Injective (fun x : (ClocDual v).X k ↦ t • x))
  (htE4 : Function.Injective (fun x : Eglob.X 4 ↦ t • x))
  (hcob3Quot : ∀ c : (quotComplex Eglob t).X 3, ((quotComplex Eglob t).d 3 4).hom c = 0 →
    ∃ b : (quotComplex Eglob t).X 2, ((quotComplex Eglob t).d 2 3).hom b = c)

/-- Rubin-style sum formula expressing Nekovář's height pairing as minus the sum of local singular
pairings against a Bockstein-normalized derivative. -/
theorem rubinStyle_sum_formula
    (y : selmerH (fun v ↦ quotComplexMap (resDual v) t) (fun v ↦ quotComplexMap (gDual v) t) 1)
    (ytilde : (quotComplex CglobDual (t ^ 2)).homology 1)
    (hy : (HomologicalComplex.homologyMap (quotSqToQuotProj CglobDual t) 1).hom ytilde =
      (selmerToGlob (fun v ↦ quotComplexMap (resDual v) t)
        (fun v ↦ quotComplexMap (gDual v) t) 1).hom y)
    (z : selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) 1) :
    selmerHeightPairing resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz hlocLeibniz
        hresCup horth hinv_d hrec hcob3 t htGD htUD htLD htE4 hcob3Quot y z =
      -∑ v : ι, localSingularPairing (fun v ↦ quotComplexMap (gDual v) t)
          (fun v ↦ quotComplexMap (g v) t) (fun v p q ↦ quotCup (cupLoc v p q) t)
          (quotInv inv t) (quot_hlocLeibniz cupLoc hlocLeibniz t)
          (quot_horth gDual g cupLoc horth t) (quot_hinv_d inv hinv_d t) v 1
          (piComplexHomologyEquiv _ 1
            (bocksteinDeriv resDual gDual t htGD htUD htLD y ytilde hy) v)
          ((selmerToLocalCond (fun v ↦ quotComplexMap (res v) t)
            (fun v ↦ quotComplexMap (g v) t) v 1).hom z) := by
  rw [selmerHeightPairing_apply,
    (bocksteinDeriv_spec resDual gDual t htGD htUD htLD y ytilde hy).2, map_neg,
    LinearMap.neg_apply]
  congr 1
  exact poitouTateSelmerPairing_singularQuotientDelta
    (fun v ↦ quotComplexMap (resDual v) t) (fun v ↦ quotComplexMap (gDual v) t)
    (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t)
    (fun p q ↦ quotCup (cupGlob p q) t) (fun v p q ↦ quotCup (cupLoc v p q) t)
    (fun v ↦ quotComplexMap (resE v) t) (quotInv inv t)
    (quot_hglobLeibniz cupGlob hglobLeibniz t) (quot_hlocLeibniz cupLoc hlocLeibniz t)
    (quot_hresCup resDual res cupGlob cupLoc resE hresCup t) (quot_horth gDual g cupLoc horth t)
    (quot_hinv_d inv hinv_d t) (quot_hrec resE inv t htE4 hcob3 hrec) hcob3Quot 1 _ z

/-- Rubin-style single-place height formula when `H^1(U_v / t) = 0` for all `v ≠ p`. -/
theorem rubinStyle_single_place_formula (p : ι)
    (hp : ∀ v : ι, v ≠ p → Subsingleton ((quotComplex (U v) t).homology 1))
    (y : selmerH (fun v ↦ quotComplexMap (resDual v) t) (fun v ↦ quotComplexMap (gDual v) t) 1)
    (ytilde : (quotComplex CglobDual (t ^ 2)).homology 1)
    (hy : (HomologicalComplex.homologyMap (quotSqToQuotProj CglobDual t) 1).hom ytilde =
      (selmerToGlob (fun v ↦ quotComplexMap (resDual v) t)
        (fun v ↦ quotComplexMap (gDual v) t) 1).hom y)
    (z : selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) 1) :
    selmerHeightPairing resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz hlocLeibniz
        hresCup horth hinv_d hrec hcob3 t htGD htUD htLD htE4 hcob3Quot y z =
      -(localSingularPairing (fun v ↦ quotComplexMap (gDual v) t)
          (fun v ↦ quotComplexMap (g v) t) (fun v p q ↦ quotCup (cupLoc v p q) t)
          (quotInv inv t) (quot_hlocLeibniz cupLoc hlocLeibniz t)
          (quot_horth gDual g cupLoc horth t) (quot_hinv_d inv hinv_d t) p 1
          (piComplexHomologyEquiv _ 1
            (bocksteinDeriv resDual gDual t htGD htUD htLD y ytilde hy) p)
          ((selmerToLocalCond (fun v ↦ quotComplexMap (res v) t)
            (fun v ↦ quotComplexMap (g v) t) p 1).hom z)) := by
  rw [rubinStyle_sum_formula resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz hlocLeibniz
    hresCup horth hinv_d hrec hcob3 t htGD htUD htLD htE4 hcob3Quot y ytilde hy z]
  congr 1; refine Finset.sum_eq_single p (fun v _ hvp ↦ ?_)
    (fun hp' ↦ (hp' (Finset.mem_univ p)).elim)
  rw [@Subsingleton.elim _ (hp v hvp) ((selmerToLocalCond _ _ v 1).hom z) 0, map_zero]

end RubinHeight

end RubinFormulae

end LocalSingularAndRubin

section Witnesses

private def degCpx (R : Type) [Ring R] (k₀ : ℤ) (M : Type) [AddCommGroup M] [Module R M] :
    CochainComplex (ModuleCat.{0} R) ℤ where
  X k := if k = k₀ then ModuleCat.of R M else ModuleCat.of R ↥(⊥ : Submodule R R)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private def zeroCpx (R : Type) [Ring R] : CochainComplex (ModuleCat.{0} R) ℤ where
  X _ := ModuleCat.of R ↥(⊥ : Submodule R R)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private instance zeroCpx_subsingleton (R : Type) [Ring R] (k : ℤ) :
    Subsingleton ((zeroCpx R).X k) := by dsimp [zeroCpx]; infer_instance

private instance quotZeroCpx_subsingleton (R : Type) [CommRing R] (t : R) (k : ℤ) :
    Subsingleton ((quotComplex (zeroCpx R) t).X k) := ⟨fun a b ↦ by
  obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b', rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Subsingleton.elim a' b']⟩

private lemma degCpx_X_self (R : Type) [Ring R] (k₀ : ℤ) (M : Type) [AddCommGroup M]
    [Module R M] : (degCpx R k₀ M).X k₀ = ModuleCat.of R M := by
  dsimp [degCpx]; simp only [↓reduceIte]
private lemma degCpx_subsingleton {R : Type} [Ring R] {k₀ k : ℤ} {M : Type} [AddCommGroup M]
    [Module R M] (hk : k ≠ k₀) : Subsingleton ((degCpx R k₀ M).X k) := by
  dsimp [degCpx]; simp only [hk, ↓reduceIte]; infer_instance
private def degCpxIn {R : Type} [Ring R] {k₀ : ℤ} {M : Type} [AddCommGroup M] [Module R M] :
    M →ₗ[R] (degCpx R k₀ M).X k₀ :=
  (eqToHom (degCpx_X_self R k₀ M).symm : ModuleCat.of R M ⟶ (degCpx R k₀ M).X k₀).hom
private def degCpxOut {R : Type} [Ring R] {k₀ : ℤ} {M : Type} [AddCommGroup M] [Module R M] :
    (degCpx R k₀ M).X k₀ →ₗ[R] M :=
  (eqToHom (degCpx_X_self R k₀ M) : (degCpx R k₀ M).X k₀ ⟶ ModuleCat.of R M).hom
private lemma degCpxOut_in {R : Type} [Ring R] {k₀ : ℤ} {M : Type} [AddCommGroup M] [Module R M]
    (x : M) : degCpxOut (degCpxIn x : (degCpx R k₀ M).X k₀) = x := by
  dsimp only [degCpxOut, degCpxIn]; rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    eqToHom_trans, eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
private lemma degCpxIn_out {R : Type} [Ring R] {k₀ : ℤ} {M : Type} [AddCommGroup M] [Module R M]
    (x : (degCpx R k₀ M).X k₀) : degCpxIn (degCpxOut x) = x := by
  dsimp only [degCpxOut, degCpxIn]; rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    eqToHom_trans, eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]

private lemma subsingleton_homology_of_subsingleton_X {R : Type} [Ring R]
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (k : ℤ) (h : Subsingleton (K.X k)) :
    Subsingleton (K.homology k) := ⟨fun a b ↦ by
  obtain ⟨a', rfl⟩ := K.moduleCat_homologyπ_surjective k a
  obtain ⟨b', rfl⟩ := K.moduleCat_homologyπ_surjective k b
  congr 1; exact K.moduleCat_iCycles_injective k (Subsingleton.elim _ _)⟩

private lemma degCpx_smul_inj {R : Type} [Ring R] (k₀ : ℤ) {M : Type} [AddCommGroup M]
    [Module R M] (t : R) (ht : Function.Injective (fun x : M ↦ t • x)) (k : ℤ) :
    Function.Injective (fun x : (degCpx R k₀ M).X k ↦ t • x) := by
  by_cases hk : k = k₀
  · subst hk; intro x y h; apply_fun (degCpxOut : (degCpx R k M).X k →ₗ[R] M) at h
    rw [map_smul, map_smul] at h
    have h' := congrArg (degCpxIn : M →ₗ[R] (degCpx R k M).X k) (ht h)
    rwa [degCpxIn_out, degCpxIn_out] at h'
  · exact fun _ _ _ ↦ @Subsingleton.elim _ (degCpx_subsingleton hk) _ _

private lemma zeroCpx_smul_inj {R : Type} [Ring R] (t : R) (k : ℤ) :
    Function.Injective (fun x : (zeroCpx R).X k ↦ t • x) := fun _ _ _ ↦ Subsingleton.elim _ _

private def degCup {R : Type} [CommRing R] (p q : ℤ) :
    (degCpx R 1 R).X p →ₗ[R] (degCpx R 1 R).X q →ₗ[R] (degCpx R 2 R).X (p + q) :=
  if hp : p = 1 then if hq : q = 1 then by
    subst hp hq
    exact
      { toFun := fun x ↦
          { toFun := fun y ↦ degCpxIn (degCpxOut x * degCpxOut y)
            map_add' := fun _ _ ↦ by rw [map_add, mul_add, map_add]
            map_smul' := fun _ _ ↦ by
              dsimp; rw [← map_smul, smul_eq_mul, map_smul, smul_eq_mul, mul_left_comm] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by dsimp; simp only [map_add, add_mul]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          dsimp; rw [← map_smul, smul_eq_mul, map_smul, smul_eq_mul, mul_assoc] }
  else 0 else 0

private lemma degCup_one_one {R : Type} [CommRing R] (x y : (degCpx R 1 R).X 1) :
    degCup 1 1 x y = degCpxIn (degCpxOut x * degCpxOut y) := by dsimp only [degCup]; simp

private lemma degCpx_leibniz {R : Type} [CommRing R] {A B C : CochainComplex (ModuleCat.{0} R) ℤ}
    (hA : ∀ i j, A.d i j = 0) (hB : ∀ i j, B.d i j = 0) (hC : ∀ i j, C.d i j = 0)
    (cup : ∀ p q : ℤ, A.X p →ₗ[R] B.X q →ₗ[R] C.X (p + q)) (p q : ℤ) (x : A.X p) (y : B.X q) :
    (C.d (p + q) (p + q + 1)).hom (cup p q x y) =
      (C.XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
          (cup (p + 1) q ((A.d p (p + 1)).hom x) y) +
        p.negOnePow • (C.XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
          (cup p (q + 1) x ((B.d q (q + 1)).hom y)) := by rw [hA, hB, hC]; simp

private lemma degCpx_cob3 {R : Type} [Ring R] (c : (degCpx R 2 R).X 3)
    (_ : ((degCpx R 2 R).d 3 4).hom c = 0) :
    ∃ b : (degCpx R 2 R).X 2, ((degCpx R 2 R).d 2 3).hom b = c :=
  ⟨0, @Subsingleton.elim _ (degCpx_subsingleton (by decide)) _ _⟩

private lemma degCpx_cob3Quot {R : Type} [CommRing R] (t : R)
    (c : (quotComplex (degCpx R 2 R) t).X 3)
    (_ : ((quotComplex (degCpx R 2 R) t).d 3 4).hom c = 0) :
    ∃ b : (quotComplex (degCpx R 2 R) t).X 2, ((quotComplex (degCpx R 2 R) t).d 2 3).hom b = c := by
  obtain ⟨c', rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨0, congrArg quotMk (@Subsingleton.elim _ (degCpx_subsingleton (by decide)) 0 c')⟩

private lemma quotSelmer_cycle_eq {R : Type} [CommRing R] {ι : Type}
    {Cglob : CochainComplex (ModuleCat.{0} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{0} R) ℤ}
    (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) (t : R)
    (z : (selmerComplex res g).X 1) (a : (selmerComplex res g).X 2)
    (hz : ((selmerComplex res g).d 1 2).hom z = t • a) :
    ((selmerComplex (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t)).d 1 (1 + 1)).hom
        (quotSelmerFwd res g t 1 (quotMk z)) = 0 := by
  have hz' : ((quotComplex (selmerComplex res g) t).d 1 2).hom (quotMk z) = 0 := by
    rw [quotComplex_d_apply, hz]; exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩
  change ((selmerComplex _ _).d 1 2).hom
      (((quotSelmerComplexIso res g t).hom.f 1).hom (quotMk z)) = 0
  rw [HomologicalComplex.Hom.comm_apply, hz', map_zero]

private lemma poly_quot_one_ne_zero :
    (Submodule.Quotient.mk (1 : Polynomial ℤ) :
      Polynomial ℤ ⧸ quotSubmodule (Polynomial ℤ) (Polynomial.X : Polynomial ℤ)) ≠ 0 := by
  intro h; obtain ⟨q, hq⟩ := (mem_quotSubmodule_iff (Polynomial.X : Polynomial ℤ)
    (1 : Polynomial ℤ)).1 ((Submodule.Quotient.mk_eq_zero _).1 h)
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hq; simp [smul_eq_mul] at hc

private lemma polyX_smul_inj :
    Function.Injective (fun x : Polynomial ℤ ↦ (Polynomial.X : Polynomial ℤ) • x) :=
  fun _ _ h ↦ mul_left_cancel₀ Polynomial.X_ne_zero (by simpa [smul_eq_mul] using h)

private lemma degCpx_d_zero {R : Type} [Ring R] (k₀ : ℤ) (M : Type) [AddCommGroup M]
    [Module R M] (i j : ℤ) : (degCpx R k₀ M).d i j = 0 := rfl

private lemma degCpx_quot_d_zero {R : Type} [CommRing R] (k₀ : ℤ) (M : Type) [AddCommGroup M]
    [Module R M] (t : R) (i j : ℤ) (x : (degCpx R k₀ M).X i) :
    ((quotComplex (degCpx R k₀ M) t).d i j).hom (quotMk x) = 0 := rfl

private lemma poly_h1_nontriv :
    Nontrivial
      ((quotComplex (degCpx (Polynomial ℤ) 1 (Polynomial ℤ)) Polynomial.X).homology 1) := by
  let C1 := degCpx (Polynomial ℤ) 1 (Polynomial ℤ)
  refine ⟨⟨((quotComplex C1 Polynomial.X).homologyπ 1).hom
    ((quotComplex C1 Polynomial.X).moduleCatCyclesMk (quotMk (degCpxIn 1)) 2 (by simp)
      (degCpx_quot_d_zero 1 (Polynomial ℤ) Polynomial.X 1 2 _)),
    0, fun h0 ↦ ?_⟩⟩
  rw [(quotComplex C1 Polynomial.X).moduleCat_homologyπ_eq_zero_iff (m := 0) (by simp)] at h0
  obtain ⟨b, hb⟩ := h0; have hi := congrArg ((quotComplex C1 Polynomial.X).iCycles 1).hom hb
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at hi
  obtain ⟨b', rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨q, hq⟩ := (mem_quotSubmodule_iff (Polynomial.X : Polynomial ℤ) _).1
    ((Submodule.Quotient.mk_eq_zero _).1 hi.symm)
  have hq' := congrArg degCpxOut hq; rw [map_smul, degCpxOut_in] at hq'
  exact poly_quot_one_ne_zero ((Submodule.Quotient.mk_eq_zero _).2 ⟨degCpxOut q, hq'⟩)

private lemma poly_ytilde_lift {UDual : Bool → CochainComplex (ModuleCat.{0} (Polynomial ℤ)) ℤ}
    (resDual : ∀ _ : Bool, degCpx (Polynomial ℤ) 1 (Polynomial ℤ) ⟶
      degCpx (Polynomial ℤ) 1 (Polynomial ℤ))
    (gDual : ∀ v : Bool, UDual v ⟶ degCpx (Polynomial ℤ) 1 (Polynomial ℤ))
    (y₀ : (selmerComplex resDual gDual).X 1) (a₀ : (selmerComplex resDual gDual).X 2)
    (hya : ((selmerComplex resDual gDual).d 1 2).hom y₀ = Polynomial.X • a₀)
    (hfst : selmerFst y₀ = degCpxIn 1) :
    (HomologicalComplex.homologyMap
        (quotSqToQuotProj (degCpx (Polynomial ℤ) 1 (Polynomial ℤ)) Polynomial.X) 1).hom
      (((quotComplex (degCpx (Polynomial ℤ) 1 (Polynomial ℤ)) (Polynomial.X ^ 2)).homologyπ 1).hom
        ((quotComplex _ (Polynomial.X ^ 2)).moduleCatCyclesMk (quotMk (degCpxIn 1)) 2 (by simp)
          (degCpx_quot_d_zero 1 (Polynomial ℤ) (Polynomial.X ^ 2) 1 2 _))) =
      (selmerToGlob (fun v ↦ quotComplexMap (resDual v) Polynomial.X)
        (fun v ↦ quotComplexMap (gDual v) Polynomial.X) 1).hom
        (((selmerComplex (fun v ↦ quotComplexMap (resDual v) Polynomial.X)
          (fun v ↦ quotComplexMap (gDual v) Polynomial.X)).homologyπ 1).hom
          ((selmerComplex _ _).moduleCatCyclesMk
            (quotSelmerFwd resDual gDual Polynomial.X 1 (quotMk y₀)) 2 (by simp)
            (quotSelmer_cycle_eq _ _ Polynomial.X y₀ a₀ hya))) := by
  have h1 := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (quotSqToQuotProj (degCpx (Polynomial ℤ) 1 (Polynomial ℤ)) Polynomial.X)
    (quotMk (degCpxIn 1)) 2 (by simp)
    (degCpx_quot_d_zero 1 (Polynomial ℤ) (Polynomial.X ^ 2) 1 2 _)
  have h2 := selmerToGlob_homologyπ (fun v ↦ quotComplexMap (resDual v) Polynomial.X)
    (fun v ↦ quotComplexMap (gDual v) Polynomial.X) 1
    (quotSelmerFwd resDual gDual Polynomial.X 1 (quotMk y₀))
    (quotSelmer_cycle_eq _ _ Polynomial.X y₀ a₀ hya)
    (by rw [selmerFst_quotSelmerFwd_quotMk, hfst]
        exact degCpx_quot_d_zero 1 (Polynomial ℤ) Polynomial.X 1 2 _)
  rw [h1, cyclesMk_eq_of_eq (j₁ := 2) (j₂ := 1 + 1) _ (by simp) (by simp) _ _
    (quotSelmer_cycle_eq _ _ Polynomial.X y₀ a₀ hya), h2]
  congr 1; apply (quotComplex _ Polynomial.X).moduleCat_iCycles_injective 1
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk,
    selmerFst_quotSelmerFwd_quotMk, hfst]; rfl

private lemma smul_id_f_apply {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (t : R) (k : ℤ) (x : K.X k) : ((t • 𝟙 K).f k).hom x = t • x := rfl
private lemma selmerFst_smul {R : Type} [Ring R] {ι : Type}
    {Cglob : CochainComplex (ModuleCat.{0} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{0} R) ℤ}
    {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v} {i : ℤ}
    (t : R) (x : (selmerComplex res g).X i) : selmerFst (t • x) = t • selmerFst x := rfl
private lemma selmerLam_smul {R : Type} [Ring R] {ι : Type}
    {Cglob : CochainComplex (ModuleCat.{0} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{0} R) ℤ}
    {res : ∀ v : ι, Cglob ⟶ Cloc v} {g : ∀ v : ι, U v ⟶ Cloc v} {i : ℤ}
    (t : R) (x : (selmerComplex res g).X i) (v : ι) :
    selmerLam (t • x) v = t • selmerLam x v := rfl
private abbrev polyR := Polynomial ℤ
private noncomputable abbrev polyC1 : CochainComplex (ModuleCat.{0} polyR) ℤ := degCpx polyR 1 polyR
private noncomputable abbrev polyE2 : CochainComplex (ModuleCat.{0} polyR) ℤ := degCpx polyR 2 polyR
private noncomputable abbrev polyZ0 : CochainComplex (ModuleCat.{0} polyR) ℤ := zeroCpx polyR
private noncomputable def polyInv (v : Bool) : polyE2.X 2 →ₗ[polyR] polyR :=
  if v then degCpxOut else -degCpxOut
private lemma poly_ht1 (k : ℤ) :
    Function.Injective (fun x : polyC1.X k ↦ (Polynomial.X : polyR) • x) :=
  degCpx_smul_inj 1 Polynomial.X polyX_smul_inj k
private lemma poly_hgl (p q : ℤ) (x : polyC1.X p) (y : polyC1.X q) :
    (polyE2.d (p + q) (p + q + 1)).hom (degCup p q x y) =
      (polyE2.XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
          (degCup (p + 1) q ((polyC1.d p (p + 1)).hom x) y) +
        p.negOnePow • (polyE2.XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
          (degCup p (q + 1) x ((polyC1.d q (q + 1)).hom y)) :=
  degCpx_leibniz (degCpx_d_zero 1 polyR) (degCpx_d_zero 1 polyR) (degCpx_d_zero 2 polyR)
    degCup p q x y
private lemma poly_hinv_d (v : Bool) (b : polyE2.X 1) :
    polyInv v ((polyE2.d 1 2).hom b) = 0 := map_zero (polyInv v)
private lemma poly_hrec (c : polyE2.X 2) (_ : (polyE2.d 2 3).hom c = 0) :
    ∑ v : Bool, polyInv v ((((Polynomial.X : polyR) • 𝟙 polyE2).f 2).hom c) = 0 := by
  simp [polyInv]
private noncomputable def polyYtilde :
    (quotComplex polyC1 ((Polynomial.X : polyR) ^ 2)).homology 1 :=
  ((quotComplex polyC1 ((Polynomial.X : polyR) ^ 2)).homologyπ 1).hom
    ((quotComplex polyC1 ((Polynomial.X : polyR) ^ 2)).moduleCatCyclesMk (quotMk (degCpxIn 1)) 2
      (by simp) (degCpx_quot_d_zero 1 polyR ((Polynomial.X : polyR) ^ 2) 1 2 _))
private lemma poly_eqToHom_sub_id {C : CochainComplex (ModuleCat.{0} polyR) ℤ} (hU : C = polyC1)
    (hX : polyC1.X 1 = C.X 1) : ((eqToHom hU).f 1).hom ((eqToHom hX).hom (degCpxIn 1)) -
      ((𝟙 polyC1 : polyC1 ⟶ polyC1).f 1).hom (degCpxIn 1) -
      (polyC1.d 0 1).hom (0 : polyC1.X 0) = (Polynomial.X : polyR) • (0 : polyC1.X 1) := by
  subst hU; simp
private lemma poly_zero_sub_smul :
    ((0 : polyZ0 ⟶ polyC1).f 1).hom (0 : polyZ0.X 1) - (Polynomial.X : polyR) • degCpxIn 1 -
      (polyC1.d 0 1).hom (0 : polyC1.X 0) = -((Polynomial.X : polyR) • degCpxIn 1) := by
  rw [HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply, zero_sub,
    map_zero, sub_zero]
private noncomputable def polySelmerH1 {U : Bool → CochainComplex (ModuleCat.{0} polyR) ℤ}
    (res : ∀ _ : Bool, polyC1 ⟶ polyC1) (g : ∀ v : Bool, U v ⟶ polyC1)
    (z₀ : (selmerComplex res g).X 1) (a₀ : (selmerComplex res g).X 2)
    (hz : ((selmerComplex res g).d 1 2).hom z₀ = (Polynomial.X : polyR) • a₀) :
    selmerH (fun v ↦ quotComplexMap (res v) (Polynomial.X : polyR))
      (fun v ↦ quotComplexMap (g v) (Polynomial.X : polyR)) 1 :=
  ((selmerComplex _ _).homologyπ 1).hom ((selmerComplex _ _).moduleCatCyclesMk
    (quotSelmerFwd res g (Polynomial.X : polyR) 1 (quotMk z₀)) (1 + 1) (by simp)
    (quotSelmer_cycle_eq res g (Polynomial.X : polyR) z₀ a₀ hz))

private lemma poly_ha0q {UDual : Bool → CochainComplex (ModuleCat.{0} polyR) ℤ}
    (resDual : ∀ _ : Bool, polyC1 ⟶ polyC1) (gDual : ∀ v : Bool, UDual v ⟶ polyC1)
    (y₀ : (selmerComplex resDual gDual).X 1) (a₀ : (selmerComplex resDual gDual).X 2)
    (htUD : ∀ v k, Function.Injective (fun x : (UDual v).X k ↦ (Polynomial.X : polyR) • x))
    (hya : ((selmerComplex resDual gDual).d 1 2).hom y₀ = (Polynomial.X : polyR) • a₀) :
    ((selmerComplex resDual gDual).d 2 3).hom a₀ = 0 ∧
      ((selmerComplex (fun v ↦ quotComplexMap (resDual v) (Polynomial.X : polyR))
        (fun v ↦ quotComplexMap (gDual v) (Polynomial.X : polyR))).d 2 (2 + 1)).hom
        (quotSelmerFwd resDual gDual Polynomial.X 2 (quotMk a₀)) = 0 := by
  have ha₀ : ((selmerComplex resDual gDual).d 2 3).hom a₀ = 0 :=
    selmer_smul_injective resDual gDual Polynomial.X poly_ht1 htUD (fun _ ↦ poly_ht1) 3
      (by dsimp; rw [smul_zero, ← map_smul, ← hya, HomologicalComplex.d_comp_d_apply])
  refine ⟨ha₀, ?_⟩
  have hq : ((quotComplex (selmerComplex resDual gDual) (Polynomial.X : polyR)).d 2 3).hom
      (quotMk a₀) = 0 := by rw [quotMk_d, ha₀]; rfl
  change ((selmerComplex _ _).d 2 3).hom
      (((quotSelmerComplexIso resDual gDual Polynomial.X).hom.f 2).hom (quotMk a₀)) = 0
  rw [HomologicalComplex.Hom.comm_apply, hq, map_zero]

private lemma poly_pt_eval {UDual U : Bool → CochainComplex (ModuleCat.{0} polyR) ℤ}
    (resDual : ∀ _ : Bool, polyC1 ⟶ polyC1) (gDual : ∀ v : Bool, UDual v ⟶ polyC1)
    (res : ∀ _ : Bool, polyC1 ⟶ polyC1) (g : ∀ v : Bool, U v ⟶ polyC1)
    (hresCup : ∀ (v : Bool) (p q : ℤ) (x : polyC1.X p) (y : polyC1.X q),
      ((((Polynomial.X : polyR) • 𝟙 polyE2).f (p + q)).hom (degCup p q x y)) =
        degCup p q (((resDual v).f p).hom x) (((res v).f q).hom y))
    (horth : ∀ (v : Bool) (p q : ℤ) (x : (UDual v).X p) (y : (U v).X q),
      degCup p q (((gDual v).f p).hom x) (((g v).f q).hom y) = 0)
    (htUD : ∀ v k, Function.Injective (fun x : (UDual v).X k ↦ (Polynomial.X : polyR) • x))
    (y₀ : (selmerComplex resDual gDual).X 1) (a₀ : (selmerComplex resDual gDual).X 2)
    (hya : ((selmerComplex resDual gDual).d 1 2).hom y₀ = (Polynomial.X : polyR) • a₀)
    (ha₀_fst : selmerFst a₀ = 0)
    (z₀ : (selmerComplex res g).X 1) (b₀ : (selmerComplex res g).X 2)
    (hzb : ((selmerComplex res g).d 1 2).hom z₀ = (Polynomial.X : polyR) • b₀) :
    selmerHeightPairing resDual gDual res g degCup (fun _ ↦ degCup)
      (fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2) polyInv poly_hgl (fun _ ↦ poly_hgl)
      hresCup horth poly_hinv_d poly_hrec degCpx_cob3 Polynomial.X poly_ht1 htUD
      (fun _ ↦ poly_ht1) (degCpx_smul_inj 2 Polynomial.X polyX_smul_inj 4)
      (degCpx_cob3Quot Polynomial.X) (polySelmerH1 resDual gDual y₀ a₀ hya)
      (polySelmerH1 res g z₀ b₀ hzb) =
      ∑ v : Bool, Submodule.Quotient.mk (polyInv v
        (((polyE2.XIsoOfEq (by omega : (2 - 1 : ℤ) + (3 - 2) = 2)).hom.hom
          (degCup (2 - 1) (3 - 2) (selmerLam a₀ v) (((res v).f (3 - 2)).hom (selmerFst z₀)))) +
        (2 : ℤ).negOnePow • ((polyE2.XIsoOfEq (by omega : (2 : ℤ) + ((3 - 2) - 1) = 2)).hom.hom
          (degCup 2 ((3 - 2) - 1) (((gDual v).f 2).hom (selmerSnd a₀ v)) (selmerLam z₀ v))))) := by
  let cy := ((selmerComplex (fun v ↦ quotComplexMap (resDual v) (Polynomial.X : polyR))
    (fun v ↦ quotComplexMap (gDual v) (Polynomial.X : polyR))).moduleCatCyclesMk
      (quotSelmerFwd resDual gDual Polynomial.X 1 (quotMk y₀)) (1 + 1) (by simp)
      (quotSelmer_cycle_eq _ _ Polynomial.X y₀ a₀ hya))
  let cz := ((selmerComplex (fun v ↦ quotComplexMap (res v) (Polynomial.X : polyR))
    (fun v ↦ quotComplexMap (g v) (Polynomial.X : polyR))).moduleCatCyclesMk
      (quotSelmerFwd res g Polynomial.X 1 (quotMk z₀)) (1 + 1) (by simp)
      (quotSelmer_cycle_eq _ _ Polynomial.X z₀ b₀ hzb))
  change (selmerHeightPairing resDual gDual res g degCup (fun _ ↦ degCup)
    (fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2) polyInv poly_hgl (fun _ ↦ poly_hgl)
    hresCup horth poly_hinv_d poly_hrec degCpx_cob3 Polynomial.X poly_ht1 htUD
    (fun _ ↦ poly_ht1) (degCpx_smul_inj 2 Polynomial.X polyX_smul_inj 4)
    (degCpx_cob3Quot Polynomial.X))
    (((selmerComplex _ _).homologyπ 1).hom cy) (((selmerComplex _ _).homologyπ 1).hom cz) = _
  rw [selmerHeightPairing_apply]
  obtain ⟨ha₀, ha₀q⟩ := poly_ha0q resDual gDual y₀ a₀ htUD hya
  have hsb := selmerBockstein_homologyπ resDual gDual Polynomial.X poly_ht1 htUD
    (fun _ ↦ poly_ht1) 1 y₀ a₀ hya (quotSelmer_cycle_eq _ _ Polynomial.X y₀ a₀ hya) ha₀
    (by simpa using ha₀q)
  change (poitouTateSelmerPairing (fun v ↦ quotComplexMap (resDual v) (Polynomial.X : polyR))
    (fun v ↦ quotComplexMap (gDual v) (Polynomial.X : polyR))
    (fun v ↦ quotComplexMap (res v) (Polynomial.X : polyR))
    (fun v ↦ quotComplexMap (g v) (Polynomial.X : polyR))
    (fun p q ↦ quotCup (degCup p q) Polynomial.X) (fun _ p q ↦ quotCup (degCup p q) Polynomial.X)
    (fun _ ↦ quotComplexMap ((Polynomial.X : polyR) • 𝟙 polyE2) Polynomial.X)
    (quotInv polyInv Polynomial.X) (quot_hglobLeibniz degCup poly_hgl Polynomial.X)
    (quot_hlocLeibniz (fun _ ↦ degCup) (fun _ ↦ poly_hgl) Polynomial.X)
    (quot_hresCup resDual res degCup (fun _ ↦ degCup)
      (fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2) hresCup Polynomial.X)
    (quot_horth gDual g (fun _ ↦ degCup) horth Polynomial.X)
    (quot_hinv_d polyInv poly_hinv_d Polynomial.X)
    (quot_hrec (fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2) polyInv Polynomial.X
      (degCpx_smul_inj 2 Polynomial.X polyX_smul_inj 4) degCpx_cob3 poly_hrec)
    (degCpx_cob3Quot Polynomial.X) 2)
    ((selmerBockstein resDual gDual Polynomial.X poly_ht1 htUD (fun _ ↦ poly_ht1) 1).hom
      (((selmerComplex _ _).homologyπ 1).hom cy))
    (((selmerComplex _ _).homologyπ 1).hom cz) = _
  rw [hsb]
  have hpt := poitouTateSelmerPairing_homologyπ (R := polyR)
    (D := polyR ⧸ quotSubmodule polyR (Polynomial.X : polyR))
    (fun v ↦ quotComplexMap (resDual v) (Polynomial.X : polyR))
    (fun v ↦ quotComplexMap (gDual v) (Polynomial.X : polyR))
    (fun v ↦ quotComplexMap (res v) (Polynomial.X : polyR))
    (fun v ↦ quotComplexMap (g v) (Polynomial.X : polyR))
    (fun p q ↦ quotCup (degCup p q) Polynomial.X) (fun _ p q ↦ quotCup (degCup p q) Polynomial.X)
    (fun _ ↦ quotComplexMap ((Polynomial.X : polyR) • 𝟙 polyE2) Polynomial.X)
    (quotInv polyInv Polynomial.X) (quot_hglobLeibniz degCup poly_hgl Polynomial.X)
    (quot_hlocLeibniz (fun _ ↦ degCup) (fun _ ↦ poly_hgl) Polynomial.X)
    (quot_hresCup resDual res degCup (fun _ ↦ degCup)
      (fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2) hresCup Polynomial.X)
    (quot_horth gDual g (fun _ ↦ degCup) horth Polynomial.X)
    (quot_hinv_d polyInv poly_hinv_d Polynomial.X)
    (quot_hrec (fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2) polyInv Polynomial.X
      (degCpx_smul_inj 2 Polynomial.X polyX_smul_inj 4) degCpx_cob3 poly_hrec)
    (degCpx_cob3Quot Polynomial.X) 2
    (quotSelmerFwd resDual gDual Polynomial.X 2 (quotMk a₀)) (by simpa using ha₀q)
    (quotSelmerFwd res g Polynomial.X (3 - 2) (quotMk z₀))
    (by simpa using quotSelmer_cycle_eq res g Polynomial.X z₀ b₀ hzb)
    (0 : (quotComplex polyE2 (Polynomial.X : polyR)).X 2)
    (by
      rw [map_zero, selmerFst_quotSelmerFwd_quotMk, selmerFst_quotSelmerFwd_quotMk, ha₀_fst,
        quotCup_quotMk, map_zero, LinearMap.zero_apply, quot_castX_mk, map_zero]; rfl)
  refine hpt.trans ?_
  rw [poitouTateRaw_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [selmerLam_quotSelmerFwd_quotMk, selmerLam_quotSelmerFwd_quotMk,
    selmerFst_quotSelmerFwd_quotMk, selmerSnd_quotSelmerFwd_quotMk, quotMap_quotMk, quotMap_quotMk,
    quotCup_quotMk, quotCup_quotMk, quot_castX_mk, quot_castX_mk,
    show (2 : ℤ).negOnePow = 1 by decide, one_smul, one_smul, map_zero, add_zero, quotMk_add,
    quotInv_quotMk]

private noncomputable def polyPosUDual (v : Bool) : CochainComplex (ModuleCat.{0} polyR) ℤ :=
  if v then polyZ0 else polyC1
private noncomputable def polyPosU (v : Bool) : CochainComplex (ModuleCat.{0} polyR) ℤ :=
  if v then polyC1 else polyZ0
private noncomputable def polyPosResDual (v : Bool) : polyC1 ⟶ polyC1 :=
  if v then (Polynomial.X : polyR) • 𝟙 polyC1 else 𝟙 polyC1
private noncomputable def polyPosGDual (v : Bool) : polyPosUDual v ⟶ polyC1 :=
  if hv : v then 0 else eqToHom (by simp [polyPosUDual, hv])
private noncomputable def polyPosRes (v : Bool) : polyC1 ⟶ polyC1 :=
  if v then 𝟙 polyC1 else (Polynomial.X : polyR) • 𝟙 polyC1
private noncomputable def polyPosG (v : Bool) : polyPosU v ⟶ polyC1 :=
  if hv : v then eqToHom (by simp [polyPosU, hv]) else 0
private lemma polyPos_htUD (v : Bool) (k : ℤ) :
    Function.Injective (fun x : (polyPosUDual v).X k ↦ (Polynomial.X : polyR) • x) := by
  cases v <;> [exact poly_ht1 k; exact zeroCpx_smul_inj Polynomial.X k]
private lemma polyPos_hresCup (v : Bool) (p q : ℤ) (x : polyC1.X p) (y : polyC1.X q) :
    ((((Polynomial.X : polyR) • 𝟙 polyE2).f (p + q)).hom (degCup p q x y)) =
      degCup p q (((polyPosResDual v).f p).hom x) (((polyPosRes v).f q).hom y) := by
  by_cases hp : p = 1 <;> by_cases hq : q = 1
  · subst hp hq; cases v <;> simp [polyPosResDual, polyPosRes]
  all_goals dsimp only [degCup]; simp only [hp, hq, ↓reduceDIte, LinearMap.zero_apply, map_zero]
private lemma polyPos_horth (v : Bool) (p q : ℤ) (x : (polyPosUDual v).X p)
    (y : (polyPosU v).X q) :
    degCup p q (((polyPosGDual v).f p).hom x) (((polyPosG v).f q).hom y) = 0 := by
  cases v <;> simp [polyPosGDual, polyPosG]
private noncomputable def polyPosY0 : (selmerComplex polyPosResDual polyPosGDual).X 1 :=
  selmerMk polyPosResDual polyPosGDual (degCpxIn 1) (fun v ↦ if hv : v then 0 else
    (eqToHom (by simp [polyPosUDual, hv] : polyC1.X 1 = (polyPosUDual v).X 1)).hom (degCpxIn 1)) 0
private noncomputable def polyPosA0 : (selmerComplex polyPosResDual polyPosGDual).X 2 :=
  selmerMk polyPosResDual polyPosGDual 0 0 (fun v ↦ if v then -(degCpxIn 1) else 0)
private lemma polyPos_hya :
    ((selmerComplex polyPosResDual polyPosGDual).d 1 2).hom polyPosY0 =
      (Polynomial.X : polyR) • polyPosA0 := by
  refine selmerComplex_X_ext ?_ (funext fun v ↦ ?_) (funext fun v ↦ ?_)
  · rw [selmerFst_d (by omega) polyPosY0, degCpx_d_zero, selmerFst_smul]
    dsimp only [polyPosA0]; rw [selmerFst_selmerMk]; simp
  · rw [selmerSnd_d (by omega) polyPosY0 v]; cases v <;> dsimp [polyPosUDual]
    · exact @Subsingleton.elim _ (degCpx_subsingleton (by decide)) _ _
    · exact @Subsingleton.elim _ (zeroCpx_subsingleton polyR 2) _ _
  · rw [selmerLam_d (by omega) polyPosY0 v, castX_self, selmerLam_smul]
    dsimp only [polyPosY0, polyPosA0, polyPosResDual, polyPosGDual]
    simp only [selmerSnd_selmerMk, selmerFst_selmerMk, selmerLam_selmerMk]
    cases v
    · simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      exact poly_eqToHom_sub_id (rfl : polyPosUDual false = polyC1) _
    · simp only [↓reduceDIte, ↓reduceIte, smul_id_f_apply, smul_neg]; exact poly_zero_sub_smul
private noncomputable def polyPosY :
    selmerH (fun v ↦ quotComplexMap (polyPosResDual v) (Polynomial.X : polyR))
      (fun v ↦ quotComplexMap (polyPosGDual v) (Polynomial.X : polyR)) 1 :=
  polySelmerH1 polyPosResDual polyPosGDual polyPosY0 polyPosA0 polyPos_hya
private lemma polyPos_hy_lift :
    (HomologicalComplex.homologyMap (quotSqToQuotProj polyC1 (Polynomial.X : polyR)) 1).hom
        polyYtilde =
      (selmerToGlob (fun v ↦ quotComplexMap (polyPosResDual v) (Polynomial.X : polyR))
        (fun v ↦ quotComplexMap (polyPosGDual v) (Polynomial.X : polyR)) 1).hom polyPosY :=
  poly_ytilde_lift polyPosResDual polyPosGDual polyPosY0 polyPosA0 polyPos_hya rfl
private noncomputable def polyPosZ0 : (selmerComplex polyPosRes polyPosG).X 1 :=
  selmerMk polyPosRes polyPosG (degCpxIn 1) (fun v ↦ if hv : v then
    (eqToHom (by simp [polyPosU, hv] : polyC1.X 1 = (polyPosU v).X 1)).hom (degCpxIn 1) else 0) 0
private noncomputable def polyPosB0 : (selmerComplex polyPosRes polyPosG).X 2 :=
  selmerMk polyPosRes polyPosG 0 0 (fun v ↦ if v then 0 else -(degCpxIn 1))

private lemma polyPos_hzb :
    ((selmerComplex polyPosRes polyPosG).d 1 2).hom polyPosZ0 =
      (Polynomial.X : polyR) • polyPosB0 := by
  refine selmerComplex_X_ext ?_ (funext fun v ↦ ?_) (funext fun v ↦ ?_)
  · rw [selmerFst_d (by omega) polyPosZ0, degCpx_d_zero, selmerFst_smul]
    dsimp only [polyPosB0]; rw [selmerFst_selmerMk]; simp
  · rw [selmerSnd_d (by omega) polyPosZ0 v]; cases v <;> dsimp [polyPosU]
    · exact @Subsingleton.elim _ (zeroCpx_subsingleton polyR 2) _ _
    · exact @Subsingleton.elim _ (degCpx_subsingleton (by decide)) _ _
  · rw [selmerLam_d (by omega) polyPosZ0 v, castX_self, selmerLam_smul]
    dsimp only [polyPosZ0, polyPosB0, polyPosRes, polyPosG]
    simp only [selmerSnd_selmerMk, selmerFst_selmerMk, selmerLam_selmerMk]
    cases v
    · simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, smul_id_f_apply, smul_neg]
      exact poly_zero_sub_smul
    · simp only [↓reduceDIte, ↓reduceIte]
      exact poly_eqToHom_sub_id (rfl : polyPosU true = polyC1) _

private noncomputable def polyPosZ :
    selmerH (fun v ↦ quotComplexMap (polyPosRes v) (Polynomial.X : polyR))
      (fun v ↦ quotComplexMap (polyPosG v) (Polynomial.X : polyR)) 1 :=
  polySelmerH1 polyPosRes polyPosG polyPosZ0 polyPosB0 polyPos_hzb

private lemma polyPos_hp (v : Bool) (hv : v ≠ true) :
    Subsingleton ((quotComplex (polyPosU v) (Polynomial.X : polyR)).homology 1) := by
  cases v
  · exact subsingleton_homology_of_subsingleton_X _ 1 (by dsimp [polyPosU]; infer_instance)
  · exact absurd rfl hv

private lemma polyPos_hne :
    selmerHeightPairing polyPosResDual polyPosGDual polyPosRes polyPosG degCup (fun _ ↦ degCup)
      (fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2) polyInv poly_hgl (fun _ ↦ poly_hgl)
      polyPos_hresCup polyPos_horth poly_hinv_d poly_hrec degCpx_cob3 Polynomial.X poly_ht1
      polyPos_htUD (fun _ ↦ poly_ht1) (degCpx_smul_inj 2 Polynomial.X polyX_smul_inj 4)
      (degCpx_cob3Quot Polynomial.X) polyPosY polyPosZ ≠ 0 := by
  dsimp only [polyPosY, polyPosZ]
  rw [poly_pt_eval polyPosResDual polyPosGDual polyPosRes polyPosG polyPos_hresCup polyPos_horth
      polyPos_htUD polyPosY0 polyPosA0 polyPos_hya rfl polyPosZ0 polyPosB0 polyPos_hzb]
  simp only [Fintype.sum_bool, polyPosA0, polyPosZ0, polyPosRes, polyPosGDual,
    selmerFst_selmerMk, selmerSnd_selmerMk, selmerLam_selmerMk, castX_self, polyInv, ↓reduceIte,
    Bool.false_eq_true, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply,
    LinearMap.zero_apply, Pi.zero_apply, map_zero, show (2 : ℤ).negOnePow = 1 by decide,
    one_smul, add_zero, Int.reduceAdd, Int.reduceSub]
  have h11 : degCup (1 : ℤ) 1 (-(degCpxIn (1 : polyR))) (degCpxIn 1) = degCpxIn (-1) := by
    rw [degCup_one_one, map_neg, degCpxOut_in, neg_mul, one_mul]
  rw [h11, degCpxOut_in, show (Submodule.Quotient.mk (0 : polyR) :
      polyR ⧸ quotSubmodule polyR (Polynomial.X : polyR)) = 0 from rfl, add_zero]
  intro h; have h' : Submodule.Quotient.mk (-1 : polyR) = 0 := h
  rw [Submodule.Quotient.mk_neg, neg_eq_zero] at h'; exact poly_quot_one_ne_zero h'

/-- Positive witness over `ℤ[X]`: nontrivial `ℤ[X] ⧸ (X)`-valued `selmerHeightPairing`
satisfying `rubinStyle_single_place_formula` at `p = true` with `H¹(U false / X) = 0`. -/
theorem exists_nontrivial_rubinStyle_single_place_poly_int :
    let R := Polynomial ℤ
    ∃ (CglobDual Cglob Eglob : CochainComplex (ModuleCat.{0} R) ℤ)
      (UDual ClocDual U Cloc Eloc : Bool → CochainComplex (ModuleCat.{0} R) ℤ)
      (resDual : ∀ v : Bool, CglobDual ⟶ ClocDual v) (gDual : ∀ v : Bool, UDual v ⟶ ClocDual v)
      (res : ∀ v : Bool, Cglob ⟶ Cloc v) (g : ∀ v : Bool, U v ⟶ Cloc v)
      (cupGlob : ∀ p q : ℤ, CglobDual.X p →ₗ[R] Cglob.X q →ₗ[R] Eglob.X (p + q))
      (cupLoc : ∀ v p q, (ClocDual v).X p →ₗ[R] (Cloc v).X q →ₗ[R] (Eloc v).X (p + q))
      (resE : ∀ v : Bool, Eglob ⟶ Eloc v) (inv : ∀ v : Bool, (Eloc v).X 2 →ₗ[R] R)
      (hglobLeibniz hlocLeibniz hresCup horth hinv_d hrec hcob3 htGD htUD htLD htE4 hcob3Quot : _)
      (_ : ∀ v : Bool, v ≠ true → Subsingleton ((quotComplex (U v) Polynomial.X).homology 1))
      (y ytilde hy z : _),
      Nontrivial (R ⧸ quotSubmodule R (Polynomial.X : R)) ∧
      selmerHeightPairing resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz hlocLeibniz
        hresCup horth hinv_d hrec hcob3 Polynomial.X htGD htUD htLD htE4 hcob3Quot y z ≠ 0 ∧
      selmerHeightPairing resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz hlocLeibniz
        hresCup horth hinv_d hrec hcob3 Polynomial.X htGD htUD htLD htE4 hcob3Quot y z =
        -(localSingularPairing (fun v ↦ quotComplexMap (gDual v) Polynomial.X)
          (fun v ↦ quotComplexMap (g v) Polynomial.X)
          (fun v p q ↦ quotCup (cupLoc v p q) Polynomial.X) (quotInv inv Polynomial.X)
          (quot_hlocLeibniz cupLoc hlocLeibniz Polynomial.X)
          (quot_horth gDual g cupLoc horth Polynomial.X) (quot_hinv_d inv hinv_d Polynomial.X)
          true 1 (piComplexHomologyEquiv _ 1
            (bocksteinDeriv resDual gDual Polynomial.X htGD htUD htLD y ytilde hy) true)
          ((selmerToLocalCond (fun v ↦ quotComplexMap (res v) Polynomial.X)
            (fun v ↦ quotComplexMap (g v) Polynomial.X) true 1).hom z)) :=
  ⟨polyC1, polyC1, polyE2, polyPosUDual, fun _ ↦ polyC1, polyPosU, fun _ ↦ polyC1, fun _ ↦ polyE2,
    polyPosResDual, polyPosGDual, polyPosRes, polyPosG, degCup, fun _ ↦ degCup,
    fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2, polyInv, poly_hgl, fun _ ↦ poly_hgl,
    polyPos_hresCup, polyPos_horth, poly_hinv_d, poly_hrec, degCpx_cob3, poly_ht1, polyPos_htUD,
    fun _ ↦ poly_ht1, degCpx_smul_inj 2 Polynomial.X polyX_smul_inj 4,
    degCpx_cob3Quot Polynomial.X, polyPos_hp, polyPosY, polyYtilde, polyPos_hy_lift, polyPosZ,
    ⟨⟨Submodule.Quotient.mk (1 : Polynomial ℤ), 0, poly_quot_one_ne_zero⟩⟩, polyPos_hne,
    rubinStyle_single_place_formula polyPosResDual polyPosGDual polyPosRes polyPosG degCup
      (fun _ ↦ degCup) (fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2) polyInv poly_hgl
      (fun _ ↦ poly_hgl) polyPos_hresCup polyPos_horth poly_hinv_d poly_hrec degCpx_cob3
      Polynomial.X poly_ht1 polyPos_htUD (fun _ ↦ poly_ht1)
      (degCpx_smul_inj 2 Polynomial.X polyX_smul_inj 4) (degCpx_cob3Quot Polynomial.X) true
      polyPos_hp polyPosY polyYtilde polyPos_hy_lift polyPosZ⟩

private noncomputable def polyNegResDual (_ : Bool) : polyC1 ⟶ polyC1 :=
  (Polynomial.X : polyR) • 𝟙 polyC1
private noncomputable def polyNegGDual (_ : Bool) : polyZ0 ⟶ polyC1 := 0
private noncomputable def polyNegRes (_ : Bool) : polyC1 ⟶ polyC1 := 𝟙 polyC1
private noncomputable def polyNegG (_ : Bool) : polyC1 ⟶ polyC1 := 𝟙 polyC1
private lemma polyNeg_hresCup (v : Bool) (p q : ℤ) (x : polyC1.X p) (y : polyC1.X q) :
    ((((Polynomial.X : polyR) • 𝟙 polyE2).f (p + q)).hom (degCup p q x y)) =
      degCup p q (((polyNegResDual v).f p).hom x) (((polyNegRes v).f q).hom y) := by
  by_cases hp : p = 1 <;> by_cases hq : q = 1
  · subst hp hq; simp [polyNegResDual, polyNegRes]
  all_goals dsimp only [degCup]; simp only [hp, hq, ↓reduceDIte, LinearMap.zero_apply, map_zero]
private lemma polyNeg_horth (v : Bool) (p q : ℤ) (x : polyZ0.X p) (y : polyC1.X q) :
    degCup p q (((polyNegGDual v).f p).hom x) (((polyNegG v).f q).hom y) = 0 := by
  simp [polyNegGDual]
private noncomputable def polyNegY0 : (selmerComplex polyNegResDual polyNegGDual).X 1 :=
  selmerMk polyNegResDual polyNegGDual (degCpxIn 1) 0 0
private noncomputable def polyNegA0 : (selmerComplex polyNegResDual polyNegGDual).X 2 :=
  selmerMk polyNegResDual polyNegGDual 0 0 (fun _ ↦ -(degCpxIn 1))
private lemma polyNeg_hya :
    ((selmerComplex polyNegResDual polyNegGDual).d 1 2).hom polyNegY0 =
      (Polynomial.X : polyR) • polyNegA0 := by
  refine selmerComplex_X_ext ?_ (funext fun _ ↦ Subsingleton.elim _ _) ?_
  · rw [selmerFst_d (by omega) polyNegY0, degCpx_d_zero, selmerFst_smul]
    dsimp only [polyNegA0]; rw [selmerFst_selmerMk]; simp
  · funext v; rw [selmerLam_d (by omega) polyNegY0 v, castX_self, selmerLam_smul]
    dsimp only [polyNegY0, polyNegA0, polyNegResDual, polyNegGDual]
    simp only [selmerSnd_selmerMk, selmerFst_selmerMk, selmerLam_selmerMk, smul_id_f_apply,
      smul_neg]; exact poly_zero_sub_smul
private noncomputable def polyNegY :
    selmerH (fun v ↦ quotComplexMap (polyNegResDual v) (Polynomial.X : polyR))
      (fun v ↦ quotComplexMap (polyNegGDual v) (Polynomial.X : polyR)) 1 :=
  polySelmerH1 polyNegResDual polyNegGDual polyNegY0 polyNegA0 polyNeg_hya
private lemma polyNeg_hy_lift :
    (HomologicalComplex.homologyMap (quotSqToQuotProj polyC1 (Polynomial.X : polyR)) 1).hom
        polyYtilde =
      (selmerToGlob (fun v ↦ quotComplexMap (polyNegResDual v) (Polynomial.X : polyR))
        (fun v ↦ quotComplexMap (polyNegGDual v) (Polynomial.X : polyR)) 1).hom polyNegY :=
  poly_ytilde_lift polyNegResDual polyNegGDual polyNegY0 polyNegA0 polyNeg_hya rfl
private noncomputable def polyNegZ0 : (selmerComplex polyNegRes polyNegG).X 1 :=
  selmerMk polyNegRes polyNegG (degCpxIn 1) (fun _ ↦ degCpxIn 1) 0
private lemma polyNeg_hz0 : ((selmerComplex polyNegRes polyNegG).d 1 2).hom polyNegZ0 = 0 := by
  change ((selmerComplex polyNegRes polyNegG).d 1 (1 + 1)).hom polyNegZ0 = 0
  rw [selmerComplex_d_eq_zero_iff]; exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ (sub_zero _).symm⟩
private noncomputable def polyNegZ :
    selmerH (fun v ↦ quotComplexMap (polyNegRes v) (Polynomial.X : polyR))
      (fun v ↦ quotComplexMap (polyNegG v) (Polynomial.X : polyR)) 1 :=
  polySelmerH1 polyNegRes polyNegG polyNegZ0 0 (by rw [polyNeg_hz0, smul_zero])

private lemma polyNeg_hne :
    selmerHeightPairing polyNegResDual polyNegGDual polyNegRes polyNegG degCup (fun _ ↦ degCup)
      (fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2) polyInv poly_hgl (fun _ ↦ poly_hgl)
      polyNeg_hresCup polyNeg_horth poly_hinv_d poly_hrec degCpx_cob3 Polynomial.X poly_ht1
      (fun _ ↦ zeroCpx_smul_inj Polynomial.X) (fun _ ↦ poly_ht1)
      (degCpx_smul_inj 2 Polynomial.X polyX_smul_inj 4) (degCpx_cob3Quot Polynomial.X)
      polyNegY polyNegZ ≠
      -(localSingularPairing (fun v ↦ quotComplexMap (polyNegGDual v) (Polynomial.X : polyR))
        (fun v ↦ quotComplexMap (polyNegG v) (Polynomial.X : polyR))
        (fun _ p q ↦ quotCup (degCup p q) Polynomial.X) (quotInv polyInv Polynomial.X)
        (quot_hlocLeibniz (fun _ ↦ degCup) (fun _ ↦ poly_hgl) Polynomial.X)
        (quot_horth polyNegGDual polyNegG (fun _ ↦ degCup) polyNeg_horth Polynomial.X)
        (quot_hinv_d polyInv poly_hinv_d Polynomial.X) true 1
        (piComplexHomologyEquiv _ 1 (bocksteinDeriv polyNegResDual polyNegGDual Polynomial.X
          poly_ht1 (fun _ ↦ zeroCpx_smul_inj Polynomial.X) (fun _ ↦ poly_ht1) polyNegY polyYtilde
          polyNeg_hy_lift) true)
        ((selmerToLocalCond (fun v ↦ quotComplexMap (polyNegRes v) (Polynomial.X : polyR))
          (fun v ↦ quotComplexMap (polyNegG v) (Polynomial.X : polyR)) true 1).hom polyNegZ)) := by
  have hht : selmerHeightPairing polyNegResDual polyNegGDual polyNegRes polyNegG degCup
      (fun _ ↦ degCup) (fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2) polyInv poly_hgl
      (fun _ ↦ poly_hgl) polyNeg_hresCup polyNeg_horth poly_hinv_d poly_hrec degCpx_cob3
      Polynomial.X poly_ht1 (fun _ ↦ zeroCpx_smul_inj Polynomial.X) (fun _ ↦ poly_ht1)
      (degCpx_smul_inj 2 Polynomial.X polyX_smul_inj 4) (degCpx_cob3Quot Polynomial.X)
      polyNegY polyNegZ = 0 := by
    dsimp only [polyNegY, polyNegZ]
    rw [poly_pt_eval polyNegResDual polyNegGDual polyNegRes polyNegG polyNeg_hresCup polyNeg_horth
        (fun _ ↦ zeroCpx_smul_inj Polynomial.X) polyNegY0 polyNegA0 polyNeg_hya rfl polyNegZ0 0
        (by rw [polyNeg_hz0, smul_zero])]
    simp only [Fintype.sum_bool, polyNegA0, polyNegZ0, polyNegRes, polyNegGDual,
      selmerFst_selmerMk, selmerSnd_selmerMk, selmerLam_selmerMk, castX_self, polyInv,
      HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero,
      HomologicalComplex.zero_f, LinearMap.zero_apply, map_zero, Int.reduceAdd, Int.reduceSub]; simp
  let Kq := piComplex
    (fun v ↦ singularQuotientComplex (quotComplexMap (polyNegGDual v) (Polynomial.X : polyR)))
  let dz_c : Kq.X 1 := fun v ↦
    singMk (quotComplexMap (polyNegGDual v) (Polynomial.X : polyR)) 0 (quotMk (degCpxIn 1))
  have hdz_c : (Kq.d 1 2).hom dz_c = 0 := funext fun v ↦ by
    change ((singularQuotientComplex (quotComplexMap (polyNegGDual v) (Polynomial.X : polyR))).d
      1 (1 + 1)).hom (dz_c v) = 0
    rw [singularQuotientComplex_d_apply]; refine singularQuotient_X_ext ?_ ?_
    · rw [singFst_singMk]; dsimp only [dz_c]; rw [singFst_singMk, map_zero, neg_zero]; rfl
    · rw [singSnd_singMk]; dsimp only [dz_c]
      rw [singFst_singMk, singSnd_singMk, map_zero, neg_zero, zero_add, degCpx_quot_d_zero]; rfl
  let Dz := (Kq.homologyπ 1).hom (Kq.moduleCatCyclesMk dz_c 2 (by simp) hdz_c)
  have hsub0 : Subsingleton ((singularQuotientComplex
      (quotComplexMap (polyNegGDual true) (Polynomial.X : polyR))).homology 0) :=
    subsingleton_homology_of_subsingleton_X _ 0 ⟨fun a b ↦ by
      obtain ⟨v₁, hv₁⟩ := Submodule.Quotient.mk_surjective _ (singSnd a)
      obtain ⟨v₂, hv₂⟩ := Submodule.Quotient.mk_surjective _ (singSnd b)
      exact singularQuotient_X_ext (Subsingleton.elim _ _) (by
        rw [← hv₁, ← hv₂, @Subsingleton.elim _ (degCpx_subsingleton (by decide)) v₁ v₂])⟩
  have hsq : (HomologicalComplex.homologyMap
      (singularQuotientToSq polyNegGDual (Polynomial.X : polyR)) 1).hom Dz =
      (globToSingular (fun v ↦ quotComplexMap (polyNegResDual v) ((Polynomial.X : polyR) ^ 2))
        (fun v ↦ quotComplexMap (polyNegGDual v) ((Polynomial.X : polyR) ^ 2)) 1).hom
        polyYtilde := by
    have hyt : polyYtilde = ((quotComplex polyC1 ((Polynomial.X : polyR) ^ 2)).homologyπ 1).hom
        ((quotComplex polyC1 ((Polynomial.X : polyR) ^ 2)).moduleCatCyclesMk (quotMk (degCpxIn 1))
          (1 + 1) (by simp)
          (degCpx_quot_d_zero 1 polyR ((Polynomial.X : polyR) ^ 2) 1 (1 + 1) _)) := rfl
    have hglob := globToSingular_homologyπ
      (fun v ↦ quotComplexMap (polyNegResDual v) ((Polynomial.X : polyR) ^ 2))
      (fun v ↦ quotComplexMap (polyNegGDual v) ((Polynomial.X : polyR) ^ 2)) 1
      (quotMk (degCpxIn 1)) (degCpx_quot_d_zero 1 polyR ((Polynomial.X : polyR) ^ 2) 1 (1 + 1) _)
      (by rw [HomologicalComplex.Hom.comm_apply, degCpx_quot_d_zero, map_zero])
    dsimp only [Dz]; rw [hyt, HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk, hglob]
    congr 1; apply (piComplex _).moduleCat_iCycles_injective 1
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.iCycles_moduleCatCyclesMk]
    funext v; rw [singularQuotientToSq_f_apply, globToSingularChain_f_apply]
    refine singularQuotient_X_ext
      (by dsimp only [dz_c]; rw [singFst_singMk, singFst_singMk, map_zero, singFst_singMk]) ?_
    rw [singSnd_singMk, singSnd_singMk, singSnd_singMk, quotToQuotSqIn_f_apply, quotMap_quotMk,
      polyNegResDual, smul_id_f_apply]
  have hbd := bocksteinDeriv_eq_of_subsingleton_h0 polyNegGDual Polynomial.X true
    (zeroCpx_smul_inj Polynomial.X) poly_ht1 hsub0
    ((bocksteinDeriv_spec polyNegResDual polyNegGDual Polynomial.X poly_ht1
      (fun _ ↦ zeroCpx_smul_inj Polynomial.X) (fun _ ↦ poly_ht1) polyNegY polyYtilde
      polyNeg_hy_lift).1.trans hsq.symm)
  have heq : -(localSingularPairing
      (fun v ↦ quotComplexMap (polyNegGDual v) (Polynomial.X : polyR))
      (fun v ↦ quotComplexMap (polyNegG v) (Polynomial.X : polyR))
      (fun _ p q ↦ quotCup (degCup p q) Polynomial.X) (quotInv polyInv Polynomial.X)
      (quot_hlocLeibniz (fun _ ↦ degCup) (fun _ ↦ poly_hgl) Polynomial.X)
      (quot_horth polyNegGDual polyNegG (fun _ ↦ degCup) polyNeg_horth Polynomial.X)
      (quot_hinv_d polyInv poly_hinv_d Polynomial.X) true 1 (piComplexHomologyEquiv _ 1 Dz true)
      ((selmerToLocalCond _ _ true 1).hom polyNegZ)) = Submodule.Quotient.mk (-1 : polyR) := by
    dsimp only [Dz, polyNegZ, polySelmerH1]
    rw [piComplexHomologyEquiv_apply, HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
      selmerToLocalCond_homologyπ]
    let dz_true : (singularQuotientComplex (quotComplexMap (polyNegGDual true)
        (Polynomial.X : polyR))).X 1 :=
      singMk (quotComplexMap (polyNegGDual true) (Polynomial.X : polyR)) 0 (quotMk (degCpxIn 1))
    have hdz_true : ((singularQuotientComplex (quotComplexMap (polyNegGDual true)
        (Polynomial.X : polyR))).d 1 (1 + 1)).hom dz_true = 0 := by
      rw [singularQuotientComplex_d_eq_zero_iff]
      exact ⟨map_zero _, by rw [singSnd_singMk, singFst_singMk, degCpx_quot_d_zero, map_zero]⟩
    have hzv : ((quotComplex polyC1 (Polynomial.X : polyR)).homologyπ 1).hom
        ((quotComplex polyC1 Polynomial.X).moduleCatCyclesMk (selmerSnd (quotSelmerFwd polyNegRes
          polyNegG Polynomial.X 1 (quotMk polyNegZ0)) true) (1 + 1) (by simp)
          (degCpx_quot_d_zero 1 polyR Polynomial.X 1 (1 + 1) _)) =
        ((quotComplex polyC1 (Polynomial.X : polyR)).homologyπ (2 - 1)).hom
          ((quotComplex polyC1 Polynomial.X).moduleCatCyclesMk (quotMk (degCpxIn 1))
            (2 - 1 + 1) (by simp) (degCpx_quot_d_zero 1 polyR Polynomial.X _ _ _)) := rfl
    rw [show (((singularQuotientComplex (quotComplexMap (polyNegGDual true)
        (Polynomial.X : polyR))).homologyπ 1).hom ((singularQuotientComplex _).moduleCatCyclesMk
          (((piComplexProj _ true).f 1).hom dz_c) 2 (by simp) hdz_true)) =
        ((singularQuotientComplex _).homologyπ 1).hom ((singularQuotientComplex _).moduleCatCyclesMk
          dz_true (1 + 1) (by simp) hdz_true) from rfl, hzv, localSingularPairing_homologyπ]
    simp only [dz_true, singSnd_singMk, quotMap_quotMk, polyNegG, quotCup_quotMk, castX_self,
      HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
    change -(quotInv polyInv Polynomial.X true
      (quotMk (degCup 1 1 (degCpxIn (1 : polyR)) (degCpxIn 1)))) = _
    rw [quotInv_quotMk, degCup_one_one, degCpxOut_in, mul_one]; simp [polyInv, degCpxOut_in]
  rw [hht, hbd, heq]; intro h; apply poly_quot_one_ne_zero
  have h' : Submodule.Quotient.mk (-1 : polyR) = 0 := h.symm
  rwa [Submodule.Quotient.mk_neg, neg_eq_zero] at h'

/-- Negative witness over `ℤ[X]`: failure of `rubinStyle_single_place_formula` at `p = true` when
`H¹(U false / X)` is nontrivial. -/
theorem exists_not_rubinStyle_single_place_poly_int :
    let R := Polynomial ℤ
    ∃ (CglobDual Cglob Eglob : CochainComplex (ModuleCat.{0} R) ℤ)
      (UDual ClocDual U Cloc Eloc : Bool → CochainComplex (ModuleCat.{0} R) ℤ)
      (resDual : ∀ v : Bool, CglobDual ⟶ ClocDual v) (gDual : ∀ v : Bool, UDual v ⟶ ClocDual v)
      (res : ∀ v : Bool, Cglob ⟶ Cloc v) (g : ∀ v : Bool, U v ⟶ Cloc v)
      (cupGlob : ∀ p q : ℤ, CglobDual.X p →ₗ[R] Cglob.X q →ₗ[R] Eglob.X (p + q))
      (cupLoc : ∀ v p q, (ClocDual v).X p →ₗ[R] (Cloc v).X q →ₗ[R] (Eloc v).X (p + q))
      (resE : ∀ v : Bool, Eglob ⟶ Eloc v) (inv : ∀ v : Bool, (Eloc v).X 2 →ₗ[R] R)
      (hglobLeibniz hlocLeibniz hresCup horth hinv_d hrec hcob3 htGD htUD htLD htE4 hcob3Quot : _)
      (y ytilde hy z : _),
      Nontrivial ((quotComplex (U false) Polynomial.X).homology 1) ∧
      selmerHeightPairing resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz hlocLeibniz
        hresCup horth hinv_d hrec hcob3 Polynomial.X htGD htUD htLD htE4 hcob3Quot y z ≠
        -(localSingularPairing (fun v ↦ quotComplexMap (gDual v) Polynomial.X)
          (fun v ↦ quotComplexMap (g v) Polynomial.X)
          (fun v p q ↦ quotCup (cupLoc v p q) Polynomial.X) (quotInv inv Polynomial.X)
          (quot_hlocLeibniz cupLoc hlocLeibniz Polynomial.X)
          (quot_horth gDual g cupLoc horth Polynomial.X) (quot_hinv_d inv hinv_d Polynomial.X)
          true 1 (piComplexHomologyEquiv _ 1
            (bocksteinDeriv resDual gDual Polynomial.X htGD htUD htLD y ytilde hy) true)
          ((selmerToLocalCond (fun v ↦ quotComplexMap (res v) Polynomial.X)
            (fun v ↦ quotComplexMap (g v) Polynomial.X) true 1).hom z)) :=
  ⟨polyC1, polyC1, polyE2, fun _ ↦ polyZ0, fun _ ↦ polyC1, fun _ ↦ polyC1, fun _ ↦ polyC1,
    fun _ ↦ polyE2, polyNegResDual, polyNegGDual, polyNegRes, polyNegG, degCup, fun _ ↦ degCup,
    fun _ ↦ (Polynomial.X : polyR) • 𝟙 polyE2, polyInv, poly_hgl, fun _ ↦ poly_hgl,
    polyNeg_hresCup, polyNeg_horth, poly_hinv_d, poly_hrec, degCpx_cob3, poly_ht1,
    fun _ ↦ zeroCpx_smul_inj Polynomial.X, fun _ ↦ poly_ht1,
    degCpx_smul_inj 2 Polynomial.X polyX_smul_inj 4, degCpx_cob3Quot Polynomial.X, polyNegY,
    polyYtilde, polyNeg_hy_lift, polyNegZ, poly_h1_nontriv, polyNeg_hne⟩

end Witnesses

end NumberTheory
