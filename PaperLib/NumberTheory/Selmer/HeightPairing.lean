module

public import PaperLib.NumberTheory.Selmer.Complex
public import Mathlib.Algebra.Field.NegOnePow
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

/-!
# Poitou–Tate Selmer Pairings and Nekovář Height Pairings

This module develops global Poitou–Tate Selmer pairings and Nekovář's height pairing via Bockstein
homomorphisms on top of `PaperLib.NumberTheory.Selmer.Complex`:

1. **Descended Leibniz, compatibility, and reciprocity lemmas (`PoitouTateCore`)**:
   * `NumberTheory.cup_three_cocycle_d`, `NumberTheory.quot_hglobLeibniz`,
     `NumberTheory.quot_hlocLeibniz`, `NumberTheory.quot_hresCup`, `NumberTheory.quot_horth`,
     `NumberTheory.quot_hinv_d`, `NumberTheory.quot_hrec`.
2. **Poitou–Tate Selmer pairings and Nekovář height pairings (`PoitouTateSetup`)**:
   * `NumberTheory.poitouTateRaw`, `NumberTheory.poitouTateRaw_coboundary_indep`,
     `NumberTheory.poitouTateSelmerPairing`, `NumberTheory.poitouTateSelmerPairing_homologyπ`:
     global Selmer pairing `R^iΓ(C_dual) →ₗ[R] R^{3-i}Γ(C) →ₗ[R] D` under local Leibniz,
     cup-product compatibility, local orthogonality, and global reciprocity.
   * `NumberTheory.selmerHeightPairing`, `NumberTheory.poitouTateSelmerPairing_bockstein_adj`,
     `NumberTheory.selmerHeightPairing_adj`: Nekovář's height pairing and Bockstein adjunction
     `⟨β y, z⟩ + (-1)^i ⟨y, β z⟩ = 0` in `D ⧸ t D`.
3. **Concrete `[Nontrivial]` witnesses (`Witnesses`)**:
   * `NumberTheory.exists_nontrivial_selmer_complex_int`,
     `NumberTheory.exists_nontrivial_poitouTateSelmerPairing_quotPoly`,
     `NumberTheory.exists_not_selmer_smul_injective_quotPoly`,
     `NumberTheory.exists_not_selmerToGlob_injective_int`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace NumberTheory

universe u v

section PairingsAndHeights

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

private lemma smul_u_comm {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    (t : R) (u : ℤˣ) (x : M) : t • (u • x) = u • (t • x) := by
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
        (K.moduleCatCyclesMk ((K.XIsoOfEq h).hom.hom x) (b + 1) (by simp) hx') := by
  subst h; rfl

private lemma hom_comm_apply {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ L) (i j : ℤ) (x : K.X i) :
    (L.d i j).hom ((φ.f i).hom x) = (φ.f j).hom ((K.d i j).hom x) :=
  HomologicalComplex.Hom.comm_apply φ i j x

private lemma quotMk_d {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℤ} {t : R}
    {i j : ℤ} (x : K.X i) :
    ((quotComplex K t).d i j).hom (quotMk x : (quotComplex K t).X i) =
      quotMk ((K.d i j).hom x) := rfl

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

private lemma quotMk_u_smul {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
    {t : R} {i : ℤ} (u : ℤˣ) (x : K.X i) :
    u • (quotMk x : (quotComplex K t).X i) = quotMk (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private lemma quot_u_smul_mk {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (t : R) (u : ℤˣ) (x : M) :
    u • (Submodule.Quotient.mk x : M ⧸ quotSubmodule M t) = Submodule.Quotient.mk (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma quotMap_quotMk {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ L) (t : R) {i : ℤ} (x : K.X i) :
    ((quotComplexMap φ t).f i).hom (quotMk x) = quotMk ((φ.f i).hom x) := rfl

private lemma selmerComplex_d_pred_lam {R : Type u} [Ring R] {ι : Type}
    {Cglob : CochainComplex (ModuleCat.{v} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) {k j : ℤ} (hkj : j = k + 1)
    (b : (selmerComplex res g).X k) (v : ι) :
    selmerLam (((selmerComplex res g).d k j).hom b) v =
      ((Cloc v).XIsoOfEq (by omega : k = j - 1)).hom.hom
        (((g v).f k).hom (selmerSnd b v) - ((res v).f k).hom (selmerFst b) -
          ((Cloc v).d (k - 1) k).hom (selmerLam b v)) :=
  selmerLam_d hkj b v

private lemma selmerFst_castX {R : Type u} [Ring R] {ι : Type}
    {Cglob : CochainComplex (ModuleCat.{v} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) {a b : ℤ} (h : a = b)
    (x : (selmerComplex res g).X a) :
    selmerFst (((selmerComplex res g).XIsoOfEq h).hom.hom x) = (Cglob.XIsoOfEq h).hom.hom
      (selmerFst x) := by subst h; rfl

private lemma selmerLam_castX {R : Type u} [Ring R] {ι : Type}
    {Cglob : CochainComplex (ModuleCat.{v} R) ℤ} {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) {a b : ℤ} (h : a = b)
    (x : (selmerComplex res g).X a) (v : ι) :
    selmerLam (((selmerComplex res g).XIsoOfEq h).hom.hom x) v =
      ((Cloc v).XIsoOfEq (by omega : a - 1 = b - 1)).hom.hom (selmerLam x v) := by subst h; rfl

section PoitouTateCore

variable {R : Type u} [CommRing R] {ι : Type}
  {CglobDual Cglob Eglob : CochainComplex (ModuleCat.{v} R) ℤ}
  {UDual ClocDual U Cloc Eloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
  {D : Type v} [AddCommGroup D] [Module R D]

/-- Degree-`3` cup product of two global cocycles is a cocycle under the Leibniz rule. -/
theorem cup_three_cocycle_d
    (cupGlob : ∀ p q : ℤ, CglobDual.X p →ₗ[R] Cglob.X q →ₗ[R] Eglob.X (p + q))
    (hglobLeibniz : ∀ (p q : ℤ) (x : CglobDual.X p) (y : Cglob.X q),
      (Eglob.d (p + q) (p + q + 1)).hom (cupGlob p q x y) =
        (Eglob.XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
          (cupGlob (p + 1) q ((CglobDual.d p (p + 1)).hom x) y) +
        p.negOnePow • (Eglob.XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
          (cupGlob p (q + 1) x ((Cglob.d q (q + 1)).hom y)))
    {i : ℤ} {y : CglobDual.X i} {z : Cglob.X (3 - i)}
    (hy : (CglobDual.d i (i + 1)).hom y = 0) (hz : (Cglob.d (3 - i) (3 - i + 1)).hom z = 0) :
    (Eglob.d 3 4).hom ((Eglob.XIsoOfEq (by omega : i + (3 - i) = 3)).hom.hom
      (cupGlob i (3 - i) y z)) = 0 := by
  rw [castX_d, ← d_castX Eglob (by omega : i + (3 - i) + 1 = 4), hglobLeibniz, hy, hz,
    map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero, smul_zero, add_zero, map_zero]

/-- Descend the global Leibniz rule modulo `t`. -/
theorem quot_hglobLeibniz
    (cupGlob : ∀ p q : ℤ, CglobDual.X p →ₗ[R] Cglob.X q →ₗ[R] Eglob.X (p + q))
    (hglobLeibniz : ∀ (p q : ℤ) (x : CglobDual.X p) (y : Cglob.X q),
      (Eglob.d (p + q) (p + q + 1)).hom (cupGlob p q x y) =
        (Eglob.XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
          (cupGlob (p + 1) q ((CglobDual.d p (p + 1)).hom x) y) +
        p.negOnePow • (Eglob.XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
          (cupGlob p (q + 1) x ((Cglob.d q (q + 1)).hom y)))
    (t : R) (p q : ℤ) (x : (quotComplex CglobDual t).X p) (y : (quotComplex Cglob t).X q) :
    ((quotComplex Eglob t).d (p + q) (p + q + 1)).hom (quotCup (cupGlob p q) t x y) =
      ((quotComplex Eglob t).XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
        (quotCup (cupGlob (p + 1) q) t (((quotComplex CglobDual t).d p (p + 1)).hom x) y) +
      p.negOnePow • ((quotComplex Eglob t).XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
        (quotCup (cupGlob p (q + 1)) t x (((quotComplex Cglob t).d q (q + 1)).hom y)) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [quotCup_quotMk, quotMk_d, quotMk_d, quotMk_d, quotCup_quotMk, quotCup_quotMk,
    quot_castX_mk, quot_castX_mk, quotMk_u_smul, quotMk_add]
  exact congrArg quotMk (hglobLeibniz p q x y)

/-- Descend the local Leibniz rule modulo `t`. -/
theorem quot_hlocLeibniz
    (cupLoc : ∀ (v : ι) (p q : ℤ),
      (ClocDual v).X p →ₗ[R] (Cloc v).X q →ₗ[R] (Eloc v).X (p + q))
    (hlocLeibniz : ∀ (v : ι) (p q : ℤ) (x : (ClocDual v).X p) (y : (Cloc v).X q),
      ((Eloc v).d (p + q) (p + q + 1)).hom (cupLoc v p q x y) =
        ((Eloc v).XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
          (cupLoc v (p + 1) q (((ClocDual v).d p (p + 1)).hom x) y) +
        p.negOnePow • ((Eloc v).XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
          (cupLoc v p (q + 1) x (((Cloc v).d q (q + 1)).hom y)))
    (t : R) (v : ι) (p q : ℤ) (x : (quotComplex (ClocDual v) t).X p)
    (y : (quotComplex (Cloc v) t).X q) :
    ((quotComplex (Eloc v) t).d (p + q) (p + q + 1)).hom (quotCup (cupLoc v p q) t x y) =
      ((quotComplex (Eloc v) t).XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
        (quotCup (cupLoc v (p + 1) q) t
          (((quotComplex (ClocDual v) t).d p (p + 1)).hom x) y) +
      p.negOnePow • ((quotComplex (Eloc v) t).XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
        (quotCup (cupLoc v p (q + 1)) t x (((quotComplex (Cloc v) t).d q (q + 1)).hom y)) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [quotCup_quotMk, quotMk_d, quotMk_d, quotMk_d, quotCup_quotMk, quotCup_quotMk,
    quot_castX_mk, quot_castX_mk, quotMk_u_smul, quotMk_add]
  exact congrArg quotMk (hlocLeibniz v p q x y)

/-- Descend cup-product restriction compatibility modulo `t`. -/
theorem quot_hresCup (resDual : ∀ v : ι, CglobDual ⟶ ClocDual v)
    (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (cupGlob : ∀ p q : ℤ, CglobDual.X p →ₗ[R] Cglob.X q →ₗ[R] Eglob.X (p + q))
    (cupLoc : ∀ (v : ι) (p q : ℤ),
      (ClocDual v).X p →ₗ[R] (Cloc v).X q →ₗ[R] (Eloc v).X (p + q))
    (resE : ∀ v : ι, Eglob ⟶ Eloc v)
    (hresCup : ∀ (v : ι) (p q : ℤ) (x : CglobDual.X p) (y : Cglob.X q),
      ((resE v).f (p + q)).hom (cupGlob p q x y) =
        cupLoc v p q (((resDual v).f p).hom x) (((res v).f q).hom y))
    (t : R) (v : ι) (p q : ℤ) (x : (quotComplex CglobDual t).X p)
    (y : (quotComplex Cglob t).X q) :
    ((quotComplexMap (resE v) t).f (p + q)).hom (quotCup (cupGlob p q) t x y) =
      quotCup (cupLoc v p q) t (((quotComplexMap (resDual v) t).f p).hom x)
        (((quotComplexMap (res v) t).f q).hom y) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [quotCup_quotMk, quotMap_quotMk, quotMap_quotMk, quotMap_quotMk, quotCup_quotMk]
  exact congrArg quotMk (hresCup v p q x y)

/-- Descend local orthogonality modulo `t`. -/
theorem quot_horth (gDual : ∀ v : ι, UDual v ⟶ ClocDual v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (cupLoc : ∀ (v : ι) (p q : ℤ),
      (ClocDual v).X p →ₗ[R] (Cloc v).X q →ₗ[R] (Eloc v).X (p + q))
    (horth : ∀ (v : ι) (p q : ℤ) (x : (UDual v).X p) (y : (U v).X q),
      cupLoc v p q (((gDual v).f p).hom x) (((g v).f q).hom y) = 0)
    (t : R) (v : ι) (p q : ℤ) (x : (quotComplex (UDual v) t).X p)
    (y : (quotComplex (U v) t).X q) :
    quotCup (cupLoc v p q) t (((quotComplexMap (gDual v) t).f p).hom x)
      (((quotComplexMap (g v) t).f q).hom y) = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [quotMap_quotMk, quotMap_quotMk, quotCup_quotMk, horth]; rfl

/-- Descend coboundary vanishing of local invariants modulo `t`. -/
theorem quot_hinv_d (inv : ∀ v : ι, (Eloc v).X 2 →ₗ[R] D)
    (hinv_d : ∀ (v : ι) (b : (Eloc v).X 1), inv v (((Eloc v).d 1 2).hom b) = 0)
    (t : R) (v : ι) (b : (quotComplex (Eloc v) t).X 1) :
    quotInv inv t v (((quotComplex (Eloc v) t).d 1 2).hom b) = 0 := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [quotMk_d, quotInv_quotMk, hinv_d, Submodule.Quotient.mk_zero]

/-- Descend global reciprocity modulo `t` under `t`-injectivity on `Eglob.X 4` and
`H^3(Eglob) = 0`. -/
theorem quot_hrec [Fintype ι] (resE : ∀ v : ι, Eglob ⟶ Eloc v)
    (inv : ∀ v : ι, (Eloc v).X 2 →ₗ[R] D) (t : R)
    (htE4 : Function.Injective (fun x : Eglob.X 4 ↦ t • x))
    (hcob3 : ∀ c : Eglob.X 3, (Eglob.d 3 4).hom c = 0 → ∃ b : Eglob.X 2, (Eglob.d 2 3).hom b = c)
    (hrec : ∀ c : Eglob.X 2, (Eglob.d 2 3).hom c = 0 → ∑ v : ι, inv v (((resE v).f 2).hom c) = 0)
    (c : (quotComplex Eglob t).X 2) (hc : ((quotComplex Eglob t).d 2 3).hom c = 0) :
    ∑ v : ι, quotInv inv t v (((quotComplexMap (resE v) t).f 2).hom c) = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [quotMk_d, quotMk_eq_zero_iff] at hc
  obtain ⟨w, hw⟩ := hc
  have hdw : (Eglob.d 3 4).hom w = 0 := by
    suffices h : t • (Eglob.d 3 4).hom w = t • (0 : Eglob.X 4) from htE4 h
    rw [smul_zero, ← map_smul, hw, HomologicalComplex.d_comp_d_apply]
  obtain ⟨b, hb⟩ := hcob3 w hdw
  have hsum := hrec (c - t • b) (by rw [map_sub, map_smul, hb, hw, sub_self])
  have hterm : ∀ v : ι, quotInv inv t v (((quotComplexMap (resE v) t).f 2).hom (quotMk c)) =
      (quotSubmodule D t).mkQ (inv v (((resE v).f 2).hom (c - t • b))) := fun v ↦ by
    rw [quotMap_quotMk, quotInv_quotMk]; change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, mem_quotSubmodule_iff]
    exact ⟨inv v (((resE v).f 2).hom b), by
      rw [map_sub, map_smul, map_sub, map_smul, sub_sub_cancel]⟩
  simp_rw [hterm, ← map_sum, hsum, map_zero]

end PoitouTateCore

section PoitouTateSetup

variable {R : Type u} [CommRing R] {ι : Type} [Fintype ι]
  {CglobDual Cglob Eglob : CochainComplex (ModuleCat.{v} R) ℤ}
  {UDual ClocDual U Cloc Eloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
  {D : Type v} [AddCommGroup D] [Module R D]
  (resDual : ∀ v : ι, CglobDual ⟶ ClocDual v)
  (gDual : ∀ v : ι, UDual v ⟶ ClocDual v) (res : ∀ v : ι, Cglob ⟶ Cloc v)
  (g : ∀ v : ι, U v ⟶ Cloc v)
  (cupGlob : ∀ p q : ℤ, CglobDual.X p →ₗ[R] Cglob.X q →ₗ[R] Eglob.X (p + q))
  (cupLoc : ∀ (v : ι) (p q : ℤ),
    (ClocDual v).X p →ₗ[R] (Cloc v).X q →ₗ[R] (Eloc v).X (p + q))
  (resE : ∀ v : ι, Eglob ⟶ Eloc v) (inv : ∀ v : ι, (Eloc v).X 2 →ₗ[R] D)

/-- Raw cochain-level Poitou–Tate Selmer pairing formula before coboundary quotienting. -/
noncomputable def poitouTateRaw (i : ℤ) (y : (selmerComplex resDual gDual).X i)
    (z : (selmerComplex res g).X (3 - i)) (C : Eglob.X 2) : D :=
  ∑ v : ι, inv v (
    ((Eloc v).XIsoOfEq (by omega : (i - 1) + (3 - i) = 2)).hom.hom
      (cupLoc v (i - 1) (3 - i) (selmerLam y v) (((res v).f (3 - i)).hom (selmerFst z))) +
    i.negOnePow • ((Eloc v).XIsoOfEq (by omega : i + ((3 - i) - 1) = 2)).hom.hom
      (cupLoc v i ((3 - i) - 1) (((gDual v).f i).hom (selmerSnd y v)) (selmerLam z v)) +
    ((resE v).f 2).hom C)

/-- Definitional expansion of `poitouTateRaw`. -/
theorem poitouTateRaw_def (i : ℤ) (y : (selmerComplex resDual gDual).X i)
    (z : (selmerComplex res g).X (3 - i)) (C : Eglob.X 2) :
    poitouTateRaw resDual gDual res g cupLoc resE inv i y z C =
      ∑ v : ι, inv v (
        ((Eloc v).XIsoOfEq (by omega : (i - 1) + (3 - i) = 2)).hom.hom
          (cupLoc v (i - 1) (3 - i) (selmerLam y v) (((res v).f (3 - i)).hom (selmerFst z))) +
        i.negOnePow • ((Eloc v).XIsoOfEq (by omega : i + ((3 - i) - 1) = 2)).hom.hom
          (cupLoc v i ((3 - i) - 1) (((gDual v).f i).hom (selmerSnd y v)) (selmerLam z v)) +
        ((resE v).f 2).hom C) := rfl

section RawCoboundary

variable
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

include resDual resE hrec in
/-- Independence of `poitouTateRaw` on the choice of coboundary lift `C` by global reciprocity. -/
theorem poitouTateRaw_coboundary_indep (i : ℤ) (y : (selmerComplex resDual gDual).X i)
    (z : (selmerComplex res g).X (3 - i)) {C₁ C₂ : Eglob.X 2}
    (hC : (Eglob.d 2 3).hom C₁ = (Eglob.d 2 3).hom C₂) :
    poitouTateRaw resDual gDual res g cupLoc resE inv i y z C₁ =
      poitouTateRaw resDual gDual res g cupLoc resE inv i y z C₂ := by
  rw [← sub_eq_zero]; dsimp only [poitouTateRaw]; rw [← Finset.sum_sub_distrib]
  convert hrec (C₁ - C₂) (by rw [map_sub, hC, sub_self]) using 2
  rw [← LinearMap.map_sub, add_sub_add_left_eq_sub, ← LinearMap.map_sub ((resE _).f 2).hom]

include hglobLeibniz hlocLeibniz hresCup horth hinv_d hrec in
private lemma poitouTateRaw_d_left (i : ℤ) (b : (selmerComplex resDual gDual).X (i - 1))
    (z : (selmerComplex res g).X (3 - i))
    (hz : ((selmerComplex res g).d (3 - i) (3 - i + 1)).hom z = 0) (C : Eglob.X 2)
    (hC : (Eglob.d 2 3).hom C = (Eglob.XIsoOfEq (by omega : i + (3 - i) = 3)).hom.hom
      (cupGlob i (3 - i) (selmerFst (((selmerComplex resDual gDual).d (i - 1) i).hom b))
        (selmerFst z))) :
    poitouTateRaw resDual gDual res g cupLoc resE inv i
        (((selmerComplex resDual gDual).d (i - 1) i).hom b) z C = 0 := by
  obtain ⟨hz1, _, hz3⟩ := (selmerComplex_d_eq_zero_iff res g (3 - i) z).1 hz
  let C₀ : Eglob.X 2 := (Eglob.XIsoOfEq (by omega : (i - 1) + (3 - i) = 2)).hom.hom
    (cupGlob (i - 1) (3 - i) (selmerFst b) (selmerFst z))
  have hC₀ : (Eglob.d 2 3).hom C₀ = (Eglob.d 2 3).hom C := by
    rw [hC, selmerFst_d (by omega) b]; dsimp [C₀]
    rw [castX_d, ← d_castX Eglob (by omega : (i - 1) + (3 - i) + 1 = 3), hglobLeibniz, hz1,
      map_zero, map_zero, smul_zero, add_zero, castX_castX,
      d_eq_castX_d CglobDual (by omega : i - 1 + 1 = i),
      cup_castX_left cupGlob (by omega : i = i - 1 + 1), castX_castX]
  rw [poitouTateRaw_coboundary_indep resDual gDual res g cupLoc resE inv hrec i _ z hC₀.symm]
  dsimp only [poitouTateRaw]; refine Finset.sum_eq_zero fun v _ ↦ ?_
  let u₁ := ((Eloc v).XIsoOfEq (by omega : ((i - 1) - 1) + (3 - i) = 1)).hom.hom
    (cupLoc v ((i - 1) - 1) (3 - i) (selmerLam b v) (((res v).f (3 - i)).hom (selmerFst z)))
  let u₂ := ((Eloc v).XIsoOfEq (by omega : (i - 1) + ((3 - i) - 1) = 1)).hom.hom
    (cupLoc v (i - 1) ((3 - i) - 1) (((gDual v).f (i - 1)).hom (selmerSnd b v)) (selmerLam z v))
  have hlam := selmerComplex_d_pred_lam resDual gDual (by omega : i = (i - 1) + 1) b v
  have hsnd : (((gDual v).f i).hom
      (selmerSnd (((selmerComplex resDual gDual).d (i - 1) i).hom b) v)) =
      ((ClocDual v).d (i - 1) i).hom (((gDual v).f (i - 1)).hom (selmerSnd b v)) := by
    rw [selmerSnd_d (by omega) b v, hom_comm_apply]
  have hdu1 : ((Eloc v).d 1 2).hom u₁ =
      ((Eloc v).XIsoOfEq (by omega : (i - 1) + (3 - i) = 2)).hom.hom
        (cupLoc v (i - 1) (3 - i) (((ClocDual v).d ((i - 1) - 1) (i - 1)).hom (selmerLam b v))
          (((res v).f (3 - i)).hom (selmerFst z))) := by
    dsimp [u₁]
    rw [castX_d, ← d_castX (Eloc v) (by omega : ((i - 1) - 1) + (3 - i) + 1 = 2), hlocLeibniz,
      hom_comm_apply, hz1, map_zero, map_zero, map_zero, smul_zero, add_zero,
      castX_castX, d_eq_castX_d (ClocDual v) (by omega : (i - 1) - 1 + 1 = i - 1),
      cup_castX_left (cupLoc v) (by omega : i - 1 = (i - 1) - 1 + 1), castX_castX]
  have hdu2 : ((Eloc v).d 1 2).hom u₂ =
      ((Eloc v).XIsoOfEq (by omega : i + ((3 - i) - 1) = 2)).hom.hom
        (cupLoc v i ((3 - i) - 1)
          (((ClocDual v).d (i - 1) i).hom (((gDual v).f (i - 1)).hom (selmerSnd b v)))
          (selmerLam z v)) +
      (i - 1).negOnePow • ((Eloc v).XIsoOfEq (by omega : (i - 1) + (3 - i) = 2)).hom.hom
        (cupLoc v (i - 1) (3 - i) (((gDual v).f (i - 1)).hom (selmerSnd b v))
          (((Cloc v).d ((3 - i) - 1) (3 - i)).hom (selmerLam z v))) := by
    dsimp [u₂]
    rw [castX_d, ← d_castX (Eloc v) (by omega : (i - 1) + ((3 - i) - 1) + 1 = 2), hlocLeibniz,
      map_add, castX_castX, map_u_smul, castX_castX,
      d_eq_castX_d (ClocDual v) (by omega : i - 1 + 1 = i),
      d_eq_castX_d (Cloc v) (by omega : (3 - i) - 1 + 1 = 3 - i),
      cup_castX_left (cupLoc v) (by omega : i = i - 1 + 1),
      cup_castX_right (cupLoc v) (by omega : 3 - i = (3 - i) - 1 + 1), castX_castX, castX_castX]
  have hzero : ((Eloc v).XIsoOfEq (by omega : (i - 1) + (3 - i) = 2)).hom.hom
      (cupLoc v (i - 1) (3 - i) (((gDual v).f (i - 1)).hom (selmerSnd b v))
        (((res v).f (3 - i)).hom (selmerFst z) +
          ((Cloc v).d ((3 - i) - 1) (3 - i)).hom (selmerLam z v))) = 0 := by
    rw [hz3 v, sub_add_cancel, horth, map_zero]
  have hsign : (i - 1).negOnePow = -i.negOnePow := by
    rw [← neg_inj, neg_neg, ← Int.negOnePow_succ (i - 1)]; simp
  refine (congrArg (inv v) ?_).trans (hinv_d v (-u₁ + i.negOnePow • u₂))
  rw [hlam, hsnd, castX_self]; simp only [map_sub, LinearMap.sub_apply]
  dsimp [C₀]; rw [hom_castX, hresCup, map_add, map_neg, map_u_smul, hdu1, hdu2, smul_add,
    smul_smul, hsign, mul_neg, Int.units_mul_self, Units.neg_smul, one_smul]
  rw [map_add, map_add] at hzero
  rw [eq_neg_of_add_eq_zero_left hzero]; abel

include hglobLeibniz hlocLeibniz hresCup horth hinv_d hrec in
private lemma poitouTateRaw_d_right (i : ℤ) (y : (selmerComplex resDual gDual).X i)
    (hy : ((selmerComplex resDual gDual).d i (i + 1)).hom y = 0)
    (c : (selmerComplex res g).X ((3 - i) - 1)) (C : Eglob.X 2)
    (hC : (Eglob.d 2 3).hom C = (Eglob.XIsoOfEq (by omega : i + (3 - i) = 3)).hom.hom
      (cupGlob i (3 - i) (selmerFst y)
        (selmerFst (((selmerComplex res g).d ((3 - i) - 1) (3 - i)).hom c)))) :
    poitouTateRaw resDual gDual res g cupLoc resE inv i y
        (((selmerComplex res g).d ((3 - i) - 1) (3 - i)).hom c) C = 0 := by
  obtain ⟨hy1, hy2, hy3⟩ := (selmerComplex_d_eq_zero_iff resDual gDual i y).1 hy
  let C₀ : Eglob.X 2 := i.negOnePow •
    (Eglob.XIsoOfEq (by omega : i + ((3 - i) - 1) = 2)).hom.hom
      (cupGlob i ((3 - i) - 1) (selmerFst y) (selmerFst c))
  have hC₀ : (Eglob.d 2 3).hom C₀ = (Eglob.d 2 3).hom C := by
    rw [hC, selmerFst_d (by omega) c]; dsimp [C₀]
    rw [map_u_smul, castX_d, ← d_castX Eglob (by omega : i + ((3 - i) - 1) + 1 = 3), hglobLeibniz,
      hy1, map_zero, LinearMap.zero_apply, map_zero, zero_add, map_u_smul, smul_smul,
      Int.units_mul_self, one_smul, castX_castX,
      d_eq_castX_d Cglob (by omega : (3 - i) - 1 + 1 = 3 - i),
      cup_castX_right cupGlob (by omega : 3 - i = (3 - i) - 1 + 1), castX_castX]
  rw [poitouTateRaw_coboundary_indep resDual gDual res g cupLoc resE inv hrec i y _ hC₀.symm]
  dsimp only [poitouTateRaw]; refine Finset.sum_eq_zero fun v _ ↦ ?_
  let u₁ := ((Eloc v).XIsoOfEq (by omega : (i - 1) + ((3 - i) - 1) = 1)).hom.hom
    (cupLoc v (i - 1) ((3 - i) - 1) (selmerLam y v) (((res v).f ((3 - i) - 1)).hom (selmerFst c)))
  let u₂ := ((Eloc v).XIsoOfEq (by omega : i + (((3 - i) - 1) - 1) = 1)).hom.hom
    (cupLoc v i (((3 - i) - 1) - 1) (((gDual v).f i).hom (selmerSnd y v)) (selmerLam c v))
  have hlam := selmerComplex_d_pred_lam res g (by omega : 3 - i = (3 - i - 1) + 1) c v
  have hfst : (((res v).f (3 - i)).hom
      (selmerFst (((selmerComplex res g).d ((3 - i) - 1) (3 - i)).hom c))) =
      ((Cloc v).d ((3 - i) - 1) (3 - i)).hom (((res v).f ((3 - i) - 1)).hom (selmerFst c)) := by
    rw [selmerFst_d (by omega) c, hom_comm_apply]
  have hdu1 : ((Eloc v).d 1 2).hom u₁ =
      ((Eloc v).XIsoOfEq (by omega : i + ((3 - i) - 1) = 2)).hom.hom
        (cupLoc v i ((3 - i) - 1) (((ClocDual v).d (i - 1) i).hom (selmerLam y v))
          (((res v).f ((3 - i) - 1)).hom (selmerFst c))) +
      (i - 1).negOnePow • ((Eloc v).XIsoOfEq (by omega : (i - 1) + (3 - i) = 2)).hom.hom
        (cupLoc v (i - 1) (3 - i) (selmerLam y v)
          (((Cloc v).d ((3 - i) - 1) (3 - i)).hom
            (((res v).f ((3 - i) - 1)).hom (selmerFst c)))) := by
    dsimp [u₁]
    rw [castX_d, ← d_castX (Eloc v) (by omega : (i - 1) + ((3 - i) - 1) + 1 = 2), hlocLeibniz,
      map_add, castX_castX, map_u_smul, castX_castX,
      d_eq_castX_d (ClocDual v) (by omega : i - 1 + 1 = i),
      d_eq_castX_d (Cloc v) (by omega : (3 - i) - 1 + 1 = 3 - i),
      cup_castX_left (cupLoc v) (by omega : i = i - 1 + 1),
      cup_castX_right (cupLoc v) (by omega : 3 - i = (3 - i) - 1 + 1), castX_castX, castX_castX]
  have hdu2 : ((Eloc v).d 1 2).hom u₂ =
      i.negOnePow • ((Eloc v).XIsoOfEq (by omega : i + ((3 - i) - 1) = 2)).hom.hom
        (cupLoc v i ((3 - i) - 1) (((gDual v).f i).hom (selmerSnd y v))
          (((Cloc v).d (((3 - i) - 1) - 1) ((3 - i) - 1)).hom (selmerLam c v))) := by
    have h0 : ((ClocDual v).d i (i + 1)).hom (((gDual v).f i).hom (selmerSnd y v)) = 0 := by
      rw [hom_comm_apply, hy2 v, map_zero]
    dsimp [u₂]
    rw [castX_d, ← d_castX (Eloc v) (by omega : i + (((3 - i) - 1) - 1) + 1 = 2), hlocLeibniz,
      h0, map_zero, LinearMap.zero_apply, map_zero, zero_add, map_u_smul, castX_castX,
      d_eq_castX_d (Cloc v) (by omega : ((3 - i) - 1) - 1 + 1 = (3 - i) - 1),
      cup_castX_right (cupLoc v) (by omega : (3 - i) - 1 = ((3 - i) - 1) - 1 + 1), castX_castX]
  have hsign : (i - 1).negOnePow = -i.negOnePow := by
    rw [← neg_inj, neg_neg, ← Int.negOnePow_succ (i - 1)]; simp
  refine (congrArg (inv v) ?_).trans (hinv_d v ((i - 1).negOnePow • u₁ - u₂))
  rw [hfst, hlam, castX_self, map_sub, map_sub, map_sub, map_sub, horth, map_zero, zero_sub,
    smul_sub, smul_neg]
  dsimp [C₀]; rw [map_u_smul, hom_castX, hresCup, hy3 v, map_sub, LinearMap.sub_apply, map_sub,
    smul_sub, map_sub, map_u_smul, hdu1, hdu2, smul_add, smul_smul, Int.units_mul_self, one_smul,
    hsign, Units.neg_smul]
  abel

private lemma poitouTateRaw_add_right (i : ℤ) (y : (selmerComplex resDual gDual).X i)
    (z₁ z₂ : (selmerComplex res g).X (3 - i)) (C₁ C₂ : Eglob.X 2) :
    poitouTateRaw resDual gDual res g cupLoc resE inv i y (z₁ + z₂) (C₁ + C₂) =
      poitouTateRaw resDual gDual res g cupLoc resE inv i y z₁ C₁ +
        poitouTateRaw resDual gDual res g cupLoc resE inv i y z₂ C₂ := by
  dsimp [poitouTateRaw]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  change inv v ((_ + i.negOnePow • _ + _)) = _
  have h1 : selmerFst (z₁ + z₂) = selmerFst z₁ + selmerFst z₂ := rfl
  have h2 : selmerLam (z₁ + z₂) v = selmerLam z₁ v + selmerLam z₂ v := rfl
  rw [h1, h2]; simp only [map_add, smul_add]; abel

private lemma poitouTateRaw_smul_right (i : ℤ) (r : R) (y : (selmerComplex resDual gDual).X i)
    (z : (selmerComplex res g).X (3 - i)) (C : Eglob.X 2) :
    poitouTateRaw resDual gDual res g cupLoc resE inv i y (r • z) (r • C) =
      r • poitouTateRaw resDual gDual res g cupLoc resE inv i y z C := by
  dsimp [poitouTateRaw]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 : selmerFst (r • z) = r • selmerFst z := rfl
  have h2 : selmerLam (r • z) v = r • selmerLam z v := rfl
  rw [h1, h2]; simp only [map_smul, smul_comm i.negOnePow r, ← smul_add]

private lemma poitouTateRaw_add_left (i : ℤ) (y₁ y₂ : (selmerComplex resDual gDual).X i)
    (z : (selmerComplex res g).X (3 - i)) (C₁ C₂ : Eglob.X 2) :
    poitouTateRaw resDual gDual res g cupLoc resE inv i (y₁ + y₂) z (C₁ + C₂) =
      poitouTateRaw resDual gDual res g cupLoc resE inv i y₁ z C₁ +
        poitouTateRaw resDual gDual res g cupLoc resE inv i y₂ z C₂ := by
  dsimp [poitouTateRaw]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 : selmerSnd (y₁ + y₂) v = selmerSnd y₁ v + selmerSnd y₂ v := rfl
  have h2 : selmerLam (y₁ + y₂) v = selmerLam y₁ v + selmerLam y₂ v := rfl
  rw [h1, h2]; simp only [map_add, LinearMap.add_apply, smul_add]; abel

private lemma poitouTateRaw_smul_left (i : ℤ) (r : R) (y : (selmerComplex resDual gDual).X i)
    (z : (selmerComplex res g).X (3 - i)) (C : Eglob.X 2) :
    poitouTateRaw resDual gDual res g cupLoc resE inv i (r • y) z (r • C) =
      r • poitouTateRaw resDual gDual res g cupLoc resE inv i y z C := by
  dsimp [poitouTateRaw]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 : selmerSnd (r • y) v = r • selmerSnd y v := rfl
  have h2 : selmerLam (r • y) v = r • selmerLam y v := rfl
  rw [h1, h2]; simp only [map_smul, LinearMap.smul_apply, smul_comm i.negOnePow r, ← smul_add]

section Pairing

variable
  (hcob3 : ∀ c : Eglob.X 3, (Eglob.d 3 4).hom c = 0 → ∃ b : Eglob.X 2, (Eglob.d 2 3).hom b = c)

/-- Global Poitou–Tate pairing `R^iΓ(C_dual) →ₗ[R] R^{3-i}Γ(C) →ₗ[R] D` on Selmer cohomology
descended from `poitouTateRaw` under local Leibniz, cup-product compatibility, local orthogonality,
coboundary invariance of `inv`, global reciprocity, and degree-`3` coboundary lifting. -/
noncomputable def poitouTateSelmerPairing (i : ℤ) :
    selmerH resDual gDual i →ₗ[R] selmerH res g (3 - i) →ₗ[R] D :=
  let liftC (y : (selmerComplex resDual gDual).cycles i)
      (z : (selmerComplex res g).cycles (3 - i)) :
      { C : Eglob.X 2 // (Eglob.d 2 3).hom C = (Eglob.XIsoOfEq (by omega : i + (3 - i) = 3)).hom.hom
        (cupGlob i (3 - i) (selmerFst ((selmerComplex resDual gDual).iCycles i y))
          (selmerFst ((selmerComplex res g).iCycles (3 - i) z))) } :=
    let h := hcob3 _ (cup_three_cocycle_d cupGlob hglobLeibniz
      ((selmerComplex_d_eq_zero_iff resDual gDual i _).1
        ((selmerComplex resDual gDual).moduleCat_d_iCycles_apply i (i + 1) y)).1
      ((selmerComplex_d_eq_zero_iff res g (3 - i) _).1
        ((selmerComplex res g).moduleCat_d_iCycles_apply (3 - i) (3 - i + 1) z)).1)
    ⟨Classical.choose h, Classical.choose_spec h⟩
  let eval (y : (selmerComplex resDual gDual).cycles i)
      (z : (selmerComplex res g).cycles (3 - i)) : D :=
    poitouTateRaw resDual gDual res g cupLoc resE inv i
      ((selmerComplex resDual gDual).iCycles i y) ((selmerComplex res g).iCycles (3 - i) z)
      (liftC y z).1
  have heval_C : ∀ y z (C : Eglob.X 2),
      (Eglob.d 2 3).hom C = (Eglob.XIsoOfEq (by omega : i + (3 - i) = 3)).hom.hom
        (cupGlob i (3 - i) (selmerFst ((selmerComplex resDual gDual).iCycles i y))
          (selmerFst ((selmerComplex res g).iCycles (3 - i) z))) →
      eval y z = poitouTateRaw resDual gDual res g cupLoc resE inv i
        ((selmerComplex resDual gDual).iCycles i y) ((selmerComplex res g).iCycles (3 - i) z) C :=
    fun y z _ hC ↦ poitouTateRaw_coboundary_indep resDual gDual res g cupLoc resE inv hrec i _ _
      ((liftC y z).2.trans hC.symm)
  let leftMap (y : (selmerComplex resDual gDual).cycles i) : selmerH res g (3 - i) →ₗ[R] D :=
    descHomology
      { toFun := eval y
        map_add' := fun z₁ z₂ ↦ by
          have hadd : selmerFst ((selmerComplex res g).iCycles (3 - i) (z₁ + z₂)) =
              selmerFst ((selmerComplex res g).iCycles (3 - i) z₁) +
                selmerFst ((selmerComplex res g).iCycles (3 - i) z₂) := by rw [map_add]; rfl
          rw [heval_C y (z₁ + z₂) ((liftC y z₁).1 + (liftC y z₂).1) (by
            rw [map_add, (liftC y z₁).2, (liftC y z₂).2, hadd, map_add, map_add]), map_add]
          exact poitouTateRaw_add_right resDual gDual res g cupLoc resE inv i _ _ _ _ _
        map_smul' := fun r z ↦ by
          have hsmul : selmerFst ((selmerComplex res g).iCycles (3 - i) (r • z)) =
              r • selmerFst ((selmerComplex res g).iCycles (3 - i) z) := by rw [map_smul]; rfl
          rw [heval_C y (r • z) (r • (liftC y z).1) (by
            rw [map_smul, (liftC y z).2, hsmul, map_smul, map_smul]), map_smul]
          exact poitouTateRaw_smul_right resDual gDual res g cupLoc resE inv i r _ _ _ }
      fun c ↦ by
        let zc := ((selmerComplex res g).toCycles ((3 - i) - 1) (3 - i)).hom c
        have hc : (selmerComplex res g).iCycles (3 - i) zc =
            ((selmerComplex res g).d ((3 - i) - 1) (3 - i)).hom c :=
          HomologicalComplex.moduleCat_iCycles_toCycles_apply (selmerComplex res g) (3 - i) _ c
        change eval y zc = 0
        rw [heval_C y zc (liftC y zc).1 (liftC y zc).2]
        have hret := poitouTateRaw_d_right resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz
          hlocLeibniz hresCup horth hinv_d hrec i _
          ((selmerComplex resDual gDual).moduleCat_d_iCycles_apply i (i + 1) y) c (liftC y zc).1
          (by simpa [hc] using (liftC y zc).2)
        simpa [hc] using hret
  descHomology
    { toFun := leftMap
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by
        obtain ⟨z, rfl⟩ := (selmerComplex res g).moduleCat_homologyπ_surjective (3 - i) z
        simp only [leftMap, descHomology_homologyπ, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply]
        have hadd : selmerFst ((selmerComplex resDual gDual).iCycles i (y₁ + y₂)) =
            selmerFst ((selmerComplex resDual gDual).iCycles i y₁) +
              selmerFst ((selmerComplex resDual gDual).iCycles i y₂) := by rw [map_add]; rfl
        rw [heval_C (y₁ + y₂) z ((liftC y₁ z).1 + (liftC y₂ z).1) (by
          rw [map_add, (liftC y₁ z).2, (liftC y₂ z).2, hadd, map_add, LinearMap.add_apply,
            map_add]), map_add]
        exact poitouTateRaw_add_left resDual gDual res g cupLoc resE inv i _ _ _ _ _
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by
        obtain ⟨z, rfl⟩ := (selmerComplex res g).moduleCat_homologyπ_surjective (3 - i) z
        simp only [leftMap, descHomology_homologyπ, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply]
        have hsmul : selmerFst ((selmerComplex resDual gDual).iCycles i (r • y)) =
            r • selmerFst ((selmerComplex resDual gDual).iCycles i y) := by rw [map_smul]; rfl
        rw [heval_C (r • y) z (r • (liftC y z).1) (by
          rw [map_smul, (liftC y z).2, hsmul, map_smul, LinearMap.smul_apply,
            map_smul]), map_smul]
        exact poitouTateRaw_smul_left resDual gDual res g cupLoc resE inv i r _ _ _ }
    fun b ↦ LinearMap.ext fun z ↦ by
      obtain ⟨z, rfl⟩ := (selmerComplex res g).moduleCat_homologyπ_surjective (3 - i) z
      simp only [leftMap, descHomology_homologyπ, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.zero_apply]
      let yb := ((selmerComplex resDual gDual).toCycles (i - 1) i).hom b
      have hb : (selmerComplex resDual gDual).iCycles i yb =
          ((selmerComplex resDual gDual).d (i - 1) i).hom b :=
        HomologicalComplex.moduleCat_iCycles_toCycles_apply (selmerComplex resDual gDual) i _ b
      rw [heval_C yb z (liftC yb z).1 (liftC yb z).2]
      have hret := poitouTateRaw_d_left resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz
        hlocLeibniz hresCup horth hinv_d hrec i b _
        ((selmerComplex res g).moduleCat_d_iCycles_apply (3 - i) (3 - i + 1) z) (liftC yb z).1
        (by simpa [hb] using (liftC yb z).2)
      simpa [hb] using hret

/-- Explicit evaluation of `poitouTateSelmerPairing` on cycles and a coboundary lift `C` of
`y₀ ∪ z₀`. -/
theorem poitouTateSelmerPairing_homologyπ (i : ℤ) (y : (selmerComplex resDual gDual).X i)
    (hy : ((selmerComplex resDual gDual).d i (i + 1)).hom y = 0)
    (z : (selmerComplex res g).X (3 - i))
    (hz : ((selmerComplex res g).d (3 - i) (3 - i + 1)).hom z = 0) (C : Eglob.X 2)
    (hC : (Eglob.d 2 3).hom C = (Eglob.XIsoOfEq (by omega : i + (3 - i) = 3)).hom.hom
      (cupGlob i (3 - i) (selmerFst y) (selmerFst z))) :
    poitouTateSelmerPairing resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz hlocLeibniz
        hresCup horth hinv_d hrec hcob3 i
        (((selmerComplex resDual gDual).homologyπ i).hom
          ((selmerComplex resDual gDual).moduleCatCyclesMk y (i + 1) (by simp) hy))
        (((selmerComplex res g).homologyπ (3 - i)).hom
          ((selmerComplex res g).moduleCatCyclesMk z (3 - i + 1) (by simp) hz)) =
      poitouTateRaw resDual gDual res g cupLoc resE inv i y z C := by
  dsimp only [poitouTateSelmerPairing]
  rw [descHomology_homologyπ]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [descHomology_homologyπ]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have h1 := Classical.choose_spec (hcob3 _ (cup_three_cocycle_d cupGlob hglobLeibniz
    ((selmerComplex_d_eq_zero_iff resDual gDual i _).1
      ((selmerComplex resDual gDual).moduleCat_d_iCycles_apply i (i + 1)
        ((selmerComplex resDual gDual).moduleCatCyclesMk y (i + 1) (by simp) hy))).1
    ((selmerComplex_d_eq_zero_iff res g (3 - i) _).1
      ((selmerComplex res g).moduleCat_d_iCycles_apply (3 - i) (3 - i + 1)
        ((selmerComplex res g).moduleCatCyclesMk z (3 - i + 1) (by simp) hz))).1))
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at h1 ⊢
  exact poitouTateRaw_coboundary_indep resDual gDual res g cupLoc resE inv hrec i y z
    (h1.trans hC.symm)

section HeightAndAdjunction

variable (t : R) (htGD : ∀ k : ℤ, Function.Injective (fun x : CglobDual.X k ↦ t • x))
  (htUD : ∀ v k, Function.Injective (fun x : (UDual v).X k ↦ t • x))
  (htLD : ∀ v k, Function.Injective (fun x : (ClocDual v).X k ↦ t • x))
  (htE4 : Function.Injective (fun x : Eglob.X 4 ↦ t • x))
  (hcob3Quot : ∀ c : (quotComplex Eglob t).X 3, ((quotComplex Eglob t).d 3 4).hom c = 0 →
    ∃ b : (quotComplex Eglob t).X 2, ((quotComplex Eglob t).d 2 3).hom b = c)

/-- Nekovář's height pairing `R^1Γ(C_dual / t C_dual) →ₗ[R] R^1Γ(C / t C) →ₗ[R] (D ⧸ t D)`,
defined by composing the specialized Poitou–Tate pairing with `selmerBockstein` in the first
argument. -/
noncomputable def selmerHeightPairing :
    selmerH (fun v ↦ quotComplexMap (resDual v) t) (fun v ↦ quotComplexMap (gDual v) t) 1 →ₗ[R]
      selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) 1 →ₗ[R]
        (D ⧸ quotSubmodule D t) :=
  (poitouTateSelmerPairing (fun v ↦ quotComplexMap (resDual v) t)
      (fun v ↦ quotComplexMap (gDual v) t) (fun v ↦ quotComplexMap (res v) t)
      (fun v ↦ quotComplexMap (g v) t) (fun p q ↦ quotCup (cupGlob p q) t)
      (fun v p q ↦ quotCup (cupLoc v p q) t) (fun v ↦ quotComplexMap (resE v) t)
      (quotInv inv t) (quot_hglobLeibniz cupGlob hglobLeibniz t)
      (quot_hlocLeibniz cupLoc hlocLeibniz t)
      (quot_hresCup resDual res cupGlob cupLoc resE hresCup t)
      (quot_horth gDual g cupLoc horth t) (quot_hinv_d inv hinv_d t)
      (quot_hrec resE inv t htE4 hcob3 hrec) hcob3Quot 2).comp
    (selmerBockstein resDual gDual t htGD htUD htLD 1).hom

@[simp] theorem selmerHeightPairing_apply
    (y : selmerH (fun v ↦ quotComplexMap (resDual v) t) (fun v ↦ quotComplexMap (gDual v) t) 1)
    (z : selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) 1) :
    selmerHeightPairing resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz hlocLeibniz
        hresCup horth hinv_d hrec hcob3 t htGD htUD htLD htE4 hcob3Quot y z =
      poitouTateSelmerPairing (fun v ↦ quotComplexMap (resDual v) t)
        (fun v ↦ quotComplexMap (gDual v) t) (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t) (fun p q ↦ quotCup (cupGlob p q) t)
        (fun v p q ↦ quotCup (cupLoc v p q) t) (fun v ↦ quotComplexMap (resE v) t)
        (quotInv inv t) (quot_hglobLeibniz cupGlob hglobLeibniz t)
        (quot_hlocLeibniz cupLoc hlocLeibniz t)
        (quot_hresCup resDual res cupGlob cupLoc resE hresCup t)
        (quot_horth gDual g cupLoc horth t) (quot_hinv_d inv hinv_d t)
        (quot_hrec resE inv t htE4 hcob3 hrec) hcob3Quot 2
        ((selmerBockstein resDual gDual t htGD htUD htLD 1).hom y) z := rfl

omit [Fintype ι] in
include hglobLeibniz in
private lemma poitouTateRaw_bockstein_glob
    (i j : ℤ) (hij : i + j = 2)
    (y : (selmerComplex resDual gDual).X i) (a : (selmerComplex resDual gDual).X (i + 1))
    (hya : ((selmerComplex resDual gDual).d i (i + 1)).hom y = t • a)
    (z : (selmerComplex res g).X j) (b : (selmerComplex res g).X (j + 1))
    (hzb : ((selmerComplex res g).d j (j + 1)).hom z = t • b)
    (C₁ C₂ : Eglob.X 2) (w₁ w₂ : Eglob.X 3)
    (hw₁ : t • w₁ = (Eglob.d 2 3).hom C₁ -
      (Eglob.XIsoOfEq (by omega : (i + 1) + j = 3)).hom.hom
        (cupGlob (i + 1) j (selmerFst a) (selmerFst z)))
    (hw₂ : t • w₂ = (Eglob.d 2 3).hom C₂ -
      (Eglob.XIsoOfEq (by omega : i + (j + 1) = 3)).hom.hom
        (cupGlob i (j + 1) (selmerFst y) (selmerFst b))) :
    (Eglob.d 2 3).hom
        ((Eglob.XIsoOfEq (by omega : i + j = 2)).hom.hom
          (cupGlob i j (selmerFst y) (selmerFst z)) - t • C₁ - i.negOnePow • (t • C₂)) =
      -(t • (t • (w₁ + i.negOnePow • w₂))) := by
  have hy0 : (CglobDual.d i (i + 1)).hom (selmerFst y) = t • selmerFst a := by
    have h := congrArg selmerFst hya; rw [selmerComplex_d_apply] at h; exact h
  have hz0 : (Cglob.d j (j + 1)).hom (selmerFst z) = t • selmerFst b := by
    have h := congrArg selmerFst hzb; rw [selmerComplex_d_apply] at h; exact h
  have h1 : (Eglob.XIsoOfEq (by omega : (i + 1) + j = 3)).hom.hom
      (cupGlob (i + 1) j (selmerFst a) (selmerFst z)) = (Eglob.d 2 3).hom C₁ - t • w₁ := by
    rw [hw₁, sub_sub_cancel]
  have h2 : (Eglob.XIsoOfEq (by omega : i + (j + 1) = 3)).hom.hom
      (cupGlob i (j + 1) (selmerFst y) (selmerFst b)) = (Eglob.d 2 3).hom C₂ - t • w₂ := by
    rw [hw₂, sub_sub_cancel]
  rw [map_sub, map_sub, map_smul, map_u_smul, map_smul]
  rw [castX_d, ← d_castX Eglob (by omega : i + j + 1 = 3), hglobLeibniz, hy0, hz0, map_smul,
    map_smul, LinearMap.smul_apply, map_smul, map_add, map_smul, map_u_smul, map_smul,
    map_smul, smul_comm _ t, castX_castX, castX_castX, h1, h2, smul_sub, smul_sub, smul_sub,
    smul_add, smul_add, smul_u_comm t i.negOnePow, smul_u_comm t i.negOnePow]
  simp_rw [smul_u_comm t i.negOnePow]; abel

omit [Fintype ι] in
include hlocLeibniz hresCup horth hinv_d in
private lemma poitouTateRaw_bockstein_loc
    (i j : ℤ) (hij : i + j = 2)
    (y : (selmerComplex resDual gDual).X i) (a : (selmerComplex resDual gDual).X (i + 1))
    (hya : ((selmerComplex resDual gDual).d i (i + 1)).hom y = t • a)
    (z : (selmerComplex res g).X j) (b : (selmerComplex res g).X (j + 1))
    (hzb : ((selmerComplex res g).d j (j + 1)).hom z = t • b)
    (C₁ C₂ C₃ Ctilde : Eglob.X 2)
    (hCtilde : Ctilde = (Eglob.XIsoOfEq (by omega : i + j = 2)).hom.hom
      (cupGlob i j (selmerFst y) (selmerFst z)) - t • C₁ - i.negOnePow • (t • C₂) +
      t • (t • C₃))
    (v : ι) :
    inv v (
      t • (((Eloc v).XIsoOfEq (by omega : (i + 1 - 1) + (3 - (i + 1)) = 2)).hom.hom
        (cupLoc v (i + 1 - 1) (3 - (i + 1)) (selmerLam a v)
          (((res v).f (3 - (i + 1))).hom (selmerFst
            (((selmerComplex res g).XIsoOfEq (by omega : j = 3 - (i + 1))).hom.hom z)))) +
        (i + 1).negOnePow •
          ((Eloc v).XIsoOfEq (by omega : (i + 1) + (3 - (i + 1) - 1) = 2)).hom.hom
            (cupLoc v (i + 1) (3 - (i + 1) - 1) (((gDual v).f (i + 1)).hom (selmerSnd a v))
              (selmerLam (((selmerComplex res g).XIsoOfEq
                (by omega : j = 3 - (i + 1))).hom.hom z) v)) +
        ((resE v).f 2).hom C₁) +
      i.negOnePow • (t • (((Eloc v).XIsoOfEq (by omega : (i - 1) + (3 - i) = 2)).hom.hom
        (cupLoc v (i - 1) (3 - i) (selmerLam y v) (((res v).f (3 - i)).hom
          (selmerFst (((selmerComplex res g).XIsoOfEq (by omega : j + 1 = 3 - i)).hom.hom b)))) +
        i.negOnePow • ((Eloc v).XIsoOfEq (by omega : i + (3 - i - 1) = 2)).hom.hom
          (cupLoc v i (3 - i - 1) (((gDual v).f i).hom (selmerSnd y v))
            (selmerLam (((selmerComplex res g).XIsoOfEq
              (by omega : j + 1 = 3 - i)).hom.hom b) v)) +
        ((resE v).f 2).hom C₂)) -
      t • (t • ((resE v).f 2).hom C₃)) =
    -inv v (((resE v).f 2).hom Ctilde) := by
  have hlam_y : ((ClocDual v).d (i - 1) i).hom (selmerLam y v) =
      ((gDual v).f i).hom (selmerSnd y v) - ((resDual v).f i).hom (selmerFst y) -
        t • ((ClocDual v).XIsoOfEq (by omega : i + 1 - 1 = i)).hom.hom (selmerLam a v) := by
    have h := congrArg (fun x ↦ ((ClocDual v).XIsoOfEq (by omega : i + 1 - 1 = i)).hom.hom
      (selmerLam x v)) hya
    have hta : selmerLam (t • a) v = t • selmerLam a v := rfl
    rw [selmerLam_d rfl y v, hta, castX_castX, castX_self, map_smul] at h
    rw [← h]; abel
  have hlam_z : ((Cloc v).d (j - 1) j).hom (selmerLam z v) =
      ((g v).f j).hom (selmerSnd z v) - ((res v).f j).hom (selmerFst z) -
        t • ((Cloc v).XIsoOfEq (by omega : j + 1 - 1 = j)).hom.hom (selmerLam b v) := by
    have h := congrArg (fun x ↦ ((Cloc v).XIsoOfEq (by omega : j + 1 - 1 = j)).hom.hom
      (selmerLam x v)) hzb
    have htb : selmerLam (t • b) v = t • selmerLam b v := rfl
    rw [selmerLam_d rfl z v, htb, castX_castX, castX_self, map_smul] at h
    rw [← h]; abel
  have hsign1 : (i + 1).negOnePow = -i.negOnePow := Int.negOnePow_succ i
  have hsign2 : (i - 1).negOnePow = -i.negOnePow := by
    rw [← neg_inj, neg_neg, ← Int.negOnePow_succ (i - 1)]; simp
  let u₁ := ((Eloc v).XIsoOfEq (by omega : (i - 1) + j = 1)).hom.hom
    (cupLoc v (i - 1) j (selmerLam y v) (((res v).f j).hom (selmerFst z)))
  let u₂ := ((Eloc v).XIsoOfEq (by omega : i + (j - 1) = 1)).hom.hom
    (cupLoc v i (j - 1) (((gDual v).f i).hom (selmerSnd y v)) (selmerLam z v))
  have hz0 : (Cglob.d j (j + 1)).hom (selmerFst z) = t • selmerFst b := by
    have h := congrArg selmerFst hzb; rw [selmerComplex_d_apply] at h; exact h
  have hrz : ((Cloc v).d j (j + 1)).hom (((res v).f j).hom (selmerFst z)) =
      t • ((res v).f (j + 1)).hom (selmerFst b) := by
    rw [hom_comm_apply, hz0, map_smul]
  have hdu1 : ((Eloc v).d 1 2).hom u₁ =
      ((Eloc v).XIsoOfEq (by omega : i + j = 2)).hom.hom
        (cupLoc v i j (((gDual v).f i).hom (selmerSnd y v)) (((res v).f j).hom (selmerFst z))) -
      ((Eloc v).XIsoOfEq (by omega : i + j = 2)).hom.hom
        (cupLoc v i j (((resDual v).f i).hom (selmerFst y)) (((res v).f j).hom (selmerFst z))) -
      t • ((Eloc v).XIsoOfEq (by omega : (i + 1 - 1) + j = 2)).hom.hom
        (cupLoc v (i + 1 - 1) j (selmerLam a v) (((res v).f j).hom (selmerFst z))) -
      i.negOnePow • (t • ((Eloc v).XIsoOfEq (by omega : (i - 1) + (j + 1) = 2)).hom.hom
        (cupLoc v (i - 1) (j + 1) (selmerLam y v) (((res v).f (j + 1)).hom (selmerFst b)))) := by
    dsimp [u₁]
    rw [castX_d, ← d_castX (Eloc v) (by omega : (i - 1) + j + 1 = 2), hlocLeibniz, hrz,
      map_add, map_u_smul, map_smul, map_smul, map_smul, castX_castX, castX_castX,
      d_eq_castX_d (ClocDual v) (by omega : i - 1 + 1 = i),
      cup_castX_left (cupLoc v) (by omega : i = i - 1 + 1), castX_castX, hlam_y,
      map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub,
      map_smul, LinearMap.smul_apply, map_smul,
      cup_castX_left (cupLoc v) (by omega : i + 1 - 1 = i), castX_castX,
      hsign2, Units.neg_smul]; abel
  have hdy_snd : ((UDual v).d i (i + 1)).hom (selmerSnd y v) = t • selmerSnd a v := by
    have h := congrFun (congrArg selmerSnd hya) v; rw [selmerComplex_d_apply] at h; exact h
  have hgy : ((ClocDual v).d i (i + 1)).hom (((gDual v).f i).hom (selmerSnd y v)) =
      t • ((gDual v).f (i + 1)).hom (selmerSnd a v) := by
    rw [hom_comm_apply, hdy_snd, map_smul]
  have hdu2 : ((Eloc v).d 1 2).hom (i.negOnePow • u₂) =
      i.negOnePow • (t • ((Eloc v).XIsoOfEq (by omega : (i + 1) + (j - 1) = 2)).hom.hom
        (cupLoc v (i + 1) (j - 1) (((gDual v).f (i + 1)).hom (selmerSnd a v)) (selmerLam z v))) -
      ((Eloc v).XIsoOfEq (by omega : i + j = 2)).hom.hom
        (cupLoc v i j (((gDual v).f i).hom (selmerSnd y v)) (((res v).f j).hom (selmerFst z))) -
      t • ((Eloc v).XIsoOfEq (by omega : i + (j + 1 - 1) = 2)).hom.hom
        (cupLoc v i (j + 1 - 1) (((gDual v).f i).hom (selmerSnd y v)) (selmerLam b v)) := by
    rw [map_u_smul]; dsimp [u₂]
    rw [castX_d, ← d_castX (Eloc v) (by omega : i + (j - 1) + 1 = 2), hlocLeibniz, hgy,
      map_add, map_smul, LinearMap.smul_apply, map_smul, map_smul, map_u_smul,
      smul_add, smul_smul, Int.units_mul_self, one_smul, castX_castX, castX_castX,
      d_eq_castX_d (Cloc v) (by omega : j - 1 + 1 = j),
      cup_castX_right (cupLoc v) (by omega : j = j - 1 + 1), castX_castX, hlam_z]
    simp only [map_sub, map_smul, horth, zero_sub, map_neg,
      cup_castX_right (cupLoc v) (by omega : j + 1 - 1 = j), castX_castX]
    abel
  have hct : ((resE v).f 2).hom Ctilde =
      ((Eloc v).XIsoOfEq (by omega : i + j = 2)).hom.hom
        (cupLoc v i j (((resDual v).f i).hom (selmerFst y)) (((res v).f j).hom (selmerFst z))) -
      t • ((resE v).f 2).hom C₁ - i.negOnePow • (t • ((resE v).f 2).hom C₂) +
      t • (t • ((resE v).f 2).hom C₃) := by
    rw [hCtilde, map_add, map_sub, map_sub, map_smul, map_u_smul, map_smul, map_smul, map_smul,
      hom_castX, hresCup]
  have hsum_loc : ((Eloc v).d 1 2).hom (u₁ + i.negOnePow • u₂) + ((resE v).f 2).hom Ctilde =
      -(t • (((Eloc v).XIsoOfEq (by omega : (i + 1 - 1) + (3 - (i + 1)) = 2)).hom.hom
        (cupLoc v (i + 1 - 1) (3 - (i + 1)) (selmerLam a v)
          (((res v).f (3 - (i + 1))).hom (selmerFst
            (((selmerComplex res g).XIsoOfEq (by omega : j = 3 - (i + 1))).hom.hom z)))) +
        (i + 1).negOnePow •
          ((Eloc v).XIsoOfEq (by omega : (i + 1) + (3 - (i + 1) - 1) = 2)).hom.hom
            (cupLoc v (i + 1) (3 - (i + 1) - 1) (((gDual v).f (i + 1)).hom (selmerSnd a v))
              (selmerLam (((selmerComplex res g).XIsoOfEq
                (by omega : j = 3 - (i + 1))).hom.hom z) v)) +
        ((resE v).f 2).hom C₁) +
      i.negOnePow • (t • (((Eloc v).XIsoOfEq (by omega : (i - 1) + (3 - i) = 2)).hom.hom
        (cupLoc v (i - 1) (3 - i) (selmerLam y v) (((res v).f (3 - i)).hom
          (selmerFst (((selmerComplex res g).XIsoOfEq (by omega : j + 1 = 3 - i)).hom.hom b)))) +
        i.negOnePow • ((Eloc v).XIsoOfEq (by omega : i + (3 - i - 1) = 2)).hom.hom
          (cupLoc v i (3 - i - 1) (((gDual v).f i).hom (selmerSnd y v))
            (selmerLam (((selmerComplex res g).XIsoOfEq
              (by omega : j + 1 = 3 - i)).hom.hom b) v)) +
        ((resE v).f 2).hom C₂)) -
      t • (t • ((resE v).f 2).hom C₃)) := by
    simp only [selmerFst_castX, selmerLam_castX, hom_castX,
      cup_castX_right (cupLoc v) (by omega : j = 3 - (i + 1)),
      cup_castX_right (cupLoc v) (by omega : j - 1 = 3 - (i + 1) - 1),
      cup_castX_right (cupLoc v) (by omega : j + 1 = 3 - i),
      cup_castX_right (cupLoc v) (by omega : j + 1 - 1 = 3 - i - 1),
      castX_castX, hsign1, Units.neg_smul]
    rw [map_add, hdu1, hdu2, hct]
    simp_rw [smul_add, smul_neg, smul_u_comm t i.negOnePow, smul_smul, Int.units_mul_self,
      one_smul]
    abel
  have hinv_eq := congrArg (inv v) hsum_loc
  rw [map_add, hinv_d, zero_add, map_neg] at hinv_eq
  rw [← neg_eq_iff_eq_neg]; exact hinv_eq.symm

include hglobLeibniz hlocLeibniz hresCup horth hinv_d hrec hcob3 htE4 in
private lemma poitouTateRaw_bockstein_adj
    (htD : Function.Injective (fun d : D ↦ t • d))
    (i j : ℤ) (hij : i + j = 2)
    (y : (selmerComplex resDual gDual).X i) (a : (selmerComplex resDual gDual).X (i + 1))
    (hya : ((selmerComplex resDual gDual).d i (i + 1)).hom y = t • a)
    (z : (selmerComplex res g).X j) (b : (selmerComplex res g).X (j + 1))
    (hzb : ((selmerComplex res g).d j (j + 1)).hom z = t • b)
    (C₁ C₂ : Eglob.X 2) (w₁ w₂ : Eglob.X 3)
    (hw₁ : t • w₁ = (Eglob.d 2 3).hom C₁ -
      (Eglob.XIsoOfEq (by omega : (i + 1) + j = 3)).hom.hom
        (cupGlob (i + 1) j (selmerFst a) (selmerFst z)))
    (hw₂ : t • w₂ = (Eglob.d 2 3).hom C₂ -
      (Eglob.XIsoOfEq (by omega : i + (j + 1) = 3)).hom.hom
        (cupGlob i (j + 1) (selmerFst y) (selmerFst b))) :
    Submodule.Quotient.mk (poitouTateRaw resDual gDual res g cupLoc resE inv (i + 1) a
        (((selmerComplex res g).XIsoOfEq (by omega : j = 3 - (i + 1))).hom.hom z) C₁ +
      i.negOnePow • poitouTateRaw resDual gDual res g cupLoc resE inv i y
        (((selmerComplex res g).XIsoOfEq (by omega : j + 1 = 3 - i)).hom.hom b) C₂ : D) =
      (0 : D ⧸ quotSubmodule D t) := by
  let cupYZ : Eglob.X 2 :=
    (Eglob.XIsoOfEq (by omega : i + j = 2)).hom.hom (cupGlob i j (selmerFst y) (selmerFst z))
  have hd_comb := poitouTateRaw_bockstein_glob resDual gDual res g cupGlob hglobLeibniz t
    i j hij y a hya z b hzb C₁ C₂ w₁ w₂ hw₁ hw₂
  have hw3 : (Eglob.d 3 4).hom (w₁ + i.negOnePow • w₂) = 0 := htE4 (htE4 (by
    dsimp only; rw [smul_zero, smul_zero, ← neg_eq_zero]
    have hdd : (Eglob.d 3 4).hom ((Eglob.d 2 3).hom (cupYZ - t • C₁ - i.negOnePow • (t • C₂))) =
        0 := HomologicalComplex.d_comp_d_apply Eglob 2 3 4 _
    rw [hd_comb, map_neg, map_smul, map_smul] at hdd; exact hdd))
  obtain ⟨C₃, hC₃⟩ := hcob3 _ hw3
  let Ctilde := cupYZ - t • C₁ - i.negOnePow • (t • C₂) + t • (t • C₃)
  have hCtilde : (Eglob.d 2 3).hom Ctilde = 0 := by
    dsimp [Ctilde]; rw [map_add, hd_comb, map_smul, map_smul, hC₃, neg_add_cancel]
  have hrec_tilde := hrec Ctilde hCtilde
  have hdiv : poitouTateRaw resDual gDual res g cupLoc resE inv (i + 1) a
        (((selmerComplex res g).XIsoOfEq (by omega : j = 3 - (i + 1))).hom.hom z) C₁ +
      i.negOnePow • poitouTateRaw resDual gDual res g cupLoc resE inv i y
        (((selmerComplex res g).XIsoOfEq (by omega : j + 1 = 3 - i)).hom.hom b) C₂ =
      t • ∑ v : ι, inv v (((resE v).f 2).hom C₃) := htD (by
    dsimp only; rw [← sub_eq_zero, smul_add, smul_u_comm t i.negOnePow]
    dsimp only [poitouTateRaw]; simp_rw [Finset.smul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hsum : ∑ v : ι, (t • inv v _ + i.negOnePow • (t • inv v _) - t • (t • inv v _)) =
        ∑ v : ι, (-inv v (((resE v).f 2).hom Ctilde)) := Finset.sum_congr rfl fun v _ ↦ by
      simp only [← map_smul, ← map_u_smul, ← map_add, ← map_sub]
      exact poitouTateRaw_bockstein_loc resDual gDual res g cupGlob cupLoc resE inv
        hlocLeibniz hresCup horth hinv_d t i j hij y a hya z b hzb C₁ C₂ C₃ Ctilde rfl v
    rw [hsum, Finset.sum_neg_distrib, hrec_tilde, neg_zero])
  rw [hdiv, Submodule.Quotient.mk_eq_zero, mem_quotSubmodule_iff t]; exact ⟨_, rfl⟩

private lemma quotSelmer_raw_eq (i : ℤ) (y : (selmerComplex resDual gDual).X i)
    (z : (selmerComplex res g).X (3 - i)) (C : Eglob.X 2) :
    poitouTateRaw (fun v ↦ quotComplexMap (resDual v) t) (fun v ↦ quotComplexMap (gDual v) t)
        (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t)
        (fun v p q ↦ quotCup (cupLoc v p q) t) (fun v ↦ quotComplexMap (resE v) t)
        (quotInv inv t) i (quotSelmerFwd resDual gDual t i (quotMk y))
        (quotSelmerFwd res g t (3 - i) (quotMk z)) (quotMk C) =
      (quotSubmodule D t).mkQ (poitouTateRaw resDual gDual res g cupLoc resE inv i y z C) := by
  dsimp only [poitouTateRaw]; rw [map_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [selmerLam_quotSelmerFwd_quotMk, selmerFst_quotSelmerFwd_quotMk,
    selmerSnd_quotSelmerFwd_quotMk, quotMap_quotMk, quotCup_quotMk, quot_castX_mk, quotMk_u_smul,
    quotMk_add]
  rfl

include htGD htUD htLD htE4 hcob3Quot in
/-- Adjunction of the Bockstein homomorphism with the specialized Poitou–Tate Selmer pairing:
`⟨β y, z⟩_{PT} + (-1)^i ⟨y, β z⟩_{PT} = 0` in `D ⧸ t D`. -/
theorem poitouTateSelmerPairing_bockstein_adj
    (htG : ∀ k : ℤ, Function.Injective (fun x : Cglob.X k ↦ t • x))
    (htU : ∀ v k, Function.Injective (fun x : (U v).X k ↦ t • x))
    (htL : ∀ v k, Function.Injective (fun x : (Cloc v).X k ↦ t • x))
    (htD : Function.Injective (fun d : D ↦ t • d)) (i : ℤ)
    (y : selmerH (fun v ↦ quotComplexMap (resDual v) t) (fun v ↦ quotComplexMap (gDual v) t) i)
    (z : selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t)
      (3 - (i + 1))) :
    poitouTateSelmerPairing (fun v ↦ quotComplexMap (resDual v) t)
        (fun v ↦ quotComplexMap (gDual v) t) (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t) (fun p q ↦ quotCup (cupGlob p q) t)
        (fun v p q ↦ quotCup (cupLoc v p q) t) (fun v ↦ quotComplexMap (resE v) t)
        (quotInv inv t) (quot_hglobLeibniz cupGlob hglobLeibniz t)
        (quot_hlocLeibniz cupLoc hlocLeibniz t)
        (quot_hresCup resDual res cupGlob cupLoc resE hresCup t)
        (quot_horth gDual g cupLoc horth t) (quot_hinv_d inv hinv_d t)
        (quot_hrec resE inv t htE4 hcob3 hrec) hcob3Quot (i + 1)
        ((selmerBockstein resDual gDual t htGD htUD htLD i).hom y) z +
      i.negOnePow • poitouTateSelmerPairing (fun v ↦ quotComplexMap (resDual v) t)
        (fun v ↦ quotComplexMap (gDual v) t) (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t) (fun p q ↦ quotCup (cupGlob p q) t)
        (fun v p q ↦ quotCup (cupLoc v p q) t) (fun v ↦ quotComplexMap (resE v) t)
        (quotInv inv t) (quot_hglobLeibniz cupGlob hglobLeibniz t)
        (quot_hlocLeibniz cupLoc hlocLeibniz t)
        (quot_hresCup resDual res cupGlob cupLoc resE hresCup t)
        (quot_horth gDual g cupLoc horth t) (quot_hinv_d inv hinv_d t)
        (quot_hrec resE inv t htE4 hcob3 hrec) hcob3Quot i y
        ((eqToHom (congrArg
          (fun k : ℤ ↦ (selmerComplex (fun v ↦ quotComplexMap (res v) t)
            (fun v ↦ quotComplexMap (g v) t)).homology k)
          (by omega : 3 - (i + 1) + 1 = 3 - i))).hom
          ((selmerBockstein res g t htG htU htL (3 - (i + 1))).hom z)) = 0 := by
  let S'q := selmerComplex (fun v ↦ quotComplexMap (resDual v) t)
    (fun v ↦ quotComplexMap (gDual v) t)
  let Sq := selmerComplex (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t)
  obtain ⟨cy, rfl⟩ := S'q.moduleCat_homologyπ_surjective i y
  obtain ⟨cz, rfl⟩ := Sq.moduleCat_homologyπ_surjective (3 - (i + 1)) z
  obtain ⟨y₀, a, hya, ha_cyc, hy₀⟩ := quotSelmer_lift_cycle t resDual gDual htGD htUD htLD i cy
  obtain ⟨z₀, b, hzb, hb_cyc, hz₀⟩ :=
    quotSelmer_lift_cycle t res g htG htU htL (3 - (i + 1)) cz
  have hyq_sel : (S'q.d i (i + 1)).hom (quotSelmerFwd resDual gDual t i (quotMk y₀)) = 0 := by
    rw [hy₀, S'q.moduleCat_d_iCycles_apply]
  have haq_sel : (S'q.d (i + 1) (i + 1 + 1)).hom
      (quotSelmerFwd resDual gDual t (i + 1) (quotMk a)) = 0 := by
    have hq : ((quotComplex (selmerComplex resDual gDual) t).d (i + 1) (i + 1 + 1)).hom
        (quotMk a) = 0 := by rw [quotMk_d, ha_cyc]; rfl
    change (S'q.d (i + 1) (i + 1 + 1)).hom
      (((quotSelmerComplexIso resDual gDual t).hom.f (i + 1)).hom (quotMk a)) = 0
    rw [HomologicalComplex.Hom.comm_apply, hq, map_zero]
  have hzq_sel : (Sq.d (3 - (i + 1)) (3 - (i + 1) + 1)).hom
      (quotSelmerFwd res g t (3 - (i + 1)) (quotMk z₀)) = 0 := by
    rw [hz₀, Sq.moduleCat_d_iCycles_apply]
  have hbq_raw : (Sq.d (3 - (i + 1) + 1) (3 - (i + 1) + 1 + 1)).hom
      (quotSelmerFwd res g t (3 - (i + 1) + 1) (quotMk b)) = 0 := by
    have hq : ((quotComplex (selmerComplex res g) t).d (3 - (i + 1) + 1)
        (3 - (i + 1) + 1 + 1)).hom (quotMk b) = 0 := by rw [quotMk_d, hb_cyc]; rfl
    change (Sq.d (3 - (i + 1) + 1) (3 - (i + 1) + 1 + 1)).hom
      (((quotSelmerComplexIso res g t).hom.f (3 - (i + 1) + 1)).hom (quotMk b)) = 0
    rw [HomologicalComplex.Hom.comm_apply, hq, map_zero]
  have hy_eq : (S'q.homologyπ i).hom cy = (S'q.homologyπ i).hom (S'q.moduleCatCyclesMk
      (quotSelmerFwd resDual gDual t i (quotMk y₀)) (i + 1) (by simp) hyq_sel) := by
    congr 1; exact S'q.moduleCat_iCycles_injective i
      (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk, hy₀])
  have hz_eq : (Sq.homologyπ (3 - (i + 1))).hom cz = (Sq.homologyπ (3 - (i + 1))).hom
      (Sq.moduleCatCyclesMk (quotSelmerFwd res g t (3 - (i + 1)) (quotMk z₀))
        (3 - (i + 1) + 1) (by simp) hzq_sel) := by
    congr 1; exact Sq.moduleCat_iCycles_injective (3 - (i + 1))
      (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk, hz₀])
  rw [hy_eq, hz_eq,
    selmerBockstein_homologyπ resDual gDual t htGD htUD htLD i y₀ a hya hyq_sel ha_cyc haq_sel,
    selmerBockstein_homologyπ res g t htG htU htL (3 - (i + 1)) z₀ b hzb hzq_sel hb_cyc hbq_raw]
  let b' := ((selmerComplex res g).XIsoOfEq (by omega : 3 - (i + 1) + 1 = 3 - i)).hom.hom b
  have hb'_cyc : ((selmerComplex res g).d (3 - i) (3 - i + 1)).hom b' = 0 := by
    dsimp [b']; rw [castX_d, ← d_castX (selmerComplex res g)
      (by omega : 3 - (i + 1) + 1 + 1 = 3 - i + 1), hb_cyc, map_zero]
  have hbq_sel : (Sq.d (3 - i) (3 - i + 1)).hom
      (quotSelmerFwd res g t (3 - i) (quotMk b')) = 0 := by
    have hq : ((quotComplex (selmerComplex res g) t).d (3 - i) (3 - i + 1)).hom
        (quotMk b') = 0 := by rw [quotMk_d, hb'_cyc]; rfl
    change (Sq.d (3 - i) (3 - i + 1)).hom
      (((quotSelmerComplexIso res g t).hom.f (3 - i)).hom (quotMk b')) = 0
    rw [HomologicalComplex.Hom.comm_apply, hq, map_zero]
  have hcast_b_val : (Sq.XIsoOfEq (by omega : 3 - (i + 1) + 1 = 3 - i)).hom.hom
        (quotSelmerFwd res g t (3 - (i + 1) + 1) (quotMk b)) =
      quotSelmerFwd res g t (3 - i) (quotMk b') := by
    change (Sq.XIsoOfEq (by omega : 3 - (i + 1) + 1 = 3 - i)).hom.hom
        (((quotSelmerComplexIso res g t).hom.f (3 - (i + 1) + 1)).hom (quotMk b)) =
      ((quotSelmerComplexIso res g t).hom.f (3 - i)).hom (quotMk b')
    rw [← hom_castX (quotSelmerComplexIso res g t).hom (by omega : 3 - (i + 1) + 1 = 3 - i)
      (quotMk b), quot_castX_mk]
  have hcast_b : (eqToHom (congrArg (fun k : ℤ ↦ Sq.homology k)
        (by omega : 3 - (i + 1) + 1 = 3 - i))).hom
      ((Sq.homologyπ (3 - (i + 1) + 1)).hom (Sq.moduleCatCyclesMk
        (quotSelmerFwd res g t (3 - (i + 1) + 1) (quotMk b))
        (3 - (i + 1) + 1 + 1) (by simp) hbq_raw)) =
      (Sq.homologyπ (3 - i)).hom (Sq.moduleCatCyclesMk
        (quotSelmerFwd res g t (3 - i) (quotMk b')) (3 - i + 1) (by simp) hbq_sel) := by
    rw [hCast_homologyπ_cyclesMk (K := Sq) (by omega : 3 - (i + 1) + 1 = 3 - i) _ hbq_raw
      (by rw [hcast_b_val]; exact hbq_sel)]
    congr 1; apply Sq.moduleCat_iCycles_injective
    simp only [HomologicalComplex.iCycles_moduleCatCyclesMk, hcast_b_val]
  rw [hcast_b]
  obtain ⟨C₁q, hC₁q⟩ := hcob3Quot _ (cup_three_cocycle_d (fun p q ↦ quotCup (cupGlob p q) t)
    (quot_hglobLeibniz cupGlob hglobLeibniz t)
    ((selmerComplex_d_eq_zero_iff _ _ (i + 1) _).1 haq_sel).1
    ((selmerComplex_d_eq_zero_iff _ _ (3 - (i + 1)) _).1 hzq_sel).1)
  obtain ⟨C₁, hC₁⟩ := Submodule.Quotient.mk_surjective _ C₁q
  have hw₁_ex : ∃ w₁ : Eglob.X 3, t • w₁ = (Eglob.d 2 3).hom C₁ -
      (Eglob.XIsoOfEq (by omega : (i + 1) + (3 - (i + 1)) = 3)).hom.hom
        (cupGlob (i + 1) (3 - (i + 1)) (selmerFst a) (selmerFst z₀)) := by
    rw [← quotMk_eq_iff]; change ((quotComplex Eglob t).d 2 3).hom (Submodule.Quotient.mk C₁) = _
    rw [hC₁, hC₁q]
    simp only [selmerFst_quotSelmerFwd_quotMk, quotCup_quotMk, quot_castX_mk]
  obtain ⟨w₁, hw₁⟩ := hw₁_ex
  obtain ⟨C₂q, hC₂q⟩ := hcob3Quot _ (cup_three_cocycle_d (fun p q ↦ quotCup (cupGlob p q) t)
    (quot_hglobLeibniz cupGlob hglobLeibniz t)
    ((selmerComplex_d_eq_zero_iff _ _ i _).1 hyq_sel).1
    ((selmerComplex_d_eq_zero_iff _ _ (3 - i) _).1 hbq_sel).1)
  obtain ⟨C₂, hC₂⟩ := Submodule.Quotient.mk_surjective _ C₂q
  have hw₂_ex : ∃ w₂ : Eglob.X 3, t • w₂ = (Eglob.d 2 3).hom C₂ -
      (Eglob.XIsoOfEq (by omega : i + (3 - (i + 1) + 1) = 3)).hom.hom
        (cupGlob i (3 - (i + 1) + 1) (selmerFst y₀) (selmerFst b)) := by
    rw [← quotMk_eq_iff]
    have hq : quotMk ((Eglob.d 2 3).hom C₂) =
        ((quotComplex Eglob t).XIsoOfEq (by omega : i + (3 - i) = 3)).hom.hom
          (quotCup (cupGlob i (3 - i)) t
            (selmerFst (quotSelmerFwd resDual gDual t i (quotMk y₀)))
            (selmerFst (quotSelmerFwd res g t (3 - i) (quotMk b')))) := by
      change ((quotComplex Eglob t).d 2 3).hom (Submodule.Quotient.mk C₂) = _
      rw [hC₂, hC₂q]
    rw [hq]
    simp only [selmerFst_quotSelmerFwd_quotMk, quotCup_quotMk, quot_castX_mk]
    change quotMk _ = quotMk ((Eglob.XIsoOfEq (by omega : i + (3 - (i + 1) + 1) = 3)).hom.hom _)
    congr 1; dsimp [b']
    rw [selmerFst_castX, cup_castX_right cupGlob (by omega : 3 - (i + 1) + 1 = 3 - i),
      castX_castX]
  obtain ⟨w₂, hw₂⟩ := hw₂_ex
  rw [poitouTateSelmerPairing_homologyπ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i + 1) _ _ _ _
    (quotMk C₁) (by rw [← hC₁] at hC₁q; exact hC₁q),
    poitouTateSelmerPairing_homologyπ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i _ _ _ _
      (quotMk C₂) (by rw [← hC₂] at hC₂q; exact hC₂q),
    quotSelmer_raw_eq, quotSelmer_raw_eq]
  simp only [Submodule.mkQ_apply]
  rw [quot_u_smul_mk, ← Submodule.Quotient.mk_add]
  simpa [b'] using poitouTateRaw_bockstein_adj resDual gDual res g cupGlob cupLoc resE inv
    hglobLeibniz hlocLeibniz hresCup horth hinv_d hrec hcob3 t htE4 htD i (3 - (i + 1)) (by omega)
    y₀ a hya z₀ b hzb C₁ C₂ w₁ w₂ hw₁ hw₂

/-- Adjunction of Nekovář's height pairing `selmerHeightPairing` with the specialization Bockstein
homomorphism in degree `1`. -/
theorem selmerHeightPairing_adj
    (htG : ∀ k : ℤ, Function.Injective (fun x : Cglob.X k ↦ t • x))
    (htU : ∀ v k, Function.Injective (fun x : (U v).X k ↦ t • x))
    (htL : ∀ v k, Function.Injective (fun x : (Cloc v).X k ↦ t • x))
    (htD : Function.Injective (fun d : D ↦ t • d))
    (y : selmerH (fun v ↦ quotComplexMap (resDual v) t) (fun v ↦ quotComplexMap (gDual v) t) 1)
    (z : selmerH (fun v ↦ quotComplexMap (res v) t) (fun v ↦ quotComplexMap (g v) t) 1) :
    selmerHeightPairing resDual gDual res g cupGlob cupLoc resE inv hglobLeibniz hlocLeibniz
        hresCup horth hinv_d hrec hcob3 t htGD htUD htLD htE4 hcob3Quot y z =
      poitouTateSelmerPairing (fun v ↦ quotComplexMap (resDual v) t)
        (fun v ↦ quotComplexMap (gDual v) t) (fun v ↦ quotComplexMap (res v) t)
        (fun v ↦ quotComplexMap (g v) t) (fun p q ↦ quotCup (cupGlob p q) t)
        (fun v p q ↦ quotCup (cupLoc v p q) t) (fun v ↦ quotComplexMap (resE v) t)
        (quotInv inv t) (quot_hglobLeibniz cupGlob hglobLeibniz t)
        (quot_hlocLeibniz cupLoc hlocLeibniz t)
        (quot_hresCup resDual res cupGlob cupLoc resE hresCup t)
        (quot_horth gDual g cupLoc horth t) (quot_hinv_d inv hinv_d t)
        (quot_hrec resE inv t htE4 hcob3 hrec) hcob3Quot 1 y
        ((selmerBockstein res g t htG htU htL 1).hom z) := by
  have hadj := poitouTateSelmerPairing_bockstein_adj resDual gDual res g cupGlob cupLoc resE inv
    hglobLeibniz hlocLeibniz hresCup horth hinv_d hrec hcob3 t htGD htUD htLD htE4 hcob3Quot
    htG htU htL htD 1 y z
  simpa [selmerHeightPairing, Int.negOnePow_one, Units.neg_smul, one_smul, add_neg_eq_zero]
    using hadj

end HeightAndAdjunction

end Pairing

end RawCoboundary

end PoitouTateSetup

end PairingsAndHeights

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
  dsimp only [degCpxOut, degCpxIn]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_trans, eqToHom_refl,
    ModuleCat.hom_id, LinearMap.id_apply]

private lemma degCpxIn_out {R : Type} [Ring R] {k₀ : ℤ} {M : Type} [AddCommGroup M] [Module R M]
    (x : (degCpx R k₀ M).X k₀) : degCpxIn (degCpxOut x) = x := by
  dsimp only [degCpxOut, degCpxIn]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_trans, eqToHom_refl,
    ModuleCat.hom_id, LinearMap.id_apply]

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
    degCup 1 1 x y = degCpxIn (degCpxOut x * degCpxOut y) := by
  dsimp only [degCup]; simp only [↓reduceDIte]; rfl

private lemma degCpx_leibniz {R : Type} [CommRing R] {A B C : CochainComplex (ModuleCat.{0} R) ℤ}
    (hA : ∀ i j, A.d i j = 0) (hB : ∀ i j, B.d i j = 0) (hC : ∀ i j, C.d i j = 0)
    (cup : ∀ p q : ℤ, A.X p →ₗ[R] B.X q →ₗ[R] C.X (p + q)) (p q : ℤ) (x : A.X p) (y : B.X q) :
    (C.d (p + q) (p + q + 1)).hom (cup p q x y) =
      (C.XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
          (cup (p + 1) q ((A.d p (p + 1)).hom x) y) +
        p.negOnePow • (C.XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
          (cup p (q + 1) x ((B.d q (q + 1)).hom y)) := by rw [hA, hB, hC]; simp

private lemma quotPoly_one_ne_zero :
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) 1) ≠ 0 := by
  intro h; obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 ((Ideal.Quotient.eq_zero_iff_mem).1 h)
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hq; simp [pow_two, mul_assoc] at hc

/-- Positive witness over `ℤ`: nontrivial `selmerH` with injective `selmerToGlob` and exact
specialization mod `2`. -/
theorem exists_nontrivial_selmer_complex_int :
    ∃ (ι : Type) (_ : Fintype ι) (Cglob : CochainComplex (ModuleCat.{0} ℤ) ℤ)
      (U Cloc : ι → CochainComplex (ModuleCat.{0} ℤ) ℤ)
      (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v),
      Nontrivial (selmerH res g 1) ∧ Function.Injective (selmerToGlob res g 1).hom ∧
      Function.Exact
        (HomologicalComplex.homologyMap (quotComplexIn (selmerComplex res g) (2 : ℤ)) 1).hom
        ((HomologicalComplex.homologyMap (quotSelmerComplexIso res g (2 : ℤ)).hom 1).hom.comp
          (HomologicalComplex.homologyMap
            (quotComplexProj (selmerComplex res g) (2 : ℤ)) 1).hom) := by
  let C := degCpx ℤ 1 ℤ
  have hcyc : ((selmerComplex (fun _ : Fin 1 ↦ 𝟙 C) (fun _ ↦ 𝟙 C)).d 1 2).hom
      (selmerMk _ _ (degCpxIn 1) (fun _ ↦ degCpxIn 1) 0) = 0 := by
    change ((selmerComplex _ _).d 1 (1 + 1)).hom _ = 0
    rw [selmerComplex_d_eq_zero_iff]; exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ (sub_zero _).symm⟩
  have hne : ((selmerComplex (fun _ : Fin 1 ↦ 𝟙 C) (fun _ ↦ 𝟙 C)).homologyπ 1).hom
      ((selmerComplex _ _).moduleCatCyclesMk (selmerMk _ _ (degCpxIn 1) (fun _ ↦ degCpxIn 1) 0)
        2 (by simp) hcyc) ≠ 0 := by
    intro h0; rw [(selmerComplex _ _).moduleCat_homologyπ_eq_zero_iff (m := 0) (by simp)] at h0
    obtain ⟨b, hb⟩ := h0; have hi := congrArg ((selmerComplex _ _).iCycles 1).hom hb
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk] at hi
    have hbf := congrArg (fun x ↦ degCpxOut (selmerFst x)) hi
    rw [selmerFst_d (by omega) b, show (C.d 0 1).hom (selmerFst b) = 0 from rfl, map_zero,
      selmerFst_selmerMk, degCpxOut_in] at hbf
    omega
  have h2 := degCpx_smul_inj (R := ℤ) 1 (2 : ℤ) (fun x y (hxy : (2 : ℤ) • x = (2 : ℤ) • y) ↦ by
    change (2 : ℤ) * x = (2 : ℤ) * y at hxy; omega)
  have hsub0 : Subsingleton (C.homology 0) :=
    subsingleton_homology_of_subsingleton_X C 0 (degCpx_subsingleton (by decide))
  refine ⟨Fin 1, inferInstance, C, fun _ ↦ C, fun _ ↦ C, fun _ ↦ 𝟙 C, fun _ ↦ 𝟙 C, ⟨⟨_, 0, hne⟩⟩,
    selmer_one_injective_of_surjective _ _ (fun _ ↦ ⟨0, 0, fun _ ↦ @Subsingleton.elim _ hsub0 _ _⟩)
      (fun _ _ _ h ↦ by simpa [HomologicalComplex.homologyMap_id] using h),
    (selmer_quotComplex_exact _ _ (2 : ℤ) h2 (fun _ ↦ h2) (fun _ ↦ h2) 1).1⟩

/-- Positive witness over `ℚ[X] ⧸ (X²)`: nontrivial `poitouTateSelmerPairing`. -/
theorem exists_nontrivial_poitouTateSelmerPairing_quotPoly :
    let Q := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}
    ∃ (CglobDual Cglob Eglob : CochainComplex (ModuleCat.{0} Q) ℤ)
      (UDual ClocDual U Cloc Eloc : Bool → CochainComplex (ModuleCat.{0} Q) ℤ)
      (resDual : ∀ v : Bool, CglobDual ⟶ ClocDual v) (gDual : ∀ v : Bool, UDual v ⟶ ClocDual v)
      (res : ∀ v : Bool, Cglob ⟶ Cloc v) (g : ∀ v : Bool, U v ⟶ Cloc v)
      (cupGlob : ∀ p q : ℤ, CglobDual.X p →ₗ[Q] Cglob.X q →ₗ[Q] Eglob.X (p + q))
      (cupLoc : ∀ (v : Bool) (p q : ℤ),
        (ClocDual v).X p →ₗ[Q] (Cloc v).X q →ₗ[Q] (Eloc v).X (p + q))
      (resE : ∀ v : Bool, Eglob ⟶ Eloc v) (inv : ∀ v : Bool, (Eloc v).X 2 →ₗ[Q] Q)
      (hglobLeibniz : _) (hlocLeibniz : _) (hresCup : _) (horth : _) (hinv_d : _) (hrec : _)
      (hcob3 : _) (y : selmerH resDual gDual 2) (z : selmerH res g 1),
      Nontrivial Q ∧ poitouTateSelmerPairing resDual gDual res g cupGlob cupLoc resE inv
        hglobLeibniz hlocLeibniz hresCup horth hinv_d hrec hcob3 2 y z ≠ 0 := by
  let Q := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}
  let C1 := degCpx Q 1 Q; let Z0 := zeroCpx Q; let E2 := degCpx Q 2 Q
  let U : Bool → CochainComplex (ModuleCat.{0} Q) ℤ := fun v ↦ if v then C1 else Z0
  let res : ∀ _ : Bool, C1 ⟶ C1 := fun v ↦ if v then 𝟙 C1 else 0
  let g : ∀ v : Bool, U v ⟶ C1 := fun v ↦ if hv : v then eqToHom (by simp [U, hv]) else 0
  let inv : ∀ _ : Bool, E2.X 2 →ₗ[Q] Q := fun v ↦ if v then degCpxOut else 0
  let resDual : ∀ _ : Bool, C1 ⟶ C1 := fun _ ↦ 0
  let gDual : ∀ _ : Bool, Z0 ⟶ C1 := fun _ ↦ 0
  let y₀ : (selmerComplex resDual gDual).X 2 :=
    selmerMk resDual gDual 0 0 (fun v ↦ if v then degCpxIn 1 else 0)
  let z₀ : (selmerComplex res g).X 1 := selmerMk res g (degCpxIn 1)
    (fun v ↦ if hv : v then (eqToHom (by simp [U, hv] : C1.X 1 = (U v).X 1)).hom (degCpxIn 1)
      else 0) 0
  have hy₀ : ((selmerComplex resDual gDual).d 2 3).hom y₀ = 0 := by
    change ((selmerComplex resDual gDual).d 2 (2 + 1)).hom y₀ = 0
    rw [selmerComplex_d_eq_zero_iff]
    exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ (sub_zero _).symm⟩
  have hz₀ : ((selmerComplex res g).d 1 2).hom z₀ = 0 := by
    change ((selmerComplex res g).d 1 (1 + 1)).hom z₀ = 0
    rw [selmerComplex_d_eq_zero_iff]
    exact ⟨rfl, fun v ↦ by cases v <;> rfl, fun v ↦ by cases v <;> simp [z₀, res, g, U]⟩
  have hgl := degCpx_leibniz (R := Q) (A := C1) (B := C1) (C := Z0)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ 0)
  have hll := fun (_ : Bool) ↦ degCpx_leibniz (R := Q) (A := C1) (B := C1) (C := E2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) degCup
  have hrc : ∀ v p q x y, ((0 : Z0 ⟶ E2).f (p + q)).hom (0 : Z0.X (p + q)) =
      degCup p q (((resDual v).f p).hom x) (((res v).f q).hom y) := by
    intro v p q x y; simp [resDual]
  have horth : ∀ v p q x y,
      degCup p q (((gDual v).f p).hom x) (((g v).f q).hom y) = 0 := by
    intro v p q x y; simp [gDual]
  have hinv_d_pf : ∀ (v : Bool) (b : E2.X 1), inv v ((E2.d 1 2).hom b) = 0 :=
    fun v _ ↦ map_zero (inv v)
  have hrec_pf : ∀ c : Z0.X 2, (Z0.d 2 3).hom c = 0 →
      ∑ v : Bool, inv v ((0 : Z0 ⟶ E2).f 2 |>.hom c) = 0 :=
    fun _ _ ↦ by simp
  have hcob3_pf : ∀ c : Z0.X 3, (Z0.d 3 4).hom c = 0 → ∃ b : Z0.X 2, (Z0.d 2 3).hom b = c :=
    fun c _ ↦ ⟨0, Subsingleton.elim _ _⟩
  refine ⟨C1, C1, Z0, fun _ ↦ Z0, fun _ ↦ C1, U, fun _ ↦ C1, fun _ ↦ E2, resDual, gDual, res,
    g, fun _ _ ↦ 0, fun _ ↦ degCup, fun _ ↦ 0, inv, hgl, hll, hrc, horth,
    hinv_d_pf, hrec_pf, hcob3_pf,
    ((selmerComplex resDual gDual).homologyπ 2).hom
      ((selmerComplex resDual gDual).moduleCatCyclesMk y₀ 3 (by simp) hy₀),
    ((selmerComplex res g).homologyπ 1).hom
      ((selmerComplex res g).moduleCatCyclesMk z₀ 2 (by simp) hz₀),
    ⟨⟨Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) 1, 0,
      quotPoly_one_ne_zero⟩⟩, ?_⟩
  have hpt : poitouTateSelmerPairing resDual gDual res g (fun _ _ ↦ 0) (fun _ ↦ degCup)
      (fun _ ↦ 0) inv hgl hll hrc horth hinv_d_pf hrec_pf hcob3_pf 2
      (((selmerComplex resDual gDual).homologyπ 2).hom
        ((selmerComplex resDual gDual).moduleCatCyclesMk y₀ 3 (by simp) hy₀))
      (((selmerComplex res g).homologyπ 1).hom
        ((selmerComplex res g).moduleCatCyclesMk z₀ 2 (by simp) hz₀)) =
      poitouTateRaw (Eglob := Z0) resDual gDual res g (fun _ ↦ degCup) (fun _ ↦ 0) inv 2 y₀ z₀
        0 :=
    poitouTateSelmerPairing_homologyπ resDual gDual res g (fun _ _ ↦ 0) (fun _ ↦ degCup)
      (fun _ ↦ 0) inv hgl hll hrc horth hinv_d_pf hrec_pf hcob3_pf 2 y₀ hy₀ z₀
      (by simpa using hz₀) 0 rfl
  have hraw : poitouTateRaw (Eglob := Z0) resDual gDual res g (fun _ ↦ degCup) (fun _ ↦ 0) inv 2
      y₀ z₀ 0 ≠ 0 := by
    rw [poitouTateRaw_def]
    have hz2 : ((gDual true).f 2).hom (selmerSnd y₀ true) = 0 := by simp [gDual]
    have hz3 : ((0 : Z0 ⟶ E2).f 2).hom (0 : Z0.X 2) = 0 := map_zero _
    simp only [Fintype.sum_bool, y₀, z₀, res, inv, selmerFst_selmerMk, selmerLam_selmerMk,
      ↓reduceIte, Bool.false_eq_true, LinearMap.zero_apply, add_zero]
    rw [hz2, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero, hz3, add_zero]
    change degCpxOut (degCup 1 1 (degCpxIn 1) (degCpxIn 1)) ≠ 0
    rw [degCup_one_one, degCpxOut_in, degCpxOut_in, mul_one]
    exact quotPoly_one_ne_zero
  rw [hpt]; exact hraw

/-- Negative witness over `ℚ[X] ⧸ (X²)`: failure of `t`-injectivity when `t = X mod (X²)`. -/
theorem exists_not_selmer_smul_injective_quotPoly :
    let Q := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}
    ∃ (ι : Type) (_ : Fintype ι) (Cglob : CochainComplex (ModuleCat.{0} Q) ℤ)
      (U Cloc : ι → CochainComplex (ModuleCat.{0} Q) ℤ)
      (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) (t : Q),
      t ≠ 0 ∧ Nontrivial ((selmerComplex res g).X 1) ∧
      ¬ Function.Injective (fun x : (selmerComplex res g).X 1 ↦ t • x) := by
  let Q := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}
  let t : Q := Ideal.Quotient.mk _ Polynomial.X
  have ht : t ≠ 0 := by
    intro h; obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 ((Ideal.Quotient.eq_zero_iff_mem).1 h)
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hq; simp [pow_two, mul_assoc] at hc
  let C1 := degCpx Q 1 Q; let Z0 := zeroCpx Q
  let res₀ : ∀ _ : Bool, C1 ⟶ Z0 := fun _ ↦ 0
  let g₀ : ∀ _ : Bool, Z0 ⟶ Z0 := fun _ ↦ 0
  refine ⟨Bool, inferInstance, C1, fun _ ↦ Z0, fun _ ↦ Z0, res₀, g₀, t, ht,
    ⟨⟨selmerMk res₀ g₀ (degCpxIn 1) 0 0, 0, fun h ↦ quotPoly_one_ne_zero (by
      have hx := congrArg (fun x ↦ degCpxOut (selmerFst x)) h
      rw [selmerFst_selmerMk, degCpxOut_in,
        show selmerFst (0 : (selmerComplex res₀ g₀).X 1) = 0 from rfl, map_zero] at hx
      exact hx)⟩⟩,
    fun hinj ↦ ht ?_⟩
  have h0 : t • selmerMk res₀ g₀ (degCpxIn t) 0 0 = t • (0 : (selmerComplex res₀ g₀).X 1) := by
    refine selmerComplex_X_ext ?_ (funext fun _ ↦ Subsingleton.elim _ _)
      (funext fun _ ↦ Subsingleton.elim _ _)
    have ht2 : t * t = 0 := by
      dsimp only [t]; rw [← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [show selmerFst (t • selmerMk res₀ g₀ (degCpxIn t) 0 0) = t • degCpxIn t from rfl,
      show selmerFst (t • (0 : (selmerComplex res₀ g₀).X 1)) = t • 0 from rfl,
      smul_zero, ← map_smul, smul_eq_mul, ht2, map_zero]
  have hx := congrArg (fun x ↦ degCpxOut (selmerFst x)) (hinj h0)
  rw [selmerFst_selmerMk, degCpxOut_in,
    show selmerFst (0 : (selmerComplex res₀ g₀).X 1) = 0 from rfl, map_zero] at hx
  exact hx

/-- Negative witness over `ℤ`: failure of `selmerToGlob` injectivity when `g⁰ - res⁰` fails to be
surjective. -/
theorem exists_not_selmerToGlob_injective_int :
    ∃ (ι : Type) (_ : Fintype ι) (Cglob : CochainComplex (ModuleCat.{0} ℤ) ℤ)
      (U Cloc : ι → CochainComplex (ModuleCat.{0} ℤ) ℤ)
      (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v),
      Nontrivial (selmerH res g 1) ∧ ¬ Function.Injective (selmerToGlob res g 1).hom := by
  let Z0 := zeroCpx ℤ; let L0 := degCpx ℤ 0 ℤ
  let Cloc : Bool → CochainComplex (ModuleCat.{0} ℤ) ℤ := fun v ↦ if v then L0 else Z0
  let res : ∀ v : Bool, Z0 ⟶ Cloc v := fun _ ↦ 0
  let g : ∀ v : Bool, Z0 ⟶ Cloc v := fun _ ↦ 0
  let z : (selmerComplex res g).X 1 :=
    selmerMk res g 0 0 (fun v ↦ if hv : v then
      (eqToHom (by simp [Cloc, hv] : L0.X 0 = (Cloc v).X 0)).hom (degCpxIn 1) else 0)
  have hz : ((selmerComplex res g).d 1 2).hom z = 0 := by
    change ((selmerComplex res g).d 1 (1 + 1)).hom z = 0
    rw [selmerComplex_d_eq_zero_iff]
    exact ⟨rfl, fun _ ↦ rfl, fun v ↦ by cases v <;> exact (sub_zero _).symm⟩
  let c := ((selmerComplex res g).homologyπ 1).hom
    ((selmerComplex res g).moduleCatCyclesMk z 2 (by simp) hz)
  have hc : c ≠ 0 := by
    intro h0; rw [(selmerComplex res g).moduleCat_homologyπ_eq_zero_iff (m := 0) (by simp)] at h0
    obtain ⟨b, hb⟩ := h0; have hi := congrArg ((selmerComplex res g).iCycles 1).hom hb
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk] at hi
    have hlam := congrFun (congrArg selmerLam hi) true; rw [selmerLam_d (by omega) b true] at hlam
    rw [show ((g true).f 0).hom (selmerSnd b true) = 0 from rfl,
      show ((res true).f 0).hom (selmerFst b) = 0 from rfl,
      show ((Cloc true).d (0 - 1) 0).hom (selmerLam b true) = 0 from rfl,
      sub_zero, sub_zero, map_zero] at hlam
    have hzero : (degCpxIn (R := ℤ) (1 : ℤ) : L0.X 0) = 0 := by
      have hlam' : (eqToHom (by simp [Cloc] : L0.X 0 = (Cloc true).X 0)).hom
          (degCpxIn (R := ℤ) (1 : ℤ) : L0.X 0) = 0 := by
        simpa [z, res, g, selmerLam_selmerMk] using hlam.symm
      have h' := congrArg (eqToHom (by simp [Cloc] : (Cloc true).X 0 = L0.X 0)).hom hlam'
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_trans, eqToHom_refl,
        ModuleCat.hom_id, LinearMap.id_apply, map_zero] at h'
      exact h'
    have h1 := congrArg degCpxOut hzero; rw [degCpxOut_in, map_zero] at h1; omega
  have hsub1 : Subsingleton (Z0.homology 1) :=
    subsingleton_homology_of_subsingleton_X Z0 1 (zeroCpx_subsingleton ℤ 1)
  refine ⟨Bool, inferInstance, Z0, fun _ ↦ Z0, Cloc, res, g, ⟨⟨c, 0, hc⟩⟩, ?_⟩
  intro hinj; apply hc; apply hinj; exact @Subsingleton.elim _ hsub1 _ _

end Witnesses
end NumberTheory
