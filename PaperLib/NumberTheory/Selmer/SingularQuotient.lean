module

public import PaperLib.NumberTheory.Selmer.Complex
public import Mathlib.Algebra.Field.NegOnePow

/-!
# Singular Quotient Complexes, Connecting Maps, and Local Singular Pairings

This module develops Nekovář's singular quotient complexes `cone(U →[-g] Cloc)`, global-to-singular
localization maps, singular connecting homomorphisms into Selmer cohomology, local singular
pairings, and specialization `C / tC` compatibility on top of
`PaperLib.NumberTheory.Selmer.Complex`:

1. **Singular quotient complexes (`SingularQuotient`)**:
   * `NumberTheory.singularQuotientComplex`, `NumberTheory.singMk`, `NumberTheory.singFst`,
     `NumberTheory.singSnd`, `NumberTheory.singularQuotient_X_ext`,
     `NumberTheory.singularQuotientComplex_d_apply`,
     `NumberTheory.singularQuotientComplex_d_eq_zero_iff`: singular quotient complex
     `cone(U →[-g] Cloc)` and its cochain API.
   * `NumberTheory.globToSingular`, `NumberTheory.globToSingular_homologyπ`,
     `NumberTheory.singularQuotientToSelmer`, `NumberTheory.singularQuotientDelta`,
     `NumberTheory.singularQuotientDelta_homologyπ`: global-to-singular localization and singular
     connecting homomorphism `∂ : H^i(∏ v, Ũ_v) ⟶ R^{i+1}Γ(res, g)`.
2. **Local singular pairings (`LocalSingular`)**:
   * `NumberTheory.localSingularPairing`, `NumberTheory.localSingularPairing_homologyπ`: local
     singular pairing `H^i(Ũ'_v) →ₗ[R] H^{2-i}(U_v) →ₗ[R] D`.
3. **Specialization of singular quotient complexes (`SingularSpecialization`)**:
   * `NumberTheory.quotSingularFwd`, `NumberTheory.quotSingularIso`,
     `NumberTheory.singularQuotientToSq`, `NumberTheory.singularQuotientToSq_f_apply`,
     `NumberTheory.piComplexProj_singularQuotientToSq_f`: isomorphism
     `(Ũ_v) / t(Ũ_v) ≅ Ũ_v(g mod t)` and multiplication-by-`t` map `Ũ_v / t ⟶ Ũ_v / t²`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace NumberTheory

universe u v

section Helpers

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
        (K.moduleCatCyclesMk ((K.XIsoOfEq h).hom.hom x) (b + 1) (by simp) hx') := by
  subst h; rfl

private lemma hom_comm_apply {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ L) (i j : ℤ) (x : K.X i) :
    (L.d i j).hom ((φ.f i).hom x) = (φ.f j).hom ((K.d i j).hom x) :=
  HomologicalComplex.Hom.comm_apply φ i j x

end Helpers

section SingularQuotient

variable {R : Type u} [Ring R]

/-- Underlying cochain module `U.X (i + 1) × Cloc.X i` of `singularQuotientComplex g`. -/
abbrev singularQuotientCochain (U Cloc : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) : Type v :=
  U.X (i + 1) × Cloc.X i

/-- Singular quotient complex `cone(U →[-g] Cloc)` with differential
`d(u, c) = (-d u, -g u + d c)`. -/
def singularQuotientComplex {U Cloc : CochainComplex (ModuleCat.{v} R) ℤ} (g : U ⟶ Cloc) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X i := ModuleCat.of R (singularQuotientCochain U Cloc i)
  d i j := if h : j = i + 1 then (by
    subst h; exact ModuleCat.ofHom
      { toFun := fun (p : singularQuotientCochain U Cloc i) ↦
          (-((U.d (i + 1) (i + 1 + 1)).hom p.1),
            -((g.f (i + 1)).hom p.1) + ((Cloc.d i (i + 1)).hom p.2))
        map_add' := fun _ _ ↦ Prod.ext (by simp only [Prod.fst_add, map_add]; abel)
          (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext (by simp only [Prod.smul_fst, map_smul, smul_neg]; rfl)
          (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_neg]; rfl) })
    else 0
  shape i j hij := by have h : ¬ j = i + 1 := fun hji ↦ hij (by simp [hji]); simp [h]
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk; subst hij hjk; simp only [↓reduceDIte]
    refine ModuleCat.hom_ext (LinearMap.ext fun (p : singularQuotientCochain U Cloc i) ↦
      Prod.ext ?_ ?_)
    · dsimp; simp only [map_neg, HomologicalComplex.d_comp_d_apply, neg_zero]
    · dsimp; simp only [map_neg, map_add, HomologicalComplex.d_comp_d_apply,
        HomologicalComplex.Hom.comm_apply, neg_neg, add_zero, add_neg_cancel]

/-- Construct a degree-`i` cochain of `singularQuotientComplex g`. -/
def singMk {U Cloc : CochainComplex (ModuleCat.{v} R) ℤ} (g : U ⟶ Cloc) {i : ℤ}
    (u : U.X (i + 1)) (c : Cloc.X i) : (singularQuotientComplex g).X i :=
  show singularQuotientCochain U Cloc i from (u, c)

/-- First (`U`) component of a degree-`i` cochain in `singularQuotientComplex g`. -/
def singFst {U Cloc : CochainComplex (ModuleCat.{v} R) ℤ} {g : U ⟶ Cloc} {i : ℤ}
    (p : (singularQuotientComplex g).X i) : U.X (i + 1) :=
  (show singularQuotientCochain U Cloc i from p).1

/-- Second (`Cloc`) component of a degree-`i` cochain in `singularQuotientComplex g`. -/
def singSnd {U Cloc : CochainComplex (ModuleCat.{v} R) ℤ} {g : U ⟶ Cloc} {i : ℤ}
    (p : (singularQuotientComplex g).X i) : Cloc.X i :=
  (show singularQuotientCochain U Cloc i from p).2

@[simp] theorem singFst_singMk {U Cloc : CochainComplex (ModuleCat.{v} R) ℤ} (g : U ⟶ Cloc)
    {i : ℤ} (u : U.X (i + 1)) (c : Cloc.X i) : singFst (singMk g u c) = u := rfl

@[simp] theorem singSnd_singMk {U Cloc : CochainComplex (ModuleCat.{v} R) ℤ} (g : U ⟶ Cloc)
    {i : ℤ} (u : U.X (i + 1)) (c : Cloc.X i) : singSnd (singMk g u c) = c := rfl

/-- Extensionality for cochains in `singularQuotientComplex g`. -/
theorem singularQuotient_X_ext {U Cloc : CochainComplex (ModuleCat.{v} R) ℤ} {g : U ⟶ Cloc}
    {i : ℤ} {x y : (singularQuotientComplex g).X i}
    (h1 : singFst x = singFst y) (h2 : singSnd x = singSnd y) : x = y :=
  (Prod.ext h1 h2 :
    (show singularQuotientCochain U Cloc i from x) = (show singularQuotientCochain U Cloc i from y))

@[simp] theorem singularQuotientComplex_d_apply {U Cloc : CochainComplex (ModuleCat.{v} R) ℤ}
    (g : U ⟶ Cloc) (i : ℤ) (p : (singularQuotientComplex g).X i) :
    ((singularQuotientComplex g).d i (i + 1)).hom p =
      singMk g (-((U.d (i + 1) (i + 1 + 1)).hom (singFst p)))
        (-((g.f (i + 1)).hom (singFst p)) + ((Cloc.d i (i + 1)).hom (singSnd p))) := by
  have hd : (singularQuotientComplex g).d i (i + 1) = ModuleCat.ofHom
      { toFun := fun (q : singularQuotientCochain U Cloc i) ↦
          (-((U.d (i + 1) (i + 1 + 1)).hom q.1),
            -((g.f (i + 1)).hom q.1) + ((Cloc.d i (i + 1)).hom q.2))
        map_add' := fun _ _ ↦ Prod.ext (by simp only [Prod.fst_add, map_add]; abel)
          (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext (by simp only [Prod.smul_fst, map_smul, smul_neg]; rfl)
          (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_neg]; rfl) } := by
    dsimp only [singularQuotientComplex]; simp only [↓reduceDIte]
  rw [hd]; rfl

theorem singularQuotientComplex_d_eq_zero_iff {U Cloc : CochainComplex (ModuleCat.{v} R) ℤ}
    (g : U ⟶ Cloc) (i : ℤ) (p : (singularQuotientComplex g).X i) :
    ((singularQuotientComplex g).d i (i + 1)).hom p = 0 ↔
      (U.d (i + 1) (i + 1 + 1)).hom (singFst p) = 0 ∧
        ((Cloc.d i (i + 1)).hom (singSnd p) = (g.f (i + 1)).hom (singFst p)) := by
  rw [singularQuotientComplex_d_apply]
  change (Prod.mk _ _ : singularQuotientCochain U Cloc (i + 1)) = (0, 0) ↔ _
  rw [Prod.ext_iff, neg_eq_zero, neg_add_eq_zero, and_congr_right fun _ ↦ eq_comm]

private lemma singFst_castX {U Cloc : CochainComplex (ModuleCat.{v} R) ℤ}
    {g : U ⟶ Cloc} {a b : ℤ} (h : a = b) (p : (singularQuotientComplex g).X a) :
    singFst (((singularQuotientComplex g).XIsoOfEq h).hom.hom p) =
      (U.XIsoOfEq (by omega : a + 1 = b + 1)).hom.hom (singFst p) := by subst h; rfl

private lemma singSnd_castX {U Cloc : CochainComplex (ModuleCat.{v} R) ℤ}
    {g : U ⟶ Cloc} {a b : ℤ} (h : a = b) (p : (singularQuotientComplex g).X a) :
    singSnd (((singularQuotientComplex g).XIsoOfEq h).hom.hom p) =
      (Cloc.XIsoOfEq h).hom.hom (singSnd p) := by subst h; rfl

variable {ι : Type} {Cglob : CochainComplex (ModuleCat.{v} R) ℤ}
  {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}

/-- Degreewise component of `globToSingularChain` in degree `i`. -/
def globToSingularHom (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ) :
    Cglob.X i ⟶ (piComplex (fun v ↦ singularQuotientComplex (g v))).X i :=
  ModuleCat.ofHom
    { toFun := fun x v ↦ singMk (g v) 0 (((res v).f i).hom x)
      map_add' := fun _ _ ↦ funext fun _ ↦
        singularQuotient_X_ext (add_zero _).symm (map_add _ _ _)
      map_smul' := fun _ _ ↦ funext fun _ ↦
        singularQuotient_X_ext (smul_zero _).symm (map_smul _ _ _) }

@[simp] theorem globToSingularHom_apply (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ) (x : Cglob.X i) (v : ι) :
    (globToSingularHom res g i).hom x v = singMk (g v) 0 (((res v).f i).hom x) := rfl

/-- Chain-level localization map `Cglob ⟶ ∏ v, singularQuotientComplex (g v)`. -/
def globToSingularChain (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) :
    Cglob ⟶ piComplex (fun v ↦ singularQuotientComplex (g v)) where
  f i := globToSingularHom res g i
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; obtain rfl : j = i + 1 := hij.symm
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun v ↦ ?_)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      piComplex_d_apply, globToSingularHom_apply, globToSingularHom_apply,
      singularQuotientComplex_d_apply, singFst_singMk, singSnd_singMk, map_zero, neg_zero,
      map_zero, neg_zero, zero_add, HomologicalComplex.Hom.comm_apply]

@[simp] theorem globToSingularChain_f_apply (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ) (x : Cglob.X i) (v : ι) :
    ((globToSingularChain res g).f i).hom x v = singMk (g v) 0 (((res v).f i).hom x) := rfl

/-- Global-to-singular localization map `H^i(Cglob) ⟶ H^i(∏ v, singularQuotientComplex (g v))`. -/
noncomputable def globToSingular (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (i : ℤ) :
    Cglob.homology i ⟶ (piComplex (fun v ↦ singularQuotientComplex (g v))).homology i :=
  HomologicalComplex.homologyMap (globToSingularChain res g) i

/-- Evaluation of `globToSingular` on a cocycle class. -/
theorem globToSingular_homologyπ (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (i : ℤ) (z : Cglob.X i) (hz : (Cglob.d i (i + 1)).hom z = 0)
    (hs : ((piComplex (fun v ↦ singularQuotientComplex (g v))).d i (i + 1)).hom
        (((globToSingularChain res g).f i).hom z) = 0 := by
      rw [HomologicalComplex.Hom.comm_apply, hz, map_zero]) :
    (globToSingular res g i).hom
        ((Cglob.homologyπ i).hom (Cglob.moduleCatCyclesMk z (i + 1) (by simp) hz)) =
      ((piComplex (fun v ↦ singularQuotientComplex (g v))).homologyπ i).hom
        ((piComplex (fun v ↦ singularQuotientComplex (g v))).moduleCatCyclesMk
          (((globToSingularChain res g).f i).hom z) (i + 1) (by simp) hs) := by
  dsimp only [globToSingular]
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]

/-- Degreewise component of `singularQuotientToSelmerChain` in degree `i`. -/
def singularQuotientToSelmerHom (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (i : ℤ) :
    (shiftNegOne (piComplex (fun v ↦ singularQuotientComplex (g v)))).X i ⟶
      (selmerComplex res g).X i :=
  ModuleCat.ofHom
    { toFun := fun (p : ∀ v : ι, (singularQuotientComplex (g v)).X (i - 1)) ↦
        selmerMk res g 0
          (fun v ↦ ((U v).XIsoOfEq (by omega : i - 1 + 1 = i)).hom.hom (singFst (p v)))
          (fun v ↦ singSnd (p v))
      map_add' := fun _ _ ↦
        selmerComplex_X_ext (add_zero _).symm (funext fun _ ↦ map_add _ _ _) rfl
      map_smul' := fun _ _ ↦
        selmerComplex_X_ext (smul_zero _).symm (funext fun _ ↦ map_smul _ _ _) rfl }

@[simp] theorem singularQuotientToSelmerHom_apply (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ)
    (p : (shiftNegOne (piComplex (fun v ↦ singularQuotientComplex (g v)))).X i) :
    (singularQuotientToSelmerHom res g i).hom p =
      selmerMk res g 0
        (fun v ↦ ((U v).XIsoOfEq (by omega : i - 1 + 1 = i)).hom.hom (singFst (p v)))
        (fun v ↦ singSnd (p v)) := rfl

private lemma shiftNegOne_pi_d_apply {K : ι → CochainComplex (ModuleCat.{v} R) ℤ}
    {i j : ℤ} (p : (shiftNegOne (piComplex K)).X i) (v : ι) :
    ((shiftNegOne (piComplex K)).d i j).hom p v = -(((K v).d (i - 1) (j - 1)).hom (p v)) := rfl

/-- Chain-level inclusion `(∏ v, singularQuotientComplex (g v))[-1] ⟶ selmerComplex res g`. -/
def singularQuotientToSelmerChain (res : ∀ v : ι, Cglob ⟶ Cloc v) (g : ∀ v : ι, U v ⟶ Cloc v) :
    shiftNegOne (piComplex (fun v ↦ singularQuotientComplex (g v))) ⟶ selmerComplex res g where
  f i := singularQuotientToSelmerHom res g i
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; obtain rfl : j = i + 1 := hij.symm
    refine ModuleCat.hom_ext (LinearMap.ext fun p ↦ ?_)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      singularQuotientToSelmerHom_apply, singularQuotientToSelmerHom_apply, selmerComplex_d_apply]
    refine selmerComplex_X_ext ?_ (funext fun v ↦ ?_) (funext fun v ↦ ?_)
    · simp only [selmerFst_selmerMk, map_zero]
    · have hc : ((singularQuotientComplex (g v)).d (i - 1) (i + 1 - 1)).hom (p v) =
          ((singularQuotientComplex (g v)).XIsoOfEq (by omega : i - 1 + 1 = i + 1 - 1)).hom.hom
            (((singularQuotientComplex (g v)).d (i - 1) (i - 1 + 1)).hom (p v)) :=
        (d_castX _ (by omega : i - 1 + 1 = i + 1 - 1) (p v)).symm
      have hsf_neg (x : (singularQuotientComplex (g v)).X (i + 1 - 1)) :
          singFst (-x) = -singFst x := rfl
      simp only [selmerSnd_selmerMk, shiftNegOne_pi_d_apply]
      rw [hsf_neg, map_neg, hc, singFst_castX, singularQuotientComplex_d_apply, singFst_singMk,
        map_neg, map_neg, neg_neg, castX_d, d_castX, d_castX]
    · have hc : ((singularQuotientComplex (g v)).d (i - 1) (i + 1 - 1)).hom (p v) =
          ((singularQuotientComplex (g v)).XIsoOfEq (by omega : i - 1 + 1 = i + 1 - 1)).hom.hom
            (((singularQuotientComplex (g v)).d (i - 1) (i - 1 + 1)).hom (p v)) :=
        (d_castX _ (by omega : i - 1 + 1 = i + 1 - 1) (p v)).symm
      have hss_neg (x : (singularQuotientComplex (g v)).X (i + 1 - 1)) :
          singSnd (-x) = -singSnd x := rfl
      simp only [selmerLam_selmerMk, shiftNegOne_pi_d_apply]
      rw [hss_neg, hc, singSnd_castX, singularQuotientComplex_d_apply, singSnd_singMk,
        map_add, map_neg, neg_add, neg_neg]
      simp only [selmerFst_selmerMk, selmerSnd_selmerMk, map_zero, sub_zero,
        hom_castX, map_sub, castX_castX, d_castX]; abel

@[simp] theorem singularQuotientToSelmerChain_f_apply (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ)
    (p : (shiftNegOne (piComplex (fun v ↦ singularQuotientComplex (g v)))).X i) :
    ((singularQuotientToSelmerChain res g).f i).hom p =
      selmerMk res g 0
        (fun v ↦ ((U v).XIsoOfEq (by omega : i - 1 + 1 = i)).hom.hom (singFst (p v)))
        (fun v ↦ singSnd (p v)) := rfl

/-- Induced homology map `H^i((∏ v, singularQuotientComplex (g v))[-1]) ⟶ R^iΓ(res, g)`. -/
noncomputable def singularQuotientToSelmer (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ) :
    (shiftNegOne (piComplex (fun v ↦ singularQuotientComplex (g v)))).homology i ⟶
      selmerH res g i :=
  HomologicalComplex.homologyMap (singularQuotientToSelmerChain res g) i

/-- Singular connecting homomorphism `∂^i : H^i(∏ v, Ũ_v) ⟶ R^{i+1}Γ(res, g)`. -/
noncomputable def singularQuotientDelta (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ) :
    (piComplex (fun v ↦ singularQuotientComplex (g v))).homology i ⟶ selmerH res g (i + 1) :=
  let K := piComplex (fun v ↦ singularQuotientComplex (g v))
  (eqToHom (congrArg (fun k : ℤ ↦ K.homology k) (by omega : i = i + 1 - 1)) :
      K.homology i ⟶ K.homology (i + 1 - 1)) ≫
    (ModuleCat.ofHom (X := K.homology (i + 1 - 1)) (Y := (shiftNegOne K).homology (i + 1))
      (shiftNegOneHomologyEquiv K (i + 1)).symm.toLinearMap) ≫
    singularQuotientToSelmer res g (i + 1)

private lemma pi_sing_castX (g : ∀ v : ι, U v ⟶ Cloc v) {a b : ℤ} (h : a = b)
    (x : (piComplex (fun v ↦ singularQuotientComplex (g v))).X a) (v : ι) :
    ((piComplex (fun v ↦ singularQuotientComplex (g v))).XIsoOfEq h).hom.hom x v =
      singMk (g v) (((U v).XIsoOfEq (by omega : a + 1 = b + 1)).hom.hom (singFst (x v)))
        (((Cloc v).XIsoOfEq h).hom.hom (singSnd (x v))) := by subst h; rfl

/-- Explicit evaluation of `singularQuotientDelta` on cocycle classes. -/
theorem singularQuotientDelta_homologyπ (res : ∀ v : ι, Cglob ⟶ Cloc v)
    (g : ∀ v : ι, U v ⟶ Cloc v) (i : ℤ)
    (uc : (piComplex (fun v ↦ singularQuotientComplex (g v))).X i)
    (huc : ((piComplex (fun v ↦ singularQuotientComplex (g v))).d i (i + 1)).hom uc = 0)
    (hs : ((selmerComplex res g).d (i + 1) (i + 1 + 1)).hom (selmerMk res g 0
        (fun v ↦ singFst (uc v))
        (fun v ↦ ((Cloc v).XIsoOfEq (by omega : i = i + 1 - 1)).hom.hom (singSnd (uc v)))) = 0 :=
      by
        rw [selmerComplex_d_eq_zero_iff]; refine ⟨map_zero _, fun v ↦ ?_, fun v ↦ ?_⟩
        · exact ((singularQuotientComplex_d_eq_zero_iff _ i (uc v)).1 (congrFun huc v)).1
        · rw [selmerFst_selmerMk, selmerSnd_selmerMk, selmerLam_selmerMk, map_zero, castX_d,
            ((singularQuotientComplex_d_eq_zero_iff _ i (uc v)).1 (congrFun huc v)).2, sub_self]) :
    (singularQuotientDelta res g i).hom
        (((piComplex (fun v ↦ singularQuotientComplex (g v))).homologyπ i).hom
          ((piComplex (fun v ↦ singularQuotientComplex (g v))).moduleCatCyclesMk uc
            (i + 1) (by simp) huc)) =
      ((selmerComplex res g).homologyπ (i + 1)).hom ((selmerComplex res g).moduleCatCyclesMk
        (selmerMk res g 0 (fun v ↦ singFst (uc v))
          (fun v ↦ ((Cloc v).XIsoOfEq (by omega : i = i + 1 - 1)).hom.hom (singSnd (uc v))))
        (i + 1 + 1) (by simp) hs) := by
  let K := piComplex (fun v ↦ singularQuotientComplex (g v))
  let uc' : K.X (i + 1 - 1) := (K.XIsoOfEq (by omega : i = i + 1 - 1)).hom.hom uc
  have huc' : (K.d (i + 1 - 1) (i + 1 - 1 + 1)).hom uc' = 0 := by
    dsimp [uc']; rw [castX_d, ← d_castX K (by omega : i + 1 = i + 1 - 1 + 1), huc, map_zero]
  have huc'_i : (K.d (i + 1 - 1) (i + 1)).hom uc' = 0 := by
    dsimp [uc']; rw [castX_d, huc]
  let uc_s : (shiftNegOne K).X (i + 1) := uc'
  have huc_s : ((shiftNegOne K).d (i + 1) (i + 1 + 1)).hom uc_s = 0 := by
    change -((K.d (i + 1 - 1) (i + 1 + 1 - 1)).hom uc') = 0
    rw [← d_castX K (by omega : i + 1 - 1 + 1 = i + 1 + 1 - 1), huc', map_zero, neg_zero]
  have hdelta_apply : ∀ x : K.homology i, (singularQuotientDelta res g i).hom x =
      (singularQuotientToSelmer res g (i + 1)).hom ((shiftNegOneHomologyEquiv K (i + 1)).symm
        ((eqToHom (congrArg (fun k : ℤ ↦ K.homology k) (by omega : i = i + 1 - 1))).hom x)) :=
    fun _ ↦ rfl
  have hcyc_eq : (K.homologyπ (i + 1 - 1)).hom
      (K.moduleCatCyclesMk uc' (i + 1 - 1 + 1) (by simp) huc') =
      (K.homologyπ (i + 1 - 1)).hom (K.moduleCatCyclesMk uc' (i + 1) (by simp) huc'_i) := by
    congr 1; apply K.moduleCat_iCycles_injective
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [hdelta_apply, singularQuotientToSelmer,
    hCast_homologyπ_cyclesMk (K := K) (by omega : i = i + 1 - 1) uc huc huc', hcyc_eq]
  have hsymm : (shiftNegOneHomologyEquiv K (i + 1)).symm ((K.homologyπ (i + 1 - 1)).hom
      (K.moduleCatCyclesMk uc' (i + 1) (by simp) huc'_i)) =
      ((shiftNegOne K).homologyπ (i + 1)).hom ((shiftNegOne K).moduleCatCyclesMk
        uc_s (i + 1 + 1) (by simp) huc_s) := by
    rw [LinearEquiv.symm_apply_eq]
    exact (shiftNegOneHomologyEquiv_homologyπ_moduleCatCyclesMk K (i + 1) uc' huc'_i huc_s).symm
  rw [hsymm, HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  congr 1; apply (selmerComplex res g).moduleCat_iCycles_injective
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk, singularQuotientToSelmerChain_f_apply]
  refine selmerComplex_X_ext rfl (funext fun v ↦ ?_) (funext fun v ↦ ?_)
  · dsimp [uc_s, uc']; rw [pi_sing_castX g, singFst_singMk, castX_castX, castX_self]
  · dsimp [uc_s, uc']; rw [pi_sing_castX g, singSnd_singMk]

end SingularQuotient

section LocalSingular

variable {R : Type u} [CommRing R] {ι : Type}
  {UDual ClocDual U Cloc Eloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}
  {D : Type v} [AddCommGroup D] [Module R D]
  (gDual : ∀ v : ι, UDual v ⟶ ClocDual v) (g : ∀ v : ι, U v ⟶ Cloc v)
  (cupLoc : ∀ (v : ι) (p q : ℤ),
    (ClocDual v).X p →ₗ[R] (Cloc v).X q →ₗ[R] (Eloc v).X (p + q))
  (inv : ∀ v : ι, (Eloc v).X 2 →ₗ[R] D)
  (hlocLeibniz : ∀ (v : ι) (p q : ℤ) (x : (ClocDual v).X p) (y : (Cloc v).X q),
    ((Eloc v).d (p + q) (p + q + 1)).hom (cupLoc v p q x y) =
      ((Eloc v).XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
          (cupLoc v (p + 1) q (((ClocDual v).d p (p + 1)).hom x) y) +
        p.negOnePow • ((Eloc v).XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
          (cupLoc v p (q + 1) x (((Cloc v).d q (q + 1)).hom y)))
  (horth : ∀ (v : ι) (p q : ℤ) (x : (UDual v).X p) (y : (U v).X q),
    cupLoc v p q (((gDual v).f p).hom x) (((g v).f q).hom y) = 0)
  (hinv_d : ∀ (v : ι) (b : (Eloc v).X 1), inv v (((Eloc v).d 1 2).hom b) = 0)

include gDual g cupLoc inv hlocLeibniz horth hinv_d in
/-- Local singular pairing `H^i(Ũ'_v) →ₗ[R] H^{2-i}(U_v) →ₗ[R] D` sending `([(u', c')], [u])` to
`inv_v(c' ∪_v g_v(u))`. -/
noncomputable def localSingularPairing (v : ι) (i : ℤ) :
    (singularQuotientComplex (gDual v)).homology i →ₗ[R] (U v).homology (2 - i) →ₗ[R] D :=
  let Sd := singularQuotientComplex (gDual v)
  let eval (y : Sd.cycles i) (z : (U v).cycles (2 - i)) : D :=
    inv v (((Eloc v).XIsoOfEq (by omega : i + (2 - i) = 2)).hom.hom
      (cupLoc v i (2 - i) (singSnd (Sd.iCycles i y))
        (((g v).f (2 - i)).hom ((U v).iCycles (2 - i) z))))
  let leftMap (y : Sd.cycles i) : (U v).homology (2 - i) →ₗ[R] D :=
    descHomology
      { toFun := eval y
        map_add' := fun _ _ ↦ by dsimp [eval]; rw [map_add, map_add, map_add, map_add, map_add]
        map_smul' := fun _ _ ↦ by
          dsimp [eval]; rw [map_smul, map_smul, map_smul, map_smul, map_smul] }
      fun w ↦ by
        dsimp [eval]
        have hw : (U v).iCycles (2 - i) (((U v).toCycles (2 - i - 1) (2 - i)).hom w) =
            ((U v).d (2 - i - 1) (2 - i)).hom w :=
          HomologicalComplex.moduleCat_iCycles_toCycles_apply (U v) (2 - i) _ w
        have hy := (singularQuotientComplex_d_eq_zero_iff (gDual v) i (Sd.iCycles i y)).1
          (Sd.moduleCat_d_iCycles_apply i (i + 1) y)
        rw [hw, ← hom_comm_apply]
        have hid : ((Eloc v).XIsoOfEq (by omega : i + (2 - i) = 2)).hom.hom
            (cupLoc v i (2 - i) (singSnd (Sd.iCycles i y))
              (((Cloc v).d (2 - i - 1) (2 - i)).hom (((g v).f (2 - i - 1)).hom w))) =
            i.negOnePow • ((Eloc v).d 1 2).hom (((Eloc v).XIsoOfEq
              (by omega : i + (2 - i - 1) = 1)).hom.hom (cupLoc v i (2 - i - 1)
                (singSnd (Sd.iCycles i y)) (((g v).f (2 - i - 1)).hom w))) := by
          rw [castX_d, ← d_castX (Eloc v) (by omega : i + (2 - i - 1) + 1 = 2), hlocLeibniz,
            hy.2, horth, map_zero, zero_add, map_u_smul, smul_smul, Int.units_mul_self,
            one_smul, castX_castX, d_eq_castX_d (Cloc v) (by omega : 2 - i - 1 + 1 = 2 - i),
            cup_castX_right (cupLoc v) (by omega : 2 - i = 2 - i - 1 + 1), castX_castX]
        rw [hid, map_u_smul, hinv_d, smul_zero]
  descHomology
    { toFun := leftMap
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by
        obtain ⟨z, rfl⟩ := (U v).moduleCat_homologyπ_surjective (2 - i) z
        simp only [leftMap, descHomology_homologyπ, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply]; dsimp [eval]
        have h : singSnd (Sd.iCycles i (y₁ + y₂)) =
            singSnd (Sd.iCycles i y₁) + singSnd (Sd.iCycles i y₂) := by rw [map_add]; rfl
        rw [h, map_add, LinearMap.add_apply, map_add, map_add]
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by
        obtain ⟨z, rfl⟩ := (U v).moduleCat_homologyπ_surjective (2 - i) z
        simp only [leftMap, descHomology_homologyπ, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply]; dsimp [eval]
        have h : singSnd (Sd.iCycles i (r • y)) = r • singSnd (Sd.iCycles i y) := by
          rw [map_smul]; rfl
        rw [h, map_smul, LinearMap.smul_apply, map_smul, map_smul] }
    fun b ↦ LinearMap.ext fun z ↦ by
      obtain ⟨z, rfl⟩ := (U v).moduleCat_homologyπ_surjective (2 - i) z
      simp only [leftMap, descHomology_homologyπ, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.zero_apply]; dsimp [eval]
      have hb : Sd.iCycles i ((Sd.toCycles (i - 1) i).hom b) = (Sd.d (i - 1) i).hom b :=
        HomologicalComplex.moduleCat_iCycles_toCycles_apply Sd i _ b
      have hsnd : singSnd (Sd.iCycles i ((Sd.toCycles (i - 1) i).hom b)) =
          -((gDual v).f i).hom (((UDual v).XIsoOfEq (by omega : i - 1 + 1 = i)).hom.hom
            (singFst b)) + ((ClocDual v).d (i - 1) i).hom (singSnd b) := by
        rw [hb, (d_castX Sd (by omega : i - 1 + 1 = i) b).symm, singSnd_castX,
          singularQuotientComplex_d_apply, singSnd_singMk, map_add, map_neg, ← hom_castX (gDual v),
          ← d_castX (ClocDual v) (by omega : i - 1 + 1 = i)]
      have hdz : ((Cloc v).d (2 - i) (2 - i + 1)).hom
          (((g v).f (2 - i)).hom ((U v).iCycles (2 - i) z)) = 0 := by
        rw [hom_comm_apply, (U v).moduleCat_d_iCycles_apply, map_zero]
      rw [hsnd, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, horth, neg_zero,
        zero_add]
      have hcob : ((Eloc v).XIsoOfEq (by omega : i + (2 - i) = 2)).hom.hom
          (cupLoc v i (2 - i) (((ClocDual v).d (i - 1) i).hom (singSnd b))
            (((g v).f (2 - i)).hom ((U v).iCycles (2 - i) z))) =
          ((Eloc v).d 1 2).hom (((Eloc v).XIsoOfEq (by omega : i - 1 + (2 - i) = 1)).hom.hom
            (cupLoc v (i - 1) (2 - i) (singSnd b)
              (((g v).f (2 - i)).hom ((U v).iCycles (2 - i) z)))) := by
        rw [castX_d, ← d_castX (Eloc v) (by omega : i - 1 + (2 - i) + 1 = 2), hlocLeibniz, hdz,
          map_zero, map_zero, smul_zero, add_zero, castX_castX,
          d_eq_castX_d (ClocDual v) (by omega : i - 1 + 1 = i),
          cup_castX_left (cupLoc v) (by omega : i = i - 1 + 1), castX_castX]
      rw [hcob, hinv_d]

/-- Explicit evaluation of `localSingularPairing` on cocycles. -/
theorem localSingularPairing_homologyπ (v : ι) (i : ℤ)
    (p : (singularQuotientComplex (gDual v)).X i)
    (hp : ((singularQuotientComplex (gDual v)).d i (i + 1)).hom p = 0)
    (u : (U v).X (2 - i)) (hu : ((U v).d (2 - i) (2 - i + 1)).hom u = 0) :
    localSingularPairing gDual g cupLoc inv hlocLeibniz horth hinv_d v i
        (((singularQuotientComplex (gDual v)).homologyπ i).hom
          ((singularQuotientComplex (gDual v)).moduleCatCyclesMk p (i + 1) (by simp) hp))
        (((U v).homologyπ (2 - i)).hom ((U v).moduleCatCyclesMk u (2 - i + 1) (by simp) hu)) =
      inv v (((Eloc v).XIsoOfEq (by omega : i + (2 - i) = 2)).hom.hom
        (cupLoc v i (2 - i) (singSnd p) (((g v).f (2 - i)).hom u))) := by
  dsimp only [localSingularPairing]
  rw [descHomology_homologyπ]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [descHomology_homologyπ]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]

end LocalSingular

section SingularSpecialization

variable {R : Type u} [CommRing R] {ι : Type}
  {U Cloc : ι → CochainComplex (ModuleCat.{v} R) ℤ}

/-- Degreewise forward map for `quotSingularIso`. -/
def quotSingularFwd {U₀ Cloc₀ : CochainComplex (ModuleCat.{v} R) ℤ} (g : U₀ ⟶ Cloc₀) (t : R)
    (i : ℤ) :
    (quotComplex (singularQuotientComplex g) t).X i →ₗ[R]
      (singularQuotientComplex (quotComplexMap g t)).X i :=
  Submodule.liftQ _
    { toFun := fun (p : (singularQuotientComplex g).X i) ↦
        singMk (quotComplexMap g t) (quotMk (singFst p)) (quotMk (singSnd p))
      map_add' := fun _ _ ↦ Prod.ext rfl rfl
      map_smul' := fun _ _ ↦ Prod.ext rfl rfl }
    fun _ ⟨y, hy⟩ ↦ Prod.ext
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨singFst y, congrArg singFst hy⟩)
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨singSnd y, congrArg singSnd hy⟩)

@[simp] theorem quotSingularFwd_quotMk {U₀ Cloc₀ : CochainComplex (ModuleCat.{v} R) ℤ}
    (g : U₀ ⟶ Cloc₀) (t : R) (i : ℤ) (p : (singularQuotientComplex g).X i) :
    quotSingularFwd g t i (quotMk p) =
      singMk (quotComplexMap g t) (quotMk (singFst p)) (quotMk (singSnd p)) := rfl

/-- Isomorphism
`quotComplex (singularQuotientComplex g) t ≅ singularQuotientComplex (quotComplexMap g t)`. -/
noncomputable def quotSingularIso {U₀ Cloc₀ : CochainComplex (ModuleCat.{v} R) ℤ} (g : U₀ ⟶ Cloc₀)
    (t : R) :
    quotComplex (singularQuotientComplex g) t ≅ singularQuotientComplex (quotComplexMap g t) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (LinearEquiv.ofBijective (quotSingularFwd g t i) ⟨
      by rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
         obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
         obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp (congrArg singFst hq)
         obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp (congrArg singSnd hq)
         exact (Submodule.Quotient.mk_eq_zero _).mpr
           ⟨singMk g a b, singularQuotient_X_ext ha hb⟩,
      by intro q
         obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (singFst q)
         obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (singSnd q)
         exact ⟨quotMk (singMk g a b), singularQuotient_X_ext ha hb⟩⟩).toModuleIso)
    fun i j hij ↦ by
      simp only [ComplexShape.up_Rel] at hij; obtain rfl : j = i + 1 := hij.symm
      refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun p ↦ ?_))
      change ((singularQuotientComplex (quotComplexMap g t)).d i (i + 1)).hom
          (singMk _ (quotMk (singFst p)) (quotMk (singSnd p))) =
        quotSingularFwd g t (i + 1) (quotMk (((singularQuotientComplex g).d i (i + 1)).hom p))
      rw [singularQuotientComplex_d_apply, singularQuotientComplex_d_apply]; rfl

/-- Multiplication-by-`t` chain map `∏ v, Ũ_v(g mod t) ⟶ ∏ v, Ũ_v(g mod t²)`. -/
noncomputable def singularQuotientToSq (g : ∀ v : ι, U v ⟶ Cloc v) (t : R) :
    piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t)) ⟶
      piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) (t ^ 2))) :=
  piComplexMap fun v ↦ (quotSingularIso (g v) t).inv ≫
    quotToQuotSqIn (singularQuotientComplex (g v)) t ≫ (quotSingularIso (g v) (t ^ 2)).hom

@[simp] theorem singularQuotientToSq_f_apply (g : ∀ v : ι, U v ⟶ Cloc v) (t : R) (i : ℤ)
    (p : (piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t))).X i) (v : ι) :
    ((singularQuotientToSq g t).f i).hom p v =
      singMk (quotComplexMap (g v) (t ^ 2))
        (((quotToQuotSqIn (U v) t).f (i + 1)).hom (singFst (p v)))
        (((quotToQuotSqIn (Cloc v) t).f i).hom (singSnd (p v))) := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (singFst (p v))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (singSnd (p v))
  have hinv : ((quotSingularIso (g v) t).inv.f i).hom (p v) = quotMk (singMk (g v) a b) := by
    have hfw : ((quotSingularIso (g v) t).hom.f i).hom (quotMk (singMk (g v) a b)) = p v :=
      singularQuotient_X_ext ha hb
    have h : ((quotSingularIso (g v) t).inv.f i).hom
        (((quotSingularIso (g v) t).hom.f i).hom (quotMk (singMk (g v) a b))) =
        ((quotSingularIso (g v) t).inv.f i).hom (p v) :=
      congrArg ((quotSingularIso (g v) t).inv.f i).hom hfw
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
      Iso.hom_inv_id, HomologicalComplex.id_f, ModuleCat.id_apply] at h
    exact h.symm
  change ((quotSingularIso (g v) (t ^ 2)).hom.f i).hom (((quotToQuotSqIn _ t).f i).hom
    (((quotSingularIso (g v) t).inv.f i).hom (p v))) = _
  rw [hinv]; exact singularQuotient_X_ext (by rw [← ha]; rfl) (by rw [← hb]; rfl)

/-- Projection of `singularQuotientToSq g t` at index `p` equals the `p`-th component map. -/
theorem piComplexProj_singularQuotientToSq_f (g : ∀ v : ι, U v ⟶ Cloc v) (t : R) (p : ι)
    (k : ℤ) (q : (piComplex (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t))).X k) :
    ((piComplexProj (fun v ↦ singularQuotientComplex (quotComplexMap (g v) (t ^ 2))) p).f k).hom
        (((singularQuotientToSq g t).f k).hom q) =
      ((quotSingularIso (g p) (t ^ 2)).hom.f k).hom (((quotToQuotSqIn
          (singularQuotientComplex (g p)) t).f k).hom (((quotSingularIso (g p) t).inv.f k).hom
        (((piComplexProj (fun v ↦ singularQuotientComplex (quotComplexMap (g v) t)) p).f k).hom
          q))) := rfl

end SingularSpecialization

end NumberTheory
