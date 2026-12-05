module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Mapping Fiber Complexes and Parameterized Cup Products

Reusable homological algebra infrastructure for `ℤ`-graded mapping fiber complexes of `R`-modules
and parameterized cup products with explicit cochain homotopies (`MappingFiber`).

## Main declarations

* **Mapping fiber complexes** (`MappingFiber`): `castEquiv`, `Obj`, `diffPrev`, `diff`,
  `diff_comp_diff`, `proj`, `inlC`, `inlC_injective`, `proj_surjective`,
  `range_inlC_eq_ker_proj`, `map`, `map_diff`, `cochainComplexDiff`, `cochainComplex`,
  `cochainComplexProj`.
* **Parameterized cup products & homotopy** (`MappingFiber`): `weight`, `weight_sub_weight`,
  `cup`, `cupZeroLeft`, `cupOneRight`, `cupHomotopy`, `cup_leibniz`, `cup_sub_cup`,
  `cup_sub_cup_of_cocycle`, `map_cup`.
-/

@[expose] public section

open CategoryTheory

/-! ### 1. Mapping Fiber Complexes -/

namespace MappingFiber

section CastEquiv
variable {R : Type*} [Ring R]

/-- Canonical `R`-linear equivalence transporting a `ℤ`-graded family along an index equality. -/
def castEquiv (C : ℤ → Type*) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    {m n : ℤ} (h : m = n) : C m ≃ₗ[R] C n := h ▸ LinearEquiv.refl R (C m)

@[simp] theorem castEquiv_rfl (C : ℤ → Type*) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (m : ℤ) (x : C m) : castEquiv (R := R) C rfl x = x := rfl

@[simp] theorem castEquiv_symm (C : ℤ → Type*) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    {m n : ℤ} (h : m = n) :
    (castEquiv (R := R) C h).symm = castEquiv (R := R) C h.symm := by subst h; rfl

@[simp] theorem castEquiv_trans (C : ℤ → Type*) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    {k m n : ℤ} (h₁ : k = m) (h₂ : m = n) (x : C k) :
    castEquiv (R := R) C h₂ (castEquiv (R := R) C h₁ x) =
      castEquiv (R := R) C (h₁.trans h₂) x := by subst h₁; subst h₂; rfl

@[simp] theorem castEquiv_const (X : Type*) [AddCommGroup X] [Module R X]
    {m n : ℤ} (h : m = n) (x : X) :
    castEquiv (R := R) (fun _ ↦ X) h x = x := by subst h; rfl

/-- Commutation of `castEquiv` with action by an integer unit `u : ℤˣ`. -/
theorem castEquiv_units_smul (C : ℤ → Type*) [∀ n, AddCommGroup (C n)]
    [∀ n, Module R (C n)] {m n : ℤ} (h : m = n) (u : ℤˣ) (x : C m) :
    castEquiv (R := R) C h (u • x) = u • castEquiv (R := R) C h x := by subst h; rfl

theorem map_castEquiv {C D : ℤ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
    (k : ℤ) (F : ∀ n, C n →ₗ[R] D (n + k)) {m n : ℤ} (h : m = n) (x : C m) :
    F n (castEquiv (R := R) C h x) = castEquiv (R := R) D (congrArg (· + k) h) (F m x) := by
  subst h; rfl

theorem map₀_castEquiv {C D : ℤ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
    (F : ∀ n, C n →ₗ[R] D n) {m n : ℤ} (h : m = n) (x : C m) :
    F n (castEquiv (R := R) C h x) = castEquiv (R := R) D h (F m x) := by subst h; rfl

private lemma map_units_smul {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (F : M →ₗ[R] N) (u : ℤˣ) (x : M) :
    F (u • x) = u • F x := by rw [Units.smul_def, Units.smul_def, map_zsmul]

/-- Degree-`n` module `A^n × C^{n - 1}` of the mapping fiber complex `[A• --(f - g)--> C•]`. -/
abbrev Obj (A C : ℤ → Type*) (n : ℤ) : Type _ := A n × C (n - 1)
end CastEquiv

section Basic
variable {R : Type*} [Ring R] {A C : ℤ → Type*}
variable [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
variable [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]

@[simp] theorem castEquiv_obj_fst {m n : ℤ} (h : m = n) (x : Obj A C m) :
    (castEquiv (R := R) (Obj A C) h x).1 = castEquiv (R := R) A h x.1 := by subst h; rfl

@[simp] theorem castEquiv_obj_snd {m n : ℤ} (h : m = n) (x : Obj A C m) :
    (castEquiv (R := R) (Obj A C) h x).2 =
      castEquiv (R := R) C (congrArg (· - 1) h) x.2 := by subst h; rfl

/-- Shifted differential `C^{n - 1} →ₗ[R] C^n` along `(n - 1) + 1 = n`. -/
def diffPrev (dC : ∀ n, C n →ₗ[R] C (n + 1)) (n : ℤ) : C (n - 1) →ₗ[R] C n :=
  (castEquiv (R := R) C (sub_add_cancel n 1)).toLinearMap.comp (dC (n - 1))

@[simp] theorem diffPrev_apply (dC : ∀ n, C n →ₗ[R] C (n + 1)) (n : ℤ) (c : C (n - 1)) :
    diffPrev dC n c = castEquiv (R := R) C (sub_add_cancel n 1) (dC (n - 1) c) := rfl

/-- Canonical degree-`n` projection `Obj A C n →ₗ[R] A n`. -/
def proj (A C : ℤ → Type*) [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)] (n : ℤ) : Obj A C n →ₗ[R] A n :=
  LinearMap.fst R (A n) (C (n - 1))

/-- Canonical degree-`n` inclusion `C (n - 1) →ₗ[R] Obj A C n` sending `c ↦ (0, c)`. -/
def inlC (A C : ℤ → Type*) [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)] (n : ℤ) : C (n - 1) →ₗ[R] Obj A C n :=
  LinearMap.inr R (A n) (C (n - 1))

@[simp] theorem proj_apply (n : ℤ) (x : Obj A C n) : proj (R := R) A C n x = x.1 := rfl

@[simp] theorem inlC_apply (n : ℤ) (c : C (n - 1)) : inlC (R := R) A C n c = (0, c) := rfl

@[simp] theorem proj_inlC (n : ℤ) (c : C (n - 1)) :
    proj (R := R) A C n (inlC (R := R) A C n c) = 0 := rfl

theorem inlC_injective (n : ℤ) : Function.Injective (inlC (R := R) A C n) :=
  fun _ _ h ↦ congrArg Prod.snd h

theorem proj_surjective (n : ℤ) : Function.Surjective (proj (R := R) A C n) :=
  fun a ↦ ⟨(a, 0), rfl⟩

/-- Exactness of `0 → C^{n - 1} → MF^n → A^n → 0` in each degree `n`. -/
theorem range_inlC_eq_ker_proj (n : ℤ) :
    LinearMap.range (inlC (R := R) A C n) = LinearMap.ker (proj (R := R) A C n) := by
  ext ⟨a, c⟩
  simp only [LinearMap.mem_range, inlC_apply, Prod.mk.injEq, LinearMap.mem_ker, proj_apply]
  exact ⟨fun ⟨_, h0, _⟩ ↦ h0.symm, fun ha ↦ ⟨c, ha.symm, rfl⟩⟩

section Diff
variable (dA : ∀ n, A n →ₗ[R] A (n + 1)) (dC : ∀ n, C n →ₗ[R] C (n + 1))
variable (f g : ∀ n, A n →ₗ[R] C n)

/-- Differential `Obj A C n →ₗ[R] Obj A C (n + 1)` sending `(a, c)` to
`(dA n a, (f n - g n) a - diffPrev dC n c)` transported into `C^{(n + 1) - 1}`. -/
def diff (n : ℤ) : Obj A C n →ₗ[R] Obj A C (n + 1) where
  toFun x :=
    (dA n x.1,
      castEquiv (R := R) C (add_sub_cancel_right n 1).symm ((f n - g n) x.1 - diffPrev dC n x.2))
  map_add' x y := by
    ext; · exact map_add (dA n) x.1 y.1
    · simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub]; abel
  map_smul' r x := by
    ext; · exact map_smul (dA n) r x.1
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_sub, smul_sub, RingHom.id_apply]

@[simp] theorem diff_fst (n : ℤ) (x : Obj A C n) : (diff dA dC f g n x).1 = dA n x.1 := rfl

@[simp] theorem diff_snd (n : ℤ) (x : Obj A C n) :
    (diff dA dC f g n x).2 =
      castEquiv (R := R) C (add_sub_cancel_right n 1).symm
        ((f n - g n) x.1 - diffPrev dC n x.2) := rfl

/-- The mapping fiber differential satisfies `d ∘ d = 0`. -/
theorem diff_comp_diff (hdA : ∀ n a, dA (n + 1) (dA n a) = 0)
    (hdC : ∀ n c, dC (n + 1) (dC n c) = 0)
    (hf : ∀ n a, f (n + 1) (dA n a) = dC n (f n a))
    (hg : ∀ n a, g (n + 1) (dA n a) = dC n (g n a)) (n : ℤ) (x : Obj A C n) :
    diff dA dC f g (n + 1) (diff dA dC f g n x) = 0 := by
  ext; · exact hdA n x.1
  · simp only [diff_snd, diff_fst, diffPrev_apply, Prod.snd_zero]
    rw [map_castEquiv 1 dC (add_sub_cancel_right n 1).symm, castEquiv_trans, castEquiv_rfl]
    have hdC2 : dC n (castEquiv (R := R) C (sub_add_cancel n 1) (dC (n - 1) x.2)) = 0 := by
      rw [map_castEquiv 1 dC (sub_add_cancel n 1), hdC (n - 1) x.2, map_zero]
    simp only [LinearMap.sub_apply, map_sub, hf n x.1, hg n x.1, hdC2, sub_zero,
      sub_self, map_zero]

theorem proj_diff (n : ℤ) (x : Obj A C n) :
    proj (R := R) A C (n + 1) (diff dA dC f g n x) = dA n (proj (R := R) A C n x) := rfl

theorem diff_inlC (n : ℤ) (c : C (n - 1)) :
    diff dA dC f g n (inlC (R := R) A C n c) =
      inlC (R := R) A C (n + 1)
        (-(castEquiv (R := R) C (add_sub_cancel_right n 1).symm (diffPrev dC n c))) := by
  ext <;> simp
end Diff
end Basic

section Map
variable {R : Type*} [Ring R] {A₁ C₁ A₂ C₂ : ℤ → Type*}
variable [∀ n, AddCommGroup (A₁ n)] [∀ n, Module R (A₁ n)]
variable [∀ n, AddCommGroup (C₁ n)] [∀ n, Module R (C₁ n)]
variable [∀ n, AddCommGroup (A₂ n)] [∀ n, Module R (A₂ n)]
variable [∀ n, AddCommGroup (C₂ n)] [∀ n, Module R (C₂ n)]

/-- Functorial degree-`n` map between mapping fibers induced by graded linear maps `φA, φC`. -/
def map (φA : ∀ n, A₁ n →ₗ[R] A₂ n) (φC : ∀ n, C₁ n →ₗ[R] C₂ n) (n : ℤ) :
    Obj A₁ C₁ n →ₗ[R] Obj A₂ C₂ n := LinearMap.prodMap (φA n) (φC (n - 1))

@[simp] theorem map_apply (φA : ∀ n, A₁ n →ₗ[R] A₂ n) (φC : ∀ n, C₁ n →ₗ[R] C₂ n)
    (n : ℤ) (x : Obj A₁ C₁ n) : map φA φC n x = (φA n x.1, φC (n - 1) x.2) := rfl

/-- Naturality of the mapping fiber differential under morphisms commuting with `dA, dC, f, g`. -/
theorem map_diff {dA₁ : ∀ n, A₁ n →ₗ[R] A₁ (n + 1)} {dC₁ : ∀ n, C₁ n →ₗ[R] C₁ (n + 1)}
    {f₁ g₁ : ∀ n, A₁ n →ₗ[R] C₁ n}
    {dA₂ : ∀ n, A₂ n →ₗ[R] A₂ (n + 1)} {dC₂ : ∀ n, C₂ n →ₗ[R] C₂ (n + 1)}
    {f₂ g₂ : ∀ n, A₂ n →ₗ[R] C₂ n}
    (φA : ∀ n, A₁ n →ₗ[R] A₂ n) (φC : ∀ n, C₁ n →ₗ[R] C₂ n)
    (hA : ∀ n a, φA (n + 1) (dA₁ n a) = dA₂ n (φA n a))
    (hC : ∀ n c, φC (n + 1) (dC₁ n c) = dC₂ n (φC n c))
    (hf : ∀ n a, φC n (f₁ n a) = f₂ n (φA n a)) (hg : ∀ n a, φC n (g₁ n a) = g₂ n (φA n a))
    (n : ℤ) (x : Obj A₁ C₁ n) :
    map φA φC (n + 1) (diff dA₁ dC₁ f₁ g₁ n x) = diff dA₂ dC₂ f₂ g₂ n (map φA φC n x) := by
  ext; · exact hA n x.1
  · simp only [map_apply, diff_snd, diffPrev_apply]
    rw [map₀_castEquiv φC (add_sub_cancel_right n 1).symm]; congr 1
    simp only [LinearMap.sub_apply, map_sub, hf n x.1, hg n x.1]
    rw [map₀_castEquiv φC (sub_add_cancel n 1), hC (n - 1) x.2]
end Map

section CategoricalBridge
universe u v
variable {R : Type v} [Ring R]

private lemma cochain_d_comp_d_apply (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (i j l : ℤ) (x : K.X i) : (K.d j l).hom ((K.d i j).hom x) = 0 := by
  have h := congrArg (fun φ ↦ ModuleCat.Hom.hom φ x) (K.d_comp_d i j l)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using h

private lemma hom_comm_apply {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L)
    (i j : ℤ) (a : K.X i) : (f.f j).hom ((K.d i j).hom a) = (L.d i j).hom ((f.f i).hom a) := by
  have h := congrArg (fun φ ↦ ModuleCat.Hom.hom φ a) (f.comm i j)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h.symm

/-- Degree `(i, j)` differential for the `CochainComplex (ModuleCat.{u} R) ℤ` mapping fiber. -/
noncomputable def cochainComplexDiff {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (f g : K ⟶ L) (i j : ℤ) :
    ModuleCat.of R ((K.X i) × (L.X (i - 1))) ⟶ ModuleCat.of R ((K.X j) × (L.X (j - 1))) :=
  if h : i + 1 = j then
    ModuleCat.ofHom
      { toFun := fun xy ↦
          ((K.d i j).hom xy.1,
            (L.XIsoOfEq (by omega : i = j - 1)).hom.hom
              (((f.f i).hom xy.1 - (g.f i).hom xy.1) - (L.d (i - 1) i).hom xy.2))
        map_add' := fun xy₁ xy₂ ↦ by
          ext; · exact map_add (K.d i j).hom xy₁.1 xy₂.1
          · simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub]; abel
        map_smul' := fun r xy ↦ by
          ext; · exact map_smul (K.d i j).hom r xy.1
          · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_sub, smul_sub,
              RingHom.id_apply] }
  else 0

/-- Canonical `CochainComplex (ModuleCat.{u} R) ℤ` realizing `[K --(f - g)--> L]`. -/
noncomputable def cochainComplex {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f g : K ⟶ L) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X n := ModuleCat.of R ((K.X n) × (L.X (n - 1)))
  d i j := cochainComplexDiff f g i j
  shape i j hij := by
    have hne : i + 1 ≠ j := by simpa [ComplexShape.up_Rel] using hij
    simp [cochainComplexDiff, hne]
  d_comp_d' i j l hij hjl := by
    rw [ComplexShape.up_Rel] at hij hjl
    apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, c⟩
    dsimp only [cochainComplexDiff]
    simp only [hij, hjl, ↓reduceDIte, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    apply Prod.ext; · exact cochain_d_comp_d_apply K i j l a
    · change (L.XIsoOfEq (by omega : j = l - 1)).hom.hom
        (((f.f j).hom ((K.d i j).hom a) - (g.f j).hom ((K.d i j).hom a)) -
          (L.d (j - 1) j).hom ((L.XIsoOfEq (by omega : i = j - 1)).hom.hom
            (((f.f i).hom a - (g.f i).hom a) - (L.d (i - 1) i).hom c))) = 0
      have hiso : (L.d (j - 1) j).hom
          ((L.XIsoOfEq (by omega : i = j - 1)).hom.hom
            (((f.f i).hom a - (g.f i).hom a) - (L.d (i - 1) i).hom c)) =
          (L.d i j).hom (((f.f i).hom a - (g.f i).hom a) - (L.d (i - 1) i).hom c) := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.XIsoOfEq_hom_comp_d]
      rw [hiso, hom_comm_apply f i j a, hom_comm_apply g i j a]
      simp only [map_sub, cochain_d_comp_d_apply L (i - 1) i j c, sub_zero, sub_self, map_zero]

@[simp] theorem cochainComplex_d_apply
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f g : K ⟶ L)
    (i j : ℤ) (hij : i + 1 = j) (xy : (K.X i) × (L.X (i - 1))) :
    ((cochainComplex f g).d i j).hom xy =
      ((K.d i j).hom xy.1,
        (L.XIsoOfEq (by omega : i = j - 1)).hom.hom
          (((f.f i).hom xy.1 - (g.f i).hom xy.1) - (L.d (i - 1) i).hom xy.2)) := by
  change (cochainComplexDiff f g i j).hom xy = _
  simp only [cochainComplexDiff, hij, ↓reduceDIte]; rfl

/-- Canonical cochain morphism `cochainComplex f g ⟶ K` given degreewise by first projection. -/
noncomputable def cochainComplexProj {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f g : K ⟶ L) :
    cochainComplex f g ⟶ K where
  f n := ModuleCat.ofHom (LinearMap.fst R (K.X n) (L.X (n - 1)))
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij; apply ModuleCat.hom_ext; apply LinearMap.ext; intro xy
    change (K.d i j).hom xy.1 = (((cochainComplex f g).d i j).hom xy).1
    rw [cochainComplex_d_apply f g i j hij xy]

@[simp] theorem cochainComplexProj_f_apply
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f g : K ⟶ L)
    (n : ℤ) (xy : (K.X n) × (L.X (n - 1))) :
    ((cochainComplexProj f g).f n).hom xy = xy.1 := rfl
end CategoricalBridge

/-! ### 2. Parameterized Cup Product `∪_α` and Cochain Homotopy -/

section Weight
variable {R : Type*} [CommRing R]

section CastEquiv₂
variable {C₁ C₂ C₃ : ℤ → Type*} [∀ n, AddCommGroup (C₁ n)] [∀ n, Module R (C₁ n)]
variable [∀ n, AddCommGroup (C₂ n)] [∀ n, Module R (C₂ n)]
variable [∀ n, AddCommGroup (C₃ n)] [∀ n, Module R (C₃ n)]

theorem map₂_castEquiv_left (B : ∀ p q, C₁ p →ₗ[R] C₂ q →ₗ[R] C₃ (p + q))
    {p p' : ℤ} (hp : p = p') (q : ℤ) (x : C₁ p) (y : C₂ q) :
    B p' q (castEquiv (R := R) C₁ hp x) y =
      castEquiv (R := R) C₃ (congrArg (· + q) hp) (B p q x y) := by subst hp; rfl

theorem map₂_castEquiv_right (B : ∀ p q, C₁ p →ₗ[R] C₂ q →ₗ[R] C₃ (p + q))
    (p : ℤ) {q q' : ℤ} (hq : q = q') (x : C₁ p) (y : C₂ q) :
    B p q' x (castEquiv (R := R) C₂ hq y) =
      castEquiv (R := R) C₃ (congrArg (p + ·) hq) (B p q x y) := by subst hq; rfl
end CastEquiv₂

section WeightDef
variable {A C : ℤ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
variable [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]

/-- Weighted linear combination `w_α(f, g) = α • f + (1 - α) • g` of two degree-`n` maps. -/
def weight (α : R) (f g : ∀ n, A n →ₗ[R] C n) (n : ℤ) : A n →ₗ[R] C n := α • f n + (1 - α) • g n

@[simp] theorem weight_apply (α : R) (f g : ∀ n, A n →ₗ[R] C n) (n : ℤ) (a : A n) :
    weight α f g n a = α • f n a + (1 - α) • g n a := rfl

@[simp] theorem weight_zero (f g : ∀ n, A n →ₗ[R] C n) (n : ℤ) :
    weight (0 : R) f g n = g n := by ext a; simp

@[simp] theorem weight_one (f g : ∀ n, A n →ₗ[R] C n) (n : ℤ) :
    weight (1 : R) f g n = f n := by ext a; simp

theorem weight_sub_weight (α β : R) (f g : ∀ n, A n →ₗ[R] C n) (n : ℤ) (a : A n) :
    weight α f g n a - weight β f g n a = (α - β) • (f n a - g n a) := by
  simp only [weight_apply, sub_smul, one_smul, smul_sub]; abel
end WeightDef

private lemma units_neg_smul {M : Type*} [AddCommGroup M] (u : ℤˣ) (x : M) :
    (-u) • x = -(u • x) := by rw [Units.smul_def, Units.smul_def, Units.val_neg, neg_zsmul]

private lemma negOnePow_sub_one_smul {M : Type*} [AddCommGroup M] (p : ℤ) (x : M) :
    (p - 1).negOnePow • x = -(p.negOnePow • x) := by
  have h1 := Int.negOnePow_succ (p - 1); rw [sub_add_cancel] at h1
  rw [neg_eq_iff_eq_neg.mp h1.symm, units_neg_smul]

private lemma negOnePow_add_one_smul {M : Type*} [AddCommGroup M] (p : ℤ) (x : M) :
    (p + 1).negOnePow • x = -(p.negOnePow • x) := by rw [Int.negOnePow_succ, units_neg_smul]

private lemma negOnePow_smul_negOnePow_smul {M : Type*} [AddCommGroup M] (p : ℤ) (x : M) :
    p.negOnePow • (p.negOnePow • x) = x := by rw [← mul_smul, Int.units_mul_self, one_smul]
end Weight

section CupProduct
variable {R : Type*} [CommRing R] {A₁ C₁ A₂ C₂ A₃ C₃ : ℤ → Type*}
variable [∀ n, AddCommGroup (A₁ n)] [∀ n, Module R (A₁ n)]
variable [∀ n, AddCommGroup (C₁ n)] [∀ n, Module R (C₁ n)]
variable [∀ n, AddCommGroup (A₂ n)] [∀ n, Module R (A₂ n)]
variable [∀ n, AddCommGroup (C₂ n)] [∀ n, Module R (C₂ n)]
variable [∀ n, AddCommGroup (A₃ n)] [∀ n, Module R (A₃ n)]
variable [∀ n, AddCommGroup (C₃ n)] [∀ n, Module R (C₃ n)]

section CupCore
variable (cupA : ∀ p q, A₁ p →ₗ[R] A₂ q →ₗ[R] A₃ (p + q))
variable (cupC : ∀ p q, C₁ p →ₗ[R] C₂ q →ₗ[R] C₃ (p + q))

/-- Parameterized cup product `∪_α : MF₁^p →ₗ[R] MF₂^q →ₗ[R] MF₃^{p + q}` defined by
`(a₁, c₁) ∪_α (a₂, c₂) = (a₁ ∪_A a₂, c₁ ∪_C w_α(a₂) + (-1)^p w_{1 - α}(a₁) ∪_C c₂)`. -/
def cup (α : R) (f₁ g₁ : ∀ n, A₁ n →ₗ[R] C₁ n) (f₂ g₂ : ∀ n, A₂ n →ₗ[R] C₂ n)
    (p q : ℤ) : Obj A₁ C₁ p →ₗ[R] Obj A₂ C₂ q →ₗ[R] Obj A₃ C₃ (p + q) :=
  LinearMap.mk₂ R
    (fun x y ↦
      (cupA p q x.1 y.1,
        castEquiv (R := R) C₃ (by omega : (p - 1) + q = p + q - 1)
          (cupC (p - 1) q x.2 (weight α f₂ g₂ q y.1)) +
        p.negOnePow • castEquiv (R := R) C₃ (by omega : p + (q - 1) = p + q - 1)
          (cupC p (q - 1) (weight (1 - α) f₁ g₁ p x.1) y.2)))
    (fun _ _ _ ↦ by
      ext; · simp [map_add]
      · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, smul_add]; abel)
    (fun r _ _ ↦ by
      ext; · simp [map_smul]
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add,
          smul_comm p.negOnePow r])
    (fun _ _ _ ↦ by
      ext; · simp [map_add]
      · simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel)
    (fun r _ _ ↦ by
      ext; · simp [map_smul]
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_comm p.negOnePow r])

@[simp] theorem cup_fst (α : R) (f₁ g₁ : ∀ n, A₁ n →ₗ[R] C₁ n) (f₂ g₂ : ∀ n, A₂ n →ₗ[R] C₂ n)
    (p q : ℤ) (x : Obj A₁ C₁ p) (y : Obj A₂ C₂ q) :
    (cup cupA cupC α f₁ g₁ f₂ g₂ p q x y).1 = cupA p q x.1 y.1 := rfl

@[simp] theorem cup_snd (α : R) (f₁ g₁ : ∀ n, A₁ n →ₗ[R] C₁ n) (f₂ g₂ : ∀ n, A₂ n →ₗ[R] C₂ n)
    (p q : ℤ) (x : Obj A₁ C₁ p) (y : Obj A₂ C₂ q) :
    (cup cupA cupC α f₁ g₁ f₂ g₂ p q x y).2 =
      castEquiv (R := R) C₃ (by omega : (p - 1) + q = p + q - 1)
        (cupC (p - 1) q x.2 (weight α f₂ g₂ q y.1)) +
      p.negOnePow • castEquiv (R := R) C₃ (by omega : p + (q - 1) = p + q - 1)
        (cupC p (q - 1) (weight (1 - α) f₁ g₁ p x.1) y.2) := rfl

/-- Left action `A₁^p →ₗ[R] MF₂^q →ₗ[R] MF₃^{p + q}` induced by `cup 0` when `g₁ = g₂ = 0`. -/
def cupZeroLeft (f₁ : ∀ n, A₁ n →ₗ[R] C₁ n) (p q : ℤ) :
    A₁ p →ₗ[R] Obj A₂ C₂ q →ₗ[R] Obj A₃ C₃ (p + q) :=
  LinearMap.mk₂ R
    (fun a₁ y ↦ (cupA p q a₁ y.1, p.negOnePow •
      castEquiv (R := R) C₃ (by omega : p + (q - 1) = p + q - 1) (cupC p (q - 1) (f₁ p a₁) y.2)))
    (fun _ _ _ ↦ by ext <;> simp [map_add, smul_add])
    (fun r _ _ ↦ by ext <;> simp [map_smul, smul_comm p.negOnePow r])
    (fun _ _ _ ↦ by ext <;> simp [map_add, smul_add])
    (fun r _ _ ↦ by ext <;> simp [map_smul, smul_comm p.negOnePow r])

/-- Right action `MF₁^p →ₗ[R] A₂^q →ₗ[R] MF₃^{p + q}` induced by `cup 1` when `g₁ = g₂ = 0`. -/
def cupOneRight (f₂ : ∀ n, A₂ n →ₗ[R] C₂ n) (p q : ℤ) :
    Obj A₁ C₁ p →ₗ[R] A₂ q →ₗ[R] Obj A₃ C₃ (p + q) :=
  LinearMap.mk₂ R
    (fun x a₂ ↦ (cupA p q x.1 a₂,
      castEquiv (R := R) C₃ (by omega : (p - 1) + q = p + q - 1) (cupC (p - 1) q x.2 (f₂ q a₂))))
    (fun _ _ _ ↦ by ext <;> simp [map_add]) (fun _ _ _ ↦ by ext <;> simp [map_smul])
    (fun _ _ _ ↦ by ext <;> simp [map_add]) (fun _ _ _ ↦ by ext <;> simp [map_smul])

@[simp] theorem cupZeroLeft_apply (f₁ : ∀ n, A₁ n →ₗ[R] C₁ n) (p q : ℤ)
    (a₁ : A₁ p) (y : Obj A₂ C₂ q) :
    cupZeroLeft (A₂ := A₂) (C₂ := C₂) cupA cupC f₁ p q a₁ y =
      (cupA p q a₁ y.1, p.negOnePow •
        castEquiv (R := R) C₃ (by omega : p + (q - 1) = p + q - 1)
          (cupC p (q - 1) (f₁ p a₁) y.2)) := rfl

@[simp] theorem cupOneRight_apply (f₂ : ∀ n, A₂ n →ₗ[R] C₂ n) (p q : ℤ)
    (x : Obj A₁ C₁ p) (a₂ : A₂ q) :
    cupOneRight (A₁ := A₁) (C₁ := C₁) cupA cupC f₂ p q x a₂ =
      (cupA p q x.1 a₂,
        castEquiv (R := R) C₃ (by omega : (p - 1) + q = p + q - 1)
          (cupC (p - 1) q x.2 (f₂ q a₂))) := rfl

/-- Compatibility of `cupZeroLeft` along `proj` with `cup 0` when `g₁ = g₂ = 0`. -/
theorem cupZeroLeft_proj (f₁ : ∀ n, A₁ n →ₗ[R] C₁ n) (f₂ : ∀ n, A₂ n →ₗ[R] C₂ n)
    (p q : ℤ) (x : Obj A₁ C₁ p) (y : Obj A₂ C₂ q) :
    cupZeroLeft (A₂ := A₂) (C₂ := C₂) cupA cupC f₁ p q (proj (R := R) A₁ C₁ p x) y =
      cup cupA cupC (0 : R) f₁ (fun _ ↦ 0) f₂ (fun _ ↦ 0) p q x y := by ext <;> simp

/-- Compatibility of `cupOneRight` along `proj` with `cup 1` when `g₁ = g₂ = 0`. -/
theorem cupOneRight_proj (f₁ : ∀ n, A₁ n →ₗ[R] C₁ n) (f₂ : ∀ n, A₂ n →ₗ[R] C₂ n)
    (p q : ℤ) (x : Obj A₁ C₁ p) (y : Obj A₂ C₂ q) :
    cupOneRight (A₁ := A₁) (C₁ := C₁) cupA cupC f₂ p q x (proj (R := R) A₂ C₂ q y) =
      cup cupA cupC (1 : R) f₁ (fun _ ↦ 0) f₂ (fun _ ↦ 0) p q x y := by ext <;> simp

/-- Action of `cupZeroLeft` on an `inlC` fiber element. -/
theorem cupZeroLeft_inlC (f₁ : ∀ n, A₁ n →ₗ[R] C₁ n) (p q : ℤ)
    (a₁ : A₁ p) (c₂ : C₂ (q - 1)) :
    cupZeroLeft (A₂ := A₂) (C₂ := C₂) cupA cupC f₁ p q a₁ (inlC (R := R) A₂ C₂ q c₂) =
      inlC (R := R) A₃ C₃ (p + q)
        (p.negOnePow • castEquiv (R := R) C₃ (by omega : p + (q - 1) = p + q - 1)
          (cupC p (q - 1) (f₁ p a₁) c₂)) := by ext <;> simp

/-- Action of `cupOneRight` on an `inlC` fiber element. -/
theorem cupOneRight_inlC (f₂ : ∀ n, A₂ n →ₗ[R] C₂ n) (p q : ℤ)
    (c₁ : C₁ (p - 1)) (a₂ : A₂ q) :
    cupOneRight (A₁ := A₁) (C₁ := C₁) cupA cupC f₂ p q (inlC (R := R) A₁ C₁ p c₁) a₂ =
      inlC (R := R) A₃ C₃ (p + q)
        (castEquiv (R := R) C₃ (by omega : (p - 1) + q = p + q - 1)
          (cupC (p - 1) q c₁ (f₂ q a₂))) := by ext <;> simp
end CupCore

/-- Cochain homotopy `H : MF₁^p →ₗ[R] MF₂^q →ₗ[R] MF₃^{p + q - 1}` sending
`(a₁, c₁), (a₂, c₂)` to `(0, (-1)^p • (c₁ ∪_C c₂))`. -/
def cupHomotopy (cupC : ∀ p q, C₁ p →ₗ[R] C₂ q →ₗ[R] C₃ (p + q)) (p q : ℤ) :
    Obj A₁ C₁ p →ₗ[R] Obj A₂ C₂ q →ₗ[R] Obj A₃ C₃ (p + q - 1) :=
  LinearMap.mk₂ R
    (fun x y ↦ (0, p.negOnePow •
      castEquiv (R := R) C₃ (by omega : (p - 1) + (q - 1) = (p + q - 1) - 1)
        (cupC (p - 1) (q - 1) x.2 y.2)))
    (fun _ _ _ ↦ by ext <;> simp [map_add, smul_add])
    (fun r _ _ ↦ by ext <;> simp [map_smul, smul_comm p.negOnePow r])
    (fun _ _ _ ↦ by ext <;> simp [map_add, smul_add])
    (fun r _ _ ↦ by ext <;> simp [map_smul, smul_comm p.negOnePow r])

@[simp] theorem cupHomotopy_fst (cupC : ∀ p q, C₁ p →ₗ[R] C₂ q →ₗ[R] C₃ (p + q))
    (p q : ℤ) (x : Obj A₁ C₁ p) (y : Obj A₂ C₂ q) :
    (cupHomotopy (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) cupC p q x y).1 = 0 := rfl

@[simp] theorem cupHomotopy_snd (cupC : ∀ p q, C₁ p →ₗ[R] C₂ q →ₗ[R] C₃ (p + q))
    (p q : ℤ) (x : Obj A₁ C₁ p) (y : Obj A₂ C₂ q) :
    (cupHomotopy (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) cupC p q x y).2 =
      p.negOnePow • castEquiv (R := R) C₃ (by omega : (p - 1) + (q - 1) = (p + q - 1) - 1)
        (cupC (p - 1) (q - 1) x.2 y.2) := rfl

section CupTheorems
variable {dA₁ : ∀ n, A₁ n →ₗ[R] A₁ (n + 1)} {dC₁ : ∀ n, C₁ n →ₗ[R] C₁ (n + 1)}
variable {f₁ g₁ : ∀ n, A₁ n →ₗ[R] C₁ n}
variable {dA₂ : ∀ n, A₂ n →ₗ[R] A₂ (n + 1)} {dC₂ : ∀ n, C₂ n →ₗ[R] C₂ (n + 1)}
variable {f₂ g₂ : ∀ n, A₂ n →ₗ[R] C₂ n}
variable {dA₃ : ∀ n, A₃ n →ₗ[R] A₃ (n + 1)} {dC₃ : ∀ n, C₃ n →ₗ[R] C₃ (n + 1)}
variable {f₃ g₃ : ∀ n, A₃ n →ₗ[R] C₃ n}
variable (cupA : ∀ p q, A₁ p →ₗ[R] A₂ q →ₗ[R] A₃ (p + q))
variable (cupC : ∀ p q, C₁ p →ₗ[R] C₂ q →ₗ[R] C₃ (p + q))

/-- Graded Leibniz rule for the parameterized mapping fiber cup product `cup α`. -/
theorem cup_leibniz (α : R)
    (hleibA : ∀ p q a₁ a₂, dA₃ (p + q) (cupA p q a₁ a₂) =
      castEquiv (R := R) A₃ (by omega : (p + 1) + q = p + q + 1) (cupA (p + 1) q (dA₁ p a₁) a₂) +
      p.negOnePow • castEquiv (R := R) A₃ (by omega : p + (q + 1) = p + q + 1)
        (cupA p (q + 1) a₁ (dA₂ q a₂)))
    (hleibC : ∀ p q c₁ c₂, dC₃ (p + q) (cupC p q c₁ c₂) =
      castEquiv (R := R) C₃ (by omega : (p + 1) + q = p + q + 1) (cupC (p + 1) q (dC₁ p c₁) c₂) +
      p.negOnePow • castEquiv (R := R) C₃ (by omega : p + (q + 1) = p + q + 1)
        (cupC p (q + 1) c₁ (dC₂ q c₂)))
    (hf₁ : ∀ n a, f₁ (n + 1) (dA₁ n a) = dC₁ n (f₁ n a))
    (hg₁ : ∀ n a, g₁ (n + 1) (dA₁ n a) = dC₁ n (g₁ n a))
    (hf₂ : ∀ n a, f₂ (n + 1) (dA₂ n a) = dC₂ n (f₂ n a))
    (hg₂ : ∀ n a, g₂ (n + 1) (dA₂ n a) = dC₂ n (g₂ n a))
    (hf_mul : ∀ p q a₁ a₂, f₃ (p + q) (cupA p q a₁ a₂) = cupC p q (f₁ p a₁) (f₂ q a₂))
    (hg_mul : ∀ p q a₁ a₂, g₃ (p + q) (cupA p q a₁ a₂) = cupC p q (g₁ p a₁) (g₂ q a₂))
    (p q : ℤ) (x : Obj A₁ C₁ p) (y : Obj A₂ C₂ q) :
    diff dA₃ dC₃ f₃ g₃ (p + q) (cup cupA cupC α f₁ g₁ f₂ g₂ p q x y) =
      castEquiv (R := R) (Obj A₃ C₃) (by omega : (p + 1) + q = p + q + 1)
        (cup cupA cupC α f₁ g₁ f₂ g₂ (p + 1) q (diff dA₁ dC₁ f₁ g₁ p x) y) +
      p.negOnePow • castEquiv (R := R) (Obj A₃ C₃) (by omega : p + (q + 1) = p + q + 1)
        (cup cupA cupC α f₁ g₁ f₂ g₂ p (q + 1) x (diff dA₂ dC₂ f₂ g₂ q y)) := by
  have hw₁ : ∀ n a, weight (1 - α) f₁ g₁ (n + 1) (dA₁ n a) = dC₁ n (weight (1 - α) f₁ g₁ n a) :=
    fun n a ↦ by simp [weight_apply, hf₁, hg₁]
  have hw₂ : ∀ n a, weight α f₂ g₂ (n + 1) (dA₂ n a) = dC₂ n (weight α f₂ g₂ n a) :=
    fun n a ↦ by simp [weight_apply, hf₂, hg₂]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, diff_fst, cup_fst, castEquiv_obj_fst]
    exact hleibA p q x.1 y.1
  · simp only [Prod.snd_add, Prod.smul_snd, diff_snd, cup_snd, cup_fst, diff_fst,
      castEquiv_obj_snd, diffPrev_apply, map_add, castEquiv_units_smul, castEquiv_trans]
    apply (castEquiv (R := R) C₃ (add_sub_cancel_right (p + q) 1)).injective
    simp only [map_add, castEquiv_units_smul, castEquiv_trans, castEquiv_rfl]
    rw [map_units_smul (dC₃ (p + q - 1)) p.negOnePow,
      map_castEquiv 1 dC₃ (by omega : (p - 1) + q = p + q - 1),
      map_castEquiv 1 dC₃ (by omega : p + (q - 1) = p + q - 1),
      hleibC (p - 1) q, hleibC p (q - 1),
      map₂_castEquiv_left cupC (add_sub_cancel_right p 1).symm q,
      map₂_castEquiv_right cupC p (add_sub_cancel_right q 1).symm]
    simp only [map_sub, map_add, map_neg, castEquiv_units_smul, castEquiv_trans, castEquiv_rfl,
      LinearMap.sub_apply, negOnePow_sub_one_smul, negOnePow_add_one_smul,
      negOnePow_smul_negOnePow_smul, smul_sub, smul_add, hw₁ p x.1, hw₂ q y.1]
    rw [map₂_castEquiv_left cupC (sub_add_cancel p 1) q,
      map₂_castEquiv_right cupC p (sub_add_cancel q 1)]
    have hfg :
        f₃ (p + q) (cupA p q x.1 y.1) - g₃ (p + q) (cupA p q x.1 y.1) =
          cupC p q (f₁ p x.1 - g₁ p x.1) (weight α f₂ g₂ q y.1) +
          cupC p q (weight (1 - α) f₁ g₁ p x.1) (f₂ q y.1 - g₂ q y.1) := by
      rw [hf_mul, hg_mul]
      simp only [weight_apply, map_sub, map_add, map_smul, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, sub_smul, one_smul, smul_sub]
      abel
    rw [hfg]; simp only [map_sub, LinearMap.sub_apply]; abel

/-- Explicit homotopy invariance of `cup α`: `cup α - cup β = (α - β) • (d_MF ∘ H + H ∘ d_MF)`. -/
theorem cup_sub_cup (α β : R)
    (hleibC : ∀ p q c₁ c₂, dC₃ (p + q) (cupC p q c₁ c₂) =
      castEquiv (R := R) C₃ (by omega : (p + 1) + q = p + q + 1) (cupC (p + 1) q (dC₁ p c₁) c₂) +
      p.negOnePow • castEquiv (R := R) C₃ (by omega : p + (q + 1) = p + q + 1)
        (cupC p (q + 1) c₁ (dC₂ q c₂)))
    (p q : ℤ) (x : Obj A₁ C₁ p) (y : Obj A₂ C₂ q) :
    cup cupA cupC α f₁ g₁ f₂ g₂ p q x y - cup cupA cupC β f₁ g₁ f₂ g₂ p q x y =
      (α - β) •
        (castEquiv (R := R) (Obj A₃ C₃) (sub_add_cancel (p + q) 1)
            (diff dA₃ dC₃ f₃ g₃ (p + q - 1)
              (cupHomotopy (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) cupC p q x y)) +
          castEquiv (R := R) (Obj A₃ C₃) (by omega : (p + 1) + q - 1 = p + q)
            (cupHomotopy (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) cupC (p + 1) q
              (diff dA₁ dC₁ f₁ g₁ p x) y) +
          p.negOnePow • castEquiv (R := R) (Obj A₃ C₃) (by omega : p + (q + 1) - 1 = p + q)
            (cupHomotopy (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) cupC p (q + 1)
              x (diff dA₂ dC₂ f₂ g₂ q y))) := by
  apply Prod.ext
  · simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_add, cup_fst, castEquiv_obj_fst,
      diff_fst, cupHomotopy_fst, map_zero, zero_add, smul_zero, sub_self]
  · simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_add, cup_snd, castEquiv_obj_snd, diff_snd,
      cupHomotopy_fst, cupHomotopy_snd, diffPrev_apply, map_zero, zero_sub, map_neg,
      castEquiv_units_smul, castEquiv_trans]
    have h1 : cupC (p - 1) q x.2 (weight α f₂ g₂ q y.1) -
        cupC (p - 1) q x.2 (weight β f₂ g₂ q y.1) =
          (α - β) • cupC (p - 1) q x.2 (f₂ q y.1 - g₂ q y.1) := by
      rw [← map_sub, weight_sub_weight, map_smul]
    have h2 : cupC p (q - 1) (weight (1 - α) f₁ g₁ p x.1) y.2 -
        cupC p (q - 1) (weight (1 - β) f₁ g₁ p x.1) y.2 =
          -((α - β) • cupC p (q - 1) (f₁ p x.1 - g₁ p x.1) y.2) := by
      have hcoef : (1 - α) - (1 - β) = -(α - β) := by
        ring
      rw [← LinearMap.sub_apply, ← map_sub, weight_sub_weight, hcoef, neg_smul, map_neg,
        map_smul, LinearMap.neg_apply, LinearMap.smul_apply]
    have hL :
        (castEquiv (R := R) C₃ (by omega : (p - 1) + q = p + q - 1)
            (cupC (p - 1) q x.2 (weight α f₂ g₂ q y.1)) +
          p.negOnePow • castEquiv (R := R) C₃ (by omega : p + (q - 1) = p + q - 1)
            (cupC p (q - 1) (weight (1 - α) f₁ g₁ p x.1) y.2)) -
        (castEquiv (R := R) C₃ (by omega : (p - 1) + q = p + q - 1)
            (cupC (p - 1) q x.2 (weight β f₂ g₂ q y.1)) +
          p.negOnePow • castEquiv (R := R) C₃ (by omega : p + (q - 1) = p + q - 1)
            (cupC p (q - 1) (weight (1 - β) f₁ g₁ p x.1) y.2)) =
        (α - β) •
          (castEquiv (R := R) C₃ (by omega : (p - 1) + q = p + q - 1)
              (cupC (p - 1) q x.2 (f₂ q y.1 - g₂ q y.1)) -
            p.negOnePow • castEquiv (R := R) C₃ (by omega : p + (q - 1) = p + q - 1)
              (cupC p (q - 1) (f₁ p x.1 - g₁ p x.1) y.2)) := by
      calc _ = castEquiv (R := R) C₃ (by omega : (p - 1) + q = p + q - 1)
              (cupC (p - 1) q x.2 (weight α f₂ g₂ q y.1) -
                cupC (p - 1) q x.2 (weight β f₂ g₂ q y.1)) +
            p.negOnePow • castEquiv (R := R) C₃ (by omega : p + (q - 1) = p + q - 1)
              (cupC p (q - 1) (weight (1 - α) f₁ g₁ p x.1) y.2 -
                cupC p (q - 1) (weight (1 - β) f₁ g₁ p x.1) y.2) := by
            simp only [map_sub, smul_sub]; abel
        _ = _ := by
            rw [h1, h2, map_smul, map_neg, map_smul, smul_neg, smul_comm p.negOnePow (α - β),
              smul_sub]; abel
    rw [hL]; congr 1
    rw [map_units_smul (dC₃ (p + q - 1 - 1)) p.negOnePow,
      map_castEquiv 1 dC₃ (by omega : (p - 1) + (q - 1) = (p + q - 1) - 1),
      hleibC (p - 1) (q - 1),
      map₂_castEquiv_left cupC (add_sub_cancel_right p 1).symm (q - 1),
      map₂_castEquiv_right cupC (p - 1) (add_sub_cancel_right q 1).symm]
    simp only [map_add, map_sub, map_neg, castEquiv_units_smul, LinearMap.sub_apply,
      castEquiv_trans, negOnePow_sub_one_smul, negOnePow_add_one_smul,
      negOnePow_smul_negOnePow_smul, smul_sub, smul_add, neg_add]
    rw [map₂_castEquiv_left cupC (sub_add_cancel p 1) (q - 1),
      map₂_castEquiv_right cupC (p - 1) (sub_add_cancel q 1)]
    simp only [castEquiv_trans, negOnePow_smul_negOnePow_smul, smul_neg]
    abel

/-- On cocycles (`d_MF x = 0`, `d_MF y = 0`), `cup α x y` and `cup β x y` differ by an explicit
coboundary `d_MF ((α - β) • cupHomotopy x y)`. -/
theorem cup_sub_cup_of_cocycle (α β : R)
    (hleibC : ∀ p q c₁ c₂, dC₃ (p + q) (cupC p q c₁ c₂) =
      castEquiv (R := R) C₃ (by omega : (p + 1) + q = p + q + 1) (cupC (p + 1) q (dC₁ p c₁) c₂) +
      p.negOnePow • castEquiv (R := R) C₃ (by omega : p + (q + 1) = p + q + 1)
        (cupC p (q + 1) c₁ (dC₂ q c₂)))
    {p q : ℤ} {x : Obj A₁ C₁ p} {y : Obj A₂ C₂ q}
    (hx : diff dA₁ dC₁ f₁ g₁ p x = 0) (hy : diff dA₂ dC₂ f₂ g₂ q y = 0) :
    cup cupA cupC α f₁ g₁ f₂ g₂ p q x y - cup cupA cupC β f₁ g₁ f₂ g₂ p q x y =
      castEquiv (R := R) (Obj A₃ C₃) (sub_add_cancel (p + q) 1)
        (diff dA₃ dC₃ f₃ g₃ (p + q - 1)
          ((α - β) • cupHomotopy (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) cupC p q x y)) := by
  rw [cup_sub_cup (dA₁ := dA₁) (dC₁ := dC₁) (dA₂ := dA₂) (dC₂ := dC₂)
    (dA₃ := dA₃) (dC₃ := dC₃) (f₃ := f₃) (g₃ := g₃) cupA cupC α β hleibC p q x y, hx, hy]
  simp
end CupTheorems

/-- Functoriality of `cup α` under compatible morphisms `(φAᵢ, φCᵢ)` of mapping fibers. -/
theorem map_cup {B₁ D₁ B₂ D₂ B₃ D₃ : ℤ → Type*}
    [∀ n, AddCommGroup (B₁ n)] [∀ n, Module R (B₁ n)]
    [∀ n, AddCommGroup (D₁ n)] [∀ n, Module R (D₁ n)]
    [∀ n, AddCommGroup (B₂ n)] [∀ n, Module R (B₂ n)]
    [∀ n, AddCommGroup (D₂ n)] [∀ n, Module R (D₂ n)]
    [∀ n, AddCommGroup (B₃ n)] [∀ n, Module R (B₃ n)]
    [∀ n, AddCommGroup (D₃ n)] [∀ n, Module R (D₃ n)] (α : R)
    {cupA : ∀ p q, A₁ p →ₗ[R] A₂ q →ₗ[R] A₃ (p + q)}
    {cupC : ∀ p q, C₁ p →ₗ[R] C₂ q →ₗ[R] C₃ (p + q)}
    {f₁ g₁ : ∀ n, A₁ n →ₗ[R] C₁ n} {f₂ g₂ : ∀ n, A₂ n →ₗ[R] C₂ n}
    {cupB : ∀ p q, B₁ p →ₗ[R] B₂ q →ₗ[R] B₃ (p + q)}
    {cupD : ∀ p q, D₁ p →ₗ[R] D₂ q →ₗ[R] D₃ (p + q)}
    {f₁' g₁' : ∀ n, B₁ n →ₗ[R] D₁ n} {f₂' g₂' : ∀ n, B₂ n →ₗ[R] D₂ n}
    (φA₁ : ∀ n, A₁ n →ₗ[R] B₁ n) (φC₁ : ∀ n, C₁ n →ₗ[R] D₁ n)
    (φA₂ : ∀ n, A₂ n →ₗ[R] B₂ n) (φC₂ : ∀ n, C₂ n →ₗ[R] D₂ n)
    (φA₃ : ∀ n, A₃ n →ₗ[R] B₃ n) (φC₃ : ∀ n, C₃ n →ₗ[R] D₃ n)
    (hcupA : ∀ p q a₁ a₂, φA₃ (p + q) (cupA p q a₁ a₂) = cupB p q (φA₁ p a₁) (φA₂ q a₂))
    (hcupC : ∀ p q c₁ c₂, φC₃ (p + q) (cupC p q c₁ c₂) = cupD p q (φC₁ p c₁) (φC₂ q c₂))
    (hf₁ : ∀ n a, φC₁ n (f₁ n a) = f₁' n (φA₁ n a))
    (hg₁ : ∀ n a, φC₁ n (g₁ n a) = g₁' n (φA₁ n a))
    (hf₂ : ∀ n a, φC₂ n (f₂ n a) = f₂' n (φA₂ n a))
    (hg₂ : ∀ n a, φC₂ n (g₂ n a) = g₂' n (φA₂ n a))
    (p q : ℤ) (x : Obj A₁ C₁ p) (y : Obj A₂ C₂ q) :
    map φA₃ φC₃ (p + q) (cup cupA cupC α f₁ g₁ f₂ g₂ p q x y) =
      cup cupB cupD α f₁' g₁' f₂' g₂' p q (map φA₁ φC₁ p x) (map φA₂ φC₂ q y) := by
  apply Prod.ext
  · exact hcupA p q x.1 y.1
  · simp only [map_apply, cup_snd, map_add]
    rw [map_units_smul (φC₃ (p + q - 1)) p.negOnePow,
      map₀_castEquiv φC₃ (by omega : (p - 1) + q = p + q - 1),
      map₀_castEquiv φC₃ (by omega : p + (q - 1) = p + q - 1),
      hcupC (p - 1) q, hcupC p (q - 1)]
    simp [weight_apply, hf₁, hg₁, hf₂, hg₂]
end CupProduct
end MappingFiber
