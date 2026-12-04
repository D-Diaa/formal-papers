/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddProjector

/-!
# Root-of-Unity Specialization and Pole-Free Alcove Projectors

This file builds the root-of-unity specialization combinators and canonical pole-free alcove
projectors for affine $\mathfrak{so}_{2r+1}$ ($r \ge 2, k \ge 1$) at
$s_0 = \exp(\pi i / (4(k + 2r - 1)))$:

1. Basic algebraic identities for `SoOddQHom` (`comp_assoc`, `comp_id`, `id_comp`, `zero_comp`,
   `comp_zero`, `add_comp`, `comp_add`, `smul_comp`, `comp_smul`) and `soOddEvRoot` (evaluation
   at `soOddRootVal r k` typed directly over `soOddRootUnit r k`).
2. Tensor-product hom combinators (`spinorPowTensorHom`, `spinorPowTensorRight`,
   `spinorPowPartialTraceRight`) and pivotal trace `spinorPowPivotalTrace`, together with
   compatibility with `soOddLiftHom` and `soOddEvHom` / `soOddEvRoot`.
3. **Pole-Free Pieri Step** (`exists_soOddPieriProj_reg`): tensoring any pole-free alcoved
   projector with the spinor representation $S$ splits into pole-free projectors for every
   dominant summand in $\overline{\mathcal{A}} = \mathcal{A} \cup \partial\mathcal{A}$, using
   `exists_soOddExtProj_reg`, `soOddMultiLagrange_reg`, and `soOddBarAlcove_separated`.
4. **Canonical Alcove Projectors** (`SoOddRegIrred`, `exists_soOddRegIrred_alcove`): pole-free
   projectors for every alcove weight $w \in P_+^k(\mathfrak{so}_{2r+1})$ by induction via
   `isSoOddAlcove_pred`.
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

/-! ### 0. Algebraic Identities for `SoOddQHom` and Root Evaluation Wrapper -/

section HomAlgebra

variable {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
variable {ι κ μ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]

@[simp]
lemma SoOddQHom.id_comp {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (f : SoOddQHom M N) : (SoOddQHom.id N).comp f = f := by
  ext y x; simp

@[simp]
lemma SoOddQHom.comp_id {M : SoOddQMod r R s ι} {N : SoOddQMod r R s κ}
    (f : SoOddQHom M N) : f.comp (SoOddQHom.id M) = f := by
  ext y x; simp

lemma SoOddQHom.comp_assoc {L : SoOddQMod r R s ι} {M : SoOddQMod r R s κ}
    {N : SoOddQMod r R s μ} {P : SoOddQMod r R s ν}
    (h : SoOddQHom N P) (g : SoOddQHom M N) (f : SoOddQHom L M) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext y x; simp [Matrix.mul_assoc]

@[simp]
lemma SoOddQHom.zero_comp {L : SoOddQMod r R s ι} {M : SoOddQMod r R s κ}
    {N : SoOddQMod r R s μ} (f : SoOddQHom L M) :
    (SoOddQHom.zero M N).comp f = SoOddQHom.zero L N := by
  ext y x; simp

@[simp]
lemma SoOddQHom.comp_zero {L : SoOddQMod r R s ι} {M : SoOddQMod r R s κ}
    {N : SoOddQMod r R s μ} (g : SoOddQHom M N) :
    g.comp (SoOddQHom.zero L M) = SoOddQHom.zero L N := by
  ext y x; simp

lemma SoOddQHom.add_comp {L : SoOddQMod r R s ι} {M : SoOddQMod r R s κ}
    {N : SoOddQMod r R s μ} (g₁ g₂ : SoOddQHom M N) (f : SoOddQHom L M) :
    (g₁.add g₂).comp f = (g₁.comp f).add (g₂.comp f) := by
  ext y x; simp [Matrix.add_mul]

lemma SoOddQHom.comp_add {L : SoOddQMod r R s ι} {M : SoOddQMod r R s κ}
    {N : SoOddQMod r R s μ} (g : SoOddQHom M N) (f₁ f₂ : SoOddQHom L M) :
    g.comp (f₁.add f₂) = (g.comp f₁).add (g.comp f₂) := by
  ext y x; simp [Matrix.mul_add]

lemma SoOddQHom.smul_comp {L : SoOddQMod r R s ι} {M : SoOddQMod r R s κ}
    {N : SoOddQMod r R s μ} (a : R) (g : SoOddQHom M N) (f : SoOddQHom L M) :
    (SoOddQHom.smul a g).comp f = SoOddQHom.smul a (g.comp f) := by
  ext y x; simp [Matrix.smul_mul]

lemma SoOddQHom.comp_smul {L : SoOddQMod r R s ι} {M : SoOddQMod r R s κ}
    {N : SoOddQMod r R s μ} (a : R) (g : SoOddQHom M N) (f : SoOddQHom L M) :
    g.comp (SoOddQHom.smul a f) = SoOddQHom.smul a (g.comp f) := by
  ext y x; simp [Matrix.mul_smul]

end HomAlgebra

private lemma soOdd_ringHom_unit_zpow {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (u : Rˣ) (e : ℤ) :
    φ ((u ^ e : Rˣ) : R) = ((Units.map φ.toMonoidHom u ^ e : R'ˣ) : R') := by
  rw [← map_zpow (Units.map φ.toMonoidHom) u e]; rfl

private lemma soOdd_ringHom_unit_sq_zpow {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (u : Rˣ) (e : ℤ) :
    φ (((u ^ 2) ^ e : Rˣ) : R) =
      (((Units.map φ.toMonoidHom u ^ 2) ^ e : R'ˣ) : R') := by
  rw [← map_pow (Units.map φ.toMonoidHom) u 2, ← map_zpow (Units.map φ.toMonoidHom) (u ^ 2) e]
  rfl

/-! ### 1. Tensor Hom Combinators, Partial Trace, and Pivotal Trace -/

section TensorCombinators

/-- Constant scalar $z \in \mathbb{C}$ viewed as a regular function at $c \in \mathbb{C}$. -/
noncomputable def soOddRegConst (c z : ℂ) : SoOddRegAt c :=
  ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C z),
    poly_mem_soOddRegAt c (Polynomial.C z)⟩

@[simp]
lemma soOddRegConst_evAt (c z : ℂ) : soOddEvAt c (soOddRegConst c z) = z := by
  rw [soOddRegConst, soOddEvAt_poly, Polynomial.eval_C]

@[simp]
lemma soOddRegConst_val (c z : ℂ) :
    ((soOddRegConst c z : SoOddRegAt c) : RatFunc ℂ) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C z) := rfl

lemma soOddRegConst_zero (c : ℂ) : soOddRegConst c 0 = 0 := by
  apply Subtype.ext; simp [soOddRegConst]

lemma soOddRegConst_one (c : ℂ) : soOddRegConst c 1 = 1 := by
  apply Subtype.ext; simp [soOddRegConst]

lemma soOddRegConst_add (c z₁ z₂ : ℂ) :
    soOddRegConst c (z₁ + z₂) = soOddRegConst c z₁ + soOddRegConst c z₂ := by
  apply Subtype.ext; simp [soOddRegConst]

lemma soOddRegConst_mul (c z₁ z₂ : ℂ) :
    soOddRegConst c (z₁ * z₂) = soOddRegConst c z₁ * soOddRegConst c z₂ := by
  apply Subtype.ext; simp [soOddRegConst]

/-- Tensor product of morphisms on spinor powers $S^{\otimes a_1} \to S^{\otimes a_2}$ and
$S^{\otimes b_1} \to S^{\otimes b_2}$, conjugated by `spinorPowAddIso`. -/
def spinorPowTensorHom {r a₁ a₂ b₁ b₂ : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s a₁) (SoOddQMod.spinorPow r R s a₂))
    (g : SoOddQHom (SoOddQMod.spinorPow r R s b₁) (SoOddQMod.spinorPow r R s b₂)) :
    SoOddQHom (SoOddQMod.spinorPow r R s (a₁ + b₁))
      (SoOddQMod.spinorPow r R s (a₂ + b₂)) :=
  (spinorPowAddIso r R s a₂ b₂).comp
    ((SoOddQHom.tensorHom f g).comp (spinorPowAddIsoInv r R s a₁ b₁))

@[simp]
lemma spinorPowTensorHom_toMatrix {r a₁ a₂ b₁ b₂ : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s a₁) (SoOddQMod.spinorPow r R s a₂))
    (g : SoOddQHom (SoOddQMod.spinorPow r R s b₁) (SoOddQMod.spinorPow r R s b₂))
    (y : Fin (a₂ + b₂) → Fin r → Bool) (x : Fin (a₁ + b₁) → Fin r → Bool) :
    (spinorPowTensorHom f g).toMatrix y x =
      f.toMatrix ((finAppendEquiv a₂ b₂ (Fin r → Bool)).symm y).1
        ((finAppendEquiv a₁ b₁ (Fin r → Bool)).symm x).1 *
      g.toMatrix ((finAppendEquiv a₂ b₂ (Fin r → Bool)).symm y).2
        ((finAppendEquiv a₁ b₁ (Fin r → Bool)).symm x).2 := by
  simp only [spinorPowTensorHom, SoOddQHom.comp_toMatrix, Matrix.mul_apply,
    spinorPowAddIso_toMatrix, spinorPowAddIsoInv_toMatrix, SoOddQHom.tensorHom_toMatrix,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single ((finAppendEquiv a₂ b₂ _).symm y)]
  · rw [Finset.sum_eq_single ((finAppendEquiv a₁ b₁ _).symm x)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, mul_one]
    · intro p _ hp; simp only [hp, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro q _ hq
    have hne : y ≠ finAppendEquiv a₂ b₂ _ q := fun h ↦ hq (by
      have := congrArg (finAppendEquiv a₂ b₂ _).symm h
      simpa using this.symm)
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

@[simp]
lemma spinorPowTensorHom_id {r a b : ℕ} {R : Type*} [CommRing R] {s : Rˣ} :
    spinorPowTensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s a))
      (SoOddQHom.id (SoOddQMod.spinorPow r R s b)) =
      SoOddQHom.id (SoOddQMod.spinorPow r R s (a + b)) := by
  ext y x
  rw [spinorPowTensorHom_toMatrix]
  simp only [SoOddQHom.id_toMatrix, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · have hne : (finAppendEquiv a b _).symm y ≠ (finAppendEquiv a b _).symm x :=
      fun heq ↦ h ((finAppendEquiv a b _).symm.injective heq)
    have hpair : ¬(((finAppendEquiv a b _).symm y).1 = ((finAppendEquiv a b _).symm x).1 ∧
        ((finAppendEquiv a b _).symm y).2 = ((finAppendEquiv a b _).symm x).2) :=
      fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    simp only [h, ↓reduceIte]
    by_cases h1 : ((finAppendEquiv a b _).symm y).1 = ((finAppendEquiv a b _).symm x).1
    · have h2 : ((finAppendEquiv a b _).symm y).2 ≠ ((finAppendEquiv a b _).symm x).2 :=
        fun h2 ↦ hpair ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte, one_mul]
    · simp only [h1, ↓reduceIte, zero_mul]

lemma spinorPowTensorHom_comp {r a₁ a₂ a₃ b₁ b₂ b₃ : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f₂ : SoOddQHom (SoOddQMod.spinorPow r R s a₂) (SoOddQMod.spinorPow r R s a₃))
    (f₁ : SoOddQHom (SoOddQMod.spinorPow r R s a₁) (SoOddQMod.spinorPow r R s a₂))
    (g₂ : SoOddQHom (SoOddQMod.spinorPow r R s b₂) (SoOddQMod.spinorPow r R s b₃))
    (g₁ : SoOddQHom (SoOddQMod.spinorPow r R s b₁) (SoOddQMod.spinorPow r R s b₂)) :
    (spinorPowTensorHom f₂ g₂).comp (spinorPowTensorHom f₁ g₁) =
      spinorPowTensorHom (f₂.comp f₁) (g₂.comp g₁) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, spinorPowTensorHom_toMatrix, Matrix.mul_apply]
  rw [Fintype.sum_equiv (finAppendEquiv a₂ b₂ (Fin r → Bool)).symm _
    (fun p ↦ (f₂.toMatrix ((finAppendEquiv a₃ b₃ _).symm y).1 p.1 *
      g₂.toMatrix ((finAppendEquiv a₃ b₃ _).symm y).2 p.2) *
      (f₁.toMatrix p.1 ((finAppendEquiv a₁ b₁ _).symm x).1 *
        g₁.toMatrix p.2 ((finAppendEquiv a₁ b₁ _).symm x).2)) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

@[simp]
lemma spinorPowTensorHom_zero_left {r a₁ a₂ b₁ b₂ : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (g : SoOddQHom (SoOddQMod.spinorPow r R s b₁) (SoOddQMod.spinorPow r R s b₂)) :
    spinorPowTensorHom (SoOddQHom.zero (SoOddQMod.spinorPow r R s a₁)
      (SoOddQMod.spinorPow r R s a₂)) g =
      SoOddQHom.zero _ _ := by
  ext y x; simp

@[simp]
lemma spinorPowTensorHom_zero_right {r a₁ a₂ b₁ b₂ : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s a₁) (SoOddQMod.spinorPow r R s a₂)) :
    spinorPowTensorHom f (SoOddQHom.zero (SoOddQMod.spinorPow r R s b₁)
      (SoOddQMod.spinorPow r R s b₂)) =
      SoOddQHom.zero _ _ := by
  ext y x; simp

lemma spinorPowTensorHom_add_left {r a₁ a₂ b₁ b₂ : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f₁ f₂ : SoOddQHom (SoOddQMod.spinorPow r R s a₁) (SoOddQMod.spinorPow r R s a₂))
    (g : SoOddQHom (SoOddQMod.spinorPow r R s b₁) (SoOddQMod.spinorPow r R s b₂)) :
    spinorPowTensorHom (f₁.add f₂) g =
      (spinorPowTensorHom f₁ g).add (spinorPowTensorHom f₂ g) := by
  ext y x; simp [add_mul]

lemma spinorPowTensorHom_add_right {r a₁ a₂ b₁ b₂ : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s a₁) (SoOddQMod.spinorPow r R s a₂))
    (g₁ g₂ : SoOddQHom (SoOddQMod.spinorPow r R s b₁) (SoOddQMod.spinorPow r R s b₂)) :
    spinorPowTensorHom f (g₁.add g₂) =
      (spinorPowTensorHom f g₁).add (spinorPowTensorHom f g₂) := by
  ext y x; simp [mul_add]

lemma spinorPowTensorHom_smul_left {r a₁ a₂ b₁ b₂ : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (k : R) (f : SoOddQHom (SoOddQMod.spinorPow r R s a₁) (SoOddQMod.spinorPow r R s a₂))
    (g : SoOddQHom (SoOddQMod.spinorPow r R s b₁) (SoOddQMod.spinorPow r R s b₂)) :
    spinorPowTensorHom (SoOddQHom.smul k f) g = SoOddQHom.smul k (spinorPowTensorHom f g) := by
  ext y x; simp [mul_assoc]

lemma spinorPowTensorHom_smul_right {r a₁ a₂ b₁ b₂ : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (k : R) (f : SoOddQHom (SoOddQMod.spinorPow r R s a₁) (SoOddQMod.spinorPow r R s a₂))
    (g : SoOddQHom (SoOddQMod.spinorPow r R s b₁) (SoOddQMod.spinorPow r R s b₂)) :
    spinorPowTensorHom f (SoOddQHom.smul k g) = SoOddQHom.smul k (spinorPowTensorHom f g) := by
  ext y x; simp only [spinorPowTensorHom_toMatrix, SoOddQHom.smul_toMatrix, Matrix.smul_apply,
    smul_eq_mul]; ring

lemma spinorPowHomMap_tensorHom {r a₁ a₂ b₁ b₂ : ℕ} {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s a₁) (SoOddQMod.spinorPow r R s a₂))
    (g : SoOddQHom (SoOddQMod.spinorPow r R s b₁) (SoOddQMod.spinorPow r R s b₂)) :
    spinorPowHomMap φ (spinorPowTensorHom f g) =
      spinorPowTensorHom (spinorPowHomMap φ f) (spinorPowHomMap φ g) := by
  ext y x; simp [spinorPowHomMap_toMatrix]

lemma soOddLiftHom_tensorHom {r a₁ a₂ b₁ b₂ : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a₁)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a₂))
    (g : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b₁)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b₂)) :
    soOddLiftHom hc (spinorPowTensorHom f g) =
      spinorPowTensorHom (soOddLiftHom hc f) (soOddLiftHom hc g) := by
  ext y x; simp [soOddLiftHom_toMatrix]

lemma soOddEvHom_tensorHom {r a₁ a₂ b₁ b₂ : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a₁)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a₂))
    (g : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b₁)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b₂)) :
    soOddEvHom hc (spinorPowTensorHom f g) =
      spinorPowTensorHom (soOddEvHom hc f) (soOddEvHom hc g) := by
  ext y x; simp [soOddEvHom_toMatrix]

lemma soOddEvHom_castIso {r a b : ℕ} {c : ℂ} (hc : c ≠ 0) (h : a = b) :
    soOddEvHom hc
      (spinorPowCastIso r (SoOddRegAt c) (soOddRegXUnit c hc) h) =
      spinorPowCastIso r ℂ (Units.mk0 c hc) h := by
  ext y x; simp only [soOddEvHom_toMatrix, Matrix.map_apply, spinorPowCastIso_toMatrix]
  split_ifs <;> simp

lemma soOddEvHom_pivotal {r n : ℕ} {c : ℂ} (hc : c ≠ 0) :
    soOddEvHom hc
      (spinorPowPivotal r (SoOddRegAt c) (soOddRegXUnit c hc) n) =
      spinorPowPivotal r ℂ (Units.mk0 c hc) n := by
  ext y x
  simp only [soOddEvHom_toMatrix, Matrix.map_apply, spinorPowPivotal_toMatrix, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hsgn : soOddEvAt c ((spinorPivotalSign r (SoOddRegAt c) ^ n : (SoOddRegAt c)ˣ) :
      SoOddRegAt c) = ((spinorPivotalSign r ℂ ^ n : ℂˣ) : ℂ) := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow]
    congr 1
    change soOddEvAt c ((-1 : SoOddRegAt c) ^ (r * (r + 1) / 2)) = (-1 : ℂ) ^ (r * (r + 1) / 2)
    rw [map_pow, map_neg, map_one]
  by_cases h : y = x
  · simp only [h, ↓reduceIte, mul_one, hsgn]
  · simp only [h, ↓reduceIte, mul_zero, map_zero]

lemma soOddEvHom_const_smul {r a b : ℕ} {c : ℂ} (hc : c ≠ 0) (z : ℂ)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    soOddEvHom hc (SoOddQHom.smul (soOddRegConst c z) f) =
      SoOddQHom.smul z (soOddEvHom hc f) := by
  rw [soOddEvHom_smul, soOddRegConst_evAt]

/-- Pivotal trace $\mathrm{tr}(K_{2\rho} f)$ on $S^{\otimes n}$. -/
def spinorPowPivotalTrace {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)) : R :=
  Matrix.trace ((SoOddQMod.spinorPow r R s n).kTwoRhoOp * f.toMatrix)

lemma spinorPowPivotalTrace_def {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)) :
    spinorPowPivotalTrace f =
      Matrix.trace ((SoOddQMod.spinorPow r R s n).kTwoRhoOp * f.toMatrix) := rfl

lemma spinorPowPivotalTrace_eq_sum {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)) :
    spinorPowPivotalTrace f =
      ∑ x : Fin n → Fin r → Bool,
        (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s n).wt x) : Rˣ) : R) * f.toMatrix x x := by
  simp only [spinorPowPivotalTrace, Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp [SoOddQMod.kTwoRhoOp_apply]
  · intro y _ hy; simp [SoOddQMod.kTwoRhoOp_apply, Ne.symm hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

@[simp]
lemma spinorPowPivotalTrace_zero {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ} :
    spinorPowPivotalTrace
      (SoOddQHom.zero (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)) = 0 := by
  simp [spinorPowPivotalTrace]

@[simp]
lemma spinorPowPivotalTrace_add {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f g : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)) :
    spinorPowPivotalTrace (f.add g) =
      spinorPowPivotalTrace f + spinorPowPivotalTrace g := by
  simp [spinorPowPivotalTrace, Matrix.mul_add, Matrix.trace_add]

@[simp]
lemma spinorPowPivotalTrace_smul {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ} (k : R)
    (f : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)) :
    spinorPowPivotalTrace (SoOddQHom.smul k f) = k * spinorPowPivotalTrace f := by
  simp [spinorPowPivotalTrace, Matrix.trace_smul]

lemma spinorPowPivotalTrace_comm {r a b : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s a))
    (g : SoOddQHom (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s b)) :
    spinorPowPivotalTrace (f.comp g) = spinorPowPivotalTrace (g.comp f) := by
  simp only [spinorPowPivotalTrace, SoOddQHom.comp_toMatrix]
  calc Matrix.trace ((SoOddQMod.spinorPow r R s a).kTwoRhoOp * (f.toMatrix * g.toMatrix))
      = Matrix.trace (((SoOddQMod.spinorPow r R s a).kTwoRhoOp * f.toMatrix) * g.toMatrix) := by
        rw [Matrix.mul_assoc]
    _ = Matrix.trace ((f.toMatrix * (SoOddQMod.spinorPow r R s b).kTwoRhoOp) * g.toMatrix) := by
        rw [← f.comm_kTwoRho]
    _ = Matrix.trace (f.toMatrix * ((SoOddQMod.spinorPow r R s b).kTwoRhoOp * g.toMatrix)) := by
        rw [Matrix.mul_assoc]
    _ = Matrix.trace (((SoOddQMod.spinorPow r R s b).kTwoRhoOp * g.toMatrix) * f.toMatrix) := by
        rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((SoOddQMod.spinorPow r R s b).kTwoRhoOp * (g.toMatrix * f.toMatrix)) := by
        rw [Matrix.mul_assoc]

lemma soOddRegLift_pivotalTrace {r n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) n)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) n)) :
    ((spinorPowPivotalTrace f : SoOddRegAt c) : RatFunc ℂ) =
      spinorPowPivotalTrace (soOddLiftHom hc f) := by
  rw [spinorPowPivotalTrace_eq_sum, spinorPowPivotalTrace_eq_sum]
  change (SoOddRegAt c).val.toRingHom _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, soOddLiftHom_toMatrix, Matrix.map_apply]
  congr 1
  have hu : Units.map (SoOddRegAt c).val.toRingHom.toMonoidHom (soOddRegXUnit c hc) =
      soOddRatFuncXUnit := by
    ext; exact soOddRegXUnit_val c hc
  have hwt : (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) n).wt x =
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n).wt x := by
    simp [SoOddQMod.spinorPow_wt]
  rw [hwt, soOdd_ringHom_unit_sq_zpow, hu]

lemma soOddEvAt_pivotalTrace {r n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) n)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) n)) :
    soOddEvAt c (spinorPowPivotalTrace f) =
      spinorPowPivotalTrace (soOddEvHom hc f) := by
  rw [spinorPowPivotalTrace_eq_sum, spinorPowPivotalTrace_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, soOddEvHom_toMatrix, Matrix.map_apply]
  congr 1
  have hu : Units.map (soOddEvAt c).toMonoidHom (soOddRegXUnit c hc) = Units.mk0 c hc :=
    soOddRegXUnit_map_evAt c hc
  have hwt : (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) n).wt x =
      (SoOddQMod.spinorPow r ℂ (Units.mk0 c hc) n).wt x := by
    simp [SoOddQMod.spinorPow_wt]
  rw [hwt]
  exact (soOdd_ringHom_unit_sq_zpow (soOddEvAt c).toRingHom (soOddRegXUnit c hc) _).trans
    (by rw [show Units.map (soOddEvAt c).toRingHom.toMonoidHom (soOddRegXUnit c hc) =
      Units.mk0 c hc from hu])

/-- Right-tensoring an endomorphism $p$ of $S^{\otimes n}$ with $\mathrm{id}_S$ inside
$S^{\otimes (n + 1)}$. -/
def spinorPowTensorRight {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (p : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)) :
    SoOddQHom (SoOddQMod.spinorPow r R s (n + 1)) (SoOddQMod.spinorPow r R s (n + 1)) :=
  spinorPowTensorHom p (SoOddQHom.id (SoOddQMod.spinorPow r R s 1))

lemma spinorPowTensorRight_def {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (p : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)) :
    spinorPowTensorRight p =
      spinorPowTensorHom p (SoOddQHom.id (SoOddQMod.spinorPow r R s 1)) := rfl

private lemma finAppendEquiv_one_symm_snoc {n : ℕ} {α : Type}
    (x : Fin n → α) (b : α) :
    (finAppendEquiv n 1 α).symm (Fin.snoc x b) = (x, fun _ : Fin 1 ↦ b) := by
  rw [finAppendEquiv_symm_apply]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · dsimp only
    have h : Fin.castAdd 1 j = j.castSucc := rfl
    rw [h, Fin.snoc_castSucc]
  · fin_cases j
    dsimp only
    have h : Fin.natAdd n (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last n := by ext; simp
    rw [h, Fin.snoc_last]

@[simp]
lemma spinorPowTensorRight_toMatrix_snoc {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (p : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n))
    (y x : Fin n → Fin r → Bool) (b c : Fin r → Bool) :
    (spinorPowTensorRight p).toMatrix (Fin.snoc y b) (Fin.snoc x c) =
      if b = c then p.toMatrix y x else 0 := by
  simp only [spinorPowTensorRight, spinorPowTensorHom_toMatrix, finAppendEquiv_one_symm_snoc,
    SoOddQHom.id_toMatrix, Matrix.one_apply]
  by_cases h : b = c
  · subst h; simp
  · have hne : (fun _ : Fin 1 ↦ b) ≠ (fun _ : Fin 1 ↦ c) :=
      fun heq ↦ h (congrFun heq 0)
    simp [h, hne]

lemma spinorPowTensorRight_mulVec_snoc {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (p : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n))
    (u : (Fin (n + 1) → Fin r → Bool) → R) (y : Fin n → Fin r → Bool) (b : Fin r → Bool) :
    ((spinorPowTensorRight p).toMatrix *ᵥ u) (Fin.snoc y b) =
      (p.toMatrix *ᵥ fun x ↦ u (Fin.snoc x b)) y := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_equiv (finSnocEquiv n (Fin r → Bool)) _
    (fun q ↦ (spinorPowTensorRight p).toMatrix (Fin.snoc y b) (Fin.snoc q.1 q.2) *
      u (Fin.snoc q.1 q.2))
    (fun z ↦ by
      have hz : Fin.snoc (finSnocEquiv n (Fin r → Bool) z).1
          (finSnocEquiv n (Fin r → Bool) z).2 = z := (finSnocEquiv n _).left_inv z
      rw [hz])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma spinorPowTensorRight_proj {r n : ℕ} {K : Type*} [Field K] {s : Kˣ}
    {V : Submodule K ((Fin n → Fin r → Bool) → K)}
    (p : SoOddQHom (SoOddQMod.spinorPow r K s n) (SoOddQMod.spinorPow r K s n))
    (hp_idem : p.comp p = p) (hp_mem : ∀ u, p.toMatrix *ᵥ u ∈ V)
    (hp_id : ∀ u ∈ V, p.toMatrix *ᵥ u = u) :
    (spinorPowTensorRight p).comp (spinorPowTensorRight p) = spinorPowTensorRight p ∧
    (∀ u, (spinorPowTensorRight p).toMatrix *ᵥ u ∈ tensorSpinorSubmod V) ∧
    (∀ u ∈ tensorSpinorSubmod V, (spinorPowTensorRight p).toMatrix *ᵥ u = u) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [spinorPowTensorRight, spinorPowTensorHom_comp, hp_idem, SoOddQHom.comp_id]
  · intro u b
    have hfun : (fun y ↦ ((spinorPowTensorRight p).toMatrix *ᵥ u) (Fin.snoc y b)) =
        p.toMatrix *ᵥ (fun x ↦ u (Fin.snoc x b)) :=
      funext fun y ↦ spinorPowTensorRight_mulVec_snoc p u y b
    rw [hfun]; exact hp_mem _
  · intro u hu
    ext z
    have hz : Fin.snoc (fun j : Fin n ↦ z j.castSucc) (z (Fin.last n)) = z :=
      (finSnocEquiv n (Fin r → Bool)).left_inv z
    rw [← hz, spinorPowTensorRight_mulVec_snoc, hp_id _ (hu _)]

/-- Partial pivotal trace over the last spinor factor $S$: sends an endomorphism of
$S^{\otimes (n + 1)}$ to an endomorphism of $S^{\otimes n}$. -/
def spinorPowPartialTraceRight {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s (n + 1)) (SoOddQMod.spinorPow r R s (n + 1))) :
    SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n) :=
  let X := SoOddQMod.spinorPow r R s n
  let S := SoOddQMod.spinorPow r R s 1
  let f' : SoOddQHom (X.tensor S) (X.tensor S) :=
    (spinorPowAddIsoInv r R s n 1).comp (f.comp (spinorPowAddIso r R s n 1))
  (SoOddQHom.tensorOneRight X).comp
    ((SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowEps r R s 1)).comp
      ((SoOddQHom.tensorAssoc X S S).comp
        ((SoOddQHom.tensorHom
          ((SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowPivotal r R s 1)).comp f')
          (SoOddQHom.id S)).comp
          ((SoOddQHom.tensorAssocInv X S S).comp
            ((SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowEta r R s 1)).comp
              (SoOddQHom.tensorOneRightInv X))))))

private lemma spinorPowPivotal_dualCoeff_one {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ)
    (b : Fin r → Bool) :
    ((spinorPivotalSign r R ^ 1 : Rˣ) : R) *
      (spinorPowDualCoeff r s 1 (fun _ : Fin 1 ↦ b) : R) *
      (((spinorPowDualCoeff r s 1 (spinorPowRevNot 1 r (fun _ : Fin 1 ↦ b)))⁻¹ : Rˣ) : R) =
      (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) (spinorWt r b) : Rˣ) : R) := by
  have hr := spinorPowDualCoeff_mul_inv_revNot r s 1 (fun _ : Fin 1 ↦ b)
  have hwt : (SoOddQMod.spinorPow r R s 1).wt (fun _ : Fin 1 ↦ b) = spinorWt r b := by
    simp [SoOddQMod.spinorPow_wt]
  rw [hwt] at hr
  have hsq : ((spinorPivotalSign r R : Rˣ) : R) * ((spinorPivotalSign r R : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← sq, spinorPivotalSign_sq, Units.val_one]
  calc ((spinorPivotalSign r R ^ 1 : Rˣ) : R) *
        (spinorPowDualCoeff r s 1 (fun _ : Fin 1 ↦ b) : R) *
        (((spinorPowDualCoeff r s 1 (spinorPowRevNot 1 r (fun _ : Fin 1 ↦ b)))⁻¹ : Rˣ) : R)
      = ((spinorPivotalSign r R : Rˣ) : R) *
          ((spinorPowDualCoeff r s 1 (fun _ : Fin 1 ↦ b) *
            (spinorPowDualCoeff r s 1 (spinorPowRevNot 1 r (fun _ : Fin 1 ↦ b)))⁻¹ : Rˣ) : R) := by
        rw [pow_one, Units.val_mul, mul_assoc]
    _ = ((spinorPivotalSign r R : Rˣ) : R) *
          (((spinorPivotalSign r R : Rˣ) : R) *
            (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) (spinorWt r b) : Rˣ) : R)) := by
        rw [hr, pow_one, Units.val_mul]; rfl
    _ = (((spinorPivotalSign r R : Rˣ) : R) * ((spinorPivotalSign r R : Rˣ) : R)) *
          (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) (spinorWt r b) : Rˣ) : R) := by ring
    _ = _ := by rw [hsq, one_mul]

lemma spinorPowPartialTraceRight_toMatrix {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s (n + 1)) (SoOddQMod.spinorPow r R s (n + 1)))
    (y x : Fin n → Fin r → Bool) :
    (spinorPowPartialTraceRight f).toMatrix y x =
      ∑ b : Fin r → Bool,
        (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) (spinorWt r b) : Rˣ) : R) *
          f.toMatrix (Fin.snoc y b) (Fin.snoc x b) := by
  let X := SoOddQMod.spinorPow r R s n
  let S := SoOddQMod.spinorPow r R s 1
  let f' : SoOddQHom (X.tensor S) (X.tensor S) :=
    (spinorPowAddIsoInv r R s n 1).comp (f.comp (spinorPowAddIso r R s n 1))
  have hf'_mat : ∀ (y₁ x₁ : Fin n → Fin r → Bool) (y₂ x₂ : Fin 1 → Fin r → Bool),
      f'.toMatrix (y₁, y₂) (x₁, x₂) =
        f.toMatrix (Fin.snoc y₁ (y₂ 0)) (Fin.snoc x₁ (x₂ 0)) := fun y₁ x₁ y₂ x₂ ↦ by
    have h1 : finAppendEquiv n 1 (Fin r → Bool) (y₁, y₂) = Fin.snoc y₁ (y₂ 0) := by
      have : y₂ = fun _ : Fin 1 ↦ y₂ 0 := funext fun j ↦ by fin_cases j; rfl
      rw [this, ← finAppendEquiv_one_symm_snoc, Equiv.apply_symm_apply]
    have h2 : finAppendEquiv n 1 (Fin r → Bool) (x₁, x₂) = Fin.snoc x₁ (x₂ 0) := by
      have : x₂ = fun _ : Fin 1 ↦ x₂ 0 := funext fun j ↦ by fin_cases j; rfl
      rw [this, ← finAppendEquiv_one_symm_snoc, Equiv.apply_symm_apply]
    simp only [f', SoOddQHom.comp_toMatrix, Matrix.mul_apply, spinorPowAddIsoInv_toMatrix,
      spinorPowAddIso_toMatrix]
    rw [Finset.sum_eq_single (Fin.snoc y₁ (y₂ 0))]
    · rw [Finset.sum_eq_single (Fin.snoc x₁ (x₂ 0))]
      · have hy' : (y₁, y₂) = (finAppendEquiv n 1 (Fin r → Bool)).symm (Fin.snoc y₁ (y₂ 0)) := by
          rw [← h1, Equiv.symm_apply_apply]
        simp only [hy', h2, ↓reduceIte, one_mul, mul_one]
      · intro z _ hz; simp only [h2, hz, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz
      have hne : (y₁, y₂) ≠ (finAppendEquiv n 1 (Fin r → Bool)).symm z := fun heq ↦ hz (by
        have := congrArg (finAppendEquiv n 1 (Fin r → Bool)) heq
        rw [h1, Equiv.apply_symm_apply] at this
        exact this.symm)
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  unfold spinorPowPartialTraceRight
  dsimp only
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
    spinorPowPivotal_toMatrix]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single PUnit.unit]
    · simp only [SoOddQHom.tensorOneRight_toMatrix, ↓reduceIte, one_mul]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul]
        rw [Fintype.sum_prod_type]
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin r → Bool)) _ _ fun u ↦ ?_
        have hu_def : u = fun _ : Fin 1 ↦ u 0 := funext fun j ↦ by fin_cases j; rfl
        have heq_b : Equiv.funUnique (Fin 1) (Fin r → Bool) u = u 0 := rfl
        rw [heq_b]
        let b : Fin r → Bool := u 0
        rw [Finset.sum_eq_single (spinorPowRevNot 1 r u)]
        · simp only [spinorPowEps_toMatrix, ↓reduceIte]
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (y, u)]
          · rw [Finset.sum_eq_single (spinorPowRevNot 1 r u)]
            · simp only [SoOddQHom.tensorAssoc_toMatrix, ↓reduceIte, one_mul]
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single (x, u)]
              · rw [Finset.sum_eq_single (spinorPowRevNot 1 r u)]
                · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one]
                  have hmid :
                      ((((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
                          (((spinorPivotalSign r R ^ 1 : Rˣ) : R) •
                          (1 : Matrix (Fin 1 → Fin r → Bool) (Fin 1 → Fin r → Bool) R))) *
                        f'.toMatrix) (y, u) (x, u)) =
                      ((spinorPivotalSign r R ^ 1 : Rˣ) : R) *
                        f.toMatrix (Fin.snoc y b) (Fin.snoc x b) := by
                    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
                    · rw [Finset.sum_eq_single u]
                      · simp [Matrix.kroneckerMap_apply, hf'_mat, b]
                      · intro v _ hv; simp [Matrix.kroneckerMap_apply, Ne.symm hv]
                      · intro h; exact (h (Finset.mem_univ _)).elim
                    · intro z _ hz
                      exact Finset.sum_eq_zero fun _ _ ↦ by
                        simp [Matrix.kroneckerMap_apply, Ne.symm hz]
                    · intro h; exact (h (Finset.mem_univ _)).elim
                  have hright :
                      ((SoOddQHom.tensorAssocInv X S S).toMatrix *
                        (((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
                          (spinorPowEta r R s 1).toMatrix) *
                          (SoOddQHom.tensorOneRightInv X).toMatrix))
                        ((x, u), spinorPowRevNot 1 r u) x =
                      (((spinorPowDualCoeff r s 1 (spinorPowRevNot 1 r u))⁻¹ : Rˣ) : R) := by
                    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
                    · rw [Finset.sum_eq_single (u, spinorPowRevNot 1 r u)]
                      · simp only [SoOddQHom.tensorAssocInv_toMatrix, ↓reduceIte, one_mul]
                        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
                        · rw [Finset.sum_eq_single PUnit.unit]
                          · simp [Matrix.kroneckerMap_apply, spinorPowEta_toMatrix,
                              SoOddQHom.tensorOneRightInv_toMatrix,
                              show spinorPowRevNot 1 r (spinorPowRevNot 1 r u) = u from
                                (spinorPowRevNot 1 r).left_inv u]
                          · intro p _ hp; exact (hp (Subsingleton.elim _ _)).elim
                          · intro h; exact (h (Finset.mem_univ _)).elim
                        · intro z _ hz
                          exact Finset.sum_eq_zero fun _ _ ↦ by
                            simp [SoOddQHom.tensorOneRightInv_toMatrix, Ne.symm hz]
                        · intro h; exact (h (Finset.mem_univ _)).elim
                      · intro p _ hp
                        have hne : ((x, u), spinorPowRevNot 1 r u) ≠ ((x, p.1), p.2) :=
                          fun h ↦ hp (by
                            injection h with h1 h2
                            injection h1 with _ h12
                            exact Prod.ext h12.symm h2.symm)
                        simp [SoOddQHom.tensorAssocInv_toMatrix, hne]
                      · intro h; exact (h (Finset.mem_univ _)).elim
                    · intro z _ hz
                      exact Finset.sum_eq_zero fun p _ ↦ by
                        have hne : ((x, u), spinorPowRevNot 1 r u) ≠ ((z, p.1), p.2) :=
                          fun h ↦ hz (by
                            injection h with h1 _
                            injection h1 with h11 _
                            exact h11.symm)
                        simp [SoOddQHom.tensorAssocInv_toMatrix, hne]
                    · intro h; exact (h (Finset.mem_univ _)).elim
                  rw [show ((Matrix.kroneckerMap (fun x1 x2 ↦ x1 * x2)
                        (1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R)
                        (((spinorPivotalSign r R ^ 1 : Rˣ) : R) •
                          (1 : Matrix (Fin 1 → Fin r → Bool) (Fin 1 → Fin r → Bool) R))) *
                        ((spinorPowAddIsoInv r R s n 1).toMatrix *
                          (f.toMatrix * (spinorPowAddIso r R s n 1).toMatrix))) (y, u) (x, u) =
                      ((spinorPivotalSign r R ^ 1 : Rˣ) : R) *
                        f.toMatrix (Fin.snoc y b) (Fin.snoc x b) from hmid]
                  rw [show ((SoOddQHom.tensorAssocInv (SoOddQMod.spinorPow r R s n)
                        (SoOddQMod.spinorPow r R s 1) (SoOddQMod.spinorPow r R s 1)).toMatrix *
                        (Matrix.kroneckerMap (fun x1 x2 ↦ x1 * x2)
                          (1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R)
                          (spinorPowEta r R s 1).toMatrix *
                          (SoOddQHom.tensorOneRightInv (SoOddQMod.spinorPow r R s n)).toMatrix))
                        ((x, u), spinorPowRevNot 1 r u) x =
                      (((spinorPowDualCoeff r s 1 (spinorPowRevNot 1 r u))⁻¹ : Rˣ) : R)
                      from hright]
                  calc (spinorPowDualCoeff r s 1 u : R) *
                        (((spinorPivotalSign r R ^ 1 : Rˣ) : R) *
                            f.toMatrix (Fin.snoc y b) (Fin.snoc x b) *
                          (((spinorPowDualCoeff r s 1 (spinorPowRevNot 1 r u))⁻¹ : Rˣ) : R))
                      = (((spinorPivotalSign r R ^ 1 : Rˣ) : R) *
                          (spinorPowDualCoeff r s 1 u : R) *
                          (((spinorPowDualCoeff r s 1 (spinorPowRevNot 1 r u))⁻¹ : Rˣ) : R)) *
                        f.toMatrix (Fin.snoc y b) (Fin.snoc x b) := by ring
                    _ = _ := by
                        rw [hu_def, spinorPowPivotal_dualCoeff_one]
                · intro v _ hv
                  simp [Matrix.kroneckerMap_apply, Ne.symm hv]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro p _ hp
                refine Finset.sum_eq_zero fun v _ ↦ ?_
                by_cases hv : spinorPowRevNot 1 r u = v
                · subst hv
                  have hzero :
                      ((SoOddQHom.tensorAssocInv X S S).toMatrix *
                        (((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
                          (spinorPowEta r R s 1).toMatrix) *
                          (SoOddQHom.tensorOneRightInv X).toMatrix))
                        (p, spinorPowRevNot 1 r u) x = 0 := by
                    rw [Matrix.mul_apply, Fintype.sum_prod_type]
                    refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
                    by_cases h1 : (p, spinorPowRevNot 1 r u) = ((z, q.1), q.2)
                    · have hp1 : p.1 = z := by
                        injection h1 with h11 _; exact congrArg _root_.Prod.fst h11
                      have hp2 : p.2 = q.1 := by
                        injection h1 with h11 _; exact congrArg _root_.Prod.snd h11
                      have hq2 : spinorPowRevNot 1 r u = q.2 := by injection h1
                      have h2 :
                          ((((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
                              (spinorPowEta r R s 1).toMatrix) *
                            (SoOddQHom.tensorOneRightInv X).toMatrix) (z, q) x) = 0 := by
                        rw [Matrix.mul_apply, Fintype.sum_prod_type]
                        refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
                        by_cases hw : w = x
                        · subst hw
                          by_cases hz : z = w
                          · subst hz
                            have hne_q : q.1 ≠ spinorPowRevNot 1 r q.2 := fun hq ↦ hp (by
                              ext1
                              · exact hp1
                              · rw [hp2, hq, ← hq2]
                                exact (spinorPowRevNot 1 r).left_inv u)
                            simp [Matrix.kroneckerMap_apply, spinorPowEta_toMatrix, hne_q]
                          · simp [Matrix.kroneckerMap_apply, hz]
                        · simp [SoOddQHom.tensorOneRightInv_toMatrix, hw]
                      rw [h2, mul_zero]
                    · simp [SoOddQHom.tensorAssocInv_toMatrix, h1]
                  rw [hzero, mul_zero]
                · simp [Matrix.kroneckerMap_apply, hv]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro v _ hv
              simp [SoOddQHom.tensorAssoc_toMatrix, Ne.symm hv]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro p _ hp
            exact Finset.sum_eq_zero fun v _ ↦ by
              have hne : (y, (u, spinorPowRevNot 1 r u)) ≠ (p.1, (p.2, v)) := fun h ↦ hp (by
                injection h with h1 h2; injection h2 with h21 _
                exact Prod.ext h1.symm h21.symm)
              simp [SoOddQHom.tensorAssoc_toMatrix, hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro v _ hv; simp [spinorPowEps_toMatrix, hv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro z _ hz
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, Ne.symm hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro p _ hp; exact (hp (Subsingleton.elim _ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [SoOddQHom.tensorOneRight_toMatrix, Ne.symm hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma spinorPowPivotalTrace_tensorRight_comp {r n : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (A : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n))
    (f : SoOddQHom (SoOddQMod.spinorPow r R s (n + 1)) (SoOddQMod.spinorPow r R s (n + 1))) :
    spinorPowPivotalTrace ((spinorPowTensorRight A).comp f) =
      spinorPowPivotalTrace (A.comp (spinorPowPartialTraceRight f)) := by
  rw [spinorPowPivotalTrace_eq_sum, spinorPowPivotalTrace_eq_sum]
  rw [Fintype.sum_equiv (finSnocEquiv n (Fin r → Bool)) _
    (fun q ↦ (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
        ((SoOddQMod.spinorPow r R s (n + 1)).wt (Fin.snoc q.1 q.2)) : Rˣ) : R) *
      ((spinorPowTensorRight A).comp f).toMatrix (Fin.snoc q.1 q.2) (Fin.snoc q.1 q.2))
    (fun z ↦ by
      have hz : Fin.snoc (finSnocEquiv n (Fin r → Bool) z).1
          (finSnocEquiv n (Fin r → Bool) z).2 = z := (finSnocEquiv n _).left_inv z
      rw [hz])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [SoOddQHom.comp_toMatrix, Matrix.mul_apply, spinorPowPartialTraceRight_toMatrix,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hwt : (SoOddQMod.spinorPow r R s (n + 1)).wt (Fin.snoc y b) =
      (SoOddQMod.spinorPow r R s n).wt y + spinorWt r b := by
    simp [SoOddQMod.spinorPow_wt, Fin.sum_univ_castSucc]
  rw [hwt, soOddWeightDot_add_right, zpow_add, Units.val_mul]
  rw [Fintype.sum_equiv (finSnocEquiv n (Fin r → Bool)) _
    (fun q ↦ (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s n).wt y) : Rˣ) : R) *
        (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) (spinorWt r b) : Rˣ) : R) *
      ((spinorPowTensorRight A).toMatrix (Fin.snoc y b) (Fin.snoc q.1 q.2) *
        f.toMatrix (Fin.snoc q.1 q.2) (Fin.snoc y b)))
    (fun z ↦ by
      have hz : Fin.snoc (finSnocEquiv n (Fin r → Bool) z).1
          (finSnocEquiv n (Fin r → Bool) z).2 = z := (finSnocEquiv n _).left_inv z
      rw [hz])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp only [spinorPowTensorRight_toMatrix_snoc, ↓reduceIte]; ring
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma soOddEvHom_partialTraceRight {r n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) (n + 1))
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) (n + 1))) :
    soOddEvHom hc (spinorPowPartialTraceRight f) =
      spinorPowPartialTraceRight (soOddEvHom hc f) := by
  ext y x
  rw [soOddEvHom_toMatrix, Matrix.map_apply, spinorPowPartialTraceRight_toMatrix,
    spinorPowPartialTraceRight_toMatrix, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, soOddEvHom_toMatrix, Matrix.map_apply]
  congr 1
  have hu : Units.map (soOddEvAt c).toMonoidHom (soOddRegXUnit c hc) = Units.mk0 c hc :=
    soOddRegXUnit_map_evAt c hc
  exact (soOdd_ringHom_unit_sq_zpow (soOddEvAt c).toRingHom (soOddRegXUnit c hc) _).trans
    (by rw [show Units.map (soOddEvAt c).toRingHom.toMonoidHom (soOddRegXUnit c hc) =
      Units.mk0 c hc from hu])

/-- Root-of-unity evaluation of regular morphisms typed directly over `soOddRootUnit r k`. -/
noncomputable def soOddEvRoot {r k a b : ℕ}
    (f : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b)) :
    SoOddQHom (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a)
      (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) b) :=
  soOddEvHom (soOddRootVal_ne_zero r k) f

@[simp]
lemma soOddEvRoot_toMatrix {r k a b : ℕ}
    (f : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b)) :
    (soOddEvRoot f).toMatrix = f.toMatrix.map (soOddEvAt (soOddRootVal r k)) :=
  soOddEvHom_toMatrix (soOddRootVal_ne_zero r k) f

@[simp]
lemma soOddEvRoot_id {r k a : ℕ} :
    soOddEvRoot
      (SoOddQHom.id (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)) =
      SoOddQHom.id (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a) :=
  soOddEvHom_id (soOddRootVal_ne_zero r k)

@[simp]
lemma soOddEvRoot_zero {r k a b : ℕ} :
    soOddEvRoot
      (SoOddQHom.zero
        (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
          (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)
        (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
          (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b)) =
      SoOddQHom.zero (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a)
        (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) b) :=
  soOddEvHom_zero (soOddRootVal_ne_zero r k)

@[simp]
lemma soOddEvRoot_add {r k a b : ℕ}
    (f g : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b)) :
    soOddEvRoot (f.add g) = (soOddEvRoot f).add (soOddEvRoot g) :=
  soOddEvHom_add (soOddRootVal_ne_zero r k) f g

@[simp]
lemma soOddEvRoot_neg {r k a b : ℕ}
    (f : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b)) :
    soOddEvRoot f.neg = (soOddEvRoot f).neg :=
  soOddEvHom_neg (soOddRootVal_ne_zero r k) f

@[simp]
lemma soOddEvRoot_smul {r k a b : ℕ} (α : SoOddRegAt (soOddRootVal r k))
    (f : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b)) :
    soOddEvRoot (SoOddQHom.smul α f) =
      SoOddQHom.smul (soOddEvAt (soOddRootVal r k) α) (soOddEvRoot f) :=
  soOddEvHom_smul (soOddRootVal_ne_zero r k) α f

@[simp]
lemma soOddEvRoot_comp {r k a b d : ℕ}
    (g : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) d))
    (f : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b)) :
    soOddEvRoot (g.comp f) = (soOddEvRoot g).comp (soOddEvRoot f) :=
  soOddEvHom_comp (soOddRootVal_ne_zero r k) g f

@[simp]
lemma soOddEvRoot_tensorHom {r k a₁ a₂ b₁ b₂ : ℕ}
    (f : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a₁)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a₂))
    (g : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b₁)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b₂)) :
    soOddEvRoot (spinorPowTensorHom f g) =
      spinorPowTensorHom (soOddEvRoot f) (soOddEvRoot g) :=
  soOddEvHom_tensorHom (soOddRootVal_ne_zero r k) f g

@[simp]
lemma soOddEvRoot_castIso {r k a b : ℕ} (h : a = b) :
    soOddEvRoot
      (spinorPowCastIso r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) h) =
      spinorPowCastIso r ℂ (soOddRootUnit r k) h :=
  soOddEvHom_castIso (soOddRootVal_ne_zero r k) h

@[simp]
lemma soOddEvRoot_pivotal {r k n : ℕ} :
    soOddEvRoot
      (spinorPowPivotal r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n) =
      spinorPowPivotal r ℂ (soOddRootUnit r k) n :=
  soOddEvHom_pivotal (soOddRootVal_ne_zero r k)

@[simp]
lemma soOddEvRoot_twist {r k a : ℕ} :
    soOddEvRoot
      (spinorPowTwist r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a) =
      spinorPowTwist r ℂ (soOddRootUnit r k) a :=
  soOddEvHom_twist (soOddRootVal_ne_zero r k)

@[simp]
lemma soOddEvRoot_openHopf {r k a b : ℕ}
    (p : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)) :
    soOddEvRoot (spinorPowOpenHopf p b) = spinorPowOpenHopf (soOddEvRoot p) b :=
  soOddEvHom_openHopf (soOddRootVal_ne_zero r k) p

@[simp]
lemma soOddEvRoot_partialTraceRight {r k n : ℕ}
    (f : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) (n + 1))
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) (n + 1))) :
    soOddEvRoot (spinorPowPartialTraceRight f) =
      spinorPowPartialTraceRight (soOddEvRoot f) :=
  soOddEvHom_partialTraceRight (soOddRootVal_ne_zero r k) f

lemma soOddEvAt_pivotalTrace_root {r k n : ℕ}
    (f : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)) :
    soOddEvAt (soOddRootVal r k) (spinorPowPivotalTrace f) =
      spinorPowPivotalTrace (soOddEvRoot f) :=
  soOddEvAt_pivotalTrace (soOddRootVal_ne_zero r k) f

lemma soOddCharEvalUnit_reg_ev_root {r k : ℕ} (μ : Fin r → ℤ)
    (χ : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    soOddEvAt (soOddRootVal r k)
        (soOddCharEvalUnit (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) μ χ) =
      soOddCharEvalUnit (soOddRootUnit r k) μ χ :=
  soOddCharEvalUnit_reg_ev (soOddRootVal_ne_zero r k) μ χ

end TensorCombinators

/-! ### 2. Pole-Free Pieri Step and Canonical Alcove Projectors -/

section AlcoveProjectors

/-- A pole-free regular projector on $S^{\otimes n}$ over `SoOddRegAt (soOddRootVal r k)` whose
generic lift cuts out an irreducible submodule of highest weight $w$. -/
structure SoOddRegIrred (r k n : ℕ) (w : Fin r → ℤ) where
  /-- Generic irreducible $U_q(\mathfrak{so}_{2r+1})$-submodule over `RatFunc ℂ`. -/
  submod : Submodule (RatFunc ℂ) ((Fin n → Fin r → Bool) → RatFunc ℂ)
  /-- Generic orthogonal intertwiner projector onto `submod`. -/
  proj : SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n)
    (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n)
  /-- Pole-free intertwiner projector over `SoOddRegAt (soOddRootVal r k)` lifting to `proj`. -/
  projReg : SoOddQHom
    (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)
    (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)
  lift_eq : soOddLiftHom (soOddRootVal_ne_zero r k) projReg = proj
  irred : IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) submod
  hw : ∃ u ∈ submod, u ≠ 0 ∧
    IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) w u
  idem : proj.comp proj = proj
  mem : ∀ u, proj.toMatrix *ᵥ u ∈ submod
  id_on : ∀ u ∈ submod, proj.toMatrix *ᵥ u = u

/-- Specialized complex idempotent projector at $s_0 = \mathrm{soOddRootUnit}(r, k)$. -/
noncomputable def SoOddRegIrred.projC {r k n : ℕ} {w : Fin r → ℤ} (X : SoOddRegIrred r k n w) :
    SoOddQHom (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) n)
      (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) n) :=
  soOddEvRoot X.projReg

lemma SoOddRegIrred.projC_def {r k n : ℕ} {w : Fin r → ℤ} (X : SoOddRegIrred r k n w) :
    X.projC = soOddEvRoot X.projReg := rfl

@[simp]
lemma SoOddRegIrred.projReg_idem {r k n : ℕ} {w : Fin r → ℤ} (X : SoOddRegIrred r k n w) :
    X.projReg.comp X.projReg = X.projReg := by
  apply soOddLiftHom_injective (soOddRootVal_ne_zero r k)
  rw [soOddLiftHom_comp, X.lift_eq, X.idem]

@[simp]
lemma SoOddRegIrred.projC_idem {r k n : ℕ} {w : Fin r → ℤ} (X : SoOddRegIrred r k n w) :
    X.projC.comp X.projC = X.projC := by
  rw [SoOddRegIrred.projC_def, ← soOddEvRoot_comp, X.projReg_idem]

lemma SoOddRegIrred.weyl_char {r k n : ℕ} (hr : 1 ≤ r) {w : Fin r → ℤ}
    (X : SoOddRegIrred r k n w) :
    IsSoOddDom r w ∧
      soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) X.submod *
        soOddWeylDen r = soOddWeylNum r (w + soOddTwoRho r) := by
  obtain ⟨u, huW, hu0, hu_hw⟩ := X.hw
  exact generic_irred_weyl_char hr X.submod X.irred w u huW hu0 hu_hw

lemma SoOddRegIrred.finrank_pos {r k n : ℕ} {w : Fin r → ℤ} (X : SoOddRegIrred r k n w) :
    0 < Module.finrank (RatFunc ℂ) X.submod := by
  obtain ⟨u, huW, hu0, _⟩ := X.hw
  exact Module.finrank_pos_iff.mpr ⟨⟨u, huW⟩, 0, fun h ↦ hu0 (congrArg Subtype.val h)⟩

lemma SoOddRegIrred.trace_proj_eq_finrank {r k n : ℕ} {w : Fin r → ℤ}
    (X : SoOddRegIrred r k n w) :
    Matrix.trace X.proj.toMatrix = (Module.finrank (RatFunc ℂ) X.submod : RatFunc ℂ) := by
  have h1 := soOddProj_weighted_trace X.proj X.idem X.mem X.id_on (0 : Fin r → ℤ)
  have hL : ∑ u : Fin n → Fin r → Bool,
      (((soOddRatFuncXUnit ^ 2) ^ soOddWeightDot r 0
        ((SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n).wt u) :
        (RatFunc ℂ)ˣ) : RatFunc ℂ) * X.proj.toMatrix u u =
      Matrix.trace X.proj.toMatrix := by
    simp [Matrix.trace, Matrix.diag, soOddWeightDot_zero_left]
  rw [hL] at h1
  rw [h1]
  have hzero_eval : ∀ χ : AddMonoidAlgebra ℤ (Fin r → ℤ),
      soOddCharEvalUnit soOddRatFuncXUnit 0 χ =
        algebraMap ℂ (RatFunc ℂ) (soOddCharEval r 0 χ) := fun χ ↦ by
    induction χ using AddMonoidAlgebra.induction_on with
    | of ν =>
      rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
      simp only [soOddCharEvalUnit_single, Int.cast_one, one_mul]
      have hdot : soOddWeightDot r 0 ν = 0 := by simp [soOddWeightDot_apply]
      have hR : soOddCharEval r 0 (AddMonoidAlgebra.single ν (1 : ℤ)) = 1 := by
        change AddMonoidAlgebra.lift ℤ ℂ (Fin r → ℤ) _
          (AddMonoidAlgebra.single ν (1 : ℤ)) = 1
        simp
      simp [hdot, hR]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | smul k f hf =>
      have hsm : k • f = ((k : ℤ) : AddMonoidAlgebra ℤ (Fin r → ℤ)) * f := by
        simp [zsmul_eq_mul]
      rw [hsm, map_mul, map_mul, map_mul, map_intCast, map_intCast, map_intCast, hf]
  rw [hzero_eval, soOddCharEval_zero_submodChar X.irred.1, map_natCast]

private lemma soOddSubmodChar_spinorOne_top (r : ℕ) :
    soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 1) ⊤ =
      soOddSpinorChar r := by
  have h := soOddSubmodChar_tensorSpinorSubmod (s := soOddRatFuncXUnit)
    (⊤ : Submodule (RatFunc ℂ) ((Fin 0 → Fin r → Bool) → RatFunc ℂ))
  have htop : tensorSpinorSubmod
      (⊤ : Submodule (RatFunc ℂ) ((Fin 0 → Fin r → Bool) → RatFunc ℂ)) = ⊤ :=
    eq_top_iff.mpr fun _ _ _ ↦ trivial
  have h0 : soOddSubmodChar
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 0) ⊤ = 1 := by
    ext w
    rw [coeff_soOddSubmodChar, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hw : w = 0
    · subst hw
      have hws : soOddWeightSubspace
          (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 0) ⊤ 0 = ⊤ := by
        rw [eq_top_iff]; intro v _
        refine ⟨trivial, fun x hx ↦ (hx ?_).elim⟩
        simp [SoOddQMod.spinorPow_wt]
      rw [hws, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_unique]; simp
    · have hws : soOddWeightSubspace
          (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 0) ⊤ w = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro v hv; ext x
        exact hv.2 x (by simp [SoOddQMod.spinorPow_wt, Ne.symm hw])
      rw [hws, finrank_bot]; simp [Ne.symm hw]
  rw [htop, h0, one_mul] at h
  exact h

/-- **Pole-Free Pieri Step**: tensoring any pole-free alcoved projector `X` of weight
$w \in \mathcal{A}$ with the spinor module $S$ decomposes into pairwise-orthogonal pole-free
projectors `Y b` on $S^{\otimes (n+1)}$ for every dominant summand
$w + \mathrm{wt}(b) \in \overline{\mathcal{A}}$. -/
theorem exists_soOddPieriProj_reg {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (w : soOddAlcove r k) (X : SoOddRegIrred r k n w.1) :
    ∃ Y : ∀ b : {b : Fin r → Bool // IsSoOddDom r (w.1 + spinorWt r b)},
        SoOddRegIrred r k (n + 1) (w.1 + spinorWt r b.1),
      (∀ b₁ b₂, b₁ ≠ b₂ → (Y b₁).projReg.comp (Y b₂).projReg = SoOddQHom.zero _ _) ∧
      ∑ b : {b : Fin r → Bool // IsSoOddDom r (w.1 + spinorWt r b)},
        (Y b).projReg.toMatrix = (spinorPowTensorRight X.projReg).toMatrix := by
  classical
  let c := soOddRootVal r k
  have hc : c ≠ 0 := soOddRootVal_ne_zero r k
  let sReg := soOddRegXUnit c hc
  let sK := soOddRatFuncXUnit
  let M_reg := SoOddQMod.spinorPow r (SoOddRegAt c) sReg (n + 1)
  let M_K := SoOddQMod.spinorPow r (RatFunc ℂ) sK (n + 1)
  obtain ⟨u, huW, hu0, hu_hw⟩ := X.hw
  obtain ⟨W, P, hW_irr, hW_hw, hW_sup, hP_idem, hP_mem, hP_id, hP_orth, hP_sum⟩ :=
    generic_spinor_pieri (by omega) X.submod X.irred w.1 u huW hu0 hu_hw
  let E_reg : SoOddQHom M_reg M_reg := spinorPowTensorRight X.projReg
  let E : SoOddQHom M_K M_K := spinorPowTensorRight X.proj
  have hE_lift : soOddLiftHom hc E_reg = E := by
    dsimp only [E_reg, E, spinorPowTensorRight]
    rw [soOddLiftHom_tensorHom, X.lift_eq]
    congr 1
    exact soOddLiftHom_id hc
  obtain ⟨hE_idem, hE_mem, hE_id⟩ := spinorPowTensorRight_proj X.proj X.idem X.mem X.id_on
  let ι := {b : Fin r → Bool // IsSoOddDom r (w.1 + spinorWt r b)}
  let Q : ι → SoOddQHom M_K M_K := fun b ↦ (P b).comp E
  have hQ_mem : ∀ b z, (Q b).toMatrix *ᵥ z ∈ W b := fun b z ↦ by
    simp only [Q, SoOddQHom.comp_toMatrix, ← Matrix.mulVec_mulVec]; exact hP_mem b _
  have hQ_id : ∀ b, ∀ z ∈ W b, (Q b).toMatrix *ᵥ z = z := fun b z hz ↦ by
    have hz_sup : z ∈ tensorSpinorSubmod X.submod := by
      rw [← hW_sup]; exact Submodule.mem_iSup_of_mem b hz
    change ((P b).comp (spinorPowTensorRight X.proj)).toMatrix *ᵥ z = z
    rw [SoOddQHom.comp_toMatrix, ← Matrix.mulVec_mulVec, hE_id z hz_sup, hP_id b z hz]
  have hQ_idem : ∀ b, (Q b).comp (Q b) = Q b := fun b ↦ by
    ext y x
    have h1 := congrFun (hQ_id b ((Q b).toMatrix *ᵥ Pi.single x 1) (hQ_mem b _)) y
    rw [Matrix.mulVec_mulVec] at h1
    simpa [SoOddQHom.comp_toMatrix, Matrix.mulVec_single] using h1
  have hQ_orth : ∀ b₁ b₂, b₁ ≠ b₂ →
      (Q b₁).comp (Q b₂) = SoOddQHom.zero M_K M_K := fun b₁ b₂ hne ↦ by
    ext y x
    have hmem : (Q b₂).toMatrix *ᵥ Pi.single x 1 ∈ tensorSpinorSubmod X.submod := by
      rw [← hW_sup]; exact Submodule.mem_iSup_of_mem b₂ (hQ_mem b₂ _)
    have h1 : (Q b₁).toMatrix *ᵥ ((Q b₂).toMatrix *ᵥ Pi.single x 1) = 0 := by
      change ((P b₁).comp (spinorPowTensorRight X.proj)).toMatrix *ᵥ
        ((Q b₂).toMatrix *ᵥ Pi.single x 1) = 0
      rw [SoOddQHom.comp_toMatrix, ← Matrix.mulVec_mulVec, hE_id _ hmem]
      change (P b₁).toMatrix *ᵥ (((P b₂).comp E).toMatrix *ᵥ Pi.single x 1) = 0
      rw [SoOddQHom.comp_toMatrix, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← SoOddQHom.comp_toMatrix, hP_orth b₁ b₂ hne]
      simp
    have h2 := congrFun h1 y
    rw [Matrix.mulVec_mulVec] at h2
    simpa [SoOddQHom.comp_toMatrix, Matrix.mulVec_single] using h2
  have hQ_sum : (soOddLiftHom hc E_reg).toMatrix = ∑ b : ι, (Q b).toMatrix := by
    rw [hE_lift]
    ext y x
    have h1 := congrFun (hP_sum (E.toMatrix *ᵥ Pi.single x 1) (hE_mem _)) y
    have hsum_mv : (∑ b : ι, (P b).toMatrix) *ᵥ (E.toMatrix *ᵥ Pi.single x 1) =
        (∑ b : ι, (Q b).toMatrix) *ᵥ Pi.single x 1 := by
      rw [Matrix.mulVec_mulVec, Finset.sum_mul]; rfl
    rw [hsum_mv] at h1
    simpa [Matrix.mulVec_single] using h1.symm
  -- Pole-free exterior projectors for multi-operator separation
  obtain ⟨Wext, Pext, Pext_reg, hPext_lift, _, _, hWext_char, hPext_idem, hPext_mem,
    hPext_id, _, _⟩ := exists_soOddExtProj_reg hr hk
  let M_1_reg := SoOddQMod.spinorPow r (SoOddRegAt c) sReg 1
  let Z : Option (Fin (r + 1)) → SoOddQHom M_reg M_reg := fun o ↦
    match o with
    | none => spinorPowOpenHopf (SoOddQHom.id M_1_reg) (n + 1)
    | some j => spinorPowOpenHopf (Pext_reg j) (n + 1)
  let ev : Option (Fin (r + 1)) → ι → SoOddRegAt c := fun o b ↦
    match o with
    | none => soOddCharEvalUnit sReg ((w.1 + spinorWt r b.1) + soOddTwoRho r) (soOddSpinorChar r)
    | some j => soOddCharEvalUnit sReg ((w.1 + spinorWt r b.1) + soOddTwoRho r)
        (soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) sK 2) (Wext j))
  have hex_reg : ∀ b₀ : ι, ∃ Q_reg : SoOddQHom M_reg M_reg, soOddLiftHom hc Q_reg = Q b₀ := by
    intro b₀
    refine soOddMultiLagrange_reg hc b₀ E_reg Q hQ_sum Z ev ?_ ?_
    · intro o b
      obtain ⟨ub, hubW, hub0, hub_hw⟩ := hW_hw b
      cases o with
      | none =>
        dsimp only [Z, ev]
        rw [soOddLiftHom_openHopf, soOddLiftHom_id, soOddCharEvalUnit_reg_lift,
          ← soOddSubmodChar_spinorOne_top r]
        exact generic_irred_openHopf_proj (hW_irr b) hubW hub0 hub_hw (Q b) (hQ_mem b)
          (SoOddQHom.id _) (by ext y x; simp) (fun _ ↦ trivial) (fun z _ ↦ by simp)
      | some j =>
        dsimp only [Z, ev]
        rw [soOddLiftHom_openHopf, hPext_lift j, soOddCharEvalUnit_reg_lift]
        exact generic_irred_openHopf_proj (hW_irr b) hubW hub0 hub_hw (Q b) (hQ_mem b)
          (Pext j) (hPext_idem j) (hPext_mem j) (hPext_id j)
    · intro b hb
      by_contra hnot
      push Not at hnot
      have hext : ∀ j : Fin (r + 1),
          soOddCharEvalUnit (soOddRootUnit r k) ((w.1 + spinorWt r b₀.1) + soOddTwoRho r)
            (soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) sK 2) (Wext j)) =
          soOddCharEvalUnit (soOddRootUnit r k) ((w.1 + spinorWt r b.1) + soOddTwoRho r)
            (soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) sK 2) (Wext j)) := fun j ↦ by
        have h := hnot (some j)
        dsimp only [ev] at h
        rwa [soOddCharEvalUnit_reg_ev_root, soOddCharEvalUnit_reg_ev_root] at h
      have hspin :
          soOddCharEvalUnit (soOddRootUnit r k) ((w.1 + spinorWt r b₀.1) + soOddTwoRho r)
            (soOddSpinorChar r) =
          soOddCharEvalUnit (soOddRootUnit r k) ((w.1 + spinorWt r b.1) + soOddTwoRho r)
            (soOddSpinorChar r) := by
        have h := hnot none
        dsimp only [ev] at h
        rwa [soOddCharEvalUnit_reg_ev_root, soOddCharEvalUnit_reg_ev_root] at h
      have hbar0 := (isSoOddBarAlcove_of_alcove_add_spinorWt hr w b₀.1 b₀.2).1
      have hbar := (isSoOddBarAlcove_of_alcove_add_spinorWt hr w b.1 b.2).1
      have hwt_eq := soOddBarAlcove_separated hr hk hWext_char hbar0 hbar hext hspin
      have hspin_eq : spinorWt r b₀.1 = spinorWt r b.1 := add_left_cancel hwt_eq
      apply hb
      apply Subtype.ext
      funext a
      have ha := congrFun hspin_eq a
      simp only [spinorWt_apply] at ha
      cases hb0 : b₀.1 a <;> cases hb1 : b.1 a <;> simp [hb0, hb1] at ha ⊢
  let Y : ∀ b : ι, SoOddRegIrred r k (n + 1) (w.1 + spinorWt r b.1) := fun b ↦
    { submod := W b
      proj := Q b
      projReg := (hex_reg b).choose
      lift_eq := (hex_reg b).choose_spec
      irred := hW_irr b
      hw := hW_hw b
      idem := hQ_idem b
      mem := hQ_mem b
      id_on := hQ_id b }
  refine ⟨Y, fun b₁ b₂ hne ↦ ?_, ?_⟩
  · apply soOddLiftHom_injective hc
    rw [soOddLiftHom_comp, soOddLiftHom_zero, (Y b₁).lift_eq, (Y b₂).lift_eq]
    exact hQ_orth b₁ b₂ hne
  · ext y x
    change (SoOddRegAt c).val.toRingHom ((∑ b : ι, (Y b).projReg.toMatrix) y x) =
      (SoOddRegAt c).val.toRingHom (E_reg.toMatrix y x)
    rw [Matrix.sum_apply, map_sum]
    have hL : ∑ b : ι, (SoOddRegAt c).val.toRingHom ((Y b).projReg.toMatrix y x) =
        (∑ b : ι, (Q b).toMatrix) y x := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hlift := (Y b).lift_eq
      exact congrArg (fun f : SoOddQHom M_K M_K ↦ f.toMatrix y x) hlift
    rw [hL, ← hQ_sum, soOddLiftHom_toMatrix, Matrix.map_apply]

/-- Trivial pole-free projector on $S^{\otimes 0}$ of highest weight $0$. -/
noncomputable def soOddRegIrredZero (r k : ℕ) : SoOddRegIrred r k 0 0 where
  submod := ⊤
  proj := SoOddQHom.id (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 0)
  projReg := SoOddQHom.id
    (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) 0)
  lift_eq := soOddLiftHom_id (soOddRootVal_ne_zero r k)
  irred := by
    refine ⟨⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩, ?_, ?_⟩
    · intro hbot
      have h1 : (fun _ : Fin 0 → Fin r → Bool ↦ (1 : RatFunc ℂ)) ∈
          (⊤ : Submodule (RatFunc ℂ) ((Fin 0 → Fin r → Bool) → RatFunc ℂ)) := trivial
      rw [hbot, Submodule.mem_bot] at h1
      exact one_ne_zero (congrFun h1 Fin.elim0)
    · intro U hU hUle
      by_cases hU0 : U = ⊥
      · exact Or.inl hU0
      · right
        rw [eq_top_iff]
        obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
        have hvx : v Fin.elim0 ≠ 0 := fun h0 ↦ hv0 (funext fun x ↦ by
          rw [Subsingleton.elim x Fin.elim0]; exact h0)
        intro u _
        have hu : u = (u Fin.elim0 * (v Fin.elim0)⁻¹) • v := by
          funext x
          rw [Subsingleton.elim x Fin.elim0, Pi.smul_apply, smul_eq_mul, mul_assoc,
            inv_mul_cancel₀ hvx, mul_one]
        rw [hu]; exact U.smul_mem _ hvU
  hw := by
    refine ⟨fun _ ↦ 1, trivial, fun h ↦ one_ne_zero (congrFun h Fin.elim0), ?_, fun i ↦ ?_⟩
    · intro x _; simp [SoOddQMod.spinorPow_wt]
    · ext y; simp [SoOddQMod.spinorPow_zero_eOp]
  idem := by ext y x; simp
  mem _ := trivial
  id_on u _ := by simp

@[simp]
lemma soOddRegIrredZero_projReg (r k : ℕ) :
    (soOddRegIrredZero r k).projReg =
      SoOddQHom.id (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) 0) := rfl

/-- **Existence of Pole-Free Alcove Projectors**: every alcove weight $w \in P_+^k$ admits a
pole-free projector `SoOddRegIrred r k (w.1 0).toNat w.1` on $S^{\otimes w_0}$. -/
theorem exists_soOddRegIrred_alcove {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (w : soOddAlcove r k) :
    Nonempty (SoOddRegIrred r k (w.1 ⟨0, by omega⟩).toNat w.1) := by
  have hr1 : 1 ≤ r := by omega
  suffices h : ∀ n : ℕ, ∀ w : soOddAlcove r k, w.1 ⟨0, hr1⟩ = (n : ℤ) →
      Nonempty (SoOddRegIrred r k n w.1) by
    have hn : w.1 ⟨0, hr1⟩ = ((w.1 ⟨0, hr1⟩).toNat : ℤ) :=
      (Int.toNat_of_nonneg (w.2.isSoOddDom.2.1 ⟨0, hr1⟩)).symm
    exact h (w.1 ⟨0, hr1⟩).toNat w hn
  intro n
  induction n with
  | zero =>
    intro w hw0
    have hw_eq : w.1 = 0 := by
      ext a
      have hge := w.2.isSoOddDom.2.1 a
      have hle := w.2.isSoOddDom.2.2 ⟨0, hr1⟩ a (Nat.zero_le a.1)
      simp only [Pi.zero_apply]
      omega
    rw [hw_eq]
    exact ⟨soOddRegIrredZero r k⟩
  | succ m ih =>
    intro w hwm
    have hw0 : 0 < w.1 ⟨0, hr1⟩ := by omega
    obtain ⟨hdom', hadd, hpred0, halk'⟩ := isSoOddAlcove_pred hr1 w.2.isSoOddDom hw0
    let b : Fin r → Bool := fun a ↦ decide (0 < w.1 a)
    let w' : soOddAlcove r k := ⟨w.1 - spinorWt r b, halk' k w.2⟩
    have hw'0 : w'.1 ⟨0, hr1⟩ = (m : ℤ) := by
      change (w.1 - spinorWt r (fun a ↦ decide (0 < w.1 a))) ⟨0, hr1⟩ = (m : ℤ)
      rw [hpred0]; omega
    obtain ⟨X'⟩ := ih w' hw'0
    obtain ⟨Y, _, _⟩ := exists_soOddPieriProj_reg hr hk w' X'
    have hdom_add : IsSoOddDom r (w'.1 + spinorWt r b) := by
      have : w'.1 + spinorWt r b = w.1 := hadd
      rw [this]; exact w.2.isSoOddDom
    let b' : {b : Fin r → Bool // IsSoOddDom r (w'.1 + spinorWt r b)} := ⟨b, hdom_add⟩
    have hweq : w'.1 + spinorWt r b'.1 = w.1 := hadd
    exact ⟨hweq ▸ Y b'⟩

end AlcoveProjectors

end CategoryTheory
