/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovLevi
public import TauCeti.LinearAlgebra.RootSystem.Opposition

/-!
# Universal Determinant-Pencil Obstructions, Derivation Grading, and Opposition

This module builds on `PopovLevi` to prove universal determinant-pencil non-transitivity criteria
for 3- and 5-graded maximal parabolic flag varieties, derivation-based grading characterizations
across Lie-algebra equivalences, and the universal opposition root-coordinate formula via
`oppositionDynkinPerm`.

## Main declarations

- Universal determinant-pencil obstructions:
  `not_isGenericallyTransitiveOnFlag_four_of_threeGrading_injective`,
  `not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective`,
  `not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_pencil_ker`,
  `not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_adW4_injective`.
- Derivation-grading characterizations:
  `mem_gradeSubmodule_iff_deriv`, `mem_leviSubalgebra_iff_deriv`,
  `exists_ne_zero_deriv_eq_rootCoord`, `card_not_mem_parabolicRoots_eq_finrank_of_equiv`.
- Universal opposition involution:
  `oppositionDynkinPerm`, `oppositionDynkinPerm_involutive`,
  `oppositionDynkinPerm_mem_diagramSymmetry`, `rootCoord_longestRootPerm_eq_neg_opposition`,
  `rootCoord_longestRootPerm_self_of_forall_diagramSymmetry`.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open scoped TensorProduct

/-! ### Universal 3-Grading `n = 4` and 5-Grading `n = 3` Obstructions -/

section UniversalGradingObstructions

variable {t : DynkinType} {ht : t.Valid}
variable (K : Type u) [Field K] [CharZero K]

/-- Infinitesimal vector field of `h ∈ 𝔤_0` on `(Fin r × Fin m) → K` induced by `⁅h, -⁆` on
`(𝔲_i^-)^r`. -/
private noncomputable def leviVecField {i : Fin t.rank} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (h : leviSubalgebra t ht i K) (x : Fin r × Fin m → K) : Fin r × Fin m → K :=
  fun p ↦ ((chevalleyLieBasis t ht).baseChange K).repr
    ⁅h.1, (negUnipotentVec K ord (fun s ↦ x (p.1, s))).1⁆ (.inr (ord p.2).1)

private theorem negUnipotentVec_leviVecField {i : Fin t.rank} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (h : leviSubalgebra t ht i K) (x : Fin r × Fin m → K) (k : Fin r) :
    (negUnipotentVec K ord (fun s ↦ leviVecField K ord h x (k, s))).1 =
      ⁅h.1, (negUnipotentVec K ord (fun s ↦ x (k, s))).1⁆ := by
  let u : negUnipotentSubmodule t ht ({i}ᶜ) K :=
    ⟨⁅h.1, (negUnipotentVec K ord (fun s ↦ x (k, s))).1⁆,
      lie_mem_negUnipotent_of_mem_levi K h.2 (negUnipotentVec K ord (fun s ↦ x (k, s))).2⟩
  obtain ⟨c, hc⟩ := (negUnipotentVec_bijective K ord).2 u
  have hce : c = fun s ↦ leviVecField K ord h x (k, s) := funext fun s ↦ by
    have hr := congrArg (fun v : negUnipotentSubmodule t ht ({i}ᶜ) K ↦
      ((chevalleyLieBasis t ht).baseChange K).repr v.1 (.inr (ord s).1)) hc
    rwa [negUnipotentVec_repr_ord] at hr
  rw [← hce]
  exact congrArg Subtype.val hc

private theorem surjective_leviVecField_of_surjective_lie {i : Fin t.rank} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (coords : Fin r → Fin m → K)
    (hsurj : Function.Surjective
      (fun h : leviSubalgebra t ht i K ↦ fun k : Fin r ↦
        (⟨⁅h.1, (negUnipotentVec K ord (coords k)).1⁆,
          lie_mem_negUnipotent_of_mem_levi K h.2 (negUnipotentVec K ord (coords k)).2⟩ :
          negUnipotentSubmodule t ht ({i}ᶜ) K))) :
    Function.Surjective
      (fun h : leviSubalgebra t ht i K ↦ leviVecField K ord h (fun p ↦ coords p.1 p.2)) := by
  intro y
  obtain ⟨h, hh⟩ := hsurj fun k ↦ negUnipotentVec K ord (fun s ↦ y (k, s))
  refine ⟨h, funext fun ⟨k, s⟩ ↦ ?_⟩
  have hhk := congrArg (fun v : negUnipotentSubmodule t ht ({i}ᶜ) K ↦
    ((chevalleyLieBasis t ht).baseChange K).repr v.1 (.inr (ord s).1)) (congrFun hh k)
  rw [negUnipotentVec_repr_ord] at hhk
  exact hhk

/-- Linear map `ad(h) : 𝔤_k →ₗ[K] 𝔤_k` for `h ∈ 𝔤_0`. -/
private noncomputable def leviAdLinearMap {i : Fin t.rank} (k : ℤ)
    (h : leviSubalgebra t ht i K) :
    gradeSubmodule t ht i k K →ₗ[K] gradeSubmodule t ht i k K where
  toFun y := ⟨⁅h.1, y.1⁆, by
    have hh0 := (mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K i h.1).mp h.2
    have hm := lie_gradeSubmodule_mem K i hh0 y.2
    rwa [zero_add] at hm⟩
  map_add' _ _ := Subtype.ext (lie_add _ _ _)
  map_smul' _ _ := Subtype.ext (by simp [lie_smul])

/-- Matrix of `ad(h) : 𝔤_k →ₗ[K] 𝔤_k` in the canonical basis `gradeBasis K i k`. -/
private noncomputable def leviAdMat {i : Fin t.rank} (k : ℤ)
    (h : leviSubalgebra t ht i K) : Matrix (GradeIdx t ht i k) (GradeIdx t ht i k) K :=
  LinearMap.toMatrix (gradeBasis K i k) (gradeBasis K i k) (leviAdLinearMap K k h)

/-- Linear map `ad(X) : 𝔤_b →ₗ[K] 𝔤_c` for `X ∈ 𝔤_a` where `a + b = c`. -/
private noncomputable def adGradeLinearMap {i : Fin t.rank} (a b c : ℤ)
    (X : gradeSubmodule t ht i a K) (hc : a + b = c := by decide) :
    gradeSubmodule t ht i b K →ₗ[K] gradeSubmodule t ht i c K where
  toFun y := ⟨⁅X.1, y.1⁆, hc ▸ lie_gradeSubmodule_mem K i X.2 y.2⟩
  map_add' _ _ := Subtype.ext (lie_add _ _ _)
  map_smul' _ _ := Subtype.ext (by simp [lie_smul])

/-- Polynomial matrix of `ad(X_a) : 𝔤_b →ₗ[K] 𝔤_c` in the canonical `gradeBasis`,
linear in slot `slot` of `Fin r × Fin m` coordinates along `ord`. -/
private noncomputable def adGradePolyMat {i : Fin t.rank} (a b c : ℤ) {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (slot : Fin r) :
    Matrix (GradeIdx t ht i c) (GradeIdx t ht i b) (MvPolynomial (Fin r × Fin m) K) :=
  let _ : DecidablePred (fun s : Fin m ↦ rootCoord t ht (ord s).1 i = a) := Classical.decPred _
  let bG := (chevalleyLieBasis t ht).baseChange K
  Matrix.of fun p q ↦
    ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ rootCoord t ht (ord s).1 i = a),
      MvPolynomial.C (bG.repr ⁅bG (.inr (ord s).1), bG q.1⁆ p.1) *
        MvPolynomial.X (slot, s)

omit [CharZero K] in
private theorem toMatrix_eq_sub_of_comp {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (b₁ : Module.Basis ι₁ K V₁) (b₂ : Module.Basis ι₂ K V₂)
    (f : V₁ →ₗ[K] V₂) (g₁ : V₁ →ₗ[K] V₁) (g₂ : V₂ →ₗ[K] V₂) (h : V₁ →ₗ[K] V₂)
    (heq : ∀ y : V₁, h y = g₂ (f y) - f (g₁ y)) :
    LinearMap.toMatrix b₁ b₂ h =
      LinearMap.toMatrix b₂ b₂ g₂ * LinearMap.toMatrix b₁ b₂ f -
        LinearMap.toMatrix b₁ b₂ f * LinearMap.toMatrix b₁ b₁ g₁ := by
  have hlin : h = g₂.comp f - f.comp g₁ := LinearMap.ext heq
  rw [hlin, map_sub, LinearMap.toMatrix_comp b₁ b₂ b₂, LinearMap.toMatrix_comp b₁ b₁ b₂]

omit [CharZero K] in
private theorem toMatrix_mul_comp2 {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Finite ι₃]
    (b₁ : Module.Basis ι₁ K V₁) (b₂ : Module.Basis ι₂ K V₂) (b₃ : Module.Basis ι₃ K V₃)
    (f₁ : V₁ →ₗ[K] V₂) (f₂ : V₂ →ₗ[K] V₃) :
    LinearMap.toMatrix b₂ b₃ f₂ * LinearMap.toMatrix b₁ b₂ f₁ =
      LinearMap.toMatrix b₁ b₃ (f₂.comp f₁) := by
  classical
  exact (LinearMap.toMatrix_comp b₁ b₂ b₃ f₂ f₁).symm

omit [CharZero K] in
private theorem toMatrix_mul_comp4 {V₁ V₂ V₃ V₄ V₅ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] [AddCommGroup V₄] [Module K V₄]
    [AddCommGroup V₅] [Module K V₅]
    {ι₁ ι₂ ι₃ ι₄ ι₅ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃] [Fintype ι₄] [DecidableEq ι₄] [Finite ι₅]
    (b₁ : Module.Basis ι₁ K V₁) (b₂ : Module.Basis ι₂ K V₂) (b₃ : Module.Basis ι₃ K V₃)
    (b₄ : Module.Basis ι₄ K V₄) (b₅ : Module.Basis ι₅ K V₅)
    (f₁ : V₁ →ₗ[K] V₂) (f₂ : V₂ →ₗ[K] V₃) (f₃ : V₃ →ₗ[K] V₄) (f₄ : V₄ →ₗ[K] V₅) :
    LinearMap.toMatrix b₄ b₅ f₄ * LinearMap.toMatrix b₃ b₄ f₃ *
      LinearMap.toMatrix b₂ b₃ f₂ * LinearMap.toMatrix b₁ b₂ f₁ =
      LinearMap.toMatrix b₁ b₅ ((f₄.comp f₃).comp (f₂.comp f₁)) := by
  rw [toMatrix_mul_comp2 K b₃ b₄ b₅ f₃ f₄, toMatrix_mul_comp2 K b₂ b₃ b₅ f₂ (f₄.comp f₃),
    toMatrix_mul_comp2 K b₁ b₂ b₅ f₁ ((f₄.comp f₃).comp f₂)]
  rfl

omit [CharZero K] in
private theorem toMatrix_add_smul_comp3 {V₁ V₂ V₃ V₄ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] [AddCommGroup V₄] [Module K V₄]
    {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃] [Finite ι₄]
    (b₁ : Module.Basis ι₁ K V₁) (b₂ : Module.Basis ι₂ K V₂)
    (b₃ : Module.Basis ι₃ K V₃) (b₄ : Module.Basis ι₄ K V₄)
    (c : K) (g : V₁ →ₗ[K] V₄) (f₁ : V₁ →ₗ[K] V₂) (f₂ : V₂ →ₗ[K] V₃) (f₃ : V₃ →ₗ[K] V₄) :
    LinearMap.toMatrix b₁ b₄ g +
      c • (LinearMap.toMatrix b₃ b₄ f₃ * LinearMap.toMatrix b₂ b₃ f₂ *
        LinearMap.toMatrix b₁ b₂ f₁) =
      LinearMap.toMatrix b₁ b₄ (g + c • (f₃.comp (f₂.comp f₁))) := by
  rw [toMatrix_mul_comp2 K b₂ b₃ b₄ f₂ f₃, toMatrix_mul_comp2 K b₁ b₂ b₄ f₁ (f₃.comp f₂),
    ← map_smul, ← map_add]
  rfl

private theorem matrix_map_mul2 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] {R S : Type*}
    [Semiring R] [Semiring S] (f : R →+* S) (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₃ R)
    {A' : Matrix ι₁ ι₂ S} {B' : Matrix ι₂ ι₃ S}
    (hA : A.map f = A') (hB : B.map f = B') :
    (A * B).map f = A' * B' := by
  rw [Matrix.map_mul, hA, hB]

private theorem matrix_map_mul3 {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₂] [Fintype ι₃] {R S : Type*}
    [Semiring R] [Semiring S] (f : R →+* S)
    (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₃ R) (C : Matrix ι₃ ι₄ R)
    {A' : Matrix ι₁ ι₂ S} {B' : Matrix ι₂ ι₃ S} {C' : Matrix ι₃ ι₄ S}
    (hA : A.map f = A') (hB : B.map f = B') (hC : C.map f = C') :
    (A * B * C).map f = A' * B' * C' :=
  matrix_map_mul2 f (A * B) C (matrix_map_mul2 f A B hA hB) hC

private theorem matrix_map_mul4 {ι₁ ι₂ ι₃ ι₄ ι₅ : Type*} [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₃ R) (C : Matrix ι₃ ι₄ R) (D : Matrix ι₄ ι₅ R)
    {A' : Matrix ι₁ ι₂ S} {B' : Matrix ι₂ ι₃ S} {C' : Matrix ι₃ ι₄ S} {D' : Matrix ι₄ ι₅ S}
    (hA : A.map f = A') (hB : B.map f = B') (hC : C.map f = C') (hD : D.map f = D') :
    (A * B * C * D).map f = A' * B' * C' * D' :=
  matrix_map_mul2 f (A * B * C) D (matrix_map_mul3 f A B C hA hB hC) hD

omit [CharZero K] in
private theorem det_submatrix_ne_zero_of_injective_poly {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Finite ι₂]
    (b₁ : Module.Basis ι₁ K V) (b₂ : Module.Basis ι₂ K W) (e : ι₁ ≃ ι₂)
    (f : V →ₗ[K] W) (hinj : Function.Injective f) :
    ((LinearMap.toMatrix b₁ b₂ f).submatrix e id).det ≠ 0 := by
  have _ : Fintype ι₂ := Fintype.ofEquiv ι₁ e
  have _ : DecidableEq ι₂ := e.symm.decidableEq
  let eLin : W ≃ₗ[K] V := b₂.equiv b₁ e.symm
  let g : V →ₗ[K] V := eLin.toLinearMap.comp f
  have hg_mat : LinearMap.toMatrix b₁ b₁ g = (LinearMap.toMatrix b₁ b₂ f).submatrix e id := by
    ext p q
    simp only [g, LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Matrix.submatrix_apply, id_eq]
    have hrepr : ∀ z : W, b₁.repr (eLin z) p = b₂.repr z (e p) := by
      intro z
      have hz := (b₂.sum_repr z).symm
      conv_lhs => rw [hz, map_sum]
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (e p)]
      · have hev : eLin (b₂ (e p)) = b₁ p := by simp [eLin, Module.Basis.equiv_apply]
        rw [hev, b₁.repr_self, Finsupp.single_eq_same, mul_one]
      · intro r _ hne
        have hev : eLin (b₂ r) = b₁ (e.symm r) := by simp [eLin, Module.Basis.equiv_apply]
        rw [hev, b₁.repr_self, Finsupp.single_eq_of_ne, mul_zero]
        intro h; exact hne ((e.symm_apply_eq).mp h.symm)
      · intro hnot; exact absurd (Finset.mem_univ (e p)) hnot
    exact hrepr (f (b₁ q))
  rw [← hg_mat]
  have _ : Module.Finite K V := Module.Finite.of_basis b₁
  have hg_inj : Function.Injective g := eLin.injective.comp hinj
  have hg_bij : Function.Bijective g := ⟨hg_inj, LinearMap.injective_iff_surjective.mp hg_inj⟩
  let gEquiv := LinearEquiv.ofBijective g hg_bij
  have hmul : LinearMap.toMatrix b₁ b₁ g *
      LinearMap.toMatrix b₁ b₁ gEquiv.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix_comp b₁ b₁ b₁]
    have hcomp : g.comp gEquiv.symm.toLinearMap = LinearMap.id := by
      ext z; exact gEquiv.apply_symm_apply z
    rw [hcomp, LinearMap.toMatrix_id]
  intro hdet0
  have h1 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

omit [CharZero K] in
private theorem det_submatrix_eq_zero_of_exists_ker_poly {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Finite ι₂]
    (b₁ : Module.Basis ι₁ K V) (b₂ : Module.Basis ι₂ K W) (e : ι₁ ≃ ι₂)
    (f : V →ₗ[K] W) {y : V} (hy0 : y ≠ 0) (hfy : f y = 0) :
    ((LinearMap.toMatrix b₁ b₂ f).submatrix e id).det = 0 := by
  let M := (LinearMap.toMatrix b₁ b₂ f).submatrix e id
  have hmul : M.mulVec (b₁.repr y) = 0 := by
    ext p
    have hto := congrFun (LinearMap.toMatrix_mulVec_repr b₁ b₂ f y) (e p)
    simpa only [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, hfy, map_zero,
      Finsupp.zero_apply, Pi.zero_apply] using hto
  have hv0 : (b₁.repr y : ι₁ → K) ≠ 0 := fun h0 ↦ hy0 (by
    apply b₁.repr.injective
    ext idx
    simpa only [map_zero, Finsupp.zero_apply, Pi.zero_apply] using congrFun h0 idx)
  by_contra hdet
  have hinv := congrArg (M⁻¹.mulVec) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact hv0 hinv

private theorem eval_adGradePolyMat {i : Fin t.rank} (a b c : ℤ) {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (slot : Fin r) (x : Fin r × Fin m → K) (hc : a + b = c := by decide) :
    (adGradePolyMat K a b c ord slot).map (MvPolynomial.eval x) =
      LinearMap.toMatrix (gradeBasis K i b) (gradeBasis K i c)
        (adGradeLinearMap K a b c
          (gradeProj t ht i a K (negUnipotentVec K ord (fun s ↦ x (slot, s))).1) hc) := by
  let _ : DecidablePred (fun s : Fin m ↦ rootCoord t ht (ord s).1 i = a) := Classical.decPred _
  let bG := (chevalleyLieBasis t ht).baseChange K
  let X := gradeProj t ht i a K (negUnipotentVec K ord (fun s ↦ x (slot, s))).1
  have hX_eq : X.1 =
      ∑ s ∈ @Finset.filter (Fin m) (fun s ↦ rootCoord t ht (ord s).1 i = a)
        (Classical.decPred _) Finset.univ, x (slot, s) • bG (.inr (ord s).1) := by
    have hvec : (negUnipotentVec K ord (fun s ↦ x (slot, s))).1 =
        ∑ s : Fin m, x (slot, s) • bG (.inr (ord s).1) := by
      rw [negUnipotentVec_val]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [bG, Module.Basis.baseChange_apply]
    change (gradeProj t ht i a K (negUnipotentVec K ord (fun s ↦ x (slot, s))).1).1 = _
    rw [hvec, map_sum, Submodule.coe_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, Submodule.coe_smul_of_tower]
    have hbe : bG (.inr (ord s).1) = (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1 := by
      simp [bG, Module.Basis.baseChange_apply]
    by_cases hs : rootCoord t ht (ord s).1 i = a
    · simp only [hs, ↓reduceIte]
      have hmem : bG (.inr (ord s).1) ∈ gradeSubmodule t ht i a K := by
        rw [hbe]; exact one_tmul_chevalleySystem_mem_gradeSubmodule K hs
      rw [gradeProj_apply_mem K i a ⟨_, hmem⟩]
    · simp only [hs, ↓reduceIte]
      have hmem : bG (.inr (ord s).1) ∈ gradeSubmodule t ht i (rootCoord t ht (ord s).1 i) K := by
        rw [hbe]; exact one_tmul_chevalleySystem_mem_gradeSubmodule K rfl
      rw [gradeProj_apply_mem_ne K i hs hmem, ZeroMemClass.coe_zero, smul_zero]
  ext p q
  simp only [Matrix.map_apply, adGradePolyMat, Matrix.of_apply, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, LinearMap.toMatrix_apply, gradeBasis_repr_apply]
  change ∑ s ∈ _, _ = bG.repr ⁅X.1, (gradeBasis K i b q).1⁆ p.1
  rw [gradeBasis_apply_val, hX_eq, sum_lie, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_lie, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem eval_adGradePolyMat_eq {i : Fin t.rank} (a b c : ℤ) {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (slot : Fin r) (x : Fin r × Fin m → K) (W : gradeSubmodule t ht i a K)
    (hp : gradeProj t ht i a K (negUnipotentVec K ord (fun s ↦ x (slot, s))).1 = W)
    (hc : a + b = c := by decide) :
    (adGradePolyMat K a b c ord slot).map (MvPolynomial.eval x) =
      LinearMap.toMatrix (gradeBasis K i b) (gradeBasis K i c) (adGradeLinearMap K a b c W hc) := by
  rw [eval_adGradePolyMat K a b c ord slot x hc, hp]

private theorem dirDeriv_adGradePolyMat {i : Fin t.rank} (a b c : ℤ) {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (slot : Fin r) (h : leviSubalgebra t ht i K) (x : Fin r × Fin m → K)
    (hc : a + b = c := by decide) :
    (adGradePolyMat K a b c ord slot).map (dirDeriv (leviVecField K ord h x) x) =
      leviAdMat K c h * (adGradePolyMat K a b c ord slot).map (MvPolynomial.eval x) -
        (adGradePolyMat K a b c ord slot).map (MvPolynomial.eval x) * leviAdMat K b h := by
  have hlin : (adGradePolyMat K a b c ord slot).map (dirDeriv (leviVecField K ord h x) x) =
      (adGradePolyMat K a b c ord slot).map (MvPolynomial.eval (leviVecField K ord h x)) := by
    ext p q
    simp only [Matrix.map_apply, adGradePolyMat, Matrix.of_apply, dirDeriv_sum, dirDeriv_C_mul,
      dirDeriv_X, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have h1 := eval_adGradePolyMat K a b c ord slot (leviVecField K ord h x) hc
  have h2 := eval_adGradePolyMat K a b c ord slot x hc
  refine hlin.trans (h1.trans ?_)
  let Xv := gradeProj t ht i a K
    (negUnipotentVec K ord (fun s ↦ leviVecField K ord h x (slot, s))).1
  let Xx := gradeProj t ht i a K (negUnipotentVec K ord (fun s ↦ x (slot, s))).1
  refine (toMatrix_eq_sub_of_comp K (gradeBasis K i b) (gradeBasis K i c)
    (adGradeLinearMap K a b c Xx hc) (leviAdLinearMap K b h) (leviAdLinearMap K c h)
    (adGradeLinearMap K a b c Xv hc) fun y ↦ ?_).trans ?_
  · apply Subtype.ext
    have hh0 := (mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K i h.1).mp h.2
    have hproj_eq : Xv.1 = ⁅h.1, Xx.1⁆ := by
      change (gradeProj t ht i a K
        (negUnipotentVec K ord (fun s ↦ leviVecField K ord h x (slot, s))).1).1 = _
      rw [negUnipotentVec_leviVecField, gradeProj_lie_of_mem_levi K i a hh0]
    change ⁅Xv.1, y.1⁆ = ⁅h.1, ⁅Xx.1, y.1⁆⁆ - ⁅Xx.1, ⁅h.1, y.1⁆⁆
    rw [hproj_eq]
    exact lie_lie h.1 Xx.1 y.1
  · exact congrArg₂ (· - ·) (congrArg (leviAdMat K c h * ·) h2.symm)
      (congrArg (· * leviAdMat K b h) h2.symm)

private noncomputable def negRootCard (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) : ℕ :=
  let _ : DecidablePred (fun γ : Fin t.numRoots ↦ γ ∉ parabolicRoots t ht ({i}ᶜ)) :=
    Classical.decPred _
  Fintype.card {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)}

private noncomputable def negRootEquiv (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    Fin (negRootCard t ht i) ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)} :=
  let _ : DecidablePred (fun γ : Fin t.numRoots ↦ γ ∉ parabolicRoots t ht ({i}ᶜ)) :=
    Classical.decPred _
  (Fintype.equivFin _).symm

/-- **Universal 3-Grading `n = 4` Obstruction**: if `|c_i(γ)| ≤ 1`, `i* = i`, and there exists
`X₀ ∈ 𝔤_{-1}` such that `ad(X₀)^2 : 𝔤_1 → 𝔤_{-1}` is injective, then `G(K)` is NOT generically
4-transitive on `G(K) / P_i(K)`. -/
theorem not_isGenericallyTransitiveOnFlag_four_of_threeGrading_injective [IsAlgClosed K]
    (D : DynkinType.ChevalleyDatum t ht) {i : Fin t.rank}
    (h3 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 1)
    (hself : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i)
    (X₀ : gradeSubmodule t ht i (-1) K)
    (hinj : ∀ y : gradeSubmodule t ht i 1 K, ⁅X₀.1, ⁅X₀.1, y.1⁆⁆ = 0 → y = 0) :
    ¬ IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 4 := by
  intro hgen
  let m := negRootCard t ht i
  let ord := negRootEquiv t ht i
  let A₀ : Matrix (GradeIdx t ht i (-1)) (GradeIdx t ht i 0) (MvPolynomial (Fin 2 × Fin m) K) :=
    adGradePolyMat K (-1) 0 (-1) ord (0 : Fin 2)
  let B₀ : Matrix (GradeIdx t ht i 0) (GradeIdx t ht i 1) (MvPolynomial (Fin 2 × Fin m) K) :=
    adGradePolyMat K (-1) 1 0 ord (0 : Fin 2)
  let A₁ : Matrix (GradeIdx t ht i (-1)) (GradeIdx t ht i 0) (MvPolynomial (Fin 2 × Fin m) K) :=
    adGradePolyMat K (-1) 0 (-1) ord (1 : Fin 2)
  let B₁ : Matrix (GradeIdx t ht i 0) (GradeIdx t ht i 1) (MvPolynomial (Fin 2 × Fin m) K) :=
    adGradePolyMat K (-1) 1 0 ord (1 : Fin 2)
  let M₀ := A₀ * B₀
  let M₁ := A₁ * B₁
  let e := gradeIdxNegEquiv t ht i 1
  let P : MvPolynomial (Fin 2 × Fin m) K := (M₀.submatrix e id).det
  let Q : MvPolynomial (Fin 2 × Fin m) K := (M₁.submatrix e id).det
  let χ : leviSubalgebra t ht i K → (Fin 2 × Fin m → K) → K :=
    fun h _ ↦ (leviAdMat K (-1) h).trace - (leviAdMat K 1 h).trace
  have hM_eq (slot : Fin 2) (h : leviSubalgebra t ht i K) (x : Fin 2 × Fin m → K) :
      dirDeriv (leviVecField K ord h x) x
        ((adGradePolyMat K (-1) 0 (-1) ord slot *
          adGradePolyMat K (-1) 1 0 ord slot).submatrix e id).det =
        χ h x * MvPolynomial.eval x
          ((adGradePolyMat K (-1) 0 (-1) ord slot *
            adGradePolyMat K (-1) 1 0 ord slot).submatrix e id).det := by
    refine det_semiInvariant_of_equivariant_submatrix (leviVecField K ord h x) x _
      (leviAdMat K (-1) h) (leviAdMat K 1 h) e ?_
    exact map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x
      (adGradePolyMat K (-1) 0 (-1) ord slot) (adGradePolyMat K (-1) 1 0 ord slot)
      (leviAdMat K (-1) h) (leviAdMat K 0 h) (leviAdMat K 1 h)
      (dirDeriv_adGradePolyMat K (-1) 0 (-1) ord slot h x)
      (dirDeriv_adGradePolyMat K (-1) 1 0 ord slot h x)
  have havoid : ∀ W : MvPolynomial (Fin 2 × Fin m) K, W ≠ 0 →
      ∃ x : Fin 2 × Fin m → K, MvPolynomial.eval x W ≠ 0 ∧
        Function.Surjective (fun h : leviSubalgebra t ht i K ↦ leviVecField K ord h x) := by
    intro W hW
    obtain ⟨coords, hW_ev, hsurj⟩ :=
      exists_threeGrading_levi_surjective_avoiding K D h3 hself ord hgen W hW
    exact ⟨fun p ↦ coords p.1 p.2, hW_ev,
      surjective_leviVecField_of_surjective_lie K ord coords hsurj⟩
  obtain ⟨c₀, hc₀⟩ := (negUnipotentVec_bijective K ord).2
    ⟨X₀.1, gradeSubmodule_le_negUnipotent K (by omega) X₀.2⟩
  let a : Fin 2 × Fin m → K := fun p ↦ if p.1 = 0 then c₀ p.2 else 0
  let b : Fin 2 × Fin m → K := fun p ↦ if p.1 = 1 then c₀ p.2 else 0
  have heval_slot (slot : Fin 2) (x : Fin 2 × Fin m → K) (W : gradeSubmodule t ht i (-1) K)
      (hp : gradeProj t ht i (-1) K (negUnipotentVec K ord (fun s ↦ x (slot, s))).1 = W) :
      ((adGradePolyMat K (-1) 0 (-1) ord slot * adGradePolyMat K (-1) 1 0 ord slot).map
        (MvPolynomial.eval x)) =
        LinearMap.toMatrix (gradeBasis K i 1) (gradeBasis K i (-1))
          ((adGradeLinearMap K (-1) 0 (-1) W).comp (adGradeLinearMap K (-1) 1 0 W)) :=
    (matrix_map_mul2 (MvPolynomial.eval x)
      (adGradePolyMat K (-1) 0 (-1) ord slot) (adGradePolyMat K (-1) 1 0 ord slot)
      (eval_adGradePolyMat_eq K (-1) 0 (-1) ord slot x W hp)
      (eval_adGradePolyMat_eq K (-1) 1 0 ord slot x W hp)).trans
      (toMatrix_mul_comp2 K (gradeBasis K i 1) (gradeBasis K i 0) (gradeBasis K i (-1)) _ _)
  have hproj_c₀ : gradeProj t ht i (-1) K (negUnipotentVec K ord c₀).1 = X₀ := by
    rw [congrArg Subtype.val hc₀]
    exact gradeProj_apply_mem K i (-1) X₀
  have hproj_zero : gradeProj t ht i (-1) K (negUnipotentVec K ord 0).1 = 0 := by
    rw [negUnipotentVec_zero, ZeroMemClass.coe_zero, map_zero]
  have hPa : MvPolynomial.eval a P ≠ 0 := by
    have hmap : MvPolynomial.eval a P = ((M₀.map (MvPolynomial.eval a)).submatrix e id).det := by
      rw [RingHom.map_det]; rfl
    rw [hmap, heval_slot 0 a X₀ hproj_c₀]
    exact det_submatrix_ne_zero_of_injective_poly K (gradeBasis K i 1) (gradeBasis K i (-1)) e _
      fun y₁ y₂ heq ↦ by
        have hsub : ⁅X₀.1, ⁅X₀.1, (y₁ - y₂).1⁆⁆ = 0 := by
          have h0 := congrArg Subtype.val heq
          change ⁅X₀.1, ⁅X₀.1, y₁.1⁆⁆ = ⁅X₀.1, ⁅X₀.1, y₂.1⁆⁆ at h0
          simp only [Submodule.coe_sub, lie_sub, h0, sub_self]
        exact sub_eq_zero.mp (hinj (y₁ - y₂) hsub)
  have hQb : MvPolynomial.eval b Q ≠ 0 := by
    have hmap : MvPolynomial.eval b Q = ((M₁.map (MvPolynomial.eval b)).submatrix e id).det := by
      rw [RingHom.map_det]; rfl
    rw [hmap, heval_slot 1 b X₀ hproj_c₀]
    exact det_submatrix_ne_zero_of_injective_poly K (gradeBasis K i 1) (gradeBasis K i (-1)) e _
      fun y₁ y₂ heq ↦ by
        have hsub : ⁅X₀.1, ⁅X₀.1, (y₁ - y₂).1⁆⁆ = 0 := by
          have h0 := congrArg Subtype.val heq
          change ⁅X₀.1, ⁅X₀.1, y₁.1⁆⁆ = ⁅X₀.1, ⁅X₀.1, y₂.1⁆⁆ at h0
          simp only [Submodule.coe_sub, lie_sub, h0, sub_self]
        exact sub_eq_zero.mp (hinj (y₁ - y₂) hsub)
  have h1_nonempty : ∃ y : gradeSubmodule t ht i 1 K, y ≠ 0 := by
    let idx1 : GradeIdx t ht i 1 := ⟨.inr (t.simpleIndex ht i), by
      simp [gradePred_inr, rootCoord_simpleIndex]⟩
    exact ⟨gradeBasis K i 1 idx1, (gradeBasis K i 1).ne_zero idx1⟩
  obtain ⟨y₁, hy₁⟩ := h1_nonempty
  have hPb : MvPolynomial.eval b P = 0 := by
    have hmap : MvPolynomial.eval b P = ((M₀.map (MvPolynomial.eval b)).submatrix e id).det := by
      rw [RingHom.map_det]; rfl
    have hb0 : gradeProj t ht i (-1) K (negUnipotentVec K ord (fun s ↦ b (0, s))).1 = 0 := by
      have h0 : (fun s ↦ b (0, s)) = 0 := funext fun _ ↦ by simp [b]
      rw [h0]; exact hproj_zero
    rw [hmap, heval_slot 0 b 0 hb0]
    exact det_submatrix_eq_zero_of_exists_ker_poly K (gradeBasis K i 1) (gradeBasis K i (-1)) e _
      hy₁ (by apply Subtype.ext; change ⁅(0 : K ⊗[ℚ] t.lieAlgebra ht), _⁆ = 0; simp)
  exact false_of_semiInvariant_pair_avoiding (leviVecField K ord) havoid P Q χ
    (hM_eq 0) (hM_eq 1) a b (by rw [hPb, zero_mul]; exact mul_ne_zero hPa hQb)

private theorem false_of_fiveGrading_matPair [IsAlgClosed K]
    (D : DynkinType.ChevalleyDatum t ht) {i : Fin t.rank}
    (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    (hself : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i)
    {m : ℕ} (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (hgen : IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3)
    (MP MQ : Matrix (GradeIdx t ht i (-2)) (GradeIdx t ht i 2) (MvPolynomial (Fin 1 × Fin m) K))
    (hMP : ∀ (h : leviSubalgebra t ht i K) (x : Fin 1 × Fin m → K),
      MP.map (dirDeriv (leviVecField K ord h x) x) =
        leviAdMat K (-2) h * MP.map (MvPolynomial.eval x) -
          MP.map (MvPolynomial.eval x) * leviAdMat K 2 h)
    (hMQ : ∀ (h : leviSubalgebra t ht i K) (x : Fin 1 × Fin m → K),
      MQ.map (dirDeriv (leviVecField K ord h x) x) =
        leviAdMat K (-2) h * MQ.map (MvPolynomial.eval x) -
          MQ.map (MvPolynomial.eval x) * leviAdMat K 2 h)
    (a b : Fin 1 × Fin m → K)
    (hne : ((MP.map (MvPolynomial.eval a)).submatrix (gradeIdxNegEquiv t ht i 2) id).det *
        ((MQ.map (MvPolynomial.eval b)).submatrix (gradeIdxNegEquiv t ht i 2) id).det ≠
      ((MP.map (MvPolynomial.eval b)).submatrix (gradeIdxNegEquiv t ht i 2) id).det *
        ((MQ.map (MvPolynomial.eval a)).submatrix (gradeIdxNegEquiv t ht i 2) id).det) :
    False := by
  let e := gradeIdxNegEquiv t ht i 2
  let P : MvPolynomial (Fin 1 × Fin m) K := (MP.submatrix e id).det
  let Q : MvPolynomial (Fin 1 × Fin m) K := (MQ.submatrix e id).det
  let χ : leviSubalgebra t ht i K → (Fin 1 × Fin m → K) → K :=
    fun h _ ↦ (leviAdMat K (-2) h).trace - (leviAdMat K 2 h).trace
  have havoid : ∀ W : MvPolynomial (Fin 1 × Fin m) K, W ≠ 0 →
      ∃ x : Fin 1 × Fin m → K, MvPolynomial.eval x W ≠ 0 ∧
        Function.Surjective (fun h : leviSubalgebra t ht i K ↦ leviVecField K ord h x) := by
    intro W hW
    obtain ⟨coords, hW_ev, hsurj⟩ :=
      exists_fiveGrading_levi_surjective_avoiding K D h5 hself ord hgen W hW
    exact ⟨fun p ↦ coords p.1 p.2, hW_ev,
      surjective_leviVecField_of_surjective_lie K ord coords hsurj⟩
  have heval (M : Matrix (GradeIdx t ht i (-2)) (GradeIdx t ht i 2)
      (MvPolynomial (Fin 1 × Fin m) K)) (x : Fin 1 × Fin m → K) :
      MvPolynomial.eval x (M.submatrix e id).det =
        ((M.map (MvPolynomial.eval x)).submatrix e id).det := by
    rw [RingHom.map_det]; rfl
  refine false_of_semiInvariant_pair_avoiding (leviVecField K ord) havoid P Q χ
    (fun h x ↦ det_semiInvariant_of_equivariant_submatrix (leviVecField K ord h x) x MP
      (leviAdMat K (-2) h) (leviAdMat K 2 h) e (hMP h x))
    (fun h x ↦ det_semiInvariant_of_equivariant_submatrix (leviVecField K ord h x) x MQ
      (leviAdMat K (-2) h) (leviAdMat K 2 h) e (hMQ h x))
    a b ?_
  rw [heval MP a, heval MQ b, heval MP b, heval MQ a]
  exact hne

private theorem det_submatrix_ad4_ne_zero {i : Fin t.rank}
    (W₁ : gradeSubmodule t ht i (-1) K)
    (hinj1 : ∀ y : gradeSubmodule t ht i 2 K,
      ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, y.1⁆⁆⁆⁆ = 0 → y = 0) :
    ((LinearMap.toMatrix (gradeBasis K i 2) (gradeBasis K i (-2))
      (((adGradeLinearMap K (-1) (-1) (-2) W₁).comp (adGradeLinearMap K (-1) 0 (-1) W₁)).comp
        ((adGradeLinearMap K (-1) 1 0 W₁).comp (adGradeLinearMap K (-1) 2 1 W₁)))).submatrix
      (gradeIdxNegEquiv t ht i 2) id).det ≠ 0 :=
  det_submatrix_ne_zero_of_injective_poly K (gradeBasis K i 2) (gradeBasis K i (-2))
    (gradeIdxNegEquiv t ht i 2) _ fun y₁ y₂ heq ↦ by
      have hsub : ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, (y₁ - y₂).1⁆⁆⁆⁆ = 0 := by
        have h0 := congrArg Subtype.val heq
        change ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, y₁.1⁆⁆⁆⁆ =
          ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, y₂.1⁆⁆⁆⁆ at h0
        simp only [Submodule.coe_sub, lie_sub, h0, sub_self]
      exact sub_eq_zero.mp (hinj1 (y₁ - y₂) hsub)

private theorem det_submatrix_ad2_ne_zero {i : Fin t.rank}
    (Y₂ : gradeSubmodule t ht i (-2) K)
    (hinj2 : ∀ y : gradeSubmodule t ht i 2 K, ⁅Y₂.1, ⁅Y₂.1, y.1⁆⁆ = 0 → y = 0) :
    ((LinearMap.toMatrix (gradeBasis K i 2) (gradeBasis K i (-2))
      ((adGradeLinearMap K (-2) 0 (-2) Y₂).comp
        (adGradeLinearMap K (-2) 2 0 Y₂))).submatrix
      (gradeIdxNegEquiv t ht i 2) id).det ≠ 0 :=
  det_submatrix_ne_zero_of_injective_poly K (gradeBasis K i 2) (gradeBasis K i (-2))
    (gradeIdxNegEquiv t ht i 2) _ fun y₁ y₂ heq ↦ by
      have hsub : ⁅Y₂.1, ⁅Y₂.1, (y₁ - y₂).1⁆⁆ = 0 := by
        have h0 := congrArg Subtype.val heq
        change ⁅Y₂.1, ⁅Y₂.1, y₁.1⁆⁆ = ⁅Y₂.1, ⁅Y₂.1, y₂.1⁆⁆ at h0
        simp only [Submodule.coe_sub, lie_sub, h0, sub_self]
      exact sub_eq_zero.mp (hinj2 (y₁ - y₂) hsub)

private theorem eval_adGradePolyMat_quartic {i : Fin t.rank} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (x : Fin 1 × Fin m → K) (W : gradeSubmodule t ht i (-1) K)
    (hp : gradeProj t ht i (-1) K (negUnipotentVec K ord (fun s ↦ x (0, s))).1 = W) :
    (adGradePolyMat K (-1) (-1) (-2) ord (0 : Fin 1) *
      adGradePolyMat K (-1) 0 (-1) ord (0 : Fin 1) *
      adGradePolyMat K (-1) 1 0 ord (0 : Fin 1) *
      adGradePolyMat K (-1) 2 1 ord (0 : Fin 1)).map (MvPolynomial.eval x) =
      LinearMap.toMatrix (gradeBasis K i 2) (gradeBasis K i (-2))
        (((adGradeLinearMap K (-1) (-1) (-2) W).comp (adGradeLinearMap K (-1) 0 (-1) W)).comp
          ((adGradeLinearMap K (-1) 1 0 W).comp (adGradeLinearMap K (-1) 2 1 W))) :=
  (matrix_map_mul4 (MvPolynomial.eval x) _ _ _ _
    (eval_adGradePolyMat_eq K (-1) (-1) (-2) ord 0 x W hp)
    (eval_adGradePolyMat_eq K (-1) 0 (-1) ord 0 x W hp)
    (eval_adGradePolyMat_eq K (-1) 1 0 ord 0 x W hp)
    (eval_adGradePolyMat_eq K (-1) 2 1 ord 0 x W hp)).trans
    (toMatrix_mul_comp4 K (gradeBasis K i 2) (gradeBasis K i 1) (gradeBasis K i 0)
      (gradeBasis K i (-1)) (gradeBasis K i (-2)) _ _ _ _)

private theorem eval_adGradePolyMat_quadratic {i : Fin t.rank} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (x : Fin 1 × Fin m → K) (Y : gradeSubmodule t ht i (-2) K)
    (hp : gradeProj t ht i (-2) K (negUnipotentVec K ord (fun s ↦ x (0, s))).1 = Y) :
    (adGradePolyMat K (-2) 0 (-2) ord (0 : Fin 1) *
      adGradePolyMat K (-2) 2 0 ord (0 : Fin 1)).map (MvPolynomial.eval x) =
      LinearMap.toMatrix (gradeBasis K i 2) (gradeBasis K i (-2))
        ((adGradeLinearMap K (-2) 0 (-2) Y).comp (adGradeLinearMap K (-2) 2 0 Y)) :=
  (matrix_map_mul2 (MvPolynomial.eval x) _ _
    (eval_adGradePolyMat_eq K (-2) 0 (-2) ord 0 x Y hp)
    (eval_adGradePolyMat_eq K (-2) 2 0 ord 0 x Y hp)).trans
    (toMatrix_mul_comp2 K (gradeBasis K i 2) (gradeBasis K i 0) (gradeBasis K i (-2)) _ _)

private theorem eval_adGradePolyMat_cubic {i : Fin t.rank} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (x : Fin 1 × Fin m → K) (W : gradeSubmodule t ht i (-1) K) (Y : gradeSubmodule t ht i (-2) K)
    (hp1 : gradeProj t ht i (-1) K (negUnipotentVec K ord (fun s ↦ x (0, s))).1 = W)
    (hp2 : gradeProj t ht i (-2) K (negUnipotentVec K ord (fun s ↦ x (0, s))).1 = Y) :
    (adGradePolyMat K (-1) (-1) (-2) ord (0 : Fin 1) *
      adGradePolyMat K (-1) 0 (-1) ord (0 : Fin 1) *
      adGradePolyMat K (-2) 2 0 ord (0 : Fin 1)).map (MvPolynomial.eval x) =
      LinearMap.toMatrix (gradeBasis K i (-1)) (gradeBasis K i (-2))
          (adGradeLinearMap K (-1) (-1) (-2) W) *
        LinearMap.toMatrix (gradeBasis K i 0) (gradeBasis K i (-1))
          (adGradeLinearMap K (-1) 0 (-1) W) *
        LinearMap.toMatrix (gradeBasis K i 2) (gradeBasis K i 0)
          (adGradeLinearMap K (-2) 2 0 Y) :=
  matrix_map_mul3 (MvPolynomial.eval x) _ _ _
    (eval_adGradePolyMat_eq K (-1) (-1) (-2) ord 0 x W hp1)
    (eval_adGradePolyMat_eq K (-1) 0 (-1) ord 0 x W hp1)
    (eval_adGradePolyMat_eq K (-2) 2 0 ord 0 x Y hp2)

/-- **Universal 5-Grading `n = 3` Obstruction (Injective Quartic + Quadratic)**: if `|c_i(γ)| ≤ 2`,
`i* = i`, `𝔤_2 ≠ ⊥`, and there exist `W₁ ∈ 𝔤_{-1}` and `Y₂ ∈ 𝔤_{-2}` such that
`ad(W₁)^4 : 𝔤_2 → 𝔤_{-2}` and `ad(Y₂)^2 : 𝔤_2 → 𝔤_{-2}` are both injective, then `G(K)` is NOT
generically 3-transitive on `G(K) / P_i(K)`. -/
theorem not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective [IsAlgClosed K]
    (D : DynkinType.ChevalleyDatum t ht) {i : Fin t.rank}
    (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    (hself : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i)
    (h2_nonempty : ∃ γ : Fin t.numRoots, rootCoord t ht γ i = 2)
    (W₁ : gradeSubmodule t ht i (-1) K)
    (hinj1 : ∀ y : gradeSubmodule t ht i 2 K,
      ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, y.1⁆⁆⁆⁆ = 0 → y = 0)
    (Y₂ : gradeSubmodule t ht i (-2) K)
    (hinj2 : ∀ y : gradeSubmodule t ht i 2 K, ⁅Y₂.1, ⁅Y₂.1, y.1⁆⁆ = 0 → y = 0) :
    ¬ IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3 := by
  intro hgen
  let m := negRootCard t ht i
  let ord := negRootEquiv t ht i
  let M1_1 := adGradePolyMat K (-1) (-1) (-2) ord (0 : Fin 1)
  let M1_2 := adGradePolyMat K (-1) 0 (-1) ord (0 : Fin 1)
  let M1_3 := adGradePolyMat K (-1) 1 0 ord (0 : Fin 1)
  let M1_4 := adGradePolyMat K (-1) 2 1 ord (0 : Fin 1)
  let M2_1 := adGradePolyMat K (-2) 0 (-2) ord (0 : Fin 1)
  let M2_2 := adGradePolyMat K (-2) 2 0 ord (0 : Fin 1)
  let MP : Matrix (GradeIdx t ht i (-2)) (GradeIdx t ht i 2) (MvPolynomial (Fin 1 × Fin m) K) :=
    M1_1 * M1_2 * M1_3 * M1_4
  let MQ : Matrix (GradeIdx t ht i (-2)) (GradeIdx t ht i 2) (MvPolynomial (Fin 1 × Fin m) K) :=
    M2_1 * M2_2
  let e := gradeIdxNegEquiv t ht i 2
  obtain ⟨c₁, hc₁⟩ := (negUnipotentVec_bijective K ord).2
    ⟨W₁.1, gradeSubmodule_le_negUnipotent K (by omega) W₁.2⟩
  obtain ⟨c₂, hc₂⟩ := (negUnipotentVec_bijective K ord).2
    ⟨Y₂.1, gradeSubmodule_le_negUnipotent K (by omega) Y₂.2⟩
  let a : Fin 1 × Fin m → K := fun p ↦ c₁ p.2
  let b : Fin 1 × Fin m → K := fun p ↦ c₂ p.2
  have hp1_a : gradeProj t ht i (-1) K (negUnipotentVec K ord (fun s ↦ a (0, s))).1 = W₁ := by
    change gradeProj t ht i (-1) K (negUnipotentVec K ord c₁).1 = W₁
    rw [congrArg Subtype.val hc₁]; exact gradeProj_apply_mem K i (-1) W₁
  have hp2_b : gradeProj t ht i (-2) K (negUnipotentVec K ord (fun s ↦ b (0, s))).1 = Y₂ := by
    change gradeProj t ht i (-2) K (negUnipotentVec K ord c₂).1 = Y₂
    rw [congrArg Subtype.val hc₂]; exact gradeProj_apply_mem K i (-2) Y₂
  have hp0_b : gradeProj t ht i (-1) K (negUnipotentVec K ord (fun s ↦ b (0, s))).1 = 0 := by
    change gradeProj t ht i (-1) K (negUnipotentVec K ord c₂).1 = 0
    rw [congrArg Subtype.val hc₂]
    exact gradeProj_apply_mem_ne K i (by decide : (-2 : ℤ) ≠ -1) Y₂.2
  have hMPa := eval_adGradePolyMat_quartic K ord a W₁ hp1_a
  have hMQb := eval_adGradePolyMat_quadratic K ord b Y₂ hp2_b
  obtain ⟨γ₂, hγ₂⟩ := h2_nonempty
  let idx₂ : GradeIdx t ht i 2 := ⟨.inr γ₂, by simp [gradePred_inr, hγ₂]⟩
  have hPb : ((MP.map (MvPolynomial.eval b)).submatrix e id).det = 0 := by
    change (((M1_1 * M1_2 * M1_3 * M1_4).map (MvPolynomial.eval b)).submatrix e id).det = 0
    rw [eval_adGradePolyMat_quartic K ord b 0 hp0_b]
    exact det_submatrix_eq_zero_of_exists_ker_poly K (gradeBasis K i 2) (gradeBasis K i (-2)) e _
      ((gradeBasis K i 2).ne_zero idx₂)
      (by apply Subtype.ext; change ⁅(0 : K ⊗[ℚ] t.lieAlgebra ht), _⁆ = 0; simp)
  refine false_of_fiveGrading_matPair K D h5 hself ord hgen MP MQ ?_ ?_ a b ?_
  · intro h x
    have h12 := map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x M1_1 M1_2
      (leviAdMat K (-2) h) (leviAdMat K (-1) h) (leviAdMat K 0 h)
      (dirDeriv_adGradePolyMat K (-1) (-1) (-2) ord 0 h x)
      (dirDeriv_adGradePolyMat K (-1) 0 (-1) ord 0 h x)
    have h123 := map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x (M1_1 * M1_2) M1_3
      (leviAdMat K (-2) h) (leviAdMat K 0 h) (leviAdMat K 1 h)
      h12 (dirDeriv_adGradePolyMat K (-1) 1 0 ord 0 h x)
    exact map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x (M1_1 * M1_2 * M1_3) M1_4
      (leviAdMat K (-2) h) (leviAdMat K 1 h) (leviAdMat K 2 h)
      h123 (dirDeriv_adGradePolyMat K (-1) 2 1 ord 0 h x)
  · intro h x
    exact map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x M2_1 M2_2
      (leviAdMat K (-2) h) (leviAdMat K 0 h) (leviAdMat K 2 h)
      (dirDeriv_adGradePolyMat K (-2) 0 (-2) ord 0 h x)
      (dirDeriv_adGradePolyMat K (-2) 2 0 ord 0 h x)
  · rw [hPb, zero_mul]
    change (((M1_1 * M1_2 * M1_3 * M1_4).map (MvPolynomial.eval a)).submatrix e id).det *
      (((M2_1 * M2_2).map (MvPolynomial.eval b)).submatrix e id).det ≠ 0
    rw [hMPa, hMQb]
    exact mul_ne_zero (det_submatrix_ad4_ne_zero K W₁ hinj1) (det_submatrix_ad2_ne_zero K Y₂ hinj2)

/-- **Universal 5-Grading `n = 3` Obstruction (Determinant Pencil Kernel from `ad(Y₂)²`)**:
if `|c_i(γ)| ≤ 2`, `i* = i`, `ad(Y₂)² : 𝔤_2 → 𝔤_{-2}` is injective, and there exist
`W₁ ∈ 𝔤_{-1}`, `c : K`, and `y₀ ∈ 𝔤_2 \ {0}` with
`⁅Y₂, ⁅Y₂, y₀⁆⁆ + c • ⁅W₁, ⁅W₁, ⁅Y₂, y₀⁆⁆⁆ = 0`, then `G(K)` is NOT generically 3-transitive on
`G(K) / P_i(K)`. -/
theorem not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_pencil_ker [IsAlgClosed K]
    (D : DynkinType.ChevalleyDatum t ht) {i : Fin t.rank}
    (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    (hself : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i)
    (W₁ : gradeSubmodule t ht i (-1) K) (Y₂ : gradeSubmodule t ht i (-2) K) (c : K)
    (hinj2 : ∀ y : gradeSubmodule t ht i 2 K, ⁅Y₂.1, ⁅Y₂.1, y.1⁆⁆ = 0 → y = 0)
    (y₀ : gradeSubmodule t ht i 2 K) (hy₀ : y₀ ≠ 0)
    (hker : ⁅Y₂.1, ⁅Y₂.1, y₀.1⁆⁆ + c • ⁅W₁.1, ⁅W₁.1, ⁅Y₂.1, y₀.1⁆⁆⁆ = 0) :
    ¬ IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3 := by
  intro hgen
  let m := negRootCard t ht i
  let ord := negRootEquiv t ht i
  let M1_1 := adGradePolyMat K (-1) (-1) (-2) ord (0 : Fin 1)
  let M1_2 := adGradePolyMat K (-1) 0 (-1) ord (0 : Fin 1)
  let M2_1 := adGradePolyMat K (-2) 0 (-2) ord (0 : Fin 1)
  let M2_2 := adGradePolyMat K (-2) 2 0 ord (0 : Fin 1)
  let MP : Matrix (GradeIdx t ht i (-2)) (GradeIdx t ht i 2) (MvPolynomial (Fin 1 × Fin m) K) :=
    M2_1 * M2_2
  let MQ : Matrix (GradeIdx t ht i (-2)) (GradeIdx t ht i 2) (MvPolynomial (Fin 1 × Fin m) K) :=
    MP + MvPolynomial.C (σ := Fin 1 × Fin m) c • (M1_1 * M1_2 * M2_2)
  let e := gradeIdxNegEquiv t ht i 2
  have hMP_eq (h : leviSubalgebra t ht i K) (x : Fin 1 × Fin m → K) :
      MP.map (dirDeriv (leviVecField K ord h x) x) =
        leviAdMat K (-2) h * MP.map (MvPolynomial.eval x) -
          MP.map (MvPolynomial.eval x) * leviAdMat K 2 h :=
    map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x M2_1 M2_2
      (leviAdMat K (-2) h) (leviAdMat K 0 h) (leviAdMat K 2 h)
      (dirDeriv_adGradePolyMat K (-2) 0 (-2) ord 0 h x)
      (dirDeriv_adGradePolyMat K (-2) 2 0 ord 0 h x)
  obtain ⟨cₐ, hcₐ⟩ := (negUnipotentVec_bijective K ord).2
    ⟨Y₂.1, gradeSubmodule_le_negUnipotent K (by omega) Y₂.2⟩
  obtain ⟨c_b, hc_b⟩ := (negUnipotentVec_bijective K ord).2
    ⟨W₁.1 + Y₂.1, Submodule.add_mem _ (gradeSubmodule_le_negUnipotent K (by omega) W₁.2)
      (gradeSubmodule_le_negUnipotent K (by omega) Y₂.2)⟩
  let a : Fin 1 × Fin m → K := fun p ↦ cₐ p.2
  let b : Fin 1 × Fin m → K := fun p ↦ c_b p.2
  have hp2_a : gradeProj t ht i (-2) K (negUnipotentVec K ord (fun s ↦ a (0, s))).1 = Y₂ := by
    change gradeProj t ht i (-2) K (negUnipotentVec K ord cₐ).1 = Y₂
    rw [congrArg Subtype.val hcₐ]; exact gradeProj_apply_mem K i (-2) Y₂
  have hp1_a : gradeProj t ht i (-1) K (negUnipotentVec K ord (fun s ↦ a (0, s))).1 = 0 := by
    change gradeProj t ht i (-1) K (negUnipotentVec K ord cₐ).1 = 0
    rw [congrArg Subtype.val hcₐ]
    exact gradeProj_apply_mem_ne K i (by decide : (-2 : ℤ) ≠ -1) Y₂.2
  have hp1_b : gradeProj t ht i (-1) K (negUnipotentVec K ord (fun s ↦ b (0, s))).1 = W₁ := by
    change gradeProj t ht i (-1) K (negUnipotentVec K ord c_b).1 = W₁
    rw [congrArg Subtype.val hc_b, map_add, gradeProj_apply_mem K i (-1) W₁,
      gradeProj_apply_mem_ne K i (by decide : (-2 : ℤ) ≠ -1) Y₂.2, add_zero]
  have hp2_b : gradeProj t ht i (-2) K (negUnipotentVec K ord (fun s ↦ b (0, s))).1 = Y₂ := by
    change gradeProj t ht i (-2) K (negUnipotentVec K ord c_b).1 = Y₂
    rw [congrArg Subtype.val hc_b, map_add,
      gradeProj_apply_mem_ne K i (by decide : (-1 : ℤ) ≠ -2) W₁.2,
      gradeProj_apply_mem K i (-2) Y₂, zero_add]
  have hMPb : MP.map (MvPolynomial.eval b) =
      LinearMap.toMatrix (gradeBasis K i 2) (gradeBasis K i (-2))
        ((adGradeLinearMap K (-2) 0 (-2) Y₂).comp (adGradeLinearMap K (-2) 2 0 Y₂)) :=
    eval_adGradePolyMat_quadratic K ord b Y₂ hp2_b
  have hMQa : MQ.map (MvPolynomial.eval a) =
      LinearMap.toMatrix (gradeBasis K i 2) (gradeBasis K i (-2))
        ((adGradeLinearMap K (-2) 0 (-2) Y₂).comp (adGradeLinearMap K (-2) 2 0 Y₂)) := by
    have hsm : (MvPolynomial.C (σ := Fin 1 × Fin m) c • (M1_1 * M1_2 * M2_2)).map
        (MvPolynomial.eval a) = 0 := by
      ext p q
      have hM1 : M1_1.map (MvPolynomial.eval a) = 0 :=
        (eval_adGradePolyMat_eq K (-1) (-1) (-2) ord 0 a 0 hp1_a).trans (by
          ext p' q'; simp [LinearMap.toMatrix_apply, adGradeLinearMap])
      have hprod : (M1_1 * M1_2 * M2_2).map (MvPolynomial.eval a) = 0 :=
        (matrix_map_mul3 (MvPolynomial.eval a) M1_1 M1_2 M2_2 hM1 rfl rfl).trans (by
          rw [Matrix.zero_mul, Matrix.zero_mul])
      have h0 := congrFun (congrFun hprod p) q
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        MvPolynomial.eval_C, Matrix.zero_apply] at h0 ⊢
      rw [h0, mul_zero]
    have hadd : MQ.map (MvPolynomial.eval a) =
        MP.map (MvPolynomial.eval a) +
          (MvPolynomial.C (σ := Fin 1 × Fin m) c • (M1_1 * M1_2 * M2_2)).map
            (MvPolynomial.eval a) := by
      ext p q; simp [MQ, Matrix.map_apply]
    exact (hadd.trans (by rw [hsm, add_zero])).trans
      (eval_adGradePolyMat_quadratic K ord a Y₂ hp2_a)
  have hQb : ((MQ.map (MvPolynomial.eval b)).submatrix e id).det = 0 := by
    have hadd : MQ.map (MvPolynomial.eval b) =
        MP.map (MvPolynomial.eval b) +
          c • ((M1_1 * M1_2 * M2_2).map (MvPolynomial.eval b)) := by
      ext p q
      simp only [MQ, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, map_mul,
        MvPolynomial.eval_C, smul_eq_mul]
    have hMQb : MQ.map (MvPolynomial.eval b) =
        LinearMap.toMatrix (gradeBasis K i 2) (gradeBasis K i (-2))
          ((adGradeLinearMap K (-2) 0 (-2) Y₂).comp (adGradeLinearMap K (-2) 2 0 Y₂) +
            c • ((adGradeLinearMap K (-1) (-1) (-2) W₁).comp
              ((adGradeLinearMap K (-1) 0 (-1) W₁).comp
                (adGradeLinearMap K (-2) 2 0 Y₂)))) :=
      (hadd.trans (congrArg₂ (· + c • ·) hMPb
        (eval_adGradePolyMat_cubic K ord b W₁ Y₂ hp1_b hp2_b))).trans
        (toMatrix_add_smul_comp3 K (gradeBasis K i 2) (gradeBasis K i 0)
          (gradeBasis K i (-1)) (gradeBasis K i (-2)) c _ _ _ _)
    rw [hMQb]
    exact det_submatrix_eq_zero_of_exists_ker_poly K (gradeBasis K i 2) (gradeBasis K i (-2)) e _
      hy₀ (Subtype.ext hker)
  have hPb_ne : ((MP.map (MvPolynomial.eval b)).submatrix e id).det ≠ 0 := by
    rw [hMPb]; exact det_submatrix_ad2_ne_zero K Y₂ hinj2
  have hQa_ne : ((MQ.map (MvPolynomial.eval a)).submatrix e id).det ≠ 0 := by
    rw [hMQa]; exact det_submatrix_ad2_ne_zero K Y₂ hinj2
  refine false_of_fiveGrading_matPair K D h5 hself ord hgen MP MQ hMP_eq ?_ a b ?_
  · intro h x
    have h12 := map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x M1_1 M1_2
      (leviAdMat K (-2) h) (leviAdMat K (-1) h) (leviAdMat K 0 h)
      (dirDeriv_adGradePolyMat K (-1) (-1) (-2) ord 0 h x)
      (dirDeriv_adGradePolyMat K (-1) 0 (-1) ord 0 h x)
    have h122 := map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x (M1_1 * M1_2) M2_2
      (leviAdMat K (-2) h) (leviAdMat K 0 h) (leviAdMat K 2 h)
      h12 (dirDeriv_adGradePolyMat K (-2) 2 0 ord 0 h x)
    exact map_dirDeriv_add_smul_of_equivariant (leviVecField K ord h x) x c MP _
      (leviAdMat K (-2) h) (leviAdMat K 2 h) (hMP_eq h x) h122
  · change ((MP.map (MvPolynomial.eval a)).submatrix e id).det *
        ((MQ.map (MvPolynomial.eval b)).submatrix e id).det ≠
      ((MP.map (MvPolynomial.eval b)).submatrix e id).det *
        ((MQ.map (MvPolynomial.eval a)).submatrix e id).det
    rw [hQb, mul_zero]
    exact (mul_ne_zero hPb_ne hQa_ne).symm

/-- **Universal 5-Grading `n = 3` Obstruction (Determinant Pencil Kernel from `ad(W₁)⁴`)**:
if `|c_i(γ)| ≤ 2`, `i* = i`, `ad(W₁)⁴ : 𝔤_2 → 𝔤_{-2}` is injective, and there exist
`Y₂ ∈ 𝔤_{-2}`, `c : K`, and `y₀ ∈ 𝔤_2 \ {0}` with
`⁅W₁, ⁅W₁, ⁅W₁, ⁅W₁, y₀⁆⁆⁆⁆ + c • ⁅W₁, ⁅W₁, ⁅Y₂, y₀⁆⁆⁆ = 0`, then `G(K)` is NOT generically
3-transitive on `G(K) / P_i(K)`. (Covers cases such as `E_7` node 2 where `ad(Y₂)²` has rank 1.) -/
theorem not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_adW4_injective [IsAlgClosed K]
    (D : DynkinType.ChevalleyDatum t ht) {i : Fin t.rank}
    (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    (hself : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i)
    (W₁ : gradeSubmodule t ht i (-1) K) (Y₂ : gradeSubmodule t ht i (-2) K) (c : K)
    (hinj1 : ∀ y : gradeSubmodule t ht i 2 K,
      ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, y.1⁆⁆⁆⁆ = 0 → y = 0)
    (y₀ : gradeSubmodule t ht i 2 K) (hy₀ : y₀ ≠ 0)
    (hker : ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, y₀.1⁆⁆⁆⁆ + c • ⁅W₁.1, ⁅W₁.1, ⁅Y₂.1, y₀.1⁆⁆⁆ = 0) :
    ¬ IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3 := by
  intro hgen
  let m := negRootCard t ht i
  let ord := negRootEquiv t ht i
  let M1_1 := adGradePolyMat K (-1) (-1) (-2) ord (0 : Fin 1)
  let M1_2 := adGradePolyMat K (-1) 0 (-1) ord (0 : Fin 1)
  let M1_3 := adGradePolyMat K (-1) 1 0 ord (0 : Fin 1)
  let M1_4 := adGradePolyMat K (-1) 2 1 ord (0 : Fin 1)
  let M2_2 := adGradePolyMat K (-2) 2 0 ord (0 : Fin 1)
  let MP : Matrix (GradeIdx t ht i (-2)) (GradeIdx t ht i 2) (MvPolynomial (Fin 1 × Fin m) K) :=
    M1_1 * M1_2 * M1_3 * M1_4
  let MQ : Matrix (GradeIdx t ht i (-2)) (GradeIdx t ht i 2) (MvPolynomial (Fin 1 × Fin m) K) :=
    MP + MvPolynomial.C (σ := Fin 1 × Fin m) c • (M1_1 * M1_2 * M2_2)
  let e := gradeIdxNegEquiv t ht i 2
  have h12_eq (h : leviSubalgebra t ht i K) (x : Fin 1 × Fin m → K) :=
    map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x M1_1 M1_2
      (leviAdMat K (-2) h) (leviAdMat K (-1) h) (leviAdMat K 0 h)
      (dirDeriv_adGradePolyMat K (-1) (-1) (-2) ord 0 h x)
      (dirDeriv_adGradePolyMat K (-1) 0 (-1) ord 0 h x)
  have hMP_eq (h : leviSubalgebra t ht i K) (x : Fin 1 × Fin m → K) :
      MP.map (dirDeriv (leviVecField K ord h x) x) =
        leviAdMat K (-2) h * MP.map (MvPolynomial.eval x) -
          MP.map (MvPolynomial.eval x) * leviAdMat K 2 h := by
    have h123 := map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x (M1_1 * M1_2) M1_3
      (leviAdMat K (-2) h) (leviAdMat K 0 h) (leviAdMat K 1 h)
      (h12_eq h x) (dirDeriv_adGradePolyMat K (-1) 1 0 ord 0 h x)
    exact map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x (M1_1 * M1_2 * M1_3) M1_4
      (leviAdMat K (-2) h) (leviAdMat K 1 h) (leviAdMat K 2 h)
      h123 (dirDeriv_adGradePolyMat K (-1) 2 1 ord 0 h x)
  obtain ⟨cₐ, hcₐ⟩ := (negUnipotentVec_bijective K ord).2
    ⟨W₁.1, gradeSubmodule_le_negUnipotent K (by omega) W₁.2⟩
  obtain ⟨c_b, hc_b⟩ := (negUnipotentVec_bijective K ord).2
    ⟨W₁.1 + Y₂.1, Submodule.add_mem _ (gradeSubmodule_le_negUnipotent K (by omega) W₁.2)
      (gradeSubmodule_le_negUnipotent K (by omega) Y₂.2)⟩
  let a : Fin 1 × Fin m → K := fun p ↦ cₐ p.2
  let b : Fin 1 × Fin m → K := fun p ↦ c_b p.2
  have hp1_a : gradeProj t ht i (-1) K (negUnipotentVec K ord (fun s ↦ a (0, s))).1 = W₁ := by
    change gradeProj t ht i (-1) K (negUnipotentVec K ord cₐ).1 = W₁
    rw [congrArg Subtype.val hcₐ]; exact gradeProj_apply_mem K i (-1) W₁
  have hp2_a : gradeProj t ht i (-2) K (negUnipotentVec K ord (fun s ↦ a (0, s))).1 = 0 := by
    change gradeProj t ht i (-2) K (negUnipotentVec K ord cₐ).1 = 0
    rw [congrArg Subtype.val hcₐ]
    exact gradeProj_apply_mem_ne K i (by decide : (-1 : ℤ) ≠ -2) W₁.2
  have hp1_b : gradeProj t ht i (-1) K (negUnipotentVec K ord (fun s ↦ b (0, s))).1 = W₁ := by
    change gradeProj t ht i (-1) K (negUnipotentVec K ord c_b).1 = W₁
    rw [congrArg Subtype.val hc_b, map_add, gradeProj_apply_mem K i (-1) W₁,
      gradeProj_apply_mem_ne K i (by decide : (-2 : ℤ) ≠ -1) Y₂.2, add_zero]
  have hp2_b : gradeProj t ht i (-2) K (negUnipotentVec K ord (fun s ↦ b (0, s))).1 = Y₂ := by
    change gradeProj t ht i (-2) K (negUnipotentVec K ord c_b).1 = Y₂
    rw [congrArg Subtype.val hc_b, map_add,
      gradeProj_apply_mem_ne K i (by decide : (-1 : ℤ) ≠ -2) W₁.2,
      gradeProj_apply_mem K i (-2) Y₂, zero_add]
  have hMPa : MP.map (MvPolynomial.eval a) =
      LinearMap.toMatrix (gradeBasis K i 2) (gradeBasis K i (-2))
        (((adGradeLinearMap K (-1) (-1) (-2) W₁).comp
          (adGradeLinearMap K (-1) 0 (-1) W₁)).comp
          ((adGradeLinearMap K (-1) 1 0 W₁).comp
          (adGradeLinearMap K (-1) 2 1 W₁))) :=
    eval_adGradePolyMat_quartic K ord a W₁ hp1_a
  have hMPb : MP.map (MvPolynomial.eval b) =
      LinearMap.toMatrix (gradeBasis K i 2) (gradeBasis K i (-2))
        (((adGradeLinearMap K (-1) (-1) (-2) W₁).comp
          (adGradeLinearMap K (-1) 0 (-1) W₁)).comp
          ((adGradeLinearMap K (-1) 1 0 W₁).comp
          (adGradeLinearMap K (-1) 2 1 W₁))) :=
    eval_adGradePolyMat_quartic K ord b W₁ hp1_b
  have hMQa : MQ.map (MvPolynomial.eval a) = MP.map (MvPolynomial.eval a) := by
    have hsm : (MvPolynomial.C (σ := Fin 1 × Fin m) c • (M1_1 * M1_2 * M2_2)).map
        (MvPolynomial.eval a) = 0 := by
      ext p q
      have hM2 : M2_2.map (MvPolynomial.eval a) = 0 :=
        (eval_adGradePolyMat_eq K (-2) 2 0 ord 0 a 0 hp2_a).trans (by
          ext p' q'; simp [LinearMap.toMatrix_apply, adGradeLinearMap])
      have hprod : (M1_1 * M1_2 * M2_2).map (MvPolynomial.eval a) = 0 :=
        (matrix_map_mul3 (MvPolynomial.eval a) M1_1 M1_2 M2_2 rfl rfl hM2).trans
          (Matrix.mul_zero _)
      have h0 := congrFun (congrFun hprod p) q
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        MvPolynomial.eval_C, Matrix.zero_apply] at h0 ⊢
      rw [h0, mul_zero]
    have hadd : MQ.map (MvPolynomial.eval a) =
        MP.map (MvPolynomial.eval a) +
          (MvPolynomial.C (σ := Fin 1 × Fin m) c • (M1_1 * M1_2 * M2_2)).map
            (MvPolynomial.eval a) := by
      ext p q; simp only [MQ, Matrix.map_apply, Matrix.add_apply, map_add]
    rw [hadd, hsm, add_zero]
  have hQb : ((MQ.map (MvPolynomial.eval b)).submatrix e id).det = 0 := by
    have hadd : MQ.map (MvPolynomial.eval b) =
        MP.map (MvPolynomial.eval b) +
          c • ((M1_1 * M1_2 * M2_2).map (MvPolynomial.eval b)) := by
      ext p q
      simp only [MQ, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, map_mul,
        MvPolynomial.eval_C, smul_eq_mul]
    have hMQb : MQ.map (MvPolynomial.eval b) =
        LinearMap.toMatrix (gradeBasis K i 2) (gradeBasis K i (-2))
          ((((adGradeLinearMap K (-1) (-1) (-2) W₁).comp
            (adGradeLinearMap K (-1) 0 (-1) W₁)).comp
            ((adGradeLinearMap K (-1) 1 0 W₁).comp
            (adGradeLinearMap K (-1) 2 1 W₁))) +
            c • ((adGradeLinearMap K (-1) (-1) (-2) W₁).comp
              ((adGradeLinearMap K (-1) 0 (-1) W₁).comp
                (adGradeLinearMap K (-2) 2 0 Y₂)))) :=
      (hadd.trans (congrArg₂ (· + c • ·) hMPb
        (eval_adGradePolyMat_cubic K ord b W₁ Y₂ hp1_b hp2_b))).trans
        (toMatrix_add_smul_comp3 K (gradeBasis K i 2) (gradeBasis K i 0)
          (gradeBasis K i (-1)) (gradeBasis K i (-2)) c _ _ _ _)
    rw [hMQb]
    exact det_submatrix_eq_zero_of_exists_ker_poly K (gradeBasis K i 2) (gradeBasis K i (-2)) e _
      hy₀ (Subtype.ext hker)
  have hPb_ne : ((MP.map (MvPolynomial.eval b)).submatrix e id).det ≠ 0 := by
    rw [hMPb]; exact det_submatrix_ad4_ne_zero K W₁ hinj1
  have hQa_ne : ((MQ.map (MvPolynomial.eval a)).submatrix e id).det ≠ 0 := by
    rw [hMQa, hMPa]; exact det_submatrix_ad4_ne_zero K W₁ hinj1
  refine false_of_fiveGrading_matPair K D h5 hself ord hgen MP MQ hMP_eq ?_ a b ?_
  · intro h x
    have h122 := map_dirDeriv_mul_of_equivariant (leviVecField K ord h x) x (M1_1 * M1_2) M2_2
      (leviAdMat K (-2) h) (leviAdMat K 0 h) (leviAdMat K 2 h)
      (h12_eq h x) (dirDeriv_adGradePolyMat K (-2) 2 0 ord 0 h x)
    exact map_dirDeriv_add_smul_of_equivariant (leviVecField K ord h x) x c MP _
      (leviAdMat K (-2) h) (leviAdMat K 2 h) (hMP_eq h x) h122
  · change ((MP.map (MvPolynomial.eval a)).submatrix e id).det *
        ((MQ.map (MvPolynomial.eval b)).submatrix e id).det ≠
      ((MP.map (MvPolynomial.eval b)).submatrix e id).det *
        ((MQ.map (MvPolynomial.eval a)).submatrix e id).det
    rw [hQb, mul_zero]
    exact (mul_ne_zero hPb_ne hQa_ne).symm

end UniversalGradingObstructions

/-! ### Master Key Derivation Grading Lemma -/

section DerivationGrading

variable {t : DynkinType} {ht : t.Valid}
variable (K : Type u) [Field K] [CharZero K]

/-- Canonical grading operator on `K ⊗[ℚ] t.lieAlgebra ht` multiplying each root vector `e_γ` by
`(rootCoord t ht γ i : K)` and killing Cartan elements. -/
private noncomputable def gradeDerivOp (i : Fin t.rank) :
    (K ⊗[ℚ] t.lieAlgebra ht) →ₗ[K] (K ⊗[ℚ] t.lieAlgebra ht) :=
  let b := (chevalleyLieBasis t ht).baseChange K
  b.constr K fun idx ↦
    match idx with
    | .inl _ => 0
    | .inr γ => (rootCoord t ht γ i : K) • b (.inr γ)

private theorem gradeDerivOp_basis_inl (i : Fin t.rank) (j : Fin t.rank) :
    gradeDerivOp K i (((chevalleyLieBasis t ht).baseChange K) (.inl j)) = 0 := by
  simp only [gradeDerivOp, Module.Basis.constr_basis]

private theorem gradeDerivOp_basis_inr (i : Fin t.rank) (γ : Fin t.numRoots) :
    gradeDerivOp K i (((chevalleyLieBasis t ht).baseChange K) (.inr γ)) =
      (rootCoord t ht γ i : K) • ((chevalleyLieBasis t ht).baseChange K) (.inr γ) := by
  simp only [gradeDerivOp, Module.Basis.constr_basis]

private theorem gradeDerivOp_apply_mem {i : Fin t.rank} {k : ℤ}
    {x : K ⊗[ℚ] t.lieAlgebra ht} (hx : x ∈ gradeSubmodule t ht i k K) :
    gradeDerivOp K i x = (k : K) • x := by
  let b := (chevalleyLieBasis t ht).baseChange K
  obtain ⟨hinl, hinr⟩ := (mem_gradeSubmodule_iff K i k x).mp hx
  rw [← b.sum_repr x, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [map_smul]
  cases idx with
  | inl j =>
    rw [gradeDerivOp_basis_inl, smul_zero]
    by_cases hk : k = 0
    · simp [hk]
    · rw [hinl hk j, zero_smul, smul_zero]
  | inr γ =>
    rw [gradeDerivOp_basis_inr]
    by_cases heq : rootCoord t ht γ i = k
    · rw [heq, smul_comm]
    · rw [hinr γ heq, zero_smul, zero_smul, smul_zero]

private theorem gradeDerivOp_lie (i : Fin t.rank) (x y : K ⊗[ℚ] t.lieAlgebra ht) :
    gradeDerivOp K i ⁅x, y⁆ = ⁅gradeDerivOp K i x, y⁆ + ⁅x, gradeDerivOp K i y⁆ := by
  let b := (chevalleyLieBasis t ht).baseChange K
  have hbasis : ∀ p q : Fin t.rank ⊕ Fin t.numRoots,
      gradeDerivOp K i ⁅b p, b q⁆ =
        ⁅gradeDerivOp K i (b p), b q⁆ + ⁅b p, gradeDerivOp K i (b q)⁆ := by
    intro p q
    let deg : Fin t.rank ⊕ Fin t.numRoots → ℤ := fun
      | .inl _ => 0
      | .inr γ => rootCoord t ht γ i
    have hmem : ∀ r, b r ∈ gradeSubmodule t ht i (deg r) K := by
      rintro (j | γ)
      · have hbh : b (.inl j) = (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h j := by
          simp [b, Module.Basis.baseChange_apply]
        rw [hbh, mem_gradeSubmodule_iff]
        refine ⟨fun h0 ↦ absurd rfl h0, fun γ hγ ↦ ?_⟩
        rw [← hbh, b.repr_self, Finsupp.single_eq_of_ne (by simp)]
      · have hbe : b (.inr γ) = (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ := by
          simp [b, Module.Basis.baseChange_apply]
        rw [hbe]; exact one_tmul_chevalleySystem_mem_gradeSubmodule K rfl
    have hbr := lie_gradeSubmodule_mem K i (hmem p) (hmem q)
    rw [gradeDerivOp_apply_mem K hbr, gradeDerivOp_apply_mem K (hmem p),
      gradeDerivOp_apply_mem K (hmem q), smul_lie, lie_smul, Int.cast_add, add_smul]
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hbasis, smul_add]

/-- **Master Key Derivation Identification**: if a `K`-linear derivation `δ` on a Lie algebra `L`
matches the simple-root eigenvalues `(if j = i then ±1 else 0)` across a Lie equivalence
`φ : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ L`, then `δ (φ x) = φ (gradeDerivOp K i x)` everywhere. -/
private theorem deriv_apply_eq_map_gradeDerivOp {L : Type*} [LieRing L] [LieAlgebra K L]
    (φ : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ L) (i : Fin t.rank) (δ : L →ₗ[K] L)
    (hδ_lie : ∀ u v : L, δ ⁅u, v⁆ = ⁅δ u, v⁆ + ⁅u, δ v⁆)
    (he : ∀ j : Fin t.rank,
      δ (φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e j)) =
        (if j = i then (1 : K) else 0) • φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e j))
    (hf : ∀ j : Fin t.rank,
      δ (φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f j)) =
        (if j = i then (-1 : K) else 0) • φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f j))
    (x : K ⊗[ℚ] t.lieAlgebra ht) :
    δ (φ x) = φ (gradeDerivOp K i x) := by
  have hrat : ∀ y : t.lieAlgebra ht,
      δ (φ ((1 : K) ⊗ₜ[ℚ] y)) = φ (gradeDerivOp K i ((1 : K) ⊗ₜ[ℚ] y)) := by
    intro y
    have hy : y ∈ LieSubalgebra.lieSpan ℚ (t.lieAlgebra ht)
        (Set.range (t.lieBasis ht).e ∪ Set.range (t.lieBasis ht).f) := by
      rw [t.lieSpan_lieBasis_e_union_f_eq_top ht]; exact LieSubalgebra.mem_top y
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem z hz =>
      rcases hz with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hmem : ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e j) ∈
            gradeSubmodule t ht i (if j = i then 1 else 0) K := by
          rw [← t.chevalleySystem_simpleIndex ht j]
          exact one_tmul_chevalleySystem_mem_gradeSubmodule K (rootCoord_simpleIndex t ht j i)
        rw [gradeDerivOp_apply_mem K hmem, map_smul, he j]
        split_ifs <;> simp
      · let γneg := (t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht j) (t.simpleIndex ht j)
        have hcoord : rootCoord t ht γneg i = if j = i then -1 else 0 := by
          rw [rootCoord_reflectionPerm_self, rootCoord_simpleIndex]
          split_ifs <;> simp
        have hmem : ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f j) ∈
            gradeSubmodule t ht i (if j = i then -1 else 0) K := by
          rw [← t.chevalleySystem_reflectionPerm_simpleIndex ht j]
          exact one_tmul_chevalleySystem_mem_gradeSubmodule K hcoord
        rw [gradeDerivOp_apply_mem K hmem, map_smul, hf j]
        split_ifs <;> simp
    | zero => simp
    | add y₁ y₂ _ _ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | smul q y₁ _ h₁ =>
      have hsm : (1 : K) ⊗ₜ[ℚ] (q • y₁) = (algebraMap ℚ K q) • ((1 : K) ⊗ₜ[ℚ] y₁) := by
        rw [TensorProduct.tmul_smul, algebraMap_smul]
      rw [hsm, map_smul, map_smul, map_smul, map_smul, h₁]
    | lie y₁ y₂ _ _ h₁ h₂ =>
      have hbr : (1 : K) ⊗ₜ[ℚ] ⁅y₁, y₂⁆ =
          ⁅(1 : K) ⊗ₜ[ℚ] y₁, (1 : K) ⊗ₜ[ℚ] y₂⁆ := by
        simp [LieAlgebra.ExtendScalars.bracket_tmul]
      rw [hbr, LieEquiv.map_lie, hδ_lie, h₁, h₂, gradeDerivOp_lie, map_add,
        LieEquiv.map_lie, LieEquiv.map_lie]
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    have hsm : c ⊗ₜ[ℚ] y = c • ((1 : K) ⊗ₜ[ℚ] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsm, map_smul, map_smul, map_smul, map_smul, hrat y]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- **Master Key `gradeSubmodule` Characterization**: across any Lie equivalence `φ` and
matching derivation `δ`, `x ∈ 𝔤_k` iff `δ (φ x) = (k : K) • φ x`. -/
theorem mem_gradeSubmodule_iff_deriv {L : Type*} [LieRing L] [LieAlgebra K L]
    (φ : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ L) (i : Fin t.rank) (δ : L →ₗ[K] L)
    (hδ_lie : ∀ u v : L, δ ⁅u, v⁆ = ⁅δ u, v⁆ + ⁅u, δ v⁆)
    (he : ∀ j : Fin t.rank,
      δ (φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e j)) =
        (if j = i then (1 : K) else 0) • φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e j))
    (hf : ∀ j : Fin t.rank,
      δ (φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f j)) =
        (if j = i then (-1 : K) else 0) • φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f j))
    (k : ℤ) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ gradeSubmodule t ht i k K ↔ δ (φ x) = (k : K) • φ x := by
  rw [deriv_apply_eq_map_gradeDerivOp K φ i δ hδ_lie he hf x, ← map_smul]
  constructor
  · intro hx; rw [gradeDerivOp_apply_mem K hx]
  · intro heq
    have hg : gradeDerivOp K i x = (k : K) • x := φ.injective heq
    let b := (chevalleyLieBasis t ht).baseChange K
    rw [mem_gradeSubmodule_iff]
    have hrepr : ∀ idx, b.repr (gradeDerivOp K i x) idx = (k : K) * b.repr x idx := fun idx ↦ by
      rw [hg, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hcoeff : ∀ idx, b.repr (gradeDerivOp K i x) idx =
        match idx with
        | .inl _ => 0
        | .inr γ => (rootCoord t ht γ i : K) * b.repr x (.inr γ) := by
      intro idx
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single idx]
      · rw [map_smul]
        cases idx with
        | inl j => rw [gradeDerivOp_basis_inl, smul_zero, map_zero, Finsupp.zero_apply]
        | inr γ =>
          rw [gradeDerivOp_basis_inr, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
            smul_eq_mul, smul_eq_mul, b.repr_self, Finsupp.single_eq_same, mul_one, mul_comm]
      · intro idx' _ hne
        rw [map_smul]
        cases idx' with
        | inl j => rw [gradeDerivOp_basis_inl, smul_zero, map_zero, Finsupp.zero_apply]
        | inr γ =>
          rw [gradeDerivOp_basis_inr, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
            smul_eq_mul, smul_eq_mul, b.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero,
            mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ idx) hnot
    refine ⟨fun hk j ↦ ?_, fun γ hγ ↦ ?_⟩
    · have h0 := (hcoeff (.inl j)).symm.trans (hrepr (.inl j))
      have hkK : (k : K) ≠ 0 := by exact_mod_cast hk
      exact (mul_eq_zero.mp h0.symm).resolve_left hkK
    · have h0 := (hcoeff (.inr γ)).symm.trans (hrepr (.inr γ))
      dsimp only at h0
      have hsub : ((rootCoord t ht γ i : K) - (k : K)) * b.repr x (.inr γ) = 0 := by
        rw [sub_mul, h0, sub_self]
      have hneK : (rootCoord t ht γ i : K) - (k : K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hγ)
      exact (mul_eq_zero.mp hsub).resolve_left hneK

/-- **Master Key Levi Characterization**: across a Lie equivalence `φ` and a matching `K`-linear
derivation `δ`, `x ∈ leviSubalgebra t ht i K ↔ δ (φ x) = 0`. -/
theorem mem_leviSubalgebra_iff_deriv {L : Type*} [LieRing L] [LieAlgebra K L]
    (φ : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ L) (i : Fin t.rank) (δ : L →ₗ[K] L)
    (hδ_lie : ∀ u v : L, δ ⁅u, v⁆ = ⁅δ u, v⁆ + ⁅u, δ v⁆)
    (he : ∀ j : Fin t.rank,
      δ (φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e j)) =
        (if j = i then (1 : K) else 0) • φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e j))
    (hf : ∀ j : Fin t.rank,
      δ (φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f j)) =
        (if j = i then (-1 : K) else 0) • φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f j))
    (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ leviSubalgebra t ht i K ↔ δ (φ x) = 0 := by
  rw [mem_leviSubalgebra_iff_mem_gradeSubmodule_zero,
    mem_gradeSubmodule_iff_deriv K φ i δ hδ_lie he hf 0 x, Int.cast_zero, zero_smul]

/-- **Master Key Root-Coordinate Eigenvalue Bound**: across a Lie equivalence `φ` and a matching
`K`-linear derivation `δ`, every `rootCoord t ht γ i` is an eigenvalue of `δ` on `L`. -/
theorem exists_ne_zero_deriv_eq_rootCoord {L : Type*} [LieRing L] [LieAlgebra K L]
    (φ : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ L) (i : Fin t.rank) (δ : L →ₗ[K] L)
    (hδ_lie : ∀ u v : L, δ ⁅u, v⁆ = ⁅δ u, v⁆ + ⁅u, δ v⁆)
    (he : ∀ j : Fin t.rank,
      δ (φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e j)) =
        (if j = i then (1 : K) else 0) • φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e j))
    (hf : ∀ j : Fin t.rank,
      δ (φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f j)) =
        (if j = i then (-1 : K) else 0) • φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f j))
    (γ : Fin t.numRoots) :
    ∃ v : L, v ≠ 0 ∧ δ v = (rootCoord t ht γ i : K) • v := by
  let b := (chevalleyLieBasis t ht).baseChange K
  refine ⟨φ (b (.inr γ)),
    fun h0 ↦ b.ne_zero (.inr γ) (φ.injective (h0.trans (map_zero φ).symm)), ?_⟩
  have hbe : b (.inr γ) = (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ := by
    simp [b, Module.Basis.baseChange_apply]
  have hmem : b (.inr γ) ∈ gradeSubmodule t ht i (rootCoord t ht γ i) K := by
    rw [hbe]; exact one_tmul_chevalleySystem_mem_gradeSubmodule K rfl
  exact (mem_gradeSubmodule_iff_deriv K φ i δ hδ_lie he hf (rootCoord t ht γ i) _).mp hmem

/-- **Negative-Unipotent Dimension Formula**: if a `K`-submodule `negSub` of `L` corresponds to
`negUnipotentSubmodule t ht ({i}ᶜ) K` across a Lie equivalence `φ`, then its `K`-rank equals
`Nat.card {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)}`. -/
theorem card_not_mem_parabolicRoots_eq_finrank_of_equiv {L : Type*} [LieRing L] [LieAlgebra K L]
    (φ : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ L) (i : Fin t.rank)
    (negSub : Submodule K L)
    (hmem : ∀ x : K ⊗[ℚ] t.lieAlgebra ht,
      x ∈ negUnipotentSubmodule t ht ({i}ᶜ) K ↔ φ x ∈ negSub) :
    Nat.card {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)} =
      Module.finrank K negSub := by
  let _ : DecidablePred (fun γ : Fin t.numRoots ↦ γ ∉ parabolicRoots t ht ({i}ᶜ)) :=
    Classical.decPred _
  let m := Fintype.card {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)}
  let ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)} :=
    (Fintype.equivFin _).symm
  let e1 : (Fin m → K) ≃ₗ[K] negUnipotentSubmodule t ht ({i}ᶜ) K :=
    LinearEquiv.ofBijective
      { toFun := negUnipotentVec K ord
        map_add' := fun c₁ c₂ ↦ Subtype.ext (by
          simp only [negUnipotentVec_val, Submodule.coe_add, Pi.add_apply, add_smul,
            Finset.sum_add_distrib])
        map_smul' := fun a c ↦ Subtype.ext (by
          simp only [negUnipotentVec_val, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Finset.smul_sum, smul_smul]) }
      (negUnipotentVec_bijective K ord)
  let e2 : negUnipotentSubmodule t ht ({i}ᶜ) K ≃ₗ[K] negSub :=
    { toFun := fun u ↦ ⟨φ u.1, (hmem u.1).mp u.2⟩
      invFun := fun v ↦ ⟨φ.symm v.1, (hmem (φ.symm v.1)).mpr (by simp [v.2])⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (φ.apply_symm_apply v.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul φ _ _) }
  rw [Nat.card_eq_fintype_card, ← (e1.trans e2).finrank_eq, Module.finrank_fin_fun]

end DerivationGrading

/-! ### Universal Opposition Lemma -/

section UniversalOpposition

/-- The opposition involution `-w₀` transported to Bourbaki simple-root indices `Fin t.rank`. -/
noncomputable def oppositionDynkinPerm (t : DynkinType) (ht : t.Valid) :
    Equiv.Perm (Fin t.rank) :=
  (t.simpleSupportEquiv ht).trans
    ((TauCeti.oppositionPerm (t.rationalRootSystem ht) (t.rationalBase ht)).trans
      (t.simpleSupportEquiv ht).symm)

/-- The opposition permutation `oppositionDynkinPerm t ht` is an involution on `Fin t.rank`. -/
@[simp]
theorem oppositionDynkinPerm_involutive (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    oppositionDynkinPerm t ht (oppositionDynkinPerm t ht i) = i := by
  simp [oppositionDynkinPerm]

/-- The opposition involution preserves `t.cartanMatrix` and hence lies in `t.diagramSymmetry`. -/
theorem oppositionDynkinPerm_mem_diagramSymmetry (t : DynkinType) (ht : t.Valid) :
    oppositionDynkinPerm t ht ∈ t.diagramSymmetry := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let e := t.simpleSupportEquiv ht
  rw [mem_diagramSymmetry_iff]
  intro j k
  rw [← cartanMatrix_rationalBase t ht, ← cartanMatrix_rationalBase t ht]
  apply Int.cast_injective (α := ℚ)
  change algebraMap ℤ ℚ (b.cartanMatrixIn ℤ (e (oppositionDynkinPerm t ht j))
      (e (oppositionDynkinPerm t ht k))) =
    algebraMap ℤ ℚ (b.cartanMatrixIn ℤ (e j) (e k))
  rw [RootPairing.Base.algebraMap_cartanMatrixIn_apply,
    RootPairing.Base.algebraMap_cartanMatrixIn_apply]
  have hej : (e (oppositionDynkinPerm t ht j) : Fin t.numRoots) =
      TauCeti.opposition P b (e j) := by
    simp [oppositionDynkinPerm, e, P, b]
  have hek : (e (oppositionDynkinPerm t ht k) : Fin t.numRoots) =
      TauCeti.opposition P b (e k) := by
    simp [oppositionDynkinPerm, e, P, b]
  change P.coroot' (e (oppositionDynkinPerm t ht k) : Fin t.numRoots)
      (P.root (e (oppositionDynkinPerm t ht j) : Fin t.numRoots)) =
    P.coroot' (e k : Fin t.numRoots) (P.root (e j : Fin t.numRoots))
  rw [hej, hek, TauCeti.coroot'_opposition, TauCeti.root_opposition, smul_neg, map_neg, neg_neg,
    TauCeti.smul_smul_longestElement]

/-- **Universal Opposition Root-Coordinate Formula**: `w₀` negates simple-root coordinates up to
the opposition diagram involution `oppositionDynkinPerm t ht`. -/
theorem rootCoord_longestRootPerm_eq_neg_opposition (t : DynkinType) (ht : t.Valid)
    (γ : Fin t.numRoots) (i : Fin t.rank) :
    rootCoord t ht (longestRootPerm t ht γ) i =
      -rootCoord t ht γ (oppositionDynkinPerm t ht i) := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let σ := oppositionDynkinPerm t ht
  refine rootCoord_eq_of_root_eq_sum t ht (f := fun j ↦ -rootCoord t ht γ (σ j)) ?_ i
  change P.root (longestRootPerm t ht γ) = _
  have hw0 : P.root (longestRootPerm t ht γ) = TauCeti.longestElement P b • P.root γ := by
    rw [longestRootPerm_apply]
    exact (RootPairing.weylGroup_apply_root P (TauCeti.longestElement P b) γ).symm
  rw [hw0, root_eq_sum_rootCoord t ht γ, Finset.smul_sum]
  refine (Fintype.sum_equiv σ _ _ fun k ↦ ?_).trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
  rw [smul_comm]
  have hσk : TauCeti.opposition P b (t.simpleIndex ht k) = t.simpleIndex ht (σ k) := by
    rw [← DynkinType.coe_simpleSupportEquiv, ← DynkinType.coe_simpleSupportEquiv]
    simp [σ, oppositionDynkinPerm, P, b]
  have hact : TauCeti.longestElement P b • P.root (t.simpleIndex ht k) =
      -P.root (t.simpleIndex ht (σ k)) := by
    have h := TauCeti.root_opposition P b (t.simpleIndex ht k)
    rw [hσk] at h
    exact (neg_eq_iff_eq_neg.mpr h).symm
  rw [hact, smul_neg, ← neg_smul, oppositionDynkinPerm_involutive]
  norm_cast

/-- Whenever every diagram symmetry of `t` fixes node `i`, the longest element negates the `i`-th
simple-root coordinate of every root (`i* = i`). -/
theorem rootCoord_longestRootPerm_self_of_forall_diagramSymmetry (t : DynkinType) (ht : t.Valid)
    {i : Fin t.rank} (hfix : ∀ σ ∈ t.diagramSymmetry, σ i = i) (γ : Fin t.numRoots) :
    rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i := by
  rw [rootCoord_longestRootPerm_eq_neg_opposition,
    hfix _ (oppositionDynkinPerm_mem_diagramSymmetry t ht)]

end UniversalOpposition

end TauCeti.PopovProof
