module

public import PaperLib.Geometry.Manifold.LieAlgebroid.Morphism

import PaperLib.Algebra.LieRinehartAlgebra.DeRham

/-!
# Lie Algebroid Chevalley–Eilenberg Cochains, Differentials, and Cohomology Pullbacks

This module develops low-degree Chevalley–Eilenberg cochains `Ω¹(A)`, `Ω²(A)`, `Ω³(A)` and
differentials `d_A^0`, `d_A^1`, `d_A^2` for a Lie algebroid `A → M`, proves the complex laws
`d_A^1 ∘ d_A^0 = 0` and `d_A^2 ∘ d_A^1 = 0` via the Lie–Rinehart de Rham differential, defines
zeroth and first cohomology `H⁰(A)` and `H¹(A)`, and proves contravariant functoriality of
pullbacks along base-preserving Lie algebroid morphisms.

## Main declarations

* `TauCeti.LieAlgebroid.OneCochain`, `TwoCochain`, `ThreeCochain`: low-degree Chevalley–Eilenberg
  cochain spaces.
* `TauCeti.LieAlgebroid.ceDiff0`, `ceDiff1`, `ceDiff2`, `ceDiff1_comp_ceDiff0`,
  `ceDiff1_ceDiff0`, `ceDiff2_comp_ceDiff1`, `ceDiff2_ceDiff1`: Chevalley–Eilenberg differentials
  and square-zero complex laws.
* `TauCeti.LieAlgebroid.Cohomology0`, `Cohomology1`: zeroth and first Lie algebroid cohomology.
* `TauCeti.LieAlgebroid.Hom.pullbackOneCochain`, `Hom.pullbackCohomology0`,
  `Hom.pullbackCohomology1`, `Hom.pullbackCohomology0_id`, `Hom.pullbackCohomology1_id`,
  `Hom.pullbackCohomology0_comp`, and `Hom.pullbackCohomology1_comp`: contravariant cohomology
  pullbacks and functoriality.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff LieRinehartAlgebra

namespace TauCeti

namespace LieAlgebroid

/-! ### Chevalley–Eilenberg cochains, differentials, and cohomology pullbacks -/

section ChevalleyEilenbergAndPullback

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {V₁ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {V₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {V₃ : M → Type*}
  [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃]

section ChevalleyEilenberg

/-- Degree-one Chevalley–Eilenberg cochains `Ω¹(A) = Hom_{C^∞(M, ℝ)}(Γ(V₁), C^∞(M, ℝ))`. -/
abbrev OneCochain (A : LieAlgebroid I F₁ V₁) :=
  A.Sections →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯

/-- Degree-two Chevalley–Eilenberg cochains `Ω²(A)`: alternating `C^∞(M, ℝ)`-bilinear maps on
`Γ(V₁)` valued in `C^∞(M, ℝ)`. -/
abbrev TwoCochain (A : LieAlgebroid I F₁ V₁) :=
  A.Sections [⋀^Fin 2]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯

/-- Degree-three Chevalley–Eilenberg cochains `Ω³(A)`: alternating `C^∞(M, ℝ)`-trilinear maps on
`Γ(V₁)` valued in `C^∞(M, ℝ)`. -/
abbrev ThreeCochain (A : LieAlgebroid I F₁ V₁) :=
  A.Sections [⋀^Fin 3]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯

/-- Zeroth Chevalley–Eilenberg differential `d_A^0 : C^∞(M, ℝ) →ₗ[ℝ] Ω¹(A)`,
`(d_A^0 f)(a) = ρ_A(a) f`. -/
def ceDiff0 (A : LieAlgebroid I F₁ V₁) : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] OneCochain A where
  toFun f :=
    { toFun s := A.anchorDeriv (A.sectionsEquiv s) f
      map_add' _ _ := by simp [map_add]
      map_smul' _ _ := by simp [map_smul] }
  map_add' _ _ := by ext s x; simp
  map_smul' _ _ := by ext s x; simp

/-- Evaluation formula `(d_A^0 f)(s) = ρ_A(s) f` for the zeroth Chevalley–Eilenberg differential. -/
@[simp] theorem ceDiff0_apply (A : LieAlgebroid I F₁ V₁) (f : C^∞⟮I, M; ℝ⟯) (s : A.Sections) :
    A.ceDiff0 f s = A.anchorDeriv (A.sectionsEquiv s) f := (rfl)

private theorem sections_lie_smul_left (A : LieAlgebroid I F₁ V₁) (f : C^∞⟮I, M; ℝ⟯)
    (x y : A.Sections) : ⁅f • x, y⁆ = f • ⁅x, y⁆ - A.anchorDeriv (A.sectionsEquiv y) f • x :=
  A.sectionsEquiv.injective <| by
    rw [A.sectionsEquiv_lie, map_smul, A.bracket_smul_left, map_sub, map_smul, map_smul,
      A.sectionsEquiv_lie]

private theorem sections_lie_smul_right (A : LieAlgebroid I F₁ V₁) (f : C^∞⟮I, M; ℝ⟯)
    (x y : A.Sections) : ⁅x, f • y⁆ = f • ⁅x, y⁆ + A.anchorDeriv (A.sectionsEquiv x) f • y :=
  A.sectionsEquiv.injective <| by
    rw [A.sectionsEquiv_lie, map_smul, A.bracket_smul_right, map_add, map_smul, map_smul,
      A.sectionsEquiv_lie]

/-- First Chevalley–Eilenberg differential `d_A^1 : Ω¹(A) →ₗ[ℝ] Ω²(A)`,
`(d_A^1 θ)(a, b) = ρ_A(a)(θ b) - ρ_A(b)(θ a) - θ([a, b])`. -/
def ceDiff1 (A : LieAlgebroid I F₁ V₁) : OneCochain A →ₗ[ℝ] TwoCochain A where
  toFun θ :=
    { toMultilinearMap := MultilinearMap.mk'
        (fun v ↦ A.anchorDeriv (A.sectionsEquiv (v 0)) (θ (v 1)) -
          A.anchorDeriv (A.sectionsEquiv (v 1)) (θ (v 0)) - θ ⁅v 0, v 1⁆)
        (fun v i s t ↦ by
          fin_cases i <;>
            · simp only [Fin.zero_eta, Fin.mk_one, Function.update_self, Function.update_of_ne,
                ne_eq, Fin.reduceEq, not_false_eq_true, map_add, A.anchorDeriv_add_left,
                A.anchorDeriv_add_right, add_lie, lie_add]
              abel_nf)
        (fun v i f s ↦ by
          fin_cases i <;>
            · simp only [Fin.zero_eta, Fin.mk_one, Function.update_self, Function.update_of_ne,
                ne_eq, Fin.reduceEq, not_false_eq_true, map_smul, A.anchorDeriv_smul_left,
                A.anchorDeriv_mul_right, A.sections_lie_smul_left, A.sections_lie_smul_right,
                map_sub, map_add, RingHom.id_apply, smul_eq_mul]
              ring)
      map_eq_zero_of_eq' v i j hv hij := by
        change A.anchorDeriv (A.sectionsEquiv (v 0)) (θ (v 1)) -
          A.anchorDeriv (A.sectionsEquiv (v 1)) (θ (v 0)) - θ ⁅v 0, v 1⁆ = 0
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hv hij
        all_goals first | exact absurd rfl hij | rw [hv, lie_self, map_zero, sub_self, sub_zero] }
  map_add' _ _ := by
    ext v x; simp only [AlternatingMap.coe_mk, MultilinearMap.mk'_apply, LinearMap.add_apply,
      A.anchorDeriv_add_right, _root_.add_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_add,
      Pi.sub_apply, Pi.add_apply]; ring
  map_smul' c θ := by
    ext v x
    have hc (s : A.Sections) : (c • θ) s = c • θ s := rfl
    simp only [AlternatingMap.coe_mk, MultilinearMap.mk'_apply, hc, A.anchorDeriv_const_smul_right,
      RingHom.id_apply, _root_.smul_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Evaluation formula for the first Chevalley–Eilenberg differential `A.ceDiff1`. -/
@[simp]
theorem ceDiff1_apply (A : LieAlgebroid I F₁ V₁) (θ : OneCochain A) (v : Fin 2 → A.Sections) :
    A.ceDiff1 θ v =
      A.anchorDeriv (A.sectionsEquiv (v 0)) (θ (v 1)) -
        A.anchorDeriv (A.sectionsEquiv (v 1)) (θ (v 0)) - θ ⁅v 0, v 1⁆ := (rfl)

private def ceDiff2Raw (A : LieAlgebroid I F₁ V₁) (η : TwoCochain A)
    (a b c : A.Sections) : C^∞⟮I, M; ℝ⟯ :=
  A.anchorDeriv (A.sectionsEquiv a) (η ![b, c]) -
    A.anchorDeriv (A.sectionsEquiv b) (η ![a, c]) +
    A.anchorDeriv (A.sectionsEquiv c) (η ![a, b]) -
    η ![⁅a, b⁆, c] + η ![⁅a, c⁆, b] - η ![⁅b, c⁆, a]

/-- Second Chevalley–Eilenberg differential `d_A^2 : Ω²(A) →ₗ[ℝ] Ω³(A)` defined by Koszul's
six-term formula. -/
def ceDiff2 (A : LieAlgebroid I F₁ V₁) : TwoCochain A →ₗ[ℝ] ThreeCochain A where
  toFun η :=
    have hswap (x y : A.Sections) : η ![x, y] = -η ![y, x] := by
      simpa only [show (![y, x] ∘ Equiv.swap (0 : Fin 2) 1) = ![x, y] from
        (FinVec.etaExpand_eq _).symm] using η.map_swap ![y, x] (by decide : (0 : Fin 2) ≠ 1)
    have hneg0 (x y : A.Sections) : η ![-x, y] = -η ![x, y] := by
      simpa using η.map_vecCons_smul ![y] (-1 : C^∞⟮I, M; ℝ⟯) x
    have hneg (a : Cₛ^∞⟮I; F₁, V₁⟯) (f : C^∞⟮I, M; ℝ⟯) :
        A.anchorDeriv a (-f) = -A.anchorDeriv a f :=
      eq_neg_of_add_eq_zero_left <| by
        rw [← A.anchorDeriv_add_right, neg_add_cancel, A.anchorDeriv_zero_right]
    have hskew12 (a b c : A.Sections) : ceDiff2Raw A η a b c = -ceDiff2Raw A η b a c := by
      simp only [ceDiff2Raw]; rw [hswap b a, hneg, ← lie_skew a b, hneg0]; abel_nf
    have hskew23 (a b c : A.Sections) : ceDiff2Raw A η a b c = -ceDiff2Raw A η a c b := by
      simp only [ceDiff2Raw]; rw [hswap c b, hneg, ← lie_skew b c, hneg0]; abel_nf
    have hadd0 (a₁ a₂ b c : A.Sections) :
        ceDiff2Raw A η (a₁ + a₂) b c = ceDiff2Raw A η a₁ b c + ceDiff2Raw A η a₂ b c := by
      simp only [ceDiff2Raw]
      rw [hswap ⁅b, c⁆ (a₁ + a₂), hswap ⁅b, c⁆ a₁, hswap ⁅b, c⁆ a₂]
      simp only [map_add, A.anchorDeriv_add_left, A.anchorDeriv_add_right, add_lie,
        η.map_vecCons_add]; abel_nf
    have hadd1 (a b₁ b₂ c : A.Sections) :
        ceDiff2Raw A η a (b₁ + b₂) c = ceDiff2Raw A η a b₁ c + ceDiff2Raw A η a b₂ c := by
      rw [hskew12, hadd0, neg_add, ← hskew12 a, ← hskew12 a]
    have hsmul0 (f : C^∞⟮I, M; ℝ⟯) (a b c : A.Sections) :
        ceDiff2Raw A η (f • a) b c = f * ceDiff2Raw A η a b c := by
      simp only [ceDiff2Raw]
      rw [hswap ⁅b, c⁆ (f • a), hswap ⁅b, c⁆ a, A.sections_lie_smul_left f a b,
        A.sections_lie_smul_left f a c, sub_eq_add_neg (f • ⁅a, b⁆), sub_eq_add_neg (f • ⁅a, c⁆)]
      simp only [map_smul, A.anchorDeriv_smul_left, A.anchorDeriv_mul_right, η.map_vecCons_add,
        hneg0, η.map_vecCons_smul, smul_eq_mul]; ring
    have hsmul1 (f : C^∞⟮I, M; ℝ⟯) (a b c : A.Sections) :
        ceDiff2Raw A η a (f • b) c = f * ceDiff2Raw A η a b c := by
      rw [hskew12, hsmul0, ← mul_neg, ← hskew12]
    have hself01 (a b : A.Sections) : ceDiff2Raw A η a a b = 0 := by
      have hself : η ![a, a] = 0 := η.map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (by decide)
      have hzero0 : η ![0, b] = 0 := by simpa using η.map_vecCons_smul ![b] (0 : C^∞⟮I, M; ℝ⟯) a
      simp only [ceDiff2Raw, hself, A.anchorDeriv_zero_right, lie_self, hzero0]; abel_nf
    { toMultilinearMap := MultilinearMap.mk' (fun v ↦ ceDiff2Raw A η (v 0) (v 1) (v 2))
        (fun v i s t ↦ by
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
              Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
          · exact hadd0 s t (v 1) (v 2)
          · exact hadd1 (v 0) s t (v 2)
          · rw [hskew23, hadd1, neg_add, ← hskew23 (v 0), ← hskew23 (v 0)])
        (fun v i f s ↦ by
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
              Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, RingHom.id_apply,
              smul_eq_mul]
          · exact hsmul0 f s (v 1) (v 2)
          · exact hsmul1 f (v 0) s (v 2)
          · rw [hskew23, hsmul1, ← mul_neg, ← hskew23])
      map_eq_zero_of_eq' v i j hv hij := by
        change ceDiff2Raw A η (v 0) (v 1) (v 2) = 0
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hv hij
        · exact absurd rfl hij
        · rw [hv]; exact hself01 _ _
        · rw [hv, hskew23, hself01, neg_zero]
        · rw [← hv]; exact hself01 _ _
        · exact absurd rfl hij
        · rw [hv, hskew12, hskew23, hself01, neg_zero, neg_zero]
        · rw [← hv, hskew23, hself01, neg_zero]
        · rw [← hv, hskew12, hskew23, hself01, neg_zero, neg_zero]
        · exact absurd rfl hij }
  map_add' _ _ := by
    ext v x; simp only [AlternatingMap.coe_mk, MultilinearMap.mk'_apply, ceDiff2Raw,
      _root_.add_apply, A.anchorDeriv_add_right, ContMDiffMap.coe_sub, ContMDiffMap.coe_add,
      Pi.sub_apply, Pi.add_apply]; ring
  map_smul' c η := by
    ext v x; simp only [AlternatingMap.coe_mk, MultilinearMap.mk'_apply, ceDiff2Raw,
      _root_.smul_apply, A.anchorDeriv_const_smul_right, RingHom.id_apply, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring

/-- Evaluation formula for the second Chevalley–Eilenberg differential `A.ceDiff2`. -/
@[simp]
theorem ceDiff2_apply (A : LieAlgebroid I F₁ V₁) (η : TwoCochain A) (v : Fin 3 → A.Sections) :
    A.ceDiff2 η v =
      A.anchorDeriv (A.sectionsEquiv (v 0)) (η ![v 1, v 2]) -
        A.anchorDeriv (A.sectionsEquiv (v 1)) (η ![v 0, v 2]) +
        A.anchorDeriv (A.sectionsEquiv (v 2)) (η ![v 0, v 1]) -
        η ![⁅v 0, v 1⁆, v 2] + η ![⁅v 0, v 2⁆, v 1] - η ![⁅v 1, v 2⁆, v 0] := (rfl)

/-- Zeroth Lie algebroid cohomology `H⁰(A) = ker(d_A^0)`. -/
abbrev Cohomology0 (A : LieAlgebroid I F₁ V₁) : Type _ := LinearMap.ker A.ceDiff0

/-- First Lie algebroid cohomology `H¹(A) = ker(d_A^1) / im(d_A^0)`. -/
abbrev Cohomology1 (A : LieAlgebroid I F₁ V₁) : Type _ :=
  (LinearMap.ker A.ceDiff1 : Submodule ℝ (OneCochain A)) ⧸
    Submodule.comap (LinearMap.ker A.ceDiff1 : Submodule ℝ (OneCochain A)).subtype
      (LinearMap.range A.ceDiff0)

section ComplexLaws

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ I]

private theorem ofSubsingleton_ceDiff0_eq_deRhamDeriv (A : LieAlgebroid I F₁ V₁)
    (f : C^∞⟮I, M; ℝ⟯) :
    AlternatingMap.ofSubsingleton C^∞⟮I, M; ℝ⟯ A.Sections C^∞⟮I, M; ℝ⟯ (0 : Fin 1) (A.ceDiff0 f) =
      LieRinehartAlgebra.deRhamDeriv ℝ C^∞⟮I, M; ℝ⟯ A.Sections C^∞⟮I, M; ℝ⟯ 0
        (AlternatingMap.constOfIsEmpty C^∞⟮I, M; ℝ⟯ A.Sections (Fin 0) f) :=
  AlternatingMap.ext fun _ ↦ by rw [LieRinehartAlgebra.deRhamDeriv_zero_apply]; rfl

private theorem ceDiff1_eq_deRhamDeriv (A : LieAlgebroid I F₁ V₁) (θ : OneCochain A) :
    A.ceDiff1 θ =
      LieRinehartAlgebra.deRhamDeriv ℝ C^∞⟮I, M; ℝ⟯ A.Sections C^∞⟮I, M; ℝ⟯ 1
        (AlternatingMap.ofSubsingleton C^∞⟮I, M; ℝ⟯ A.Sections C^∞⟮I, M; ℝ⟯ (0 : Fin 1) θ) := by
  refine AlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, LieRinehartAlgebra.deRhamDeriv_one_apply]
  rfl

private theorem ceDiff2_eq_deRhamDeriv (A : LieAlgebroid I F₁ V₁) (η : TwoCochain A) :
    A.ceDiff2 η =
      LieRinehartAlgebra.deRhamDeriv ℝ C^∞⟮I, M; ℝ⟯ A.Sections C^∞⟮I, M; ℝ⟯ 2 η := by
  refine AlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0, v 1, v 2] := (FinVec.etaExpand_eq v).symm
  rw [hv, LieRinehartAlgebra.deRhamDeriv_def, LieRinehartAlgebra.Connection.extDeriv_two_apply]
  rfl

/-- On a smooth vector bundle over a finite-dimensional Hausdorff manifold, `d_A^1 ∘ d_A^0 = 0`. -/
@[simp] theorem ceDiff1_comp_ceDiff0 (A : LieAlgebroid I F₁ V₁) : A.ceDiff1.comp A.ceDiff0 = 0 :=
  LinearMap.ext fun f ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, A.ceDiff1_eq_deRhamDeriv,
      A.ofSubsingleton_ceDiff0_eq_deRhamDeriv, LieRinehartAlgebra.deRhamDeriv_deRhamDeriv]

/-- Evaluation form of `d_A^1(d_A^0 f) = 0`. -/
@[simp] theorem ceDiff1_ceDiff0 (A : LieAlgebroid I F₁ V₁) (f : C^∞⟮I, M; ℝ⟯) :
    A.ceDiff1 (A.ceDiff0 f) = 0 := congr($(A.ceDiff1_comp_ceDiff0) f)

/-- On a smooth vector bundle over a finite-dimensional Hausdorff manifold, `d_A^2 ∘ d_A^1 = 0`. -/
@[simp] theorem ceDiff2_comp_ceDiff1 (A : LieAlgebroid I F₁ V₁) : A.ceDiff2.comp A.ceDiff1 = 0 :=
  LinearMap.ext fun θ ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, A.ceDiff2_eq_deRhamDeriv,
      A.ceDiff1_eq_deRhamDeriv, LieRinehartAlgebra.deRhamDeriv_deRhamDeriv]

/-- Evaluation form of `d_A^2(d_A^1 θ) = 0`. -/
@[simp] theorem ceDiff2_ceDiff1 (A : LieAlgebroid I F₁ V₁) (θ : OneCochain A) :
    A.ceDiff2 (A.ceDiff1 θ) = 0 := congr($(A.ceDiff2_comp_ceDiff1) θ)

end ComplexLaws

end ChevalleyEilenberg

section PullbackCohomology

namespace Hom

section OneTwoPullback

variable [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂}

/-- Contravariant pullback of degree-one Chevalley–Eilenberg cochains along `Φ : A₁ → A₂`. -/
def pullbackOneCochain (Φ : A₁.Hom A₂) : OneCochain A₂ →ₗ[C^∞⟮I, M; ℝ⟯] OneCochain A₁ where
  toFun θ :=
    { toFun s := θ (Φ.toLieHom s)
      map_add' _ _ := by simp
      map_smul' f s := by
        have hsm : Φ.toLieHom (f • s) = f • Φ.toLieHom s := A₂.sectionsEquiv.injective <| by
          rw [Φ.sectionsEquiv_toLieHom, map_smul, map_smul, map_smul, Φ.sectionsEquiv_toLieHom]
        rw [hsm, map_smul, RingHom.id_apply] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation formula `(Φ^* θ)(s) = θ(Φ s)` for the pullback of a degree-one cochain. -/
@[simp] theorem pullbackOneCochain_apply (Φ : A₁.Hom A₂) (θ : OneCochain A₂) (s : A₁.Sections) :
    Φ.pullbackOneCochain θ s = θ (Φ.toLieHom s) := (rfl)

/-- Pulling back `d_{A₂}^0 f` along `Φ : A₁ → A₂` yields `d_{A₁}^0 f`. -/
@[simp] theorem pullbackOneCochain_ceDiff0 (Φ : A₁.Hom A₂) (f : C^∞⟮I, M; ℝ⟯) :
    Φ.pullbackOneCochain (A₂.ceDiff0 f) = A₁.ceDiff0 f := by
  ext s x
  simp only [pullbackOneCochain_apply, ceDiff0_apply, Φ.sectionsEquiv_toLieHom,
    Φ.anchorDeriv_mapSection]

/-- Pulling back a degree-one Chevalley–Eilenberg cochain commutes with `ceDiff1`. -/
theorem ceDiff1_pullbackOneCochain (Φ : A₁.Hom A₂) (θ : OneCochain A₂)
    (v : Fin 2 → A₁.Sections) :
    A₁.ceDiff1 (Φ.pullbackOneCochain θ) v = A₂.ceDiff1 θ (Φ.toLieHom ∘ v) := by
  simp [Φ.sectionsEquiv_toLieHom]

/-- Contravariant linear pullback `Φ^* : H⁰(A₂) →ₗ[ℝ] H⁰(A₁)` induced by a base-preserving
Lie algebroid morphism `Φ : A₁ → A₂`. -/
def pullbackCohomology0 (Φ : A₁.Hom A₂) : Cohomology0 A₂ →ₗ[ℝ] Cohomology0 A₁ where
  toFun f := ⟨f.1, by
    rw [LinearMap.mem_ker, ← Φ.pullbackOneCochain_ceDiff0 f.1, LinearMap.mem_ker.1 f.2, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The underlying smooth function of `Φ.pullbackCohomology0 f` is unchanged. -/
@[simp] theorem pullbackCohomology0_coe (Φ : A₁.Hom A₂) (f : Cohomology0 A₂) :
    (Φ.pullbackCohomology0 f).1 = f.1 := (rfl)

/-- Contravariant linear pullback `Φ^* : H¹(A₂) →ₗ[ℝ] H¹(A₁)` induced by a base-preserving
Lie algebroid morphism `Φ : A₁ → A₂`. -/
def pullbackCohomology1 (Φ : A₁.Hom A₂) : Cohomology1 A₂ →ₗ[ℝ] Cohomology1 A₁ :=
  Submodule.mapQ
    (Submodule.comap (LinearMap.ker A₂.ceDiff1 : Submodule ℝ (OneCochain A₂)).subtype
      (LinearMap.range A₂.ceDiff0))
    (Submodule.comap (LinearMap.ker A₁.ceDiff1 : Submodule ℝ (OneCochain A₁)).subtype
      (LinearMap.range A₁.ceDiff0))
    ({ toFun θ := ⟨Φ.pullbackOneCochain θ.1, LinearMap.mem_ker.2 <| AlternatingMap.ext fun v ↦ by
         rw [Φ.ceDiff1_pullbackOneCochain, LinearMap.mem_ker.1 θ.2]; rfl⟩
       map_add' _ _ := rfl
       map_smul' c θ := Subtype.ext <| LinearMap.ext fun s ↦
         congr($(LinearMapClass.map_smul_of_tower Φ.pullbackOneCochain c θ.1) s) } :
      (LinearMap.ker A₂.ceDiff1 : Submodule ℝ (OneCochain A₂)) →ₗ[ℝ]
        (LinearMap.ker A₁.ceDiff1 : Submodule ℝ (OneCochain A₁)))
    (by
      rintro ⟨θ, _⟩ ⟨f, hf⟩
      exact ⟨f, (Φ.pullbackOneCochain_ceDiff0 f).symm.trans (congrArg _ hf)⟩)

/-- Action of `Φ.pullbackCohomology1` on the cohomology class of a `1`-cocycle `θ`. -/
@[simp] theorem pullbackCohomology1_mk (Φ : A₁.Hom A₂)
    (θ : (LinearMap.ker A₂.ceDiff1 : Submodule ℝ (OneCochain A₂))) :
    Φ.pullbackCohomology1 (Submodule.Quotient.mk θ) =
      Submodule.Quotient.mk (⟨Φ.pullbackOneCochain θ.1, LinearMap.mem_ker.2 <|
        AlternatingMap.ext fun v ↦ by
          rw [Φ.ceDiff1_pullbackOneCochain, LinearMap.mem_ker.1 θ.2]; rfl⟩ :
        (LinearMap.ker A₁.ceDiff1 : Submodule ℝ (OneCochain A₁))) := (rfl)

end OneTwoPullback

section PullbackId

variable [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]

/-- Identity functoriality `(id_A)^* = id` on `H⁰(A)`. -/
@[simp] theorem pullbackCohomology0_id (A : LieAlgebroid I F₁ V₁) :
    (Hom.id A).pullbackCohomology0 = LinearMap.id := by ext; rfl

/-- Identity functoriality `(id_A)^* = id` on `H¹(A)`. -/
@[simp] theorem pullbackCohomology1_id (A : LieAlgebroid I F₁ V₁) :
    (Hom.id A).pullbackCohomology1 = LinearMap.id := by
  ext ⟨θ, hθ⟩
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, pullbackCohomology1_mk, LinearMap.id_apply]
  congr 1; apply Subtype.ext; ext s x
  simp [show (Hom.id A).toLieHom s = s from A.sectionsEquiv.injective (by simp)]

end PullbackId

section PullbackComp

variable [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
  {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂} {A₃ : LieAlgebroid I F₃ V₃}

/-- Contravariant composition law `(Ψ ∘ Φ)^* = Φ^* ∘ Ψ^*` on `H⁰`. -/
@[simp] theorem pullbackCohomology0_comp (Ψ : A₂.Hom A₃) (Φ : A₁.Hom A₂) :
    (Ψ.comp Φ).pullbackCohomology0 = Φ.pullbackCohomology0.comp Ψ.pullbackCohomology0 := by
  ext; rfl

/-- Contravariant composition law `(Ψ ∘ Φ)^* = Φ^* ∘ Ψ^*` on `H¹`. -/
@[simp] theorem pullbackCohomology1_comp (Ψ : A₂.Hom A₃) (Φ : A₁.Hom A₂) :
    (Ψ.comp Φ).pullbackCohomology1 = Φ.pullbackCohomology1.comp Ψ.pullbackCohomology1 := by
  ext ⟨θ, hθ⟩
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, pullbackCohomology1_mk]
  congr 1; apply Subtype.ext; ext s x
  simp [show (Ψ.comp Φ).toLieHom s = Ψ.toLieHom (Φ.toLieHom s) from
    A₃.sectionsEquiv.injective (by simp)]

end PullbackComp

end Hom

end PullbackCohomology

end ChevalleyEilenbergAndPullback

end LieAlgebroid

end TauCeti

end
