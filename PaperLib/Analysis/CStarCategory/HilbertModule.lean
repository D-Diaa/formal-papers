module

public import PaperLib.Analysis.CStarCategory.Basic

import TauCeti.Analysis.Normed.Module.CohenFactorization.Bimodule

/-!
# Right Hilbert Modules over $C^*$-Categories

This module develops the theory of (large and small) right Hilbert modules over a possibly
non-unital $C^*$-category `A : CStarCategory.{u, v}`: pre-Hilbert norm construction from
$C^*$-category-valued inner products, boundedness of the right action, unitality of the action when
`A` has identities, module Cauchy–Schwarz inequalities, closed Hilbert submodules and their
complete lattice structure, explicit topological-closure descriptions of generated submodules,
uniqueness of continuous natural maps on generating families, small-generated right Hilbert modules,
representable modules, density of inner-product actions, convergence along endomorphism approximate
units, Cohen–Hewitt module factorization, and non-vacuity and sharpness witnesses.

## Main declarations

* `CStarCategory.preInner_comp_le`, `CStarCategory.norm_preInner_le`,
  `CStarCategory.normedSpaceCoreOfInner`, `CStarCategory.LargeRightHilbertModule`,
  `CStarCategory.LargeRightHilbertModule.ofInner`
* `CStarCategory.LargeRightHilbertModule.act_idObj`,
  `CStarCategory.LargeRightHilbertModule.norm_act_le`,
  `CStarCategory.LargeRightHilbertModule.actCLM`,
  `CStarCategory.LargeRightHilbertModule.inner_comp_inner_le`,
  `CStarCategory.LargeRightHilbertModule.norm_inner_le`,
  `CStarCategory.LargeRightHilbertModule.innerSL`
* `CStarCategory.HilbertSubmodule`,
  `CStarCategory.HilbertSubmodule.toLargeRightHilbertModule`,
  `CStarCategory.LargeRightHilbertModule.generatedSubmodule`,
  `CStarCategory.LargeRightHilbertModule.generatedSpan`,
  `CStarCategory.LargeRightHilbertModule.generatedSubmodule_sub_eq_topologicalClosure`,
  `CStarCategory.LargeRightHilbertModule.eq_on_of_eq_on_gen`
* `CStarCategory.LargeRightHilbertModule.IsSmallGenerated`,
  `CStarCategory.LargeRightHilbertModule.isSmallGenerated_of_small`,
  `CStarCategory.LargeRightHilbertModule.isSmallGenerated_of_small_obj`,
  `CStarCategory.RightHilbertModule`, `CStarCategory.RightHilbertModule.GenIdx`,
  `CStarCategory.repLargeModule`, `CStarCategory.repModule`
* `CStarCategory.LargeRightHilbertModule.dense_span_act_inner`,
  `CStarCategory.LargeRightHilbertModule.exists_act_eq_close`,
  `CStarCategory.LargeRightHilbertModule.exists_act_eq`,
  `CStarCategory.LargeRightHilbertModule.tendsto_act_approxUnit`
* `CStarCategory.isSmallGenerated_repModule_complex`,
  `CStarCategory.isSmallGenerated_repModule_zeroAtInfty_nat`,
  `CStarCategory.not_isSmallGenerated_discrete_type`
-/

@[expose] public section

namespace CStarCategory

open Filter Topology

universe u v

/-! ### Algebraic Cauchy–Schwarz and pre-Hilbert norm construction -/

section PreHilbert

/-- For a positive `CStarCategory`-valued sesquilinear form compatible with a right action (not
assumed definite), `inner f f = 0` forces `inner e f = 0` for all `e`. -/
theorem preInner_eq_zero_of_self_right {A : CStarCategory.{u, v}} {carrier : A.Obj → Type*}
    [∀ x, AddCommGroup (carrier x)] [∀ x, Module ℂ (carrier x)]
    (act : ∀ {x y : A.Obj}, carrier y → A.Hom x y → carrier x)
    (inner : ∀ {x y : A.Obj}, carrier y → carrier x → A.Hom x y)
    (inner_add_right : ∀ {x y} (e : carrier y) (f₁ f₂ : carrier x),
      inner e (f₁ + f₂) = inner e f₁ + inner e f₂)
    (inner_smul_right : ∀ {x y} (c : ℂ) (e : carrier y) (f : carrier x),
      inner e (c • f) = c • inner e f)
    (inner_symm : ∀ {x y} (e : carrier y) (f : carrier x), inner e f = A.starHom (inner f e))
    (inner_act_right : ∀ {w x y} (e : carrier y) (f : carrier x) (g : A.Hom w x),
      inner e (act f g) = A.comp (inner e f) g)
    (inner_self_nonneg : ∀ {x} (f : carrier x), 0 ≤ inner f f)
    {x y : A.Obj} (e : carrier y) {f : carrier x} (hf : inner f f = 0) :
    inner e f = 0 := by
  have h_smul_l : ∀ {u w : A.Obj} (c : ℂ) (a' : carrier w) (b' : carrier u),
      inner (c • a') b' = star c • inner a' b' := fun c a' b' ↦ by
    rw [inner_symm, inner_smul_right, A.starHom_smul, ← inner_symm]
  have h_sub_r : ∀ {u w : A.Obj} (a' : carrier w) (b₁ b₂ : carrier u),
      inner a' (b₁ - b₂) = inner a' b₁ - inner a' b₂ := fun a' b₁ b₂ ↦ by
    rw [sub_eq_add_neg, inner_add_right, ← neg_one_smul ℂ b₂, inner_smul_right, neg_one_smul,
      ← sub_eq_add_neg]
  have h_sub_l : ∀ {u w : A.Obj} (a₁ a₂ : carrier w) (b' : carrier u),
      inner (a₁ - a₂) b' = inner a₁ b' - inner a₂ b' := fun a₁ a₂ b' ↦ by
    rw [inner_symm, h_sub_r, A.starHom_sub, ← inner_symm, ← inner_symm]
  have h_act_l : ∀ {w u z : A.Obj} (a' : carrier z) (b' : carrier u) (g : A.Hom w z),
      inner (act a' g) b' = A.comp (A.starHom g) (inner a' b') := fun a' b' g ↦ by
    rw [inner_symm, inner_act_right, A.starHom_comp, ← inner_symm]
  set c : A.Hom y y := A.comp (inner e f) (A.starHom (inner e f)) with hc
  have hc_nonneg : 0 ≤ c := A.comp_star_self_nonneg (inner e f)
  have hbound : ∀ t : ℝ, 0 ≤ t → (2 * t) * ‖c‖ ≤ ‖inner e e‖ := fun t ht ↦ by
    set a : A.Hom y x := (t : ℂ) • inner f e with ha
    have hsa : A.starHom a = (t : ℂ) • inner e f := by
      rw [ha, A.starHom_smul, Complex.star_def, Complex.conj_ofReal, ← inner_symm]
    have hexp : inner (act f a - e) (act f a - e) = inner e e - (2 * t) • c := by
      rw [h_sub_l, h_sub_r, h_sub_r, h_act_l, inner_act_right, h_act_l, inner_act_right, hf,
        A.zero_comp, A.comp_zero, hsa, ha, A.smul_comp, A.comp_smul, inner_symm f e, ← hc,
        Complex.coe_smul, two_mul, add_smul]
      abel
    have hle : (2 * t) • c ≤ inner e e :=
      sub_nonneg.mp (hexp ▸ inner_self_nonneg (act f a - e))
    have hnorm :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (smul_nonneg (by positivity) hc_nonneg)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hnorm
  by_contra hef
  have hc_ne : c ≠ 0 := fun hc0 ↦ hef (A.comp_star_self_eq_zero_iff.mp hc0)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have ht_pos : 0 ≤ (‖inner e e‖ + 1) / (2 * ‖c‖) := by positivity
  have hbad := hbound ((‖inner e e‖ + 1) / (2 * ‖c‖)) ht_pos
  have hcancel : 2 * ((‖inner e e‖ + 1) / (2 * ‖c‖)) * ‖c‖ = ‖inner e e‖ + 1 := by
    rw [mul_right_comm, mul_comm _ ‖c‖, mul_div_cancel₀ _ (by positivity)]
  linarith

/-- Algebraic $C^*$-valued Cauchy–Schwarz inequality for a positive `CStarCategory`-valued
sesquilinear form (not assumed definite). -/
theorem preInner_comp_le {A : CStarCategory.{u, v}} {carrier : A.Obj → Type*}
    [∀ x, AddCommGroup (carrier x)] [∀ x, Module ℂ (carrier x)]
    (act : ∀ {x y : A.Obj}, carrier y → A.Hom x y → carrier x)
    (inner : ∀ {x y : A.Obj}, carrier y → carrier x → A.Hom x y)
    (inner_add_right : ∀ {x y} (e : carrier y) (f₁ f₂ : carrier x),
      inner e (f₁ + f₂) = inner e f₁ + inner e f₂)
    (inner_smul_right : ∀ {x y} (c : ℂ) (e : carrier y) (f : carrier x),
      inner e (c • f) = c • inner e f)
    (inner_symm : ∀ {x y} (e : carrier y) (f : carrier x), inner e f = A.starHom (inner f e))
    (inner_act_right : ∀ {w x y} (e : carrier y) (f : carrier x) (g : A.Hom w x),
      inner e (act f g) = A.comp (inner e f) g)
    (inner_self_nonneg : ∀ {x} (f : carrier x), 0 ≤ inner f f)
    {x y : A.Obj} (e : carrier y) (f : carrier x) :
    A.comp (inner e f) (inner f e) ≤ ‖inner f f‖ • inner e e := by
  have h_smul_l : ∀ {u w : A.Obj} (c : ℂ) (a' : carrier w) (b' : carrier u),
      inner (c • a') b' = star c • inner a' b' := fun c a' b' ↦ by
    rw [inner_symm, inner_smul_right, A.starHom_smul, ← inner_symm]
  have h_sub_r : ∀ {u w : A.Obj} (a' : carrier w) (b₁ b₂ : carrier u),
      inner a' (b₁ - b₂) = inner a' b₁ - inner a' b₂ := fun a' b₁ b₂ ↦ by
    rw [sub_eq_add_neg, inner_add_right, ← neg_one_smul ℂ b₂, inner_smul_right, neg_one_smul,
      ← sub_eq_add_neg]
  have h_sub_l : ∀ {u w : A.Obj} (a₁ a₂ : carrier w) (b' : carrier u),
      inner (a₁ - a₂) b' = inner a₁ b' - inner a₂ b' := fun a₁ a₂ b' ↦ by
    rw [inner_symm, h_sub_r, A.starHom_sub, ← inner_symm, ← inner_symm]
  have h_act_l : ∀ {w u z : A.Obj} (a' : carrier z) (b' : carrier u) (g : A.Hom w z),
      inner (act a' g) b' = A.comp (A.starHom g) (inner a' b') := fun a' b' g ↦ by
    rw [inner_symm, inner_act_right, A.starHom_comp, ← inner_symm]
  by_cases hf : inner f f = 0
  · have hef0 : inner e f = 0 :=
      preInner_eq_zero_of_self_right act inner inner_add_right inner_smul_right inner_symm
        inner_act_right inner_self_nonneg e hf
    simp [hf, hef0]
  · set r : ℝ := ‖inner f f‖
    have hr : 0 < r := norm_pos_iff.mpr hf
    set a : A.Hom y x := inner f e
    have hsa : A.starHom a = inner e f := (inner_symm e f).symm
    have hexp : inner (act f a - (r : ℂ) • e) (act f a - (r : ℂ) • e) =
        A.comp (A.starHom a) (A.comp (inner f f) a) - r • A.comp (A.starHom a) (inner f e) -
          r • A.comp (inner e f) a + r • (r • inner e e) := by
      rw [h_sub_l, h_sub_r, h_sub_r, h_act_l, inner_act_right, h_act_l, inner_act_right,
        h_smul_l, inner_smul_right, h_smul_l, inner_smul_right, A.smul_comp, A.comp_smul,
        Complex.star_def, Complex.conj_ofReal, Complex.coe_smul, Complex.coe_smul]
      abel
    have hconj := A.star_comp_mul_comp_le_norm_smul a (inner_self_nonneg f)
    have hineq : 0 ≤ r • (r • inner e e - A.comp (inner e f) (inner f e)) := by
      rw [smul_sub]
      calc (0 : A.Hom y y)
          ≤ inner (act f a - (r : ℂ) • e) (act f a - (r : ℂ) • e) := inner_self_nonneg _
        _ = A.comp (A.starHom a) (A.comp (inner f f) a) - r • A.comp (A.starHom a) (inner f e) -
              r • A.comp (inner e f) a + r • (r • inner e e) := hexp
        _ ≤ r • A.comp (A.starHom a) a - r • A.comp (A.starHom a) (inner f e) -
              r • A.comp (inner e f) a + r • (r • inner e e) := by gcongr
        _ = r • (r • inner e e) - r • A.comp (inner e f) (inner f e) := by
            simp only [a, hsa]
            abel
    have hpos : 0 ≤ r • inner e e - A.comp (inner e f) (inner f e) := by
      have hmul := smul_nonneg (inv_pos.mpr hr).le hineq
      rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hmul
    exact sub_nonneg.mp hpos

/-- Real-valued pre-Hilbert Cauchy–Schwarz inequality `‖inner e f‖ ≤ √‖inner e e‖ * √‖inner f f‖`
for a positive `CStarCategory`-valued sesquilinear form (not assumed definite). -/
theorem norm_preInner_le {A : CStarCategory.{u, v}} {carrier : A.Obj → Type*}
    [∀ x, AddCommGroup (carrier x)] [∀ x, Module ℂ (carrier x)]
    (act : ∀ {x y : A.Obj}, carrier y → A.Hom x y → carrier x)
    (inner : ∀ {x y : A.Obj}, carrier y → carrier x → A.Hom x y)
    (inner_add_right : ∀ {x y} (e : carrier y) (f₁ f₂ : carrier x),
      inner e (f₁ + f₂) = inner e f₁ + inner e f₂)
    (inner_smul_right : ∀ {x y} (c : ℂ) (e : carrier y) (f : carrier x),
      inner e (c • f) = c • inner e f)
    (inner_symm : ∀ {x y} (e : carrier y) (f : carrier x), inner e f = A.starHom (inner f e))
    (inner_act_right : ∀ {w x y} (e : carrier y) (f : carrier x) (g : A.Hom w x),
      inner e (act f g) = A.comp (inner e f) g)
    (inner_self_nonneg : ∀ {x} (f : carrier x), 0 ≤ inner f f)
    {x y : A.Obj} (e : carrier y) (f : carrier x) :
    ‖inner e f‖ ≤ √‖inner e e‖ * √‖inner f f‖ := by
  have hsq : ‖inner e f‖ ^ 2 ≤ (√‖inner e e‖ * √‖inner f f‖) ^ 2 := by
    calc ‖inner e f‖ ^ 2
        = ‖A.comp (inner e f) (A.starHom (inner e f))‖ := (A.norm_comp_star_self _).symm
      _ = ‖A.comp (inner e f) (inner f e)‖ := by rw [← inner_symm f e]
      _ ≤ ‖‖inner f f‖ • inner e e‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg
          (preInner_comp_le act inner inner_add_right inner_smul_right inner_symm
            inner_act_right inner_self_nonneg e f)
          (by rw [inner_symm f e]; exact A.comp_star_self_nonneg (inner e f))
      _ = ‖inner f f‖ * ‖inner e e‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      _ = (√‖inner e e‖ * √‖inner f f‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _), mul_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Construct `NormedSpace.Core ℂ (carrier x)` from a `CStarCategory`-valued sesquilinear inner
product whose norm satisfies `‖f‖ = √‖inner f f‖`. -/
theorem normedSpaceCoreOfInner {A : CStarCategory.{u, v}} {carrier : A.Obj → Type*}
    [∀ x, AddCommGroup (carrier x)] [∀ x, Module ℂ (carrier x)] [∀ x, Norm (carrier x)]
    (act : ∀ {x y : A.Obj}, carrier y → A.Hom x y → carrier x)
    (inner : ∀ {x y : A.Obj}, carrier y → carrier x → A.Hom x y)
    (inner_add_right : ∀ {x y} (e : carrier y) (f₁ f₂ : carrier x),
      inner e (f₁ + f₂) = inner e f₁ + inner e f₂)
    (inner_smul_right : ∀ {x y} (c : ℂ) (e : carrier y) (f : carrier x),
      inner e (c • f) = c • inner e f)
    (inner_symm : ∀ {x y} (e : carrier y) (f : carrier x), inner e f = A.starHom (inner f e))
    (inner_act_right : ∀ {w x y} (e : carrier y) (f : carrier x) (g : A.Hom w x),
      inner e (act f g) = A.comp (inner e f) g)
    (inner_self_nonneg : ∀ {x} (f : carrier x), 0 ≤ inner f f)
    (inner_self_eq_zero : ∀ {x} (f : carrier x), inner f f = 0 → f = 0)
    (norm_eq_sqrt : ∀ {x} (f : carrier x), ‖f‖ = √‖inner f f‖) (x : A.Obj) :
    NormedSpace.Core ℂ (carrier x) where
  norm_nonneg f := by rw [norm_eq_sqrt]; positivity
  norm_eq_zero_iff f := by
    rw [norm_eq_sqrt, Real.sqrt_eq_zero (norm_nonneg _), norm_eq_zero]
    refine ⟨inner_self_eq_zero f, fun h ↦ ?_⟩
    subst h
    have hs := inner_smul_right 0 (0 : carrier x) (0 : carrier x)
    rwa [show (0 : ℂ) • (0 : carrier x) = 0 from zero_smul _ _, zero_smul] at hs
  norm_smul c f := by
    have h_smul_l : inner (c • f) (c • f) = star c • inner f (c • f) := by
      rw [inner_symm, inner_smul_right, A.starHom_smul, ← inner_symm]
    rw [norm_eq_sqrt, norm_eq_sqrt, h_smul_l, inner_smul_right, smul_smul, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.coe_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖c‖), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  norm_triangle e f := by
    have h_add_l : ∀ a₁ a₂ b : carrier x, inner (a₁ + a₂) b = inner a₁ b + inner a₂ b :=
      fun a₁ a₂ b ↦ by rw [inner_symm, inner_add_right, A.starHom_add, ← inner_symm, ← inner_symm]
    have h_le : ‖inner (e + f) (e + f)‖ ≤ (‖e‖ + ‖f‖) ^ 2 := by
      rw [inner_add_right, h_add_l, h_add_l]
      calc ‖inner e e + inner f e + (inner e f + inner f f)‖
          ≤ ‖inner e e + inner f e‖ + ‖inner e f + inner f f‖ := norm_add_le _ _
        _ ≤ (‖inner e e‖ + ‖inner f e‖) + (‖inner e f‖ + ‖inner f f‖) := by
            gcongr <;> exact norm_add_le _ _
        _ ≤ ‖inner e e‖ + √‖inner f f‖ * √‖inner e e‖ +
              (√‖inner e e‖ * √‖inner f f‖ + ‖inner f f‖) := by
            gcongr
            · exact norm_preInner_le act inner inner_add_right inner_smul_right inner_symm
                inner_act_right inner_self_nonneg f e
            · exact norm_preInner_le act inner inner_add_right inner_smul_right inner_symm
                inner_act_right inner_self_nonneg e f
        _ = (‖e‖ + ‖f‖) ^ 2 := by
            rw [norm_eq_sqrt e, norm_eq_sqrt f, add_pow_two, Real.sq_sqrt (norm_nonneg _),
              Real.sq_sqrt (norm_nonneg _)]
            ring
    rw [norm_eq_sqrt (e + f)]
    exact (Real.sqrt_le_sqrt h_le).trans_eq
      (Real.sqrt_sq (by rw [norm_eq_sqrt, norm_eq_sqrt]; positivity))

end PreHilbert

/-! ### Large right Hilbert modules -/

/-- A *large right Hilbert `A`-module* over a $C^*$-category `A` is a contravariant
$\mathbb{C}$-linear Banach-space-valued functor equipped with `A.Hom x y`-valued inner products
satisfying conjugate symmetry, compatibility with the right `A`-action, positivity, definiteness,
and the Hilbert $C^*$-module norm identity `‖f‖ ^ 2 = ‖inner f f‖`. -/
structure LargeRightHilbertModule.{u', v'} (A : CStarCategory.{u', v'}) where
  /-- Component Banach space at each object `x : A.Obj`. -/
  carrier : A.Obj → Type v'
  /-- Each component is a normed additive commutative group. -/
  [instNormedAddCommGroup : ∀ x, NormedAddCommGroup (carrier x)]
  /-- Each component is a complex normed vector space. -/
  [instNormedSpace : ∀ x, NormedSpace ℂ (carrier x)]
  /-- Each component is complete. -/
  [instCompleteSpace : ∀ x, CompleteSpace (carrier x)]
  /-- Contravariant right action of `A`-morphisms on module components. -/
  act : ∀ {x y : A.Obj}, carrier y → A.Hom x y → carrier x
  /-- Additivity of `act` in the module argument. -/
  act_add_left : ∀ {x y : A.Obj} (e₁ e₂ : carrier y) (a : A.Hom x y),
    act (e₁ + e₂) a = act e₁ a + act e₂ a
  /-- Complex linearity of `act` in the module argument. -/
  act_smul_left : ∀ {x y : A.Obj} (c : ℂ) (e : carrier y) (a : A.Hom x y),
    act (c • e) a = c • act e a
  /-- Additivity of `act` in the morphism argument. -/
  act_add_right : ∀ {x y : A.Obj} (e : carrier y) (a₁ a₂ : A.Hom x y),
    act e (a₁ + a₂) = act e a₁ + act e a₂
  /-- Complex linearity of `act` in the morphism argument. -/
  act_smul_right : ∀ {x y : A.Obj} (c : ℂ) (e : carrier y) (a : A.Hom x y),
    act e (c • a) = c • act e a
  /-- Contravariant functoriality `act (act e f) g = act e (A.comp f g)`. -/
  act_comp : ∀ {w x y : A.Obj} (e : carrier y) (f : A.Hom x y) (g : A.Hom w x),
    act (act e f) g = act e (A.comp f g)
  /-- `A.Hom x y`-valued inner product `carrier y × carrier x → A.Hom x y`. -/
  inner : ∀ {x y : A.Obj}, carrier y → carrier x → A.Hom x y
  /-- Additivity of `inner` in the second argument. -/
  inner_add_right : ∀ {x y : A.Obj} (e : carrier y) (f₁ f₂ : carrier x),
    inner e (f₁ + f₂) = inner e f₁ + inner e f₂
  /-- Complex linearity of `inner` in the second argument. -/
  inner_smul_right : ∀ {x y : A.Obj} (c : ℂ) (e : carrier y) (f : carrier x),
    inner e (c • f) = c • inner e f
  /-- Conjugate symmetry `inner e f = A.starHom (inner f e)`. -/
  inner_symm : ∀ {x y : A.Obj} (e : carrier y) (f : carrier x), inner e f = A.starHom (inner f e)
  /-- Compatibility `inner e (act f g) = A.comp (inner e f) g`. -/
  inner_act_right : ∀ {w x y : A.Obj} (e : carrier y) (f : carrier x) (g : A.Hom w x),
    inner e (act f g) = A.comp (inner e f) g
  /-- Positivity `0 ≤ inner f f` in `A.Hom x x`. -/
  inner_self_nonneg : ∀ {x : A.Obj} (f : carrier x), 0 ≤ inner f f
  /-- Definiteness `inner f f = 0 → f = 0`. -/
  inner_self_eq_zero : ∀ {x : A.Obj} (f : carrier x), inner f f = 0 → f = 0
  /-- Compatibility of the norm with the inner product: `‖f‖ ^ 2 = ‖inner f f‖`. -/
  norm_sq_eq : ∀ {x : A.Obj} (f : carrier x), ‖f‖ ^ 2 = ‖inner f f‖

attribute [instance] LargeRightHilbertModule.instNormedAddCommGroup
  LargeRightHilbertModule.instNormedSpace LargeRightHilbertModule.instCompleteSpace

attribute [simp, grind =]
  LargeRightHilbertModule.act_add_left
  LargeRightHilbertModule.act_smul_left
  LargeRightHilbertModule.act_add_right
  LargeRightHilbertModule.act_smul_right
  LargeRightHilbertModule.inner_add_right
  LargeRightHilbertModule.inner_smul_right
  LargeRightHilbertModule.inner_act_right

namespace LargeRightHilbertModule

section OfInner

variable {A : CStarCategory.{u, v}} (carrier : A.Obj → Type v)
  [∀ x, AddCommGroup (carrier x)] [∀ x, Module ℂ (carrier x)] [∀ x, Norm (carrier x)]
  (act : ∀ {x y : A.Obj}, carrier y → A.Hom x y → carrier x)
  (act_add_left : ∀ {x y} (e₁ e₂ : carrier y) (a : A.Hom x y),
    act (e₁ + e₂) a = act e₁ a + act e₂ a)
  (act_smul_left : ∀ {x y} (c : ℂ) (e : carrier y) (a : A.Hom x y),
    act (c • e) a = c • act e a)
  (act_add_right : ∀ {x y} (e : carrier y) (a₁ a₂ : A.Hom x y),
    act e (a₁ + a₂) = act e a₁ + act e a₂)
  (act_smul_right : ∀ {x y} (c : ℂ) (e : carrier y) (a : A.Hom x y),
    act e (c • a) = c • act e a)
  (act_comp : ∀ {w x y} (e : carrier y) (f : A.Hom x y) (g : A.Hom w x),
    act (act e f) g = act e (A.comp f g))
  (inner : ∀ {x y : A.Obj}, carrier y → carrier x → A.Hom x y)
  (inner_add_right : ∀ {x y} (e : carrier y) (f₁ f₂ : carrier x),
    inner e (f₁ + f₂) = inner e f₁ + inner e f₂)
  (inner_smul_right : ∀ {x y} (c : ℂ) (e : carrier y) (f : carrier x),
    inner e (c • f) = c • inner e f)
  (inner_symm : ∀ {x y} (e : carrier y) (f : carrier x), inner e f = A.starHom (inner f e))
  (inner_act_right : ∀ {w x y} (e : carrier y) (f : carrier x) (g : A.Hom w x),
    inner e (act f g) = A.comp (inner e f) g)
  (inner_self_nonneg : ∀ {x} (f : carrier x), 0 ≤ inner f f)
  (inner_self_eq_zero : ∀ {x} (f : carrier x), inner f f = 0 → f = 0)
  (norm_eq_sqrt : ∀ {x} (f : carrier x), ‖f‖ = √‖inner f f‖)
  (complete : ∀ x,
    @CompleteSpace (carrier x)
      (NormedAddCommGroup.ofCore
        (normedSpaceCoreOfInner act inner inner_add_right inner_smul_right inner_symm
          inner_act_right inner_self_nonneg inner_self_eq_zero norm_eq_sqrt x)).toUniformSpace)

/-- Construct a `LargeRightHilbertModule` from algebraic module and inner-product axioms using the
canonical norm `√‖inner f f‖` via `normedSpaceCoreOfInner`. -/
noncomputable def ofInner : LargeRightHilbertModule.{u, v} A :=
  let core := normedSpaceCoreOfInner act inner inner_add_right inner_smul_right inner_symm
    inner_act_right inner_self_nonneg inner_self_eq_zero norm_eq_sqrt
  { carrier := carrier
    instNormedAddCommGroup := fun x ↦ NormedAddCommGroup.ofCore (core x)
    instNormedSpace := fun x ↦ @NormedSpace.ofCore ℂ (carrier x) _
      (NormedAddCommGroup.ofCore (core x)).toSeminormedAddCommGroup _ (core x)
    instCompleteSpace := complete
    act := act, act_add_left := act_add_left, act_smul_left := act_smul_left
    act_add_right := act_add_right, act_smul_right := act_smul_right, act_comp := act_comp
    inner := inner, inner_add_right := inner_add_right, inner_smul_right := inner_smul_right
    inner_symm := inner_symm, inner_act_right := inner_act_right
    inner_self_nonneg := inner_self_nonneg, inner_self_eq_zero := inner_self_eq_zero
    norm_sq_eq := fun f ↦ by
      change ‖f‖ ^ 2 = ‖inner f f‖
      rw [norm_eq_sqrt, Real.sq_sqrt (norm_nonneg _)] }

@[simp, grind =] lemma ofInner_carrier (x : A.Obj) :
    (ofInner carrier act act_add_left act_smul_left act_add_right act_smul_right act_comp inner
      inner_add_right inner_smul_right inner_symm inner_act_right inner_self_nonneg
      inner_self_eq_zero norm_eq_sqrt complete).carrier x = carrier x := rfl

@[simp, grind =] lemma ofInner_act {x y : A.Obj} (e : carrier y) (a : A.Hom x y) :
    (ofInner carrier act act_add_left act_smul_left act_add_right act_smul_right act_comp inner
      inner_add_right inner_smul_right inner_symm inner_act_right inner_self_nonneg
      inner_self_eq_zero norm_eq_sqrt complete).act e a = act e a := rfl

@[simp, grind =] lemma ofInner_inner {x y : A.Obj} (e : carrier y) (f : carrier x) :
    (ofInner carrier act act_add_left act_smul_left act_add_right act_smul_right act_comp inner
      inner_add_right inner_smul_right inner_symm inner_act_right inner_self_nonneg
      inner_self_eq_zero norm_eq_sqrt complete).inner e f = inner e f := rfl

end OfInner

section BasicAPI

variable {A : CStarCategory.{u, v}} (E : LargeRightHilbertModule.{u, v} A)

lemma norm_eq_sqrt_norm_inner {x : A.Obj} (f : E.carrier x) :
    ‖f‖ = √‖E.inner f f‖ := by rw [← E.norm_sq_eq, Real.sqrt_sq (norm_nonneg f)]

lemma norm_inner_self {x : A.Obj} (f : E.carrier x) :
    ‖E.inner f f‖ = ‖f‖ ^ 2 := (E.norm_sq_eq f).symm

@[simp, grind =] lemma starHom_inner {x y : A.Obj} (e : E.carrier y) (f : E.carrier x) :
    A.starHom (E.inner e f) = E.inner f e := (E.inner_symm f e).symm

@[simp, grind =] lemma star_inner {x : A.Obj} (e f : E.carrier x) :
    star (E.inner e f) = E.inner f e := E.starHom_inner e f

lemma isSelfAdjoint_inner_self {x : A.Obj} (f : E.carrier x) :
    IsSelfAdjoint (E.inner f f) := E.star_inner f f

@[simp, grind =] lemma inner_add_left {x y : A.Obj} (e₁ e₂ : E.carrier y) (f : E.carrier x) :
    E.inner (e₁ + e₂) f = E.inner e₁ f + E.inner e₂ f := by
  rw [E.inner_symm, E.inner_add_right, A.starHom_add, E.starHom_inner, E.starHom_inner]

@[simp, grind =] lemma inner_smul_left {x y : A.Obj} (c : ℂ) (e : E.carrier y) (f : E.carrier x) :
    E.inner (c • e) f = star c • E.inner e f := by
  rw [E.inner_symm, E.inner_smul_right, A.starHom_smul, E.starHom_inner]

@[simp, grind =] lemma inner_act_left {w x y : A.Obj} (e : E.carrier y) (f : E.carrier x)
    (a : A.Hom w y) : E.inner (E.act e a) f = A.comp (A.starHom a) (E.inner e f) := by
  rw [E.inner_symm, E.inner_act_right, A.starHom_comp, E.starHom_inner]

@[simp, grind =] lemma inner_zero_right {x y : A.Obj} (e : E.carrier y) :
    E.inner e (0 : E.carrier x) = 0 := by simpa using E.inner_smul_right (0 : ℂ) e (0 : E.carrier x)

@[simp, grind =] lemma inner_zero_left {x y : A.Obj} (f : E.carrier x) :
    E.inner (0 : E.carrier y) f = 0 := by simpa using E.inner_smul_left (0 : ℂ) (0 : E.carrier y) f

@[simp, grind =] lemma inner_neg_right {x y : A.Obj} (e : E.carrier y) (f : E.carrier x) :
    E.inner e (-f) = -E.inner e f := by simpa using E.inner_smul_right (-1 : ℂ) e f

@[simp, grind =] lemma inner_neg_left {x y : A.Obj} (e : E.carrier y) (f : E.carrier x) :
    E.inner (-e) f = -E.inner e f := by simpa using E.inner_smul_left (-1 : ℂ) e f

@[simp, grind =] lemma inner_sub_right {x y : A.Obj} (e : E.carrier y) (f₁ f₂ : E.carrier x) :
    E.inner e (f₁ - f₂) = E.inner e f₁ - E.inner e f₂ := by
  rw [sub_eq_add_neg, E.inner_add_right, E.inner_neg_right, ← sub_eq_add_neg]

@[simp, grind =] lemma inner_sub_left {x y : A.Obj} (e₁ e₂ : E.carrier y) (f : E.carrier x) :
    E.inner (e₁ - e₂) f = E.inner e₁ f - E.inner e₂ f := by
  rw [sub_eq_add_neg, E.inner_add_left, E.inner_neg_left, ← sub_eq_add_neg]

@[simp, grind =] lemma act_zero_left {x y : A.Obj} (a : A.Hom x y) :
    E.act (0 : E.carrier y) a = 0 := by simpa using E.act_smul_left (0 : ℂ) (0 : E.carrier y) a

@[simp, grind =] lemma act_zero_right {x y : A.Obj} (e : E.carrier y) :
    E.act e (0 : A.Hom x y) = 0 := by simpa using E.act_smul_right (0 : ℂ) e (0 : A.Hom x y)

@[simp, grind =] lemma act_neg_left {x y : A.Obj} (e : E.carrier y) (a : A.Hom x y) :
    E.act (-e) a = -E.act e a := by simpa using E.act_smul_left (-1 : ℂ) e a

@[simp, grind =] lemma act_neg_right {x y : A.Obj} (e : E.carrier y) (a : A.Hom x y) :
    E.act e (-a) = -E.act e a := by simpa using E.act_smul_right (-1 : ℂ) e a

@[simp, grind =] lemma act_sub_left {x y : A.Obj} (e₁ e₂ : E.carrier y) (a : A.Hom x y) :
    E.act (e₁ - e₂) a = E.act e₁ a - E.act e₂ a := by
  rw [sub_eq_add_neg, E.act_add_left, E.act_neg_left, ← sub_eq_add_neg]

@[simp, grind =] lemma act_sub_right {x y : A.Obj} (e : E.carrier y) (a₁ a₂ : A.Hom x y) :
    E.act e (a₁ - a₂) = E.act e a₁ - E.act e a₂ := by
  rw [sub_eq_add_neg, E.act_add_right, E.act_neg_right, ← sub_eq_add_neg]

@[simp, grind =] lemma inner_self_eq_zero_iff {x : A.Obj} {f : E.carrier x} :
    E.inner f f = 0 ↔ f = 0 := ⟨E.inner_self_eq_zero f, fun h ↦ by simp [h]⟩

/-- A module element whose left inner products all vanish is zero. -/
theorem eq_zero_of_forall_inner_left {x : A.Obj} {f : E.carrier x}
    (h : ∀ {y : A.Obj} (e : E.carrier y), E.inner e f = 0) : f = 0 := E.inner_self_eq_zero f (h f)

/-- A module element whose right inner products all vanish is zero. -/
theorem eq_zero_of_forall_inner_right {x : A.Obj} {e : E.carrier x}
    (h : ∀ {y : A.Obj} (f : E.carrier y), E.inner e f = 0) : e = 0 := E.inner_self_eq_zero e (h e)

/-- Inner-product extensionality in the right slot. -/
theorem ext_inner_left {x : A.Obj} {f₁ f₂ : E.carrier x}
    (h : ∀ {y : A.Obj} (e : E.carrier y), E.inner e f₁ = E.inner e f₂) : f₁ = f₂ :=
  sub_eq_zero.mp <| E.eq_zero_of_forall_inner_left fun e ↦ by rw [E.inner_sub_right, h e, sub_self]

/-- Inner-product extensionality in the left slot. -/
theorem ext_inner_right {x : A.Obj} {e₁ e₂ : E.carrier x}
    (h : ∀ {y : A.Obj} (f : E.carrier y), E.inner e₁ f = E.inner e₂ f) : e₁ = e₂ :=
  sub_eq_zero.mp <| E.eq_zero_of_forall_inner_right fun f ↦ by rw [E.inner_sub_left, h f, sub_self]

/-- Over a unital $C^*$-category, identity morphisms act as the identity on every right Hilbert
module. -/
@[simp, grind =]
theorem act_idObj [A.HasIdentities] {x : A.Obj} (e : E.carrier x) :
    E.act e (A.idObj x) = e :=
  E.ext_inner_left fun f ↦ by rw [E.inner_act_right, A.comp_idObj]

/-- Boundedness of the right `A`-action: `‖E.act e a‖ ≤ ‖e‖ * ‖a‖`. -/
theorem norm_act_le {x y : A.Obj} (e : E.carrier y) (a : A.Hom x y) :
    ‖E.act e a‖ ≤ ‖e‖ * ‖a‖ := by
  have hsq : ‖E.act e a‖ ^ 2 ≤ (‖e‖ * ‖a‖) ^ 2 := by
    calc ‖E.act e a‖ ^ 2
        = ‖E.inner (E.act e a) (E.act e a)‖ := E.norm_sq_eq _
      _ = ‖A.comp (A.starHom a) (A.comp (E.inner e e) a)‖ := by
          rw [E.inner_act_left, E.inner_act_right]
      _ ≤ ‖A.starHom a‖ * ‖A.comp (E.inner e e) a‖ := A.norm_comp_le _ _
      _ ≤ ‖A.starHom a‖ * (‖E.inner e e‖ * ‖a‖) := by gcongr; exact A.norm_comp_le _ _
      _ = (‖e‖ * ‖a‖) ^ 2 := by rw [A.norm_starHom, ← E.norm_sq_eq]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    two_ne_zero).mp hsq

/-- Bundled continuous $\mathbb{C}$-bilinear right action
`E.carrier y →L[ℂ] A.Hom x y →L[ℂ] E.carrier x`. -/
noncomputable def actCLM {x y : A.Obj} : E.carrier y →L[ℂ] A.Hom x y →L[ℂ] E.carrier x :=
  LinearMap.mkContinuous₂
    { toFun := fun e ↦ ⟨⟨fun a ↦ E.act e a, E.act_add_right e⟩, fun c a ↦ E.act_smul_right c e a⟩
      map_add' := fun e₁ e₂ ↦ LinearMap.ext fun a ↦ E.act_add_left e₁ e₂ a
      map_smul' := fun c e ↦ LinearMap.ext fun a ↦ E.act_smul_left c e a }
    1 (fun e a ↦ by simpa using E.norm_act_le e a)

@[simp, grind =] lemma actCLM_apply {x y : A.Obj} (e : E.carrier y) (a : A.Hom x y) :
    E.actCLM e a = E.act e a := rfl

lemma norm_actCLM_le {x y : A.Obj} (e : E.carrier y) :
    ‖E.actCLM (x := x) e‖ ≤ ‖e‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e) (E.norm_act_le e)

/-- Right multiplication by `a : A.Hom x y` as a continuous $\mathbb{C}$-linear map. -/
noncomputable def actCLMRight {x y : A.Obj} (a : A.Hom x y) : E.carrier y →L[ℂ] E.carrier x :=
  E.actCLM.flip a

@[simp, grind =] lemma actCLMRight_apply {x y : A.Obj} (a : A.Hom x y) (e : E.carrier y) :
    E.actCLMRight a e = E.act e a := rfl

lemma norm_actCLMRight_le {x y : A.Obj} (a : A.Hom x y) :
    ‖E.actCLMRight a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
    fun e ↦ (E.norm_act_le e a).trans_eq (mul_comm _ _)

lemma act_sum_left {ι : Type*} (s : Finset ι) {x y : A.Obj} (e : ι → E.carrier y)
    (a : A.Hom x y) : E.act (∑ i ∈ s, e i) a = ∑ i ∈ s, E.act (e i) a :=
  map_sum (E.actCLMRight a) e s

lemma act_sum_right {ι : Type*} (s : Finset ι) {x y : A.Obj} (e : E.carrier y)
    (a : ι → A.Hom x y) : E.act e (∑ i ∈ s, a i) = ∑ i ∈ s, E.act e (a i) :=
  map_sum (E.actCLM e) a s

@[continuity, fun_prop]
lemma continuous_act {x y : A.Obj} :
    Continuous (fun p : E.carrier y × A.Hom x y ↦ E.act p.1 p.2) := by
  change Continuous (fun p : E.carrier y × A.Hom x y ↦ E.actCLM p.1 p.2)
  fun_prop

/-- $C^*$-algebra-valued module Cauchy–Schwarz inequality:
`A.comp (E.inner e f) (E.inner f e) ≤ ‖E.inner f f‖ • E.inner e e`. -/
theorem inner_comp_inner_le {x y : A.Obj} (e : E.carrier y) (f : E.carrier x) :
    A.comp (E.inner e f) (E.inner f e) ≤ ‖E.inner f f‖ • E.inner e e :=
  preInner_comp_le E.act E.inner E.inner_add_right E.inner_smul_right E.inner_symm
    E.inner_act_right E.inner_self_nonneg e f

/-- Real-valued module Cauchy–Schwarz inequality: `‖E.inner e f‖ ≤ ‖e‖ * ‖f‖`. -/
theorem norm_inner_le {x y : A.Obj} (e : E.carrier y) (f : E.carrier x) :
    ‖E.inner e f‖ ≤ ‖e‖ * ‖f‖ := by
  simpa only [E.norm_eq_sqrt_norm_inner] using
    norm_preInner_le E.act E.inner E.inner_add_right E.inner_smul_right E.inner_symm
      E.inner_act_right E.inner_self_nonneg e f

/-- Bundled continuous sesquilinear inner product
`E.carrier y →L⋆[ℂ] E.carrier x →L[ℂ] A.Hom x y`. -/
noncomputable def innerSL {x y : A.Obj} : E.carrier y →L⋆[ℂ] E.carrier x →L[ℂ] A.Hom x y :=
  LinearMap.mkContinuous₂
    { toFun := fun e ↦
        ⟨⟨fun f ↦ E.inner e f, E.inner_add_right e⟩, fun c f ↦ E.inner_smul_right c e f⟩
      map_add' := fun e₁ e₂ ↦ LinearMap.ext fun f ↦ E.inner_add_left e₁ e₂ f
      map_smul' := fun c e ↦ LinearMap.ext fun f ↦ E.inner_smul_left c e f }
    1 (fun e f ↦ by simpa using E.norm_inner_le e f)

@[simp, grind =] lemma innerSL_apply {x y : A.Obj} (e : E.carrier y) (f : E.carrier x) :
    E.innerSL e f = E.inner e f := rfl

lemma norm_innerSL_le {x y : A.Obj} (e : E.carrier y) :
    ‖E.innerSL (x := x) e‖ ≤ ‖e‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e) (E.norm_inner_le e)

lemma inner_sum_left {ι : Type*} (s : Finset ι) {x y : A.Obj} (e : ι → E.carrier y)
    (f : E.carrier x) : E.inner (∑ i ∈ s, e i) f = ∑ i ∈ s, E.inner (e i) f :=
  map_sum (AddMonoidHom.mk' (fun u ↦ E.inner u f) (fun u₁ u₂ ↦ E.inner_add_left u₁ u₂ f)) e s

lemma inner_sum_right {ι : Type*} (s : Finset ι) {x y : A.Obj} (e : E.carrier y)
    (f : ι → E.carrier x) : E.inner e (∑ i ∈ s, f i) = ∑ i ∈ s, E.inner e (f i) :=
  map_sum (E.innerSL e) f s

@[continuity, fun_prop]
lemma continuous_inner {x y : A.Obj} :
    Continuous (fun p : E.carrier y × E.carrier x ↦ E.inner p.1 p.2) := by
  change Continuous (fun p : E.carrier y × E.carrier x ↦ E.innerSL p.1 p.2)
  fun_prop

end BasicAPI

end LargeRightHilbertModule

/-! ### Hilbert submodules, generated submodules, and smallness -/

/-- A closed Hilbert `A`-submodule of a large right Hilbert `A`-module `E`. -/
@[ext]
structure HilbertSubmodule {A : CStarCategory.{u, v}} (E : LargeRightHilbertModule.{u, v} A) where
  /-- Component $\mathbb{C}$-linear subspace at each object `x : A.Obj`. -/
  sub : ∀ x : A.Obj, Submodule ℂ (E.carrier x)
  /-- Each component subspace is norm-closed. -/
  isClosed_sub : ∀ x : A.Obj, IsClosed (sub x : Set (E.carrier x))
  /-- Closure under the right `A`-action. -/
  act_mem : ∀ {x y : A.Obj} {e : E.carrier y} (a : A.Hom x y), e ∈ sub y → E.act e a ∈ sub x

namespace HilbertSubmodule

variable {A : CStarCategory.{u, v}} {E : LargeRightHilbertModule.{u, v} A}

/-- Componentwise inclusion order on closed Hilbert `A`-submodules. -/
instance instPartialOrder : PartialOrder (HilbertSubmodule E) where
  le S T := ∀ x, S.sub x ≤ T.sub x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := HilbertSubmodule.ext (funext fun x ↦ le_antisymm (h₁ x) (h₂ x))

lemma le_def {S T : HilbertSubmodule E} : S ≤ T ↔ ∀ x, S.sub x ≤ T.sub x := Iff.rfl

/-- Componentwise binary intersection of closed Hilbert `A`-submodules. -/
instance instMin : Min (HilbertSubmodule E) where
  min S T :=
    { sub := fun x ↦ S.sub x ⊓ T.sub x
      isClosed_sub := fun x ↦ (S.isClosed_sub x).inter (T.isClosed_sub x)
      act_mem := fun a he ↦ ⟨S.act_mem a he.1, T.act_mem a he.2⟩ }

@[simp, grind =]
lemma inf_sub (S T : HilbertSubmodule E) (x : A.Obj) : (S ⊓ T).sub x = S.sub x ⊓ T.sub x := rfl

/-- Componentwise intersection of a set of closed Hilbert `A`-submodules. -/
instance instInfSet : InfSet (HilbertSubmodule E) where
  sInf 𝒮 :=
    { sub := fun x ↦ ⨅ S ∈ 𝒮, S.sub x
      isClosed_sub := fun x ↦ by
        simp only [Submodule.coe_iInf]
        exact isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦ S.isClosed_sub x
      act_mem := fun a he ↦ by
        simp only [Submodule.mem_iInf] at he ⊢
        exact fun S hS ↦ S.act_mem a (he S hS) }

@[simp, grind =]
lemma sInf_sub (𝒮 : Set (HilbertSubmodule E)) (x : A.Obj) :
    (sInf 𝒮).sub x = ⨅ S ∈ 𝒮, S.sub x := rfl

/-- The full closed Hilbert `A`-submodule `⊤`. -/
instance instTop : Top (HilbertSubmodule E) where
  top := { sub := fun _ ↦ ⊤, isClosed_sub := fun _ ↦ isClosed_univ, act_mem := fun _ _ ↦ trivial }

/-- The zero closed Hilbert `A`-submodule `⊥`. -/
instance instBot : Bot (HilbertSubmodule E) where
  bot :=
    { sub := fun _ ↦ ⊥
      isClosed_sub := fun _ ↦ isClosed_singleton
      act_mem := fun _ he ↦ by simp only [Submodule.mem_bot] at he ⊢; simp [he] }

@[simp, grind =] lemma top_sub (x : A.Obj) : (⊤ : HilbertSubmodule E).sub x = ⊤ := rfl

@[simp, grind =] lemma bot_sub (x : A.Obj) : (⊥ : HilbertSubmodule E).sub x = ⊥ := rfl

/-- Closed Hilbert `A`-submodules form a complete lattice. -/
instance instCompleteLattice : CompleteLattice (HilbertSubmodule E) :=
  { completeLatticeOfInf (HilbertSubmodule E) fun 𝒮 ↦
      ⟨fun S hS x ↦ by rw [sInf_sub]; exact iInf₂_le S hS,
       fun T hT x ↦ by rw [sInf_sub]; exact le_iInf₂ fun S hS ↦ hT hS x⟩ with
    inf := (· ⊓ ·), inf_le_left := fun _ _ _ ↦ inf_le_left,
    inf_le_right := fun _ _ _ ↦ inf_le_right, le_inf := fun _ _ _ h₁ h₂ x ↦ le_inf (h₁ x) (h₂ x),
    top := ⊤, bot := ⊥, le_top := fun _ _ ↦ le_top, bot_le := fun _ _ ↦ bot_le }

@[simp, grind =]
lemma iInf_sub {ι : Sort*} (f : ι → HilbertSubmodule E) (x : A.Obj) :
    (⨅ i, f i).sub x = ⨅ i, (f i).sub x := by
  change (sInf (Set.range f)).sub x = ⨅ i, (f i).sub x
  rw [sInf_sub, iInf_range]

/-- View a closed `HilbertSubmodule E` as a `LargeRightHilbertModule A`. -/
noncomputable def toLargeRightHilbertModule (S : HilbertSubmodule E) :
    LargeRightHilbertModule.{u, v} A where
  carrier x := S.sub x
  instCompleteSpace x := (S.isClosed_sub x).completeSpace_coe
  act e a := ⟨E.act e.1 a, S.act_mem a e.2⟩
  act_add_left _ _ _ := Subtype.ext (E.act_add_left _ _ _)
  act_smul_left _ _ _ := Subtype.ext (E.act_smul_left _ _ _)
  act_add_right _ _ _ := Subtype.ext (E.act_add_right _ _ _)
  act_smul_right _ _ _ := Subtype.ext (E.act_smul_right _ _ _)
  act_comp _ _ _ := Subtype.ext (E.act_comp _ _ _)
  inner e f := E.inner e.1 f.1
  inner_add_right _ _ _ := E.inner_add_right _ _ _
  inner_smul_right _ _ _ := E.inner_smul_right _ _ _
  inner_symm _ _ := E.inner_symm _ _
  inner_act_right _ _ _ := E.inner_act_right _ _ _
  inner_self_nonneg _ := E.inner_self_nonneg _
  inner_self_eq_zero _ h := Subtype.ext (E.inner_self_eq_zero _ h)
  norm_sq_eq f := E.norm_sq_eq f.1

@[simp, grind =] lemma toLargeRightHilbertModule_carrier (S : HilbertSubmodule E) (x : A.Obj) :
    S.toLargeRightHilbertModule.carrier x = S.sub x := rfl

@[simp, grind =] lemma toLargeRightHilbertModule_act (S : HilbertSubmodule E) {x y : A.Obj}
    (e : S.sub y) (a : A.Hom x y) :
    S.toLargeRightHilbertModule.act e a = ⟨E.act e.1 a, S.act_mem a e.2⟩ := rfl

@[simp, grind =] lemma toLargeRightHilbertModule_inner (S : HilbertSubmodule E) {x y : A.Obj}
    (e : S.sub y) (f : S.sub x) :
    S.toLargeRightHilbertModule.inner e f = E.inner e.1 f.1 := rfl

end HilbertSubmodule

namespace LargeRightHilbertModule

section Generated

variable {A : CStarCategory.{u, v}} (E : LargeRightHilbertModule.{u, v} A)

/-- The closed Hilbert `A`-submodule of `E` generated by an indexed family
`gen : ∀ i : ι, E.carrier (objOf i)`. -/
def generatedSubmodule {ι : Type*} (objOf : ι → A.Obj) (gen : ∀ i : ι, E.carrier (objOf i)) :
    HilbertSubmodule E :=
  sInf { M : HilbertSubmodule E | ∀ i : ι, gen i ∈ M.sub (objOf i) }

lemma generatedSubmodule_def {ι : Type*} (objOf : ι → A.Obj)
    (gen : ∀ i : ι, E.carrier (objOf i)) :
    E.generatedSubmodule objOf gen =
      sInf { M : HilbertSubmodule E | ∀ i : ι, gen i ∈ M.sub (objOf i) } := rfl

lemma mem_generatedSubmodule {ι : Type*} (objOf : ι → A.Obj)
    (gen : ∀ i : ι, E.carrier (objOf i)) (i : ι) :
    gen i ∈ (E.generatedSubmodule objOf gen).sub (objOf i) := by
  simp only [generatedSubmodule, HilbertSubmodule.sInf_sub, Submodule.mem_iInf]
  exact fun M hM ↦ hM i

@[simp, grind =]
theorem generatedSubmodule_le_iff {ι : Type*} {objOf : ι → A.Obj}
    {gen : ∀ i : ι, E.carrier (objOf i)} {M : HilbertSubmodule E} :
    E.generatedSubmodule objOf gen ≤ M ↔ ∀ i : ι, gen i ∈ M.sub (objOf i) :=
  ⟨fun h i ↦ h (objOf i) (E.mem_generatedSubmodule objOf gen i), fun hm ↦ sInf_le hm⟩

/-- The $\mathbb{C}$-linear span `[S](x)` of generators of `E` at `x` together with all right
`A`-translates of generators landing in `E.carrier x`. -/
def generatedSpan {ι : Type*} (objOf : ι → A.Obj) (gen : ∀ i : ι, E.carrier (objOf i))
    (x : A.Obj) : Submodule ℂ (E.carrier x) :=
  Submodule.span ℂ
    ({ e : E.carrier x | ∃ (i : ι) (h : objOf i = x), h ▸ gen i = e } ∪
     { e : E.carrier x | ∃ (i : ι) (a : A.Hom x (objOf i)), E.act (gen i) a = e })

lemma generatedSpan_def {ι : Type*} (objOf : ι → A.Obj) (gen : ∀ i : ι, E.carrier (objOf i))
    (x : A.Obj) :
    E.generatedSpan objOf gen x =
      Submodule.span ℂ
        ({ e : E.carrier x | ∃ (i : ι) (h : objOf i = x), h ▸ gen i = e } ∪
         { e : E.carrier x | ∃ (i : ι) (a : A.Hom x (objOf i)), E.act (gen i) a = e }) := rfl

lemma mem_generatedSpan_self {ι : Type*} (objOf : ι → A.Obj)
    (gen : ∀ i : ι, E.carrier (objOf i)) (i : ι) :
    gen i ∈ E.generatedSpan objOf gen (objOf i) :=
  Submodule.subset_span (Or.inl ⟨i, rfl, rfl⟩)

lemma act_mem_generatedSpan {ι : Type*} (objOf : ι → A.Obj)
    (gen : ∀ i : ι, E.carrier (objOf i)) (i : ι) {x : A.Obj} (a : A.Hom x (objOf i)) :
    E.act (gen i) a ∈ E.generatedSpan objOf gen x :=
  Submodule.subset_span (Or.inr ⟨i, a, rfl⟩)

@[simp, grind =]
lemma generatedSpan_le_iff {ι : Type*} {objOf : ι → A.Obj}
    {gen : ∀ i : ι, E.carrier (objOf i)} {x : A.Obj} {M : Submodule ℂ (E.carrier x)} :
    E.generatedSpan objOf gen x ≤ M ↔
      (∀ (i : ι) (h : objOf i = x), h ▸ gen i ∈ M) ∧
        ∀ (i : ι) (a : A.Hom x (objOf i)), E.act (gen i) a ∈ M := by
  rw [generatedSpan, Submodule.span_le, Set.union_subset_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun i h ↦ h₁ ⟨i, h, rfl⟩, fun i a ↦ h₂ ⟨i, a, rfl⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by rintro _ ⟨i, h, rfl⟩; exact h₁ i h,
      by rintro _ ⟨i, a, rfl⟩; exact h₂ i a⟩⟩

lemma act_mem_generatedSpan_of_mem {ι : Type*} {objOf : ι → A.Obj}
    {gen : ∀ i : ι, E.carrier (objOf i)} {x y : A.Obj} {e : E.carrier y} (a : A.Hom x y)
    (he : e ∈ E.generatedSpan objOf gen y) :
    E.act e a ∈ E.generatedSpan objOf gen x := by
  have hmap : E.generatedSpan objOf gen y ≤
      (E.generatedSpan objOf gen x).comap (E.actCLMRight a).toLinearMap := by
    rw [E.generatedSpan_le_iff]
    refine ⟨fun i h ↦ ?_, fun i b ↦ ?_⟩
    · subst h; exact E.act_mem_generatedSpan objOf gen i a
    · change E.act (E.act (gen i) b) a ∈ E.generatedSpan objOf gen x
      rw [E.act_comp]
      exact E.act_mem_generatedSpan objOf gen i (A.comp b a)
  exact hmap he

/-- Explicit description of generated Hilbert submodules: at each object `x`,
`(E.generatedSubmodule objOf gen).sub x` is the norm closure of `E.generatedSpan objOf gen x`. -/
theorem generatedSubmodule_sub_eq_topologicalClosure {ι : Type*} (objOf : ι → A.Obj)
    (gen : ∀ i : ι, E.carrier (objOf i)) (x : A.Obj) :
    (E.generatedSubmodule objOf gen).sub x = (E.generatedSpan objOf gen x).topologicalClosure := by
  let T : HilbertSubmodule E :=
    { sub := fun y ↦ (E.generatedSpan objOf gen y).topologicalClosure
      isClosed_sub := fun y ↦ Submodule.isClosed_topologicalClosure _
      act_mem := fun {w y} {e} a he ↦ by
        have hmap : E.generatedSpan objOf gen y ≤
            (E.generatedSpan objOf gen w).comap (E.actCLMRight a).toLinearMap :=
          fun _ hu ↦ E.act_mem_generatedSpan_of_mem a hu
        exact Submodule.topologicalClosure_minimal _
          (hmap.trans (Submodule.comap_mono (Submodule.le_topologicalClosure _)))
          ((Submodule.isClosed_topologicalClosure _).preimage (E.actCLMRight a).continuous) he }
  have hgen : ∀ i : ι, gen i ∈ T.sub (objOf i) := fun i ↦
    Submodule.le_topologicalClosure _ (E.mem_generatedSpan_self objOf gen i)
  refine le_antisymm ((E.generatedSubmodule_le_iff.mpr hgen) x)
    (Submodule.topologicalClosure_minimal _ ?_ ((E.generatedSubmodule objOf gen).isClosed_sub x))
  rw [E.generatedSpan_le_iff]
  exact ⟨fun i h ↦ by subst h; exact E.mem_generatedSubmodule objOf gen i,
    fun i a ↦ (E.generatedSubmodule objOf gen).act_mem a (E.mem_generatedSubmodule objOf gen i)⟩

/-- Two natural families of continuous $\mathbb{C}$-linear maps agreeing on a generating family of
`E` are equal at every object and element. -/
theorem eq_on_of_eq_on_gen {F : LargeRightHilbertModule.{u, v} A}
    {ι : Type*} {objOf : ι → A.Obj} {gen : ∀ i : ι, E.carrier (objOf i)}
    (hgen : E.generatedSubmodule objOf gen = ⊤)
    (T₁ T₂ : ∀ x : A.Obj, E.carrier x →L[ℂ] F.carrier x)
    (hnat₁ : ∀ {x y : A.Obj} (e : E.carrier y) (a : A.Hom x y), T₁ x (E.act e a) = F.act (T₁ y e) a)
    (hnat₂ : ∀ {x y : A.Obj} (e : E.carrier y) (a : A.Hom x y), T₂ x (E.act e a) = F.act (T₂ y e) a)
    (heq : ∀ i : ι, T₁ (objOf i) (gen i) = T₂ (objOf i) (gen i))
    (x : A.Obj) (e : E.carrier x) : T₁ x e = T₂ x e := by
  let M : HilbertSubmodule E :=
    { sub := fun y ↦ (T₁ y - T₂ y).ker
      isClosed_sub := fun y ↦ isClosed_singleton.preimage (T₁ y - T₂ y).continuous
      act_mem := fun {w y} {u} a hu ↦ by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero] at hu ⊢
        rw [hnat₁ u a, hnat₂ u a, hu] }
  have hm : ∀ i : ι, gen i ∈ M.sub (objOf i) := fun i ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero]
    exact heq i
  have hle : E.generatedSubmodule objOf gen ≤ M := sInf_le hm
  rw [hgen] at hle
  have hemem : e ∈ M.sub x := hle x trivial
  rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero] at hemem

/-- Small-generation predicate: `E` is generated as a closed Hilbert `A`-submodule by a family
indexed by a type `ι : Type v` in the morphism universe `v`. -/
def IsSmallGenerated (E : LargeRightHilbertModule.{u, v} A) : Prop :=
  ∃ (ι : Type v) (objOf : ι → A.Obj) (gen : ∀ i : ι, E.carrier (objOf i)),
    E.generatedSubmodule objOf gen = ⊤

lemma isSmallGenerated_def (E : LargeRightHilbertModule.{u, v} A) :
    E.IsSmallGenerated =
      (∃ (ι : Type v) (objOf : ι → A.Obj) (gen : ∀ i : ι, E.carrier (objOf i)),
        E.generatedSubmodule objOf gen = ⊤) := rfl

@[simp, grind =] lemma isSmallGenerated_iff (E : LargeRightHilbertModule.{u, v} A) :
    E.IsSmallGenerated ↔
      ∃ (ι : Type v) (objOf : ι → A.Obj) (gen : ∀ i : ι, E.carrier (objOf i)),
        E.generatedSubmodule objOf gen = ⊤ := Iff.rfl

/-- Chosen `Type v` index type witnessing `h : E.IsSmallGenerated`. -/
def IsSmallGenerated.Idx {E : LargeRightHilbertModule.{u, v} A} (h : E.IsSmallGenerated) :
    Type v :=
  h.choose

/-- Object assignment of the chosen small generating family for `h : E.IsSmallGenerated`. -/
noncomputable def IsSmallGenerated.objOf {E : LargeRightHilbertModule.{u, v} A}
    (h : E.IsSmallGenerated) : h.Idx → A.Obj :=
  h.choose_spec.choose

/-- Chosen small generating family for `h : E.IsSmallGenerated`. -/
noncomputable def IsSmallGenerated.gen {E : LargeRightHilbertModule.{u, v} A}
    (h : E.IsSmallGenerated) : ∀ i : h.Idx, E.carrier (h.objOf i) :=
  h.choose_spec.choose_spec.choose

/-- Specification of the chosen small generating family for `h : E.IsSmallGenerated`. -/
theorem IsSmallGenerated.generatedSubmodule_eq_top {E : LargeRightHilbertModule.{u, v} A}
    (h : E.IsSmallGenerated) : E.generatedSubmodule h.objOf h.gen = ⊤ :=
  h.choose_spec.choose_spec.choose_spec

/-- Any large right Hilbert `A`-module generated by a family indexed by a `v`-small type is
small-generated. -/
theorem isSmallGenerated_of_small {ι : Type*} [Small.{v} ι]
    {objOf : ι → A.Obj} {gen : ∀ i : ι, E.carrier (objOf i)}
    (hgen : E.generatedSubmodule objOf gen = ⊤) : E.IsSmallGenerated := by
  let eqv := equivShrink.{v} ι
  refine ⟨Shrink.{v} ι, fun j ↦ objOf (eqv.symm j), fun j ↦ gen (eqv.symm j), ?_⟩
  refine le_antisymm le_top ?_
  rw [← hgen, E.generatedSubmodule_le_iff]
  intro i
  have hi : eqv.symm (eqv i) = i := eqv.symm_apply_apply i
  have hmem :=
    E.mem_generatedSubmodule (fun j ↦ objOf (eqv.symm j)) (fun j ↦ gen (eqv.symm j)) (eqv i)
  exact hi ▸ hmem

/-- Over a $C^*$-category whose object type is `v`-small (`Small.{v} A.Obj`), every large right
Hilbert `A`-module is small-generated. -/
theorem isSmallGenerated_of_small_obj [Small.{v} A.Obj]
    (E : LargeRightHilbertModule.{u, v} A) : E.IsSmallGenerated := by
  refine E.isSmallGenerated_of_small (ι := Σ x : A.Obj, E.carrier x)
    (objOf := Sigma.fst) (gen := Sigma.snd) ?_
  exact eq_top_iff.mpr fun x e _ ↦ E.mem_generatedSubmodule Sigma.fst Sigma.snd ⟨x, e⟩

end Generated

/-! ### Inner-product action density and Cohen–Hewitt module factorization -/

section Factorization

variable {A : CStarCategory.{u, v}} (E : LargeRightHilbertModule.{u, v} A)

/-- Density of the inner-product action: at each object `x`, the complex linear span of
`{ E.act e (E.inner f g) | e f g : E.carrier x }` has norm closure equal to `⊤`. -/
theorem dense_span_act_inner (x : A.Obj) :
    (Submodule.span ℂ
      { z : E.carrier x | ∃ (e f g : E.carrier x), z = E.act e (E.inner f g) }).topologicalClosure =
      ⊤ := by
  rw [eq_top_iff]
  intro e _
  let S₀ : Submodule ℂ (A.Hom x x) :=
    Submodule.span ℂ (Set.range fun p : E.carrier x × E.carrier x ↦ E.inner p.1 p.2)
  have hmul : ∀ a ∈ S₀, ∀ b ∈ S₀, a * b ∈ S₀ := fun a ha b hb ↦ by
    refine Submodule.span_induction (p := fun a _ ↦ a * b ∈ S₀) ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact S₀.add_mem hu hv)
      (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact S₀.smul_mem c hu) ha
    rintro _ ⟨⟨f₁, g₁⟩, rfl⟩
    refine Submodule.span_induction (p := fun b _ ↦ E.inner f₁ g₁ * b ∈ S₀) ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact S₀.add_mem hu hv)
      (fun c u _ hu ↦ by rw [mul_smul_comm]; exact S₀.smul_mem c hu) hb
    rintro _ ⟨⟨f₂, g₂⟩, rfl⟩
    change A.comp (E.inner f₁ g₁) (E.inner f₂ g₂) ∈ S₀
    rw [← E.inner_act_right]
    exact Submodule.subset_span ⟨(f₁, E.act g₁ (E.inner f₂ g₂)), rfl⟩
  have hstar : ∀ a ∈ S₀, star a ∈ S₀ := fun a ha ↦ by
    refine Submodule.span_induction (p := fun a _ ↦ star a ∈ S₀) ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [star_add]; exact S₀.add_mem hu hv)
      (fun c u _ hu ↦ by rw [star_smul]; exact S₀.smul_mem (star c) hu) ha
    rintro _ ⟨⟨f, g⟩, rfl⟩
    change A.starHom (E.inner f g) ∈ S₀
    rw [← E.inner_symm]
    exact Submodule.subset_span ⟨(g, f), rfl⟩
  let I₀ : NonUnitalStarSubalgebra ℂ (A.Hom x x) :=
    { carrier := S₀
      add_mem' := S₀.add_mem
      zero_mem' := S₀.zero_mem
      mul_mem' := fun ha hb ↦ hmul _ ha _ hb
      smul_mem' := fun c _ ha ↦ S₀.smul_mem c ha
      star_mem' := fun ha ↦ hstar _ ha }
  let I : NonUnitalStarSubalgebra ℂ (A.Hom x x) := I₀.topologicalClosure
  have : IsClosed (I : Set (A.Hom x x)) := I₀.isClosed_topologicalClosure
  let _ : PartialOrder I := CStarAlgebra.spectralOrder I
  let _ : StarOrderedRing I := CStarAlgebra.spectralOrderedRing I
  let l : Filter I := CStarAlgebra.approximateUnit I
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit I
  have : l.NeBot := hl.toIsApproximateUnit.neBot
  let s : I := ⟨E.inner e e, I₀.le_topologicalClosure (Submodule.subset_span ⟨(e, e), rfl⟩)⟩
  have hs_lim : Tendsto (fun w : I ↦ ‖s - s * w‖) l (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (hl.toIsApproximateUnit.tendsto_mul_left s)).congr
      fun w ↦ norm_sub_rev (s * w) s
  have hdiff_lim : Tendsto (fun w : I ↦ ‖e - E.act e (w : A.Hom x x)‖ ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      (by simpa using hs_lim.const_mul 2)
    filter_upwards [hl.eventually_star_eq, hl.eventually_norm] with w hws hwn
    have hw_sa : A.starHom (w : A.Hom x x) = (w : A.Hom x x) := congrArg Subtype.val hws
    have h_inner_eq : E.inner (e - E.act e (w : A.Hom x x)) (e - E.act e (w : A.Hom x x)) =
        (((s - s * w) - w * (s - s * w) : I) : A.Hom x x) := by
      simp only [E.inner_sub_left, E.inner_sub_right, E.inner_act_left, E.inner_act_right,
        hw_sa, NonUnitalStarSubalgebra.coe_sub, NonUnitalStarSubalgebra.coe_mul, s,
        BanachStarCategory.end_mul_def, A.comp_sub]
    rw [E.norm_sq_eq, h_inner_eq]
    change ‖((s - s * w) - w * (s - s * w) : I)‖ ≤ 2 * ‖s - s * w‖
    calc ‖(s - s * w) - w * (s - s * w)‖ ≤ ‖s - s * w‖ + ‖w * (s - s * w)‖ := norm_sub_le _ _
      _ ≤ ‖s - s * w‖ + ‖w‖ * ‖s - s * w‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖s - s * w‖ + 1 * ‖s - s * w‖ := by gcongr
      _ = 2 * ‖s - s * w‖ := by ring
  have hact_lim : Tendsto (fun w : I ↦ E.act e (w : A.Hom x x)) l (𝓝 e) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (Real.sqrt ∘ fun w : I ↦ ‖e - E.act e (w : A.Hom x x)‖ ^ 2) l (𝓝 0) := by
      rw [← Real.sqrt_zero]
      exact (Real.continuous_sqrt.tendsto 0).comp hdiff_lim
    exact hsqrt.congr fun w ↦ by dsimp; rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  let T : Submodule ℂ (E.carrier x) :=
    Submodule.span ℂ { z : E.carrier x | ∃ (e' f g : E.carrier x), z = E.act e' (E.inner f g) }
  have hw_mem : ∀ w : I, E.act e (w : A.Hom x x) ∈ (T.topologicalClosure : Set (E.carrier x)) :=
    fun w ↦ by
      have hcl := image_closure_subset_closure_image (E.actCLM (x := x) (y := x) e).continuous
        ⟨(w : A.Hom x x), w.2, rfl⟩
      refine T.isClosed_topologicalClosure.closure_subset_iff.mpr ?_ hcl
      rintro _ ⟨a, ha, rfl⟩
      refine Submodule.le_topologicalClosure _
        (Submodule.span_induction (p := fun a _ ↦ E.act e a ∈ T) ?_ (by simp)
          (fun u v _ _ hu hv ↦ by rw [E.act_add_right]; exact T.add_mem hu hv)
          (fun c u _ hu ↦ by rw [E.act_smul_right]; exact T.smul_mem c hu) ha)
      rintro _ ⟨⟨f, g⟩, rfl⟩
      exact Submodule.subset_span ⟨e, f, g, rfl⟩
  exact T.isClosed_topologicalClosure.mem_of_tendsto hact_lim (Eventually.of_forall hw_mem)

/-- Quantitative Cohen–Hewitt module factorization: for every `e : E.carrier x` and `ε > 0`, there
exist `f : E.carrier x` and `a : A.Hom x x` with `‖a‖ ≤ 1`, `f ∈ closure (Set.range (E.act e))`,
`‖f - e‖ < ε`, and `E.act f a = e`. -/
theorem exists_act_eq_close {x : A.Obj} (e : E.carrier x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : E.carrier x) (a : A.Hom x x),
      ‖a‖ ≤ 1 ∧ f ∈ closure (Set.range fun b : A.Hom x x ↦ E.act e b) ∧
        ‖f - e‖ < ε ∧ E.act f a = e := by
  have hdense : (Submodule.span ℂ (Set.range fun p : E.carrier x × A.Hom x x ↦
      E.actCLM (x := x) (y := x) p.1 p.2)).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← E.dense_span_act_inner x]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨e', f, g, rfl⟩
    exact Submodule.subset_span ⟨(e', E.inner f g), rfl⟩
  have hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
  have : (CStarAlgebra.approximateUnit (A.Hom x x)).NeBot := hl.toIsApproximateUnit.neBot
  obtain ⟨a, f, ha, hf, hdist, hfac⟩ :=
    ContinuousLinearMap.exists_apply_eq_of_mem_topologicalClosure_span_right
      (E.actCLM (x := x) (y := x)) (fun z a b ↦ E.act_comp z a b)
      hl.eventually_norm hl.toIsApproximateUnit.tendsto_mul_left (by rw [hdense]; trivial) hε
  exact ⟨f, a, ha, hf, hdist, hfac⟩

/-- Cohen–Hewitt module factorization: every element `e : E.carrier x` factors as `e = E.act f a`
for some `f : E.carrier x` and `a : A.Hom x x`. -/
theorem exists_act_eq {x : A.Obj} (e : E.carrier x) :
    ∃ (f : E.carrier x) (a : A.Hom x x), E.act f a = e := by
  obtain ⟨f, a, -, -, -, hfac⟩ := E.exists_act_eq_close e one_pos
  exact ⟨f, a, hfac⟩

/-- Surjectivity of the diagonal right action `(f, a) ↦ E.act f a` at every object `x`. -/
theorem surjective_act_end (x : A.Obj) :
    Function.Surjective (fun p : E.carrier x × A.Hom x x ↦ E.act p.1 p.2) := fun e ↦ by
  obtain ⟨f, a, hfa⟩ := E.exists_act_eq e
  exact ⟨(f, a), hfa⟩

/-- Convergence along any net acting as a right approximate identity on `A.Hom x x`. -/
theorem tendsto_act_of_tendsto_mul_left {x : A.Obj} (e : E.carrier x) {ι : Type*} {F : Filter ι}
    {u : ι → A.Hom x x} (hu : ∀ a : A.Hom x x, Tendsto (fun i ↦ A.comp a (u i)) F (𝓝 a)) :
    Tendsto (fun i ↦ E.act e (u i)) F (𝓝 e) := by
  obtain ⟨f, a, rfl⟩ := E.exists_act_eq e
  exact (((E.actCLM (x := x) (y := x) f).continuous.tendsto a).comp (hu a)).congr
    fun i ↦ (E.act_comp f a (u i)).symm

/-- Convergence along any approximate unit: for every approximate unit filter `l` of `A.Hom x x`
and every `e : E.carrier x`, `E.act e u → e` along `l`. -/
theorem tendsto_act_approxUnit {x : A.Obj} (e : E.carrier x) {l : Filter (A.Hom x x)}
    (hl : l.IsApproximateUnit) :
    Tendsto (fun u : A.Hom x x ↦ E.act e u) l (𝓝 e) :=
  E.tendsto_act_of_tendsto_mul_left e hl.tendsto_mul_left

end Factorization

end LargeRightHilbertModule

/-! ### Small right Hilbert modules and representable modules -/

/-- A *(small) right Hilbert `A`-module* is a large right Hilbert `A`-module generated by a small
family indexed by a type in the morphism universe `v`. -/
structure RightHilbertModule (A : CStarCategory.{u, v})
    extends LargeRightHilbertModule.{u, v} A where
  /-- Small-generation witness. -/
  isSmallGenerated : toLargeRightHilbertModule.IsSmallGenerated

attribute [coe] RightHilbertModule.toLargeRightHilbertModule

/-- Canonical coercion from `RightHilbertModule A` to `LargeRightHilbertModule A`. -/
instance instCoeRightHilbertModuleLarge (A : CStarCategory.{u, v}) :
    CoeOut (RightHilbertModule A) (LargeRightHilbertModule.{u, v} A) :=
  ⟨RightHilbertModule.toLargeRightHilbertModule⟩

namespace RightHilbertModule

variable {A : CStarCategory.{u, v}}

lemma toLargeRightHilbertModule_injective :
    Function.Injective (RightHilbertModule.toLargeRightHilbertModule (A := A)) := by
  rintro ⟨E₁, _⟩ ⟨E₂, _⟩ rfl
  rfl

@[ext]
lemma ext {E₁ E₂ : RightHilbertModule A}
    (h : E₁.toLargeRightHilbertModule = E₂.toLargeRightHilbertModule) : E₁ = E₂ :=
  toLargeRightHilbertModule_injective h

@[simp, grind =]
lemma toLargeRightHilbertModule_inj {E₁ E₂ : RightHilbertModule A} :
    E₁.toLargeRightHilbertModule = E₂.toLargeRightHilbertModule ↔ E₁ = E₂ :=
  toLargeRightHilbertModule_injective.eq_iff

/-- Chosen `Type v` index type for a generating family of `E : RightHilbertModule A`. -/
def GenIdx (E : RightHilbertModule A) : Type v := E.isSmallGenerated.Idx

/-- Object assignment of the chosen generating family of `E : RightHilbertModule A`. -/
noncomputable def genObj (E : RightHilbertModule A) : E.GenIdx → A.Obj :=
  E.isSmallGenerated.objOf

/-- Chosen small generating family of `E : RightHilbertModule A`. -/
noncomputable def gen (E : RightHilbertModule A) : ∀ i : E.GenIdx, E.carrier (E.genObj i) :=
  E.isSmallGenerated.gen

/-- The chosen family `(E.genObj, E.gen)` generates `E` as a closed Hilbert `A`-submodule. -/
theorem generatedSubmodule_gen (E : RightHilbertModule A) :
    E.generatedSubmodule E.genObj E.gen = ⊤ :=
  E.isSmallGenerated.generatedSubmodule_eq_top

/-- Two natural families of continuous $\mathbb{C}$-linear maps out of `E : RightHilbertModule A`
agreeing on `E.gen` are equal everywhere. -/
theorem eq_on_of_eq_on_gen (E : RightHilbertModule A) {F : LargeRightHilbertModule.{u, v} A}
    (T₁ T₂ : ∀ x : A.Obj, E.carrier x →L[ℂ] F.carrier x)
    (hnat₁ : ∀ {x y : A.Obj} (e : E.carrier y) (a : A.Hom x y), T₁ x (E.act e a) = F.act (T₁ y e) a)
    (hnat₂ : ∀ {x y : A.Obj} (e : E.carrier y) (a : A.Hom x y), T₂ x (E.act e a) = F.act (T₂ y e) a)
    (heq : ∀ i : E.GenIdx, T₁ (E.genObj i) (E.gen i) = T₂ (E.genObj i) (E.gen i))
    (x : A.Obj) (e : E.carrier x) : T₁ x e = T₂ x e :=
  E.toLargeRightHilbertModule.eq_on_of_eq_on_gen E.generatedSubmodule_gen T₁ T₂ hnat₁ hnat₂ heq x e

end RightHilbertModule

/-- The underlying large right Hilbert `A`-module of the representable module `h_x`, with component
`A.Hom y x`, right action `A.comp`, and inner product `⟨e, f⟩ = e^* ∘ f`. -/
noncomputable def repLargeModule (A : CStarCategory.{u, v}) (x : A.Obj) :
    LargeRightHilbertModule.{u, v} A where
  carrier y := A.Hom y x
  act f g := A.comp f g
  act_add_left := A.add_comp
  act_smul_left := A.smul_comp
  act_add_right := A.comp_add
  act_smul_right := A.comp_smul
  act_comp := A.comp_assoc
  inner e f := A.comp (A.starHom e) f
  inner_add_right _ := A.comp_add _
  inner_smul_right c _ f := A.comp_smul c _ f
  inner_symm _ _ := by rw [A.starHom_comp, A.starHom_involutive]
  inner_act_right _ f g := (A.comp_assoc _ f g).symm
  inner_self_nonneg := A.star_comp_self_nonneg
  inner_self_eq_zero _ hf := A.star_comp_self_eq_zero_iff.mp hf
  norm_sq_eq f := (A.norm_star_comp_self f).symm

@[simp, grind =] lemma repLargeModule_carrier (A : CStarCategory.{u, v}) (x y : A.Obj) :
    (A.repLargeModule x).carrier y = A.Hom y x := rfl

@[simp, grind =] lemma repLargeModule_act (A : CStarCategory.{u, v}) {w y x : A.Obj}
    (f : A.Hom y x) (g : A.Hom w y) :
    (A.repLargeModule x).act f g = A.comp f g := rfl

@[simp, grind =] lemma repLargeModule_inner (A : CStarCategory.{u, v}) {w y x : A.Obj}
    (e : A.Hom y x) (f : A.Hom w x) :
    (A.repLargeModule x).inner e f = A.comp (A.starHom e) f := rfl

/-- Every representable large right Hilbert `A`-module `A.repLargeModule x` is small-generated via
an approximate unit of `A.Hom x x`. -/
theorem isSmallGenerated_repLargeModule (A : CStarCategory.{u, v}) (x : A.Obj) :
    (A.repLargeModule x).IsSmallGenerated := by
  refine ⟨A.Hom x x, fun _ ↦ x, fun u ↦ u, eq_top_iff.mpr fun y f _ ↦ ?_⟩
  let M := (A.repLargeModule x).generatedSubmodule (fun _ : A.Hom x x ↦ x) (fun u ↦ u)
  have hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
  have : (CStarAlgebra.approximateUnit (A.Hom x x)).NeBot := hl.toIsApproximateUnit.neBot
  refine (M.isClosed_sub y).mem_of_tendsto
    (A.tendsto_comp_approxUnit_left f hl.toIsApproximateUnit) (Eventually.of_forall fun u ↦ ?_)
  exact M.act_mem f ((A.repLargeModule x).mem_generatedSubmodule (fun _ : A.Hom x x ↦ x)
    (fun u ↦ u) u)

/-- The representable right Hilbert `A`-module `h_x` with component
`(repModule A x).carrier y = A.Hom y x`, right action `A.comp`, and inner product
`⟨a, b⟩ = a^* ∘ b`, generated by the endomorphism algebra `A.Hom x x` via an approximate unit. -/
noncomputable def repModule (A : CStarCategory.{u, v}) (x : A.Obj) : RightHilbertModule A where
  toLargeRightHilbertModule := A.repLargeModule x
  isSmallGenerated := A.isSmallGenerated_repLargeModule x

@[simp, grind =] lemma repModule_toLargeRightHilbertModule (A : CStarCategory.{u, v}) (x : A.Obj) :
    (A.repModule x).toLargeRightHilbertModule = A.repLargeModule x := rfl

lemma repModule_carrier (A : CStarCategory.{u, v}) (x y : A.Obj) :
    (A.repModule x).carrier y = A.Hom y x := rfl

lemma repModule_act (A : CStarCategory.{u, v}) {w y x : A.Obj} (f : A.Hom y x) (g : A.Hom w y) :
    (A.repModule x).act f g = A.comp f g := rfl

lemma repModule_inner (A : CStarCategory.{u, v}) {w y x : A.Obj} (e : A.Hom y x) (f : A.Hom w x) :
    (A.repModule x).inner e f = A.comp (A.starHom e) f := rfl

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open scoped ZeroAtInfty

/-- Positive non-vacuity witness on `ofCStarAlgebra ℂ`: the representable module has nontrivial
component space, is small-generated, and has a nontrivial lattice of closed Hilbert submodules. -/
theorem isSmallGenerated_repModule_complex :
    let A := ofCStarAlgebra.{0, 0} ℂ
    let E := A.repLargeModule PUnit.unit
    Nontrivial (E.carrier PUnit.unit) ∧ E.IsSmallGenerated ∧ Nontrivial (HilbertSubmodule E) := by
  intro A E
  let x : A.Obj := PUnit.unit
  let e : E.carrier x := (1 : ℂ)
  refine ⟨inferInstanceAs (Nontrivial ℂ), A.isSmallGenerated_repLargeModule x,
    ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩⟩
  have h1 : e ∈ (⊥ : HilbertSubmodule E).sub x := by
    rw [h]
    trivial
  rw [HilbertSubmodule.bot_sub, Submodule.mem_bot] at h1
  have he0 : (1 : ℂ) = 0 := h1
  exact one_ne_zero he0

/-- Positive non-vacuity witness on the non-unital $C^*$-category `ofCStarAlgebra C₀(ℕ, ℂ)`:
although the base $C^*$-category is not unital, its representable module has nontrivial component
space and is small-generated via its approximate unit. -/
theorem isSmallGenerated_repModule_zeroAtInfty_nat :
    let A := ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)
    let E := A.repLargeModule PUnit.unit
    ¬ A.IsUnital ∧ Nontrivial (E.carrier PUnit.unit) ∧ E.IsSmallGenerated := by
  intro A E
  obtain ⟨hnt, hnu⟩ := not_isUnital_ofCStarAlgebra_zeroAtInfty_nat
  exact ⟨hnu, hnt, A.isSmallGenerated_repLargeModule PUnit.unit⟩

/-- Negative witness for `IsSmallGenerated`: over the large discrete $C^*$-category on `Type 0`,
the constant-`ℂ` large right Hilbert module has nontrivial components yet is not
small-generated. -/
theorem not_isSmallGenerated_discrete_type :
    ∃ (A : CStarCategory.{1, 0}) (E : LargeRightHilbertModule.{1, 0} A),
      (∀ x : A.Obj, Nontrivial (E.carrier x)) ∧ ¬ E.IsSmallGenerated := by
  classical
  let S (x y : Type 0) : Submodule ℂ ℂ := if x = y then ⊤ else ⊥
  have hS_closed : ∀ x y, IsClosed (S x y : Set ℂ) := fun x y ↦ by
    by_cases h : x = y <;> simp [S, h, isClosed_univ]
  have hS_zero : ∀ {x y : Type 0} {c : ℂ}, x ≠ y → c ∈ S x y → c = 0 := fun hne hc ↦ by
    simpa [S, hne] using hc
  let D : CStarCategory.{1, 0} :=
    { Obj := Type 0
      Hom x y := S x y
      instCompleteSpace x y := (hS_closed x y).completeSpace_coe
      comp {x y z} f g := ⟨f.1 * g.1, by
        by_cases hyz : y = z
        · subst hyz
          by_cases hxy : x = y <;> [simp [S, hxy]; simp [S, hxy, hS_zero hxy g.2]]
        · simp [hS_zero hyz f.2]⟩
      comp_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
      add_comp _ _ _ := Subtype.ext (add_mul _ _ _)
      comp_add _ _ _ := Subtype.ext (mul_add _ _ _)
      smul_comp _ _ _ := Subtype.ext (mul_assoc _ _ _)
      comp_smul _ _ _ := Subtype.ext (by simp [smul_eq_mul, mul_left_comm])
      norm_comp_le f g := (norm_mul f.1 g.1).le
      starHom {x y} f := ⟨star f.1, by
        by_cases h : x = y
        · subst h; simp [S]
        · simp [hS_zero h f.2]⟩
      starHom_involutive _ := Subtype.ext (star_star _)
      starHom_add _ _ := Subtype.ext (star_add _ _)
      starHom_smul _ _ := Subtype.ext (by simp [smul_eq_mul])
      starHom_comp _ _ := Subtype.ext (star_mul _ _)
      norm_star_comp_self f := by
        change ‖star f.1 * f.1‖ = ‖f.1‖ ^ 2
        rw [CStarRing.norm_star_mul_self, sq]
      exists_star_comp_self {x y} f := by
        by_cases h : x = y
        · subst h; exact ⟨f, rfl⟩
        · exact ⟨0, Subtype.ext (by simp [hS_zero h f.2])⟩ }
  let E : LargeRightHilbertModule.{1, 0} D :=
    { carrier _ := ℂ
      act c a := c * a.1
      act_add_left _ _ _ := add_mul _ _ _
      act_smul_left _ _ _ := mul_assoc _ _ _
      act_add_right _ _ _ := mul_add _ _ _
      act_smul_right c e a := by change e * (c * a.1) = c * (e * a.1); ring
      act_comp _ _ _ := mul_assoc _ _ _
      inner {x y} e f := ⟨if x = y then star e * f else 0, by by_cases h : x = y <;> simp [S, h]⟩
      inner_add_right _ _ _ := Subtype.ext (by
        change (if _ = _ then _ else 0) = (if _ = _ then _ else 0) + (if _ = _ then _ else 0)
        split_ifs <;> [ring; simp])
      inner_smul_right _ _ _ := Subtype.ext (by
        change (if _ = _ then _ else 0) = _ • (if _ = _ then _ else 0)
        split_ifs <;> simp [smul_eq_mul, mul_left_comm])
      inner_symm {x y} e f := Subtype.ext (by
        change (if x = y then star e * f else 0) = star (if y = x then star f * e else 0)
        by_cases h : x = y
        · subst h; simp [mul_comm]
        · have h' : ¬ y = x := Ne.symm h; simp [h, h'])
      inner_act_right {w x y} e f g := Subtype.ext (by
        by_cases hwx : w = x
        · subst hwx; by_cases hwy : w = y <;> [simp [D, hwy, mul_assoc]; simp [D, hwy]]
        · simp [D, hS_zero hwx g.2])
      inner_self_nonneg {x} f := by
        have h : (⟨if x = x then star f * f else 0, by simp [S]⟩ : D.Hom x x) =
            D.comp (D.starHom (x := x) (y := x) ⟨f, by simp [S]⟩) ⟨f, by simp [S]⟩ :=
          Subtype.ext (by simp [D])
        exact h ▸ D.star_comp_self_nonneg _
      inner_self_eq_zero f hf := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        have h1 : star f * f = 0 := by simpa using congrArg Subtype.val hf
        rw [sq, ← CStarRing.norm_star_mul_self, h1, norm_zero]
      norm_sq_eq {x} f := by
        change ‖f‖ ^ 2 = ‖(⟨if x = x then star f * f else 0, by simp [S]⟩ : D.Hom x x).1‖
        simp [sq] }
  refine ⟨D, E, fun _ ↦ inferInstanceAs (Nontrivial ℂ), ?_⟩
  rintro ⟨ι, objOf, gen, hgen⟩
  have hsurj : Function.Surjective objOf := fun x ↦ by
    by_contra hx
    have hbot : E.generatedSpan objOf gen x = ⊥ := by
      rw [← le_bot_iff, E.generatedSpan_le_iff]
      refine ⟨fun i h ↦ absurd ⟨i, h⟩ hx, fun i a ↦ ?_⟩
      rw [Submodule.mem_bot]
      change gen i * a.1 = 0
      simp [hS_zero (fun h ↦ hx ⟨i, h.symm⟩) a.2]
    have h1 : (1 : ℂ) ∈ (E.generatedSubmodule objOf gen).sub x := by
      rw [hgen]
      trivial
    have hcl : (⊥ : Submodule ℂ ℂ).topologicalClosure = ⊥ :=
      le_antisymm
        ((⊥ : Submodule ℂ ℂ).topologicalClosure_minimal le_rfl (by simp))
        bot_le
    rw [E.generatedSubmodule_sub_eq_topologicalClosure, hbot, hcl, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  exact not_small_type.{0, 0} (small_of_surjective hsurj)

end Witnesses

end CStarCategory
