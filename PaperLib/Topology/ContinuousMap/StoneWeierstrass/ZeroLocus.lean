module

public import PaperLib.Topology.ContinuousMap.StoneWeierstrass.Unitization

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.StoneWeierstrass.Approximation
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Zero-Locus Stone–Weierstrass Theorem and Separable-Product Density

This module establishes the zero-locus Stone–Weierstrass characterization and the uniform density
of separated products on $C_0$:

1. **Zero-locus Stone–Weierstrass theorem**: On an $R_1$ space $X$, any non-unital
   $\star$-subalgebra $A \subseteq C_0(X, \mathbb{K})$ (or non-unital $\mathbb{R}$-subalgebra of
   $C_0(X, \mathbb{R})$) separating points outside its common zero locus $Z(A)$ has uniform
   closure equal to $\{g : \forall x \in Z(A),\, g(x) = 0\}$.
2. **Separable-product density**: On locally compact Hausdorff spaces $X$ and $Y$, the
   $\mathbb{K}$-linear span of separated products $f \boxtimes g$ is uniformly dense in
   $C_0(X \times Y, \mathbb{K})$.

## Main declarations

- `ZeroAtInftyContinuousMap.topologicalClosure_eq_vanishing_on_zeroLocus`,
  `ZeroAtInftyContinuousMap.real_topologicalClosure_eq_vanishing_on_zeroLocus`
- `ZeroAtInftyContinuousMap.topologicalClosure_span_prodMul_eq_top`,
  `ZeroAtInftyContinuousMap.dense_span_prodMul`
-/

@[expose] public section

open OnePoint Set
open scoped ZeroAtInfty

/-! ### Zero-locus Stone–Weierstrass and separable-product density -/

namespace ZeroAtInftyContinuousMap

section ZeroLocusAndProduct

section ZeroLocusAux

variable {X : Type*} [TopologicalSpace X]

private def inZeroClass (Z : Set X) : OnePoint X → Prop :=
  OnePoint.rec True (· ∈ Z)

private def zeroClassSetoid (Z : Set X) : Setoid (OnePoint X) where
  r p q := p = q ∨ (inZeroClass Z p ∧ inZeroClass Z q)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun ⟨hp, hq⟩ ↦ Or.inr ⟨hq, hp⟩)
      trans := fun h₁ h₂ ↦ by
        rcases h₁ with rfl | ⟨hp, hq⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨_, hr⟩
          · exact Or.inr ⟨hp, hq⟩
          · exact Or.inr ⟨hp, hr⟩ }

private def zeroClassQuotientMap (Z : Set X) : C(OnePoint X, Quotient (zeroClassSetoid Z)) where
  toFun := Quotient.mk (zeroClassSetoid Z)
  continuous_toFun := continuous_quotient_mk'

private def descendZeroClass {E : Type*} [TopologicalSpace E] {Z : Set X}
    (h : C(OnePoint X, E)) (hh : ∀ x ∈ Z, h x = h ∞) :
    C(Quotient (zeroClassSetoid Z), E) :=
  have hconst : ∀ p : OnePoint X, inZeroClass Z p → h p = h ∞ := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => rfl
    | coe x => exact hh x hp
  { toFun := Quotient.lift h fun p q hpq ↦ by
      rcases hpq with rfl | ⟨hp, hq⟩
      · rfl
      · exact (hconst p hp).trans (hconst q hq).symm
    continuous_toFun := continuous_coinduced_dom.mpr h.continuous }

private def liftedOnePointStarSubalgebra [R1Space X] {𝕜 : Type*} [RCLike 𝕜]
    (A : NonUnitalStarSubalgebra 𝕜 C₀(X, 𝕜)) : StarSubalgebra 𝕜 C(OnePoint X, 𝕜) where
  carrier := {h : C(OnePoint X, 𝕜) | h.toZeroAtInfty ∈ A}
  mul_mem' {h₁ h₂} hh₁ hh₂ := by
    have hmul : (h₁ * h₂).toZeroAtInfty =
        h₁.toZeroAtInfty * h₂.toZeroAtInfty + h₁ ∞ • h₂.toZeroAtInfty +
          h₂ ∞ • h₁.toZeroAtInfty := by
      ext x
      change h₁ x * h₂ x - h₁ ∞ * h₂ ∞ =
        (h₁ x - h₁ ∞) * (h₂ x - h₂ ∞) + h₁ ∞ * (h₂ x - h₂ ∞) + h₂ ∞ * (h₁ x - h₁ ∞)
      ring
    change (h₁ * h₂).toZeroAtInfty ∈ A
    rw [hmul]
    exact add_mem (add_mem (mul_mem hh₁ hh₂) (A.toSubmodule.smul_mem (h₁ ∞) hh₂))
      (A.toSubmodule.smul_mem (h₂ ∞) hh₁)
  one_mem' := by
    change (1 : C(OnePoint X, 𝕜)).toZeroAtInfty ∈ A
    have h1 : (1 : C(OnePoint X, 𝕜)) = ContinuousMap.const (OnePoint X) 1 := rfl
    rw [h1, ContinuousMap.toZeroAtInfty_const]
    exact zero_mem A
  add_mem' {h₁ h₂} hh₁ hh₂ := by
    change (h₁ + h₂).toZeroAtInfty ∈ A
    rw [ContinuousMap.toZeroAtInfty_add]
    exact add_mem hh₁ hh₂
  zero_mem' := by
    change (0 : C(OnePoint X, 𝕜)).toZeroAtInfty ∈ A
    rw [ContinuousMap.toZeroAtInfty_zero]
    exact zero_mem A
  algebraMap_mem' r := by
    change (algebraMap 𝕜 C(OnePoint X, 𝕜) r).toZeroAtInfty ∈ A
    have hr : algebraMap 𝕜 C(OnePoint X, 𝕜) r = ContinuousMap.const (OnePoint X) r := rfl
    rw [hr, ContinuousMap.toZeroAtInfty_const]
    exact zero_mem A
  star_mem' {h} hh := by
    change (star h).toZeroAtInfty ∈ A
    rw [ContinuousMap.toZeroAtInfty_star]
    exact star_mem hh

end ZeroLocusAux

section ZeroLocus

variable {X : Type*} [TopologicalSpace X] [R1Space X]

/-- **Zero-locus Stone–Weierstrass theorem (`RCLike` star-subalgebra form)**: on an `R₁`
topological space `X`, if a non-unital `⋆`-subalgebra `A ⊆ C₀(X, 𝕜)` separates distinct points
outside its common zero locus `zeroLocus A`, then the uniform closure of `A` consists precisely of
those functions in `C₀(X, 𝕜)` vanishing on `zeroLocus A`. -/
theorem topologicalClosure_eq_vanishing_on_zeroLocus {𝕜 : Type*} [RCLike 𝕜]
    (A : NonUnitalStarSubalgebra 𝕜 C₀(X, 𝕜))
    (hsep : ∀ ⦃x : X⦄, x ∉ zeroLocus (A : Set C₀(X, 𝕜)) →
      ∀ ⦃y : X⦄, y ∉ zeroLocus (A : Set C₀(X, 𝕜)) → x ≠ y → ∃ f ∈ A, f x ≠ f y) :
    (A.topologicalClosure : Set C₀(X, 𝕜)) =
      {g : C₀(X, 𝕜) | ∀ x ∈ zeroLocus (A : Set C₀(X, 𝕜)), g x = 0} := by
  let Z : Set X := zeroLocus (A : Set C₀(X, 𝕜))
  refine Subset.antisymm ?_ ?_
  · have hclosed : IsClosed {g : C₀(X, 𝕜) | ∀ x ∈ Z, g x = 0} := by
      have h_eq : {g : C₀(X, 𝕜) | ∀ x ∈ Z, g x = 0} = ⋂ x ∈ Z, {g : C₀(X, 𝕜) | g x = 0} := by
        ext g
        simp
      rw [h_eq]
      refine isClosed_biInter fun x _ ↦ ?_
      have hcont : Continuous (fun g : C₀(X, 𝕜) ↦ g x) := by
        simpa only [funext (evalCLM_apply (α := X) (β := 𝕜) 𝕜 x)] using
          (evalCLM (α := X) (β := 𝕜) 𝕜 x).continuous
      exact isClosed_eq hcont continuous_const
    exact closure_minimal (fun f hf x hx ↦ hx f hf) hclosed
  · intro g hg
    let q : C(OnePoint X, Quotient (zeroClassSetoid Z)) := zeroClassQuotientMap Z
    let Φ : C(Quotient (zeroClassSetoid Z), 𝕜) →⋆ₐ[𝕜] C(OnePoint X, 𝕜) :=
      ContinuousMap.compStarAlgHom' 𝕜 𝕜 q
    let A₁ := liftedOnePointStarSubalgebra A
    let B : StarSubalgebra 𝕜 C(Quotient (zeroClassSetoid Z), 𝕜) := A₁.comap Φ
    have hvanZ : ∀ {f : C₀(X, 𝕜)}, f ∈ A → ∀ x ∈ Z, f.toOnePoint x = f.toOnePoint ∞ := by
      intro f hf x hx
      rw [toOnePoint_coe, toOnePoint_infty]
      exact mem_zeroLocus.mp hx f hf
    have hdesc_mem : ∀ {f : C₀(X, 𝕜)} (hf : f ∈ A),
        descendZeroClass f.toOnePoint (hvanZ hf) ∈ B := by
      intro f hf
      change ((descendZeroClass f.toOnePoint (hvanZ hf)).comp q).toZeroAtInfty ∈ A
      have hcomp : (descendZeroClass f.toOnePoint (hvanZ hf)).comp q = f.toOnePoint :=
        ContinuousMap.ext fun _ ↦ rfl
      rw [hcomp, ContinuousMap.toZeroAtInfty_toOnePoint]
      exact hf
    have hB_sep : B.SeparatesPoints := by
      intro z₁ z₂ hz
      refine Quotient.inductionOn₂ z₁ z₂ (fun p₁ p₂ hpq ↦ ?_) hz
      by_cases hp₁ : inZeroClass Z p₁
      · have hp₂ : ¬ inZeroClass Z p₂ := fun hp₂ ↦
          hpq (Quotient.sound (Or.inr ⟨hp₁, hp₂⟩))
        induction p₂ using OnePoint.rec with
        | infty => exact absurd trivial hp₂
        | coe y =>
          have hyZ : y ∉ zeroLocus (A : Set C₀(X, 𝕜)) := hp₂
          rw [mem_zeroLocus] at hyZ
          push Not at hyZ
          obtain ⟨f, hfA, hfy⟩ := hyZ
          let F := descendZeroClass f.toOnePoint (hvanZ hfA)
          have hq₁ : Quotient.mk (zeroClassSetoid Z) p₁ = Quotient.mk (zeroClassSetoid Z) ∞ :=
            Quotient.sound (Or.inr ⟨hp₁, trivial⟩)
          refine ⟨⇑F, ⟨F, hdesc_mem hfA, rfl⟩, ?_⟩
          rw [hq₁]
          change f.toOnePoint ∞ ≠ f.toOnePoint y
          simpa only [toOnePoint_infty, toOnePoint_coe] using hfy.symm
      · induction p₁ using OnePoint.rec with
        | infty => exact absurd trivial hp₁
        | coe x =>
          have hxZ : x ∉ zeroLocus (A : Set C₀(X, 𝕜)) := hp₁
          by_cases hp₂ : inZeroClass Z p₂
          · have hxz : x ∉ zeroLocus (A : Set C₀(X, 𝕜)) := hxZ
            rw [mem_zeroLocus] at hxz
            push Not at hxz
            obtain ⟨f, hfA, hfx⟩ := hxz
            let F := descendZeroClass f.toOnePoint (hvanZ hfA)
            have hq₂ : Quotient.mk (zeroClassSetoid Z) p₂ = Quotient.mk (zeroClassSetoid Z) ∞ :=
              Quotient.sound (Or.inr ⟨hp₂, trivial⟩)
            refine ⟨⇑F, ⟨F, hdesc_mem hfA, rfl⟩, ?_⟩
            rw [hq₂]
            change f.toOnePoint x ≠ f.toOnePoint ∞
            simpa only [toOnePoint_coe, toOnePoint_infty] using hfx
          · induction p₂ using OnePoint.rec with
            | infty => exact absurd trivial hp₂
            | coe y =>
              have hxy : x ≠ y := fun h ↦ hpq (congrArg (Quotient.mk _ ∘ OnePoint.some) h)
              obtain ⟨f, hfA, hfxy⟩ := hsep hxZ hp₂ hxy
              let F := descendZeroClass f.toOnePoint (hvanZ hfA)
              refine ⟨⇑F, ⟨F, hdesc_mem hfA, rfl⟩, ?_⟩
              change f.toOnePoint x ≠ f.toOnePoint y
              simpa only [toOnePoint_coe] using hfxy
    have hB_top : B.topologicalClosure = ⊤ :=
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hB_sep
    let G := descendZeroClass g.toOnePoint
      (fun x hx ↦ by rw [toOnePoint_coe, toOnePoint_infty]; exact hg x hx)
    have hG_mem : G ∈ closure (B : Set C(Quotient (zeroClassSetoid Z), 𝕜)) := by
      change G ∈ B.topologicalClosure
      rw [hB_top]
      exact StarSubalgebra.mem_top
    have hΦ_cont : Continuous Φ := ContinuousMap.continuous_precomp q
    have hg₁ : g.toOnePoint ∈ closure (A₁ : Set C(OnePoint X, 𝕜)) := by
      have hΦG : Φ G ∈ closure (Φ '' (B : Set C(Quotient (zeroClassSetoid Z), 𝕜))) :=
        image_closure_subset_closure_image hΦ_cont ⟨G, hG_mem, rfl⟩
      have hΦG_eq : Φ G = g.toOnePoint := ContinuousMap.ext fun _ ↦ rfl
      rw [hΦG_eq] at hΦG
      refine closure_mono ?_ hΦG
      rintro _ ⟨H, hHB, rfl⟩
      exact hHB
    have hmap : ContinuousMap.toZeroAtInftyCLM X 𝕜 𝕜 g.toOnePoint ∈
        closure (ContinuousMap.toZeroAtInftyCLM X 𝕜 𝕜 '' (A₁ : Set C(OnePoint X, 𝕜))) :=
      image_closure_subset_closure_image (ContinuousMap.toZeroAtInftyCLM X 𝕜 𝕜).continuous
        ⟨g.toOnePoint, hg₁, rfl⟩
    rw [ContinuousMap.toZeroAtInftyCLM_apply, ContinuousMap.toZeroAtInfty_toOnePoint] at hmap
    refine closure_mono ?_ hmap
    rintro _ ⟨H, hHA₁, rfl⟩
    exact hHA₁

/-- **Zero-locus Stone–Weierstrass theorem (real subalgebra form)**: on an `R₁` topological space
`X`, if a non-unital `ℝ`-subalgebra `A ⊆ C₀(X, ℝ)` separates distinct points outside `zeroLocus A`,
then the uniform closure of `A` equals `{g : C₀(X, ℝ) | ∀ x ∈ zeroLocus A, g x = 0}`. -/
theorem real_topologicalClosure_eq_vanishing_on_zeroLocus
    (A : NonUnitalSubalgebra ℝ C₀(X, ℝ))
    (hsep : ∀ ⦃x : X⦄, x ∉ zeroLocus (A : Set C₀(X, ℝ)) →
      ∀ ⦃y : X⦄, y ∉ zeroLocus (A : Set C₀(X, ℝ)) → x ≠ y → ∃ f ∈ A, f x ≠ f y) :
    (A.topologicalClosure : Set C₀(X, ℝ)) =
      {g : C₀(X, ℝ) | ∀ x ∈ zeroLocus (A : Set C₀(X, ℝ)), g x = 0} := by
  let B : NonUnitalStarSubalgebra ℝ C₀(X, ℝ) :=
    { A with
      star_mem' := fun {f} hf ↦ by
        have hstar : star f = f := by
          ext x
          exact star_trivial (f x)
        rwa [hstar] }
  have hBA : (B : Set C₀(X, ℝ)) = A := rfl
  have hBsep : ∀ ⦃x : X⦄, x ∉ zeroLocus (B : Set C₀(X, ℝ)) →
      ∀ ⦃y : X⦄, y ∉ zeroLocus (B : Set C₀(X, ℝ)) → x ≠ y → ∃ f ∈ B, f x ≠ f y := by
    intro x hx y hy hxy
    rw [hBA] at hx hy
    obtain ⟨f, hfA, hfxy⟩ := hsep hx hy hxy
    exact ⟨f, by rwa [← SetLike.mem_coe, hBA], hfxy⟩
  have hB := topologicalClosure_eq_vanishing_on_zeroLocus B hBsep
  change closure (A : Set C₀(X, ℝ)) = _
  change closure (B : Set C₀(X, ℝ)) = _ at hB
  simpa only [hBA] using hB

end ZeroLocus

section ProductDensity

variable {X Y 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] [RCLike 𝕜]

/-- On locally compact Hausdorff spaces `X` and `Y` over `RCLike 𝕜`, the topological closure of
the `𝕜`-linear span of separated products `{prodMul f g | f : C₀(X, 𝕜), g : C₀(Y, 𝕜)}` is all of
`C₀(X × Y, 𝕜)`. -/
theorem topologicalClosure_span_prodMul_eq_top :
    (Submodule.span 𝕜
      (Set.image2 (prodMul (X := X) (Y := Y) (R := 𝕜)) Set.univ Set.univ)).topologicalClosure =
      ⊤ := by
  let P : Set C₀(X × Y, 𝕜) := Set.image2 (prodMul (X := X) (Y := Y) (R := 𝕜)) Set.univ Set.univ
  let M : Submodule 𝕜 C₀(X × Y, 𝕜) := Submodule.span 𝕜 P
  have hP_mul : ∀ {h₁ h₂ : C₀(X × Y, 𝕜)}, h₁ ∈ P → h₂ ∈ P → h₁ * h₂ ∈ M := by
    rintro _ _ ⟨f₁, -, g₁, -, rfl⟩ ⟨f₂, -, g₂, -, rfl⟩
    rw [prodMul_mul]
    exact Submodule.subset_span ⟨f₁ * f₂, mem_univ _, g₁ * g₂, mem_univ _, rfl⟩
  have hM_mul : ∀ {u v : C₀(X × Y, 𝕜)}, u ∈ M → v ∈ M → u * v ∈ M := by
    intro u v hu hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · intro y hy
        exact hP_mul hx hy
      · rw [mul_zero]
        exact M.zero_mem
      · intro y₁ y₂ _ _ ih₁ ih₂
        rw [mul_add]
        exact M.add_mem ih₁ ih₂
      · intro c y _ ih
        rw [mul_smul_comm]
        exact M.smul_mem c ih
    · rw [zero_mul]
      exact M.zero_mem
    · intro x₁ x₂ _ _ ih₁ ih₂
      rw [add_mul]
      exact M.add_mem ih₁ ih₂
    · intro c x _ ih
      rw [smul_mul_assoc]
      exact M.smul_mem c ih
  have hM_star : ∀ {u : C₀(X × Y, 𝕜)}, u ∈ M → star u ∈ M := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨f, -, g, -, rfl⟩
      rw [star_prodMul]
      exact Submodule.subset_span ⟨star f, mem_univ _, star g, mem_univ _, rfl⟩
    · rw [star_zero]
      exact M.zero_mem
    · intro x₁ x₂ _ _ ih₁ ih₂
      rw [star_add]
      exact M.add_mem ih₁ ih₂
    · intro c x _ ih
      rw [star_smul]
      exact M.smul_mem (star c) ih
  let A : NonUnitalStarSubalgebra 𝕜 C₀(X × Y, 𝕜) :=
    { M with
      mul_mem' := hM_mul
      star_mem' := hM_star }
  have hvan : VanishesNowhere (A : Set C₀(X × Y, 𝕜)) := by
    rintro ⟨x, y⟩
    obtain ⟨u, hux, -⟩ := exists_apply_eq_one (𝕜 := 𝕜) x
    obtain ⟨v, hvy, -⟩ := exists_apply_eq_one (𝕜 := 𝕜) y
    refine ⟨prodMul u v, Submodule.subset_span ⟨u, mem_univ _, v, mem_univ _, rfl⟩, ?_⟩
    rw [prodMul_apply, hux, hvy, mul_one]
    exact one_ne_zero
  have hsep : SeparatesPoints (A : Set C₀(X × Y, 𝕜)) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
    by_cases hx : x₁ = x₂
    · subst hx
      have hy : y₁ ≠ y₂ := fun h ↦ hp (congrArg (Prod.mk x₁) h)
      obtain ⟨u, hux, -⟩ := exists_apply_eq_one (𝕜 := 𝕜) x₁
      obtain ⟨v, hvy₁, hvy₂⟩ := exists_apply_eq_one_apply_eq_zero (𝕜 := 𝕜) hy
      refine ⟨prodMul u v, Submodule.subset_span ⟨u, mem_univ _, v, mem_univ _, rfl⟩, ?_⟩
      rw [prodMul_apply, prodMul_apply, hux, hvy₁, hvy₂, mul_one, mul_zero]
      exact one_ne_zero
    · obtain ⟨u, hux₁, hux₂⟩ := exists_apply_eq_one_apply_eq_zero (𝕜 := 𝕜) hx
      obtain ⟨v, hvy₁, -⟩ := exists_apply_eq_one (𝕜 := 𝕜) y₁
      refine ⟨prodMul u v, Submodule.subset_span ⟨u, mem_univ _, v, mem_univ _, rfl⟩, ?_⟩
      rw [prodMul_apply, prodMul_apply, hux₁, hux₂, hvy₁, mul_one, zero_mul]
      exact one_ne_zero
  have hA_top : A.topologicalClosure = ⊤ :=
    nonUnitalStarSubalgebra_topologicalClosure_eq_top A hsep hvan
  have hA_coe : (A.topologicalClosure : Set C₀(X × Y, 𝕜)) = Set.univ :=
    congrArg SetLike.coe hA_top
  exact SetLike.ext' hA_coe

/-- On locally compact Hausdorff spaces `X` and `Y` over `RCLike 𝕜`, the `𝕜`-linear span of
separated products `{prodMul f g | f : C₀(X, 𝕜), g : C₀(Y, 𝕜)}` is uniformly dense in
`C₀(X × Y, 𝕜)`. -/
theorem dense_span_prodMul :
    Dense (Submodule.span 𝕜
      (Set.image2 (prodMul (X := X) (Y := Y) (R := 𝕜)) Set.univ Set.univ) :
      Set C₀(X × Y, 𝕜)) := by
  rw [dense_iff_closure_eq]
  exact congrArg SetLike.coe (topologicalClosure_span_prodMul_eq_top (X := X) (Y := Y) (𝕜 := 𝕜))

end ProductDensity

end ZeroLocusAndProduct

end ZeroAtInftyContinuousMap
