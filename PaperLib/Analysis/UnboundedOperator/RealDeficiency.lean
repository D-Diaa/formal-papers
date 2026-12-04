/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.GraphSymplectic
public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification

import PaperLib.Analysis.UnboundedOperator.Complexification
import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Deficiency Indices and Continuous Projection Stability for Real Symmetric Operators

Conjugation symmetry of Hilbert-space `L²` complexification `LinearPMap.complexifyL2` of real
unbounded operators on `WithLp 2 (TauCeti.Complexification H)`, equality of deficiency indices
`(m, m)`, exact isometric identification `K_+(A₀,ℂ) ≃ₗᵢ[ℝ] 𝒞(A₀)` (`dim 𝒞 = 2m`), continuous
variation of graph and boundary projections via Lax–Milgram, and projection-gap stability along
continuous operator families.

## Main declarations

* `WithLp.conjL2`, `WithLp.conjL2CLE`:
  the conjugation isometric involution `x + i y ↦ x - i y` on `WithLp 2 (Complexification H)`.
* `LinearPMap.isFormalAdjoint_complexifyL2_iff`,
  `LinearPMap.conjL2_mem_adjoint_domain_iff`, `LinearPMap.adjoint_complexifyL2_conjL2`:
  formal-adjoint equivalence and conjugation-commutation for `LinearPMap.complexifyL2`.
* `LinearPMap.deficiencyIndexPlus_eq_deficiencyIndexMinus_complexifyL2`:
  equality of deficiency indices `n_+(A₀,ℂ) = n_-(A₀,ℂ)` for densely defined real operators.
* `LinearPMap.deficiencyPlusEquivBoundarySpace`,
  `LinearPMap.rank_boundarySpace_eq_two_mul_deficiencyIndexPlus`,
  `LinearPMap.finrank_boundarySpace_eq_two_mul_finrank_deficiencyPlus`:
  direct `ℝ`-linear isometric equivalence `K_+(A₀,ℂ) ≃ₗᵢ[ℝ] 𝒞(A₀)` and `dim 𝒞 = 2m`.
* `Submodule.equivOfProjectionGapLtOne`,
  `LinearPMap.continuous_starProjection_sympGraph_of_boundedBelow`,
  `LinearPMap.continuous_starProjection_boundarySpace`,
  `LinearPMap.finrank_boundarySpace_const_of_continuous_starProjection`,
  `LinearPMap.finrank_boundarySpace_const_of_continuous_boundedBelow`:
  projection-gap stability (`‖P_U - P_V‖ < 1 ⇒ U ≃L[ℝ] V`) and constancy of the boundary
  dimension along continuous families of closed symmetric operators.
-/

@[expose] public section

noncomputable section

open Module TauCeti WithLp
open scoped InnerProductSpace LinearPMap Topology

/-! ### 1. Conjugation on `WithLp 2 (Complexification H)` -/

namespace WithLp

section ConjL2

/-- Complex conjugation `x + i y ↦ x - i y` on the Hilbert-norm complexification
`WithLp 2 (Complexification H)`. -/
def conjL2 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (z : WithLp 2 (Complexification H)) : WithLp 2 (Complexification H) :=
  WithLp.toLp 2 (Complexification.conj H (WithLp.ofLp z))

section ConjL2Lemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem conjL2_def (z : WithLp 2 (Complexification H)) :
    conjL2 H z = WithLp.toLp 2 (Complexification.conj H (WithLp.ofLp z)) := rfl

@[simp, grind =]
theorem ofLp_conjL2 (z : WithLp 2 (Complexification H)) :
    WithLp.ofLp (conjL2 H z) = Complexification.conj H (WithLp.ofLp z) := rfl

@[simp, grind =]
theorem conjL2_conjL2 (z : WithLp 2 (Complexification H)) :
    conjL2 H (conjL2 H z) = z := by
  apply WithLp.ofLp_injective 2
  simp

@[simp]
theorem conjL2_add (z w : WithLp 2 (Complexification H)) :
    conjL2 H (z + w) = conjL2 H z + conjL2 H w := by
  apply WithLp.ofLp_injective 2
  simp

@[simp]
theorem conjL2_smul (c : ℂ) (z : WithLp 2 (Complexification H)) :
    conjL2 H (c • z) = star c • conjL2 H z := by
  apply WithLp.ofLp_injective 2
  simp only [ofLp_conjL2, WithLp.ofLp_smul, map_smulₛₗ]
  rfl

@[simp]
theorem norm_conjL2 (z : WithLp 2 (Complexification H)) :
    ‖conjL2 H z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
    WithLp.complexification_norm_sq_eq]
  simp [norm_neg]

end ConjL2Lemmas

/-- Conjugation on `WithLp 2 (Complexification H)` bundled as a real continuous linear equivalence.
-/
def conjL2CLE (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    WithLp 2 (Complexification H) ≃L[ℝ] WithLp 2 (Complexification H) where
  toFun := conjL2 H
  invFun := conjL2 H
  map_add' := conjL2_add
  map_smul' r z := by simpa using conjL2_smul (r : ℂ) z
  left_inv := conjL2_conjL2
  right_inv := conjL2_conjL2
  continuous_toFun :=
    (AddMonoidHomClass.isometry_of_norm (AddMonoidHom.mk' (conjL2 H) conjL2_add)
      norm_conjL2).lipschitzWith.continuous
  continuous_invFun :=
    (AddMonoidHomClass.isometry_of_norm (AddMonoidHom.mk' (conjL2 H) conjL2_add)
      norm_conjL2).lipschitzWith.continuous

@[simp]
theorem conjL2CLE_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (z : WithLp 2 (Complexification H)) :
    conjL2CLE H z = conjL2 H z := rfl

end ConjL2

end WithLp

/-! ### 2. `L²` complexification of real unbounded operators and deficiency indices -/

namespace LinearPMap

section ComplexifyL2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

@[simp]
theorem isFormalAdjoint_complexifyL2_iff (A : H →ₗ.[ℝ] H) :
    A.complexifyL2.IsFormalAdjoint A.complexifyL2 ↔ A.IsFormalAdjoint A := by
  constructor
  · intro h x y
    have hx : WithLp.toLp 2 (Complexification.ofReal (x : H)) ∈ A.complexifyL2.domain := by
      rw [mem_complexifyL2_domain]; exact ⟨by simp, by simp⟩
    have hy : WithLp.toLp 2 (Complexification.ofReal (y : H)) ∈ A.complexifyL2.domain := by
      rw [mem_complexifyL2_domain]; exact ⟨by simp, by simp⟩
    have hre := congrArg Complex.re (h ⟨_, hx⟩ ⟨_, hy⟩)
    simp only [WithLp.complexification_re_inner, complexifyL2_apply_re,
      complexifyL2_apply_im, Complexification.ofReal_re,
      Complexification.ofReal_im] at hre
    have hz0 : (⟨(0 : H), A.domain.zero_mem⟩ : A.domain) = 0 := rfl
    simpa only [hz0, map_zero, inner_zero_left, inner_zero_right, add_zero] using hre
  · intro h z w
    have hzd := (mem_complexifyL2_domain A z).mp z.2
    have hwd := (mem_complexifyL2_domain A w).mp w.2
    let zr : A.domain := ⟨(WithLp.ofLp (z : WithLp 2 (Complexification H))).re, hzd.1⟩
    let zi : A.domain := ⟨(WithLp.ofLp (z : WithLp 2 (Complexification H))).im, hzd.2⟩
    let wr : A.domain := ⟨(WithLp.ofLp (w : WithLp 2 (Complexification H))).re, hwd.1⟩
    let wi : A.domain := ⟨(WithLp.ofLp (w : WithLp 2 (Complexification H))).im, hwd.2⟩
    apply Complex.ext
    · simp only [WithLp.complexification_re_inner, complexifyL2_apply_re, complexifyL2_apply_im]
      exact congrArg₂ (· + ·) (h zr wr) (h zi wi)
    · simp only [WithLp.complexification_im_inner, complexifyL2_apply_re, complexifyL2_apply_im]
      exact congrArg₂ (· - ·) (h zr wi) (h zi wr)

variable [CompleteSpace H]

theorem conjL2_mem_adjoint_domain_iff (A : H →ₗ.[ℝ] H)
    (z : WithLp 2 (Complexification H)) :
    conjL2 H z ∈ A.complexifyL2†.domain ↔ z ∈ A.complexifyL2†.domain := by
  rw [adjoint_complexifyL2 A, mem_complexifyL2_domain, mem_complexifyL2_domain]
  simp [A†.domain.neg_mem_iff]

private lemma apply_eq_of_eq {E : Type*} [AddCommGroup E] [Module ℂ E] {S T : E →ₗ.[ℂ] E}
    (h : S = T) {x : E} (hxS : x ∈ S.domain) (hxT : x ∈ T.domain) :
    S ⟨x, hxS⟩ = T ⟨x, hxT⟩ := by
  subst h; rfl

theorem adjoint_complexifyL2_conjL2 (A : H →ₗ.[ℝ] H)
    (z : A.complexifyL2†.domain) :
    A.complexifyL2† ⟨conjL2 H z, (conjL2_mem_adjoint_domain_iff A z).mpr z.2⟩ =
      conjL2 H (A.complexifyL2† z) := by
  have hadj := adjoint_complexifyL2 A
  have hzd : (z : WithLp 2 (Complexification H)) ∈ A†.complexifyL2.domain := hadj ▸ z.2
  have hcd : conjL2 H z ∈ A†.complexifyL2.domain :=
    hadj ▸ (conjL2_mem_adjoint_domain_iff A z).mpr z.2
  rw [apply_eq_of_eq hadj ((conjL2_mem_adjoint_domain_iff A z).mpr z.2) hcd,
    apply_eq_of_eq hadj z.2 hzd]
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · simp [complexifyL2_apply_re]
  · have hlhs : (WithLp.ofLp (A†.complexifyL2 ⟨conjL2 H z, hcd⟩)).im =
        A† ⟨(WithLp.ofLp (conjL2 H (z : WithLp 2 (Complexification H)))).im,
          ((mem_complexifyL2_domain A† (conjL2 H z)).mp hcd).2⟩ :=
      complexifyL2_apply_im A† ⟨conjL2 H z, hcd⟩
    have hrhs : (WithLp.ofLp (conjL2 H (A†.complexifyL2 ⟨z, hzd⟩))).im =
        -A† ⟨(WithLp.ofLp (z : WithLp 2 (Complexification H))).im,
          ((mem_complexifyL2_domain A† z).mp hzd).2⟩ := by
      rw [ofLp_conjL2, Complexification.conj_im, complexifyL2_apply_im]
    have hsub : (⟨(WithLp.ofLp (conjL2 H (z : WithLp 2 (Complexification H)))).im,
        ((mem_complexifyL2_domain A† (conjL2 H z)).mp hcd).2⟩ : A†.domain) =
        -⟨(WithLp.ofLp (z : WithLp 2 (Complexification H))).im,
          ((mem_complexifyL2_domain A† z).mp hzd).2⟩ := by
      apply Subtype.ext; simp
    rw [hlhs, hrhs]
    exact (congrArg A† hsub).trans (A†.map_neg _)

/-- **Equal deficiency indices (`prdefect (i)`).** For any real operator `A₀`,
complex conjugation induces a conjugate-linear isometric bijection between `K_+(A₀,ℂ)` and
`K_-(A₀,ℂ)`, so `n_+(A₀,ℂ) = n_-(A₀,ℂ)`. -/
theorem deficiencyIndexPlus_eq_deficiencyIndexMinus_complexifyL2 (A₀ : H →ₗ.[ℝ] H) :
    A₀.complexifyL2.deficiencyIndexPlus = A₀.complexifyL2.deficiencyIndexMinus := by
  have hmem : ∀ z : WithLp 2 (Complexification H),
      z ∈ A₀.complexifyL2.deficiencyPlus ↔ conjL2 H z ∈ A₀.complexifyL2.deficiencyMinus := by
    intro z
    rw [mem_deficiencyPlus_iff, mem_deficiencyMinus_iff]
    constructor
    · rintro ⟨hz, hTz⟩
      refine ⟨(conjL2_mem_adjoint_domain_iff A₀ z).mpr hz, ?_⟩
      rw [adjoint_complexifyL2_conjL2 A₀ ⟨z, hz⟩, hTz, conjL2_smul]
      have hI : star Complex.I = -Complex.I := Complex.conj_I
      rw [hI]
    · rintro ⟨hz, hTz⟩
      have hz0 : z ∈ A₀.complexifyL2†.domain := (conjL2_mem_adjoint_domain_iff A₀ z).mp hz
      refine ⟨hz0, ?_⟩
      have hconj := adjoint_complexifyL2_conjL2 A₀ ⟨conjL2 H z, hz⟩
      have hss : (⟨conjL2 H (conjL2 H z), (conjL2_mem_adjoint_domain_iff A₀ (conjL2 H z)).mpr hz⟩ :
          A₀.complexifyL2†.domain) = ⟨z, hz0⟩ := Subtype.ext (conjL2_conjL2 z)
      rw [hss] at hconj
      have hI : star (-Complex.I) = Complex.I := by
        change (starRingEnd ℂ) (-Complex.I) = Complex.I
        rw [_root_.map_neg, Complex.conj_I, neg_neg]
      rw [hconj, hTz, conjL2_smul, hI, conjL2_conjL2]
  let e : A₀.complexifyL2.deficiencyPlus ≃+ A₀.complexifyL2.deficiencyMinus :=
    { toFun := fun z ↦ ⟨conjL2 H z, (hmem z).mp z.2⟩
      invFun := fun w ↦ ⟨conjL2 H w, (hmem (conjL2 H w)).mpr (by simp [w.2])⟩
      left_inv := fun z ↦ Subtype.ext (conjL2_conjL2 (z : WithLp 2 (Complexification H)))
      right_inv := fun w ↦ Subtype.ext (conjL2_conjL2 (w : WithLp 2 (Complexification H)))
      map_add' := fun z₁ z₂ ↦ Subtype.ext (conjL2_add _ _) }
  rw [deficiencyIndexPlus_def, deficiencyIndexMinus_def]
  exact rank_eq_of_equiv_equiv (starRingEnd ℂ) e (star_involutive.bijective)
    fun c z ↦ Subtype.ext (conjL2_smul c (z : WithLp 2 (Complexification H)))

/-- Direct `ℝ`-linear isometric equivalence `K_+(A₀,ℂ) ≃ₗᵢ[ℝ] 𝒞(A₀)` sending
`x + i y ↦ (x, -y)` between the positive deficiency subspace of `A₀.complexifyL2` and the
graph boundary space `𝒞(A₀) = graph(A₀*) ⊖ graph(A₀)`. -/
def deficiencyPlusEquivBoundarySpace {A₀ : H →ₗ.[ℝ] H} (hd : Dense (A₀.domain : Set H)) :
    A₀.complexifyL2.deficiencyPlus ≃ₗᵢ[ℝ] A₀.boundarySpace := by
  let e : A₀.complexifyL2.deficiencyPlus ≃ₗ[ℝ] A₀.boundarySpace :=
    { toFun := fun u ↦ ⟨WithLp.toLp 2
          ((WithLp.ofLp (u : WithLp 2 (Complexification H))).re,
            -(WithLp.ofLp (u : WithLp 2 (Complexification H))).im), by
        obtain ⟨hu_dom, hu_eq⟩ := (mem_deficiencyPlus_iff _ _).mp u.2
        have hu' : (u : WithLp 2 (Complexification H)) ∈ A₀†.complexifyL2.domain :=
          adjoint_complexifyL2 A₀ ▸ hu_dom
        have hud := (mem_complexifyL2_domain A₀† u).mp hu'
        have heq : A₀†.complexifyL2 ⟨u, hu'⟩ = Complex.I • (u : WithLp 2 (Complexification H)) :=
          (apply_eq_of_eq (adjoint_complexifyL2 A₀) hu_dom hu').symm.trans hu_eq
        have hre : A₀† ⟨(WithLp.ofLp (u : WithLp 2 (Complexification H))).re, hud.1⟩ =
            -(WithLp.ofLp (u : WithLp 2 (Complexification H))).im := by
          simpa [complexifyL2_apply_re] using
            congrArg (fun q : WithLp 2 (Complexification H) ↦ (WithLp.ofLp q).re) heq
        have him : A₀† ⟨(WithLp.ofLp (u : WithLp 2 (Complexification H))).im, hud.2⟩ =
            (WithLp.ofLp (u : WithLp 2 (Complexification H))).re := by
          simpa [complexifyL2_apply_im] using
            congrArg (fun q : WithLp 2 (Complexification H) ↦ (WithLp.ofLp q).im) heq
        rw [mem_boundarySpace_iff, mem_sympGraph_iff, Submodule.mem_orthogonal]
        refine ⟨⟨⟨_, hud.1⟩, rfl, hre⟩, fun q hq ↦ ?_⟩
        obtain ⟨z, hz1, hz2⟩ := (mem_sympGraph_iff A₀ q).mp hq
        rw [WithLp.prod_inner_apply]
        change ⟪(WithLp.ofLp q).1, (WithLp.ofLp (u : WithLp 2 (Complexification H))).re⟫_ℝ +
          ⟪(WithLp.ofLp q).2, -(WithLp.ofLp (u : WithLp 2 (Complexification H))).im⟫_ℝ = 0
        have hadj_im := adjoint_isFormalAdjoint hd
          ⟨(WithLp.ofLp (u : WithLp 2 (Complexification H))).im, hud.2⟩ z
        rw [← hz1, ← hz2, inner_neg_right, ← him]
        linarith [real_inner_comm (z : H)
            (A₀† ⟨(WithLp.ofLp (u : WithLp 2 (Complexification H))).im, hud.2⟩),
          real_inner_comm (A₀ z) (WithLp.ofLp (u : WithLp 2 (Complexification H))).im, hadj_im]⟩
      invFun := fun p ↦ ⟨WithLp.toLp 2 ⟨(WithLp.ofLp (p : WithLp 2 (H × H))).1,
          -(WithLp.ofLp (p : WithLp 2 (H × H))).2⟩, by
        obtain ⟨hp1, hp2⟩ := (mem_boundarySpace_iff A₀ _).mp p.2
        obtain ⟨x, hx1, hx2⟩ := (mem_sympGraph_iff A₀† _).mp hp1
        have hpair : ∀ z : A₀.domain, ⟪-(WithLp.ofLp (p : WithLp 2 (H × H))).1, (z : H)⟫_ℝ =
            ⟪(WithLp.ofLp (p : WithLp 2 (H × H))).2, A₀ z⟫_ℝ := fun z ↦ by
          have h0 := (Submodule.mem_orthogonal _ _).mp hp2
            (WithLp.toLp 2 ((z : H), A₀ z)) (A₀.mem_sympGraph z)
          rw [WithLp.prod_inner_apply] at h0
          change ⟪(z : H), (WithLp.ofLp (p : WithLp 2 (H × H))).1⟫_ℝ +
            ⟪A₀ z, (WithLp.ofLp (p : WithLp 2 (H × H))).2⟫_ℝ = 0 at h0
          rw [inner_neg_left, real_inner_comm (A₀ z), real_inner_comm (z : H)]
          linarith
        have hy_dom : (WithLp.ofLp (p : WithLp 2 (H × H))).2 ∈ A₀†.domain :=
          mem_adjoint_domain_of_exists _ ⟨-(WithLp.ofLp (p : WithLp 2 (H × H))).1, hpair⟩
        have hy_eq : A₀† ⟨(WithLp.ofLp (p : WithLp 2 (H × H))).2, hy_dom⟩ =
            -(WithLp.ofLp (p : WithLp 2 (H × H))).1 :=
          adjoint_apply_eq hd ⟨_, hy_dom⟩ hpair
        have hx_dom : (WithLp.ofLp (p : WithLp 2 (H × H))).1 ∈ A₀†.domain := hx1 ▸ x.2
        have hx_eq : A₀† ⟨(WithLp.ofLp (p : WithLp 2 (H × H))).1, hx_dom⟩ =
            (WithLp.ofLp (p : WithLp 2 (H × H))).2 := by
          have hsub : (⟨(WithLp.ofLp (p : WithLp 2 (H × H))).1, hx_dom⟩ : A₀†.domain) = x :=
            Subtype.ext hx1.symm
          rw [hsub, hx2]
        let w : WithLp 2 (Complexification H) :=
          WithLp.toLp 2 ⟨(WithLp.ofLp (p : WithLp 2 (H × H))).1,
            -(WithLp.ofLp (p : WithLp 2 (H × H))).2⟩
        have hwd : w ∈ A₀†.complexifyL2.domain := by
          rw [mem_complexifyL2_domain]
          exact ⟨by simpa [w] using hx_dom, by simpa [w] using A₀†.domain.neg_mem hy_dom⟩
        have hadj_mem : w ∈ A₀.complexifyL2†.domain := (adjoint_complexifyL2 A₀).symm ▸ hwd
        refine (mem_deficiencyPlus_iff _ _).mpr ⟨hadj_mem, ?_⟩
        refine (apply_eq_of_eq (adjoint_complexifyL2 A₀) hadj_mem hwd).trans
          (WithLp.ofLp_injective 2 (Complexification.ext ?_ ?_))
        · simpa [w, complexifyL2_apply_re] using hx_eq
        · simp only [w, complexifyL2_apply_im, WithLp.ofLp_smul, Complexification.smul_im,
            Complex.I_re, zero_smul, Complex.I_im, one_smul, add_zero]
          have hneg : (⟨-(WithLp.ofLp (p : WithLp 2 (H × H))).2,
              ((mem_complexifyL2_domain A₀† w).mp hwd).2⟩ : A₀†.domain) =
              -⟨(WithLp.ofLp (p : WithLp 2 (H × H))).2, hy_dom⟩ := Subtype.ext rfl
          change A₀† ⟨-(WithLp.ofLp (p : WithLp 2 (H × H))).2, _⟩ = _
          rw [hneg, A₀†.map_neg, hy_eq, neg_neg]⟩
      map_add' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (neg_add _ _)))
      map_smul' := fun r u ↦ by
        have hsmul : ((r • u : A₀.complexifyL2.deficiencyPlus) :
            WithLp 2 (Complexification H)) = (r : ℂ) • (u : WithLp 2 (Complexification H)) := rfl
        apply Subtype.ext
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · change (WithLp.ofLp ((r • u : A₀.complexifyL2.deficiencyPlus) :
              WithLp 2 (Complexification H))).re =
            r • (WithLp.ofLp (u : WithLp 2 (Complexification H))).re
          rw [hsmul]
          simp
        · change -(WithLp.ofLp ((r • u : A₀.complexifyL2.deficiencyPlus) :
              WithLp 2 (Complexification H))).im =
            r • -(WithLp.ofLp (u : WithLp 2 (Complexification H))).im
          rw [hsmul]
          simp
      left_inv := fun u ↦
        Subtype.ext (WithLp.ofLp_injective 2 (Complexification.ext rfl (neg_neg _)))
      right_inv := fun p ↦ Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (neg_neg _))) }
  exact
    { toLinearEquiv := e
      norm_map' := fun u ↦ by
        have hsq : ‖(e u : WithLp 2 (H × H))‖ ^ 2 =
            ‖(u : WithLp 2 (Complexification H))‖ ^ 2 := by
          change ‖WithLp.toLp 2 ((WithLp.ofLp (u : WithLp 2 (Complexification H))).re,
            -(WithLp.ofLp (u : WithLp 2 (Complexification H))).im)‖ ^ 2 =
            ‖(u : WithLp 2 (Complexification H))‖ ^ 2
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.complexification_norm_sq_eq]
          simp [norm_neg]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- **Boundary-space dimension (`prdefect (ii)`).** For any densely defined real operator `A₀`,
`rank ℝ 𝒞(A₀) = 2 * n_+(A₀,ℂ)` as cardinals. -/
theorem rank_boundarySpace_eq_two_mul_deficiencyIndexPlus {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) :
    Module.rank ℝ A₀.boundarySpace = 2 * A₀.complexifyL2.deficiencyIndexPlus := by
  rw [← (deficiencyPlusEquivBoundarySpace hd).toLinearEquiv.rank_eq,
    deficiencyIndexPlus_def, rank_real_of_complex]

/-- Finite-dimensional form of `prdefect (ii)`: `finrank ℝ 𝒞(A₀) = 2 * finrank ℂ K_+(A₀,ℂ)`. -/
theorem finrank_boundarySpace_eq_two_mul_finrank_deficiencyPlus {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) :
    Module.finrank ℝ A₀.boundarySpace = 2 * Module.finrank ℂ A₀.complexifyL2.deficiencyPlus := by
  rw [← (deficiencyPlusEquivBoundarySpace hd).toLinearEquiv.finrank_eq, finrank_real_of_complex]

theorem finiteDimensional_boundarySpace_iff_deficiencyPlus {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) :
    FiniteDimensional ℝ A₀.boundarySpace ↔ FiniteDimensional ℂ A₀.complexifyL2.deficiencyPlus := by
  have heqv : FiniteDimensional ℝ A₀.boundarySpace ↔
      FiniteDimensional ℝ A₀.complexifyL2.deficiencyPlus :=
    ⟨fun _ ↦ Module.Finite.equiv (deficiencyPlusEquivBoundarySpace hd).symm.toLinearEquiv,
      fun _ ↦ Module.Finite.equiv (deficiencyPlusEquivBoundarySpace hd).toLinearEquiv⟩
  rw [heqv]
  exact ⟨fun _ ↦ Module.Finite.of_restrictScalars_finite ℝ ℂ _,
    fun _ ↦ Module.Finite.trans ℂ _⟩

end ComplexifyL2

end LinearPMap

/-! ### 3. Projection gap and constancy of boundary dimension (`prc2`) -/

section ProjectionStability

/-- **Projection-gap isomorphism.** If two closed subspaces `U, V` of an inner product space
satisfy `‖P_U - P_V‖ < 1`, then `U` and `V` are continuously linearly equivalent. -/
theorem Submodule.equivOfProjectionGapLtOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U V : Submodule ℝ E}
    [CompleteSpace U] [CompleteSpace V] [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hgap : ‖U.starProjection - V.starProjection‖ < 1) :
    Nonempty (U ≃L[ℝ] V) := by
  let L : U →L[ℝ] V := V.orthogonalProjectionOnto ∘L U.subtypeL
  let M : V →L[ℝ] U := U.orthogonalProjectionOnto ∘L V.subtypeL
  have hML : ‖ContinuousLinearMap.id ℝ U - M ∘L L‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun u ↦ ?_)
      (by nlinarith [norm_nonneg (U.starProjection - V.starProjection)])
    have hval : ((ContinuousLinearMap.id ℝ U - M ∘L L) u : E) =
        ((U.starProjection - V.starProjection) ^ 2) (u : E) := by
      have hid := Submodule.starProjection_eq_self_iff.mpr u.2
      have hsq := congrArg (fun T : E →L[ℝ] E ↦ T (u : E))
        (Submodule.starProjection_sub_starProjection_sq_mul_starProjection U V)
      simp only [sub_apply, mul_apply_eq_comp, hid] at hsq
      exact hsq.symm
    rw [show ‖(ContinuousLinearMap.id ℝ U - M ∘L L) u‖ =
        ‖((ContinuousLinearMap.id ℝ U - M ∘L L) u : E)‖ from rfl, hval]
    calc ‖((U.starProjection - V.starProjection) ^ 2) (u : E)‖
        ≤ ‖(U.starProjection - V.starProjection) ^ 2‖ * ‖(u : E)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖U.starProjection - V.starProjection‖ ^ 2 * ‖u‖ :=
          mul_le_mul_of_nonneg_right (norm_pow_le' _ Nat.zero_lt_two) (norm_nonneg u)
  have hLM : ‖ContinuousLinearMap.id ℝ V - L ∘L M‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_)
      (by nlinarith [norm_nonneg (U.starProjection - V.starProjection)])
    have hval : ((ContinuousLinearMap.id ℝ V - L ∘L M) v : E) =
        ((V.starProjection - U.starProjection) ^ 2) (v : E) := by
      have hid := Submodule.starProjection_eq_self_iff.mpr v.2
      have hsq := congrArg (fun T : E →L[ℝ] E ↦ T (v : E))
        (Submodule.starProjection_sub_starProjection_sq_mul_starProjection V U)
      simp only [sub_apply, mul_apply_eq_comp, hid] at hsq
      exact hsq.symm
    rw [show ‖(ContinuousLinearMap.id ℝ V - L ∘L M) v‖ =
        ‖((ContinuousLinearMap.id ℝ V - L ∘L M) v : E)‖ from rfl, hval]
    calc ‖((V.starProjection - U.starProjection) ^ 2) (v : E)‖
        ≤ ‖(V.starProjection - U.starProjection) ^ 2‖ * ‖(v : E)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖U.starProjection - V.starProjection‖ ^ 2 * ‖v‖ := by
          rw [← norm_neg (U.starProjection - V.starProjection), neg_sub]
          exact mul_le_mul_of_nonneg_right (norm_pow_le' _ Nat.zero_lt_two) (norm_nonneg v)
  obtain ⟨uML, huML⟩ := isUnit_one_sub_of_norm_lt_one hML
  obtain ⟨uLM, huLM⟩ := isUnit_one_sub_of_norm_lt_one hLM
  have huML_eq : (uML : U →L[ℝ] U) = M ∘L L := by
    rw [huML]; ext u; simp
  have huLM_eq : (uLM : V →L[ℝ] V) = L ∘L M := by
    rw [huLM]; ext v; simp
  have hinvL : Function.LeftInverse (((uML⁻¹ : (U →L[ℝ] U)ˣ) : U →L[ℝ] U) ∘L M) L :=
    fun u ↦ by
      have h := congrArg (fun T : U →L[ℝ] U ↦ T u) uML.inv_mul
      change ((uML⁻¹ : (U →L[ℝ] U)ˣ) : U →L[ℝ] U) ((uML : U →L[ℝ] U) u) = u at h
      simpa only [ContinuousLinearMap.comp_apply, huML_eq] using h
  have hinvR : Function.RightInverse (M ∘L ((uLM⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)) L :=
    fun v ↦ by
      have h := congrArg (fun T : V →L[ℝ] V ↦ T v) uLM.mul_inv
      change (uLM : V →L[ℝ] V) (((uLM⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) v) = v at h
      simpa only [ContinuousLinearMap.comp_apply, huLM_eq] using h
  have hLinv : ∀ v : V, ((M ∘L ((uLM⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)) v) =
      ((((uML⁻¹ : (U →L[ℝ] U)ˣ) : U →L[ℝ] U) ∘L M) v) := fun v ↦ by
    have h := congrArg (((uML⁻¹ : (U →L[ℝ] U)ˣ) : U →L[ℝ] U) ∘L M) (hinvR v)
    change ((uML⁻¹ : (U →L[ℝ] U)ˣ) : U →L[ℝ] U)
        (M (L (M (((uLM⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) v)))) =
      ((uML⁻¹ : (U →L[ℝ] U)ˣ) : U →L[ℝ] U) (M v) at h
    exact (hinvL _).symm.trans h
  have hinvR' : Function.RightInverse (((uML⁻¹ : (U →L[ℝ] U)ˣ) : U →L[ℝ] U) ∘L M) L := fun v ↦ by
    have hr := hinvR v
    change L ((M ∘L ((uLM⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)) v) = v at hr
    rwa [hLinv v] at hr
  let eLin : U ≃ₗ[ℝ] V :=
    LinearEquiv.mk L.toLinearMap (((uML⁻¹ : (U →L[ℝ] U)ˣ) : U →L[ℝ] U) ∘L M) hinvL hinvR'
  exact ⟨ContinuousLinearEquiv.mk eLin L.continuous
    (((uML⁻¹ : (U →L[ℝ] U)ˣ) : U →L[ℝ] U) ∘L M).continuous⟩

end ProjectionStability

namespace LinearPMap

section ContinuityOfDefect

variable {H G E X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace X]

omit [CompleteSpace E] in
private lemma isClosed_range_of_boundedBelow {S : G →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hS : ∀ v : G, c * ‖v‖ ≤ ‖S v‖) :
    _root_.IsClosed (LinearMap.range S.toLinearMap : Set E) := by
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  refine (AddMonoidHomClass.antilipschitz_of_bound S (K := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩)
    fun v ↦ ?_).isClosed_range S.uniformContinuous
  have hv := hS v
  change ‖v‖ ≤ c⁻¹ * ‖S v‖
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact hv

private lemma isCoercive_adjoint_comp_of_boundedBelow {S : G →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hS : ∀ v : G, c * ‖v‖ ≤ ‖S v‖) :
    IsCoercive ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).comp (S.adjoint ∘L S)) :=
  ⟨c ^ 2, sq_pos_of_pos hc, fun v ↦ by
    change c ^ 2 * ‖v‖ * ‖v‖ ≤ ⟪(S.adjoint ∘L S) v, v⟫_ℝ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
    have h := pow_le_pow_left₀ (by positivity) (hS v) 2
    nlinarith⟩

private lemma starProjection_range_eq_of_boundedBelow {S : G →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hS : ∀ v : G, c * ‖v‖ ≤ ‖S v‖)
    [(LinearMap.range S.toLinearMap).HasOrthogonalProjection] :
    (LinearMap.range S.toLinearMap).starProjection =
      S ∘L Ring.inverse (S.adjoint ∘L S) ∘L S.adjoint ∧ IsUnit (S.adjoint ∘L S) := by
  have hcoerc := isCoercive_adjoint_comp_of_boundedBelow hc hS
  let e := hcoerc.continuousLinearEquivOfBilin
  have he_eq : e.toContinuousLinearMap = S.adjoint ∘L S := by
    ext v
    apply ext_inner_right ℝ
    intro w
    exact hcoerc.continuousLinearEquivOfBilin_apply v w
  let u : (G →L[ℝ] G)ˣ :=
    { val := e.toContinuousLinearMap
      inv := e.symm.toContinuousLinearMap
      val_inv := ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
      inv_val := ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x }
  have hu : IsUnit (S.adjoint ∘L S) := ⟨u, he_eq⟩
  let P := S ∘L Ring.inverse (S.adjoint ∘L S) ∘L S.adjoint
  have hP_symm : P.adjoint = P := by
    have hTadj : (S.adjoint ∘L S).adjoint = S.adjoint ∘L S := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    have hinv_adj : (Ring.inverse (S.adjoint ∘L S)).adjoint = Ring.inverse (S.adjoint ∘L S) := by
      rw [← he_eq, show e.toContinuousLinearMap = (u : G →L[ℝ] G) from rfl, Ring.inverse_unit]
      apply ContinuousLinearMap.ext
      intro y
      apply ext_inner_right ℝ
      intro z
      rw [ContinuousLinearMap.adjoint_inner_left]
      let uInv : G →L[ℝ] G := (u⁻¹ : (G →L[ℝ] G)ˣ)
      have hl : (u : G →L[ℝ] G) (uInv y) = y :=
        congrArg (fun T : G →L[ℝ] G ↦ T y) u.mul_inv
      have hr : (u : G →L[ℝ] G) (uInv z) = z :=
        congrArg (fun T : G →L[ℝ] G ↦ T z) u.mul_inv
      change ⟪y, uInv z⟫_ℝ = ⟪uInv y, z⟫_ℝ
      calc ⟪y, uInv z⟫_ℝ
          = ⟪(u : G →L[ℝ] G) (uInv y), uInv z⟫_ℝ := by rw [hl]
        _ = ⟪uInv y, (u : G →L[ℝ] G).adjoint (uInv z)⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪uInv y, z⟫_ℝ := by
          have hu_eq : (u : G →L[ℝ] G) = S.adjoint ∘L S := he_eq
          rw [hu_eq, hTadj, ← hu_eq, hr]
    simp only [P, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hinv_adj,
      ContinuousLinearMap.comp_assoc]
  have hP_proj : P = (LinearMap.range S.toLinearMap).starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
    · exact LinearMap.mem_range_self _ _
    · intro y hy
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
      change ⟪x - P x, S v⟫_ℝ = 0
      have hcomm : ⟪x - P x, S v⟫_ℝ = ⟪x, S v⟫_ℝ - ⟪x, P (S v)⟫_ℝ := by
        rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right P x (S v), hP_symm]
      have hPSv : P (S v) = S v := by
        have hmul : Ring.inverse (S.adjoint ∘L S) * (S.adjoint ∘L S) = 1 :=
          Ring.inverse_mul_cancel _ hu
        have hval := congrArg (fun T : G →L[ℝ] G ↦ T v) hmul
        change Ring.inverse (S.adjoint ∘L S) (S.adjoint (S v)) = v at hval
        simp [P, hval]
      rw [hcomm, hPSv, sub_self]
  exact ⟨hP_proj.symm, hu⟩

/-- If a continuous family of bounded operators `S x : G →L[ℝ] E` is bounded below at every `x`
with `range (S x) = (D x).sympGraph`, then `x ↦ (D x).sympGraph.starProjection` is continuous. -/
theorem continuous_starProjection_sympGraph_of_boundedBelow {D : X → (H →ₗ.[ℝ] H)}
    (S : X → (G →L[ℝ] WithLp 2 (H × H))) (hScont : Continuous S)
    (hSbb : ∀ x, ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖S x v‖)
    (hSrange : ∀ x, LinearMap.range (S x).toLinearMap = (D x).sympGraph)
    [∀ x, (D x).sympGraph.HasOrthogonalProjection] :
    Continuous fun x ↦ (D x).sympGraph.starProjection := by
  have heq : ∀ x, (D x).sympGraph.starProjection =
      S x ∘L Ring.inverse ((S x).adjoint ∘L S x) ∘L (S x).adjoint := fun x ↦ by
    obtain ⟨c, hc, hbb⟩ := hSbb x
    have hcl : _root_.IsClosed (LinearMap.range (S x).toLinearMap : Set (WithLp 2 (H × H))) :=
      isClosed_range_of_boundedBelow hc hbb
    let _ : CompleteSpace (LinearMap.range (S x).toLinearMap) := hcl.completeSpace_coe
    let _ : (LinearMap.range (S x).toLinearMap).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    have h := (starProjection_range_eq_of_boundedBelow hc hbb).1
    have hsp : (D x).sympGraph.starProjection =
        (LinearMap.range (S x).toLinearMap).starProjection := by
      apply ContinuousLinearMap.ext
      intro p
      refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
      · rw [hSrange x]
        exact (D x).sympGraph.starProjection_apply_mem p
      · intro w hw
        rw [hSrange x] at hw
        exact Submodule.inner_left_of_mem_orthogonal hw
          ((D x).sympGraph.sub_starProjection_mem_orthogonal p)
    exact hsp.trans h
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨c, hc, hbb⟩ := hSbb x
  have hcl : _root_.IsClosed (LinearMap.range (S x).toLinearMap : Set (WithLp 2 (H × H))) :=
    isClosed_range_of_boundedBelow hc hbb
  let _ : CompleteSpace (LinearMap.range (S x).toLinearMap) := hcl.completeSpace_coe
  let _ : (LinearMap.range (S x).toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  obtain ⟨u, hu⟩ := (starProjection_range_eq_of_boundedBelow hc hbb).2
  have hTcont : Continuous fun y ↦ (S y).adjoint ∘L S y :=
    (ContinuousLinearMap.adjoint.continuous.comp hScont).clm_comp hScont
  have hnorm : ContinuousAt Ring.inverse ((S x).adjoint ∘L S x) := by
    have h := NormedRing.inverse_continuousAt u
    rwa [hu] at h
  refine ContinuousAt.congr ?_ (Filter.Eventually.of_forall fun y ↦ (heq y).symm)
  exact hScont.continuousAt.clm_comp ((ContinuousAt.comp (g := Ring.inverse)
    (f := fun y ↦ (S y).adjoint ∘L S y) hnorm hTcont.continuousAt).clm_comp
      (ContinuousLinearMap.adjoint.continuous.comp hScont).continuousAt)

/-- If `(D x).sympGraph.starProjection` varies continuously and each `D x` is closed, densely
defined, and symmetric, then `(D x).boundarySpace.starProjection = 1 + J P_G J - P_G` also varies
continuously. -/
theorem continuous_starProjection_boundarySpace {D : X → (H →ₗ.[ℝ] H)}
    (hd : ∀ x, Dense ((D x).domain : Set H))
    (hsym : ∀ x, (D x).IsFormalAdjoint (D x))
    [∀ x, (D x).sympGraph.HasOrthogonalProjection]
    [∀ x, (D x).boundarySpace.HasOrthogonalProjection]
    (hcont : Continuous fun x ↦ (D x).sympGraph.starProjection) :
    Continuous fun x ↦ (D x).boundarySpace.starProjection := by
  have heq : (fun x ↦ (D x).boundarySpace.starProjection) =
      fun x ↦ ContinuousLinearMap.id ℝ (WithLp 2 (H × H)) +
        graphJ.toContinuousLinearMap ∘L (D x).sympGraph.starProjection ∘L
          graphJ.toContinuousLinearMap -
        (D x).sympGraph.starProjection := funext fun x ↦ by
    have hle : (D x).sympGraph ≤ (D x)†.sympGraph := sympGraph_mono ((hsym x).le_adjoint (hd x))
    let _ : CompleteSpace (D x)†.sympGraph :=
      ((isClosed_sympGraph_iff (D x)†).mpr (adjoint_isClosed (hd x))).completeSpace_coe
    let _ : (D x)†.sympGraph.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    have hM_orth := adjoint_sympGraph_eq_orthogonal_map_graphJ (hd x)
    have hM_proj : (D x)†.sympGraph.starProjection =
        ContinuousLinearMap.id ℝ (WithLp 2 (H × H)) +
          graphJ.toContinuousLinearMap ∘L (D x).sympGraph.starProjection ∘L
            graphJ.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro p
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · rw [hM_orth, Submodule.mem_orthogonal]
        intro y hy
        obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
        simp only [_root_.add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        change ⟪graphJ g, p + graphJ ((D x).sympGraph.starProjection (graphJ p))⟫_ℝ = 0
        rw [inner_add_right, graphJ_inner, ← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hg]
        have hadj := ContinuousLinearMap.adjoint_inner_right
          (graphJ (H := H)).toContinuousLinearMap g p
        rw [graphJ_adjoint] at hadj
        change ⟪g, -graphJ p⟫_ℝ = ⟪graphJ g, p⟫_ℝ at hadj
        rw [inner_neg_right] at hadj
        linarith
      · intro m hm
        rw [hM_orth, Submodule.mem_orthogonal] at hm
        simp only [_root_.add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        have hsub : p - (p + graphJ ((D x).sympGraph.starProjection (graphJ p))) =
            -graphJ ((D x).sympGraph.starProjection (graphJ p)) := by abel
        rw [hsub, inner_neg_left, neg_eq_zero]
        exact hm _ (Submodule.mem_map_of_mem ((D x).sympGraph.starProjection_apply_mem _))
    have hC_proj : (D x).boundarySpace.starProjection =
        (D x)†.sympGraph.starProjection - (D x).sympGraph.starProjection := by
      apply ContinuousLinearMap.ext
      intro p
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · rw [_root_.sub_apply, mem_boundarySpace_iff, Submodule.mem_orthogonal]
        refine ⟨(D x)†.sympGraph.sub_mem ((D x)†.sympGraph.starProjection_apply_mem p)
            (hle ((D x).sympGraph.starProjection_apply_mem p)), fun g hg ↦ ?_⟩
        have h1 : ⟪p - (D x)†.sympGraph.starProjection p, g⟫_ℝ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (hle hg)
            ((D x)†.sympGraph.sub_starProjection_mem_orthogonal p)
        have h2 : ⟪p - (D x).sympGraph.starProjection p, g⟫_ℝ = 0 :=
          Submodule.inner_left_of_mem_orthogonal hg
            ((D x).sympGraph.sub_starProjection_mem_orthogonal p)
        rw [inner_sub_left] at h1 h2
        rw [real_inner_comm, inner_sub_left]
        linarith
      · intro c hc
        rw [_root_.sub_apply]
        rw [mem_boundarySpace_iff, Submodule.mem_orthogonal] at hc
        have hc1 : ⟪p - (D x)†.sympGraph.starProjection p, c⟫_ℝ = 0 :=
          Submodule.inner_left_of_mem_orthogonal hc.1
            ((D x)†.sympGraph.sub_starProjection_mem_orthogonal p)
        have hc2 : ⟪(D x).sympGraph.starProjection p, c⟫_ℝ = 0 :=
          hc.2 _ ((D x).sympGraph.starProjection_apply_mem p)
        calc ⟪p - ((D x)†.sympGraph.starProjection p - (D x).sympGraph.starProjection p), c⟫_ℝ
            = ⟪p - (D x)†.sympGraph.starProjection p, c⟫_ℝ +
                ⟪(D x).sympGraph.starProjection p, c⟫_ℝ := by
              rw [← inner_add_left]; congr 1; abel
          _ = 0 := by rw [hc1, hc2, add_zero]
    rw [hC_proj, hM_proj]
  rw [heq]
  have h1 : Continuous fun y ↦ (D y).sympGraph.starProjection ∘L
      (graphJ (H := H)).toContinuousLinearMap :=
    hcont.clm_comp continuous_const
  have h2 : Continuous fun y ↦ (graphJ (H := H)).toContinuousLinearMap ∘L
      ((D y).sympGraph.starProjection ∘L (graphJ (H := H)).toContinuousLinearMap) :=
    continuous_const.clm_comp h1
  exact (continuous_const.add h2).sub hcont

/-- On a connected parameter space `X`, if `(D x).boundarySpace` is closed and its orthogonal
projection varies continuously, then `(D x).boundarySpace ≃L[ℝ] (D x₀).boundarySpace` is nonempty
for every `x`. -/
theorem nonempty_equiv_boundarySpace_of_continuous_starProjection [PreconnectedSpace X]
    {D : X → (H →ₗ.[ℝ] H)} (hd : ∀ x, Dense ((D x).domain : Set H))
    [∀ x, (D x).boundarySpace.HasOrthogonalProjection]
    (hcont : Continuous fun x ↦ (D x).boundarySpace.starProjection) (x₀ x : X) :
    Nonempty ((D x).boundarySpace ≃L[ℝ] (D x₀).boundarySpace) := by
  let _ : ∀ y, CompleteSpace (D y).boundarySpace := fun y ↦
    (isClosed_boundarySpace (hd y)).completeSpace_coe
  let S : Set X := {y | Nonempty ((D y).boundarySpace ≃L[ℝ] (D x₀).boundarySpace)}
  have hS_open : ∀ y, y ∈ S → S ∈ 𝓝 y := fun y hy ↦ by
    obtain ⟨e₀⟩ := hy
    have hball : ∀ᶠ z in 𝓝 y,
        ‖(D y).boundarySpace.starProjection - (D z).boundarySpace.starProjection‖ < 1 := by
      have hdist := (hcont.tendsto y).eventually (Metric.ball_mem_nhds _ one_pos)
      filter_upwards [hdist] with z hz
      rwa [dist_comm, dist_eq_norm] at hz
    filter_upwards [hball] with z hz
    obtain ⟨e⟩ := Submodule.equivOfProjectionGapLtOne hz
    exact ⟨e.symm.trans e₀⟩
  have hS_copen : ∀ y, y ∉ S → Sᶜ ∈ 𝓝 y := fun y hy ↦ by
    have hball : ∀ᶠ z in 𝓝 y,
        ‖(D y).boundarySpace.starProjection - (D z).boundarySpace.starProjection‖ < 1 := by
      have hdist := (hcont.tendsto y).eventually (Metric.ball_mem_nhds _ one_pos)
      filter_upwards [hdist] with z hz
      rwa [dist_comm, dist_eq_norm] at hz
    filter_upwards [hball] with z hz hzS
    obtain ⟨e⟩ := Submodule.equivOfProjectionGapLtOne hz
    obtain ⟨e₀⟩ := hzS
    exact hy ⟨e.trans e₀⟩
  have hclopen : IsClopen S :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr hS_copen), isOpen_iff_mem_nhds.mpr hS_open⟩
  have hmem : x ∈ S := by
    rw [hclopen.eq_univ ⟨x₀, ⟨ContinuousLinearEquiv.refl ℝ _⟩⟩]
    exact Set.mem_univ x
  exact hmem

/-- On a connected parameter space `X`, if `(D x).boundarySpace` is closed and its orthogonal
projection varies continuously, then `Module.rank ℝ (D x).boundarySpace` is constant. -/
theorem rank_boundarySpace_const_of_continuous_starProjection [PreconnectedSpace X]
    {D : X → (H →ₗ.[ℝ] H)} (hd : ∀ x, Dense ((D x).domain : Set H))
    [∀ x, (D x).boundarySpace.HasOrthogonalProjection]
    (hcont : Continuous fun x ↦ (D x).boundarySpace.starProjection) (x₀ x : X) :
    Module.rank ℝ (D x).boundarySpace = Module.rank ℝ (D x₀).boundarySpace :=
  let ⟨e⟩ := nonempty_equiv_boundarySpace_of_continuous_starProjection hd hcont x₀ x
  e.toLinearEquiv.rank_eq

/-- **Constancy of finite defect (`prc2`).** On a connected parameter space `X`, if
`(D x).sympGraph.starProjection` varies continuously (for instance from `(a)–(c)`) and each `D x` is
closed, densely defined, and symmetric, then finite-dimensionality and
`finrank ℝ (D x).boundarySpace` (hence `def(D x)`) are constant across `X`. -/
theorem finrank_boundarySpace_const_of_continuous_starProjection [PreconnectedSpace X]
    {D : X → (H →ₗ.[ℝ] H)} (hd : ∀ x, Dense ((D x).domain : Set H))
    (hsym : ∀ x, (D x).IsFormalAdjoint (D x))
    [∀ x, (D x).sympGraph.HasOrthogonalProjection]
    [∀ x, (D x).boundarySpace.HasOrthogonalProjection]
    (hcont : Continuous fun x ↦ (D x).sympGraph.starProjection)
    (x₀ x : X) :
    (FiniteDimensional ℝ (D x).boundarySpace ↔ FiniteDimensional ℝ (D x₀).boundarySpace) ∧
      Module.finrank ℝ (D x).boundarySpace = Module.finrank ℝ (D x₀).boundarySpace := by
  have hCcont := continuous_starProjection_boundarySpace hd hsym hcont
  obtain ⟨e⟩ := nonempty_equiv_boundarySpace_of_continuous_starProjection hd hCcont x₀ x
  exact ⟨⟨fun _ ↦ Module.Finite.equiv e.toLinearEquiv,
    fun _ ↦ Module.Finite.equiv e.symm.toLinearEquiv⟩,
    e.toLinearEquiv.finrank_eq⟩

/-- Combined `prc2` criterion directly from a continuous bounded-below graph parametrization
`S : X → (G →L[ℝ] WithLp 2 (H × H))`. -/
theorem finrank_boundarySpace_const_of_continuous_boundedBelow [PreconnectedSpace X]
    {D : X → (H →ₗ.[ℝ] H)} (hd : ∀ x, Dense ((D x).domain : Set H))
    (hsym : ∀ x, (D x).IsFormalAdjoint (D x))
    [∀ x, (D x).sympGraph.HasOrthogonalProjection]
    [∀ x, (D x).boundarySpace.HasOrthogonalProjection]
    (S : X → (G →L[ℝ] WithLp 2 (H × H))) (hScont : Continuous S)
    (hSbb : ∀ x, ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖S x v‖)
    (hSrange : ∀ x, LinearMap.range (S x).toLinearMap = (D x).sympGraph)
    (x₀ x : X) :
    (FiniteDimensional ℝ (D x).boundarySpace ↔ FiniteDimensional ℝ (D x₀).boundarySpace) ∧
      Module.finrank ℝ (D x).boundarySpace = Module.finrank ℝ (D x₀).boundarySpace :=
  finrank_boundarySpace_const_of_continuous_starProjection hd hsym
    (continuous_starProjection_sympGraph_of_boundedBelow S hScont hSbb hSrange) x₀ x

end ContinuityOfDefect

end LinearPMap

end
