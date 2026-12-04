module

public import PaperLib.KnotTheory.TorusSkein.LensSpace

/-!
# Lens-Space Skein Relation Submodules, Symmetries, and Chebyshev Reduction

This module defines the Heegaard and lens-space skein relation submodules inside `Polynomial R`,
the quotient Kauffman bracket skein module `LensSkeinModule R q p s hcop` of a three-dimensional
lens space $L(p, s)$ over an arbitrary commutative ring $R$ at a unit $q \in R^\times$, the
involutive curve symmetries for $L(p, 1)$ and $L(p, -1)$ together with the explicit curve
reductions for $L(3, 2)$ and $L(3, -1)$, and the auxiliary Chebyshev combinations `auxH` used to
prove the spanning half of the Hoste–Przytycki basis theorem.

## Main declarations

- `KnotTheory.solidTorusAct_zero_left`, `KnotTheory.solidTorusAct_add_left`,
  `KnotTheory.solidTorusAct_smul_left`, `KnotTheory.solidTorusAct_add_right`,
  `KnotTheory.solidTorusAct_smul_right`
- `KnotTheory.heegaardSkeinRel`, `KnotTheory.heegaardSkeinRel_def`,
  `KnotTheory.mem_heegaardSkeinRel_iff`, `KnotTheory.heegaardSkeinRel_eq_two_generators`,
  `KnotTheory.heegaardSkeinRel_eq_of_first_col_eq`
- `KnotTheory.lensSkeinRel`, `KnotTheory.lensSkeinRel_def`,
  `KnotTheory.lensSkeinRel_eq_involution`, `KnotTheory.lensSkeinRel_eq_neg_involution`
- `KnotTheory.LensSkeinModule`, `KnotTheory.LensSkeinModule.mkQ`,
  `KnotTheory.LensSkeinModule.liftQ`, `KnotTheory.LensSkeinModule.ofPoly`,
  `KnotTheory.LensSkeinModule.ofCurve`
- `KnotTheory.LensSkeinModule.mkQ_solidTorusAct_curve_one_sub`,
  `KnotTheory.LensSkeinModule.mkQ_solidTorusAct_curve_one_neg_add`,
  `KnotTheory.LensSkeinModule.mkQ_solidTorusAct_curve_one_two_three_neg_one`,
  `KnotTheory.LensSkeinModule.mkQ_chebyshev_S_two_three_two`,
  `KnotTheory.LensSkeinModule.mkQ_solidTorusAct_curve_one_two_three_two`
- `KnotTheory.LensSkeinModule.auxH`, `KnotTheory.LensSkeinModule.auxH_def`,
  `KnotTheory.LensSkeinModule.meridian_rel_eq_auxH`,
  `KnotTheory.LensSkeinModule.twist_rel_eq_auxH`,
  `KnotTheory.LensSkeinModule.span_chebyshev_eq_top`
-/

public section

open Polynomial
open scoped BigOperators

namespace KnotTheory

/-! ### 1. Bilinearity Helpers for `solidTorusAct` -/

section SolidTorusActBilin
variable (R : Type*) [CommRing R] (q : Rˣ)

/-- The solid-torus action vanishes on `0 : Polynomial R`. -/
@[simp, grind =]
theorem solidTorusAct_zero_left (a : TorusSkein R q) :
    solidTorusAct R q 0 a = 0 := by
  rw [solidTorusAct_def, map_zero, smul_zero, map_zero]

/-- Additivity of `solidTorusAct` in its polynomial argument. -/
theorem solidTorusAct_add_left (f g : Polynomial R) (a : TorusSkein R q) :
    solidTorusAct R q (f + g) a = solidTorusAct R q f a + solidTorusAct R q g a := by
  rw [solidTorusAct_def, map_add, smul_add, map_add, ← solidTorusAct_def, ← solidTorusAct_def]

/-- `R`-linearity of `solidTorusAct` in its polynomial argument. -/
theorem solidTorusAct_smul_left (c : R) (f : Polynomial R) (a : TorusSkein R q) :
    solidTorusAct R q (c • f) a = c • solidTorusAct R q f a := by
  rw [solidTorusAct_def, map_smul (laurentEmbed R q), ← smul_comm c (MulOpposite.op a),
    map_smul (laurentRetract R), ← solidTorusAct_def]

/-- Additivity of `solidTorusAct` in its torus-skein argument. -/
theorem solidTorusAct_add_right (f : Polynomial R) (a b : TorusSkein R q) :
    solidTorusAct R q f (a + b) = solidTorusAct R q f a + solidTorusAct R q f b := by
  rw [solidTorusAct_def, op_smul_laurent_def, map_add, LinearMap.add_apply, map_add,
    ← op_smul_laurent_def, ← op_smul_laurent_def, ← solidTorusAct_def, ← solidTorusAct_def]

/-- `R`-linearity of `solidTorusAct` in its torus-skein argument. -/
theorem solidTorusAct_smul_right (f : Polynomial R) (c : R) (a : TorusSkein R q) :
    solidTorusAct R q f (c • a) = c • solidTorusAct R q f a := by
  rw [solidTorusAct_def, op_smul_laurent_def, map_smul, LinearMap.smul_apply, map_smul,
    ← op_smul_laurent_def, ← solidTorusAct_def]

end SolidTorusActBilin

/-! ### 2. Heegaard and Lens-Space Skein Relation Submodules -/

section HeegaardRel
variable (R : Type*) [CommRing R] (q : Rˣ)

/-- Relation submodule of `Polynomial R` imposed by the genus-one Heegaard gluing matrix `γ`
with `det γ = -1`: the image of `solidTorusAnnihilator R q` under
`solidTorusEvalOne R q ∘ₗ TorusSkein.gl2NegLinear R q γ`. -/
noncomputable def heegaardSkeinRel (γ : Matrix (Fin 2) (Fin 2) ℤ) (_hdet : γ.det = -1) :
    Submodule R (Polynomial R) :=
  Submodule.map (solidTorusEvalOne R q ∘ₗ TorusSkein.gl2NegLinear R q γ)
    (solidTorusAnnihilator R q)

/-- Definitional formula for `heegaardSkeinRel`. -/
theorem heegaardSkeinRel_def (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    heegaardSkeinRel R q γ hdet =
      Submodule.map (solidTorusEvalOne R q ∘ₗ TorusSkein.gl2NegLinear R q γ)
        (solidTorusAnnihilator R q) := by
  rfl

/-- Membership characterization for `heegaardSkeinRel`. -/
@[simp, grind =]
theorem mem_heegaardSkeinRel_iff (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (f : Polynomial R) :
    f ∈ heegaardSkeinRel R q γ hdet ↔
      ∃ a ∈ solidTorusAnnihilator R q,
        solidTorusAct R q 1 (TorusSkein.gl2NegLinear R q γ a) = f := by
  rw [heegaardSkeinRel_def, Submodule.mem_map]
  simp only [LinearMap.comp_apply, solidTorusEvalOne_apply]

/-- Two-family generation of `heegaardSkeinRel`: it is the `R`-linear span of the solid-torus
actions of the glued meridian and twist relators on all polynomials `f : Polynomial R`. -/
theorem heegaardSkeinRel_eq_two_generators (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    heegaardSkeinRel R q γ hdet =
      Submodule.span R
        ((Set.range fun f : Polynomial R ↦
            solidTorusAct R q f (TorusSkein.gl2NegLinear R q γ (meridianRelator R q))) ∪
          (Set.range fun f : Polynomial R ↦
            solidTorusAct R q f (TorusSkein.gl2NegLinear R q γ (twistRelator R q)))) := by
  refine le_antisymm ?_ ?_
  · rw [heegaardSkeinRel_def, solidTorusAnnihilator_eq_rightSpan_two, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, (⟨b, rfl⟩ | ⟨b, rfl⟩), rfl⟩
    · simp only [LinearMap.comp_apply, solidTorusEvalOne_apply,
        TorusSkein.gl2NegLinear_mul R q γ hdet, solidTorusAct_mul]
      exact Submodule.subset_span (Set.mem_union_left _ ⟨_, rfl⟩)
    · simp only [LinearMap.comp_apply, solidTorusEvalOne_apply,
        TorusSkein.gl2NegLinear_mul R q γ hdet, solidTorusAct_mul]
      exact Submodule.subset_span (Set.mem_union_right _ ⟨_, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ (⟨f, rfl⟩ | ⟨f, rfl⟩)
    · obtain ⟨b, hb⟩ :=
        (TorusSkein.gl2NegAct R q γ hdet).surjective
          (MulOpposite.op (Polynomial.aeval (TorusSkein.longitude R q) f))
      have hgb : TorusSkein.gl2NegLinear R q γ b =
          Polynomial.aeval (TorusSkein.longitude R q) f := by
        simpa [TorusSkein.gl2NegAct_apply] using congrArg MulOpposite.unop hb
      refine (mem_heegaardSkeinRel_iff R q γ hdet _).2
        ⟨meridianRelator R q * b,
          solidTorusAnnihilator_mul_right R q (meridianRelator_mem_solidTorusAnnihilator R q) b,
          ?_⟩
      rw [TorusSkein.gl2NegLinear_mul R q γ hdet, solidTorusAct_mul, hgb,
        solidTorusAct_one_aeval_longitude]
    · obtain ⟨b, hb⟩ :=
        (TorusSkein.gl2NegAct R q γ hdet).surjective
          (MulOpposite.op (Polynomial.aeval (TorusSkein.longitude R q) f))
      have hgb : TorusSkein.gl2NegLinear R q γ b =
          Polynomial.aeval (TorusSkein.longitude R q) f := by
        simpa [TorusSkein.gl2NegAct_apply] using congrArg MulOpposite.unop hb
      refine (mem_heegaardSkeinRel_iff R q γ hdet _).2
        ⟨twistRelator R q * b,
          solidTorusAnnihilator_mul_right R q (twistRelator_mem_solidTorusAnnihilator R q) b,
          ?_⟩
      rw [TorusSkein.gl2NegLinear_mul R q γ hdet, solidTorusAct_mul, hgb,
        solidTorusAct_one_aeval_longitude]

private def shearMatrix (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, k], ![0, 1]]

private theorem shearMatrix_det (k : ℤ) : (shearMatrix k).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [shearMatrix]

private theorem shearMatrix_mul_eq (γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℤ)
    (h1 : γ₁.det = -1) (h2 : γ₂.det = -1)
    (hc0 : γ₁ 0 0 = γ₂ 0 0) (hc1 : γ₁ 1 0 = γ₂ 1 0) :
    γ₁ * shearMatrix (γ₁ 0 1 * γ₂ 1 1 - γ₁ 1 1 * γ₂ 0 1) = γ₂ := by
  have hd1 : γ₁ 0 0 * γ₁ 1 1 - γ₁ 0 1 * γ₁ 1 0 = -1 := by
    rw [← Matrix.det_fin_two]; exact h1
  have hd2 : γ₁ 0 0 * γ₂ 1 1 - γ₂ 0 1 * γ₁ 1 0 = -1 := by
    rw [hc0, hc1, ← Matrix.det_fin_two]; exact h2
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, shearMatrix, hc0]
  · suffices γ₁ 0 0 * (γ₁ 0 1 * γ₂ 1 1 - γ₁ 1 1 * γ₂ 0 1) + γ₁ 0 1 * 1 = γ₂ 0 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, shearMatrix] using this
    linear_combination γ₁ 0 1 * hd2 - γ₂ 0 1 * hd1
  · simp [Matrix.mul_apply, Fin.sum_univ_two, shearMatrix, hc1]
  · suffices γ₁ 1 0 * (γ₁ 0 1 * γ₂ 1 1 - γ₁ 1 1 * γ₂ 0 1) + γ₁ 1 1 * 1 = γ₂ 1 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, shearMatrix] using this
    linear_combination γ₁ 1 1 * hd2 - γ₂ 1 1 * hd1

private theorem gl2NegLinear_shear_maps_annihilator (k : ℤ) {a : TorusSkein R q}
    (ha : a ∈ solidTorusAnnihilator R q) :
    TorusSkein.gl2NegLinear R q (shearMatrix k) a ∈ solidTorusAnnihilator R q := by
  let U : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨shearMatrix k, shearMatrix_det k⟩
  have hU : TorusSkein.gl2NegLinear R q (shearMatrix k) =
      (TorusSkein.sl2Act R q U).toLinearMap := by
    refine TorusSkein.linearMap_ext (by simp [TorusSkein.emptyLink_eq_one]) fun m l ↦ ?_
    rw [TorusSkein.gl2NegLinear_curve, AlgEquiv.toLinearMap_apply, TorusSkein.sl2Act_curve]
  rw [hU]
  have hm : TorusSkein.sl2Act R q U (meridianRelator R q) ∈ solidTorusAnnihilator R q := by
    rw [meridianRelator_def, map_add, map_smul, map_one, TorusSkein.meridian_def,
      TorusSkein.sl2Act_curve]
    have hcurve : TorusSkein.curve R q
        ((U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 1 + (U : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 0)
        ((U : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 1 + (U : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 0) =
        TorusSkein.meridian R q := by
      rw [TorusSkein.meridian_def]
      simp [U, shearMatrix]
    rw [hcurve, ← meridianRelator_def]
    exact meridianRelator_mem_solidTorusAnnihilator R q
  have ht : TorusSkein.sl2Act R q U (twistRelator R q) ∈ solidTorusAnnihilator R q := by
    rw [twistRelator_def, map_add, map_smul, TorusSkein.longitude_def,
      TorusSkein.sl2Act_curve, TorusSkein.sl2Act_curve, mem_solidTorusAnnihilator_iff,
      solidTorusAct_add_right, solidTorusAct_smul_right]
    have hc1 : TorusSkein.curve R q
        ((U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 1 + (U : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1)
        ((U : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 1 + (U : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1) =
        TorusSkein.curve R q (1 + k) 1 := by
      simp [U, shearMatrix]
    have hc2 : TorusSkein.curve R q
        ((U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 + (U : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1)
        ((U : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 + (U : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1) =
        TorusSkein.curve R q k 1 := by
      simp [U, shearMatrix]
    rw [hc1, hc2]
    have h1 : (1 : Polynomial R) = Polynomial.Chebyshev.S R ((1 : ℤ) - 1) := by simp
    rw [h1, solidTorusAct_chebyshev_S_curve, solidTorusAct_chebyshev_S_curve]
    have hs0 : Polynomial.Chebyshev.S R ((1 : ℤ) - 1 - 1) = 0 := by norm_num
    rw [hs0, smul_zero, add_zero, smul_zero, add_zero, Units.smul_def, Units.smul_def, smul_smul,
      ← add_smul]
    have hcoef :
        (((-1 : Rˣ) ^ (1 + k) * q ^ (-(1 + k) * (1 + 2 * 1)) : Rˣ) : R) +
          ((q ^ (-3 : ℤ) : Rˣ) : R) * (((-1 : Rˣ) ^ k * q ^ (-k * (1 + 2 * 1)) : Rˣ) : R) = 0 := by
      have h1k : (-1 : Rˣ) ^ (1 + k) = -((-1 : Rˣ) ^ k) := by
        rw [zpow_add, zpow_one]
        ext; simp
      have hqexp : q ^ (-(1 + k) * (1 + 2 * 1 : ℤ)) =
          q ^ (-3 : ℤ) * q ^ (-k * (1 + 2 * 1 : ℤ)) := by
        rw [← zpow_add]; congr 1; ring
      rw [h1k, hqexp]
      simp [Units.val_mul, mul_assoc, mul_left_comm, mul_comm]
    rw [hcoef, zero_smul]
  rw [solidTorusAnnihilator_eq_rightSpan_two] at ha
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by simp only [map_add]; exact add_mem hu hv)
    (fun c u _ hu ↦ by simp only [map_smul]; exact Submodule.smul_mem _ c hu) ha
  rintro _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
  · simp only [AlgEquiv.toLinearMap_apply, map_mul]
    exact solidTorusAnnihilator_mul_right R q hm _
  · simp only [AlgEquiv.toLinearMap_apply, map_mul]
    exact solidTorusAnnihilator_mul_right R q ht _

/-- `heegaardSkeinRel R q γ hdet` depends only on the first column `(γ 0 0, γ 1 0)` of `γ`. -/
theorem heegaardSkeinRel_eq_of_first_col_eq {γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (h1 : γ₁.det = -1) (h2 : γ₂.det = -1)
    (hc0 : γ₁ 0 0 = γ₂ 0 0) (hc1 : γ₁ 1 0 = γ₂ 1 0) :
    heegaardSkeinRel R q γ₁ h1 = heegaardSkeinRel R q γ₂ h2 := by
  have hle : ∀ {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = -1) (hB : B.det = -1),
      A 0 0 = B 0 0 → A 1 0 = B 1 0 → heegaardSkeinRel R q B hB ≤ heegaardSkeinRel R q A hA := by
    intro A B hA hB h0 h1' f hf
    rcases (mem_heegaardSkeinRel_iff R q B hB f).1 hf with ⟨a, ha, rfl⟩
    let k : ℤ := A 0 1 * B 1 1 - A 1 1 * B 0 1
    have hmul : A * shearMatrix k = B := shearMatrix_mul_eq A B hA hB h0 h1'
    refine (mem_heegaardSkeinRel_iff R q A hA _).2
      ⟨TorusSkein.gl2NegLinear R q (shearMatrix k) a,
        gl2NegLinear_shear_maps_annihilator R q k ha, ?_⟩
    rw [← LinearMap.comp_apply, ← TorusSkein.gl2NegLinear_mul_matrix, hmul]
  exact le_antisymm (hle h2 h1 hc0.symm hc1.symm) (hle h1 h2 hc0 hc1)

/-- Canonical lens-space skein relation submodule in `Polynomial R` for $L(p, s)$ with
$\gcd(p, s) = 1$. -/
noncomputable def lensSkeinRel (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) :
    Submodule R (Polynomial R) :=
  heegaardSkeinRel R q (TorusSkein.lensGluingMatrix p s hcop)
    (TorusSkein.det_lensGluingMatrix p s hcop)

/-- Definitional formula for `lensSkeinRel`. -/
theorem lensSkeinRel_def (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) :
    lensSkeinRel R q p s hcop =
      heegaardSkeinRel R q (TorusSkein.lensGluingMatrix p s hcop)
        (TorusSkein.det_lensGluingMatrix p s hcop) := by
  rfl

/-- For `L(p, 1)`, `lensSkeinRel` agrees with `heegaardSkeinRel` for the involutive gluing matrix
`[[1, 0], [p, -1]]`. -/
theorem lensSkeinRel_eq_involution (p : ℕ) (hcop : Int.gcd (p : ℤ) 1 = 1) :
    lensSkeinRel R q p 1 hcop =
      heegaardSkeinRel R q (TorusSkein.lensInvolutionMatrix p)
        (TorusSkein.det_lensInvolutionMatrix p) :=
  heegaardSkeinRel_eq_of_first_col_eq R q _ _ (by simp) (by simp)

/-- For `L(p, -1)`, `lensSkeinRel` agrees with `heegaardSkeinRel` for the involutive gluing matrix
`[[-1, 0], [p, 1]]`. -/
theorem lensSkeinRel_eq_neg_involution (p : ℕ) (hcop : Int.gcd (p : ℤ) (-1) = 1) :
    lensSkeinRel R q p (-1) hcop =
      heegaardSkeinRel R q (Matrix.of ![![-1, 0], ![(p : ℤ), 1]])
        (by rw [Matrix.det_fin_two]; simp) :=
  heegaardSkeinRel_eq_of_first_col_eq R q _ _ (by simp) (by simp)

end HeegaardRel

/-! ### 3. The Lens-Space Kauffman Bracket Skein Module `LensSkeinModule` -/

/-- The Kauffman bracket skein module $K_q(L(p, s))$ of the lens space $L(p, s)$ over a
commutative ring $R$ at a unit $q \in R^\times$, defined as the quotient of the solid-torus
skein module `Polynomial R` by `lensSkeinRel R q p s hcop`. -/
abbrev LensSkeinModule (R : Type*) [CommRing R] (q : Rˣ) (p : ℕ) (s : ℤ)
    (hcop : Int.gcd (p : ℤ) s = 1) : Type _ :=
  Polynomial R ⧸ lensSkeinRel R q p s hcop

namespace LensSkeinModule

section BasicAPI
variable (R : Type*) [CommRing R] (q : Rˣ) (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1)

/-- Canonical `R`-linear quotient map `Polynomial R →ₗ[R] LensSkeinModule R q p s hcop`. -/
noncomputable def mkQ : Polynomial R →ₗ[R] LensSkeinModule R q p s hcop :=
  (lensSkeinRel R q p s hcop).mkQ

/-- Definitional formula for `LensSkeinModule.mkQ`. -/
theorem mkQ_def : mkQ R q p s hcop = (lensSkeinRel R q p s hcop).mkQ := by
  rfl

@[simp, grind =]
theorem mkQ_eq_zero_iff (f : Polynomial R) :
    mkQ R q p s hcop f = 0 ↔ f ∈ lensSkeinRel R q p s hcop := by
  rw [mkQ_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Universal property of `LensSkeinModule`: descending an `R`-linear map vanishing on
`lensSkeinRel R q p s hcop`. -/
noncomputable def liftQ {M : Type*} [AddCommGroup M] [Module R M]
    (φ : Polynomial R →ₗ[R] M) (hφ : lensSkeinRel R q p s hcop ≤ LinearMap.ker φ) :
    LensSkeinModule R q p s hcop →ₗ[R] M :=
  (lensSkeinRel R q p s hcop).liftQ φ hφ

/-- Definitional formula for `LensSkeinModule.liftQ`. -/
theorem liftQ_def {M : Type*} [AddCommGroup M] [Module R M]
    (φ : Polynomial R →ₗ[R] M) (hφ : lensSkeinRel R q p s hcop ≤ LinearMap.ker φ) :
    liftQ R q p s hcop φ hφ = (lensSkeinRel R q p s hcop).liftQ φ hφ := by
  rfl

@[simp, grind =]
theorem liftQ_mkQ {M : Type*} [AddCommGroup M] [Module R M]
    (φ : Polynomial R →ₗ[R] M) (hφ : lensSkeinRel R q p s hcop ≤ LinearMap.ker φ)
    (f : Polynomial R) :
    liftQ R q p s hcop φ hφ (mkQ R q p s hcop f) = φ f := by
  rw [liftQ_def, mkQ_def]
  exact Submodule.liftQ_apply _ _ _

/-- Class of a solid-torus polynomial `f : Polynomial R` in `LensSkeinModule R q p s hcop`. -/
noncomputable def ofPoly (f : Polynomial R) : LensSkeinModule R q p s hcop :=
  mkQ R q p s hcop f

/-- Definitional formula for `LensSkeinModule.ofPoly`. -/
@[simp, grind =]
theorem ofPoly_def (f : Polynomial R) :
    ofPoly R q p s hcop f = mkQ R q p s hcop f := by
  rfl

/-- Class of a torus curve `(m, l)_T` pushed into the first solid torus of `L(p, s)`. -/
noncomputable def ofCurve (m l : ℤ) : LensSkeinModule R q p s hcop :=
  mkQ R q p s hcop (solidTorusAct R q 1 (TorusSkein.curve R q m l))

/-- Definitional formula for `LensSkeinModule.ofCurve`. -/
@[simp, grind =]
theorem ofCurve_def (m l : ℤ) :
    ofCurve R q p s hcop m l =
      mkQ R q p s hcop (solidTorusAct R q 1 (TorusSkein.curve R q m l)) := by
  rfl

end BasicAPI

/-! ### 4. Auxiliary Chebyshev Combinations and Spanning of the Hoste–Przytycki Basis -/

section ChebyshevReduction

private theorem negOne_zpow_mul_self (R : Type*) [CommRing R] (a : ℤ) :
    ((-1 : Rˣ) ^ a : Rˣ) * (-1 : Rˣ) ^ a = 1 := by
  rw [← zpow_add, show a + a = 2 * a by ring, zpow_mul]
  ext; simp

/-- Auxiliary Chebyshev combination
`auxH R q p s m = (-1)^s q^{-s(p + 2m)} S_{m + p - 1} + q^{-2} S_{m - 1}` in `Polynomial R`,
expressing both the glued meridian and twist relators in `lensSkeinRel R q p s hcop`. -/
noncomputable def auxH (R : Type*) [CommRing R] (q : Rˣ) (p : ℕ) (s : ℤ) (m : ℤ) :
    Polynomial R :=
  (((-1 : Rˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * m)) : Rˣ) : R) •
      Polynomial.Chebyshev.S R (m + (p : ℤ) - 1) +
    ((q ^ (-2 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R (m - 1)

/-- Definitional formula for `LensSkeinModule.auxH`. -/
theorem auxH_def (R : Type*) [CommRing R] (q : Rˣ) (p : ℕ) (s : ℤ) (m : ℤ) :
    auxH R q p s m =
      (((-1 : Rˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * m)) : Rˣ) : R) •
          Polynomial.Chebyshev.S R (m + (p : ℤ) - 1) +
        ((q ^ (-2 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R (m - 1) := by
  rfl

/-- Expansion of the glued meridian relator acting on `S_{n - 1}` as a two-term `auxH` identity. -/
theorem meridian_rel_eq_auxH (R : Type*) [CommRing R] (q : Rˣ)
    (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) (n : ℤ) :
    solidTorusAct R q (Polynomial.Chebyshev.S R (n - 1))
        (TorusSkein.gl2NegLinear R q (TorusSkein.lensGluingMatrix p s hcop)
          (meridianRelator R q)) =
      auxH R q p s n +
        (((-1 : Rˣ) ^ s * q ^ (2 + s * (2 * n - (p : ℤ))) : Rˣ) : R) •
          auxH R q p s (n - (p : ℤ)) := by
  rw [meridianRelator_def, map_add, map_smul, TorusSkein.meridian_def,
    TorusSkein.gl2NegLinear_curve, TorusSkein.gl2NegLinear_one]
  simp only [TorusSkein.lensGluingMatrix_00, TorusSkein.lensGluingMatrix_01,
    TorusSkein.lensGluingMatrix_10, TorusSkein.lensGluingMatrix_11, mul_one, mul_zero, add_zero]
  rw [solidTorusAct_add_right, solidTorusAct_smul_right, solidTorusAct_one,
    solidTorusAct_chebyshev_S_curve]
  simp only [auxH_def, smul_add, smul_smul, ← Units.val_mul, sub_add_cancel]
  have hc1 :
      ((-1 : Rˣ) ^ s * q ^ (2 + s * (2 * n - (p : ℤ)))) *
        ((-1 : Rˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * (n - (p : ℤ))))) = q ^ (2 : ℤ) := by
    rw [mul_mul_mul_comm, negOne_zpow_mul_self, one_mul, ← zpow_add]
    congr 1; ring
  have hc2 :
      ((-1 : Rˣ) ^ s * q ^ (2 + s * (2 * n - (p : ℤ)))) * q ^ (-2 : ℤ) =
        (-1 : Rˣ) ^ s * q ^ (s * (-(p : ℤ) + 2 * n)) := by
    rw [mul_assoc, ← zpow_add]
    congr 2; ring
  rw [hc1, hc2, Units.smul_def, Units.smul_def, add_smul]
  have hq2 : ((q ^ (2 : ℤ) : Rˣ) : R) = ((q ^ 2 : Rˣ) : R) := by norm_cast
  rw [hq2]
  abel

/-- Expansion of the glued twist relator acting on `S_{n - 1}` as a two-term `auxH` identity. -/
theorem twist_rel_eq_auxH (R : Type*) [CommRing R] (q : Rˣ)
    (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) (n : ℤ) :
    solidTorusAct R q (Polynomial.Chebyshev.S R (n - 1))
        (TorusSkein.gl2NegLinear R q (TorusSkein.lensGluingMatrix p s hcop)
          (twistRelator R q)) =
      (((-1 : Rˣ) ^ TorusSkein.lensGluingB p s *
          q ^ (-TorusSkein.lensGluingB p s * (TorusSkein.lensGluingA p s + 2 * n) - 1) : Rˣ) : R) •
        auxH R q p s (n + TorusSkein.lensGluingA p s) -
      (((-1 : Rˣ) ^ TorusSkein.lensGluingB p s *
          q ^ (TorusSkein.lensGluingB p s * (-TorusSkein.lensGluingA p s + 2 * n) - 1) : Rˣ) : R) •
        auxH R q p s (TorusSkein.lensGluingA p s - n) := by
  set a := TorusSkein.lensGluingA p s
  set b := TorusSkein.lensGluingB p s
  have hbez : s * a - (p : ℤ) * b = -1 := TorusSkein.lensGluing_bezout p s hcop
  rw [twistRelator_def, map_add, map_smul, TorusSkein.longitude_def,
    TorusSkein.gl2NegLinear_curve, TorusSkein.gl2NegLinear_curve]
  simp only [TorusSkein.lensGluingMatrix_00, TorusSkein.lensGluingMatrix_01,
    TorusSkein.lensGluingMatrix_10, TorusSkein.lensGluingMatrix_11, mul_one, mul_zero, zero_add]
  rw [solidTorusAct_add_right, solidTorusAct_smul_right, solidTorusAct_chebyshev_S_curve,
    solidTorusAct_chebyshev_S_curve]
  simp only [auxH_def, smul_add, smul_smul, ← Units.val_mul]
  have hS1 : Polynomial.Chebyshev.S R (n + ((p : ℤ) + a) - 1) =
      Polynomial.Chebyshev.S R (n + a + (p : ℤ) - 1) := by congr 1; ring
  have hS2 : Polynomial.Chebyshev.S R (n - ((p : ℤ) + a) - 1) =
      -Polynomial.Chebyshev.S R (a - n + (p : ℤ) - 1) := by
    rw [show n - ((p : ℤ) + a) - 1 = -(a - n + (p : ℤ)) - 1 by ring,
      Polynomial.Chebyshev.S_neg_sub_one]
  have hS3 : Polynomial.Chebyshev.S R (n - a - 1) =
      -Polynomial.Chebyshev.S R (a - n - 1) := by
    rw [show n - a - 1 = -(a - n) - 1 by ring, Polynomial.Chebyshev.S_neg_sub_one]
  have hc1 :
      ((-1 : Rˣ) ^ b * q ^ (-b * (a + 2 * n) - 1)) *
        ((-1 : Rˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * (n + a)))) =
      (-1 : Rˣ) ^ (s + b) * q ^ (-(s + b) * ((p : ℤ) + a + 2 * n)) := by
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, add_comm b s]
    congr 2; linear_combination -hbez
  have hc2 :
      ((-1 : Rˣ) ^ b * q ^ (-b * (a + 2 * n) - 1)) * q ^ (-2 : ℤ) =
        q ^ (-3 : ℤ) * ((-1 : Rˣ) ^ b * q ^ (-b * (a + 2 * n))) := by
    rw [mul_assoc, ← zpow_add, mul_left_comm, ← zpow_add]
    congr 2; ring
  have hc3 :
      ((-1 : Rˣ) ^ b * q ^ (b * (-a + 2 * n) - 1)) *
        ((-1 : Rˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * (a - n)))) =
      (-1 : Rˣ) ^ (s + b) * q ^ ((s + b) * (-((p : ℤ) + a) + 2 * n)) := by
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, add_comm b s]
    congr 2; linear_combination -hbez
  have hc4 :
      ((-1 : Rˣ) ^ b * q ^ (b * (-a + 2 * n) - 1)) * q ^ (-2 : ℤ) =
        q ^ (-3 : ℤ) * ((-1 : Rˣ) ^ b * q ^ (b * (-a + 2 * n))) := by
    rw [mul_assoc, ← zpow_add, mul_left_comm, ← zpow_add]
    congr 2; ring
  rw [hS1, hS2, hS3, hc1, hc2, hc3, hc4]
  simp only [Units.smul_def, smul_neg, smul_smul, ← Units.val_mul, sub_eq_add_neg]
  abel

/-- Spanning half of the Hoste–Przytycki basis theorem: for every `1 ≤ p` and `Int.gcd p s = 1`,
`{mkQ (S_0), ..., mkQ (S_{p / 2})}` spans `LensSkeinModule R q p s hcop`. -/
theorem span_chebyshev_eq_top (R : Type*) [CommRing R] (q : Rˣ)
    (p : ℕ) (s : ℤ) (hp : 1 ≤ p) (hcop : Int.gcd (p : ℤ) s = 1) :
    Submodule.span R
        (Set.range fun i : Fin (p / 2 + 1) ↦
          mkQ R q p s hcop (Polynomial.Chebyshev.S R (i : ℕ))) = ⊤ := by
  set U : Submodule R (Polynomial R) :=
    Submodule.span R (Set.range fun i : Fin (p / 2 + 1) ↦ Polynomial.Chebyshev.S R (i : ℕ))
  set W : Submodule R (Polynomial R) := U ⊔ lensSkeinRel R q p s hcop
  have hrel_le : lensSkeinRel R q p s hcop ≤ W := le_sup_right
  have hU_le : U ≤ W := le_sup_left
  have hS_small : ∀ d : ℕ, d ≤ p / 2 → Polynomial.Chebyshev.S R (d : ℕ) ∈ W := fun d hd ↦
    hU_le (Submodule.subset_span ⟨⟨d, by omega⟩, rfl⟩)
  have hM_mem (n : ℤ) :
      auxH R q p s n +
        (((-1 : Rˣ) ^ s * q ^ (2 + s * (2 * n - (p : ℤ))) : Rˣ) : R) •
          auxH R q p s (n - (p : ℤ)) ∈ W := by
    rw [← meridian_rel_eq_auxH R q p s hcop n]
    refine hrel_le ?_
    rw [lensSkeinRel_def, heegaardSkeinRel_eq_two_generators]
    exact Submodule.subset_span (Set.mem_union_left _ ⟨_, rfl⟩)
  have hT_mem (n : ℤ) :
      (((-1 : Rˣ) ^ TorusSkein.lensGluingB p s *
          q ^ (-TorusSkein.lensGluingB p s * (TorusSkein.lensGluingA p s + 2 * n) - 1) : Rˣ) : R) •
        auxH R q p s (n + TorusSkein.lensGluingA p s) -
      (((-1 : Rˣ) ^ TorusSkein.lensGluingB p s *
          q ^ (TorusSkein.lensGluingB p s * (-TorusSkein.lensGluingA p s + 2 * n) - 1) : Rˣ) : R) •
        auxH R q p s (TorusSkein.lensGluingA p s - n) ∈ W := by
    rw [← twist_rel_eq_auxH R q p s hcop n]
    refine hrel_le ?_
    rw [lensSkeinRel_def, heegaardSkeinRel_eq_two_generators]
    exact Submodule.subset_span (Set.mem_union_right _ ⟨_, rfl⟩)
  have hunit_mem (u : Rˣ) (x : Polynomial R) : (u : R) • x ∈ W ↔ x ∈ W :=
    ⟨fun h ↦ by
      have h' := Submodule.smul_mem W ((u⁻¹ : Rˣ) : R) h
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h',
     fun h ↦ Submodule.smul_mem W (u : R) h⟩
  have hP_shift (m : ℤ) : auxH R q p s (m + (p : ℤ)) ∈ W ↔ auxH R q p s m ∈ W := by
    have hm := hM_mem (m + (p : ℤ))
    rw [add_sub_cancel_right] at hm
    constructor
    · intro h1
      have h2 := sub_mem hm h1
      rw [add_sub_cancel_left] at h2
      exact (hunit_mem _ _).1 h2
    · intro h2
      have hu : (((-1 : Rˣ) ^ s * q ^ (2 + s * (2 * (m + (p : ℤ)) - (p : ℤ))) : Rˣ) : R) •
          auxH R q p s m ∈ W := Submodule.smul_mem W _ h2
      have h1 := sub_mem hm hu
      rwa [add_sub_cancel_right] at h1
  have hP_add_mul_p (m k : ℤ) : auxH R q p s (m + k * (p : ℤ)) ∈ W ↔ auxH R q p s m ∈ W := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show m + ((k : ℤ) + 1) * (p : ℤ) = (m + (k : ℤ) * (p : ℤ)) + (p : ℤ) by ring,
        hP_shift, ih]
    | pred k ih =>
      rw [← hP_shift, show m + (-(k : ℤ) - 1) * (p : ℤ) + (p : ℤ) =
        m + (-(k : ℤ)) * (p : ℤ) by ring, ih]
  set a := TorusSkein.lensGluingA p s
  have hP_refl_a (m : ℤ) : auxH R q p s (2 * a - m) ∈ W ↔ auxH R q p s m ∈ W := by
    have ht := hT_mem (m - a)
    have h1 : m - a + a = m := by ring
    have h2 : a - (m - a) = 2 * a - m := by ring
    rw [h1, h2] at ht
    constructor
    · intro hr
      have hu : (((-1 : Rˣ) ^ TorusSkein.lensGluingB p s *
          q ^ (TorusSkein.lensGluingB p s * (-a + 2 * (m - a)) - 1) : Rˣ) : R) •
          auxH R q p s (2 * a - m) ∈ W := Submodule.smul_mem W _ hr
      have hl := add_mem ht hu
      rw [sub_add_cancel] at hl
      exact (hunit_mem _ _).1 hl
    · intro hl
      have hu : (((-1 : Rˣ) ^ TorusSkein.lensGluingB p s *
          q ^ (-TorusSkein.lensGluingB p s * (a + 2 * (m - a)) - 1) : Rˣ) : R) •
          auxH R q p s m ∈ W := Submodule.smul_mem W _ hl
      have hr := sub_mem hu ht
      rw [sub_sub_cancel] at hr
      exact (hunit_mem _ _).1 hr
  have hP_neg_base (r : ℕ) (hr : r < p) :
      auxH R q p s (-(r : ℤ)) ∈ W ↔ auxH R q p s (r : ℤ) ∈ W := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · conv_rhs => rw [← sub_add_cancel (r : ℤ) (p : ℤ), hP_shift]
      have h1 : auxH R q p s (-(r : ℤ)) =
          (((-1 : Rˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * -(r : ℤ))) : Rˣ) : R) •
            Polynomial.Chebyshev.S R ((p - r - 1 : ℕ) : ℤ) -
          ((q ^ (-2 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R ((r - 1 : ℕ) : ℤ) := by
        simp only [auxH_def]
        have he1 : -(r : ℤ) + (p : ℤ) - 1 = ((p - r - 1 : ℕ) : ℤ) := by omega
        have he2 : Polynomial.Chebyshev.S R (-(r : ℤ) - 1) =
            -Polynomial.Chebyshev.S R ((r - 1 : ℕ) : ℤ) := by
          rw [Polynomial.Chebyshev.S_neg_sub_one]; congr 2; omega
        rw [he1, he2, smul_neg, ← sub_eq_add_neg]
      have h2 : auxH R q p s ((r : ℤ) - (p : ℤ)) =
          (((-1 : Rˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * ((r : ℤ) - (p : ℤ)))) : Rˣ) : R) •
            Polynomial.Chebyshev.S R ((r - 1 : ℕ) : ℤ) -
          ((q ^ (-2 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R ((p - r - 1 : ℕ) : ℤ) := by
        simp only [auxH_def]
        have he1 : (r : ℤ) - (p : ℤ) + (p : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) := by omega
        have he2 : Polynomial.Chebyshev.S R ((r : ℤ) - (p : ℤ) - 1) =
            -Polynomial.Chebyshev.S R ((p - r - 1 : ℕ) : ℤ) := by
          rw [show (r : ℤ) - (p : ℤ) - 1 = -((p : ℤ) - (r : ℤ)) - 1 by ring,
            Polynomial.Chebyshev.S_neg_sub_one]
          congr 2; omega
        rw [he1, he2, smul_neg, ← sub_eq_add_neg]
      rw [h1, h2]
      by_cases hrl : r - 1 ≤ p / 2
      · have hSr : Polynomial.Chebyshev.S R ((r - 1 : ℕ) : ℤ) ∈ W := hS_small (r - 1) hrl
        constructor <;> intro hm
        · have hbig : Polynomial.Chebyshev.S R ((p - r - 1 : ℕ) : ℤ) ∈ W := by
            have := add_mem hm (Submodule.smul_mem W ((q ^ (-2 : ℤ) : Rˣ) : R) hSr)
            rw [sub_add_cancel] at this
            exact (hunit_mem _ _).1 this
          exact sub_mem (Submodule.smul_mem W _ hSr) (Submodule.smul_mem W _ hbig)
        · have hbig : Polynomial.Chebyshev.S R ((p - r - 1 : ℕ) : ℤ) ∈ W := by
            have := sub_mem
              (Submodule.smul_mem W
                (((-1 : Rˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * ((r : ℤ) - (p : ℤ)))) : Rˣ) : R) hSr)
              hm
            rw [sub_sub_cancel] at this
            exact (hunit_mem _ _).1 this
          exact sub_mem (Submodule.smul_mem W _ hbig) (Submodule.smul_mem W _ hSr)
      · have hprl : p - r - 1 ≤ p / 2 := by omega
        have hSpr : Polynomial.Chebyshev.S R ((p - r - 1 : ℕ) : ℤ) ∈ W :=
          hS_small (p - r - 1) hprl
        constructor <;> intro hm
        · have hbig : Polynomial.Chebyshev.S R ((r - 1 : ℕ) : ℤ) ∈ W := by
            have := sub_mem
              (Submodule.smul_mem W
                (((-1 : Rˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * -(r : ℤ))) : Rˣ) : R) hSpr)
              hm
            rw [sub_sub_cancel] at this
            exact (hunit_mem _ _).1 this
          exact sub_mem (Submodule.smul_mem W _ hbig) (Submodule.smul_mem W _ hSpr)
        · have hbig : Polynomial.Chebyshev.S R ((r - 1 : ℕ) : ℤ) ∈ W := by
            have := add_mem hm (Submodule.smul_mem W ((q ^ (-2 : ℤ) : Rˣ) : R) hSpr)
            rw [sub_add_cancel] at this
            exact (hunit_mem _ _).1 this
          exact sub_mem (Submodule.smul_mem W _ hSpr) (Submodule.smul_mem W _ hbig)
  have hP_neg (m : ℤ) : auxH R q p s (-m) ∈ W ↔ auxH R q p s m ∈ W := by
    let r : ℕ := (m % (p : ℤ)).toNat
    have hr_lt : r < p := by
      have h1 := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < (p : ℤ))
      have h2 := Int.emod_nonneg m (by omega : (p : ℤ) ≠ 0)
      omega
    have hm_eq : m = (r : ℤ) + (m / (p : ℤ)) * (p : ℤ) := by
      have h2 := Int.emod_nonneg m (by omega : (p : ℤ) ≠ 0)
      have hdiv := Int.mul_ediv_add_emod m (p : ℤ)
      have hr_cast : (r : ℤ) = m % (p : ℤ) := Int.toNat_of_nonneg h2
      linarith
    have hneg_eq : -m = -(r : ℤ) + (-(m / (p : ℤ))) * (p : ℤ) := by linarith
    rw [hneg_eq, hP_add_mul_p, hP_neg_base r hr_lt, ← hP_add_mul_p (r : ℤ) (m / (p : ℤ)), ← hm_eq]
  have hP_shift_2a (m : ℤ) : auxH R q p s (m + 2 * a) ∈ W ↔ auxH R q p s m ∈ W := by
    rw [← hP_neg m, ← hP_refl_a (-m), show 2 * a - -m = m + 2 * a by ring]
  have hP_add_mul_2a (m k : ℤ) : auxH R q p s (m + k * (2 * a)) ∈ W ↔ auxH R q p s m ∈ W := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show m + ((k : ℤ) + 1) * (2 * a) = (m + (k : ℤ) * (2 * a)) + 2 * a by ring,
        hP_shift_2a, ih]
    | pred k ih =>
      rw [← hP_shift_2a, show m + (-(k : ℤ) - 1) * (2 * a) + 2 * a =
        m + (-(k : ℤ)) * (2 * a) by ring, ih]
  have hS_lt_p (d : ℕ) (hd : d < p) : Polynomial.Chebyshev.S R (d : ℕ) ∈ W := by
    by_cases hle : d ≤ p / 2
    · exact hS_small d hle
    · have hp3 : 3 ≤ p := by omega
      have hgcd : Int.gcd a (p : ℤ) = 1 := TorusSkein.gcd_lensGluingA p s hcop
      have hbez_ap : a * Int.gcdA a (p : ℤ) + (p : ℤ) * Int.gcdB a (p : ℤ) = 1 := by
        have h := Int.gcd_eq_gcd_ab a (p : ℤ)
        rw [hgcd, Nat.cast_one] at h
        exact h.symm
      have hP_shift_2 (m : ℤ) : auxH R q p s (m + 2) ∈ W ↔ auxH R q p s m ∈ W := by
        have heq : m + 2 =
            m + Int.gcdA a (p : ℤ) * (2 * a) + (2 * Int.gcdB a (p : ℤ)) * (p : ℤ) := by
          linear_combination -2 * hbez_ap
        rw [heq, hP_add_mul_p, hP_add_mul_2a]
      have hbase1 : auxH R q p s (-((p / 2 : ℕ) : ℤ)) ∈ W := by
        simp only [auxH_def]
        have he1 : -((p / 2 : ℕ) : ℤ) + (p : ℤ) - 1 = ((p - p / 2 - 1 : ℕ) : ℤ) := by omega
        have he2 : Polynomial.Chebyshev.S R (-((p / 2 : ℕ) : ℤ) - 1) =
            -Polynomial.Chebyshev.S R ((p / 2 - 1 : ℕ) : ℤ) := by
          rw [Polynomial.Chebyshev.S_neg_sub_one]; congr 2; omega
        rw [he1, he2, smul_neg]
        exact add_mem (Submodule.smul_mem W _ (hS_small (p - p / 2 - 1) (by omega)))
          (neg_mem (Submodule.smul_mem W _ (hS_small (p / 2 - 1) (by omega))))
      have hallH (m : ℤ) : auxH R q p s m ∈ W := by
        have hP_add_even (x t : ℤ) : auxH R q p s (x + 2 * t) ∈ W ↔ auxH R q p s x ∈ W := by
          induction t using Int.induction_on with
          | zero => simp
          | succ t ih =>
            rw [show x + 2 * ((t : ℤ) + 1) = (x + 2 * (t : ℤ)) + 2 by ring, hP_shift_2, ih]
          | pred t ih =>
            rw [← hP_shift_2, show x + 2 * (-(t : ℤ) - 1) + 2 = x + 2 * (-(t : ℤ)) by ring, ih]
        rcases Nat.even_or_odd p with ⟨m0, hm0⟩ | ⟨m0, hm0⟩
        · have hbase2 : auxH R q p s (-((p / 2 + 1 : ℕ) : ℤ)) ∈ W := by
            simp only [auxH_def]
            have he1 : -((p / 2 + 1 : ℕ) : ℤ) + (p : ℤ) - 1 =
                ((p - (p / 2 + 1) - 1 : ℕ) : ℤ) := by omega
            have he2 : Polynomial.Chebyshev.S R (-((p / 2 + 1 : ℕ) : ℤ) - 1) =
                -Polynomial.Chebyshev.S R ((p / 2 : ℕ) : ℤ) := by
              rw [Polynomial.Chebyshev.S_neg_sub_one]; congr 2; omega
            rw [he1, he2, smul_neg]
            exact add_mem (Submodule.smul_mem W _ (hS_small (p - (p / 2 + 1) - 1) (by omega)))
              (neg_mem (Submodule.smul_mem W _ (hS_small (p / 2) le_rfl)))
          rcases Int.even_or_odd (m + ((p / 2 : ℕ) : ℤ)) with ⟨t, ht⟩ | ⟨t, ht⟩
          · have heq : m = -((p / 2 : ℕ) : ℤ) + 2 * t := by omega
            rw [heq, hP_add_even]; exact hbase1
          · have heq : m = -((p / 2 + 1 : ℕ) : ℤ) + 2 * (t + 1) := by omega
            rw [heq, hP_add_even]; exact hbase2
        · have hP_shift_1 (x : ℤ) : auxH R q p s (x + 1) ∈ W ↔ auxH R q p s x ∈ W := by
            have heq : x + 1 = x + (-(m0 : ℤ)) * 2 + (p : ℤ) := by omega
            rw [heq, hP_shift, show x + (-(m0 : ℤ)) * 2 = x + 2 * (-(m0 : ℤ)) by ring, hP_add_even]
          have hP_add_any (x t : ℤ) : auxH R q p s (x + t) ∈ W ↔ auxH R q p s x ∈ W := by
            induction t using Int.induction_on with
            | zero => simp
            | succ t ih =>
              rw [show x + ((t : ℤ) + 1) = (x + (t : ℤ)) + 1 by ring, hP_shift_1, ih]
            | pred t ih =>
              rw [← hP_shift_1, show x + (-(t : ℤ) - 1) + 1 = x + (-(t : ℤ)) by ring, ih]
          rw [show m = -((p / 2 : ℕ) : ℤ) + (m + ((p / 2 : ℕ) : ℤ)) by ring, hP_add_any]
          exact hbase1
      set k : ℕ := p - 1 - d
      have hk_mem := hallH (-(k : ℤ))
      rcases eq_or_ne k 0 with hk0 | hk0
      · rw [hk0, Nat.cast_zero, neg_zero] at hk_mem
        simp only [auxH_def, zero_add, zero_sub] at hk_mem
        have hs0 : Polynomial.Chebyshev.S R (-1 : ℤ) = 0 := by norm_num
        rw [hs0, smul_zero, add_zero] at hk_mem
        have hcast : ((p : ℤ) - 1) = (d : ℕ) := by omega
        rw [hcast] at hk_mem
        exact (hunit_mem _ _).1 hk_mem
      · simp only [auxH_def] at hk_mem
        have he1 : -(k : ℤ) + (p : ℤ) - 1 = (d : ℕ) := by omega
        have he2 : Polynomial.Chebyshev.S R (-(k : ℤ) - 1) =
            -Polynomial.Chebyshev.S R ((k - 1 : ℕ) : ℤ) := by
          rw [Polynomial.Chebyshev.S_neg_sub_one]; congr 2; omega
        rw [he1, he2, smul_neg] at hk_mem
        have hSk : Polynomial.Chebyshev.S R ((k - 1 : ℕ) : ℤ) ∈ W := hS_small (k - 1) (by omega)
        have hbig := add_mem hk_mem (Submodule.smul_mem W ((q ^ (-2 : ℤ) : Rˣ) : R) hSk)
        rw [neg_add_cancel_right] at hbig
        exact (hunit_mem _ _).1 hbig
  have hS_all (d : ℕ) : Polynomial.Chebyshev.S R (d : ℕ) ∈ W := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases hd : d < p
      · exact hS_lt_p d hd
      · set n : ℕ := d - p + 1
        have hdn : (n : ℤ) + (p : ℤ) - 1 = (d : ℕ) := by omega
        have hm' := hM_mem (n : ℤ)
        simp only [auxH_def, sub_add_cancel] at hm'
        rw [hdn] at hm'
        have hSn1 : Polynomial.Chebyshev.S R ((n : ℤ) - 1) ∈ W := by
          have : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
          rw [this]; exact ih (n - 1) (by omega)
        have hSnp : Polynomial.Chebyshev.S R ((n : ℤ) - (p : ℤ) - 1) ∈ W := by
          by_cases hnp : p < n
          · have : (n : ℤ) - (p : ℤ) - 1 = ((n - p - 1 : ℕ) : ℤ) := by omega
            rw [this]; exact ih (n - p - 1) (by omega)
          · by_cases heq : n = p
            · rw [heq, sub_self, zero_sub]
              have : Polynomial.Chebyshev.S R (-1 : ℤ) = 0 := by norm_num
              rw [this]; exact zero_mem W
            · have : Polynomial.Chebyshev.S R ((n : ℤ) - (p : ℤ) - 1) =
                  -Polynomial.Chebyshev.S R ((p - n - 1 : ℕ) : ℤ) := by
                rw [show (n : ℤ) - (p : ℤ) - 1 = -((p : ℤ) - (n : ℤ)) - 1 by ring,
                  Polynomial.Chebyshev.S_neg_sub_one]
                congr 2; omega
              rw [this]; exact neg_mem (ih (p - n - 1) (by omega))
        have hrem :
            ((q ^ (-2 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R ((n : ℤ) - 1) +
              (((-1 : Rˣ) ^ s * q ^ (2 + s * (2 * (n : ℤ) - (p : ℤ))) : Rˣ) : R) •
                (((((-1 : Rˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * ((n : ℤ) - (p : ℤ)))) : Rˣ) : R) •
                    Polynomial.Chebyshev.S R ((n : ℤ) - 1)) +
                  ((q ^ (-2 : ℤ) : Rˣ) : R) •
                    Polynomial.Chebyshev.S R ((n : ℤ) - (p : ℤ) - 1)) ∈ W :=
          add_mem (Submodule.smul_mem W _ hSn1)
            (Submodule.smul_mem W _
              (add_mem (Submodule.smul_mem W _ hSn1) (Submodule.smul_mem W _ hSnp)))
        have hlead := sub_mem hm' hrem
        rw [add_assoc, add_sub_cancel_right] at hlead
        exact (hunit_mem _ _).1 hlead
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro f _
    refine Submodule.span_induction ?_ (zero_mem W) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem W c ha) (mem_span_chebyshev_S_nat R f)
    rintro _ ⟨d, rfl⟩
    exact hS_all d
  rw [eq_top_iff]
  intro x _
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (lensSkeinRel R q p s hcop) x
  have hfW : f ∈ U ⊔ lensSkeinRel R q p s hcop := by
    change f ∈ W
    rw [hW_top]
    trivial
  rcases Submodule.mem_sup.1 hfW with ⟨u, hu, r, hr, rfl⟩
  have hr0 : mkQ R q p s hcop r = 0 := (mkQ_eq_zero_iff R q p s hcop r).2 hr
  rw [show (lensSkeinRel R q p s hcop).mkQ (u + r) = mkQ R q p s hcop (u + r) from rfl,
    map_add, hr0, add_zero]
  refine Submodule.span_induction ?_ (zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hu
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨i, rfl⟩

end ChebyshevReduction

/-! ### 5. Involutive Symmetries of `L(p, 1)`, `L(p, -1)` and Explicit `L(3, 2)` Formula -/

section Symmetries
variable (R : Type*) [CommRing R] (q : Rˣ)

private theorem gl2NegLinear_aeval_longitude_eq_self (γ : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : γ.det = -1) (hfix : TorusSkein.gl2NegLinear R q γ (TorusSkein.longitude R q) =
      TorusSkein.longitude R q) (f : Polynomial R) :
    TorusSkein.gl2NegLinear R q γ (Polynomial.aeval (TorusSkein.longitude R q) f) =
      Polynomial.aeval (TorusSkein.longitude R q) f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add, map_add, hf₁, hf₂]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul]
    congr 1
    induction n with
    | zero => simp [TorusSkein.gl2NegLinear_one]
    | succ n ih =>
      rw [pow_succ, map_mul, aeval_X, TorusSkein.gl2NegLinear_mul R q γ hdet, hfix, ih,
        map_pow, aeval_X, ← pow_succ', pow_succ]

/-- Involutive curve symmetry in $K_q(L(p, 1))$: the curves $(1, p - n)_T$ and $(1, n)_T$
represent the same class in $K_q(L(p, 1))$ for every $n \in \mathbb{Z}$. -/
theorem mkQ_solidTorusAct_curve_one_sub (p : ℕ) (hcop : Int.gcd (p : ℤ) 1 = 1) (n : ℤ) :
    mkQ R q p 1 hcop (solidTorusAct R q 1 (TorusSkein.curve R q 1 ((p : ℤ) - n))) =
      mkQ R q p 1 hcop (solidTorusAct R q 1 (TorusSkein.curve R q 1 n)) := by
  rw [← sub_eq_zero, ← map_sub, mkQ_eq_zero_iff, lensSkeinRel_eq_involution R q p hcop,
    mem_heegaardSkeinRel_iff]
  set f := solidTorusAct R q 1 (TorusSkein.curve R q 1 n)
  refine ⟨TorusSkein.curve R q 1 n - Polynomial.aeval (TorusSkein.longitude R q) f, ?_, ?_⟩
  · rw [mem_solidTorusAnnihilator_iff, ← solidTorusEvalOne_apply, map_sub,
      solidTorusEvalOne_apply, solidTorusEvalOne_apply, solidTorusAct_one_aeval_longitude,
      sub_self]
  · have hfix : TorusSkein.gl2NegLinear R q (TorusSkein.lensInvolutionMatrix p)
        (TorusSkein.longitude R q) = TorusSkein.longitude R q := by
      rw [TorusSkein.longitude_def, TorusSkein.gl2NegLinear_curve]
      simpa using TorusSkein.curve_neg R q 0 1
    rw [map_sub, TorusSkein.gl2NegLinear_curve,
      gl2NegLinear_aeval_longitude_eq_self R q _ (TorusSkein.det_lensInvolutionMatrix p) hfix f,
      ← solidTorusEvalOne_apply, map_sub, solidTorusEvalOne_apply, solidTorusEvalOne_apply,
      solidTorusAct_one_aeval_longitude]
    simp [f, sub_eq_add_neg]

/-- Involutive curve symmetry in $K_q(L(p, -1))$: the curves $(1, -(p + n))_T$ and $(1, n)_T$
represent the same class in $K_q(L(p, -1))$ for every $n \in \mathbb{Z}$. -/
theorem mkQ_solidTorusAct_curve_one_neg_add (p : ℕ) (hcop : Int.gcd (p : ℤ) (-1) = 1) (n : ℤ) :
    mkQ R q p (-1) hcop (solidTorusAct R q 1 (TorusSkein.curve R q 1 (-((p : ℤ) + n)))) =
      mkQ R q p (-1) hcop (solidTorusAct R q 1 (TorusSkein.curve R q 1 n)) := by
  rw [← sub_eq_zero, ← map_sub, mkQ_eq_zero_iff, lensSkeinRel_eq_neg_involution R q p hcop,
    mem_heegaardSkeinRel_iff]
  set γ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-1, 0], ![(p : ℤ), 1]]
  have hdet : γ.det = -1 := by rw [Matrix.det_fin_two]; simp [γ]
  set f := solidTorusAct R q 1 (TorusSkein.curve R q 1 n)
  refine ⟨TorusSkein.curve R q 1 n - Polynomial.aeval (TorusSkein.longitude R q) f, ?_, ?_⟩
  · rw [mem_solidTorusAnnihilator_iff, ← solidTorusEvalOne_apply, map_sub,
      solidTorusEvalOne_apply, solidTorusEvalOne_apply, solidTorusAct_one_aeval_longitude,
      sub_self]
  · have hfix : TorusSkein.gl2NegLinear R q γ (TorusSkein.longitude R q) =
        TorusSkein.longitude R q := by
      rw [TorusSkein.longitude_def, TorusSkein.gl2NegLinear_curve]
      simp [γ]
    rw [map_sub, TorusSkein.gl2NegLinear_curve,
      gl2NegLinear_aeval_longitude_eq_self R q γ hdet hfix f,
      ← solidTorusEvalOne_apply, map_sub, solidTorusEvalOne_apply, solidTorusEvalOne_apply,
      solidTorusAct_one_aeval_longitude]
    have hcurve : TorusSkein.curve R q (γ 0 0 * 1 + γ 0 1 * n) (γ 1 0 * 1 + γ 1 1 * n) =
        TorusSkein.curve R q 1 (-((p : ℤ) + n)) := by
      rw [← TorusSkein.curve_neg]
      simp [γ]
    rw [hcurve]

private theorem solidTorusAct_one_curve_one (t : ℤ) :
    solidTorusAct R q 1 (TorusSkein.curve R q 1 t) =
      (-(q ^ (-(t + 2)) : Rˣ)) • Polynomial.Chebyshev.S R t +
        (-(q ^ (2 - t) : Rˣ)) • Polynomial.Chebyshev.S R (-t) := by
  have h1 : (1 : Polynomial R) = Polynomial.Chebyshev.S R ((1 : ℤ) - 1) := by simp
  conv_lhs => rw [h1]
  rw [solidTorusAct_chebyshev_S_curve]
  congr 2
  · ext; simp
  · congr 1; ring
  · rw [show (-1 : Rˣ) ^ (1 : ℤ) = -1 by simp, neg_one_mul]
    congr 2; ring
  · congr 1; ring

private theorem chebyshev_S_neg_two : Polynomial.Chebyshev.S R (-2 : ℤ) = -1 := by
  have hi1 : (-2 : ℤ) = -(1 : ℤ) - 1 := by norm_num
  have hi2 : (1 : ℤ) - 1 = 0 := by norm_num
  rw [hi1, Polynomial.Chebyshev.S_neg_sub_one, hi2, Polynomial.Chebyshev.S_zero]

/-- Explicit reduction of the curve $(1, 2)_T$ in $K_q(L(3, -1))$:
$[f(2)] = (1 - q^{-8}) [1] + q^{-2} [f(1)]$. -/
theorem mkQ_solidTorusAct_curve_one_two_three_neg_one (hcop : Int.gcd (3 : ℤ) (-1) = 1) :
    mkQ R q 3 (-1) hcop (solidTorusAct R q 1 (TorusSkein.curve R q 1 2)) =
      (1 - ((q ^ (-8 : ℤ) : Rˣ) : R)) • mkQ R q 3 (-1) hcop 1 +
        ((q ^ (-2 : ℤ) : Rˣ) : R) •
          mkQ R q 3 (-1) hcop (solidTorusAct R q 1 (TorusSkein.curve R q 1 1)) := by
  have hsym := mkQ_solidTorusAct_curve_one_neg_add R q 3 hcop (-1)
  have h1 : solidTorusAct R q 1 (TorusSkein.curve R q 1 (-(((3 : ℕ) : ℤ) + -1))) =
      1 - ((q ^ (4 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R 2 := by
    rw [show -(((3 : ℕ) : ℤ) + -1) = -2 by norm_num, solidTorusAct_one_curve_one,
      chebyshev_S_neg_two R]
    simp [Units.smul_def, sub_eq_add_neg, add_comm]
  have h2 : solidTorusAct R q 1 (TorusSkein.curve R q 1 (-1)) =
      (-((q ^ (3 : ℤ) : Rˣ) : R)) • Polynomial.Chebyshev.S R 1 := by
    rw [solidTorusAct_one_curve_one]
    have hs : Polynomial.Chebyshev.S R (-1 : ℤ) = 0 := by norm_num
    rw [hs, smul_zero, zero_add]
    simp [Units.smul_def]
  have hS2 : mkQ R q 3 (-1) hcop (Polynomial.Chebyshev.S R 2) =
      ((q ^ (-4 : ℤ) : Rˣ) : R) • mkQ R q 3 (-1) hcop 1 +
        ((q ^ (-1 : ℤ) : Rˣ) : R) • mkQ R q 3 (-1) hcop (Polynomial.Chebyshev.S R 1) := by
    rw [h1, h2, map_sub, map_smul, map_smul, neg_smul] at hsym
    have hq4 : ((q ^ (4 : ℤ) : Rˣ) : R) • mkQ R q 3 (-1) hcop (Polynomial.Chebyshev.S R 2) =
        mkQ R q 3 (-1) hcop 1 +
          ((q ^ (3 : ℤ) : Rˣ) : R) • mkQ R q 3 (-1) hcop (Polynomial.Chebyshev.S R 1) := by
      have := congrArg (fun x ↦ x + ((q ^ (4 : ℤ) : Rˣ) : R) •
        mkQ R q 3 (-1) hcop (Polynomial.Chebyshev.S R 2) +
        ((q ^ (3 : ℤ) : Rˣ) : R) • mkQ R q 3 (-1) hcop (Polynomial.Chebyshev.S R 1)) hsym
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this.symm
    have hmul := congrArg (((q ^ (-4 : ℤ) : Rˣ) : R) • ·) hq4
    simp only [smul_add, smul_smul, ← Units.val_mul, ← zpow_add] at hmul
    have e0 : (-4 : ℤ) + 4 = 0 := by norm_num
    have e1 : (-4 : ℤ) + 3 = -1 := by norm_num
    rw [e0, e1, zpow_zero, Units.val_one, one_smul] at hmul
    exact hmul
  have hf2 : solidTorusAct R q 1 (TorusSkein.curve R q 1 2) =
      1 - ((q ^ (-4 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R 2 := by
    rw [solidTorusAct_one_curve_one, chebyshev_S_neg_two R]
    simp [Units.smul_def, sub_eq_add_neg, add_comm]
  have hf1 : solidTorusAct R q 1 (TorusSkein.curve R q 1 1) =
      (-((q ^ (-3 : ℤ) : Rˣ) : R)) • Polynomial.Chebyshev.S R 1 := by
    rw [solidTorusAct_one_curve_one]
    have hs : Polynomial.Chebyshev.S R (-1 : ℤ) = 0 := by norm_num
    rw [hs, smul_zero, add_zero]
    simp [Units.smul_def]
  rw [hf2, hf1, map_sub, map_smul, hS2, map_smul, neg_smul, smul_add, smul_neg, smul_smul,
    smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
    ← zpow_add, ← zpow_add]
  have h8 : (-4 : ℤ) + -4 = -8 := by norm_num
  have h5 : (-4 : ℤ) + -1 = -5 := by norm_num
  have h5' : (-2 : ℤ) + -3 = -5 := by norm_num
  rw [h8, h5, h5', sub_smul, one_smul]
  abel

/-- Explicit Chebyshev reduction $[S_2] = q^4 ([1] - [S_1])$ in $K_q(L(3, 2))$. -/
theorem mkQ_chebyshev_S_two_three_two (hcop : Int.gcd (3 : ℤ) 2 = 1) :
    mkQ R q 3 2 hcop (Polynomial.Chebyshev.S R 2) =
      ((q ^ (4 : ℤ) : Rˣ) : R) •
        (mkQ R q 3 2 hcop 1 - mkQ R q 3 2 hcop (Polynomial.Chebyshev.S R 1)) := by
  have hdet : (Matrix.of ![![2, 1], ![(3 : ℤ), 1]]).det = -1 := by
    rw [Matrix.det_fin_two]; norm_num
  have hrel : lensSkeinRel R q 3 2 hcop =
      heegaardSkeinRel R q (Matrix.of ![![2, 1], ![(3 : ℤ), 1]]) hdet :=
    heegaardSkeinRel_eq_of_first_col_eq R q _ _ (by simp) (by simp)
  have hm2 : solidTorusAct R q (Polynomial.Chebyshev.S R 1)
      (TorusSkein.gl2NegLinear R q (Matrix.of ![![2, 1], ![(3 : ℤ), 1]])
        (meridianRelator R q)) ∈ lensSkeinRel R q 3 2 hcop := by
    rw [hrel, heegaardSkeinRel_eq_two_generators]
    exact Submodule.subset_span (Set.mem_union_left _ ⟨Polynomial.Chebyshev.S R 1, rfl⟩)
  have ht1 : solidTorusAct R q 1
      (TorusSkein.gl2NegLinear R q (Matrix.of ![![2, 1], ![(3 : ℤ), 1]])
        (twistRelator R q)) ∈ lensSkeinRel R q 3 2 hcop := by
    rw [hrel, heegaardSkeinRel_eq_two_generators]
    exact Submodule.subset_span (Set.mem_union_right _ ⟨1, rfl⟩)
  have hm2_eq :
      solidTorusAct R q (Polynomial.Chebyshev.S R 1)
        (TorusSkein.gl2NegLinear R q (Matrix.of ![![2, 1], ![(3 : ℤ), 1]])
          (meridianRelator R q)) =
      ((q ^ (-14 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R 4 -
        ((q ^ (2 : ℤ) : Rˣ) : R) • 1 +
        (((q ^ (2 : ℤ) : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) •
          Polynomial.Chebyshev.S R 1 := by
    rw [meridianRelator_def, map_add, map_smul, TorusSkein.meridian_def,
      TorusSkein.gl2NegLinear_curve, TorusSkein.gl2NegLinear_one]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero]
    rw [solidTorusAct_add_right, solidTorusAct_smul_right, solidTorusAct_one]
    have hact : solidTorusAct R q (Polynomial.Chebyshev.S R 1) (TorusSkein.curve R q 2 3) =
        ((q ^ (-14 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R 4 -
          ((q ^ (2 : ℤ) : Rˣ) : R) • 1 := by
      have hS1 : Polynomial.Chebyshev.S R 1 = Polynomial.Chebyshev.S R ((2 : ℤ) - 1) := by
        congr 1
      rw [hS1, solidTorusAct_chebyshev_S_curve]
      have hs : Polynomial.Chebyshev.S R ((2 : ℤ) - 3 - 1) = -1 := by
        have hi : (2 : ℤ) - 3 - 1 = -2 := by norm_num
        rw [hi]; exact chebyshev_S_neg_two R
      have hi : (2 : ℤ) + 3 - 1 = 4 := by norm_num
      have hu1 : ((-1 : Rˣ) ^ (2 : ℤ) * q ^ (-(2 : ℤ) * (3 + 2 * 2)) : Rˣ) = q ^ (-14 : ℤ) := by
        rw [show (-1 : Rˣ) ^ (2 : ℤ) = 1 by ext; simp, one_mul]; congr 1
      have hu2 : ((-1 : Rˣ) ^ (2 : ℤ) * q ^ ((2 : ℤ) * (-3 + 2 * 2)) : Rˣ) = q ^ (2 : ℤ) := by
        rw [show (-1 : Rˣ) ^ (2 : ℤ) = 1 by ext; simp, one_mul]; congr 1
      rw [hs, hi, hu1, hu2, Units.smul_def, Units.smul_def, smul_neg, ← sub_eq_add_neg]
    have hq2 : ((q ^ 2 : Rˣ) : R) = ((q ^ (2 : ℤ) : Rˣ) : R) := by norm_cast
    rw [hact, hq2]
  have ht1_eq :
      solidTorusAct R q 1
        (TorusSkein.gl2NegLinear R q (Matrix.of ![![2, 1], ![(3 : ℤ), 1]])
          (twistRelator R q)) =
      -((q ^ (-18 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R 4 +
        ((q ^ (-6 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R 2 -
        ((q ^ (-6 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R 1 := by
    rw [twistRelator_def, map_add, map_smul, TorusSkein.longitude_def,
      TorusSkein.gl2NegLinear_curve, TorusSkein.gl2NegLinear_curve]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, zero_add]
    rw [← solidTorusEvalOne_apply, map_add, map_smul, solidTorusEvalOne_apply,
      solidTorusEvalOne_apply]
    have h1 : (1 : Polynomial R) = Polynomial.Chebyshev.S R ((1 : ℤ) - 1) := by simp
    rw [h1, solidTorusAct_chebyshev_S_curve, solidTorusAct_chebyshev_S_curve]
    have hs4 : Polynomial.Chebyshev.S R ((1 : ℤ) - (3 + 1) - 1) =
        -Polynomial.Chebyshev.S R 2 := by
      have h := Polynomial.Chebyshev.S_neg_sub_one R 3
      have hi1 : (1 : ℤ) - (3 + 1) - 1 = -(3 : ℤ) - 1 := by norm_num
      have hi2 : (3 : ℤ) - 1 = 2 := by norm_num
      rw [hi1, h, hi2]
    have hs1 : Polynomial.Chebyshev.S R ((1 : ℤ) - 1 - 1) = 0 := by
      have hi : (1 : ℤ) - 1 - 1 = -1 := by norm_num
      rw [hi]; exact Polynomial.Chebyshev.S_neg_one R
    have hi4 : (1 : ℤ) + (3 + 1) - 1 = 4 := by norm_num
    have hi1 : (1 : ℤ) + 1 - 1 = 1 := by norm_num
    have hneg3 : ((-1 : Rˣ) ^ (2 + 1 : ℤ) : Rˣ) = -1 := by
      rw [show (2 + 1 : ℤ) = (3 : ℕ) by norm_num, zpow_natCast]; ext; norm_num
    have hu1 : ((-1 : Rˣ) ^ (2 + 1 : ℤ) * q ^ (-(2 + 1 : ℤ) * (3 + 1 + 2 * 1)) : Rˣ) =
        -(q ^ (-18 : ℤ)) := by
      rw [hneg3, neg_one_mul]; congr 2
    have hu2 : ((-1 : Rˣ) ^ (2 + 1 : ℤ) * q ^ ((2 + 1 : ℤ) * (-(3 + 1) + 2 * 1)) : Rˣ) =
        -(q ^ (-6 : ℤ)) := by
      rw [hneg3, neg_one_mul]; congr 2
    have hu3 : ((-1 : Rˣ) ^ (1 : ℤ) * q ^ (-(1 : ℤ) * (1 + 2 * 1)) : Rˣ) =
        -(q ^ (-3 : ℤ)) := by
      rw [zpow_one, neg_one_mul]; congr 2
    rw [hs4, hs1, hi4, hi1, hu1, hu2, hu3, smul_zero, add_zero, Units.smul_def, Units.smul_def,
      Units.smul_def, Units.val_neg, Units.val_neg, Units.val_neg, neg_smul, neg_smul, smul_neg,
      neg_neg, neg_smul, smul_neg, smul_smul, ← Units.val_mul, ← zpow_add]
    have h6 : (-3 : ℤ) + -3 = -6 := by norm_num
    rw [h6]; abel
  have hcomb :
      ((q ^ (-4 : ℤ) : Rˣ) : R) •
          solidTorusAct R q (Polynomial.Chebyshev.S R 1)
            (TorusSkein.gl2NegLinear R q (Matrix.of ![![2, 1], ![(3 : ℤ), 1]])
              (meridianRelator R q)) +
        solidTorusAct R q 1
          (TorusSkein.gl2NegLinear R q (Matrix.of ![![2, 1], ![(3 : ℤ), 1]])
            (twistRelator R q)) ∈ lensSkeinRel R q 3 2 hcop :=
    add_mem (Submodule.smul_mem _ _ hm2) ht1
  have hcomb_eq :
      ((q ^ (-4 : ℤ) : Rˣ) : R) •
          solidTorusAct R q (Polynomial.Chebyshev.S R 1)
            (TorusSkein.gl2NegLinear R q (Matrix.of ![![2, 1], ![(3 : ℤ), 1]])
              (meridianRelator R q)) +
        solidTorusAct R q 1
          (TorusSkein.gl2NegLinear R q (Matrix.of ![![2, 1], ![(3 : ℤ), 1]])
            (twistRelator R q)) =
      ((q ^ (-6 : ℤ) : Rˣ) : R) •
        (Polynomial.Chebyshev.S R 2 -
          ((q ^ (4 : ℤ) : Rˣ) : R) • (1 - Polynomial.Chebyshev.S R 1)) := by
    rw [hm2_eq, ht1_eq]
    simp only [smul_add, smul_sub, add_smul, neg_smul, smul_smul, ← Units.val_mul, ← zpow_add]
    have e1 : (-4 : ℤ) + -14 = -18 := by norm_num
    have e2 : (-4 : ℤ) + 2 = -2 := by norm_num
    have e3 : (-4 : ℤ) + -2 = -6 := by norm_num
    have e4 : (-6 : ℤ) + 4 = -2 := by norm_num
    rw [e1, e2, e3, e4]
    abel
  rw [hcomb_eq] at hcomb
  have hzero := (mkQ_eq_zero_iff R q 3 2 hcop _).2 hcomb
  have hmul := congrArg (((q ^ (6 : ℤ) : Rˣ) : R) • ·) hzero
  simp only [map_smul, smul_smul, ← Units.val_mul, ← zpow_add, smul_zero] at hmul
  have e0 : (6 : ℤ) + -6 = 0 := by norm_num
  rw [e0, zpow_zero, Units.val_one, one_smul, map_sub, map_smul, map_sub, sub_eq_zero] at hmul
  exact hmul

/-- Explicit reduction of the curve $(1, 2)_T$ in $K_q(L(3, 2))$:
$[f(2)] = [S_1] = -q^3 [f(1)]$. -/
theorem mkQ_solidTorusAct_curve_one_two_three_two (hcop : Int.gcd (3 : ℤ) 2 = 1) :
    mkQ R q 3 2 hcop (solidTorusAct R q 1 (TorusSkein.curve R q 1 2)) =
      -((q ^ (3 : ℤ) : Rˣ) : R) •
        mkQ R q 3 2 hcop (solidTorusAct R q 1 (TorusSkein.curve R q 1 1)) := by
  have hf2 : solidTorusAct R q 1 (TorusSkein.curve R q 1 2) =
      1 - ((q ^ (-4 : ℤ) : Rˣ) : R) • Polynomial.Chebyshev.S R 2 := by
    rw [solidTorusAct_one_curve_one, chebyshev_S_neg_two R]
    simp [Units.smul_def, sub_eq_add_neg, add_comm]
  have hf1 : solidTorusAct R q 1 (TorusSkein.curve R q 1 1) =
      (-((q ^ (-3 : ℤ) : Rˣ) : R)) • Polynomial.Chebyshev.S R 1 := by
    rw [solidTorusAct_one_curve_one]
    have hs : Polynomial.Chebyshev.S R (-1 : ℤ) = 0 := by norm_num
    rw [hs, smul_zero, add_zero]
    simp [Units.smul_def]
  rw [hf2, hf1, map_sub, map_smul, mkQ_chebyshev_S_two_three_two R q hcop, map_smul,
    smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, neg_mul_neg, ← Units.val_mul,
    ← Units.val_mul, ← zpow_add, ← zpow_add]
  have e1 : (-4 : ℤ) + 4 = 0 := by norm_num
  have e2 : (3 : ℤ) + -3 = 0 := by norm_num
  rw [e1, e2, zpow_zero, Units.val_one, one_smul, one_smul]
  abel

end Symmetries

end LensSkeinModule

end KnotTheory
