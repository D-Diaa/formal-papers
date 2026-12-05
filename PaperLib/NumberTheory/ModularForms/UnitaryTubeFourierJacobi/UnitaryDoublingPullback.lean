module

public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.UnitaryDoublingCayley

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# General-Signature Tube Doubling Embeddings and Weight-Factor Pullbacks

This module constructs the Garrett doubling embeddings `tubeDoublingEmbed` and
`mixedSignatureDoublingEmbed` for general signature `(r, s) = (|s| + |t|, |s|)` unitary tube
domains, together with the holomorphic domain embedding `tubeDoublingDomainEmbed`, exact
equivariance, determinant factorizations of `hermitianMu` and `hermitianLambda`, and
Garrett–Shimura scalar weight-factor pullback identities.

All results are proved strictly from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.UnitarySimilitude.tubeGUPosFiber`,
  `PaperLib.UnitarySimilitude.tubeDoublingEmbed`,
  `PaperLib.UnitarySimilitude.tubeDoublingDomainEmbed`:
  general-signature Garrett doubling homomorphism `GU^+(S_{γ₀}) ×_ν GU^+(S_{γ₀}) →* GU^+(J)`
  and holomorphic doubling domain embedding `D(γ₀) × D(γ₀) → H_{(s ⊕ t) ⊕ s}`.
* `PaperLib.UnitarySimilitude.doublingLambdaProj`,
  `PaperLib.UnitarySimilitude.doublingLambdaConj`:
  conjugate first automorphy factor extracted from `doublingFrameBMinus`.
* `PaperLib.UnitarySimilitude.oppositeSkewTubeForm`,
  `PaperLib.UnitarySimilitude.mixedSignatureGUPosFiber`,
  `PaperLib.UnitarySimilitude.mixedSignatureDoublingEmbed`:
  mixed-signature doubling homomorphism `GU(r, s) ×_ν GU(s, r) →* GU(r + s, r + s)`.

## Main results

* `PaperLib.UnitarySimilitude.mul_doublingFrameBPlus_of_GUPos`,
  `PaperLib.UnitarySimilitude.mul_doublingFrameBMinus_of_GUPos`,
  `PaperLib.UnitarySimilitude.det_doublingLambdaConj_eq_star_det_tubeLambda`:
  exact transformation laws for doubling frames and the conjugate automorphy determinant.
* `PaperLib.UnitarySimilitude.tubeDoublingEmbed_smul`,
  `PaperLib.UnitarySimilitude.det_hermitianMu_tubeDoublingEmbed`,
  `PaperLib.UnitarySimilitude.det_hermitianLambda_tubeDoublingEmbed`,
  `PaperLib.UnitarySimilitude.hermitianWeightFactor_tubeDoublingEmbed`,
  `PaperLib.UnitarySimilitude.hermitianWeightFactor_tubeDoublingEmbed_zero_right`:
  equivariance, determinant factorizations, and Garrett–Shimura weight-factor pullback
  identities along `tubeDoublingEmbed`.
* `PaperLib.UnitarySimilitude.mixedSignatureDoublingEmbed_smul`,
  `PaperLib.UnitarySimilitude.det_hermitianMu_mixedSignatureDoublingEmbed`,
  `PaperLib.UnitarySimilitude.det_hermitianLambda_mixedSignatureDoublingEmbed`,
  `PaperLib.UnitarySimilitude.hermitianWeightFactor_mixedSignatureDoublingEmbed`:
  equivariance and weight-factor pullback identities for opposite-signature doubling
  `GU(r, s) ×_ν GU(s, r) →* GU(r + s, r + s)`.

## References

* P. B. Garrett, *Pullbacks of Eisenstein series; applications*, Automorphic Forms of Several
  Variables (Katata, 1983), Progr. Math. 46, Birkhäuser, 1984, pp. 114–137,
  ISBN 978-0-8176-3172-7.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Reg. Conf. Ser. Math. 93,
  Amer. Math. Soc., 1997, ISBN 978-0-8218-0574-9.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Math. Surveys Monogr. 82,
  Amer. Math. Soc., 2000, ISBN 978-0-8218-2671-3.
-/

public section

noncomputable section

open Matrix
open UnitarySimilitude
open scoped ComplexOrder ComplexConjugate MatrixOrder

namespace PaperLib.UnitarySimilitude

private abbrev MTube (s t : Type*) := Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ

private abbrev MDbl (s t : Type*) :=
  Matrix (((s ⊕ t) ⊕ s) ⊕ ((s ⊕ t) ⊕ s)) (((s ⊕ t) ⊕ s) ⊕ ((s ⊕ t) ⊕ s)) ℂ

private abbrev CDbl (s t : Type*) := Matrix (((s ⊕ t) ⊕ s) ⊕ ((s ⊕ t) ⊕ s)) ((s ⊕ t) ⊕ s) ℂ

private lemma mul_inv_mat {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ}
    (h : IsUnit M) : M * M⁻¹ = 1 :=
  mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp h)

private lemma inv_mul_mat {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ}
    (h : IsUnit M) : M⁻¹ * M = 1 :=
  nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp h)

private lemma det_ne_zero_of_isUnit_mat {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) : M.det ≠ 0 :=
  ((isUnit_iff_isUnit_det M).mp hM).ne_zero

private lemma isUnitarySimilitude_GUPos {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℂ} [HasFaithfulSMulForm S] (α : GUPos S) :
    IsUnitarySimilitude S (α.1.1 : Matrix m m ℂ) (similitudeReal α : ℂ) := by
  rw [isUnitarySimilitude_iff, ofReal_similitudeReal]
  exact mul_form_mul_conjTranspose α.1

private lemma guPos_mul_form_conj {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℂ} [HasFaithfulSMulForm S] (g : GUPos S) :
    (g.1.1 : Matrix m m ℂ) * S * (g.1.1 : Matrix m m ℂ)ᴴ = (similitudeReal g : ℂ) • S := by
  rw [ofReal_similitudeReal]
  exact mul_form_mul_conjTranspose g.1

private lemma det_neg_gamma_ne_zero {t : Type*} [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ) :
    (-(γ₀ : Matrix t t ℂ)).det ≠ 0 := by
  rw [det_neg]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (det_ne_zero_of_isUnit_mat (Units.isUnit γ₀))

private lemma skewTubeForm_det_ne_zero (s : Type*) {t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ) :
    (skewTubeForm s (γ₀ : Matrix t t ℂ)).det ≠ 0 := by
  rw [← coe_skewTubeFormGL s γ₀]
  exact det_ne_zero_of_isUnit_mat (Units.isUnit _)

private lemma star_det_mul_det_of_isUnitarySimilitude {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℂ} (hS : S.det ≠ 0) {A : Matrix m m ℂ} {ν : ℝ}
    (hA : IsUnitarySimilitude S A (ν : ℂ)) : A.det * star A.det = (ν : ℂ) ^ Fintype.card m := by
  have hd := congrArg Matrix.det (isUnitarySimilitude_iff.mp hA)
  rw [det_mul, det_mul, det_conjTranspose, det_smul] at hd
  exact mul_right_cancel₀ hS (by linear_combination hd)

private lemma posDef_fromBlocks_diag {n₁ n₂ : Type*}
    {A : Matrix n₁ n₁ ℂ} {B : Matrix n₂ n₂ ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  classical
  have hH : (fromBlocks A 0 0 B).IsHermitian := by
    simp only [Matrix.IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero,
      hA.isHermitian.eq, hB.isHermitian.eq]
  refine ⟨hH, fun x hx ↦ ?_⟩
  let x₁ : n₁ →₀ ℂ := x.comapDomain Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
  let x₂ : n₂ →₀ ℂ := x.comapDomain Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
  have hsplit (f : (n₁ ⊕ n₂) → ℂ → ℂ) (hf : ∀ p, f p 0 = 0) :
      x.sum f = x₁.sum (fun i a ↦ f (.inl i) a) + x₂.sum (fun j b ↦ f (.inr j) b) := by
    let S₁ : Finset n₁ := x.support.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
    let S₂ : Finset n₂ := x.support.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
    have hx_sub : x.support ⊆ S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro p hp
      rcases p with i | j
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hp, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_preimage.mpr hp, rfl⟩)
    have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro p h₁ h₂
      rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
      cases h
    rw [Finsupp.sum_of_support_subset x hx_sub _ (fun p _ ↦ hf p), Finset.sum_union hdisj,
      Finset.sum_map, Finset.sum_map]
    have h1 : x₁.sum (fun i a ↦ f (.inl i) a) = ∑ i ∈ S₁, f (.inl i) (x (.inl i)) :=
      Finsupp.sum_of_support_subset x₁ (s := S₁)
        (fun i hi ↦
          let h : x₁ i ≠ 0 := Finsupp.mem_support_iff.mp hi
          Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr h)) _ (fun i _ ↦ hf (.inl i))
    have h2 : x₂.sum (fun j b ↦ f (.inr j) b) = ∑ j ∈ S₂, f (.inr j) (x (.inr j)) :=
      Finsupp.sum_of_support_subset x₂ (s := S₂)
        (fun j hj ↦
          let h : x₂ j ≠ 0 := Finsupp.mem_support_iff.mp hj
          Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr h)) _ (fun j _ ↦ hf (.inr j))
    rw [h1, h2]
    rfl
  have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (fromBlocks A 0 0 B) i j * xj) =
      (x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj) +
        (x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * B i j * xj) := by
    rw [hsplit _ (fun p ↦ by simp [Finsupp.sum])]
    have hL : (x₁.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (fromBlocks A 0 0 B) (.inl i) j * xj) =
        x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj := by
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [hsplit _ (fun _ ↦ by simp)]
      simp
    have hR : (x₂.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (fromBlocks A 0 0 B) (.inr i) j * xj) =
        x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * B i j * xj := by
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [hsplit _ (fun _ ↦ by simp)]
      simp
    rw [hL, hR]
  rw [hquad]
  by_cases h1 : x₁ = 0
  · have h2 : x₂ ≠ 0 := by
      intro h2
      apply hx
      ext p
      rcases p with i | j
      · exact (show x (Sum.inl i) = 0 from Finsupp.ext_iff.mp h1 i) ▸ rfl
      · exact (show x (Sum.inr j) = 0 from Finsupp.ext_iff.mp h2 j) ▸ rfl
    have hx₁0 : (x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj) = 0 := by simp [h1]
    rw [hx₁0, zero_add]
    exact hB.2 h2
  · exact add_pos_of_pos_of_nonneg (hA.2 h1) (hB.posSemidef.2 x₂)

private lemma tubeCol_tau_w {s t : Type*} (Z : Matrix (s ⊕ t) s ℂ) :
    Z = tubeCol (tubeTau Z) (tubeW Z) := by
  rw [← tubePoint_def, tubePoint_tubeTau_tubeW]

/-! ### 1. General-Signature Tube Doubling and Weight-Factor Pullback Identities -/

section GeneralTubeDoubling

/-- Projection extracting the conjugate automorphy factor from `doublingFrameBMinus`. -/
def doublingLambdaProj (s : Type*) {t : Type*} [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) : Matrix (s ⊕ t) ((s ⊕ t) ⊕ s) ℂ :=
  tubeRow (fromBlocks (0 : Matrix s s ℂ) 0 0 (-((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)))
    (tubeCol (1 : Matrix s s ℂ) (0 : Matrix t s ℂ))

/-- Conjugate first automorphy factor via the transparent frame `doublingFrameBMinus`. -/
def doublingLambdaConj {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
    (Z : Matrix (s ⊕ t) s ℂ) : Matrix (s ⊕ t) (s ⊕ t) ℂ :=
  doublingLambdaProj s γ₀ * α * doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z

section
variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

/-- Equal-similitude fiber product `GU^+(S_{γ₀}) ×_ν GU^+(S_{γ₀})`. -/
def tubeGUPosFiber [Nonempty s] (γ₀ : GL t ℂ) :
    Subgroup (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) ×
      GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) where
  carrier := {p | similitudeReal p.1 = similitudeReal p.2}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change similitudeReal (a.1 * b.1) = similitudeReal (a.2 * b.2)
    rw [similitudeReal_mul, similitudeReal_mul]
    exact congrArg₂ (· * ·) ha hb
  inv_mem' {a} ha := by
    change similitudeReal a.1⁻¹ = similitudeReal a.2⁻¹
    rw [similitudeReal_inv, similitudeReal_inv]
    exact congrArg Inv.inv ha

@[simp, grind =] theorem mem_tubeGUPosFiber_iff [Nonempty s] (γ₀ : GL t ℂ)
    {p : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) ×
      GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))} :
    p ∈ tubeGUPosFiber (s := s) γ₀ ↔ similitudeReal p.1 = similitudeReal p.2 := Iff.rfl

private lemma isUnit_skewTubeFormInv (γ₀ : GL t ℂ) :
    IsUnit (skewTubeFormInv s γ₀) := by
  rw [← coe_skewTubeFormGL_inv s γ₀]
  exact Units.isUnit ((skewTubeFormGL s γ₀)⁻¹)

private lemma tubeDoubling_similitude_eq [Nonempty s] (γ₀ : GL t ℂ)
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)) (p : tubeGUPosFiber (s := s) γ₀) :
    (doublingConjugateGL (skewTubeFormGL s γ₀) p.1.2.1.1 p.1.1.1.1 : MDbl s t) *
        Matrix.J ((s ⊕ t) ⊕ s) ℂ *
        (doublingConjugateGL (skewTubeFormGL s γ₀) p.1.2.1.1 p.1.1.1.1 : MDbl s t)ᴴ =
      (similitudeReal p.1.1 : ℂ) • Matrix.J ((s ⊕ t) ⊕ s) ℂ := by
  have hS : ((skewTubeFormGL s γ₀ : GL ((s ⊕ t) ⊕ s) ℂ) : MTube s t)ᴴ =
      -((skewTubeFormGL s γ₀ : GL ((s ⊕ t) ⊕ s) ℂ) : MTube s t) := by
    rw [coe_skewTubeFormGL]
    exact skewTubeForm_conjTranspose hγ
  have hgTop : (p.1.2.1.1 : MTube s t) *
      ((skewTubeFormGL s γ₀ : GL ((s ⊕ t) ⊕ s) ℂ) : MTube s t) * (p.1.2.1.1 : MTube s t)ᴴ =
      (similitudeReal p.1.1 : ℂ) •
        ((skewTubeFormGL s γ₀ : GL ((s ⊕ t) ⊕ s) ℂ) : MTube s t) := by
    rw [coe_skewTubeFormGL, show similitudeReal p.1.1 = similitudeReal p.1.2 from p.2]
    exact guPos_mul_form_conj p.1.2
  have hgBot : (p.1.1.1.1 : MTube s t) *
      (-((skewTubeFormGL s γ₀ : GL ((s ⊕ t) ⊕ s) ℂ) : MTube s t)) *
        (p.1.1.1.1 : MTube s t)ᴴ =
      (similitudeReal p.1.1 : ℂ) •
        (-((skewTubeFormGL s γ₀ : GL ((s ⊕ t) ⊕ s) ℂ) : MTube s t)) := by
    rw [coe_skewTubeFormGL, Matrix.mul_neg, Matrix.neg_mul, guPos_mul_form_conj p.1.1, smul_neg]
  exact doublingConjugateGL_mul_J_mul_conjTranspose (skewTubeFormGL s γ₀) hS
    p.1.2.1.1 p.1.1.1.1 hgTop hgBot

/-- General-signature Garrett doubling homomorphism `GU^+(S_{γ₀}) ×_ν GU^+(S_{γ₀}) →* GU^+(J)`. -/
def tubeDoublingEmbed [Nonempty s] (γ₀ : GL t ℂ)
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)) :
    tubeGUPosFiber (s := s) γ₀ →* GUPos (Matrix.J ((s ⊕ t) ⊕ s) ℂ) where
  toFun p :=
    let gl := doublingConjugateGL (skewTubeFormGL s γ₀) p.1.2.1.1 p.1.1.1.1
    let νu : ℂˣ := Units.mk0 (similitudeReal p.1.1 : ℂ)
      (Complex.ofReal_ne_zero.mpr (similitudeReal_pos p.1.1).ne')
    have hsim : (gl : MDbl s t) * Matrix.J ((s ⊕ t) ⊕ s) ℂ * (gl : MDbl s t)ᴴ =
        (νu : ℂ) • Matrix.J ((s ⊕ t) ⊕ s) ℂ := by
      change _ = (similitudeReal p.1.1 : ℂ) • _
      exact tubeDoubling_similitude_eq γ₀ hγ p
    let gGU : GU (Matrix.J ((s ⊕ t) ⊕ s) ℂ) := ⟨gl, mem_GU_iff.mpr ⟨νu, by simp [νu], hsim⟩⟩
    ⟨gGU, by rw [mem_GUPos_iff, (similitude_eq_iff gGU νu).mpr hsim]; exact similitudeReal_pos _⟩
  map_one' := by
    ext1; ext1
    exact doublingConjugateGL_one (skewTubeFormGL s γ₀)
  map_mul' p q := by
    ext1; ext1
    exact doublingConjugateGL_mul (skewTubeFormGL s γ₀) p.1.2.1.1 p.1.1.1.1 q.1.2.1.1 q.1.1.1.1

@[simp, grind =] theorem coe_tubeDoublingEmbed [Nonempty s] (γ₀ : GL t ℂ)
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)) (p : tubeGUPosFiber (s := s) γ₀) :
    ((tubeDoublingEmbed γ₀ hγ p).1.1 : Matrix (((s ⊕ t) ⊕ s) ⊕ ((s ⊕ t) ⊕ s))
      (((s ⊕ t) ⊕ s) ⊕ ((s ⊕ t) ⊕ s)) ℂ) =
      (((doublingCayleyGL (skewTubeFormGL s γ₀))⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) *
        fromBlocks (p.1.2.1.1 : Matrix _ _ ℂ) 0 0 (p.1.1.1.1 : Matrix _ _ ℂ) *
        (doublingCayleyGL (skewTubeFormGL s γ₀) : Matrix _ _ ℂ) := by
  exact coe_doublingConjugateGL (skewTubeFormGL s γ₀) p.1.2.1.1 p.1.1.1.1

@[simp] theorem similitudeReal_tubeDoublingEmbed [Nonempty s] (γ₀ : GL t ℂ)
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)) (p : tubeGUPosFiber (s := s) γ₀) :
    similitudeReal (tubeDoublingEmbed γ₀ hγ p) = similitudeReal p.1.1 := by
  let νu : ℂˣ := Units.mk0 (similitudeReal p.1.1 : ℂ)
    (Complex.ofReal_ne_zero.mpr (similitudeReal_pos p.1.1).ne')
  have hsim : ((tubeDoublingEmbed γ₀ hγ p).1.1 : MDbl s t) * Matrix.J ((s ⊕ t) ⊕ s) ℂ *
      ((tubeDoublingEmbed γ₀ hγ p).1.1 : MDbl s t)ᴴ = (νu : ℂ) • Matrix.J ((s ⊕ t) ⊕ s) ℂ := by
    change (doublingConjugateGL (skewTubeFormGL s γ₀) p.1.2.1.1 p.1.1.1.1 : MDbl s t) * _ * _ =
      (similitudeReal p.1.1 : ℂ) • _
    exact tubeDoubling_similitude_eq γ₀ hγ p
  simpa [similitudeReal_def, νu] using
    congrArg Complex.re (congrArg Units.val ((similitude_eq_iff _ νu).mpr hsim))

/-- Injectivity of the equal-signature tube doubling homomorphism `tubeDoublingEmbed`. -/
theorem tubeDoublingEmbed_injective [Nonempty s] (γ₀ : GL t ℂ)
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)) :
    Function.Injective (tubeDoublingEmbed (s := s) γ₀ hγ) := by
  intro p q hpq
  have hmat := congrArg (fun g : GUPos (Matrix.J ((s ⊕ t) ⊕ s) ℂ) ↦ (g.1.1 : MDbl s t)) hpq
  have hpair := doublingConjugateGL_conj_cancel (skewTubeFormGL s γ₀) hmat
  exact Subtype.ext (Prod.ext (Subtype.ext <| Subtype.ext hpair.2)
    (Subtype.ext <| Subtype.ext hpair.1))

private lemma doublingCayley_conjTranspose_diag_I_mul {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) :
    (doublingCayley (skewTubeForm s (γ₀ : Matrix t t ℂ)))ᴴ *
        fromBlocks (Complex.I • skewTubeFormInv s γ₀) 0 0 (-Complex.I • skewTubeFormInv s γ₀) *
        doublingCayley (skewTubeForm s (γ₀ : Matrix t t ℂ)) =
      -Complex.I • Matrix.J ((s ⊕ t) ⊕ s) ℂ := by
  rw [doublingCayley_conjTranspose_of_skew (skewTubeForm_conjTranspose
      (conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos)),
    doublingCayley_def, Matrix.J, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, skewTubeForm_mul_inv s γ₀, skewTubeFormInv_mul s γ₀, smul_zero, smul_neg]
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp <;> ring

private lemma doublingCayley_mul_col_embed (γ₀ : GL t ℂ) {Z₁ Z₂ : Matrix (s ⊕ t) s ℂ}
    (hF : IsUnit (doublingFrame (γ₀ : Matrix t t ℂ) Z₁ Z₂)) :
    doublingCayley (skewTubeForm s (γ₀ : Matrix t t ℂ)) *
        tubeCol (-(2⁻¹ : ℂ) • (doublingFrameNeg (γ₀ : Matrix t t ℂ) Z₁ Z₂ *
          (doublingFrame (γ₀ : Matrix t t ℂ) Z₁ Z₂)⁻¹ * skewTubeForm s (γ₀ : Matrix t t ℂ)))
          (1 : MTube s t) *
        (skewTubeFormInv s γ₀ * doublingFrame (γ₀ : Matrix t t ℂ) Z₁ Z₂) =
      tubeCol (tubeRow 0 (doublingFrameBPlus Z₂))
        (tubeRow (-doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z₁) 0) := by
  set S := skewTubeForm s (γ₀ : Matrix t t ℂ)
  set F := doublingFrame (γ₀ : Matrix t t ℂ) Z₁ Z₂
  set Fneg := doublingFrameNeg (γ₀ : Matrix t t ℂ) Z₁ Z₂
  set W := -(2⁻¹ : ℂ) • (Fneg * F⁻¹ * S)
  have hSR : S * (skewTubeFormInv s γ₀ * F) = F := by
    rw [← Matrix.mul_assoc, skewTubeForm_mul_inv, Matrix.one_mul]
  have hWR : W * (skewTubeFormInv s γ₀ * F) = -(2⁻¹ : ℂ) • Fneg := by
    dsimp only [W]
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hSR, inv_mul_mat hF, Matrix.mul_one]
  rw [doublingCayley_def, fromBlocks_mul_tubeCol, Matrix.one_mul, Matrix.mul_one, tubeCol_mul,
    Matrix.add_mul, Matrix.add_mul, hWR, Matrix.smul_mul, hSR, Matrix.mul_one, Matrix.smul_mul, hSR]
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [F, Fneg, doublingFrame_def, doublingFrameNeg_def] <;> ring

private lemma two_smul_hermitianIm {m : Type*} [Fintype m] [DecidableEq m] (W : Matrix m m ℂ) :
    (2 : ℂ) • W.hermitianIm =
      (tubeCol W (1 : Matrix m m ℂ))ᴴ * (-Complex.I • Matrix.J m ℂ) * tubeCol W 1 := by
  rw [hermitianIm_def, smul_smul, show (2 : ℂ) * (2 * Complex.I)⁻¹ = -Complex.I by
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring, tubeCol_conjTranspose,
    conjTranspose_one, Matrix.J, fromBlocks_smul, smul_zero, smul_neg, tubeRow_mul_fromBlocks,
    tubeRow_mul_tubeCol]
  simp [sub_eq_add_neg, add_comm]

/-- General-signature holomorphic doubling domain embedding into `HermitianUpperHalfSpace`. -/
def tubeDoublingDomainEmbed {γ₀ : GL t ℂ} (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) : HermitianUpperHalfSpace ((s ⊕ t) ⊕ s) :=
  HermitianUpperHalfSpace.ofIsHermitianUpperHalf <| by
    set S := skewTubeForm s (γ₀ : Matrix t t ℂ)
    set F := doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val
    set W := -(2⁻¹ : ℂ) • (doublingFrameNeg (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val * F⁻¹ * S)
    set R := skewTubeFormInv s γ₀ * F
    have hF := isUnit_doublingFrame hγ_pos Z₁ Z₂
    have hR : IsUnit R := (isUnit_skewTubeFormInv (s := s) γ₀).mul hF
    let D : MDbl s t := fromBlocks (Complex.I • skewTubeFormInv s γ₀) 0 0
      (-Complex.I • skewTubeFormInv s γ₀)
    have hDC := doublingCayley_conjTranspose_diag_I_mul (s := s) hγ_pos
    have hconj : Rᴴ * ((2 : ℂ) • W.hermitianIm) * R = fromBlocks
        ((doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z₁.val)ᴴ * (-Complex.I • skewTubeFormInv s γ₀) *
          doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z₁.val) 0 0 (tubeKernel γ₀ Z₂.val) := by
      have h1 : Rᴴ * ((2 : ℂ) • W.hermitianIm) * R =
          (doublingCayley S * tubeCol W (1 : MTube s t) * R)ᴴ * D *
            (doublingCayley S * tubeCol W (1 : MTube s t) * R) := by
        rw [two_smul_hermitianIm, ← hDC]
        change Rᴴ * ((tubeCol W (1 : MTube s t))ᴴ *
            ((doublingCayley S)ᴴ * D * doublingCayley S) *
            tubeCol W (1 : MTube s t)) * R = _
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [h1, doublingCayley_mul_col_embed γ₀ hF]
      dsimp only [D]
      simp only [tubeCol_conjTranspose, tubeRow_conjTranspose, conjTranspose_zero,
        conjTranspose_neg, tubeRow_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add]
      rw [tubeRow_mul_tubeCol, Matrix.mul_assoc (tubeCol 0 (doublingFrameBPlus Z₂.val)ᴴ),
        Matrix.mul_assoc (tubeCol (-(doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z₁.val)ᴴ) 0),
        mul_tubeRow (Complex.I • skewTubeFormInv s γ₀),
        mul_tubeRow (-Complex.I • skewTubeFormInv s γ₀), Matrix.mul_zero, Matrix.mul_zero,
        Matrix.mul_neg, tubeCol_mul_tubeRow, tubeCol_mul_tubeRow]
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
        neg_zero, fromBlocks_add, add_zero, zero_add, ← Matrix.mul_assoc,
        conjTranspose_doublingFrameBPlus_mul_I_skewTubeFormInv_mul]
    have hpdR : (Rᴴ * ((2 : ℂ) • W.hermitianIm) * R).PosDef := by
      rw [hconj]; exact posDef_fromBlocks_diag
        (posDef_conjTranspose_doublingFrameBMinus_mul hγ_pos Z₁) Z₂.posDef_kernel
    obtain ⟨uR, huR⟩ := hR
    have hRu : R * ((uR⁻¹ : GL _ ℂ) : MTube s t) = 1 := by rw [← huR]; exact Units.mul_inv uR
    have h2 : ((2 : ℂ) • W.hermitianIm).PosDef := by
      rw [show (2 : ℂ) • W.hermitianIm = ((uR⁻¹ : GL _ ℂ) : MTube s t)ᴴ *
          (Rᴴ * ((2 : ℂ) • W.hermitianIm) * R) * ((uR⁻¹ : GL _ ℂ) : MTube s t) by
        calc (2 : ℂ) • W.hermitianIm
            = (1 : MTube s t)ᴴ * ((2 : ℂ) • W.hermitianIm) * 1 := by simp
          _ = (R * ((uR⁻¹ : GL _ ℂ) : MTube s t))ᴴ * ((2 : ℂ) • W.hermitianIm) *
                (R * ((uR⁻¹ : GL _ ℂ) : MTube s t)) := by rw [hRu]
          _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]]
      exact hpdR.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr (Units.isUnit uR⁻¹))
    rw [isHermitianUpperHalf_iff, show W.hermitianIm = (2⁻¹ : ℝ) • ((2 : ℂ) • W.hermitianIm) by
      change W.hermitianIm = ((2⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • W.hermitianIm)
      rw [smul_smul]; norm_num]
    exact h2.smul (by norm_num : (0 : ℝ) < 2⁻¹)

@[simp, grind =] theorem val_tubeDoublingDomainEmbed {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂).val =
      -(2⁻¹ : ℂ) • (doublingFrameNeg (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val *
        (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val)⁻¹ *
        skewTubeForm s (γ₀ : Matrix t t ℂ)) :=
  HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf _

/-- Frame transformation `A * B_+(Z) = B_+(α • Z) * μ(A, Z)`. -/
theorem mul_doublingFrameBPlus_of_GUPos [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (α.1.1 : Matrix _ _ ℂ) * doublingFrameBPlus Z.val =
      doublingFrameBPlus (tubeGUPosAct hγ_pos α Z).val * tubeMu (α.1.1 : Matrix _ _ ℂ) Z.val := by
  set A := (α.1.1 : MTube s t)
  have htop : tubeAct A Z.val * tubeMu A Z.val = A.toBlocks₁₁ * Z.val + A.toBlocks₁₂ := by
    rw [tubeAct_def, Matrix.mul_assoc, inv_mul_mat (isUnit_tubeMu_of_pos_similitude hγ_pos α Z),
      Matrix.mul_one]
  conv_lhs => arg 1; rw [← fromBlocks_toBlocks A]
  rw [doublingFrameBPlus_def, doublingFrameBPlus_def, val_tubeGUPosAct, fromBlocks_mul_tubeCol,
    tubeCol_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, ← tubeMu_def, htop]

private lemma doublingLambdaProj_mul_doublingFrameBMinus (γ₀ : GL t ℂ) (W : Matrix (s ⊕ t) s ℂ) :
    doublingLambdaProj s γ₀ * doublingFrameBMinus (γ₀ : Matrix t t ℂ) W = 1 := by
  rw [doublingLambdaProj, doublingFrameBMinus_def, tubeRow_mul_tubeCol, fromBlocks_multiply,
    tubeCol_mul_tubeRow]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg, Units.inv_mul, Matrix.mul_one, fromBlocks_add]
  rw [← fromBlocks_one]; simp

private lemma conjTranspose_mul_skewTubeFormInv_mul_of_GUPos [Nonempty s] {γ₀ : GL t ℂ}
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) :
    (α.1.1 : MTube s t)ᴴ * skewTubeFormInv s γ₀ * (α.1.1 : MTube s t) =
      (similitudeReal α : ℂ) • skewTubeFormInv s γ₀ := by
  set A := (α.1.1 : MTube s t); set S := skewTubeForm s (γ₀ : Matrix t t ℂ)
  have hS : IsUnit S := by
    dsimp only [S]; rw [← coe_skewTubeFormGL s γ₀]; exact Units.isUnit (skewTubeFormGL s γ₀)
  have hAH : IsUnit Aᴴ := ⟨⟨Aᴴ, ((α.1.1⁻¹ : GL _ ℂ) : MTube s t)ᴴ,
    by rw [← conjTranspose_mul]; simp [A], by rw [← conjTranspose_mul]; simp [A]⟩, rfl⟩
  refine (hS.mul hAH).mul_right_cancel ?_
  calc (Aᴴ * skewTubeFormInv s γ₀ * A) * (S * Aᴴ)
      = Aᴴ * (skewTubeFormInv s γ₀ * (A * S * Aᴴ)) := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * (skewTubeFormInv s γ₀ * ((similitudeReal α : ℂ) • S)) := by
          rw [guPos_mul_form_conj α]
    _ = (similitudeReal α : ℂ) • Aᴴ := by
          dsimp only [S]
          rw [Matrix.mul_smul, skewTubeFormInv_mul, Matrix.mul_smul, Matrix.mul_one]
    _ = ((similitudeReal α : ℂ) • skewTubeFormInv s γ₀) * (S * Aᴴ) := by
          dsimp only [S]
          rw [Matrix.smul_mul, ← Matrix.mul_assoc, skewTubeFormInv_mul, Matrix.one_mul]

/-- Frame transformation `A * B_-(γ₀, Z) = B_-(γ₀, α • Z) * doublingLambdaConj γ₀ A Z`. -/
theorem mul_doublingFrameBMinus_of_GUPos [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (α.1.1 : Matrix _ _ ℂ) * doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z.val =
      doublingFrameBMinus (γ₀ : Matrix t t ℂ) (tubeGUPosAct hγ_pos α Z).val *
        doublingLambdaConj γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val := by
  set A := (α.1.1 : MTube s t); set Z' := tubeGUPosAct hγ_pos α Z
  set B₁ := doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z.val
  set B₁' := doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z'.val
  set B₂ := doublingFrameBPlus Z.val; set B₂' := doublingFrameBPlus Z'.val
  set F' := doublingFrame (γ₀ : Matrix t t ℂ) Z'.val Z'.val
  set X := F'⁻¹ * (A * B₁); set L₁ := X.submatrix Sum.inl id; set L₂ := X.submatrix Sum.inr id
  have hX : A * B₁ = B₁' * L₁ + B₂' * L₂ := by
    calc A * B₁
        = F' * (F'⁻¹ * (A * B₁)) := by
            rw [← Matrix.mul_assoc, mul_inv_mat (isUnit_doublingFrame hγ_pos Z' Z'), Matrix.one_mul]
      _ = F' * tubeCol L₁ L₂ := by rw [tubeCol_submatrix]
      _ = B₁' * L₁ + B₂' * L₂ := by
            dsimp only [F', B₁', B₂']
            rw [doublingFrame_def, tubeRow_mul_tubeCol]
  have hB2' : B₂'ᴴ * skewTubeFormInv s γ₀ * (A * B₁) = 0 := by
    have hB2eq : B₂' = A * B₂ * (tubeMu A Z.val)⁻¹ := by
      dsimp only [A, B₂, B₂', Z']
      rw [mul_doublingFrameBPlus_of_GUPos hγ_pos α Z, Matrix.mul_assoc,
        mul_inv_mat (isUnit_tubeMu_of_pos_similitude hγ_pos α Z), Matrix.mul_one]
    calc B₂'ᴴ * skewTubeFormInv s γ₀ * (A * B₁)
        = (tubeMu A Z.val)⁻¹ᴴ * (B₂ᴴ * (Aᴴ * skewTubeFormInv s γ₀ * A) * B₁) := by
            rw [hB2eq, conjTranspose_mul, conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = (tubeMu A Z.val)⁻¹ᴴ * ((similitudeReal α : ℂ) •
            (B₂ᴴ * skewTubeFormInv s γ₀ * B₁)) := by
            rw [conjTranspose_mul_skewTubeFormInv_mul_of_GUPos α]
            simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by
            dsimp only [B₁, B₂]
            rw [conjTranspose_doublingFrameBPlus_mul_skewTubeFormInv_mul_doublingFrameBMinus,
              smul_zero, Matrix.mul_zero]
  have h0 : B₂'ᴴ * skewTubeFormInv s γ₀ * B₂' * L₂ = 0 := by
    have hstep : B₂'ᴴ * skewTubeFormInv s γ₀ * (B₁' * L₁ + B₂' * L₂) =
        (B₂'ᴴ * skewTubeFormInv s γ₀ * B₁') * L₁ +
          (B₂'ᴴ * skewTubeFormInv s γ₀ * B₂') * L₂ := by
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    rw [← hX] at hstep
    rw [hB2'] at hstep
    have hzero : B₂'ᴴ * skewTubeFormInv s γ₀ * B₁' = 0 := by
      dsimp only [B₁', B₂']
      exact conjTranspose_doublingFrameBPlus_mul_skewTubeFormInv_mul_doublingFrameBMinus γ₀ Z'.val
    rw [hzero, Matrix.zero_mul, zero_add] at hstep
    exact hstep.symm
  have hK_L2 : tubeKernel γ₀ Z'.val * L₂ = 0 := by
    calc tubeKernel γ₀ Z'.val * L₂
        = (B₂'ᴴ * (Complex.I • skewTubeFormInv s γ₀) * B₂') * L₂ := by
            dsimp only [B₂']
            rw [conjTranspose_doublingFrameBPlus_mul_I_skewTubeFormInv_mul γ₀ Z'.val]
      _ = Complex.I • (B₂'ᴴ * skewTubeFormInv s γ₀ * B₂' * L₂) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by rw [h0, smul_zero]
  have hL2 : L₂ = 0 := by
    rw [← Matrix.one_mul L₂, ← inv_mul_mat Z'.posDef_kernel.isUnit, Matrix.mul_assoc, hK_L2,
      Matrix.mul_zero]
  have hX1 : A * B₁ = B₁' * L₁ := by rw [hX, hL2, Matrix.mul_zero, add_zero]
  have hL1 : L₁ = doublingLambdaConj γ₀ A Z.val := by
    rw [← Matrix.one_mul L₁, ← doublingLambdaProj_mul_doublingFrameBMinus γ₀ Z'.val,
      Matrix.mul_assoc, ← hX1, doublingLambdaConj, Matrix.mul_assoc]
  rw [hX1, hL1]

private lemma det_doublingFrame_self (γ₀ : GL t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    (doublingFrame (γ₀ : Matrix t t ℂ) Z Z).det =
      (-(γ₀ : Matrix t t ℂ)).det * (-Complex.I • tubeKernel γ₀ Z).det := by
  have hF : doublingFrame (γ₀ : Matrix t t ℂ) Z Z =
      fromBlocks (fromBlocks (tubeTau Z)ᴴ (tubeW Z)ᴴ 0 (-γ₀)) Z
        (tubeRow (1 : Matrix s s ℂ) (0 : Matrix s t ℂ)) (1 : Matrix s s ℂ) := by
    rw [doublingFrame_def, doublingFrameBMinus_def, doublingFrameBPlus_def]
    ext i j; rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp
  have hd1 := congrArg Matrix.det (show fromBlocks (1 : Matrix (s ⊕ t) (s ⊕ t) ℂ) (-Z) 0
      (1 : Matrix s s ℂ) * doublingFrame (γ₀ : Matrix t t ℂ) Z Z =
      fromBlocks (fromBlocks ((tubeTau Z)ᴴ - tubeTau Z) (tubeW Z)ᴴ
        (-tubeW Z) (-(γ₀ : Matrix t t ℂ))) 0 (tubeRow (1 : Matrix s s ℂ) (0 : Matrix s t ℂ)) 1 by
    rw [hF, fromBlocks_multiply]; simp only [Matrix.zero_mul, zero_add, Matrix.mul_one,
      Matrix.one_mul, Matrix.neg_mul, ← sub_eq_add_neg, sub_self]
    congr 1; conv_lhs => arg 2; rw [tubeCol_tau_w Z]
    rw [tubeCol_mul_tubeRow, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add]; simp [← sub_eq_add_neg])
  have hd2 := congrArg Matrix.det (show fromBlocks (1 : Matrix s s ℂ)
      ((tubeW Z)ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) 0 1 *
      fromBlocks ((tubeTau Z)ᴴ - tubeTau Z) (tubeW Z)ᴴ (-tubeW Z) (-(γ₀ : Matrix t t ℂ)) =
      fromBlocks (-Complex.I • tubeKernel γ₀ Z) 0 (-tubeW Z) (-(γ₀ : Matrix t t ℂ)) by
    rw [fromBlocks_multiply]; simp only [Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.mul_assoc, Units.inv_mul, sub_self, zero_sub, ← sub_eq_add_neg]
    rw [tubeKernel_def, smul_smul, show (-Complex.I * Complex.I) = 1 by norm_num, one_smul,
      Matrix.mul_assoc])
  simp only [det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, det_fromBlocks_zero₁₂,
    mul_one] at hd1 hd2
  rw [hd1, hd2, mul_comm]

/-- Determinant formula `det (doublingLambdaConj γ₀ A Z) = star (det (tubeLambda γ₀ A Z))`. -/
theorem det_doublingLambdaConj_eq_star_det_tubeLambda [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (α : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (doublingLambdaConj γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val).det =
      star (tubeLambda γ₀ (α.1.1 : Matrix _ _ ℂ) Z.val).det := by
  set A := (α.1.1 : MTube s t); set Z' := tubeGUPosAct hγ_pos α Z; set ν := similitudeReal α
  have hν_ne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (similitudeReal_pos α).ne'
  have hd := congrArg Matrix.det (show A * doublingFrame (γ₀ : Matrix t t ℂ) Z.val Z.val =
      doublingFrame (γ₀ : Matrix t t ℂ) Z'.val Z'.val *
        fromBlocks (doublingLambdaConj γ₀ A Z.val) 0 0 (tubeMu A Z.val) by
    rw [doublingFrame_def, doublingFrame_def, mul_tubeRow, tubeRow_mul_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, zero_add]
    exact congrArg₂ tubeRow (mul_doublingFrameBMinus_of_GUPos hγ_pos α Z)
      (mul_doublingFrameBPlus_of_GUPos hγ_pos α Z))
  rw [det_mul, det_mul, det_fromBlocks_zero₁₂, det_doublingFrame_self γ₀ Z.val,
    det_doublingFrame_self γ₀ Z'.val, det_smul, det_smul] at hd
  have hd' : A.det * (tubeKernel γ₀ Z.val).det =
      (tubeKernel γ₀ Z'.val).det * (doublingLambdaConj γ₀ A Z.val).det * (tubeMu A Z.val).det :=
    mul_left_cancel₀ (det_neg_gamma_ne_zero γ₀) (mul_left_cancel₀
      (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) (by linear_combination hd))
  have hkern := congrArg Matrix.det (tubeMu_conjTranspose_mul_tubeKernel_mul hγ_pos
    Z.isIn_domain (similitudeReal_pos α) (isUnitarySimilitude_GUPos α))
  rw [det_mul, det_mul, det_conjTranspose, det_smul, ← val_tubeGUPosAct hγ_pos α Z] at hkern
  have hrel : A.det * star (tubeMu A Z.val).det =
      (ν : ℂ) ^ Fintype.card s * (doublingLambdaConj γ₀ A Z.val).det :=
    mul_right_cancel₀ (det_ne_zero_of_isUnit_mat Z'.posDef_kernel.isUnit)
      (mul_right_cancel₀ (det_ne_zero_of_isUnit_mat (isUnit_tubeMu_of_pos_similitude hγ_pos α Z))
        (by linear_combination (ν : ℂ) ^ Fintype.card s * hd' + A.det * hkern))
  have hstar_lam :=
    congrArg star (det_mul_det_tubeLambda_eq_det_tubeMu_of_pos_similitude hγ_pos α Z)
  rw [star_mul, star_mul, star_pow, show star (ν : ℂ) = (ν : ℂ) by
    rw [Complex.star_def, Complex.conj_ofReal]] at hstar_lam
  have hnormA := star_det_mul_det_of_isUnitarySimilitude (skewTubeForm_det_ne_zero s γ₀)
    (isUnitarySimilitude_GUPos α)
  rw [show Fintype.card ((s ⊕ t) ⊕ s) = Fintype.card s + (Fintype.card s + Fintype.card t) by
    simp only [Fintype.card_sum]; omega, pow_add] at hnormA
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (Fintype.card s) hν_ne)
    (pow_ne_zero (Fintype.card s + Fintype.card t) hν_ne)) (by
      linear_combination star (tubeLambda γ₀ A Z.val).det * hnormA - A.det * hstar_lam -
        (ν : ℂ) ^ (Fintype.card s + Fintype.card t) * hrel)

private lemma tubeDoubling_col_eq [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (p : tubeGUPosFiber (s := s) γ₀) (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    let Z₁' := tubeGUPosAct hγ_pos p.1.1 Z₁; let Z₂' := tubeGUPosAct hγ_pos p.1.2 Z₂
    let R := skewTubeFormInv s γ₀ * doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val
    let R' := skewTubeFormInv s γ₀ * doublingFrame (γ₀ : Matrix t t ℂ) Z₁'.val Z₂'.val
    let M := R' * fromBlocks (doublingLambdaConj γ₀ (p.1.1.1.1 : MTube s t) Z₁.val) 0 0
      (tubeMu (p.1.2.1.1 : MTube s t) Z₂.val) * R⁻¹
    ((tubeDoublingEmbed γ₀ hγ p).1.1 : MDbl s t) *
        tubeCol (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂).val 1 =
      tubeCol (tubeDoublingDomainEmbed hγ_pos Z₁' Z₂').val 1 * M := by
  intro hγ Z₁' Z₂' R R' M; set C₀ := doublingCayleyGL (skewTubeFormGL s γ₀)
  let P : MDbl s t := fromBlocks (p.1.2.1.1 : MTube s t) 0 0 (p.1.1.1.1 : MTube s t)
  have hF := isUnit_doublingFrame hγ_pos Z₁ Z₂; have hF' := isUnit_doublingFrame hγ_pos Z₁' Z₂'
  have hR : IsUnit R := (isUnit_skewTubeFormInv (s := s) γ₀).mul hF
  let gM : MDbl s t := (tubeDoublingEmbed γ₀ hγ p).1.1
  let colW : CDbl s t := tubeCol (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂).val (1 : MTube s t)
  let colW' : CDbl s t := tubeCol (tubeDoublingDomainEmbed hγ_pos Z₁' Z₂').val (1 : MTube s t)
  have hC : (C₀ : MDbl s t) = doublingCayley (skewTubeForm s (γ₀ : Matrix t t ℂ)) := by
    rw [coe_doublingCayleyGL, coe_skewTubeFormGL]
  have hCg : (C₀ : MDbl s t) * gM = P * (C₀ : MDbl s t) := by
    dsimp only [gM, P]; rw [coe_tubeDoublingEmbed, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Units.mul_inv C₀, Matrix.one_mul]
  have hlong : (C₀ : MDbl s t) * (gM * colW) * R = (C₀ : MDbl s t) * (colW' * M) * R := calc
    (C₀ : MDbl s t) * (gM * colW) * R = P * ((C₀ : MDbl s t) * colW * R) := by
          rw [← Matrix.mul_assoc (C₀ : MDbl s t) gM, hCg, Matrix.mul_assoc P, Matrix.mul_assoc P]
      _ = P * tubeCol (tubeRow 0 (doublingFrameBPlus Z₂.val))
            (tubeRow (-doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z₁.val) 0) := by
            rw [hC]; dsimp only [colW, R]
            rw [val_tubeDoublingDomainEmbed, doublingCayley_mul_col_embed γ₀ hF]
      _ = tubeCol (tubeRow 0 (doublingFrameBPlus Z₂'.val))
              (tubeRow (-doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z₁'.val) 0) *
            fromBlocks (doublingLambdaConj γ₀ (p.1.1.1.1 : MTube s t) Z₁.val) 0 0
              (tubeMu (p.1.2.1.1 : MTube s t) Z₂.val) := by
            dsimp only [P, Z₁', Z₂']
            simp only [fromBlocks_mul_tubeCol, Matrix.zero_mul, Matrix.mul_zero, add_zero,
              zero_add, mul_tubeRow, Matrix.mul_neg, tubeCol_mul, tubeRow_mul_fromBlocks,
              mul_doublingFrameBPlus_of_GUPos hγ_pos p.1.2 Z₂,
              mul_doublingFrameBMinus_of_GUPos hγ_pos p.1.1 Z₁, Matrix.neg_mul]
      _ = (C₀ : MDbl s t) * (colW' * M) * R := by
            simp only [M, Matrix.mul_assoc, inv_mul_mat hR, Matrix.mul_one]
            rw [← Matrix.mul_assoc (C₀ : MDbl s t) colW',
              ← Matrix.mul_assoc ((C₀ : MDbl s t) * colW') R', hC]
            dsimp only [colW', R']
            rw [val_tubeDoublingDomainEmbed, doublingCayley_mul_col_embed γ₀ hF']
  have h1 : gM * colW * R = colW' * M * R := by
    simpa only [← Matrix.mul_assoc, Units.inv_mul C₀, Matrix.one_mul] using
      congrArg (fun x : CDbl s t ↦ (((C₀⁻¹ : GL _ ℂ) : MDbl s t) * x)) hlong
  simpa only [Matrix.mul_assoc, mul_inv_mat hR, Matrix.mul_one] using
    congrArg (fun x : CDbl s t ↦ x * R⁻¹) h1

/-- Exact `hermitianMu` splitting along `tubeDoublingEmbed` and `tubeDoublingDomainEmbed`. -/
theorem hermitianMu_tubeDoublingEmbed [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (p : tubeGUPosFiber (s := s) γ₀) (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    let Z₁' := tubeGUPosAct hγ_pos p.1.1 Z₁; let Z₂' := tubeGUPosAct hγ_pos p.1.2 Z₂
    let R := skewTubeFormInv s γ₀ * doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val
    let R' := skewTubeFormInv s γ₀ * doublingFrame (γ₀ : Matrix t t ℂ) Z₁'.val Z₂'.val
    hermitianMu (tubeDoublingEmbed γ₀ hγ p).1.1 (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂).val =
      R' * fromBlocks (doublingLambdaConj γ₀ (p.1.1.1.1 : Matrix _ _ ℂ) Z₁.val) 0 0
        (tubeMu (p.1.2.1.1 : Matrix _ _ ℂ) Z₂.val) * R⁻¹ := by
  intro hγ Z₁' Z₂' R R'
  have hcol := tubeDoubling_col_eq hγ_pos p Z₁ Z₂; dsimp only at hcol
  conv_lhs at hcol => arg 1; rw [← fromBlocks_toBlocks ((tubeDoublingEmbed γ₀ hγ p).1.1 : MDbl s t)]
  rw [fromBlocks_mul_tubeCol, Matrix.mul_one, Matrix.mul_one, tubeCol_mul, Matrix.one_mul,
    tubeCol_inj] at hcol
  rw [hermitianMu_def]; exact hcol.2

/-- Exact `tubeDoublingEmbed` equivariance on `tubeDoublingDomainEmbed`. -/
theorem tubeDoublingEmbed_smul [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (p : tubeGUPosFiber (s := s) γ₀) (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    tubeDoublingEmbed γ₀ hγ p • tubeDoublingDomainEmbed hγ_pos Z₁ Z₂ =
      tubeDoublingDomainEmbed hγ_pos
        (tubeGUPosAct hγ_pos p.1.1 Z₁) (tubeGUPosAct hγ_pos p.1.2 Z₂) := by
  intro hγ; set g := tubeDoublingEmbed γ₀ hγ p; set W := tubeDoublingDomainEmbed hγ_pos Z₁ Z₂
  have hcol := tubeDoubling_col_eq hγ_pos p Z₁ Z₂; dsimp only at hcol
  conv_lhs at hcol => arg 1; rw [← fromBlocks_toBlocks (g.1.1 : MDbl s t)]
  rw [fromBlocks_mul_tubeCol, Matrix.mul_one, Matrix.mul_one, tubeCol_mul, Matrix.one_mul,
    tubeCol_inj, ← hermitianMu_def] at hcol
  have hμ := isUnit_hermitianMu_of_pos_similitude (similitudeReal_pos g)
    (by rw [ofReal_similitudeReal]; exact conjTranspose_mul_J_mul_of_mem_GU g.1)
    W.isHermitianUpperHalf
  ext1; rw [val_smul_GUPos, splitUnitaryAct_def, ← hermitianMu_def]; dsimp only [W]
  rw [hcol.1, ← hcol.2, Matrix.mul_assoc, mul_inv_mat hμ, Matrix.mul_one]

/-- Determinant splitting of `hermitianMu` under `tubeDoublingEmbed`. -/
theorem det_hermitianMu_tubeDoublingEmbed [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (p : tubeGUPosFiber (s := s) γ₀) (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    let Z₁' := tubeGUPosAct hγ_pos p.1.1 Z₁; let Z₂' := tubeGUPosAct hγ_pos p.1.2 Z₂
    (hermitianMu (tubeDoublingEmbed γ₀ hγ p).1.1 (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂).val).det =
      (doublingFrame (γ₀ : Matrix t t ℂ) Z₁'.val Z₂'.val).det *
        (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val).det⁻¹ *
        star (tubeLambda γ₀ (p.1.1.1.1 : Matrix _ _ ℂ) Z₁.val).det *
        (tubeMu (p.1.2.1.1 : Matrix _ _ ℂ) Z₂.val).det := by
  intro hγ Z₁' Z₂'
  dsimp only [Z₁', Z₂']
  have hd := congrArg Matrix.det (hermitianMu_tubeDoublingEmbed hγ_pos p Z₁ Z₂)
  simp only [det_mul, det_fromBlocks_zero₁₂, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv,
    det_doublingLambdaConj_eq_star_det_tubeLambda hγ_pos p.1.1 Z₁] at hd
  have hcancel : (skewTubeFormInv s γ₀).det * (skewTubeFormInv s γ₀).det⁻¹ = 1 :=
    mul_inv_cancel₀ (det_ne_zero_of_isUnit_mat (isUnit_skewTubeFormInv (s := s) γ₀))
  rw [hd]
  linear_combination ((doublingFrame (γ₀ : Matrix t t ℂ) (tubeGUPosAct hγ_pos p.1.1 Z₁).val
    (tubeGUPosAct hγ_pos p.1.2 Z₂).val).det *
      (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val).det⁻¹ *
      star (tubeLambda γ₀ (p.1.1.1.1 : Matrix _ _ ℂ) Z₁.val).det *
      (tubeMu (p.1.2.1.1 : Matrix _ _ ℂ) Z₂.val).det) * hcancel

/-- Determinant splitting of `hermitianLambda` under `tubeDoublingEmbed`. -/
theorem det_hermitianLambda_tubeDoublingEmbed [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (p : tubeGUPosFiber (s := s) γ₀) (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    let Z₁' := tubeGUPosAct hγ_pos p.1.1 Z₁; let Z₂' := tubeGUPosAct hγ_pos p.1.2 Z₂
    (hermitianLambda (tubeDoublingEmbed γ₀ hγ p).1.1
        (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂).val).det =
      (doublingFrame (γ₀ : Matrix t t ℂ) Z₁'.val Z₂'.val).det *
        (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val).det⁻¹ *
        star (tubeMu (p.1.1.1.1 : Matrix _ _ ℂ) Z₁.val).det *
        (tubeLambda γ₀ (p.1.2.1.1 : Matrix _ _ ℂ) Z₂.val).det := by
  intro hγ Z₁' Z₂'
  set g := tubeDoublingEmbed γ₀ hγ p
  set W := tubeDoublingDomainEmbed hγ_pos Z₁ Z₂
  set A₁ := (p.1.1.1.1 : MTube s t)
  set A₂ := (p.1.2.1.1 : MTube s t)
  set ν := similitudeReal p.1.1
  have hν_ne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (similitudeReal_pos p.1.1).ne'
  have hA₂_ne : A₂.det ≠ 0 := det_ne_zero_of_isUnit_mat (Units.isUnit p.1.2.1.1)
  have hg_det : (g.1.1 : MDbl s t).det = A₂.det * A₁.det := by
    let C₀ := doublingCayleyGL (skewTubeFormGL s γ₀)
    have hC_inv : (((C₀⁻¹ : GL _ ℂ) : MDbl s t)).det * (C₀ : MDbl s t).det = 1 := by
      rw [← det_mul, Units.inv_mul, det_one]
    rw [show (g.1.1 : MDbl s t) = (((C₀⁻¹ : GL _ ℂ) : MDbl s t)) *
        fromBlocks A₂ 0 0 A₁ * (C₀ : MDbl s t) from coe_tubeDoublingEmbed γ₀ hγ p,
      det_mul, det_mul, det_fromBlocks_zero₁₂]
    linear_combination (A₂.det * A₁.det) * hC_inv
  have hrel := det_mul_det_hermitianLambda_eq_pow_mul_det_hermitianMu g W
  rw [hg_det, similitudeReal_tubeDoublingEmbed, det_hermitianMu_tubeDoublingEmbed] at hrel
  have hnorm₁ := star_det_mul_det_of_isUnitarySimilitude (skewTubeForm_det_ne_zero s γ₀)
    (isUnitarySimilitude_GUPos p.1.1)
  have hstar₁ :=
    congrArg star (det_mul_det_tubeLambda_eq_det_tubeMu_of_pos_similitude hγ_pos p.1.1 Z₁)
  rw [star_mul, star_mul, star_pow, show star (ν : ℂ) = (ν : ℂ) by
    rw [Complex.star_def, Complex.conj_ofReal]] at hstar₁
  have h₂ := det_mul_det_tubeLambda_eq_det_tubeMu_of_pos_similitude hγ_pos p.1.2 Z₂
  rw [← show similitudeReal p.1.1 = similitudeReal p.1.2 from p.2] at h₂
  set c := (doublingFrame (γ₀ : Matrix t t ℂ) Z₁'.val Z₂'.val).det *
    (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val).det⁻¹
  have hnz : A₂.det * (ν : ℂ) ^ Fintype.card ((s ⊕ t) ⊕ s) ≠ 0 :=
    mul_ne_zero hA₂_ne (pow_ne_zero _ hν_ne)
  refine mul_left_cancel₀ hnz ?_
  linear_combination star A₁.det * hrel -
    A₂.det * (hermitianLambda g.1.1 W.val).det * hnorm₁ +
    (ν : ℂ) ^ Fintype.card ((s ⊕ t) ⊕ s) * c * (tubeMu A₂ Z₂.val).det * hstar₁ -
    (ν : ℂ) ^ Fintype.card ((s ⊕ t) ⊕ s) * c * star (tubeMu A₁ Z₁.val).det * h₂

/-- Garrett-Shimura scalar weight-factor pullback identity along `tubeDoublingEmbed` and
`tubeDoublingDomainEmbed`. -/
theorem hermitianWeightFactor_tubeDoublingEmbed [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (k₁ k₂ : ℤ)
    (p : tubeGUPosFiber (s := s) γ₀) (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    let Z₁' := tubeGUPosAct hγ_pos p.1.1 Z₁; let Z₂' := tubeGUPosAct hγ_pos p.1.2 Z₂
    (hermitianWeightFactor ((s ⊕ t) ⊕ s) k₁ k₂ (tubeDoublingEmbed γ₀ hγ p)
        (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂) : ℂ) =
      ((doublingFrame (γ₀ : Matrix t t ℂ) Z₁'.val Z₂'.val).det *
          (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val).det⁻¹) ^ (k₁ - k₂) *
        star (tubeWeightFactor hγ_pos (-k₂) (-k₁) p.1.1 Z₁ : ℂ) *
        (tubeWeightFactor hγ_pos k₁ k₂ p.1.2 Z₂ : ℂ) := by
  intro hγ Z₁' Z₂'
  dsimp only [Z₁', Z₂']
  have hc : (doublingFrame (γ₀ : Matrix t t ℂ) (tubeGUPosAct hγ_pos p.1.1 Z₁).val
      (tubeGUPosAct hγ_pos p.1.2 Z₂).val).det *
      (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val).det⁻¹ ≠ 0 :=
    mul_ne_zero
      (det_ne_zero_of_isUnit_mat (isUnit_doublingFrame hγ_pos (tubeGUPosAct hγ_pos p.1.1 Z₁)
        (tubeGUPosAct hγ_pos p.1.2 Z₂)))
      (inv_ne_zero (det_ne_zero_of_isUnit_mat (isUnit_doublingFrame hγ_pos Z₁ Z₂)))
  simp only [val_hermitianWeightFactor_apply, val_tubeWeightFactor_apply,
    det_hermitianMu_tubeDoublingEmbed, det_hermitianLambda_tubeDoublingEmbed,
    sub_eq_add_neg k₁ k₂, zpow_add₀ hc, mul_zpow, star_mul, star_zpow₀, neg_neg]
  ring

/-- Scalar-weight (`k₂ = 0`) pullback identity along `tubeDoublingEmbed` and
`tubeDoublingDomainEmbed`. -/
theorem hermitianWeightFactor_tubeDoublingEmbed_zero_right [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (k : ℤ)
    (p : tubeGUPosFiber (s := s) γ₀) (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    let Z₁' := tubeGUPosAct hγ_pos p.1.1 Z₁; let Z₂' := tubeGUPosAct hγ_pos p.1.2 Z₂
    (hermitianWeightFactor ((s ⊕ t) ⊕ s) k 0 (tubeDoublingEmbed γ₀ hγ p)
        (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂) : ℂ) =
      ((doublingFrame (γ₀ : Matrix t t ℂ) Z₁'.val Z₂'.val).det *
          (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val).det⁻¹) ^ k *
        star ((tubeLambda γ₀ (p.1.1.1.1 : Matrix _ _ ℂ) Z₁.val).det ^ k) *
        (tubeMu (p.1.2.1.1 : Matrix _ _ ℂ) Z₂.val).det ^ k := by
  intro hγ Z₁' Z₂'
  dsimp only [Z₁', Z₂']
  rw [hermitianWeightFactor_tubeDoublingEmbed, val_tubeWeightFactor_apply,
    val_tubeWeightFactor_apply]
  simp [star_zpow₀]

end

end GeneralTubeDoubling

/-! ### 2. Opposite-Signature Tube Doubling `GU(r, s) ×_ν GU(s, r) →* GU(r + s, r + s)` -/

section MixedSignatureTubeDoubling

/-- Opposite-signature skew-Hermitian tube form `-S_{γ₀}` of signature `(s, r)`. -/
abbrev oppositeSkewTubeForm (s : Type*) {t R : Type*} [DecidableEq s] [CommRing R]
    [StarRing R] (γ₀ : Matrix t t R) : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R :=
  -skewTubeForm s γ₀

theorem oppositeSkewTubeForm_def (s : Type*) {t R : Type*} [DecidableEq s] [CommRing R]
    [StarRing R] (γ₀ : Matrix t t R) :
    oppositeSkewTubeForm s γ₀ = -skewTubeForm s γ₀ := by rfl

/-- Skew-Hermitian property of the opposite-signature tube form `-S_{γ₀}`. -/
theorem oppositeSkewTubeForm_conjTranspose {s t R : Type*} [DecidableEq s] [CommRing R]
    [StarRing R] {γ₀ : Matrix t t R} (hγ : γ₀ᴴ = -γ₀) :
    (oppositeSkewTubeForm s γ₀)ᴴ = -oppositeSkewTubeForm s γ₀ := by
  rw [oppositeSkewTubeForm_def, conjTranspose_neg, skewTubeForm_conjTranspose hγ]

section
variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

/-- Equal-similitude opposite-signature fiber product `GU^+(S_{γ₀}) ×_ν GU^+(-S_{γ₀})`. -/
def mixedSignatureGUPosFiber [Nonempty s] (γ₀ : GL t ℂ) :
    Subgroup (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) ×
      GUPos (oppositeSkewTubeForm s (γ₀ : Matrix t t ℂ))) where
  carrier := {p | similitudeReal p.1 = similitudeReal p.2}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change similitudeReal (a.1 * b.1) = similitudeReal (a.2 * b.2)
    rw [similitudeReal_mul, similitudeReal_mul]
    exact congrArg₂ (· * ·) ha hb
  inv_mem' {a} ha := by
    change similitudeReal a.1⁻¹ = similitudeReal a.2⁻¹
    rw [similitudeReal_inv, similitudeReal_inv]
    exact congrArg Inv.inv ha

@[simp, grind =] theorem mem_mixedSignatureGUPosFiber_iff [Nonempty s] (γ₀ : GL t ℂ)
    {p : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) ×
      GUPos (oppositeSkewTubeForm s (γ₀ : Matrix t t ℂ))} :
    p ∈ mixedSignatureGUPosFiber (s := s) γ₀ ↔ similitudeReal p.1 = similitudeReal p.2 :=
  Iff.rfl

private def guPosCastOfEq {m : Type*} [Fintype m] [DecidableEq m] {S₁ S₂ : Matrix m m ℂ}
    [HasFaithfulSMulForm S₁] [HasFaithfulSMulForm S₂] (h : S₁ = S₂) : GUPos S₁ →* GUPos S₂ where
  toFun g :=
    let ν : ℂˣ := similitude S₁ g.1
    let G : Matrix m m ℂ := (g.1.1 : Matrix m m ℂ)
    have h₁ : G * S₁ * Gᴴ = (ν : ℂ) • S₁ := mul_form_mul_conjTranspose g.1
    have h₂ : G * S₂ * Gᴴ = (ν : ℂ) • S₂ := by rwa [h] at h₁
    let g₂ : GU S₂ := ⟨g.1.1, mem_GU_iff.mpr ⟨ν, star_similitude g.1, h₂⟩⟩
    ⟨g₂, by
      rw [mem_GUPos_iff, (similitude_eq_iff g₂ ν).mpr h₂]
      exact mem_GUPos_iff.mp g.2⟩
  map_one' := by ext1; ext1; rfl
  map_mul' _ _ := by ext1; ext1; rfl

private lemma similitudeReal_guPosCastOfEq {m : Type*} [Fintype m] [DecidableEq m]
    {S₁ S₂ : Matrix m m ℂ} [HasFaithfulSMulForm S₁] [HasFaithfulSMulForm S₂] (h : S₁ = S₂)
    (g : GUPos S₁) : similitudeReal (guPosCastOfEq h g) = similitudeReal g := by
  let ν : ℂˣ := similitude S₁ g.1
  let G : Matrix m m ℂ := (g.1.1 : Matrix m m ℂ)
  have h₁ : G * S₁ * Gᴴ = (ν : ℂ) • S₁ := mul_form_mul_conjTranspose g.1
  have h₂ : G * S₂ * Gᴴ = (ν : ℂ) • S₂ := by rwa [h] at h₁
  rw [similitudeReal_def, similitudeReal_def,
    (similitude_eq_iff (guPosCastOfEq h g).1 ν).mpr h₂]

private lemma instHasFaithfulSMulForm_coe_skewTubeFormGL [Nonempty s] (γ₀ : GL t ℂ) :
    HasFaithfulSMulForm ((skewTubeFormGL s γ₀ : GL ((s ⊕ t) ⊕ s) ℂ) : MTube s t) := by
  rw [coe_skewTubeFormGL]
  infer_instance

private lemma instHasFaithfulSMulForm_neg_coe_skewTubeFormGL [Nonempty s] (γ₀ : GL t ℂ) :
    HasFaithfulSMulForm (-((skewTubeFormGL s γ₀ : GL ((s ⊕ t) ⊕ s) ℂ) : MTube s t)) := by
  rw [coe_skewTubeFormGL]
  infer_instance

private def mixedSignatureToOppositeFormFiber [Nonempty s] (γ₀ : GL t ℂ) :
    let _ := instHasFaithfulSMulForm_coe_skewTubeFormGL (s := s) γ₀
    let _ := instHasFaithfulSMulForm_neg_coe_skewTubeFormGL (s := s) γ₀
    mixedSignatureGUPosFiber (s := s) γ₀ →*
      oppositeFormGUPosFiber (skewTubeFormGL s γ₀ : MTube s t) :=
  let _ := instHasFaithfulSMulForm_coe_skewTubeFormGL (s := s) γ₀
  let _ := instHasFaithfulSMulForm_neg_coe_skewTubeFormGL (s := s) γ₀
  { toFun := fun p ↦
      let hS : skewTubeForm s (γ₀ : Matrix t t ℂ) = (skewTubeFormGL s γ₀ : MTube s t) :=
        (coe_skewTubeFormGL s γ₀).symm
      let hNeg : oppositeSkewTubeForm s (γ₀ : Matrix t t ℂ) =
          -((skewTubeFormGL s γ₀ : MTube s t)) := by
        rw [oppositeSkewTubeForm_def, hS]
      ⟨(guPosCastOfEq hS p.1.1, guPosCastOfEq hNeg p.1.2), by
        rw [mem_oppositeFormGUPosFiber_iff, similitudeReal_guPosCastOfEq,
          similitudeReal_guPosCastOfEq]
        exact p.2⟩
    map_one' := by ext1; rfl
    map_mul' _ _ := by ext1; rfl }

/-- Opposite-signature tube doubling homomorphism
`GU^+(S_{γ₀}) ×_ν GU^+(-S_{γ₀}) →* GU^+(J)` (`GU(r, s) ×_ν GU(s, r) →* GU(r + s, r + s)`),
where `p.1` preserves `S_{γ₀}` (acting on `Z₂`) and `p.2` preserves `-S_{γ₀}` (acting on `Z₁`
via `(guPosNegFormEquiv _).symm`). -/
def mixedSignatureDoublingEmbed [Nonempty s] (γ₀ : GL t ℂ)
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)) :
    mixedSignatureGUPosFiber (s := s) γ₀ →* GUPos (Matrix.J ((s ⊕ t) ⊕ s) ℂ) :=
  let _ := instHasFaithfulSMulForm_coe_skewTubeFormGL (s := s) γ₀
  let _ := instHasFaithfulSMulForm_neg_coe_skewTubeFormGL (s := s) γ₀
  (doublingEmbedOfOppositeForm (skewTubeFormGL s γ₀)
      (by rw [coe_skewTubeFormGL]; exact skewTubeForm_conjTranspose hγ)).comp
    (mixedSignatureToOppositeFormFiber γ₀)

@[simp, grind =] theorem coe_mixedSignatureDoublingEmbed [Nonempty s] (γ₀ : GL t ℂ)
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ))
    (p : mixedSignatureGUPosFiber (s := s) γ₀) :
    ((mixedSignatureDoublingEmbed γ₀ hγ p).1.1 : Matrix (((s ⊕ t) ⊕ s) ⊕ ((s ⊕ t) ⊕ s))
      (((s ⊕ t) ⊕ s) ⊕ ((s ⊕ t) ⊕ s)) ℂ) =
      (((doublingCayleyGL (skewTubeFormGL s γ₀))⁻¹ : GL _ ℂ) :
          Matrix (((s ⊕ t) ⊕ s) ⊕ ((s ⊕ t) ⊕ s)) (((s ⊕ t) ⊕ s) ⊕ ((s ⊕ t) ⊕ s)) ℂ) *
        fromBlocks (p.1.1.1.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) 0 0
          (p.1.2.1.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) *
        (doublingCayleyGL (skewTubeFormGL s γ₀) :
          Matrix (((s ⊕ t) ⊕ s) ⊕ ((s ⊕ t) ⊕ s)) (((s ⊕ t) ⊕ s) ⊕ ((s ⊕ t) ⊕ s)) ℂ) := by
  let _ := instHasFaithfulSMulForm_coe_skewTubeFormGL (s := s) γ₀
  let _ := instHasFaithfulSMulForm_neg_coe_skewTubeFormGL (s := s) γ₀
  simp only [mixedSignatureDoublingEmbed, MonoidHom.comp_apply, coe_doublingEmbedOfOppositeForm]
  rfl

@[simp] theorem similitudeReal_mixedSignatureDoublingEmbed [Nonempty s] (γ₀ : GL t ℂ)
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ))
    (p : mixedSignatureGUPosFiber (s := s) γ₀) :
    similitudeReal (mixedSignatureDoublingEmbed γ₀ hγ p) = similitudeReal p.1.1 := by
  let _ := instHasFaithfulSMulForm_coe_skewTubeFormGL (s := s) γ₀
  let _ := instHasFaithfulSMulForm_neg_coe_skewTubeFormGL (s := s) γ₀
  change similitudeReal
      (doublingEmbedOfOppositeForm (skewTubeFormGL s γ₀) _
        (mixedSignatureToOppositeFormFiber γ₀ p)) = _
  rw [similitudeReal_doublingEmbedOfOppositeForm]
  exact similitudeReal_guPosCastOfEq (coe_skewTubeFormGL s γ₀).symm p.1.1

/-- Injectivity of the opposite-signature tube doubling homomorphism
`mixedSignatureDoublingEmbed`. -/
theorem mixedSignatureDoublingEmbed_injective [Nonempty s] (γ₀ : GL t ℂ)
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)) :
    Function.Injective (mixedSignatureDoublingEmbed (s := s) γ₀ hγ) := by
  let _ := instHasFaithfulSMulForm_coe_skewTubeFormGL (s := s) γ₀
  let _ := instHasFaithfulSMulForm_neg_coe_skewTubeFormGL (s := s) γ₀
  refine (doublingEmbedOfOppositeForm_injective (skewTubeFormGL s γ₀)
    (by rw [coe_skewTubeFormGL]; exact skewTubeForm_conjTranspose hγ)).comp ?_
  intro p q hpq
  have h1 := congrArg (fun x : oppositeFormGUPosFiber (skewTubeFormGL s γ₀ : MTube s t) ↦
    x.1.1.1.1) hpq
  have h2 := congrArg (fun x : oppositeFormGUPosFiber (skewTubeFormGL s γ₀ : MTube s t) ↦
    x.1.2.1.1) hpq
  exact Subtype.ext (Prod.ext (Subtype.ext <| Subtype.ext h1) (Subtype.ext <| Subtype.ext h2))

private def mixedSignatureToTubeFiber [Nonempty s] (γ₀ : GL t ℂ)
    (p : mixedSignatureGUPosFiber (s := s) γ₀) : tubeGUPosFiber (s := s) γ₀ :=
  ⟨((guPosNegFormEquiv (skewTubeForm s (γ₀ : Matrix t t ℂ))).symm p.1.2, p.1.1), by
    change similitudeReal ((guPosNegFormEquiv (skewTubeForm s (γ₀ : Matrix t t ℂ))).symm p.1.2) =
      similitudeReal p.1.1
    rw [similitudeReal_guPosNegFormEquiv_symm]
    exact p.2.symm⟩

private lemma mixedSignatureDoublingEmbed_eq_tubeDoublingEmbed [Nonempty s] {γ₀ : GL t ℂ}
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ))
    (p : mixedSignatureGUPosFiber (s := s) γ₀) :
    mixedSignatureDoublingEmbed γ₀ hγ p =
      tubeDoublingEmbed γ₀ hγ (mixedSignatureToTubeFiber γ₀ p) := by
  ext1; ext1; apply Units.ext
  rw [coe_mixedSignatureDoublingEmbed, coe_tubeDoublingEmbed]
  simp [mixedSignatureToTubeFiber]

/-- Exact equivariance of `mixedSignatureDoublingEmbed` on `tubeDoublingDomainEmbed`. -/
theorem mixedSignatureDoublingEmbed_smul [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (p : mixedSignatureGUPosFiber (s := s) γ₀) (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    mixedSignatureDoublingEmbed γ₀ hγ p • tubeDoublingDomainEmbed hγ_pos Z₁ Z₂ =
      tubeDoublingDomainEmbed hγ_pos
        (tubeGUPosAct hγ_pos ((guPosNegFormEquiv (skewTubeForm s (γ₀ : Matrix t t ℂ))).symm p.1.2)
          Z₁)
        (tubeGUPosAct hγ_pos p.1.1 Z₂) := by
  intro hγ
  rw [mixedSignatureDoublingEmbed_eq_tubeDoublingEmbed hγ p]
  exact tubeDoublingEmbed_smul hγ_pos (mixedSignatureToTubeFiber γ₀ p) Z₁ Z₂

/-- Determinant splitting of `hermitianMu` under `mixedSignatureDoublingEmbed`. -/
theorem det_hermitianMu_mixedSignatureDoublingEmbed [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (p : mixedSignatureGUPosFiber (s := s) γ₀) (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    let Z₁' := tubeGUPosAct hγ_pos
      ((guPosNegFormEquiv (skewTubeForm s (γ₀ : Matrix t t ℂ))).symm p.1.2) Z₁
    let Z₂' := tubeGUPosAct hγ_pos p.1.1 Z₂
    (hermitianMu (mixedSignatureDoublingEmbed γ₀ hγ p).1.1
        (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂).val).det =
      (doublingFrame (γ₀ : Matrix t t ℂ) Z₁'.val Z₂'.val).det *
        (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val).det⁻¹ *
        star (tubeLambda γ₀ (p.1.2.1.1 : Matrix _ _ ℂ) Z₁.val).det *
        (tubeMu (p.1.1.1.1 : Matrix _ _ ℂ) Z₂.val).det := by
  intro hγ Z₁' Z₂'
  rw [mixedSignatureDoublingEmbed_eq_tubeDoublingEmbed hγ p]
  have hdet := det_hermitianMu_tubeDoublingEmbed hγ_pos (mixedSignatureToTubeFiber γ₀ p) Z₁ Z₂
  dsimp only [mixedSignatureToTubeFiber] at hdet
  rwa [coe_guPosNegFormEquiv_symm] at hdet

/-- Determinant splitting of `hermitianLambda` under `mixedSignatureDoublingEmbed`. -/
theorem det_hermitianLambda_mixedSignatureDoublingEmbed [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (p : mixedSignatureGUPosFiber (s := s) γ₀) (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    let Z₁' := tubeGUPosAct hγ_pos
      ((guPosNegFormEquiv (skewTubeForm s (γ₀ : Matrix t t ℂ))).symm p.1.2) Z₁
    let Z₂' := tubeGUPosAct hγ_pos p.1.1 Z₂
    (hermitianLambda (mixedSignatureDoublingEmbed γ₀ hγ p).1.1
        (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂).val).det =
      (doublingFrame (γ₀ : Matrix t t ℂ) Z₁'.val Z₂'.val).det *
        (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val).det⁻¹ *
        star (tubeMu (p.1.2.1.1 : Matrix _ _ ℂ) Z₁.val).det *
        (tubeLambda γ₀ (p.1.1.1.1 : Matrix _ _ ℂ) Z₂.val).det := by
  intro hγ Z₁' Z₂'
  rw [mixedSignatureDoublingEmbed_eq_tubeDoublingEmbed hγ p]
  have hdet := det_hermitianLambda_tubeDoublingEmbed hγ_pos (mixedSignatureToTubeFiber γ₀ p) Z₁ Z₂
  dsimp only [mixedSignatureToTubeFiber] at hdet
  rwa [coe_guPosNegFormEquiv_symm] at hdet

/-- Garrett-Shimura scalar weight-factor pullback identity along `mixedSignatureDoublingEmbed`
and `tubeDoublingDomainEmbed`. -/
theorem hermitianWeightFactor_mixedSignatureDoublingEmbed [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (k₁ k₂ : ℤ)
    (p : mixedSignatureGUPosFiber (s := s) γ₀) (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    let Z₁' := tubeGUPosAct hγ_pos
      ((guPosNegFormEquiv (skewTubeForm s (γ₀ : Matrix t t ℂ))).symm p.1.2) Z₁
    let Z₂' := tubeGUPosAct hγ_pos p.1.1 Z₂
    (hermitianWeightFactor ((s ⊕ t) ⊕ s) k₁ k₂ (mixedSignatureDoublingEmbed γ₀ hγ p)
        (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂) : ℂ) =
      ((doublingFrame (γ₀ : Matrix t t ℂ) Z₁'.val Z₂'.val).det *
          (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val).det⁻¹) ^ (k₁ - k₂) *
        star (tubeWeightFactor hγ_pos (-k₂) (-k₁)
          ((guPosNegFormEquiv (skewTubeForm s (γ₀ : Matrix t t ℂ))).symm p.1.2) Z₁ : ℂ) *
        (tubeWeightFactor hγ_pos k₁ k₂ p.1.1 Z₂ : ℂ) := by
  intro hγ Z₁' Z₂'
  rw [mixedSignatureDoublingEmbed_eq_tubeDoublingEmbed hγ p]
  exact hermitianWeightFactor_tubeDoublingEmbed hγ_pos k₁ k₂
    (mixedSignatureToTubeFiber γ₀ p) Z₁ Z₂

end

end MixedSignatureTubeDoubling

/-! ### 3. Concrete Signature Examples (`GU(2, 1)`, `GU(1, 2)`, `GU(3, 3)`) -/

section ConcreteExamples

private def witnessGamma₀ : GL (Fin 1) ℂ where
  val := Complex.I • 1
  inv := (-Complex.I) • 1
  val_inv := by simp [smul_smul]
  inv_val := by simp [smul_smul]

private lemma witnessGamma₀_pos :
    (-Complex.I • (witnessGamma₀ : Matrix (Fin 1) (Fin 1) ℂ)).PosDef := by
  simpa [witnessGamma₀, smul_smul] using (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef)

private def mkGUPosTwo {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix m m ℂ}
    [HasFaithfulSMulForm S] (gl : GL m ℂ)
    (h : (gl : Matrix m m ℂ) * S * (gl : Matrix m m ℂ)ᴴ = (2 : ℂ) • S) :
    { g : GUPos S // similitudeReal g = 2 } :=
  let νu : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  let gGU : GU S := ⟨gl, mem_GU_iff.mpr ⟨νu, by simp [νu], h⟩⟩
  ⟨⟨gGU, by rw [mem_GUPos_iff, (similitude_eq_iff gGU νu).mpr h]; simp [νu]⟩, by
    simpa [similitudeReal_def, νu] using
      congrArg Complex.re (congrArg Units.val ((similitude_eq_iff gGU νu).mpr h))⟩

private def witnessAlphaPair :
    { g : GUPos (skewTubeForm (Fin 1) (witnessGamma₀ : Matrix (Fin 1) (Fin 1) ℂ)) //
      similitudeReal g = 2 } :=
  let D : MTube (Fin 1) (Fin 1) :=
    fromBlocks (fromBlocks ((2 : ℂ) • 1) 0 0 ((Real.sqrt 2 : ℂ) • 1)) 0 0 1
  let Dinv : MTube (Fin 1) (Fin 1) :=
    fromBlocks (fromBlocks ((2⁻¹ : ℂ) • 1) 0 0 ((Real.sqrt 2 : ℂ)⁻¹ • 1)) 0 0 1
  let h2 : (2 : ℂ) * 2⁻¹ = 1 := by norm_num
  let h2' : (2⁻¹ : ℂ) * 2 = 1 := by norm_num
  let hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  let hsqrt' : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  let gl : GL ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ℂ :=
    { val := D
      inv := Dinv
      val_inv := by
        dsimp only [D, Dinv]
        rw [fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
          fromBlocks_multiply, Matrix.mul_smul, smul_smul, h2', hsqrt', one_smul, smul_zero,
          fromBlocks_one]
      inv_val := by
        dsimp only [D, Dinv]
        rw [fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
          fromBlocks_multiply, Matrix.mul_smul, smul_smul, h2, hsqrt, one_smul, smul_zero,
          fromBlocks_one] }
  mkGUPosTwo gl <| by
    have hs : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [skewTubeForm_def, tubeTopIncl_conjTranspose, tubeTopIncl_def]
    simp only [gl, D, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
      conjTranspose_smul, show star (2 : ℂ) = 2 by norm_num, hs, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
      fromBlocks_smul, smul_zero, Matrix.mul_smul, Matrix.smul_mul, tubeCol_smul, tubeRow_smul,
      smul_neg, tubeRow_mul_fromBlocks, smul_smul, hsq]
    simp

-- Concrete `GU(2, 1) ×_ν GU(2, 1) → GU(3, 3)` check with similitude `ν = 2`.
example (k₁ k₂ : ℤ) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul witnessGamma₀_pos
    let Z₀ := UnitaryTubeSpace.origin (Fin 1) witnessGamma₀
    let p : tubeGUPosFiber (s := Fin 1) witnessGamma₀ :=
      ⟨(witnessAlphaPair.1, witnessAlphaPair.1), rfl⟩
    let Z₁' := tubeGUPosAct witnessGamma₀_pos p.1.1 Z₀
    let Z₂' := tubeGUPosAct witnessGamma₀_pos p.1.2 Z₀
    similitudeReal (tubeDoublingEmbed witnessGamma₀ hγ p) = 2 ∧
      tubeDoublingEmbed witnessGamma₀ hγ p • tubeDoublingDomainEmbed witnessGamma₀_pos Z₀ Z₀ =
        tubeDoublingDomainEmbed witnessGamma₀_pos Z₁' Z₂' ∧
      (hermitianWeightFactor ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) k₁ k₂
          (tubeDoublingEmbed witnessGamma₀ hγ p)
          (tubeDoublingDomainEmbed witnessGamma₀_pos Z₀ Z₀) : ℂ) =
        ((doublingFrame (witnessGamma₀ : Matrix (Fin 1) (Fin 1) ℂ) Z₁'.val Z₂'.val).det *
            (doublingFrame (witnessGamma₀ : Matrix (Fin 1) (Fin 1) ℂ) Z₀.val Z₀.val).det⁻¹) ^
            (k₁ - k₂) *
          star (tubeWeightFactor witnessGamma₀_pos (-k₂) (-k₁) p.1.1 Z₀ : ℂ) *
          (tubeWeightFactor witnessGamma₀_pos k₁ k₂ p.1.2 Z₀ : ℂ) := by
  intro hγ Z₀ p Z₁' Z₂'
  exact ⟨by simpa [p] using witnessAlphaPair.2, tubeDoublingEmbed_smul witnessGamma₀_pos p Z₀ Z₀,
    hermitianWeightFactor_tubeDoublingEmbed witnessGamma₀_pos k₁ k₂ p Z₀ Z₀⟩

-- Concrete `GU(2, 1) ×_ν GU(1, 2) → GU(3, 3)` check with similitude `ν = 2`.
example (k₁ k₂ : ℤ) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul witnessGamma₀_pos
    let Z₀ := UnitaryTubeSpace.origin (Fin 1) witnessGamma₀
    let αNeg := guPosNegFormEquiv (skewTubeForm (Fin 1) (witnessGamma₀ : Matrix (Fin 1) (Fin 1) ℂ))
      witnessAlphaPair.1
    let p : mixedSignatureGUPosFiber (s := Fin 1) witnessGamma₀ :=
      ⟨(witnessAlphaPair.1, αNeg), by simp [αNeg]⟩
    let Z₁' := tubeGUPosAct witnessGamma₀_pos
      ((guPosNegFormEquiv (skewTubeForm (Fin 1) (witnessGamma₀ : Matrix (Fin 1) (Fin 1) ℂ))).symm
        p.1.2) Z₀
    let Z₂' := tubeGUPosAct witnessGamma₀_pos p.1.1 Z₀
    similitudeReal (mixedSignatureDoublingEmbed witnessGamma₀ hγ p) = 2 ∧
      mixedSignatureDoublingEmbed witnessGamma₀ hγ p •
          tubeDoublingDomainEmbed witnessGamma₀_pos Z₀ Z₀ =
        tubeDoublingDomainEmbed witnessGamma₀_pos Z₁' Z₂' ∧
      (hermitianWeightFactor ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) k₁ k₂
          (mixedSignatureDoublingEmbed witnessGamma₀ hγ p)
          (tubeDoublingDomainEmbed witnessGamma₀_pos Z₀ Z₀) : ℂ) =
        ((doublingFrame (witnessGamma₀ : Matrix (Fin 1) (Fin 1) ℂ) Z₁'.val Z₂'.val).det *
            (doublingFrame (witnessGamma₀ : Matrix (Fin 1) (Fin 1) ℂ) Z₀.val Z₀.val).det⁻¹) ^
            (k₁ - k₂) *
          star (tubeWeightFactor witnessGamma₀_pos (-k₂) (-k₁)
            ((guPosNegFormEquiv (skewTubeForm (Fin 1)
              (witnessGamma₀ : Matrix (Fin 1) (Fin 1) ℂ))).symm p.1.2) Z₀ : ℂ) *
          (tubeWeightFactor witnessGamma₀_pos k₁ k₂ p.1.1 Z₀ : ℂ) := by
  intro hγ Z₀ αNeg p Z₁' Z₂'
  refine ⟨by simpa [p] using witnessAlphaPair.2,
    mixedSignatureDoublingEmbed_smul witnessGamma₀_pos p Z₀ Z₀,
    hermitianWeightFactor_mixedSignatureDoublingEmbed witnessGamma₀_pos k₁ k₂ p Z₀ Z₀⟩

end ConcreteExamples

end PaperLib.UnitarySimilitude
