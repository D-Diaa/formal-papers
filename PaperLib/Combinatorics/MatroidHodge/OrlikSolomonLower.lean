/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial
public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension
public import Mathlib.Analysis.Complex.Norm
public import TauCeti.AlgebraicTopology.Cohomology.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.Geometry.Sphere.Circle

/-!
# NBC-Torus Cup-Product Lower Bound for Orlik–Solomon Betti Numbers

This module proves the lower bound `w_k^+(M(L)) ≤ b_k(L°)` for the rational singular cohomology
of the complex hyperplane arrangement complement `L°` of a loopless realized matroid `M(L)`.

For a linear ordering on the finite ground set `E` and each `k`-element no-broken-circuit set
`I ∈ NBC_k(M(L))`, we form the degree-`k` cup product `ω_I = ω_{i_1} ⌣ ⋯ ⌣ ω_{i_k}` of the
pulled-back circle generators along the coordinate projections, and construct a nested-scale
embedding `τ_I : (S¹)^k → L°`. Pulling back `ω_J` along `τ_I` is nonzero for `J = I` and forces a
strict coordinate-weight increase `wt(I) < wt(J)` whenever `J ≠ I` has nonzero pullback, yielding
linear independence of `{ω_I : I ∈ NBC_k(M(L))}` in `H^k(L°; ℚ)`.
-/

open CategoryTheory Limits MonoidalCategory Set

universe u

namespace Submodule

/-! ### 1. Rational Cup Products and Iterated Degree-1 Products -/

private abbrev QField : Type u := ULift.{u} ℚ

private abbrev QMod : ModuleCat.{u} QField.{u} := 𝟙_ (ModuleCat.{u} QField.{u})

private abbrev arrCompl {E : Type u} (L : Submodule ℂ (E → ℂ)) : Type u :=
  {x : L // ∀ e : E, x.1 e ≠ 0}

private noncomputable abbrev cohom (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} QField.{u} :=
  X.singularCohomology QMod.{u} QField.{u} QMod.{u} n

private noncomputable abbrev pull {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    cohom Y n ⟶ cohom X n :=
  TopCat.singularCohomologyMap (R := QMod.{u}) (k := QField.{u}) (M := QMod.{u}) f n

private lemma pull_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : cohom Z n) :
    pull (f ≫ g) n x = pull f n (pull g n x) := by
  dsimp only [pull]
  rw [TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

private noncomputable abbrev cup (X : TopCat.{u}) {p q n : ℕ} (h : p + q = n) :
    cohom X p →ₗ[QField.{u}] cohom X q →ₗ[QField.{u}] cohom X n :=
  X.singularCup QField.{u} (λ_ QMod.{u}).inv (λ_ QMod.{u}).hom p q n h

private lemma cup_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) {p q n : ℕ} (h : p + q = n)
    (a : cohom Y p) (b : cohom Y q) :
    cup X h (pull f p a) (pull f q b) = pull f n (cup Y h a b) :=
  TopCat.singularCup_naturality f QField.{u} (λ_ QMod.{u}).inv (λ_ QMod.{u}).hom p q n h a b

private lemma cup_assoc (X : TopCat.{u}) {p q r m m' n : ℕ}
    (h₁₂ : p + q = m) (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (a : cohom X p) (b : cohom X q) (c : cohom X r) :
    cup X h (cup X h₁₂ a b) c = cup X h' a (cup X h₂₃ b c) :=
  X.singularCup_assoc QField.{u}
    (u₁₂ := (λ_ QMod.{u}).inv) (u := (λ_ QMod.{u}).inv)
    (u₂₃ := (λ_ QMod.{u}).inv) (u' := (λ_ QMod.{u}).inv)
    (by monoidal_coherence)
    (μ₁₂ := (λ_ QMod.{u}).hom) (μ := (λ_ QMod.{u}).hom)
    (μ₂₃ := (λ_ QMod.{u}).hom) (μ' := (λ_ QMod.{u}).hom)
    (by monoidal_coherence)
    h₁₂ h h₂₃ h' a b c

private lemma cup_comm_one (X : TopCat.{u}) (a b : cohom X 1) :
    cup X (rfl : 1 + 1 = 2) b a = -cup X (rfl : 1 + 1 = 2) a b := by
  have h := X.singularCup_gradedComm_tensorUnit QField.{u} (μ := (λ_ QMod.{u}).hom)
    (by rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.id_comp])
    (rfl : 1 + 1 = 2) a b
  simpa using h

private lemma cup_self_one (X : TopCat.{u}) (a : cohom X 1) :
    cup X (rfl : 1 + 1 = 2) a a = 0 := by
  have h := cup_comm_one X a a
  have h2 : (2 : QField.{u}) • cup X (rfl : 1 + 1 = 2) a a = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [h]
    exact add_neg_cancel _
  have hne : (2 : QField.{u}) ≠ 0 := by
    intro h0
    have := congrArg ULift.down h0
    norm_num at this
  exact (inv_smul_smul₀ hne (cup X (rfl : 1 + 1 = 2) a a)).symm.trans (by rw [h2, smul_zero])

private lemma cup_swap_one (X : TopCat.{u}) {m : ℕ} (a b : cohom X 1) (c : cohom X m) :
    cup X (add_comm 1 (m + 1)) a (cup X (add_comm 1 m) b c) =
      -cup X (add_comm 1 (m + 1)) b (cup X (add_comm 1 m) a c) := by
  rw [← cup_assoc X (rfl : 1 + 1 = 2) (by omega : 2 + m = m + 1 + 1)
    (add_comm 1 m) (add_comm 1 (m + 1)) a b c,
    cup_comm_one X b a, map_neg, LinearMap.neg_apply,
    cup_assoc X (rfl : 1 + 1 = 2) (by omega : 2 + m = m + 1 + 1)
    (add_comm 1 m) (add_comm 1 (m + 1)) b a c]

private lemma cup_self_left_one (X : TopCat.{u}) {m : ℕ} (a : cohom X 1) (c : cohom X m) :
    cup X (add_comm 1 (m + 1)) a (cup X (add_comm 1 m) a c) = 0 := by
  rw [← cup_assoc X (rfl : 1 + 1 = 2) (by omega : 2 + m = m + 1 + 1)
    (add_comm 1 m) (add_comm 1 (m + 1)) a a c,
    cup_self_one X a, map_zero, LinearMap.zero_apply]

private noncomputable def cupProd (X : TopCat.{u}) :
    ∀ {k : ℕ}, (Fin k → cohom X 1) → cohom X k
  | 0, _ => (X.singularCochainComplex QMod.{u} QField.{u} QMod.{u}).homologyπ 0
      (X.constSingularCocycle QField.{u} (𝟙 QMod.{u}))
  | k + 1, α => cup X (add_comm 1 k) (α 0) (cupProd X (fun r ↦ α r.succ))

private lemma cupProd_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ∀ {k : ℕ} (α : Fin k → cohom Y 1),
      pull f k (cupProd Y α) = cupProd X (fun r ↦ pull f 1 (α r))
  | 0, _ => TopCat.singularCohomologyMap_homologyπ_constSingularCocycle f QField.{u} (𝟙 QMod.{u})
  | k + 1, α => by
    change pull f (k + 1) (cup Y (add_comm 1 k) (α 0) (cupProd Y (fun r ↦ α r.succ))) =
      cup X (add_comm 1 k) (pull f 1 (α 0)) (cupProd X (fun r ↦ pull f 1 (α r.succ)))
    rw [← cup_naturality f (add_comm 1 k), cupProd_naturality f (fun r ↦ α r.succ)]

private lemma cupProd_eq_zero_of_exists_zero (X : TopCat.{u}) :
    ∀ {k : ℕ} {α : Fin k → cohom X 1} (r : Fin k), α r = 0 → cupProd X α = 0
  | 0, _, r, _ => Fin.elim0 r
  | k + 1, α, r, hr => by
    refine Fin.cases ?_ ?_ r hr
    · intro h0
      change cup X (add_comm 1 k) (α 0) (cupProd X (fun s ↦ α s.succ)) = 0
      rw [h0, map_zero, LinearMap.zero_apply]
    · intro r' hr'
      change cup X (add_comm 1 k) (α 0) (cupProd X (fun s ↦ α s.succ)) = 0
      rw [cupProd_eq_zero_of_exists_zero X r' hr', map_zero]

private lemma cupProd_pull_front (X : TopCat.{u}) :
    ∀ {k : ℕ} (a : cohom X 1) (α : Fin k → cohom X 1) (j : Fin k),
      α j = a → cup X (add_comm 1 k) a (cupProd X α) = 0
  | 0, _, _, j, _ => Fin.elim0 j
  | k + 1, a, α, j, hj => by
    refine Fin.cases ?_ ?_ j hj
    · intro h0
      change cup X (add_comm 1 (k + 1)) a (cup X (add_comm 1 k) (α 0) _) = 0
      rw [h0]
      exact cup_self_left_one X a _
    · intro j' hj'
      change cup X (add_comm 1 (k + 1)) a (cup X (add_comm 1 k) (α 0) _) = 0
      rw [cup_swap_one X a (α 0) _, cupProd_pull_front X a (fun r ↦ α r.succ) j' hj',
        map_zero, neg_zero]

private lemma cupProd_eq_zero_of_not_injective (X : TopCat.{u}) :
    ∀ {k : ℕ} {α : Fin k → cohom X 1} {i j : Fin k},
      i ≠ j → α i = α j → cupProd X α = 0
  | 0, _, i, _, _, _ => Fin.elim0 i
  | k + 1, α, i, j, hij, hα => by
    refine Fin.cases (motive := fun i ↦ i ≠ j → α i = α j → cupProd X α = 0) ?_ ?_ i hij hα
    · refine Fin.cases (motive := fun j ↦ 0 ≠ j → α 0 = α j → cupProd X α = 0) ?_ ?_ j
      · intro h0 _; exact (h0 rfl).elim
      · intro j' _ h0j'
        exact cupProd_pull_front X (α 0) (fun r ↦ α r.succ) j' h0j'.symm
    · intro i'
      refine Fin.cases
        (motive := fun j ↦ i'.succ ≠ j → α i'.succ = α j → cupProd X α = 0) ?_ ?_ j
      · intro _ hi'0
        exact cupProd_pull_front X (α 0) (fun r ↦ α r.succ) i' hi'0
      · intro j' hij' hi'j'
        have hne : i' ≠ j' := fun h ↦ hij' (congrArg Fin.succ h)
        change cup X (add_comm 1 k) (α 0) (cupProd X (fun r ↦ α r.succ)) = 0
        rw [cupProd_eq_zero_of_not_injective X hne hi'j', map_zero]

/-! ### 2. Torus Spaces, Circle Generator, and Top-Class Nonvanishing -/

private noncomputable def torus : ℕ → TopCat.{u}
  | 0 => TopCat.of PUnit.{u + 1}
  | k + 1 => TopCat.sphere.{u} 1 ⊗ torus k

private noncomputable def torusProj : ∀ {k : ℕ}, Fin k → (torus.{u} k ⟶ TopCat.sphere.{u} 1)
  | 0, r => Fin.elim0 r
  | k + 1, r =>
    Fin.cases (CartesianMonoidalCategory.fst (TopCat.sphere.{u} 1) (torus.{u} k))
      (fun s ↦ CartesianMonoidalCategory.snd (TopCat.sphere.{u} 1) (torus.{u} k) ≫ torusProj s) r

private noncomputable def torusCoord {k : ℕ} (r : Fin k) (z : torus.{u} k) : ℂ :=
  ((TauCeti.sphereOneHomeomorphCircle (torusProj r z)).down : ℂ)

private lemma norm_torusCoord {k : ℕ} (r : Fin k) (z : torus.{u} k) :
    ‖torusCoord r z‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (TauCeti.sphereOneHomeomorphCircle (torusProj r z)).down.2

private lemma torusCoord_ne_zero {k : ℕ} (r : Fin k) (z : torus.{u} k) :
    torusCoord r z ≠ 0 := by
  intro h
  have := norm_torusCoord r z
  rw [h, norm_zero] at this
  exact zero_ne_one this

private lemma continuous_torusCoord {k : ℕ} (r : Fin k) :
    Continuous (torusCoord.{u} r) :=
  continuous_subtype_val.comp
    (continuous_uliftDown.comp
      (TauCeti.sphereOneHomeomorphCircle.continuous.comp (torusProj r).hom.continuous))

private noncomputable def circleGen : cohom (TopCat.sphere.{u} 1) 1 :=
  TauCeti.singularCohomologyTopCatSphereGenerator QField.{u} 0

private noncomputable def unitCircleMap :
    TopCat.of (ULift.{u} {w : ℂ // w ≠ 0}) ⟶ TopCat.sphere.{u} 1 :=
  TopCat.ofHom
    { toFun := fun z ↦ TauCeti.sphereOneHomeomorphCircle.symm
        ⟨⟨‖z.down.1‖⁻¹ • z.down.1, by
          change ‖z.down.1‖⁻¹ • z.down.1 ∈ Metric.sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.down.2)]⟩⟩
      continuous_toFun := by
        have hval : Continuous fun z : ULift.{u} {w : ℂ // w ≠ 0} ↦ z.down.1 :=
          continuous_subtype_val.comp continuous_uliftDown
        have hinv : Continuous fun z : ULift.{u} {w : ℂ // w ≠ 0} ↦ ‖z.down.1‖⁻¹ :=
          (continuous_norm.comp hval).inv₀ (fun z ↦ norm_ne_zero_iff.mpr z.down.2)
        exact TauCeti.sphereOneHomeomorphCircle.symm.continuous.comp
          (continuous_uliftUp.comp ((hinv.smul hval).subtype_mk _)) }

private noncomputable def puncturedGen :
    cohom (TopCat.of (ULift.{u} {w : ℂ // w ≠ 0})) 1 :=
  pull unitCircleMap 1 circleGen

private lemma cupProd_torusProj_ne_zero :
    ∀ k : ℕ, cupProd (torus.{u} k) (fun r : Fin k ↦ pull (torusProj r) 1 circleGen) ≠ 0
  | 0 => by
    intro h0
    have h1 : (TauCeti.singularCohomologyPointZeroIso QMod.{u} QField.{u} QMod.{u}
        (TopCat.of PUnit.{u + 1})).hom
        (((TopCat.of PUnit.{u + 1}).singularCochainComplex QMod.{u} QField.{u} QMod.{u}).homologyπ 0
          ((TopCat.of PUnit.{u + 1}).constSingularCocycle QField.{u} (𝟙 QMod.{u}))) = 0 := by
      change (TauCeti.singularCohomologyPointZeroIso QMod.{u} QField.{u} QMod.{u}
        (TopCat.of PUnit.{u + 1})).hom.hom
        (cupProd (torus.{u} 0) (fun r : Fin 0 ↦ pull (torusProj r) 1 circleGen)) = 0
      rw [h0]; exact map_zero _
    rw [TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle] at h1
    have h2 : (1 : QField.{u}) = 0 := ConcreteCategory.congr_hom h1 (1 : QField.{u})
    exact one_ne_zero h2
  | k + 1 => by
    let c := cupProd (torus.{u} k) (fun s : Fin k ↦ pull (torusProj s) 1 circleGen)
    have hc : c ≠ 0 := cupProd_torusProj_ne_zero k
    let x₀ : TopCat.sphere.{u} 1 := TauCeti.sphereOneHomeomorphCircle.symm ⟨1⟩
    let eqv := TopCat.singularCohomologySphereProdSlantEquiv QMod.{u} (torus.{u} k) x₀ k
    have htail :
        cupProd (torus.{u} (k + 1)) (fun s : Fin k ↦ pull (torusProj s.succ) 1 circleGen) =
          pull (CartesianMonoidalCategory.snd (TopCat.sphere.{u} 1) (torus.{u} k)) k c := by
      rw [cupProd_naturality]
      congr 1
      ext s
      exact pull_comp (CartesianMonoidalCategory.snd (TopCat.sphere.{u} 1) (torus.{u} k))
        (torusProj s) 1 circleGen
    have hEq :
        cupProd (torus.{u} (k + 1)) (fun r : Fin (k + 1) ↦ pull (torusProj r) 1 circleGen) =
          eqv.symm (0, c) := by
      change cup (torus.{u} (k + 1)) (add_comm 1 k)
          (pull (CartesianMonoidalCategory.fst (TopCat.sphere.{u} 1) (torus.{u} k)) 1 circleGen)
          (cupProd (torus.{u} (k + 1)) (fun s : Fin k ↦ pull (torusProj s.succ) 1 circleGen)) =
        eqv.symm (0, c)
      rw [htail, TopCat.singularCohomologySphereProdSlantEquiv_symm_apply, map_zero, zero_add]
      rfl
    rw [hEq]
    intro h0
    have hpair : ((0, c) : cohom (torus.{u} k) (k + 1) × cohom (torus.{u} k) k) = 0 :=
      eqv.symm.injective (h0.trans (map_zero eqv.symm).symm)
    exact hc (congrArg Prod.snd hpair)

/-! ### 3. Homotopy Lemmas on Punctured Complex Coordinate Maps -/

private lemma exists_nonzero_path_to_one (c : ℂ) (hc : c ≠ 0) :
    ∃ γ : C(unitInterval, ℂ), γ 0 = c ∧ γ 1 = 1 ∧ ∀ t : unitInterval, γ t ≠ 0 := by
  by_cases hneg : c.im = 0 ∧ c.re ≤ 0
  · refine ⟨⟨fun t ↦ (((1 - (t : ℝ)) : ℝ) : ℂ) * c + ((t : ℝ) : ℂ) +
        ((((t : ℝ) * (1 - (t : ℝ))) : ℝ) : ℂ) * Complex.I, ?_⟩, ?_, ?_, ?_⟩
    · have ht : Continuous fun t : unitInterval ↦ ((t : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp continuous_subtype_val
      have h1t : Continuous fun t : unitInterval ↦ (((1 - (t : ℝ)) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
      have hq : Continuous fun t : unitInterval ↦ ((((t : ℝ) * (1 - (t : ℝ))) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp
          (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))
      exact ((h1t.mul continuous_const).add ht).add (hq.mul continuous_const)
    · simp
    · simp
    · intro t ht0
      change (((1 - (t : ℝ)) : ℝ) : ℂ) * c + ((t : ℝ) : ℂ) +
          ((((t : ℝ) * (1 - (t : ℝ))) : ℝ) : ℂ) * Complex.I = 0 at ht0
      have him : (((((1 - (t : ℝ)) : ℝ) : ℂ) * c + ((t : ℝ) : ℂ) +
          ((((t : ℝ) * (1 - (t : ℝ))) : ℝ) : ℂ) * Complex.I)).im = 0 := by
        rw [ht0, Complex.zero_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hneg.1,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one] at him
      rcases mul_eq_zero.mp him with ht0' | h1t0
      · have hc0 : c = 0 := by simpa [ht0'] using ht0
        exact hc hc0
      · have : (t : ℝ) = 1 := by linarith
        simp [this] at ht0
  · refine ⟨⟨fun t ↦ (((1 - (t : ℝ)) : ℝ) : ℂ) * c + ((t : ℝ) : ℂ), ?_⟩, ?_, ?_, ?_⟩
    · have ht : Continuous fun t : unitInterval ↦ ((t : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp continuous_subtype_val
      have h1t : Continuous fun t : unitInterval ↦ (((1 - (t : ℝ)) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
      exact (h1t.mul continuous_const).add ht
    · simp
    · simp
    · intro t ht0
      change (((1 - (t : ℝ)) : ℝ) : ℂ) * c + ((t : ℝ) : ℂ) = 0 at ht0
      have ht1 : (t : ℝ) ≠ 1 := by
        intro h1; simp [h1] at ht0
      have h1t_pos : 0 < 1 - (t : ℝ) := by
        have := t.2.2; exact sub_pos.mpr (lt_of_le_of_ne this ht1)
      have him : ((((1 - (t : ℝ)) : ℝ) : ℂ) * c + ((t : ℝ) : ℂ)).im = 0 := by
        rw [ht0, Complex.zero_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at him
      have hcim : c.im = 0 := (mul_eq_zero.mp him).resolve_left h1t_pos.ne'
      have hre : ((((1 - (t : ℝ)) : ℝ) : ℂ) * c + ((t : ℝ) : ℂ)).re = 0 := by
        rw [ht0, Complex.zero_re]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      have hcre : c.re ≤ 0 := by
        have hle : (1 - (t : ℝ)) * c.re ≤ 0 := by linarith [t.2.1]
        exact nonpos_of_mul_nonpos_right hle h1t_pos
      exact hneg ⟨hcim, hcre⟩

private lemma add_ne_zero_of_norm_lt {a b : ℂ} (h : ‖b‖ < ‖a‖) : a + b ≠ 0 := by
  intro hab
  have hb : b = -a := eq_neg_of_add_eq_zero_right hab
  rw [hb, norm_neg] at h
  exact lt_irrefl _ h

private lemma pull_dominant_const_eq_zero {k : ℕ}
    (f : torus.{u} k ⟶ TopCat.of (ULift.{u} {w : ℂ // w ≠ 0}))
    (c : ℂ) (hc : c ≠ 0) (g : torus.{u} k → ℂ) (hg_cont : Continuous g)
    (hf : ∀ z, (f z).down.1 = c + g z) (hbound : ∀ z, ‖g z‖ < ‖c‖) :
    pull f 1 puncturedGen = 0 := by
  have hnull : f.hom.Nullhomotopic := by
    refine ⟨⟨⟨c, hc⟩⟩, ⟨{
      toFun := fun p ↦ ⟨⟨c + ((1 - (p.1 : ℝ)) : ℝ) • g p.2, by
        refine add_ne_zero_of_norm_lt ?_
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2)]
        have hle : (1 - (p.1 : ℝ)) * ‖g p.2‖ ≤ 1 * ‖g p.2‖ :=
          mul_le_mul_of_nonneg_right (by linarith [p.1.2.1]) (norm_nonneg _)
        linarith [hbound p.2]⟩⟩
      continuous_toFun := by
        have h1 : Continuous fun p : unitInterval × torus.{u} k ↦ 1 - (p.1 : ℝ) :=
          continuous_const.sub (continuous_subtype_val.comp continuous_fst)
        exact continuous_uliftUp.comp
          ((continuous_const.add (h1.smul (hg_cont.comp continuous_snd))).subtype_mk _)
      map_zero_left := fun z ↦ by
        apply ULift.ext; apply Subtype.ext; simp [hf z]
      map_one_left := fun z ↦ by
        apply ULift.ext; apply Subtype.ext; simp }⟩⟩
  change (TopCat.singularCohomologyMap f 1).hom puncturedGen = 0
  rw [TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic hnull one_ne_zero]
  rfl

private lemma pull_dominant_coord_eq {k : ℕ} (r : Fin k)
    (f : torus.{u} k ⟶ TopCat.of (ULift.{u} {w : ℂ // w ≠ 0}))
    (c : ℂ) (hc : c ≠ 0) (g : torus.{u} k → ℂ) (hg_cont : Continuous g)
    (hf : ∀ z, (f z).down.1 = c * torusCoord r z + g z) (hbound : ∀ z, ‖g z‖ < ‖c‖) :
    pull f 1 puncturedGen = pull (torusProj r) 1 circleGen := by
  let f₁ : torus.{u} k ⟶ TopCat.of (ULift.{u} {w : ℂ // w ≠ 0}) :=
    TopCat.ofHom ⟨fun z ↦ ⟨⟨c * torusCoord r z, mul_ne_zero hc (torusCoord_ne_zero r z)⟩⟩,
      continuous_uliftUp.comp ((continuous_const.mul (continuous_torusCoord r)).subtype_mk _)⟩
  let f₂ : torus.{u} k ⟶ TopCat.of (ULift.{u} {w : ℂ // w ≠ 0}) :=
    TopCat.ofHom ⟨fun z ↦ ⟨⟨torusCoord r z, torusCoord_ne_zero r z⟩⟩,
      continuous_uliftUp.comp ((continuous_torusCoord r).subtype_mk _)⟩
  have hH₁ : ContinuousMap.Homotopy f.hom f₁.hom :=
    { toFun := fun p ↦ ⟨⟨c * torusCoord r p.2 + ((1 - (p.1 : ℝ)) : ℝ) • g p.2, by
        refine add_ne_zero_of_norm_lt ?_
        rw [norm_mul, norm_torusCoord, mul_one, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2)]
        have hle : (1 - (p.1 : ℝ)) * ‖g p.2‖ ≤ 1 * ‖g p.2‖ :=
          mul_le_mul_of_nonneg_right (by linarith [p.1.2.1]) (norm_nonneg _)
        linarith [hbound p.2]⟩⟩
      continuous_toFun := by
        have h1 : Continuous fun p : unitInterval × torus.{u} k ↦ 1 - (p.1 : ℝ) :=
          continuous_const.sub (continuous_subtype_val.comp continuous_fst)
        exact continuous_uliftUp.comp
          (((continuous_const.mul ((continuous_torusCoord r).comp continuous_snd)).add
            (h1.smul (hg_cont.comp continuous_snd))).subtype_mk _)
      map_zero_left := fun z ↦ by
        apply ULift.ext; apply Subtype.ext; simp [hf z]
      map_one_left := fun z ↦ by
        apply ULift.ext; apply Subtype.ext; simp [f₁] }
  obtain ⟨γ, hγ0, hγ1, hγne⟩ := exists_nonzero_path_to_one c hc
  have hH₂ : ContinuousMap.Homotopy f₁.hom f₂.hom :=
    { toFun := fun p ↦
        ⟨⟨γ p.1 * torusCoord r p.2, mul_ne_zero (hγne p.1) (torusCoord_ne_zero r p.2)⟩⟩
      continuous_toFun := continuous_uliftUp.comp
        (((γ.continuous.comp continuous_fst).mul
          ((continuous_torusCoord r).comp continuous_snd)).subtype_mk _)
      map_zero_left := fun z ↦ by
        apply ULift.ext; apply Subtype.ext; simp [f₁, hγ0]
      map_one_left := fun z ↦ by
        apply ULift.ext; apply Subtype.ext; simp [f₂, hγ1] }
  have hcomp : f₂ ≫ unitCircleMap = torusProj r := by
    ext z
    change TauCeti.sphereOneHomeomorphCircle.symm
      ⟨⟨‖torusCoord r z‖⁻¹ • torusCoord r z, _⟩⟩ = torusProj r z
    have hsc : (⟨‖torusCoord r z‖⁻¹ • torusCoord r z, by
        change ‖torusCoord r z‖⁻¹ • torusCoord r z ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (torusCoord_ne_zero r z))]⟩ : Circle) =
        (TauCeti.sphereOneHomeomorphCircle (torusProj r z)).down := by
      apply Subtype.ext
      change ‖torusCoord r z‖⁻¹ • torusCoord r z = torusCoord r z
      rw [norm_torusCoord, inv_one, one_smul]
    have hup : (⟨⟨‖torusCoord r z‖⁻¹ • torusCoord r z, by
        change ‖torusCoord r z‖⁻¹ • torusCoord r z ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (torusCoord_ne_zero r z))]⟩⟩ : ULift.{u} Circle) =
        TauCeti.sphereOneHomeomorphCircle (torusProj r z) := ULift.ext hsc
    rw [hup, TauCeti.sphereOneHomeomorphCircle.symm_apply_apply]
  have hp1 := TopCat.Homotopy.congr_singularCohomologyMap (f := f) (g := f₁) hH₁
    QMod.{u} QField.{u} QMod.{u} 1
  have hp2 := TopCat.Homotopy.congr_singularCohomologyMap (f := f₁) (g := f₂) hH₂
    QMod.{u} QField.{u} QMod.{u} 1
  calc pull f 1 puncturedGen
      = pull f₁ 1 puncturedGen := ConcreteCategory.congr_hom hp1 puncturedGen
    _ = pull f₂ 1 puncturedGen := ConcreteCategory.congr_hom hp2 puncturedGen
    _ = pull (f₂ ≫ unitCircleMap) 1 circleGen := by
        dsimp only [puncturedGen]
        exact (pull_comp f₂ unitCircleMap 1 circleGen).symm
    _ = pull (torusProj r) 1 circleGen := by rw [hcomp]

/-! ### 4. Linear Algebra and Matroid NBC Helpers -/

private lemma exists_avoiding_subspaces {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} (s : Finset ι) (W : ι → Submodule ℂ V) (hW : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a t ha ih =>
    obtain ⟨x, hx⟩ := ih (fun i hi ↦ hW i (Finset.mem_insert_of_mem hi))
    by_cases hxa : x ∉ W a
    · exact ⟨x, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hxa
        · exact hx i hit⟩
    · push Not at hxa
      have hWa_ne : W a ≠ ⊤ := hW a (Finset.mem_insert_self a t)
      obtain ⟨y, hy⟩ : ∃ y : V, y ∉ W a := by
        by_contra hall; push Not at hall
        exact hWa_ne (eq_top_iff.mpr fun z _ ↦ hall z)
      have hsub : ∀ i ∈ insert a t, ({c : ℂ | x + c • y ∈ W i}).Subsingleton := by
        intro i hi c₁ hc₁ c₂ hc₂
        by_contra hne
        have hdiff : (c₁ - c₂) • y ∈ W i := by
          have := (W i).sub_mem hc₁ hc₂
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have hyi : y ∈ W i := by
          have := (W i).smul_mem (c₁ - c₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hy hyi
        · have hxi : x ∈ W i := by
            have := (W i).sub_mem hc₁ ((W i).smul_mem c₁ hyi)
            rwa [add_sub_cancel_right] at this
          exact hx i hit hxi
      have hfin : (⋃ i ∈ insert a t, {c : ℂ | x + c • y ∈ W i}).Finite :=
        (insert a t).finite_toSet.biUnion fun i hi ↦ (hsub i hi).finite
      have hne_univ : (⋃ i ∈ insert a t, {c : ℂ | x + c • y ∈ W i}) ≠ Set.univ := fun huniv ↦
        Set.infinite_univ (huniv ▸ hfin)
      obtain ⟨c, hc⟩ : ∃ c : ℂ, c ∉ ⋃ i ∈ insert a t, {c : ℂ | x + c • y ∈ W i} := by
        by_contra hall; push Not at hall
        exact hne_univ (Set.eq_univ_of_forall hall)
      refine ⟨x + c • y, fun i hi hmem ↦ hc (Set.mem_biUnion hi hmem)⟩

private lemma mem_realizedMatroid_closure_iff {E : Type u} (L : Submodule ℂ (E → ℂ))
    {I : Set E} {f : E} :
    f ∈ L.realizedMatroid.closure I ↔
      (LinearMap.proj (R := ℂ) f).comp L.subtype ∈
        Submodule.span ℂ ((fun e : E ↦ (LinearMap.proj (R := ℂ) e).comp L.subtype) '' I) := by
  rw [L.realizedMatroid_def, Matroid.mem_vectorMatroid_closure_iff,
    and_iff_right (mem_univ f), Set.inter_univ]

private lemma exists_dual_vectors_of_indep {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) {I : Set E} {k : ℕ} (hI : L.realizedMatroid.Indep I)
    (ι : Fin k ≃ I) :
    ∃ v : Fin k → L,
      (∀ r s : Fin k, (v r).1 (ι s).1 = if r = s then 1 else 0) ∧
      (∀ f ∈ L.realizedMatroid.closure I, ∀ x : L,
        x.1 f = ∑ r : Fin k, (v r).1 f * x.1 (ι r).1) := by
  let φ : Fin k → Module.Dual ℂ L := fun r ↦ (LinearMap.proj (R := ℂ) (ι r).1).comp L.subtype
  have hli : LinearIndependent ℂ φ :=
    ((L.realizedMatroid_indep_iff I).mp hI).comp ι ι.injective
  have hex : ∀ r : Fin k, ∃ w : L, (∀ s : Fin k, s ≠ r → φ s w = 0) ∧ φ r w = 1 := by
    intro r
    let Ur : Subspace ℂ (Module.Dual ℂ L) := Submodule.span ℂ (φ '' {s : Fin k | s ≠ r})
    have hnot : φ r ∉ Ur := hli.notMem_span_image (by simp)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Ur)] at hnot
    have hexw : ∃ w : L, w ∈ Ur.dualCoannihilator ∧ φ r w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hnot ((Submodule.mem_dualAnnihilator _).mpr fun w hw ↦ hall w hw)
    obtain ⟨w, hw, hwr⟩ := hexw
    refine ⟨(φ r w)⁻¹ • w, fun s hsr ↦ ?_, ?_⟩
    · rw [map_smul, smul_eq_mul,
        (Submodule.mem_dualCoannihilator _).mp hw (φ s) (Submodule.subset_span ⟨s, hsr, rfl⟩),
        mul_zero]
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hwr]
  choose v hv0 hv1 using hex
  refine ⟨v, fun r s ↦ ?_, fun f hf x ↦ ?_⟩
  · by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte]; exact hv1 r
    · simp only [hrs, ↓reduceIte]; exact hv0 r s (Ne.symm hrs)
  · have hfspan : (LinearMap.proj (R := ℂ) f).comp L.subtype ∈ Submodule.span ℂ (Set.range φ) := by
      have h1 := (mem_realizedMatroid_closure_iff L).mp hf
      have himg :
          ((fun e : E ↦ (LinearMap.proj (R := ℂ) e).comp L.subtype) '' I) = Set.range φ := by
        ext ψ; constructor
        · rintro ⟨e, he, rfl⟩; exact ⟨ι.symm ⟨e, he⟩, by simp [φ]⟩
        · rintro ⟨r, rfl⟩; exact ⟨(ι r).1, (ι r).2, rfl⟩
      rwa [himg] at h1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hfspan
    have hcoeff (r : Fin k) : c r = (v r).1 f := by
      have hval := congrArg (fun ψ : Module.Dual ℂ L ↦ ψ (v r)) hc
      rw [LinearMap.sum_apply] at hval
      change ∑ s : Fin k, c s * φ s (v r) = (v r).1 f at hval
      rw [Finset.sum_eq_single r] at hval
      · rw [hv1 r, mul_one] at hval; exact hval
      · intro s _ hsr; rw [hv0 r s hsr, mul_zero]
      · intro h; exact (h (Finset.mem_univ r)).elim
    have hval := congrArg (fun ψ : Module.Dual ℂ L ↦ ψ x) hc
    rw [LinearMap.sum_apply] at hval
    change ∑ r : Fin k, c r * x.1 (ι r).1 = x.1 f at hval
    rw [← hval]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hcoeff r]

private lemma exists_generic_annihilator {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) (I : Set E) :
    ∃ p₀ : L, (∀ f ∈ L.realizedMatroid.closure I, p₀.1 f = 0) ∧
      (∀ f ∉ L.realizedMatroid.closure I, p₀.1 f ≠ 0) := by
  classical
  cases nonempty_fintype E
  let U : Subspace ℂ (Module.Dual ℂ L) :=
    Submodule.span ℂ ((fun e : E ↦ (LinearMap.proj (R := ℂ) e).comp L.subtype) ''
      L.realizedMatroid.closure I)
  let LI : Submodule ℂ L := U.dualCoannihilator
  have hmemLI (x : L) : x ∈ LI ↔ ∀ f ∈ L.realizedMatroid.closure I, x.1 f = 0 := by
    constructor
    · intro hx f hf
      exact (Submodule.mem_dualCoannihilator _).mp hx _ (Submodule.subset_span ⟨f, hf, rfl⟩)
    · intro hx
      refine (Submodule.mem_dualCoannihilator _).mpr fun ψ hψ ↦ ?_
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
        (fun a _ _ h1 ↦ by simp [h1]) hψ
      rintro _ ⟨f, hf, rfl⟩
      exact hx f hf
  let S : Finset E := Finset.univ.filter (fun f ↦ f ∉ L.realizedMatroid.closure I)
  let W : E → Submodule ℂ LI := fun f ↦
    LinearMap.ker (((LinearMap.proj (R := ℂ) f).comp L.subtype).comp LI.subtype)
  have hW : ∀ f ∈ S, W f ≠ ⊤ := by
    intro f hf htop
    have hfnot : f ∉ L.realizedMatroid.closure I := (Finset.mem_filter.mp hf).2
    have hann : (LinearMap.proj (R := ℂ) f).comp L.subtype ∈ LI.dualAnnihilator := by
      refine (Submodule.mem_dualAnnihilator _).mpr fun x hx ↦ ?_
      have hker : (⟨x, hx⟩ : LI) ∈ W f := htop ▸ Submodule.mem_top
      exact hker
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq (W := U)] at hann
    have hcl : f ∈ L.realizedMatroid.closure (L.realizedMatroid.closure I) :=
      (mem_realizedMatroid_closure_iff L).mpr hann
    rw [Matroid.closure_closure] at hcl
    exact hfnot hcl
  obtain ⟨p₀, hp₀⟩ := exists_avoiding_subspaces S W hW
  refine ⟨p₀.1, (hmemLI p₀.1).mp p₀.2, fun f hf h0 ↦ ?_⟩
  exact hp₀ f (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩) h0

private lemma exists_min_lt_of_isNBC {E : Type u} [Finite E] [LinearOrder E]
    (L : Submodule ℂ (E → ℂ)) {I : Set E} {k : ℕ}
    (hNBC : L.realizedMatroid.IsNBC I) (ι : Fin k ≃o I)
    (v : Fin k → L)
    (hv_dual : ∀ r s : Fin k, (v r).1 (ι s).1 = if r = s then 1 else 0)
    (hv_exp : ∀ f ∈ L.realizedMatroid.closure I, ∀ x : L,
      x.1 f = ∑ r : Fin k, (v r).1 f * x.1 (ι r).1)
    {f : E} (hfcl : f ∈ L.realizedMatroid.closure I) (hfnot : f ∉ I) :
    ∃ r₀ : Fin k, (v r₀).1 f ≠ 0 ∧ (∀ r : Fin k, r < r₀ → (v r).1 f = 0) ∧ (ι r₀).1 < f := by
  classical
  cases nonempty_fintype E
  let M := L.realizedMatroid
  have hI : M.Indep I := hNBC.indep
  let C : Set E := M.fundCircuit f I
  have hCcirc : M.IsCircuit C := hI.fundCircuit_isCircuit hfcl hfnot
  have hfC : f ∈ C := M.mem_fundCircuit f I
  have hCsub : C ⊆ insert f I := M.fundCircuit_subset_insert f I
  have hmemC (r : Fin k) : (ι r).1 ∈ C ↔ (v r).1 f ≠ 0 := by
    rw [hI.mem_fundCircuit_iff hfcl hfnot]
    have hne_fr : (ι r).1 ≠ f := fun h ↦ hfnot (h ▸ (ι r).2)
    have hnot_sdiff : f ∉ I \ {(ι r).1} := fun h ↦ hfnot h.1
    rw [← Set.insert_sdiff_singleton_comm hne_fr.symm,
      (hI.sdiff {(ι r).1}).insert_indep_iff,
      or_iff_left hnot_sdiff, Set.mem_sdiff,
      and_iff_right (show f ∈ M.E from mem_univ f)]
    change f ∉ M.closure (I \ {(ι r).1}) ↔ (v r).1 f ≠ 0
    rw [mem_realizedMatroid_closure_iff L, not_iff_not]
    constructor
    · intro hspan
      change ((LinearMap.proj (R := ℂ) f).comp L.subtype) (v r) = 0
      refine Submodule.span_induction (p := fun ψ _ ↦ ψ (v r) = 0) ?_ (by simp)
        (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun a _ _ h1 ↦ by simp [h1]) hspan
      rintro _ ⟨e, ⟨heI, her⟩, rfl⟩
      let s : Fin k := ι.symm ⟨e, heI⟩
      have hse : (ι s).1 = e := congrArg Subtype.val (ι.apply_symm_apply ⟨e, heI⟩)
      have hsr : r ≠ s := fun h ↦ her (by simp [← hse, ← h])
      change (v r).1 e = 0
      rw [← hse, hv_dual r s, ite_eq_right hsr]
    · intro hv0
      have hlin : (LinearMap.proj (R := ℂ) f).comp L.subtype =
          ∑ s ∈ Finset.univ.erase r,
            (v s).1 f • ((LinearMap.proj (R := ℂ) (ι s).1).comp L.subtype) := by
        refine LinearMap.ext fun x ↦ ?_
        rw [LinearMap.sum_apply]
        change x.1 f = ∑ s ∈ Finset.univ.erase r, (v s).1 f * x.1 (ι s).1
        rw [hv_exp f hfcl x, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), hv0, zero_mul,
          zero_add]
      rw [hlin]
      refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨(ι s).1, ⟨(ι s).2, fun h ↦ ?_⟩, rfl⟩
      exact (Finset.mem_erase.mp hs).1 (ι.injective (Subtype.ext h))
  let Cfin : Finset E := Finset.univ.filter (· ∈ C)
  have hCfin_ne : Cfin.Nonempty := ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfC⟩⟩
  let m : E := Cfin.min' hCfin_ne
  have hmC : m ∈ C := (Finset.mem_filter.mp (Finset.min'_mem Cfin hCfin_ne)).2
  have hm_least : IsLeast C m :=
    ⟨hmC, fun x hx ↦ Finset.min'_le Cfin x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩
  have hm_ne_f : m ≠ f := by
    intro hmf
    have hBC : M.IsBrokenCircuit (C \ {m}) := ⟨C, m, hCcirc, hm_least, rfl⟩
    have hsubI : C \ {m} ⊆ I := fun x hx ↦ by
      rcases hCsub hx.1 with hxf | hxI
      · exact (hx.2 (hxf.trans hmf.symm)).elim
      · exact hxI
    exact hNBC.2 hBC hsubI
  have hm_lt_f : m < f := lt_of_le_of_ne (hm_least.2 hfC) hm_ne_f
  have hmI : m ∈ I := (hCsub hmC).resolve_left hm_ne_f
  let r₀ : Fin k := ι.symm ⟨m, hmI⟩
  have hr₀_eq : (ι r₀).1 = m := congrArg Subtype.val (ι.apply_symm_apply ⟨m, hmI⟩)
  refine ⟨r₀, (hmemC r₀).mp (hr₀_eq ▸ hmC), fun r hr ↦ ?_, hr₀_eq ▸ hm_lt_f⟩
  by_contra hne
  have hrC : (ι r).1 ∈ C := (hmemC r).mpr hne
  have hle : m ≤ (ι r).1 := hm_least.2 hrC
  have hlt : (ι r).1 < m := hr₀_eq ▸ (ι.strictMono hr)
  exact not_lt_of_ge hle hlt

/-! ### 5. Nested-Scale Torus Embeddings, Triangularity, and Lower Bound -/

private noncomputable def coordMap {E : Type u} (L : Submodule ℂ (E → ℂ)) (f : E) :
    TopCat.of (arrCompl L) ⟶ TopCat.of (ULift.{u} {w : ℂ // w ≠ 0}) :=
  TopCat.ofHom
    { toFun := fun x ↦ ⟨⟨x.1.1 f, x.2 f⟩⟩
      continuous_toFun := continuous_uliftUp.comp
        (((continuous_apply f).comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _) }

private lemma continuous_finset_sum_torus {k : ℕ} {X : Type*} [AddCommMonoid X]
    [TopologicalSpace X] [ContinuousAdd X] {ι : Type*} (s : Finset ι)
    (F : ι → torus.{u} k → X) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun z : torus.{u} k ↦ ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : torus.{u} k ↦ (0 : X))
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma exists_nbc_torus_map {E : Type u} [Finite E] [LinearOrder E]
    (L : Submodule ℂ (E → ℂ)) {I : Set E} {k : ℕ}
    (hNBC : L.realizedMatroid.IsNBC I) (ι : Fin k ≃o I) :
    ∃ τ : torus.{u} k ⟶ TopCat.of (arrCompl L),
      (∀ r : Fin k, pull (τ ≫ coordMap L (ι r).1) 1 puncturedGen = pull (torusProj r) 1 circleGen) ∧
      (∀ f : E, f ∉ L.realizedMatroid.closure I →
        pull (τ ≫ coordMap L f) 1 puncturedGen = 0) ∧
      (∀ f : E, f ∈ L.realizedMatroid.closure I → f ∉ I →
        ∃ r₀ : Fin k, (ι r₀).1 < f ∧
          pull (τ ≫ coordMap L f) 1 puncturedGen = pull (torusProj r₀) 1 circleGen) := by
  classical
  cases nonempty_fintype E
  obtain ⟨v, hv_dual, hv_exp⟩ := exists_dual_vectors_of_indep L hNBC.indep ι.toEquiv
  have hv_dual' (r s : Fin k) : (v r).1 (ι s).1 = if r = s then 1 else 0 := hv_dual r s
  obtain ⟨p₀, hp₀_zero, hp₀_nz⟩ := exists_generic_annihilator L I
  let Mmax : ℝ := 1 + ∑ f : E, ∑ r : Fin k, ‖(v r).1 f‖
  let A : ℝ := 1 + (∑ f : E, if p₀.1 f ≠ 0 then ‖p₀.1 f‖⁻¹ else 0) +
    ∑ f : E, ∑ r : Fin k, if (v r).1 f ≠ 0 then ‖(v r).1 f‖⁻¹ else 0
  let δ : ℝ := (2 * A * Mmax)⁻¹
  let ε : Fin k → ℝ := fun r ↦ δ ^ (r.1 + 1)
  have hMmax_ge : 1 ≤ Mmax := by
    have : 0 ≤ ∑ f : E, ∑ r : Fin k, ‖(v r).1 f‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hA_ge : 1 ≤ A := by
    have h1 : 0 ≤ ∑ f : E, if p₀.1 f ≠ 0 then ‖p₀.1 f‖⁻¹ else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have h2 : 0 ≤ ∑ f : E, ∑ r : Fin k, if (v r).1 f ≠ 0 then ‖(v r).1 f‖⁻¹ else 0 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    linarith
  have hMmax_pos : 0 < Mmax := by linarith
  have hA_pos : 0 < A := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := by
    have h2 : 1 ≤ 2 * A * Mmax := by nlinarith
    exact inv_le_one_of_one_le₀ h2
  have hε_pos (r : Fin k) : 0 < ε r := pow_pos hδ_pos _
  have hδ_Mmax : δ * Mmax = (2 * A)⁻¹ := by
    dsimp only [δ]; field_simp [hA_pos.ne', hMmax_pos.ne']
  have hrow_le (f : E) : ∑ r : Fin k, ‖(v r).1 f‖ ≤ Mmax := by
    have h1 : ∑ r : Fin k, ‖(v r).1 f‖ ≤ ∑ f' : E, ∑ r : Fin k, ‖(v r).1 f'‖ :=
      Finset.single_le_sum (f := fun f' : E ↦ ∑ r : Fin k, ‖(v r).1 f'‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ f)
    linarith
  have hp₀_inv_le {f : E} (hf : p₀.1 f ≠ 0) : ‖p₀.1 f‖⁻¹ ≤ A := by
    have h1 : (if p₀.1 f ≠ 0 then ‖p₀.1 f‖⁻¹ else 0) ≤
        ∑ f' : E, if p₀.1 f' ≠ 0 then ‖p₀.1 f'‖⁻¹ else 0 :=
      Finset.single_le_sum (f := fun f' : E ↦ if p₀.1 f' ≠ 0 then ‖p₀.1 f'‖⁻¹ else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ f)
    have h2 : 0 ≤ ∑ f' : E, ∑ r : Fin k, if (v r).1 f' ≠ 0 then ‖(v r).1 f'‖⁻¹ else 0 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    rw [ite_eq_left hf] at h1
    linarith
  have hv_inv_le {f : E} {r : Fin k} (hv : (v r).1 f ≠ 0) : ‖(v r).1 f‖⁻¹ ≤ A := by
    have h1 : (if (v r).1 f ≠ 0 then ‖(v r).1 f‖⁻¹ else 0) ≤
        ∑ s : Fin k, if (v s).1 f ≠ 0 then ‖(v s).1 f‖⁻¹ else 0 :=
      Finset.single_le_sum (f := fun s : Fin k ↦ if (v s).1 f ≠ 0 then ‖(v s).1 f‖⁻¹ else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ r)
    have h2 : (∑ s : Fin k, if (v s).1 f ≠ 0 then ‖(v s).1 f‖⁻¹ else 0) ≤
        ∑ f' : E, ∑ s : Fin k, if (v s).1 f' ≠ 0 then ‖(v s).1 f'‖⁻¹ else 0 :=
      Finset.single_le_sum
        (f := fun f' : E ↦ ∑ s : Fin k, if (v s).1 f' ≠ 0 then ‖(v s).1 f'‖⁻¹ else 0)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
        (Finset.mem_univ f)
    have h3 : 0 ≤ ∑ f' : E, if p₀.1 f' ≠ 0 then ‖p₀.1 f'‖⁻¹ else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    rw [ite_eq_left hv] at h1
    linarith
  let raw : torus.{u} k → L := fun z ↦
    p₀ + ∑ r : Fin k, ((ε r : ℂ) * torusCoord r z) • v r
  have hraw_apply (z : torus.{u} k) (f : E) :
      (raw z).1 f = p₀.1 f + ∑ r : Fin k, ((ε r : ℂ) * torusCoord r z) * (v r).1 f := by
    simp [raw, Finset.sum_apply]
  have hout_bound {f : E} (hf : f ∉ L.realizedMatroid.closure I) (z : torus.{u} k) :
      ‖∑ r : Fin k, ((ε r : ℂ) * torusCoord r z) * (v r).1 f‖ < ‖p₀.1 f‖ := by
    have hnz : p₀.1 f ≠ 0 := hp₀_nz f hf
    have hnorm_pos : 0 < ‖p₀.1 f‖ := norm_pos_iff.mpr hnz
    have hinv : A⁻¹ ≤ ‖p₀.1 f‖ := by
      have := hp₀_inv_le hnz
      have h := inv_anti₀ (inv_pos.mpr hnorm_pos) this
      simpa using h
    calc ‖∑ r : Fin k, ((ε r : ℂ) * torusCoord r z) * (v r).1 f‖
        ≤ ∑ r : Fin k, ‖((ε r : ℂ) * torusCoord r z) * (v r).1 f‖ := norm_sum_le _ _
      _ = ∑ r : Fin k, ε r * ‖(v r).1 f‖ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg (hε_pos r).le, norm_torusCoord, mul_one]
      _ ≤ ∑ r : Fin k, δ * ‖(v r).1 f‖ := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ε r = δ ^ (r.1 + 1) := rfl
            _ ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ_le_one (Nat.succ_pos r.1)
            _ = δ := pow_one δ
      _ = δ * ∑ r : Fin k, ‖(v r).1 f‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * Mmax := mul_le_mul_of_nonneg_left (hrow_le f) hδ_pos.le
      _ = (2 * A)⁻¹ := hδ_Mmax
      _ < A⁻¹ := inv_strictAnti₀ hA_pos (by linarith)
      _ ≤ ‖p₀.1 f‖ := hinv
  have htail_bound {f : E} {r₀ : Fin k} (hv : (v r₀).1 f ≠ 0) (z : torus.{u} k) :
      ‖∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r₀ < r),
          ((ε r : ℂ) * torusCoord r z) * (v r).1 f‖ <
        ‖(ε r₀ : ℂ) * (v r₀).1 f‖ := by
    have hnorm_pos : 0 < ‖(v r₀).1 f‖ := norm_pos_iff.mpr hv
    have hinv : A⁻¹ ≤ ‖(v r₀).1 f‖ := by
      have := hv_inv_le hv
      have h := inv_anti₀ (inv_pos.mpr hnorm_pos) this
      simpa using h
    calc ‖∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r₀ < r),
            ((ε r : ℂ) * torusCoord r z) * (v r).1 f‖
        ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r₀ < r),
            ‖((ε r : ℂ) * torusCoord r z) * (v r).1 f‖ := norm_sum_le _ _
      _ = ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r₀ < r), ε r * ‖(v r).1 f‖ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg (hε_pos r).le, norm_torusCoord, mul_one]
      _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r₀ < r), (δ * ε r₀) * ‖(v r).1 f‖ := by
          refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hlt : r₀.1 + 2 ≤ r.1 + 1 := by
            have := (Finset.mem_filter.mp hr).2; exact Nat.succ_le_succ this
          calc ε r = δ ^ (r.1 + 1) := rfl
            _ ≤ δ ^ (r₀.1 + 2) := pow_le_pow_of_le_one hδ_pos.le hδ_le_one hlt
            _ = δ * ε r₀ := by rw [pow_succ']
      _ = (δ * ε r₀) * ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r₀ < r), ‖(v r).1 f‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (δ * ε r₀) * ∑ r : Fin k, ‖(v r).1 f‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hδ_pos.le (hε_pos r₀).le)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ norm_nonneg _)
      _ ≤ (δ * ε r₀) * Mmax :=
          mul_le_mul_of_nonneg_left (hrow_le f) (mul_nonneg hδ_pos.le (hε_pos r₀).le)
      _ = ε r₀ * (δ * Mmax) := by ring
      _ = ε r₀ * (2 * A)⁻¹ := by rw [hδ_Mmax]
      _ < ε r₀ * A⁻¹ := mul_lt_mul_of_pos_left (inv_strictAnti₀ hA_pos (by linarith)) (hε_pos r₀)
      _ ≤ ε r₀ * ‖(v r₀).1 f‖ := mul_le_mul_of_nonneg_left hinv (hε_pos r₀).le
      _ = ‖(ε r₀ : ℂ) * (v r₀).1 f‖ := by
          rw [norm_mul, Complex.norm_of_nonneg (hε_pos r₀).le]
  have hraw_ne (z : torus.{u} k) (f : E) : (raw z).1 f ≠ 0 := by
    by_cases hfcl : f ∈ L.realizedMatroid.closure I
    · by_cases hfI : f ∈ I
      · let r₀ : Fin k := ι.symm ⟨f, hfI⟩
        have hf_eq : (ι r₀).1 = f := congrArg Subtype.val (ι.apply_symm_apply ⟨f, hfI⟩)
        rw [hraw_apply, hp₀_zero f hfcl, zero_add, ← hf_eq, Finset.sum_eq_single r₀]
        · simp only [hv_dual' r₀ r₀, ↓reduceIte, mul_one]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hε_pos r₀).ne') (torusCoord_ne_zero r₀ z)
        · intro r _ hrr₀
          rw [hv_dual' r r₀, ite_eq_right hrr₀, mul_zero]
        · intro h; exact (h (Finset.mem_univ r₀)).elim
      · obtain ⟨r₀, hv_nz, hv_lt, _⟩ :=
          exists_min_lt_of_isNBC L hNBC ι v hv_dual' hv_exp hfcl hfI
        have hsplit : (raw z).1 f = ((ε r₀ : ℂ) * (v r₀).1 f) * torusCoord r₀ z +
            ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r₀ < r),
              ((ε r : ℂ) * torusCoord r z) * (v r).1 f := by
          rw [hraw_apply, hp₀_zero f hfcl, zero_add,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
          congr 1
          · ring
          · refine (Finset.sum_subset (fun r hr ↦ Finset.mem_erase.mpr
              ⟨(Finset.mem_filter.mp hr).2.ne', Finset.mem_univ r⟩) fun r hr hnot ↦ ?_).symm
            have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
            have hlt : r < r₀ := by
              by_contra hge
              have hgt : r₀ < r := lt_of_le_of_ne (not_lt.mp hge) hne.symm
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgt⟩)
            rw [hv_lt r hlt, mul_zero]
        rw [hsplit]
        refine add_ne_zero_of_norm_lt ?_
        rw [norm_mul, norm_torusCoord, mul_one]
        exact htail_bound hv_nz z
    · rw [hraw_apply]
      exact add_ne_zero_of_norm_lt (hout_bound hfcl z)
  have hraw_cont : Continuous raw := by
    refine continuous_const.add (continuous_finset_sum_torus Finset.univ _ fun r _ ↦ ?_)
    exact (continuous_const.mul (continuous_torusCoord r)).smul continuous_const
  let τ : torus.{u} k ⟶ TopCat.of (arrCompl L) :=
    TopCat.ofHom ⟨fun z ↦ ⟨raw z, hraw_ne z⟩, hraw_cont.subtype_mk _⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro r
    refine pull_dominant_coord_eq r (τ ≫ coordMap L (ι r).1) (ε r : ℂ)
      (Complex.ofReal_ne_zero.mpr (hε_pos r).ne') (fun _ ↦ 0) continuous_const
      (fun z ↦ ?_) (fun _ ↦ by
        rw [norm_zero, Complex.norm_of_nonneg (hε_pos r).le]; exact hε_pos r)
    change (raw z).1 (ι r).1 = (ε r : ℂ) * torusCoord r z + 0
    rw [hraw_apply, hp₀_zero (ι r).1 (L.realizedMatroid.subset_closure I (subset_univ I) (ι r).2),
      zero_add, add_zero, Finset.sum_eq_single r]
    · simp only [hv_dual' r r, ↓reduceIte, mul_one]
    · intro s _ hsr; rw [hv_dual' s r, ite_eq_right hsr, mul_zero]
    · intro h; exact (h (Finset.mem_univ r)).elim
  · intro f hf
    refine pull_dominant_const_eq_zero (τ ≫ coordMap L f) (p₀.1 f) (hp₀_nz f hf)
      (fun z ↦ ∑ r : Fin k, ((ε r : ℂ) * torusCoord r z) * (v r).1 f)
      (continuous_finset_sum_torus Finset.univ _ fun r _ ↦
        (continuous_const.mul (continuous_torusCoord r)).mul continuous_const)
      (fun z ↦ hraw_apply z f) (hout_bound hf)
  · intro f hfcl hfnot
    obtain ⟨r₀, hv_nz, hv_lt, hr₀_lt⟩ :=
      exists_min_lt_of_isNBC L hNBC ι v hv_dual' hv_exp hfcl hfnot
    refine ⟨r₀, hr₀_lt, ?_⟩
    refine pull_dominant_coord_eq r₀ (τ ≫ coordMap L f) ((ε r₀ : ℂ) * (v r₀).1 f)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hε_pos r₀).ne') hv_nz)
      (fun z ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r₀ < r),
        ((ε r : ℂ) * torusCoord r z) * (v r).1 f)
      (continuous_finset_sum_torus _ _ fun r _ ↦
        (continuous_const.mul (continuous_torusCoord r)).mul continuous_const)
      (fun z ↦ ?_) (htail_bound hv_nz)
    change (raw z).1 f = _
    rw [hraw_apply, hp₀_zero f hfcl, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    congr 1
    · ring
    · refine (Finset.sum_subset (fun r hr ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hr).2.ne', Finset.mem_univ r⟩) fun r hr hnot ↦ ?_).symm
      have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      have hlt : r < r₀ := by
        by_contra hge
        have hgt : r₀ < r := lt_of_le_of_ne (not_lt.mp hge) hne.symm
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgt⟩)
      rw [hv_lt r hlt, mul_zero]

private lemma orlik_solomon_lower_ordered {E : Type u} [Finite E] [LinearOrder E]
    (L : Submodule ℂ (E → ℂ)) [L.realizedMatroid.Loopless] {k : ℕ}
    (hk : k ≤ L.realizedMatroid.rank)
    [Module.Finite QField.{u} (cohom (TopCat.of (arrCompl L)) k)] :
    L.realizedMatroid.unsignedWhitneyFirst k ≤
      (Module.finrank QField.{u} (cohom (TopCat.of (arrCompl L)) k) : ℤ) := by
  classical
  cases nonempty_fintype E
  let NBCSet : Set (Set E) := {I : Set E | L.realizedMatroid.IsNBC I ∧ I.ncard = k}
  have hNBCFin : NBCSet.Finite := Set.toFinite NBCSet
  let NBC : Finset (Set E) := hNBCFin.toFinset
  have hNBC_mem (I : Set E) : I ∈ NBC ↔ L.realizedMatroid.IsNBC I ∧ I.ncard = k :=
    hNBCFin.mem_toFinset
  let toFin (I : Set E) : Finset E := Finset.univ.filter (· ∈ I)
  have htoFin_card (I : NBC) : (toFin I.1).card = k := by
    have h1 := (hNBC_mem I.1).mp I.2
    have h2 : (toFin I.1).card = I.1.ncard := by
      rw [Set.ncard_eq_toFinset_card' I.1]
      congr 1
      ext x; simp [toFin]
    exact h2.trans h1.2
  let ιFin (I : NBC) : Fin k ≃o toFin I.1 := (toFin I.1).orderIsoOfFin (htoFin_card I)
  let ιSet (I : NBC) : Fin k ≃o I.1 :=
    (ιFin I).trans
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  let ωElem (f : E) : cohom (TopCat.of (arrCompl L)) 1 := pull (coordMap L f) 1 puncturedGen
  let ω (I : NBC) : cohom (TopCat.of (arrCompl L)) k :=
    cupProd (TopCat.of (arrCompl L)) (fun r : Fin k ↦ ωElem (ιSet I r).1)
  let idx : E → ℕ := fun x ↦ (Finset.univ.filter (· < x)).card
  have hidx_strict : StrictMono idx := by
    intro a b hab
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, lt_trans (Finset.mem_filter.mp hx).2 hab⟩,
         fun heq ↦ by
          have ha : a ∈ Finset.univ.filter (· < b) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
          rw [← heq] at ha
          exact lt_irrefl a (Finset.mem_filter.mp ha).2⟩)
  let wt (I : NBC) : ℕ := ∑ r : Fin k, idx (ιSet I r).1
  have htau (I : NBC) := exists_nbc_torus_map L ((hNBC_mem I.1).mp I.2).1 (ιSet I)
  have hli : LinearIndependent QField.{u} ω := by
    rw [linearIndependent_iff']
    intro s c hc
    by_contra hnot
    push Not at hnot
    let supp : Finset NBC := s.filter (fun I ↦ c I ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      obtain ⟨I, hIs, hcI⟩ := hnot
      exact ⟨I, Finset.mem_filter.mpr ⟨hIs, hcI⟩⟩
    obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image supp wt hsupp_ne
    have hI₀_s : I₀ ∈ s := (Finset.mem_filter.mp hI₀_mem).1
    have hcI₀ : c I₀ ≠ 0 := (Finset.mem_filter.mp hI₀_mem).2
    obtain ⟨τ, hτ_in, hτ_out, hτ_cl⟩ := htau I₀
    have hdiag : pull τ k (ω I₀) ≠ 0 := by
      rw [show ω I₀ = cupProd (TopCat.of (arrCompl L)) (fun r ↦ ωElem (ιSet I₀ r).1) from rfl,
        cupProd_naturality]
      have hfun : (fun r : Fin k ↦ pull τ 1 (ωElem (ιSet I₀ r).1)) =
          (fun r : Fin k ↦ pull (torusProj r) 1 circleGen) := by
        ext r
        exact (pull_comp τ (coordMap L (ιSet I₀ r).1) 1 puncturedGen).symm.trans (hτ_in r)
      rw [hfun]
      exact cupProd_torusProj_ne_zero k
    have hoff : ∀ J ∈ supp, J ≠ I₀ → pull τ k (ω J) = 0 := by
      intro J hJsupp hJne
      by_contra hnz
      rw [show ω J = cupProd (TopCat.of (arrCompl L)) (fun r ↦ ωElem (ιSet J r).1) from rfl,
        cupProd_naturality] at hnz
      have hpull_eq (r : Fin k) :
          pull τ 1 (ωElem (ιSet J r).1) = pull (τ ≫ coordMap L (ιSet J r).1) 1 puncturedGen :=
        (pull_comp τ (coordMap L (ιSet J r).1) 1 puncturedGen).symm
      have hJcl : ∀ r : Fin k, (ιSet J r).1 ∈ L.realizedMatroid.closure I₀.1 := by
        intro r
        by_contra hnotcl
        apply hnz
        refine cupProd_eq_zero_of_exists_zero (torus.{u} k) r ?_
        rw [hpull_eq r]
        exact hτ_out _ hnotcl
      have hφ_ex : ∀ r : Fin k, ∃ s : Fin k,
          pull τ 1 (ωElem (ιSet J r).1) = pull (torusProj s) 1 circleGen ∧
          ((ιSet J r).1 ∈ I₀.1 → (ιSet I₀ s).1 = (ιSet J r).1) ∧
          ((ιSet J r).1 ∉ I₀.1 → (ιSet I₀ s).1 < (ιSet J r).1) := by
        intro r
        by_cases hmem : (ιSet J r).1 ∈ I₀.1
        · let s : Fin k := (ιSet I₀).symm ⟨(ιSet J r).1, hmem⟩
          have hs_eq : (ιSet I₀ s).1 = (ιSet J r).1 :=
            congrArg Subtype.val ((ιSet I₀).apply_symm_apply ⟨(ιSet J r).1, hmem⟩)
          refine ⟨s, ?_, fun _ ↦ hs_eq, fun h ↦ (h hmem).elim⟩
          rw [hpull_eq r, ← hs_eq]
          exact hτ_in s
        · obtain ⟨s, hslt, hspull⟩ := hτ_cl _ (hJcl r) hmem
          refine ⟨s, ?_, fun h ↦ (hmem h).elim, fun _ ↦ hslt⟩
          rw [hpull_eq r]
          exact hspull
      choose φ hφ_pull hφ_in hφ_out using hφ_ex
      have hφ_inj : Function.Injective φ := by
        intro r₁ r₂ hEq
        by_contra hne
        apply hnz
        exact cupProd_eq_zero_of_not_injective (torus.{u} k) hne
          ((hφ_pull r₁).trans (by rw [hEq]; exact (hφ_pull r₂).symm))
      have hφ_bij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ_inj
      have hle_each (r : Fin k) : idx (ιSet I₀ (φ r)).1 ≤ idx (ιSet J r).1 := by
        by_cases hmem : (ιSet J r).1 ∈ I₀.1
        · rw [hφ_in r hmem]
        · exact (hidx_strict (hφ_out r hmem)).le
      have hex_out : ∃ r : Fin k, (ιSet J r).1 ∉ I₀.1 := by
        by_contra hall; push Not at hall
        have hsub : toFin J.1 ⊆ toFin I₀.1 := fun x hx ↦ by
          have hxJ : x ∈ J.1 := (Finset.mem_filter.mp hx).2
          let r : Fin k := (ιSet J).symm ⟨x, hxJ⟩
          have hr : (ιSet J r).1 = x :=
            congrArg Subtype.val ((ιSet J).apply_symm_apply ⟨x, hxJ⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hr ▸ hall r⟩
        have hEqFin : toFin J.1 = toFin I₀.1 :=
          Finset.eq_of_subset_of_card_le hsub (by rw [htoFin_card J, htoFin_card I₀])
        have hEqSet : J.1 = I₀.1 := by
          ext x
          have := Finset.ext_iff.mp hEqFin x
          simpa [toFin] using this
        exact hJne (Subtype.ext hEqSet)
      obtain ⟨r₁, hr₁⟩ := hex_out
      have hlt_wt : wt I₀ < wt J := by
        have hperm : wt I₀ = ∑ r : Fin k, idx (ιSet I₀ (φ r)).1 :=
          (Fintype.sum_equiv (Equiv.ofBijective φ hφ_bij) _ _ fun _ ↦ rfl).symm
        rw [hperm]
        exact Finset.sum_lt_sum (fun r _ ↦ hle_each r)
          ⟨r₁, Finset.mem_univ r₁, hidx_strict (hφ_out r₁ hr₁)⟩
      exact not_lt_of_ge (hI₀_max J hJsupp) hlt_wt
    have hsum_eq : ∑ I ∈ s, c I • ω I = ∑ I ∈ supp, c I • ω I := by
      refine (Finset.sum_subset (Finset.filter_subset _ s) fun I hIs hnot ↦ ?_).symm
      have hc0 : c I = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hIs, hne⟩)
      rw [hc0, zero_smul]
    rw [hsum_eq] at hc
    have hpull0 := congrArg (pull τ k) hc
    rw [map_sum, map_zero] at hpull0
    rw [Finset.sum_eq_single I₀] at hpull0
    · rw [map_smul] at hpull0
      exact hdiag ((inv_smul_smul₀ hcI₀ (pull τ k (ω I₀))).symm.trans (by rw [hpull0, smul_zero]))
    · intro J hJsupp hJne
      rw [map_smul, hoff J hJsupp hJne, smul_zero]
    · intro h; exact (h hI₀_mem).elim
  have hcard_le : Fintype.card NBC ≤
      Module.finrank QField.{u} (cohom (TopCat.of (arrCompl L)) k) :=
    hli.fintype_card_le_finrank
  rw [Matroid.unsignedWhitneyFirst_eq_ncard_isNBC L.realizedMatroid hk,
    Set.ncard_eq_toFinset_card NBCSet hNBCFin]
  change (NBC.card : ℤ) ≤ _
  rw [← Fintype.card_coe NBC]
  exact Nat.cast_le.mpr hcard_le

/-- Lower Betti bound for hyperplane arrangement complements of loopless realized matroids:
`w_k^+(M(L)) ≤ b_k(L°)` for every `k ≤ r(M(L))`. -/
public theorem orlik_solomon_lower_aux {E : Type u} [Finite E] (L : Submodule ℂ (E → ℂ))
    [L.realizedMatroid.Loopless] {k : ℕ} (hk : k ≤ L.realizedMatroid.rank)
    [Module.Finite (ULift.{u} ℚ)
      ((TopCat.of {x : L // ∀ e : E, x.1 e ≠ 0}).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) k)] :
    L.realizedMatroid.unsignedWhitneyFirst k ≤
      (Module.finrank (ULift.{u} ℚ)
        ((TopCat.of {x : L // ∀ e : E, x.1 e ≠ 0}).singularCohomology
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) k) : ℤ) := by
  cases nonempty_fintype E
  exact @orlik_solomon_lower_ordered E _
    (LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective) L _ k hk _

end Submodule
