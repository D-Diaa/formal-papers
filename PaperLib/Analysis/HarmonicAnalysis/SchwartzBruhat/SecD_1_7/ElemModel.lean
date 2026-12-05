/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.OpenMapping.Webbed
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Topology.Circle.AddCircle

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Schwartz–Bruhat Space on Elementary Abelian Lie Group Models

This module defines the concrete model `ElemLieModel n m r F` of elementary abelian Lie groups
$\mathbb{R}^n \times \mathbb{T}^m \times \mathbb{Z}^r \times F$, its canonical Haar measure
`elemHaarMeasure`, and the Fréchet and webbed Schwartz space `ElemLieSchwartz n m r F`.

## Main declarations

- `SchwartzBruhat.ElemLieModel`, `SchwartzBruhat.IsElementaryAbelianLie`,
  `SchwartzBruhat.elemAbelianModelMulEquiv`, `SchwartzBruhat.elemHaarMeasure`: elementary abelian
  Lie group model and its canonical product Haar measure.
- `SchwartzBruhat.ElemLieSchwartz`, `SchwartzBruhat.elemSchwartzSeminorm`,
  `SchwartzBruhat.elemSchwartz_withSeminorms`, `SchwartzBruhat.ElemLieSchwartz.instCompleteSpace`,
  `SchwartzBruhat.ElemLieSchwartz.instIsFrechetSpace`,
  `SchwartzBruhat.ElemLieSchwartz.instWebbedSpace`, `SchwartzBruhat.ElemLieSchwartz.mkCLM`,
  `SchwartzBruhat.ElemLieSchwartz.integrable`: the Schwartz space, its Fréchet and webbed locally
  convex structure, continuity, and integrability.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Complex
open scoped BigOperators BoundedContinuousFunction ComplexOrder ContDiff ENNReal NNReal Real
  SchwartzMap Uniformity

namespace SchwartzBruhat

/-! ### Elementary abelian Lie group model and canonical Haar measure -/

/-- Canonical additive model $\mathbb{R}^n \times \mathbb{T}^m \times \mathbb{Z}^r \times F$ of
an elementary abelian Lie group, where $F$ is a finite discrete abelian group. -/
abbrev ElemLieModel (n m r : ℕ) (F : Type*) : Type _ :=
  EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m) × (Fin r → ℤ) × F

/-- A commutative topological group `G` is an *elementary abelian Lie group* if it is isomorphic
as a topological group to $\mathbb{R}^n \times \mathbb{T}^m \times \mathbb{Z}^r \times F$ for
some $n, m, r \in \mathbb{N}$ and a finite discrete abelian group $F$. -/
def IsElementaryAbelianLie (G : Type*) [CommGroup G] [TopologicalSpace G] : Prop :=
  ∃ (n m r : ℕ) (F : Type) (_ : AddCommGroup F) (_ : Fintype F)
    (_ : TopologicalSpace F) (_ : DiscreteTopology F),
    Nonempty (G ≃ₜ* Multiplicative (ElemLieModel n m r F))

section ModelEquiv

variable {n m r : ℕ} {F : Type*}
  [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]

/-- Continuous multiplicative isomorphism identifying `Multiplicative (ElemLieModel n m r F)`
with `Multiplicative (EuclideanSpace ℝ (Fin n)) × (Fin m → Circle) × Multiplicative (Fin r → ℤ) ×
Multiplicative F`. -/
def elemAbelianModelMulEquiv :
    Multiplicative (ElemLieModel n m r F) ≃ₜ*
      Multiplicative (EuclideanSpace ℝ (Fin n)) × (Fin m → Circle) ×
        Multiplicative (Fin r → ℤ) × Multiplicative F where
  toFun g :=
    (Multiplicative.ofAdd g.toAdd.1,
      (TauCeti.unitAddTorusEquivPiCircle g.toAdd.2.1).toMul,
      Multiplicative.ofAdd g.toAdd.2.2.1,
      Multiplicative.ofAdd g.toAdd.2.2.2)
  invFun h :=
    Multiplicative.ofAdd
      (h.1.toAdd,
        TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul h.2.1),
        h.2.2.1.toAdd,
        h.2.2.2.toAdd)
  left_inv g := by apply Multiplicative.toAdd.injective; simp
  right_inv h := by rcases h with ⟨x, t, z, a⟩; ext <;> simp
  map_mul' g₁ g₂ := by
    ext
    · rfl
    · simp only [Prod.mk_mul_mk, toAdd_mul, Prod.snd_add, Prod.fst_add, map_add, toMul_add]
    · rfl
    · rfl
  continuous_toFun :=
    (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd)).prodMk <|
      (continuous_toMul.comp (TauCeti.unitAddTorusEquivPiCircle.continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_toAdd)))).prodMk <|
      (continuous_ofAdd.comp (continuous_fst.comp (continuous_snd.comp
        (continuous_snd.comp continuous_toAdd)))).prodMk
      (continuous_ofAdd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_toAdd))))
  continuous_invFun :=
    continuous_ofAdd.comp <|
      (continuous_toAdd.comp continuous_fst).prodMk <|
        (TauCeti.unitAddTorusEquivPiCircle.symm.continuous.comp
          (continuous_ofMul.comp (continuous_fst.comp continuous_snd))).prodMk <|
        (continuous_toAdd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          (continuous_toAdd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))

/-- The continuous covering coordinates `ℝ^n × ℝ^m` of `ElemLieModel n m r F`. -/
abbrev ContPart (n m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)

/-- Projection from covering coordinates `(x, θ) ∈ ℝ^n × ℝ^m` and discrete coordinates
`(z, a) ∈ ℤ^r × F` to `ElemLieModel n m r F`. -/
def toContElem (p : ContPart n m) (z : Fin r → ℤ) (a : F) : ElemLieModel n m r F :=
  (p.1, fun i ↦ (p.2 i : UnitAddCircle), z, a)

omit [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] in
theorem toContElem_def (p : ContPart n m) (z : Fin r → ℤ) (a : F) :
    toContElem p z a = (p.1, fun i ↦ (p.2 i : UnitAddCircle), z, a) := rfl

/-- The polynomial weight `1 + ‖x‖ + ∑ i, |z i|` on `ElemLieModel n m r F`. -/
def elemWeight (x : EuclideanSpace ℝ (Fin n)) (z : Fin r → ℤ) : ℝ :=
  1 + ‖x‖ + ∑ i : Fin r, |(z i : ℝ)|

theorem elemWeight_def (x : EuclideanSpace ℝ (Fin n)) (z : Fin r → ℤ) :
    elemWeight x z = 1 + ‖x‖ + ∑ i : Fin r, |(z i : ℝ)| := rfl

theorem one_le_elemWeight (x : EuclideanSpace ℝ (Fin n)) (z : Fin r → ℤ) :
    1 ≤ elemWeight x z := by
  have h1 : 0 ≤ ‖x‖ := norm_nonneg x
  have h2 : 0 ≤ ∑ i : Fin r, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  dsimp [elemWeight]; linarith

theorem elemWeight_pos (x : EuclideanSpace ℝ (Fin n)) (z : Fin r → ℤ) :
    0 < elemWeight x z := lt_of_lt_of_le zero_lt_one (one_le_elemWeight x z)

theorem elemWeight_nonneg (x : EuclideanSpace ℝ (Fin n)) (z : Fin r → ℤ) :
    0 ≤ elemWeight x z := (elemWeight_pos x z).le

/-- Canonical product Haar measure on `ElemLieModel n m r F`: Lebesgue measure on `ℝ^n`,
probability Haar measure on `𝕋^m`, and counting measure on `ℤ^r × F`. -/
def elemHaarMeasure (n m r : ℕ) (F : Type*)
    [MeasurableSpace F] : Measure (ElemLieModel n m r F) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).prod
    ((volume : Measure (UnitAddTorus (Fin m))).prod
      ((Measure.count : Measure (Fin r → ℤ)).prod (Measure.count : Measure F)))

theorem elemHaarMeasure_def (n m r : ℕ) (F : Type*) [MeasurableSpace F] :
    elemHaarMeasure n m r F =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).prod
        ((volume : Measure (UnitAddTorus (Fin m))).prod
          ((Measure.count : Measure (Fin r → ℤ)).prod (Measure.count : Measure F))) := rfl

private lemma isAddHaarMeasure_count {G : Type*} [AddGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [Countable G] :
    Measure.IsAddHaarMeasure (Measure.count : Measure G) where
  map_add_left_eq_self g := by
    ext s hs
    rw [Measure.map_apply (measurable_const_add g) hs,
      Measure.count_apply (hs.preimage (measurable_const_add g)), Measure.count_apply hs]
    have heq : (g + ·) ⁻¹' s = (-g + ·) '' s := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨g + x, hx, by simp⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [heq]
    exact congrArg ENat.toENNReal ((add_right_injective (-g)).injOn.encard_image)
  open_pos U _ hne := by
    obtain ⟨x, hx⟩ := hne
    exact ne_of_gt <| lt_of_lt_of_le zero_lt_one <|
      (by simp : (1 : ℝ≥0∞) = Measure.count ({x} : Set G)).trans_le
        (measure_mono (Set.singleton_subset_iff.2 hx))
  lt_top_of_isCompact K hK := by
    rw [Measure.count_apply_finite K hK.finite_of_discrete]
    exact ENNReal.natCast_lt_top _

private lemma isAddHaarMeasure_prod {G H : Type*} [AddGroup G] [AddGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [MeasurableSpace G] [MeasurableSpace H]
    [MeasurableAdd G] [MeasurableAdd H]
    (μ : Measure G) (ν : Measure H)
    [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    [SigmaFinite ν] :
    Measure.IsAddHaarMeasure (μ.prod ν) where
  map_add_left_eq_self := by
    rintro ⟨g, h⟩
    have h1 : Measure.map (fun p : G × H ↦ (g + p.1, h + p.2)) (μ.prod ν) =
        (Measure.map (g + ·) μ).prod (Measure.map (h + ·) ν) :=
      (Measure.map_prod_map μ ν (measurable_const_add g) (measurable_const_add h)).symm
    change Measure.map (fun p : G × H ↦ (g + p.1, h + p.2)) (μ.prod ν) = μ.prod ν
    rw [h1, map_add_left_eq_self, map_add_left_eq_self]
  open_pos U hU hne := by
    obtain ⟨⟨x, y⟩, hxy⟩ := hne
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.1 hU x y hxy
    have hpos : 0 < (μ.prod ν) (u ×ˢ v) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hu.measure_pos μ ⟨x, hxu⟩).ne' (hv.measure_pos ν ⟨y, hyv⟩).ne'
    exact (lt_of_lt_of_le hpos (measure_mono huv)).ne'
  lt_top_of_isCompact K hK := by
    have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) :=
      fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    calc (μ.prod ν) K ≤ (μ.prod ν) ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) := measure_mono hsub
      _ = μ (Prod.fst '' K) * ν (Prod.snd '' K) := Measure.prod_prod _ _
      _ < ⊤ := ENNReal.mul_lt_top (hK.image continuous_fst).measure_lt_top
          (hK.image continuous_snd).measure_lt_top

end ModelEquiv

section ModelHaarInstances

variable {n m r : ℕ} {F : Type*}

instance instSigmaFiniteElemHaarMeasure [Countable F] [MeasurableSpace F]
    [MeasurableSingletonClass F] :
    SigmaFinite (elemHaarMeasure n m r F) := by
  dsimp [elemHaarMeasure]; infer_instance

instance instIsAddHaarMeasureElemHaarMeasure [AddCommGroup F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F] [MeasurableSpace F] [BorelSpace F] :
    Measure.IsAddHaarMeasure (elemHaarMeasure n m r F) := by
  dsimp [elemHaarMeasure]
  have : Measure.IsAddHaarMeasure (Measure.count : Measure (Fin r → ℤ)) := isAddHaarMeasure_count
  have : Measure.IsAddHaarMeasure (Measure.count : Measure F) := isAddHaarMeasure_count
  have : MeasurableAdd (Fin r → ℤ) :=
    ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩
  have : MeasurableAdd F :=
    ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩
  have : Measure.IsAddHaarMeasure
      ((Measure.count : Measure (Fin r → ℤ)).prod (Measure.count : Measure F)) :=
    isAddHaarMeasure_prod _ _
  have : Measure.IsAddHaarMeasure (volume : Measure (UnitAddTorus (Fin m))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  have : MeasurableAdd (UnitAddTorus (Fin m)) := inferInstance
  have : MeasurableAdd ((Fin r → ℤ) × F) :=
    ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩
  have : Measure.IsAddHaarMeasure
      ((volume : Measure (UnitAddTorus (Fin m))).prod
        ((Measure.count : Measure (Fin r → ℤ)).prod (Measure.count : Measure F))) :=
    isAddHaarMeasure_prod _ _
  have : MeasurableAdd (UnitAddTorus (Fin m) × (Fin r → ℤ) × F) :=
    ⟨fun c ↦ (measurable_const_add c.1 |>.comp measurable_fst).prodMk
      (measurable_const_add c.2 |>.comp measurable_snd),
     fun c ↦ (measurable_add_const c.1 |>.comp measurable_fst).prodMk
      (measurable_add_const c.2 |>.comp measurable_snd)⟩
  exact isAddHaarMeasure_prod _ _

end ModelHaarInstances

/-! ### Schwartz space `ElemLieSchwartz n m r F` and its Fréchet structure -/

/-- The Schwartz–Bruhat space on `ElemLieModel n m r F = ℝ^n × 𝕋^m × ℤ^r × F`. -/
structure ElemLieSchwartz (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] where
  /-- The underlying complex-valued function on `ElemLieModel n m r F`. -/
  toFun : ElemLieModel n m r F → ℂ
  /-- Smoothness on every connected component `(z, a)` lifted to `ℝ^n × ℝ^m`. -/
  smooth' : ∀ (z : Fin r → ℤ) (a : F),
    ContDiff ℝ ∞ (fun p : ContPart n m ↦ toFun (toContElem p z a))
  /-- Rapid polynomial decay of all derivatives in `(x, z)` uniformly in `(θ, a)`. -/
  decay' : ∀ k p : ℕ, ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin m)) (z : Fin r → ℤ) (a : F),
    elemWeight x z ^ k *
      ‖iteratedFDeriv ℝ p (fun q : ContPart n m ↦ toFun (toContElem q z a)) (x, θ)‖ ≤ C

namespace ElemLieSchwartz

section

variable {n m r : ℕ} {F : Type*}
  [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]

instance instFunLike : FunLike (ElemLieSchwartz n m r F) (ElemLieModel n m r F) ℂ where
  coe := ElemLieSchwartz.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : ElemLieSchwartz n m r F} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The lift of `ϕ : ElemLieSchwartz n m r F` at discrete index `(z, a)` to `ℝ^n × ℝ^m`. -/
def lift (ϕ : ElemLieSchwartz n m r F) (z : Fin r → ℤ) (a : F) : ContPart n m → ℂ :=
  fun p ↦ ϕ (toContElem p z a)

theorem lift_def (ϕ : ElemLieSchwartz n m r F) (z : Fin r → ℤ) (a : F) :
    ϕ.lift z a = fun p ↦ ϕ (toContElem p z a) := rfl

@[simp]
theorem lift_apply (ϕ : ElemLieSchwartz n m r F) (z : Fin r → ℤ) (a : F) (p : ContPart n m) :
    ϕ.lift z a p = ϕ (toContElem p z a) := rfl

theorem smooth_lift (ϕ : ElemLieSchwartz n m r F) (z : Fin r → ℤ) (a : F) :
    ContDiff ℝ ∞ (ϕ.lift z a) := ϕ.smooth' z a

theorem decay (ϕ : ElemLieSchwartz n m r F) (k p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin m))
      (z : Fin r → ℤ) (a : F),
      elemWeight x z ^ k * ‖iteratedFDeriv ℝ p (ϕ.lift z a) (x, θ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ϕ.decay' k p
  exact ⟨max C 0, le_max_right _ _, fun x θ z a ↦ (hC x θ z a).trans (le_max_left _ _)⟩

private lemma iteratedFDeriv_zero_const (p : ℕ) (q : ContPart n m) :
    iteratedFDeriv ℝ p (fun _ : ContPart n m ↦ (0 : ℂ)) q = 0 := by
  cases p with
  | zero => ext; simp
  | succ p' =>
    have h := iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ContPart n m) (Nat.succ_ne_zero p') (0 : ℂ)
    exact congrFun h q

instance instZero : Zero (ElemLieSchwartz n m r F) where
  zero :=
    { toFun := 0
      smooth' := fun _ _ ↦ contDiff_const
      decay' := fun _ p ↦ ⟨0, fun x θ _ _ ↦ by
        change elemWeight x _ ^ _ * ‖iteratedFDeriv ℝ p (fun _ : ContPart n m ↦ (0 : ℂ)) (x, θ)‖ ≤ 0
        rw [iteratedFDeriv_zero_const]; simp⟩ }

@[simp] theorem coe_zero : ((0 : ElemLieSchwartz n m r F) : ElemLieModel n m r F → ℂ) = 0 := rfl

@[simp] theorem zero_apply (g : ElemLieModel n m r F) : (0 : ElemLieSchwartz n m r F) g = 0 := rfl

instance instInhabited : Inhabited (ElemLieSchwartz n m r F) := ⟨0⟩

instance instAdd : Add (ElemLieSchwartz n m r F) where
  add f g :=
    { toFun := ⇑f + ⇑g
      smooth' := fun z a ↦ (f.smooth_lift z a).add (g.smooth_lift z a)
      decay' := fun k p ↦ by
        obtain ⟨C₁, _, hC₁⟩ := f.decay k p
        obtain ⟨C₂, _, hC₂⟩ := g.decay k p
        refine ⟨C₁ + C₂, fun x θ z a ↦ ?_⟩
        have hadd :
            iteratedFDeriv ℝ p (fun q : ContPart n m ↦ (⇑f + ⇑g) (toContElem q z a)) (x, θ) =
              iteratedFDeriv ℝ p (f.lift z a) (x, θ) + iteratedFDeriv ℝ p (g.lift z a) (x, θ) :=
          iteratedFDeriv_add_apply ((f.smooth_lift z a).contDiffAt.of_le (mod_cast le_top))
            ((g.smooth_lift z a).contDiffAt.of_le (mod_cast le_top))
        rw [hadd]
        calc elemWeight x z ^ k *
              ‖iteratedFDeriv ℝ p (f.lift z a) (x, θ) + iteratedFDeriv ℝ p (g.lift z a) (x, θ)‖
            ≤ elemWeight x z ^ k *
                (‖iteratedFDeriv ℝ p (f.lift z a) (x, θ)‖ +
                  ‖iteratedFDeriv ℝ p (g.lift z a) (x, θ)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (elemWeight_nonneg x z) k)
          _ = elemWeight x z ^ k * ‖iteratedFDeriv ℝ p (f.lift z a) (x, θ)‖ +
                elemWeight x z ^ k * ‖iteratedFDeriv ℝ p (g.lift z a) (x, θ)‖ := mul_add _ _ _
          _ ≤ C₁ + C₂ := add_le_add (hC₁ x θ z a) (hC₂ x θ z a) }

@[simp] theorem coe_add (f g : ElemLieSchwartz n m r F) :
    (⇑(f + g) : ElemLieModel n m r F → ℂ) = ⇑f + ⇑g := rfl

@[simp] theorem add_apply (f g : ElemLieSchwartz n m r F) (x : ElemLieModel n m r F) :
    (f + g) x = f x + g x := rfl

instance instNeg : Neg (ElemLieSchwartz n m r F) where
  neg f :=
    { toFun := -⇑f
      smooth' := fun z a ↦ (f.smooth_lift z a).neg
      decay' := fun k p ↦ by
        obtain ⟨C, _, hC⟩ := f.decay k p
        refine ⟨C, fun x θ z a ↦ ?_⟩
        have hneg : iteratedFDeriv ℝ p (fun q : ContPart n m ↦ (-⇑f) (toContElem q z a)) (x, θ) =
            -iteratedFDeriv ℝ p (f.lift z a) (x, θ) :=
          iteratedFDeriv_neg_apply (i := p) (f := f.lift z a) (x := (x, θ))
        rw [hneg, norm_neg]; exact hC x θ z a }

@[simp] theorem coe_neg (f : ElemLieSchwartz n m r F) :
    (⇑(-f) : ElemLieModel n m r F → ℂ) = -⇑f := rfl

@[simp] theorem neg_apply (f : ElemLieSchwartz n m r F) (x : ElemLieModel n m r F) :
    (-f) x = -(f x) := rfl

instance instSub : Sub (ElemLieSchwartz n m r F) where
  sub f g :=
    { toFun := ⇑f - ⇑g
      smooth' := fun z a ↦ (f.smooth_lift z a).sub (g.smooth_lift z a)
      decay' := fun k p ↦ by
        obtain ⟨C, hC⟩ := (f + -g).decay' k p
        refine ⟨C, fun x θ z a ↦ ?_⟩
        have hEq : (fun q : ContPart n m ↦ (⇑f - ⇑g) (toContElem q z a)) =
            fun q ↦ (f + -g) (toContElem q z a) := funext fun q ↦ sub_eq_add_neg _ _
        rw [hEq]; exact hC x θ z a }

@[simp] theorem coe_sub (f g : ElemLieSchwartz n m r F) :
    (⇑(f - g) : ElemLieModel n m r F → ℂ) = ⇑f - ⇑g := rfl

@[simp] theorem sub_apply (f g : ElemLieSchwartz n m r F) (x : ElemLieModel n m r F) :
    (f - g) x = f x - g x := rfl

instance instSMulComplex : SMul ℂ (ElemLieSchwartz n m r F) where
  smul c f :=
    { toFun := c • ⇑f
      smooth' := fun z a ↦ (f.smooth_lift z a).const_smul c
      decay' := fun k p ↦ by
        obtain ⟨C, _, hC⟩ := f.decay k p
        refine ⟨‖c‖ * C, fun x θ z a ↦ ?_⟩
        have hsmul :
            iteratedFDeriv ℝ p (fun q : ContPart n m ↦ (c • ⇑f) (toContElem q z a)) (x, θ) =
              c • iteratedFDeriv ℝ p (f.lift z a) (x, θ) :=
          iteratedFDeriv_const_smul_apply
            ((f.smooth_lift z a).contDiffAt.of_le (mod_cast le_top))
        rw [hsmul, norm_smul, ← mul_assoc, mul_comm (elemWeight x z ^ k) ‖c‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC x θ z a) (norm_nonneg c) }

instance instSMulReal : SMul ℝ (ElemLieSchwartz n m r F) where
  smul c f := (c : ℂ) • f

@[simp] theorem coe_smul (c : ℂ) (f : ElemLieSchwartz n m r F) :
    (⇑(c • f) : ElemLieModel n m r F → ℂ) = c • ⇑f := rfl

@[simp] theorem smul_apply (c : ℂ) (f : ElemLieSchwartz n m r F) (x : ElemLieModel n m r F) :
    (c • f) x = c * f x := rfl

@[simp] theorem real_smul_apply (c : ℝ) (f : ElemLieSchwartz n m r F) (x : ElemLieModel n m r F) :
    (c • f) x = (c : ℂ) * f x := rfl

instance instAddCommGroup : AddCommGroup (ElemLieSchwartz n m r F) where
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  nsmul k f := (k : ℂ) • f
  nsmul_zero f := ext fun x ↦ by change (((0 : ℕ) : ℂ) * f x) = 0; simp
  nsmul_succ k f := ext fun x ↦ by
    change (((k + 1 : ℕ) : ℂ) * f x) = ((k : ℂ) * f x) + f x; push_cast; ring
  zsmul k f := (k : ℂ) • f
  zsmul_zero' f := ext fun x ↦ by change (((0 : ℤ) : ℂ) * f x) = 0; simp
  zsmul_succ' k f := ext fun x ↦ by
    change (((((k : ℤ) + 1 : ℤ) : ℂ) * f x)) = (((k : ℤ) : ℂ) * f x) + f x; push_cast; ring
  zsmul_neg' k f := ext fun x ↦ by
    change ((Int.negSucc k : ℂ) * f x) = -(((k.succ : ℤ) : ℂ) * f x)
    rw [Int.cast_negSucc]; push_cast; ring
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)

instance instModuleComplex : Module ℂ (ElemLieSchwartz n m r F) :=
  DFunLike.coe_injective.module ℂ
    { toFun := fun f ↦ (f : ElemLieModel n m r F → ℂ)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (ElemLieSchwartz n m r F) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun f ↦ (f : ElemLieModel n m r F → ℂ)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun c f ↦ by ext x; simp [Complex.real_smul])

instance instIsScalarTower : IsScalarTower ℝ ℂ (ElemLieSchwartz n m r F) where
  smul_assoc r c f := by ext x; simp [Complex.real_smul, mul_assoc]

/-! #### Seminorms and locally convex topology -/

/-- The `(k, p)` Schwartz seminorm on `ElemLieSchwartz n m r F` (over `𝕜 = ℝ` or `ℂ`). -/
def seminorm (𝕜 : Type*) [NormedField 𝕜] [Module 𝕜 (ElemLieSchwartz n m r F)]
    (hsmul_norm : ∀ (c : 𝕜) (f : ElemLieSchwartz n m r F) (p : ℕ) (z : Fin r → ℤ) (a : F)
      (q : ContPart n m),
      ‖iteratedFDeriv ℝ p ((c • f).lift z a) q‖ = ‖c‖ * ‖iteratedFDeriv ℝ p (f.lift z a) q‖)
    (k p : ℕ) : Seminorm 𝕜 (ElemLieSchwartz n m r F) where
  toFun ϕ :=
    sSup (Set.range fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        (Fin r → ℤ) × F ↦
      elemWeight q.1 q.2.2.1 ^ k * ‖iteratedFDeriv ℝ p (ϕ.lift q.2.2.1 q.2.2.2) (q.1, q.2.1)‖)
  map_zero' := by
    have hEq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin r → ℤ) × F ↦
        elemWeight q.1 q.2.2.1 ^ k *
          ‖iteratedFDeriv ℝ p ((0 : ElemLieSchwartz n m r F).lift q.2.2.1 q.2.2.2) (q.1, q.2.1)‖) =
        fun _ ↦ (0 : ℝ) := by
      funext q
      change elemWeight q.1 q.2.2.1 ^ k *
        ‖iteratedFDeriv ℝ p (fun _ : ContPart n m ↦ (0 : ℂ)) (q.1, q.2.1)‖ = 0
      rw [iteratedFDeriv_zero_const]; simp
    rw [hEq]
    by_cases hne : Nonempty F
    · have : Nonempty (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin r → ℤ) × F) :=
        ⟨(0, 0, 0, Classical.arbitrary F)⟩
      rw [Set.range_const, csSup_singleton]
    · have : IsEmpty (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin r → ℤ) × F) :=
        ⟨fun q ↦ hne ⟨q.2.2.2⟩⟩
      rw [Set.range_eq_empty, Real.sSup_empty]
  add_le' f g := by
    by_cases hne : Nonempty F
    · have : Nonempty (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin r → ℤ) × F) :=
        ⟨(0, 0, 0, Classical.arbitrary F)⟩
      obtain ⟨Cf, _, hCf⟩ := f.decay k p
      obtain ⟨Cg, _, hCg⟩ := g.decay k p
      have hbf : BddAbove (Set.range fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
          (Fin r → ℤ) × F ↦
          elemWeight q.1 q.2.2.1 ^ k *
            ‖iteratedFDeriv ℝ p (f.lift q.2.2.1 q.2.2.2) (q.1, q.2.1)‖) :=
        ⟨Cf, by rintro _ ⟨q, rfl⟩; exact hCf q.1 q.2.1 q.2.2.1 q.2.2.2⟩
      have hbg : BddAbove (Set.range fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
          (Fin r → ℤ) × F ↦
          elemWeight q.1 q.2.2.1 ^ k *
            ‖iteratedFDeriv ℝ p (g.lift q.2.2.1 q.2.2.2) (q.1, q.2.1)‖) :=
        ⟨Cg, by rintro _ ⟨q, rfl⟩; exact hCg q.1 q.2.1 q.2.2.1 q.2.2.2⟩
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨⟨x, θ, z, a⟩, rfl⟩
      have hadd : iteratedFDeriv ℝ p ((f + g).lift z a) (x, θ) =
          iteratedFDeriv ℝ p (f.lift z a) (x, θ) + iteratedFDeriv ℝ p (g.lift z a) (x, θ) :=
        iteratedFDeriv_add_apply ((f.smooth_lift z a).contDiffAt.of_le (mod_cast le_top))
          ((g.smooth_lift z a).contDiffAt.of_le (mod_cast le_top))
      change elemWeight x z ^ k * ‖iteratedFDeriv ℝ p ((f + g).lift z a) (x, θ)‖ ≤ _
      rw [hadd]
      calc elemWeight x z ^ k *
            ‖iteratedFDeriv ℝ p (f.lift z a) (x, θ) + iteratedFDeriv ℝ p (g.lift z a) (x, θ)‖
          ≤ elemWeight x z ^ k * ‖iteratedFDeriv ℝ p (f.lift z a) (x, θ)‖ +
              elemWeight x z ^ k * ‖iteratedFDeriv ℝ p (g.lift z a) (x, θ)‖ := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
              (pow_nonneg (elemWeight_nonneg x z) k)
        _ ≤ _ := add_le_add (le_csSup hbf ⟨(x, θ, z, a), rfl⟩)
            (le_csSup hbg ⟨(x, θ, z, a), rfl⟩)
    · have : IsEmpty (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin r → ℤ) × F) :=
        ⟨fun q ↦ hne ⟨q.2.2.2⟩⟩
      simp [Set.range_eq_empty]
  neg' f := by
    congr 1; congr 1; funext ⟨x, θ, z, a⟩
    change elemWeight x z ^ k * ‖iteratedFDeriv ℝ p ((-f).lift z a) (x, θ)‖ =
      elemWeight x z ^ k * ‖iteratedFDeriv ℝ p (f.lift z a) (x, θ)‖
    have hneg : iteratedFDeriv ℝ p ((-f).lift z a) (x, θ) =
        -iteratedFDeriv ℝ p (f.lift z a) (x, θ) :=
      iteratedFDeriv_neg_apply (i := p) (f := f.lift z a) (x := (x, θ))
    rw [hneg, norm_neg]
  smul' c f := by
    by_cases hne : Nonempty F
    · have : Nonempty (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin r → ℤ) × F) :=
        ⟨(0, 0, 0, Classical.arbitrary F)⟩
      have hrange :
          Set.range (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
              (Fin r → ℤ) × F ↦
            elemWeight q.1 q.2.2.1 ^ k *
              ‖iteratedFDeriv ℝ p ((c • f).lift q.2.2.1 q.2.2.2) (q.1, q.2.1)‖) =
            (‖c‖ * ·) '' Set.range (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
              (Fin r → ℤ) × F ↦
              elemWeight q.1 q.2.2.1 ^ k *
                ‖iteratedFDeriv ℝ p (f.lift q.2.2.1 q.2.2.2) (q.1, q.2.1)‖) := by
        ext y; simp only [Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨⟨x, θ, z, a⟩, rfl⟩
          refine ⟨elemWeight x z ^ k * ‖iteratedFDeriv ℝ p (f.lift z a) (x, θ)‖,
            ⟨(x, θ, z, a), rfl⟩, ?_⟩
          rw [hsmul_norm]; ring
        · rintro ⟨_, ⟨⟨x, θ, z, a⟩, rfl⟩, rfl⟩
          refine ⟨(x, θ, z, a), ?_⟩
          rw [hsmul_norm]; ring
      rw [hrange]
      exact Real.sSup_smul_of_nonneg (norm_nonneg c) _
    · have : IsEmpty (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin r → ℤ) × F) :=
        ⟨fun q ↦ hne ⟨q.2.2.2⟩⟩
      simp [Set.range_eq_empty]

/-- Complex `(k, p)` Schwartz seminorm on `ElemLieSchwartz n m r F`. -/
def cSeminorm (k p : ℕ) : Seminorm ℂ (ElemLieSchwartz n m r F) :=
  seminorm ℂ (fun c f p z a q ↦ by
    have hsmul : iteratedFDeriv ℝ p ((c • f).lift z a) q = c • iteratedFDeriv ℝ p (f.lift z a) q :=
      iteratedFDeriv_const_smul_apply ((f.smooth_lift z a).contDiffAt.of_le (mod_cast le_top))
    rw [hsmul, norm_smul]) k p

/-- Real `(k, p)` Schwartz seminorm on `ElemLieSchwartz n m r F`
(with the same underlying values). -/
def rSeminorm (k p : ℕ) : Seminorm ℝ (ElemLieSchwartz n m r F) :=
  seminorm ℝ (fun c f p z a q ↦ by
    have hsmul : iteratedFDeriv ℝ p ((c • f).lift z a) q =
        (c : ℂ) • iteratedFDeriv ℝ p (f.lift z a) q :=
      iteratedFDeriv_const_smul_apply ((f.smooth_lift z a).contDiffAt.of_le (mod_cast le_top))
    rw [hsmul, norm_smul, Complex.norm_real]) k p

@[simp]
theorem rSeminorm_apply (k p : ℕ) (ϕ : ElemLieSchwartz n m r F) :
    rSeminorm k p ϕ = cSeminorm k p ϕ := rfl

theorem le_seminorm (ϕ : ElemLieSchwartz n m r F) (k p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin m))
    (z : Fin r → ℤ) (a : F) :
    elemWeight x z ^ k * ‖iteratedFDeriv ℝ p (ϕ.lift z a) (x, θ)‖ ≤ cSeminorm k p ϕ := by
  obtain ⟨C, _, hC⟩ := ϕ.decay k p
  have hbdd : BddAbove (Set.range fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      (Fin r → ℤ) × F ↦
      elemWeight q.1 q.2.2.1 ^ k * ‖iteratedFDeriv ℝ p (ϕ.lift q.2.2.1 q.2.2.2) (q.1, q.2.1)‖) :=
    ⟨C, by rintro _ ⟨q, rfl⟩; exact hC q.1 q.2.1 q.2.2.1 q.2.2.2⟩
  exact le_csSup hbdd ⟨(x, θ, z, a), rfl⟩

theorem seminorm_le_bound (ϕ : ElemLieSchwartz n m r F) (k p : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin m))
      (z : Fin r → ℤ) (a : F),
      elemWeight x z ^ k * ‖iteratedFDeriv ℝ p (ϕ.lift z a) (x, θ)‖ ≤ C) :
    cSeminorm k p ϕ ≤ C := by
  by_cases hne : Nonempty F
  · have : Nonempty (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin r → ℤ) × F) :=
      ⟨(0, 0, 0, Classical.arbitrary F)⟩
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩; exact h q.1 q.2.1 q.2.2.1 q.2.2.2
  · have : IsEmpty (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin r → ℤ) × F) :=
      ⟨fun q ↦ hne ⟨q.2.2.2⟩⟩
    change sSup (Set.range _) ≤ C
    rw [Set.range_eq_empty, Real.sSup_empty]; exact hC

theorem norm_apply_le_seminorm (ϕ : ElemLieSchwartz n m r F) (k : ℕ)
    (g : ElemLieModel n m r F) :
    elemWeight g.1 g.2.2.1 ^ k * ‖ϕ g‖ ≤ cSeminorm k 0 ϕ := by
  rcases g with ⟨x, t, z, a⟩
  choose θ hθ using fun i : Fin m ↦ QuotientAddGroup.mk_surjective (t i)
  let θE : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm θ
  have hEq : toContElem (x, θE) z a = (x, t, z, a) := by
    ext i
    · rfl
    · exact hθ i
    · rfl
    · rfl
  have h0 := ϕ.le_seminorm k 0 x θE z a
  rwa [norm_iteratedFDeriv_zero, lift_apply, hEq] at h0

end

end ElemLieSchwartz

/-- The countable family of complex Schwartz seminorms indexed by `ℕ × ℕ`. -/
def elemSchwartzSeminorm (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] :
    SeminormFamily ℂ (ElemLieSchwartz n m r F) (ℕ × ℕ) :=
  fun kn ↦ ElemLieSchwartz.cSeminorm kn.1 kn.2

@[simp]
theorem elemSchwartzSeminorm_apply {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    (kn : ℕ × ℕ) (ϕ : ElemLieSchwartz n m r F) :
    elemSchwartzSeminorm n m r F kn ϕ = ElemLieSchwartz.cSeminorm kn.1 kn.2 ϕ :=
  rfl

/-- The countable family of real Schwartz seminorms indexed by `ℕ × ℕ`. -/
def elemSchwartzRealSeminorm (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] :
    SeminormFamily ℝ (ElemLieSchwartz n m r F) (ℕ × ℕ) :=
  fun kn ↦ ElemLieSchwartz.rSeminorm kn.1 kn.2

@[simp]
theorem elemSchwartzRealSeminorm_apply {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    (kn : ℕ × ℕ) (ϕ : ElemLieSchwartz n m r F) :
    elemSchwartzRealSeminorm n m r F kn ϕ = ElemLieSchwartz.rSeminorm kn.1 kn.2 ϕ :=
  rfl

namespace ElemLieSchwartz

section

variable {n m r : ℕ} {F : Type*}
  [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]

instance instTopologicalSpace : TopologicalSpace (ElemLieSchwartz n m r F) :=
  (elemSchwartzSeminorm n m r F).moduleFilterBasis.topology'

instance instContinuousSMul : ContinuousSMul ℂ (ElemLieSchwartz n m r F) :=
  (elemSchwartzSeminorm n m r F).moduleFilterBasis.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (ElemLieSchwartz n m r F) := by
  refine ⟨?_⟩
  have h : (fun p : ℝ × ElemLieSchwartz n m r F ↦ p.1 • p.2) = fun p ↦ ((p.1 : ℂ) • p.2) := rfl
  rw [h]
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ElemLieSchwartz n m r F) :=
  (elemSchwartzSeminorm n m r F).addGroupFilterBasis.isTopologicalAddGroup

instance instUniformSpace : UniformSpace (ElemLieSchwartz n m r F) :=
  fast_instance% (elemSchwartzSeminorm n m r F).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (ElemLieSchwartz n m r F) :=
  (elemSchwartzSeminorm n m r F).addGroupFilterBasis.isUniformAddGroup

end

end ElemLieSchwartz

/-- The topology on `ElemLieSchwartz n m r F` is generated by `elemSchwartzSeminorm`. -/
theorem elemSchwartz_withSeminorms {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] :
    WithSeminorms (elemSchwartzSeminorm n m r F) := ⟨rfl⟩

/-- The topology on `ElemLieSchwartz n m r F` is also generated by the real seminorms. -/
theorem elemSchwartz_real_withSeminorms {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] :
    WithSeminorms (elemSchwartzRealSeminorm n m r F) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1
    (elemSchwartz_withSeminorms (n := n) (m := m) (r := r) (F := F))]
  rfl

namespace ElemLieSchwartz

section

variable {n m r : ℕ} {F : Type*}
  [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]

instance instFirstCountableTopology : FirstCountableTopology (ElemLieSchwartz n m r F) :=
  (elemSchwartz_withSeminorms (n := n) (m := m) (r := r) (F := F)).firstCountableTopology

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ElemLieSchwartz n m r F) :=
  (elemSchwartz_real_withSeminorms (n := n) (m := m) (r := r) (F := F)).toLocallyConvexSpace

/-! #### Completeness, T2, Fréchet structure, and webbedness -/

private def weightedDerivBCF (k p : ℕ) (ϕ : ElemLieSchwartz n m r F) :
    (ContPart n m × (Fin r → ℤ) × F) →ᵇ
      ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ ContPart n m) ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun q ↦ elemWeight q.1.1 q.2.1 ^ k • iteratedFDeriv ℝ p (ϕ.lift q.2.1 q.2.2) q.1,
      continuous_prod_of_discrete_right.2 fun ⟨z, a⟩ ↦ by
        have hw : Continuous fun q : ContPart n m ↦ elemWeight q.1 z ^ k :=
          ((continuous_const.add (continuous_norm.comp continuous_fst)).add continuous_const).pow k
        exact hw.smul ((ϕ.smooth_lift z a).continuous_iteratedFDeriv (mod_cast le_top))⟩
    (2 * cSeminorm k p ϕ) fun q₁ q₂ ↦ by
      rw [dist_eq_norm]
      have hpt : ∀ q : ContPart n m × (Fin r → ℤ) × F,
          ‖elemWeight q.1.1 q.2.1 ^ k • iteratedFDeriv ℝ p (ϕ.lift q.2.1 q.2.2) q.1‖ ≤
            cSeminorm k p ϕ := fun ⟨⟨x, θ⟩, z, a⟩ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (elemWeight_nonneg x z) k)]
        exact ϕ.le_seminorm k p x θ z a
      change ‖elemWeight q₁.1.1 q₁.2.1 ^ k • iteratedFDeriv ℝ p (ϕ.lift q₁.2.1 q₁.2.2) q₁.1 -
          elemWeight q₂.1.1 q₂.2.1 ^ k • iteratedFDeriv ℝ p (ϕ.lift q₂.2.1 q₂.2.2) q₂.1‖ ≤ _
      exact (norm_sub_le _ _).trans (by linarith [hpt q₁, hpt q₂])

private theorem norm_weightedDerivBCF (k p : ℕ) (ϕ : ElemLieSchwartz n m r F) :
    ‖weightedDerivBCF k p ϕ‖ = cSeminorm k p ϕ := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
    rintro ⟨⟨x, θ⟩, z, a⟩
    change ‖elemWeight x z ^ k • iteratedFDeriv ℝ p (ϕ.lift z a) (x, θ)‖ ≤ cSeminorm k p ϕ
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (elemWeight_nonneg x z) k)]
    exact ϕ.le_seminorm k p x θ z a
  · refine ϕ.seminorm_le_bound k p (norm_nonneg (weightedDerivBCF k p ϕ)) fun x θ z a ↦ ?_
    simpa [weightedDerivBCF, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (elemWeight_nonneg x z) k)] using
      (weightedDerivBCF k p ϕ).norm_coe_le_norm ((x, θ), z, a)

private def weightedDerivPiLM :
    ElemLieSchwartz n m r F →ₗ[ℝ]
      ∀ kn : ℕ × ℕ, (ContPart n m × (Fin r → ℤ) × F) →ᵇ
        ContinuousMultilinearMap ℝ (fun _ : Fin kn.2 ↦ ContPart n m) ℂ where
  toFun ϕ kn := weightedDerivBCF kn.1 kn.2 ϕ
  map_add' f g := funext fun ⟨k, p⟩ ↦ by
    ext ⟨⟨x, θ⟩, z, a⟩ v
    have hadd := iteratedFDeriv_add_apply ((f.smooth_lift z a).contDiffAt.of_le (mod_cast le_top))
      ((g.smooth_lift z a).contDiffAt.of_le (mod_cast le_top)) (x := (x, θ)) (i := p)
    change (elemWeight x z ^ k • iteratedFDeriv ℝ p ((f + g).lift z a) (x, θ)) v =
      (elemWeight x z ^ k • iteratedFDeriv ℝ p (f.lift z a) (x, θ)) v +
      (elemWeight x z ^ k • iteratedFDeriv ℝ p (g.lift z a) (x, θ)) v
    rw [show (f + g).lift z a = f.lift z a + g.lift z a from rfl, hadd, smul_add, _root_.add_apply]
  map_smul' c f := funext fun ⟨k, p⟩ ↦ by
    ext ⟨⟨x, θ⟩, z, a⟩ v
    have hsmul := iteratedFDeriv_const_smul_apply
      ((f.smooth_lift z a).contDiffAt.of_le (mod_cast le_top)) (a := (c : ℂ)) (x := (x, θ)) (i := p)
    change (elemWeight x z ^ k • iteratedFDeriv ℝ p ((c • f).lift z a) (x, θ)) v =
      c • (elemWeight x z ^ k • iteratedFDeriv ℝ p (f.lift z a) (x, θ)) v
    rw [show (c • f).lift z a = (c : ℂ) • f.lift z a from rfl, hsmul, smul_comm, _root_.smul_apply]
    simp [Complex.real_smul]

private theorem isUniformInducing_weightedDerivPiLM :
    IsUniformInducing (weightedDerivPiLM (n := n) (m := m) (r := r) (F := F)) := by
  have hind := elemSchwartz_real_withSeminorms (n := n) (m := m) (r := r) (F := F)
  rw [isUniformInducing_iff_uniformSpace]; apply UniformSpace.ext
  change Filter.comap (Prod.map weightedDerivPiLM weightedDerivPiLM)
    (𝓤 (∀ kn : ℕ × ℕ, (ContPart n m × (Fin r → ℤ) × F) →ᵇ
      ContinuousMultilinearMap ℝ (fun _ : Fin kn.2 ↦ ContPart n m) ℂ)) =
    𝓤 (ElemLieSchwartz n m r F)
  rw [Pi.uniformity, Filter.comap_iInf, uniformity_eq_comap_nhds_zero,
    (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hind, Filter.comap_iInf]
  refine iInf_congr fun ⟨k, p⟩ ↦ ?_
  rw [Filter.comap_comap, Filter.comap_comap]
  have hunif_bcf : 𝓤 ((ContPart n m × (Fin r → ℤ) × F) →ᵇ
      ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ ContPart n m) ℂ) =
      (𝓝 (0 : ℝ)).comap (fun q ↦ ‖q.2 - q.1‖) := by
    have hb1 := Metric.uniformity_basis_dist
      (α := (ContPart n m × (Fin r → ℤ) × F) →ᵇ
        ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ ContPart n m) ℂ)
    have hb2 := (Metric.nhds_basis_ball (x := (0 : ℝ))).comap
      (fun q : ((ContPart n m × (Fin r → ℤ) × F) →ᵇ
        ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ ContPart n m) ℂ) × _ ↦ ‖q.2 - q.1‖)
    rw [hb1.eq_biInf, hb2.eq_biInf]
    refine iInf_congr fun ε ↦ iInf_congr fun _ ↦ congrArg Filter.principal ?_
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball]
    rw [dist_comm u v, dist_eq_norm, dist_zero_right, norm_norm]
  rw [hunif_bcf, Filter.comap_comap]
  congr 1; funext ⟨f, g⟩
  change ‖weightedDerivBCF k p g - weightedDerivBCF k p f‖ = rSeminorm k p (g - f)
  have hsub : weightedDerivBCF k p g - weightedDerivBCF k p f =
      weightedDerivBCF k p (g - f) :=
    (congrFun (map_sub weightedDerivPiLM g f) (k, p)).symm
  rw [hsub, norm_weightedDerivBCF]; rfl

instance instT2Space : T2Space (ElemLieSchwartz n m r F) := by
  have h00_cont :
      Continuous (fun ϕ : ElemLieSchwartz n m r F ↦ (ϕ : ElemLieModel n m r F → ℂ)) := by
    refine continuous_pi fun g ↦ ?_
    rcases g with ⟨x, t, z, a⟩
    choose θ hθ using fun i : Fin m ↦ QuotientAddGroup.mk_surjective (t i)
    let θE : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm θ
    have hEq : toContElem (x, θE) z a = (x, t, z, a) := by
      ext i
      · rfl
      · exact hθ i
      · rfl
      · rfl
    have heval : (fun ϕ : ElemLieSchwartz n m r F ↦ ϕ (x, t, z, a)) =
        fun ϕ ↦ (continuousMultilinearCurryFin0 ℝ (ContPart n m) ℂ)
          ((weightedDerivPiLM ϕ (0, 0)) ((x, θE), z, a)) := by
      funext ϕ
      simp [weightedDerivPiLM, weightedDerivBCF, lift, hEq]
    rw [heval]
    have hev_cont : Continuous (fun f : (ContPart n m × (Fin r → ℤ) × F) →ᵇ
        ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ ContPart n m) ℂ ↦ f ((x, θE), z, a)) :=
      (BoundedContinuousFunction.evalCLM ℝ ((x, θE), z, a)).continuous
    exact (continuousMultilinearCurryFin0 ℝ (ContPart n m) ℂ).continuous.comp
      (hev_cont.comp ((continuous_apply (0, 0)).comp
        isUniformInducing_weightedDerivPiLM.uniformContinuous.continuous))
  exact T2Space.of_injective_continuous DFunLike.coe_injective h00_cont

/-- `ElemLieSchwartz n m r F` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace (ElemLieSchwartz n m r F) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  have huni := isUniformInducing_weightedDerivPiLM (n := n) (m := m) (r := r) (F := F)
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hunif (k p : ℕ) :
      TendstoUniformly (fun ϕ : ElemLieSchwartz n m r F ↦ ⇑(weightedDerivBCF k p ϕ)) (g (k, p)) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg (k, p))
  have hderiv (p : ℕ) (z : Fin r → ℤ) (a : F) :
      TendstoUniformly (fun ϕ : ElemLieSchwartz n m r F ↦ iteratedFDeriv ℝ p (ϕ.lift z a))
        (fun q ↦ g (0, p) (q, z, a)) l := by
    have h0 := (hunif 0 p).comp (fun q : ContPart n m ↦ (q, z, a))
    exact (tendstoUniformly_congr (Eventually.of_forall fun ϕ ↦ by
      ext q v; change (elemWeight q.1 z ^ 0 • iteratedFDeriv ℝ p (ϕ.lift z a) q) v = _; simp)).1 h0
  let hSlice (z : Fin r → ℤ) (a : F) : ContPart n m → ℂ :=
    fun q ↦ (g (0, 0) (q, z, a)).curry0
  have hlim (z : Fin r → ℤ) (a : F) (q : ContPart n m) :
      Tendsto (fun ϕ : ElemLieSchwartz n m r F ↦ ϕ.lift z a q) l (𝓝 (hSlice z a q)) := by
    simpa [Function.comp_def, hSlice] using
      ((continuousMultilinearCurryFin0 ℝ (ContPart n m) ℂ).continuous.tendsto _).comp
        ((hderiv 0 z a).tendsto_at q)
  have hper (x : EuclideanSpace ℝ (Fin n)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin m))
      (z : Fin r → ℤ) (a : F)
      (hθ : (fun i ↦ (θ₁ i : UnitAddCircle)) = fun i ↦ (θ₂ i : UnitAddCircle)) :
      hSlice z a (x, θ₁) = hSlice z a (x, θ₂) := by
    have heq : (fun ϕ : ElemLieSchwartz n m r F ↦ ϕ.lift z a (x, θ₁)) =
        fun ϕ ↦ ϕ.lift z a (x, θ₂) := by
      funext ϕ; simp [lift, toContElem, hθ]
    exact tendsto_nhds_unique (hlim z a (x, θ₁)) (heq ▸ hlim z a (x, θ₂))
  let hFun : ElemLieModel n m r F → ℂ := fun ⟨x, t, z, a⟩ ↦
    hSlice z a (x, (EuclideanSpace.equiv (Fin m) ℝ).symm
      (fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (t i) : ℝ)))
  have hFun_lift (z : Fin r → ℤ) (a : F) :
      (fun q : ContPart n m ↦ hFun (toContElem q z a)) = hSlice z a := by
    funext ⟨x, θ⟩
    refine hper x _ θ z a ?_
    ext i; simp
  have hp (z : Fin r → ℤ) (a : F) :
      HasFTaylorSeriesUpTo (⊤ : ℕ∞) (hSlice z a) fun q p ↦ g (0, p) (q, z, a) :=
    .of_tendstoLocallyUniformly (fun ϕ ↦ (ϕ.smooth_lift z a).ftaylorSeries)
      (fun p _ ↦ (hderiv p z a).tendstoLocallyUniformly) (hlim z a)
  have hweight (k p : ℕ) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin m))
      (z : Fin r → ℤ) (a : F) :
      elemWeight x z ^ k • iteratedFDeriv ℝ p (hSlice z a) (x, θ) = g (k, p) ((x, θ), z, a) := by
    rw [← (hp z a).eq_iteratedFDeriv (mod_cast le_top) (x, θ)]
    exact tendsto_nhds_unique (((hderiv p z a).tendsto_at (x, θ)).const_smul (elemWeight x z ^ k))
      ((hunif k p).tendsto_at ((x, θ), z, a))
  let ϕ₀ : ElemLieSchwartz n m r F :=
    { toFun := hFun
      smooth' := fun z a ↦ by rw [hFun_lift z a]; exact (hp z a).contDiff
      decay' := fun k p ↦ ⟨‖g (k, p)‖, fun x θ z a ↦ by
        have hle := (g (k, p)).norm_coe_le_norm ((x, θ), z, a)
        have hlift : (fun q : ContPart n m ↦ hFun (toContElem q z a)) = hSlice z a :=
          hFun_lift z a
        rw [hlift]
        rwa [← hweight k p x θ z a, norm_smul,
          Real.norm_of_nonneg (pow_nonneg (elemWeight_nonneg x z) k)] at hle⟩ }
  have hϕ₀ : weightedDerivPiLM ϕ₀ = g := funext fun ⟨k, p⟩ ↦ by
    ext ⟨⟨x, θ⟩, z, a⟩ : 1
    change elemWeight x z ^ k • iteratedFDeriv ℝ p (ϕ₀.lift z a) (x, θ) = g (k, p) ((x, θ), z, a)
    have hlift : ϕ₀.lift z a = hSlice z a := hFun_lift z a
    rw [hlift]
    exact hweight k p x θ z a
  exact ⟨ϕ₀, huni.isInducing.tendsto_nhds_iff.2 (hϕ₀ ▸ hg)⟩

/-- `ElemLieSchwartz n m r F` is a complex Fréchet space. -/
instance instIsFrechetSpace : IsFrechetSpace ℂ (ElemLieSchwartz n m r F) :=
  IsFrechetSpace.of_withSeminorms (elemSchwartz_withSeminorms (n := n) (m := m) (r := r) (F := F))

/-- `ElemLieSchwartz n m r F` is a Baire space. -/
instance instBaireSpace : BaireSpace (ElemLieSchwartz n m r F) :=
  IsFrechetSpace.baireSpace (𝕜 := ℂ)

/-- `ElemLieSchwartz n m r F` is a webbed space over `ℂ`. -/
instance instWebbedSpace : WebbedSpace ℂ (ElemLieSchwartz n m r F) :=
  WebbedSpace.of_complete_firstCountable_polynormable (𝕜 := ℂ)

/-! #### Continuous linear map constructor -/

/-- Construct a continuous `ℂ`-linear map between `ElemLieSchwartz` spaces from a linear action on
functions, smoothness, and finite-sup seminorm estimates. -/
def mkCLM {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (A : ElemLieSchwartz n₁ m₁ r₁ F₁ → ElemLieModel n₂ m₂ r₂ F₂ → ℂ)
    (hadd : ∀ f g x, A (f + g) x = A f x + A g x)
    (hsmul : ∀ (c : ℂ) f x, A (c • f) x = c * A f x)
    (hsmooth : ∀ f z a, ContDiff ℝ ∞ (fun q : ContPart n₂ m₂ ↦ A f (toContElem q z a)))
    (hbound : ∀ kn : ℕ × ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (f : ElemLieSchwartz n₁ m₁ r₁ F₁) (x : EuclideanSpace ℝ (Fin n₂))
        (θ : EuclideanSpace ℝ (Fin m₂)) (z : Fin r₂ → ℤ) (a : F₂),
        elemWeight x z ^ kn.1 *
          ‖iteratedFDeriv ℝ kn.2 (fun q : ContPart n₂ m₂ ↦ A f (toContElem q z a)) (x, θ)‖ ≤
          C * (s.sup (elemSchwartzSeminorm n₁ m₁ r₁ F₁)) f) :
    ElemLieSchwartz n₁ m₁ r₁ F₁ →L[ℂ] ElemLieSchwartz n₂ m₂ r₂ F₂ :=
  let toLM : ElemLieSchwartz n₁ m₁ r₁ F₁ →ₗ[ℂ] ElemLieSchwartz n₂ m₂ r₂ F₂ :=
    { toFun := fun f ↦
        { toFun := A f
          smooth' := hsmooth f
          decay' := fun k p ↦ by
            obtain ⟨s, C, _, hC⟩ := hbound (k, p)
            exact ⟨C * (s.sup (elemSchwartzSeminorm n₁ m₁ r₁ F₁)) f,
              fun x θ z a ↦ hC f x θ z a⟩ }
      map_add' := fun f g ↦ ext (hadd f g)
      map_smul' := fun c f ↦ ext (hsmul c f) }
  { toLM with
    cont := WithSeminorms.continuous_of_isBounded
      (elemSchwartz_withSeminorms (n := n₁) (m := m₁) (r := r₁) (F := F₁))
      (elemSchwartz_withSeminorms (n := n₂) (m := m₂) (r := r₂) (F := F₂)) toLM fun kn ↦ by
        obtain ⟨s, C, hC, hbound'⟩ := hbound kn
        refine ⟨s, ⟨C, hC⟩, fun f ↦ ?_⟩
        exact seminorm_le_bound _ kn.1 kn.2 (mul_nonneg hC (apply_nonneg _ _))
          fun x θ z a ↦ hbound' f x θ z a }

@[simp]
theorem mkCLM_apply {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (A : ElemLieSchwartz n₁ m₁ r₁ F₁ → ElemLieModel n₂ m₂ r₂ F₂ → ℂ)
    (hadd hsmul hsmooth hbound) (f : ElemLieSchwartz n₁ m₁ r₁ F₁) (x : ElemLieModel n₂ m₂ r₂ F₂) :
    mkCLM A hadd hsmul hsmooth hbound f x = A f x := rfl

/-! #### Continuity and integrability -/

private def coverMap : ContPart n m × (Fin r → ℤ) × F → ElemLieModel n m r F :=
  fun q ↦ toContElem q.1 q.2.1 q.2.2

omit [AddCommGroup F] [Fintype F] [DiscreteTopology F] in
private theorem isQuotientMap_coverMap :
    Topology.IsQuotientMap (coverMap (n := n) (m := m) (r := r) (F := F)) := by
  have htorus : IsOpenMap (fun θ : EuclideanSpace ℝ (Fin m) ↦
      (fun i : Fin m ↦ (θ i : UnitAddCircle) : UnitAddTorus (Fin m))) := by
    have hcomp : (fun θ : EuclideanSpace ℝ (Fin m) ↦
        (fun i : Fin m ↦ (θ i : UnitAddCircle) : UnitAddTorus (Fin m))) =
        Pi.map (fun _ : Fin m ↦ ((↑) : ℝ → UnitAddCircle)) ∘
          (EuclideanSpace.equiv (Fin m) ℝ) := rfl
    rw [hcomp]
    exact (IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
      (.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)).comp
      (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.isOpenMap
  have hopen : IsOpenMap (coverMap (n := n) (m := m) (r := r) (F := F)) := by
    have hEq : (coverMap (n := n) (m := m) (r := r) (F := F)) =
        (Homeomorph.prodAssoc _ _ _) ∘
          Prod.map (Prod.map id (fun θ : EuclideanSpace ℝ (Fin m) ↦
            (fun i : Fin m ↦ (θ i : UnitAddCircle) : UnitAddTorus (Fin m)))) id := rfl
    rw [hEq]
    exact (Homeomorph.prodAssoc _ _ _).isOpenMap.comp
      ((IsOpenMap.id.prodMap htorus).prodMap IsOpenMap.id)
  have hcont : Continuous (coverMap (n := n) (m := m) (r := r) (F := F)) :=
    (continuous_fst.comp continuous_fst).prodMk <|
      (continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
        ((EuclideanSpace.proj i).continuous.comp (continuous_snd.comp continuous_fst))).prodMk
      continuous_snd
  have hsurj : Function.Surjective (coverMap (n := n) (m := m) (r := r) (F := F)) := by
    rintro ⟨x, t, z, a⟩
    choose θ hθ using fun i : Fin m ↦ QuotientAddGroup.mk_surjective (t i)
    refine ⟨((x, (EuclideanSpace.equiv (Fin m) ℝ).symm θ), z, a), ?_⟩
    ext i
    · rfl
    · exact hθ i
    · rfl
    · rfl
  exact hopen.isQuotientMap hcont hsurj

/-- Every element of `ElemLieSchwartz n m r F` is continuous on `ElemLieModel n m r F`. -/
@[fun_prop]
theorem continuous (ϕ : ElemLieSchwartz n m r F) : Continuous ϕ :=
  (isQuotientMap_coverMap (n := n) (m := m) (r := r) (F := F)).continuous_iff.2 <|
    continuous_prod_of_discrete_right.2 fun ⟨z, a⟩ ↦ (ϕ.smooth_lift z a).continuous

end

end ElemLieSchwartz

/-- Summability of `(1 + ∑ i, |z i|)^(-k)` over `Fin r → ℤ` for `k > r`. -/
theorem summable_inv_one_add_sum_abs_pow {r k : ℕ} (hk : r < k) :
    Summable fun z : Fin r → ℤ ↦ ((1 + ∑ i : Fin r, |(z i : ℝ)|) ^ k)⁻¹ := by
  have h1 : Summable fun z : Fin r → ℤ ↦ ((1 + ‖z‖) ^ (r + 1))⁻¹ := by
    simpa only [Fintype.card_fin] using
      (TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin r))
  refine h1.of_nonneg_of_le (fun z ↦ ?_) fun z ↦ ?_
  · have h0 : 0 ≤ ∑ i : Fin r, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact inv_nonneg.2 (pow_nonneg (by linarith) k)
  · have h0 : 0 ≤ ∑ i : Fin r, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hnorm : ‖z‖ ≤ ∑ i : Fin r, |(z i : ℝ)| := by
      refine (pi_norm_le_iff_of_nonneg h0).2 fun i ↦ ?_
      simpa [Int.norm_eq_abs] using
        Finset.single_le_sum (f := fun j : Fin r ↦ |(z j : ℝ)|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
    have hpos : 0 < (1 + ‖z‖) ^ (r + 1) := pow_pos (by linarith [norm_nonneg z]) _
    have hle : (1 + ‖z‖) ^ (r + 1) ≤ (1 + ∑ i : Fin r, |(z i : ℝ)|) ^ k :=
      (pow_le_pow_left₀ (by linarith [norm_nonneg z]) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    exact inv_anti₀ hpos hle

namespace ElemLieSchwartz

section

variable {n m r : ℕ} {F : Type*}
  [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]

/-- Every element of `ElemLieSchwartz n m r F` is integrable against `elemHaarMeasure`. -/
theorem integrable [MeasurableSpace F] [BorelSpace F] (ϕ : ElemLieSchwartz n m r F) :
    Integrable ϕ (elemHaarMeasure n m r F) := by
  have hRn : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ (-(n + 1 : ℝ))) volume :=
    integrable_one_add_norm (r := (n + 1 : ℝ)) (by simp)
  have hTm : Integrable (fun _ : UnitAddTorus (Fin m) ↦ (1 : ℝ)) volume := integrable_const 1
  have hZr : Integrable (fun z : Fin r → ℤ ↦ ((1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1))⁻¹)
      Measure.count :=
    integrable_count_iff.2 ((summable_inv_one_add_sum_abs_pow (Nat.lt_succ_self r)).norm)
  have hF : Integrable (fun _ : F ↦ (1 : ℝ)) Measure.count :=
    integrable_count_iff.2 (Summable.of_finite)
  have hprod : Integrable (fun g : ElemLieModel n m r F ↦
      ((1 + ‖g.1‖) ^ (-(n + 1 : ℝ))) *
        ((1 : ℝ) * (((1 + ∑ i : Fin r, |(g.2.2.1 i : ℝ)|) ^ (r + 1))⁻¹ * (1 : ℝ))))
      (elemHaarMeasure n m r F) :=
    hRn.mul_prod (hTm.mul_prod (hZr.mul_prod hF))
  refine (hprod.const_mul (cSeminorm (n + r + 2) 0 ϕ)).mono' ϕ.continuous.aestronglyMeasurable
    (.of_forall fun g ↦ ?_)
  have hle := ϕ.norm_apply_le_seminorm (n + r + 2) g
  have hsum0 : 0 ≤ ∑ i : Fin r, |(g.2.2.1 i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx_le : 1 + ‖g.1‖ ≤ elemWeight g.1 g.2.2.1 := by dsimp [elemWeight]; linarith
  have hz_le : 1 + ∑ i : Fin r, |(g.2.2.1 i : ℝ)| ≤ elemWeight g.1 g.2.2.1 := by
    dsimp [elemWeight]; linarith [norm_nonneg g.1]
  have hw0 : 0 ≤ elemWeight g.1 g.2.2.1 := elemWeight_nonneg g.1 g.2.2.1
  have h1 : (1 + ‖g.1‖) ^ (n + 1) ≤ elemWeight g.1 g.2.2.1 ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith [norm_nonneg g.1]) hx_le _
  have h2 : (1 + ∑ i : Fin r, |(g.2.2.1 i : ℝ)|) ^ (r + 1) ≤ elemWeight g.1 g.2.2.1 ^ (r + 1) :=
    pow_le_pow_left₀ (by linarith) hz_le _
  have hpow : (1 + ‖g.1‖) ^ (n + 1) * (1 + ∑ i : Fin r, |(g.2.2.1 i : ℝ)|) ^ (r + 1) ≤
      elemWeight g.1 g.2.2.1 ^ (n + r + 2) := by
    calc (1 + ‖g.1‖) ^ (n + 1) * (1 + ∑ i : Fin r, |(g.2.2.1 i : ℝ)|) ^ (r + 1)
        ≤ elemWeight g.1 g.2.2.1 ^ (n + 1) * elemWeight g.1 g.2.2.1 ^ (r + 1) :=
          mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (pow_nonneg hw0 _)
      _ = elemWeight g.1 g.2.2.1 ^ (n + r + 2) := by rw [← pow_add]; congr 1; omega
  have hmul : (1 + ‖g.1‖) ^ (n + 1) * (1 + ∑ i : Fin r, |(g.2.2.1 i : ℝ)|) ^ (r + 1) * ‖ϕ g‖ ≤
      cSeminorm (n + r + 2) 0 ϕ :=
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hle
  have hpos1 : 0 < (1 + ‖g.1‖) ^ (n + 1) := pow_pos (by linarith [norm_nonneg g.1]) _
  have hpos2 : 0 < (1 + ∑ i : Fin r, |(g.2.2.1 i : ℝ)|) ^ (r + 1) := pow_pos (by linarith) _
  have hrpow : (1 + ‖g.1‖) ^ (-(n + 1 : ℝ)) = ((1 + ‖g.1‖) ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg (by linarith [norm_nonneg g.1]), ← Real.rpow_natCast]; norm_cast
  simp only [one_mul, mul_one, hrpow]
  rw [show cSeminorm (n + r + 2) 0 ϕ * (((1 + ‖g.1‖) ^ (n + 1))⁻¹ *
        ((1 + ∑ i : Fin r, |(g.2.2.1 i : ℝ)|) ^ (r + 1))⁻¹) =
      cSeminorm (n + r + 2) 0 ϕ / ((1 + ‖g.1‖) ^ (n + 1) *
        (1 + ∑ i : Fin r, |(g.2.2.1 i : ℝ)|) ^ (r + 1)) by field_simp]
  rw [le_div_iff₀ (mul_pos hpos1 hpos2), mul_comm]
  exact hmul

omit [AddCommGroup F] in
/-- Fubini expansion of an integrable function against `elemHaarMeasure`. -/
theorem integral_elemHaarMeasure [MeasurableSpace F] [BorelSpace F]
    {f : ElemLieModel n m r F → ℂ} (hf : Integrable f (elemHaarMeasure n m r F)) :
    ∫ g, f g ∂elemHaarMeasure n m r F =
      ∫ x : EuclideanSpace ℝ (Fin n), ∫ t : UnitAddTorus (Fin m),
        ∑' z : Fin r → ℤ, ∑ a : F, f (x, t, z, a) := by
  dsimp [elemHaarMeasure]
  rw [integral_prod _ hf]
  refine integral_congr_ae (hf.prod_right_ae.mono fun x hx ↦ ?_)
  dsimp only
  rw [integral_prod _ hx]
  refine integral_congr_ae (hx.prod_right_ae.mono fun t ht ↦ ?_)
  dsimp only
  rw [integral_prod _ ht, integral_countable ht.integral_prod_left]
  refine tsum_congr fun z ↦ ?_
  simp

end

end ElemLieSchwartz

end SchwartzBruhat
