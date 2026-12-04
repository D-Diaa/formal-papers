module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNodeNormal
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalCharts.EvalRange

import Mathlib.Tactic.Ring

/-!
# Normal-Coordinate Realization Predicate `RealizesQ`

For an aligned nodal rational comb `C : RationalComb k r s` (`r ≥ 2`), this module establishes the
unified `RealizesQ` normal-coordinate predicate on principal opens `Localization.Away f`:

1. Linearity of `uFromQ` (`uFromQ_zero`, `uFromQ_add`, `uFromQ_sub`).
2. `RealizesQ`: vacuous realization on empty opens (`realizesQ_zero`), additive closure
   (`realizesQ_add`, `realizesQ_sub`), and functorial restriction (`realizesQ_restrictNormalOfDvd`).
3. Reducedness uniqueness (`normalAway_eq_of_realizesQ`): any two normal sections realizing the
   same tuple `q` agree.
4. Smooth-chart and node-chart realization (`exists_smoothNormal_of_realizesQ`,
   `realizesQ_of_nodeNormal0`).

## Main declarations

* `AlgebraicGeometry.uFromQ_zero`, `AlgebraicGeometry.uFromQ_add`,
  `AlgebraicGeometry.uFromQ_sub`: additive linearity of `uFromQ`.
* `AlgebraicGeometry.RealizesQ`: predicate asserting that a normal section on `Localization.Away f`
  realizes `𝒪(r + 2)` normal coordinates `q : Fin (s + 1) → Fin (r - 1) → RatFunc k`.
* `AlgebraicGeometry.realizesQ_zero`, `AlgebraicGeometry.realizesQ_add`,
  `AlgebraicGeometry.realizesQ_sub`, `AlgebraicGeometry.realizesQ_restrictNormalOfDvd`:
  vacuous empty-open realization, additive closure, and localization restriction for `RealizesQ`.
* `AlgebraicGeometry.normalAway_eq_of_realizesQ`: uniqueness of normal sections realizing `q`.
* `AlgebraicGeometry.exists_smoothNormal_of_realizesQ`: existence of a smooth-chart normal section
  realizing `q` from `uFromQ` / `vFromQ` range membership.
* `AlgebraicGeometry.realizesQ_of_nodeNormal0`: criterion for a node normal section on
  `D(sNode0 hr C i m)` to satisfy `RealizesQ`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (uFromQ vFromQ qFromU qFromV qFromU_uFromQ uFromQ_qFromU
  qFromV_vFromQ vFromQ_qFromV qFromV_eq_qFromU_of_linearMap)

section RealizesQ

variable {k : Type*} [Field k] {r s : ℕ}

/-- Evaluating `uFromQ` on the zero coordinate tuple yields `0`. -/
@[simp]
theorem uFromQ_zero (hr : 2 ≤ r) (t : RatFunc k) :
    uFromQ (r := r) t 0 = 0 := by
  let _ := hr
  ext b
  change ∑ a ∈ (Finset.range (b.val + 1)).attach,
      ((b.val - a.1 + 1 : ℕ) : RatFunc k) * t ^ (b.val - a.1) * (0 : RatFunc k) = 0
  simp only [mul_zero, Finset.sum_const_zero]

/-- The Veronese normal coordinate map `uFromQ t` is additive in `q`. -/
theorem uFromQ_add (hr : 2 ≤ r) (t : RatFunc k) (q₁ q₂ : Fin (r - 1) → RatFunc k) :
    uFromQ t (q₁ + q₂) = uFromQ t q₁ + uFromQ t q₂ := by
  ext b
  change ∑ a ∈ (Finset.range (b.val + 1)).attach,
      ((b.val - a.1 + 1 : ℕ) : RatFunc k) * t ^ (b.val - a.1) *
        (q₁ ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩ +
         q₂ ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩) =
    (∑ a ∈ (Finset.range (b.val + 1)).attach,
      ((b.val - a.1 + 1 : ℕ) : RatFunc k) * t ^ (b.val - a.1) *
        q₁ ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩) +
    (∑ a ∈ (Finset.range (b.val + 1)).attach,
      ((b.val - a.1 + 1 : ℕ) : RatFunc k) * t ^ (b.val - a.1) *
        q₂ ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩)
  simp only [mul_add, Finset.sum_add_distrib]

/-- The Veronese normal coordinate map `uFromQ t` preserves subtraction in `q`. -/
theorem uFromQ_sub (hr : 2 ≤ r) (t : RatFunc k) (q₁ q₂ : Fin (r - 1) → RatFunc k) :
    uFromQ t (q₁ - q₂) = uFromQ t q₁ - uFromQ t q₂ := by
  ext b
  change ∑ a ∈ (Finset.range (b.val + 1)).attach,
      ((b.val - a.1 + 1 : ℕ) : RatFunc k) * t ^ (b.val - a.1) *
        (q₁ ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩ -
         q₂ ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩) =
    (∑ a ∈ (Finset.range (b.val + 1)).attach,
      ((b.val - a.1 + 1 : ℕ) : RatFunc k) * t ^ (b.val - a.1) *
        q₁ ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩) -
    (∑ a ∈ (Finset.range (b.val + 1)).attach,
      ((b.val - a.1 + 1 : ℕ) : RatFunc k) * t ^ (b.val - a.1) *
        q₂ ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩)
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- A normal section `φ` on `Localization.Away f` realizes `𝒪(r + 2)` normal coordinates
`q : Fin (s + 1) → Fin (r - 1) → RatFunc k` when on every component `α` meeting `D(f)`,
after inverting `compLin C α row0 0`, there is a local nonvanishing multiplier `d` pushing
`compLocalGen0` into `I` on which `evLocCompQuot ∘ φ` agrees with `d * uFromQ X (q α)`. -/
def RealizesQ (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0)
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I = ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β row0).toRingHom)
    (f : MvPolynomial (Fin r) k)
    (q : Fin (s + 1) → Fin (r - 1) → RatFunc k)
    (φ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I
        →ₗ[Localization.Away f]
        (Localization.Away f ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I)) : Prop :=
  ∀ (α : Fin (s + 1)) (hf : evChartComp C α row0 f ≠ 0),
    let f' := f * compLin C α row0 0
    let hf' := evChartComp_mul_compLin0_ne_zero C α row0 (hrow α) hf
    ∃ d : Localization.Away f',
      evLocComp C α row0 f' hf' d ≠ 0 ∧
      ∃ hd : ∀ l : Fin (r - 1),
        d * locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) f)
            (compLocalGen0 hr C α row0 l) ∈
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) I,
      ∀ l : Fin (r - 1),
        evLocCompQuot C α row0 I (hI.le.trans (iInf_le _ α)) f' hf'
          (restrictNormalOfDvd I (dvd_mul_right f (compLin C α row0 0)) φ
            ⟨d * locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) f)
              (compLocalGen0 hr C α row0 l), hd l⟩) =
          evLocComp C α row0 f' hf' d *
            uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q α) l

/-- On a principal open where `f` vanishes on every component under `evChartComp`, the zero
normal section vacuously satisfies `RealizesQ` for any coordinate tuple `q`. -/
theorem realizesQ_zero (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0)
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I = ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β row0).toRingHom)
    (f : MvPolynomial (Fin r) k)
    (hzero : ∀ α, evChartComp C α row0 f = 0)
    (q : Fin (s + 1) → Fin (r - 1) → RatFunc k) :
    RealizesQ hr C row0 hrow I hI f q 0 :=
  fun α hf ↦ absurd (hzero α) hf

private theorem evLocCompQuot_smul (C : RationalComb k r s) (α : Fin (s + 1)) (row0 : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I ≤ RingHom.ker (evChartComp C α row0).toRingHom)
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α row0 f ≠ 0)
    (c : Localization.Away f)
    (z : Localization.Away f ⧸
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I) :
    evLocCompQuot C α row0 I hI f hf (c • z) =
      evLocComp C α row0 f hf c * evLocCompQuot C α row0 I hI f hf z := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  change evLocCompQuot C α row0 I hI f hf (Ideal.Quotient.mk _ (c * y)) = _
  rw [evLocCompQuot_mk, evLocCompQuot_mk, map_mul]

/-- If `φ₁` realizes `q₁` and `φ₂` realizes `q₂` on `Localization.Away f`, then `φ₁ + φ₂`
realizes `q₁ + q₂`. -/
theorem realizesQ_add (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0)
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I = ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β row0).toRingHom)
    (f : MvPolynomial (Fin r) k) {q₁ q₂ : Fin (s + 1) → Fin (r - 1) → RatFunc k}
    {φ₁ φ₂ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I
        →ₗ[Localization.Away f]
        (Localization.Away f ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I)}
    (h₁ : RealizesQ hr C row0 hrow I hI f q₁ φ₁)
    (h₂ : RealizesQ hr C row0 hrow I hI f q₂ φ₂) :
    RealizesQ hr C row0 hrow I hI f (q₁ + q₂) (φ₁ + φ₂) := by
  intro α hf
  obtain ⟨d₁, hd₁_ne, hd₁_mem, h₁_eq⟩ := h₁ α hf
  obtain ⟨d₂, hd₂_ne, hd₂_mem, h₂_eq⟩ := h₂ α hf
  let f' := f * compLin C α row0 0
  let hf' := evChartComp_mul_compLin0_ne_zero C α row0 (hrow α) hf
  let g : Fin (r - 1) → Localization.Away f' :=
    fun l ↦ locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) f) (compLocalGen0 hr C α row0 l)
  refine ⟨d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁_ne hd₂_ne,
    fun l ↦ by rw [mul_assoc]; exact Ideal.mul_mem_left _ d₁ (hd₂_mem l), fun l ↦ ?_⟩
  have hres : restrictNormalOfDvd I (dvd_mul_right f (compLin C α row0 0)) (φ₁ + φ₂) =
      restrictNormalOfDvd I (dvd_mul_right f (compLin C α row0 0)) φ₁ +
        restrictNormalOfDvd I (dvd_mul_right f (compLin C α row0 0)) φ₂ := by
    apply normalAway_ext
    intro x
    simp only [LinearMap.add_apply, restrictNormalOfDvd_algebraMap, map_add]
  rw [hres, LinearMap.add_apply, map_add]
  have hx1 : (⟨d₁ * d₂ * g l, by rw [mul_assoc]; exact Ideal.mul_mem_left _ d₁ (hd₂_mem l)⟩ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) I) =
      d₂ • ⟨d₁ * g l, hd₁_mem l⟩ :=
    Subtype.ext (by simp only [Submodule.coe_smul, smul_eq_mul]; ring)
  have hx2 : (⟨d₁ * d₂ * g l, by rw [mul_assoc]; exact Ideal.mul_mem_left _ d₁ (hd₂_mem l)⟩ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) I) =
      d₁ • ⟨d₂ * g l, hd₂_mem l⟩ :=
    Subtype.ext (by simp only [Submodule.coe_smul, smul_eq_mul]; ring)
  rw [hx1, LinearMap.map_smul, evLocCompQuot_smul, h₁_eq l]
  rw [← hx1, hx2, LinearMap.map_smul, evLocCompQuot_smul, h₂_eq l]
  rw [map_mul, Pi.add_apply, uFromQ_add hr, Pi.add_apply]
  ring

/-- If `φ₁` realizes `q₁` and `φ₂` realizes `q₂` on `Localization.Away f`, then `φ₁ - φ₂`
realizes `q₁ - q₂`. -/
theorem realizesQ_sub (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0)
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I = ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β row0).toRingHom)
    (f : MvPolynomial (Fin r) k) {q₁ q₂ : Fin (s + 1) → Fin (r - 1) → RatFunc k}
    {φ₁ φ₂ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I
        →ₗ[Localization.Away f]
        (Localization.Away f ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I)}
    (h₁ : RealizesQ hr C row0 hrow I hI f q₁ φ₁)
    (h₂ : RealizesQ hr C row0 hrow I hI f q₂ φ₂) :
    RealizesQ hr C row0 hrow I hI f (q₁ - q₂) (φ₁ - φ₂) := by
  intro α hf
  obtain ⟨d₁, hd₁_ne, hd₁_mem, h₁_eq⟩ := h₁ α hf
  obtain ⟨d₂, hd₂_ne, hd₂_mem, h₂_eq⟩ := h₂ α hf
  let f' := f * compLin C α row0 0
  let hf' := evChartComp_mul_compLin0_ne_zero C α row0 (hrow α) hf
  let g : Fin (r - 1) → Localization.Away f' :=
    fun l ↦ locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) f) (compLocalGen0 hr C α row0 l)
  refine ⟨d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁_ne hd₂_ne,
    fun l ↦ by rw [mul_assoc]; exact Ideal.mul_mem_left _ d₁ (hd₂_mem l), fun l ↦ ?_⟩
  have hres : restrictNormalOfDvd I (dvd_mul_right f (compLin C α row0 0)) (φ₁ - φ₂) =
      restrictNormalOfDvd I (dvd_mul_right f (compLin C α row0 0)) φ₁ -
        restrictNormalOfDvd I (dvd_mul_right f (compLin C α row0 0)) φ₂ := by
    apply normalAway_ext
    intro x
    simp only [LinearMap.sub_apply, restrictNormalOfDvd_algebraMap, map_sub]
  rw [hres, LinearMap.sub_apply, map_sub]
  have hx1 : (⟨d₁ * d₂ * g l, by rw [mul_assoc]; exact Ideal.mul_mem_left _ d₁ (hd₂_mem l)⟩ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) I) =
      d₂ • ⟨d₁ * g l, hd₁_mem l⟩ :=
    Subtype.ext (by simp only [Submodule.coe_smul, smul_eq_mul]; ring)
  have hx2 : (⟨d₁ * d₂ * g l, by rw [mul_assoc]; exact Ideal.mul_mem_left _ d₁ (hd₂_mem l)⟩ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) I) =
      d₁ • ⟨d₂ * g l, hd₂_mem l⟩ :=
    Subtype.ext (by simp only [Submodule.coe_smul, smul_eq_mul]; ring)
  rw [hx1, LinearMap.map_smul, evLocCompQuot_smul, h₁_eq l]
  rw [← hx1, hx2, LinearMap.map_smul, evLocCompQuot_smul, h₂_eq l]
  rw [map_mul, Pi.sub_apply, uFromQ_sub hr, Pi.sub_apply]
  ring

/-- Restricting a normal section along `f ∣ g` via `restrictNormalOfDvd` preserves `RealizesQ`
for the same coordinate tuple `q`. -/
theorem realizesQ_restrictNormalOfDvd (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0)
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I = ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β row0).toRingHom)
    {f g : MvPolynomial (Fin r) k} (hdvd : f ∣ g)
    {q : Fin (s + 1) → Fin (r - 1) → RatFunc k}
    {φ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I
        →ₗ[Localization.Away f]
        (Localization.Away f ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I)}
    (hφ : RealizesQ hr C row0 hrow I hI f q φ) :
    RealizesQ hr C row0 hrow I hI g q (restrictNormalOfDvd I hdvd φ) := by
  intro α hg
  have hf : evChartComp C α row0 f ≠ 0 := evChartComp_ne_zero_of_dvd C α row0 hdvd hg
  obtain ⟨d, hd_ne, hd_mem, h_eq⟩ := hφ α hf
  let f' := f * compLin C α row0 0
  let g' := g * compLin C α row0 0
  have hdvd' : f' ∣ g' := mul_dvd_mul_right hdvd (compLin C α row0 0)
  let hg' := evChartComp_mul_compLin0_ne_zero C α row0 (hrow α) hg
  let lift : Localization.Away f' →+* Localization.Away g' := locAwayLiftOfDvd hdvd'
  have hlift_gen : ∀ l : Fin (r - 1),
      lift (locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) f) (compLocalGen0 hr C α row0 l)) =
        locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) g) (compLocalGen0 hr C α row0 l) :=
    fun l ↦ by
      have hring : lift.comp (locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) f)) =
          locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) g) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C α row0 0))
        refine RingHom.ext fun p ↦ ?_
        simp only [RingHom.comp_apply, lift, locAwayLiftOfDvd_algebraMap]
        rfl
      exact RingHom.congr_fun hring (compLocalGen0 hr C α row0 l)
  have hd'_mem : ∀ l : Fin (r - 1),
      lift d * locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) g)
          (compLocalGen0 hr C α row0 l) ∈
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away g')) I := fun l ↦ by
    rw [← hlift_gen l, ← map_mul]
    rw [← map_ideal_locAwayLiftOfDvd hdvd' I]
    exact Ideal.mem_map_of_mem _ (hd_mem l)
  refine ⟨lift d, ?_, hd'_mem, fun l ↦ ?_⟩
  · dsimp only [lift]
    rw [evLocComp_locAwayLiftOfDvd C α row0 hdvd' hg' d]
    exact hd_ne
  · have hcomm : restrictNormalOfDvd I (dvd_mul_right g (compLin C α row0 0))
          (restrictNormalOfDvd I hdvd φ) =
        restrictNormalOfDvd I hdvd'
          (restrictNormalOfDvd I (dvd_mul_right f (compLin C α row0 0)) φ) := by
      apply normalAway_ext
      intro x
      change restrictNormalOfDvd I (dvd_mul_right g (compLin C α row0 0))
          (restrictNormalOfDvd I hdvd φ)
          ⟨algebraMap _ (Localization.Away g') x.1, Ideal.mem_map_of_mem _ x.2⟩ =
        restrictNormalOfDvd I hdvd'
          (restrictNormalOfDvd I (dvd_mul_right f (compLin C α row0 0)) φ)
          ⟨algebraMap _ (Localization.Away g') x.1, Ideal.mem_map_of_mem _ x.2⟩
      rw [restrictNormalOfDvd_algebraMap, restrictNormalOfDvd_algebraMap,
        restrictNormalOfDvd_algebraMap, restrictNormalOfDvd_algebraMap]
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
        (φ ⟨algebraMap _ (Localization.Away f) x.1, Ideal.mem_map_of_mem _ x.2⟩)
      rw [← hz, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
        Ideal.quotientMap_mk]
      have hcomp : (locAwayLiftOfDvd (dvd_mul_right g (compLin C α row0 0))).comp
            (locAwayLiftOfDvd hdvd) =
          (locAwayLiftOfDvd hdvd').comp
            (locAwayLiftOfDvd (dvd_mul_right f (compLin C α row0 0))) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers f)
        refine RingHom.ext fun p ↦ ?_
        simp only [RingHom.comp_apply, locAwayLiftOfDvd_algebraMap]
        rfl
      exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hcomp z)
    rw [hcomm]
    have harg : (⟨lift d * locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) g)
          (compLocalGen0 hr C α row0 l), hd'_mem l⟩ :
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away g')) I) =
        ⟨locAwayLiftOfDvd hdvd' (d * locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) f)
          (compLocalGen0 hr C α row0 l)), by
            change lift _ ∈ _; rw [map_mul, hlift_gen l]; exact hd'_mem l⟩ :=
      Subtype.ext (by dsimp only; change _ = lift _; rw [map_mul, hlift_gen l])
    rw [harg]
    change evLocCompQuot C α row0 I (hI.le.trans (iInf_le _ α)) g' hg'
        (restrictNormalOfDvd I hdvd'
          (restrictNormalOfDvd I (dvd_mul_right f (compLin C α row0 0)) φ)
          ⟨locAwayLiftOfDvd hdvd'
            (d * locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) f)
              (compLocalGen0 hr C α row0 l)), _⟩) = _
    rw [evLocCompQuot_restrictNormalOfDvd C α row0 I (hI.le.trans (iInf_le _ α)) hdvd' hg'
      (restrictNormalOfDvd I (dvd_mul_right f (compLin C α row0 0)) φ)
      ⟨d * locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) f)
        (compLocalGen0 hr C α row0 l), hd_mem l⟩, h_eq l]
    dsimp only [lift]
    rw [evLocComp_locAwayLiftOfDvd C α row0 hdvd' hg' d]

/-- **Uniqueness of normal sections realizing `q`**: any two normal sections on
`Localization.Away f` satisfying `RealizesQ` for the same `q` are equal. -/
theorem normalAway_eq_of_realizesQ (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0)
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I = ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β row0).toRingHom)
    (f : MvPolynomial (Fin r) k) {q : Fin (s + 1) → Fin (r - 1) → RatFunc k}
    {φ₁ φ₂ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I
        →ₗ[Localization.Away f]
        (Localization.Away f ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I)}
    (h₁ : RealizesQ hr C row0 hrow I hI f q φ₁)
    (h₂ : RealizesQ hr C row0 hrow I hI f q φ₂) :
    φ₁ = φ₂ := by
  apply normalAway_eq_of_evLocComp C row0 I hI f
  intro α hf x
  let f' := f * compLin C α row0 0
  let hf' := evChartComp_mul_compLin0_ne_zero C α row0 (hrow α) hf
  let hdvd := dvd_mul_right f (compLin C α row0 0)
  have hx' : locAwayLiftOfDvd hdvd x.1 ∈
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) I := by
    rw [← map_ideal_locAwayLiftOfDvd hdvd I]; exact Ideal.mem_map_of_mem _ x.2
  rw [← evLocCompQuot_restrictNormalOfDvd C α row0 I (hI.le.trans (iInf_le _ α)) hdvd hf' φ₁ x hx',
    ← evLocCompQuot_restrictNormalOfDvd C α row0 I (hI.le.trans (iInf_le _ α)) hdvd hf' φ₂ x hx']
  obtain ⟨d₁, hd₁_ne, hd₁_mem, h₁_eq⟩ := h₁ α hf
  obtain ⟨d₂, hd₂_ne, hd₂_mem, h₂_eq⟩ := h₂ α hf
  let g : Fin (r - 1) → Localization.Away f' :=
    fun l ↦ locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) f) (compLocalGen0 hr C α row0 l)
  have hx_span : locAwayLiftOfDvd hdvd x.1 ∈ Ideal.span (Set.range g) := by
    have hle : Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) I ≤
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f'))
          (RingHom.ker (evChartComp C α row0).toRingHom) :=
      Ideal.map_mono (hI.le.trans (iInf_le _ α))
    have hmem := hle hx'
    rw [← map_ideal_locAwayLiftOfDvd (dvd_mul_left (compLin C α row0 0) f),
      ← span_compLocalGen0 hr C α row0 (hrow α), Ideal.map_span, ← Set.range_comp] at hmem
    exact hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx_span
  apply mul_left_cancel₀ (mul_ne_zero hd₁_ne hd₂_ne)
  rw [← map_mul, ← evLocCompQuot_smul, ← evLocCompQuot_smul, ← LinearMap.map_smul,
    ← LinearMap.map_smul]
  have hsum1 : (d₁ * d₂) • (⟨locAwayLiftOfDvd hdvd x.1, hx'⟩ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) I) =
      ∑ l : Fin (r - 1), (c l * d₂) • ⟨d₁ * g l, hd₁_mem l⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_smul, smul_eq_mul, Submodule.coe_sum]
    dsimp only
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Submodule.coe_smul, smul_eq_mul]; ring
  have hsum2 : (d₁ * d₂) • (⟨locAwayLiftOfDvd hdvd x.1, hx'⟩ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) I) =
      ∑ l : Fin (r - 1), (c l * d₁) • ⟨d₂ * g l, hd₂_mem l⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_smul, smul_eq_mul, Submodule.coe_sum]
    dsimp only
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Submodule.coe_smul, smul_eq_mul]; ring
  rw [hsum1, map_sum, map_sum]
  rw [← hsum1, hsum2, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, evLocCompQuot_smul, evLocCompQuot_smul, h₁_eq l,
    h₂_eq l, map_mul, map_mul]
  ring

/-- Build a normal section on a smooth principal open `D(smoothOpenElem C row0 u)` realizing `q`
whenever `uFromQ` (for `b = false`) or `vFromQ` (for `b = true`) lies in `range (evLocComp)`. -/
theorem exists_smoothNormal_of_realizesQ (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0)
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I = ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β row0).toRingHom)
    (u : SmoothOpenIdx r s) (q : Fin (s + 1) → Fin (r - 1) → RatFunc k)
    (hlift : ∀ (hs : evChartComp C u.1 row0 (smoothOpenElem C row0 u) ≠ 0),
      if u.2.1 then
        ∀ l : Fin (r - 1),
          vFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q u.1) l ∈
            Set.range (evLocComp C u.1 row0 (smoothOpenElem C row0 u) hs)
      else
        ∀ l : Fin (r - 1),
          uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q u.1) l ∈
            Set.range (evLocComp C u.1 row0 (smoothOpenElem C row0 u) hs)) :
    let f := smoothOpenElem C row0 u
    ∃ φ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I
        →ₗ[Localization.Away f]
        (Localization.Away f ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I),
      RealizesQ hr C row0 hrow I hI f q φ := by
  let f := smoothOpenElem C row0 u
  have hother : ∀ β : Fin (s + 1), β ≠ u.1 → evChartComp C β row0 f = 0 := fun β hβ ↦ by
    by_contra hne
    have htop := smoothOpenElem_other_compIdeal_eq_top C row0 u hβ (hrow β)
    have hker : RingHom.ker (evLocComp C β row0 f hne).toRingHom = ⊤ := by
      rw [ker_evLocComp]; exact htop
    have h1 : (1 : Localization.Away f) ∈ RingHom.ker (evLocComp C β row0 f hne).toRingHom := by
      rw [hker]; trivial
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one] at h1
    exact one_ne_zero h1
  by_cases hs : evChartComp C u.1 row0 f = 0
  · refine ⟨0, realizesQ_zero hr C row0 hrow I hI f (fun α ↦ ?_) q⟩
    by_cases hα : α = u.1
    · subst hα; exact hs
    · exact hother α hα
  · rcases u with ⟨α, b, g⟩
    dsimp only at hs hlift hother
    have hspan : Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I =
        Ideal.span (Set.range (smoothOpenGen hr C row0 (α, b, g))) := by
      rw [hI]; exact map_combIdeal_smoothOpenElem hr C row0 hrow (α, b, g)
    have hI_eq_comp : Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I =
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f))
          (RingHom.ker (evChartComp C α row0).toRingHom) := by
      rw [hI, map_iInf_localization_away]
      apply le_antisymm (iInf_le _ α) (le_iInf fun β ↦ ?_)
      by_cases hβ : β = α
      · subst hβ; exact le_rfl
      · rw [smoothOpenElem_other_compIdeal_eq_top C row0 (α, b, g) hβ (hrow β)]; exact le_top
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hlift
      choose y hy using hlift hs
      obtain ⟨φ, hφ, _⟩ := exists_normal_of_isRegSeq hspan
        (isRegSeq_smoothOpenGen hr C row0 (α, false, g))
        (fun l ↦ Ideal.Quotient.mk _ (y l))
      refine ⟨φ, fun β hβ ↦ ?_⟩
      have hβα : β = α := by
        by_contra hne; exact hβ (hother β hne)
      subst hβα
      let f' := f * compLin C β row0 0
      let hf' := evChartComp_mul_compLin0_ne_zero C β row0 (hrow β) hβ
      have hdvd_lin : compLin C β row0 0 ∣ f := smoothOpenElem_lin_dvd C row0 (β, false, g)
      have hlift_eq : ∀ l : Fin (r - 1),
          locAwayLiftOfDvd (dvd_mul_left (compLin C β row0 0) f) (compLocalGen0 hr C β row0 l) =
            locAwayLiftOfDvd (dvd_mul_right f (compLin C β row0 0))
              (smoothOpenGen hr C row0 (β, false, g) l) := fun l ↦ by
        change _ = locAwayLiftOfDvd (dvd_mul_right f (compLin C β row0 0))
          (locAwayLiftOfDvd hdvd_lin (compLocalGen0 hr C β row0 l))
        have hring : (locAwayLiftOfDvd (dvd_mul_right f (compLin C β row0 0))).comp
            (locAwayLiftOfDvd hdvd_lin) =
            locAwayLiftOfDvd (dvd_mul_left (compLin C β row0 0) f) := by
          apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C β row0 0))
          refine RingHom.ext fun p ↦ ?_
          simp only [RingHom.comp_apply, locAwayLiftOfDvd_algebraMap]
        exact (RingHom.congr_fun hring (compLocalGen0 hr C β row0 l)).symm
      have hmem : ∀ l : Fin (r - 1),
          (1 : Localization.Away f') *
              locAwayLiftOfDvd (dvd_mul_left (compLin C β row0 0) f)
                (compLocalGen0 hr C β row0 l) ∈
            Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) I := fun l ↦ by
        rw [one_mul, hlift_eq l, ← map_ideal_locAwayLiftOfDvd (dvd_mul_right f _) I]
        exact Ideal.mem_map_of_mem _ (hspan ▸ Ideal.subset_span ⟨l, rfl⟩)
      refine ⟨1, by rw [map_one]; exact one_ne_zero, hmem, fun l ↦ ?_⟩
      have harg : (⟨1 * locAwayLiftOfDvd (dvd_mul_left (compLin C β row0 0) f)
            (compLocalGen0 hr C β row0 l), hmem l⟩ :
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) I) =
          ⟨locAwayLiftOfDvd (dvd_mul_right f (compLin C β row0 0))
            (smoothOpenGen hr C row0 (β, false, g) l), by
              have h := hmem l; rw [one_mul, hlift_eq l] at h; exact h⟩ :=
        Subtype.ext (by dsimp only; rw [one_mul, hlift_eq l])
      rw [harg, evLocCompQuot_restrictNormalOfDvd C β row0 I (hI.le.trans (iInf_le _ β))
        (dvd_mul_right f _) hf' φ ⟨smoothOpenGen hr C row0 (β, false, g) l,
          hspan ▸ Ideal.subset_span ⟨l, rfl⟩⟩, hφ l, evLocCompQuot_mk, map_one, one_mul, hy l]
    · simp only [↓reduceIte] at hlift
      choose y hy using hlift hs
      obtain ⟨φ, hφ, _⟩ := exists_normal_of_isRegSeq hspan
        (isRegSeq_smoothOpenGen hr C row0 (α, true, g))
        (fun l ↦ Ideal.Quotient.mk _ (y l))
      refine ⟨φ, fun β hβ ↦ ?_⟩
      have hβα : β = α := by
        by_contra hne; exact hβ (hother β hne)
      subst hβα
      let f' := f * compLin C β row0 0
      let hf' := evChartComp_mul_compLin0_ne_zero C β row0 (hrow β) hβ
      let T := Localization.Away f'
      let I_T := Ideal.map (algebraMap (MvPolynomial (Fin r) k) T) I
      have hdvd_r : compLin C β row0 (Fin.last r) ∣ f := smoothOpenElem_lin_dvd C row0 (β, true, g)
      have hdvd_r' : compLin C β row0 (Fin.last r) ∣ f' := dvd_mul_of_dvd_left hdvd_r _
      have hdvd_0' : compLin C β row0 0 ∣ f' := dvd_mul_left _ f
      let π0 : Localization.Away (compLin C β row0 0) →ₐ[k] T :=
        IsLocalization.Away.liftAlgHom (S := Localization.Away (compLin C β row0 0))
          (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin r) k) T) (compLin C β row0 0)
          (isUnit_of_dvd_unit (map_dvd (algebraMap (MvPolynomial (Fin r) k) T) hdvd_0')
            (IsLocalization.Away.algebraMap_isUnit f'))
      let πr : Localization.Away (compLin C β row0 (Fin.last r)) →ₐ[k] T :=
        IsLocalization.Away.liftAlgHom (S := Localization.Away (compLin C β row0 (Fin.last r)))
          (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin r) k) T)
          (compLin C β row0 (Fin.last r))
          (isUnit_of_dvd_unit (map_dvd (algebraMap (MvPolynomial (Fin r) k) T) hdvd_r')
            (IsLocalization.Away.algebraMap_isUnit f'))
      have hπ0_eq : π0.toRingHom = locAwayLiftOfDvd hdvd_0' := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C β row0 0))
        refine RingHom.ext fun p ↦ ?_
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          π0, IsLocalization.Away.liftAlgHom_apply,
          IsLocalization.Away.lift_eq, IsScalarTower.coe_toAlgHom']
        exact (locAwayLiftOfDvd_algebraMap hdvd_0' p).symm
      have hπr_eq : πr.toRingHom = locAwayLiftOfDvd hdvd_r' := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C β row0 (Fin.last r)))
        refine RingHom.ext fun p ↦ ?_
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          πr, IsLocalization.Away.liftAlgHom_apply,
          IsLocalization.Away.lift_eq, IsScalarTower.coe_toAlgHom']
        exact (locAwayLiftOfDvd_algebraMap hdvd_r' p).symm
      have hI_T_eq : I_T = Ideal.map (algebraMap (MvPolynomial (Fin r) k) T)
          (RingHom.ker (evChartComp C β row0).toRingHom) := by
        dsimp only [I_T]
        rw [← map_ideal_locAwayLiftOfDvd (dvd_mul_right f _) I, hI_eq_comp,
          map_ideal_locAwayLiftOfDvd (dvd_mul_right f _)]
      have hI0 : ∀ l : Fin (r - 1), π0 (compLocalGen0 hr C β row0 l) ∈ I_T := fun l ↦ by
        rw [hI_T_eq, ← map_ideal_locAwayLiftOfDvd hdvd_0',
          ← span_compLocalGen0 hr C β row0 (hrow β)]
        have h : π0 (compLocalGen0 hr C β row0 l) =
            locAwayLiftOfDvd hdvd_0' (compLocalGen0 hr C β row0 l) :=
          RingHom.congr_fun hπ0_eq _
        rw [h]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
      have hIr : ∀ l : Fin (r - 1), πr (compLocalGenLast hr C β row0 l) ∈ I_T := fun l ↦ by
        rw [hI_T_eq, ← map_ideal_locAwayLiftOfDvd hdvd_r',
          ← span_compLocalGenLast hr C β row0 (hrow β)]
        have h : πr (compLocalGenLast hr C β row0 l) =
            locAwayLiftOfDvd hdvd_r' (compLocalGenLast hr C β row0 l) :=
          RingHom.congr_fun hπr_eq _
        rw [h]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
      let φ' := restrictNormalOfDvd I (dvd_mul_right f (compLin C β row0 0)) φ
      let ψ : I_T →+ RatFunc k :=
        (evLocCompQuot C β row0 I (hI.le.trans (iInf_le _ β)) f' hf').toAddMonoidHom.comp
          φ'.toAddMonoidHom
      have hψ_smul : ∀ (c : T) (x : I_T), ψ (c • x) = evLocComp C β row0 f' hf' c * ψ x :=
        fun c x ↦ by
          change evLocCompQuot C β row0 I (hI.le.trans (iInf_le _ β)) f' hf' (φ' (c • x)) =
            evLocComp C β row0 f' hf' c *
              evLocCompQuot C β row0 I (hI.le.trans (iInf_le _ β)) f' hf' (φ' x)
          rw [LinearMap.map_smul, evLocCompQuot_smul]
      have htrans := qFromV_eq_qFromU_of_linearMap hr C β row0 (hrow β) T π0 πr
        (fun p ↦ by
          change π0.toRingHom (algebraMap _ _ p) = πr.toRingHom (algebraMap _ _ p)
          rw [hπ0_eq, hπr_eq, locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap])
        (evLocComp C β row0 f' hf')
        (fun p ↦ by
          change evLocComp C β row0 f' hf' (π0.toRingHom (algebraMap _ _ p)) = _
          rw [hπ0_eq, locAwayLiftOfDvd_algebraMap, evLocComp_algebraMap])
        I_T hI0 hIr
        (fun x hx ↦ by
          rw [hI_T_eq, ← ker_evLocComp C β row0 f' hf'] at hx; exact hx)
        ψ hψ_smul
      have hψ_r : ∀ l : Fin (r - 1),
          ψ ⟨πr (compLocalGenLast hr C β row0 l), hIr l⟩ =
            vFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q β) l := fun l ↦ by
        have hlift_r : πr (compLocalGenLast hr C β row0 l) =
            locAwayLiftOfDvd (dvd_mul_right f (compLin C β row0 0))
              (smoothOpenGen hr C row0 (β, true, g) l) := by
          change πr.toRingHom (compLocalGenLast hr C β row0 l) =
            locAwayLiftOfDvd (dvd_mul_right f (compLin C β row0 0))
              (locAwayLiftOfDvd hdvd_r (compLocalGenLast hr C β row0 l))
          rw [hπr_eq]
          have hring : (locAwayLiftOfDvd (dvd_mul_right f (compLin C β row0 0))).comp
              (locAwayLiftOfDvd hdvd_r) = locAwayLiftOfDvd hdvd_r' := by
            apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C β row0 (Fin.last r)))
            refine RingHom.ext fun p ↦ ?_
            simp only [RingHom.comp_apply, locAwayLiftOfDvd_algebraMap]
            rfl
          exact (RingHom.congr_fun hring (compLocalGenLast hr C β row0 l)).symm
        have harg : (⟨πr (compLocalGenLast hr C β row0 l), hIr l⟩ : I_T) =
            ⟨locAwayLiftOfDvd (dvd_mul_right f (compLin C β row0 0))
              (smoothOpenGen hr C row0 (β, true, g) l), by rw [← hlift_r]; exact hIr l⟩ :=
          Subtype.ext hlift_r
        change evLocCompQuot C β row0 I (hI.le.trans (iInf_le _ β)) f' hf'
          (restrictNormalOfDvd I (dvd_mul_right f (compLin C β row0 0)) φ
            ⟨πr (compLocalGenLast hr C β row0 l), hIr l⟩) = _
        rw [harg, evLocCompQuot_restrictNormalOfDvd C β row0 I (hI.le.trans (iInf_le _ β))
          (dvd_mul_right f _) hf' φ ⟨smoothOpenGen hr C row0 (β, true, g) l,
            hspan ▸ Ideal.subset_span ⟨l, rfl⟩⟩, hφ l, evLocCompQuot_mk, hy l]
      have hqU : qFromU (algebraMap k[X] (RatFunc k) Polynomial.X)
            (fun l ↦ ψ ⟨π0 (compLocalGen0 hr C β row0 l), hI0 l⟩) = q β := by
        rw [← htrans]
        have hfun : (fun j ↦ ψ ⟨πr (compLocalGenLast hr C β row0 j), hIr j⟩) =
            vFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q β) := funext hψ_r
        rw [hfun, qFromV_vFromQ (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)]
      have hu_eq : ∀ l : Fin (r - 1),
          ψ ⟨π0 (compLocalGen0 hr C β row0 l), hI0 l⟩ =
            uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q β) l := fun l ↦ by
        have h := congrFun (congrArg (uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X)) hqU) l
        rw [uFromQ_qFromU] at h
        exact h
      have hmem1 : ∀ l : Fin (r - 1),
          (1 : T) * locAwayLiftOfDvd hdvd_0' (compLocalGen0 hr C β row0 l) ∈ I_T := fun l ↦ by
        rw [one_mul, ← RingHom.congr_fun hπ0_eq]; exact hI0 l
      refine ⟨1, by rw [map_one]; exact one_ne_zero, hmem1, fun l ↦ ?_⟩
      rw [map_one]
      have harg : (⟨(1 : T) * locAwayLiftOfDvd hdvd_0' (compLocalGen0 hr C β row0 l), hmem1 l⟩ :
          I_T) = ⟨π0 (compLocalGen0 hr C β row0 l), hI0 l⟩ :=
        Subtype.ext (by dsimp only; rw [one_mul]; exact (RingHom.congr_fun hπ0_eq _).symm)
      change ψ ⟨(1 : T) * locAwayLiftOfDvd hdvd_0' (compLocalGen0 hr C β row0 l), hmem1 l⟩ = _
      rw [harg, hu_eq l, one_mul]

/-- A node normal section on `D(sNode0 hr C i m)` satisfies `RealizesQ` once its spine and tooth
values match `uFromQ X (q 0)` and `uFromQ X (q i.succ)`. -/
theorem realizesQ_of_nodeNormal0 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (q : Fin (s + 1) → Fin (r - 1) → RatFunc k)
    (φ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
          (combIdeal0 C) →ₗ[Localization.Away (sNode0 hr C i m)]
        (Localization.Away (sNode0 hr C i m) ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
            (combIdeal0 C)))
    (hsp : ∀ l : Fin (r - 1),
      evLocCompQuot C 0 0 (combIdeal0 C) (combIdeal0_le_ker C 0)
        (sNode0 hr C i m) (sNode0_ev0_ne_zero hr C i m)
        (φ ⟨algebraMap (MvPolynomial (Fin r) k) _ (nodeB0 hr C i m) * nodeVerSp hr C i m l,
          nodeB0_mul_nodeVerSp_mem hr C i m l⟩) =
        ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeB0 hr C i m)) *
          uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q 0) l)
    (hth : ∀ l : Fin (r - 1),
      evLocCompQuot C i.succ 0 (combIdeal0 C) (combIdeal0_le_ker C i.succ)
        (sNode0 hr C i m) (sNode0_ev1_ne_zero hr C i m)
        (φ ⟨algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m) * nodeVerTh hr C i m l,
          nodeA0_mul_nodeVerTh_mem hr C i m l⟩) =
        ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m)) *
          uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q i.succ) l) :
    RealizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C) (combIdeal0_eq_iInf C)
      (sNode0 hr C i m) q φ := by
  intro α hf
  let f := sNode0 hr C i m
  let f' := f * compLin C α 0 0
  let hf' := evChartComp_mul_compLin0_ne_zero C α 0 (compF_ne_zero C α) hf
  by_cases h0 : α = 0
  · subst h0
    let d : Localization.Away f' :=
      algebraMap (MvPolynomial (Fin r) k) (Localization.Away f') (nodeB0 hr C i m)
    have hlift_sp : ∀ l : Fin (r - 1),
        locAwayLiftOfDvd (dvd_mul_left (compLin C 0 0 0) f) (compLocalGen0 hr C 0 0 l) =
          locAwayLiftOfDvd (dvd_mul_right f (compLin C 0 0 0)) (nodeVerSp hr C i m l) :=
      fun l ↦ by
        change _ = locAwayLiftOfDvd (dvd_mul_right f (compLin C 0 0 0))
          (locAwayLiftOfDvd (compLin0_dvd_sNode0 hr C i m) (compLocalGen0 hr C 0 0 l))
        have hring : (locAwayLiftOfDvd (dvd_mul_right f (compLin C 0 0 0))).comp
            (locAwayLiftOfDvd (compLin0_dvd_sNode0 hr C i m)) =
            locAwayLiftOfDvd (dvd_mul_left (compLin C 0 0 0) f) := by
          apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C 0 0 0))
          refine RingHom.ext fun p ↦ ?_
          simp only [RingHom.comp_apply, locAwayLiftOfDvd_algebraMap]
        exact (RingHom.congr_fun hring (compLocalGen0 hr C 0 0 l)).symm
    have hd_eq : d = locAwayLiftOfDvd (dvd_mul_right f (compLin C 0 0 0))
        (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f) (nodeB0 hr C i m)) :=
      (locAwayLiftOfDvd_algebraMap _ _).symm
    have hb_ne : ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeB0 hr C i m)) ≠ 0 := by
      rw [ev0S_nodeB0_eq]
      refine mul_ne_zero (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)) ?_
      intro hz
      have := evNodePt0_eq_of_ev0S_eq hr C i m (hz.trans (map_zero _).symm)
      rw [map_zero] at this
      exact evNodePt0_nodeWb_ne_zero hr C i m this
    have hd_mem : ∀ l : Fin (r - 1),
        d * locAwayLiftOfDvd (dvd_mul_left (compLin C 0 0 0) f) (compLocalGen0 hr C 0 0 l) ∈
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f'))
            (combIdeal0 C) := fun l ↦ by
      rw [hd_eq, hlift_sp l, ← map_mul, ← map_ideal_locAwayLiftOfDvd (dvd_mul_right f _)]
      exact Ideal.mem_map_of_mem _ (nodeB0_mul_nodeVerSp_mem hr C i m l)
    refine ⟨d, ?_, hd_mem, fun l ↦ ?_⟩
    · rw [hd_eq, evLocComp_locAwayLiftOfDvd C 0 0 (dvd_mul_right f _) hf']; exact hb_ne
    · have harg : (⟨d * locAwayLiftOfDvd (dvd_mul_left (compLin C 0 0 0) f)
            (compLocalGen0 hr C 0 0 l), hd_mem l⟩ :
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f')) (combIdeal0 C)) =
          ⟨locAwayLiftOfDvd (dvd_mul_right f (compLin C 0 0 0))
            (algebraMap (MvPolynomial (Fin r) k) _ (nodeB0 hr C i m) * nodeVerSp hr C i m l),
            by rw [map_mul, ← hd_eq, ← hlift_sp l]; exact hd_mem l⟩ :=
        Subtype.ext (by dsimp only; rw [map_mul, ← hd_eq, ← hlift_sp l])
      rw [harg, evLocCompQuot_restrictNormalOfDvd C 0 0 (combIdeal0 C) (combIdeal0_le_ker C 0)
        (dvd_mul_right f _) hf' φ
        ⟨algebraMap (MvPolynomial (Fin r) k) _ (nodeB0 hr C i m) * nodeVerSp hr C i m l,
          nodeB0_mul_nodeVerSp_mem hr C i m l⟩, hsp l, hd_eq,
        evLocComp_locAwayLiftOfDvd C 0 0 (dvd_mul_right f _) hf']
      rfl
  · by_cases hi : α = i.succ
    · subst hi
      let d : Localization.Away f' :=
        algebraMap (MvPolynomial (Fin r) k) (Localization.Away f') (nodeA0 hr C i m)
      have hlift_th : ∀ l : Fin (r - 1),
          locAwayLiftOfDvd (dvd_mul_left (compLin C i.succ 0 0) f)
              (compLocalGen0 hr C i.succ 0 l) =
            locAwayLiftOfDvd (dvd_mul_right f (compLin C i.succ 0 0)) (nodeVerTh hr C i m l) :=
        fun l ↦ by
          change _ = locAwayLiftOfDvd (dvd_mul_right f (compLin C i.succ 0 0))
            (locAwayLiftOfDvd (compLinTooth_dvd_sNode0 hr C i m) (compLocalGen0 hr C i.succ 0 l))
          have hring : (locAwayLiftOfDvd (dvd_mul_right f (compLin C i.succ 0 0))).comp
              (locAwayLiftOfDvd (compLinTooth_dvd_sNode0 hr C i m)) =
              locAwayLiftOfDvd (dvd_mul_left (compLin C i.succ 0 0) f) := by
            apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C i.succ 0 0))
            refine RingHom.ext fun p ↦ ?_
            simp only [RingHom.comp_apply, locAwayLiftOfDvd_algebraMap]
          exact (RingHom.congr_fun hring (compLocalGen0 hr C i.succ 0 l)).symm
      have hd_eq : d = locAwayLiftOfDvd (dvd_mul_right f (compLin C i.succ 0 0))
          (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f) (nodeA0 hr C i m)) :=
        (locAwayLiftOfDvd_algebraMap _ _).symm
      have ha_ne :
          ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m)) ≠ 0 := by
        rw [ev1S_nodeA0_eq]
        refine mul_ne_zero (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)) ?_
        intro hz
        have := evNodePt0_eq_of_ev1S_eq hr C i m (hz.trans (map_zero _).symm)
        rw [map_zero] at this
        exact evNodePt0_nodeWa_ne_zero hr C i m this
      have hd_mem : ∀ l : Fin (r - 1),
          d * locAwayLiftOfDvd (dvd_mul_left (compLin C i.succ 0 0) f)
              (compLocalGen0 hr C i.succ 0 l) ∈
            Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f'))
              (combIdeal0 C) := fun l ↦ by
        rw [hd_eq, hlift_th l, ← map_mul, ← map_ideal_locAwayLiftOfDvd (dvd_mul_right f _)]
        exact Ideal.mem_map_of_mem _ (nodeA0_mul_nodeVerTh_mem hr C i m l)
      refine ⟨d, ?_, hd_mem, fun l ↦ ?_⟩
      · rw [hd_eq, evLocComp_locAwayLiftOfDvd C i.succ 0 (dvd_mul_right f _) hf']; exact ha_ne
      · have harg : (⟨d * locAwayLiftOfDvd (dvd_mul_left (compLin C i.succ 0 0) f)
              (compLocalGen0 hr C i.succ 0 l), hd_mem l⟩ :
            Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f'))
              (combIdeal0 C)) =
            ⟨locAwayLiftOfDvd (dvd_mul_right f (compLin C i.succ 0 0))
              (algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m) * nodeVerTh hr C i m l),
              by rw [map_mul, ← hd_eq, ← hlift_th l]; exact hd_mem l⟩ :=
          Subtype.ext (by dsimp only; rw [map_mul, ← hd_eq, ← hlift_th l])
        rw [harg, evLocCompQuot_restrictNormalOfDvd C i.succ 0 (combIdeal0 C)
          (combIdeal0_le_ker C i.succ) (dvd_mul_right f _) hf' φ
          ⟨algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m) * nodeVerTh hr C i m l,
            nodeA0_mul_nodeVerTh_mem hr C i m l⟩, hth l, hd_eq,
          evLocComp_locAwayLiftOfDvd C i.succ 0 (dvd_mul_right f _) hf']
        rfl
    · exfalso
      have htop := sNode0_other_compIdeal_eq_top hr C i m α h0 hi
      have hker : RingHom.ker (evLocComp C α 0 f hf).toRingHom = ⊤ := by
        rw [ker_evLocComp]; exact htop
      have h1 : (1 : Localization.Away f) ∈ RingHom.ker (evLocComp C α 0 f hf).toRingHom := by
        rw [hker]; trivial
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one] at h1
      exact one_ne_zero h1

end RealizesQ

end AlgebraicGeometry
