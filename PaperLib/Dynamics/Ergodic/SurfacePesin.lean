/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Ergodic.PesinLamination
public import PaperLib.Dynamics.Ergodic.ProductSpectrum
public import Mathlib.Geometry.Manifold.Riemannian.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Surface Non-Uniform Hyperbolicity and Iterate-Complete Pesin Laminations

Textbook definitions and ergodicity criteria for non-uniformly hyperbolic surface maps and
iterate-complete Pesin laminations on pseudometric and compact metric probability spaces:

1. **Surface non-uniform hyperbolicity (`PaperLib.Dynamics.IsSurfaceNonUniformlyHyperbolic`)**:
   everywhere manifold differentiability together with `μ`-almost everywhere existence of nonzero
   contracted and expanded tangent vectors whose forward derivative norms have strictly negative
   and strictly positive Lyapunov exponential growth rates, together with invariance under
   positive iterates (`IsSurfaceNonUniformlyHyperbolic.iterate`), transfer under absolute continuity
   (`IsSurfaceNonUniformlyHyperbolic.absolutelyContinuous`), and non-hyperbolicity of the identity
   map (`not_isSurfaceNonUniformlyHyperbolic_id`).
2. **Iterate-complete Pesin laminations (`PaperLib.MeasureTheory.HasIteratePesinLamination`)**:
   forward invariance of the local stable plaque family `Wsloc` together with Pesin laminations,
   unstable boundary exit, and return transversal holonomy for every positive iterate `f^[n]`
   (`n ≥ 1`), together with iterate inheritance (`HasIteratePesinLamination.iterate`),
   per-iterate ergodicity (`HasIteratePesinLamination.ergodic_iterate`), and total ergodicity on
   compact metric spaces (`isTotallyErgodic_of_iteratePesinLamination`).

## Main definitions

- `PaperLib.Dynamics.IsSurfaceNonUniformlyHyperbolic`: non-uniform hyperbolicity of a self-map
  on a 2-dimensional Riemannian manifold with respect to a measure `μ`.
- `PaperLib.MeasureTheory.HasIteratePesinLamination`: iterate-complete Pesin lamination predicate
  on a pseudometric measurable space.

## Main results

- `PaperLib.Dynamics.isSurfaceNonUniformlyHyperbolic_iff`,
  `PaperLib.Dynamics.IsSurfaceNonUniformlyHyperbolic.mdifferentiable`,
  `PaperLib.Dynamics.IsSurfaceNonUniformlyHyperbolic.absolutelyContinuous`,
  `PaperLib.Dynamics.IsSurfaceNonUniformlyHyperbolic.iterate`,
  `PaperLib.Dynamics.not_isSurfaceNonUniformlyHyperbolic_id`.
- `PaperLib.MeasureTheory.hasIteratePesinLamination_iff`,
  `PaperLib.MeasureTheory.HasIteratePesinLamination.mapsTo`,
  `PaperLib.MeasureTheory.HasIteratePesinLamination.iterate`,
  `PaperLib.MeasureTheory.HasIteratePesinLamination.ergodic_iterate`,
  `PaperLib.MeasureTheory.isTotallyErgodic_of_iteratePesinLamination`.

## References

- Ya. B. Pesin (1977), *Characteristic Lyapunov exponents and smooth ergodic theory*,
  *Russian Mathematical Surveys* **32**(4), 55–114
  (DOI: `10.1070/rm1977v032n04abeh001639`).
- F. Ledrappier and L.-S. Young (1985), *The metric entropy of diffeomorphisms: Part I*,
  *Ann. of Math.* (2) **122**(3), 509–539 (DOI: `10.2307/1971328`).
- L. Barreira and Ya. B. Pesin (2007), *Nonuniform Hyperbolicity*, Encyclopedia of Mathematics and
  its Applications **115**, Cambridge University Press, Cambridge
  (DOI: `10.1017/cbo9781107326026`, ISBN `978-0-521-83258-8`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology Bundle Manifold
open scoped ENNReal NNReal Manifold

namespace PaperLib

/-! ### 1. Surface non-uniform hyperbolicity -/

namespace Dynamics

section SurfaceDef

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)]

/-- Non-uniform hyperbolicity of a differentiable map `f : M → M` with respect to a measure `μ`
on a 2-dimensional Riemannian manifold: `f` is differentiable everywhere and `μ`-almost every point
`x` admits nonzero tangent vectors `v⁻, v⁺` with eventually nonzero forward derivatives having
strictly negative and strictly positive asymptotic Lyapunov exponential growth rates under `mfderiv`
along `f^[n]`. -/
@[expose]
def IsSurfaceNonUniformlyHyperbolic (f : M → M) (μ : Measure M) : Prop :=
  MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f ∧
  ∀ᵐ x ∂μ,
    ∃ (vNeg vPos : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
      (cNeg cPos : ℝ), vNeg ≠ 0 ∧ vPos ≠ 0 ∧ cNeg < 0 ∧ 0 < cPos ∧
      (∀ᶠ n : ℕ in atTop,
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (f^[n]) x) vNeg ≠ 0 ∧
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (f^[n]) x) vPos ≠ 0) ∧
      Tendsto (fun n : ℕ ↦
        Real.log ‖(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (f^[n]) x) vNeg‖ / (n : ℝ)) atTop (𝓝 cNeg) ∧
      Tendsto (fun n : ℕ ↦
        Real.log ‖(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (f^[n]) x) vPos‖ / (n : ℝ)) atTop (𝓝 cPos)

/-- Logical characterization of `PaperLib.Dynamics.IsSurfaceNonUniformlyHyperbolic`. -/
lemma isSurfaceNonUniformlyHyperbolic_iff {f : M → M} {μ : Measure M} :
    IsSurfaceNonUniformlyHyperbolic f μ ↔
      MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f ∧
      ∀ᵐ x ∂μ,
        ∃ (vNeg vPos : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
          (cNeg cPos : ℝ), vNeg ≠ 0 ∧ vPos ≠ 0 ∧ cNeg < 0 ∧ 0 < cPos ∧
          (∀ᶠ n : ℕ in atTop,
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (f^[n]) x) vNeg ≠ 0 ∧
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (f^[n]) x) vPos ≠ 0) ∧
          Tendsto (fun n : ℕ ↦
            Real.log ‖(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (f^[n]) x) vNeg‖ / (n : ℝ)) atTop (𝓝 cNeg) ∧
          Tendsto (fun n : ℕ ↦
            Real.log ‖(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (f^[n]) x) vPos‖ / (n : ℝ)) atTop (𝓝 cPos) := Iff.rfl

/-- Every surface non-uniformly hyperbolic map is everywhere manifold differentiable. -/
theorem IsSurfaceNonUniformlyHyperbolic.mdifferentiable {f : M → M} {μ : Measure M}
    (hf : IsSurfaceNonUniformlyHyperbolic f μ) :
    MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f :=
  hf.1

/-- Surface non-uniform hyperbolicity descends to any absolutely continuous measure `ν ≪ μ`. -/
theorem IsSurfaceNonUniformlyHyperbolic.absolutelyContinuous {f : M → M} {μ ν : Measure M}
    (hf : IsSurfaceNonUniformlyHyperbolic f μ) (hν : ν ≪ μ) :
    IsSurfaceNonUniformlyHyperbolic f ν :=
  ⟨hf.1, hν.ae_le hf.2⟩

omit [MeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)] in
private lemma mdifferentiable_iterate {f : M → M}
    (hf : MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f)
    (m : ℕ) :
    MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (f^[m]) := by
  induction m with
  | zero => exact mdifferentiable_id
  | succ k ih =>
    rw [Function.iterate_succ]
    exact ih.comp hf

/-- Surface non-uniform hyperbolicity is preserved by all positive iterates `f^[m]` (`m ≥ 1`). -/
theorem IsSurfaceNonUniformlyHyperbolic.iterate {f : M → M} {μ : Measure M}
    (hf : IsSurfaceNonUniformlyHyperbolic f μ) {m : ℕ} (hm : 1 ≤ m) :
    IsSurfaceNonUniformlyHyperbolic (f^[m]) μ := by
  refine ⟨mdifferentiable_iterate hf.1 m, ?_⟩
  filter_upwards [hf.2] with x hx
  rcases hx with ⟨vNeg, vPos, cNeg, cPos, hvNeg, hvPos, hcNeg, hcPos, hnz, htNeg, htPos⟩
  have hmul_tendsto : Tendsto (fun k : ℕ ↦ m * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by nlinarith⟩
  refine ⟨vNeg, vPos, (m : ℝ) * cNeg, (m : ℝ) * cPos, hvNeg, hvPos,
    mul_neg_of_pos_of_neg (by positivity) hcNeg, mul_pos (by positivity) hcPos, ?_, ?_, ?_⟩
  · filter_upwards [hmul_tendsto.eventually hnz] with k hk
    rw [← Function.iterate_mul]
    exact hk
  · have htSub : Tendsto (fun k : ℕ ↦
        (m : ℝ) * (Real.log ‖(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (f^[m * k]) x) vNeg‖ / ((m * k : ℕ) : ℝ)))
        atTop (𝓝 ((m : ℝ) * cNeg)) :=
      tendsto_const_nhds.mul (htNeg.comp hmul_tendsto)
    refine htSub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Function.iterate_mul]
    push_cast
    field_simp [hm_ne]
  · have htSub : Tendsto (fun k : ℕ ↦
        (m : ℝ) * (Real.log ‖(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (f^[m * k]) x) vPos‖ / ((m * k : ℕ) : ℝ)))
        atTop (𝓝 ((m : ℝ) * cPos)) :=
      tendsto_const_nhds.mul (htPos.comp hmul_tendsto)
    refine htSub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Function.iterate_mul]
    push_cast
    field_simp [hm_ne]

private lemma log_div_tendsto_zero (a : ℝ) :
    Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- For any nonzero measure `μ`, the identity map `id : M → M` is never surface non-uniformly
hyperbolic. -/
theorem not_isSurfaceNonUniformlyHyperbolic_id {μ : Measure M} [NeZero μ] :
    ¬ IsSurfaceNonUniformlyHyperbolic (id : M → M) μ := by
  rintro ⟨_, hae⟩
  obtain ⟨x, vNeg, _, cNeg, _, _, _, hcNeg, _, _, htNeg, _⟩ := hae.exists
  have hnorm_id (n : ℕ) :
      ‖(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((id : M → M)^[n]) x) vNeg‖ = ‖vNeg‖ := by
    rw [Function.iterate_id, mfderiv_id]
    rfl
  have ht0 : Tendsto (fun n : ℕ ↦
      Real.log ‖(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((id : M → M)^[n]) x) vNeg‖ / (n : ℝ))
      atTop (𝓝 0) :=
    (log_div_tendsto_zero (Real.log ‖vNeg‖)).congr fun n ↦ by rw [hnorm_id]
  linarith [tendsto_nhds_unique htNeg ht0]

end SurfaceDef

/-- Non-vacuity check for `PaperLib.Dynamics.IsSurfaceNonUniformlyHyperbolic`: on
`EuclideanSpace ℝ (Fin 2)` with `Measure.dirac 0`, the hyperbolic diagonal linear map
`!₂[2 * x 0, (1 / 2) * x 1]` satisfies `IsSurfaceNonUniformlyHyperbolic`, whereas `id` does not. -/
example :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let mE2 : MeasurableSpace E2 := borel E2
    let f : E2 → E2 := fun x ↦ !₂[2 * x 0, (1 / 2 : ℝ) * x 1]
    Nontrivial E2 ∧
      @IsSurfaceNonUniformlyHyperbolic E2 _ mE2 _ _ f (@Measure.dirac E2 mE2 0) ∧
      ¬ @IsSurfaceNonUniformlyHyperbolic E2 _ mE2 _ _ (id : E2 → E2) (@Measure.dirac E2 mE2 0) := by
  intro E2 mE2 f
  let _ : MeasurableSpace E2 := mE2
  have _ : BorelSpace E2 := ⟨rfl⟩
  let diagCLM (a b : ℝ) : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[a * x 0, b * x 1]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · change a * (x.ofLp 0 + y.ofLp 0) = a * x.ofLp 0 + a * y.ofLp 0; ring
        · change b * (x.ofLp 1 + y.ofLp 1) = b * x.ofLp 1 + b * y.ofLp 1; ring
      map_smul' := fun r x ↦ by
        ext i; fin_cases i
        · change a * (r * x.ofLp 0) = r * (a * x.ofLp 0); ring
        · change b * (r * x.ofLp 1) = r * (b * x.ofLp 1); ring }
  let L : E2 →L[ℝ] E2 := diagCLM 2 (1 / 2)
  have hf_eq : f = L := rfl
  have hL_iter (n : ℕ) (x : E2) :
      f^[n] x = !₂[(2 : ℝ) ^ n * x 0, (1 / 2 : ℝ) ^ n * x 1] := by
    induction n with
    | zero => ext i; fin_cases i <;> simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext i
      fin_cases i <;> simp [f, pow_succ'] <;> ring
  have hL_clm (n : ℕ) :
      ∃ Ln : E2 →L[ℝ] E2, f^[n] = Ln ∧
        ∀ v : E2, Ln v = !₂[(2 : ℝ) ^ n * v 0, (1 / 2 : ℝ) ^ n * v 1] :=
    ⟨diagCLM ((2 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n), funext (hL_iter n), fun _ ↦ rfl⟩
  have hmf_eq (n : ℕ) (x : E2) (v : TangentSpace 𝓘(ℝ, E2) x) :
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f^[n]) x) v =
        diagCLM ((2 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) v := by
    obtain ⟨Ln, hfn, hLn⟩ := hL_clm n
    have hfd : HasFDerivAt (f^[n]) Ln x := by rw [hfn]; exact Ln.hasFDerivAt
    have hmd : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f^[n]) x Ln := hfd.hasMFDerivAt
    rw [hmd.mfderiv]
    exact hLn v
  have hf_mdiff : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E2) f := by
    rw [hf_eq]
    intro x
    exact L.differentiableAt.mdifferentiableAt
  refine ⟨inferInstance, ⟨hf_mdiff, ?_⟩, not_isSurfaceNonUniformlyHyperbolic_id⟩
  have hx0 : ∀ᵐ x ∂Measure.dirac (0 : E2), x ∈ ({(0 : E2)} : Set E2) := ae_iff.mpr (by simp)
  filter_upwards [hx0] with x hx
  obtain rfl : x = 0 := hx
  let e₀ : TangentSpace 𝓘(ℝ, E2) (0 : E2) := (!₂[1, 0] : E2)
  let e₁ : TangentSpace 𝓘(ℝ, E2) (0 : E2) := (!₂[0, 1] : E2)
  have he₀_ne : e₀ ≠ 0 := by
    intro h; have h0 := congrArg (fun z : E2 ↦ z.ofLp 0) h
    change (1 : ℝ) = 0 at h0; norm_num at h0
  have he₁_ne : e₁ ≠ 0 := by
    intro h; have h1 := congrArg (fun z : E2 ↦ z.ofLp 1) h
    change (1 : ℝ) = 0 at h1; norm_num at h1
  have hf_iter_zero (n : ℕ) : f^[n] (0 : E2) = 0 := by
    rw [hL_iter]; ext i; fin_cases i <;> simp
  have hnorm_heq : ∀ {y : E2} (hy : y = 0) (v : TangentSpace 𝓘(ℝ, E2) y)
      (w : TangentSpace 𝓘(ℝ, E2) (0 : E2)), HEq v w → ‖v‖ = ‖w‖ := by
    rintro y rfl v w hvw; cases hvw; rfl
  have hnorm_e₀ (n : ℕ) :
      ‖(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f^[n]) 0) e₀‖ = (2 : ℝ) ^ n * ‖e₀‖ := by
    have hm : HEq ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f^[n]) 0) e₀) ((2 : ℝ) ^ n • e₀) := by
      refine heq_of_eq (Eq.trans (hmf_eq n 0 e₀) ?_)
      apply PiLp.ext
      intro i; fin_cases i
      · change (2 : ℝ) ^ n * 1 = (2 : ℝ) ^ n * 1; rfl
      · change (1 / 2 : ℝ) ^ n * 0 = (2 : ℝ) ^ n * 0; ring
    rw [hnorm_heq (hf_iter_zero n) _ _ hm, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnorm_e₁ (n : ℕ) :
      ‖(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f^[n]) 0) e₁‖ = (1 / 2 : ℝ) ^ n * ‖e₁‖ := by
    have hm : HEq ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f^[n]) 0) e₁) ((1 / 2 : ℝ) ^ n • e₁) := by
      refine heq_of_eq (Eq.trans (hmf_eq n 0 e₁) ?_)
      apply PiLp.ext
      intro i; fin_cases i
      · change (2 : ℝ) ^ n * 0 = (1 / 2 : ℝ) ^ n * 0; ring
      · change (1 / 2 : ℝ) ^ n * 1 = (1 / 2 : ℝ) ^ n * 1; rfl
    rw [hnorm_heq (hf_iter_zero n) _ _ hm, norm_smul, Real.norm_of_nonneg (by positivity)]
  have he₀_norm_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
  have he₁_norm_pos : 0 < ‖e₁‖ := norm_pos_iff.mpr he₁_ne
  refine ⟨e₁, e₀, -Real.log 2, Real.log 2, he₁_ne, he₀_ne,
    neg_lt_zero.mpr (Real.log_pos (by norm_num)), Real.log_pos (by norm_num), ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun n ↦ ⟨fun h0 ↦ by
      have := congrArg norm h0
      rw [hnorm_e₁, norm_zero] at this
      exact (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n) he₁_norm_pos).ne' this,
      fun h0 ↦ by
        have := congrArg norm h0
        rw [hnorm_e₀, norm_zero] at this
        exact (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n) he₀_norm_pos).ne' this⟩
  · have hadd0 : -Real.log 2 + 0 = -Real.log 2 := add_zero _
    rw [← hadd0]
    refine ((tendsto_const_nhds (x := -Real.log 2)).add
        (log_div_tendsto_zero (Real.log ‖e₁‖))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hnorm_e₁, Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n).ne'
        he₁_norm_pos.ne', Real.log_pow, one_div, Real.log_inv, mul_neg, add_div, neg_div,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  · have hadd0 : Real.log 2 + 0 = Real.log 2 := add_zero _
    rw [← hadd0]
    refine ((tendsto_const_nhds (x := Real.log 2)).add
        (log_div_tendsto_zero (Real.log ‖e₀‖))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hnorm_e₀, Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne'
        he₀_norm_pos.ne', Real.log_pow, add_div,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

end Dynamics

/-! ### 2. Iterate-complete Pesin laminations and total ergodicity -/

namespace MeasureTheory

/-- **Iterate-complete Pesin lamination property on pseudometric measurable spaces**: `Wsloc` is
forward `f`-invariant (`MapsTo f (Wsloc z) (Wsloc (f z))` for all `z`) and every positive iterate
`f^[n]` (`n ≥ 1`) admits a Pesin lamination (`IsPesinLamination`) with stable exit across
unstable boundaries (`HasStableExitAcrossUnstable`) and local return transversal holonomy
(`HasReturnTransversalHolonomy`). -/
@[expose]
def HasIteratePesinLamination {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (f : M → M) (μ : Measure M) (Wsloc : M → Set M) : Prop :=
  (∀ z : M, MapsTo f (Wsloc z) (Wsloc (f z))) ∧
  ∀ n : ℕ, 1 ≤ n →
    ∃ (isRect : SURectangle M → Prop) (block : ℕ → Set M),
      IsPesinLamination (f^[n]) μ isRect block Wsloc ∧
      HasStableExitAcrossUnstable (f^[n]) isRect block Wsloc ∧
      HasReturnTransversalHolonomy (f^[n]) μ isRect block Wsloc

/-- Logical characterization of `PaperLib.MeasureTheory.HasIteratePesinLamination`. -/
lemma hasIteratePesinLamination_iff {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {f : M → M} {μ : Measure M} {Wsloc : M → Set M} :
    HasIteratePesinLamination f μ Wsloc ↔
      (∀ z : M, MapsTo f (Wsloc z) (Wsloc (f z))) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (isRect : SURectangle M → Prop) (block : ℕ → Set M),
          IsPesinLamination (f^[n]) μ isRect block Wsloc ∧
          HasStableExitAcrossUnstable (f^[n]) isRect block Wsloc ∧
          HasReturnTransversalHolonomy (f^[n]) μ isRect block Wsloc := Iff.rfl

/-- Local stable plaques of an iterate-complete Pesin lamination are forward `f`-invariant. -/
theorem HasIteratePesinLamination.mapsTo {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {f : M → M} {μ : Measure M} {Wsloc : M → Set M}
    (hPesin : HasIteratePesinLamination f μ Wsloc) (z : M) :
    MapsTo f (Wsloc z) (Wsloc (f z)) :=
  hPesin.1 z

/-- An iterate-complete Pesin lamination for `f` induces one for every positive iterate
`f^[m]` (`m ≥ 1`). -/
theorem HasIteratePesinLamination.iterate {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {f : M → M} {μ : Measure M} {Wsloc : M → Set M}
    (hPesin : HasIteratePesinLamination f μ Wsloc) {m : ℕ} (hm : 1 ≤ m) :
    HasIteratePesinLamination (f^[m]) μ Wsloc := by
  refine ⟨fun z ↦ mapsTo_Wsloc_iterate hPesin.1 m z, fun n hn ↦ ?_⟩
  obtain ⟨isRect, block, hP, hExit, hRet⟩ := hPesin.2 (m * n) (Nat.mul_pos hm hn)
  rw [Function.iterate_mul] at hP hExit hRet
  exact ⟨isRect, block, hP, hExit, hRet⟩

section ErgodicTheorems

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Per-iterate Pesin ergodicity on compact metric spaces**: if `f` is continuous and
`μ`-preserving, admits an iterate-complete Pesin lamination `HasIteratePesinLamination f μ Wsloc`
with uniformly large global stable leaves (`∀ᵐ x ∂μ, δ < Metric.diam (globalStable f Wsloc x)`),
and a positive iterate `f^[n]` (`n ≥ 1`) is topologically transitive, then `f^[n]` is ergodic
with respect to `μ`. -/
theorem HasIteratePesinLamination.ergodic_iterate {f : M → M} {μ : Measure M}
    [IsProbabilityMeasure μ] [IsUnifLocDoublingMeasure μ] [Measure.IsOpenPosMeasure μ]
    (hc : Continuous f) (hmp : MeasurePreserving f μ μ)
    {Wsloc : M → Set M} (hPesin : HasIteratePesinLamination f μ Wsloc)
    {n : ℕ} (hn : 1 ≤ n) (htrans : _root_.Dynamics.IsTopologicallyTransitive (f^[n]))
    {δ : ℝ} (hδ : 0 < δ) (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (globalStable f Wsloc x)) :
    Ergodic (f^[n]) μ := by
  obtain ⟨isRect, block, hP, hExit, hRet⟩ := hPesin.2 n hn
  have hLarge_n : ∀ᵐ x ∂μ, δ < Metric.diam (globalStable (f^[n]) Wsloc x) :=
    hLarge.mono fun x hx ↦ by rwa [globalStable_iterate_eq_of_mapsTo hPesin.1 hn x]
  exact ergodic_of_pesinLamination (hc.iterate n) (hmp.iterate n) htrans hP hExit hRet hδ hLarge_n

/-- **Total Pesin ergodicity on compact metric spaces**: under total topological transitivity
`∀ n ≥ 1, Dynamics.IsTopologicallyTransitive (f^[n])`, any continuous `μ`-preserving map
`f : M → M` admitting `HasIteratePesinLamination f μ Wsloc` with uniformly large global stable
leaves (`∀ᵐ x ∂μ, δ < Metric.diam (globalStable f Wsloc x)`) is totally ergodic
(`IsTotallyErgodic f μ`, and in particular every positive iterate `f^[n]` and `f` itself are
ergodic). -/
theorem isTotallyErgodic_of_iteratePesinLamination {f : M → M} {μ : Measure M}
    [IsProbabilityMeasure μ] [IsUnifLocDoublingMeasure μ] [Measure.IsOpenPosMeasure μ]
    (hc : Continuous f) (hmp : MeasurePreserving f μ μ)
    (htrans : ∀ n : ℕ, 1 ≤ n → _root_.Dynamics.IsTopologicallyTransitive (f^[n]))
    (Wsloc : M → Set M) (hPesin : HasIteratePesinLamination f μ Wsloc)
    {δ : ℝ} (hδ : 0 < δ) (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (globalStable f Wsloc x)) :
    IsTotallyErgodic f μ :=
  isTotallyErgodic_iff.mpr fun n hn ↦
    hPesin.ergodic_iterate hc hmp hn (htrans n hn) hδ hLarge

end ErgodicTheorems

private lemma ergodic_dirac_discrete {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (z : X) :
    Ergodic (id : X → X) (Measure.dirac z) := by
  refine ⟨MeasurePreserving.id (Measure.dirac z), ⟨fun s _ _ ↦ ?_⟩⟩
  rw [Filter.eventuallyEmptyOrUniv_iff]
  by_cases hz : z ∈ s
  · left; rw [ae_iff]; simp [hz]
  · right; rw [ae_iff]; simp [hz]

/-- Non-vacuity and sharpness check for `PaperLib.MeasureTheory.HasIteratePesinLamination`: on
`{0, 1} ⊆ ℝ` with the uniform probability measure, `id` with singleton leaves satisfies
`HasIteratePesinLamination`, whereas `id` with `Set.univ` leaves does not. -/
example :
    let TwoPt := ({(0 : ℝ), 1} : Set ℝ)
    let p0 : TwoPt := ⟨0, Or.inl rfl⟩
    let p1 : TwoPt := ⟨1, Or.inr rfl⟩
    let μ : Measure TwoPt := (1 / 2 : ℝ≥0∞) • Measure.dirac p0 +
      (1 / 2 : ℝ≥0∞) • Measure.dirac p1
    Nontrivial TwoPt ∧
      HasIteratePesinLamination (id : TwoPt → TwoPt) μ (fun x ↦ {x}) ∧
      ¬ HasIteratePesinLamination (id : TwoPt → TwoPt) μ (fun _ ↦ Set.univ) := by
  intro TwoPt p0 p1 μ
  have hp01 : p0 ≠ p1 := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [p0, p1] at this
  have hnt : Nontrivial TwoPt := ⟨⟨p0, p1, hp01⟩⟩
  have hcase (x : TwoPt) : x = p0 ∨ x = p1 := by
    rcases x with ⟨v, hv⟩
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hprob_μ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [one_div]
    exact ENNReal.inv_two_add_inv_two
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac p0) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac p1) := ⟨by simp⟩
  have hbasin_dirac (z : TwoPt) : ergodicBasin (id : TwoPt → TwoPt) (Measure.dirac z) = {z} := by
    ext x
    simp only [mem_ergodicBasin_iff, mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      let φ : C(TwoPt, ℝ) :=
        ⟨fun y ↦ if y = x then 1 else 0, continuous_of_discreteTopology⟩
      have hlim := h φ
      have havg (N : ℕ) : birkhoffAverage ℝ (id : TwoPt → TwoPt) φ N x =
          if N = 0 then 0 else 1 := by
        cases N with
        | zero => simp [birkhoffAverage]
        | succ k =>
          simp only [birkhoffAverage, birkhoffSum, Function.iterate_id, id_eq, smul_eq_mul,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          have hfx : φ x = 1 := by simp [φ]
          rw [hfx, mul_one, inv_mul_cancel₀ (by positivity)]
      have htend1 : Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ (id : TwoPt → TwoPt) φ N x)
          atTop (𝓝 1) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
          change 1 = birkhoffAverage ℝ (id : TwoPt → TwoPt) φ N x
          rw [havg N]
          simp [show N ≠ 0 by omega])
      have hint0 : ∫ y, φ y ∂(Measure.dirac z) = 0 := by
        rw [integral_dirac]
        change (if z = x then (1 : ℝ) else 0) = 0
        simp [Ne.symm hne]
      rw [hint0] at hlim
      linarith [tendsto_nhds_unique hlim htend1]
    · rintro rfl φ
      rw [integral_dirac]
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
        simp only [birkhoffAverage, birkhoffSum, Function.iterate_id, id_eq, smul_eq_mul,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul])
  have hhol_pt (x : TwoPt) :
      IsAbsContStableHolonomy μ (fun z : TwoPt ↦ {z})
        (Metric.ball x (1 / 2) ∩ Set.univ) {x} μ := by
    refine isAbsContStableHolonomy_of_holonomyProj measurable_id (fun y hy ↦ ?_)
      (by rw [Measure.map_id]; exact Measure.restrict_le_self.absolutelyContinuous)
    have hyx : y = x := by
      rcases hcase y with rfl | rfl <;> rcases hcase x with rfl | rfl <;> try rfl
      · have h1 : dist p0 p1 = 1 := by simp [Subtype.dist_eq, p0, p1]
        have h2 : dist p0 p1 < 1 / 2 := hy.1
        linarith
      · have h1 : dist p1 p0 = 1 := by simp [Subtype.dist_eq, p0, p1]
        have h2 : dist p1 p0 < 1 / 2 := hy.1
        linarith
    exact ⟨hyx, rfl⟩
  have hpos : HasIteratePesinLamination (id : TwoPt → TwoPt) μ (fun x ↦ {x}) := by
    refine ⟨fun z _ hz ↦ hz, fun n _ ↦ ?_⟩
    rw [Function.iterate_id]
    refine ⟨(fun R ↦ R.unstableMeasure₁ = μ ∧ R.unstableMeasure₂ = μ),
      (fun _ ↦ Set.univ), ?_, ?_, ?_⟩
    · refine ⟨fun _ ↦ MeasurableSet.univ, by simp [Set.iInter_const], fun _ ↦ rfl,
        fun _ _ hz ↦ hz, fun x y hy ↦ by rw [mem_singleton_iff.mp hy]; simp, ?_⟩
      refine Eventually.of_forall fun x k ε _ hε ↦ ?_
      let R : SURectangle TwoPt :=
        { unstable₁ := {x}
          unstable₂ := {x}
          unstableMeasure₁ := μ
          unstableMeasure₂ := μ
          stable₁ := {x}
          stable₂ := {x}
          interior := {x} }
      have hbox : R.box = {x} := by
        change ({x} ∪ {x} ∪ {x} ∪ {x} ∪ {x} : Set TwoPt) = {x}
        simp only [union_self]
      refine ⟨R, ⟨rfl, rfl⟩, isOpen_discrete _, singleton_nonempty x, mem_singleton x,
        by rw [hbox, Metric.diam_singleton]; exact hε,
        ⟨Measure.dirac x, inferInstance, ergodic_dirac_discrete x, ?_⟩,
        ⟨Measure.dirac x, inferInstance, ergodic_dirac_discrete x, ?_⟩,
        1 / 2, by norm_num, hhol_pt x, hhol_pt x⟩
      · rw [hbasin_dirac x, Set.sdiff_self, measure_empty]
      · rw [hbasin_dirac x, Set.sdiff_self, measure_empty]
    · intro R _ δ _ hdiam x _ hxLarge
      exfalso
      have hW : globalStable (id : TwoPt → TwoPt) (fun z ↦ {z}) x = {x} := by
        ext y; simp
      rw [hW, Metric.diam_singleton] at hxLarge
      have hdiam_nn : 0 ≤ Metric.diam R.box := Metric.diam_nonneg
      linarith
    · intro R _ _ x y ⟨hμ₁, hμ₂⟩ _ _ hyx
      simp only [Function.iterate_id] at hyx ⊢
      have hyx_eq : y = x := by simpa using hyx
      refine ⟨fun hy1 ↦ ⟨1 / 2, by norm_num, μ,
          hasLuzinNOn_of_measurableEmbedding_ac R.unstable₁ MeasurableEmbedding.id
            (by rw [hμ₁, Measure.map_id]),
          (hhol_pt x).mono_right (by
            rintro z rfl
            exact ⟨y, hy1, hyx_eq⟩)⟩,
        fun hy2 ↦ ⟨1 / 2, by norm_num, μ,
          hasLuzinNOn_of_measurableEmbedding_ac R.unstable₂ MeasurableEmbedding.id
            (by rw [hμ₂, Measure.map_id]),
          (hhol_pt x).mono_right (by
            rintro z rfl
            exact ⟨y, hy2, hyx_eq⟩)⟩⟩
  have hneg : ¬ HasIteratePesinLamination (id : TwoPt → TwoPt) μ (fun _ ↦ Set.univ) := by
    rintro ⟨_, hP⟩
    obtain ⟨_, _, hL, _, _⟩ := hP 1 le_rfl
    have htend : Tendsto (fun _ : ℕ ↦ dist p0 p1) atTop (𝓝 0) := by
      simpa [Function.iterate_id] using hL.2.2.2.2.1 p0 p1 trivial
    have h0 : dist p0 p1 = 0 := (tendsto_nhds_unique htend tendsto_const_nhds).symm
    have h1 : dist p0 p1 = 1 := by simp [Subtype.dist_eq, p0, p1]
    linarith
  exact ⟨hnt, hpos, hneg⟩

end MeasureTheory

end PaperLib
