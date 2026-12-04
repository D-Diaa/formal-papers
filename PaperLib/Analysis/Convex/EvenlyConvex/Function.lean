/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ClosedHull
public import PaperLib.Analysis.Convex.EvenlyConvex.Sets

/-!
# Evenly Convex Extended-Real Functions: Separation, Hull Comparison, and Witnesses

Extending `PaperLib.Analysis.Convex.EvenlyConvex.Sets` (which defines
`PaperLib.EvenlyConvex.IsEvenlyConvexFun` and `PaperLib.EvenlyConvex.evenlyConvexFunHull`),
this module develops:

1. **Epigraph separation and stability**:
   `PaperLib.EvenlyConvex.isEvenlyConvexFun_iff_forall_notMem_exists_strongDual`, bounded indexed
   pointwise suprema (`PaperLib.EvenlyConvex.IsEvenlyConvexFun.biSup`), continuous linear preimages
   (`PaperLib.EvenlyConvex.IsEvenlyConvexFun.preimage`), and vertical real translations
   (`PaperLib.EvenlyConvex.IsEvenlyConvexFun.add_const`).
2. **Hahn–Banach comparison & hull characterization**:
   `PaperLib.EvenlyConvex.isEvenlyConvexFun_iff_evenlyConvexFunHull_eq` and
   `PaperLib.EvenlyConvex.clconvFun_le_evenlyConvexFunHull` comparing `ConvexAnalysis.clconvFun`
   (`PaperLib.Analysis.Convex.ClosedHull`) with `PaperLib.EvenlyConvex.evenlyConvexFunHull`.
3. **Non-lower-semicontinuous witness**: `PaperLib.EvenlyConvex.nonLscEvenlyConvexExample` on `ℝ`,
   which is evenly convex yet fails to be lower semicontinuous at `0`.

## Main definitions

* `PaperLib.EvenlyConvex.nonLscEvenlyConvexExample`: concrete evenly convex function on `ℝ` that is
  not lower semicontinuous at `0`.

## Main results

* `PaperLib.EvenlyConvex.isEvenlyConvexFun_iff_forall_notMem_exists_strongDual`,
  `PaperLib.EvenlyConvex.IsEvenlyConvexFun.biSup`,
  `PaperLib.EvenlyConvex.IsEvenlyConvexFun.preimage`,
  `PaperLib.EvenlyConvex.IsEvenlyConvexFun.add_const`.
* `PaperLib.EvenlyConvex.isEvenlyConvexFun_iff_evenlyConvexFunHull_eq`,
  `PaperLib.EvenlyConvex.clconvFun_le_evenlyConvexFunHull`.
* `PaperLib.EvenlyConvex.nonLscEvenlyConvexExample_def`,
  `PaperLib.EvenlyConvex.nonLscEvenlyConvexExample_of_neg`,
  `PaperLib.EvenlyConvex.nonLscEvenlyConvexExample_of_nonneg`,
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_nonLscEvenlyConvexExample`,
  `PaperLib.EvenlyConvex.not_lowerSemicontinuous_nonLscEvenlyConvexExample`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI: `10.1515/9781400873173`.
* J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer (2001),
  DOI: `10.1007/978-3-642-56468-0`.
* A. Daniilidis and J. E. Martínez-Legaz, *Characterizations of evenly convex sets and evenly
  quasiconvex functions*, J. Math. Anal. Appl. **273** (2002), 58–66,
  DOI: `10.1016/s0022-247x(02)00206-8`.
* M. Volle, J. E. Martínez-Legaz, and J. Vicente-Pérez, *Duality for closed convex functions and
  evenly convex functions*, J. Optim. Theory Appl. **167** (2015), 985–997,
  DOI: `10.1007/s10957-013-0395-4`.
* M. D. Fajardo and J. Vidal, *Stable strong Fenchel and Lagrange duality for evenly convex
  optimization problems*, Optimization **65** (2016), 1675–1691,
  DOI: `10.1080/02331934.2016.1167207`.
-/

public section

open Set
open scoped Pointwise

namespace PaperLib.EvenlyConvex

section Core

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- Epigraph separation characterization of even convexity for functions `E → EReal`. -/
theorem isEvenlyConvexFun_iff_forall_notMem_exists_strongDual {f : E → EReal} :
    IsEvenlyConvexFun f ↔
      ∀ (x₀ : E) (r₀ : ℝ), (r₀ : EReal) < f x₀ →
        ∃ (l : StrongDual ℝ E) (a : ℝ),
          ∀ (x : E) (r : ℝ), f x ≤ r → l x + a * r < l x₀ + a * r₀ := by
  rw [isEvenlyConvexFun_def, isEvenlyConvex_iff_lt]
  constructor
  · intro h x₀ r₀ hr₀
    obtain ⟨φ, hφ⟩ := h (x₀, r₀) (by simpa [Set.mem_ofPred_eq, not_le] using hr₀)
    refine ⟨φ.comp (ContinuousLinearMap.inl ℝ E ℝ), φ (0, 1), fun x r hxr ↦ ?_⟩
    have hsplit (u : E) (t : ℝ) :
        φ (u, t) = φ.comp (ContinuousLinearMap.inl ℝ E ℝ) u + φ (0, 1) * t := by
      have hu : (u, t) = (u, 0) + t • ((0 : E), (1 : ℝ)) := by ext <;> simp
      rw [hu, map_add, map_smul, smul_eq_mul, mul_comm]
      rfl
    simpa only [← hsplit] using hφ (x, r) hxr
  · intro h p hp
    simp only [Set.mem_ofPred_eq, not_le] at hp
    obtain ⟨l, a, hla⟩ := h p.1 p.2 hp
    refine ⟨l.comp (ContinuousLinearMap.fst ℝ E ℝ) + a • ContinuousLinearMap.snd ℝ E ℝ,
      fun q hq ↦ ?_⟩
    simpa [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] using
      hla q.1 q.2 hq

/-- Pointwise bounded indexed suprema preserve even convexity of functions. -/
theorem IsEvenlyConvexFun.biSup {ι : Type*} {s : Set ι} {F : ι → E → EReal}
    (hF : ∀ i ∈ s, IsEvenlyConvexFun (F i)) : IsEvenlyConvexFun (⨆ i ∈ s, F i) := by
  have heq : (⨆ i ∈ s, F i) = fun x ↦ ⨆ i, ⨆ (_ : i ∈ s), F i x := by
    ext x
    simp only [iSup_apply]
  rw [heq]
  exact isEvenlyConvexFun_iSup fun i ↦ isEvenlyConvexFun_iSup fun hi ↦ hF i hi

/-- Precomposition with a continuous linear map preserves even convexity of functions. -/
theorem IsEvenlyConvexFun.preimage {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (T : F →L[ℝ] E) {f : E → EReal} (hf : IsEvenlyConvexFun f) :
    IsEvenlyConvexFun (fun y ↦ f (T y)) := by
  rw [isEvenlyConvexFun_def] at hf ⊢
  let φ : F × ℝ →L[ℝ] E × ℝ := T.prodMap (ContinuousLinearMap.id ℝ ℝ)
  have heq : {p : F × ℝ | f (T p.1) ≤ p.2} = φ ⁻¹' {q : E × ℝ | f q.1 ≤ q.2} := by
    ext p
    simp [φ]
  rw [heq]
  exact hf.preimage φ

/-- Adding a real constant preserves even convexity of functions. -/
theorem IsEvenlyConvexFun.add_const {f : E → EReal} (hf : IsEvenlyConvexFun f) (r : ℝ) :
    IsEvenlyConvexFun (fun x ↦ f x + (r : EReal)) := by
  rw [isEvenlyConvexFun_def] at hf ⊢
  have heq : {p : E × ℝ | f p.1 + (r : EReal) ≤ p.2} =
      ((0 : E), r) +ᵥ {q : E × ℝ | f q.1 ≤ q.2} := by
    ext ⟨x, s⟩
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, Prod.exists, vadd_eq_add, Prod.mk_add_mk,
      zero_add, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨x, s - r, ?_, rfl, add_sub_cancel r s⟩
      induction hfx : f x with
      | bot => exact bot_le
      | top => simp [hfx] at h
      | coe u =>
        rw [hfx, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
        rw [EReal.coe_le_coe_iff]
        linarith
    · rintro ⟨t, ht, hft, rfl, hsum⟩
      rw [← hsum, add_comm r ht, EReal.coe_add]
      exact add_le_add hft le_rfl
  rw [heq]
  exact hf.vadd ((0 : E), r)

end Core

section Hulls

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- A function `f : E → EReal` is evenly convex iff it equals its evenly convex hull
`PaperLib.EvenlyConvex.evenlyConvexFunHull f`. -/
theorem isEvenlyConvexFun_iff_evenlyConvexFunHull_eq {f : E → EReal} :
    IsEvenlyConvexFun f ↔ evenlyConvexFunHull f = f :=
  ⟨IsEvenlyConvexFun.evenlyConvexFunHull_eq, fun h ↦ h ▸ isEvenlyConvexFun_evenlyConvexFunHull f⟩

/-- In a locally convex real vector space, the lower semicontinuous convex hull
`ConvexAnalysis.clconvFun f` lies below the evenly convex hull
`PaperLib.EvenlyConvex.evenlyConvexFunHull f`. -/
theorem clconvFun_le_evenlyConvexFunHull [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (f : E → EReal) :
    ConvexAnalysis.clconvFun f ≤ evenlyConvexFunHull f :=
  le_evenlyConvexFunHull
    (isEvenlyConvexFun_of_lowerSemicontinuous (ConvexAnalysis.convex_epigraph_clconvFun f)
      (ConvexAnalysis.lowerSemicontinuous_clconvFun f))
    (ConvexAnalysis.clconvFun_le f)

end Hulls

section Witness

/-- A concrete evenly convex extended-real function on `ℝ` (`x ↦ x^2` on `x < 0` and `⊤` on
`x ≥ 0`) that is not lower semicontinuous. -/
noncomputable def nonLscEvenlyConvexExample (x : ℝ) : EReal :=
  if x < 0 then ((x ^ 2 : ℝ) : EReal) else ⊤

/-- Definitional expansion of `PaperLib.EvenlyConvex.nonLscEvenlyConvexExample`. -/
theorem nonLscEvenlyConvexExample_def (x : ℝ) :
    nonLscEvenlyConvexExample x = if x < 0 then ((x ^ 2 : ℝ) : EReal) else ⊤ := by exact rfl

/-- Evaluation of `nonLscEvenlyConvexExample` on `x < 0`. -/
@[simp]
theorem nonLscEvenlyConvexExample_of_neg {x : ℝ} (hx : x < 0) :
    nonLscEvenlyConvexExample x = ((x ^ 2 : ℝ) : EReal) := by
  simp [nonLscEvenlyConvexExample_def, hx]

/-- Evaluation of `nonLscEvenlyConvexExample` on `0 ≤ x`. -/
@[simp]
theorem nonLscEvenlyConvexExample_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    nonLscEvenlyConvexExample x = ⊤ := by
  simp [nonLscEvenlyConvexExample_def, not_lt_of_ge hx]

/-- `PaperLib.EvenlyConvex.nonLscEvenlyConvexExample` is evenly convex on `ℝ`. -/
theorem isEvenlyConvexFun_nonLscEvenlyConvexExample :
    IsEvenlyConvexFun nonLscEvenlyConvexExample := by
  rw [isEvenlyConvexFun_iff_forall_notMem_exists_strongDual]
  intro x₀ r₀ hr₀
  by_cases hx₀ : 0 ≤ x₀
  · refine ⟨ContinuousLinearMap.id ℝ ℝ, 0, fun x r hxr ↦ ?_⟩
    have hx : x < 0 := by
      by_contra hnx
      rw [nonLscEvenlyConvexExample_of_nonneg (le_of_not_gt hnx)] at hxr
      exact absurd hxr (by simp)
    simpa only [ContinuousLinearMap.id_apply, zero_mul, add_zero] using lt_of_lt_of_le hx hx₀
  · push Not at hx₀
    rw [nonLscEvenlyConvexExample_of_neg hx₀, EReal.coe_lt_coe_iff] at hr₀
    refine ⟨(2 * x₀) • ContinuousLinearMap.id ℝ ℝ, -1, fun x r hxr ↦ ?_⟩
    have hx : x < 0 := by
      by_contra hnx
      rw [nonLscEvenlyConvexExample_of_nonneg (le_of_not_gt hnx)] at hxr
      exact absurd hxr (by simp)
    rw [nonLscEvenlyConvexExample_of_neg hx, EReal.coe_le_coe_iff] at hxr
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, neg_one_mul]
    nlinarith [sq_nonneg (x - x₀)]

/-- `PaperLib.EvenlyConvex.nonLscEvenlyConvexExample` fails to be lower semicontinuous at `0`. -/
theorem not_lowerSemicontinuous_nonLscEvenlyConvexExample :
    ¬ LowerSemicontinuous nonLscEvenlyConvexExample := by
  intro hlsc
  have hcl : IsClosed (nonLscEvenlyConvexExample ⁻¹' Set.Iic ((1 : ℝ) : EReal)) :=
    hlsc.isClosed_preimage ((1 : ℝ) : EReal)
  have hsub : nonLscEvenlyConvexExample ⁻¹' Set.Iic ((1 : ℝ) : EReal) = Set.Ico (-1 : ℝ) 0 := by
    ext x
    by_cases hx : x < 0
    · simp only [Set.mem_preimage, Set.mem_Iic, nonLscEvenlyConvexExample_of_neg hx,
        EReal.coe_le_coe_iff, Set.mem_Ico, hx, and_true]
      constructor <;> intro h <;> nlinarith
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      simp only [Set.mem_preimage, Set.mem_Iic, nonLscEvenlyConvexExample_of_nonneg hx0,
        top_le_iff, EReal.coe_ne_top, Set.mem_Ico, hx, and_false]
  rw [hsub] at hcl
  have h0cl : (0 : ℝ) ∈ closure (Set.Ico (-1 : ℝ) 0) := by
    rw [closure_Ico (by norm_num : (-1 : ℝ) ≠ 0)]
    exact ⟨by norm_num, le_rfl⟩
  rw [hcl.closure_eq] at h0cl
  exact (lt_irrefl (0 : ℝ)) h0cl.2

end Witness

end PaperLib.EvenlyConvex
