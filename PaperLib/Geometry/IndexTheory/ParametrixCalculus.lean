/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.ParametrixSymbol

/-!
# Parameter-Dependent Elliptic Parametrix Calculus

Recursive homogeneous parametrix symbol construction and local quantization identity for powers
`(Δ₁ + μ^{2d} · id)^N` of the elliptic Laplacian `Δ₁ = D^* D` in each chart of a `BallAtlas`.

## Main declarations
- `PaperLib.totalOpAction`, `PaperLib.opDropAction`, `PaperLib.paramSym`: symbolic action,
  degree-drop components, and recursive homogeneous parametrix terms of degree `-(2dN + k)`.
- `PaperLib.paramSymbolCutoff`, `PaperLib.paramRemSymbol`, `PaperLib.paramCommSymbol`: compactly
  supported parametrix, remainder, and commutator symbols with uniform-in-`μ ≥ 1` bounds and
  `PaperLib.localOpApply_quantize_paramSymbolCutoff_eq`.
-/

public section

open scoped Manifold ContDiff RealInnerProductSpace FourierTransform SchwartzMap LineDeriv
open MeasureTheory Filter Topology Real Bundle
open PaperLib.Analysis.Calculus PaperLib.Geometry.IndexTheory

noncomputable section

namespace PaperLib

open TauCeti

private theorem revzip_eq_nil_sum {n : ℕ} {A : Type*} [AddCommMonoid A]
    (w : List (Fin n)) (g : List (Fin n) × List (Fin n) → A) :
    (w.sublists'.revzip.map fun p ↦ if p.2 = [] then g p else 0).sum = g (w, []) := by
  induction w generalizing g with
  | nil => simp [List.revzip]
  | cons j js ih =>
    rw [List.revzip_sublists'_cons, List.map_append, List.map_map, List.map_map, List.sum_append]
    have h1 : (js.sublists'.revzip.map ((fun p ↦ if p.2 = [] then g p else 0) ∘
        Prod.map id (j :: ·))).sum = 0 := by
      have : ∀ p ∈ js.sublists'.revzip,
          ((fun p ↦ if p.2 = [] then g p else 0) ∘ Prod.map id (j :: ·)) p = 0 := by
        intro p _; simp
      rw [List.map_congr_left this, List.map_const', List.sum_replicate, smul_zero]
    rw [h1, zero_add]
    have heq : js.sublists'.revzip.map
          ((fun p ↦ if p.2 = [] then g p else 0) ∘ Prod.map (j :: ·) id) =
        js.sublists'.revzip.map (fun p ↦ if p.2 = [] then g (j :: p.1, p.2) else 0) :=
      List.map_congr_left fun ⟨_, _⟩ _ ↦ rfl
    rw [heq]
    exact ih (fun p ↦ g (j :: p.1, p.2))
private theorem clm_comp_finset_sum {ι V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    (t : Finset ι) (L : V' →L[ℂ] V') (f : ι → V' →L[ℂ] V') :
    L.comp (∑ x ∈ t, f x) = ∑ x ∈ t, L.comp (f x) := by
  apply ContinuousLinearMap.ext; intro v
  simp [ContinuousLinearMap.comp_apply, map_sum]
private theorem finset_sum_comp_clm {ι V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    (t : Finset ι) (f : ι → V' →L[ℂ] V') (R : V' →L[ℂ] V') :
    (∑ x ∈ t, f x).comp R = ∑ x ∈ t, (f x).comp R := by
  apply ContinuousLinearMap.ext; intro v
  simp [ContinuousLinearMap.comp_apply]

section ParametrixOp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {rV : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  {rW : ℕ}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]

/-- Total symbolic action of `(Δ₁ + μ^{2d})^N` in chart `i` on a parameter-dependent symbol `a`. -/
def totalOpAction (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N : ℕ)
    (a : CoordinateSpace n × CoordinateSpace n × ℝ →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV))
    (q : CoordinateSpace n × CoordinateSpace n × ℝ) :
    EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV) :=
  ∑ s ∈ Finset.range (N + 1),
    (((N.choose s : ℝ) * q.2.2 ^ ((d + d) * (N - s)) : ℝ) : ℂ) •
      ∑ k ∈ Finset.range ((d + d) * s + 1),
        ∑ α ∈ Finset.piAntidiag Finset.univ k,
          (localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α q.1).comp
            (symDiffWord (multiIndexWord α) (fun p ↦ a (p.1, p.2, q.2.2)) (q.1, q.2.1))

/-- Degree-drop-`j` homogeneous component of `totalOpAction`. -/
def opDropAction (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N j : ℕ)
    (a : CoordinateSpace n × CoordinateSpace n × ℝ →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV))
    (q : CoordinateSpace n × CoordinateSpace n × ℝ) :
    EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV) :=
  ∑ s ∈ Finset.range (N + 1),
    (((N.choose s : ℝ) * q.2.2 ^ ((d + d) * (N - s)) : ℝ) : ℂ) •
      ∑ k ∈ Finset.range ((d + d) * s + 1),
        ∑ α ∈ Finset.piAntidiag Finset.univ k,
          (localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α q.1).comp
            (((multiIndexWord α).sublists'.revzip.map fun p ↦
              if (d + d) * s - p.1.length = j then
                (p.1.map fun r ↦ Complex.I * (q.2.1 r : ℂ)).prod •
                  coordinateDeriv p.2 (fun z ↦ a (z, q.2.1, q.2.2)) q.1
              else 0).sum)

/-- The degree-drop component `opDropAction` vanishes whenever the drop `j` exceeds `2dN`. -/
theorem opDropAction_eq_zero_of_gt (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N : ℕ) {j : ℕ} (hj : (d + d) * N < j)
    (a : CoordinateSpace n × CoordinateSpace n × ℝ →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV))
    (q : CoordinateSpace n × CoordinateSpace n × ℝ) :
    opDropAction FrmV FrmW D i N j a q = 0 := by
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  rw [Finset.sum_eq_zero (fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_), smul_zero]
  have hzero : ∀ p ∈ (multiIndexWord α).sublists'.revzip,
      (if (d + d) * s - p.1.length = j then
        (p.1.map fun r ↦ Complex.I * (q.2.1 r : ℂ)).prod •
          coordinateDeriv p.2 (fun z ↦ a (z, q.2.1, q.2.2)) q.1
      else 0) = 0 := fun p _ ↦ by
    have hle : (d + d) * s - p.1.length ≤ (d + d) * N :=
      (Nat.sub_le _ _).trans (Nat.mul_le_mul_left (d + d) (Nat.lt_succ_iff.1 hs))
    simp [show (d + d) * s - p.1.length ≠ j by omega]
  rw [List.map_congr_left hzero, List.map_const', List.sum_replicate, smul_zero,
    ContinuousLinearMap.comp_zero]

/-- Summing `opDropAction` over `0 ≤ j ≤ 2dN` recovers `totalOpAction`. -/
theorem sum_opDropAction_eq_totalOpAction (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N : ℕ)
    {a : CoordinateSpace n × CoordinateSpace n × ℝ →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV)}
    {q : CoordinateSpace n × CoordinateSpace n × ℝ}
    (ha : ContDiffAt ℝ ∞ (fun z ↦ a (z, q.2.1, q.2.2)) q.1) :
    ∑ j ∈ Finset.range ((d + d) * N + 1), opDropAction FrmV FrmW D i N j a q =
      totalOpAction FrmV FrmW D i N a q := by
  simp only [opDropAction, totalOpAction]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  rw [← Finset.smul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [symDiffWord_eq_revzip_sum ha, ← clm_comp_finset_sum]
  congr 1
  have hlist_finset : ∀ (L : List (List (Fin n) × List (Fin n)))
      (f : List (Fin n) × List (Fin n) → ℕ →
        EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV)),
      ∑ j ∈ Finset.range ((d + d) * N + 1), (L.map fun p ↦ f p j).sum =
        (L.map fun p ↦ ∑ j ∈ Finset.range ((d + d) * N + 1), f p j).sum := by
    intro L f
    induction L with
    | nil => simp
    | cons p ps ih => simp [Finset.sum_add_distrib, ih]
  rw [hlist_finset]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  have hmem : (d + d) * s - p.1.length ∈ Finset.range ((d + d) * N + 1) := by
    rw [Finset.mem_range]
    have : (d + d) * s - p.1.length ≤ (d + d) * N :=
      (Nat.sub_le _ _).trans (Nat.mul_le_mul_left (d + d) (Nat.lt_succ_iff.1 hs))
    omega
  rw [Finset.sum_ite_eq _ _ _]
  simp [hmem]

/-- The zero-drop component `opDropAction ... 0 a` is left composition with `paramPrincipal` on
the chart plateau ball `Metric.ball 0 (bumpFour n).rIn`. -/
theorem opDropAction_zero_eq [FiniteDimensional ℝ F] [BoundarylessManifold I M]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N : ℕ)
    (a : CoordinateSpace n × CoordinateSpace n × ℝ →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV))
    {q : CoordinateSpace n × CoordinateSpace n × ℝ}
    (hy : q.1 ∈ Metric.ball 0 (bumpFour n).rIn) :
    opDropAction FrmV FrmW D i N 0 a q =
      (paramPrincipal FrmV FrmW D i N q).comp (a q) := by
  have hy42 : q.1 ∈ Metric.ball 0 (42 / 10) := bumpFour_rIn n ▸ hy
  rw [opDropAction, paramPrincipal_eq_binomial FrmV FrmW D i N hy42 q.2.1 q.2.2,
    finset_sum_comp_clm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ContinuousLinearMap.smul_comp]
  congr 1
  rw [Finset.sum_eq_single ((d + d) * s)]
  · rw [localPrincipalC_eq_sum, Finset.smul_sum, finset_sum_comp_clm]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hlen : (multiIndexWord α).length = (d + d) * s := by
      rw [length_multiIndexWord, (Finset.mem_piAntidiag.1 hα).1]
    have hcond : ∀ p ∈ (multiIndexWord α).sublists'.revzip,
        ((d + d) * s - p.1.length = 0 ↔ p.2 = []) := fun p hp ↦ by
      have h := (List.revzip_sublists' _ _ _ hp).length_eq
      rw [List.length_append, hlen] at h
      constructor
      · intro hsub; rw [← List.length_eq_zero_iff]; omega
      · intro hp2; rw [hp2, List.length_nil, add_zero] at h; omega
    have hmap : ((multiIndexWord α).sublists'.revzip.map fun p ↦
          if (d + d) * s - p.1.length = 0 then
            (p.1.map fun r ↦ Complex.I * (q.2.1 r : ℂ)).prod •
              coordinateDeriv p.2 (fun z ↦ a (z, q.2.1, q.2.2)) q.1
          else 0) =
        ((multiIndexWord α).sublists'.revzip.map fun p ↦
          if p.2 = [] then
            (p.1.map fun r ↦ Complex.I * (q.2.1 r : ℂ)).prod •
              coordinateDeriv p.2 (fun z ↦ a (z, q.2.1, q.2.2)) q.1
          else 0) :=
      List.map_congr_left fun p hp ↦ by simp only [hcond p hp]
    rw [hmap, revzip_eq_nil_sum, coordinateDeriv_nil]
    have hprod : ((multiIndexWord α).map fun r ↦ Complex.I * (q.2.1 r : ℂ)).prod =
        Complex.I ^ ((d + d) * s) * ∏ b : Fin n, (q.2.1 b : ℂ) ^ (α b) := by
      rw [list_prod_map_multiIndexWord]
      calc ∏ b : Fin n, (Complex.I * (q.2.1 b : ℂ)) ^ (α b)
          = ∏ b : Fin n, (Complex.I ^ (α b) * (q.2.1 b : ℂ) ^ (α b)) :=
            Finset.prod_congr rfl fun b _ ↦ mul_pow _ _ _
        _ = (∏ b : Fin n, Complex.I ^ (α b)) * ∏ b : Fin n, (q.2.1 b : ℂ) ^ (α b) :=
            Finset.prod_mul_distrib
        _ = Complex.I ^ ((d + d) * s) * ∏ b : Fin n, (q.2.1 b : ℂ) ^ (α b) := by
            rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.1 hα).1]
    rw [hprod]; apply ContinuousLinearMap.ext; intro v
    simp [ContinuousLinearMap.comp_apply, smul_smul]
  · intro k hk hkne
    rw [Finset.mem_range] at hk
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hlen : (multiIndexWord α).length = k := by
      rw [length_multiIndexWord, (Finset.mem_piAntidiag.1 hα).1]
    have hzero : ∀ p ∈ (multiIndexWord α).sublists'.revzip,
        (if (d + d) * s - p.1.length = 0 then
          (p.1.map fun r ↦ Complex.I * (q.2.1 r : ℂ)).prod •
            coordinateDeriv p.2 (fun z ↦ a (z, q.2.1, q.2.2)) q.1
        else 0) = 0 := fun p hp ↦ by
      have h := (List.revzip_sublists' _ _ _ hp).length_eq
      rw [List.length_append, hlen] at h
      simp [show (d + d) * s - p.1.length ≠ 0 by omega]
    rw [List.map_congr_left hzero, List.map_const', List.sum_replicate, smul_zero,
      ContinuousLinearMap.comp_zero]
  · intro hmem; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hmem

/-- `opDropAction` sends a degree-`δ` symbol homogeneous on open `U` to degree `δ + 2dN - j`. -/
theorem isParamHomog_opDropAction (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N j : ℕ) {U : Set (CoordinateSpace n)} (hU : IsOpen U) {δ : ℤ}
    {a : CoordinateSpace n × CoordinateSpace n × ℝ →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV)}
    (ha : IsParamHomog U δ a) :
    IsParamHomog U (δ + (((d + d) * N : ℕ) : ℤ) - (j : ℤ))
      (opDropAction FrmV FrmW D i N j a) := by
  refine IsParamHomog.sum (Finset.range (N + 1)) _ fun s hs ↦ ?_
  have hsN : s ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  have hμ : IsParamHomog U (((d + d) * (N - s) : ℕ) : ℤ)
      (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
        (((N.choose s : ℝ) * q.2.2 ^ ((d + d) * (N - s)) : ℝ) : ℂ)) := by
    refine ⟨fun _ _ _ _ _ _ ↦ (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow _))).contDiffAt,
      fun _ _ _ μ t _ _ _ ↦ ?_⟩
    dsimp only
    rw [zpow_natCast, mul_pow, ← Complex.coe_smul, smul_eq_mul]
    push_cast; ring
  have hinner : IsParamHomog U (δ + (((d + d) * s : ℕ) : ℤ) - (j : ℤ))
      (fun q ↦ ∑ k ∈ Finset.range ((d + d) * s + 1),
        ∑ α ∈ Finset.piAntidiag Finset.univ k,
          (localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α q.1).comp
            (((multiIndexWord α).sublists'.revzip.map fun p ↦
              if (d + d) * s - p.1.length = j then
                (p.1.map fun r ↦ Complex.I * (q.2.1 r : ℂ)).prod •
                  coordinateDeriv p.2 (fun z ↦ a (z, q.2.1, q.2.2)) q.1
              else 0).sum)) := by
    refine IsParamHomog.sum _ _ fun k hk ↦ IsParamHomog.sum _ _ fun α hα ↦ ?_
    have hmat : IsParamHomog U (0 : ℤ)
        (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
          localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α q.1) :=
      IsParamHomog.ofSpatial U (contDiff_localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α)
    have hlist : IsParamHomog U (δ + (((d + d) * s : ℕ) : ℤ) - (j : ℤ))
        (fun q ↦ ((multiIndexWord α).sublists'.revzip.map fun p ↦
          if (d + d) * s - p.1.length = j then
            (p.1.map fun r ↦ Complex.I * (q.2.1 r : ℂ)).prod •
              coordinateDeriv p.2 (fun z ↦ a (z, q.2.1, q.2.2)) q.1
          else 0).sum) := by
      rw [show (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
            ((multiIndexWord α).sublists'.revzip.map fun p ↦
              if (d + d) * s - p.1.length = j then
                (p.1.map fun r ↦ Complex.I * (q.2.1 r : ℂ)).prod •
                  coordinateDeriv p.2 (fun z ↦ a (z, q.2.1, q.2.2)) q.1
              else 0).sum) =
          fun q ↦ (((multiIndexWord α).sublists'.revzip.map fun p ↦ fun q' ↦
            if (d + d) * s - p.1.length = j then
              (p.1.map fun r ↦ Complex.I * (q'.2.1 r : ℂ)).prod •
                coordinateDeriv p.2 (fun z ↦ a (z, q'.2.1, q'.2.2)) q'.1
            else 0).map (fun f ↦ f q)).sum by
              funext q; simp only [List.map_map, Function.comp_def]]
      refine IsParamHomog.list_sum _ fun g hg ↦ ?_
      rcases List.mem_map.1 hg with ⟨p, hp, rfl⟩
      by_cases hdrop : (d + d) * s - p.1.length = j
      · simp only [hdrop, ite_true]
        have hlen_p : p.1.length ≤ (d + d) * s := by
          have h1 := (List.revzip_sublists' _ _ _ hp).length_eq
          rw [List.length_append, length_multiIndexWord, (Finset.mem_piAntidiag.1 hα).1] at h1
          rw [Finset.mem_range] at hk; omega
        have hdeg_eq : δ + (((d + d) * s : ℕ) : ℤ) - (j : ℤ) = (p.1.length : ℤ) + δ := by omega
        rw [hdeg_eq]
        have hprod : IsParamHomog U (p.1.length : ℤ)
            (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
              (p.1.map fun r ↦ Complex.I * (q.2.1 r : ℂ)).prod) := by
          refine ⟨fun _ _ _ _ _ _ ↦ ?_, fun _ _ ξ _ t _ _ _ ↦ ?_⟩
          · have hcd : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
                (p.1.map fun r ↦ Complex.I * (q.2.1 r : ℂ)).prod) := by
              clear hlen_p hdeg_eq hp hdrop
              induction p.1 with
              | nil => exact contDiff_const
              | cons r rs ihr =>
                simpa using (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
                  ((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp
                    (contDiff_fst.comp contDiff_snd)))).mul ihr
            exact hcd.contDiffAt
          · clear hlen_p hdeg_eq hp hdrop
            induction p.1 with
            | nil => simp
            | cons r rs ihr =>
              simp only [List.map_cons, List.prod_cons, List.length_cons,
                zpow_natCast] at ihr ⊢
              rw [ihr, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← Complex.coe_smul,
                ← Complex.coe_smul, smul_eq_mul, smul_eq_mul, pow_succ]
              push_cast; ring
        exact hprod.smul_complex (ha.coordinateDeriv_fst hU p.2)
      · simp only [hdrop, ite_false]
        exact IsParamHomog.zero U _
    simpa only [zero_add] using hmat.comp hlist
  have hdeg_tot : δ + (((d + d) * N : ℕ) : ℤ) - (j : ℤ) =
      (((d + d) * (N - s) : ℕ) : ℤ) + (δ + (((d + d) * s : ℕ) : ℤ) - (j : ℤ)) := by
    have : (d + d) * (N - s) + (d + d) * s = (d + d) * N := by
      rw [← mul_add, Nat.sub_add_cancel hsN]
    omega
  rw [hdeg_tot]; exact hμ.smul_complex hinner

/-- Frequency parity `ξ ↦ -ξ` transformation law for `opDropAction` on any open chart domain. -/
theorem opDropAction_neg (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N j l : ℕ)
    {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {a : CoordinateSpace n × CoordinateSpace n × ℝ →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV)}
    {y : CoordinateSpace n} (hy : y ∈ U) (ξ : CoordinateSpace n) (μ : ℝ)
    (ha_neg : ∀ z ∈ U, a (z, -ξ, μ) = (-1 : ℝ) ^ l • a (z, ξ, μ)) :
    opDropAction FrmV FrmW D i N j a (y, -ξ, μ) =
      (-1 : ℝ) ^ (l + j) • opDropAction FrmV FrmW D i N j a (y, ξ, μ) := by
  simp only [opDropAction, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k hk ↦
    Finset.sum_congr rfl fun α hα ↦ ?_
  rw [smul_comm ((-1 : ℝ) ^ (l + j))]
  congr 1
  rw [← ContinuousLinearMap.comp_smul]
  congr 1
  rw [List.smul_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
  by_cases hdrop : (d + d) * s - p.1.length = j
  · simp only [Function.comp_def, hdrop, ite_true]
    have hlen_p : p.1.length ≤ (d + d) * s := by
      have h1 := (List.revzip_sublists' _ _ _ hp).length_eq
      rw [List.length_append, length_multiIndexWord, (Finset.mem_piAntidiag.1 hα).1] at h1
      rw [Finset.mem_range] at hk; omega
    have hprod_neg : (p.1.map fun r ↦ Complex.I * ((-ξ) r : ℂ)).prod =
        ((-1 : ℝ) ^ p.1.length : ℂ) * (p.1.map fun r ↦ Complex.I * (ξ r : ℂ)).prod := by
      clear hlen_p hdrop hp
      induction p.1 with
      | nil => simp
      | cons r rs ihr =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
        rw [ihr]
        simp only [PiLp.neg_apply, Complex.ofReal_neg]
        push_cast; ring
    have hder_neg : coordinateDeriv p.2 (fun z ↦ a (z, -ξ, μ)) y =
        (-1 : ℝ) ^ l • coordinateDeriv p.2 (fun z ↦ a (z, ξ, μ)) y := by
      have hev : (fun z ↦ a (z, -ξ, μ)) =ᶠ[𝓝 y] fun z ↦ (-1 : ℝ) ^ l • a (z, ξ, μ) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact ha_neg z hz
      rw [(hev.coordinateDeriv p.2).eq_of_nhds]
      exact congrFun (coordinateDeriv_const_smul p.2 (fun z ↦ a (z, ξ, μ)) ((-1 : ℝ) ^ l)) y
    have hpar : (-1 : ℝ) ^ p.1.length = (-1 : ℝ) ^ j := by
      have hsum_even : Even (p.1.length + j) := by
        rw [← hdrop, Nat.add_sub_of_le hlen_p]; exact ⟨d * s, by ring⟩
      have hmul : (-1 : ℝ) ^ p.1.length * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add]; exact hsum_even.neg_one_pow
      rcases neg_one_pow_eq_or ℝ j with hj | hj <;> rw [hj] at hmul <;> linarith
    rw [hprod_neg, hder_neg, mul_smul, ← Complex.ofReal_pow, Complex.coe_smul,
      smul_comm _ ((-1 : ℝ) ^ l), smul_smul, hpar, ← pow_add, add_comm]
  · simp [hdrop]

/-- Recursive homogeneous parametrix symbols `paramSym k` of degree `-((d + d) * N + k)` for
`(Δ₁ + μ^{2d})^N` in chart `i`. -/
def paramSym (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N : ℕ) :
    ℕ → CoordinateSpace n × CoordinateSpace n × ℝ →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV)
  | 0 => fun q ↦ (paramPrincipal FrmV FrmW D i N q).inverse
  | k + 1 => fun q ↦
      -((paramPrincipal FrmV FrmW D i N q).inverse.comp
        (∑ l : Fin (k + 1),
          opDropAction FrmV FrmW D i N (k + 1 - l.1) (paramSym FrmV FrmW D i N l.1) q))
termination_by k => k
decreasing_by exact l.2

@[simp]
theorem paramSym_zero (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N : ℕ) (q : CoordinateSpace n × CoordinateSpace n × ℝ) :
    paramSym FrmV FrmW D i N 0 q = (paramPrincipal FrmV FrmW D i N q).inverse := by rw [paramSym]

/-- Recursive step formula for the `(k + 1)`-th homogeneous parametrix symbol `paramSym`. -/
theorem paramSym_succ (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N k : ℕ) (q : CoordinateSpace n × CoordinateSpace n × ℝ) :
    paramSym FrmV FrmW D i N (k + 1) q =
      -((paramPrincipal FrmV FrmW D i N q).inverse.comp
        (∑ l : Fin (k + 1),
          opDropAction FrmV FrmW D i N (k + 1 - l.1) (paramSym FrmV FrmW D i N l.1) q)) := by
  rw [paramSym]

/-- `paramSym ... k` is homogeneous of degree `-(2dN + k)` on `Metric.ball 0 (42 / 10)`. -/
theorem isParamHomog_paramSym [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N k : ℕ) :
    IsParamHomog (Metric.ball (0 : CoordinateSpace n) (42 / 10))
      (-(((d + d) * N + k : ℕ) : ℤ)) (paramSym FrmV FrmW D i N k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have heq0 : paramSym FrmV FrmW D i N 0 =
          fun q ↦ (paramPrincipal FrmV FrmW D i N q).inverse :=
        funext fun q ↦ paramSym_zero FrmV FrmW D i N q
      simpa only [add_zero, heq0] using
        (isParamHomog_paramPrincipal FrmV FrmW D i N
          (Metric.ball (0 : CoordinateSpace n) (42 / 10))).clm_inverse
          (fun y hy ξ μ hμ hne ↦ paramPrincipal_isInvertible FrmV FrmW hD i N hy ξ hμ hne)
    | succ k =>
      have h0 : IsParamHomog (Metric.ball (0 : CoordinateSpace n) (42 / 10))
          (-(((d + d) * N : ℕ) : ℤ)) (fun q ↦ (paramPrincipal FrmV FrmW D i N q).inverse) :=
        (isParamHomog_paramPrincipal FrmV FrmW D i N
          (Metric.ball (0 : CoordinateSpace n) (42 / 10))).clm_inverse
          (fun y hy ξ μ hμ hne ↦ paramPrincipal_isInvertible FrmV FrmW hD i N hy ξ hμ hne)
      have hsum : IsParamHomog (Metric.ball (0 : CoordinateSpace n) (42 / 10))
          (-((k + 1 : ℕ) : ℤ))
          (fun q ↦ ∑ l : Fin (k + 1),
            opDropAction FrmV FrmW D i N (k + 1 - l.1) (paramSym FrmV FrmW D i N l.1) q) := by
        refine IsParamHomog.sum Finset.univ _ fun l _ ↦ ?_
        have hdrop := isParamHomog_opDropAction FrmV FrmW D i N (k + 1 - l.1) Metric.isOpen_ball
          (ih l.1 l.2)
        have hdeg : -(((d + d) * N + l.1 : ℕ) : ℤ) + (((d + d) * N : ℕ) : ℤ) -
            ((k + 1 - l.1 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) := by
          have : l.1 ≤ k + 1 := l.2.le; omega
        rwa [hdeg] at hdrop
      have htot := (h0.comp hsum).neg
      have hdeg_tot : -(((d + d) * N : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ) =
          -(((d + d) * N + (k + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [hdeg_tot] at htot
      have heq : paramSym FrmV FrmW D i N (k + 1) =
          fun q ↦ -((paramPrincipal FrmV FrmW D i N q).inverse.comp
            (∑ l : Fin (k + 1),
              opDropAction FrmV FrmW D i N (k + 1 - l.1) (paramSym FrmV FrmW D i N l.1) q)) :=
        funext fun q ↦ paramSym_succ FrmV FrmW D i N k q
      rwa [heq]

/-- Frequency parity `paramSym ... k (y, -ξ, μ) = (-1)^k • paramSym ... k (y, ξ, μ)`. -/
theorem paramSym_neg (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N k : ℕ) (y ξ : CoordinateSpace n) (μ : ℝ) :
    paramSym FrmV FrmW D i N k (y, -ξ, μ) =
      (-1 : ℝ) ^ k • paramSym FrmV FrmW D i N k (y, ξ, μ) := by
  induction k using Nat.strong_induction_on generalizing y ξ μ with
  | ind k ih =>
    cases k with
    | zero =>
      rw [paramSym_zero, paramSym_zero, paramPrincipal_neg, pow_zero, one_smul]
    | succ k =>
      rw [paramSym_succ, paramSym_succ, paramPrincipal_neg]
      have hsum : ∑ l : Fin (k + 1),
          opDropAction FrmV FrmW D i N (k + 1 - l.1) (paramSym FrmV FrmW D i N l.1) (y, -ξ, μ) =
          (-1 : ℝ) ^ (k + 1) • ∑ l : Fin (k + 1),
            opDropAction FrmV FrmW D i N (k + 1 - l.1) (paramSym FrmV FrmW D i N l.1)
              (y, ξ, μ) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hstep := opDropAction_neg FrmV FrmW D i N (k + 1 - l.1) l.1 isOpen_univ
          (Set.mem_univ y) ξ μ (fun z _ ↦ ih l.1 l.2 z ξ μ)
        rwa [Nat.add_sub_of_le l.2.le] at hstep
      rw [hsum, ContinuousLinearMap.comp_smul, smul_neg]

/-- Exact interior remainder after truncating the parametrix at order `K`. -/
def paramRemInt (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N K : ℕ) (q : CoordinateSpace n × CoordinateSpace n × ℝ) :
    EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV) :=
  ∑ j ∈ Finset.range ((d + d) * N + 1),
    ∑ l ∈ Finset.range (K + 1),
      if K < j + l then opDropAction FrmV FrmW D i N j (paramSym FrmV FrmW D i N l) q else 0

/-- Applying `totalOpAction` to `∑_{l ≤ K} paramSym ... l` yields `id + paramRemInt` on the chart
plateau ball `Metric.ball 0 (bumpFour n).rIn`. -/
theorem totalOpAction_sum_paramSym_eq [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ)
    {q : CoordinateSpace n × CoordinateSpace n × ℝ}
    (hy : q.1 ∈ Metric.ball 0 (bumpFour n).rIn) (hμ : 0 ≤ q.2.2) (hne : q.2.1 ≠ 0 ∨ 0 < q.2.2) :
    totalOpAction FrmV FrmW D i N
        (fun q' ↦ ∑ l ∈ Finset.range (K + 1), paramSym FrmV FrmW D i N l q') q =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV)) +
        paramRemInt FrmV FrmW D i N K q := by
  have hy42 : q.1 ∈ Metric.ball 0 (42 / 10) := bumpFour_rIn n ▸ hy
  have hcd_l : ∀ l ∈ Finset.range (K + 1),
      ContDiffAt ℝ ∞ (fun z ↦ paramSym FrmV FrmW D i N l (z, q.2.1, q.2.2)) q.1 := fun l _ ↦
    ((isParamHomog_paramSym FrmV FrmW hD i N l).1 q.1 hy42 q.2.1 q.2.2 hμ hne).comp q.1
      (contDiffAt_id.prodMk contDiffAt_const)
  have hcd_sum : ContDiffAt ℝ ∞
      (fun z ↦ ∑ l ∈ Finset.range (K + 1), paramSym FrmV FrmW D i N l (z, q.2.1, q.2.2)) q.1 :=
    ContDiffAt.sum fun l hl ↦ hcd_l l hl
  rw [← sum_opDropAction_eq_totalOpAction FrmV FrmW D i N hcd_sum]
  -- Distribute `opDropAction` over the finite sum in `l`.
  have hdist : ∀ j : ℕ,
      opDropAction FrmV FrmW D i N j
          (fun q' ↦ ∑ l ∈ Finset.range (K + 1), paramSym FrmV FrmW D i N l q') q =
        ∑ l ∈ Finset.range (K + 1),
          opDropAction FrmV FrmW D i N j (paramSym FrmV FrmW D i N l) q := fun j ↦ by
    simp only [opDropAction]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.smul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← clm_comp_finset_sum]
    congr 1
    have hlist_finset : ∀ (L : List (List (Fin n) × List (Fin n)))
        (f : List (Fin n) × List (Fin n) → ℕ →
          EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV)),
        (L.map fun p ↦ ∑ l ∈ Finset.range (K + 1), f p l).sum =
          ∑ l ∈ Finset.range (K + 1), (L.map fun p ↦ f p l).sum := by
      intro L f
      induction L with
      | nil => simp
      | cons p ps ih => simp [Finset.sum_add_distrib, ih]
    rw [← hlist_finset]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    by_cases hdrop : (d + d) * s - p.1.length = j
    · simp only [hdrop, ite_true, ← Finset.smul_sum]
      congr 1
      -- Local linearity of `coordinateDeriv p.2` on a finite sum of functions smooth at `q.1`.
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball q.1 hy42
      set b_loc : ContDiffBump q.1 := ⟨r / 4, r / 2, by positivity, by linarith⟩
      let g : ℕ → CoordinateSpace n →
          EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV) :=
        fun l z ↦ b_loc z • paramSym FrmV FrmW D i N l (z, q.2.1, q.2.2)
      have hg_cd : ∀ l ∈ Finset.range (K + 1), ContDiff ℝ ∞ (g l) := fun l _ ↦ by
        rw [contDiff_iff_contDiffAt]
        intro z
        by_cases hz : z ∈ Metric.ball q.1 (r * 3 / 4)
        · exact b_loc.contDiff.contDiffAt.smul
            (((isParamHomog_paramSym FrmV FrmW hD i N l).1 z
              (hr_sub (Metric.ball_subset_ball (by linarith) hz)) q.2.1 q.2.2 hμ hne).comp z
              (contDiffAt_id.prodMk contDiffAt_const))
        · refine contDiffAt_const (c := 0).congr_of_eventuallyEq ?_
          have hnot : z ∉ Metric.closedBall q.1 (r / 2) := fun h ↦
            hz (Metric.closedBall_subset_ball (by linarith) h)
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
          have hb0 : b_loc w = 0 := b_loc.zero_of_le_dist
            (by rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hw; exact hw.le)
          simp [g, hb0]
      have hev_sum : (fun z ↦ ∑ l ∈ Finset.range (K + 1),
            paramSym FrmV FrmW D i N l (z, q.2.1, q.2.2)) =ᶠ[𝓝 q.1]
          fun z ↦ ∑ l ∈ Finset.range (K + 1), g l z := by
        filter_upwards [b_loc.eventuallyEq_one] with z hz
        simp only [Pi.one_apply] at hz; refine Finset.sum_congr rfl fun l _ ↦ by simp [g, hz]
      have hev_each : ∀ l ∈ Finset.range (K + 1),
          coordinateDeriv p.2 (g l) q.1 =
            coordinateDeriv p.2 (fun z ↦ paramSym FrmV FrmW D i N l (z, q.2.1, q.2.2)) q.1 :=
        fun l _ ↦ by
          have hev : g l =ᶠ[𝓝 q.1] fun z ↦ paramSym FrmV FrmW D i N l (z, q.2.1, q.2.2) := by
            filter_upwards [b_loc.eventuallyEq_one] with z hz
            simp only [Pi.one_apply] at hz; simp [g, hz]
          exact (hev.coordinateDeriv p.2).eq_of_nhds
      have heq_g : (fun z ↦ ∑ l ∈ Finset.range (K + 1), g l z) =
          ∑ l ∈ Finset.range (K + 1), g l := by funext z; simp
      rw [(hev_sum.coordinateDeriv p.2).eq_of_nhds, heq_g,
        coordinateDeriv_sum p.2 (fun l hl ↦ (hg_cd l hl).of_le (by simp)), Finset.sum_apply]
      exact Finset.sum_congr rfl fun l hl ↦ hev_each l hl
    · simp [hdrop]
  simp_rw [hdist]
  set f : ℕ → ℕ → EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV) :=
    fun j l ↦ opDropAction FrmV FrmW D i N j (paramSym FrmV FrmW D i N l) q
  have hsplit : ∑ j ∈ Finset.range ((d + d) * N + 1), ∑ l ∈ Finset.range (K + 1), f j l =
      (∑ j ∈ Finset.range ((d + d) * N + 1), ∑ l ∈ Finset.range (K + 1),
        if j + l ≤ K then f j l else 0) +
      (∑ j ∈ Finset.range ((d + d) * N + 1), ∑ l ∈ Finset.range (K + 1),
        if K < j + l then f j l else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : j + l ≤ K
    · simp [h, not_lt.2 h]
    · simp [h, lt_of_not_ge h]
  rw [hsplit]
  congr 1
  -- Reindex the `j + l ≤ K` double sum by `r = j + l ∈ range (K + 1)`.
  have hreindex : ∑ j ∈ Finset.range ((d + d) * N + 1), ∑ l ∈ Finset.range (K + 1),
        (if j + l ≤ K then f j l else 0) =
      ∑ r ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (r + 1), f (r - l) l := by
    have hf0 : ∀ j l, (d + d) * N < j → f j l = 0 := fun j l hj ↦
      opDropAction_eq_zero_of_gt FrmV FrmW D i N hj _ q
    have hL : ∑ j ∈ Finset.range ((d + d) * N + 1), ∑ l ∈ Finset.range (K + 1),
          (if j + l ≤ K then f j l else 0) =
        ∑ r ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (r + 1),
          (if r - l ≤ (d + d) * N then f (r - l) l else 0) := by
      have hR0 : ∑ r ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (r + 1),
            (if r - l ≤ (d + d) * N then f (r - l) l else 0) =
          ∑ p ∈ (Finset.range (K + 1)).sigma (fun r ↦ Finset.range (r + 1)),
            (if p.1 - p.2 ≤ (d + d) * N then f (p.1 - p.2) p.2 else 0) :=
        (Finset.sum_sigma (Finset.range (K + 1)) (fun r ↦ Finset.range (r + 1))
          (fun p ↦ if p.1 - p.2 ≤ (d + d) * N then f (p.1 - p.2) p.2 else 0)).symm
      rw [← Finset.sum_product', hR0]
      have hL1 : ∑ p ∈ Finset.range ((d + d) * N + 1) ×ˢ Finset.range (K + 1),
            (if p.1 + p.2 ≤ K then f p.1 p.2 else 0) =
          ∑ p ∈ (Finset.range ((d + d) * N + 1) ×ˢ Finset.range (K + 1)).filter
            (fun p ↦ p.1 + p.2 ≤ K), f p.1 p.2 := (Finset.sum_filter _ _).symm
      have hR1 : ∑ p ∈ (Finset.range (K + 1)).sigma (fun r ↦ Finset.range (r + 1)),
            (if p.1 - p.2 ≤ (d + d) * N then f (p.1 - p.2) p.2 else 0) =
          ∑ p ∈ ((Finset.range (K + 1)).sigma (fun r ↦ Finset.range (r + 1))).filter
            (fun p ↦ p.1 - p.2 ≤ (d + d) * N), f (p.1 - p.2) p.2 := (Finset.sum_filter _ _).symm
      rw [hL1, hR1]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_sigma] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        ext <;> omega
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hb
        refine ⟨(b.1 - b.2, b.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · exact Sigma.ext (by dsimp; omega) (by simp)
      · intro p _; simp
    rw [hL]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : r - l ≤ (d + d) * N
    · simp [h]
    · simp [h, hf0 (r - l) l (lt_of_not_ge h)]
  rw [hreindex, Finset.sum_eq_single 0]
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, f]
    rw [opDropAction_zero_eq FrmV FrmW D i N _ hy, paramSym_zero]
    exact (paramPrincipal_isInvertible FrmV FrmW hD i N hy42 q.2.1 hμ hne).self_comp_inverse
  · intro r _ hr0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    rw [Finset.sum_range_succ, Nat.sub_self]
    have h0 : f 0 (k + 1) = -∑ l ∈ Finset.range (k + 1), f (k + 1 - l) l := by
      simp only [f]
      rw [opDropAction_zero_eq FrmV FrmW D i N _ hy, paramSym_succ,
        ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc,
        (paramPrincipal_isInvertible FrmV FrmW hD i N hy42 q.2.1 hμ hne).self_comp_inverse,
        ContinuousLinearMap.id_comp]
      exact congrArg Neg.neg (Fin.sum_univ_eq_sum_range
        (fun x ↦ opDropAction FrmV FrmW D i N (k + 1 - x) (paramSym FrmV FrmW D i N x) q) (k + 1))
    rw [h0, add_neg_cancel]
  · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos K)) h0

/-! ### Cutoff parametrix, remainder, and commutator symbols -/

/-- The cutoff parametrix symbol `bumpThree n y • ∑_{l=0}^K paramSym l (y, ξ, μ)` of order
`-(2dN)` for `μ ≥ 1`. -/
def paramSymbolCutoff [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [BoundarylessManifold I M]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ) :
    Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rV)) (-(((d + d) * N : ℕ) : ℝ)) :=
  ∑ l ∈ Finset.range (K + 1),
    Symbol.inclusion (by push_cast; linarith : (((-(((d + d) * N + l : ℕ) : ℤ)) : ℤ) : ℝ) ≤
        -(((d + d) * N : ℕ) : ℝ))
      (paramSymbolOfCutoff Metric.isOpen_ball (by omega) (bumpThree n) (bumpThree n).contDiff
        (bumpThree n).hasCompactSupport
        (by rw [(bumpThree n).tsupport_eq, bumpThree_rOut]
            exact Metric.closedBall_subset_ball (by norm_num))
        (paramSym FrmV FrmW D i N l) (isParamHomog_paramSym FrmV FrmW hD i N l) hμ)

/-- Pointwise coefficient formula for the cut-off parametrix symbol `paramSymbolCutoff`. -/
theorem coefficient_paramSymbolCutoff [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (y ξ : CoordinateSpace n) :
    (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient (y, ξ) =
      bumpThree n y • ∑ l ∈ Finset.range (K + 1), paramSym FrmV FrmW D i N l (y, ξ, μ) := by
  simp [paramSymbolCutoff, Symbol.coefficient_sum, Finset.smul_sum, coefficient_paramSymbolOfCutoff]

/-- The interior remainder symbol `bumpThree n y • paramRemInt (y, ξ, μ)` of order `-(K + 1)`. -/
def paramRemSymbol [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [BoundarylessManifold I M]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ) :
    Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rV)) (-((K + 1 : ℕ) : ℝ)) :=
  ∑ j ∈ Finset.range ((d + d) * N + 1),
    ∑ l ∈ Finset.range (K + 1),
      if hjl : K < j + l then
        Symbol.inclusion (by
            have hle : ((K + 1 : ℕ) : ℝ) ≤ ((j + l : ℕ) : ℝ) := by exact_mod_cast hjl
            push_cast at hle ⊢; linarith)
          (paramSymbolOfCutoff Metric.isOpen_ball (by omega : -(((d + d) * N + l : ℕ) : ℤ) +
              (((d + d) * N : ℕ) : ℤ) - (j : ℤ) ≤ 0)
            (bumpThree n) (bumpThree n).contDiff (bumpThree n).hasCompactSupport
            (by rw [(bumpThree n).tsupport_eq, bumpThree_rOut]
                exact Metric.closedBall_subset_ball (by norm_num))
            (opDropAction FrmV FrmW D i N j (paramSym FrmV FrmW D i N l))
            (isParamHomog_opDropAction FrmV FrmW D i N j Metric.isOpen_ball
              (isParamHomog_paramSym FrmV FrmW hD i N l)) hμ)
      else 0

/-- Pointwise coefficient formula for the interior remainder symbol `paramRemSymbol`. -/
theorem coefficient_paramRemSymbol [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (y ξ : CoordinateSpace n) :
    (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient (y, ξ) =
      bumpThree n y • paramRemInt FrmV FrmW D i N K (y, ξ, μ) := by
  simp only [paramRemSymbol, paramRemInt, Symbol.coefficient_sum, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hjl : K < j + l <;> simp [hjl, coefficient_paramSymbolOfCutoff]

/-- Uniform-in-`μ ≥ 1` decay bound `O((‖ξ‖ + μ)^{-(K + 1)})` for `paramRemSymbol`. -/
theorem exists_uniform_bound_paramRemSymbol [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : ℝ} (hμ : 1 ≤ μ) (y ξ : CoordinateSpace n),
      ‖(paramRemSymbol FrmV FrmW hD i N K hμ).coefficient (y, ξ)‖ ≤
        C * (‖ξ‖ + μ) ^ (-((K + 1 : ℕ) : ℤ)) := by
  have hsupp3 : tsupport (bumpThree n) ⊆ Metric.ball 0 (42 / 10) := by
    rw [(bumpThree n).tsupport_eq, bumpThree_rOut]
    exact Metric.closedBall_subset_ball (by norm_num)
  have hterm : ∀ j l, ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : ℝ}, 1 ≤ μ → ∀ y ξ : CoordinateSpace n,
      ‖if K < j + l then
        bumpThree n y • opDropAction FrmV FrmW D i N j (paramSym FrmV FrmW D i N l) (y, ξ, μ)
      else 0‖ ≤ C * (‖ξ‖ + μ) ^ (-((K + 1 : ℕ) : ℤ)) := fun j l ↦ by
    by_cases hjl : K < j + l
    · obtain ⟨C, hC0, hC⟩ := exists_uniform_bound_cutoff_paramHomog Metric.isOpen_ball
        (bumpThree n) (bumpThree n).contDiff (bumpThree n).hasCompactSupport hsupp3
        (isParamHomog_opDropAction FrmV FrmW D i N j Metric.isOpen_ball
          (isParamHomog_paramSym FrmV FrmW hD i N l))
        [] []
      refine ⟨C, hC0, fun {μ} hμ y ξ ↦ ?_⟩
      simp only [hjl, ite_true]
      have h1 := hC hμ y ξ
      simp only [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, sub_zero] at h1
      have hdeg : -(((d + d) * N + l : ℕ) : ℤ) + (((d + d) * N : ℕ) : ℤ) - (j : ℤ) ≤
          -((K + 1 : ℕ) : ℤ) := by omega
      have hge1 : 1 ≤ ‖ξ‖ + μ := by linarith [norm_nonneg ξ]
      exact h1.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hge1 hdeg) hC0)
    · refine ⟨0, le_rfl, fun {μ} _ y ξ ↦ by simp [hjl]⟩
  choose C hC0 hC using hterm
  refine ⟨∑ j ∈ Finset.range ((d + d) * N + 1), ∑ l ∈ Finset.range (K + 1), C j l,
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hC0 j l, fun {μ} hμ y ξ ↦ ?_⟩
  rw [coefficient_paramRemSymbol, paramRemInt, Finset.smul_sum]
  simp_rw [Finset.smul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  have h1 := hC j l hμ y ξ
  by_cases hjl : K < j + l <;> simpa [hjl] using h1

/-- Single commutator piece indexed by `(s, α, p, r, l)` where `r.1 ≠ []` hits `bumpThree n`. -/
private def paramCommTermFn (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N s : ℕ) (α : Fin n → ℕ) (p1 r2 : List (Fin n)) (l : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n × ℝ) :
    EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV) :=
  (((N.choose s : ℝ) * q.2.2 ^ ((d + d) * (N - s)) : ℝ) : ℂ) •
    (localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α q.1).comp
      ((p1.map fun a ↦ Complex.I * (q.2.1 a : ℂ)).prod •
        coordinateDeriv r2 (fun z ↦ paramSym FrmV FrmW D i N l (z, q.2.1, q.2.2)) q.1)
private theorem isParamHomog_paramCommTermFn [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N s : ℕ)
    (α : Fin n → ℕ) (p1 r2 : List (Fin n)) (l : ℕ) :
    IsParamHomog (Metric.ball (0 : CoordinateSpace n) (42 / 10))
      ((((d + d) * (N - s) : ℕ) : ℤ) + (p1.length : ℤ) - (((d + d) * N + l : ℕ) : ℤ))
      (paramCommTermFn FrmV FrmW D i N s α p1 r2 l) := by
  have hμ : IsParamHomog (Metric.ball (0 : CoordinateSpace n) (42 / 10))
      (((d + d) * (N - s) : ℕ) : ℤ)
      (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
        (((N.choose s : ℝ) * q.2.2 ^ ((d + d) * (N - s)) : ℝ) : ℂ)) := by
    refine ⟨fun _ _ _ _ _ _ ↦ (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow _))).contDiffAt,
      fun _ _ _ μ t _ _ _ ↦ ?_⟩
    dsimp only
    rw [zpow_natCast, mul_pow, ← Complex.coe_smul, smul_eq_mul]; push_cast; ring
  have hmat : IsParamHomog (Metric.ball (0 : CoordinateSpace n) (42 / 10)) (0 : ℤ)
      (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
        localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α q.1) :=
    IsParamHomog.ofSpatial _ (contDiff_localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α)
  have hprod : IsParamHomog (Metric.ball (0 : CoordinateSpace n) (42 / 10)) (p1.length : ℤ)
      (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
        (p1.map fun a ↦ Complex.I * (q.2.1 a : ℂ)).prod) := by
    refine ⟨fun _ _ _ _ _ _ ↦ ?_, fun _ _ ξ _ t _ _ _ ↦ ?_⟩
    · have hcd : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
          (p1.map fun a ↦ Complex.I * (q.2.1 a : ℂ)).prod) := by
        induction p1 with
        | nil => exact contDiff_const
        | cons a as iha =>
          simpa using (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
            ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp
              (contDiff_fst.comp contDiff_snd)))).mul iha
      exact hcd.contDiffAt
    · induction p1 with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, zpow_natCast] at iha ⊢
        rw [iha, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← Complex.coe_smul,
          ← Complex.coe_smul, smul_eq_mul, smul_eq_mul, pow_succ]
        push_cast; ring
  have hder := (isParamHomog_paramSym FrmV FrmW hD i N l).coordinateDeriv_fst Metric.isOpen_ball r2
  have htot := hμ.smul_complex (hmat.comp (hprod.smul_complex hder))
  have hdeg : (((d + d) * (N - s) : ℕ) : ℤ) + (0 + ((p1.length : ℤ) +
      -(((d + d) * N + l : ℕ) : ℤ))) =
      (((d + d) * (N - s) : ℕ) : ℤ) + (p1.length : ℤ) - (((d + d) * N + l : ℕ) : ℤ) := by omega
  rw [hdeg] at htot; exact htot
private def paramCommPiece [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N s : ℕ) (α : Fin n → ℕ)
    (p1 r1 r2 : List (Fin n)) (l : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (hdeg : (((d + d) * (N - s) : ℕ) : ℤ) + (p1.length : ℤ) - (((d + d) * N : ℕ) : ℤ) ≤ -1) :
    Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rV)) (-1 : ℝ) :=
  have hle_int : (((d + d) * (N - s) : ℕ) : ℤ) + (p1.length : ℤ) -
      (((d + d) * N + l : ℕ) : ℤ) ≤ -1 := by omega
  have hle_zero : (((d + d) * (N - s) : ℕ) : ℤ) + (p1.length : ℤ) -
      (((d + d) * N + l : ℕ) : ℤ) ≤ 0 := by omega
  have hle_real : (((((d + d) * (N - s) : ℕ) : ℤ) + (p1.length : ℤ) -
      (((d + d) * N + l : ℕ) : ℤ) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle_int
  Symbol.inclusion hle_real
    (paramSymbolOfCutoff Metric.isOpen_ball hle_zero
      (coordinateDeriv r1 (bumpThree n))
      ((bumpThree n).contDiff.coordinateDeriv r1)
      ((bumpThree n).hasCompactSupport.of_isClosed_subset isClosed_closure
        (tsupport_coordinateDeriv_subset r1 (bumpThree n)))
      ((tsupport_coordinateDeriv_subset r1 (bumpThree n)).trans
        (by rw [(bumpThree n).tsupport_eq, bumpThree_rOut]
            exact Metric.closedBall_subset_ball (by norm_num)))
      (paramCommTermFn FrmV FrmW D i N s α p1 r2 l)
      (isParamHomog_paramCommTermFn FrmV FrmW hD i N s α p1 r2 l) hμ)
private theorem coefficient_paramCommPiece [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N s : ℕ) (α : Fin n → ℕ)
    (p1 r1 r2 : List (Fin n)) (l : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (hdeg : (((d + d) * (N - s) : ℕ) : ℤ) + (p1.length : ℤ) - (((d + d) * N : ℕ) : ℤ) ≤ -1)
    (q : CoordinateSpace n × CoordinateSpace n) :
    (paramCommPiece FrmV FrmW hD i N s α p1 r1 r2 l hμ hdeg).coefficient q =
      coordinateDeriv r1 (bumpThree n) q.1 •
        paramCommTermFn FrmV FrmW D i N s α p1 r2 l (q.1, q.2, μ) :=
  (congrFun (Symbol.coefficient_inclusion _ _) q).trans
    (coefficient_paramSymbolOfCutoff _ _ _ _ _ _ _ _ _ q)

/-- Cutoff commutator symbol collecting all terms where at least one derivative hits `bumpThree n`.
It has order `-1` and spatial support in `{31 / 10 ≤ ‖y‖ ≤ 35 / 10}`. -/
def paramCommSymbol [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [BoundarylessManifold I M]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ) :
    Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rV)) (-1 : ℝ) :=
  ∑ s ∈ Finset.range (N + 1),
    ∑ k ∈ Finset.range ((d + d) * s + 1),
      ∑ α ∈ Finset.piAntidiag Finset.univ k,
        ((multiIndexWord α).sublists'.revzip.map fun p ↦
          (p.2.sublists'.revzip.map fun r ↦
            if r.1 = [] then 0
            else if hdeg : (((d + d) * (N - s) : ℕ) : ℤ) + (p.1.length : ℤ) -
                (((d + d) * N : ℕ) : ℤ) ≤ -1 then
              ∑ l ∈ Finset.range (K + 1),
                paramCommPiece FrmV FrmW hD i N s α p.1 r.1 r.2 l hμ hdeg
            else 0).sum).sum
private theorem coefficient_list_sum_symbol {V' W' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W'] {m' : ℝ}
    (L : List (Symbol n V' W' m')) (p : CoordinateSpace n × CoordinateSpace n) :
    L.sum.coefficient p = (L.map fun a ↦ a.coefficient p).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [Symbol.coefficient_add, ih]
private theorem coefficient_paramCommSymbol [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (y ξ : CoordinateSpace n) :
    (paramCommSymbol FrmV FrmW hD i N K hμ).coefficient (y, ξ) =
      ∑ s ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range ((d + d) * s + 1),
          ∑ α ∈ Finset.piAntidiag Finset.univ k,
            ((multiIndexWord α).sublists'.revzip.map fun p ↦
              (p.2.sublists'.revzip.map fun r ↦
                if r.1 = [] then 0
                else ∑ l ∈ Finset.range (K + 1),
                  coordinateDeriv r.1 (bumpThree n) y •
                    paramCommTermFn FrmV FrmW D i N s α p.1 r.2 l (y, ξ, μ)).sum).sum := by
  simp only [paramCommSymbol, Symbol.coefficient_sum, Finset.sum_apply,
    coefficient_list_sum_symbol, List.map_map]
  refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun k hk ↦
    Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.mem_range] at hs hk
  refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
  simp only [Function.comp_def, coefficient_list_sum_symbol, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr ↦ ?_)
  by_cases hr1 : r.1 = []
  · simp [hr1]
  · have hlen_p := (List.revzip_sublists' _ _ _ hp).length_eq
    have hlen_r := (List.revzip_sublists' _ _ _ hr).length_eq
    rw [List.length_append, length_multiIndexWord, (Finset.mem_piAntidiag.1 hα).1] at hlen_p
    rw [List.length_append] at hlen_r
    have hr1_pos : 1 ≤ r.1.length := List.length_pos_of_ne_nil hr1
    have hmul : (d + d) * (N - s) + (d + d) * s = (d + d) * N := by
      rw [← mul_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 hs)]
    have hdeg : (((d + d) * (N - s) : ℕ) : ℤ) + (p.1.length : ℤ) -
        (((d + d) * N : ℕ) : ℤ) ≤ -1 := by omega
    simp only [hr1, hdeg, ite_false, dite_true, Symbol.coefficient_sum,
      Finset.sum_apply, coefficient_paramCommPiece]

/-- `paramCommSymbol` vanishes outside the transition annulus `3.1 ≤ ‖y‖ ≤ 3.5`. -/
theorem paramCommSymbol_eq_zero_of_notMem_annulus [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    {y : CoordinateSpace n}
    (hy : y ∈ Metric.ball 0 (31 / 10) ∨ y ∉ Metric.closedBall 0 (35 / 10)) (ξ : CoordinateSpace n) :
    (paramCommSymbol FrmV FrmW hD i N K hμ).coefficient (y, ξ) = 0 := by
  rw [coefficient_paramCommSymbol]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  have hzero_p : ∀ p ∈ (multiIndexWord α).sublists'.revzip,
      (p.2.sublists'.revzip.map fun r ↦
        if r.1 = [] then 0
        else ∑ l ∈ Finset.range (K + 1),
          coordinateDeriv r.1 (bumpThree n) y •
            paramCommTermFn FrmV FrmW D i N s α p.1 r.2 l (y, ξ, μ)).sum = 0 := fun p _ ↦ by
    have hzero_r : ∀ r ∈ p.2.sublists'.revzip,
        (if r.1 = [] then 0
        else ∑ l ∈ Finset.range (K + 1),
          coordinateDeriv r.1 (bumpThree n) y •
            paramCommTermFn FrmV FrmW D i N s α p.1 r.2 l (y, ξ, μ)) = 0 := fun r _ ↦ by
      by_cases hr1 : r.1 = []
      · simp [hr1]
      · simp only [hr1, ite_false]
        have hder0 : coordinateDeriv r.1 (bumpThree n) y = 0 := by
          rcases hy with hy_in | hy_out
          · have hev : (bumpThree n : CoordinateSpace n → ℝ) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hy_in] with z hz
              exact (bumpThree n).one_of_mem_closedBall
                (by rw [bumpThree_rIn]; exact Metric.ball_subset_closedBall hz)
            rw [(hev.coordinateDeriv r.1).eq_of_nhds, coordinateDeriv_const _ hr1, Pi.zero_apply]
          · have hnot : y ∉ tsupport (bumpThree n) := by
              rw [(bumpThree n).tsupport_eq, bumpThree_rOut]; exact hy_out
            exact image_eq_zero_of_notMem_tsupport fun h ↦
              hnot (tsupport_coordinateDeriv_subset r.1 (bumpThree n) h)
        simp [hder0]
    rw [List.map_congr_left hzero_r, List.map_const', List.sum_replicate, smul_zero]
  rw [List.map_congr_left hzero_p, List.map_const', List.sum_replicate, smul_zero]

/-- `paramSymbolCutoff` vanishes for `y ∉ Metric.closedBall 0 (35 / 10)`. -/
theorem paramSymbolCutoff_eq_zero_of_notMem [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    {y : CoordinateSpace n} (hy : y ∉ Metric.closedBall 0 (35 / 10)) (ξ : CoordinateSpace n) :
    (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient (y, ξ) = 0 := by
  have hb0 : bumpThree n y = 0 := image_eq_zero_of_notMem_tsupport
    (by rw [(bumpThree n).tsupport_eq, bumpThree_rOut]; exact hy)
  rw [coefficient_paramSymbolCutoff, hb0, zero_smul]

/-- `paramRemSymbol` vanishes for `y ∉ Metric.closedBall 0 (35 / 10)`. -/
theorem paramRemSymbol_eq_zero_of_notMem [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    {y : CoordinateSpace n} (hy : y ∉ Metric.closedBall 0 (35 / 10)) (ξ : CoordinateSpace n) :
    (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient (y, ξ) = 0 := by
  have hb0 : bumpThree n y = 0 := image_eq_zero_of_notMem_tsupport
    (by rw [(bumpThree n).tsupport_eq, bumpThree_rOut]; exact hy)
  rw [coefficient_paramRemSymbol, hb0, zero_smul]

/-- Uniform-in-`μ ≥ 1` bound for the `M`-th frequency Laplacian of `paramCommSymbol`. -/
theorem exists_uniform_bound_frequencyLaplacianPow_paramCommSymbol
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [BoundarylessManifold I M]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : ℝ} (hμ : 1 ≤ μ) (y ξ : CoordinateSpace n),
      ‖(Symbol.frequencyLaplacianPow M (paramCommSymbol FrmV FrmW hD i N K hμ)).coefficient
          (y, ξ)‖ ≤ C * (‖ξ‖ + μ) ^ (-1 - (2 * M : ℤ)) := by
  have hmixed : ∀ β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : ℝ} (hμ : 1 ≤ μ)
      (y ξ : CoordinateSpace n),
      ‖mixedDeriv [] β (paramCommSymbol FrmV FrmW hD i N K hμ).coefficient y ξ‖ ≤
        C * (‖ξ‖ + μ) ^ (-1 - (β.length : ℤ)) := fun β ↦ by
    have hterm : ∀ (s : ℕ) (α : Fin n → ℕ) (p : List (Fin n) × List (Fin n))
        (r : List (Fin n) × List (Fin n)) (l : ℕ),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : ℝ} (hμ : 1 ≤ μ) (y ξ : CoordinateSpace n),
          ‖mixedDeriv [] β (fun q : CoordinateSpace n × CoordinateSpace n ↦
            if r.1 = [] then 0
            else if (((d + d) * (N - s) : ℕ) : ℤ) + (p.1.length : ℤ) -
                (((d + d) * N : ℕ) : ℤ) ≤ -1 then
              coordinateDeriv r.1 (bumpThree n) q.1 •
                paramCommTermFn FrmV FrmW D i N s α p.1 r.2 l (q.1, q.2, μ)
            else 0) y ξ‖ ≤ C * (‖ξ‖ + μ) ^ (-1 - (β.length : ℤ)) := fun s α p r l ↦ by
      by_cases hr1 : r.1 = []
      · refine ⟨0, le_rfl, fun {μ} _ y ξ ↦ ?_⟩
        simp only [hr1, ite_true, zero_mul]
        change ‖mixedDeriv [] β 0 y ξ‖ ≤ 0
        rw [mixedDeriv_zero, norm_zero]
      · by_cases hdeg : (((d + d) * (N - s) : ℕ) : ℤ) + (p.1.length : ℤ) -
            (((d + d) * N : ℕ) : ℤ) ≤ -1
        · obtain ⟨C, hC0, hC⟩ := exists_uniform_bound_cutoff_paramHomog Metric.isOpen_ball
            (coordinateDeriv r.1 (bumpThree n))
            ((bumpThree n).contDiff.coordinateDeriv r.1)
            ((bumpThree n).hasCompactSupport.of_isClosed_subset isClosed_closure
              (tsupport_coordinateDeriv_subset r.1 (bumpThree n)))
            ((tsupport_coordinateDeriv_subset r.1 (bumpThree n)).trans
              (by rw [(bumpThree n).tsupport_eq, bumpThree_rOut]
                  exact Metric.closedBall_subset_ball (by norm_num)))
            (isParamHomog_paramCommTermFn FrmV FrmW hD i N s α p.1 r.2 l) [] β
          refine ⟨C, hC0, fun {μ} hμ y ξ ↦ ?_⟩
          simp only [hr1, hdeg, ite_false, ite_true]
          have h1 := hC hμ y ξ
          have hle : (((d + d) * (N - s) : ℕ) : ℤ) + (p.1.length : ℤ) -
              (((d + d) * N + l : ℕ) : ℤ) - (β.length : ℤ) ≤ -1 - (β.length : ℤ) := by omega
          exact h1.trans (mul_le_mul_of_nonneg_left
            (zpow_le_zpow_right₀ (by linarith [norm_nonneg ξ]) hle) hC0)
        · refine ⟨0, le_rfl, fun {μ} _ y ξ ↦ ?_⟩
          simp only [hr1, hdeg, ite_false, zero_mul]
          change ‖mixedDeriv [] β 0 y ξ‖ ≤ 0
          rw [mixedDeriv_zero, norm_zero]
    choose Ct hCt0 hCt using hterm
    set Ctot : ℝ := ∑ s ∈ Finset.range (N + 1), ∑ k ∈ Finset.range ((d + d) * s + 1),
      ∑ α ∈ Finset.piAntidiag Finset.univ k,
        ((multiIndexWord α).sublists'.revzip.map fun p ↦
          (p.2.sublists'.revzip.map fun r ↦
            ∑ l ∈ Finset.range (K + 1), Ct s α p r l).sum).sum
    have hCtot0 : 0 ≤ Ctot :=
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦
        List.sum_nonneg fun x hx ↦ by
          rcases List.mem_map.1 hx with ⟨p, _, rfl⟩
          exact List.sum_nonneg fun y hy ↦ by
            rcases List.mem_map.1 hy with ⟨r, _, rfl⟩
            exact Finset.sum_nonneg fun l _ ↦ hCt0 s α p r l
    refine ⟨Ctot, hCtot0, fun {μ} hμ y ξ ↦ ?_⟩
    have hlist_mixed : ∀ (L : List (Symbol n (EuclideanSpace ℂ (Fin rV))
          (EuclideanSpace ℂ (Fin rV)) (-1 : ℝ))),
        mixedDeriv [] β L.sum.coefficient y ξ =
          (L.map fun a ↦ mixedDeriv [] β a.coefficient y ξ).sum := by
      intro L; induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.sum_cons, Symbol.coefficient_add,
          mixedDeriv_add a.contDiff_coefficient as.sum.contDiff_coefficient, ih, List.map_cons,
          List.sum_cons]
    have hsym_sum : ∀ {ι : Type} (t : Finset ι)
        (f : ι → Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rV)) (-1 : ℝ)),
        mixedDeriv [] β (∑ a ∈ t, f a).coefficient y ξ =
          ∑ a ∈ t, mixedDeriv [] β (f a).coefficient y ξ := fun t f ↦ by
      have heq : (∑ a ∈ t, f a).coefficient = ∑ a ∈ t, (f a).coefficient := by
        funext p; simp [Symbol.coefficient_sum]
      rw [heq, mixedDeriv_sum (fun a _ ↦ (f a).contDiff_coefficient)]
    have hnorm_ls : ∀ (L : List (EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV))),
        ‖L.sum‖ ≤ (L.map norm).sum := by
      intro L; induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.sum_cons, List.map_cons]
        exact (norm_add_le a as.sum).trans (add_le_add le_rfl ih)
    have hmap_ls : ∀ (L : List (List (Fin n) × List (Fin n)))
        (f g : List (Fin n) × List (Fin n) → ℝ),
        (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g h; induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (h a (List.mem_cons_self ..))
          (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    rw [paramCommSymbol, hsym_sum]
    simp_rw [hsym_sum, hlist_mixed]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [← List.sum_map_mul_right, List.map_map]
    refine (hnorm_ls _).trans ?_
    rw [List.map_map]
    refine hmap_ls _ _ _ fun p _ ↦ ?_
    simp only [Function.comp_def, hlist_mixed]
    rw [← List.sum_map_mul_right, List.map_map]
    refine (hnorm_ls _).trans ?_
    rw [List.map_map]
    refine hmap_ls _ _ _ fun r _ ↦ ?_
    simp only [Function.comp_def]
    by_cases hr1 : r.1 = []
    · simp only [hr1, ite_true, Symbol.coefficient_zero, mixedDeriv_zero, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun l _ ↦ hCt0 s α p r l)
        (zpow_nonneg (by linarith [norm_nonneg ξ]) _)
    · by_cases hdeg : (((d + d) * (N - s) : ℕ) : ℤ) + (p.1.length : ℤ) -
          (((d + d) * N : ℕ) : ℤ) ≤ -1
      · simp only [hr1, hdeg, ite_false, dite_true, hsym_sum, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        have h1 := hCt s α p r l hμ y ξ
        simp only [hr1, hdeg, ite_false, ite_true] at h1
        have hpc : (paramCommPiece FrmV FrmW hD i N s α p.1 r.1 r.2 l hμ hdeg).coefficient =
            fun q ↦ coordinateDeriv r.1 (bumpThree n) q.1 •
              paramCommTermFn FrmV FrmW D i N s α p.1 r.2 l (q.1, q.2, μ) :=
          funext fun q ↦ coefficient_paramCommPiece FrmV FrmW hD i N s α p.1 r.1 r.2 l hμ hdeg q
        rwa [hpc]
      · simp only [hr1, hdeg, ite_false, dite_false, Symbol.coefficient_zero, mixedDeriv_zero,
          norm_zero]
        exact mul_nonneg (Finset.sum_nonneg fun l _ ↦ hCt0 s α p r l)
          (zpow_nonneg (by linarith [norm_nonneg ξ]) _)
  choose Cβ hCβ0 hCβ using hmixed
  set B : ℝ := ∑ r : Fin (2 * M) → Fin n, Cβ (List.ofFn r)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun r _ ↦ hCβ0 _
  refine ⟨(n : ℝ) ^ M * B, mul_nonneg (by positivity) hB0, fun {μ} hμ y ξ ↦ ?_⟩
  have hbound : ∀ γ : List (Fin n), γ.length = 2 * M →
      ‖mixedDeriv [] ([] ++ γ) (paramCommSymbol FrmV FrmW hD i N K hμ).coefficient y ξ‖ ≤
        B * (‖ξ‖ + μ) ^ (-1 - (2 * M : ℤ)) := fun γ hγ ↦ by
    rw [List.nil_append]
    have h1 := hCβ γ hμ y ξ; rw [hγ] at h1
    have hmem : (fun k : Fin (2 * M) ↦ γ.get (k.cast hγ.symm)) ∈ Finset.univ := Finset.mem_univ _
    have hofFn : List.ofFn (fun k : Fin (2 * M) ↦ γ.get (k.cast hγ.symm)) = γ := by
      refine List.ext_get (by simp [hγ]) fun k hk1 hk2 ↦ by simp
    have hCle : Cβ γ ≤ B := by
      rw [← hofFn]; exact Finset.single_le_sum (fun r _ ↦ hCβ0 (List.ofFn r)) hmem
    exact h1.trans (mul_le_mul_of_nonneg_right hCle (zpow_nonneg (by linarith [norm_nonneg ξ]) _))
  have hlap := norm_mixedDeriv_frequencyLaplacianPow_le M
    (paramCommSymbol FrmV FrmW hD i N K hμ) [] [] y ξ hbound
  simpa only [mixedDeriv_nil_nil, mul_assoc] using hlap

private theorem coordinateDeriv_paramSymbolCutoff_eq [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10)) (ξ : CoordinateSpace n)
    (p2 : List (Fin n)) :
    coordinateDeriv p2 (fun z ↦
      (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient (z, ξ)) y =
    bumpThree n y • coordinateDeriv p2 (fun z ↦
      ∑ l ∈ Finset.range (K + 1), paramSym FrmV FrmW D i N l (z, ξ, μ)) y +
      (p2.sublists'.revzip.map fun r ↦
        if r.1 = [] then 0
        else ∑ l ∈ Finset.range (K + 1),
          coordinateDeriv r.1 (bumpThree n) y •
            coordinateDeriv r.2 (fun z ↦ paramSym FrmV FrmW D i N l (z, ξ, μ)) y).sum := by
  have hμ_pos : 0 < μ := by linarith
  obtain ⟨rad, hrad_pos, hrad_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball y hy
  set b_loc : ContDiffBump y := ⟨rad / 4, rad / 2, by positivity, by linarith⟩
  let g_l : ℕ → CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV) :=
    fun l z ↦ b_loc z • paramSym FrmV FrmW D i N l (z, ξ, μ)
  have hg_cd : ∀ l, ContDiff ℝ ∞ (g_l l) := fun l ↦ by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball y (rad * 3 / 4)
    · exact b_loc.contDiff.contDiffAt.smul
        (((isParamHomog_paramSym FrmV FrmW hD i N l).1 z
          (hrad_sub (Metric.ball_subset_ball (by linarith) hz)) ξ μ hμ_pos.le
            (Or.inr hμ_pos)).comp z (contDiffAt_id.prodMk contDiffAt_const))
    · refine contDiffAt_const (c := 0).congr_of_eventuallyEq ?_
      have hnot : z ∉ Metric.closedBall y (rad / 2) := fun h ↦
        hz (Metric.closedBall_subset_ball (by linarith) h)
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
      have hb0 : b_loc w = 0 := b_loc.zero_of_le_dist
        (by rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hw; exact hw.le)
      simp [g_l, hb0]
  let g_sum : CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV) :=
    fun z ↦ ∑ l ∈ Finset.range (K + 1), g_l l z
  have hg_sum_cd : ContDiff ℝ ∞ g_sum := ContDiff.sum fun l _ ↦ hg_cd l
  have hev_cut : (fun z ↦ (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient (z, ξ)) =ᶠ[𝓝 y]
      fun z ↦ ContinuousLinearMap.lsmul ℝ ℝ (bumpThree n z) (g_sum z) := by
    filter_upwards [b_loc.eventuallyEq_one] with z hz
    simp only [Pi.one_apply] at hz
    rw [coefficient_paramSymbolCutoff]
    simp only [ContinuousLinearMap.lsmul_apply, g_sum, g_l, hz, one_smul]
  have hev_raw : g_sum =ᶠ[𝓝 y] fun z ↦
      ∑ l ∈ Finset.range (K + 1), paramSym FrmV FrmW D i N l (z, ξ, μ) := by
    filter_upwards [b_loc.eventuallyEq_one] with z hz
    simp only [Pi.one_apply] at hz; simp only [g_sum, g_l, hz, one_smul]
  have hev_each : ∀ l, g_l l =ᶠ[𝓝 y] fun z ↦ paramSym FrmV FrmW D i N l (z, ξ, μ) := fun l ↦ by
    filter_upwards [b_loc.eventuallyEq_one] with z hz
    simp only [Pi.one_apply] at hz; simp [g_l, hz]
  rw [(hev_cut.coordinateDeriv p2).eq_of_nhds,
    (ContinuousLinearMap.lsmul ℝ ℝ).coordinateDeriv_of_bilinear
      (bumpThree n).contDiff (hg_sum_cd.of_le (by simp)) y]
  have hsplit_r : ∀ (L : List (List (Fin n) × List (Fin n)))
      (F : List (Fin n) × List (Fin n) →
        EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV)),
      (L.map F).sum = (L.map fun r ↦ if r.1 = [] then F r else 0).sum +
        (L.map fun r ↦ if r.1 = [] then 0 else F r).sum := by
    intro L F; induction L with
    | nil => simp
    | cons r rs ihr => by_cases hr1 : r.1 = [] <;> simp [hr1, ihr] <;> abel
  rw [hsplit_r]
  congr 1
  · have hnil : (p2.sublists'.revzip.map fun r ↦
        if r.1 = [] then ContinuousLinearMap.lsmul ℝ ℝ (coordinateDeriv r.1 (bumpThree n) y)
          (coordinateDeriv r.2 g_sum y)
        else 0).sum = bumpThree n y • coordinateDeriv p2 g_sum y := by
      have hswap : ∀ (w : List (Fin n)) (H : List (Fin n) × List (Fin n) →
            EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV)),
          (w.sublists'.revzip.map fun r ↦ if r.1 = [] then H r else 0).sum = H ([], w) := by
        intro w H
        induction w generalizing H with
        | nil => simp [List.revzip]
        | cons j js ihw =>
          rw [List.revzip_sublists'_cons, List.map_append, List.map_map, List.map_map,
            List.sum_append]
          have h2 : (js.sublists'.revzip.map ((fun r ↦ if r.1 = [] then H r else 0) ∘
              Prod.map (j :: ·) id)).sum = 0 := by
            have : ∀ r ∈ js.sublists'.revzip,
                ((fun r ↦ if r.1 = [] then H r else 0) ∘ Prod.map (j :: ·) id) r = 0 :=
              fun r _ ↦ by simp
            rw [List.map_congr_left this, List.map_const', List.sum_replicate, smul_zero]
          rw [h2, add_zero]
          have heq : js.sublists'.revzip.map
                ((fun r ↦ if r.1 = [] then H r else 0) ∘ Prod.map id (j :: ·)) =
              js.sublists'.revzip.map (fun r ↦ if r.1 = [] then H (r.1, j :: r.2) else 0) :=
            List.map_congr_left fun ⟨_, _⟩ _ ↦ rfl
          rw [heq]; exact ihw (fun r ↦ H (r.1, j :: r.2))
      simpa using hswap p2 fun r ↦
        ContinuousLinearMap.lsmul ℝ ℝ (coordinateDeriv r.1 (bumpThree n) y)
          (coordinateDeriv r.2 g_sum y)
    rw [hnil, (hev_raw.coordinateDeriv p2).eq_of_nhds]
  · refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
    by_cases hr1 : r.1 = []
    · simp [hr1]
    · simp only [hr1, ite_false, ContinuousLinearMap.lsmul_apply]
      have hsum_d : coordinateDeriv r.2 g_sum y =
          ∑ l ∈ Finset.range (K + 1),
            coordinateDeriv r.2 (fun z ↦ paramSym FrmV FrmW D i N l (z, ξ, μ)) y := by
        have heq_g : g_sum = ∑ l ∈ Finset.range (K + 1), g_l l := by
          funext z; simp [g_sum]
        rw [heq_g, coordinateDeriv_sum r.2 (fun l _ ↦ (hg_cd l).of_le (by simp)),
          Finset.sum_apply]
        exact Finset.sum_congr rfl fun l _ ↦ ((hev_each l).coordinateDeriv r.2).eq_of_nhds
      rw [hsum_d, Finset.smul_sum]

/-- Exact pointwise algebraic splitting of `totalOpAction` applied to `paramSymbolCutoff`. -/
theorem totalOpAction_paramSymbolCutoff_eq [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (y ξ : CoordinateSpace n) :
    totalOpAction FrmV FrmW D i N
        (fun q ↦ (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient (q.1, q.2.1)) (y, ξ, μ) =
      bumpThree n y • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV)) +
        (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient (y, ξ) +
        (paramCommSymbol FrmV FrmW hD i N K hμ).coefficient (y, ξ) := by
  have hμ_pos : 0 < μ := by linarith
  by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) (42 / 10)
  · have hcd_cut : ContDiff ℝ ∞ (fun z ↦
        (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient (z, ξ)) :=
      (paramSymbolCutoff FrmV FrmW hD i N K hμ).contDiff_coefficient_slice ξ
    have hcd_raw_at : ContDiffAt ℝ ∞
        (fun z ↦ ∑ l ∈ Finset.range (K + 1), paramSym FrmV FrmW D i N l (z, ξ, μ)) y :=
      ContDiffAt.sum fun l _ ↦
        ((isParamHomog_paramSym FrmV FrmW hD i N l).1 y hy ξ μ hμ_pos.le (Or.inr hμ_pos)).comp y
          (contDiffAt_id.prodMk contDiffAt_const)
    have hsplit_tot : totalOpAction FrmV FrmW D i N
          (fun q ↦ (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient (q.1, q.2.1)) (y, ξ, μ) =
        bumpThree n y • totalOpAction FrmV FrmW D i N
            (fun q ↦ ∑ l ∈ Finset.range (K + 1), paramSym FrmV FrmW D i N l q) (y, ξ, μ) +
          (paramCommSymbol FrmV FrmW hD i N K hμ).coefficient (y, ξ) := by
      simp only [totalOpAction, coefficient_paramCommSymbol, Finset.smul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [symDiffWord_eq_revzip_sum hcd_cut.contDiffAt, symDiffWord_eq_revzip_sum hcd_raw_at]
      have hlist_add : ∀ (L : List (List (Fin n) × List (Fin n)))
          (F G : List (Fin n) × List (Fin n) →
            EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV)),
          (L.map fun p ↦ F p + G p).sum = (L.map F).sum + (L.map G).sum := by
        intro L F G
        induction L with
        | nil => simp
        | cons p ps ih => simp [ih]; abel
      have hcomp_list : ∀ (L : List (List (Fin n) × List (Fin n)))
          (M' : EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV))
          (F : List (Fin n) × List (Fin n) →
            EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV)),
          M'.comp (L.map F).sum = (L.map fun p ↦ M'.comp (F p)).sum := by
        intro L M' F
        induction L with
        | nil => simp [ContinuousLinearMap.comp_zero]
        | cons p ps ih => simp [ContinuousLinearMap.comp_add, ih]
      simp_rw [coordinateDeriv_paramSymbolCutoff_eq FrmV FrmW hD i N K hμ hy ξ, smul_add]
      rw [hlist_add, ContinuousLinearMap.comp_add, smul_add]
      congr 1
      · rw [smul_comm (bumpThree n y)]
        congr 1
        rw [← ContinuousLinearMap.comp_smul, List.smul_sum, List.map_map]
        congr 2
        exact List.map_congr_left fun p _ ↦ smul_comm _ (bumpThree n y) _
      · rw [hcomp_list, List.smul_sum, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
        simp only [Function.comp_def, List.smul_sum, hcomp_list, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
        by_cases hr1 : r.1 = []
        · simp [hr1, ContinuousLinearMap.comp_zero]
        · simp only [hr1, ite_false, Finset.smul_sum, clm_comp_finset_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [paramCommTermFn, smul_comm _ (coordinateDeriv r.1 (bumpThree n) y),
            ContinuousLinearMap.comp_smul, smul_comm _ (coordinateDeriv r.1 (bumpThree n) y)]
    have hsum_eq := totalOpAction_sum_paramSym_eq FrmV FrmW hD i N K
      (q := (y, ξ, μ)) ((bumpFour_rIn n).symm ▸ hy) hμ_pos.le (Or.inr hμ_pos)
    rw [hsplit_tot, hsum_eq, smul_add, coefficient_paramRemSymbol]
  · have hy_out : y ∉ Metric.closedBall (0 : CoordinateSpace n) (35 / 10) := fun h ↦
      hy (Metric.closedBall_subset_ball (by norm_num) h)
    have hnot_supp : y ∉ tsupport (bumpThree n) := by
      rw [(bumpThree n).tsupport_eq, bumpThree_rOut]; exact hy_out
    have hzero_lhs : totalOpAction FrmV FrmW D i N
        (fun q ↦ (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient (q.1, q.2.1))
          (y, ξ, μ) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [Finset.sum_eq_zero (fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_), smul_zero]
      have hev0 : (fun z ↦ (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient (z, ξ)) =ᶠ[𝓝 y]
          0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot_supp] with z hz
        rw [coefficient_paramSymbolCutoff, image_eq_zero_of_notMem_tsupport hz, zero_smul,
          Pi.zero_apply]
      rw [symDiffWord_eq_revzip_sum
        ((paramSymbolCutoff FrmV FrmW hD i N K hμ).contDiff_coefficient_slice ξ).contDiffAt]
      have hlist0 : ∀ p ∈ (multiIndexWord α).sublists'.revzip,
          (p.1.map fun r ↦ Complex.I * (ξ r : ℂ)).prod •
            coordinateDeriv p.2
              (fun z ↦ (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient (z, ξ)) y = 0 :=
        fun p _ ↦ by
          rw [(hev0.coordinateDeriv p.2).eq_of_nhds, coordinateDeriv_zero, Pi.zero_apply, smul_zero]
      rw [List.map_congr_left hlist0, List.map_const', List.sum_replicate, smul_zero,
        ContinuousLinearMap.comp_zero]
    rw [hzero_lhs, image_eq_zero_of_notMem_tsupport hnot_supp, zero_smul, zero_add,
      paramRemSymbol_eq_zero_of_notMem FrmV FrmW hD i N K hμ hy_out ξ, zero_add,
      paramCommSymbol_eq_zero_of_notMem_annulus FrmV FrmW hD i N K hμ (Or.inr hy_out) ξ]

private theorem clm_comp_quantizeSchwartzValue {m : ℝ}
    (L : CoordinateSpace n → EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV))
    (a : Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rV)) m)
    (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin rV))) (x : CoordinateSpace n) :
    L x (quantizeSchwartzValue a.coefficient u x) =
      quantizeSchwartzValue (fun p ↦ (L p.1).comp (a.coefficient p)) u x := by
  obtain ⟨C, -, hC⟩ := a.exists_bound_coefficient_slice x
  have hint := integrable_quantizeSchwartzValue_integrand
    (a.continuous_coefficient_slice x).aestronglyMeasurable hC (𝓕 u)
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def, ← (L x).integral_comp_comm hint]
  congr 1 with ζ; simp [Circle.smul_def, map_smul]

/-- **Exact local parametrix identity**: applying `(Δ₁ + μ^{2d})^N` in chart `i` to the quantized
parametrix `Op(paramSymbolCutoff) u` of a Schwartz function `u` with `tsupport u ⊆ closedBall 0 2`
recovers `u + Op(paramRemSymbol) u + Op(paramCommSymbol) u`. -/
theorem localOpApply_quantize_paramSymbolCutoff_eq [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin rV)))
    (hu_supp : tsupport (u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV)) ⊆ Metric.closedBall 0 2)
    (y : CoordinateSpace n) :
    ∑ s ∈ Finset.range (N + 1),
      (((N.choose s : ℝ) * μ ^ ((d + d) * (N - s)) : ℝ) : ℂ) •
        localDiffApplyC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i
          (quantizeSchwartzValue (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient u) y =
      u y +
        quantizeSchwartzValue (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient u y +
        quantizeSchwartzValue (paramCommSymbol FrmV FrmW hD i N K hμ).coefficient u y := by
  set a := paramSymbolCutoff FrmV FrmW hD i N K hμ
  have hord_of : ∀ {s k : ℕ} {α : Fin n → ℕ}, s ∈ Finset.range (N + 1) →
      k ∈ Finset.range ((d + d) * s + 1) → α ∈ Finset.piAntidiag Finset.univ k →
      (0 : ℝ) + (-(((d + d) * N : ℕ) : ℝ) + ((multiIndexWord α).length : ℝ)) ≤ 0 := by
    intro s k α hs hk hα
    rw [Finset.mem_range] at hs hk
    have hlen : (multiIndexWord α).length = k := by
      rw [length_multiIndexWord, (Finset.mem_piAntidiag.1 hα).1]
    have hle_nat : (multiIndexWord α).length ≤ (d + d) * N := by
      have : (d + d) * s ≤ (d + d) * N := Nat.mul_le_mul_left (d + d) (Nat.lt_succ_iff.1 hs); omega
    have : ((multiIndexWord α).length : ℝ) ≤ (((d + d) * N : ℕ) : ℝ) := by exact_mod_cast hle_nat
    linarith
  let lhsSym : Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rV)) (0 : ℝ) :=
    ∑ s ∈ Finset.range (N + 1),
      (((N.choose s : ℝ) * μ ^ ((d + d) * (N - s)) : ℝ) : ℂ) •
        ∑ k ∈ Finset.range ((d + d) * s + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
          if hord : (0 : ℝ) + (-(((d + d) * N : ℕ) : ℝ) + ((multiIndexWord α).length : ℝ)) ≤ 0
          then Symbol.inclusion hord
            ((Symbol.ofSpatial
              (localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α)
              (contDiff_localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α)).comp
              (symDiffWordSym (multiIndexWord α) a))
          else 0
  have hlhs_coeff : ∀ z ξ, lhsSym.coefficient (z, ξ) =
      totalOpAction FrmV FrmW D i N (fun q ↦ a.coefficient (q.1, q.2.1)) (z, ξ, μ) := by
    intro z ξ
    simp only [lhsSym, totalOpAction, Symbol.coefficient_sum, Symbol.coefficient_smul,
      Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun s hs ↦ congrArg _
      (Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun α hα ↦ ?_)
    rw [dite_eq_left (hord_of hs hk hα), Symbol.coefficient_inclusion,
      Symbol.coefficient_comp, Symbol.coefficient_ofSpatial, coefficient_symDiffWordSym]
  have hlhs_eq : ∑ s ∈ Finset.range (N + 1),
      (((N.choose s : ℝ) * μ ^ ((d + d) * (N - s)) : ℝ) : ℂ) •
        localDiffApplyC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i
          (quantizeSchwartzValue a.coefficient u) y =
      quantizeSchwartzValue lhsSym.coefficient u y := by
    simp only [lhsSym, Symbol.quantizeSchwartzValue_sum_left, Symbol.coefficient_smul,
      quantizeSchwartzValue_smul_left]
    refine Finset.sum_congr rfl fun s hs ↦ congrArg _ ?_
    rw [localDiffApplyC_eq]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun α hα ↦ ?_
    have hcoeff_eq : ((Symbol.ofSpatial
          (localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α)
          (contDiff_localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α)).comp
          (symDiffWordSym (multiIndexWord α) a)).coefficient =
        fun p ↦ (localMatC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i α p.1).comp
          ((symDiffWordSym (multiIndexWord α) a).coefficient p) :=
      funext fun ⟨z, ξ⟩ ↦ by simp [Symbol.coefficient_comp, Symbol.coefficient_ofSpatial]
    rw [dite_eq_left (hord_of hs hk hα), Symbol.coefficient_inclusion, hcoeff_eq,
      coordinateDeriv_quantizeSchwartzValue_word a (multiIndexWord α) u,
      ← coefficient_symDiffWordSym (multiIndexWord α) a,
      clm_comp_quantizeSchwartzValue _ (symDiffWordSym (multiIndexWord α) a) u y]
  let bumpIdSym : Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rV)) (0 : ℝ) :=
    Symbol.ofSpatial
      (fun z ↦ bumpThree n z • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV)))
      ((bumpThree n).contDiff.smul contDiff_const)
  have hK_le : -((K + 1 : ℕ) : ℝ) ≤ 0 := neg_nonpos.2 (Nat.cast_nonneg _)
  let rhsSym : Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rV)) (0 : ℝ) :=
    bumpIdSym + Symbol.inclusion hK_le (paramRemSymbol FrmV FrmW hD i N K hμ) +
      Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (paramCommSymbol FrmV FrmW hD i N K hμ)
  have hsym_coeff : lhsSym.coefficient = rhsSym.coefficient := by
    funext ⟨z, ξ⟩
    rw [hlhs_coeff z ξ, totalOpAction_paramSymbolCutoff_eq FrmV FrmW hD i N K hμ z ξ]
    simp [rhsSym, bumpIdSym, Symbol.coefficient_add]
  have hq_bump : quantizeSchwartzValue bumpIdSym.coefficient u y = u y := by
    have hb_eq : bumpIdSym.coefficient =
        fun p ↦ bumpThree n p.1 • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV)) :=
      funext fun ⟨z, ξ⟩ ↦ Symbol.coefficient_ofSpatial _ _ (z, ξ)
    rw [hb_eq, quantizeSchwartzValue_comp_fst
      (fun z ↦ bumpThree n z • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV))) u y]
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    by_cases hy2 : y ∈ Metric.closedBall (0 : CoordinateSpace n) 2
    · rw [(bumpThree n).one_of_mem_closedBall (by
        rw [bumpThree_rIn]; exact Metric.closedBall_subset_closedBall (by norm_num) hy2), one_smul]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy2 (hu_supp h)]
  rw [hlhs_eq, hsym_coeff]
  have hadd1 := Symbol.quantizeSchwartzValue_sum_left ({0, 1} : Finset (Fin 2))
    (fun j : Fin 2 ↦ if j = 0 then bumpIdSym +
      Symbol.inclusion hK_le (paramRemSymbol FrmV FrmW hD i N K hμ)
      else Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
        (paramCommSymbol FrmV FrmW hD i N K hμ)) u y
  have hadd2 := Symbol.quantizeSchwartzValue_sum_left ({0, 1} : Finset (Fin 2))
    (fun j : Fin 2 ↦ if j = 0 then bumpIdSym
      else Symbol.inclusion hK_le (paramRemSymbol FrmV FrmW hD i N K hμ)) u y
  simp only [Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide), ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false] at hadd1 hadd2
  change quantizeSchwartzValue
    ((bumpIdSym + Symbol.inclusion _ (paramRemSymbol FrmV FrmW hD i N K hμ)) +
      Symbol.inclusion _ (paramCommSymbol FrmV FrmW hD i N K hμ)).coefficient u y = _
  rw [hadd1, hadd2, hq_bump, Symbol.coefficient_inclusion, Symbol.coefficient_inclusion]

end ParametrixOp

end PaperLib
