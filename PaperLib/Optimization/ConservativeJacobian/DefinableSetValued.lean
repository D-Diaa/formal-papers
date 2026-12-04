module

public import PaperLib.Optimization.ConservativeJacobian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.AnalyticOMinimality.CellGeometry
import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Definable Set-Valued Maps, Carathéodory Convex Hulls, and Conservative Sard Finiteness

This module develops the o-minimal definability theory of set-valued maps and proves the
definable conservative Sard finiteness theorem:

- **Definable set-valued maps**: `Optimization.IsDefinableSetValuedMap` (in coordinate space
  `Fin n → ℝ`) and `Optimization.IsDefinableSetValuedMapEucl` (in `EuclideanSpace ℝ (Fin n)`),
  characterized by o-minimal definability of their graphs.
- **Carathéodory convex hull stability**: pointwise convex hulls preserve o-minimal definability
  of set-valued maps (`Optimization.IsDefinableSetValuedMap.convexHull` and
  `Optimization.IsDefinableSetValuedMapEucl.convexHull`), yielding o-minimal definability of the
  conservative critical locus `{x | 0 ∈ convexHull ℝ (J x)}`
  (`Optimization.IsDefinableSetValuedMap.definable_zero_mem_convexHull` and
  `Optimization.IsDefinableSetValuedMapEucl.definable_zero_mem_convexHull`).
- **Definable conservative Sard finiteness**: if `φ` and its conservative gradient `J` are
  definable in an o-minimal structure `D`, then the set of conservative critical values
  `φ '' {x | 0 ∈ convexHull ℝ (J x)}` is finite
  (`Optimization.finite_image_critical_of_definable_pi` and
  `Optimization.finite_image_critical_of_definable`).

## Main declarations

- `Optimization.IsDefinableSetValuedMap`, `Optimization.isDefinableSetValuedMap_def`,
  `Optimization.isDefinableSetValuedMap_iff`.
- `Optimization.IsDefinableSetValuedMapEucl`, `Optimization.isDefinableSetValuedMapEucl_def`,
  `Optimization.isDefinableSetValuedMapEucl_iff`,
  `Optimization.isDefinableSetValuedMapEucl_toLp_image_iff`.
- `Optimization.IsDefinableSetValuedMap.convexHull`,
  `Optimization.IsDefinableSetValuedMapEucl.convexHull`,
  `Optimization.IsDefinableSetValuedMap.definable_zero_mem_convexHull`,
  `Optimization.IsDefinableSetValuedMapEucl.definable_zero_mem_convexHull`.
- `Optimization.finite_image_critical_of_definable_pi`,
  `Optimization.finite_image_critical_of_definable`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal Pointwise InnerProductSpace

namespace Optimization

/-! ### Definable Set-Valued Maps and Carathéodory Convex Hull -/

section DefinableSetValued

/-- A set-valued map `J : (Fin n → ℝ) → Set (Fin m → ℝ)` is *definable* in an o-minimal structure
`D` if its graph `{(x, y) | y ∈ J x}` in `Fin (n + m) → ℝ` is `D`-definable. -/
def IsDefinableSetValuedMap (D : Real.OMinimalStructure) {n m : ℕ}
    (J : (Fin n → ℝ) → Set (Fin m → ℝ)) : Prop :=
  D.IsDefinable {z : Fin (n + m) → ℝ |
    Real.OMinimalStructure.splitRight z ∈ J (Real.OMinimalStructure.splitLeft z)}

/-- Definitional unfolding of `Optimization.IsDefinableSetValuedMap`. -/
lemma isDefinableSetValuedMap_def (D : Real.OMinimalStructure) {n m : ℕ}
    (J : (Fin n → ℝ) → Set (Fin m → ℝ)) :
    IsDefinableSetValuedMap D J =
      D.IsDefinable {z : Fin (n + m) → ℝ |
        Real.OMinimalStructure.splitRight z ∈ J (Real.OMinimalStructure.splitLeft z)} :=
  rfl

/-- Logical characterization of `Optimization.IsDefinableSetValuedMap`. -/
@[simp, grind =]
lemma isDefinableSetValuedMap_iff {D : Real.OMinimalStructure} {n m : ℕ}
    {J : (Fin n → ℝ) → Set (Fin m → ℝ)} :
    IsDefinableSetValuedMap D J ↔
      D.IsDefinable {z : Fin (n + m) → ℝ |
        Real.OMinimalStructure.splitRight z ∈ J (Real.OMinimalStructure.splitLeft z)} :=
  Iff.rfl

/-- A set-valued map `J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))` is
*definable* in `D` if its coordinate representation via `WithLp.ofLp` and `WithLp.toLp 2` is
`D`-definable. -/
def IsDefinableSetValuedMapEucl (D : Real.OMinimalStructure) {n m : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsDefinableSetValuedMap D (fun x ↦ WithLp.ofLp '' J (WithLp.toLp 2 x))

/-- Definitional unfolding of `Optimization.IsDefinableSetValuedMapEucl`. -/
lemma isDefinableSetValuedMapEucl_def (D : Real.OMinimalStructure) {n m : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    IsDefinableSetValuedMapEucl D J =
      IsDefinableSetValuedMap D (fun x ↦ WithLp.ofLp '' J (WithLp.toLp 2 x)) :=
  rfl

/-- Logical characterization of `Optimization.IsDefinableSetValuedMapEucl`. -/
@[simp, grind =]
lemma isDefinableSetValuedMapEucl_iff {D : Real.OMinimalStructure} {n m : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))} :
    IsDefinableSetValuedMapEucl D J ↔
      IsDefinableSetValuedMap D (fun x ↦ WithLp.ofLp '' J (WithLp.toLp 2 x)) :=
  Iff.rfl

/-- Bridge between coordinate-space and Euclidean-space definable set-valued maps. -/
lemma isDefinableSetValuedMapEucl_toLp_image_iff {D : Real.OMinimalStructure} {n m : ℕ}
    {J : (Fin n → ℝ) → Set (Fin m → ℝ)} :
    IsDefinableSetValuedMapEucl D (fun x ↦ WithLp.toLp 2 '' J x.ofLp) ↔
      IsDefinableSetValuedMap D J := by
  have heq : (fun x : Fin n → ℝ ↦
      WithLp.ofLp '' (WithLp.toLp 2 '' J (WithLp.toLp 2 x).ofLp)) = J := by
    ext x y
    simp only [mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨v, hv, hvy⟩ ↦ hvy ▸ hv, fun hy ↦ ⟨y, hy, rfl⟩⟩
  rw [isDefinableSetValuedMapEucl_def, heq]

private lemma mem_convexHull_pi_iff_fin_succ {m : ℕ} {S : Set (Fin m → ℝ)} {y : Fin m → ℝ} :
    y ∈ convexHull ℝ S ↔
      ∃ (w : Fin (m + 1) → ℝ) (v : Fin (m + 1) → (Fin m → ℝ)),
        (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧ (∀ k, v k ∈ S) ∧
        (∀ j, y j = ∑ k, w k * v k j) := by
  classical
  refine ⟨fun hy ↦ ?_, fun ⟨w, v, hw0, hw1, hvS, hsum⟩ ↦ ?_⟩
  · obtain ⟨ι, _, z, w, hzS, hz_ind, hw_pos, hw_sum, rfl⟩ :=
      eq_pos_convex_span_of_mem_convexHull hy
    obtain ⟨i₀⟩ : Nonempty ι := by
      by_contra h
      simp [not_nonempty_iff.1 h] at hw_sum
    have hcard : Fintype.card ι ≤ Fintype.card (Fin (m + 1)) := by
      rw [Fintype.card_fin]
      have hle := hz_ind.card_le_finrank_succ
      have hfin : Module.finrank ℝ ↥(vectorSpan ℝ (range z)) ≤ m := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (vectorSpan ℝ (range z))
      omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨Function.extend g w 0, Function.extend g z (fun _ ↦ z i₀), ?_, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : ∃ i, g i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [g.injective.extend_apply]
        exact (hw_pos i).le
      · rw [Function.extend_apply' _ _ _ hk]
        exact le_rfl
    · rw [← hw_sum]
      exact (Fintype.sum_of_injective g g.injective w (Function.extend g w 0)
        (fun k hk ↦ Function.extend_apply' w (0 : Fin (m + 1) → ℝ) k hk)
        fun i ↦ (g.injective.extend_apply w 0 i).symm).symm
    · intro k
      by_cases hk : ∃ i, g i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [g.injective.extend_apply]
        exact hzS (mem_range_self i)
      · rw [Function.extend_apply' _ _ _ hk]
        exact hzS (mem_range_self i₀)
    · intro j
      have hvec : (∑ i : ι, w i • z i) =
          ∑ k : Fin (m + 1), Function.extend g w 0 k • Function.extend g z (fun _ ↦ z i₀) k :=
        Fintype.sum_of_injective g g.injective (fun i ↦ w i • z i)
          (fun k ↦ Function.extend g w 0 k • Function.extend g z (fun _ ↦ z i₀) k)
          (fun k hk ↦ by simp [Function.extend_apply' w (0 : Fin (m + 1) → ℝ) k hk])
          fun i ↦ by simp [g.injective.extend_apply]
      simpa [Finset.sum_apply, smul_eq_mul] using congr_fun hvec j
  · have hy_eq : y = ∑ k : Fin (m + 1), w k • v k := by
      ext j
      simpa [Finset.sum_apply, smul_eq_mul] using hsum j
    rw [hy_eq]
    exact (convex_convexHull ℝ S).sum_mem (fun k _ ↦ hw0 k) hw1
      (fun k _ ↦ subset_convexHull ℝ S (hvS k))

private def packCaratheodory {m : ℕ} (w : Fin (m + 1) → ℝ)
    (v : Fin (m + 1) → (Fin m → ℝ)) : Fin ((m + 1) + (m + 1) * m) → ℝ :=
  Fin.addCases w (fun r ↦ let p := finProdFinEquiv.symm r; v p.1 p.2)

/-- Pointwise convex hulls preserve o-minimal definability of set-valued maps (via Carathéodory's
theorem and quantifier elimination). -/
theorem IsDefinableSetValuedMap.convexHull {D : Real.OMinimalStructure} {n m : ℕ}
    {J : (Fin n → ℝ) → Set (Fin m → ℝ)} (hJ : IsDefinableSetValuedMap D J) :
    IsDefinableSetValuedMap D (fun x ↦ _root_.convexHull ℝ (J x)) := by
  classical
  let p : ℕ := (m + 1) + (m + 1) * m
  let idxX : Fin n → Fin ((n + m) + p) := fun i ↦ Fin.castAdd p (Fin.castAdd m i)
  let idxY : Fin m → Fin ((n + m) + p) := fun j ↦ Fin.castAdd p (Fin.natAdd n j)
  let idxW : Fin (m + 1) → Fin ((n + m) + p) :=
    fun k ↦ Fin.natAdd (n + m) (Fin.castAdd ((m + 1) * m) k)
  let idxV : Fin (m + 1) → Fin m → Fin ((n + m) + p) :=
    fun k j ↦ Fin.natAdd (n + m) (Fin.natAdd (m + 1) (finProdFinEquiv (k, j)))
  have h1 : D.IsDefinable {Z : Fin ((n + m) + p) → ℝ | ∀ k : Fin (m + 1), 0 ≤ Z (idxW k)} :=
    (Real.OMinimalStructure.IsDefinable.iInter_fin
      (F := fun k : Fin (m + 1) ↦ {Z : Fin ((n + m) + p) → ℝ | 0 ≤ Z (idxW k)})
      fun k ↦ Real.OMinimalStructure.IsDefinable.const_le_coord D 0 (idxW k)).of_eq
      (Set.ext fun Z ↦ by simp only [mem_iInter, mem_ofPred_eq])
  have h2 : D.IsDefinable {Z : Fin ((n + m) + p) → ℝ | ∑ k : Fin (m + 1), Z (idxW k) = 1} := by
    let P : MvPolynomial (Fin ((n + m) + p)) ℝ :=
      (∑ k : Fin (m + 1), MvPolynomial.X (idxW k)) - 1
    refine (Real.OMinimalStructure.IsDefinable.poly_zero D P).of_eq (Set.ext fun Z ↦ ?_)
    simp [P, sub_eq_zero]
  have h3 : D.IsDefinable {Z : Fin ((n + m) + p) → ℝ |
      ∀ k : Fin (m + 1), (fun j ↦ Z (idxV k j)) ∈ J (fun i ↦ Z (idxX i))} := by
    refine (Real.OMinimalStructure.IsDefinable.iInter_fin
      (F := fun k : Fin (m + 1) ↦
        {Z : Fin ((n + m) + p) → ℝ | (fun j ↦ Z (idxV k j)) ∈ J (fun i ↦ Z (idxX i))})
      fun k ↦ ?_).of_eq (Set.ext fun Z ↦ by simp only [mem_iInter, mem_ofPred_eq])
    let π : Fin (n + m) → Fin ((n + m) + p) := Fin.addCases idxX (fun j ↦ idxV k j)
    refine (hJ.preimage_coord π).of_eq (Set.ext fun Z ↦ ?_)
    have hπ : Z ∘ π = Fin.append (fun i ↦ Z (idxX i)) (fun j ↦ Z (idxV k j)) := by
      ext t
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
      · simp [π, Fin.append_left]
      · simp [π, Fin.append_right]
    have hL : Real.OMinimalStructure.splitLeft (Z ∘ π) = fun i ↦ Z (idxX i) := by
      rw [hπ, Real.OMinimalStructure.splitLeft_append]
    have hR : Real.OMinimalStructure.splitRight (Z ∘ π) = fun j ↦ Z (idxV k j) := by
      rw [hπ, Real.OMinimalStructure.splitRight_append]
    simp only [mem_ofPred_eq, hL, hR]
  have h4 : D.IsDefinable {Z : Fin ((n + m) + p) → ℝ |
      ∀ j : Fin m, Z (idxY j) = ∑ k : Fin (m + 1), Z (idxW k) * Z (idxV k j)} := by
    refine (Real.OMinimalStructure.IsDefinable.iInter_fin
      (F := fun j : Fin m ↦
        {Z : Fin ((n + m) + p) → ℝ | Z (idxY j) = ∑ k : Fin (m + 1), Z (idxW k) * Z (idxV k j)})
      fun j ↦ ?_).of_eq (Set.ext fun Z ↦ by simp only [mem_iInter, mem_ofPred_eq])
    let Q : MvPolynomial (Fin ((n + m) + p)) ℝ :=
      MvPolynomial.X (idxY j) -
        ∑ k : Fin (m + 1), MvPolynomial.X (idxW k) * MvPolynomial.X (idxV k j)
    refine (Real.OMinimalStructure.IsDefinable.poly_zero D Q).of_eq (Set.ext fun Z ↦ ?_)
    simp [Q, sub_eq_zero]
  refine ((h1.inter h2).inter (h3.inter h4)).exists_append.of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff]
  rw [mem_convexHull_pi_iff_fin_succ]
  refine ⟨fun ⟨u, ⟨hw0, hw1⟩, hvJ, hsum⟩ ↦ ?_, fun ⟨w, v, hw0, hw1, hvJ, hsum⟩ ↦ ?_⟩
  · refine ⟨fun k ↦ Fin.append z u (idxW k), fun k j ↦ Fin.append z u (idxV k j),
      hw0, hw1, fun k ↦ ?_, fun j ↦ ?_⟩
    · have hX : (fun i ↦ Fin.append z u (idxX i)) = Real.OMinimalStructure.splitLeft z :=
        funext fun i ↦ Fin.append_left z u (Fin.castAdd m i)
      simpa only [hX] using hvJ k
    · have hY : Fin.append z u (idxY j) = Real.OMinimalStructure.splitRight z j :=
        Fin.append_left z u (Fin.natAdd n j)
      simpa only [hY] using hsum j
  · have hX : (fun i ↦ Fin.append z (packCaratheodory w v) (idxX i)) =
        Real.OMinimalStructure.splitLeft z :=
      funext fun i ↦ Fin.append_left z (packCaratheodory w v) (Fin.castAdd m i)
    have hY : ∀ j, Fin.append z (packCaratheodory w v) (idxY j) =
        Real.OMinimalStructure.splitRight z j :=
      fun j ↦ Fin.append_left z (packCaratheodory w v) (Fin.natAdd n j)
    have hW : ∀ k, Fin.append z (packCaratheodory w v) (idxW k) = w k := fun k ↦ by
      dsimp only [idxW]
      rw [Fin.append_right, packCaratheodory, Fin.addCases_left]
    have hV : ∀ k j, Fin.append z (packCaratheodory w v) (idxV k j) = v k j := fun k j ↦ by
      dsimp only [idxV]
      rw [Fin.append_right, packCaratheodory, Fin.addCases_right]
      simp [Equiv.symm_apply_apply]
    refine ⟨packCaratheodory w v, ⟨fun k ↦ ?_, ?_⟩, fun k ↦ ?_, fun j ↦ ?_⟩
    · rw [hW]; exact hw0 k
    · simp only [hW]; exact hw1
    · have hVk : (fun j ↦ Fin.append z (packCaratheodory w v) (idxV k j)) = v k :=
        funext fun j ↦ hV k j
      rw [hX, hVk]
      exact hvJ k
    · simp only [hY, hW, hV]
      exact hsum j

/-- Pointwise convex hulls preserve o-minimal definability of set-valued maps on Euclidean
space. -/
theorem IsDefinableSetValuedMapEucl.convexHull {D : Real.OMinimalStructure} {n m : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hJ : IsDefinableSetValuedMapEucl D J) :
    IsDefinableSetValuedMapEucl D (fun x ↦ _root_.convexHull ℝ (J x)) := by
  rw [isDefinableSetValuedMapEucl_iff] at hJ ⊢
  let e := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap
  have himg : (fun x : Fin n → ℝ ↦ WithLp.ofLp '' _root_.convexHull ℝ (J (WithLp.toLp 2 x))) =
      fun x : Fin n → ℝ ↦ _root_.convexHull ℝ (WithLp.ofLp '' J (WithLp.toLp 2 x)) :=
    funext fun x ↦ e.image_convexHull (J (WithLp.toLp 2 x))
  rw [himg]
  exact hJ.convexHull

/-- The conservative critical locus `{x | 0 ∈ convexHull ℝ (J x)}` of a `D`-definable set-valued
map `J` is `D`-definable. -/
theorem IsDefinableSetValuedMap.definable_zero_mem_convexHull {D : Real.OMinimalStructure}
    {n m : ℕ} {J : (Fin n → ℝ) → Set (Fin m → ℝ)} (hJ : IsDefinableSetValuedMap D J) :
    D.IsDefinable {x : Fin n → ℝ | (0 : Fin m → ℝ) ∈ _root_.convexHull ℝ (J x)} :=
  (hJ.convexHull.fiber_right (0 : Fin m → ℝ)).of_eq (by ext x; simp)

/-- Euclidean version of `IsDefinableSetValuedMap.definable_zero_mem_convexHull`. -/
theorem IsDefinableSetValuedMapEucl.definable_zero_mem_convexHull {D : Real.OMinimalStructure}
    {n m : ℕ} {J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hJ : IsDefinableSetValuedMapEucl D J) :
    D.IsDefinable {x : Fin n → ℝ |
      (0 : EuclideanSpace ℝ (Fin m)) ∈ _root_.convexHull ℝ (J (WithLp.toLp 2 x))} := by
  refine (IsDefinableSetValuedMap.definable_zero_mem_convexHull hJ).of_eq (Set.ext fun x ↦ ?_)
  let e := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  have himg : WithLp.ofLp '' J (WithLp.toLp 2 x) = e.toLinearMap '' J (WithLp.toLp 2 x) := by
    ext v; simp [e]
  simp only [mem_ofPred_eq]
  rw [himg, ← e.toLinearMap.image_convexHull]
  exact ⟨fun ⟨v, hv, hv0⟩ ↦ (e.map_eq_zero_iff.1 hv0) ▸ hv,
    fun h0 ↦ ⟨0, h0, map_zero e.toLinearMap⟩⟩

end DefinableSetValued

/-! ### Definable Conservative Sard Finiteness -/

section SardFiniteness

private lemma lipschitzOnWith_closedBall_of_contDiffOn {n m : ℕ} {W : Set (Fin n → ℝ)}
    {Ψ : (Fin n → ℝ) → (Fin m → ℝ)} (hWo : IsOpen W) (hΨ : ContDiffOn ℝ 1 Ψ W)
    {u₀ : Fin n → ℝ} {r : ℝ} (hsub : Metric.closedBall u₀ r ⊆ W) :
    ∃ C : ℝ≥0, LipschitzOnWith C Ψ (Metric.closedBall u₀ r) := by
  have hdiff : ∀ u ∈ Metric.closedBall u₀ r, DifferentiableAt ℝ Ψ u := fun u hu ↦
    (hΨ.contDiffAt (hWo.mem_nhds (hsub hu))).differentiableAt one_ne_zero
  have hfderiv_cont : ContinuousOn (fderiv ℝ Ψ) W :=
    (hΨ.continuousOn_fderivWithin hWo.uniqueDiffOn le_rfl).congr fun u hu ↦
      (fderivWithin_of_isOpen hWo hu).symm
  obtain ⟨B, hB⟩ := (isCompact_closedBall u₀ r).exists_bound_of_continuousOn
    (hfderiv_cont.mono hsub)
  refine ⟨⟨max B 0, le_max_right B 0⟩,
    (convex_closedBall u₀ r).lipschitzOnWith_of_nnNorm_fderiv_le hdiff fun u hu ↦ ?_⟩
  exact Subtype.mk_le_mk.2 ((hB u hu).trans (le_max_left B 0))

private lemma apply_zero_of_ae_zero_Ioo {h : ℝ → ℝ} (hcont : ContinuousOn h (Icc 0 1))
    (hae : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → h t = 0) : h 0 = 0 := by
  by_contra hne
  have hpos : 0 < |h 0| := abs_pos.mpr hne
  have hcont_abs : ContinuousWithinAt (fun t ↦ |h t|) (Icc 0 1) 0 :=
    continuous_abs.continuousAt.comp_continuousWithinAt
      (hcont.continuousWithinAt ⟨le_rfl, zero_le_one⟩)
  have hnhds : {t ∈ Icc (0 : ℝ) 1 | 0 < |h t|} ∈ 𝓝[Icc (0 : ℝ) 1] 0 :=
    Filter.inter_mem self_mem_nhdsWithin (hcont_abs.eventually (Ioi_mem_nhds hpos))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  let ε : ℝ := min (η / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hη) (by norm_num)
  have hvol_zero : volume (Ioo (0 : ℝ) ε) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with t ht htε
    have ht1 : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨htε.1, (htε.2.trans_le (min_le_right _ _)).trans (by norm_num)⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) η ∩ Icc 0 1 := by
      refine ⟨?_, ht1.1.le, ht1.2.le⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htε.1]
      exact htε.2.trans_le ((min_le_left _ _).trans (half_lt_self hη).le)
    exact (hball ht_ball).2.ne' (abs_eq_zero.2 (ht ht1))
  have hvol_pos : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) ε) := by
    rw [Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr hε
  exact hvol_pos.ne' hvol_zero

private lemma subsingleton_image_of_cell_subset_critical {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → ℝ} {J : (Fin n → ℝ) → Set (Fin n → ℝ)}
    (hJ_cons : IsConservativeGradient (fun x : EuclideanSpace ℝ (Fin n) ↦ φ x.ofLp)
      (fun x ↦ WithLp.toLp 2 '' J x.ofLp))
    {τ : Real.OMinimalStructure.CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell 1 τ C)
    (hCS : C ⊆ {x : Fin n → ℝ | (0 : Fin n → ℝ) ∈ convexHull ℝ (J x)})
    (hcell : D.IsCellFunOn 1 τ C φ) :
    (φ '' C).Subsingleton := by
  classical
  rcases hcell with ⟨_, g, hg_cd, hg_eq⟩
  obtain ⟨hWo, Ψ, _, hΨ_cd, hΨ_in, _⟩ := hC.exists_param
  let W : Set (Fin τ.dim → ℝ) := τ.openProj '' C
  have hW_conn : IsConnected W := hC.isPathConnected_openProj_image.isConnected
  have hg_diff : DifferentiableOn ℝ g W := hg_cd.differentiableOn one_ne_zero
  have hfderiv_zero : W.EqOn (fderiv ℝ g) 0 := by
    intro u₀ hu₀
    ext v
    simp only [Pi.zero_apply, zero_apply]
    by_cases hv : v = 0
    · subst hv; exact map_zero _
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hWo u₀ hu₀
      let δ : ℝ := r / (2 * ‖v‖)
      have hδ : 0 < δ := div_pos hr (by positivity)
      let σ : ℝ → (Fin τ.dim → ℝ) := fun t ↦ u₀ + (t * δ) • v
      have hσ_maps : MapsTo σ (Icc 0 1) (Metric.closedBall u₀ (δ * ‖v‖)) := by
        intro t ht
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg ht.1 hδ.le)]
        calc
          t * δ * ‖v‖ = t * (δ * ‖v‖) := mul_assoc _ _ _
          _ ≤ 1 * (δ * ‖v‖) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
          _ = δ * ‖v‖ := one_mul _
      have hK_sub : Metric.closedBall u₀ (δ * ‖v‖) ⊆ W := by
        refine (Metric.closedBall_subset_ball ?_).trans hball
        dsimp only [δ]
        have hmul : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by
          field_simp [hv_pos.ne']
        linarith
      obtain ⟨CΨ, hΨ_lip⟩ := lipschitzOnWith_closedBall_of_contDiffOn hWo hΨ_cd hK_sub
      let Kσ : ℝ≥0 := ⟨δ * ‖v‖, by positivity⟩
      have hσ_lip : LipschitzWith Kσ σ := by
        refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
        rw [dist_eq_norm, show σ t₁ - σ t₂ = ((t₁ - t₂) * δ) • v by dsimp [σ]; module,
          norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, Real.dist_eq]
        change |t₁ - t₂| * δ * ‖v‖ ≤ (δ * ‖v‖) * |t₁ - t₂|
        linarith
      let toE : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
      let ρ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ toE (Ψ (σ t))
      have hρ_lip : LipschitzOnWith (‖toE‖₊ * (CΨ * Kσ)) ρ (Icc 0 1) := by
        have h1 : LipschitzOnWith (CΨ * Kσ) (Ψ ∘ σ) (Icc 0 1) :=
          hΨ_lip.comp hσ_lip.lipschitzOnWith hσ_maps
        exact toE.lipschitzWith.lipschitzOnWith.comp h1 (mapsTo_univ _ _)
      have hρ_ac : IsACPath ρ := by
        rw [isACPath_iff]
        exact (hρ_lip.mono (by rw [uIcc_of_le zero_le_one])).absolutelyContinuousOnInterval
      have hσ_diff : ∀ t, HasDerivAt σ (δ • v) t := fun t ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s * δ) • v) ((1 * δ) • v) t :=
          ((hasDerivAt_id t).mul_const δ).smul_const v
        convert (hasDerivAt_const t u₀).add h1 using 1
        simp
      have hρ_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ ρ t := fun t ht ↦ by
        have hΨt : DifferentiableAt ℝ Ψ (σ t) :=
          (hΨ_cd.contDiffAt (hWo.mem_nhds (hK_sub (hσ_maps ht)))).differentiableAt one_ne_zero
        exact toE.differentiableAt.comp t (hΨt.comp t (hσ_diff t).differentiableAt)
      have hφρ_eq : Set.EqOn ((fun x : EuclideanSpace ℝ (Fin n) ↦ φ x.ofLp) ∘ ρ) (g ∘ σ)
          (Icc 0 1) := fun t ht ↦ by
        have hmem := hΨ_in (σ t) (hK_sub (hσ_maps ht))
        change φ (Ψ (σ t)) = g (σ t)
        rw [hg_eq _ hmem.1, hmem.2]
      have hφρ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
          deriv ((fun x : EuclideanSpace ℝ (Fin n) ↦ φ x.ofLp) ∘ ρ) t =
            fderiv ℝ g (σ t) (δ • v) := fun t ht ↦ by
        have hev : ((fun x : EuclideanSpace ℝ (Fin n) ↦ φ x.ofLp) ∘ ρ) =ᶠ[𝓝 t] (g ∘ σ) :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
            hφρ_eq (Ioo_subset_Icc_self hs)
        rw [hev.deriv_eq]
        have hgt : HasFDerivAt g (fderiv ℝ g (σ t)) (σ t) :=
          ((hg_cd.contDiffAt
            (hWo.mem_nhds (hK_sub (hσ_maps (Ioo_subset_Icc_self ht))))).differentiableAt
            one_ne_zero).hasFDerivAt
        exact (hgt.comp_hasDerivAt t (hσ_diff t)).deriv
      have h0_mem : ∀ t ∈ Icc (0 : ℝ) 1,
          (0 : EuclideanSpace ℝ (Fin n)) ∈
            convexHull ℝ (WithLp.toLp 2 '' J (ρ t).ofLp) := fun t ht ↦ by
        have hΨt : Ψ (σ t) ∈ C := (hΨ_in (σ t) (hK_sub (hσ_maps ht))).1
        have h0_pi : (0 : Fin n → ℝ) ∈ convexHull ℝ (J (Ψ (σ t))) := hCS hΨt
        have hro : (ρ t).ofLp = Ψ (σ t) := rfl
        let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
        have himg : WithLp.toLp 2 '' J (Ψ (σ t)) = e '' J (Ψ (σ t)) := by
          ext w; simp [e]
        rw [hro, himg, ← e.image_convexHull]
        exact ⟨0, h0_pi, map_zero e⟩
      have hae_chain :=
        (ae_restrict_iff' measurableSet_Icc).1 (hJ_cons.convexHull.2.2.2 ρ hρ_ac)
      have hae_Ioo : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → fderiv ℝ g (σ t) (δ • v) = 0 := by
        filter_upwards [hae_chain] with t ht htIoo
        have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self htIoo
        have hchain := (ht htIcc).2 (hρ_diff t htIcc) 0 (h0_mem t htIcc)
        rw [inner_zero_left, hφρ_deriv t htIoo] at hchain
        exact hchain
      have hcont_fd : ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (σ t) (δ • v)) (Icc 0 1) := by
        have hg_fcont : ContinuousOn (fderiv ℝ g) W :=
          (hg_cd.continuousOn_fderivWithin hWo.uniqueDiffOn le_rfl).congr fun u hu ↦
            (fderivWithin_of_isOpen hWo hu).symm
        exact (hg_fcont.comp hσ_lip.continuous.continuousOn
          (hσ_maps.mono_right hK_sub)).clm_apply continuousOn_const
      have h0 := apply_zero_of_ae_zero_Ioo hcont_fd hae_Ioo
      have hσ0 : σ 0 = u₀ := by simp [σ]
      rw [hσ0, map_smul, smul_eq_zero] at h0
      exact h0.resolve_left hδ.ne'
  obtain ⟨c, hc⟩ :=
    hWo.exists_is_const_of_fderiv_eq_zero hW_conn.isPreconnected hg_diff hfderiv_zero
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  rw [hg_eq x₁ hx₁, hg_eq x₂ hx₂, hc _ ⟨x₁, hx₁, rfl⟩, hc _ ⟨x₂, hx₂, rfl⟩]

/-- **Definable Conservative Sard Finiteness (coordinate space)**: if `φ : (Fin n → ℝ) → ℝ` is
`D`-definable and `J : (Fin n → ℝ) → Set (Fin n → ℝ)` is a `D`-definable conservative gradient
for `φ`, then the set of conservative critical values
`φ '' {x | 0 ∈ convexHull ℝ (J x)}` is finite. -/
theorem finite_image_critical_of_definable_pi {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → ℝ} (hφ : D.IsDefinableFun Set.univ φ)
    {J : (Fin n → ℝ) → Set (Fin n → ℝ)} (hJ_def : IsDefinableSetValuedMap D J)
    (hJ_cons : IsConservativeGradient (fun x : EuclideanSpace ℝ (Fin n) ↦ φ x.ofLp)
      (fun x ↦ WithLp.toLp 2 '' J x.ofLp)) :
    (φ '' {x : Fin n → ℝ | (0 : Fin n → ℝ) ∈ convexHull ℝ (J x)}).Finite := by
  classical
  let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | (0 : Fin n → ℝ) ∈ convexHull ℝ (J x)}
  have hS : D.IsDefinable S := hJ_def.definable_zero_mem_convexHull
  obtain ⟨𝒟, h𝒟, hcompat, _, hfun⟩ :=
    D.exists_cellPartition_smooth_fin (k := 1) (hk := by norm_num)
      {S} (fun A hA ↦ by rw [Finset.mem_singleton.mp hA]; exact hS)
      (fun _ : Fin 1 ↦ Set.univ) (fun _ ↦ φ) (fun _ ↦ hφ)
  have hS_eq : S = ⋃ C ∈ 𝒟.filter (· ⊆ S), C := by
    ext x
    simp only [mem_iUnion, Finset.mem_filter, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨C, ⟨_, hCS⟩, hxC⟩ ↦ hCS hxC⟩
    have hxU : x ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2 ▸ mem_univ x
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hxU
    rcases hcompat C hC S (Finset.mem_singleton_self S) with hCS | hdisj
    · exact ⟨C, ⟨hC, hCS⟩, hxC⟩
    · exact False.elim (disjoint_left.1 hdisj hxC hx)
  change (φ '' S).Finite
  rw [hS_eq, image_iUnion₂]
  refine (𝒟.filter (· ⊆ S)).finite_toSet.biUnion fun C hC ↦ ?_
  obtain ⟨hC𝒟, hCS⟩ := Finset.mem_filter.1 hC
  obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC𝒟
  exact (subsingleton_image_of_cell_subset_critical hJ_cons hCcell hCS
    (hfun C hC𝒟 τ hCcell 0 (subset_univ C))).finite

/-- **Definable Conservative Sard Finiteness (Euclidean space)**: if
`φ : EuclideanSpace ℝ (Fin n) → ℝ` is `D`-definable and
`J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))` is a `D`-definable conservative
gradient for `φ`, then `φ '' {x | 0 ∈ convexHull ℝ (J x)}` is finite. -/
theorem finite_image_critical_of_definable {D : Real.OMinimalStructure} {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : D.IsDefinableFun Set.univ (fun x ↦ φ (WithLp.toLp 2 x)))
    {J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hJ_def : IsDefinableSetValuedMapEucl D J)
    (hJ_cons : IsConservativeGradient φ J) :
    (φ '' {x : EuclideanSpace ℝ (Fin n) |
      (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (J x)}).Finite := by
  let φ_pi : (Fin n → ℝ) → ℝ := fun x ↦ φ (WithLp.toLp 2 x)
  let J_pi : (Fin n → ℝ) → Set (Fin n → ℝ) := fun x ↦ WithLp.ofLp '' J (WithLp.toLp 2 x)
  have hcons_pi : IsConservativeGradient (fun x : EuclideanSpace ℝ (Fin n) ↦ φ_pi x.ofLp)
      (fun x ↦ WithLp.toLp 2 '' J_pi x.ofLp) := by
    have himg : (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 '' J_pi x.ofLp) = J := by
      ext x v
      simp only [J_pi, mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
    simpa [φ_pi, himg] using hJ_cons
  refine (finite_image_critical_of_definable_pi hφ hJ_def hcons_pi).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x.ofLp, ?_, rfl⟩
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  have himg : J_pi x.ofLp = e '' J x := by
    ext v; simp [J_pi, e]
  change (0 : Fin n → ℝ) ∈ convexHull ℝ (J_pi x.ofLp)
  rw [himg, ← e.image_convexHull]
  exact ⟨0, hx, map_zero e⟩

end SardFiniteness

end Optimization
