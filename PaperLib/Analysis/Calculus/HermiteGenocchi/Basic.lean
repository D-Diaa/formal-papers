module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.MeasureTheory.Integral.FullSimplex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Simplex Volumes, Barycentric Combinations, and the Hermite--Genocchi Integral Operator

This module develops the measure-theoretic and analytic foundations of the Hermite--Genocchi
simplex formula: exact beta-type power integrals and Lebesgue volumes $(m!)^{-1}$ of
`TauCeti.fullSimplex m` and `TauCeti.coordinateSimplex (Fin m)`, barycentric node combinations
`Lagrange.simplexBarycenter`, the simplex integral operator `Lagrange.simplexAverage`, and the
Hermite--Genocchi operator `Lagrange.hermiteGenocchi`, together with convex-hull image
parametrization, linearity, $\mathfrak{S}_{m+1}$ vertex permutation symmetry, and sharp Bochner
norm bounds.

## Main declarations

* `TauCeti.setIntegral_coordinateSimplex_eq_fullSimplex`,
  `TauCeti.integral_sub_sum_pow_fullSimplex`, `TauCeti.volume_real_fullSimplex`,
  `TauCeti.volume_fullSimplex`, `TauCeti.volume_coordinateSimplex_fin`,
  `TauCeti.volume_real_coordinateSimplex_fin`: simplex change of variables, power integrals, and
  Lebesgue measure $(m!)^{-1}$ of `TauCeti.fullSimplex m` and `TauCeti.coordinateSimplex (Fin m)`.
* `Lagrange.simplexBarycenter`, `Lagrange.simplexBarycenter_mem_convexHull`,
  `Lagrange.image_simplexBarycenter_fullSimplex`, `Lagrange.contDiff_simplexBarycenter`,
  `Lagrange.simplexBarycenter_simplexMapAmbient_perm`: affine barycentric parametrization of the
  convex hull of node tuples and equivariance under vertex permutations.
* `Lagrange.simplexAverage`, `Lagrange.hermiteGenocchi`, `Lagrange.simplexAverage_comp_perm`,
  `Lagrange.hermiteGenocchi_comp_perm`, `Lagrange.norm_simplexAverage_le`,
  `Lagrange.norm_hermiteGenocchi_le`: simplex integral and Hermite--Genocchi operators,
  linearity, postcomposition with continuous linear maps, $\mathfrak{S}_{m+1}$ symmetry, and
  sharp $(m!)^{-1}$ norm bounds.
-/

@[expose] public section

open Finset Filter MeasureTheory Set WithLp
open scoped ContDiff ENNReal Topology

namespace TauCeti

/-- Change of variables between `TauCeti.coordinateSimplex (Fin m)` and `TauCeti.fullSimplex m`
along the measure-preserving `EuclideanSpace` identification `WithLp.ofLp`. -/
theorem setIntegral_coordinateSimplex_eq_fullSimplex {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : ℕ) (g : (Fin m → ℝ) → F) :
    ∫ y in coordinateSimplex (Fin m), g y = ∫ u in fullSimplex m, g u.ofLp := by
  have hpre : ofLp ⁻¹' coordinateSimplex (Fin m) = fullSimplex m := by ext u; simp
  rw [← (PiLp.volume_preserving_ofLp (Fin m)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurableEmbedding, hpre]

/-- Exact beta-type power integral over `TauCeti.fullSimplex m`:
`∫ u in fullSimplex m, (1 - ∑ i, u i) ^ n = n! / (m + n)!`. -/
theorem integral_sub_sum_pow_fullSimplex (m : ℕ) :
    ∀ n : ℕ, ∫ u in fullSimplex m, (1 - ∑ i : Fin m, u i) ^ n =
      (n.factorial : ℝ) / ((m + n).factorial : ℝ) := by
  induction m with
  | zero =>
    intro n
    have hv : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
        Measure.pi_of_empty]; simp
    have hpre := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    have hvLp : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by simpa [hv] using hpre
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [show fullSimplex 0 = Set.univ by ext u; simp, Measure.real, hvLp, div_self hn]
  | succ m ih =>
    intro n
    have hcont : Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (1 - ∑ i : Fin (m + 1), u i) ^ n := by
      have hu : ∀ i : Fin (m + 1), Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ u i :=
        fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).continuous
      fun_prop
    rw [setIntegral_fullSimplex_eq_iterated
      (hcont.continuousOn.integrableOn_compact (isCompact_fullSimplex _)) 0]
    have hinner (y : Fin m → ℝ) (hy : y ∈ coordinateSimplex (Fin m)) :
        ∫ t in Icc 0 (1 - ∑ k, y k),
          (1 - ∑ i : Fin (m + 1), (toLp 2 (Fin.insertNth 0 t y) :
            EuclideanSpace ℝ (Fin (m + 1))) i) ^ n =
          (1 - ∑ k, y k) ^ (n + 1) / (n + 1 : ℝ) := by
      set S : ℝ := 1 - ∑ k, y k
      have hS : 0 ≤ S := sub_nonneg.mpr ((mem_coordinateSimplex _ _).1 hy).2
      have hsum : ∀ t : ℝ, 1 - ∑ i : Fin (m + 1),
          (toLp 2 (Fin.insertNth 0 t y) : EuclideanSpace ℝ (Fin (m + 1))) i = S - t := fun t ↦ by
        simp [S, Fin.sum_univ_succ]; ring
      simp_rw [hsum]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) S, sub_self, sub_zero,
        integral_pow]; simp [S]
    rw [setIntegral_congr_fun (isClosed_coordinateSimplex _).measurableSet hinner,
      setIntegral_coordinateSimplex_eq_fullSimplex]
    simp_rw [div_eq_mul_inv]; rw [integral_mul_const, ih (n + 1)]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hmn : ((m + 1 + n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show m + (n + 1) = m + 1 + n by omega, Nat.factorial_succ n]
    push_cast; field_simp [hn1, hmn]

/-- Real-valued Lebesgue volume of `TauCeti.fullSimplex m`: `(m!)⁻¹`. -/
@[simp]
theorem volume_real_fullSimplex (m : ℕ) :
    volume.real (fullSimplex m) = (m.factorial : ℝ)⁻¹ := by
  simpa [one_div] using integral_sub_sum_pow_fullSimplex m 0

/-- Exact `ℝ≥0∞`-valued Lebesgue measure of `TauCeti.fullSimplex m`. -/
@[simp]
theorem volume_fullSimplex (m : ℕ) :
    volume (fullSimplex m) = ENNReal.ofReal ((m.factorial : ℝ)⁻¹) := by
  rw [← volume_real_fullSimplex m, Measure.real,
    ENNReal.ofReal_toReal (isCompact_fullSimplex m).measure_lt_top.ne]

/-- Exact `ℝ≥0∞`-valued Lebesgue measure of `TauCeti.coordinateSimplex (Fin m)`. -/
@[simp]
theorem volume_coordinateSimplex_fin (m : ℕ) :
    volume (coordinateSimplex (Fin m)) = ENNReal.ofReal ((m.factorial : ℝ)⁻¹) := by
  have hpre : ofLp ⁻¹' coordinateSimplex (Fin m) = fullSimplex m := by ext u; simp
  rw [← (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (isClosed_coordinateSimplex (Fin m)).measurableSet.nullMeasurableSet, hpre, volume_fullSimplex]

/-- Real-valued Lebesgue volume of `TauCeti.coordinateSimplex (Fin m)`. -/
@[simp]
theorem volume_real_coordinateSimplex_fin (m : ℕ) :
    volume.real (coordinateSimplex (Fin m)) = (m.factorial : ℝ)⁻¹ := by
  rw [Measure.real, volume_coordinateSimplex_fin,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]

end TauCeti

namespace Lagrange

private lemma convexHull_range_subset {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {U : Set E}
    (hU : Convex ℝ U) {x : ι → E} (hx : ∀ i, x i ∈ U) : convexHull ℝ (Set.range x) ⊆ U :=
  hU.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hx)

section Barycenter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine barycentric combination `β_x(u) = (1 - ∑ i, u i) • x 0 + ∑ i, u i • x i.succ`. -/
noncomputable def simplexBarycenter {m : ℕ} (x : Fin (m + 1) → E)
    (u : EuclideanSpace ℝ (Fin m)) : E :=
  (1 - ∑ i : Fin m, u i) • x 0 + ∑ i : Fin m, u i • x i.succ

/-- Unapplied definitional unfolding of `Lagrange.simplexBarycenter`. -/
theorem simplexBarycenter_def {m : ℕ} :
    simplexBarycenter (E := E) (m := m) =
      fun x u ↦ (1 - ∑ i : Fin m, u i) • x 0 + ∑ i : Fin m, u i • x i.succ := rfl

/-- Pointwise evaluation of `Lagrange.simplexBarycenter`. -/
@[grind =]
theorem simplexBarycenter_apply {m : ℕ} (x : Fin (m + 1) → E) (u : EuclideanSpace ℝ (Fin m)) :
    simplexBarycenter x u = (1 - ∑ i : Fin m, u i) • x 0 + ∑ i : Fin m, u i • x i.succ := rfl

/-- Edge-vector expansion `β_x(u) = x 0 + ∑ i, u i • (x i.succ - x 0)`. -/
theorem simplexBarycenter_eq_add_sum_sub {m : ℕ} (x : Fin (m + 1) → E)
    (u : EuclideanSpace ℝ (Fin m)) :
    simplexBarycenter x u = x 0 + ∑ i : Fin m, u i • (x i.succ - x 0) := by
  rw [simplexBarycenter_apply, sub_smul, one_smul, Finset.sum_smul]
  simp only [smul_sub, Finset.sum_sub_distrib]; abel

/-- Constant-node collapse of `Lagrange.simplexBarycenter`. -/
@[simp]
theorem simplexBarycenter_const {m : ℕ} (a : E) (u : EuclideanSpace ℝ (Fin m)) :
    simplexBarycenter (fun _ : Fin (m + 1) ↦ a) u = a := by
  rw [simplexBarycenter_eq_add_sum_sub]; simp

/-- At `u = 0`, `Lagrange.simplexBarycenter x 0 = x 0`. -/
@[simp]
theorem simplexBarycenter_zero_left {m : ℕ} (x : Fin (m + 1) → E) :
    simplexBarycenter x 0 = x 0 := by rw [simplexBarycenter_eq_add_sum_sub]; simp

/-- At `m = 0`, `Lagrange.simplexBarycenter` collapses to `x 0`. -/
@[simp]
theorem simplexBarycenter_fin_zero (x : Fin 1 → E) (u : EuclideanSpace ℝ (Fin 0)) :
    simplexBarycenter x u = x 0 := by rw [simplexBarycenter_apply]; simp

/-- Joint $C^n$ smoothness of `(x, u) ↦ simplexBarycenter x u`. -/
theorem contDiff_simplexBarycenter {m : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun p : (Fin (m + 1) → E) × EuclideanSpace ℝ (Fin m) ↦ simplexBarycenter p.1 p.2) := by
  have hu (i : Fin m) :
      ContDiff ℝ n (fun p : (Fin (m + 1) → E) × EuclideanSpace ℝ (Fin m) ↦ p.2 i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hx (k : Fin (m + 1)) :
      ContDiff ℝ n (fun p : (Fin (m + 1) → E) × EuclideanSpace ℝ (Fin m) ↦ p.1 k) :=
    (ContinuousLinearMap.proj k : (Fin (m + 1) → E) →L[ℝ] E).contDiff.comp contDiff_fst
  change ContDiff ℝ n (fun p : (Fin (m + 1) → E) × EuclideanSpace ℝ (Fin m) ↦
    (1 - ∑ i : Fin m, p.2 i) • p.1 0 + ∑ i : Fin m, p.2 i • p.1 i.succ)
  exact ((contDiff_const.sub (ContDiff.sum fun i _ ↦ hu i)).smul (hx 0)).add
    (ContDiff.sum fun i _ ↦ (hu i).smul (hx i.succ))

/-- Continuity of `u ↦ simplexBarycenter x u` for fixed nodes `x`. -/
theorem continuous_simplexBarycenter {m : ℕ} (x : Fin (m + 1) → E) :
    Continuous (simplexBarycenter x) :=
  (contDiff_simplexBarycenter (n := 0)).continuous.comp (continuous_const.prodMk continuous_id)

/-- For `u ∈ TauCeti.fullSimplex m`, `simplexBarycenter x u ∈ convexHull ℝ (Set.range x)`. -/
theorem simplexBarycenter_mem_convexHull {m : ℕ} (x : Fin (m + 1) → E)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ TauCeti.fullSimplex m) :
    simplexBarycenter x u ∈ convexHull ℝ (Set.range x) := by
  rw [TauCeti.mem_fullSimplex_iff] at hu
  let w : Fin (m + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ i : Fin m, u i) (fun i ↦ u i)
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨Fin (m + 1), inferInstance, w, x, fun k ↦ ?_, ?_, fun k ↦ Set.mem_range_self k, ?_⟩
  · cases k using Fin.cases with
    | zero => simp [w, sub_nonneg, hu.2]
    | succ i => simp [w, hu.1 i]
  · rw [Fin.sum_univ_succ]; simp [w]
  · rw [Fin.sum_univ_succ]; rfl

/-- Exact convex-hull parametrization: `simplexBarycenter x '' fullSimplex m` equals
`convexHull ℝ (Set.range x)`. -/
theorem image_simplexBarycenter_fullSimplex {m : ℕ} (x : Fin (m + 1) → E) :
    simplexBarycenter x '' TauCeti.fullSimplex m = convexHull ℝ (Set.range x) := by
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩; exact simplexBarycenter_mem_convexHull x hu
  · intro hp
    rw [convexHull_range_eq_exists_affineCombination] at hp
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hp
    rw [Finset.affineCombination_eq_linear_combination s x w hw1]
    let w' : Fin (m + 1) → ℝ := fun k ↦ if k ∈ s then w k else 0
    have hw'0 : ∀ k, 0 ≤ w' k := fun k ↦ by
      dsimp only [w']; split_ifs with hk; exacts [hw0 k hk, le_rfl]
    have hw'1 : ∑ k : Fin (m + 1), w' k = 1 := by simpa [w', Finset.sum_ite_mem] using hw1
    let u : EuclideanSpace ℝ (Fin m) := toLp 2 (fun i ↦ w' i.succ)
    refine ⟨u, TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ hw'0 i.succ, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_succ] at hw'1
      linarith [hw'0 0, show ∑ i : Fin m, u i = ∑ i : Fin m, w' i.succ from rfl]
    · rw [show ∑ i ∈ s, w i • x i = ∑ k : Fin (m + 1), w' k • x k by simp [w', Finset.sum_ite_mem],
        Fin.sum_univ_succ, simplexBarycenter_apply]
      rw [Fin.sum_univ_succ] at hw'1
      rw [show 1 - ∑ i : Fin m, u i = w' 0 by
        linarith [show ∑ i : Fin m, u i = ∑ i : Fin m, w' i.succ from rfl]]

/-- Equivariance of `simplexBarycenter` with `TauCeti.simplexMapAmbient` for vertex permutations. -/
theorem simplexBarycenter_simplexMapAmbient_perm {m : ℕ} (x : Fin (m + 1) → E)
    (σ : Equiv.Perm (Fin (m + 1))) (u : EuclideanSpace ℝ (Fin m)) :
    simplexBarycenter x (TauCeti.simplexMapAmbient σ u) = simplexBarycenter (x ∘ σ) u := by
  let w : Fin (m + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ i : Fin m, u i) (fun i ↦ u i)
  let v : Fin (m + 1) → ℝ :=
    Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ j : Fin m, TauCeti.simplexMapAmbient σ u j)
      (fun j ↦ TauCeti.simplexMapAmbient σ u j)
  have hbary (y : Fin (m + 1) → E) (z : EuclideanSpace ℝ (Fin m)) : simplexBarycenter y z =
      ∑ k : Fin (m + 1), (Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ j, z j) (fun j ↦ z j) k) • y k := by
    rw [Fin.sum_univ_succ]; rfl
  rw [hbary, hbary, ← Equiv.sum_comp σ (fun r ↦ v r • x r)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoord : v (σ k) = w k := by
    cases hσk : σ k using Fin.cases with
    | zero =>
      dsimp only [v]; rw [Fin.cons_zero]
      have hwsum : ∑ r : Fin (m + 1), w r = 1 := by rw [Fin.sum_univ_succ]; simp [w]
      have hjsum : ∑ j : Fin m, TauCeti.simplexMapAmbient σ u j =
          ∑ j : Fin m, w (σ.symm j.succ) :=
        Finset.sum_congr rfl fun j _ ↦
          TauCeti.simplexMapAmbient_apply_of_injective σ.injective u (σ.apply_symm_apply j.succ)
      have htot : w k + ∑ j : Fin m, w (σ.symm j.succ) = ∑ r : Fin (m + 1), w r := by
        rw [← σ.symm_apply_eq.mpr hσk.symm, ← Fin.sum_univ_succ fun r ↦ w (σ.symm r)]
        exact Equiv.sum_comp σ.symm w
      linarith
    | succ j =>
      dsimp only [v]; rw [Fin.cons_succ]
      exact TauCeti.simplexMapAmbient_apply_of_injective σ.injective u hσk
  rw [hcoord, Function.comp_apply]

end Barycenter

section SimplexAverage

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The simplex integral operator `ℐ_m(g; x) = ∫ u in fullSimplex m, g (simplexBarycenter x u)`. -/
noncomputable def simplexAverage {m : ℕ} (g : E → F) (x : Fin (m + 1) → E) : F :=
  ∫ u in TauCeti.fullSimplex m, g (simplexBarycenter x u)

/-- Unapplied definitional unfolding of `Lagrange.simplexAverage`. -/
theorem simplexAverage_def {m : ℕ} :
    simplexAverage (E := E) (F := F) (m := m) =
      fun g x ↦ ∫ u in TauCeti.fullSimplex m, g (simplexBarycenter x u) := rfl

/-- Pointwise integral formula for `Lagrange.simplexAverage`. -/
@[grind =]
theorem simplexAverage_apply {m : ℕ} (g : E → F) (x : Fin (m + 1) → E) :
    simplexAverage g x = ∫ u in TauCeti.fullSimplex m, g (simplexBarycenter x u) := rfl

/-- The `m`-th Hermite--Genocchi operator `simplexAverage (iteratedDeriv m f) x`. -/
noncomputable def hermiteGenocchi (m : ℕ) (f : ℝ → F) (x : Fin (m + 1) → ℝ) : F :=
  simplexAverage (iteratedDeriv m f) x

/-- Unapplied definitional unfolding of `Lagrange.hermiteGenocchi`. -/
theorem hermiteGenocchi_def (m : ℕ) :
    hermiteGenocchi (F := F) m = fun f x ↦ simplexAverage (iteratedDeriv m f) x := rfl

/-- Pointwise unfolding of `Lagrange.hermiteGenocchi` via `Lagrange.simplexAverage`. -/
@[grind =]
theorem hermiteGenocchi_apply (m : ℕ) (f : ℝ → F) (x : Fin (m + 1) → ℝ) :
    hermiteGenocchi m f x = simplexAverage (iteratedDeriv m f) x := rfl

omit [NormedSpace ℝ F] in
/-- Integrability of `u ↦ g (simplexBarycenter x u)` on `TauCeti.fullSimplex m`. -/
theorem integrableOn_comp_simplexBarycenter {m : ℕ} {g : E → F} {x : Fin (m + 1) → E}
    (hg : ContinuousOn g (convexHull ℝ (Set.range x))) :
    IntegrableOn (fun u ↦ g (simplexBarycenter x u)) (TauCeti.fullSimplex m) :=
  (hg.comp (continuous_simplexBarycenter x).continuousOn
    fun _ hu ↦ simplexBarycenter_mem_convexHull x hu).integrableOn_compact
    (TauCeti.isCompact_fullSimplex m)

/-- Value of `Lagrange.simplexAverage` on a constant map: `ℐ_m(c; x) = (m!)⁻¹ • c`. -/
@[simp]
theorem simplexAverage_const [CompleteSpace F] {m : ℕ} (c : F) (x : Fin (m + 1) → E) :
    simplexAverage (fun _ : E ↦ c) x = (m.factorial : ℝ)⁻¹ • c := by
  rw [simplexAverage_apply, setIntegral_const, TauCeti.volume_real_fullSimplex]

/-- Constant-node collapse: `ℐ_m(g; a, …, a) = (m!)⁻¹ • g a`. -/
@[simp]
theorem simplexAverage_const_nodes [CompleteSpace F] {m : ℕ} (g : E → F) (a : E) :
    simplexAverage g (fun _ : Fin (m + 1) ↦ a) = (m.factorial : ℝ)⁻¹ • g a := by
  simpa only [simplexAverage_apply, simplexBarycenter_const] using
    simplexAverage_const (g a) (fun _ : Fin (m + 1) ↦ a)

/-- Constant-node collapse: `hermiteGenocchi m f (fun _ ↦ a) = (m!)⁻¹ • iteratedDeriv m f a`. -/
@[simp]
theorem hermiteGenocchi_const_nodes [CompleteSpace F] (m : ℕ) (f : ℝ → F) (a : ℝ) :
    hermiteGenocchi m f (fun _ : Fin (m + 1) ↦ a) =
      (m.factorial : ℝ)⁻¹ • iteratedDeriv m f a := by
  rw [hermiteGenocchi_apply, simplexAverage_const_nodes]

/-- At order `m = 0`, `Lagrange.simplexAverage` evaluates `g` at `x 0`. -/
@[simp]
theorem simplexAverage_zero [CompleteSpace F] (g : E → F) (x : Fin 1 → E) :
    simplexAverage g x = g (x 0) := by
  rw [show x = fun _ : Fin 1 ↦ x 0 from funext fun i ↦ congrArg x (Subsingleton.elim i 0),
    simplexAverage_const_nodes]; simp

/-- At order `m = 0`, `Lagrange.hermiteGenocchi` evaluates `f` at `x 0`. -/
@[simp]
theorem hermiteGenocchi_zero [CompleteSpace F] (f : ℝ → F) (x : Fin 1 → ℝ) :
    hermiteGenocchi 0 f x = f (x 0) := by
  rw [hermiteGenocchi_apply, simplexAverage_zero, iteratedDeriv_zero]

/-- Scalar multiplication linearity of `Lagrange.simplexAverage`. -/
theorem simplexAverage_const_smul {m : ℕ} (c : ℝ) (g : E → F) (x : Fin (m + 1) → E) :
    simplexAverage (fun y ↦ c • g y) x = c • simplexAverage g x := integral_smul c _

/-- Addition linearity of `Lagrange.simplexAverage` on `convexHull ℝ (Set.range x)`. -/
theorem simplexAverage_add {m : ℕ} {g₁ g₂ : E → F} {x : Fin (m + 1) → E}
    (hg₁ : ContinuousOn g₁ (convexHull ℝ (Set.range x)))
    (hg₂ : ContinuousOn g₂ (convexHull ℝ (Set.range x))) :
    simplexAverage (fun y ↦ g₁ y + g₂ y) x = simplexAverage g₁ x + simplexAverage g₂ x :=
  integral_add (integrableOn_comp_simplexBarycenter hg₁) (integrableOn_comp_simplexBarycenter hg₂)

/-- Postcomposition of `Lagrange.simplexAverage` with `L : F →L[ℝ] G` between Banach spaces. -/
theorem _root_.ContinuousLinearMap.comp_simplexAverage [CompleteSpace F] [CompleteSpace G]
    (L : F →L[ℝ] G) {m : ℕ} {g : E → F} {x : Fin (m + 1) → E}
    (hg : ContinuousOn g (convexHull ℝ (Set.range x))) :
    L (simplexAverage g x) = simplexAverage (L ∘ g) x :=
  (L.integral_comp_comm (integrableOn_comp_simplexBarycenter hg)).symm

/-- Scalar multiplication linearity of `Lagrange.hermiteGenocchi`. -/
theorem hermiteGenocchi_const_smul (m : ℕ) (c : ℝ) (f : ℝ → F) (x : Fin (m + 1) → ℝ) :
    hermiteGenocchi m (fun t ↦ c • f t) x = c • hermiteGenocchi m f x := by
  rw [hermiteGenocchi_apply, hermiteGenocchi_apply, ← simplexAverage_const_smul]
  congr 1; ext t; exact iteratedDeriv_const_smul_field c f

private lemma continuousOn_iteratedDeriv_convexHull {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U)
    {f : ℝ → F} (hf : ContDiffOn ℝ m f U) {x : Fin (m + 1) → ℝ}
    (hsub : convexHull ℝ (Set.range x) ⊆ U) :
    ContinuousOn (iteratedDeriv m f) (convexHull ℝ (Set.range x)) :=
  ((ContDiffOn.continuousOn_iteratedDerivWithin (𝕜 := ℝ) hf le_rfl hU_open.uniqueDiffOn).congr
    fun _ ht ↦ (iteratedDerivWithin_of_isOpen hU_open ht).symm).mono hsub

/-- Addition linearity of `Lagrange.hermiteGenocchi` for $C^m$ maps on a convex open set `U`. -/
theorem hermiteGenocchi_add {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f₁ f₂ : ℝ → F} (hf₁ : ContDiffOn ℝ m f₁ U) (hf₂ : ContDiffOn ℝ m f₂ U)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, x i ∈ U) :
    hermiteGenocchi m (f₁ + f₂) x = hermiteGenocchi m f₁ x + hermiteGenocchi m f₂ x := by
  have hsub : convexHull ℝ (Set.range x) ⊆ U := convexHull_range_subset hU_conv hx
  rw [hermiteGenocchi_apply, hermiteGenocchi_apply, hermiteGenocchi_apply,
    ← simplexAverage_add (continuousOn_iteratedDeriv_convexHull hU_open hf₁ hsub)
      (continuousOn_iteratedDeriv_convexHull hU_open hf₂ hsub),
    simplexAverage_apply, simplexAverage_apply]
  refine setIntegral_congr_fun (TauCeti.isClosed_fullSimplex m).measurableSet fun u hu ↦ ?_
  have htU : simplexBarycenter x u ∈ U := hsub (simplexBarycenter_mem_convexHull x hu)
  exact iteratedDeriv_add (hf₁.contDiffAt (hU_open.mem_nhds htU))
    (hf₂.contDiffAt (hU_open.mem_nhds htU))

/-- Postcomposition of `Lagrange.hermiteGenocchi` with `L : F →L[ℝ] G` between Banach spaces. -/
theorem _root_.ContinuousLinearMap.comp_hermiteGenocchi [CompleteSpace F] [CompleteSpace G]
    (L : F →L[ℝ] G) {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → F} (hf : ContDiffOn ℝ m f U) {x : Fin (m + 1) → ℝ} (hx : ∀ i, x i ∈ U) :
    L (hermiteGenocchi m f x) = hermiteGenocchi m (L ∘ f) x := by
  have hsub : convexHull ℝ (Set.range x) ⊆ U := convexHull_range_subset hU_conv hx
  rw [hermiteGenocchi_apply,
    L.comp_simplexAverage (continuousOn_iteratedDeriv_convexHull hU_open hf hsub),
    hermiteGenocchi_apply, simplexAverage_apply, simplexAverage_apply]
  refine setIntegral_congr_fun (TauCeti.isClosed_fullSimplex m).measurableSet fun u hu ↦ ?_
  have htU : simplexBarycenter x u ∈ U := hsub (simplexBarycenter_mem_convexHull x hu)
  have hiter := L.iteratedFDeriv_comp_left (hf.contDiffAt (hU_open.mem_nhds htU)) le_rfl
  change L ((iteratedFDeriv ℝ m f (simplexBarycenter x u)) fun _ ↦ 1) =
    (iteratedFDeriv ℝ m (L ∘ f) (simplexBarycenter x u)) fun _ ↦ 1
  rw [hiter]; rfl

/-- Full $\mathfrak{S}_{m+1}$ vertex permutation symmetry of `Lagrange.simplexAverage`. -/
theorem simplexAverage_comp_perm {m : ℕ} (g : E → F) (x : Fin (m + 1) → E)
    (σ : Equiv.Perm (Fin (m + 1))) :
    simplexAverage g (x ∘ σ) = simplexAverage g x := by
  rw [simplexAverage_apply, simplexAverage_apply]
  simp_rw [← simplexBarycenter_simplexMapAmbient_perm x σ]
  exact (TauCeti.simplexMapAmbient σ).setIntegral_comp_of_image_eq volume
    (TauCeti.isCompact_fullSimplex m).measure_lt_top.ne
    (TauCeti.image_simplexMapAmbient_perm σ) (fun u ↦ g (simplexBarycenter x u))

/-- Full $\mathfrak{S}_{m+1}$ vertex permutation symmetry of `Lagrange.hermiteGenocchi`. -/
theorem hermiteGenocchi_comp_perm (m : ℕ) (f : ℝ → F) (x : Fin (m + 1) → ℝ)
    (σ : Equiv.Perm (Fin (m + 1))) :
    hermiteGenocchi m f (x ∘ σ) = hermiteGenocchi m f x :=
  simplexAverage_comp_perm (iteratedDeriv m f) x σ

/-- Sharp Bochner norm bound: `‖g y‖ ≤ M` on `convexHull ℝ (Set.range x)` implies
`‖simplexAverage g x‖ ≤ M / m!`. -/
theorem norm_simplexAverage_le {m : ℕ} {g : E → F} {x : Fin (m + 1) → E} {M : ℝ}
    (hM : ∀ y ∈ convexHull ℝ (Set.range x), ‖g y‖ ≤ M) :
    ‖simplexAverage g x‖ ≤ M / (m.factorial : ℝ) := by
  rw [simplexAverage_apply, div_eq_mul_inv, ← TauCeti.volume_real_fullSimplex m]
  exact norm_setIntegral_le_of_norm_le_const (TauCeti.isCompact_fullSimplex m).measure_lt_top
    fun u hu ↦ hM _ (simplexBarycenter_mem_convexHull x hu)

/-- Sharp Bochner norm bound: `‖iteratedDeriv m f t‖ ≤ M` on `convexHull ℝ (Set.range x)` implies
`‖hermiteGenocchi m f x‖ ≤ M / m!`. -/
theorem norm_hermiteGenocchi_le {m : ℕ} {f : ℝ → F} {x : Fin (m + 1) → ℝ} {M : ℝ}
    (hM : ∀ t ∈ convexHull ℝ (Set.range x), ‖iteratedDeriv m f t‖ ≤ M) :
    ‖hermiteGenocchi m f x‖ ≤ M / (m.factorial : ℝ) := norm_simplexAverage_le hM

end SimplexAverage

end Lagrange
