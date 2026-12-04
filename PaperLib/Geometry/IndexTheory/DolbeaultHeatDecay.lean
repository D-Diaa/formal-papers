/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultHeat
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Off-Support Derivative Decay for the Cutoff Euclidean Heat Kernel

Establishes uniform coordinate-derivative bounds for the Euclidean Gaussian
`z ↦ exp(-‖z - y‖² / (2s))` and the resulting superpolynomial off-support bound for iterated
applications of the flat Dolbeault resolvent operator `(flatResolventOp n ε)^[k]` to a cutoff heat
kernel `z ↦ ζ(z) * dHeatKern n (ε * t) (z - y)` whenever `dist z y ≥ r` on `tsupport ζ`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Laplacian LineDeriv
  RealInnerProductSpace SchwartzMap

namespace TauCeti

section HeatDecay

private theorem list_sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_sum_map_attach {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = (l.attach.map fun p ↦ f p.1).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.attach_cons, List.map_map, Function.comp_def, ih]

/-- A single polynomial-times-Gaussian term `c * s⁻ᵃ * (∏_{i ∈ idx} (z - y)_i) * exp(-‖z-y‖²/(2s))`.
Used to establish clean closed-form derivative bounds for the heat kernel. -/
private def gaussTerm {n : ℕ} (s : ℝ) (y : CoordinateSpace (2 * n))
    (p : ℝ × ℕ × List (Fin (2 * n))) (z : CoordinateSpace (2 * n)) : ℝ :=
  p.1 * s⁻¹ ^ p.2.1 * (p.2.2.map fun i ↦ (z - y) i).prod *
    Real.exp (-‖z - y‖ ^ 2 / (2 * s))

private theorem contDiff_gaussTerm {n : ℕ} {s : ℝ} (hs : 0 < s) (y : CoordinateSpace (2 * n))
    (p : ℝ × ℕ × List (Fin (2 * n))) :
    ContDiff ℝ ∞ (gaussTerm s y p) := by
  have hprod : ContDiff ℝ ∞ (fun z : CoordinateSpace (2 * n) ↦
      (p.2.2.map fun i ↦ (z - y) i).prod) := by
    induction p.2.2 with
    | nil => simpa using contDiff_const
    | cons i is ih =>
      simp only [List.map_cons, List.prod_cons]
      have hcoord : ContDiff ℝ ∞ (fun z : CoordinateSpace (2 * n) ↦ (z - y) i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_id.sub contDiff_const)
      exact hcoord.mul ih
  have hexp : ContDiff ℝ ∞ (fun z : CoordinateSpace (2 * n) ↦
      Real.exp (-‖z - y‖ ^ 2 / (2 * s))) := by
    have _ := hs
    exact Real.contDiff_exp.comp
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.div_const (2 * s))
  unfold gaussTerm
  exact (contDiff_const.mul hprod).mul hexp

/-- Single coordinate derivative of a product of coordinate functionals `(z - y)_i`. -/
private theorem exists_deriv_coordProd {n : ℕ} (j : Fin (2 * n)) (idx : List (Fin (2 * n))) :
    ∃ ts : List (List (Fin (2 * n))),
      (∀ t ∈ ts, t.length ≤ idx.length) ∧
      ∀ (y z : CoordinateSpace (2 * n)),
        fderiv ℝ (fun w : CoordinateSpace (2 * n) ↦ (idx.map fun i ↦ (w - y) i).prod) z
            (EuclideanSpace.single j 1) =
          (ts.map fun t ↦ (t.map fun i ↦ (z - y) i).prod).sum := by
  induction idx with
  | nil =>
    refine ⟨[], by simp, fun y z ↦ ?_⟩
    simp
  | cons i is ih =>
    obtain ⟨ts, hts_len, hts_eq⟩ := ih
    let ts' : List (List (Fin (2 * n))) :=
      (if i = j then [is] else []) ++ ts.map (fun t ↦ i :: t)
    refine ⟨ts', ?_, fun y z ↦ ?_⟩
    · intro t ht
      rw [List.mem_append] at ht
      rcases ht with ht | ht
      · split_ifs at ht with hij
        · simp only [List.mem_singleton] at ht
          subst ht
          simp
        · simp at ht
      · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
        simp only [List.length_cons]
        exact Nat.succ_le_succ (hts_len t₀ ht₀)
    · have hf1 : DifferentiableAt ℝ (fun w : CoordinateSpace (2 * n) ↦ (w - y) i) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z
          (differentiableAt_id.sub (differentiableAt_const y))
      have hf2 : DifferentiableAt ℝ (fun w : CoordinateSpace (2 * n) ↦
          (is.map fun k ↦ (w - y) k).prod) z := by
        clear hts_len hts_eq ts' ts
        induction is with
        | nil => simp
        | cons k ks ihk =>
          simp only [List.map_cons, List.prod_cons]
          exact ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp z
            (differentiableAt_id.sub (differentiableAt_const y))).mul ihk
      have hprod : (fun w : CoordinateSpace (2 * n) ↦
            ((i :: is).map fun k ↦ (w - y) k).prod) =
          (fun w ↦ (w - y) i) * (fun w ↦ (is.map fun k ↦ (w - y) k).prod) := by
        funext w; simp
      rw [hprod, fderiv_mul hf1 hf2]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hcoord : fderiv ℝ (fun w : CoordinateSpace (2 * n) ↦ (w - y) i) z
          (EuclideanSpace.single j 1) = if i = j then 1 else 0 := by
        have hd : HasFDerivAt (fun w : CoordinateSpace (2 * n) ↦ (w - y) i)
            (EuclideanSpace.proj (𝕜 := ℝ) i : CoordinateSpace (2 * n) →L[ℝ] ℝ) z := by
          have hsub : HasFDerivAt (fun w : CoordinateSpace (2 * n) ↦ w - y)
              (ContinuousLinearMap.id ℝ (CoordinateSpace (2 * n))) z := by
            have h := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const y z)
            rw [sub_zero] at h
            exact h
          exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hsub
        rw [hd.fderiv]
        change (EuclideanSpace.single j (1 : ℝ)) i = _
        simp [EuclideanSpace.single, eq_comm]
      rw [hcoord, hts_eq y z]
      simp only [ts', List.map_append, List.sum_append, List.map_map]
      have hterm2 : (z - y) i * (ts.map fun t ↦ (t.map fun k ↦ (z - y) k).prod).sum =
          (ts.map (Function.comp (fun t ↦ (t.map fun k ↦ (z - y) k).prod)
            (fun t ↦ i :: t))).sum := by
        rw [← List.sum_map_mul_left]
        rfl
      rw [add_comm, hterm2]
      congr 1
      split_ifs <;> simp

/-- Closure of `gaussTerm` under a single coordinate derivative `∂_j`. -/
private theorem exists_deriv_gaussTerm {n : ℕ} (j : Fin (2 * n))
    (p : ℝ × ℕ × List (Fin (2 * n))) :
    ∃ ts : List (ℝ × ℕ × List (Fin (2 * n))),
      (∀ q ∈ ts, q.2.1 ≤ p.2.1 + 1 ∧ q.2.2.length ≤ p.2.2.length + 1) ∧
      ∀ {s : ℝ} (_hs : 0 < s) (y z : CoordinateSpace (2 * n)),
        coordinateDeriv [j] (gaussTerm s y p) z =
          (ts.map fun q ↦ gaussTerm s y q z).sum := by
  obtain ⟨pts, hpts_len, hpts_eq⟩ := exists_deriv_coordProd j p.2.2
  let ts : List (ℝ × ℕ × List (Fin (2 * n))) :=
    (-p.1, p.2.1 + 1, j :: p.2.2) :: pts.map (fun t ↦ (p.1, p.2.1, t))
  refine ⟨ts, ?_, fun {s} hs y z ↦ ?_⟩
  · intro q hq
    simp only [ts, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨t, ht, rfl⟩
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨Nat.le_succ _, (hpts_len t ht).trans (Nat.le_succ _)⟩
  · rw [coordinateDeriv_cons, coordinateDeriv_nil]
    have hprod_d : DifferentiableAt ℝ (fun w : CoordinateSpace (2 * n) ↦
        p.1 * s⁻¹ ^ p.2.1 * (p.2.2.map fun i ↦ (w - y) i).prod) z := by
      have hc : ContDiff ℝ ∞ (fun w : CoordinateSpace (2 * n) ↦
          (p.2.2.map fun i ↦ (w - y) i).prod) := by
        induction p.2.2 with
        | nil => simpa using contDiff_const
        | cons i is ih =>
          simp only [List.map_cons, List.prod_cons]
          exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
            (contDiff_id.sub contDiff_const)).mul ih
      exact (contDiff_const.mul hc).differentiable (by simp) z
    have hexp_d : HasFDerivAt (fun w : CoordinateSpace (2 * n) ↦
        Real.exp (-‖w - y‖ ^ 2 / (2 * s)))
        ((Real.exp (-‖z - y‖ ^ 2 / (2 * s)) * (-s⁻¹)) •
          (innerSL ℝ (z - y))) z := by
      have hsub : HasFDerivAt (fun w : CoordinateSpace (2 * n) ↦ w - y)
          (ContinuousLinearMap.id ℝ (CoordinateSpace (2 * n))) z := by
        have h := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const y z)
        rw [sub_zero] at h
        exact h
      have h1 : HasFDerivAt (fun w : CoordinateSpace (2 * n) ↦ ‖w - y‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ (z - y)) z := by
        convert hsub.norm_sq using 1
        ext v
        simp [two_smul]
      have h2 : HasFDerivAt (fun w : CoordinateSpace (2 * n) ↦ -‖w - y‖ ^ 2 / (2 * s))
          ((-(2 * s)⁻¹ * 2) • innerSL ℝ (z - y)) z := by
        have hneg : HasFDerivAt (fun w : CoordinateSpace (2 * n) ↦ (2 * s)⁻¹ * (-‖w - y‖ ^ 2))
            ((2 * s)⁻¹ • -((2 : ℝ) • innerSL ℝ (z - y))) z :=
          h1.neg.const_mul (2 * s)⁻¹
        have hfun : (fun w : CoordinateSpace (2 * n) ↦ -‖w - y‖ ^ 2 / (2 * s)) =
            (fun w ↦ (2 * s)⁻¹ * (-‖w - y‖ ^ 2)) := by
          funext w; rw [div_eq_inv_mul]
        rw [hfun]
        convert hneg using 1
        ext v
        simp only [smul_apply, neg_apply, smul_eq_mul]
        ring
      have h3 := h2.exp
      convert h3 using 1
      ext v
      simp only [smul_apply, smul_eq_mul]
      field_simp
    have hmul := fderiv_mul hprod_d hexp_d.differentiableAt
    have hfun_eq : gaussTerm s y p =
        (fun w ↦ p.1 * s⁻¹ ^ p.2.1 * (p.2.2.map fun i ↦ (w - y) i).prod) *
        (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * s))) := rfl
    rw [hfun_eq, hmul, hexp_d.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hinner : (innerSL ℝ (z - y)) (EuclideanSpace.single j 1) = (z - y) j := by
      change ⟪z - y, EuclideanSpace.single j 1⟫_ℝ = (z - y) j
      rw [real_inner_comm, EuclideanSpace.inner_single_left]
      simp
    rw [hinner]
    have hprod_fd : fderiv ℝ (fun w : CoordinateSpace (2 * n) ↦
          p.1 * s⁻¹ ^ p.2.1 * (p.2.2.map fun i ↦ (w - y) i).prod) z (EuclideanSpace.single j 1) =
        p.1 * s⁻¹ ^ p.2.1 * (pts.map fun t ↦ (t.map fun i ↦ (z - y) i).prod).sum := by
      rw [fderiv_const_mul]
      · simp only [smul_apply, smul_eq_mul, hpts_eq y z]
      · have hc : ContDiff ℝ ∞ (fun w : CoordinateSpace (2 * n) ↦
            (p.2.2.map fun i ↦ (w - y) i).prod) := by
          induction p.2.2 with
          | nil => simpa using contDiff_const
          | cons i is ih =>
            simp only [List.map_cons, List.prod_cons]
            exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
              (contDiff_id.sub contDiff_const)).mul ih
        exact hc.differentiable (by simp) z
    rw [hprod_fd]
    simp only [ts, List.map_cons, List.sum_cons, List.map_map, gaussTerm, List.prod_cons]
    congr 1
    · rw [pow_succ]; ring
    · rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ ↦ ?_
      simp only [Function.comp_def]
      ring

/-- Iterated coordinate derivative of the Euclidean Gaussian `z ↦ exp(-‖z - y‖² / (2s))` expressed
as a finite linear combination of `gaussTerm`s independent of `s, y, z`. -/
private theorem exists_coordinateDeriv_gaussian_eq_sum {n : ℕ} (L : List (Fin (2 * n))) :
    ∃ ts : List (ℝ × ℕ × List (Fin (2 * n))),
      (∀ q ∈ ts, q.2.1 ≤ L.length ∧ q.2.2.length ≤ L.length) ∧
      ∀ {s : ℝ} (_hs : 0 < s) (y z : CoordinateSpace (2 * n)),
        coordinateDeriv L (fun w : CoordinateSpace (2 * n) ↦
            Real.exp (-‖w - y‖ ^ 2 / (2 * s))) z =
          (ts.map fun q ↦ gaussTerm s y q z).sum := by
  induction L with
  | nil =>
    refine ⟨[(1, 0, [])], by simp, fun {_s} _ y z ↦ ?_⟩
    simp [coordinateDeriv_nil, gaussTerm]
  | cons j js ih =>
    obtain ⟨ts, hts_deg, hts_eq⟩ := ih
    choose fts hfts_deg hfts_eq using fun p ↦ exists_deriv_gaussTerm j p
    refine ⟨ts.flatMap fts, ?_, fun {s} hs y z ↦ ?_⟩
    · intro q hq
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
      have h1 := hfts_deg p q hqp
      have h2 := hts_deg p hp
      simp only [List.length_cons]
      exact ⟨by omega, by omega⟩
    · have hfun : coordinateDeriv js (fun w : CoordinateSpace (2 * n) ↦
          Real.exp (-‖w - y‖ ^ 2 / (2 * s))) =
          fun w ↦ (ts.map fun p ↦ gaussTerm s y p w).sum :=
        funext fun w ↦ hts_eq hs y w
      rw [← List.singleton_append, coordinateDeriv_append, hfun]
      have hcd : ∀ p ∈ ts, ContDiff ℝ ([j] : List (Fin (2 * n))).length (gaussTerm s y p) :=
        fun p _ ↦ (contDiff_gaussTerm hs y p).of_le (by simp)
      rw [coordinateDeriv_list_sum [j] hcd]
      have hmap : (ts.map fun p ↦ coordinateDeriv [j] (gaussTerm s y p) z) =
          ts.map fun p ↦ (fts p |>.map fun q ↦ gaussTerm s y q z).sum :=
        List.map_congr_left fun p _ ↦ hfts_eq p hs y z
      rw [hmap, list_sum_map_flatMap]

/-- Uniform derivative bound for the Gaussian `z ↦ exp(-‖z - y‖² / (2s))`. -/
theorem exists_norm_coordinateDeriv_gaussian_le {n : ℕ} (L : List (Fin (2 * n))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} (_hs : 0 < s) (y z : CoordinateSpace (2 * n)),
      ‖coordinateDeriv L (fun w : CoordinateSpace (2 * n) ↦
          Real.exp (-‖w - y‖ ^ 2 / (2 * s))) z‖ ≤
        C * (1 + s⁻¹) ^ L.length * (1 + ‖z - y‖) ^ L.length *
          Real.exp (-‖z - y‖ ^ 2 / (2 * s)) := by
  obtain ⟨ts, hts_deg, hts_eq⟩ := exists_coordinateDeriv_gaussian_eq_sum L
  refine ⟨(ts.map fun q ↦ |q.1|).sum,
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _,
    fun {s} hs y z ↦ ?_⟩
  rw [hts_eq hs y z]
  have h1 : ‖(ts.map fun q ↦ gaussTerm s y q z).sum‖ ≤
      (ts.map fun q ↦ ‖gaussTerm s y q z‖).sum := by
    clear hts_deg hts_eq
    induction ts with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
  refine h1.trans ?_
  have hterm : ∀ q ∈ ts, ‖gaussTerm s y q z‖ ≤
      |q.1| * ((1 + s⁻¹) ^ L.length * (1 + ‖z - y‖) ^ L.length *
        Real.exp (-‖z - y‖ ^ 2 / (2 * s))) := by
    intro q hq
    have hdeg := hts_deg q hq
    have hprod_le : |(q.2.2.map fun i ↦ (z - y) i).prod| ≤ (1 + ‖z - y‖) ^ q.2.2.length := by
      induction q.2.2 with
      | nil => simp
      | cons i is ih =>
        simp only [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
        have hi : |(z - y) i| ≤ 1 + ‖z - y‖ := by
          have h1 := PiLp.norm_apply_le (z - y) i
          rw [Real.norm_eq_abs] at h1
          linarith
        exact mul_le_mul hi ih (abs_nonneg _) (by positivity)
    have hpow1 : s⁻¹ ^ q.2.1 ≤ (1 + s⁻¹) ^ L.length := by
      calc s⁻¹ ^ q.2.1 ≤ (1 + s⁻¹) ^ q.2.1 :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (1 + s⁻¹) ^ L.length := pow_le_pow_right₀ (by linarith [inv_pos.mpr hs]) hdeg.1
    have hpow2 : (1 + ‖z - y‖) ^ q.2.2.length ≤ (1 + ‖z - y‖) ^ L.length :=
      pow_le_pow_right₀ (by linarith [norm_nonneg (z - y)]) hdeg.2
    unfold gaussTerm
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) _),
      abs_of_nonneg (Real.exp_pos _).le]
    calc |q.1| * s⁻¹ ^ q.2.1 * |(q.2.2.map fun i ↦ (z - y) i).prod| *
            Real.exp (-‖z - y‖ ^ 2 / (2 * s))
        ≤ |q.1| * (1 + s⁻¹) ^ L.length * (1 + ‖z - y‖) ^ L.length *
            Real.exp (-‖z - y‖ ^ 2 / (2 * s)) := by
          have h2 : |(q.2.2.map fun i ↦ (z - y) i).prod| ≤ (1 + ‖z - y‖) ^ L.length :=
            hprod_le.trans hpow2
          gcongr
      _ = |q.1| * ((1 + s⁻¹) ^ L.length * (1 + ‖z - y‖) ^ L.length *
            Real.exp (-‖z - y‖ ^ 2 / (2 * s))) := by ring
  have hsum_le : (ts.map fun q ↦ ‖gaussTerm s y q z‖).sum ≤
      (ts.map fun q ↦ |q.1| * ((1 + s⁻¹) ^ L.length * (1 + ‖z - y‖) ^ L.length *
        Real.exp (-‖z - y‖ ^ 2 / (2 * s)))).sum := by
    clear h1 hts_eq
    induction ts with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hterm a List.mem_cons_self)
        (ih (fun q hq ↦ hts_deg q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ hterm q (List.mem_cons_of_mem _ hq)))
  refine hsum_le.trans ?_
  have hfactor : (ts.map fun q ↦ |q.1| * ((1 + s⁻¹) ^ L.length * (1 + ‖z - y‖) ^ L.length *
        Real.exp (-‖z - y‖ ^ 2 / (2 * s)))).sum =
      (ts.map fun q ↦ |q.1|).sum *
        ((1 + s⁻¹) ^ L.length * (1 + ‖z - y‖) ^ L.length *
          Real.exp (-‖z - y‖ ^ 2 / (2 * s))) := by
    rw [← List.sum_map_mul_right]
  rw [hfactor]
  have hring : (ts.map fun q ↦ |q.1|).sum *
      ((1 + s⁻¹) ^ L.length * (1 + ‖z - y‖) ^ L.length *
        Real.exp (-‖z - y‖ ^ 2 / (2 * s))) =
      (ts.map fun q ↦ |q.1|).sum * (1 + s⁻¹) ^ L.length *
        (1 + ‖z - y‖) ^ L.length * Real.exp (-‖z - y‖ ^ 2 / (2 * s)) := by ring
  exact hring.le

/-- Universal pointwise bound on `(flatResolventOp n ε)^[k] φ z` in terms of a fixed list of
coordinate derivatives of `φ` of length at most `2 * k`, valid uniformly for all `0 < ε ≤ 1`. -/
private theorem norm_flatResolventOp_iterate_le_sum {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (k : ℕ) :
    ∃ (ws : List (List (Fin (2 * n)))),
      (∀ L ∈ ws, L.length ≤ 2 * k) ∧
      ∀ {ε : ℝ} (_hε : 0 < ε) (_hε1 : ε ≤ 1)
        (φ : 𝓢(CoordinateSpace (2 * n), F)) (z : CoordinateSpace (2 * n)),
        ‖((flatResolventOp n ε)^[k] φ) z‖ ≤
          (ws.map fun L ↦ ‖coordinateDeriv L (φ : _ → F) z‖).sum := by
  induction k with
  | zero =>
    refine ⟨[[]], by simp, fun {_ε} _ _ φ z ↦ ?_⟩
    simp [coordinateDeriv_nil]
  | succ k ih =>
    obtain ⟨ws, hws_len, hws_le⟩ := ih
    let step (L : List (Fin (2 * n))) : List (List (Fin (2 * n))) :=
      L :: (List.finRange (2 * n)).map (fun j ↦ L ++ [j, j])
    refine ⟨ws.flatMap step, ?_, fun {ε} hε hε1 φ z ↦ ?_⟩
    · intro L hL
      obtain ⟨L₀, hL₀, hstep⟩ := List.mem_flatMap.mp hL
      have h0 := hws_len L₀ hL₀
      simp only [step, List.mem_cons, List.mem_map] at hstep
      rcases hstep with rfl | ⟨j, _, rfl⟩
      · omega
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    · rw [Function.iterate_succ_apply]
      refine (hws_le hε hε1 (flatResolventOp n ε φ) z).trans ?_
      rw [list_sum_map_flatMap]
      have hterm : ∀ L ∈ ws,
          ‖coordinateDeriv L (flatResolventOp n ε φ : _ → F) z‖ ≤
            ((step L).map fun L' ↦ ‖coordinateDeriv L' (φ : _ → F) z‖).sum := by
        intro L _
        have hfun : (flatResolventOp n ε φ : CoordinateSpace (2 * n) → F) =
            (φ : CoordinateSpace (2 * n) → F) +
              -(((ε / 2 : ℝ) : ℂ) •
                ∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → F)) := by
          funext w
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, ← sub_eq_add_neg]
          exact flatResolventOp_apply_eq_coordinateDeriv n ε φ w
        rw [hfun]
        have hφ_cd : ContDiff ℝ L.length (φ : CoordinateSpace (2 * n) → F) :=
          (φ.smooth ⊤).of_le (by simp)
        have hsum_cd2 : ∀ j ∈ (Finset.univ : Finset (Fin (2 * n))),
            ContDiff ℝ L.length (coordinateDeriv [j, j] (φ : _ → F)) := fun j _ ↦
          ((φ.smooth ⊤).coordinateDeriv [j, j]).of_le (by simp)
        have hsum_cd : ContDiff ℝ L.length
            (-(((ε / 2 : ℝ) : ℂ) • ∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → F))) := by
          have h1 : ContDiff ℝ L.length
              (fun w ↦ ∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → F) w) :=
            ContDiff.sum hsum_cd2
          have h2 : (∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → F)) =
              fun w ↦ ∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → F) w := by
            funext w; exact Finset.sum_apply w _ _
          rw [h2]
          exact (ContDiff.const_smul _ h1).neg
        rw [coordinateDeriv_add L hφ_cd hsum_cd, Pi.add_apply]
        refine (norm_add_le _ _).trans ?_
        simp only [step, List.map_cons, List.sum_cons, List.map_map]
        refine add_le_add le_rfl ?_
        rw [coordinateDeriv_neg, Pi.neg_apply, norm_neg, coordinateDeriv_const_smul, Pi.smul_apply,
          norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hhalf : ε / 2 ≤ 1 := by linarith
        rw [coordinateDeriv_sum L hsum_cd2, Finset.sum_apply]
        calc (ε / 2) *
                ‖∑ j : Fin (2 * n), coordinateDeriv L (coordinateDeriv [j, j] (φ : _ → F)) z‖
            ≤ 1 * ∑ j : Fin (2 * n),
                ‖coordinateDeriv L (coordinateDeriv [j, j] (φ : _ → F)) z‖ := by
              exact mul_le_mul hhalf (norm_sum_le _ _) (norm_nonneg _) zero_le_one
          _ = ∑ j : Fin (2 * n), ‖coordinateDeriv (L ++ [j, j]) (φ : _ → F) z‖ := by
              rw [one_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [coordinateDeriv_append]
          _ = ((List.finRange (2 * n)).map
                (Function.comp (fun L' ↦ ‖coordinateDeriv L' (φ : _ → F) z‖)
                  (fun j ↦ L ++ [j, j]))).sum := by
              rw [← Fin.sum_univ_def]
              rfl
      clear hws_le hws_len
      induction ws with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hterm a List.mem_cons_self)
          (ih fun L hL ↦ hterm L (List.mem_cons_of_mem _ hL))

/-- **Superpolynomial off-support derivative bound** for `(flatResolventOp n ε)^[k]` applied to
`z ↦ ζ(z) * dHeatKern n (ε * t) (z - y)` whenever `dist z y ≥ r` on `tsupport ζ`. -/
theorem exists_norm_flatResolventOp_iterate_cutoff_heatKernel_le {n : ℕ}
    (y₀ : CoordinateSpace (2 * n)) {r : ℝ} (hr : 0 < r)
    (ζ : CoordinateSpace (2 * n) → ℝ) (hζ_cd : ContDiff ℝ ∞ ζ)
    (hζ_supp : HasCompactSupport ζ) (hζ_far : ∀ z ∈ tsupport ζ, 3 * r ≤ ‖z - y₀‖)
    (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {t : ℝ}, 0 < t →
        ∀ {y : CoordinateSpace (2 * n)}, y ∈ Metric.ball y₀ (2 * r) →
        ∀ (z : CoordinateSpace (2 * n))
          (f : 𝓢(CoordinateSpace (2 * n), ℂ)),
          (∀ w, f w = ((ζ w * dHeatKern n (ε * t) (w - y) : ℝ) : ℂ)) →
          ‖((flatResolventOp n ε)^[k] f) z‖ * (t ^ n * Real.exp (-t)) ≤
            C * Real.exp (-t / 2) * ε ^ N := by
  -- Bound each coordinate derivative of `ζ` on the compact set `tsupport ζ`.
  have hζ_bdd (L : List (Fin (2 * n))) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z : CoordinateSpace (2 * n), ‖coordinateDeriv L ζ z‖ ≤ M := by
    have hsupp_L : HasCompactSupport (coordinateDeriv L ζ) :=
      HasCompactSupport.of_support_subset_isCompact hζ_supp fun z hz ↦ by
        by_contra hnot
        exact hz (by
          rw [((notMem_tsupport_iff_eventuallyEq.mp hnot).coordinateDeriv L).eq_of_nhds,
            coordinateDeriv_zero]
          rfl)
    obtain ⟨M, hM⟩ := hsupp_L.exists_bound_of_continuous (hζ_cd.coordinateDeriv L).continuous
    exact ⟨max M 0, le_max_right _ _, fun z ↦ (hM z).trans (le_max_left _ _)⟩
  -- Bound `‖z - y‖` on `tsupport ζ` for `y ∈ ball y₀ (2 * r)`.
  obtain ⟨R₀, hR₀⟩ := hζ_supp.isBounded.subset_closedBall y₀
  let R : ℝ := max R₀ 0 + 2 * r
  have hR_nn : 0 ≤ R := by positivity
  -- Single-word bound for `L` of length `≤ 2 * k`.
  have hword (L : List (Fin (2 * n))) (_hL : L.length ≤ 2 * k) :
      ∃ C_L : ℝ, 0 ≤ C_L ∧
        ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) {t : ℝ} (ht : 0 < t)
          {y : CoordinateSpace (2 * n)} (_hy : y ∈ Metric.ball y₀ (2 * r))
          (z : CoordinateSpace (2 * n)),
          ‖coordinateDeriv L (fun w ↦ ((ζ w * dHeatKern n (ε * t) (w - y) : ℝ) : ℂ)) z‖ *
              (t ^ n * Real.exp (-t)) ≤
            C_L * Real.exp (-t / 2) * ε ^ N := by
    have hterm_pair : ∀ p ∈ L.sublists'.revzip,
        ∃ Cp : ℝ, 0 ≤ Cp ∧
          ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) {t : ℝ} (ht : 0 < t)
            {y : CoordinateSpace (2 * n)} (_hy : y ∈ Metric.ball y₀ (2 * r))
            (z : CoordinateSpace (2 * n)),
            ‖coordinateDeriv p.1 ζ z *
                coordinateDeriv p.2 (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) z‖ *
                ((2 * Real.pi * (ε * t))⁻¹ ^ n * (t ^ n * Real.exp (-t))) ≤
              Cp * Real.exp (-t / 2) * ε ^ N := by
      intro p hp
      obtain ⟨M₁, hM₁_nn, hM₁⟩ := hζ_bdd p.1
      obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_norm_coordinateDeriv_gaussian_le p.2
      let m := p.2.length
      let K_t : ℝ := 1 + (4 / r ^ 2) ^ m * (m.factorial : ℝ)
      let K_ε : ℝ := (2 / r ^ 2) ^ (n + N) * ((2 * (n + N)).factorial : ℝ)
      let Cp : ℝ := M₁ * C₂ * 2 ^ m * (1 + R) ^ m * (2 * Real.pi)⁻¹ ^ n * K_t * K_ε
      refine ⟨Cp, by positivity, fun {ε} hε _hε1 {t} ht {y} hy z ↦ ?_⟩
      by_cases hz : z ∈ tsupport ζ
      · have hzy_ge : r ≤ ‖z - y‖ := by
          have h1 : 3 * r ≤ ‖z - y₀‖ := hζ_far z hz
          have h2 : ‖y - y₀‖ < 2 * r := by
            simpa [Metric.mem_ball, dist_eq_norm] using hy
          have htri : ‖z - y₀‖ ≤ ‖z - y‖ + ‖y - y₀‖ := by
            have : z - y₀ = (z - y) + (y - y₀) := by abel
            rw [this]; exact norm_add_le _ _
          linarith
        have hzy_le : ‖z - y‖ ≤ R := by
          have h1 : ‖z - y₀‖ ≤ R₀ := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hR₀ hz
          have h2 : ‖y - y₀‖ < 2 * r := by
            simpa [Metric.mem_ball, dist_eq_norm] using hy
          have htri : ‖z - y‖ ≤ ‖z - y₀‖ + ‖y - y₀‖ := by
            have : z - y = (z - y₀) - (y - y₀) := by abel
            rw [this]; exact norm_sub_le _ _
          have hmax : R₀ ≤ max R₀ 0 := le_max_left _ _
          dsimp only [R]; linarith
        have h1s : (1 + (ε * t)⁻¹) ^ m ≤ 2 ^ m * (1 + (ε * t)⁻¹ ^ m) := by
          have hmax : 1 + (ε * t)⁻¹ ≤ 2 * max 1 (ε * t)⁻¹ := by
            linarith [le_max_left (1 : ℝ) (ε * t)⁻¹, le_max_right (1 : ℝ) (ε * t)⁻¹]
          calc (1 + (ε * t)⁻¹) ^ m ≤ (2 * max 1 (ε * t)⁻¹) ^ m :=
                pow_le_pow_left₀ (by positivity) hmax m
            _ = 2 ^ m * (max 1 (ε * t)⁻¹) ^ m := mul_pow _ _ _
            _ ≤ 2 ^ m * (1 + (ε * t)⁻¹ ^ m) := by
                gcongr
                rcases le_total 1 (ε * t)⁻¹ with hle | hle
                · rw [max_eq_right hle]; linarith
                · rw [max_eq_left hle, one_pow]
                  have hnn : 0 ≤ (ε * t)⁻¹ ^ m := pow_nonneg (inv_nonneg.mpr (mul_pos hε ht).le) m
                  linarith
        have hexp_le : Real.exp (-‖z - y‖ ^ 2 / (2 * (ε * t))) ≤
            Real.exp (-r ^ 2 / (4 * ε * t)) * Real.exp (-r ^ 2 / (4 * ε * t)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsq : r ^ 2 ≤ ‖z - y‖ ^ 2 := by nlinarith
          have hdenom : 0 < 2 * (ε * t) := by positivity
          have heq : -r ^ 2 / (4 * ε * t) + -r ^ 2 / (4 * ε * t) = -r ^ 2 / (2 * (ε * t)) := by
            field_simp; ring
          rw [heq]
          exact div_le_div_of_nonneg_right (by linarith) hdenom.le
        have hKt_bound : (1 + (ε * t)⁻¹ ^ m) * Real.exp (-r ^ 2 / (4 * ε * t)) ≤ K_t := by
          have hu_nn : 0 ≤ r ^ 2 / (4 * ε * t) := by positivity
          have hfac := pow_mul_exp_neg_le_factorial m hu_nn
          have hpart1 : 1 * Real.exp (-r ^ 2 / (4 * ε * t)) ≤ 1 := by
            rw [one_mul]; exact Real.exp_le_one_iff.mpr (by rw [neg_div]; linarith)
          have hpart2 : (ε * t)⁻¹ ^ m * Real.exp (-r ^ 2 / (4 * ε * t)) ≤
              (4 / r ^ 2) ^ m * (m.factorial : ℝ) := by
            have hrew : (ε * t)⁻¹ ^ m = (4 / r ^ 2) ^ m * (r ^ 2 / (4 * ε * t)) ^ m := by
              rw [← mul_pow]
              congr 1
              have hr0 : r ≠ 0 := hr.ne'
              have hε0 : ε ≠ 0 := hε.ne'
              have ht0 : t ≠ 0 := ht.ne'
              field_simp
            rw [hrew, mul_assoc, neg_div]
            exact mul_le_mul_of_nonneg_left hfac (by positivity)
          dsimp only [K_t]
          linarith [add_mul (1 : ℝ) ((ε * t)⁻¹ ^ m) (Real.exp (-r ^ 2 / (4 * ε * t)))]
        have hAMGM : Real.exp (-t) * Real.exp (-r ^ 2 / (4 * ε * t)) ≤
            Real.exp (-t / 2) * Real.exp (-r / √(2 * ε)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h := neg_sub_sq_div_le ht (a := r / √(2 * ε)) (by positivity)
          have hsq : (r / √(2 * ε)) ^ 2 / (2 * t) = r ^ 2 / (4 * ε * t) := by
            rw [div_pow, Real.sq_sqrt (by positivity)]
            field_simp; ring
          rw [hsq] at h
          rw [neg_div, neg_div, neg_div]
          rw [neg_div] at h
          linarith
        have hKε_bound : ε⁻¹ ^ n * Real.exp (-r / √(2 * ε)) ≤ K_ε * ε ^ N := by
          have hu_nn : 0 ≤ r / √(2 * ε) := by positivity
          have hfac := pow_mul_exp_neg_le_factorial (2 * (n + N)) hu_nn
          have hrew : (r / √(2 * ε)) ^ (2 * (n + N)) = (r ^ 2 / (2 * ε)) ^ (n + N) := by
            rw [pow_mul, div_pow, Real.sq_sqrt (by positivity)]
          rw [hrew] at hfac
          have hinv : ε⁻¹ ^ (n + N) * Real.exp (-r / √(2 * ε)) ≤ K_ε := by
            have hrew2 : ε⁻¹ ^ (n + N) =
                (2 / r ^ 2) ^ (n + N) * (r ^ 2 / (2 * ε)) ^ (n + N) := by
              rw [← mul_pow]; congr 1
              have hr0 : r ≠ 0 := hr.ne'
              have hε0 : ε ≠ 0 := hε.ne'
              field_simp
            rw [hrew2, mul_assoc, neg_div]
            exact mul_le_mul_of_nonneg_left hfac (by positivity)
          have hmul : ε⁻¹ ^ n * Real.exp (-r / √(2 * ε)) =
              (ε⁻¹ ^ (n + N) * Real.exp (-r / √(2 * ε))) * ε ^ N := by
            have hε0 : ε ≠ 0 := hε.ne'
            rw [pow_add]
            calc ε⁻¹ ^ n * Real.exp (-r / √(2 * ε))
                = ε⁻¹ ^ n * Real.exp (-r / √(2 * ε)) * (ε⁻¹ * ε) ^ N := by
                  rw [inv_mul_cancel₀ hε0, one_pow, mul_one]
              _ = (ε⁻¹ ^ n * ε⁻¹ ^ N * Real.exp (-r / √(2 * ε))) * ε ^ N := by
                  rw [mul_pow]; ring
          rw [hmul]
          exact mul_le_mul_of_nonneg_right hinv (pow_nonneg hε.le N)
        have hcancel_t : (2 * Real.pi * (ε * t))⁻¹ ^ n * t ^ n =
            (2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n := by
          have ht0 : t ≠ 0 := ht.ne'
          rw [show 2 * Real.pi * (ε * t) = (2 * Real.pi) * ε * t by ring, mul_inv, mul_inv,
            mul_pow, mul_pow]
          calc (2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n * t⁻¹ ^ n * t ^ n
              = (2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n * (t⁻¹ * t) ^ n := by rw [mul_pow]; ring
            _ = (2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n := by rw [inv_mul_cancel₀ ht0, one_pow, mul_one]
        have hg := hC₂ (mul_pos hε ht) y z
        rw [norm_mul]
        calc ‖coordinateDeriv p.1 ζ z‖ *
                ‖coordinateDeriv p.2 (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) z‖ *
                ((2 * Real.pi * (ε * t))⁻¹ ^ n * (t ^ n * Real.exp (-t)))
            ≤ M₁ * (C₂ * (1 + (ε * t)⁻¹) ^ m * (1 + ‖z - y‖) ^ m *
                Real.exp (-‖z - y‖ ^ 2 / (2 * (ε * t)))) *
                ((2 * Real.pi * (ε * t))⁻¹ ^ n * (t ^ n * Real.exp (-t))) := by
              gcongr
              exact hM₁ z
          _ = M₁ * C₂ * (1 + (ε * t)⁻¹) ^ m * (1 + ‖z - y‖) ^ m *
                ((2 * Real.pi * (ε * t))⁻¹ ^ n * t ^ n) *
                (Real.exp (-‖z - y‖ ^ 2 / (2 * (ε * t))) * Real.exp (-t)) := by ring
          _ ≤ M₁ * C₂ * (2 ^ m * (1 + (ε * t)⁻¹ ^ m)) * (1 + R) ^ m *
                ((2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n) *
                ((Real.exp (-r ^ 2 / (4 * ε * t)) * Real.exp (-r ^ 2 / (4 * ε * t))) *
                  Real.exp (-t)) := by
              rw [hcancel_t]
              gcongr
          _ = M₁ * C₂ * 2 ^ m * (1 + R) ^ m * (2 * Real.pi)⁻¹ ^ n *
                ((1 + (ε * t)⁻¹ ^ m) * Real.exp (-r ^ 2 / (4 * ε * t))) *
                (ε⁻¹ ^ n * (Real.exp (-t) * Real.exp (-r ^ 2 / (4 * ε * t)))) := by ring
          _ ≤ M₁ * C₂ * 2 ^ m * (1 + R) ^ m * (2 * Real.pi)⁻¹ ^ n * K_t *
                (ε⁻¹ ^ n * (Real.exp (-t / 2) * Real.exp (-r / √(2 * ε)))) := by
              gcongr
          _ = M₁ * C₂ * 2 ^ m * (1 + R) ^ m * (2 * Real.pi)⁻¹ ^ n * K_t *
                Real.exp (-t / 2) * (ε⁻¹ ^ n * Real.exp (-r / √(2 * ε))) := by ring
          _ ≤ M₁ * C₂ * 2 ^ m * (1 + R) ^ m * (2 * Real.pi)⁻¹ ^ n * K_t *
                Real.exp (-t / 2) * (K_ε * ε ^ N) := by
              gcongr
          _ = Cp * Real.exp (-t / 2) * ε ^ N := by dsimp only [Cp]; ring
      · have h0 : coordinateDeriv p.1 ζ z = 0 := by
          rw [((notMem_tsupport_iff_eventuallyEq.mp hz).coordinateDeriv p.1).eq_of_nhds,
            coordinateDeriv_zero]
          rfl
        rw [h0, zero_mul, norm_zero, zero_mul]
        positivity
    choose Cp hCp_nn hCp using hterm_pair
    let C_L : ℝ := (L.sublists'.revzip.attach.map fun p ↦ Cp p.1 p.2).sum
    refine ⟨C_L, List.sum_nonneg fun x hx ↦ by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; exact hCp_nn p.1 p.2,
      fun {ε} hε hε1 {t} ht {y} hy z ↦ ?_⟩
    have hfun_eq : (fun w : CoordinateSpace (2 * n) ↦
        ((ζ w * dHeatKern n (ε * t) (w - y) : ℝ) : ℂ)) =
        Complex.ofRealCLM ∘
          (((2 * Real.pi * (ε * t))⁻¹ ^ n : ℝ) •
            fun w : CoordinateSpace (2 * n) ↦ ζ w * Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) := by
      funext w
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, Pi.smul_apply, smul_eq_mul,
        dHeatKern_apply]
      congr 1
      ring
    have hexp_cd : ContDiff ℝ ∞ (fun w : CoordinateSpace (2 * n) ↦
        Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) :=
      Real.contDiff_exp.comp
        (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.div_const (2 * (ε * t)))
    have hreal_norm :
        ‖coordinateDeriv L (fun w ↦ ((ζ w * dHeatKern n (ε * t) (w - y) : ℝ) : ℂ)) z‖ =
          (2 * Real.pi * (ε * t))⁻¹ ^ n *
            ‖coordinateDeriv L (fun w ↦ ζ w * Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) z‖ := by
      have hsmul_cd : ContDiff ℝ L.length
          (((2 * Real.pi * (ε * t))⁻¹ ^ n : ℝ) •
            fun w : CoordinateSpace (2 * n) ↦ ζ w * Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) := by
        have h1 : ContDiff ℝ ∞
            (fun w : CoordinateSpace (2 * n) ↦
              ((2 * Real.pi * (ε * t))⁻¹ ^ n : ℝ) •
                (ζ w * Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t))))) :=
          (hζ_cd.mul hexp_cd).const_smul _
        exact h1.of_le (by simp)
      rw [hfun_eq, Complex.ofRealCLM.coordinateDeriv_comp_left L hsmul_cd,
        Complex.ofRealCLM_apply, Complex.norm_real, coordinateDeriv_const_smul, Pi.smul_apply,
        norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hreal_norm, mul_assoc]
    have hleib := (ContinuousLinearMap.mul ℝ ℝ).coordinateDeriv_of_bilinear
      (hζ_cd.of_le (by simp)) (hexp_cd.of_le (by simp)) z (α := L)
    simp only [ContinuousLinearMap.mul_apply'] at hleib
    rw [hleib]
    have hnorm_sum : ‖(L.sublists'.revzip.map fun p ↦
          coordinateDeriv p.1 ζ z *
            coordinateDeriv p.2 (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) z).sum‖ ≤
        (L.sublists'.revzip.attach.map fun p ↦
          ‖coordinateDeriv p.1.1 ζ z *
            coordinateDeriv p.1.2 (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) z‖).sum := by
      have h1 : ∀ (l : List (List (Fin (2 * n)) × List (Fin (2 * n))))
          (g : List (Fin (2 * n)) × List (Fin (2 * n)) → ℝ),
          ‖(l.map g).sum‖ ≤ (l.map fun p ↦ ‖g p‖).sum := fun l g ↦ by
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
      exact (h1 _ _).trans_eq (list_sum_map_attach _ _)
    calc (2 * Real.pi * (ε * t))⁻¹ ^ n *
            (‖(L.sublists'.revzip.map fun p ↦
              coordinateDeriv p.1 ζ z *
                coordinateDeriv p.2 (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) z).sum‖ *
              (t ^ n * Real.exp (-t)))
        = ‖(L.sublists'.revzip.map fun p ↦
            coordinateDeriv p.1 ζ z *
              coordinateDeriv p.2 (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) z).sum‖ *
            ((2 * Real.pi * (ε * t))⁻¹ ^ n * (t ^ n * Real.exp (-t))) := by ring
      _ ≤ (L.sublists'.revzip.attach.map fun p ↦
            ‖coordinateDeriv p.1.1 ζ z *
              coordinateDeriv p.1.2 (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) z‖).sum *
            ((2 * Real.pi * (ε * t))⁻¹ ^ n * (t ^ n * Real.exp (-t))) := by
          gcongr
      _ = (L.sublists'.revzip.attach.map fun p ↦
            ‖coordinateDeriv p.1.1 ζ z *
              coordinateDeriv p.1.2 (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * t)))) z‖ *
              ((2 * Real.pi * (ε * t))⁻¹ ^ n * (t ^ n * Real.exp (-t)))).sum := by
          rw [← List.sum_map_mul_right]
      _ ≤ (L.sublists'.revzip.attach.map fun p ↦ Cp p.1 p.2 * Real.exp (-t / 2) * ε ^ N).sum := by
          have hle_list : ∀ (l : List {x // x ∈ L.sublists'.revzip})
              (f₁ f₂ : {x // x ∈ L.sublists'.revzip} → ℝ),
              (∀ p ∈ l, f₁ p ≤ f₂ p) → (l.map f₁).sum ≤ (l.map f₂).sum := fun l f₁ f₂ h ↦ by
            induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add (h a List.mem_cons_self)
                (ih fun p hp ↦ h p (List.mem_cons_of_mem _ hp))
          exact hle_list _ _ _ fun p _ ↦ hCp p.1 p.2 hε hε1 ht hy z
      _ = C_L * Real.exp (-t / 2) * ε ^ N := by
          dsimp only [C_L]
          rw [← List.sum_map_mul_right, ← List.sum_map_mul_right]
  obtain ⟨ws, hws_len, hws_le⟩ := norm_flatResolventOp_iterate_le_sum (n := n) (F := ℂ) k
  choose Cw hCw_nn hCw using fun L (hL : L ∈ ws) ↦ hword L (hws_len L hL)
  let Ctot : ℝ := (ws.attach.map fun L ↦ Cw L.1 L.2).sum
  refine ⟨Ctot, List.sum_nonneg fun x hx ↦ by
    obtain ⟨L, _, rfl⟩ := List.mem_map.mp hx; exact hCw_nn L.1 L.2,
    fun {ε} hε hε1 {t} ht {y} hy z f hf ↦ ?_⟩
  have hfeq : (f : CoordinateSpace (2 * n) → ℂ) =
      fun w ↦ ((ζ w * dHeatKern n (ε * t) (w - y) : ℝ) : ℂ) := funext hf
  calc ‖((flatResolventOp n ε)^[k] f) z‖ * (t ^ n * Real.exp (-t))
      ≤ (ws.map fun L ↦ ‖coordinateDeriv L (f : _ → ℂ) z‖).sum * (t ^ n * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_right (hws_le hε hε1 f z) (by positivity)
    _ = (ws.attach.map fun L ↦
          ‖coordinateDeriv L.1 (fun w ↦ ((ζ w * dHeatKern n (ε * t) (w - y) : ℝ) : ℂ)) z‖ *
            (t ^ n * Real.exp (-t))).sum := by
        rw [hfeq, ← List.sum_map_mul_right]
        exact list_sum_map_attach ws _
    _ ≤ (ws.attach.map fun L ↦ Cw L.1 L.2 * Real.exp (-t / 2) * ε ^ N).sum := by
        have hle_list : ∀ (l : List {L // L ∈ ws}) (f₁ f₂ : {L // L ∈ ws} → ℝ),
            (∀ L ∈ l, f₁ L ≤ f₂ L) → (l.map f₁).sum ≤ (l.map f₂).sum := fun l f₁ f₂ h ↦ by
          induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (h a List.mem_cons_self)
              (ih fun L hL ↦ h L (List.mem_cons_of_mem _ hL))
        exact hle_list _ _ _ fun L _ ↦ hCw L.1 L.2 hε hε1 ht hy z
    _ = Ctot * Real.exp (-t / 2) * ε ^ N := by
        dsimp only [Ctot]
        rw [← List.sum_map_mul_right, ← List.sum_map_mul_right]

/-- Joint continuity on `(0, ∞) × ℝ^{2n}` of `(t, z) ↦ ((flatResolventOp n ε)^[k] f_t) z` for
smooth compactly supported cutoffs multiplied by the shifted heat kernel. -/
theorem continuousOn_flatResolventOp_iterate_cutoff_heatKernel {n : ℕ}
    (ζ : CoordinateSpace (2 * n) → ℝ) (hζ_cd : ContDiff ℝ ∞ ζ)
    {ε : ℝ} (hε : 0 < ε) (y : CoordinateSpace (2 * n))
    (f : ℝ → 𝓢(CoordinateSpace (2 * n), ℂ))
    (hf : ∀ {t : ℝ}, 0 < t → ∀ w, f t w = ((ζ w * dHeatKern n (ε * t) (w - y) : ℝ) : ℂ))
    (k : ℕ) :
    ContinuousOn
      (fun p : ℝ × CoordinateSpace (2 * n) ↦ ((flatResolventOp n ε)^[k] (f p.1)) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hgauss_cont : ∀ (q : ℝ × ℕ × List (Fin (2 * n))),
      ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦ gaussTerm (ε * p.1) y q p.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    intro q
    have hinv : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦ (ε * p.1)⁻¹)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      (continuousOn_const.mul continuousOn_fst).inv₀ fun p hp ↦ (mul_pos hε hp.1).ne'
    have hprod : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
        (q.2.2.map fun i ↦ (p.2 - y) i).prod) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      induction q.2.2 with
      | nil => simpa using continuousOn_const
      | cons i is ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (continuous_snd.sub continuous_const)).continuousOn).mul ih
    have hexp : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
        Real.exp (-‖p.2 - y‖ ^ 2 / (2 * (ε * p.1)))) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      refine Real.continuous_exp.comp_continuousOn ?_
      refine (((continuous_snd.sub continuous_const).norm.pow 2).neg.continuousOn).div
        (continuousOn_const.mul (continuousOn_const.mul continuousOn_fst)) fun p hp ↦ ?_
      exact (mul_pos two_pos (mul_pos hε hp.1)).ne'
    exact ((continuousOn_const.mul (hinv.pow q.2.1)).mul hprod).mul hexp
  have hbase : ∀ (L : List (Fin (2 * n))),
      ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
          coordinateDeriv L (f p.1 : CoordinateSpace (2 * n) → ℂ) p.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    intro L
    have hlist_sum : ∀ (l : List (List (Fin (2 * n)) × List (Fin (2 * n)))),
        ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
          (l.map fun q ↦ coordinateDeriv q.1 ζ p.2 *
            coordinateDeriv q.2 (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * p.1)))) p.2).sum)
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      intro l
      induction l with
      | nil => simpa using continuousOn_const
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        refine ContinuousOn.add ?_ ih
        have h1 : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
            coordinateDeriv a.1 ζ p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          ((hζ_cd.coordinateDeriv a.1).continuous.comp continuous_snd).continuousOn
        obtain ⟨ts, hts_deg, hts_eq⟩ := exists_coordinateDeriv_gaussian_eq_sum (n := n) a.2
        have h2 : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
            coordinateDeriv a.2 (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * p.1)))) p.2)
            (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
          have hsum_cont : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
              (ts.map fun q ↦ gaussTerm (ε * p.1) y q p.2).sum)
              (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
            clear hts_deg hts_eq
            induction ts with
            | nil => simpa using continuousOn_const
            | cons b bs ihb =>
              simp only [List.map_cons, List.sum_cons]
              exact (hgauss_cont b).add ihb
          exact hsum_cont.congr fun p hp ↦ hts_eq (mul_pos hε hp.1) y p.2
        exact h1.mul h2
    have hpref : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
        ((2 * Real.pi * (ε * p.1))⁻¹ ^ n : ℝ)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      refine ContinuousOn.pow (ContinuousOn.inv₀
        (continuousOn_const.mul (continuousOn_const.mul continuousOn_fst)) ?_) n
      intro p hp
      exact (mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hε hp.1)).ne'
    have hwhole : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
        (((2 * Real.pi * (ε * p.1))⁻¹ ^ n *
          (L.sublists'.revzip.map fun q ↦ coordinateDeriv q.1 ζ p.2 *
            coordinateDeriv q.2 (fun w ↦ Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * p.1)))) p.2).sum :
              ℝ) : ℂ)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      Complex.continuous_ofReal.comp_continuousOn (hpref.mul (hlist_sum L.sublists'.revzip))
    refine hwhole.congr fun p hp ↦ ?_
    have ht : 0 < p.1 := hp.1
    have hfun_eq : (f p.1 : CoordinateSpace (2 * n) → ℂ) =
        Complex.ofRealCLM ∘
          (((2 * Real.pi * (ε * p.1))⁻¹ ^ n : ℝ) •
            fun w : CoordinateSpace (2 * n) ↦
              ζ w * Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * p.1)))) := by
      funext w
      rw [hf ht w, Function.comp_apply, Complex.ofRealCLM_apply, Pi.smul_apply, smul_eq_mul,
        dHeatKern_apply]
      congr 1; ring
    have hexp_cd : ContDiff ℝ ∞ (fun w : CoordinateSpace (2 * n) ↦
        Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * p.1)))) :=
      Real.contDiff_exp.comp
        (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.div_const
          (2 * (ε * p.1)))
    have hsmul_cd : ContDiff ℝ L.length
        (((2 * Real.pi * (ε * p.1))⁻¹ ^ n : ℝ) •
          fun w : CoordinateSpace (2 * n) ↦ ζ w * Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * p.1)))) := by
      have h1 : ContDiff ℝ ∞ (fun w : CoordinateSpace (2 * n) ↦
          ((2 * Real.pi * (ε * p.1))⁻¹ ^ n : ℝ) •
            (ζ w * Real.exp (-‖w - y‖ ^ 2 / (2 * (ε * p.1))))) :=
        (hζ_cd.mul hexp_cd).const_smul _
      exact h1.of_le (by simp)
    rw [hfun_eq, Complex.ofRealCLM.coordinateDeriv_comp_left L hsmul_cd, Complex.ofRealCLM_apply,
      coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul]
    congr 2
    have hleib := (ContinuousLinearMap.mul ℝ ℝ).coordinateDeriv_of_bilinear
      (hζ_cd.of_le (by simp)) (hexp_cd.of_le (by simp)) p.2 (α := L)
    simpa only [ContinuousLinearMap.mul_apply'] using hleib
  have hiter : ∀ (m : ℕ) (L : List (Fin (2 * n))),
      ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
          coordinateDeriv L (((flatResolventOp n ε)^[m] (f p.1)) :
            CoordinateSpace (2 * n) → ℂ) p.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    intro m
    induction m with
    | zero => exact hbase
    | succ m ih =>
      intro L
      have hcont : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
          coordinateDeriv L (((flatResolventOp n ε)^[m] (f p.1)) : _ → ℂ) p.2 -
            ((ε / 2 : ℝ) : ℂ) • ∑ j : Fin (2 * n),
              coordinateDeriv (L ++ [j, j]) (((flatResolventOp n ε)^[m] (f p.1)) : _ → ℂ) p.2)
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
        (ih L).sub ((continuousOn_finsetSum Finset.univ fun j _ ↦ ih (L ++ [j, j])).const_smul
          ((ε / 2 : ℝ) : ℂ))
      refine hcont.congr fun p _ ↦ ?_
      rw [Function.iterate_succ_apply']
      set φ := (flatResolventOp n ε)^[m] (f p.1)
      have hfun : (flatResolventOp n ε φ : CoordinateSpace (2 * n) → ℂ) =
          (φ : CoordinateSpace (2 * n) → ℂ) +
            -(((ε / 2 : ℝ) : ℂ) • ∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → ℂ)) := by
        funext w
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, ← sub_eq_add_neg]
        exact flatResolventOp_apply_eq_coordinateDeriv n ε φ w
      have hφ_cd : ContDiff ℝ L.length (φ : CoordinateSpace (2 * n) → ℂ) :=
        (φ.smooth ⊤).of_le (by simp)
      have hsum_cd2 : ∀ j ∈ (Finset.univ : Finset (Fin (2 * n))),
          ContDiff ℝ L.length (coordinateDeriv [j, j] (φ : _ → ℂ)) := fun j _ ↦
        ((φ.smooth ⊤).coordinateDeriv [j, j]).of_le (by simp)
      have hsum_cd : ContDiff ℝ L.length
          (-(((ε / 2 : ℝ) : ℂ) • ∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → ℂ))) := by
        have h1 : ContDiff ℝ L.length
            (fun w ↦ ∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → ℂ) w) :=
          ContDiff.sum hsum_cd2
        have h2 : (∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → ℂ)) =
            fun w ↦ ∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → ℂ) w := by
          funext w; exact Finset.sum_apply w _ _
        rw [h2]
        exact (ContDiff.const_smul ((ε / 2 : ℝ) : ℂ) h1).neg
      rw [hfun, coordinateDeriv_add L hφ_cd hsum_cd, Pi.add_apply, coordinateDeriv_neg,
        Pi.neg_apply, coordinateDeriv_const_smul, Pi.smul_apply, coordinateDeriv_sum L hsum_cd2,
        Finset.sum_apply, ← sub_eq_add_neg]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coordinateDeriv_append]
  simpa [coordinateDeriv_nil] using hiter k []

/-- Integrability of `t ↦ exp(-(r * t))` on `(0, ∞)` for `r > 0`. -/
private theorem integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t))) (Ioi (0 : ℝ)) volume := by
  simpa using integrableOn_pow_mul_exp_neg_mul_Ioi 0 hr

/-- Exact integral `∫ t > 0, exp(-(r * t)) = r⁻¹` for `r > 0`. -/
private theorem integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(r * t))) = r⁻¹ := by
  simpa [Nat.factorial] using integral_pow_mul_exp_neg_mul_Ioi 0 hr

/-- Superpolynomial tail bound for the cutoff heat-kernel double-integral error:
for `r > 0`, `∃ C ≥ 0` such that for all `0 < ε ≤ 1`,
`∫ t > 0, (n!)⁻¹ * t^n * exp(-t) * (2π ε t)⁻¹^n * exp(-r²/(2 ε t)) ≤ C * ε²`. -/
private theorem exists_tail_integral_bound (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (∫ t in Ioi (0 : ℝ),
        ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) *
          ((2 * Real.pi * (ε * t))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t))))) ≤
        C * ε ^ 2 := by
  let k := 2 * n + 4
  let C : ℝ :=
    (n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ((k.factorial : ℝ) / r ^ k) * 2
  refine ⟨C, by positivity, fun {ε} hε _hε1 ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hexp_eps : Real.exp (-r / Real.sqrt ε) ≤ ((k.factorial : ℝ) / r ^ k) * ε ^ (n + 2) := by
    have hx_nn : 0 ≤ r / Real.sqrt ε := by positivity
    have hpow : (r / Real.sqrt ε) ^ k / (k.factorial : ℝ) ≤ Real.exp (r / Real.sqrt ε) :=
      Real.pow_div_factorial_le_exp (r / Real.sqrt ε) hx_nn k
    have h1 : Real.exp (-r / Real.sqrt ε) = (Real.exp (r / Real.sqrt ε))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    have hpos_lhs : 0 < (r / Real.sqrt ε) ^ k / (k.factorial : ℝ) := by positivity
    rw [h1]
    calc (Real.exp (r / Real.sqrt ε))⁻¹
        ≤ ((r / Real.sqrt ε) ^ k / (k.factorial : ℝ))⁻¹ := inv_anti₀ hpos_lhs hpow
      _ = ((k.factorial : ℝ) / r ^ k) * (Real.sqrt ε) ^ k := by
          rw [div_pow]
          field_simp
      _ = ((k.factorial : ℝ) / r ^ k) * ε ^ (n + 2) := by
          congr 1
          have hk : k = 2 * (n + 2) := by omega
          rw [hk, pow_mul, Real.sq_sqrt hε.le]
  have hdom_int : IntegrableOn (fun t : ℝ ↦
      ((n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ((k.factorial : ℝ) / r ^ k) * ε ^ 2) *
        Real.exp (-((1 / 2 : ℝ) * t))) (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < 1 / 2)).const_mul _
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) *
          ((2 * Real.pi * (ε * t))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t)))) ≤
        ((n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ((k.factorial : ℝ) / r ^ k) * ε ^ 2) *
          Real.exp (-((1 / 2 : ℝ) * t)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hcancel : ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) *
          ((2 * Real.pi * (ε * t))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t)))) =
        (n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n *
          Real.exp (-t - r ^ 2 / (2 * (ε * t))) := by
      have hpow : t ^ n * (2 * Real.pi * (ε * t))⁻¹ ^ n = (2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n := by
        rw [inv_pow, inv_pow, inv_pow, mul_pow, mul_pow, mul_pow]
        field_simp [ht_ne, hε.ne', Real.pi_pos.ne']
      have h2 : Real.exp (-t) * Real.exp (-r ^ 2 / (2 * (ε * t))) =
          Real.exp (-t - r ^ 2 / (2 * (ε * t))) := by rw [← Real.exp_add]; congr 1; ring
      calc (n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t) *
              ((2 * Real.pi * (ε * t))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t))))
          = (n.factorial : ℝ)⁻¹ * (t ^ n * (2 * Real.pi * (ε * t))⁻¹ ^ n) *
              (Real.exp (-t) * Real.exp (-r ^ 2 / (2 * (ε * t)))) := by ring
        _ = (n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n *
              Real.exp (-t - r ^ 2 / (2 * (ε * t))) := by rw [hpow, h2]; ring
    have hamgm : r / Real.sqrt ε ≤ t / 2 + r ^ 2 / (2 * (ε * t)) := by
      have hsq : 0 ≤ (t * Real.sqrt ε - r) ^ 2 := sq_nonneg _
      have hdenom : 0 < 2 * (ε * t) := by positivity
      rw [← sub_nonneg]
      have hrew : t / 2 + r ^ 2 / (2 * (ε * t)) - r / Real.sqrt ε =
          (t * Real.sqrt ε - r) ^ 2 / (2 * (ε * t)) := by
        have hε_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
        field_simp [hsqrt_pos.ne', hε.ne', ht_ne]
        nlinarith [hε_sq]
      rw [hrew]
      exact div_nonneg hsq hdenom.le
    have hexp_le : Real.exp (-t - r ^ 2 / (2 * (ε * t))) ≤
        Real.exp (-r / Real.sqrt ε) * Real.exp (-((1 / 2 : ℝ) * t)) := by
      rw [← Real.exp_add, neg_div]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [hcancel]
    have hε_pow : ε⁻¹ ^ n * ε ^ (n + 2) = ε ^ 2 := by
      rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, one_mul]
    calc (n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n *
            Real.exp (-t - r ^ 2 / (2 * (ε * t)))
        ≤ (n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n *
            (Real.exp (-r / Real.sqrt ε) * Real.exp (-((1 / 2 : ℝ) * t))) := by gcongr
      _ ≤ (n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n *
            (((k.factorial : ℝ) / r ^ k) * ε ^ (n + 2) * Real.exp (-((1 / 2 : ℝ) * t))) := by
          gcongr
      _ = ((n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ((k.factorial : ℝ) / r ^ k) *
            (ε⁻¹ ^ n * ε ^ (n + 2))) * Real.exp (-((1 / 2 : ℝ) * t)) := by ring
      _ = ((n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ((k.factorial : ℝ) / r ^ k) * ε ^ 2) *
            Real.exp (-((1 / 2 : ℝ) * t)) := by rw [hε_pow]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) *
        ((2 * Real.pi * (ε * t))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t)))))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (fun t : ℝ ↦
        ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) *
          ((2 * Real.pi * (ε * t))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t))))) (Ioi (0 : ℝ)) := by
      refine ContinuousOn.mul ?_ ?_
      · exact ((continuous_const.mul (continuous_id.pow n)).mul
          (Real.continuous_exp.comp continuous_neg)).continuousOn
      · refine ContinuousOn.mul ?_ ?_
        · exact ContinuousOn.pow (ContinuousOn.inv₀
            (continuousOn_const.mul (continuousOn_const.mul continuousOn_id)) fun t ht ↦
            (mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hε ht)).ne') n
        · exact Real.continuous_exp.comp_continuousOn
            (continuousOn_const.div (continuousOn_const.mul
              (continuousOn_const.mul continuousOn_id))
              fun t ht ↦ (mul_pos two_pos (mul_pos hε ht)).ne')
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hint_lhs : IntegrableOn (fun t : ℝ ↦
      ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) *
        ((2 * Real.pi * (ε * t))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t)))))
      (Ioi (0 : ℝ)) volume := by
    refine hdom_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (by have : 0 < t := ht; positivity)]
    exact hpt t ht
  calc (∫ t in Ioi (0 : ℝ),
          ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) *
            ((2 * Real.pi * (ε * t))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t)))))
      ≤ ∫ t in Ioi (0 : ℝ),
          ((n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ((k.factorial : ℝ) / r ^ k) * ε ^ 2) *
            Real.exp (-((1 / 2 : ℝ) * t)) :=
        setIntegral_mono_on hint_lhs hdom_int measurableSet_Ioi hpt
    _ = ((n.factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * ((k.factorial : ℝ) / r ^ k) * ε ^ 2) *
          (∫ t in Ioi (0 : ℝ), Real.exp (-((1 / 2 : ℝ) * t))) :=
        MeasureTheory.integral_const_mul _ _
    _ = C * ε ^ 2 := by
        rw [integral_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < 1 / 2)]
        dsimp only [C]
        norm_num
        ring

/-- **Cutoff double heat-kernel integral vs. `scaledBesselKernel`**: if `0 ≤ χ ≤ 1` is continuous
and equals `1` on `closedBall y₀ (3 * r)`, then for all `y, z ∈ ball y₀ (2 * r)` and `0 < ε ≤ 1`,
the cutoff heat-kernel double integral agrees with `scaledBesselKernel n (2 * (n + 1)) ε (z - y)`
up to `C * ε²`. -/
theorem exists_abs_double_integral_cutoff_heatKernel_sub_scaledBesselKernel_le {n : ℕ}
    (y₀ : CoordinateSpace (2 * n)) {r : ℝ} (hr : 0 < r)
    (χ : CoordinateSpace (2 * n) → ℝ) (hχ_cont : Continuous χ)
    (hχ_Icc : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχ_one : ∀ x ∈ Metric.closedBall y₀ (3 * r), χ x = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {y z : CoordinateSpace (2 * n)}, z ∈ Metric.ball y₀ (2 * r) →
        |(∫ t₂ in Ioi (0 : ℝ), ((n.factorial : ℝ)⁻¹ * t₂ ^ n * Real.exp (-t₂)) *
            ∫ t₁ in Ioi (0 : ℝ), ((n.factorial : ℝ)⁻¹ * t₁ ^ n * Real.exp (-t₁)) *
              ∫ x : CoordinateSpace (2 * n),
                χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y)) -
          scaledBesselKernel n (2 * (n + 1)) ε (z - y)| ≤ C * ε ^ 2 := by
  obtain ⟨C, hC_nn, hC⟩ := exists_tail_integral_bound n hr
  refine ⟨C, hC_nn, fun {ε} hε hε1 {y z} hz ↦ ?_⟩
  let weight (t : ℝ) : ℝ := (n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)
  have hw_cont : Continuous weight :=
    (continuous_const.mul (continuous_id.pow n)).mul (Real.continuous_exp.comp continuous_neg)
  have hhk_cont_x (s : ℝ) (p : CoordinateSpace (2 * n)) :
      Continuous (fun x : CoordinateSpace (2 * n) ↦ dHeatKern n s (x - p)) := by
    simp_rw [dHeatKern_apply]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const _))
  have hhk_le_pref {s : ℝ} (hs : 0 < s) (w : CoordinateSpace (2 * n)) :
      dHeatKern n s w ≤ (2 * Real.pi * s)⁻¹ ^ n := by
    rw [dHeatKern_apply]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hinner_diff {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
      0 ≤ dHeatKern n (ε * (t₁ + t₂)) (z - y) -
          (∫ x : CoordinateSpace (2 * n),
            χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y)) ∧
      dHeatKern n (ε * (t₁ + t₂)) (z - y) -
          (∫ x : CoordinateSpace (2 * n),
            χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y)) ≤
        (2 * Real.pi * (ε * t₁))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t₁))) := by
    have hconv : dHeatKern n (ε * (t₁ + t₂)) (z - y) =
        ∫ x : CoordinateSpace (2 * n),
          dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y) := by
      rw [integral_heatKernel_mul_heatKernel n (mul_pos hε ht₁) (mul_pos hε ht₂) z y, ← mul_add]
    have hint_full : Integrable (fun x : CoordinateSpace (2 * n) ↦
        dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y)) := by
      have h1 : Integrable (fun x : CoordinateSpace (2 * n) ↦
          (2 * Real.pi * (ε * t₁))⁻¹ ^ n * dHeatKern n (ε * t₂) (x - y)) :=
        ((integrable_dolHeatKernel n (mul_pos hε ht₂)).comp_sub_right y).const_mul _
      refine h1.mono' (((hhk_cont_x _ z).mul (hhk_cont_x _ y)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have hnn1 := heatKernel_nonneg n (mul_pos hε ht₁) (x - z)
      have hnn2 := heatKernel_nonneg n (mul_pos hε ht₂) (x - y)
      rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
      exact mul_le_mul_of_nonneg_right (hhk_le_pref (mul_pos hε ht₁) _) hnn2
    have hint_cut : Integrable (fun x : CoordinateSpace (2 * n) ↦
        χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y)) := by
      refine hint_full.mono'
        ((((hχ_cont.pow 2).mul (hhk_cont_x _ z)).mul (hhk_cont_x _ y)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have hχ2 : χ x ^ 2 ≤ 1 := by have h := hχ_Icc x; nlinarith [h.1, h.2]
      have hnn1 := heatKernel_nonneg n (mul_pos hε ht₁) (x - z)
      have hnn2 := heatKernel_nonneg n (mul_pos hε ht₂) (x - y)
      rw [Real.norm_of_nonneg (by positivity), mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hnn1 hnn2) hχ2
    rw [hconv, ← integral_sub hint_full hint_cut]
    refine ⟨integral_nonneg fun x ↦ ?_, ?_⟩
    · have hχ2 : χ x ^ 2 ≤ 1 := by have h := hχ_Icc x; nlinarith [h.1, h.2]
      have hnn1 := heatKernel_nonneg n (mul_pos hε ht₁) (x - z)
      have hnn2 := heatKernel_nonneg n (mul_pos hε ht₂) (x - y)
      have hfac : dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y) -
          χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y) =
          (1 - χ x ^ 2) * (dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y)) := by ring
      rw [hfac]
      exact mul_nonneg (by linarith) (mul_nonneg hnn1 hnn2)
    · have hint_dom : Integrable (fun x : CoordinateSpace (2 * n) ↦
          ((2 * Real.pi * (ε * t₁))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t₁)))) *
            dHeatKern n (ε * t₂) (x - y)) :=
        ((integrable_dolHeatKernel n (mul_pos hε ht₂)).comp_sub_right y).const_mul _
      calc (∫ x, (dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y) -
              χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y)))
          ≤ ∫ x, ((2 * Real.pi * (ε * t₁))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t₁)))) *
              dHeatKern n (ε * t₂) (x - y) := by
            refine integral_mono (hint_full.sub hint_cut) hint_dom fun x ↦ ?_
            have hfac : dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y) -
                χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y) =
                (1 - χ x ^ 2) * dHeatKern n (ε * t₁) (x - z) *
                  dHeatKern n (ε * t₂) (x - y) := by ring
            rw [hfac]
            have hnn2 := heatKernel_nonneg n (mul_pos hε ht₂) (x - y)
            by_cases hx : x ∈ Metric.closedBall y₀ (3 * r)
            · rw [hχ_one x hx]; norm_num; positivity
            · have h3r : 3 * r < ‖x - y₀‖ := by
                simpa [Metric.mem_closedBall, dist_eq_norm] using hx
              have h2r : ‖z - y₀‖ < 2 * r := by
                simpa [Metric.mem_ball, dist_eq_norm] using hz
              have hxz : r ≤ ‖x - z‖ := by
                have htri : ‖x - y₀‖ ≤ ‖x - z‖ + ‖z - y₀‖ := by
                  simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y₀)
                linarith
              have hhk_le : dHeatKern n (ε * t₁) (x - z) ≤
                  (2 * Real.pi * (ε * t₁))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t₁))) := by
                rw [dHeatKern_apply]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
                exact pow_le_pow_left₀ hr.le hxz 2
              have h1_le : 1 - χ x ^ 2 ≤ 1 := by linarith [sq_nonneg (χ x)]
              have hnn1 := heatKernel_nonneg n (mul_pos hε ht₁) (x - z)
              exact mul_le_mul_of_nonneg_right
                ((mul_le_of_le_one_left hnn1 h1_le).trans hhk_le) hnn2
        _ = ((2 * Real.pi * (ε * t₁))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t₁)))) *
              (∫ x : CoordinateSpace (2 * n), dHeatKern n (ε * t₂) (x - y)) :=
            MeasureTheory.integral_const_mul _ _
        _ = (2 * Real.pi * (ε * t₁))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t₁))) := by
            rw [integral_sub_right_eq_self (dHeatKern n (ε * t₂)) y,
              integral_dHeatKern n (mul_pos hε ht₂), mul_one]
  -- Joint measurability on `(Ioi 0 × Ioi 0) × ℝ^{2n}` via continuity.
  have hmeas_full_pair : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ weight p.2 * dHeatKern n (ε * (p.2 + p.1)) (z - y))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hc : ContinuousOn
        (fun p : ℝ × ℝ ↦ weight p.2 * dHeatKern n (ε * (p.2 + p.1)) (z - y))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      simp_rw [dHeatKern_apply]
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (2 * Real.pi * (ε * (p.2 + p.1)))⁻¹ ^ n)
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
        ((continuousOn_const.mul (continuousOn_const.mul
          (continuousOn_snd.add continuousOn_fst))).inv₀
            fun _ (hp : _ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦
              (mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hε (add_pos hp.2 hp.1))).ne').pow n
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
          Real.exp (-‖z - y‖ ^ 2 / (2 * (ε * (p.2 + p.1))))) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
        Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div (continuousOn_const.mul (continuousOn_const.mul
            (continuousOn_snd.add continuousOn_fst))) fun p hp ↦
            (mul_pos two_pos (mul_pos hε (add_pos hp.2 hp.1))).ne')
      exact (hw_cont.comp continuous_snd).continuousOn.mul (h1.mul h2)
    rw [Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hmeas_cut_triple : AEStronglyMeasurable
      (fun p : (ℝ × ℝ) × CoordinateSpace (2 * n) ↦
        χ p.2 ^ 2 * dHeatKern n (ε * p.1.2) (p.2 - z) * dHeatKern n (ε * p.1.1) (p.2 - y))
      (((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))).prod
        (volume : Measure (CoordinateSpace (2 * n)))) := by
    have hc : ContinuousOn
        (fun p : (ℝ × ℝ) × CoordinateSpace (2 * n) ↦
          χ p.2 ^ 2 * dHeatKern n (ε * p.1.2) (p.2 - z) * dHeatKern n (ε * p.1.1) (p.2 - y))
        ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) := by
      have hhk_j (sel : (ℝ × ℝ) × CoordinateSpace (2 * n) → ℝ) (hsel : Continuous sel)
          (hpos : ∀ p ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (Set.univ : Set (CoordinateSpace (2 * n))),
            0 < sel p) (w₀ : CoordinateSpace (2 * n)) :
          ContinuousOn (fun p : (ℝ × ℝ) × CoordinateSpace (2 * n) ↦
            dHeatKern n (ε * sel p) (p.2 - w₀)) ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) := by
        simp_rw [dHeatKern_apply]
        have h1 : ContinuousOn (fun p : (ℝ × ℝ) × CoordinateSpace (2 * n) ↦
            (2 * Real.pi * (ε * sel p))⁻¹ ^ n) ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) :=
          ((continuousOn_const.mul (continuousOn_const.mul hsel.continuousOn)).inv₀ fun p hp ↦
            (mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hε (hpos p hp))).ne').pow n
        have h2 : ContinuousOn (fun p : (ℝ × ℝ) × CoordinateSpace (2 * n) ↦
            Real.exp (-‖p.2 - w₀‖ ^ 2 / (2 * (ε * sel p))))
            ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) :=
          Real.continuous_exp.comp_continuousOn
            ((((continuous_snd.sub continuous_const).norm.pow 2).neg.continuousOn).div
              (continuousOn_const.mul (continuousOn_const.mul hsel.continuousOn)) fun p hp ↦
              (mul_pos two_pos (mul_pos hε (hpos p hp))).ne')
        exact h1.mul h2
      exact (((hχ_cont.comp continuous_snd).pow 2).continuousOn.mul
        (hhk_j (fun p ↦ p.1.2) (continuous_snd.comp continuous_fst) (fun _ hp ↦ hp.1.2) z)).mul
        (hhk_j (fun p ↦ p.1.1) (continuous_fst.comp continuous_fst) (fun _ hp ↦ hp.1.1) y)
    have hmeas_eq : (((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))).prod
        (volume : Measure (CoordinateSpace (2 * n)))) =
        ((volume.prod volume).prod (volume : Measure (CoordinateSpace (2 * n)))).restrict
          ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) := by
      rw [Measure.prod_restrict]
      conv_lhs => rhs; rw [← Measure.restrict_univ (μ := (volume : Measure (CoordinateSpace _)))]
      rw [Measure.prod_restrict]
    rw [hmeas_eq]
    exact hc.aestronglyMeasurable
      ((measurableSet_Ioi.prod measurableSet_Ioi).prod MeasurableSet.univ)
  have hmeas_cut_pair : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ weight p.2 * ∫ x : CoordinateSpace (2 * n),
        χ x ^ 2 * dHeatKern n (ε * p.2) (x - z) * dHeatKern n (ε * p.1) (x - y))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (hw_cont.comp continuous_snd).aestronglyMeasurable.mul hmeas_cut_triple.integral_prod_right'
  have hhk_le_t₂ {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
      dHeatKern n (ε * (t₁ + t₂)) (z - y) ≤ (2 * Real.pi * (ε * t₂))⁻¹ ^ n := by
    have hpos : 0 < 2 * Real.pi * (ε * t₂) := by positivity
    have hle : 2 * Real.pi * (ε * t₂) ≤ 2 * Real.pi * (ε * (t₁ + t₂)) := by
      have hpi : 0 < 2 * Real.pi := by positivity
      nlinarith [mul_pos hpi hε]
    exact (hhk_le_pref (mul_pos hε (add_pos ht₁ ht₂)) _).trans
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hpos hle) n)
  have hfull_int (t₂ : ℝ) (ht₂ : 0 < t₂) :
      IntegrableOn (fun t₁ : ℝ ↦ weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y))
        (Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t₁ : ℝ ↦
        ((n.factorial : ℝ)⁻¹ * (2 * Real.pi * (ε * t₂))⁻¹ ^ n) *
          (t₁ ^ n * Real.exp (-(1 * t₁)))) (Ioi (0 : ℝ)) volume :=
      (integrableOn_pow_mul_exp_neg_mul_Ioi n one_pos).const_mul _
    refine hdom.mono' ?_ ?_
    · have hc : ContinuousOn (fun t₁ : ℝ ↦ weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y))
          (Ioi (0 : ℝ)) := by
        simp_rw [dHeatKern_apply]
        have h1 : ContinuousOn (fun t₁ : ℝ ↦ (2 * Real.pi * (ε * (t₁ + t₂)))⁻¹ ^ n) (Ioi 0) :=
          ContinuousOn.pow (ContinuousOn.inv₀
            (continuousOn_const.mul (continuousOn_const.mul
              (continuousOn_id.add continuousOn_const)))
            fun t₁ ht₁ ↦ (mul_pos (mul_pos two_pos Real.pi_pos)
              (mul_pos hε (add_pos ht₁ ht₂))).ne') n
        have h2 : ContinuousOn (fun t₁ : ℝ ↦
            Real.exp (-‖z - y‖ ^ 2 / (2 * (ε * (t₁ + t₂))))) (Ioi 0) :=
          Real.continuous_exp.comp_continuousOn
            (continuousOn_const.div (continuousOn_const.mul (continuousOn_const.mul
              (continuousOn_id.add continuousOn_const))) fun t₁ ht₁ ↦
              (mul_pos two_pos (mul_pos hε (add_pos ht₁ ht₂))).ne')
        exact hw_cont.continuousOn.mul (h1.mul h2)
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t₁ ht₁
      have hnn : 0 ≤ weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y) := by
        have : 0 < t₁ := ht₁
        have := heatKernel_nonneg n (mul_pos hε (add_pos ht₁ ht₂)) (z - y)
        dsimp only [weight]; positivity
      rw [Real.norm_of_nonneg hnn]
      dsimp only [weight]; simp only [one_mul]
      calc (n.factorial : ℝ)⁻¹ * t₁ ^ n * Real.exp (-t₁) * dHeatKern n (ε * (t₁ + t₂)) (z - y)
          ≤ (n.factorial : ℝ)⁻¹ * t₁ ^ n * Real.exp (-t₁) * (2 * Real.pi * (ε * t₂))⁻¹ ^ n :=
            mul_le_mul_of_nonneg_left (hhk_le_t₂ ht₁ ht₂) (by have : 0 < t₁ := ht₁; positivity)
        _ = (n.factorial : ℝ)⁻¹ * (2 * Real.pi * (ε * t₂))⁻¹ ^ n * (t₁ ^ n * Real.exp (-t₁)) := by
            ring
  have hcut_int (t₂ : ℝ) (ht₂ : 0 < t₂) :
      IntegrableOn (fun t₁ : ℝ ↦ weight t₁ * ∫ x : CoordinateSpace (2 * n),
        χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y))
        (Ioi (0 : ℝ)) volume := by
    refine (hfull_int t₂ ht₂).mono' ?_ ?_
    · have hmeas_x : AEStronglyMeasurable
          (fun p : ℝ × CoordinateSpace (2 * n) ↦
            χ p.2 ^ 2 * dHeatKern n (ε * p.1) (p.2 - z) * dHeatKern n (ε * t₂) (p.2 - y))
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (CoordinateSpace (2 * n)))) := by
        have hc : ContinuousOn
            (fun p : ℝ × CoordinateSpace (2 * n) ↦
              χ p.2 ^ 2 * dHeatKern n (ε * p.1) (p.2 - z) * dHeatKern n (ε * t₂) (p.2 - y))
            (Ioi (0 : ℝ) ×ˢ Set.univ) := by
          have hhk_1 : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
              dHeatKern n (ε * p.1) (p.2 - z)) (Ioi (0 : ℝ) ×ˢ Set.univ) := by
            simp_rw [dHeatKern_apply]
            have h1 : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
                (2 * Real.pi * (ε * p.1))⁻¹ ^ n) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
              ((continuousOn_const.mul (continuousOn_const.mul continuousOn_fst)).inv₀
                fun _ (hp : _ ∈ Ioi (0 : ℝ) ×ˢ (Set.univ : Set (CoordinateSpace (2 * n)))) ↦
                  (mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hε hp.1)).ne').pow n
            have h2 : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦
                Real.exp (-‖p.2 - z‖ ^ 2 / (2 * (ε * p.1)))) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
              Real.continuous_exp.comp_continuousOn
                ((((continuous_snd.sub continuous_const).norm.pow 2).neg.continuousOn).div
                  (continuousOn_const.mul (continuousOn_const.mul continuousOn_fst)) fun p hp ↦
                  (mul_pos two_pos (mul_pos hε hp.1)).ne')
            exact h1.mul h2
          exact (((hχ_cont.comp continuous_snd).pow 2).continuousOn.mul hhk_1).mul
            ((hhk_cont_x _ y).comp continuous_snd).continuousOn
        have heq : (volume.restrict (Ioi (0 : ℝ))).prod
              (volume : Measure (CoordinateSpace (2 * n))) =
            (volume.prod (volume : Measure (CoordinateSpace (2 * n)))).restrict
              (Ioi (0 : ℝ) ×ˢ Set.univ) := by
          conv_lhs =>
            rhs; rw [← Measure.restrict_univ (μ := (volume : Measure (CoordinateSpace _)))]
          rw [Measure.prod_restrict]
        rw [heq]
        exact hc.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
      exact hw_cont.aestronglyMeasurable.mul hmeas_x.integral_prod_right'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t₁ ht₁
      have hnn : 0 ≤ weight t₁ * ∫ x : CoordinateSpace (2 * n),
          χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y) := by
        refine mul_nonneg (by have : 0 < t₁ := ht₁; dsimp only [weight]; positivity)
          (integral_nonneg fun x ↦ ?_)
        have := heatKernel_nonneg n (mul_pos hε ht₁) (x - z)
        have := heatKernel_nonneg n (mul_pos hε ht₂) (x - y)
        positivity
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (hinner_diff ht₁ ht₂).1)
        (by have : 0 < t₁ := ht₁; dsimp only [weight]; positivity)
  have ht₂_diff (t₂ : ℝ) (ht₂ : 0 < t₂) :
      0 ≤ (∫ t₁ in Ioi (0 : ℝ), weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y)) -
          (∫ t₁ in Ioi (0 : ℝ), weight t₁ * ∫ x : CoordinateSpace (2 * n),
            χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y)) ∧
      (∫ t₁ in Ioi (0 : ℝ), weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y)) -
          (∫ t₁ in Ioi (0 : ℝ), weight t₁ * ∫ x : CoordinateSpace (2 * n),
            χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y)) ≤
        C * ε ^ 2 := by
    rw [← integral_sub (hfull_int t₂ ht₂) (hcut_int t₂ ht₂)]
    refine ⟨setIntegral_nonneg measurableSet_Ioi fun t₁ ht₁ ↦ ?_, ?_⟩
    · rw [← mul_sub]
      exact mul_nonneg (by have : 0 < t₁ := ht₁; dsimp only [weight]; positivity)
        (hinner_diff ht₁ ht₂).1
    · refine (setIntegral_mono_on ((hfull_int t₂ ht₂).sub (hcut_int t₂ ht₂)) ?_
        measurableSet_Ioi fun t₁ ht₁ ↦ ?_).trans (hC hε hε1)
      · have hdom : IntegrableOn (fun t₁ : ℝ ↦
            ((n.factorial : ℝ)⁻¹ * (2 * Real.pi * ε)⁻¹ ^ n) * Real.exp (-(1 * t₁)))
            (Ioi (0 : ℝ)) volume := (integrableOn_exp_neg_mul_Ioi one_pos).const_mul _
        refine hdom.mono' ?_ ?_
        · have h1 : ContinuousOn (fun t₁ : ℝ ↦ (2 * Real.pi * (ε * t₁))⁻¹ ^ n) (Ioi 0) :=
            ((continuousOn_const.mul (continuousOn_const.mul continuousOn_id)).inv₀
              fun _ (ht₁ : _ ∈ Ioi (0 : ℝ)) ↦
                (mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hε ht₁)).ne').pow n
          have h2 : ContinuousOn (fun t₁ : ℝ ↦ Real.exp (-r ^ 2 / (2 * (ε * t₁)))) (Ioi 0) :=
            Real.continuous_exp.comp_continuousOn
              (continuousOn_const.div (continuousOn_const.mul
                (continuousOn_const.mul continuousOn_id)) fun t₁ ht₁ ↦
                (mul_pos two_pos (mul_pos hε ht₁)).ne')
          exact (hw_cont.continuousOn.mul (h1.mul h2)).aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t₁ ht₁
          have ht₁_pos : 0 < t₁ := ht₁
          rw [Real.norm_of_nonneg (by positivity)]
          have hexp1 : Real.exp (-r ^ 2 / (2 * (ε * t₁))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          have hpow : t₁ ^ n * (2 * Real.pi * (ε * t₁))⁻¹ ^ n = (2 * Real.pi * ε)⁻¹ ^ n := by
            rw [inv_pow, inv_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
            field_simp [ht₁_pos.ne', hε.ne', Real.pi_pos.ne']
          calc ((n.factorial : ℝ)⁻¹ * t₁ ^ n * Real.exp (-t₁)) *
                ((2 * Real.pi * (ε * t₁))⁻¹ ^ n * Real.exp (-r ^ 2 / (2 * (ε * t₁))))
              ≤ ((n.factorial : ℝ)⁻¹ * t₁ ^ n * Real.exp (-t₁)) *
                ((2 * Real.pi * (ε * t₁))⁻¹ ^ n * 1) := by gcongr
            _ = (n.factorial : ℝ)⁻¹ * (t₁ ^ n * (2 * Real.pi * (ε * t₁))⁻¹ ^ n) *
                  Real.exp (-t₁) := by ring
            _ = ((n.factorial : ℝ)⁻¹ * (2 * Real.pi * ε)⁻¹ ^ n) * Real.exp (-(1 * t₁)) := by
                rw [hpow, one_mul]
      · dsimp only [Pi.sub_apply]; rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (hinner_diff ht₁ ht₂).2
          (by have : 0 < t₁ := ht₁; dsimp only [weight]; positivity)
  have houter_full : IntegrableOn (fun t₂ : ℝ ↦ weight t₂ *
      ∫ t₁ in Ioi (0 : ℝ), weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y))
      (Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t₂ : ℝ ↦
        ((n.factorial : ℝ)⁻¹ * (2 * Real.pi * ε)⁻¹ ^ n) * Real.exp (-(1 * t₂)))
        (Ioi (0 : ℝ)) volume := (integrableOn_exp_neg_mul_Ioi one_pos).const_mul _
    refine hdom.mono' (hw_cont.aestronglyMeasurable.mul hmeas_full_pair.integral_prod_right') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t₂ ht₂
    have ht₂_pos : 0 < t₂ := ht₂
    have hnn : 0 ≤ weight t₂ *
        ∫ t₁ in Ioi (0 : ℝ), weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y) := by
      refine mul_nonneg (by dsimp only [weight]; positivity)
        (setIntegral_nonneg measurableSet_Ioi fun t₁ ht₁ ↦ ?_)
      have : 0 < t₁ := ht₁
      have := heatKernel_nonneg n (mul_pos hε (add_pos ht₁ ht₂_pos)) (z - y)
      dsimp only [weight]; positivity
    rw [Real.norm_of_nonneg hnn]
    have hbound_t₁ :
        (∫ t₁ in Ioi (0 : ℝ), weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y)) ≤
        (2 * Real.pi * (ε * t₂))⁻¹ ^ n := by
      calc (∫ t₁ in Ioi (0 : ℝ), weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y))
          ≤ ∫ t₁ in Ioi (0 : ℝ),
              ((n.factorial : ℝ)⁻¹ * (2 * Real.pi * (ε * t₂))⁻¹ ^ n) *
                (t₁ ^ n * Real.exp (-(1 * t₁))) := by
            refine setIntegral_mono_on (hfull_int t₂ ht₂_pos)
              ((integrableOn_pow_mul_exp_neg_mul_Ioi n one_pos).const_mul _)
              measurableSet_Ioi fun t₁ ht₁ ↦ ?_
            dsimp only [weight]; simp only [one_mul]
            calc (n.factorial : ℝ)⁻¹ * t₁ ^ n * Real.exp (-t₁) *
                  dHeatKern n (ε * (t₁ + t₂)) (z - y)
                ≤ (n.factorial : ℝ)⁻¹ * t₁ ^ n * Real.exp (-t₁) * (2 * Real.pi * (ε * t₂))⁻¹ ^ n :=
                  mul_le_mul_of_nonneg_left (hhk_le_t₂ ht₁ ht₂_pos)
                    (by have : 0 < t₁ := ht₁; positivity)
              _ = (n.factorial : ℝ)⁻¹ * (2 * Real.pi * (ε * t₂))⁻¹ ^ n *
                    (t₁ ^ n * Real.exp (-t₁)) := by ring
        _ = (2 * Real.pi * (ε * t₂))⁻¹ ^ n := by
            rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi n one_pos]
            have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            simp only [one_pow, div_one]; field_simp
    have hpow : t₂ ^ n * (2 * Real.pi * (ε * t₂))⁻¹ ^ n = (2 * Real.pi * ε)⁻¹ ^ n := by
      rw [inv_pow, inv_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      field_simp [ht₂_pos.ne', hε.ne', Real.pi_pos.ne']
    calc weight t₂ * (∫ t₁ in Ioi (0 : ℝ), weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y))
        ≤ weight t₂ * (2 * Real.pi * (ε * t₂))⁻¹ ^ n :=
          mul_le_mul_of_nonneg_left hbound_t₁ (by dsimp only [weight]; positivity)
      _ = (n.factorial : ℝ)⁻¹ * (t₂ ^ n * (2 * Real.pi * (ε * t₂))⁻¹ ^ n) * Real.exp (-t₂) := by
          dsimp only [weight]; ring
      _ = ((n.factorial : ℝ)⁻¹ * (2 * Real.pi * ε)⁻¹ ^ n) * Real.exp (-(1 * t₂)) := by
          rw [hpow, one_mul]
  have houter_cut : IntegrableOn (fun t₂ : ℝ ↦ weight t₂ *
      ∫ t₁ in Ioi (0 : ℝ), weight t₁ * ∫ x : CoordinateSpace (2 * n),
        χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y))
      (Ioi (0 : ℝ)) volume := by
    refine houter_full.mono'
      (hw_cont.aestronglyMeasurable.mul hmeas_cut_pair.integral_prod_right') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t₂ ht₂
    have hnn : 0 ≤ weight t₂ *
        ∫ t₁ in Ioi (0 : ℝ), weight t₁ * ∫ x : CoordinateSpace (2 * n),
          χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y) := by
      refine mul_nonneg (by have : 0 < t₂ := ht₂; dsimp only [weight]; positivity)
        (setIntegral_nonneg measurableSet_Ioi fun t₁ ht₁ ↦ ?_)
      refine mul_nonneg (by have : 0 < t₁ := ht₁; dsimp only [weight]; positivity)
        (integral_nonneg fun x ↦ ?_)
      have := heatKernel_nonneg n (mul_pos hε ht₁) (x - z)
      have := heatKernel_nonneg n (mul_pos hε ht₂) (x - y); positivity
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (ht₂_diff t₂ ht₂).1)
      (by have : 0 < t₂ := ht₂; dsimp only [weight]; positivity)
  rw [← double_integral_heatKernel_eq_scaledBesselKernel n hε (z - y)]
  have hsymm_double :
      (∫ t₁ in Ioi (0 : ℝ), ∫ t₂ in Ioi (0 : ℝ),
        ((n.factorial : ℝ)⁻¹ * t₁ ^ n * Real.exp (-t₁)) *
          ((n.factorial : ℝ)⁻¹ * t₂ ^ n * Real.exp (-t₂)) *
            dHeatKern n (ε * (t₁ + t₂)) (z - y)) =
      ∫ t₂ in Ioi (0 : ℝ), weight t₂ *
        ∫ t₁ in Ioi (0 : ℝ), weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t₂ _ ↦ ?_
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t₁ _ ↦ ?_
    dsimp only [weight]; rw [add_comm t₁ t₂, mul_assoc]
  rw [hsymm_double, abs_sub_comm, ← integral_sub houter_full houter_cut]
  have hdiff_nn : 0 ≤ ∫ t₂ in Ioi (0 : ℝ),
      (weight t₂ * (∫ t₁ in Ioi (0 : ℝ), weight t₁ * dHeatKern n (ε * (t₁ + t₂)) (z - y)) -
        weight t₂ * (∫ t₁ in Ioi (0 : ℝ), weight t₁ * ∫ x : CoordinateSpace (2 * n),
          χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y))) :=
    setIntegral_nonneg measurableSet_Ioi fun t₂ ht₂ ↦ by
      rw [← mul_sub]
      exact mul_nonneg (by have : 0 < t₂ := ht₂; dsimp only [weight]; positivity)
        (ht₂_diff t₂ ht₂).1
  rw [abs_of_nonneg hdiff_nn]
  have hw_dom : IntegrableOn (fun t₂ : ℝ ↦
      ((n.factorial : ℝ)⁻¹ * (C * ε ^ 2)) * (t₂ ^ n * Real.exp (-(1 * t₂))))
      (Ioi (0 : ℝ)) volume := (integrableOn_pow_mul_exp_neg_mul_Ioi n one_pos).const_mul _
  calc (∫ t₂ in Ioi (0 : ℝ),
          (weight t₂ * (∫ t₁ in Ioi (0 : ℝ), weight t₁ *
            dHeatKern n (ε * (t₁ + t₂)) (z - y)) -
          weight t₂ * (∫ t₁ in Ioi (0 : ℝ), weight t₁ * ∫ x : CoordinateSpace (2 * n),
            χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y))))
      ≤ ∫ t₂ in Ioi (0 : ℝ),
          ((n.factorial : ℝ)⁻¹ * (C * ε ^ 2)) * (t₂ ^ n * Real.exp (-(1 * t₂))) := by
        refine setIntegral_mono_on (houter_full.sub houter_cut) hw_dom measurableSet_Ioi
          fun t₂ ht₂ ↦ ?_
        rw [← mul_sub]
        have hle := mul_le_mul_of_nonneg_left (ht₂_diff t₂ ht₂).2
          (show 0 ≤ weight t₂ by have : 0 < t₂ := ht₂; dsimp only [weight]; positivity)
        refine hle.trans_eq ?_; dsimp only [weight]; simp only [one_mul]; ring
    _ = C * ε ^ 2 := by
        rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi n one_pos]
        have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        simp only [one_pow, div_one]; field_simp
end HeatDecay
end TauCeti
