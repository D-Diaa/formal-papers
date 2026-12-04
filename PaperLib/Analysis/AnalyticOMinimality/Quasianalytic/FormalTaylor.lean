/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.Algebra
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Multivariate Smooth Partial-Derivative Calculus and Formal Taylor Homomorphism

Develops smooth multivariate partial-derivative calculus (`Real.partialDeriv`,
`Real.iteratedPartialDeriv`) on open sets, proves that `Real.formalTaylorAt` is a ring
homomorphism compatible with smooth composition via `MvPowerSeries.subst`, and connects
`Real.formalTaylorAt 0` to `Real.IsQuasianalyticClass`.

## Main declarations

* `Real.contDiffOn_partialDeriv`, `Real.partialDeriv_comm_of_contDiffOn`,
  `Real.iteratedPartialDeriv_partialDeriv_of_contDiffOn`, `Real.partialDeriv_comp_at`:
  smooth multivariate partial-derivative calculus on open sets.
* `Real.coeff_formalTaylorAt_partialDeriv`, `Real.formalTaylorAt_add`, `Real.formalTaylorAt_mul`,
  `Real.formalTaylorAt_zero_comp`: ring homomorphism and composition laws for
  `Real.formalTaylorAt`.
* `Real.IsQuasianalyticClass.formalTaylorAt_zero_eq_zero_iff`,
  `Real.IsQuasianalyticClass.formalTaylorAt_zero_congr_of_eqOn`,
  `Real.IsQuasianalyticClass.formalTaylorAt_zero_comp_map`: quasianalytic Taylor bridges.
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-! ### 1. Smooth partial-derivative calculus on open sets -/

private lemma hasDerivAt_update_self {n : ℕ} (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  have heq : (fun s : ℝ ↦ Function.update x i s) =
      fun s : ℝ ↦ Function.update x i 0 + s • Pi.single i (1 : ℝ) := by
    ext s j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add
    (Function.update x i 0)

/-- Congruence of `Real.partialDeriv` for functions agreeing on an open set. -/
theorem partialDeriv_congr_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (i : Fin n) {f g : (Fin n → ℝ) → ℝ} (hfg : Set.EqOn f g U) :
    Set.EqOn (Real.partialDeriv i f) (Real.partialDeriv i g) U := by
  intro x hx
  have hev : (fun t : ℝ ↦ f (Function.update x i t)) =ᶠ[nhds (x i)]
      (fun t : ℝ ↦ g (Function.update x i t)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ Function.update x i t) (x i) :=
      (hasDerivAt_update_self i x (x i)).continuousAt
    have hmem : (fun t : ℝ ↦ Function.update x i t) (x i) ∈ U := by
      simpa [Function.update_eq_self] using hx
    filter_upwards [hcont.preimage_mem_nhds (hU.mem_nhds hmem)] with t ht
    exact hfg ht
  exact hev.deriv_eq

/-- Partial derivatives of a smooth function on an open set `U` are smooth on `U`. -/
theorem contDiffOn_partialDeriv {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (i : Fin n) {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ⊤ f U) :
    ContDiffOn ℝ ⊤ (Real.partialDeriv i f) U := by
  let ev : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  have hfd : ContDiffOn ℝ ⊤ (fun y ↦ ev (fderiv ℝ f y)) U :=
    ev.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hU (by simp))
  refine hfd.congr fun y hy ↦ ?_
  have hdiff : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  exact Real.partialDeriv_eq_fderiv_single i hdiff

/-- Iterated partial derivatives along a single coordinate preserve smoothness on open sets. -/
theorem contDiffOn_iterate_partialDeriv {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (i : Fin n) (r : ℕ) {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ⊤ f U) :
    ContDiffOn ℝ ⊤ ((Real.partialDeriv i)^[r] f) U := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_partialDeriv hU i ih

/-- Congruence of iterated single-coordinate partial derivatives on open sets. -/
theorem iterate_partialDeriv_congr_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (i : Fin n) (r : ℕ) {f g : (Fin n → ℝ) → ℝ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((Real.partialDeriv i)^[r] f) ((Real.partialDeriv i)^[r] g) U := by
  induction r with
  | zero => exact hfg
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact partialDeriv_congr_of_isOpen hU i ih

private lemma foldl_partialDeriv_congr_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (l : List (Fin n)) (m : Fin n →₀ ℕ) {f g : (Fin n → ℝ) → ℝ} (hfg : Set.EqOn f g U) :
    Set.EqOn (l.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) f)
      (l.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) g) U := by
  induction l generalizing f g with
  | nil => exact hfg
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (iterate_partialDeriv_congr_of_isOpen hU a (m a) hfg)

/-- Congruence of `Real.iteratedPartialDeriv` on open sets. -/
theorem iteratedPartialDeriv_congr_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (m : Fin n →₀ ℕ) {f g : (Fin n → ℝ) → ℝ} (hfg : Set.EqOn f g U) :
    Set.EqOn (Real.iteratedPartialDeriv m f) (Real.iteratedPartialDeriv m g) U :=
  foldl_partialDeriv_congr_of_isOpen hU (List.finRange n) m hfg

/-- Congruence of `Real.formalTaylorAt` for functions agreeing on an open neighborhood of `a`. -/
theorem formalTaylorAt_congr_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {a : Fin n → ℝ} (ha : a ∈ U) {f g : (Fin n → ℝ) → ℝ} (hfg : Set.EqOn f g U) :
    Real.formalTaylorAt a f = Real.formalTaylorAt a g := by
  ext m
  simp only [Real.coeff_formalTaylorAt, iteratedPartialDeriv_congr_of_isOpen hU m hfg ha]

/-- Schwarz symmetry: mixed partial derivatives of a smooth function commute on an open set. -/
theorem partialDeriv_comm_of_contDiffOn {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (i j : Fin n) {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ⊤ f U) :
    Set.EqOn (Real.partialDeriv i (Real.partialDeriv j f))
      (Real.partialDeriv j (Real.partialDeriv i f)) U := by
  have hfd_cd : ContDiffOn ℝ ⊤ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have h2 : ∀ a b : Fin n, ∀ x ∈ U,
      Real.partialDeriv a (Real.partialDeriv b f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b x hx
    let ev : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hfd_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hev : Real.partialDeriv b f =ᶠ[nhds x] fun y ↦ ev (fderiv ℝ f y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact Real.partialDeriv_eq_fderiv_single b
        ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
    have hdiff_b : DifferentiableAt ℝ (Real.partialDeriv b f) x :=
      ((contDiffOn_partialDeriv hU b hf).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [Real.partialDeriv_eq_fderiv_single a hdiff_b, hev.fderiv_eq]
    have hcomp := (ev.hasFDerivAt.comp x hdiff_fd.hasFDerivAt).fderiv
    rw [show (fun y ↦ ev (fderiv ℝ f y)) = ev ∘ fderiv ℝ f from rfl, hcomp]
    rfl
  intro x hx
  rw [h2 i j x hx, h2 j i x hx]
  have hf_ev : ∀ᶠ y in nhds x, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hfd_at : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hfd_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  exact second_derivative_symmetric_of_eventually hf_ev hfd_at (Pi.single i 1) (Pi.single j 1)

private lemma iterate_partialDeriv_comm_of_contDiffOn {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (i j : Fin n) (r : ℕ) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ⊤ f U) :
    Set.EqOn ((Real.partialDeriv j)^[r] (Real.partialDeriv i f))
      (Real.partialDeriv i ((Real.partialDeriv j)^[r] f)) U := by
  induction r with
  | zero => exact Set.eqOn_refl _ _
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (partialDeriv_congr_of_isOpen hU j ih).trans
      (partialDeriv_comm_of_contDiffOn hU j i (contDiffOn_iterate_partialDeriv hU j r hf))

private lemma foldl_partialDeriv_partialDeriv_of_mem {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (i : Fin n) (m : Fin n →₀ ℕ) :
    ∀ (l : List (Fin n)), l.Nodup → i ∈ l → ∀ {f : (Fin n → ℝ) → ℝ},
      ContDiffOn ℝ ⊤ f U →
      Set.EqOn (l.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) (Real.partialDeriv i f))
        (l.foldl (fun h j ↦ (Real.partialDeriv j)^[(m + Finsupp.single i (1 : ℕ)) j] h) f) U
  | [], _, hi, _, _ => (List.not_mem_nil hi).elim
  | a :: t, hl, hi, f, hf => by
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons]
    by_cases hai : a = i
    · subst hai
      have hstep : (Real.partialDeriv a)^[m a] (Real.partialDeriv a f) =
          (Real.partialDeriv a)^[(m + Finsupp.single a (1 : ℕ)) a] f := by
        rw [Finsupp.add_apply, Finsupp.single_eq_same, Function.iterate_succ_apply]
      rw [hstep]
      have hfold : ∀ (s : List (Fin n)) (g : (Fin n → ℝ) → ℝ), a ∉ s →
          s.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) g =
            s.foldl (fun h j ↦ (Real.partialDeriv j)^[(m + Finsupp.single a (1 : ℕ)) j] h) g := by
        intro s g has
        induction s generalizing g with
        | nil => rfl
        | cons b s' ihs =>
          have hba : b ≠ a := fun h ↦ has (h ▸ List.mem_cons_self)
          have has' : a ∉ s' := fun h ↦ has (List.mem_cons_of_mem b h)
          simp only [List.foldl_cons, Finsupp.add_apply, Finsupp.single_eq_of_ne hba, add_zero]
          exact ihs _ has'
      rw [hfold t _ hl.1]
      exact Set.eqOn_refl _ _
    · have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      have hma : (m + Finsupp.single i (1 : ℕ)) a = m a := by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hai, add_zero]
      rw [hma]
      exact (foldl_partialDeriv_congr_of_isOpen hU t m
          (iterate_partialDeriv_comm_of_contDiffOn hU i a (m a) hf)).trans
        (foldl_partialDeriv_partialDeriv_of_mem hU i m t hl.2 hit
          (contDiffOn_iterate_partialDeriv hU a (m a) hf))

/-- For a smooth function on an open set `U`, `Real.partialDeriv i` shifts the multi-index of
`Real.iteratedPartialDeriv` by `Finsupp.single i 1`. -/
theorem iteratedPartialDeriv_partialDeriv_of_contDiffOn {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (i : Fin n) (m : Fin n →₀ ℕ) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ⊤ f U) :
    Set.EqOn (Real.iteratedPartialDeriv m (Real.partialDeriv i f))
      (Real.iteratedPartialDeriv (m + Finsupp.single i 1) f) U :=
  foldl_partialDeriv_partialDeriv_of_mem hU i m (List.finRange n)
    (List.nodup_finRange n) (List.mem_finRange i) hf

/-- `Real.partialDeriv` of a constant function vanishes everywhere. -/
theorem partialDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) :
    Real.partialDeriv i (fun _ : Fin n → ℝ ↦ c) = 0 := by
  ext x; simp [Real.partialDeriv_apply]

/-- `Real.partialDeriv` of the zero function vanishes everywhere. -/
theorem partialDeriv_zero_fun {n : ℕ} (i : Fin n) :
    Real.partialDeriv i (0 : (Fin n → ℝ) → ℝ) = 0 := by
  ext x; simp [Real.partialDeriv_apply]

/-- `Real.iteratedPartialDeriv` of the zero function vanishes everywhere. -/
theorem iteratedPartialDeriv_zero_fun {n : ℕ} (m : Fin n →₀ ℕ) :
    Real.iteratedPartialDeriv m (0 : (Fin n → ℝ) → ℝ) = 0 := by
  rw [Real.iteratedPartialDeriv_def]
  have hfold : ∀ (l : List (Fin n)),
      l.foldl (fun g j ↦ (Real.partialDeriv j)^[m j] g) (0 : (Fin n → ℝ) → ℝ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      have hiter : ∀ r : ℕ, (Real.partialDeriv a)^[r] (0 : (Fin n → ℝ) → ℝ) = 0 := by
        intro r
        induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply', ihr, partialDeriv_zero_fun]
      rw [hiter, ih]
  exact hfold (List.finRange n)

private lemma hasDerivAt_update_of_differentiableAt {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update x i t)) (Real.partialDeriv i f x) (x i) := by
  have h0 : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa only [Function.update_eq_self] using hf.hasFDerivAt
  have hd := h0.comp_hasDerivAt (x i) (hasDerivAt_update_self i x (x i))
  rwa [Real.partialDeriv_eq_fderiv_single i hf]

/-- Additivity of `Real.partialDeriv` at points of differentiability. -/
theorem partialDeriv_add_at {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    Real.partialDeriv i (fun y ↦ f y + g y) x =
      Real.partialDeriv i f x + Real.partialDeriv i g x :=
  ((hasDerivAt_update_of_differentiableAt i hf).fun_add
    (hasDerivAt_update_of_differentiableAt i hg)).deriv

/-- Scalar homogeneity of `Real.partialDeriv` at points of differentiability. -/
theorem partialDeriv_smul_at {n : ℕ} (i : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    Real.partialDeriv i (fun y ↦ c * f y) x = c * Real.partialDeriv i f x :=
  ((hasDerivAt_update_of_differentiableAt i hf).const_mul c).deriv

/-- Product rule for `Real.partialDeriv` at points of differentiability. -/
theorem partialDeriv_mul_at {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    Real.partialDeriv i (fun y ↦ f y * g y) x =
      Real.partialDeriv i f x * g x + f x * Real.partialDeriv i g x := by
  have h := (hasDerivAt_update_of_differentiableAt i hf).fun_mul
    (hasDerivAt_update_of_differentiableAt i hg)
  rw [Real.partialDeriv_apply]
  simpa only [Function.update_eq_self] using h.deriv

/-- Chain rule for `Real.partialDeriv` at points of differentiability. -/
theorem partialDeriv_comp_at {n k : ℕ} (i : Fin n) {f : (Fin k → ℝ) → ℝ}
    {ψ : (Fin n → ℝ) → (Fin k → ℝ)} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (ψ x)) (hψ : DifferentiableAt ℝ ψ x) :
    Real.partialDeriv i (f ∘ ψ) x =
      ∑ j : Fin k, Real.partialDeriv j f (ψ x) * Real.partialDeriv i (fun y ↦ ψ y j) x := by
  rw [Real.partialDeriv_eq_fderiv_single i (hf.comp x hψ), fderiv_comp x hf hψ,
    ContinuousLinearMap.comp_apply]
  have hv : fderiv ℝ ψ x (Pi.single i 1) =
      ∑ j : Fin k, Real.partialDeriv i (fun y ↦ ψ y j) x • Pi.single j (1 : ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hproj : DifferentiableAt ℝ (fun y ↦ ψ y j) x := (differentiableAt_pi.mp hψ) j
    rw [Real.partialDeriv_eq_fderiv_single i hproj]
    have hcomp := fderiv_comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).differentiableAt hψ
    have hfun : (fun y ↦ ψ y j) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j) ∘ ψ := rfl
    rw [hfun, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
    rfl
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, Real.partialDeriv_eq_fderiv_single j hf]

/-! ### 2. Formal Taylor algebra homomorphism and composition laws -/

/-- The formal Taylor series at `a` of `Real.partialDeriv i f` shifts coefficients by
`Finsupp.single i 1` with multiplicity factor `m i + 1`. -/
theorem coeff_formalTaylorAt_partialDeriv {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {a : Fin n → ℝ} (ha : a ∈ U) (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ⊤ f U) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (Real.formalTaylorAt a (Real.partialDeriv i f)) =
      ((m i + 1 : ℕ) : ℝ) *
        MvPowerSeries.coeff (m + Finsupp.single i 1) (Real.formalTaylorAt a f) := by
  rw [Real.coeff_formalTaylorAt, Real.coeff_formalTaylorAt,
    iteratedPartialDeriv_partialDeriv_of_contDiffOn hU i m hf ha, ← mul_assoc]
  congr 1
  have hprod : ∏ j : Fin n, (((m + Finsupp.single i (1 : ℕ)) j).factorial : ℝ) =
      ((m i + 1 : ℕ) : ℝ) * ∏ j : Fin n, ((m j).factorial : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero]
  rw [hprod, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),
    one_mul]

/-- The formal Taylor series of the zero function is `0`. -/
theorem formalTaylorAt_zero_fun {n : ℕ} (a : Fin n → ℝ) :
    Real.formalTaylorAt a (0 : (Fin n → ℝ) → ℝ) = 0 := by
  ext m
  simp [Real.coeff_formalTaylorAt, iteratedPartialDeriv_zero_fun]

/-- The formal Taylor series of a constant function is `MvPowerSeries.C c`. -/
theorem formalTaylorAt_const {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    Real.formalTaylorAt a (fun _ : Fin n → ℝ ↦ c) = MvPowerSeries.C c := by
  ext m
  by_cases hm : m = 0
  · subst hm
    simp [Real.coeff_formalTaylorAt, Real.iteratedPartialDeriv_zero]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, m i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm (Finsupp.ext fun j ↦ hall j)
    have hle : Finsupp.single i 1 ≤ m := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp; omega
      · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
    set m' := m - Finsupp.single i 1
    have hm_eq : m' + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
    have hconst : ContDiffOn ℝ ⊤ (fun _ : Fin n → ℝ ↦ c) Set.univ := contDiffOn_const
    have hstep := coeff_formalTaylorAt_partialDeriv isOpen_univ (Set.mem_univ a) i hconst m'
    rw [partialDeriv_const, formalTaylorAt_zero_fun, map_zero, hm_eq] at hstep
    have hne : ((m' i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h0 : MvPowerSeries.coeff m (Real.formalTaylorAt a (fun _ : Fin n → ℝ ↦ c)) = 0 :=
      (mul_eq_zero.mp hstep.symm).resolve_left hne
    rw [h0, MvPowerSeries.coeff_C, ite_eq_right hm]

private noncomputable def seriesPDeriv {n : ℕ} (i : Fin n) (P : MvPowerSeries (Fin n) ℝ) :
    MvPowerSeries (Fin n) ℝ :=
  fun m ↦ ((m i + 1 : ℕ) : ℝ) * MvPowerSeries.coeff (m + Finsupp.single i 1) P

private lemma coeff_seriesPDeriv {n : ℕ} (i : Fin n) (P : MvPowerSeries (Fin n) ℝ)
    (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (seriesPDeriv i P) =
      ((m i + 1 : ℕ) : ℝ) * MvPowerSeries.coeff (m + Finsupp.single i 1) P := rfl

private lemma seriesPDeriv_formalTaylorAt {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {a : Fin n → ℝ} (ha : a ∈ U) (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ⊤ f U) :
    Real.formalTaylorAt a (Real.partialDeriv i f) = seriesPDeriv i (Real.formalTaylorAt a f) := by
  ext m
  exact coeff_formalTaylorAt_partialDeriv hU ha i hf m

private lemma single_one_le_of_ne_zero {n : ℕ} {m : Fin n →₀ ℕ} {i : Fin n} (hi : m i ≠ 0) :
    Finsupp.single i 1 ≤ m := fun j ↦ by
  by_cases hji : j = i
  · subst hji; simp; omega
  · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _

private lemma coeff_mul_shift_eq_seriesPDeriv {n : ℕ} (i : Fin n)
    (P Q : MvPowerSeries (Fin n) ℝ) (m : Fin n →₀ ℕ) :
    ((m i + 1 : ℕ) : ℝ) * MvPowerSeries.coeff (m + Finsupp.single i 1) (P * Q) =
      MvPowerSeries.coeff m (seriesPDeriv i P * Q + P * seriesPDeriv i Q) := by
  rw [map_add, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
    Finset.mul_sum]
  have hsplit :
      ∑ x ∈ Finset.antidiagonal (m + Finsupp.single i 1),
        ((m i + 1 : ℕ) : ℝ) * (MvPowerSeries.coeff x.1 P * MvPowerSeries.coeff x.2 Q) =
      (∑ x ∈ Finset.antidiagonal (m + Finsupp.single i 1),
        (((x.1 : Fin n →₀ ℕ) i : ℕ) : ℝ) *
          (MvPowerSeries.coeff x.1 P * MvPowerSeries.coeff x.2 Q)) +
      (∑ x ∈ Finset.antidiagonal (m + Finsupp.single i 1),
        (((x.2 : Fin n →₀ ℕ) i : ℕ) : ℝ) *
          (MvPowerSeries.coeff x.1 P * MvPowerSeries.coeff x.2 Q)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum : x.1 i + x.2 i = m i + 1 := by
      have h := congrArg (fun g : Fin n →₀ ℕ ↦ g i) (Finset.mem_antidiagonal.mp hx)
      simpa using h
    rw [← add_mul, ← Nat.cast_add, hsum]
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij_ne_zero
      (fun (x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) _ _ ↦ (x.1 - Finsupp.single i 1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx hne
      have hxi : x.1 i ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hle := single_one_le_of_ne_zero hxi
      rw [Finset.mem_antidiagonal] at hx ⊢
      exact add_right_cancel (by rw [add_right_comm, tsub_add_cancel_of_le hle, hx])
    · intro x₁ _ hne₁ x₂ _ hne₂ heq
      have hle1 := single_one_le_of_ne_zero (i := i) (m := x₁.1) (fun h0 ↦ hne₁ (by simp [h0]))
      have hle2 := single_one_le_of_ne_zero (i := i) (m := x₂.1) (fun h0 ↦ hne₂ (by simp [h0]))
      rcases Prod.mk.inj heq with ⟨hfst, hsnd⟩
      ext1
      · rw [← tsub_add_cancel_of_le hle1, hfst, tsub_add_cancel_of_le hle2]
      · exact hsnd
    · intro y hy hne
      refine ⟨(y.1 + Finsupp.single i 1, y.2), ?_, ?_, ?_⟩
      · rw [Finset.mem_antidiagonal] at hy ⊢; rw [add_right_comm, hy]
      · intro h0
        apply hne
        rw [coeff_seriesPDeriv, mul_assoc]
        simpa [Finsupp.add_apply, Finsupp.single_eq_same] using h0
      · ext1
        · exact add_tsub_cancel_right y.1 (Finsupp.single i 1)
        · rfl
    · intro x _ hne
      have hxi : x.1 i ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hle := single_one_le_of_ne_zero hxi
      rw [coeff_seriesPDeriv, tsub_add_cancel_of_le hle, mul_assoc]
      have hnat : (x.1 - Finsupp.single i (1 : ℕ)) i + 1 = x.1 i := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [hnat]
  · refine Finset.sum_bij_ne_zero
      (fun (x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) _ _ ↦ (x.1, x.2 - Finsupp.single i 1)) ?_ ?_ ?_ ?_
    · intro x hx hne
      have hxi : x.2 i ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hle := single_one_le_of_ne_zero hxi
      rw [Finset.mem_antidiagonal] at hx ⊢
      exact add_right_cancel (by rw [add_assoc, tsub_add_cancel_of_le hle, hx])
    · intro x₁ _ hne₁ x₂ _ hne₂ heq
      have hle1 := single_one_le_of_ne_zero (i := i) (m := x₁.2) (fun h0 ↦ hne₁ (by simp [h0]))
      have hle2 := single_one_le_of_ne_zero (i := i) (m := x₂.2) (fun h0 ↦ hne₂ (by simp [h0]))
      rcases Prod.mk.inj heq with ⟨hfst, hsnd⟩
      ext1
      · exact hfst
      · rw [← tsub_add_cancel_of_le hle1, hsnd, tsub_add_cancel_of_le hle2]
    · intro y hy hne
      refine ⟨(y.1, y.2 + Finsupp.single i 1), ?_, ?_, ?_⟩
      · rw [Finset.mem_antidiagonal] at hy ⊢; rw [← add_assoc, hy]
      · intro h0
        apply hne
        rw [coeff_seriesPDeriv]
        have h0' : ((y.2 i + 1 : ℕ) : ℝ) *
            (MvPowerSeries.coeff y.1 P * MvPowerSeries.coeff (y.2 + Finsupp.single i 1) Q) = 0 := by
          simpa [Finsupp.add_apply, Finsupp.single_eq_same] using h0
        linarith [h0']
      · ext1
        · rfl
        · exact add_tsub_cancel_right y.2 (Finsupp.single i 1)
    · intro x _ hne
      have hxi : x.2 i ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hle := single_one_le_of_ne_zero hxi
      rw [coeff_seriesPDeriv, tsub_add_cancel_of_le hle]
      have hnat : (x.2 - Finsupp.single i (1 : ℕ)) i + 1 = x.2 i := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [hnat]
      ring

private lemma eq_zero_of_degree_eq_zero {n : ℕ} {m : Fin n →₀ ℕ} (hm : m.degree = 0) :
    m = 0 := by
  ext i
  have hsum : ∑ j ∈ m.support, m j = 0 := hm
  rw [Finset.sum_eq_zero_iff] at hsum
  by_cases hi : i ∈ m.support
  · exact hsum i hi
  · exact Finsupp.notMem_support_iff.mp hi

private lemma exists_sub_single_of_degree_succ {n d : ℕ} {m : Fin n →₀ ℕ}
    (hm : m.degree = d + 1) :
    ∃ (i : Fin n) (m' : Fin n →₀ ℕ), m' + Finsupp.single i 1 = m ∧ m'.degree = d := by
  have hm_ne : m ≠ 0 := fun h ↦ by simp [h] at hm
  obtain ⟨i, hi⟩ : ∃ i : Fin n, m i ≠ 0 := by
    by_contra hall; push Not at hall; exact hm_ne (Finsupp.ext hall)
  have hle := single_one_le_of_ne_zero hi
  refine ⟨i, m - Finsupp.single i 1, tsub_add_cancel_of_le hle, ?_⟩
  have hdeg := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single, hm] at hdeg
  omega

private lemma coeff_formalTaylorAt_add_of_deg {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {a : Fin n → ℝ} (ha : a ∈ U) :
    ∀ (d : ℕ) (m : Fin n →₀ ℕ), m.degree = d →
      ∀ {f g : (Fin n → ℝ) → ℝ}, ContDiffOn ℝ ⊤ f U → ContDiffOn ℝ ⊤ g U →
        MvPowerSeries.coeff m (Real.formalTaylorAt a (fun x ↦ f x + g x)) =
          MvPowerSeries.coeff m (Real.formalTaylorAt a f + Real.formalTaylorAt a g)
  | 0, m, hm, f, g, _, _ => by
    have hm0 : m = 0 := eq_zero_of_degree_eq_zero hm
    subst hm0
    simp only [map_add, Real.coeff_formalTaylorAt, Real.iteratedPartialDeriv_zero,
      Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one,
      inv_one, one_mul]
  | d + 1, m, hm, f, g, hf, hg => by
    obtain ⟨i, m', hm_eq, hm'_deg⟩ := exists_sub_single_of_degree_succ hm
    have hne : ((m' i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    apply mul_left_cancel₀ hne
    rw [← hm_eq, ← coeff_formalTaylorAt_partialDeriv hU ha i (hf.add hg) m']
    have heq : Set.EqOn (Real.partialDeriv i (fun x ↦ f x + g x))
        (fun x ↦ Real.partialDeriv i f x + Real.partialDeriv i g x) U := fun x hx ↦
      partialDeriv_add_at i ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
        ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    rw [formalTaylorAt_congr_of_isOpen hU ha heq,
      coeff_formalTaylorAt_add_of_deg hU ha d m' hm'_deg
        (contDiffOn_partialDeriv hU i hf) (contDiffOn_partialDeriv hU i hg),
      map_add, map_add, coeff_formalTaylorAt_partialDeriv hU ha i hf m',
      coeff_formalTaylorAt_partialDeriv hU ha i hg m', mul_add]

/-- Additivity of `Real.formalTaylorAt` for smooth functions on an open neighborhood of `a`. -/
theorem formalTaylorAt_add {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {a : Fin n → ℝ}
    (ha : a ∈ U) {f g : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ⊤ f U)
    (hg : ContDiffOn ℝ ⊤ g U) :
    Real.formalTaylorAt a (fun x ↦ f x + g x) =
      Real.formalTaylorAt a f + Real.formalTaylorAt a g := by
  ext m
  exact coeff_formalTaylorAt_add_of_deg hU ha m.degree m rfl hf hg

private lemma coeff_formalTaylorAt_smul_of_deg {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {a : Fin n → ℝ} (ha : a ∈ U) (c : ℝ) :
    ∀ (d : ℕ) (m : Fin n →₀ ℕ), m.degree = d →
      ∀ {f : (Fin n → ℝ) → ℝ}, ContDiffOn ℝ ⊤ f U →
        MvPowerSeries.coeff m (Real.formalTaylorAt a (fun x ↦ c * f x)) =
          c * MvPowerSeries.coeff m (Real.formalTaylorAt a f)
  | 0, m, hm, f, _ => by
    have hm0 : m = 0 := eq_zero_of_degree_eq_zero hm
    subst hm0
    simp only [Real.coeff_formalTaylorAt, Real.iteratedPartialDeriv_zero, Finsupp.coe_zero,
      Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, inv_one, one_mul]
  | d + 1, m, hm, f, hf => by
    obtain ⟨i, m', hm_eq, hm'_deg⟩ := exists_sub_single_of_degree_succ hm
    have hne : ((m' i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    apply mul_left_cancel₀ hne
    rw [← hm_eq, ← coeff_formalTaylorAt_partialDeriv hU ha i (contDiffOn_const.mul hf) m']
    have heq : Set.EqOn (Real.partialDeriv i (fun x ↦ c * f x))
        (fun x ↦ c * Real.partialDeriv i f x) U := fun x hx ↦
      partialDeriv_smul_at i c ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    rw [formalTaylorAt_congr_of_isOpen hU ha heq,
      coeff_formalTaylorAt_smul_of_deg hU ha c d m' hm'_deg (contDiffOn_partialDeriv hU i hf),
      coeff_formalTaylorAt_partialDeriv hU ha i hf m']
    ring

/-- Scalar homogeneity of `Real.formalTaylorAt` for smooth functions on an open set. -/
theorem formalTaylorAt_smul {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {a : Fin n → ℝ}
    (ha : a ∈ U) (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ⊤ f U) :
    Real.formalTaylorAt a (fun x ↦ c * f x) = c • Real.formalTaylorAt a f := by
  ext m
  rw [map_smul, smul_eq_mul]
  exact coeff_formalTaylorAt_smul_of_deg hU ha c m.degree m rfl hf

/-- Negation law for `Real.formalTaylorAt` of smooth functions. -/
theorem formalTaylorAt_neg {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {a : Fin n → ℝ}
    (ha : a ∈ U) {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ⊤ f U) :
    Real.formalTaylorAt a (fun x ↦ -f x) = -Real.formalTaylorAt a f := by
  have hfun : (fun x ↦ -f x) = fun x ↦ (-1 : ℝ) * f x := by ext x; ring
  rw [hfun, formalTaylorAt_smul hU ha (-1) hf, neg_one_smul]

/-- Subtraction law for `Real.formalTaylorAt` of smooth functions. -/
theorem formalTaylorAt_sub {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {a : Fin n → ℝ}
    (ha : a ∈ U) {f g : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ⊤ f U)
    (hg : ContDiffOn ℝ ⊤ g U) :
    Real.formalTaylorAt a (fun x ↦ f x - g x) =
      Real.formalTaylorAt a f - Real.formalTaylorAt a g := by
  have hfun : (fun x ↦ f x - g x) = fun x ↦ f x + (-g x) := by ext x; ring
  rw [hfun, formalTaylorAt_add hU ha hf hg.neg, formalTaylorAt_neg hU ha hg, sub_eq_add_neg]

private lemma coeff_formalTaylorAt_mul_of_deg {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {a : Fin n → ℝ} (ha : a ∈ U) :
    ∀ (d : ℕ) (m : Fin n →₀ ℕ), m.degree = d →
      ∀ {f g : (Fin n → ℝ) → ℝ}, ContDiffOn ℝ ⊤ f U → ContDiffOn ℝ ⊤ g U →
        MvPowerSeries.coeff m (Real.formalTaylorAt a (fun x ↦ f x * g x)) =
          MvPowerSeries.coeff m (Real.formalTaylorAt a f * Real.formalTaylorAt a g)
  | 0, m, hm, f, g, _, _ => by
    have hm0 : m = 0 := eq_zero_of_degree_eq_zero hm
    subst hm0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [Real.coeff_formalTaylorAt, Real.iteratedPartialDeriv_zero, Finsupp.coe_zero,
      Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, inv_one, one_mul]
  | d + 1, m, hm, f, g, hf, hg => by
    obtain ⟨i, m', hm_eq, hm'_deg⟩ := exists_sub_single_of_degree_succ hm
    have hne : ((m' i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    apply mul_left_cancel₀ hne
    rw [← hm_eq, ← coeff_formalTaylorAt_partialDeriv hU ha i (hf.mul hg) m',
      coeff_mul_shift_eq_seriesPDeriv i (Real.formalTaylorAt a f) (Real.formalTaylorAt a g) m']
    have heq : Set.EqOn (Real.partialDeriv i (fun x ↦ f x * g x))
        (fun x ↦ Real.partialDeriv i f x * g x + f x * Real.partialDeriv i g x) U := fun x hx ↦
      partialDeriv_mul_at i ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
        ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    have hfi := contDiffOn_partialDeriv hU i hf
    have hgi := contDiffOn_partialDeriv hU i hg
    rw [formalTaylorAt_congr_of_isOpen hU ha heq,
      formalTaylorAt_add hU ha (hfi.mul hg) (hf.mul hgi), map_add, map_add,
      coeff_formalTaylorAt_mul_of_deg hU ha d m' hm'_deg hfi hg,
      coeff_formalTaylorAt_mul_of_deg hU ha d m' hm'_deg hf hgi,
      seriesPDeriv_formalTaylorAt hU ha i hf, seriesPDeriv_formalTaylorAt hU ha i hg]

/-- Multiplicativity of `Real.formalTaylorAt` for smooth functions on an open set. -/
theorem formalTaylorAt_mul {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {a : Fin n → ℝ}
    (ha : a ∈ U) {f g : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ⊤ f U)
    (hg : ContDiffOn ℝ ⊤ g U) :
    Real.formalTaylorAt a (fun x ↦ f x * g x) =
      Real.formalTaylorAt a f * Real.formalTaylorAt a g := by
  ext m
  exact coeff_formalTaylorAt_mul_of_deg hU ha m.degree m rfl hf hg

/-- Finite-sum additivity of `Real.formalTaylorAt` for smooth functions. -/
theorem formalTaylorAt_finset_sum {n : ℕ} {ι : Type*} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {a : Fin n → ℝ} (ha : a ∈ U) (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ j ∈ s, ContDiffOn ℝ ⊤ (f j) U) :
    Real.formalTaylorAt a (fun x ↦ ∑ j ∈ s, f j x) =
      ∑ j ∈ s, Real.formalTaylorAt a (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change Real.formalTaylorAt a (0 : (Fin n → ℝ) → ℝ) = 0
    exact formalTaylorAt_zero_fun a
  | @insert j t hjt ih =>
    have hfun : (fun x ↦ ∑ k ∈ insert j t, f k x) =
        fun x ↦ f j x + ∑ k ∈ t, f k x := by
      ext x; exact Finset.sum_insert hjt
    have ht_cd : ContDiffOn ℝ ⊤ (fun x ↦ ∑ k ∈ t, f k x) U :=
      ContDiffOn.sum fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [hfun, Finset.sum_insert hjt,
      formalTaylorAt_add hU ha (hf j (Finset.mem_insert_self j t)) ht_cd,
      ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))]

/-- Power rule for `Real.formalTaylorAt` of smooth functions. -/
theorem formalTaylorAt_pow {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {a : Fin n → ℝ}
    (ha : a ∈ U) {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ⊤ f U) (k : ℕ) :
    Real.formalTaylorAt a (fun x ↦ (f x) ^ k) = (Real.formalTaylorAt a f) ^ k := by
  induction k with
  | zero =>
    simpa only [pow_zero, map_one] using formalTaylorAt_const a (1 : ℝ)
  | succ k ih =>
    have hfun : (fun x ↦ (f x) ^ (k + 1)) = fun x ↦ (f x) ^ k * f x := by
      ext x; rw [pow_succ]
    rw [hfun, pow_succ, formalTaylorAt_mul hU ha (hf.pow k) hf, ih]

/-- Finite-product multiplicativity of `Real.formalTaylorAt` for smooth functions. -/
theorem formalTaylorAt_finset_prod {n : ℕ} {ι : Type*} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {a : Fin n → ℝ} (ha : a ∈ U) (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ j ∈ s, ContDiffOn ℝ ⊤ (f j) U) :
    Real.formalTaylorAt a (fun x ↦ ∏ j ∈ s, f j x) =
      ∏ j ∈ s, Real.formalTaylorAt a (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, map_one] using formalTaylorAt_const a (1 : ℝ)
  | @insert j t hjt ih =>
    have hfun : (fun x ↦ ∏ k ∈ insert j t, f k x) =
        fun x ↦ f j x * ∏ k ∈ t, f k x := by
      ext x; exact Finset.prod_insert hjt
    have ht_cd : ContDiffOn ℝ ⊤ (fun x ↦ ∏ k ∈ t, f k x) U :=
      contDiffOn_prod fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [hfun, Finset.prod_insert hjt,
      formalTaylorAt_mul hU ha (hf j (Finset.mem_insert_self j t)) ht_cd,
      ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))]

/-- Formal Taylor series of a coordinate projection at `0` is `MvPowerSeries.X i`. -/
theorem formalTaylorAt_zero_coord {n : ℕ} (i : Fin n) :
    Real.formalTaylorAt 0 (fun x : Fin n → ℝ ↦ x i) = MvPowerSeries.X i := by
  have h := Real.formalTaylorAt_zero_mvPolynomial (MvPolynomial.X (R := ℝ) i)
  simpa only [MvPolynomial.eval_X, MvPolynomial.coe_X] using h

/-- Formal Taylor series of a monomial function at `0` is `MvPowerSeries.monomial α 1`. -/
theorem formalTaylorAt_zero_monomial {n : ℕ} (α : Fin n →₀ ℕ) :
    Real.formalTaylorAt 0 (fun x : Fin n → ℝ ↦ ∏ i : Fin n, (x i) ^ (α i)) =
      MvPowerSeries.monomial α (1 : ℝ) := by
  have h := Real.formalTaylorAt_zero_mvPolynomial (MvPolynomial.monomial α (1 : ℝ))
  have heval : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x (MvPolynomial.monomial α (1 : ℝ))) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, (x i) ^ (α i) := by
    ext x
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ α.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [heval, MvPolynomial.coe_monomial] at h
  exact h

private lemma formalTaylorAt_zero_comp_vanish {n k : ℕ} {U : Set (Fin n → ℝ)} {V : Set (Fin k → ℝ)}
    (hU : IsOpen U) (h0U : (0 : Fin n → ℝ) ∈ U) (hV : IsOpen V) (h0V : (0 : Fin k → ℝ) ∈ V)
    {ψ : (Fin n → ℝ) → (Fin k → ℝ)} (hψ : ContDiffOn ℝ ⊤ ψ U)
    (hψ0 : ψ 0 = 0) (hψV : ∀ x ∈ U, ψ x ∈ V) :
    ∀ (d : ℕ) {f : (Fin k → ℝ) → ℝ}, ContDiffOn ℝ ⊤ f V →
      (∀ μ : Fin k →₀ ℕ, μ.degree < d → MvPowerSeries.coeff μ (Real.formalTaylorAt 0 f) = 0) →
      ∀ m : Fin n →₀ ℕ, m.degree < d → MvPowerSeries.coeff m (Real.formalTaylorAt 0 (f ∘ ψ)) = 0
  | 0, _, _, _, m, hm => (Nat.not_lt_zero _ hm).elim
  | d + 1, f, hf, hvan, m, hm => by
    by_cases hm0 : m = 0
    · subst hm0
      have h0 := hvan 0 (Nat.zero_lt_succ d)
      simp only [Real.coeff_formalTaylorAt, Real.iteratedPartialDeriv_zero, Finsupp.coe_zero,
        Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, inv_one, one_mul]
        at h0 ⊢
      simpa only [Function.comp_apply, hψ0] using h0
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, m i ≠ 0 := by
        by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
      have hle := single_one_le_of_ne_zero hi
      set m' := m - Finsupp.single i 1
      have hm_eq : m' + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
      have hm'_lt : m'.degree < d := by
        have := congrArg Finsupp.degree hm_eq
        rw [map_add, Finsupp.degree_single] at this
        omega
      have hne : ((m' i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      apply mul_left_cancel₀ hne
      rw [mul_zero, ← hm_eq,
        ← coeff_formalTaylorAt_partialDeriv hU h0U i (hf.comp hψ hψV) m']
      have heq : Set.EqOn (Real.partialDeriv i (f ∘ ψ))
          (fun x ↦ ∑ j : Fin k,
            (Real.partialDeriv j f ∘ ψ) x * Real.partialDeriv i (fun y ↦ ψ y j) x) U := by
        intro x hx
        exact partialDeriv_comp_at i
          ((hf.contDiffAt (hV.mem_nhds (hψV x hx))).differentiableAt (by simp))
          ((hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      have hψj : ∀ j : Fin k, ContDiffOn ℝ ⊤ (fun y ↦ ψ y j) U := fun j ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).contDiff.comp_contDiffOn hψ
      rw [formalTaylorAt_congr_of_isOpen hU h0U heq,
        formalTaylorAt_finset_sum hU h0U Finset.univ _ (fun j _ ↦
          ((contDiffOn_partialDeriv hV j hf).comp hψ hψV).mul
            (contDiffOn_partialDeriv hU i (hψj j))),
        map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [formalTaylorAt_mul hU h0U ((contDiffOn_partialDeriv hV j hf).comp hψ hψV)
          (contDiffOn_partialDeriv hU i (hψj j)),
        MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hab_deg : ab.1.degree < d := by
        have hsum := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hab)
        rw [map_add] at hsum
        omega
      have hvan_j : ∀ μ : Fin k →₀ ℕ, μ.degree < d →
          MvPowerSeries.coeff μ (Real.formalTaylorAt 0 (Real.partialDeriv j f)) = 0 := by
        intro μ hμ
        rw [coeff_formalTaylorAt_partialDeriv hV h0V j hf μ, hvan (μ + Finsupp.single j 1)
          (by rw [map_add, Finsupp.degree_single]; omega), mul_zero]
      rw [formalTaylorAt_zero_comp_vanish hU h0U hV h0V hψ hψ0 hψV d
        (contDiffOn_partialDeriv hV j hf) hvan_j ab.1 hab_deg, zero_mul]

private lemma formalTaylorAt_zero_comp_mvPolynomial {n k : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (h0U : (0 : Fin n → ℝ) ∈ U) {ψ : (Fin n → ℝ) → (Fin k → ℝ)}
    (hψ : ContDiffOn ℝ ⊤ ψ U) (hψ0 : ψ 0 = 0) (P : MvPolynomial (Fin k) ℝ) :
    Real.formalTaylorAt 0 (fun x ↦ MvPolynomial.eval (ψ x) P) =
      MvPowerSeries.subst (fun j ↦ Real.formalTaylorAt 0 (fun x ↦ ψ x j)) P.toMvPowerSeries := by
  have ha0 : ∀ j : Fin k, (Real.formalTaylorAt 0 (fun x ↦ ψ x j)).constantCoeff = 0 := fun j ↦ by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Real.coeff_formalTaylorAt,
      Real.iteratedPartialDeriv_zero]
    simp [hψ0]
  have ha : MvPowerSeries.HasSubst (fun j ↦ Real.formalTaylorAt 0 (fun x ↦ ψ x j)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  have hψj : ∀ j : Fin k, ContDiffOn ℝ ⊤ (fun x ↦ ψ x j) U := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).contDiff.comp_contDiffOn hψ
  have hP_cd : ∀ Q : MvPolynomial (Fin k) ℝ,
      ContDiffOn ℝ ⊤ (fun x ↦ MvPolynomial.eval (ψ x) Q) U := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      simpa only [MvPolynomial.eval_C] using (contDiffOn_const : ContDiffOn ℝ ⊤ _ U)
    | add Q₁ Q₂ h₁ h₂ =>
      simpa only [map_add] using h₁.add h₂
    | mul_X Q j hQ =>
      simpa only [map_mul, MvPolynomial.eval_X] using hQ.mul (hψj j)
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C, MvPolynomial.coe_C, MvPowerSeries.subst_C]
    exact formalTaylorAt_const 0 c
  | add P₁ P₂ h₁ h₂ =>
    simp only [map_add, MvPolynomial.coe_add, MvPowerSeries.subst_add ha]
    rw [formalTaylorAt_add hU h0U (hP_cd P₁) (hP_cd P₂), h₁, h₂]
  | mul_X P j hP =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.coe_mul, MvPolynomial.coe_X,
      MvPowerSeries.subst_mul ha, MvPowerSeries.subst_X ha]
    rw [formalTaylorAt_mul hU h0U (hP_cd P) (hψj j), hP]

/-- **Composition law for formal Taylor series at `0`.** If `ψ` is smooth near `0` with `ψ 0 = 0`
and `f` is smooth near `0`, then `formalTaylorAt 0 (f ∘ ψ)` equals `MvPowerSeries.subst` of
`formalTaylorAt 0 (ψ_j)` into `formalTaylorAt 0 f`. -/
theorem formalTaylorAt_zero_comp {n k : ℕ} {U : Set (Fin n → ℝ)} {V : Set (Fin k → ℝ)}
    (hU : IsOpen U) (h0U : (0 : Fin n → ℝ) ∈ U) (hV : IsOpen V) (h0V : (0 : Fin k → ℝ) ∈ V)
    {ψ : (Fin n → ℝ) → (Fin k → ℝ)} (hψ : ContDiffOn ℝ ⊤ ψ U)
    (hψ0 : ψ 0 = 0) (hψV : ∀ x ∈ U, ψ x ∈ V)
    {f : (Fin k → ℝ) → ℝ} (hf : ContDiffOn ℝ ⊤ f V) :
    Real.formalTaylorAt 0 (f ∘ ψ) =
      MvPowerSeries.subst (fun j ↦ Real.formalTaylorAt 0 (fun x ↦ ψ x j))
        (Real.formalTaylorAt 0 f) := by
  have ha0 : ∀ j : Fin k, (Real.formalTaylorAt 0 (fun x ↦ ψ x j)).constantCoeff = 0 := fun j ↦ by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Real.coeff_formalTaylorAt,
      Real.iteratedPartialDeriv_zero]
    simp [hψ0]
  ext m
  set d := m.degree + 1
  have hmd : m.degree < d := Nat.lt_succ_self _
  set P : MvPolynomial (Fin k) ℝ := (Real.formalTaylorAt 0 f).truncTotal d
  have hP_cd : ContDiffOn ℝ ⊤ (fun y ↦ MvPolynomial.eval y P) V := by
    have hpoly : ∀ Q : MvPolynomial (Fin k) ℝ,
        ContDiffOn ℝ ⊤ (fun y ↦ MvPolynomial.eval y Q) V := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
        simpa only [MvPolynomial.eval_C] using (contDiffOn_const : ContDiffOn ℝ ⊤ _ V)
      | add Q₁ Q₂ h₁ h₂ => simpa only [map_add] using h₁.add h₂
      | mul_X Q j hQ =>
        have hxj : ContDiffOn ℝ ⊤ (fun y : Fin k → ℝ ↦ y j) V :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).contDiff.contDiffOn
        simpa only [map_mul, MvPolynomial.eval_X] using hQ.mul hxj
    exact hpoly P
  let r : (Fin k → ℝ) → ℝ := fun y ↦ f y - MvPolynomial.eval y P
  have hr_cd : ContDiffOn ℝ ⊤ r V := hf.sub hP_cd
  have hr_van : ∀ μ : Fin k →₀ ℕ, μ.degree < d →
      MvPowerSeries.coeff μ (Real.formalTaylorAt 0 r) = 0 := by
    intro μ hμ
    rw [formalTaylorAt_sub hV h0V hf hP_cd, map_sub, Real.formalTaylorAt_zero_mvPolynomial,
      MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hμ, sub_self]
  have hrm : MvPowerSeries.coeff m (Real.formalTaylorAt 0 (r ∘ ψ)) = 0 :=
    formalTaylorAt_zero_comp_vanish hU h0U hV h0V hψ hψ0 hψV d hr_cd hr_van m hmd
  have hdecomp : (f ∘ ψ) = fun x ↦ (fun y ↦ MvPolynomial.eval y P) (ψ x) + (r ∘ ψ) x := by
    ext x; dsimp only [Function.comp_apply, r]; ring
  have hPψ_cd : ContDiffOn ℝ ⊤ (fun x ↦ MvPolynomial.eval (ψ x) P) U :=
    hP_cd.comp hψ hψV
  have hstep1 : MvPowerSeries.coeff m (Real.formalTaylorAt 0 (f ∘ ψ)) =
      MvPowerSeries.coeff m
        (MvPowerSeries.subst (fun j ↦ Real.formalTaylorAt 0 (fun x ↦ ψ x j))
          P.toMvPowerSeries) := by
    rw [hdecomp, formalTaylorAt_add hU h0U hPψ_cd (hr_cd.comp hψ hψV), map_add,
      hrm, add_zero, formalTaylorAt_zero_comp_mvPolynomial hU h0U hψ hψ0 P]
  rw [hstep1]
  have htr_P : MvPowerSeries.truncTotal d P.toMvPowerSeries = P := by
    ext μ
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPolynomial.coeff_coe]
    by_cases hμ : μ.degree < d
    · rw [ite_eq_left hμ]
    · rw [ite_eq_right hμ, MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hμ)]
  have htr_eq : MvPowerSeries.truncTotal d
        (MvPowerSeries.subst (fun j ↦ Real.formalTaylorAt 0 (fun x ↦ ψ x j))
          P.toMvPowerSeries) =
      MvPowerSeries.truncTotal d
        (MvPowerSeries.subst (fun j ↦ Real.formalTaylorAt 0 (fun x ↦ ψ x j))
          (Real.formalTaylorAt 0 f)) := by
    rw [MvPowerSeries.truncTotal_subst ha0, MvPowerSeries.truncTotal_subst ha0, htr_P]
  have hcoeff := congrArg (fun Q : MvPolynomial (Fin n) ℝ ↦ Q.coeff m) htr_eq
  simpa only [MvPowerSeries.coeff_truncTotal _ hmd] using hcoeff

/-! ### 3. Quasianalytic formal Taylor bridges -/

namespace IsQuasianalyticClass

variable {C : Real.FunctionFamily}

/-- A function `f ∈ C n` has zero formal Taylor series at `0` iff it vanishes on `unitCube n`. -/
theorem formalTaylorAt_zero_eq_zero_iff (hC : IsQuasianalyticClass C) {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n) :
    Real.formalTaylorAt 0 f = 0 ↔ ∀ x ∈ Real.unitCube n, f x = 0 := by
  constructor
  · exact hC.quasianalytic (IsQuasianalyticClass.zero_mem_unitCube n) hf
  · intro hzero
    obtain ⟨U, hU, hsub, heq⟩ :=
      hC.exists_open_eqOn_of_eqOn_unitCube hf (hC.const n 0) hzero
    rw [formalTaylorAt_congr_of_isOpen hU (hsub (IsQuasianalyticClass.zero_mem_unitCube n)) heq]
    exact formalTaylorAt_zero_fun 0

/-- Two functions in `C n` agreeing on `unitCube n` have equal formal Taylor series at `0`. -/
theorem formalTaylorAt_zero_congr_of_eqOn (hC : IsQuasianalyticClass C) {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} (hf : f ∈ C n) (hg : g ∈ C n)
    (hfg : ∀ x ∈ Real.unitCube n, f x = g x) :
    Real.formalTaylorAt 0 f = Real.formalTaylorAt 0 g := by
  obtain ⟨U, hU, hsub, heq⟩ := hC.exists_open_eqOn_of_eqOn_unitCube hf hg hfg
  exact formalTaylorAt_congr_of_isOpen hU (hsub (IsQuasianalyticClass.zero_mem_unitCube n)) heq

/-- Formal Taylor series at `0` of `f ∘ ψ` for `f ∈ C k` and `ψ` a quasianalytic map fixing `0`. -/
theorem formalTaylorAt_zero_comp_map (hC : IsQuasianalyticClass C) {n k : ℕ}
    {f : (Fin k → ℝ) → ℝ} {ψ : (Fin n → ℝ) → (Fin k → ℝ)}
    (hf : f ∈ C k) (hψ : IsQuasianalyticMap C ψ) (hψ0 : ψ 0 = 0) :
    Real.formalTaylorAt 0 (f ∘ ψ) =
      MvPowerSeries.subst (fun j ↦ Real.formalTaylorAt 0 (fun x ↦ ψ x j))
        (Real.formalTaylorAt 0 f) := by
  obtain ⟨V, hV, hVsub, hfV⟩ := hC.smooth hf
  obtain ⟨U, hU, hUsub, hψU⟩ := hψ.smooth hC
  let U' : Set (Fin n → ℝ) := U ∩ ψ ⁻¹' V
  have hU'_open : IsOpen U' := hψU.continuousOn.isOpen_inter_preimage hU hV
  have h0U' : (0 : Fin n → ℝ) ∈ U' := by
    refine ⟨hUsub (IsQuasianalyticClass.zero_mem_unitCube n), ?_⟩
    change ψ 0 ∈ V
    rw [hψ0]
    exact hVsub (IsQuasianalyticClass.zero_mem_unitCube k)
  exact formalTaylorAt_zero_comp hU'_open h0U' hV (hVsub (IsQuasianalyticClass.zero_mem_unitCube k))
    (hψU.mono Set.inter_subset_left) hψ0 (fun _ hx ↦ hx.2) hfV

end IsQuasianalyticClass

end Real
