module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Segment Hadamard Formulae and Coordinatewise Fréchet Expansions on Product Spaces

This module establishes the fundamental-theorem-of-calculus form of Hadamard's lemma along affine
line segments `ρ ↦ (1 - ρ) • b + ρ • a` for `C¹` maps between real normed spaces, together with
coordinatewise partial Fréchet derivative identities and finite-product Hadamard expansions on
one-index and two-index finite product spaces `(ι → E)` and `(κ → ι → E)`.

## Main Results

- `ContinuousLinearMap.intervalIntegral_finset_sum`: linearity of the interval integral over
  arbitrary finite sums of interval-integrable functions.
- `ContinuousLinearMap.continuous_seg`: continuity of the affine line segment joining two vectors.
- `ContinuousLinearMap.contDiff_one_hadamard_ftc`: for a `C¹` map `Φ : E → F` into a real Banach
  space, the Fréchet derivative along the segment `ρ ↦ (1 - ρ) • b + ρ • a` is continuous and
  `Φ a - Φ b = (∫ ρ in (0 : ℝ)..1, fderiv ℝ Φ ((1 - ρ) • b + ρ • a)) (a - b)`.
- `ContinuousLinearMap.fderiv_update_eq`: coordinatewise partial Fréchet derivative via
  `Function.update` equals composition with `ContinuousLinearMap.single`.
- `ContinuousLinearMap.contDiff_one_hadamard_pi`: coordinatewise Hadamard expansion on finite
  product spaces `ι → E`.
- `ContinuousLinearMap.fderiv_update_pi_eq`: coordinatewise partial Fréchet derivative on
  two-index finite product spaces `κ → ι → E` via nested `Function.update`.
- `ContinuousLinearMap.contDiff_one_hadamard_pi_pi`: doubly indexed coordinatewise Hadamard
  expansion on `κ → ι → E`.
- `ContinuousLinearMap.contDiff_one_hadamard_pi_quadratic_witness`: concrete non-degenerate
  quadratic witness on `Fin 2 → ℝ`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ContinuousLinearMap

/-- Linearity of the interval integral over a finite sum of interval-integrable functions. -/
theorem intervalIntegral_finset_sum {ι F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure ℝ} {s : Finset ι} {f : ι → ℝ → F} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    ∫ ρ in a..b, ∑ i ∈ s, f i ρ ∂μ = ∑ i ∈ s, ∫ ρ in a..b, f i ρ ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hsum_int : IntervalIntegrable (fun ρ ↦ ∑ i ∈ s, f i ρ) μ a b := by
      have heq : (fun ρ ↦ ∑ i ∈ s, f i ρ) = ∑ i ∈ s, f i :=
        funext fun ρ ↦ (Finset.sum_apply ρ s f).symm
      rw [heq]
      exact IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hks]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Continuity of the affine line segment `ρ ↦ (1 - ρ) • b + ρ • a` joining `b` to `a`. -/
theorem continuous_seg {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    [Module ℝ E] [ContinuousSMul ℝ E] (a b : E) :
    Continuous (fun ρ : ℝ ↦ (1 - ρ) • b + ρ • a) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private lemma hasDerivAt_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (ρ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) • b + s • a) (a - b) ρ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • b) ((-1 : ℝ) • b) ρ :=
    ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).smul_const b |>.congr_deriv
      (by simp)
  have h2 : HasDerivAt (fun s : ℝ ↦ s • a) ((1 : ℝ) • a) ρ :=
    (hasDerivAt_id ρ).smul_const a
  exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])

/-- Hadamard's fundamental-theorem-of-calculus formula along the affine segment from `b` to `a`
for a `C¹` map into a real Banach space. -/
theorem contDiff_one_hadamard_ftc {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Φ : E → F}
    (hΦ : ContDiff ℝ 1 Φ) (a b : E) :
    Continuous (fun ρ : ℝ ↦ fderiv ℝ Φ ((1 - ρ) • b + ρ • a)) ∧
      Φ a - Φ b = (∫ ρ in (0 : ℝ)..1, fderiv ℝ Φ ((1 - ρ) • b + ρ • a)) (a - b) := by
  let γ : ℝ → E := fun ρ ↦ (1 - ρ) • b + ρ • a
  have hcont : Continuous (fun ρ : ℝ ↦ fderiv ℝ Φ (γ ρ)) :=
    (hΦ.continuous_fderiv one_ne_zero).comp (continuous_seg a b)
  refine ⟨hcont, ?_⟩
  have hderiv : ∀ ρ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Φ (γ s)) (fderiv ℝ Φ (γ ρ) (a - b)) ρ := fun ρ _ ↦
    (hΦ.differentiable_one (γ ρ)).hasFDerivAt.comp_hasDerivAt ρ (hasDerivAt_seg a b ρ)
  have hint : IntervalIntegrable (fun ρ ↦ fderiv ℝ Φ (γ ρ)) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hint_ev : IntervalIntegrable (fun ρ ↦ fderiv ℝ Φ (γ ρ) (a - b)) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ F (a - b)).continuous.comp hcont).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ev
  have hγ0 : γ 0 = b := by simp [γ]
  have hγ1 : γ 1 = a := by simp [γ]
  rw [hγ1, hγ0] at hftc
  rw [← hftc]
  simpa only [ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ F (a - b)).intervalIntegral_comp_comm hint

/-- Coordinatewise partial Fréchet derivative of a map on a finite product space `ι → E` obtained
by varying the `j`-th coordinate via `Function.update`. -/
theorem fderiv_update_eq {ι E F : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : (ι → E) → F} (x : ι → E) (j : ι) (hΦ : DifferentiableAt ℝ Φ x) :
    fderiv ℝ (fun u ↦ Φ (Function.update x j u)) (x j) =
      (fderiv ℝ Φ x).comp (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j) := by
  cases nonempty_fintype ι
  have h_eq : (fun u ↦ Function.update x j u) =
      fun u ↦ Function.update x j 0 + ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j u := by
    ext u i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hupd : HasFDerivAt (fun u ↦ Function.update x j u)
      (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j) (x j) := by
    rw [h_eq]
    exact (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j).hasFDerivAt.const_add
      (Function.update x j 0)
  have hf : HasFDerivAt Φ (fderiv ℝ Φ x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]
    exact hΦ.hasFDerivAt
  exact (hf.comp (x j) hupd).fderiv

/-- Coordinatewise Hadamard integral expansion for a `C¹` map on a finite product space `ι → E`
into a real Banach space. -/
theorem contDiff_one_hadamard_pi {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Φ : (ι → E) → F} (hΦ : ContDiff ℝ 1 Φ) (a b : ι → E) :
    (∀ j : ι,
        Continuous (fun ρ : ℝ ↦
          fderiv ℝ (fun u ↦ Φ (Function.update ((1 - ρ) • b + ρ • a) j u))
            (((1 - ρ) • b + ρ • a) j))) ∧
      Φ a - Φ b = ∑ j : ι,
        (∫ ρ in (0 : ℝ)..1,
          fderiv ℝ (fun u ↦ Φ (Function.update ((1 - ρ) • b + ρ • a) j u))
            (((1 - ρ) • b + ρ • a) j)) (a j - b j) := by
  let γ : ℝ → ι → E := fun ρ ↦ (1 - ρ) • b + ρ • a
  obtain ⟨hcont_full, hftc⟩ := contDiff_one_hadamard_ftc hΦ a b
  have hfun : ∀ (j : ι) (ρ : ℝ),
      fderiv ℝ (fun u ↦ Φ (Function.update (γ ρ) j u)) (γ ρ j) =
        (fderiv ℝ Φ (γ ρ)).comp (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j) :=
    fun j ρ ↦ fderiv_update_eq (γ ρ) j (hΦ.differentiable_one (γ ρ))
  have hcont : ∀ j : ι,
      Continuous (fun ρ : ℝ ↦ fderiv ℝ (fun u ↦ Φ (Function.update (γ ρ) j u)) (γ ρ j)) :=
    fun j ↦ by
      simp_rw [hfun j]
      exact (ContinuousLinearMap.precomp F
        (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j)).continuous.comp hcont_full
  refine ⟨hcont, ?_⟩
  have hsum_vec : a - b = ∑ j : ι, Pi.single j (a j - b j) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hftc, hsum_vec]
  have hint_full : IntervalIntegrable (fun ρ ↦ fderiv ℝ Φ (γ ρ)) volume 0 1 :=
    hcont_full.intervalIntegrable 0 1
  have happ := ((ContinuousLinearMap.apply ℝ F
    (∑ j : ι, Pi.single j (a j - b j))).intervalIntegral_comp_comm hint_full).symm
  simp only [ContinuousLinearMap.apply_apply] at happ
  rw [happ]
  simp only [map_sum]
  have hint_term : ∀ j : ι, IntervalIntegrable
      (fun ρ ↦ fderiv ℝ Φ (γ ρ) (Pi.single j (a j - b j))) volume 0 1 := fun j ↦
    ((ContinuousLinearMap.apply ℝ F
      (Pi.single (M := fun _ : ι ↦ E) j (a j - b j))).continuous.comp
      hcont_full).intervalIntegrable 0 1
  rw [intervalIntegral_finset_sum fun j _ ↦ hint_term j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint_j : IntervalIntegrable
      (fun ρ ↦ fderiv ℝ (fun u ↦ Φ (Function.update (γ ρ) j u)) (γ ρ j)) volume 0 1 :=
    (hcont j).intervalIntegrable 0 1
  have happ_j := ((ContinuousLinearMap.apply ℝ F (a j - b j)).intervalIntegral_comp_comm
    hint_j).symm
  simp only [ContinuousLinearMap.apply_apply] at happ_j
  rw [happ_j]
  refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
  rw [hfun j ρ, ContinuousLinearMap.comp_apply]
  rfl

/-- Coordinatewise partial Fréchet derivative of a map on a two-index finite product space
`κ → ι → E` obtained by varying the `(k, j)` entry via nested `Function.update`. -/
theorem fderiv_update_pi_eq {κ ι E F : Type*} [Finite κ] [DecidableEq κ]
    [Finite ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : (κ → ι → E) → F} (u : κ → ι → E) (k : κ) (j : ι) (hΦ : DifferentiableAt ℝ Φ u) :
    fderiv ℝ (fun v ↦ Φ (Function.update u k (Function.update (u k) j v))) (u k j) =
      (fderiv ℝ Φ u).comp
        ((ContinuousLinearMap.single ℝ (fun _ : κ ↦ ι → E) k).comp
          (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j)) := by
  cases nonempty_fintype κ
  cases nonempty_fintype ι
  have h_eq : (fun v ↦ Function.update u k (Function.update (u k) j v)) =
      fun v ↦ Function.update u k (Function.update (u k) j 0) +
        (ContinuousLinearMap.single ℝ (fun _ : κ ↦ ι → E) k).comp
          (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j) v := by
    ext v k' j'
    simp only [Pi.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
    by_cases hk : k' = k
    · subst hk
      by_cases hj : j' = j
      · subst hj; simp
      · simp [hj]
    · simp [hk]
  have hupd : HasFDerivAt (fun v ↦ Function.update u k (Function.update (u k) j v))
      ((ContinuousLinearMap.single ℝ (fun _ : κ ↦ ι → E) k).comp
        (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j)) (u k j) := by
    rw [h_eq]
    exact ((ContinuousLinearMap.single ℝ (fun _ : κ ↦ ι → E) k).comp
      (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j)).hasFDerivAt.const_add
      (Function.update u k (Function.update (u k) j 0))
  have hf : HasFDerivAt Φ (fderiv ℝ Φ u)
      (Function.update u k (Function.update (u k) j (u k j))) := by
    simp only [Function.update_eq_self]
    exact hΦ.hasFDerivAt
  exact (hf.comp (u k j) hupd).fderiv

/-- Doubly indexed coordinatewise Hadamard integral expansion for a `C¹` map on a two-index
finite product space `κ → ι → E` into a real Banach space. -/
theorem contDiff_one_hadamard_pi_pi {κ ι E F : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Φ : (κ → ι → E) → F} (hΦ : ContDiff ℝ 1 Φ) (a b : κ → ι → E) :
    (∀ (k : κ) (j : ι),
        Continuous (fun ρ : ℝ ↦
          fderiv ℝ (fun v ↦
            Φ (Function.update ((1 - ρ) • b + ρ • a) k
              (Function.update (((1 - ρ) • b + ρ • a) k) j v)))
            (((1 - ρ) • b + ρ • a) k j))) ∧
      Φ a - Φ b = ∑ k : κ, ∑ j : ι,
        (∫ ρ in (0 : ℝ)..1,
          fderiv ℝ (fun v ↦
            Φ (Function.update ((1 - ρ) • b + ρ • a) k
              (Function.update (((1 - ρ) • b + ρ • a) k) j v)))
            (((1 - ρ) • b + ρ • a) k j)) (a k j - b k j) := by
  let γ : ℝ → κ → ι → E := fun ρ ↦ (1 - ρ) • b + ρ • a
  obtain ⟨hcont_full, hftc⟩ := contDiff_one_hadamard_ftc hΦ a b
  have hfun : ∀ (k : κ) (j : ι) (ρ : ℝ),
      fderiv ℝ (fun v ↦ Φ (Function.update (γ ρ) k (Function.update (γ ρ k) j v))) (γ ρ k j) =
        (fderiv ℝ Φ (γ ρ)).comp
          ((ContinuousLinearMap.single ℝ (fun _ : κ ↦ ι → E) k).comp
            (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j)) :=
    fun k j ρ ↦ fderiv_update_pi_eq (γ ρ) k j (hΦ.differentiable_one (γ ρ))
  have hcont : ∀ (k : κ) (j : ι),
      Continuous (fun ρ : ℝ ↦
        fderiv ℝ (fun v ↦ Φ (Function.update (γ ρ) k (Function.update (γ ρ k) j v)))
          (γ ρ k j)) := fun k j ↦ by
    simp_rw [hfun k j]
    exact (ContinuousLinearMap.precomp F
      ((ContinuousLinearMap.single ℝ (fun _ : κ ↦ ι → E) k).comp
        (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) j))).continuous.comp hcont_full
  refine ⟨hcont, ?_⟩
  have hsum_vec : a - b =
      ∑ k : κ, ∑ j : ι, Pi.single k (Pi.single j (a k j - b k j)) := by
    ext k' j'
    simp only [Pi.sub_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single k' (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single j' (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  rw [hftc, hsum_vec]
  have hint_full : IntervalIntegrable (fun ρ ↦ fderiv ℝ Φ (γ ρ)) volume 0 1 :=
    hcont_full.intervalIntegrable 0 1
  have happ := ((ContinuousLinearMap.apply ℝ F
    (∑ k : κ, ∑ j : ι,
      Pi.single k (Pi.single j (a k j - b k j)))).intervalIntegral_comp_comm hint_full).symm
  simp only [ContinuousLinearMap.apply_apply] at happ
  rw [happ]
  simp only [map_sum]
  have hint_kj : ∀ (k : κ) (j : ι), IntervalIntegrable
      (fun ρ ↦ fderiv ℝ Φ (γ ρ) (Pi.single k (Pi.single j (a k j - b k j)))) volume 0 1 :=
    fun k j ↦
      ((ContinuousLinearMap.apply ℝ F
        (Pi.single (M := fun _ : κ ↦ ι → E) k
          (Pi.single (M := fun _ : ι ↦ E) j (a k j - b k j)))).continuous.comp
        hcont_full).intervalIntegrable 0 1
  have hint_k : ∀ k : κ, IntervalIntegrable
      (fun ρ ↦ ∑ j : ι, fderiv ℝ Φ (γ ρ) (Pi.single k (Pi.single j (a k j - b k j))))
      volume 0 1 := fun k ↦ by
    let g : ι → ℝ → F := fun j ρ ↦
      fderiv ℝ Φ (γ ρ) (Pi.single k (Pi.single j (a k j - b k j)))
    have heq : (fun ρ ↦ ∑ j : ι,
        fderiv ℝ Φ (γ ρ) (Pi.single k (Pi.single j (a k j - b k j)))) =
        ∑ j : ι, g j :=
      funext fun ρ ↦ (Finset.sum_apply ρ Finset.univ g).symm
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_kj k j
  rw [intervalIntegral_finset_sum fun k _ ↦ hint_k k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral_finset_sum fun j _ ↦ hint_kj k j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint_j : IntervalIntegrable
      (fun ρ ↦ fderiv ℝ (fun v ↦ Φ (Function.update (γ ρ) k (Function.update (γ ρ k) j v)))
        (γ ρ k j)) volume 0 1 :=
    (hcont k j).intervalIntegrable 0 1
  have happ_j := ((ContinuousLinearMap.apply ℝ F (a k j - b k j)).intervalIntegral_comp_comm
    hint_j).symm
  simp only [ContinuousLinearMap.apply_apply] at happ_j
  rw [happ_j]
  refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
  rw [hfun k j ρ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- Non-degenerate quadratic witness for `contDiff_one_hadamard_pi` on `Fin 2 → ℝ` with
`Φ x = (x 0) ^ 2 + 2 * x 0 * x 1`. -/
theorem contDiff_one_hadamard_pi_quadratic_witness (a b : Fin 2 → ℝ) :
    let Φ : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 + 2 * x 0 * x 1
    Φ a - Φ b = ∑ j : Fin 2,
      (∫ ρ in (0 : ℝ)..1,
        fderiv ℝ (fun u ↦ Φ (Function.update ((1 - ρ) • b + ρ • a) j u))
          (((1 - ρ) • b + ρ • a) j)) (a j - b j) := by
  intro Φ
  have h0 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
  have hΦ : ContDiff ℝ 1 Φ := (h0.pow 2).add ((contDiff_const.mul h0).mul h1)
  exact (contDiff_one_hadamard_pi hΦ a b).2

end ContinuousLinearMap
