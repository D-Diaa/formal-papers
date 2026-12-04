module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Optimization.Control.ApproximateControllability.HeatEquation
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Analysis.PDE.Spectrum.Interval

/-!
# Spectral Simplicity on 1D Intervals and 2D Rectangles and Heat Controllability Witnesses

This module establishes simplicity of the weak Dirichlet Laplacian spectrum on one-dimensional open
intervals and characterizes spectral simplicity on two-dimensional rectangles, then combines these
criteria with `PaperLib.Optimization.Control.ApproximateControllability.HeatEquation` to yield
concrete distributed and lumped approximate controllability theorems and sharpness witnesses.

## Main results

* `isSimpleDirichletSpectrum_intervalDomain`: the Dirichlet spectrum of $-\Delta$ is simple on
  every nonempty bounded open interval $(a, b)$ ($a < b$).
* `isSimpleDirichletSpectrum_rectangle_iff`: on a two-dimensional rectangle $(0, a) \times (0, b)$
  ($a, b > 0$), the Dirichlet spectrum of $-\Delta$ is simple if and only if
  $(a / b)^2 \notin \mathbb{Q}$.
* `not_isSimpleDirichletSpectrum_one_sqrt_two`: sharpness witness on $(0, 1) \times (0, \sqrt{2})$
  where $1 / \sqrt{2} \notin \mathbb{Q}$ yet $(1 / \sqrt{2})^2 = 1 / 2 \in \mathbb{Q}$.
* `isApproximatelyControllable_dirichletSemigroupL2_interval_distributed`,
  `isApproximatelyControllable_dirichletSemigroupL2_interval_distributed_of_isOpen`,
  `isApproximatelyControllable_dirichletSemigroupL2_rectangle_distributed`:
  concrete distributed approximate controllability on intervals and irrational-squared-ratio
  rectangles.
* `exists_not_isApproximatelyControllable_dirichletSemigroupL2_interval_lumped`:
  concrete lumped-control counterexample on $(0, 1)$ with control region $(0, 1 / 2)$ where
  global approximate controllability fails at the fourth mode $\sin(4\pi x)$ while approximate
  controllability holds on the orthogonal complement of the unobservable subspace.

All public declarations live in namespace
`PaperLib.Optimization.Control.ApproximateControllability`.

## References

* M. Tucsnak and G. Weiss, *Observation and Control for Operator Semigroups*, Birkhäuser, 2009.
  doi:10.1007/978-3-7643-8994-9.
* R. F. Curtain and H. Zwart, *An Introduction to Infinite-Dimensional Linear Systems Theory*,
  Springer, 1995. doi:10.1007/978-1-4612-4224-6.
* J.-L. Lions, *Exact Controllability, Stabilization and Perturbations for Distributed Systems*,
  SIAM Review 30(1) (1988), 1–68. doi:10.1137/1030001.
* H. O. Fattorini, *Boundary Control Systems*, SIAM Journal on Control 6(3) (1968), 349–385.
  doi:10.1137/0306025.

## Tags

Dirichlet Laplacian, simple spectrum, rectangle eigenvalues, approximate controllability,
heat equation
-/

public section

noncomputable section

namespace PaperLib.Optimization.Control.ApproximateControllability

open Bornology Filter _root_.MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped ENNReal InnerProductSpace Real

/-! ### 1D interval and 2D rectangle spectral simplicity -/

section Simplicity

private lemma isPreconnected_openBox {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    IsPreconnected (openBox a b : Set (EuclideanSpace ℝ ι)) := by
  have hconv : Convex ℝ (openBox a b : Set (EuclideanSpace ℝ ι)) := by
    intro x hx y hy s t hs ht hst
    rw [SetLike.mem_coe, mem_openBox_iff] at hx hy ⊢
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact convex_Ioo (a i) (b i) (hx i) (hy i) hs ht hst
  exact hconv.isPreconnected

private lemma intervalDomain_eq_openBox (a b : ℝ) :
    intervalDomain a b = openBox (fun _ : Fin 1 ↦ a) (fun _ ↦ b) := by
  ext x
  simp [Fin.forall_fin_one]

/-- **Simplicity of the 1D Dirichlet Laplacian spectrum.** On every nonempty open interval
`(a, b)` (`a < b`), every Dirichlet Laplacian eigenspace is at most one-dimensional. -/
theorem isSimpleDirichletSpectrum_intervalDomain {a b : ℝ} (hab : a < b) :
    IsSimpleDirichletSpectrum (intervalDomain a b) := by
  rw [intervalDomain_eq_openBox]
  have hab' : ∀ _ : Fin 1, a < b := fun _ ↦ hab
  let B₀ := openBoxSineHilbertBasis hab'
  let e : ℕ ≃ (Fin 1 → ℕ) :=
    { toFun := fun n _ ↦ n
      invFun := fun k ↦ k 0
      left_inv := fun _ ↦ rfl
      right_inv := fun k ↦ funext fun i ↦ by fin_cases i; rfl }
  let basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict
      (openBox (fun _ : Fin 1 ↦ a) (fun _ ↦ b) : Set (EuclideanSpace ℝ (Fin 1))))) :=
    HilbertBasis.mk (B₀.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, B₀.dense_span])
  have hbasis : ∀ n : ℕ, basis n = B₀ (e n) := fun n ↦ by
    simp only [basis, HilbertBasis.coe_mk, Function.comp_apply]
  let κ : ℕ → ℝ := fun n ↦ openBoxDirichletEigenvalue (fun _ : Fin 1 ↦ a) (fun _ ↦ b) (e n)
  have hu : ∀ n : ℕ, ∃ u : W1p0 volume (openBox (fun _ : Fin 1 ↦ a) (fun _ ↦ b)) 2,
      W1p.value (u : W1p volume (openBox (fun _ : Fin 1 ↦ a) (fun _ ↦ b)) 2) = basis n ∧
      ∀ v : W1p0 volume (openBox (fun _ : Fin 1 ↦ a) (fun _ ↦ b)) 2,
        energyFormH1 (fun _ ↦ 1) 0 0
            (u : W1p volume (openBox (fun _ : Fin 1 ↦ a) (fun _ ↦ b)) 2)
            (v : W1p volume (openBox (fun _ : Fin 1 ↦ a) (fun _ ↦ b)) 2) =
          κ n * ⟪W1p.value (u : W1p volume (openBox (fun _ : Fin 1 ↦ a) (fun _ ↦ b)) 2),
            W1p.value (v : W1p volume (openBox (fun _ : Fin 1 ↦ a) (fun _ ↦ b)) 2)⟫_ℝ :=
    fun n ↦ by
      obtain ⟨u, hu_val, hu_eig⟩ := exists_w1p0_openBoxSineHilbertBasis hab' (e n)
      exact ⟨u, hu_val.trans (hbasis n).symm, hu_eig⟩
  choose u hu_val hu_eig using hu
  have hstrict : StrictMono κ := by
    intro m n hmn
    simp only [κ, openBoxDirichletEigenvalue_def, Fin.sum_univ_one, e, Equiv.coe_fn_mk]
    have hlt : ((m + 1 : ℕ) : ℝ) * π / (b - a) < ((n + 1 : ℕ) : ℝ) * π / (b - a) := by
      gcongr
    have hm_pos : 0 ≤ ((m + 1 : ℕ) : ℝ) * π / (b - a) := by positivity
    exact sq_lt_sq' (by linarith) hlt
  exact (isSimpleDirichletSpectrum_iff_strictMono hstrict.monotone hu_val hu_eig).mpr hstrict

private lemma openBoxDirichletEigenvalue_rectangle {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (k : Fin 2 → ℕ) :
    openBoxDirichletEigenvalue ![0, 0] ![a, b] k =
      (π / a) ^ 2 * (((k 0 + 1 : ℕ) : ℝ) ^ 2 + (a / b) ^ 2 * ((k 1 + 1 : ℕ) : ℝ) ^ 2) := by
  rw [openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  field_simp

private lemma injective_openBoxDirichletEigenvalue_rectangle_iff {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Function.Injective (openBoxDirichletEigenvalue ![0, 0] ![a, b]) ↔
      Irrational ((a / b) ^ 2) := by
  have hpi_a : (π / a) ^ 2 ≠ 0 := pow_ne_zero 2 (div_pos Real.pi_pos ha).ne'
  constructor
  · intro hinj
    by_contra hrat
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hrat
    have hq_pos : 0 < q := by
      have : (0 : ℝ) < (a / b) ^ 2 := sq_pos_of_pos (div_pos ha hb)
      exact Rat.cast_pos.mp (hq ▸ this)
    set p : ℕ := q.num.natAbs
    set r : ℕ := q.den
    have hp_pos : 0 < p := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq_pos).ne'
    have hr_pos : 0 < r := q.den_pos
    have hq_eq : (q : ℝ) = (p : ℝ) / (r : ℝ) := by
      have hnn : 0 ≤ q.num := (Rat.num_pos.mpr hq_pos).le
      have hp_eq : (p : ℤ) = q.num := Int.natAbs_of_nonneg hnn
      rw [Rat.cast_def, ← hp_eq]
      push_cast
      rfl
    let k₁ : Fin 2 → ℕ := ![p * (2 * r + 1) - 1, r * (2 * p - 1) - 1]
    let k₂ : Fin 2 → ℕ := ![p * (2 * r - 1) - 1, r * (2 * p + 1) - 1]
    have hk₁_0 : k₁ 0 + 1 = p * (2 * r + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos hp_pos (by omega))
    have hk₁_1 : k₁ 1 + 1 = r * (2 * p - 1) :=
      Nat.sub_add_cancel (Nat.mul_pos hr_pos (by omega))
    have hk₂_0 : k₂ 0 + 1 = p * (2 * r - 1) :=
      Nat.sub_add_cancel (Nat.mul_pos hp_pos (by omega))
    have hk₂_1 : k₂ 1 + 1 = r * (2 * p + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos hr_pos (by omega))
    have heig_eq : openBoxDirichletEigenvalue ![0, 0] ![a, b] k₁ =
        openBoxDirichletEigenvalue ![0, 0] ![a, b] k₂ := by
      rw [openBoxDirichletEigenvalue_rectangle ha.ne' hb.ne',
        openBoxDirichletEigenvalue_rectangle ha.ne' hb.ne', hq, hq_eq]
      congr 1
      have hsub1 : (r * (2 * p - 1) : ℕ) = 2 * p * r - r := by
        rw [Nat.mul_sub_left_distrib, mul_one, mul_left_comm r 2 p, mul_comm r p, ← mul_assoc]
      have hsub2 : (p * (2 * r - 1) : ℕ) = 2 * p * r - p := by
        rw [Nat.mul_sub_left_distrib, mul_one, mul_left_comm p 2 r, ← mul_assoc]
      have hk10' : ((k₁ 0 + 1 : ℕ) : ℝ) = (p : ℝ) * (2 * r + 1) := by exact_mod_cast hk₁_0
      have hk11' : ((k₁ 1 + 1 : ℕ) : ℝ) = 2 * (p : ℝ) * r - r := by
        rw [hk₁_1, hsub1, Nat.cast_sub (by nlinarith : r ≤ 2 * p * r)]
        push_cast; ring
      have hk20' : ((k₂ 0 + 1 : ℕ) : ℝ) = 2 * (p : ℝ) * r - p := by
        rw [hk₂_0, hsub2, Nat.cast_sub (by nlinarith : p ≤ 2 * p * r)]
        push_cast; ring
      have hk21' : ((k₂ 1 + 1 : ℕ) : ℝ) = (r : ℝ) * (2 * p + 1) := by exact_mod_cast hk₂_1
      rw [hk10', hk11', hk20', hk21']
      field_simp
      ring
    have hk_eq := hinj heig_eq
    have h0_eq : k₁ 0 + 1 = k₂ 0 + 1 := congrArg (fun k ↦ k 0 + 1) hk_eq
    rw [hk₁_0, hk₂_0] at h0_eq
    have hmul := Nat.mul_left_cancel hp_pos h0_eq
    omega
  · intro hirr k₁ k₂ heq
    rw [openBoxDirichletEigenvalue_rectangle ha.ne' hb.ne',
      openBoxDirichletEigenvalue_rectangle ha.ne' hb.ne'] at heq
    have heq' := mul_left_cancel₀ hpi_a heq
    have hk1_eq : k₁ 1 = k₂ 1 := by
      by_contra hne
      have hsq_ne : ((k₁ 1 + 1 : ℕ) : ℝ) ^ 2 - ((k₂ 1 + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by
        intro h0
        have hcast : ((k₁ 1 + 1 : ℕ) : ℝ) = ((k₂ 1 + 1 : ℕ) : ℝ) :=
          (sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (sub_eq_zero.mp h0)
        exact hne (Nat.succ.inj (Nat.cast_injective hcast))
      have hrat : (a / b) ^ 2 =
          (((k₂ 0 + 1 : ℤ) ^ 2 - (k₁ 0 + 1 : ℤ) ^ 2 : ℤ) : ℝ) /
            (((k₁ 1 + 1 : ℤ) ^ 2 - (k₂ 1 + 1 : ℤ) ^ 2 : ℤ) : ℝ) := by
        push_cast at hsq_ne heq' ⊢
        rw [eq_div_iff hsq_ne]
        linarith [heq']
      exact hirr.ne_rational _ _ hrat
    have hk0_eq : k₁ 0 = k₂ 0 := by
      rw [hk1_eq] at heq'
      have hsq : ((k₁ 0 + 1 : ℕ) : ℝ) ^ 2 = ((k₂ 0 + 1 : ℕ) : ℝ) ^ 2 := by linarith
      have hcast : ((k₁ 0 + 1 : ℕ) : ℝ) = ((k₂ 0 + 1 : ℕ) : ℝ) :=
        (sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp hsq
      exact Nat.succ.inj (Nat.cast_injective hcast)
    ext i
    fin_cases i
    · exact hk0_eq
    · exact hk1_eq

/-- **Characterization of simple Dirichlet spectrum on a 2D rectangle.** For `0 < a` and `0 < b`,
the Dirichlet Laplacian spectrum on `(0, a) × (0, b)` is simple if and only if `(a / b) ^ 2` is
irrational. -/
theorem isSimpleDirichletSpectrum_rectangle_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsSimpleDirichletSpectrum (openBox ![0, 0] ![a, b]) ↔ Irrational ((a / b) ^ 2) := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![a, b] : Fin 2 → ℝ) i := by
    intro i; fin_cases i; exacts [by simpa using ha, by simpa using hb]
  obtain ⟨e, basis, hmono, _, hB, _⟩ := exists_openBoxSineHilbertBasis_nat_monotone hab
  let κ : ℕ → ℝ := openBoxDirichletEigenvalue ![0, 0] ![a, b] ∘ e
  have hu : ∀ n : ℕ, ∃ u : W1p0 volume (openBox ![0, 0] ![a, b]) 2,
      W1p.value (u : W1p volume (openBox ![0, 0] ![a, b]) 2) = basis n ∧
      ∀ v : W1p0 volume (openBox ![0, 0] ![a, b]) 2,
        energyFormH1 (fun _ ↦ 1) 0 0
            (u : W1p volume (openBox ![0, 0] ![a, b]) 2)
            (v : W1p volume (openBox ![0, 0] ![a, b]) 2) =
          κ n * ⟪W1p.value (u : W1p volume (openBox ![0, 0] ![a, b]) 2),
            W1p.value (v : W1p volume (openBox ![0, 0] ![a, b]) 2)⟫_ℝ :=
    fun n ↦ by
      obtain ⟨u, hu_val, hu_eig⟩ := exists_w1p0_openBoxSineHilbertBasis hab (e n)
      exact ⟨u, hu_val.trans (hB n).symm, hu_eig⟩
  choose u hu_val hu_eig using hu
  rw [isSimpleDirichletSpectrum_iff_strictMono hmono hu_val hu_eig, hmono.strictMono_iff_injective,
    e.injective_comp, injective_openBoxDirichletEigenvalue_rectangle_iff ha hb]

/-- Sharpness witness distinguishing `a / b ∉ ℚ` from `(a / b) ^ 2 ∉ ℚ`: on `(0, 1) × (0, √2)`,
the side ratio `1 / √2` is irrational, yet the Dirichlet Laplacian spectrum is not simple because
`(1 / √2) ^ 2 = 1 / 2` is rational. -/
theorem not_isSimpleDirichletSpectrum_one_sqrt_two :
    Irrational (1 / Real.sqrt 2) ∧
      ¬ IsSimpleDirichletSpectrum (openBox ![0, 0] ![1, Real.sqrt 2]) := by
  refine ⟨by simpa using irrational_sqrt_two.natCast_div one_ne_zero, fun hsimple ↦ ?_⟩
  have hirr : Irrational ((1 / Real.sqrt 2) ^ 2) :=
    (isSimpleDirichletSpectrum_rectangle_iff zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mp
      hsimple
  have hrat : ((1 / Real.sqrt 2) ^ 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    norm_num
  rw [hrat] at hirr
  exact Rat.not_irrational (1 / 2) hirr

end Simplicity

/-! ### Concrete interval and rectangle heat controllability witnesses -/

section ConcreteWitnesses

/-- Concrete distributed-control theorem on any 1D open interval `(a, b)` (`a < b`): the Dirichlet
heat equation is approximately controllable on `[0, T]` (`T > 0`) for any measurable control region
`ω ⊆ (a, b)` of positive Lebesgue measure. -/
theorem isApproximatelyControllable_dirichletSemigroupL2_interval_distributed
    {a b : ℝ} (hab : a < b) {ω : Set (EuclideanSpace ℝ (Fin 1))} (hω : MeasurableSet ω)
    (hωΩ : ω ⊆ (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) (hω_pos : 0 < volume ω)
    {T : ℝ} (hT : 0 < T) :
    IsApproximatelyControllable
      (dirichletSemigroupL2 (intervalDomain a b)).toStronglyContinuousSemigroup
      (indicatorMulL2 (intervalDomain a b) ω hω.nullMeasurableSet) T :=
  isApproximatelyControllable_dirichletSemigroupL2_distributed isBounded_intervalDomain
    (nonempty_intervalDomain_iff.mpr hab)
    (intervalDomain_eq_openBox a b ▸ isPreconnected_openBox _ _)
    (isSimpleDirichletSpectrum_intervalDomain hab) hω hωΩ hω_pos hT

/-- Open-subinterval specialization of
`isApproximatelyControllable_dirichletSemigroupL2_interval_distributed`. -/
theorem isApproximatelyControllable_dirichletSemigroupL2_interval_distributed_of_isOpen
    {a b : ℝ} (hab : a < b) {ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hωΩ : ω ≤ intervalDomain a b) (hω_ne : (ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty)
    {T : ℝ} (hT : 0 < T) :
    IsApproximatelyControllable
      (dirichletSemigroupL2 (intervalDomain a b)).toStronglyContinuousSemigroup
      (indicatorMulL2 (intervalDomain a b) ω ω.isOpen.measurableSet.nullMeasurableSet) T :=
  isApproximatelyControllable_dirichletSemigroupL2_interval_distributed hab
    ω.isOpen.measurableSet hωΩ (measure_pos_of_nonempty_isOpen ω.isOpen hω_ne) hT

/-- Concrete distributed-control theorem on any 2D rectangle `(0, a) × (0, b)` with
`Irrational ((a / b) ^ 2)`. -/
theorem isApproximatelyControllable_dirichletSemigroupL2_rectangle_distributed
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hirr : Irrational ((a / b) ^ 2))
    {ω : Set (EuclideanSpace ℝ (Fin 2))} (hω : MeasurableSet ω)
    (hωΩ : ω ⊆ (openBox ![0, 0] ![a, b] : Set (EuclideanSpace ℝ (Fin 2))))
    (hω_pos : 0 < volume ω) {T : ℝ} (hT : 0 < T) :
    IsApproximatelyControllable
      (dirichletSemigroupL2 (openBox ![0, 0] ![a, b])).toStronglyContinuousSemigroup
      (indicatorMulL2 (openBox ![0, 0] ![a, b]) ω hω.nullMeasurableSet) T :=
  isApproximatelyControllable_dirichletSemigroupL2_distributed (isBounded_openBox _ _)
    ((nonempty_openBox_iff ![0, 0] ![a, b]).mpr fun i ↦ by
      fin_cases i; exacts [by simpa using ha, by simpa using hb])
    (isPreconnected_openBox _ _)
    ((isSimpleDirichletSpectrum_rectangle_iff ha hb).mpr hirr) hω hωΩ hω_pos hT

/-- Concrete negative and orthogonal-subspace lumped-control witness on `(0, 1)` with
`ω = (0, 1 / 2)`: global approximate controllability fails because the fourth Dirichlet mode
`sin (4 π x)` has zero integral over `(0, 1 / 2)`, whereas the restricted system on
`(unobservableSubspace S B)ᗮ` is approximately controllable on `[0, 1]`. -/
theorem exists_not_isApproximatelyControllable_dirichletSemigroupL2_interval_lumped :
    let Ω := intervalDomain 0 1
    let ω := (intervalDomain 0 (1 / 2) : Set (EuclideanSpace ℝ (Fin 1)))
    let S := (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
    let B := lumpedControlOp Ω isBounded_intervalDomain ω
      (intervalDomain 0 (1 / 2)).isOpen.measurableSet
    ¬ IsApproximatelyControllable S B 1 ∧
      IsApproximatelyControllable
        (restrictSemigroup
          (Submodule.isClosed_orthogonal (unobservableSubspace S B))
          (fun t _ hx ↦ S.realOperator_coe t ▸
            realOperator_mem_orthogonal_unobservableSubspace S B t hx))
        (restrictControlOp
          (range_le_orthogonal_unobservableSubspace S B)) 1 := by
  let Ω := intervalDomain 0 1
  let ω := (intervalDomain 0 (1 / 2) : Set (EuclideanSpace ℝ (Fin 1)))
  have hω_meas : MeasurableSet ω := (intervalDomain 0 (1 / 2)).isOpen.measurableSet
  have hωΩ : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := fun x hx ↦ by
    rw [SetLike.mem_coe, mem_intervalDomain] at hx ⊢
    exact ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_intervalDomain_iff.mpr zero_lt_one
  have hsimple := isSimpleDirichletSpectrum_intervalDomain zero_lt_one
  have hctrl_orth := isApproximatelyControllable_dirichletSemigroupL2_lumped_orthogonal_of_isSimple
    isBounded_intervalDomain hω_meas hΩ_ne hsimple hωΩ zero_lt_one
  refine ⟨fun hctrl ↦ ?_, hctrl_orth⟩
  obtain ⟨u, hu_ae, hu_eig⟩ := exists_value_ae_eq_sin_and_energyFormH1_eq (a := 0) (b := 1)
    zero_lt_one 4
  simp only [Nat.cast_ofNat] at hu_ae hu_eig
  let f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    W1p.value (u : W1p volume Ω 2)
  have hf_mem : f ∈ dirichletLaplacianEigenspace Ω ((4 * π / (1 - 0)) ^ 2) :=
    mem_dirichletLaplacianEigenspace_iff.mpr ⟨u, rfl, fun v ↦ by simpa [f] using hu_eig v⟩
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hzero : EqOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (4 * π * (x 0 - 0) / (1 - 0)))
        0 (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ Ω.isOpen
        (Continuous.continuousOn (by fun_prop)) continuousOn_const
      filter_upwards [hu_ae, Lp.coeFn_zero ℝ 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))] with x hx1 hx2
      change W1p.value (u : W1p volume Ω 2) x = _ at hx1
      rw [← hx1, show W1p.value (u : W1p volume Ω 2) = f from rfl, hf0, hx2]
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 8 : ℝ))
    have hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [SetLike.mem_coe, mem_intervalDomain]
      change (1 / 8 : ℝ) ∈ Ioo 0 1
      norm_num
    have h1 := hzero hx₀
    simp only [Pi.zero_apply, x₀, sub_zero, div_one] at h1
    rw [show (4 : ℝ) * π * (1 / 8 : ℝ) = π / 2 by ring, Real.sin_pi_div_two] at h1
    exact one_ne_zero h1
  have hint0 : ∫ x in ω, f x = 0 := by
    have hcongr : ∫ x in ω, f x = ∫ x in ω, Real.sin (4 * π * x 0) := by
      refine setIntegral_congr_ae hω_meas ?_
      filter_upwards [(ae_restrict_iff' hω_meas).mp
        (ae_restrict_of_ae_restrict_of_subset hωΩ hu_ae)] with x hx hxω
      simpa [f] using hx hxω
    rw [hcongr]
    let lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (OrthonormalBasis.singleton (Fin 1) ℝ).repr
    have hline0 : ∀ t : ℝ, lineEquiv t 0 = t := fun t ↦
      OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) t 0
    have hpre : lineEquiv ⁻¹' ω = Ioo (0 : ℝ) (1 / 2) := by
      ext t
      simp [ω, mem_intervalDomain, hline0]
    have hmp := (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
    have hint_eq : (∫ x in ω, Real.sin (4 * π * x 0)) =
        ∫ t in Ioo (0 : ℝ) (1 / 2), Real.sin (4 * π * lineEquiv t 0) := by
      rw [← hpre]
      exact (hmp.setIntegral_preimage_emb lineEquiv.toHomeomorph.measurableEmbedding
        (fun x ↦ Real.sin (4 * π * x 0)) ω).symm
    rw [hint_eq]
    simp_rw [hline0]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_mul_left Real.sin
        (mul_ne_zero (by norm_num) Real.pi_ne_zero),
      mul_zero, show (4 * π) * (1 / 2 : ℝ) = 2 * π by ring,
      integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self, smul_zero]
  have hobs := (isApproximatelyControllable_dirichletSemigroupL2_lumped_iff_eigenspace
    isBounded_intervalDomain hω_meas hΩ_ne hsimple hωΩ zero_lt_one).mp hctrl
  exact hobs ((4 * π / (1 - 0)) ^ 2) f hf_mem hf_ne hint0

end ConcreteWitnesses

end PaperLib.Optimization.Control.ApproximateControllability

end
