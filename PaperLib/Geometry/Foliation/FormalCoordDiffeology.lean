module

public import PaperLib.Geometry.Diffeology.Algebra
public import PaperLib.Geometry.Diffeology.Basic
public import PaperLib.RingTheory.MvPowerSeries.FormalVectorField

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Projective-Limit Diffeologies on Formal Power Series, Vector Fields, and Automorphisms

This module equips multivariate formal power series `MvPowerSeries σ ℝ`, formal vector fields
`MvPowerSeries.FormalVectorField σ ℝ`, and formal coordinate automorphisms
`MvPowerSeries.CoordAuto σ ℝ` with their coefficientwise projective-limit diffeologies, and proves
that `CoordAuto σ ℝ` is a diffeological group for every finite coordinate set `σ`.

All definitions and theorems are universe-polymorphic (`Type*`) and rely solely on standard Lean
axioms.

## Main declarations

- `MvPowerSeries.mvPowerSeriesDiffeology`, `MvPowerSeries.isPlot_mvPowerSeriesDiffeology_iff`,
  `MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff`: projective-limit diffeology on
  `MvPowerSeries σ ℝ` induced by all monomial coefficient evaluations `coeff d`.
- `MvPowerSeries.FormalVectorField.diffeologicalSpace`,
  `MvPowerSeries.FormalVectorField.isPlot_diffeologicalSpace_iff`,
  `MvPowerSeries.FormalVectorField.dSmooth_diffeologicalSpace_iff`,
  `MvPowerSeries.FormalVectorField.vanishingDiffeology`,
  `MvPowerSeries.FormalVectorField.isPlot_vanishingDiffeology_iff`,
  `MvPowerSeries.FormalVectorField.dSmooth_vanishingDiffeology_iff`: projective-limit diffeology on
  `FormalVectorField σ ℝ` and its subspace diffeology on `vanishingLieSubalgebra σ ℝ k hk`.
- `MvPowerSeries.CoordAuto.instDiffeologicalSpace`, `MvPowerSeries.CoordAuto.isPlot_iff`,
  `MvPowerSeries.CoordAuto.dSmooth_iff`, `MvPowerSeries.CoordAuto.contDiff_coeff_mul`,
  `MvPowerSeries.CoordAuto.contDiff_coeff_substComp`, `MvPowerSeries.CoordAuto.instDSmoothMul`,
  `MvPowerSeries.CoordAuto.instDSmoothInv`, `MvPowerSeries.CoordAuto.instIsDiffeologicalGroup`:
  projective-limit diffeology on `CoordAuto σ ℝ`, coefficientwise smoothness of formal power
  series multiplication and substitution, and the diffeological group structure on `CoordAuto σ ℝ`.
-/

public section

open scoped ContDiff Matrix

namespace MvPowerSeries

/-! ### 1. Projective-limit diffeologies on formal power series and vector fields -/

/-- The projective-limit diffeology on `MvPowerSeries σ ℝ`, induced by evaluation of all monomial
coefficients `coeff d : MvPowerSeries σ ℝ → ℝ`. -/
@[instance_reducible]
noncomputable def mvPowerSeriesDiffeology (σ : Type*) :
    DiffeologicalSpace (MvPowerSeries σ ℝ) :=
  TauCeti.Diffeology.inducedDiffeology
    (fun (f : MvPowerSeries σ ℝ) (d : σ →₀ ℕ) ↦ coeff d f)

/-- Defining formula for `mvPowerSeriesDiffeology`. -/
theorem mvPowerSeriesDiffeology_def (σ : Type*) :
    mvPowerSeriesDiffeology σ =
      TauCeti.Diffeology.inducedDiffeology
        (fun (f : MvPowerSeries σ ℝ) (d : σ →₀ ℕ) ↦ coeff d f) := by
  rfl

/-- A map from a Euclidean space into `MvPowerSeries σ ℝ` is a plot for `mvPowerSeriesDiffeology`
if and only if every coefficient function is `C^∞`-smooth. -/
theorem isPlot_mvPowerSeriesDiffeology_iff {σ : Type*} {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → MvPowerSeries σ ℝ} :
    @Diffeology.IsPlot _ (mvPowerSeriesDiffeology σ) n p ↔
      ∀ d : σ →₀ ℕ, ContDiff ℝ ∞ (fun u ↦ coeff d (p u)) := by
  rw [mvPowerSeriesDiffeology, TauCeti.Diffeology.isPlot_inducedDiffeology_iff,
    Diffeology.isPlot_pi_iff]
  simp only [Function.comp_apply, Diffeology.isPlot_iff_contDiff]

/-- Membership in `(mvPowerSeriesDiffeology σ).plots n` is equivalent to smoothness of all
monomial coefficient functions. -/
@[simp] theorem mem_mvPowerSeriesDiffeology_plots_iff {σ : Type*} {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → MvPowerSeries σ ℝ} :
    p ∈ (mvPowerSeriesDiffeology σ).plots n ↔
      ∀ d : σ →₀ ℕ, ContDiff ℝ ∞ (fun u ↦ coeff d (p u)) :=
  isPlot_mvPowerSeriesDiffeology_iff

/-- A map from a diffeological space into `MvPowerSeries σ ℝ` is smooth for
`mvPowerSeriesDiffeology` if and only if every coefficient coordinate is smooth. -/
theorem dSmooth_mvPowerSeriesDiffeology_iff {σ X : Type*} [DiffeologicalSpace X]
    {g : X → MvPowerSeries σ ℝ} :
    @Diffeology.DSmooth X _ _ (mvPowerSeriesDiffeology σ) g ↔
      ∀ d : σ →₀ ℕ, Diffeology.DSmooth (fun x ↦ coeff d (g x)) := by
  rw [mvPowerSeriesDiffeology, TauCeti.Diffeology.dSmooth_inducedDiffeology_rng,
    Diffeology.dSmooth_pi_iff]
  rfl

namespace FormalVectorField

/-- The projective-limit diffeology on `FormalVectorField σ ℝ`, induced by evaluation of all
monomial coefficients of the coordinate components `D (X i)`. -/
@[instance_reducible]
noncomputable def diffeologicalSpace (σ : Type*) :
    DiffeologicalSpace (FormalVectorField σ ℝ) :=
  TauCeti.Diffeology.inducedDiffeology
    (fun (D : FormalVectorField σ ℝ) (i : σ) (d : σ →₀ ℕ) ↦ coeff d (D (X i)))

/-- Defining formula for `FormalVectorField.diffeologicalSpace`. -/
theorem diffeologicalSpace_def (σ : Type*) :
    diffeologicalSpace σ =
      TauCeti.Diffeology.inducedDiffeology
        (fun (D : FormalVectorField σ ℝ) (i : σ) (d : σ →₀ ℕ) ↦ coeff d (D (X i))) := by
  rfl

/-- A map into `FormalVectorField σ ℝ` is a plot for `FormalVectorField.diffeologicalSpace` if
and only if every component coefficient function is `C^∞`-smooth. -/
theorem isPlot_diffeologicalSpace_iff {σ : Type*} {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → FormalVectorField σ ℝ} :
    @Diffeology.IsPlot _ (diffeologicalSpace σ) n p ↔
      ∀ (i : σ) (d : σ →₀ ℕ), ContDiff ℝ ∞ (fun u ↦ coeff d (p u (X i))) := by
  rw [diffeologicalSpace, TauCeti.Diffeology.isPlot_inducedDiffeology_iff,
    Diffeology.isPlot_pi_iff]
  simp only [Function.comp_apply, Diffeology.isPlot_pi_iff, Diffeology.isPlot_iff_contDiff]

/-- A map from a diffeological space into `FormalVectorField σ ℝ` is smooth for
`FormalVectorField.diffeologicalSpace` if and only if every component coefficient coordinate is
smooth. -/
theorem dSmooth_diffeologicalSpace_iff {σ M : Type*} [DiffeologicalSpace M]
    {g : M → FormalVectorField σ ℝ} :
    @Diffeology.DSmooth M _ _ (diffeologicalSpace σ) g ↔
      ∀ (i : σ) (d : σ →₀ ℕ), Diffeology.DSmooth (fun x ↦ coeff d (g x (X i))) := by
  rw [diffeologicalSpace, TauCeti.Diffeology.dSmooth_inducedDiffeology_rng,
    Diffeology.dSmooth_pi_iff]
  simp only [Function.comp_apply, Diffeology.dSmooth_pi_iff]

/-- The subspace diffeology on `FormalVectorField.vanishingLieSubalgebra σ ℝ k hk` induced from
`FormalVectorField.diffeologicalSpace σ`. -/
@[instance_reducible]
noncomputable def vanishingDiffeology (σ : Type*) [Fintype σ] (k : ℕ) (hk : 1 ≤ k) :
    DiffeologicalSpace (vanishingLieSubalgebra σ ℝ k hk) :=
  @TauCeti.Diffeology.inducedDiffeology _ _ (diffeologicalSpace σ) Subtype.val

/-- Defining formula for `FormalVectorField.vanishingDiffeology`. -/
theorem vanishingDiffeology_def (σ : Type*) [Fintype σ] (k : ℕ) (hk : 1 ≤ k) :
    vanishingDiffeology σ k hk =
      @TauCeti.Diffeology.inducedDiffeology _ _ (diffeologicalSpace σ) Subtype.val := by
  rfl

/-- Characterization of plots in `FormalVectorField.vanishingDiffeology`. -/
theorem isPlot_vanishingDiffeology_iff {σ : Type*} [Fintype σ] {k : ℕ} {hk : 1 ≤ k}
    {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → vanishingLieSubalgebra σ ℝ k hk} :
    @Diffeology.IsPlot _ (vanishingDiffeology σ k hk) n p ↔
      ∀ (i : σ) (d : σ →₀ ℕ), ContDiff ℝ ∞ (fun u ↦ coeff d ((p u).1 (X i))) := by
  rw [vanishingDiffeology,
    @TauCeti.Diffeology.isPlot_inducedDiffeology_iff _ _ (diffeologicalSpace σ) Subtype.val,
    isPlot_diffeologicalSpace_iff]
  rfl

/-- A map from a diffeological space into `vanishingLieSubalgebra σ ℝ k hk` is smooth for
`FormalVectorField.vanishingDiffeology` if and only if every component coefficient coordinate is
smooth. -/
theorem dSmooth_vanishingDiffeology_iff {σ M : Type*} [DiffeologicalSpace M]
    [Fintype σ] {k : ℕ} {hk : 1 ≤ k}
    {g : M → vanishingLieSubalgebra σ ℝ k hk} :
    @Diffeology.DSmooth M _ _ (vanishingDiffeology σ k hk) g ↔
      ∀ (i : σ) (d : σ →₀ ℕ), Diffeology.DSmooth (fun x ↦ coeff d ((g x).1 (X i))) := by
  rw [vanishingDiffeology,
    @TauCeti.Diffeology.dSmooth_inducedDiffeology_rng _ _ _ (diffeologicalSpace σ) _ Subtype.val,
    dSmooth_diffeologicalSpace_iff]
  rfl

end FormalVectorField

/-! ### 2. Diffeological group structure on formal coordinate automorphisms -/

namespace CoordAuto

/-- The projective-limit diffeology on `CoordAuto σ ℝ`, induced by evaluation of all monomial
coefficients `coeff d (φ i)`. -/
noncomputable instance instDiffeologicalSpace (σ : Type*) :
    DiffeologicalSpace (CoordAuto σ ℝ) :=
  TauCeti.Diffeology.inducedDiffeology
    (fun (φ : CoordAuto σ ℝ) (i : σ) (d : σ →₀ ℕ) ↦ coeff d (φ i))

/-- A map into `CoordAuto σ ℝ` is a plot if and only if every coefficient function
`u ↦ coeff d (p u i)` is `C^∞`-smooth. -/
theorem isPlot_iff {σ : Type*} {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → CoordAuto σ ℝ} :
    Diffeology.IsPlot p ↔ ∀ (i : σ) (d : σ →₀ ℕ), ContDiff ℝ ∞ (fun u ↦ coeff d (p u i)) := by
  rw [instDiffeologicalSpace, TauCeti.Diffeology.isPlot_inducedDiffeology_iff,
    Diffeology.isPlot_pi_iff]
  simp only [Function.comp_apply, Diffeology.isPlot_pi_iff, Diffeology.isPlot_iff_contDiff]

/-- A map from a diffeological space into `CoordAuto σ ℝ` is smooth if and only if every
coefficient coordinate is smooth. -/
theorem dSmooth_iff {σ X : Type*} [DiffeologicalSpace X] {g : X → CoordAuto σ ℝ} :
    Diffeology.DSmooth g ↔
      ∀ (i : σ) (d : σ →₀ ℕ), Diffeology.DSmooth (fun x ↦ coeff d (g x i)) := by
  rw [instDiffeologicalSpace, TauCeti.Diffeology.dSmooth_inducedDiffeology_rng,
    Diffeology.dSmooth_pi_iff]
  simp only [Function.comp_apply, Diffeology.dSmooth_pi_iff]

/-- Pointwise multiplication of smooth families of formal power series has `C^∞`-smooth
monomial coefficients. -/
theorem contDiff_coeff_mul {σ : Type*} {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → MvPowerSeries σ ℝ}
    (hf : ∀ d, ContDiff ℝ ∞ (fun u ↦ coeff d (f u)))
    (hg : ∀ d, ContDiff ℝ ∞ (fun u ↦ coeff d (g u))) (d : σ →₀ ℕ) :
    ContDiff ℝ ∞ (fun u ↦ coeff d (f u * g u)) := by
  classical
  have hfun : (fun u ↦ coeff d (f u * g u)) =
      fun u ↦ ∑ pq ∈ Finset.antidiagonal d, coeff pq.1 (f u) * coeff pq.2 (g u) :=
    funext fun u ↦ coeff_mul d (f u) (g u)
  rw [hfun]; exact ContDiff.sum fun pq _ ↦ (hf pq.1).mul (hg pq.2)

private lemma contDiff_coeff_pow {σ : Type*} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → MvPowerSeries σ ℝ}
    (hf : ∀ d, ContDiff ℝ ∞ (fun u ↦ coeff d (f u))) (k : ℕ) :
    ∀ d, ContDiff ℝ ∞ (fun u ↦ coeff d (f u ^ k)) := by
  induction k with
  | zero => intro d; simpa only [pow_zero] using contDiff_const
  | succ k ih => intro d; simpa only [pow_succ] using contDiff_coeff_mul ih hf d

private lemma contDiff_coeff_finsupp_prod_pow {σ : Type*} {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → σ → MvPowerSeries σ ℝ}
    (hg : ∀ i d, ContDiff ℝ ∞ (fun u ↦ coeff d (g u i))) (e : σ →₀ ℕ) :
    ∀ d, ContDiff ℝ ∞ (fun u ↦ coeff d (e.prod fun s k ↦ (g u s) ^ k)) := by
  classical
  have hfin : ∀ (S : Finset σ) (d : σ →₀ ℕ),
      ContDiff ℝ ∞ (fun u ↦ coeff d (∏ s ∈ S, (g u s) ^ (e s))) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro d; simpa only [Finset.prod_empty] using contDiff_const
    | insert a S ha ih =>
      intro d
      rw [show (fun u ↦ coeff d (∏ s ∈ insert a S, (g u s) ^ (e s))) =
          fun u ↦ coeff d ((g u a) ^ (e a) * ∏ s ∈ S, (g u s) ^ (e s)) from
        funext fun u ↦ by rw [Finset.prod_insert ha]]
      exact contDiff_coeff_mul (contDiff_coeff_pow (hg a) (e a)) ih d
  exact fun d ↦ by simpa only [Finsupp.prod] using hfin e.support d

private lemma contDiff_coeff_truncTotalFamily {σ : Type*} [Finite σ] {n : ℕ} (k : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → σ → MvPowerSeries σ ℝ}
    (hf : ∀ i d, d.degree ≤ k → ContDiff ℝ ∞ (fun u ↦ coeff d (f u i))) (i : σ) (d : σ →₀ ℕ) :
    ContDiff ℝ ∞ (fun u ↦ coeff d (truncTotalFamily k (f u) i)) := by
  rw [show (fun u ↦ coeff d (truncTotalFamily k (f u) i)) =
      fun u ↦ if d.degree ≤ k then coeff d (f u i) else 0 from
    funext fun u ↦ coeff_truncTotalFamily k (f u) i d]
  by_cases hd : d.degree ≤ k
  · simpa only [ite_eq_left_iff.mpr fun h ↦ absurd hd h] using hf i d hd
  · simpa only [ite_eq_right_iff.mpr fun h ↦ absurd h hd] using contDiff_const

private lemma contDiff_coeff_homogCompFamily {σ : Type*} {n : ℕ} (k : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → σ → MvPowerSeries σ ℝ}
    (hf : ∀ i d, d.degree = k → ContDiff ℝ ∞ (fun u ↦ coeff d (f u i))) (i : σ) (d : σ →₀ ℕ) :
    ContDiff ℝ ∞ (fun u ↦ coeff d (homogCompFamily k (f u) i)) := by
  rw [show (fun u ↦ coeff d (homogCompFamily k (f u) i)) =
      fun u ↦ if d.degree = k then coeff d (f u i) else 0 from
    funext fun u ↦ coeff_homogCompFamily k (f u) i d]
  by_cases hd : d.degree = k
  · simpa only [ite_eq_left_iff.mpr fun h ↦ absurd hd h] using hf i d hd
  · simpa only [ite_eq_right_iff.mpr fun h ↦ absurd h hd] using contDiff_const

private lemma finite_degLe (σ : Type*) [Finite σ] (m : ℕ) :
    Finite {d : σ →₀ ℕ // d.degree ≤ m} := by
  refine Finite.of_injective (f := fun d : {d : σ →₀ ℕ // d.degree ≤ m} ↦ fun i : σ ↦
    (⟨d.1 i, Nat.lt_succ_of_le (le_trans (by
      rw [Finsupp.degree_apply]
      by_cases hi : i ∈ d.1.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _) d.2)⟩ : Fin (m + 1))) ?_
  intro d₁ d₂ h; ext i; exact congr_arg Fin.val (congr_fun h i)

/-- Substitution composition of smooth families of formal power series (where the inner family has
zero constant terms) has `C^∞`-smooth monomial coefficients. -/
theorem contDiff_coeff_substComp {σ : Type*} [Finite σ] {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → σ → MvPowerSeries σ ℝ}
    (hf : ∀ i d, ContDiff ℝ ∞ (fun u ↦ coeff d (f u i)))
    (hg : ∀ i d, ContDiff ℝ ∞ (fun u ↦ coeff d (g u i)))
    (hg₀ : ∀ u i, constantCoeff (g u i) = 0) (i : σ) (d : σ →₀ ℕ) :
    ContDiff ℝ ∞ (fun u ↦ coeff d (substComp (f u) (g u) i)) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let _ : Finite {e : σ →₀ ℕ // e.degree ≤ d.degree} := finite_degLe σ d.degree
  let _ : Fintype {e : σ →₀ ℕ // e.degree ≤ d.degree} := Fintype.ofFinite _
  let g' := fun u ↦ truncTotalFamily d.degree (g u)
  have hg' := contDiff_coeff_truncTotalFamily d.degree (f := g) fun s e _ ↦ hg s e
  have hfun : (fun u ↦ coeff d (substComp (f u) (g u) i)) =
      fun u ↦ ∑ e : {e : σ →₀ ℕ // e.degree ≤ d.degree},
        coeff e.1 (f u i) * coeff d (e.1.prod fun s k ↦ (g' u s) ^ k) := by
    funext u
    have htr := congr_arg (fun F ↦ coeff d (F i))
      (truncTotalFamily_substComp_eq_truncTotalFamily (f u) (hg₀ u) d.degree)
    rw [coeff_truncTotalFamily, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      coeff_truncTotalFamily, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)] at htr
    have hpoly : truncTotalFamily d.degree (f u) i =
        ∑ e : {e : σ →₀ ℕ // e.degree ≤ d.degree}, monomial e.1 (coeff e.1 (f u i)) := by
      ext c
      rw [coeff_truncTotalFamily, map_sum]
      simp only [coeff_monomial]
      split_ifs with hc
      · rw [Finset.sum_eq_single ⟨c, hc⟩]
        · simp
        · intro b _ hbc
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hbc
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact (Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ b.2) hc).symm
    have hsub : HasSubst (g' u) := hasSubst_of_constantCoeff_zero fun s ↦ by
      change constantCoeff (truncTotalFamily d.degree (g u) s) = 0
      rw [constantCoeff_truncTotalFamily, hg₀ u s]
    rw [htr, substComp_apply, hpoly, ← substAlgHom_apply hsub, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [show monomial e.1 (coeff e.1 (f u i)) = coeff e.1 (f u i) • monomial e.1 (1 : ℝ) by
      rw [← map_smul, smul_eq_mul, mul_one], map_smul, map_smul, smul_eq_mul,
      substAlgHom_apply, subst_monomial hsub]; simp
  rw [hfun]
  exact ContDiff.sum fun e _ ↦ (hf i e.1).mul (contDiff_coeff_finsupp_prod_pow hg' e.1 d)

private lemma contDiff_matrix_inv_entry {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix σ σ ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun u ↦ M u i j)) (hdet : ∀ u, (M u).det ≠ 0) (i j : σ) :
    ContDiff ℝ ∞ (fun u ↦ (M u)⁻¹ i j) := by
  rw [show (fun u ↦ (M u)⁻¹ i j) = fun u ↦ (M u).det⁻¹ * ((M u).updateRow j (Pi.single i 1)).det
    from funext fun u ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        Matrix.adjugate_apply]]
  refine ((ContDiff.matrix_det hM).inv hdet).mul (ContDiff.matrix_det fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr; simpa only [Matrix.updateRow_self] using contDiff_const
  · simpa only [Matrix.updateRow_ne hr] using hM r c

/-- Multiplication on `CoordAuto σ ℝ` is diffeologically smooth for finite `σ`. -/
instance instDSmoothMul {σ : Type*} [Finite σ] :
    Diffeology.DSmoothMul (CoordAuto σ ℝ) where
  dSmooth_mul := by
    rw [Diffeology.dSmooth_iff]; intro n p hp
    rw [TauCeti.Diffeology.isPlot_prod_iff] at hp; rw [isPlot_iff]
    exact fun i d ↦ contDiff_coeff_substComp (isPlot_iff.mp hp.1) (isPlot_iff.mp hp.2)
      (fun u j ↦ (p u).2.constantCoeff_apply j) i d

private lemma eq_single_one_of_degree_one {σ : Type*} {d : σ →₀ ℕ} (hd : d.degree = 1) :
    ∃ j : σ, d = Finsupp.single j 1 := by
  classical
  have hne : d ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hd; exact zero_ne_one hd
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hle : d j ≤ d.degree := by
    rw [Finsupp.degree_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
  have hdj : d j = 1 := by have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj); omega
  refine ⟨j, Finsupp.ext fun k ↦ ?_⟩
  by_cases hkj : k = j
  · subst hkj; simp [hdj]
  · rw [Finsupp.single_eq_of_ne hkj]; by_contra hk0
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ d x)
      (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hk0)))
      (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hkj), ← Finsupp.degree_apply] at hsum
    have := Nat.pos_of_ne_zero hk0; omega

/-- Inversion on `CoordAuto σ ℝ` is diffeologically smooth for finite `σ`. -/
instance instDSmoothInv {σ : Type*} [Finite σ] :
    Diffeology.DSmoothInv (CoordAuto σ ℝ) where
  dSmooth_inv := by
    classical
    let _ : Fintype σ := Fintype.ofFinite σ
    rw [Diffeology.dSmooth_iff]; intro n p hp
    have hp' : ∀ i d, ContDiff ℝ ∞ (fun u ↦ coeff d (p u i)) := isPlot_iff.mp hp
    have hjacInv := contDiff_matrix_inv_entry
      (M := fun u ↦ originJacobian (p u : σ → MvPowerSeries σ ℝ))
      (fun i j ↦ by simpa only [originJacobian_eq_coeff_single] using hp' i (Finsupp.single j 1))
      (fun u ↦ (p u).isUnit_det_originJacobian.ne_zero)
    have hind : ∀ m : ℕ, ∀ (i : σ) (d : σ →₀ ℕ), d.degree ≤ m →
        ContDiff ℝ ∞ (fun u ↦ coeff d ((p u)⁻¹ i)) := fun m ↦ by
      induction m with
      | zero =>
        intro i d hd
        obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.le_zero.mp hd)
        rw [show (fun u ↦ coeff (0 : σ →₀ ℕ) ((p u)⁻¹ i)) = fun _ ↦ 0 from
          funext fun u ↦ by rw [coeff_zero_eq_constantCoeff, constantCoeff_inv]]
        exact contDiff_const
      | succ k ih =>
        intro i d hd
        by_cases hle : d.degree ≤ k
        · exact ih i d hle
        · have hdeg : d.degree = k + 1 := by omega
          by_cases hk0 : k = 0
          · subst hk0; obtain ⟨j, rfl⟩ := eq_single_one_of_degree_one hdeg
            rw [show (fun u ↦ coeff (Finsupp.single j 1) ((p u)⁻¹ i)) =
                fun u ↦ (originJacobian (p u : σ → MvPowerSeries σ ℝ))⁻¹ i j from funext fun u ↦ by
              rw [← originJacobian_eq_coeff_single, coe_inv,
                originJacobian_formalCoordInv (p u).constantCoeff_apply
                  (p u).isUnit_det_originJacobian]]
            exact hjacInv i j
          · let invF : EuclideanSpace ℝ (Fin n) → σ → MvPowerSeries σ ℝ :=
              fun u ↦ ((p u)⁻¹ : CoordAuto σ ℝ)
            let q := fun u ↦ truncTotalFamily k (invF u)
            let pf := fun u ↦ truncTotalFamily k (p u : σ → MvPowerSeries σ ℝ)
            let h1 := fun u ↦ homogCompFamily 1 (invF u)
            let hk_p := fun u ↦ homogCompFamily (k + 1) (p u : σ → MvPowerSeries σ ℝ)
            have hq := contDiff_coeff_truncTotalFamily k (f := invF) ih
            have hpf := contDiff_coeff_truncTotalFamily k (f := fun u ↦ (p u : σ → _))
              fun r e _ ↦ hp' r e
            have hh1 := contDiff_coeff_homogCompFamily 1 (f := invF) fun r e he ↦ ih r e (by omega)
            have hhk_p := contDiff_coeff_homogCompFamily (k + 1) (f := fun u ↦ (p u : σ → _))
              fun r e _ ↦ hp' r e
            have hq0 : ∀ u r, constantCoeff (q u r) = 0 := fun u r ↦ by
              change constantCoeff (truncTotalFamily k (invF u) r) = 0
              rw [constantCoeff_truncTotalFamily, constantCoeff_inv]
            have hformula : (fun u ↦ coeff d ((p u)⁻¹ i)) =
                fun u ↦ -∑ j : σ, (originJacobian (p u : σ → MvPowerSeries σ ℝ))⁻¹ i j *
                  (coeff d (substComp (pf u) (q u) j) +
                    coeff d (substComp (hk_p u) (h1 u) j)) := by
              funext u
              let J := originJacobian (p u : σ → MvPowerSeries σ ℝ)
              have hcomp := homogCompFamily_succ_substComp (p u).constantCoeff_apply
                (constantCoeff_inv (p u)) (Nat.one_le_iff_ne_zero.mpr hk0)
              rw [substComp_coe_inv_right (p u),
                homogCompFamily_X_of_ne (by omega : k + 1 ≠ 1)] at hcomp
              have hlin : homogCompFamily 1 (p u : σ → MvPowerSeries σ ℝ) = linearFamily J := by
                funext r; ext e; rw [coeff_homogCompFamily, linearFamily_apply, map_sum]
                by_cases he : e.degree = 1
                · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
                  obtain ⟨s, rfl⟩ := eq_single_one_of_degree_one he
                  rw [Finset.sum_eq_single s (fun t _ hts ↦ by
                      simp [coeff_X, (Finsupp.single_left_inj one_ne_zero).ne.mpr hts.symm])
                    (fun h ↦ absurd (Finset.mem_univ _) h)]
                  rw [coeff_C_mul, coeff_X, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
                  exact (originJacobian_eq_coeff_single _ r s).symm
                · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
                  exact (Finset.sum_eq_zero fun t _ ↦ by
                    have hne : e ≠ Finsupp.single t 1 := fun h0 ↦
                      he (by rw [h0, Finsupp.degree_single])
                    simp [coeff_C_mul, coeff_X, hne]).symm
              have hvec : J *ᵥ (fun l ↦ coeff d ((p u)⁻¹ l)) =
                  fun j ↦ -(coeff d (substComp (pf u) (q u) j) +
                    coeff d (substComp (hk_p u) (h1 u) j)) := by
                funext j
                have hj := congr_arg (fun F ↦ coeff d (F j)) hcomp
                simp only [Pi.zero_apply, Pi.add_apply, map_zero, map_add,
                  coeff_homogCompFamily, ite_eq_left_iff.mpr (fun h ↦ absurd hdeg h)] at hj
                rw [hlin, substComp_linearFamily_left, map_sum] at hj
                have hsum_eq :
                    ∑ l : σ, coeff d (C (J j l) * homogCompFamily (k + 1) (invF u) l) =
                      (J *ᵥ fun l ↦ coeff d ((p u)⁻¹ l)) j :=
                  Finset.sum_congr rfl fun l _ ↦ by
                    rw [coeff_C_mul, coeff_homogCompFamily,
                      ite_eq_left_iff.mpr (fun h ↦ absurd hdeg h)]
                rw [hsum_eq] at hj
                change 0 = coeff d (substComp (pf u) (q u) j) +
                    (J *ᵥ fun l ↦ coeff d ((p u)⁻¹ l)) j +
                    coeff d (substComp (hk_p u) (h1 u) j) at hj
                linarith
              have hinv :
                  (J⁻¹ *ᵥ (J *ᵥ fun l ↦ coeff d ((p u)⁻¹ l))) i = coeff d ((p u)⁻¹ i) := by
                rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (p u).isUnit_det_originJacobian,
                  Matrix.one_mulVec]
              rw [← hinv, hvec]
              simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]; rfl
            rw [hformula]
            exact ContDiff.neg (ContDiff.sum fun j _ ↦ (hjacInv i j).mul
              ((contDiff_coeff_substComp hpf hq hq0 j d).add
                (contDiff_coeff_substComp hhk_p hh1
                  (fun u r ↦ constantCoeff_homogCompFamily one_ne_zero _ r) j d)))
    rw [isPlot_iff]; exact fun i d ↦ hind d.degree i d le_rfl

/-- For finite `σ`, `CoordAuto σ ℝ` with its projective-limit diffeology is a diffeological
group. -/
instance instIsDiffeologicalGroup {σ : Type*} [Finite σ] :
    Diffeology.IsDiffeologicalGroup (CoordAuto σ ℝ) where

end CoordAuto

end MvPowerSeries
