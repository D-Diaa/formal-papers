module

public import PaperLib.Combinatorics.Configuration.BezoutLines

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import PaperLib.Combinatorics.Configuration.FlecnodeJets

/-!
# Double-Flecnode Surfaces of Degree at Least 3

Proves that for any irreducible real polynomial `f ∈ ℝ[X₀, X₁, X₂]` of total degree `d ≥ 3`,
there exists a polynomial `K ∈ ℝ[X₀, X₁, X₂]` not divisible by `f` of total degree at most `40 d`
that vanishes at every regular point of `Z(f)` lying on at least two distinct affine lines
contained in `Z(f)`.

Using the jet polynomials `(polyA, polyB, polyC, polyG1, polyG4)`, analytic implicit graph
`exists_analytic_graph_ball`, and Flat-Point Lemma `not_dvd_all_flat_of_two_le` from
`PaperLib.Combinatorics.Configuration.FlecnodeJets`, we integrate the two smooth asymptotic line
fields via Picard–Lindelöf (`IsPicardLindelof`), show their integral curves lift to straight lines
in `Z(f)`, construct a nonzero degree `≤ 2` polynomial vanishing on three transversal ruling lines,
and derive a contradiction to `3 ≤ f.totalDegree` via `dvd_of_vanish_on_graph_ball`.

## Main results

- `PaperLib.Configuration.exists_poly_vanishing_on_regular_twoRich_of_irred_three_le`: for
  irreducible `f ∈ ℝ[X₀, X₁, X₂]` with `3 ≤ f.totalDegree`, produces `K` with `¬ f ∣ K` and
  `K.totalDegree ≤ 40 * f.totalDegree` vanishing at every regular point of `Z(f)` lying on two
  distinct affine lines in `Z(f)`.

## References

- L. Guth, N. H. Katz, *On the Erdős distinct distances problem in the plane*, Annals of
  Mathematics 181 (2015), 155–190.
- G. Salmon, *A Treatise on the Analytic Geometry of Three Dimensions*, Hodges, Foster & Co.
  (1882), Chapter XVII (Flecnode Curve).
-/

public section

namespace PaperLib.Configuration

open scoped Polynomial

/-! ### Section 1: Picard–Lindelöf Straight-Line Lemma Along an Asymptotic Field -/

/-- Local existence of a `C¹` integral curve for a `C¹` vector field on an open set in `ℝ²`. -/
private lemma exists_integral_curve {V : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {w : Fin 2 → ℝ}
    {s : Set (Fin 2 → ℝ)} (hs : IsOpen s) (hw : w ∈ s) (hV : ContDiffAt ℝ 1 V w) :
    ∃ (δ : ℝ) (γ : ℝ → (Fin 2 → ℝ)), 0 < δ ∧ γ 0 = w ∧
      (∀ t ∈ Set.Ioo (-δ) δ, γ t ∈ s) ∧
      (∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt γ (V (γ t)) t) := by
  obtain ⟨ε, hε, a, r, L, K, _, hpl_all⟩ := IsPicardLindelof.of_contDiffAt_one hV
  have hpl := hpl_all 0
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (Metric.mem_closedBall_self r.coe_nonneg)
  let γ : ℝ → (Fin 2 → ℝ) := (ODE.FunSpace.next hpl
    (Metric.mem_closedBall_self r.coe_nonneg) α).compProj
  have hγ_cont : Continuous γ := ODE.FunSpace.continuous_compProj _
  have hγ0 : γ 0 = w := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
    change (ODE.FunSpace.next hpl (Metric.mem_closedBall_self r.coe_nonneg) α).compProj 0 = w
    rw [ODE.FunSpace.compProj_of_mem h0mem]
    exact ODE.FunSpace.next_apply₀ hpl (Metric.mem_closedBall_self r.coe_nonneg) α
  have hγ_eq : ∀ t ∈ Set.Icc (0 - ε) (0 + ε), γ t = ODE.picard (fun _ ↦ V) 0 w γ t := fun t ht ↦ by
    dsimp only [γ]
    rw [ODE.FunSpace.compProj_apply, ODE.FunSpace.next_apply, hα.eq, Set.projIcc_of_mem _ ht]
  have hγ_ball : ∀ t ∈ Set.Icc (0 - ε) (0 + ε), γ t ∈ Metric.closedBall w a := fun t _ ↦
    ODE.FunSpace.compProj_mem_closedBall _ hpl.mul_max_le
  have hnhds : γ ⁻¹' s ∈ nhds (0 : ℝ) :=
    hγ_cont.continuousAt.preimage_mem_nhds (hs.mem_nhds (by rwa [hγ0]))
  obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ := min ε δ'
  have hδ : 0 < δ := lt_min hε hδ'
  refine ⟨δ, γ, hδ, hγ0, ?_, ?_⟩
  · intro t ht
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right ε δ'], by linarith [ht.2, min_le_right ε δ']⟩
  · intro t ht
    have ht_Ioo : t ∈ Set.Ioo (0 - ε) (0 + ε) :=
      ⟨by linarith [ht.1, min_le_left ε δ'], by linarith [ht.2, min_le_left ε δ']⟩
    have ht_Icc : t ∈ Set.Icc (0 - ε) (0 + ε) := Set.Ioo_subset_Icc_self ht_Ioo
    have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
    have hpic_d :
        HasDerivWithinAt (ODE.picard (fun _ ↦ V) 0 w γ) (V (γ t)) (Set.Icc (0 - ε) (0 + ε)) t :=
      ODE.hasDerivWithinAt_picard_Icc h0_Icc hpl.continuousOn_uncurry hγ_cont.continuousOn
        hγ_ball w ht_Icc
    have hγ_d : HasDerivWithinAt γ (V (γ t)) (Set.Icc (0 - ε) (0 + ε)) t :=
      hpic_d.congr hγ_eq (hγ_eq t ht_Icc)
    exact hγ_d.hasDerivAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)

/-- If a `C¹` nowhere-vanishing vector field `V` on `Metric.ball w₀ r` is an asymptotic direction
field for `Z(f)` (`Q(V) = 0`, `C(V) = 0`, `Δ = B² - A C > 0`), then through every point
`![w 0, w 1, φ w]` (`w ∈ Metric.ball w₀ r`), the tangent line in direction `L(w)` lies in `Z(f)`. -/
private lemma line_in_zeroSet_of_asymptotic_field {f : MvPolynomial (Fin 3) ℝ}
    {φ : (Fin 2 → ℝ) → ℝ} {V : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {w₀ : Fin 2 → ℝ} {r : ℝ}
    (hφ_cd : ∀ w ∈ Metric.ball w₀ r, ContDiffAt ℝ ⊤ φ w)
    (hφ_f : ∀ w ∈ Metric.ball w₀ r, MvPolynomial.eval ![w 0, w 1, φ w] f = 0)
    (hφ_fz : ∀ w ∈ Metric.ball w₀ r,
      MvPolynomial.eval ![w 0, w 1, φ w] (MvPolynomial.pderiv 2 f) ≠ 0)
    (hV_cd : ∀ w ∈ Metric.ball w₀ r, ContDiffAt ℝ 1 V w)
    (hV_ne : ∀ w ∈ Metric.ball w₀ r, V w ≠ 0)
    (hΔ_pos : ∀ w ∈ Metric.ball w₀ r,
      0 < MvPolynomial.eval ![w 0, w 1, φ w] (polyB f) ^ 2 -
        MvPolynomial.eval ![w 0, w 1, φ w] (polyA f) *
        MvPolynomial.eval ![w 0, w 1, φ w] (polyC f))
    (hQV : ∀ w ∈ Metric.ball w₀ r,
      MvPolynomial.eval ![w 0, w 1, φ w] (polyA f) * (V w 0) ^ 2 +
      2 * MvPolynomial.eval ![w 0, w 1, φ w] (polyB f) * (V w 0) * (V w 1) +
      MvPolynomial.eval ![w 0, w 1, φ w] (polyC f) * (V w 1) ^ 2 = 0)
    (hCV : ∀ w ∈ Metric.ball w₀ r,
      MvPolynomial.eval ![w 0, w 1, φ w] (polyP0 f) * (V w 0) ^ 3 +
      3 * MvPolynomial.eval ![w 0, w 1, φ w] (polyP1 f) * (V w 0) ^ 2 * (V w 1) +
      3 * MvPolynomial.eval ![w 0, w 1, φ w] (polyP2 f) * (V w 0) * (V w 1) ^ 2 +
      MvPolynomial.eval ![w 0, w 1, φ w] (polyP3 f) * (V w 1) ^ 3 = 0)
    {w : Fin 2 → ℝ} (hw : w ∈ Metric.ball w₀ r) :
    let z' := -(MvPolynomial.eval ![w 0, w 1, φ w] (MvPolynomial.pderiv 0 f) * V w 0 +
      MvPolynomial.eval ![w 0, w 1, φ w] (MvPolynomial.pderiv 1 f) * V w 1) /
      MvPolynomial.eval ![w 0, w 1, φ w] (MvPolynomial.pderiv 2 f)
    ∀ s : ℝ, MvPolynomial.eval (![w 0, w 1, φ w] + s • ![V w 0, V w 1, z']) f = 0 := by
  intro z'
  obtain ⟨δ, γ, hδ, hγ0, hγ_mem, hγ_d⟩ :=
    exists_integral_curve Metric.isOpen_ball hw (hV_cd w hw)
  let Γ : ℝ → (Fin 3 → ℝ) := fun t ↦ ![γ t 0, γ t 1, φ (γ t)]
  let z1 : ℝ → ℝ := fun t ↦
    -(MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 0 f) * V (γ t) 0 +
      MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 1 f) * V (γ t) 1) /
    MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f)
  let Γ1 : ℝ → (Fin 3 → ℝ) := fun t ↦ ![V (γ t) 0, V (γ t) 1, z1 t]
  have hγ_coord : ∀ t ∈ Set.Ioo (-δ) δ, ∀ j : Fin 2,
      HasDerivAt (fun s ↦ γ s j) (V (γ t) j) t := fun t ht j ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
        t (hγ_d t ht)
  have hΓ_d : ∀ t ∈ Set.Ioo (-δ) δ, ∀ i : Fin 3,
      HasDerivAt (fun s ↦ Γ s i) (Γ1 t i) t := by
    intro t ht
    have hφ_d : HasDerivAt (fun s ↦ φ (γ s)) (fderiv ℝ φ (γ t) (V (γ t))) t :=
      ((hφ_cd (γ t) (hγ_mem t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (hγ_d t ht)
    have hΓ_tmp : ∀ i : Fin 3,
        HasDerivAt (fun s ↦ Γ s i) (![V (γ t) 0, V (γ t) 1, fderiv ℝ φ (γ t) (V (γ t))] i) t := by
      intro i; match i with
      | 0 => exact hγ_coord t ht 0
      | 1 => exact hγ_coord t ht 1
      | 2 => exact hφ_d
    have hf_d := hasDerivAt_eval_comp f hΓ_tmp
    have hf_0 : HasDerivAt (fun s ↦ MvPolynomial.eval (Γ s) f) 0 t := by
      have hloc : (fun s ↦ MvPolynomial.eval (Γ s) f) =ᶠ[nhds t] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact hφ_f (γ s) (hγ_mem s hs)
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc
    have heq := hf_d.unique hf_0
    rw [Fin.sum_univ_three] at heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at heq
    have hfz_t : MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) ≠ 0 :=
      hφ_fz (γ t) (hγ_mem t ht)
    have hz1_eq : fderiv ℝ φ (γ t) (V (γ t)) = z1 t := by
      dsimp [z1]; field_simp [hfz_t]; linarith
    intro i; match i with
    | 0 => exact hγ_coord t ht 0
    | 1 => exact hγ_coord t ht 1
    | 2 => change HasDerivAt (fun s ↦ φ (γ s)) (z1 t) t; rwa [← hz1_eq]
  let γ2 : ℝ → (Fin 2 → ℝ) := fun t ↦ fderiv ℝ V (γ t) (V (γ t))
  have hV_comp_d : ∀ t ∈ Set.Ioo (-δ) δ, ∀ j : Fin 2,
      HasDerivAt (fun s ↦ V (γ s) j) (γ2 t j) t := fun t ht j ↦ by
    have hVd : HasDerivAt (fun s ↦ V (γ s)) (γ2 t) t :=
      ((hV_cd (γ t) (hγ_mem t ht)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        (hγ_d t ht)
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
        t hVd
  have hz1_diff : ∀ t ∈ Set.Ioo (-δ) δ, ∃ a : ℝ, HasDerivAt z1 a t := by
    intro t ht
    have hfz_t : MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) ≠ 0 :=
      hφ_fz (γ t) (hγ_mem t ht)
    have hnum := (((hasDerivAt_eval_comp (MvPolynomial.pderiv 0 f) (hΓ_d t ht)).fun_mul
        (hV_comp_d t ht 0)).fun_add
      ((hasDerivAt_eval_comp (MvPolynomial.pderiv 1 f) (hΓ_d t ht)).fun_mul
        (hV_comp_d t ht 1))).fun_neg
    have hden := hasDerivAt_eval_comp (MvPolynomial.pderiv 2 f) (hΓ_d t ht)
    exact ⟨_, hnum.fun_div hden hfz_t⟩
  -- Key step: `Γ1 t` and its derivative `Γ2 t` are collinear for every `t ∈ Ioo (-δ) δ`
  have hcollinear : ∀ t ∈ Set.Ioo (-δ) δ, ∃ Γ2 : Fin 3 → ℝ,
      (∀ i : Fin 3, HasDerivAt (fun s ↦ Γ1 s i) (Γ2 i) t) ∧
      (∀ i j : Fin 3, Γ1 t i * Γ2 j = Γ1 t j * Γ2 i) := by
    intro t ht
    obtain ⟨z2, hz2⟩ := hz1_diff t ht
    let Γ2 : Fin 3 → ℝ := ![γ2 t 0, γ2 t 1, z2]
    have hΓ1_d : ∀ i : Fin 3, HasDerivAt (fun s ↦ Γ1 s i) (Γ2 i) t := fun i ↦ by
      match i with
      | 0 => exact hV_comp_d t ht 0
      | 1 => exact hV_comp_d t ht 1
      | 2 => exact hz2
    refine ⟨Γ2, hΓ1_d, ?_⟩
    have hfz_t : MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) ≠ 0 :=
      hφ_fz (γ t) (hγ_mem t ht)
    have htan : ∀ s ∈ Set.Ioo (-δ) δ,
        ∑ i : Fin 3, MvPolynomial.eval (Γ s) (MvPolynomial.pderiv i f) * Γ1 s i = 0 := fun s hs ↦ by
      have hfz_s : MvPolynomial.eval (Γ s) (MvPolynomial.pderiv 2 f) ≠ 0 :=
        hφ_fz (γ s) (hγ_mem s hs)
      rw [Fin.sum_univ_three]
      dsimp [Γ1, z1]; field_simp [hfz_s]; ring
    have hQ_zero : ∀ s ∈ Set.Ioo (-δ) δ,
        ∑ i : Fin 3, ∑ j : Fin 3,
          MvPolynomial.eval (Γ s) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
            Γ1 s i * Γ1 s j = 0 := fun s hs ↦ by
      have hfz_s : MvPolynomial.eval (Γ s) (MvPolynomial.pderiv 2 f) ≠ 0 :=
        hφ_fz (γ s) (hγ_mem s hs)
      have h := eval_hessian_tangent f (Γ s) (Γ1 s) (Γ1 s) (htan s hs) (htan s hs)
      have hqv := hQV (γ s) (hγ_mem s hs)
      have hrhs0 : MvPolynomial.eval (Γ s) (polyA f) * Γ1 s 0 * Γ1 s 0 +
          MvPolynomial.eval (Γ s) (polyB f) * (Γ1 s 0 * Γ1 s 1 + Γ1 s 1 * Γ1 s 0) +
          MvPolynomial.eval (Γ s) (polyC f) * Γ1 s 1 * Γ1 s 1 = 0 := by
        dsimp [Γ, Γ1]; linarith
      rw [hrhs0] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hfz_s)
    have htan2 : ∑ i : Fin 3, MvPolynomial.eval (Γ t) (MvPolynomial.pderiv i f) * Γ2 i = 0 := by
      have hd := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (hasDerivAt_eval_comp (MvPolynomial.pderiv i f) (hΓ_d t ht)).fun_mul (hΓ1_d i)
      have h0 : HasDerivAt
          (fun s ↦ ∑ i : Fin 3, MvPolynomial.eval (Γ s) (MvPolynomial.pderiv i f) * Γ1 s i)
          0 t := by
        have hloc : (fun s ↦ ∑ i : Fin 3,
            MvPolynomial.eval (Γ s) (MvPolynomial.pderiv i f) * Γ1 s i) =ᶠ[nhds t] fun _ ↦ 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact htan s hs
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc
      have heq := hd.unique h0
      simp only [Finset.sum_add_distrib, Finset.sum_mul] at heq
      have hfirst : (∑ i : Fin 3, ∑ j : Fin 3,
          MvPolynomial.eval (Γ t) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
            Γ1 t j * Γ1 t i) = 0 := by
        rw [← hQ_zero t ht]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hH12 : ∑ i : Fin 3, ∑ j : Fin 3,
        MvPolynomial.eval (Γ t) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
          Γ1 t i * Γ2 j = 0 := by
      have hd := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
          ((hasDerivAt_eval_comp (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))
            (hΓ_d t ht)).fun_mul (hΓ1_d i)).fun_mul (hΓ1_d j)
      have h0 : HasDerivAt
          (fun s ↦ ∑ i : Fin 3, ∑ j : Fin 3,
            MvPolynomial.eval (Γ s) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
              Γ1 s i * Γ1 s j) 0 t := by
        have hloc : (fun s ↦ ∑ i : Fin 3, ∑ j : Fin 3,
            MvPolynomial.eval (Γ s) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
              Γ1 s i * Γ1 s j) =ᶠ[nhds t] fun _ ↦ 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hQ_zero s hs
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc
      have heq := hd.unique h0
      have hC0 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          MvPolynomial.eval (Γ t)
            (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) *
            Γ1 t i * Γ1 t j * Γ1 t k = 0 := by
        have h := eval_cubic_tangent f (Γ t) (Γ1 t) (htan t ht)
        have hcv := hCV (γ t) (hγ_mem t ht)
        dsimp [Γ, Γ1] at h ⊢
        rw [hcv] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hfz_t)
      have hsum_eq :
          (∑ i : Fin 3, ∑ j : Fin 3,
            (((∑ k : Fin 3, MvPolynomial.eval (Γ t)
                (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) *
                Γ1 t k) * Γ1 t i +
              MvPolynomial.eval (Γ t) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) * Γ2 i) *
              Γ1 t j +
            MvPolynomial.eval (Γ t) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
              Γ1 t i * Γ2 j)) =
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            MvPolynomial.eval (Γ t)
              (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) *
              Γ1 t i * Γ1 t j * Γ1 t k) +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            MvPolynomial.eval (Γ t) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
              Γ1 t i * Γ2 j) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        have hswap : (∑ i : Fin 3, ∑ j : Fin 3,
            MvPolynomial.eval (Γ t) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
              Γ2 i * Γ1 t j) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            MvPolynomial.eval (Γ t) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
              Γ1 t i * Γ2 j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [MvPolynomial.pderiv_comm i j]; ring
        have hc3 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            MvPolynomial.eval (Γ t)
              (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) *
              Γ1 t k * Γ1 t i * Γ1 t j) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            MvPolynomial.eval (Γ t)
              (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) *
              Γ1 t i * Γ1 t j * Γ1 t k :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hswap, hc3]; ring
      rw [hsum_eq, hC0, zero_add] at heq
      linarith
    have hcross2d : Γ1 t 0 * Γ2 1 - Γ1 t 1 * Γ2 0 = 0 := by
      let A := MvPolynomial.eval (Γ t) (polyA f)
      let B := MvPolynomial.eval (Γ t) (polyB f)
      let C := MvPolynomial.eval (Γ t) (polyC f)
      have hΔ : 0 < B ^ 2 - A * C := hΔ_pos (γ t) (hγ_mem t ht)
      have hq1 : A * Γ1 t 0 ^ 2 + 2 * B * Γ1 t 0 * Γ1 t 1 + C * Γ1 t 1 ^ 2 = 0 := by
        dsimp [A, B, C, Γ, Γ1]; exact hQV (γ t) (hγ_mem t ht)
      have hq12 : A * Γ1 t 0 * Γ2 0 + B * (Γ1 t 0 * Γ2 1 + Γ1 t 1 * Γ2 0) +
          C * Γ1 t 1 * Γ2 1 = 0 := by
        have h := eval_hessian_tangent f (Γ t) (Γ1 t) Γ2 (htan t ht) htan2
        rw [hH12, mul_zero] at h; exact h.symm
      let u0 := A * Γ1 t 0 + B * Γ1 t 1
      let u1 := B * Γ1 t 0 + C * Γ1 t 1
      have hu_dot1 : u0 * Γ1 t 0 + u1 * Γ1 t 1 = 0 := by dsimp [u0, u1]; linarith
      have hu_dot2 : u0 * Γ2 0 + u1 * Γ2 1 = 0 := by dsimp [u0, u1]; linarith
      have hu_ne : u0 ≠ 0 ∨ u1 ≠ 0 := by
        by_contra hu0; push Not at hu0
        have h0 : (B ^ 2 - A * C) * Γ1 t 0 = B * u1 - C * u0 := by dsimp [u0, u1]; ring
        have h1 : (B ^ 2 - A * C) * Γ1 t 1 = B * u0 - A * u1 := by dsimp [u0, u1]; ring
        rw [hu0.1, hu0.2] at h0 h1
        have hV0 : V (γ t) 0 = 0 :=
          (mul_eq_zero.mp (by dsimp [Γ1] at h0; linarith)).resolve_left (ne_of_gt hΔ)
        have hV1 : V (γ t) 1 = 0 :=
          (mul_eq_zero.mp (by dsimp [Γ1] at h1; linarith)).resolve_left (ne_of_gt hΔ)
        apply hV_ne (γ t) (hγ_mem t ht)
        ext i; fin_cases i
        · exact hV0
        · exact hV1
      rcases hu_ne with h0 | h1
      · have : u0 * (Γ1 t 0 * Γ2 1 - Γ1 t 1 * Γ2 0) = 0 := by
          linear_combination Γ2 1 * hu_dot1 - Γ1 t 1 * hu_dot2
        exact (mul_eq_zero.mp this).resolve_left h0
      · have : u1 * (Γ1 t 0 * Γ2 1 - Γ1 t 1 * Γ2 0) = 0 := by
          linear_combination Γ1 t 0 * hu_dot2 - Γ2 0 * hu_dot1
        exact (mul_eq_zero.mp this).resolve_left h1
    intro i j
    have h1 := htan t ht; have h2 := htan2
    rw [Fin.sum_univ_three] at h1 h2
    have hmul : MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) *
        (Γ1 t i * Γ2 j - Γ1 t j * Γ2 i) = 0 := by
      match i, j with
      | 0, 0 => ring
      | 0, 1 => linear_combination MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) * hcross2d
      | 0, 2 => linear_combination Γ1 t 0 * h2 - Γ2 0 * h1 -
                  MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 1 f) * hcross2d
      | 1, 0 => linear_combination -MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) * hcross2d
      | 1, 1 => ring
      | 1, 2 => linear_combination Γ1 t 1 * h2 - Γ2 1 * h1 +
                  MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 0 f) * hcross2d
      | 2, 0 => linear_combination -Γ1 t 0 * h2 + Γ2 0 * h1 +
                  MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 1 f) * hcross2d
      | 2, 1 => linear_combination -Γ1 t 1 * h2 + Γ2 1 * h1 -
                  MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 0 f) * hcross2d
      | 2, 2 => ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfz_t)
  -- Pick coordinate `k₀` with `Γ1 0 k₀ ≠ 0`, shrink interval, and integrate by MVT
  have hΓ1_0_ne : Γ1 0 ≠ 0 := fun h0 ↦ hV_ne w hw (by
    ext i; match i with
    | 0 => simpa [Γ1, hγ0] using congr_fun h0 0
    | 1 => simpa [Γ1, hγ0] using congr_fun h0 1)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, Γ1 0 k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hΓ1_0_ne (funext h)
  have hΓ1_cont : ContinuousAt (fun s ↦ Γ1 s k₀) 0 := by
    obtain ⟨Γ2, hΓ1_d, _⟩ := hcollinear 0 ⟨by linarith, hδ⟩
    exact (hΓ1_d k₀).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_ne⟩ := Metric.eventually_nhds_iff.mp (hΓ1_cont.eventually_ne hk₀)
  let δ' := min δ δ₁
  have hδ' : 0 < δ' := lt_min hδ hδ₁
  have hk₀_ne : ∀ t ∈ Set.Ioo (-δ') δ', Γ1 t k₀ ≠ 0 := fun t ht ↦ hδ₁_ne (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right δ δ₁], by linarith [ht.2, min_le_right δ δ₁]⟩)
  have hsub_δ : Set.Ioo (-δ') δ' ⊆ Set.Ioo (-δ) δ := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left δ δ₁], by linarith [ht.2, min_le_left δ δ₁]⟩
  have hratio_const : ∀ i : Fin 3, ∀ t ∈ Set.Ioo (-δ') δ',
      Γ1 t i = Γ1 t k₀ * (Γ1 0 i / Γ1 0 k₀) := by
    intro i t ht
    have hq_d : ∀ s ∈ Set.Ioo (-δ') δ', HasDerivAt (fun τ ↦ Γ1 τ i / Γ1 τ k₀) 0 s := fun s hs ↦ by
      obtain ⟨Γ2, hΓ1_d, hcol⟩ := hcollinear s (hsub_δ hs)
      have h1 := (hΓ1_d i).fun_div (hΓ1_d k₀) (hk₀_ne s hs)
      have hnum0 : (Γ2 i * Γ1 s k₀ - Γ1 s i * Γ2 k₀) / Γ1 s k₀ ^ 2 = 0 := by
        have := hcol i k₀; rw [show Γ2 i * Γ1 s k₀ - Γ1 s i * Γ2 k₀ = 0 by linarith, zero_div]
      rwa [hnum0] at h1
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hq_d s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hq_d s hs).deriv) ht ⟨by linarith, hδ'⟩
    have hne := hk₀_ne t ht
    rw [div_eq_iff hne] at hconst
    linarith
  have hΓ_line : ∀ t ∈ Set.Ioo (-δ') δ',
      Γ t = Γ 0 + ((Γ t k₀ - Γ 0 k₀) / Γ1 0 k₀) • Γ1 0 := by
    intro t ht; ext i
    have hd0 : ∀ s ∈ Set.Ioo (-δ') δ',
        HasDerivAt (fun τ ↦ Γ τ i - (Γ τ k₀ - Γ 0 k₀) * (Γ1 0 i / Γ1 0 k₀)) 0 s := fun s hs ↦ by
      have h1 := (hΓ_d s (hsub_δ hs) i).fun_sub
        (((hΓ_d s (hsub_δ hs) k₀).fun_sub (hasDerivAt_const s (Γ 0 k₀))).mul_const
          (Γ1 0 i / Γ1 0 k₀))
      rw [sub_zero, hratio_const i s hs, sub_self] at h1; exact h1
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hd0 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hd0 s hs).deriv) ht ⟨by linarith, hδ'⟩
    simp only [sub_self, zero_mul, sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconst ⊢
    field_simp [hk₀] at hconst ⊢; linarith
  let p0 : Fin 3 → ℝ := ![w 0, w 1, φ w]
  let d0 : Fin 3 → ℝ := ![V w 0, V w 1, z']
  have hΓ0_eq : Γ 0 = p0 := by simp [Γ, p0, hγ0]
  have hΓ10_eq : Γ1 0 = d0 := by simp [Γ1, d0, z1, z', hγ0, Γ]
  have hP_eval_gen : ∀ (Q : MvPolynomial (Fin 3) ℝ) (s : ℝ),
      (MvPolynomial.aeval (fun i ↦ Polynomial.C (p0 i) + Polynomial.C (d0 i) * Polynomial.X)
        Q).eval s = MvPolynomial.eval (p0 + s • d0) Q := fun Q s ↦ by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add g h hg hh => simp only [map_add, Polynomial.eval_add] at hg hh ⊢; rw [hg, hh]
    | mul_X g i hg =>
      simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hg ⊢
      rw [hg]; ring
  let P : ℝ[X] :=
    MvPolynomial.aeval (fun i ↦ Polynomial.C (p0 i) + Polynomial.C (d0 i) * Polynomial.X) f
  have hP_eval : ∀ s : ℝ, P.eval s = MvPolynomial.eval (p0 + s • d0) f := hP_eval_gen f
  have hP0 : P = 0 := by
    by_contra hPne
    let ψ : ℝ → ℝ := fun t ↦ (Γ t k₀ - Γ 0 k₀) / Γ1 0 k₀
    have hψ_d : ∀ t ∈ Set.Ioo (-δ') δ', HasDerivAt ψ (Γ1 t k₀ / Γ1 0 k₀) t := fun t ht ↦ by
      have h1 := ((hΓ_d t (hsub_δ ht) k₀).fun_sub (hasDerivAt_const t (Γ 0 k₀))).div_const
        (Γ1 0 k₀)
      simpa [ψ] using h1
    have hψ_pos : ∀ t ∈ Set.Ioo (-δ') δ', 0 < Γ1 t k₀ / Γ1 0 k₀ := fun t ht ↦ by
      have hcont : ContinuousOn (fun s ↦ Γ1 s k₀ / Γ1 0 k₀) (Set.Ioo (-δ') δ') := fun s hs ↦
        ((hcollinear s (hsub_δ hs)).choose_spec.1 k₀).continuousAt.continuousWithinAt.div_const _
      have hne0 : ∀ s ∈ Set.Ioo (-δ') δ', Γ1 s k₀ / Γ1 0 k₀ ≠ 0 := fun s hs ↦
        div_ne_zero (hk₀_ne s hs) hk₀
      have h0val : Γ1 0 k₀ / Γ1 0 k₀ = 1 := div_self hk₀
      by_contra hle; push Not at hle
      have hlt : Γ1 t k₀ / Γ1 0 k₀ < 0 := lt_of_le_of_ne hle (hne0 t ht)
      have hsub_u : Set.uIcc 0 t ⊆ Set.Ioo (-δ') δ' := fun x hx ↦ by
        rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨c, hc_mem, hc_val⟩ := intermediate_value_uIcc (hcont.mono hsub_u)
        (show (0 : ℝ) ∈ Set.uIcc (Γ1 0 k₀ / Γ1 0 k₀) (Γ1 t k₀ / Γ1 0 k₀) by
          rw [h0val]; exact Set.mem_uIcc.mpr (Or.inr ⟨le_of_lt hlt, zero_le_one⟩))
      exact hne0 c (hsub_u hc_mem) hc_val
    have hψ_inj : Set.InjOn ψ (Set.Ioo (-δ') δ') :=
      (strictMonoOn_of_deriv_pos (convex_Ioo (-δ') δ')
        (fun t ht ↦ (hψ_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ by rw [interior_Ioo] at ht; rw [(hψ_d t ht).deriv]; exact hψ_pos t ht)).injOn
    have himg_inf : (ψ '' Set.Ioo (-δ') δ').Infinite :=
      (Set.Ioo_infinite (by linarith)).image hψ_inj
    have hsub_roots : ψ '' Set.Ioo (-δ') δ' ⊆ (P.roots.toFinset : Set ℝ) := by
      rintro s ⟨t, ht, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
        Polynomial.IsRoot.def, hP_eval]
      rw [← hΓ0_eq, ← hΓ10_eq, ← hΓ_line t ht]
      exact hφ_f (γ t) (hγ_mem t (hsub_δ ht))
    exact himg_inf (P.roots.toFinset.finite_toSet.subset hsub_roots)
  intro s
  rw [← hP_eval, hP0, Polynomial.eval_zero]

/-! ### Section 2: Double-Flecnode Lemma (Degree `≥ 3`) -/

/-- **Double-Flecnode Lemma.** If `f ∈ ℝ[X₀, X₁, X₂]` is irreducible with `3 ≤ f.totalDegree`,
and `x₀ ∈ Z(f)` is a non-flat regular point with `∂₂ f(x₀) ≠ 0` lying on two distinct affine lines
in `Z(f)`, then `f` cannot divide both `polyG1 f` and `polyG4 f`. -/
private lemma not_dvd_both_minors_of_three_le {f : MvPolynomial (Fin 3) ℝ}
    (hf_irr : Irreducible f) (hf_deg : 3 ≤ f.totalDegree)
    {x₀ : Fin 3 → ℝ} (hx₀ : MvPolynomial.eval x₀ f = 0)
    (hfz : MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f) ≠ 0)
    (hnonflat : MvPolynomial.eval x₀ (polyA f) ≠ 0 ∨ MvPolynomial.eval x₀ (polyB f) ≠ 0 ∨
      MvPolynomial.eval x₀ (polyC f) ≠ 0)
    {ℓ₁ ℓ₂ : Set (Fin 3 → ℝ)} (hℓ₁ : IsAffineLine ℓ₁) (hℓ₂ : IsAffineLine ℓ₂) (hne : ℓ₁ ≠ ℓ₂)
    (hx₁ : x₀ ∈ ℓ₁) (hx₂ : x₀ ∈ ℓ₂)
    (hℓ₁f : ∀ y ∈ ℓ₁, MvPolynomial.eval y f = 0)
    (hℓ₂f : ∀ y ∈ ℓ₂, MvPolynomial.eval y f = 0) :
    ¬ (f ∣ polyG1 f ∧ f ∣ polyG4 f) := by
  rintro ⟨⟨QG1, hQG1⟩, ⟨QG4, hQG4⟩⟩
  have hΔ0 : 0 < MvPolynomial.eval x₀ (polyB f) ^ 2 -
      MvPolynomial.eval x₀ (polyA f) * MvPolynomial.eval x₀ (polyC f) :=
    (twoRich_coord2_properties hfz hℓ₁ hℓ₂ hne hx₁ hx₂ hℓ₁f hℓ₂f).1 hnonflat
  obtain ⟨φ, r0, r_u, hr0, hr_u, _, hφ0, hφ_cd, hφ_f, hφ_fz, hφ_uniq⟩ :=
    exists_analytic_graph_ball hx₀ hfz
  let w₀ : Fin 2 → ℝ := ![x₀ 0, x₀ 1]
  let evalG (P : MvPolynomial (Fin 3) ℝ) (w : Fin 2 → ℝ) : ℝ :=
    MvPolynomial.eval ![w 0, w 1, φ w] P
  have h_evalG_cd : ∀ P : MvPolynomial (Fin 3) ℝ, ∀ w ∈ Metric.ball w₀ r0,
      ContDiffAt ℝ 1 (evalG P) w := by
    intro P w hw
    have h1 : ContDiffAt ℝ 1
        (fun q : (Fin 2 → ℝ) × ℝ ↦ MvPolynomial.eval ![q.1 0, q.1 1, q.2] P) (w, φ w) :=
      ((analyticAt_mvPolynomial_eval_prod P (w, φ w)).contDiffAt).of_le le_top
    have hpair : ContDiffAt ℝ 1 (fun u : Fin 2 → ℝ ↦ (u, φ u)) w :=
      contDiffAt_id.prodMk ((hφ_cd w hw).of_le le_top)
    change ContDiffAt ℝ 1
      ((fun q : (Fin 2 → ℝ) × ℝ ↦ MvPolynomial.eval ![q.1 0, q.1 1, q.2] P) ∘
        fun u : Fin 2 → ℝ ↦ (u, φ u)) w
    exact h1.comp w hpair
  let Af := evalG (polyA f)
  let Bf := evalG (polyB f)
  let Cf := evalG (polyC f)
  let Δf : (Fin 2 → ℝ) → ℝ := fun w ↦ Bf w ^ 2 - Af w * Cf w
  have hΔ_cd : ∀ w ∈ Metric.ball w₀ r0, ContDiffAt ℝ 1 Δf w := fun w hw ↦
    ((h_evalG_cd (polyB f) w hw).pow 2).sub
      ((h_evalG_cd (polyA f) w hw).mul (h_evalG_cd (polyC f) w hw))
  have hpt0 : ![w₀ 0, w₀ 1, φ w₀] = x₀ := by ext i; fin_cases i <;> simp [w₀, hφ0]
  have hΔ_w0 : 0 < Δf w₀ := by simpa [Δf, Af, Bf, Cf, evalG, hpt0] using hΔ0
  -- Choose two smooth linearly independent asymptotic fields `V₁, V₂` on `Metric.ball w₀ r`
  have hex_fields : ∃ (V₁ V₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (r : ℝ),
      0 < r ∧ r ≤ r0 ∧
      (∀ w ∈ Metric.ball w₀ r, 0 < Δf w) ∧
      (∀ w ∈ Metric.ball w₀ r, ContDiffAt ℝ 1 V₁ w ∧ ContDiffAt ℝ 1 V₂ w) ∧
      (∀ w ∈ Metric.ball w₀ r, V₁ w 0 * V₂ w 1 - V₁ w 1 * V₂ w 0 ≠ 0) ∧
      (∀ w ∈ Metric.ball w₀ r,
        Af w * (V₁ w 0) ^ 2 + 2 * Bf w * V₁ w 0 * V₁ w 1 + Cf w * (V₁ w 1) ^ 2 = 0) ∧
      (∀ w ∈ Metric.ball w₀ r,
        Af w * (V₂ w 0) ^ 2 + 2 * Bf w * V₂ w 0 * V₂ w 1 + Cf w * (V₂ w 1) ^ 2 = 0) := by
    have hΔ_ev : ∀ᶠ w in nhds w₀, 0 < Δf w :=
      (hΔ_cd w₀ (Metric.mem_ball_self hr0)).continuousAt.eventually (Ioi_mem_nhds hΔ_w0)
    by_cases hA0 : Af w₀ ≠ 0
    · let V₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun w ↦ ![-Bf w + Real.sqrt (Δf w), Af w]
      let V₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun w ↦ ![-Bf w - Real.sqrt (Δf w), Af w]
      have hA_ev :=
        (h_evalG_cd (polyA f) w₀ (Metric.mem_ball_self hr0)).continuousAt.eventually_ne hA0
      obtain ⟨r1, hr1, hall⟩ := Metric.eventually_nhds_iff.mp (hΔ_ev.and hA_ev)
      refine ⟨V₁, V₂, min r0 r1, lt_min hr0 hr1, min_le_left _ _, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun w hw ↦ (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
      · intro w hw
        have hw0 : w ∈ Metric.ball w₀ r0 := Metric.ball_subset_ball (min_le_left _ _) hw
        have hΔw := (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
        have hsq : ContDiffAt ℝ 1 (fun u ↦ Real.sqrt (Δf u)) w :=
          (hΔ_cd w hw0).sqrt (ne_of_gt hΔw)
        have hB := h_evalG_cd (polyB f) w hw0
        have hA := h_evalG_cd (polyA f) w hw0
        constructor
        · refine contDiffAt_pi.mpr fun i ↦ ?_; match i with
          | 0 => exact hB.neg.add hsq
          | 1 => exact hA
        · refine contDiffAt_pi.mpr fun i ↦ ?_; match i with
          | 0 => exact hB.neg.sub hsq
          | 1 => exact hA
      · intro w hw
        have h := hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))
        simp only [V₁, V₂, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq_pos : 0 < Real.sqrt (Δf w) := Real.sqrt_pos.mpr h.1
        have hprod : 2 * Real.sqrt (Δf w) * Af w ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hsq_pos)) h.2
        convert hprod using 1; ring
      · intro w hw
        have hΔw := (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
        simp only [V₁, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq := Real.sq_sqrt (le_of_lt hΔw)
        dsimp [Δf] at hsq; linear_combination Af w * hsq
      · intro w hw
        have hΔw := (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
        simp only [V₂, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq := Real.sq_sqrt (le_of_lt hΔw)
        dsimp [Δf] at hsq; linear_combination Af w * hsq
    · push Not at hA0
      by_cases hC0 : Cf w₀ ≠ 0
      · let V₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun w ↦ ![Cf w, -Bf w + Real.sqrt (Δf w)]
        let V₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun w ↦ ![Cf w, -Bf w - Real.sqrt (Δf w)]
        have hC_ev :=
          (h_evalG_cd (polyC f) w₀ (Metric.mem_ball_self hr0)).continuousAt.eventually_ne hC0
        obtain ⟨r1, hr1, hall⟩ := Metric.eventually_nhds_iff.mp (hΔ_ev.and hC_ev)
        refine ⟨V₁, V₂, min r0 r1, lt_min hr0 hr1, min_le_left _ _, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun w hw ↦ (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
        · intro w hw
          have hw0 : w ∈ Metric.ball w₀ r0 := Metric.ball_subset_ball (min_le_left _ _) hw
          have hΔw := (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
          have hsq : ContDiffAt ℝ 1 (fun u ↦ Real.sqrt (Δf u)) w :=
            (hΔ_cd w hw0).sqrt (ne_of_gt hΔw)
          have hB := h_evalG_cd (polyB f) w hw0
          have hC := h_evalG_cd (polyC f) w hw0
          constructor
          · refine contDiffAt_pi.mpr fun i ↦ ?_; match i with
            | 0 => exact hC
            | 1 => exact hB.neg.add hsq
          · refine contDiffAt_pi.mpr fun i ↦ ?_; match i with
            | 0 => exact hC
            | 1 => exact hB.neg.sub hsq
        · intro w hw
          have h := hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))
          simp only [V₁, V₂, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq_pos : 0 < Real.sqrt (Δf w) := Real.sqrt_pos.mpr h.1
          have hprod : -(2 * Real.sqrt (Δf w) * Cf w) ≠ 0 :=
            neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hsq_pos)) h.2)
          convert hprod using 1; ring
        · intro w hw
          have hΔw := (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
          simp only [V₁, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq := Real.sq_sqrt (le_of_lt hΔw)
          dsimp [Δf] at hsq; linear_combination Cf w * hsq
        · intro w hw
          have hΔw := (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
          simp only [V₂, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq := Real.sq_sqrt (le_of_lt hΔw)
          dsimp [Δf] at hsq; linear_combination Cf w * hsq
      · push Not at hC0
        have hB0 : Bf w₀ ≠ 0 := by
          intro h0; dsimp [Δf] at hΔ_w0; rw [h0, hA0] at hΔ_w0; norm_num at hΔ_w0
        let σ : ℝ := if 0 < Bf w₀ then 1 else -1
        have hσB0 : 0 < σ * Bf w₀ := by
          dsimp [σ]; split_ifs with hpos
          · linarith
          · have : Bf w₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hB0; linarith
        have hσsq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
        let V₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun w ↦ ![Bf w + σ * Real.sqrt (Δf w), -Af w]
        let V₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun w ↦ ![-Cf w, Bf w + σ * Real.sqrt (Δf w)]
        have hσB_ev : ∀ᶠ w in nhds w₀, 0 < σ * Bf w :=
          ((h_evalG_cd (polyB f) w₀ (Metric.mem_ball_self hr0)).continuousAt.const_mul σ).eventually
            (Ioi_mem_nhds hσB0)
        obtain ⟨r1, hr1, hall⟩ := Metric.eventually_nhds_iff.mp (hΔ_ev.and hσB_ev)
        refine ⟨V₁, V₂, min r0 r1, lt_min hr0 hr1, min_le_left _ _, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun w hw ↦ (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
        · intro w hw
          have hw0 : w ∈ Metric.ball w₀ r0 := Metric.ball_subset_ball (min_le_left _ _) hw
          have hΔw := (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
          have hsq : ContDiffAt ℝ 1 (fun u ↦ Real.sqrt (Δf u)) w :=
            (hΔ_cd w hw0).sqrt (ne_of_gt hΔw)
          have hA := h_evalG_cd (polyA f) w hw0
          have hB := h_evalG_cd (polyB f) w hw0
          have hC := h_evalG_cd (polyC f) w hw0
          constructor
          · refine contDiffAt_pi.mpr fun i ↦ ?_; match i with
            | 0 => exact hB.add (contDiffAt_const.mul hsq)
            | 1 => exact hA.neg
          · refine contDiffAt_pi.mpr fun i ↦ ?_; match i with
            | 0 => exact hC.neg
            | 1 => exact hB.add (contDiffAt_const.mul hsq)
        · intro w hw
          have h := hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))
          simp only [V₁, V₂, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq := Real.sq_sqrt (le_of_lt h.1)
          have hsq_pos : 0 < Real.sqrt (Δf w) := Real.sqrt_pos.mpr h.1
          have hdet_eq : (Bf w + σ * Real.sqrt (Δf w)) * (Bf w + σ * Real.sqrt (Δf w)) -
              -Af w * -Cf w = 2 * Δf w + 2 * (σ * Bf w) * Real.sqrt (Δf w) := by
            dsimp [Δf] at hsq ⊢
            linear_combination Δf w * hσsq + σ ^ 2 * hsq
          rw [hdet_eq]
          have hpos : 0 < 2 * Δf w + 2 * (σ * Bf w) * Real.sqrt (Δf w) := by nlinarith
          exact ne_of_gt hpos
        · intro w hw
          have hΔw := (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
          simp only [V₁, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq := Real.sq_sqrt (le_of_lt hΔw)
          dsimp [Δf] at hsq
          linear_combination Af w * (Δf w * hσsq + σ ^ 2 * hsq)
        · intro w hw
          have hΔw := (hall (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))).1
          simp only [V₂, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq := Real.sq_sqrt (le_of_lt hΔw)
          dsimp [Δf] at hsq
          linear_combination Cf w * (Δf w * hσsq + σ ^ 2 * hsq)
  obtain ⟨V₁, V₂, r, hr, hr_le, hΔ_ball, hV_cd, hV_det, hQV₁, hQV₂⟩ := hex_fields
  -- `G₁ = G₄ = 0` and `4 B² - A C = 3 B² + Δ > 0` imply `Q ∣ C` everywhere on `Metric.ball w₀ r`
  have hCV_of_QV : ∀ w ∈ Metric.ball w₀ r, ∀ u : Fin 2 → ℝ,
      Af w * u 0 ^ 2 + 2 * Bf w * u 0 * u 1 + Cf w * u 1 ^ 2 = 0 →
      evalG (polyP0 f) w * u 0 ^ 3 + 3 * evalG (polyP1 f) w * u 0 ^ 2 * u 1 +
      3 * evalG (polyP2 f) w * u 0 * u 1 ^ 2 + evalG (polyP3 f) w * u 1 ^ 3 = 0 := by
    intro w hw u hqu
    have hD_pos : 0 < 4 * Bf w ^ 2 - Af w * Cf w := by
      have := hΔ_ball w hw; dsimp [Δf] at this; nlinarith [sq_nonneg (Bf w)]
    have hD_ne : 4 * Bf w ^ 2 - Af w * Cf w ≠ 0 := ne_of_gt hD_pos
    have hG1_0 : evalG (polyG1 f) w = 0 := by
      dsimp [evalG]; rw [hQG1, map_mul, hφ_f w (Metric.ball_subset_ball hr_le hw), zero_mul]
    have hG4_0 : evalG (polyG4 f) w = 0 := by
      dsimp [evalG]; rw [hQG4, map_mul, hφ_f w (Metric.ball_subset_ball hr_le hw), zero_mul]
    simp only [evalG, eval_polyG1, eval_polyG4] at hG1_0 hG4_0
    let D := 4 * Bf w ^ 2 - Af w * Cf w
    let α := (6 * Bf w * evalG (polyP1 f) w - 3 * Af w * evalG (polyP2 f) w) / D
    let β := (6 * Bf w * evalG (polyP2 f) w - 3 * Cf w * evalG (polyP1 f) w) / D
    have hP0_eq : evalG (polyP0 f) w = Af w * α := by
      dsimp [α]; rw [mul_div_assoc', eq_div_iff hD_ne]; dsimp [D, Af, Bf, Cf, evalG]; linarith
    have h3P1_eq : 3 * evalG (polyP1 f) w = 2 * Bf w * α + Af w * β := by
      dsimp [α, β]; rw [mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff hD_ne]; ring
    have h3P2_eq : 3 * evalG (polyP2 f) w = Cf w * α + 2 * Bf w * β := by
      dsimp [α, β]; rw [mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff hD_ne]; ring
    have hP3_eq : evalG (polyP3 f) w = Cf w * β := by
      dsimp [β]; rw [mul_div_assoc', eq_div_iff hD_ne]; dsimp [D, Af, Bf, Cf, evalG]; linarith
    calc evalG (polyP0 f) w * u 0 ^ 3 + 3 * evalG (polyP1 f) w * u 0 ^ 2 * u 1 +
            3 * evalG (polyP2 f) w * u 0 * u 1 ^ 2 + evalG (polyP3 f) w * u 1 ^ 3
        = (α * u 0 + β * u 1) * (Af w * u 0 ^ 2 + 2 * Bf w * u 0 * u 1 + Cf w * u 1 ^ 2) := by
          rw [hP0_eq, h3P1_eq, h3P2_eq, hP3_eq]; ring
      _ = 0 := by rw [hqu, mul_zero]
  let lift3 (V : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (w : Fin 2 → ℝ) : Fin 3 → ℝ :=
    ![V w 0, V w 1,
      -(evalG (MvPolynomial.pderiv 0 f) w * V w 0 + evalG (MvPolynomial.pderiv 1 f) w * V w 1) /
        evalG (MvPolynomial.pderiv 2 f) w]
  have hV₁_ne : ∀ w ∈ Metric.ball w₀ r, V₁ w ≠ 0 := fun w hw h0 ↦
    hV_det w hw (by simp [h0])
  have hV₂_ne : ∀ w ∈ Metric.ball w₀ r, V₂ w ≠ 0 := fun w hw h0 ↦
    hV_det w hw (by simp [h0])
  have hline₁ : ∀ w ∈ Metric.ball w₀ r, ∀ s : ℝ,
      MvPolynomial.eval (![w 0, w 1, φ w] + s • lift3 V₁ w) f = 0 := fun w hw s ↦
    line_in_zeroSet_of_asymptotic_field
      (fun u hu ↦ hφ_cd u (Metric.ball_subset_ball hr_le hu))
      (fun u hu ↦ hφ_f u (Metric.ball_subset_ball hr_le hu))
      (fun u hu ↦ hφ_fz u (Metric.ball_subset_ball hr_le hu))
      (fun u hu ↦ (hV_cd u hu).1) hV₁_ne hΔ_ball hQV₁
      (fun u hu ↦ hCV_of_QV u hu (V₁ u) (hQV₁ u hu)) hw s
  have hline₂ : ∀ w ∈ Metric.ball w₀ r, ∀ s : ℝ,
      MvPolynomial.eval (![w 0, w 1, φ w] + s • lift3 V₂ w) f = 0 := fun w hw s ↦
    line_in_zeroSet_of_asymptotic_field
      (fun u hu ↦ hφ_cd u (Metric.ball_subset_ball hr_le hu))
      (fun u hu ↦ hφ_f u (Metric.ball_subset_ball hr_le hu))
      (fun u hu ↦ hφ_fz u (Metric.ball_subset_ball hr_le hu))
      (fun u hu ↦ (hV_cd u hu).2) hV₂_ne hΔ_ball hQV₂
      (fun u hu ↦ hCV_of_QV u hu (V₂ u) (hQV₂ u hu)) hw s
  have hφ_cont : ContinuousAt φ w₀ := (hφ_cd w₀ (Metric.mem_ball_self hr0)).continuousAt
  have hV1_cont : ContinuousAt V₁ w₀ := (hV_cd w₀ (Metric.mem_ball_self hr)).1.continuousAt
  have hV2_cont : ContinuousAt V₂ w₀ := (hV_cd w₀ (Metric.mem_ball_self hr)).2.continuousAt
  have hL1_cont : ContinuousAt (lift3 V₁) w₀ := by
    refine continuousAt_pi.mpr fun i ↦ ?_; match i with
    | 0 => exact ContinuousAt.comp (f := V₁) ((continuous_apply 0).continuousAt) hV1_cont
    | 1 => exact ContinuousAt.comp (f := V₁) ((continuous_apply 1).continuousAt) hV1_cont
    | 2 =>
      exact ((((h_evalG_cd (MvPolynomial.pderiv 0 f) w₀ (Metric.mem_ball_self hr0)).continuousAt.mul
          (ContinuousAt.comp (f := V₁) ((continuous_apply 0).continuousAt) hV1_cont)).add
        ((h_evalG_cd (MvPolynomial.pderiv 1 f) w₀ (Metric.mem_ball_self hr0)).continuousAt.mul
          (ContinuousAt.comp (f := V₁) ((continuous_apply 1).continuousAt) hV1_cont))).neg).div
        (h_evalG_cd (MvPolynomial.pderiv 2 f) w₀ (Metric.mem_ball_self hr0)).continuousAt
        (hφ_fz w₀ (Metric.mem_ball_self hr0))
  -- Choose `δ₀ > 0` small so `w_j = w₀ + (j : ℝ) * δ₀ • V₁ w₀` (`j : Fin 3`) stay in the good box
  have h_δ0_ev : ∀ᶠ δ₀ : ℝ in nhds 0,
      ∀ j : Fin 3,
        let wj := w₀ + (((j : ℕ) : ℝ) * δ₀) • V₁ w₀
        wj ∈ Metric.ball w₀ (min r r_u) ∧
        dist (φ wj) (x₀ 2) < r_u / 2 ∧
        V₁ w₀ 0 * V₂ wj 1 - V₁ w₀ 1 * V₂ wj 0 ≠ 0 ∧
        |(((j : ℕ) : ℝ) * δ₀) * lift3 V₁ w₀ 2| < r_u / 2 := by
    have h1 : ∀ j : Fin 3, ∀ᶠ δ₀ : ℝ in nhds 0,
        let wj := w₀ + (((j : ℕ) : ℝ) * δ₀) • V₁ w₀
        wj ∈ Metric.ball w₀ (min r r_u) ∧
        dist (φ wj) (x₀ 2) < r_u / 2 ∧
        V₁ w₀ 0 * V₂ wj 1 - V₁ w₀ 1 * V₂ wj 0 ≠ 0 ∧
        |(((j : ℕ) : ℝ) * δ₀) * lift3 V₁ w₀ 2| < r_u / 2 := by
      intro j
      let gmap : ℝ → (Fin 2 → ℝ) := fun δ₀ ↦ w₀ + (((j : ℕ) : ℝ) * δ₀) • V₁ w₀
      have hmap : ContinuousAt gmap 0 :=
        continuousAt_const.add ((continuousAt_const.mul continuousAt_id).smul continuousAt_const)
      have hmap0 : gmap 0 = w₀ := by simp [gmap]
      have ha : ∀ᶠ δ₀ : ℝ in nhds 0, gmap δ₀ ∈ Metric.ball w₀ (min r r_u) :=
        hmap.eventually (by rw [hmap0]; exact Metric.ball_mem_nhds w₀ (lt_min hr hr_u))
      have hb : ∀ᶠ δ₀ : ℝ in nhds 0, dist (φ (gmap δ₀)) (x₀ 2) < r_u / 2 := by
        have hcomp : ContinuousAt (fun δ₀ ↦ φ (gmap δ₀)) 0 :=
          ContinuousAt.comp (f := gmap) (by rwa [hmap0] : ContinuousAt φ (gmap 0)) hmap
        exact hcomp.eventually (by
          dsimp only; rw [hmap0, hφ0]; exact Metric.ball_mem_nhds (x₀ 2) (half_pos hr_u))
      have hc : ∀ᶠ δ₀ : ℝ in nhds 0,
          V₁ w₀ 0 * V₂ (gmap δ₀) 1 - V₁ w₀ 1 * V₂ (gmap δ₀) 0 ≠ 0 := by
        have hcomp : ContinuousAt (fun δ₀ ↦ V₂ (gmap δ₀)) 0 :=
          ContinuousAt.comp (f := gmap) (by rwa [hmap0] : ContinuousAt V₂ (gmap 0)) hmap
        have hdet_c : ContinuousAt (fun δ₀ : ℝ ↦
            V₁ w₀ 0 * V₂ (gmap δ₀) 1 - V₁ w₀ 1 * V₂ (gmap δ₀) 0) 0 :=
          (continuousAt_const.mul ((continuous_apply 1).continuousAt.comp hcomp)).sub
            (continuousAt_const.mul ((continuous_apply 0).continuousAt.comp hcomp))
        exact hdet_c.eventually_ne (by simpa [hmap0] using hV_det w₀ (Metric.mem_ball_self hr))
      have hd : ∀ᶠ δ₀ : ℝ in nhds 0, |(((j : ℕ) : ℝ) * δ₀) * lift3 V₁ w₀ 2| < r_u / 2 := by
        have hlin : ContinuousAt (fun δ₀ : ℝ ↦ |(((j : ℕ) : ℝ) * δ₀) * lift3 V₁ w₀ 2|) 0 :=
          ((continuousAt_const.mul continuousAt_id).mul continuousAt_const).abs
        exact hlin.eventually (Iio_mem_nhds (by simpa using half_pos hr_u))
      filter_upwards [ha, hb, hc, hd] with δ₀ h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    filter_upwards [h1 0, h1 1, h1 2] with δ₀ h0 h1' h2 j
    match j with
    | 0 => exact h0
    | 1 => exact h1'
    | 2 => exact h2
  obtain ⟨ε₀, hε₀, hε₀_spec⟩ := Metric.eventually_nhds_iff.mp h_δ0_ev
  let δ₀ : ℝ := ε₀ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hε₀
  have hδ₀_ok := hε₀_spec (show dist δ₀ 0 < ε₀ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]; dsimp [δ₀]; linarith)
  let sPt (j : Fin 3) : ℝ := ((j : ℕ) : ℝ) * δ₀
  let wPt (j : Fin 3) : Fin 2 → ℝ := w₀ + sPt j • V₁ w₀
  let pM (j : Fin 3) : Fin 3 → ℝ := ![wPt j 0, wPt j 1, φ (wPt j)]
  let dM (j : Fin 3) : Fin 3 → ℝ := lift3 V₂ (wPt j)
  let ninePts : Fin 9 → (Fin 3 → ℝ) := fun k ↦
    pM ⟨k.1 / 3, by omega⟩ + ((k.1 % 3 : ℕ) : ℝ) • dM ⟨k.1 / 3, by omega⟩
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_nine⟩ := exists_nonzero_deg_le_two_vanish_nine ninePts
  have hQ_line_vanish : ∀ (p d : Fin 3 → ℝ) (t0 t1 t2 : ℝ),
      t0 ≠ t1 → t0 ≠ t2 → t1 ≠ t2 →
      MvPolynomial.eval (p + t0 • d) Q = 0 →
      MvPolynomial.eval (p + t1 • d) Q = 0 →
      MvPolynomial.eval (p + t2 • d) Q = 0 →
      ∀ s : ℝ, MvPolynomial.eval (p + s • d) Q = 0 := by
    intro p d t0 t1 t2 h01 h02 h12 e0 e1 e2 s
    have hR_ev_gen : ∀ (P : MvPolynomial (Fin 3) ℝ) (t : ℝ),
        (MvPolynomial.aeval (fun i ↦ Polynomial.C (p i) + Polynomial.C (d i) * Polynomial.X)
          P).eval t = MvPolynomial.eval (p + t • d) P := fun P t ↦ by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add g h hg hh => simp only [map_add, Polynomial.eval_add] at hg hh ⊢; rw [hg, hh]
      | mul_X g i hg =>
        simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hg ⊢
        rw [hg]; ring
    let R : ℝ[X] :=
      MvPolynomial.aeval (fun i ↦ Polynomial.C (p i) + Polynomial.C (d i) * Polynomial.X) Q
    have hR_ev : ∀ t : ℝ, R.eval t = MvPolynomial.eval (p + t • d) Q := hR_ev_gen Q
    have hR_deg : R.natDegree ≤ 2 := by
      have h1 : R.natDegree ≤ Q.totalDegree := by
        unfold R; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
        refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
        have hprod : (∏ i : Fin 3,
            (Polynomial.C (p i) + Polynomial.C (d i) * Polynomial.X) ^ m i).natDegree ≤
            ∑ i : Fin 3, m i := by
          refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine Polynomial.natDegree_pow_le.trans ?_
          have hlin : (Polynomial.C (p i) + Polynomial.C (d i) * Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
              (Polynomial.natDegree_mul_le.trans (by simp)))
          simpa using Nat.mul_le_mul_left (m i) hlin
        have hsum : ∑ i : Fin 3, m i = m.sum fun _ e ↦ e :=
          (Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)).symm
        exact (hprod.trans_eq hsum).trans (MvPolynomial.le_totalDegree hm)
      exact h1.trans hQ_deg
    have hR0 : R = 0 := by
      by_contra hneR
      have hcard : ({t0, t1, t2} : Finset ℝ).card ≤ R.natDegree := by
        calc ({t0, t1, t2} : Finset ℝ).card
            ≤ R.roots.toFinset.card := Finset.card_le_card (by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hneR, Polynomial.IsRoot.def, hR_ev]
              rcases hx with rfl | rfl | rfl <;> assumption)
          _ ≤ R.roots.card := Multiset.toFinset_card_le _
          _ ≤ R.natDegree := Polynomial.card_roots' R
      have h3 : ({t0, t1, t2} : Finset ℝ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      omega
    rw [← hR_ev, hR0, Polynomial.eval_zero]
  have hQ_on_M : ∀ j : Fin 3, ∀ s : ℝ, MvPolynomial.eval (pM j + s • dM j) Q = 0 := fun j s ↦ by
    refine hQ_line_vanish (pM j) (dM j) 0 1 2 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ s
    · simpa [ninePts] using hQ_nine ⟨3 * j.1, by omega⟩
    · simpa [ninePts, show (3 * j.1 + 1) / 3 = j.1 by omega,
        show (3 * j.1 + 1) % 3 = 1 by omega] using hQ_nine ⟨3 * j.1 + 1, by omega⟩
    · simpa [ninePts, show (3 * j.1 + 2) / 3 = j.1 by omega,
        show (3 * j.1 + 2) % 3 = 2 by omega] using hQ_nine ⟨3 * j.1 + 2, by omega⟩
  let detJ (j : Fin 3) (w : Fin 2 → ℝ) : ℝ :=
    V₁ w 0 * V₂ (wPt j) 1 - V₁ w 1 * V₂ (wPt j) 0
  let aJ (j : Fin 3) (w : Fin 2 → ℝ) : ℝ :=
    ((wPt j 0 - w 0) * V₂ (wPt j) 1 - (wPt j 1 - w 1) * V₂ (wPt j) 0) / detJ j w
  let bJ (j : Fin 3) (w : Fin 2 → ℝ) : ℝ :=
    ((wPt j 0 - w 0) * V₁ w 1 - (wPt j 1 - w 1) * V₁ w 0) / detJ j w
  have haJ0 : ∀ j : Fin 3, aJ j w₀ = sPt j := fun j ↦ by
    have hdet : detJ j w₀ ≠ 0 := (hδ₀_ok j).2.2.1
    dsimp [aJ]; rw [div_eq_iff hdet]; dsimp [detJ, wPt, sPt]; ring
  have hbJ0 : ∀ j : Fin 3, bJ j w₀ = 0 := fun j ↦ by
    dsimp [bJ]; rw [div_eq_zero_iff]; left; dsimp [wPt, sPt]; ring
  have hdetJ_cont : ∀ j : Fin 3, ContinuousAt (detJ j) w₀ := fun j ↦
    ((ContinuousAt.comp (f := V₁) ((continuous_apply 0).continuousAt) hV1_cont).mul
      continuousAt_const).sub
      ((ContinuousAt.comp (f := V₁) ((continuous_apply 1).continuousAt) hV1_cont).mul
        continuousAt_const)
  have haJ_cont : ∀ j : Fin 3, ContinuousAt (aJ j) w₀ := fun j ↦
    (((continuousAt_const.sub ((continuous_apply 0).continuousAt)).mul continuousAt_const).sub
      ((continuousAt_const.sub ((continuous_apply 1).continuousAt)).mul continuousAt_const)).div
      (hdetJ_cont j) (hδ₀_ok j).2.2.1
  have hbJ_cont : ∀ j : Fin 3, ContinuousAt (bJ j) w₀ := fun j ↦
    (((continuousAt_const.sub ((continuous_apply 0).continuousAt)).mul
        (ContinuousAt.comp (f := V₁) ((continuous_apply 1).continuousAt) hV1_cont)).sub
      ((continuousAt_const.sub ((continuous_apply 1).continuousAt)).mul
        (ContinuousAt.comp (f := V₁) ((continuous_apply 0).continuousAt) hV1_cont))).div
      (hdetJ_cont j) (hδ₀_ok j).2.2.1
  have hgood_w : ∀ᶠ w in nhds w₀,
      w ∈ Metric.ball w₀ r ∧
      aJ 0 w ≠ aJ 1 w ∧ aJ 0 w ≠ aJ 2 w ∧ aJ 1 w ≠ aJ 2 w ∧
      ∀ j : Fin 3,
        detJ j w ≠ 0 ∧
        w + aJ j w • V₁ w ∈ Metric.ball w₀ r_u ∧
        φ w + aJ j w * lift3 V₁ w 2 ∈ Metric.ball (x₀ 2) r_u ∧
        φ (wPt j) + bJ j w * dM j 2 ∈ Metric.ball (x₀ 2) r_u := by
    have hneq01 : ∀ᶠ w in nhds w₀, aJ 0 w ≠ aJ 1 w :=
      (((haJ_cont 0).sub (haJ_cont 1)).eventually_ne
        (by
          change aJ 0 w₀ - aJ 1 w₀ ≠ 0
          rw [haJ0 0, haJ0 1]; dsimp [sPt]; norm_num; linarith)).mono
        fun _ hw ↦ sub_ne_zero.mp hw
    have hneq02 : ∀ᶠ w in nhds w₀, aJ 0 w ≠ aJ 2 w :=
      (((haJ_cont 0).sub (haJ_cont 2)).eventually_ne
        (by
          change aJ 0 w₀ - aJ 2 w₀ ≠ 0
          rw [haJ0 0, haJ0 2]; dsimp [sPt]; norm_num; linarith)).mono
        fun _ hw ↦ sub_ne_zero.mp hw
    have hneq12 : ∀ᶠ w in nhds w₀, aJ 1 w ≠ aJ 2 w :=
      (((haJ_cont 1).sub (haJ_cont 2)).eventually_ne
        (by
          change aJ 1 w₀ - aJ 2 w₀ ≠ 0
          rw [haJ0 1, haJ0 2]; dsimp [sPt]; norm_num; linarith)).mono
        fun _ hw ↦ sub_ne_zero.mp hw
    have hj_ev : ∀ j : Fin 3, ∀ᶠ w in nhds w₀,
        detJ j w ≠ 0 ∧
        w + aJ j w • V₁ w ∈ Metric.ball w₀ r_u ∧
        φ w + aJ j w * lift3 V₁ w 2 ∈ Metric.ball (x₀ 2) r_u ∧
        φ (wPt j) + bJ j w * dM j 2 ∈ Metric.ball (x₀ 2) r_u := by
      intro j
      have hd := (hdetJ_cont j).eventually_ne (hδ₀_ok j).2.2.1
      have hq : ∀ᶠ w in nhds w₀, w + aJ j w • V₁ w ∈ Metric.ball w₀ r_u := by
        have hc : ContinuousAt (fun w ↦ w + aJ j w • V₁ w) w₀ :=
          continuousAt_id.add ((haJ_cont j).smul hV1_cont)
        exact hc.eventually (by
          dsimp only; rw [haJ0 j]
          exact Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball (min_le_right r r_u) (hδ₀_ok j).1))
      have hz1 : ∀ᶠ w in nhds w₀, φ w + aJ j w * lift3 V₁ w 2 ∈ Metric.ball (x₀ 2) r_u := by
        have hc : ContinuousAt (fun w ↦ φ w + aJ j w * lift3 V₁ w 2) w₀ :=
          hφ_cont.add ((haJ_cont j).mul
            (ContinuousAt.comp (f := lift3 V₁) ((continuous_apply 2).continuousAt) hL1_cont))
        exact hc.eventually (Metric.isOpen_ball.mem_nhds (by
          dsimp only; rw [Metric.mem_ball, Real.dist_eq, hφ0, haJ0 j]
          have hlt := (hδ₀_ok j).2.2.2
          have : x₀ 2 + sPt j * lift3 V₁ w₀ 2 - x₀ 2 = sPt j * lift3 V₁ w₀ 2 := by ring
          rw [this]; linarith))
      have hz2 : ∀ᶠ w in nhds w₀, φ (wPt j) + bJ j w * dM j 2 ∈ Metric.ball (x₀ 2) r_u := by
        have hc : ContinuousAt (fun w ↦ φ (wPt j) + bJ j w * dM j 2) w₀ :=
          continuousAt_const.add ((hbJ_cont j).mul continuousAt_const)
        exact hc.eventually (Metric.isOpen_ball.mem_nhds (by
          dsimp only; rw [Metric.mem_ball, hbJ0 j, zero_mul, add_zero]
          have hlt := (hδ₀_ok j).2.1; linarith))
      filter_upwards [hd, hq, hz1, hz2] with w h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    filter_upwards [Metric.ball_mem_nhds w₀ hr, hneq01, hneq02, hneq12,
      hj_ev 0, hj_ev 1, hj_ev 2] with w hw h01 h02 h12 hj0 hj1 hj2
    refine ⟨hw, h01, h02, h12, fun j ↦ ?_⟩
    match j with
    | 0 => exact hj0
    | 1 => exact hj1
    | 2 => exact hj2
  obtain ⟨r', hr', hgood'⟩ := Metric.eventually_nhds_iff.mp hgood_w
  have hQ_ball : ∀ w ∈ Metric.ball w₀ r', MvPolynomial.eval ![w 0, w 1, φ w] Q = 0 := by
    intro w hw
    obtain ⟨hw_r, h01, h02, h12, hj⟩ := hgood' (Metric.mem_ball.mp hw)
    have hmeet : ∀ j : Fin 3,
        MvPolynomial.eval (![w 0, w 1, φ w] + aJ j w • lift3 V₁ w) Q = 0 := by
      intro j
      obtain ⟨hdet, hq_ru, hz1_ru, hz2_ru⟩ := hj j
      have h2d : w + aJ j w • V₁ w = wPt j + bJ j w • V₂ (wPt j) := by
        ext i; match i with
        | 0 =>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aJ, bJ]
          field_simp [hdet]; dsimp [detJ]; ring
        | 1 =>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aJ, bJ]
          field_simp [hdet]; dsimp [detJ]; ring
      let q2 := w + aJ j w • V₁ w
      have hpt1_eq : ![w 0, w 1, φ w] + aJ j w • lift3 V₁ w =
          ![q2 0, q2 1, φ w + aJ j w * lift3 V₁ w 2] := by
        ext i; match i with
        | 0 => simp [q2, lift3]
        | 1 => simp [q2, lift3]
        | 2 => simp [lift3]
      have hpt2_eq : pM j + bJ j w • dM j = ![q2 0, q2 1, φ (wPt j) + bJ j w * dM j 2] := by
        ext i; match i with
        | 0 => have := congr_fun h2d 0; simp [q2, pM, dM, lift3] at this ⊢; linarith
        | 1 => have := congr_fun h2d 1; simp [q2, pM, dM, lift3] at this ⊢; linarith
        | 2 => simp [pM, dM]
      have hf1 : MvPolynomial.eval ![q2 0, q2 1, φ w + aJ j w * lift3 V₁ w 2] f = 0 := by
        rw [← hpt1_eq]; exact hline₁ w hw_r (aJ j w)
      have hf2 : MvPolynomial.eval ![q2 0, q2 1, φ (wPt j) + bJ j w * dM j 2] f = 0 := by
        rw [← hpt2_eq]
        exact hline₂ (wPt j) (Metric.ball_subset_ball (min_le_left r r_u) (hδ₀_ok j).1) (bJ j w)
      have hz_eq1 : φ w + aJ j w * lift3 V₁ w 2 = φ q2 := hφ_uniq q2 hq_ru _ hz1_ru hf1
      have hz_eq2 : φ (wPt j) + bJ j w * dM j 2 = φ q2 := hφ_uniq q2 hq_ru _ hz2_ru hf2
      have h3d : ![w 0, w 1, φ w] + aJ j w • lift3 V₁ w = pM j + bJ j w • dM j := by
        rw [hpt1_eq, hpt2_eq, hz_eq1, hz_eq2]
      rw [h3d]
      exact hQ_on_M j (bJ j w)
    have hvan := hQ_line_vanish ![w 0, w 1, φ w] (lift3 V₁ w) (aJ 0 w) (aJ 1 w) (aJ 2 w)
      h01 h02 h12 (hmeet 0) (hmeet 1) (hmeet 2) 0
    simpa using hvan
  have hpderiv2_ne : MvPolynomial.pderiv 2 f ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hfz; exact hfz rfl
  have hfdvdQ : f ∣ Q := dvd_of_vanish_on_graph_ball hf_irr hpderiv2_ne hr'
    (fun w hw ↦ hφ_f w (Metric.ball_subset_ball hr_le (hgood' (Metric.mem_ball.mp hw)).1)) hQ_ball
  rcases hfdvdQ with ⟨R, hR⟩
  have hR_ne : R ≠ 0 := fun h0 ↦ hQ_ne (by rw [hR, h0, mul_zero])
  have htd := MvPolynomial.totalDegree_mul_of_isDomain hf_irr.ne_zero hR_ne
  rw [← hR] at htd
  omega

/-! ### Section 3: Per-Coordinate and Full Double-Flecnode Theorem -/

private lemma exists_poly_coord2_of_irred_three_le {f : MvPolynomial (Fin 3) ℝ}
    (hf_irr : Irreducible f) (hf_deg : 3 ≤ f.totalDegree) :
    ∃ K : MvPolynomial (Fin 3) ℝ, ¬ f ∣ K ∧ K.totalDegree ≤ 13 * f.totalDegree ∧
      ∀ x : Fin 3 → ℝ, MvPolynomial.eval x f = 0 →
        MvPolynomial.eval x (MvPolynomial.pderiv 2 f) ≠ 0 →
        (∃ ℓ₁ ℓ₂ : Set (Fin 3 → ℝ), IsAffineLine ℓ₁ ∧ IsAffineLine ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧
          x ∈ ℓ₁ ∧ x ∈ ℓ₂ ∧
          (∀ y ∈ ℓ₁, MvPolynomial.eval y f = 0) ∧
          (∀ y ∈ ℓ₂, MvPolynomial.eval y f = 0)) →
        MvPolynomial.eval x K = 0 := by
  by_cases hex : ∃ x : Fin 3 → ℝ, MvPolynomial.eval x f = 0 ∧
      MvPolynomial.eval x (MvPolynomial.pderiv 2 f) ≠ 0 ∧
      (∃ ℓ₁ ℓ₂ : Set (Fin 3 → ℝ), IsAffineLine ℓ₁ ∧ IsAffineLine ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧
        x ∈ ℓ₁ ∧ x ∈ ℓ₂ ∧
        (∀ y ∈ ℓ₁, MvPolynomial.eval y f = 0) ∧
        (∀ y ∈ ℓ₂, MvPolynomial.eval y f = 0))
  · rcases hex with ⟨x₀, hx₀f, hx₀fz, _, _, _, _, _, _, _, _, _⟩
    have hnotflat_all := not_dvd_all_flat_of_two_le hf_irr (by omega) hx₀f hx₀fz
    obtain ⟨H, hH_ndvd, hH_deg, hH_flat⟩ : ∃ H : MvPolynomial (Fin 3) ℝ,
        ¬ f ∣ H ∧ H.totalDegree ≤ 3 * f.totalDegree ∧
        ∀ x : Fin 3 → ℝ, MvPolynomial.eval x (polyA f) = 0 →
          MvPolynomial.eval x (polyB f) = 0 → MvPolynomial.eval x (polyC f) = 0 →
          MvPolynomial.eval x H = 0 := by
      by_cases hA : f ∣ polyA f
      · by_cases hB : f ∣ polyB f
        · exact ⟨polyC f, fun hC ↦ hnotflat_all ⟨hA, hB, hC⟩, totalDegree_polyC_le f,
            fun _ _ _ h ↦ h⟩
        · exact ⟨polyB f, hB, totalDegree_polyB_le f, fun _ _ h _ ↦ h⟩
      · exact ⟨polyA f, hA, totalDegree_polyA_le f, fun _ h _ _ ↦ h⟩
    by_cases hnf : ∃ x : Fin 3 → ℝ, MvPolynomial.eval x f = 0 ∧
        MvPolynomial.eval x (MvPolynomial.pderiv 2 f) ≠ 0 ∧
        (MvPolynomial.eval x (polyA f) ≠ 0 ∨ MvPolynomial.eval x (polyB f) ≠ 0 ∨
          MvPolynomial.eval x (polyC f) ≠ 0) ∧
        (∃ ℓ₁ ℓ₂ : Set (Fin 3 → ℝ), IsAffineLine ℓ₁ ∧ IsAffineLine ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧
          x ∈ ℓ₁ ∧ x ∈ ℓ₂ ∧
          (∀ y ∈ ℓ₁, MvPolynomial.eval y f = 0) ∧
          (∀ y ∈ ℓ₂, MvPolynomial.eval y f = 0))
    · rcases hnf with ⟨x₁, hx₁f, hx₁fz, hx₁nf, m₁, m₂, hm₁, hm₂, hmne, hxm₁, hxm₂, hm₁f, hm₂f⟩
      have hnot_both := not_dvd_both_minors_of_three_le hf_irr hf_deg hx₁f hx₁fz hx₁nf
        hm₁ hm₂ hmne hxm₁ hxm₂ hm₁f hm₂f
      obtain ⟨G, hG_ndvd, hG_deg, hG_van⟩ : ∃ G : MvPolynomial (Fin 3) ℝ,
          ¬ f ∣ G ∧ G.totalDegree ≤ 10 * f.totalDegree ∧
          ∀ x : Fin 3 → ℝ, MvPolynomial.eval x (polyG1 f) = 0 →
            MvPolynomial.eval x (polyG4 f) = 0 → MvPolynomial.eval x G = 0 := by
        by_cases hG1 : f ∣ polyG1 f
        · exact ⟨polyG4 f, fun hG4 ↦ hnot_both ⟨hG1, hG4⟩, totalDegree_polyG4_le f,
            fun _ _ h ↦ h⟩
        · exact ⟨polyG1 f, hG1, totalDegree_polyG1_le f, fun _ h _ ↦ h⟩
      refine ⟨H * G, ?_, ?_, ?_⟩
      · intro hdvd
        rcases hf_irr.prime.dvd_or_dvd hdvd with h | h
        · exact hH_ndvd h
        · exact hG_ndvd h
      · exact (MvPolynomial.totalDegree_mul H G).trans (by omega)
      · intro x _ hxfz ⟨n₁, n₂, hn₁, hn₂, hnne, hxn₁, hxn₂, hn₁f, hn₂f⟩
        have hprops := twoRich_coord2_properties hxfz hn₁ hn₂ hnne hxn₁ hxn₂ hn₁f hn₂f
        rw [map_mul, hG_van x hprops.2.1 hprops.2.2, mul_zero]
    · refine ⟨H, hH_ndvd, by omega, ?_⟩
      intro x hxf hxfz hlines
      have hflat : ¬ (MvPolynomial.eval x (polyA f) ≠ 0 ∨ MvPolynomial.eval x (polyB f) ≠ 0 ∨
          MvPolynomial.eval x (polyC f) ≠ 0) := fun h ↦ hnf ⟨x, hxf, hxfz, h, hlines⟩
      push Not at hflat
      exact hH_flat x hflat.1 hflat.2.1 hflat.2.2
  · refine ⟨1, fun h ↦ hf_irr.not_isUnit (isUnit_of_dvd_one h), by simp, ?_⟩
    intro x hxf hxfz hlines
    exact absurd ⟨x, hxf, hxfz, hlines⟩ hex

/-- **Double-Flecnode Theorem (Degree `≥ 3`).** For any irreducible polynomial
`f ∈ ℝ[X₀, X₁, X₂]` of total degree `d ≥ 3`, there exists `K ∈ ℝ[X₀, X₁, X₂]` not divisible by `f`
with `K.totalDegree ≤ 40 * f.totalDegree` such that `K` vanishes at every regular point of `Z(f)`
lying on at least two distinct affine lines contained in `Z(f)`. -/
theorem exists_poly_vanishing_on_regular_twoRich_of_irred_three_le
    {f : MvPolynomial (Fin 3) ℝ} (hf_irr : Irreducible f) (hf_deg : 3 ≤ f.totalDegree) :
    ∃ K : MvPolynomial (Fin 3) ℝ, ¬ f ∣ K ∧ K.totalDegree ≤ 40 * f.totalDegree ∧
      ∀ x : Fin 3 → ℝ, MvPolynomial.eval x f = 0 →
        (∃ m : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv m f) ≠ 0) →
        (∃ ℓ₁ ℓ₂ : Set (Fin 3 → ℝ), IsAffineLine ℓ₁ ∧ IsAffineLine ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧
          x ∈ ℓ₁ ∧ x ∈ ℓ₂ ∧
          (∀ y ∈ ℓ₁, MvPolynomial.eval y f = 0) ∧
          (∀ y ∈ ℓ₂, MvPolynomial.eval y f = 0)) →
        MvPolynomial.eval x K = 0 := by
  have hcoord : ∀ m : Fin 3, ∃ K : MvPolynomial (Fin 3) ℝ,
      ¬ f ∣ K ∧ K.totalDegree ≤ 13 * f.totalDegree ∧
      ∀ x : Fin 3 → ℝ, MvPolynomial.eval x f = 0 →
        MvPolynomial.eval x (MvPolynomial.pderiv m f) ≠ 0 →
        (∃ ℓ₁ ℓ₂ : Set (Fin 3 → ℝ), IsAffineLine ℓ₁ ∧ IsAffineLine ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧
          x ∈ ℓ₁ ∧ x ∈ ℓ₂ ∧
          (∀ y ∈ ℓ₁, MvPolynomial.eval y f = 0) ∧
          (∀ y ∈ ℓ₂, MvPolynomial.eval y f = 0)) →
        MvPolynomial.eval x K = 0 := by
    intro m
    let σ : Fin 3 ≃ Fin 3 := Equiv.swap m 2
    let re := MvPolynomial.renameEquiv ℝ σ
    set fm := re f
    have hfm_irr : Irreducible fm := (MulEquiv.irreducible_iff re.toMulEquiv).mpr hf_irr
    have hfm_deg : 3 ≤ fm.totalDegree := by
      have : fm.totalDegree = f.totalDegree := totalDegree_rename_equiv σ f
      omega
    obtain ⟨K', hK'_ndvd, hK'_deg, hK'_van⟩ := exists_poly_coord2_of_irred_three_le hfm_irr hfm_deg
    refine ⟨re.symm K', ?_, ?_, ?_⟩
    · intro ⟨Q, hQ⟩; apply hK'_ndvd
      refine ⟨re Q, ?_⟩
      have h1 := congr_arg re hQ
      simpa [fm, map_mul] using h1
    · have h1 : (re.symm K').totalDegree = K'.totalDegree := totalDegree_rename_equiv σ.symm K'
      have h2 : fm.totalDegree = f.totalDegree := totalDegree_rename_equiv σ f
      omega
    · intro x hxf hxm ⟨ℓ₁, ℓ₂, hℓ₁, hℓ₂, hne, hx₁, hx₂, hℓ₁f, hℓ₂f⟩
      have hσ_inv : ∀ y : Fin 3 → ℝ, (y ∘ σ) ∘ σ = y := fun y ↦ by
        ext i; simp [Function.comp, σ]
      have hline_map : ∀ ℓ : Set (Fin 3 → ℝ), IsAffineLine ℓ →
          IsAffineLine {z | z ∘ σ ∈ ℓ} := by
        intro ℓ hℓ; rcases hℓ with ⟨p, v, hv, rfl⟩
        refine ⟨p ∘ σ, v ∘ σ, fun h0 ↦ hv (by ext i; simpa [σ] using congr_fun h0 (σ i)), ?_⟩
        ext z; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨t, ht⟩; refine ⟨t, ?_⟩; ext i
          simpa only [Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul, σ,
            Equiv.swap_apply_self] using congr_fun ht (σ i)
        · rintro ⟨t, rfl⟩; refine ⟨t, ?_⟩; ext i; simp [Function.comp, σ]
      have hev_fm : ∀ y : Fin 3 → ℝ, MvPolynomial.eval (y ∘ σ) fm = MvPolynomial.eval y f :=
        fun y ↦ by
          change MvPolynomial.eval (y ∘ σ) (MvPolynomial.rename σ f) = _
          rw [MvPolynomial.eval_rename, hσ_inv]
      have hp2 : MvPolynomial.eval (x ∘ σ) (MvPolynomial.pderiv 2 fm) ≠ 0 := by
        have hpd : MvPolynomial.pderiv 2 fm = MvPolynomial.rename σ (MvPolynomial.pderiv m f) := by
          have h := pderiv_rename_equiv σ m f
          simpa only [σ, Equiv.swap_apply_left, fm, re, MvPolynomial.renameEquiv_apply] using h
        rw [hpd, MvPolynomial.eval_rename, hσ_inv]
        exact hxm
      have hne' : {z | z ∘ σ ∈ ℓ₁} ≠ {z | z ∘ σ ∈ ℓ₂} := fun heq ↦ hne (by
        ext y; have := congr_arg (fun S : Set (Fin 3 → ℝ) ↦ y ∘ σ ∈ S) heq
        simpa [hσ_inv] using this)
      have hK'0 := hK'_van (x ∘ σ) (by rw [hev_fm]; exact hxf) hp2
        ⟨{z | z ∘ σ ∈ ℓ₁}, {z | z ∘ σ ∈ ℓ₂}, hline_map ℓ₁ hℓ₁, hline_map ℓ₂ hℓ₂, hne',
          by simpa [hσ_inv] using hx₁, by simpa [hσ_inv] using hx₂,
          fun y hy ↦ by
            have := hℓ₁f (y ∘ σ) hy
            change MvPolynomial.eval y (MvPolynomial.rename σ f) = 0
            rwa [MvPolynomial.eval_rename],
          fun y hy ↦ by
            have := hℓ₂f (y ∘ σ) hy
            change MvPolynomial.eval y (MvPolynomial.rename σ f) = 0
            rwa [MvPolynomial.eval_rename]⟩
      change MvPolynomial.eval x (MvPolynomial.rename σ.symm K') = 0
      rw [MvPolynomial.eval_rename]
      have hsym : σ.symm = σ := Equiv.symm_swap m 2
      rwa [hsym]
  obtain ⟨K0, hK0_ndvd, hK0_deg, hK0_van⟩ := hcoord 0
  obtain ⟨K1, hK1_ndvd, hK1_deg, hK1_van⟩ := hcoord 1
  obtain ⟨K2, hK2_ndvd, hK2_deg, hK2_van⟩ := hcoord 2
  refine ⟨K0 * K1 * K2, ?_, ?_, ?_⟩
  · intro hdvd
    rcases hf_irr.prime.dvd_or_dvd hdvd with h01 | h2
    · rcases hf_irr.prime.dvd_or_dvd h01 with h0 | h1
      · exact hK0_ndvd h0
      · exact hK1_ndvd h1
    · exact hK2_ndvd h2
  · have h1 := MvPolynomial.totalDegree_mul (K0 * K1) K2
    have h2 := MvPolynomial.totalDegree_mul K0 K1
    omega
  · intro x hxf ⟨m, hm⟩ hlines
    simp only [map_mul]
    match m with
    | 0 => rw [hK0_van x hxf hm hlines, zero_mul, zero_mul]
    | 1 => rw [hK1_van x hxf hm hlines, mul_zero, zero_mul]
    | 2 => rw [hK2_van x hxf hm hlines, mul_zero]

end PaperLib.Configuration
