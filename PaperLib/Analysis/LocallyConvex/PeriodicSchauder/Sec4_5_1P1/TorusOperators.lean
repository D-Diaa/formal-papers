/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.SmoothTorus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Torus Periodization, Half-Line Telescoping, and Compact Haar Averaging Operators

This module constructs the three analytic operator building blocks on the Fréchet steps
`ExpSchwartzTorusReal d PUnit` and `SmoothTorusFin d PUnit`:

1. **Sheared torus periodization** (`periodizeTorusCLM`): continuous linear map
   $\mathcal{S}_E(\mathbb{T}^d \times \mathbb{R}) \to C^\infty(\mathbb{T}^{d+1})$ sending
   $F \mapsto \big((w, t) \mapsto \sum_{k \in \mathbb{Z}} F(w + (t + k) a, T(t + k))\big)$.
2. **Smoothly patched half-line telescoping inverse** (`halfLineTelescopeFun`): endomorphism of
   $\mathcal{S}_E(\mathbb{T}^d \times \mathbb{R})$ using `Real.smoothTransition` whose restriction
   to the zero-periodization locus equals the one-sided sum
   $\sum_{k=0}^\infty F(z + k a, u + k T)$ and inverts the difference operator $I - S_{a, T}$.
3. **Compact-group Haar isotypic averaging** (`haarAvgCLM`): continuous linear map
   $\mathcal{S}_E(\mathbb{T}^d \times \mathbb{R}) \to \mathcal{S}_E(\mathbb{R})$ sending
   $F \mapsto \big(u \mapsto \int_K \chi(g)^{-1} F(\pi(g), u) \, d\mu_K(g)\big)$.

## Main declarations

- `finSuccProdCLE`: continuous linear equivalence `(Fin (d + 1) → ℝ) ≃L[ℝ] ((Fin d → ℝ) × ℝ)`.
- `periodizeTorusCLM`, `periodizeTorusCLM_toFun`: sheared periodization into `SmoothTorusFin`.
- `halfLineTelescopeFun`, `halfLineTelescopeFun_eq_tsum_nat_of_zero`,
  `halfLineTelescopeFun_sub_shift`: smooth half-line telescoping operator.
- `haarAvgCLM`, `haarAvgCLM_eval`: Haar averaging against a continuous character on a compact
  group.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ComplexOrder ContDiff NNReal Uniformity

namespace PeriodicSchauder

/-! ### Splitting `Fin (d + 1) → ℝ ≃L[ℝ] (Fin d → ℝ) × ℝ` -/

/-- Continuous linear equivalence `(Fin (d + 1) → ℝ) ≃L[ℝ] ((Fin d → ℝ) × ℝ)` via `Fin.init` and
`Fin.last`. -/
def finSuccProdCLE (d : ℕ) : (Fin (d + 1) → ℝ) ≃L[ℝ] ((Fin d → ℝ) × ℝ) where
  toFun y := (Fin.init y, y (Fin.last d))
  invFun p := Fin.snoc p.1 p.2
  left_inv y := Fin.snoc_init_self y
  right_inv p := by ext <;> simp
  map_add' y₁ y₂ := Prod.ext (funext fun _ ↦ rfl) rfl
  map_smul' c y := Prod.ext (funext fun _ ↦ rfl) rfl
  continuous_toFun :=
    (continuous_pi fun i ↦ continuous_apply i.castSucc).prodMk (continuous_apply (Fin.last d))
  continuous_invFun := continuous_pi fun i ↦ Fin.lastCases
    (by simp only [Fin.snoc_last]; exact continuous_snd)
    (fun j ↦ by simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst) i

@[simp] theorem finSuccProdCLE_fst (d : ℕ) (y : Fin (d + 1) → ℝ) :
    (finSuccProdCLE d y).1 = Fin.init y := rfl

@[simp] theorem finSuccProdCLE_snd (d : ℕ) (y : Fin (d + 1) → ℝ) :
    (finSuccProdCLE d y).2 = y (Fin.last d) := rfl

/-! ### Series differentiation via locally uniform Taylor convergence -/

/-- Termwise differentiation of a countable series of $C^\infty$ functions whose iterated Fréchet
derivatives satisfy locally uniform Weierstrass $M$-bounds. -/
theorem hasFTaylorSeriesUpTo_of_summable_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Countable ι]
    (g : ι → E → ℂ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hloc : ∀ (m : ℕ) (x₀ : E), ∃ U ∈ 𝓝 x₀, ∃ u : ι → ℝ, Summable u ∧
      ∀ (i : ι), ∀ x ∈ U, ‖iteratedFDeriv ℝ m (g i) x‖ ≤ u i) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun x ↦ ∑' i : ι, g i x)
      (fun x m ↦ ∑' i : ι, iteratedFDeriv ℝ m (g i) x) := by
  classical
  let _ : Encodable ι := Encodable.ofCountable ι
  let finN : ℕ → Finset ι := fun n ↦
    (Finset.range n).biUnion fun k ↦ (Encodable.decode (α := ι) k).toFinset
  have htend_finN : Tendsto finN atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro t
    refine ⟨t.sup (fun i ↦ Encodable.encode i + 1), fun n hn i hi ↦ ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨Encodable.encode i, Finset.mem_range.mpr ?_, ?_⟩
    · exact lt_of_lt_of_le (Nat.lt_succ_self _)
        ((Finset.le_sup (f := fun j ↦ Encodable.encode j + 1) hi).trans hn)
    · simp [Encodable.encodek]
  have hsum_deriv : ∀ (m : ℕ) (x : E), Summable fun i : ι ↦ iteratedFDeriv ℝ m (g i) x := by
    intro m x
    obtain ⟨U, hU, u, hu, hbound⟩ := hloc m x
    exact Summable.of_norm_bounded hu fun i ↦ hbound i x (mem_of_mem_nhds hU)
  have hsum_val : ∀ x : E, Summable fun i : ι ↦ g i x := fun x ↦ by
    obtain ⟨U, hU, u, hu, hbound⟩ := hloc 0 x
    exact Summable.of_norm_bounded hu fun i ↦ by
      simpa [norm_iteratedFDeriv_zero] using hbound i x (mem_of_mem_nhds hU)
  let F : ℕ → E → ℂ := fun n x ↦ ∑ i ∈ finN n, g i x
  have hF_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (F n) := fun n ↦ ContDiff.sum fun i _ ↦ hg i
  have hF_deriv : ∀ (n m : ℕ) (x : E),
      iteratedFDeriv ℝ m (F n) x = ∑ i ∈ finN n, iteratedFDeriv ℝ m (g i) x := fun n m x ↦ by
    have hcont : ∀ j ∈ finN n, ContDiff ℝ m (g j) := fun j _ ↦
      (hg j).of_le (WithTop.coe_le_coe.2 le_top)
    have hsum_fn := iteratedFDeriv_sum (𝕜 := ℝ) (u := finN n) (f := g) (i := m) hcont
    simpa [F, Finset.sum_apply] using congrFun hsum_fn x
  have hloc_unif : ∀ m : ℕ,
      TendstoLocallyUniformly (fun n x ↦ iteratedFDeriv ℝ m (F n) x)
        (fun x ↦ ∑' i : ι, iteratedFDeriv ℝ m (g i) x) atTop := fun m ↦ by
    intro V hV x₀
    obtain ⟨ε, hε, hV_ball⟩ := Metric.mem_uniformity_dist.mp hV
    obtain ⟨U, hU, u, hu, hbound⟩ := hloc m x₀
    refine ⟨U, hU, ?_⟩
    have htsum_tend : Tendsto (fun n ↦ ∑ i ∈ finN n, u i) atTop (𝓝 (∑' i : ι, u i)) :=
      hu.hasSum.comp htend_finN
    have hsub_tend : Tendsto (fun n ↦ (∑' i : ι, u i) - ∑ i ∈ finN n, u i) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i : ι, u i)).sub htsum_tend
    have htail : ∀ᶠ n in atTop, |(∑' i : ι, u i) - ∑ i ∈ finN n, u i| < ε := by
      filter_upwards [hsub_tend.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
      simpa [Metric.mem_ball, Real.dist_eq] using hn
    filter_upwards [htail] with n hn x hx
    apply hV_ball
    rw [hF_deriv n m x, dist_eq_norm]
    let sc : Set ι := (finN n : Set ι)ᶜ
    have hsub : (∑' i : ι, iteratedFDeriv ℝ m (g i) x) - ∑ i ∈ finN n, iteratedFDeriv ℝ m (g i) x =
        ∑' i : sc, iteratedFDeriv ℝ m (g i) x := by
      rw [← (hsum_deriv m x).sum_add_tsum_compl (s := finN n)]
      abel
    have hu_sub : (∑' i : ι, u i) - ∑ i ∈ finN n, u i = ∑' i : sc, u i := by
      rw [← hu.sum_add_tsum_compl (s := finN n)]
      abel
    have hsn : Summable fun i : sc ↦ ‖iteratedFDeriv ℝ m (g i) x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hbound i x hx) (hu.subtype _)
    have hnorm_le : ‖∑' i : sc, iteratedFDeriv ℝ m (g i) x‖ ≤ ∑' i : sc, u i :=
      (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun i ↦ hbound i x hx) (hu.subtype _))
    have hu_nonneg : 0 ≤ ∑' i : sc, u i :=
      tsum_nonneg fun i ↦ (norm_nonneg _).trans (hbound i x hx)
    rw [hsub]
    rw [hu_sub, abs_of_nonneg hu_nonneg] at hn
    exact lt_of_le_of_lt hnorm_le hn
  have hpt : ∀ x : E, Tendsto (fun n ↦ F n x) atTop (𝓝 (∑' i : ι, g i x)) := fun x ↦
    (hsum_val x).hasSum.comp htend_finN
  exact .of_tendstoLocallyUniformly
    (fun n ↦ ((hF_smooth n).of_le (WithTop.coe_le_coe.2 le_top)).ftaylorSeries)
    (fun m _ ↦ hloc_unif m) hpt

private lemma norm_iteratedFDeriv_le_exp_sub {d : ℕ} (G : ExpSchwartzTorusReal d PUnit) (m : ℕ)
    (z : Fin d → ℝ) {t R r : ℝ} (htri : r - R ≤ |t|) :
    ‖iteratedFDeriv ℝ m (G.slice PUnit.unit) (z, t)‖ ≤
      ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G * Real.exp R * Real.exp (-r) := by
  have hsem := ExpSchwartzTorusReal.le_seminorm ℂ 1 m G PUnit.unit (z, t)
  simp only [Nat.cast_one, one_mul] at hsem
  have hnorm : ‖iteratedFDeriv ℝ m (G.slice PUnit.unit) (z, t)‖ ≤
      ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G * Real.exp (-|t|) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hsem
  refine hnorm.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (apply_nonneg _ _)

/-! ### Periodization operator `ExpSchwartzTorusReal d PUnit →L[ℂ] SmoothTorusFin (d + 1) PUnit` -/

/-- Taylor series of the unit-periodized sum `∑' k : ℤ, G (z, t + k)`. -/
theorem unitPeriodize_ftaylor {d : ℕ} (G : ExpSchwartzTorusReal d PUnit) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞)
      (fun p : (Fin d → ℝ) × ℝ ↦ ∑' k : ℤ, G.slice PUnit.unit (p.1, p.2 + (k : ℝ)))
      (fun p m ↦ ∑' k : ℤ, iteratedFDeriv ℝ m (G.slice PUnit.unit) (p.1, p.2 + (k : ℝ))) := by
  let g : ℤ → ((Fin d → ℝ) × ℝ) → ℂ := fun k p ↦ G.slice PUnit.unit (p + (0, (k : ℝ)))
  have hg : ∀ k : ℤ, ContDiff ℝ ∞ (g k) := fun k ↦
    (G.smooth' PUnit.unit).comp (contDiff_id.add contDiff_const)
  have hderiv_eq : ∀ (k : ℤ) (m : ℕ) (p : (Fin d → ℝ) × ℝ),
      iteratedFDeriv ℝ m (g k) p = iteratedFDeriv ℝ m (G.slice PUnit.unit) (p.1, p.2 + (k : ℝ)) :=
    fun k m p ↦ by
      have hpt : p + ((0 : Fin d → ℝ), (k : ℝ)) = (p.1, p.2 + (k : ℝ)) :=
        Prod.ext (add_zero p.1) rfl
      rw [← hpt]
      exact iteratedFDeriv_comp_add_right (f := G.slice PUnit.unit) m (0, (k : ℝ)) p
  have hloc : ∀ (m : ℕ) (p₀ : (Fin d → ℝ) × ℝ),
      ∃ U ∈ 𝓝 p₀, ∃ u : ℤ → ℝ, Summable u ∧
        ∀ (k : ℤ), ∀ p ∈ U, ‖iteratedFDeriv ℝ m (g k) p‖ ≤ u k := fun m p₀ ↦ by
    let R : ℝ := |p₀.2| + 1
    refine ⟨Metric.ball p₀ 1, Metric.ball_mem_nhds p₀ zero_lt_one,
      fun k : ℤ ↦ ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G *
        Real.exp R * Real.exp (-|(k : ℝ)|), ?_, fun k p hp ↦ ?_⟩
    · have hsum : Summable fun k : ℤ ↦ Real.exp (-|(k : ℝ)|) := by
        simpa using summable_exp_neg_mul_abs (c := 1) (T := 1) zero_lt_one zero_lt_one 0
      exact hsum.mul_left _
    · rw [hderiv_eq k m p]
      have hp_dist : |p.2 - p₀.2| < 1 := by
        have h1 : dist p.2 p₀.2 ≤ dist p p₀ := le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)
        have h2 : dist p p₀ < 1 := Metric.mem_ball.mp hp
        rw [Real.dist_eq] at h1
        linarith
      have hp_abs : |p.2| ≤ R := by
        have := abs_sub_abs_le_abs_sub p.2 p₀.2
        linarith
      have htri : |(k : ℝ)| - R ≤ |p.2 + (k : ℝ)| := by
        have h1 := abs_sub_abs_le_abs_sub (k : ℝ) (-p.2)
        rw [abs_neg, sub_neg_eq_add, add_comm] at h1
        linarith
      exact norm_iteratedFDeriv_le_exp_sub G m p.1 htri
  have hts := hasFTaylorSeriesUpTo_of_summable_bound g hg hloc
  have hfun : (fun p : (Fin d → ℝ) × ℝ ↦ ∑' k : ℤ, g k p) =
      fun p ↦ ∑' k : ℤ, G.slice PUnit.unit (p.1, p.2 + (k : ℝ)) := funext fun p ↦
    tsum_congr fun k ↦ congrArg (G.slice PUnit.unit) (Prod.ext (add_zero p.1) rfl)
  have hser : (fun p m ↦ ∑' k : ℤ, iteratedFDeriv ℝ m (g k) p) =
      fun p m ↦ ∑' k : ℤ, iteratedFDeriv ℝ m (G.slice PUnit.unit) (p.1, p.2 + (k : ℝ)) :=
    funext fun p ↦ funext fun m ↦ tsum_congr fun k ↦ hderiv_eq k m p
  rwa [hfun, hser] at hts

/-- Underlying function of `unitPeriodizeTorusCLM`. -/
def unitPeriodizeTorusFun {d : ℕ} (G : ExpSchwartzTorusReal d PUnit) :
    SmoothTorusFin (d + 1) PUnit where
  toFun y _ := ∑' k : ℤ, G.toFun (Fin.init y) PUnit.unit (y (Fin.last d) + (k : ℝ))
  periodic' y m _ := by
    have hinit : Fin.init (fun i ↦ y i + (m i : ℝ)) =
        fun i : Fin d ↦ Fin.init y i + (m i.castSucc : ℝ) := rfl
    rw [hinit]
    have hlast : (fun i ↦ y i + (m i : ℝ)) (Fin.last d) =
        y (Fin.last d) + (m (Fin.last d) : ℝ) := rfl
    rw [hlast]
    rw [← (Equiv.subRight (m (Fin.last d))).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [G.periodic' (Fin.init y) (fun i ↦ m i.castSucc) PUnit.unit]
    congr 1
    simp only [Equiv.subRight_apply, Int.cast_sub]
    ring
  smooth' _ := (unitPeriodize_ftaylor G).contDiff.comp (finSuccProdCLE d).contDiff

/-- Unit-periodization operator sending `G : ExpSchwartzTorusReal d PUnit` to
`(y, ()) ↦ ∑' k : ℤ, G.toFun (Fin.init y) () (y (Fin.last d) + k)` in
`SmoothTorusFin (d + 1) PUnit`. -/
def unitPeriodizeTorusCLM (d : ℕ) :
    ExpSchwartzTorusReal d PUnit →L[ℂ] SmoothTorusFin (d + 1) PUnit := by
  let e := finSuccProdCLE d
  have hsum_val : ∀ (G : ExpSchwartzTorusReal d PUnit) (z : Fin d → ℝ) (t : ℝ),
      Summable fun k : ℤ ↦ G.toFun z PUnit.unit (t + (k : ℝ)) := fun G z t ↦ by
    have h := (summable_exp_neg_mul_abs (c := 1) (T := 1) zero_lt_one zero_lt_one t).mul_left
      (ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 0 G)
    refine Summable.of_norm_bounded h fun k ↦ ?_
    have hsem := ExpSchwartzTorusReal.norm_toFun_le_seminorm G 1 z PUnit.unit (t + (k : ℝ))
    simp only [Nat.cast_one, one_mul, mul_one, neg_mul, one_mul] at hsem ⊢
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hsem
  let lm : ExpSchwartzTorusReal d PUnit →ₗ[ℂ] SmoothTorusFin (d + 1) PUnit :=
    { toFun := unitPeriodizeTorusFun
      map_add' := fun G₁ G₂ ↦ SmoothTorusFin.ext fun y _ ↦
        (hsum_val G₁ (Fin.init y) (y (Fin.last d))).tsum_add
          (hsum_val G₂ (Fin.init y) (y (Fin.last d)))
      map_smul' := fun c G ↦ SmoothTorusFin.ext fun y _ ↦ by
        simpa [unitPeriodizeTorusFun] using (tsum_mul_left (a := c)
          (f := fun k : ℤ ↦ G.toFun (Fin.init y) PUnit.unit (y (Fin.last d) + (k : ℝ)))) }
  refine ContinuousLinearMap.mk lm ?_
  refine WithSeminorms.continuous_of_isBounded (ExpSchwartzTorusReal.withSeminorms ℂ)
    (SmoothTorusFin.withSeminorms ℂ) lm fun m ↦ ?_
  obtain ⟨B, hB0, hB⟩ := exists_uniform_bound_tsum_exp_neg_mul_abs (c := 1) (T := 1)
    zero_lt_one zero_lt_one
  let C : ℝ≥0 := ⟨B * ‖e.toContinuousLinearMap‖ ^ m, by positivity⟩
  refine ⟨{(1, m)}, C, ?_⟩
  rw [Finset.sup_singleton]
  refine Seminorm.le_def.2 fun G ↦ ?_
  change SmoothTorusFin.seminorm ℂ (d + 1) PUnit m (unitPeriodizeTorusFun G) ≤
    (C : ℝ) * ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G
  refine SmoothTorusFin.seminorm_le_bound ℂ m (unitPeriodizeTorusFun G)
    (mul_nonneg C.2 (apply_nonneg _ _)) fun q y ↦ ?_
  have hcomp : (unitPeriodizeTorusFun G).slice q =
      (fun p : (Fin d → ℝ) × ℝ ↦ ∑' k : ℤ, G.slice PUnit.unit (p.1, p.2 + (k : ℝ))) ∘
        e.toContinuousLinearMap := funext fun _ ↦ rfl
  rw [hcomp]
  have hD := e.toContinuousLinearMap.norm_iteratedFDeriv_comp_right_le
    (unitPeriodize_ftaylor G).contDiff y (i := m) (WithTop.coe_le_coe.2 le_top)
  have hser := (unitPeriodize_ftaylor G).eq_iteratedFDeriv (m := m) (mod_cast le_top)
    (e.toContinuousLinearMap y)
  rw [← hser] at hD
  have hterm_le : ∀ k : ℤ,
      ‖iteratedFDeriv ℝ m (G.slice PUnit.unit) ((e y).1, (e y).2 + (k : ℝ))‖ ≤
        ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G * Real.exp (-|(e y).2 + (k : ℝ) * 1|) :=
    fun k ↦ by
      have hsem := ExpSchwartzTorusReal.le_seminorm ℂ 1 m G PUnit.unit ((e y).1, (e y).2 + (k : ℝ))
      simp only [Nat.cast_one, one_mul, mul_one] at hsem ⊢
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hsem
  have hsum_bd : Summable fun k : ℤ ↦
      ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G * Real.exp (-|(e y).2 + (k : ℝ) * 1|) := by
    simpa [neg_mul, one_mul] using
      (summable_exp_neg_mul_abs (c := 1) (T := 1) zero_lt_one zero_lt_one (e y).2).mul_left
        (ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G)
  have htsum_norm :
      ‖∑' k : ℤ, iteratedFDeriv ℝ m (G.slice PUnit.unit) ((e y).1, (e y).2 + (k : ℝ))‖ ≤
        ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G * B := by
    have hsn : Summable fun k : ℤ ↦
        ‖iteratedFDeriv ℝ m (G.slice PUnit.unit) ((e y).1, (e y).2 + (k : ℝ))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_bd
    calc ‖∑' k : ℤ, iteratedFDeriv ℝ m (G.slice PUnit.unit) ((e y).1, (e y).2 + (k : ℝ))‖
        ≤ ∑' k : ℤ, ‖iteratedFDeriv ℝ m (G.slice PUnit.unit) ((e y).1, (e y).2 + (k : ℝ))‖ :=
          norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k : ℤ, ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G *
            Real.exp (-|(e y).2 + (k : ℝ) * 1|) := hsn.tsum_le_tsum hterm_le hsum_bd
      _ = ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G *
            ∑' k : ℤ, Real.exp (-1 * |(e y).2 + (k : ℝ) * 1|) := by
          rw [tsum_mul_left]; congr 1; exact tsum_congr fun k ↦ by simp
      _ ≤ ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G * B :=
          mul_le_mul_of_nonneg_left (hB (e y).2) (apply_nonneg _ _)
  calc ‖iteratedFDeriv ℝ m ((fun p ↦ ∑' k : ℤ, G.slice PUnit.unit (p.1, p.2 + (k : ℝ))) ∘
          e.toContinuousLinearMap) y‖
      ≤ ‖∑' k : ℤ, iteratedFDeriv ℝ m (G.slice PUnit.unit) ((e y).1, (e y).2 + (k : ℝ))‖ *
          ‖e.toContinuousLinearMap‖ ^ m := hD
    _ ≤ (ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G * B) * ‖e.toContinuousLinearMap‖ ^ m :=
        mul_le_mul_of_nonneg_right htsum_norm (by positivity)
    _ = (C : ℝ) * ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m G := by
        change _ = (B * ‖e.toContinuousLinearMap‖ ^ m) * _; ring

@[simp] theorem unitPeriodizeTorusCLM_toFun (d : ℕ) (G : ExpSchwartzTorusReal d PUnit)
    (y : Fin (d + 1) → ℝ) :
    (unitPeriodizeTorusCLM d G).toFun y PUnit.unit =
      ∑' k : ℤ, G.toFun (Fin.init y) PUnit.unit (y (Fin.last d) + (k : ℝ)) := rfl

/-- Sheared torus periodization operator
`F ↦ ((w, t) ↦ ∑' k : ℤ, F (w + (t + k) • a, T * (t + k)))` mapping
`ExpSchwartzTorusReal d PUnit →L[ℂ] SmoothTorusFin (d + 1) PUnit`. -/
def periodizeTorusCLM (d : ℕ) (a : Fin d → ℝ) {T : ℝ} (hT : 0 < T) :
    ExpSchwartzTorusReal d PUnit →L[ℂ] SmoothTorusFin (d + 1) PUnit :=
  (unitPeriodizeTorusCLM d).comp
    (ExpSchwartzTorusReal.pullbackShearScaleCLM
      (ContinuousLinearMap.id ℝ (Fin d → ℝ)) (fun k ↦ ⟨k, rfl⟩) a 0 id hT.ne' 0)

@[simp] theorem periodizeTorusCLM_toFun (d : ℕ) (a : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (F : ExpSchwartzTorusReal d PUnit) (y : Fin (d + 1) → ℝ) :
    (periodizeTorusCLM d a hT F).toFun y PUnit.unit =
      ∑' k : ℤ, F.toFun (Fin.init y + (y (Fin.last d) + (k : ℝ)) • a) PUnit.unit
        (T * (y (Fin.last d) + (k : ℝ))) := by
  simp [periodizeTorusCLM]

/-! ### Half-line telescoping operator for `ker Φ_γ = range P_γ` -/

/-- Every iterated derivative of `Real.smoothTransition` is globally bounded on `ℝ`. -/
theorem exists_bound_iteratedFDeriv_smoothTransition (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ,
      ‖iteratedFDeriv ℝ i (fun t : ℝ ↦ (Real.smoothTransition t : ℂ)) u‖ ≤ B := by
  let f : ℝ → ℂ := fun t ↦ (Real.smoothTransition t : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff
  have hcont : Continuous (fun u : ℝ ↦ ‖iteratedFDeriv ℝ i f u‖) :=
    (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 1, by positivity, fun u ↦ ?_⟩
  by_cases hu0 : u < 0
  · have hev : f =ᶠ[𝓝 u] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hu0] with t ht
      simp [f, Real.smoothTransition.zero_of_nonpos ht.le]
    rw [hev.iteratedFDeriv ℝ i |>.eq_of_nhds, ExpSchwartzTorusReal.iteratedFDeriv_zero_eq_zero,
      norm_zero]
    positivity
  · by_cases hu1 : 1 < u
    · have hev : f =ᶠ[𝓝 u] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds hu1] with t ht
        simp [f, Real.smoothTransition.one_of_one_le ht.le]
      rw [hev.iteratedFDeriv ℝ i |>.eq_of_nhds]
      cases i with
      | zero =>
        rw [norm_iteratedFDeriv_zero, norm_one]
        exact le_max_right M 1
      | succ k =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
        simp only [Pi.zero_apply, norm_zero]
        positivity
    · have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp hu0, not_lt.mp hu1⟩
      have hb := hM u huIcc
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_left M 1)

/-- Taylor series of the right half-line sum `∑' k : ℕ, F (z + k • a, u + k * T)`. -/
theorem rightTail_ftaylor {d : ℕ} (a : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (F : ExpSchwartzTorusReal d PUnit) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞)
      (fun p : (Fin d → ℝ) × ℝ ↦
        ∑' k : ℕ, F.slice PUnit.unit (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T))
      (fun p m ↦
        ∑' k : ℕ, iteratedFDeriv ℝ m (F.slice PUnit.unit)
          (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T)) := by
  let g : ℕ → ((Fin d → ℝ) × ℝ) → ℂ := fun k p ↦
    F.slice PUnit.unit (p + ((k : ℝ) • a, (k : ℝ) * T))
  have hg : ∀ k : ℕ, ContDiff ℝ ∞ (g k) := fun k ↦
    (F.smooth' PUnit.unit).comp (contDiff_id.add contDiff_const)
  have hderiv_eq : ∀ (k m : ℕ) (p : (Fin d → ℝ) × ℝ),
      iteratedFDeriv ℝ m (g k) p =
        iteratedFDeriv ℝ m (F.slice PUnit.unit) (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T) :=
    fun k m p ↦ by
      have hpt : p + ((k : ℝ) • a, (k : ℝ) * T) = (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T) := rfl
      rw [← hpt]
      exact iteratedFDeriv_comp_add_right (f := F.slice PUnit.unit) m ((k : ℝ) • a, (k : ℝ) * T) p
  have hloc : ∀ (m : ℕ) (p₀ : (Fin d → ℝ) × ℝ),
      ∃ U ∈ 𝓝 p₀, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ (k : ℕ), ∀ p ∈ U, ‖iteratedFDeriv ℝ m (g k) p‖ ≤ u k := fun m p₀ ↦ by
    let R : ℝ := |p₀.2| + 1
    refine ⟨Metric.ball p₀ 1, Metric.ball_mem_nhds p₀ zero_lt_one,
      fun k : ℕ ↦ ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m F *
        Real.exp R * Real.exp (-((k : ℝ) * T)), ?_, fun k p hp ↦ ?_⟩
    · have hsum : Summable fun k : ℕ ↦ Real.exp (-((k : ℝ) * T)) := by
        simpa [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hT.le)] using
          summable_nat_exp_neg_mul_abs_add (c := 1) (T := T) zero_lt_one hT 0
      exact hsum.mul_left _
    · rw [hderiv_eq k m p]
      have hp_dist : |p.2 - p₀.2| < 1 := by
        have h1 : dist p.2 p₀.2 ≤ dist p p₀ := le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)
        have h2 : dist p p₀ < 1 := Metric.mem_ball.mp hp
        rw [Real.dist_eq] at h1; linarith
      have hp_abs : |p.2| ≤ R := by
        have := abs_sub_abs_le_abs_sub p.2 p₀.2; linarith
      have htri : (k : ℝ) * T - R ≤ |p.2 + (k : ℝ) * T| := by
        have h1 := abs_sub_abs_le_abs_sub ((k : ℝ) * T) (-p.2)
        rw [abs_neg, sub_neg_eq_add, add_comm,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hT.le)] at h1
        linarith
      exact norm_iteratedFDeriv_le_exp_sub F m (p.1 + (k : ℝ) • a) htri
  have hts := hasFTaylorSeriesUpTo_of_summable_bound g hg hloc
  have hfun : (fun p : (Fin d → ℝ) × ℝ ↦ ∑' k : ℕ, g k p) =
      fun p ↦ ∑' k : ℕ, F.slice PUnit.unit (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T) := rfl
  have hser : (fun p m ↦ ∑' k : ℕ, iteratedFDeriv ℝ m (g k) p) =
      fun p m ↦ ∑' k : ℕ, iteratedFDeriv ℝ m (F.slice PUnit.unit)
        (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T) :=
    funext fun p ↦ funext fun m ↦ tsum_congr fun k ↦ hderiv_eq k m p
  rwa [hfun, hser] at hts

/-- Taylor series of the left half-line sum `∑' k : ℕ, F (z - (k+1) • a, u - (k+1) * T)`. -/
theorem leftTail_ftaylor {d : ℕ} (a : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (F : ExpSchwartzTorusReal d PUnit) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞)
      (fun p : (Fin d → ℝ) × ℝ ↦
        ∑' k : ℕ, F.slice PUnit.unit
          (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T))
      (fun p m ↦
        ∑' k : ℕ, iteratedFDeriv ℝ m (F.slice PUnit.unit)
          (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T)) := by
  let g : ℕ → ((Fin d → ℝ) × ℝ) → ℂ := fun k p ↦
    F.slice PUnit.unit (p + (-(((k + 1 : ℕ) : ℝ) • a), -(((k + 1 : ℕ) : ℝ) * T)))
  have hg : ∀ k : ℕ, ContDiff ℝ ∞ (g k) := fun k ↦
    (F.smooth' PUnit.unit).comp (contDiff_id.add contDiff_const)
  have hderiv_eq : ∀ (k m : ℕ) (p : (Fin d → ℝ) × ℝ),
      iteratedFDeriv ℝ m (g k) p =
        iteratedFDeriv ℝ m (F.slice PUnit.unit)
          (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T) := fun k m p ↦ by
    have hpt : p + (-(((k + 1 : ℕ) : ℝ) • a), -(((k + 1 : ℕ) : ℝ) * T)) =
        (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T) :=
      Prod.ext (sub_eq_add_neg _ _).symm (sub_eq_add_neg _ _).symm
    rw [← hpt]
    exact iteratedFDeriv_comp_add_right (f := F.slice PUnit.unit) m
      (-(((k + 1 : ℕ) : ℝ) • a), -(((k + 1 : ℕ) : ℝ) * T)) p
  have hloc : ∀ (m : ℕ) (p₀ : (Fin d → ℝ) × ℝ),
      ∃ U ∈ 𝓝 p₀, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ (k : ℕ), ∀ p ∈ U, ‖iteratedFDeriv ℝ m (g k) p‖ ≤ u k := fun m p₀ ↦ by
    let R : ℝ := |p₀.2| + 1
    refine ⟨Metric.ball p₀ 1, Metric.ball_mem_nhds p₀ zero_lt_one,
      fun k : ℕ ↦ ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 m F *
        Real.exp R * Real.exp (-(((k + 1 : ℕ) : ℝ) * T)), ?_, fun k p hp ↦ ?_⟩
    · have hsum : Summable fun k : ℕ ↦ Real.exp (-(((k + 1 : ℕ) : ℝ) * T)) :=
        (summable_nat_exp_neg_mul_abs_sub (c := 1) (T := T) zero_lt_one hT 0).congr fun k ↦ by
          rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hT.le)]
          simp
      exact hsum.mul_left _
    · rw [hderiv_eq k m p]
      have hp_dist : |p.2 - p₀.2| < 1 := by
        have h1 : dist p.2 p₀.2 ≤ dist p p₀ := le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)
        have h2 : dist p p₀ < 1 := Metric.mem_ball.mp hp
        rw [Real.dist_eq] at h1; linarith
      have hp_abs : |p.2| ≤ R := by
        have := abs_sub_abs_le_abs_sub p.2 p₀.2; linarith
      have htri : ((k + 1 : ℕ) : ℝ) * T - R ≤ |p.2 - ((k + 1 : ℕ) : ℝ) * T| := by
        have h1 := abs_sub_abs_le_abs_sub (((k + 1 : ℕ) : ℝ) * T) p.2
        rw [abs_sub_comm, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (k + 1)) hT.le)] at h1
        linarith
      exact norm_iteratedFDeriv_le_exp_sub F m (p.1 - ((k + 1 : ℕ) : ℝ) • a) htri
  have hts := hasFTaylorSeriesUpTo_of_summable_bound g hg hloc
  have hfun : (fun p : (Fin d → ℝ) × ℝ ↦ ∑' k : ℕ, g k p) =
      fun p ↦ ∑' k : ℕ, F.slice PUnit.unit
        (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T) := funext fun p ↦
    tsum_congr fun k ↦ congrArg (F.slice PUnit.unit)
      (Prod.ext (sub_eq_add_neg _ _).symm (sub_eq_add_neg _ _).symm)
  have hser : (fun p m ↦ ∑' k : ℕ, iteratedFDeriv ℝ m (g k) p) =
      fun p m ↦ ∑' k : ℕ, iteratedFDeriv ℝ m (F.slice PUnit.unit)
        (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T) :=
    funext fun p ↦ funext fun m ↦ tsum_congr fun k ↦ hderiv_eq k m p
  rwa [hfun, hser] at hts

/-- Smoothly patched half-line telescoping function:
`(z, u) ↦ χ₊(u) * ∑_{k ≥ 0} F(z + k a, u + k T) - (1 - χ₊(u)) * ∑_{k ≥ 1} F(z - k a, u - k T)`.
-/
def halfLineTelescopeFun {d : ℕ} (a : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (F : ExpSchwartzTorusReal d PUnit) : ExpSchwartzTorusReal d PUnit := by
  let χp : ℝ → ℂ := fun u ↦ (Real.smoothTransition u : ℂ)
  let χm : ℝ → ℂ := fun u ↦ 1 - (Real.smoothTransition u : ℂ)
  have hχp_smooth : ContDiff ℝ ∞ χp :=
    Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff
  have hχm_smooth : ContDiff ℝ ∞ χm := contDiff_const.sub hχp_smooth
  let sndCLM : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ
  have hsnd_le : ‖sndCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [sndCLM] using norm_snd_le x
  let Sp : ((Fin d → ℝ) × ℝ) → ℂ := fun p ↦
    ∑' k : ℕ, F.slice PUnit.unit (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T)
  let Sm : ((Fin d → ℝ) × ℝ) → ℂ := fun p ↦
    ∑' k : ℕ, F.slice PUnit.unit (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T)
  have hSp_ts := rightTail_ftaylor a hT F
  have hSm_ts := leftTail_ftaylor a hT F
  refine
    { toFun := fun z _ u ↦ χp u * Sp (z, u) - χm u * Sm (z, u)
      periodic' := fun z m _ u ↦ by
        have h1 : Sp (fun i ↦ z i + (m i : ℝ), u) = Sp (z, u) := by
          dsimp only [Sp]
          refine tsum_congr fun k ↦ ?_
          have heq : (fun i ↦ z i + (m i : ℝ)) + (k : ℝ) • a =
              fun i ↦ (z + (k : ℝ) • a) i + (m i : ℝ) := funext fun i ↦ by
            simp only [Pi.add_apply, Pi.smul_apply]; ring
          exact (congrArg (fun w ↦ F.toFun w PUnit.unit _) heq).trans (F.periodic' _ m PUnit.unit _)
        have h2 : Sm (fun i ↦ z i + (m i : ℝ), u) = Sm (z, u) := by
          dsimp only [Sm]
          refine tsum_congr fun k ↦ ?_
          have heq : (fun i ↦ z i + (m i : ℝ)) - ((k + 1 : ℕ) : ℝ) • a =
              fun i ↦ (z - ((k + 1 : ℕ) : ℝ) • a) i + (m i : ℝ) := funext fun i ↦ by
            simp only [Pi.sub_apply, Pi.smul_apply]; ring
          exact (congrArg (fun w ↦ F.toFun w PUnit.unit _) heq).trans (F.periodic' _ m PUnit.unit _)
        rw [h1, h2]
      smooth' := fun _ ↦
        ((hχp_smooth.comp contDiff_snd).mul hSp_ts.contDiff).sub
          ((hχm_smooth.comp contDiff_snd).mul hSm_ts.contDiff)
      decay' := fun α m ↦ by
        let α' : ℕ := max α 1
        have hα'_pos : (0 : ℝ) < (α' : ℝ) := by
          have : 1 ≤ α' := le_max_right α 1
          exact_mod_cast this
        have hα_le : (α : ℝ) ≤ (α' : ℝ) := by exact_mod_cast le_max_left α 1
        have hinv_pos : 0 ≤ (1 - Real.exp (-(α' : ℝ) * T))⁻¹ :=
          inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
        choose Bp hBp0 hBp using exists_bound_iteratedFDeriv_smoothTransition
        have hBm : ∀ i : ℕ, ∀ u : ℝ, ‖iteratedFDeriv ℝ i χm u‖ ≤ Bp i + 1 := fun i u ↦ by
          have hsub : iteratedFDeriv ℝ i χm u =
              iteratedFDeriv ℝ i (fun _ : ℝ ↦ (1 : ℂ)) u - iteratedFDeriv ℝ i χp u :=
            iteratedFDeriv_sub_apply (contDiff_const.contDiffAt)
              ((hχp_smooth.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt)
          rw [hsub]
          refine (norm_sub_le _ _).trans ?_
          have h1 : ‖iteratedFDeriv ℝ i (fun _ : ℝ ↦ (1 : ℂ)) u‖ ≤ 1 := by
            cases i with
            | zero => rw [norm_iteratedFDeriv_zero, norm_one]
            | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
          linarith [hBp i u]
        let M : ℝ := ∑ j ∈ Finset.range (m + 1),
          ExpSchwartzTorusReal.seminorm ℂ d PUnit α' j F
        have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
        have hSp_bd : ∀ j ≤ m, ∀ p : (Fin d → ℝ) × ℝ, 0 ≤ p.2 →
            Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ j Sp p‖ ≤
              (1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M := fun j hj p hp0 ↦ by
          rw [← hSp_ts.eq_iteratedFDeriv (mod_cast le_top) p]
          have hterm : ∀ k : ℕ,
              ‖iteratedFDeriv ℝ j (F.slice PUnit.unit) (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T)‖ ≤
                M * Real.exp (-(α' : ℝ) * |p.2 + (k : ℝ) * T|) := fun k ↦ by
            have hsem := (ExpSchwartzTorusReal.le_seminorm ℂ α' j F PUnit.unit
              (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T)).trans
                (Finset.single_le_sum (f := fun r ↦ ExpSchwartzTorusReal.seminorm ℂ d PUnit α' r F)
                  (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
            rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
            exact hsem
          have hsum_rhs : Summable fun k : ℕ ↦ M * Real.exp (-(α' : ℝ) * |p.2 + (k : ℝ) * T|) :=
            (summable_nat_exp_neg_mul_abs_add hα'_pos hT p.2).mul_left M
          have hsn : Summable fun k : ℕ ↦
              ‖iteratedFDeriv ℝ j (F.slice PUnit.unit) (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T)‖ :=
            Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_rhs
          have hnorm : ‖∑' k : ℕ, iteratedFDeriv ℝ j (F.slice PUnit.unit)
              (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T)‖ ≤
              M * (Real.exp (-(α' : ℝ) * p.2) * (1 - Real.exp (-(α' : ℝ) * T))⁻¹) := by
            calc _ ≤ ∑' k : ℕ, ‖iteratedFDeriv ℝ j (F.slice PUnit.unit)
                    (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T)‖ := norm_tsum_le_tsum_norm hsn
              _ ≤ ∑' k : ℕ, M * Real.exp (-(α' : ℝ) * |p.2 + (k : ℝ) * T|) :=
                  hsn.tsum_le_tsum hterm hsum_rhs
              _ = M * ∑' k : ℕ, Real.exp (-(α' : ℝ) * |p.2 + (k : ℝ) * T|) := tsum_mul_left
              _ ≤ M * (Real.exp (-(α' : ℝ) * p.2) * (1 - Real.exp (-(α' : ℝ) * T))⁻¹) :=
                  mul_le_mul_of_nonneg_left (tsum_nat_exp_neg_mul_abs_add_le hα'_pos hT hp0) hM0
          have hexp_le : Real.exp ((α : ℝ) * |p.2|) * Real.exp (-(α' : ℝ) * p.2) ≤ 1 := by
            rw [abs_of_nonneg hp0, ← Real.exp_add, Real.exp_le_one_iff]
            nlinarith
          calc Real.exp ((α : ℝ) * |p.2|) *
                ‖∑' k : ℕ, iteratedFDeriv ℝ j (F.slice PUnit.unit)
                  (p.1 + (k : ℝ) • a, p.2 + (k : ℝ) * T)‖
              ≤ Real.exp ((α : ℝ) * |p.2|) *
                  (M * (Real.exp (-(α' : ℝ) * p.2) * (1 - Real.exp (-(α' : ℝ) * T))⁻¹)) :=
                mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
            _ = (Real.exp ((α : ℝ) * |p.2|) * Real.exp (-(α' : ℝ) * p.2)) *
                  ((1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M) := by ring
            _ ≤ 1 * ((1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M) :=
                mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hinv_pos hM0)
            _ = (1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M := one_mul _
        have hSm_bd : ∀ j ≤ m, ∀ p : (Fin d → ℝ) × ℝ, p.2 ≤ 1 →
            Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ j Sm p‖ ≤
              Real.exp (2 * (α' : ℝ)) * (1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M := fun j hj p hp1 ↦ by
          rw [← hSm_ts.eq_iteratedFDeriv (mod_cast le_top) p]
          have hterm : ∀ k : ℕ,
              ‖iteratedFDeriv ℝ j (F.slice PUnit.unit)
                (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T)‖ ≤
                M * Real.exp (-(α' : ℝ) * |p.2 - ((k + 1 : ℕ) : ℝ) * T|) := fun k ↦ by
            have hsem := (ExpSchwartzTorusReal.le_seminorm ℂ α' j F PUnit.unit
              (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T)).trans
                (Finset.single_le_sum (f := fun r ↦ ExpSchwartzTorusReal.seminorm ℂ d PUnit α' r F)
                  (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
            rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
            exact hsem
          have hsum_rhs : Summable fun k : ℕ ↦
              M * Real.exp (-(α' : ℝ) * |p.2 - ((k + 1 : ℕ) : ℝ) * T|) :=
            (summable_nat_exp_neg_mul_abs_sub hα'_pos hT p.2).mul_left M
          have hsn : Summable fun k : ℕ ↦
              ‖iteratedFDeriv ℝ j (F.slice PUnit.unit)
                (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T)‖ :=
            Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_rhs
          have htail_le : ∑' k : ℕ, Real.exp (-(α' : ℝ) * |p.2 - ((k + 1 : ℕ) : ℝ) * T|) ≤
              Real.exp (2 * (α' : ℝ)) * Real.exp (-(α' : ℝ) * |p.2|) *
                (1 - Real.exp (-(α' : ℝ) * T))⁻¹ := by
            have hshift_le :=
              tsum_nat_exp_neg_mul_abs_sub_le hα'_pos hT (u := p.2 - 1) (by linarith)
            have hpt_le : ∀ k : ℕ,
                Real.exp (-(α' : ℝ) * |p.2 - ((k + 1 : ℕ) : ℝ) * T|) ≤
                  Real.exp (α' : ℝ) * Real.exp (-(α' : ℝ) * |(p.2 - 1) - ((k + 1 : ℕ) : ℝ) * T|) :=
              fun k ↦ by
                rw [← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have htri : |(p.2 - 1) - ((k + 1 : ℕ) : ℝ) * T| ≤
                    |p.2 - ((k + 1 : ℕ) : ℝ) * T| + 1 := by
                  have h1 := abs_add_le (p.2 - ((k + 1 : ℕ) : ℝ) * T) (-1)
                  have heq : p.2 - ((k + 1 : ℕ) : ℝ) * T + -1 =
                      (p.2 - 1) - ((k + 1 : ℕ) : ℝ) * T := by ring
                  rw [heq, abs_neg, abs_one] at h1
                  exact h1
                nlinarith
            have htsum_1 : (∑' k : ℕ, Real.exp (-(α' : ℝ) * |p.2 - ((k + 1 : ℕ) : ℝ) * T|)) ≤
                Real.exp (α' : ℝ) *
                  (Real.exp (-(α' : ℝ) * (-(p.2 - 1))) * (1 - Real.exp (-(α' : ℝ) * T))⁻¹) := by
              calc _ ≤ ∑' k : ℕ, Real.exp (α' : ℝ) *
                      Real.exp (-(α' : ℝ) * |(p.2 - 1) - ((k + 1 : ℕ) : ℝ) * T|) :=
                    (summable_nat_exp_neg_mul_abs_sub hα'_pos hT p.2).tsum_le_tsum hpt_le
                      ((summable_nat_exp_neg_mul_abs_sub hα'_pos hT (p.2 - 1)).mul_left _)
                _ = Real.exp (α' : ℝ) *
                      ∑' k : ℕ, Real.exp (-(α' : ℝ) * |(p.2 - 1) - ((k + 1 : ℕ) : ℝ) * T|) :=
                    tsum_mul_left
                _ ≤ _ := mul_le_mul_of_nonneg_left hshift_le (Real.exp_pos _).le
            refine htsum_1.trans ?_
            rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hinv_pos
            have habs_le : |p.2| ≤ 1 - p.2 + 1 := by
              rcases le_or_gt 0 p.2 with h0 | h0
              · rw [abs_of_nonneg h0]; linarith
              · rw [abs_of_neg h0]; linarith
            nlinarith
          have hnorm : ‖∑' k : ℕ, iteratedFDeriv ℝ j (F.slice PUnit.unit)
              (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T)‖ ≤
              M * (Real.exp (2 * (α' : ℝ)) * Real.exp (-(α' : ℝ) * |p.2|) *
                (1 - Real.exp (-(α' : ℝ) * T))⁻¹) := by
            calc _ ≤ ∑' k : ℕ, ‖iteratedFDeriv ℝ j (F.slice PUnit.unit)
                    (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T)‖ :=
                  norm_tsum_le_tsum_norm hsn
              _ ≤ ∑' k : ℕ, M * Real.exp (-(α' : ℝ) * |p.2 - ((k + 1 : ℕ) : ℝ) * T|) :=
                  hsn.tsum_le_tsum hterm hsum_rhs
              _ = M * ∑' k : ℕ, Real.exp (-(α' : ℝ) * |p.2 - ((k + 1 : ℕ) : ℝ) * T|) :=
                  tsum_mul_left
              _ ≤ _ := mul_le_mul_of_nonneg_left htail_le hM0
          have hexp_le : Real.exp ((α : ℝ) * |p.2|) * Real.exp (-(α' : ℝ) * |p.2|) ≤ 1 := by
            rw [← Real.exp_add, Real.exp_le_one_iff]
            nlinarith [abs_nonneg p.2]
          calc Real.exp ((α : ℝ) * |p.2|) *
                ‖∑' k : ℕ, iteratedFDeriv ℝ j (F.slice PUnit.unit)
                  (p.1 - ((k + 1 : ℕ) : ℝ) • a, p.2 - ((k + 1 : ℕ) : ℝ) * T)‖
              ≤ Real.exp ((α : ℝ) * |p.2|) *
                  (M * (Real.exp (2 * (α' : ℝ)) * Real.exp (-(α' : ℝ) * |p.2|) *
                    (1 - Real.exp (-(α' : ℝ) * T))⁻¹)) :=
                mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
            _ = (Real.exp ((α : ℝ) * |p.2|) * Real.exp (-(α' : ℝ) * |p.2|)) *
                  (Real.exp (2 * (α' : ℝ)) * (1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M) := by ring
            _ ≤ 1 * (Real.exp (2 * (α' : ℝ)) * (1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M) :=
                mul_le_mul_of_nonneg_right hexp_le (by positivity)
            _ = Real.exp (2 * (α' : ℝ)) * (1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M := one_mul _
        let Cp : ℝ := (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Bp i) *
          ((1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M)
        let Cm : ℝ := (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (Bp i + 1)) *
          (Real.exp (2 * (α' : ℝ)) * (1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M)
        have hCp0 : 0 ≤ Cp := mul_nonneg (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hBp0 i)) (mul_nonneg hinv_pos hM0)
        have hCm0 : 0 ≤ Cm := mul_nonneg (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (Nat.cast_nonneg _) (by linarith [hBp0 i])) (by positivity)
        refine ⟨Cp + Cm, fun _ p ↦ ?_⟩
        have hsub : iteratedFDeriv ℝ m
            (fun x : (Fin d → ℝ) × ℝ ↦ χp x.2 * Sp x - χm x.2 * Sm x) p =
            iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ χp x.2 * Sp x) p -
              iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ χm x.2 * Sm x) p :=
          iteratedFDeriv_sub_apply
            ((((hχp_smooth.comp contDiff_snd).mul hSp_ts.contDiff).of_le
              (WithTop.coe_le_coe.2 le_top)).contDiffAt)
            ((((hχm_smooth.comp contDiff_snd).mul hSm_ts.contDiff).of_le
              (WithTop.coe_le_coe.2 le_top)).contDiffAt)
        rw [hsub]
        have hpart1 : Real.exp ((α : ℝ) * |p.2|) *
            ‖iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ χp x.2 * Sp x) p‖ ≤ Cp := by
          by_cases hp0 : p.2 < 0
          · have hev : (fun x : (Fin d → ℝ) × ℝ ↦ χp x.2 * Sp x) =ᶠ[𝓝 p] fun _ ↦ 0 := by
              filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp0] with x hx
              simp [χp, Real.smoothTransition.zero_of_nonpos hx.le]
            rw [hev.iteratedFDeriv ℝ m |>.eq_of_nhds,
              ExpSchwartzTorusReal.iteratedFDeriv_zero_eq_zero, norm_zero, mul_zero]
            exact hCp0
          · have hp_ge : 0 ≤ p.2 := not_lt.mp hp0
            have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := m)
              (hχp_smooth.comp sndCLM.contDiff) hSp_ts.contDiff p (WithTop.coe_le_coe.2 le_top)
            calc Real.exp ((α : ℝ) * |p.2|) *
                  ‖iteratedFDeriv ℝ m (fun x ↦ χp (sndCLM x) * Sp x) p‖
                ≤ Real.exp ((α : ℝ) * |p.2|) * ∑ i ∈ Finset.range (m + 1),
                    (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (χp ∘ sndCLM) p‖ *
                      ‖iteratedFDeriv ℝ (m - i) Sp p‖ :=
                  mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
              _ = ∑ i ∈ Finset.range (m + 1),
                    (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (χp ∘ sndCLM) p‖ *
                      (Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) Sp p‖) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ ∑ i ∈ Finset.range (m + 1),
                    (m.choose i : ℝ) * Bp i * ((1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  have h1 := sndCLM.norm_iteratedFDeriv_comp_right_le hχp_smooth p (i := i)
                    (WithTop.coe_le_coe.2 le_top)
                  have h1' : ‖iteratedFDeriv ℝ i (χp ∘ sndCLM) p‖ ≤ Bp i :=
                    h1.trans ((mul_le_mul (hBp i p.2) (pow_le_one₀ (norm_nonneg _) hsnd_le)
                      (by positivity) (hBp0 i)).trans_eq (mul_one _))
                  exact mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _))
                    (hSp_bd (m - i) (Nat.sub_le m i) p hp_ge) (by positivity)
                    (mul_nonneg (Nat.cast_nonneg _) (hBp0 i))
              _ = Cp := by rw [← Finset.sum_mul]
        have hpart2 : Real.exp ((α : ℝ) * |p.2|) *
            ‖iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ χm x.2 * Sm x) p‖ ≤ Cm := by
          by_cases hp1 : 1 < p.2
          · have hev : (fun x : (Fin d → ℝ) × ℝ ↦ χm x.2 * Sm x) =ᶠ[𝓝 p] fun _ ↦ 0 := by
              filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp1] with x hx
              simp [χm, Real.smoothTransition.one_of_one_le hx.le]
            rw [hev.iteratedFDeriv ℝ m |>.eq_of_nhds,
              ExpSchwartzTorusReal.iteratedFDeriv_zero_eq_zero, norm_zero, mul_zero]
            exact hCm0
          · have hp_le : p.2 ≤ 1 := not_lt.mp hp1
            have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := m)
              (hχm_smooth.comp sndCLM.contDiff) hSm_ts.contDiff p (WithTop.coe_le_coe.2 le_top)
            calc Real.exp ((α : ℝ) * |p.2|) *
                  ‖iteratedFDeriv ℝ m (fun x ↦ χm (sndCLM x) * Sm x) p‖
                ≤ Real.exp ((α : ℝ) * |p.2|) * ∑ i ∈ Finset.range (m + 1),
                    (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (χm ∘ sndCLM) p‖ *
                      ‖iteratedFDeriv ℝ (m - i) Sm p‖ :=
                  mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
              _ = ∑ i ∈ Finset.range (m + 1),
                    (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (χm ∘ sndCLM) p‖ *
                      (Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) Sm p‖) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ ∑ i ∈ Finset.range (m + 1),
                    (m.choose i : ℝ) * (Bp i + 1) *
                      (Real.exp (2 * (α' : ℝ)) * (1 - Real.exp (-(α' : ℝ) * T))⁻¹ * M) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  have h1 := sndCLM.norm_iteratedFDeriv_comp_right_le hχm_smooth p (i := i)
                    (WithTop.coe_le_coe.2 le_top)
                  have h1' : ‖iteratedFDeriv ℝ i (χm ∘ sndCLM) p‖ ≤ Bp i + 1 :=
                    h1.trans ((mul_le_mul (hBm i p.2) (pow_le_one₀ (norm_nonneg _) hsnd_le)
                      (by positivity) (by linarith [hBp0 i])).trans_eq (mul_one _))
                  exact mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _))
                    (hSm_bd (m - i) (Nat.sub_le m i) p hp_le) (by positivity)
                    (mul_nonneg (Nat.cast_nonneg _) (by linarith [hBp0 i]))
              _ = Cm := by rw [← Finset.sum_mul]
        calc Real.exp ((α : ℝ) * |p.2|) * ‖_ - _‖
            ≤ Real.exp ((α : ℝ) * |p.2|) * (‖_‖ + ‖_‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
          _ = Real.exp ((α : ℝ) * |p.2|) * ‖_‖ + Real.exp ((α : ℝ) * |p.2|) * ‖_‖ := mul_add _ _ _
          _ ≤ Cp + Cm := add_le_add hpart1 hpart2 }

@[simp] theorem halfLineTelescopeFun_toFun {d : ℕ} (a : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (F : ExpSchwartzTorusReal d PUnit) (z : Fin d → ℝ) (u : ℝ) :
    (halfLineTelescopeFun a hT F).toFun z PUnit.unit u =
      (Real.smoothTransition u : ℂ) *
        (∑' k : ℕ, F.toFun (z + (k : ℝ) • a) PUnit.unit (u + (k : ℝ) * T)) -
      (1 - (Real.smoothTransition u : ℂ)) *
        (∑' k : ℕ, F.toFun (z - ((k + 1 : ℕ) : ℝ) • a) PUnit.unit (u - ((k + 1 : ℕ) : ℝ) * T)) :=
  rfl

/-- Splitting a $\mathbb{Z}$-sum of `F (z + k a, u + k T)` into nonnegative and negative parts. -/
theorem tsum_int_eq_add_nat_sub {d : ℕ} (a : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (F : ExpSchwartzTorusReal d PUnit) (z : Fin d → ℝ) (u : ℝ) :
    (∑' k : ℤ, F.toFun (z + (k : ℝ) • a) PUnit.unit (u + (k : ℝ) * T)) =
      (∑' k : ℕ, F.toFun (z + (k : ℝ) • a) PUnit.unit (u + (k : ℝ) * T)) +
        ∑' k : ℕ, F.toFun (z - ((k + 1 : ℕ) : ℝ) • a) PUnit.unit (u - ((k + 1 : ℕ) : ℝ) * T) := by
  let f : ℤ → ℂ := fun k ↦ F.toFun (z + (k : ℝ) • a) PUnit.unit (u + (k : ℝ) * T)
  have hf_sum : Summable f := by
    have hbd := (summable_exp_neg_mul_abs (c := 1) (T := T) zero_lt_one hT u).mul_left
      (ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 0 F)
    refine Summable.of_norm_bounded hbd fun k ↦ ?_
    have hsem := ExpSchwartzTorusReal.norm_toFun_le_seminorm F 1 (z + (k : ℝ) • a) PUnit.unit
      (u + (k : ℝ) * T)
    simp only [Nat.cast_one, one_mul, neg_mul, one_mul] at hsem ⊢
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hsem
  let s : Set ℤ := {k : ℤ | 0 ≤ k}
  have h1 : HasSum (fun k : s ↦ f k)
      (∑' k : ℕ, F.toFun (z + (k : ℝ) • a) PUnit.unit (u + (k : ℝ) * T)) := by
    let e1 : ℕ ≃ s :=
      { toFun := fun n ↦ ⟨(n : ℤ), Int.natCast_nonneg n⟩
        invFun := fun k ↦ k.1.toNat
        left_inv := fun n ↦ Int.toNat_natCast n
        right_inv := fun k ↦ Subtype.ext (Int.toNat_of_nonneg k.2) }
    exact (e1.hasSum_iff).mp ((hf_sum.comp_injective Int.ofNat_injective).hasSum)
  have h2 : HasSum (fun k : (sᶜ : Set ℤ) ↦ f k)
      (∑' k : ℕ, F.toFun (z - ((k + 1 : ℕ) : ℝ) • a) PUnit.unit (u - ((k + 1 : ℕ) : ℝ) * T)) := by
    let e2 : ℕ ≃ (sᶜ : Set ℤ) :=
      { toFun := fun n ↦ ⟨Int.negSucc n, by change ¬ (0 ≤ Int.negSucc n); omega⟩
        invFun := fun k ↦ match k.1 with
          | Int.ofNat _ => 0
          | Int.negSucc n => n
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨k, hk⟩ ↦ by
          cases k with
          | ofNat n => exfalso; exact hk (Int.natCast_nonneg n)
          | negSucc n => rfl }
    have hneg_eq : (fun n : ℕ ↦ f (Int.negSucc n)) =
        fun k : ℕ ↦ F.toFun (z - ((k + 1 : ℕ) : ℝ) • a) PUnit.unit
          (u - ((k + 1 : ℕ) : ℝ) * T) := funext fun k ↦ by
      simp only [f, Int.cast_negSucc]
      congr 1
      · ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
      · push_cast; ring
    have hsum_neg : Summable fun n : ℕ ↦ f (Int.negSucc n) :=
      hf_sum.comp_injective fun _ _ h ↦ Int.negSucc.inj h
    have hhas : HasSum (fun n : ℕ ↦ f (Int.negSucc n))
        (∑' k : ℕ, F.toFun (z - ((k + 1 : ℕ) : ℝ) • a) PUnit.unit
          (u - ((k + 1 : ℕ) : ℝ) * T)) := by
      rw [hneg_eq]
      exact (hneg_eq ▸ hsum_neg).hasSum
    exact (e2.hasSum_iff).mp hhas
  exact (h1.add_compl h2).tsum_eq

/-- When the two-sided $\mathbb{Z}$-sum of `F` vanishes at `(z, u)`, `halfLineTelescopeFun` agrees
exactly with the right-sided sum `∑' k : ℕ, F (z + k a, u + k T)`. -/
theorem halfLineTelescopeFun_eq_tsum_nat_of_zero {d : ℕ} (a : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (F : ExpSchwartzTorusReal d PUnit) {z : Fin d → ℝ} {u : ℝ}
    (h0 : ∑' k : ℤ, F.toFun (z + (k : ℝ) • a) PUnit.unit (u + (k : ℝ) * T) = 0) :
    (halfLineTelescopeFun a hT F).toFun z PUnit.unit u =
      ∑' k : ℕ, F.toFun (z + (k : ℝ) • a) PUnit.unit (u + (k : ℝ) * T) := by
  have hsp := tsum_int_eq_add_nat_sub a hT F z u
  rw [h0] at hsp
  have hneg : (∑' k : ℕ, F.toFun (z - ((k + 1 : ℕ) : ℝ) • a) PUnit.unit
      (u - ((k + 1 : ℕ) : ℝ) * T)) =
      -(∑' k : ℕ, F.toFun (z + (k : ℝ) • a) PUnit.unit (u + (k : ℝ) * T)) :=
    eq_neg_of_add_eq_zero_right hsp.symm
  rw [halfLineTelescopeFun_toFun, hneg]
  ring

/-- Telescoping identity: when the $\mathbb{Z}$-sum vanishes at `(z, u)`, `halfLineTelescopeFun`
inverts `F ↦ F - shift F`. -/
theorem halfLineTelescopeFun_sub_shift {d : ℕ} (a : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (F : ExpSchwartzTorusReal d PUnit) {z : Fin d → ℝ} {u : ℝ}
    (h0 : ∑' k : ℤ, F.toFun (z + (k : ℝ) • a) PUnit.unit (u + (k : ℝ) * T) = 0) :
    (halfLineTelescopeFun a hT F).toFun z PUnit.unit u -
      (halfLineTelescopeFun a hT F).toFun (z + a) PUnit.unit (u + T) = F.toFun z PUnit.unit u := by
  have h0_shift :
      ∑' k : ℤ, F.toFun ((z + a) + (k : ℝ) • a) PUnit.unit ((u + T) + (k : ℝ) * T) = 0 := by
    rw [← h0, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    congr 1
    · ext i
      simp only [Equiv.subRight_apply, Int.cast_sub, Int.cast_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    · simp only [Equiv.subRight_apply, Int.cast_sub, Int.cast_one]; ring
  rw [halfLineTelescopeFun_eq_tsum_nat_of_zero a hT F h0,
    halfLineTelescopeFun_eq_tsum_nat_of_zero a hT F h0_shift]
  have hsum : Summable fun k : ℕ ↦ F.toFun (z + (k : ℝ) • a) PUnit.unit (u + (k : ℝ) * T) := by
    have hbd := (summable_nat_exp_neg_mul_abs_add (c := 1) (T := T) zero_lt_one hT u).mul_left
      (ExpSchwartzTorusReal.seminorm ℂ d PUnit 1 0 F)
    refine Summable.of_norm_bounded hbd fun k ↦ ?_
    have hsem := ExpSchwartzTorusReal.norm_toFun_le_seminorm F 1 (z + (k : ℝ) • a) PUnit.unit
      (u + (k : ℝ) * T)
    simp only [Nat.cast_one, one_mul, neg_mul, one_mul] at hsem ⊢
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hsem
  rw [hsum.tsum_eq_zero_add]
  have hshift_eq : (∑' k : ℕ, F.toFun (z + ((k + 1 : ℕ) : ℝ) • a) PUnit.unit
      (u + ((k + 1 : ℕ) : ℝ) * T)) =
      ∑' k : ℕ, F.toFun ((z + a) + (k : ℝ) • a) PUnit.unit ((u + T) + (k : ℝ) * T) := by
    refine tsum_congr fun k ↦ ?_
    congr 1
    · ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    · push_cast; ring
  rw [hshift_eq]
  simp

/-! ### Compact-group Haar isotypic averaging `ExpSchwartzTorusReal d PUnit →L[ℂ] ExpSchwartzReal`
-/

/-- Lift of a point `t : Multiplicative (UnitAddTorus (Fin d))` to `Fin d → ℝ`. -/
def torusLift {d : ℕ} (t : Multiplicative (UnitAddTorus (Fin d))) : Fin d → ℝ :=
  fun i ↦ ((Multiplicative.toAdd t) i).out

@[simp] theorem mk_torusLift {d : ℕ} (t : Multiplicative (UnitAddTorus (Fin d))) :
    (Multiplicative.ofAdd (fun i ↦ (torusLift t i : UnitAddCircle)) :
      Multiplicative (UnitAddTorus (Fin d))) = t := by
  change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
  congr 1; ext i; exact QuotientAddGroup.out_eq' _

/-- Every iterated `u`-derivative of `F : ExpSchwartzTorusReal d PUnit` is continuous in
`(t, u) : Multiplicative (UnitAddTorus (Fin d)) × ℝ`. -/
theorem continuous_iteratedDeriv_torusLift {d : ℕ} (F : ExpSchwartzTorusReal d PUnit) (m : ℕ) :
    Continuous fun p : Multiplicative (UnitAddTorus (Fin d)) × ℝ ↦
      iteratedDeriv m (fun u : ℝ ↦ F.toFun (torusLift p.1) PUnit.unit u) p.2 := by
  let g : (Fin d → ℝ) → ℝ → ℂ := fun z u ↦
    iteratedDeriv m (fun t : ℝ ↦ F.toFun z PUnit.unit t) u
  have hg_eq : ∀ (z : Fin d → ℝ) (u : ℝ),
      g z u =
        iteratedFDeriv ℝ m (F.slice PUnit.unit) (z, u) (fun _ ↦ ((0 : Fin d → ℝ), (1 : ℝ))) := by
    intro z u
    let inc : ℝ →L[ℝ] ((Fin d → ℝ) × ℝ) :=
      (0 : ℝ →L[ℝ] (Fin d → ℝ)).prod (ContinuousLinearMap.id ℝ ℝ)
    let fz : ((Fin d → ℝ) × ℝ) → ℂ := fun y ↦ F.slice PUnit.unit (y + (z, 0))
    have hcomp : (fun t : ℝ ↦ F.toFun z PUnit.unit t) = fz ∘ inc := funext fun t ↦ by
      change F.toFun z PUnit.unit t = F.toFun (0 + z) PUnit.unit (t + 0)
      rw [zero_add, add_zero]
    have hmul := iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod
      (f := fun t : ℝ ↦ F.toFun z PUnit.unit t) (m := fun _ : Fin m ↦ (1 : ℝ)) (x := u)
    simp only [Finset.prod_const_one, one_smul] at hmul
    rw [show g z u = iteratedDeriv m (fun t : ℝ ↦ F.toFun z PUnit.unit t) u from rfl,
      ← hmul, hcomp]
    have hsm : ContDiff ℝ ∞ fz :=
      (F.smooth' PUnit.unit).comp (contDiff_id.add (contDiff_const (c := (z, (0 : ℝ)))))
    have h1 := inc.iteratedFDeriv_comp_right hsm u (i := m) (WithTop.coe_le_coe.2 le_top)
    rw [h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hadd : iteratedFDeriv ℝ m fz (inc u) =
        iteratedFDeriv ℝ m (F.slice PUnit.unit) (inc u + (z, (0 : ℝ))) :=
      iteratedFDeriv_comp_add_right (f := F.slice PUnit.unit) m (z, (0 : ℝ)) (inc u)
    rw [hadd]
    have hpt : inc u + (z, (0 : ℝ)) = (z, u) := Prod.ext (zero_add z) (add_zero u)
    rw [hpt]
    rfl
  have hg_cont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ g p.1 p.2) := by
    have hfun : (fun p : (Fin d → ℝ) × ℝ ↦ g p.1 p.2) =
        fun p ↦ ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ (Fin d → ℝ) × ℝ) ℂ
          (fun _ ↦ (0, 1)) (iteratedFDeriv ℝ m (F.slice PUnit.unit) p) :=
      funext fun p ↦ hg_eq p.1 p.2
    rw [hfun]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ (Fin d → ℝ) × ℝ) ℂ
      (fun _ ↦ (0, 1))).continuous.comp
      ((F.smooth' PUnit.unit).continuous_iteratedFDeriv (mod_cast le_top))
  have hquot : IsOpenQuotientMap fun p : (Fin d → ℝ) × ℝ ↦
      ((Multiplicative.ofAdd (fun i ↦ (p.1 i : UnitAddCircle)) :
          Multiplicative (UnitAddTorus (Fin d))), p.2) :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.prodMap IsOpenQuotientMap.id
  refine hquot.isQuotientMap.continuous_iff.mpr ?_
  refine hg_cont.congr fun ⟨z, u⟩ ↦ ?_
  have heq : ((fun i ↦ (z i : UnitAddCircle)) : UnitAddTorus (Fin d)) =
      fun i ↦ ((torusLift (Multiplicative.ofAdd (fun j ↦ (z j : UnitAddCircle))) i : ℝ) :
        UnitAddCircle) := by
    ext i; simp [torusLift]
  obtain ⟨k, hk⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp heq
  have hfun : (fun t : ℝ ↦ F.toFun (torusLift (Multiplicative.ofAdd fun i ↦ (z i : UnitAddCircle)))
      PUnit.unit t) = fun t ↦ F.toFun z PUnit.unit t := funext fun t ↦ by
    have hk' : torusLift (Multiplicative.ofAdd fun i ↦ (z i : UnitAddCircle)) =
        fun i ↦ z i + (k i : ℝ) := hk
    rw [hk', F.periodic']
  dsimp only [Function.comp_apply, g]
  rw [hfun]

/-- Uniform bound on `iteratedDeriv m (u ↦ F(z, u))` by `exp (-α |u|) * seminorm α m F`. -/
theorem norm_iteratedDeriv_slice_le {d : ℕ} (F : ExpSchwartzTorusReal d PUnit) (α m : ℕ)
    (z : Fin d → ℝ) (u : ℝ) :
    Real.exp ((α : ℝ) * |u|) * ‖iteratedDeriv m (fun t : ℝ ↦ F.toFun z PUnit.unit t) u‖ ≤
      ExpSchwartzTorusReal.seminorm ℂ d PUnit α m F := by
  let inc : ℝ →L[ℝ] ((Fin d → ℝ) × ℝ) :=
    (0 : ℝ →L[ℝ] (Fin d → ℝ)).prod (ContinuousLinearMap.id ℝ ℝ)
  have hinc_le : ‖inc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
    have : ‖inc t‖ = max (0 : ℝ) ‖t‖ := by simp [inc, Prod.norm_def]
    rw [this, max_eq_right (norm_nonneg t), one_mul]
  let fz : ((Fin d → ℝ) × ℝ) → ℂ := fun y ↦ F.slice PUnit.unit (y + (z, 0))
  have hcomp : (fun t : ℝ ↦ F.toFun z PUnit.unit t) = fz ∘ inc := funext fun t ↦ by
    change F.toFun z PUnit.unit t = F.toFun (0 + z) PUnit.unit (t + 0)
    rw [zero_add, add_zero]
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hcomp]
  have hsm : ContDiff ℝ ∞ fz :=
    (F.smooth' PUnit.unit).comp (contDiff_id.add (contDiff_const (c := (z, (0 : ℝ)))))
  have hD := inc.norm_iteratedFDeriv_comp_right_le hsm u (i := m) (WithTop.coe_le_coe.2 le_top)
  have hadd : iteratedFDeriv ℝ m fz (inc u) =
      iteratedFDeriv ℝ m (F.slice PUnit.unit) (inc u + (z, (0 : ℝ))) :=
    iteratedFDeriv_comp_add_right (f := F.slice PUnit.unit) m (z, (0 : ℝ)) (inc u)
  rw [hadd] at hD
  have hpt : inc u + (z, (0 : ℝ)) = (z, u) := Prod.ext (zero_add z) (add_zero u)
  rw [hpt] at hD
  have hnorm : ‖iteratedFDeriv ℝ m (fz ∘ inc) u‖ ≤
      ‖iteratedFDeriv ℝ m (F.slice PUnit.unit) (z, u)‖ :=
    hD.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hinc_le)
      (norm_nonneg _)).trans_eq (mul_one _))
  exact (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le).trans
    (ExpSchwartzTorusReal.le_seminorm ℂ α m F PUnit.unit (z, u))

section HaarAvgHelpers

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {d : ℕ}

/-- Scalar Haar-averaged function `u ↦ ∫_K χ(g)⁻¹ F(π(g), u) dμ_K(g)`. -/
def haarAvgFun (π : K →ₜ* Multiplicative (UnitAddTorus (Fin d))) (χ : K →ₜ* Circle)
    (F : ExpSchwartzTorusReal d PUnit) (u : ℝ) : ℂ :=
  ∫ g : K, (((χ g)⁻¹ : Circle) : ℂ) * F.toFun (torusLift (π g)) PUnit.unit u
    ∂(TauCeti.haarProb K)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private theorem continuous_haarAvg_integrand
    (π : K →ₜ* Multiplicative (UnitAddTorus (Fin d))) (χ : K →ₜ* Circle)
    (F : ExpSchwartzTorusReal d PUnit) (m : ℕ) :
    Continuous fun p : ℝ × K ↦
      (((χ p.2)⁻¹ : Circle) : ℂ) *
        iteratedDeriv m (fun t : ℝ ↦ F.toFun (torusLift (π p.2)) PUnit.unit t) p.1 :=
  (continuous_subtype_val.comp (χ.continuous.inv.comp continuous_snd)).mul
    ((continuous_iteratedDeriv_torusLift F m).comp
      ((π.continuous.comp continuous_snd).prodMk continuous_fst))

private theorem hasDerivAt_haarAvg_deriv_integral
    (π : K →ₜ* Multiplicative (UnitAddTorus (Fin d))) (χ : K →ₜ* Circle)
    (F : ExpSchwartzTorusReal d PUnit) (m : ℕ) (u₀ : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ ∫ g : K, (((χ g)⁻¹ : Circle) : ℂ) *
        iteratedDeriv m (fun t : ℝ ↦ F.toFun (torusLift (π g)) PUnit.unit t) u
        ∂(TauCeti.haarProb K))
      (∫ g : K, (((χ g)⁻¹ : Circle) : ℂ) *
        iteratedDeriv (m + 1) (fun t : ℝ ↦ F.toFun (torusLift (π g)) PUnit.unit t) u₀
        ∂(TauCeti.haarProb K))
      u₀ := by
  have hcm := continuous_haarAvg_integrand π χ F m
  have hcm1 := continuous_haarAvg_integrand π χ F (m + 1)
  let G : ℝ → K → ℂ := fun u g ↦ (((χ g)⁻¹ : Circle) : ℂ) *
    iteratedDeriv m (fun t : ℝ ↦ F.toFun (torusLift (π g)) PUnit.unit t) u
  let G' : ℝ → K → ℂ := fun u g ↦ (((χ g)⁻¹ : Circle) : ℂ) *
    iteratedDeriv (m + 1) (fun t : ℝ ↦ F.toFun (torusLift (π g)) PUnit.unit t) u
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
    (s := Set.univ) (bound := fun _ : K ↦ ExpSchwartzTorusReal.seminorm ℂ d PUnit 0 (m + 1) F)
    Filter.univ_mem
    (Eventually.of_forall fun u ↦
      (hcm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hcm.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hcm1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun g u _ ↦ by
      dsimp only [G']
      rw [norm_mul, Circle.norm_coe, one_mul]
      simpa using norm_iteratedDeriv_slice_le F 0 (m + 1) (torusLift (π g)) u)
    (integrable_const _)
    (Eventually.of_forall fun g u _ ↦ by
      have hsm : ContDiff ℝ ∞ (fun t : ℝ ↦ F.toFun (torusLift (π g)) PUnit.unit t) :=
        (F.smooth' PUnit.unit).comp (contDiff_const.prodMk contDiff_id)
      have hdiff :=
        (hsm.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top m))) u
      dsimp only [G, G']
      rw [iteratedDeriv_succ]
      exact hdiff.hasDerivAt.const_mul _)).2

/-- `haarAvgFun` is $C^\infty$ and its $m$-th derivative commutes with Haar integration. -/
theorem haarAvgFun_iteratedDeriv
    (π : K →ₜ* Multiplicative (UnitAddTorus (Fin d))) (χ : K →ₜ* Circle)
    (F : ExpSchwartzTorusReal d PUnit) (m : ℕ) (u : ℝ) :
    iteratedDeriv m (haarAvgFun π χ F) u =
      ∫ g : K, (((χ g)⁻¹ : Circle) : ℂ) *
        iteratedDeriv m (fun t : ℝ ↦ F.toFun (torusLift (π g)) PUnit.unit t) u
        ∂(TauCeti.haarProb K) := by
  induction m generalizing u with
  | zero => simp [haarAvgFun]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv m (haarAvgFun π χ F) = fun t ↦
        ∫ g : K, (((χ g)⁻¹ : Circle) : ℂ) *
          iteratedDeriv m (fun s : ℝ ↦ F.toFun (torusLift (π g)) PUnit.unit s) t
          ∂(TauCeti.haarProb K) := funext ih
    rw [hfn]
    exact (hasDerivAt_haarAvg_deriv_integral π χ F m u).deriv

/-- `haarAvgFun` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_haarAvgFun
    (π : K →ₜ* Multiplicative (UnitAddTorus (Fin d))) (χ : K →ₜ* Circle)
    (F : ExpSchwartzTorusReal d PUnit) :
    ContDiff ℝ ∞ (haarAvgFun π χ F) := by
  refine contDiff_infty.mpr fun n ↦ contDiff_of_differentiable_iteratedDeriv fun m _ ↦ fun u ↦ ?_
  have hfn : iteratedDeriv m (haarAvgFun π χ F) = fun t ↦
      ∫ g : K, (((χ g)⁻¹ : Circle) : ℂ) *
        iteratedDeriv m (fun s : ℝ ↦ F.toFun (torusLift (π g)) PUnit.unit s) t
        ∂(TauCeti.haarProb K) := funext (haarAvgFun_iteratedDeriv π χ F m)
  rw [hfn]
  exact (hasDerivAt_haarAvg_deriv_integral π χ F m u).differentiableAt

/-- Exponential decay bound for `haarAvgFun`. -/
theorem haarAvgFun_decay_bound
    (π : K →ₜ* Multiplicative (UnitAddTorus (Fin d))) (χ : K →ₜ* Circle)
    (F : ExpSchwartzTorusReal d PUnit) (α m : ℕ) (u : ℝ) :
    Real.exp ((α : ℝ) * |u|) * ‖iteratedFDeriv ℝ m (haarAvgFun π χ F) u‖ ≤
      ExpSchwartzTorusReal.seminorm ℂ d PUnit α m F := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, haarAvgFun_iteratedDeriv π χ F m u]
  have hnorm : ‖∫ g : K, (((χ g)⁻¹ : Circle) : ℂ) *
      iteratedDeriv m (fun t : ℝ ↦ F.toFun (torusLift (π g)) PUnit.unit t) u
      ∂(TauCeti.haarProb K)‖ ≤
      Real.exp (-(α : ℝ) * |u|) * ExpSchwartzTorusReal.seminorm ℂ d PUnit α m F := by
    refine (norm_integral_le_of_norm_le_const (C := Real.exp (-(α : ℝ) * |u|) *
        ExpSchwartzTorusReal.seminorm ℂ d PUnit α m F)
      (Eventually.of_forall fun g ↦ ?_)).trans ?_
    · rw [norm_mul, Circle.norm_coe, one_mul, neg_mul, Real.exp_neg, ← div_eq_inv_mul,
        le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact norm_iteratedDeriv_slice_le F α m (torusLift (π g)) u
    · rw [probReal_univ, mul_one]
  calc Real.exp ((α : ℝ) * |u|) * ‖_‖
      ≤ Real.exp ((α : ℝ) * |u|) *
          (Real.exp (-(α : ℝ) * |u|) * ExpSchwartzTorusReal.seminorm ℂ d PUnit α m F) :=
        mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    _ = (Real.exp ((α : ℝ) * |u|) * Real.exp (-(α : ℝ) * |u|)) *
          ExpSchwartzTorusReal.seminorm ℂ d PUnit α m F := by ring
    _ = ExpSchwartzTorusReal.seminorm ℂ d PUnit α m F := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

/-- Compact-group Haar averaging of `F : ExpSchwartzTorusReal d PUnit` along a continuous
homomorphism `π : K →ₜ* Multiplicative (UnitAddTorus (Fin d))` and character `χ : K →ₜ* Circle`,
producing an element of `ExpSchwartzReal` continuously and linearly. -/
def haarAvgCLM (π : K →ₜ* Multiplicative (UnitAddTorus (Fin d))) (χ : K →ₜ* Circle) :
    ExpSchwartzTorusReal d PUnit →L[ℂ] ExpSchwartzReal := by
  let mapFun : ExpSchwartzTorusReal d PUnit → ExpSchwartzReal := fun F ↦
    ExpSchwartzReal.mk1D (haarAvgFun π χ F) (contDiff_haarAvgFun π χ F) fun α m ↦
      ⟨ExpSchwartzTorusReal.seminorm ℂ d PUnit α m F, haarAvgFun_decay_bound π χ F α m⟩
  let lm : ExpSchwartzTorusReal d PUnit →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := mapFun
      map_add' := fun F₁ F₂ ↦ ExpSchwartzReal.ext fun u ↦ by
        have hint : ∀ F : ExpSchwartzTorusReal d PUnit,
            Integrable (fun g : K ↦ (((χ g)⁻¹ : Circle) : ℂ) *
              F.toFun (torusLift (π g)) PUnit.unit u) (TauCeti.haarProb K) := fun F ↦
          ((continuous_subtype_val.comp χ.continuous.inv).mul
            ((continuous_iteratedDeriv_torusLift F 0).comp
              (π.continuous.prodMk continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        change (∫ g : K, (((χ g)⁻¹ : Circle) : ℂ) *
          (F₁.toFun (torusLift (π g)) PUnit.unit u + F₂.toFun (torusLift (π g)) PUnit.unit u)
          ∂(TauCeti.haarProb K)) = _ + _
        simp_rw [mul_add]
        exact integral_add (hint F₁) (hint F₂)
      map_smul' := fun c F ↦ ExpSchwartzReal.ext fun u ↦ by
        change (∫ g : K, (((χ g)⁻¹ : Circle) : ℂ) *
          (c * F.toFun (torusLift (π g)) PUnit.unit u) ∂(TauCeti.haarProb K)) = c * _
        simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]
        exact integral_const_mul c _ }
  refine ContinuousLinearMap.mk lm ?_
  refine WithSeminorms.continuous_of_isBounded (ExpSchwartzTorusReal.withSeminorms ℂ)
    (ExpSchwartzTorusReal.withSeminorms ℂ) lm fun ⟨α, m⟩ ↦ ?_
  refine ⟨{(α, m)}, 1, ?_⟩
  rw [Finset.sup_singleton, one_smul]
  refine Seminorm.le_def.2 fun F ↦ ?_
  refine ExpSchwartzTorusReal.seminorm_le_bound ℂ α m (mapFun F) (apply_nonneg _ _) fun _ p ↦ ?_
  let sndCLM : ((Fin 0 → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) ℝ
  have hsnd_le : ‖sndCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [sndCLM] using norm_snd_le x
  have hD := sndCLM.norm_iteratedFDeriv_comp_right_le (contDiff_haarAvgFun π χ F) p (i := m)
    (WithTop.coe_le_coe.2 le_top)
  have hnorm : ‖iteratedFDeriv ℝ m ((mapFun F).slice PUnit.unit) p‖ ≤
      ‖iteratedFDeriv ℝ m (haarAvgFun π χ F) p.2‖ :=
    hD.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hsnd_le)
      (norm_nonneg _)).trans_eq (mul_one _))
  exact (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le).trans
    (haarAvgFun_decay_bound π χ F α m p.2)

@[simp] theorem haarAvgCLM_eval (π : K →ₜ* Multiplicative (UnitAddTorus (Fin d)))
    (χ : K →ₜ* Circle) (F : ExpSchwartzTorusReal d PUnit) (u : ℝ) :
    (haarAvgCLM π χ F).eval u =
      ∫ g : K, (((χ g)⁻¹ : Circle) : ℂ) * F.toFun (torusLift (π g)) PUnit.unit u
        ∂(TauCeti.haarProb K) := rfl

end HaarAvgHelpers

end PeriodicSchauder
