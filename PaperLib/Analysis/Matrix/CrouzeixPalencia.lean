module

public import PaperLib.Analysis.Matrix.SpectralSet
public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import PaperLib.Analysis.Complex.Mergelyan
import PaperLib.Analysis.CrouzeixPalencia.SpectralSet

/-!
# Crouzeix–Palencia Numerical Range Functional Calculus for Matrices

Let `A : Matrix n n ℂ` be a complex square matrix equipped with the Euclidean `ℓ²` operator norm
(`Matrix.Norms.L2Operator`). Combining the unconditional Crouzeix–Palencia theorem for bounded
Hilbert-space operators (`ContinuousLinearMap.norm_aeval_le_crouzeixPalencia`) with Mergelyan's
polynomial approximation theorem (`Complex.mergelyan_polynomial_approx`) on the compact convex
numerical range `W(A) = A.numericalRange` yields a canonical `(1 + √2)`-spectral-set functional
calculus `A.numRangeCalc f` for every function `f : ℂ → ℂ` that is continuous on `W(A)` and
holomorphic on `interior W(A)`.

## Main declarations

* `Matrix.filledHull_numericalRange`: `TauCeti.filledHull A.numericalRange = A.numericalRange`.
* `Matrix.crouzeix_palencia_norm_aeval_le`: for every `A : Matrix n n ℂ` and `p : ℂ[X]`,
  `‖Polynomial.aeval A p‖ ≤ crouzeixPalenciaConst * sSup ((‖p.eval ·‖) '' A.numericalRange)`.
* `Matrix.IsNumRangeCalc`: predicate characterizing `F = f(A)` via the `(1 + √2)`-spectral-set
  bound and uniform polynomial approximation on `A.numericalRange`.
* `Matrix.numRangeCalc`: canonical numerical-range functional calculus `A.numRangeCalc f`.
* `Matrix.crouzeix_palencia_isSpectralSetBound_numRangeCalc` and
  `Matrix.crouzeix_palencia_norm_numRangeCalc_le`: `(1 + √2)`-spectral-set and norm bounds for
  `A.numRangeCalc f`.
* `Matrix.numRangeCalc_eq_holoCalc`, `Matrix.crouzeix_palencia_norm_holoCalc_le`, and
  `Matrix.crouzeix_palencia_norm_analyticCalc_le`: agreement and bounds for Riesz–Dunford
  holomorphic and analytic functional calculi on open neighborhoods of `A.numericalRange`.
* `Matrix.crouzeix_palencia_norm_inv_le` and `Matrix.crouzeix_palencia_norm_shift_inv_le`:
  resolvent and shift-invert matrix inverse bounds on `A.numericalRange`.
-/

public section

noncomputable section

namespace Matrix

open Filter PaperLib.Matrix Set Topology
open scoped Matrix.Norms.L2Operator Pointwise Polynomial

section FilledHull

private theorem filledHull_eq_self_of_convex {K : Set ℂ} (hconv : Convex ℝ K) :
    TauCeti.filledHull K = K := by
  refine Subset.antisymm (fun z hz ↦ ?_) TauCeti.subset_filledHull
  rw [TauCeti.mem_filledHull_iff] at hz
  by_contra hzK
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hcomp : connectedComponentIn (∅ : Set ℂ)ᶜ z = univ := by
      rw [compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    rw [hcomp] at hz
    obtain ⟨R, hR⟩ := hz.subset_closedBall (0 : ℂ)
    have hmem : ((|R| + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR (mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hmem
    linarith [le_abs_self R]
  · have hzx₀ : z - x₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hzK (h ▸ hx₀)
    let ray : Set ℂ := (fun t : ℝ ↦ z + t • (z - x₀)) '' Ici (0 : ℝ)
    have hz_ray : z ∈ ray := ⟨0, mem_Ici.mpr le_rfl, by simp⟩
    have hray_pre : IsPreconnected ray :=
      isPreconnected_Ici.image _
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hray_compl : ray ⊆ Kᶜ := by
      rintro _ ⟨t, ht : 0 ≤ t, rfl⟩ hwK
      have hpos : 0 < 1 + t := by linarith
      have ha : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr hpos.le
      have hb : 0 ≤ t * (1 + t)⁻¹ := mul_nonneg ht ha
      have hab : (1 + t)⁻¹ + t * (1 + t)⁻¹ = 1 := by field_simp [hpos.ne']
      have hz_comb : (1 + t)⁻¹ • (z + t • (z - x₀)) + (t * (1 + t)⁻¹) • x₀ = z := by
        have hposC : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        simp only [Complex.real_smul]
        push_cast
        field_simp [hposC]
        ring
      exact hzK (hz_comb ▸ hconv hwK hx₀ ha hb hab)
    have hsub_comp : ray ⊆ connectedComponentIn Kᶜ z :=
      hray_pre.subset_connectedComponentIn hz_ray hray_compl
    obtain ⟨R, hR⟩ := (hz.subset hsub_comp).subset_closedBall (0 : ℂ)
    have hnorm_pos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr hzx₀
    let T : ℝ := (|R| + ‖z‖ + 1) / ‖z - x₀‖
    have hT_nonneg : 0 ≤ T := by positivity
    have hmem_ball : z + T • (z - x₀) ∈ Metric.closedBall (0 : ℂ) R :=
      hR ⟨T, hT_nonneg, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem_ball
    have htri : T * ‖z - x₀‖ - ‖z‖ ≤ ‖z + T • (z - x₀)‖ := by
      have h1 := norm_sub_norm_le (T • (z - x₀)) (-z)
      rw [sub_neg_eq_add, add_comm _ z, norm_neg, norm_smul,
        Real.norm_of_nonneg hT_nonneg] at h1
      exact h1
    have hT_mul : T * ‖z - x₀‖ = |R| + ‖z‖ + 1 := div_mul_cancel₀ _ hnorm_pos.ne'
    linarith [le_abs_self R]

/-- The polynomially convex filled hull of the numerical range of any complex square matrix `A` is
`A.numericalRange` itself, since `A.numericalRange` is compact and convex. -/
theorem filledHull_numericalRange {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    TauCeti.filledHull A.numericalRange = A.numericalRange :=
  filledHull_eq_self_of_convex A.convex_numericalRange

end FilledHull

section PolynomialCrouzeixPalencia

private theorem toEuclideanCLM_numericalRange {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    (toEuclideanCLM (n := n) (𝕜 := ℂ) A).numericalRange = A.numericalRange := by
  ext z
  simp only [ContinuousLinearMap.mem_numericalRange_iff, Matrix.mem_numericalRange_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  have hx : toEuclideanCLM (n := n) (𝕜 := ℂ) A x = A.toEuclideanLin x :=
    congr_fun (congr_arg DFunLike.coe (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A)) x
  rw [hx]

/-- **Crouzeix–Palencia Polynomial Bound for Matrices**: for every complex matrix `A : Matrix n n ℂ`
and polynomial `p : ℂ[X]`, the Euclidean `ℓ²` operator norm of `p(A)` satisfies
`‖p(A)‖ ≤ (1 + √2) sup_{z ∈ W(A)} ‖p(z)‖`. -/
theorem crouzeix_palencia_norm_aeval_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (p : ℂ[X]) :
    ‖Polynomial.aeval A p‖ ≤
      crouzeixPalenciaConst * sSup ((fun z ↦ ‖p.eval z‖) '' A.numericalRange) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have hzero : Polynomial.aeval A p = 0 := Matrix.ext fun i _ ↦ isEmptyElim i
    have hemp : A.numericalRange = ∅ := A.numericalRange_eq_empty_of_isEmpty
    rw [hzero, hemp]
    simp
  · let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := toEuclideanCLM (n := n) (𝕜 := ℂ) A
    have : Nontrivial (EuclideanSpace ℂ n) := by
      let i₀ : n := Classical.arbitrary n
      refine ⟨⟨0, EuclideanSpace.single i₀ 1, fun h ↦ ?_⟩⟩
      have h01 : (0 : ℂ) = 1 := by
        simpa using congr_arg (fun x : EuclideanSpace ℂ n ↦ x.ofLp i₀) h
      exact zero_ne_one h01
    have haeval : toEuclideanCLM (n := n) (𝕜 := ℂ) (Polynomial.aeval A p) =
        Polynomial.aeval T p := by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | monomial k c =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, map_mul,
          map_smul, map_one, map_pow, T]
    have hnorm : ‖Polynomial.aeval A p‖ = ‖Polynomial.aeval T p‖ := by
      rw [← l2_opNorm_toEuclideanCLM (Polynomial.aeval A p), haeval]
    rw [hnorm, crouzeixPalenciaConst_def]
    simpa [T, Complex.uniformNormOn_def, toEuclideanCLM_numericalRange] using
      T.norm_aeval_le_crouzeixPalencia p

/-- `Polynomial.supDistOn` reformulation of `Matrix.crouzeix_palencia_norm_aeval_le`. -/
theorem crouzeix_palencia_norm_aeval_le_supDistOn {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (p : ℂ[X]) :
    ‖Polynomial.aeval A p‖ ≤
      crouzeixPalenciaConst * Polynomial.supDistOn A.numericalRange (fun z ↦ p.eval z) 0 := by
  simpa [Polynomial.supDistOn_def] using crouzeix_palencia_norm_aeval_le A p

end PolynomialCrouzeixPalencia

section NumRangeCalc

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Predicate asserting that `F : Matrix n n ℂ` is the value of the numerical-range functional
calculus of `f : ℂ → ℂ` at `A`, characterized by the `(1 + √2)`-spectral-set bound together with
approximation by a sequence of polynomials converging uniformly to `f` on `A.numericalRange`. -/
def IsNumRangeCalc (A : Matrix n n ℂ) (f : ℂ → ℂ) (F : Matrix n n ℂ) : Prop :=
  A.IsSpectralSetBound f F crouzeixPalenciaConst ∧
    ∃ P : ℕ → ℂ[X],
      TendstoUniformlyOn (fun m z ↦ (P m).eval z) f atTop A.numericalRange ∧
      Tendsto (fun m ↦ Polynomial.aeval A (P m)) atTop (𝓝 F)

theorem isNumRangeCalc_def (A : Matrix n n ℂ) (f : ℂ → ℂ) (F : Matrix n n ℂ) :
    A.IsNumRangeCalc f F ↔
      A.IsSpectralSetBound f F crouzeixPalenciaConst ∧
        ∃ P : ℕ → ℂ[X],
          TendstoUniformlyOn (fun m z ↦ (P m).eval z) f atTop A.numericalRange ∧
          Tendsto (fun m ↦ Polynomial.aeval A (P m)) atTop (𝓝 F) := by
  rw [IsNumRangeCalc]

private theorem tendsto_aeval_of_isSpectralSetBound {A : Matrix n n ℂ} {f : ℂ → ℂ}
    {F : Matrix n n ℂ} (hspec : A.IsSpectralSetBound f F crouzeixPalenciaConst) {P : ℕ → ℂ[X]}
    (hP_unif : TendstoUniformlyOn (fun m z ↦ (P m).eval z) f atTop A.numericalRange) :
    Tendsto (fun m ↦ Polynomial.aeval A (P m)) atTop (𝓝 F) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun m ↦ crouzeixPalenciaConst *
      Polynomial.supDistOn A.numericalRange f (fun z ↦ (P m).eval z))
    (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
  · rw [norm_sub_rev]
    exact hspec.norm_sub_aeval_le (P m)
  · have hsup_lim : Tendsto
        (fun m ↦ Polynomial.supDistOn A.numericalRange f (fun z ↦ (P m).eval z))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [Metric.tendstoUniformlyOn_iff] at hP_unif
      filter_upwards [hP_unif (ε / 2) (half_pos hε)] with m hm
      rw [Real.dist_0_eq_abs, abs_of_nonneg (Polynomial.supDistOn_nonneg _ _ _)]
      have hle : Polynomial.supDistOn A.numericalRange f (fun z ↦ (P m).eval z) ≤ ε / 2 := by
        rw [Polynomial.supDistOn_def]
        rcases A.numericalRange.eq_empty_or_nonempty with hW | hW
        · simp [hW, (half_pos hε).le]
        · refine csSup_le (hW.image _) ?_
          rintro _ ⟨z, hz, rfl⟩
          have hmz := hm z hz
          rw [dist_eq_norm] at hmz
          exact hmz.le
      linarith
    simpa using hsup_lim.const_mul crouzeixPalenciaConst

/-- Uniqueness of the numerical-range functional calculus evaluation `F`. -/
theorem IsNumRangeCalc.unique {A : Matrix n n ℂ} {f : ℂ → ℂ} {F₁ F₂ : Matrix n n ℂ}
    (h₁ : A.IsNumRangeCalc f F₁) (h₂ : A.IsNumRangeCalc f F₂) : F₁ = F₂ := by
  obtain ⟨_, P, hP_unif, hP_lim⟩ := h₁
  exact tendsto_nhds_unique hP_lim (tendsto_aeval_of_isSpectralSetBound h₂.1 hP_unif)

/-- The **numerical-range functional calculus** `A.numRangeCalc f` of a complex matrix `A` for a
scalar function `f : ℂ → ℂ`, returning the unique `F` satisfying `A.IsNumRangeCalc f F` when one
exists (in particular whenever `f` is continuous on `W(A)` and holomorphic on `interior W(A)`),
and `0` otherwise. -/
def numRangeCalc (f : ℂ → ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  @dite _ (∃ F, A.IsNumRangeCalc f F) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem numRangeCalc_def (f : ℂ → ℂ) (A : Matrix n n ℂ) :
    A.numRangeCalc f =
      @dite _ (∃ F, A.IsNumRangeCalc f F) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rw [numRangeCalc]

theorem IsNumRangeCalc.numRangeCalc_eq {A : Matrix n n ℂ} {f : ℂ → ℂ} {F : Matrix n n ℂ}
    (h : A.IsNumRangeCalc f F) : A.numRangeCalc f = F := by
  classical
  have hex : ∃ G, A.IsNumRangeCalc f G := ⟨F, h⟩
  have hdite : @dite _ (∃ G, A.IsNumRangeCalc f G) (Classical.dec _)
      (fun h' ↦ h'.choose) (fun _ ↦ 0) = hex.choose := by
    simp [hex]
  rw [numRangeCalc_def]
  exact hdite.trans (hex.choose_spec.unique h)

/-- **Crouzeix–Palencia Numerical-Range Functional Calculus Existence**: for every complex matrix
`A : Matrix n n ℂ` and every function `f : ℂ → ℂ` that is continuous on `A.numericalRange` and
holomorphic on `interior A.numericalRange`, `A.numRangeCalc f` satisfies `A.IsNumRangeCalc f`. -/
theorem crouzeix_palencia_isNumRangeCalc (A : Matrix n n ℂ) {f : ℂ → ℂ}
    (hfc : ContinuousOn f A.numericalRange)
    (hfd : DifferentiableOn ℂ f (interior A.numericalRange)) :
    A.IsNumRangeCalc f (A.numRangeCalc f) := by
  classical
  have hex_P : ∀ m : ℕ, ∃ P : ℂ[X], ∀ z ∈ A.numericalRange,
      ‖f z - P.eval z‖ < 1 / ((m : ℝ) + 1) := fun m ↦
    Complex.mergelyan_polynomial_approx A.isCompact_numericalRange A.filledHull_numericalRange
      hfc hfd (by positivity)
  choose P hP using hex_P
  have hP_unif : TendstoUniformlyOn (fun m z ↦ (P m).eval z) f atTop A.numericalRange := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop N] with m hm z hz
    rw [dist_eq_norm]
    have hm1 : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      nlinarith
    exact (hP m z hz).trans hm1
  have hcauchy : CauchySeq (fun m ↦ Polynomial.aeval A (P m)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcp_pos : 0 < crouzeixPalenciaConst := crouzeixPalenciaConst_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * crouzeixPalenciaConst / ε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have hbd := crouzeix_palencia_norm_aeval_le A (P m - P k)
    have hsup : sSup ((fun z ↦ ‖(P m - P k).eval z‖) '' A.numericalRange) ≤
        1 / ((m : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
      rcases A.numericalRange.eq_empty_or_nonempty with hW | hW
      · rw [hW, image_empty, Real.sSup_empty]
        positivity
      · refine csSup_le (hW.image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        dsimp only
        rw [Polynomial.eval_sub]
        calc
          ‖(P m).eval z - (P k).eval z‖
              = ‖(f z - (P k).eval z) - (f z - (P m).eval z)‖ := by ring_nf
          _ ≤ ‖f z - (P m).eval z‖ + ‖f z - (P k).eval z‖ := by
                have := norm_sub_le (f z - (P k).eval z) (f z - (P m).eval z); linarith
          _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((k : ℝ) + 1) :=
                add_le_add (hP m z hz).le (hP k z hz).le
    have hNm : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hNk : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hsum_le : 1 / ((m : ℝ) + 1) + 1 / ((k : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) := by
      have h2 : 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) := by ring
      linarith
    have hlt : crouzeixPalenciaConst * (2 / ((N : ℝ) + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have hN' : 2 * crouzeixPalenciaConst < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    calc
      ‖Polynomial.aeval A (P m - P k)‖
          ≤ crouzeixPalenciaConst *
              sSup ((fun z ↦ ‖(P m - P k).eval z‖) '' A.numericalRange) := hbd
      _ ≤ crouzeixPalenciaConst * (1 / ((m : ℝ) + 1) + 1 / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsup hcp_pos.le
      _ ≤ crouzeixPalenciaConst * (2 / ((N : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsum_le hcp_pos.le
      _ < ε := hlt
  obtain ⟨F, hF_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hF_spec : A.IsSpectralSetBound f F crouzeixPalenciaConst := by
    rw [isSpectralSetBound_iff]
    intro q
    have hnorm_lim : Tendsto (fun m ↦ ‖Polynomial.aeval A (P m) - Polynomial.aeval A q‖)
        atTop (𝓝 ‖F - Polynomial.aeval A q‖) :=
      (hF_lim.sub_const _).norm
    have hrhs_lim : Tendsto
        (fun m : ℕ ↦ crouzeixPalenciaConst *
          (Polynomial.supDistOn A.numericalRange f (fun z ↦ q.eval z) + 1 / ((m : ℝ) + 1)))
        atTop
        (𝓝 (crouzeixPalenciaConst *
          Polynomial.supDistOn A.numericalRange f (fun z ↦ q.eval z))) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ((tendsto_const_nhds.add h1).const_mul crouzeixPalenciaConst)
    refine le_of_tendsto_of_tendsto hnorm_lim hrhs_lim (Eventually.of_forall fun m ↦ ?_)
    dsimp only
    rw [← map_sub]
    refine (crouzeix_palencia_norm_aeval_le A (P m - q)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ crouzeixPalenciaConst_pos.le
    rcases A.numericalRange.eq_empty_or_nonempty with hW | hW
    · rw [hW, image_empty, Real.sSup_empty, Polynomial.supDistOn_empty]
      positivity
    · refine csSup_le (hW.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      dsimp only
      rw [Polynomial.eval_sub]
      have hfq : ‖f z - q.eval z‖ ≤
          Polynomial.supDistOn A.numericalRange f (fun w ↦ q.eval w) :=
        Polynomial.norm_sub_le_supDistOn_of_isCompact A.isCompact_numericalRange hfc
          q.continuous.continuousOn hz
      have htri : ‖(P m).eval z - q.eval z‖ ≤
          ‖f z - q.eval z‖ + ‖f z - (P m).eval z‖ := by
        calc
          ‖(P m).eval z - q.eval z‖
              = ‖(f z - q.eval z) - (f z - (P m).eval z)‖ := by ring_nf
          _ ≤ ‖f z - q.eval z‖ + ‖f z - (P m).eval z‖ := norm_sub_le _ _
      linarith [hP m z hz]
  have hF_calc : A.IsNumRangeCalc f F := ⟨hF_spec, P, hP_unif, hF_lim⟩
  rwa [hF_calc.numRangeCalc_eq]

/-- **Crouzeix–Palencia `(1 + √2)`-Spectral-Set Theorem**: for every complex matrix `A` and every
`f : ℂ → ℂ` continuous on `W(A)` and holomorphic on `interior W(A)`, `A.numRangeCalc f` satisfies
`A.IsSpectralSetBound f (A.numRangeCalc f) (1 + √2)`. -/
theorem crouzeix_palencia_isSpectralSetBound_numRangeCalc (A : Matrix n n ℂ) {f : ℂ → ℂ}
    (hfc : ContinuousOn f A.numericalRange)
    (hfd : DifferentiableOn ℂ f (interior A.numericalRange)) :
    A.IsSpectralSetBound f (A.numRangeCalc f) crouzeixPalenciaConst :=
  (A.crouzeix_palencia_isNumRangeCalc hfc hfd).1

/-- **Crouzeix–Palencia Functional Calculus Norm Bound**: for every complex matrix `A` and every
`f : ℂ → ℂ` continuous on `W(A)` and holomorphic on `interior W(A)`,
`‖A.numRangeCalc f‖ ≤ (1 + √2) sup_{z ∈ W(A)} ‖f(z)‖`. -/
theorem crouzeix_palencia_norm_numRangeCalc_le (A : Matrix n n ℂ) {f : ℂ → ℂ}
    (hfc : ContinuousOn f A.numericalRange)
    (hfd : DifferentiableOn ℂ f (interior A.numericalRange)) :
    ‖A.numRangeCalc f‖ ≤
      crouzeixPalenciaConst * sSup ((fun z ↦ ‖f z‖) '' A.numericalRange) := by
  simpa [Polynomial.supDistOn_def] using
    (A.crouzeix_palencia_isSpectralSetBound_numRangeCalc hfc hfd).norm_sub_aeval_le 0

/-- `A.numRangeCalc` agrees with polynomial evaluation `Polynomial.aeval A p`. -/
@[simp]
theorem numRangeCalc_polynomial (A : Matrix n n ℂ) (p : ℂ[X]) :
    A.numRangeCalc (fun z ↦ p.eval z) = Polynomial.aeval A p := by
  have hunif : TendstoUniformlyOn (fun _ : ℕ ↦ fun z : ℂ ↦ p.eval z) (fun z : ℂ ↦ p.eval z)
      atTop A.numericalRange := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ ↦ by simpa using hε
  refine IsNumRangeCalc.numRangeCalc_eq ⟨?_, fun _ ↦ p, hunif, tendsto_const_nhds⟩
  rw [isSpectralSetBound_iff]
  intro q
  rw [← map_sub]
  have hsup : Polynomial.supDistOn A.numericalRange (fun z ↦ (p - q).eval z) 0 =
      Polynomial.supDistOn A.numericalRange (fun z ↦ p.eval z) (fun z ↦ q.eval z) := by
    simp [Polynomial.supDistOn_def]
  rw [← hsup]
  exact crouzeix_palencia_norm_aeval_le_supDistOn A (p - q)

/-- For normal matrices (`[IsStarNormal A]`), `A.numRangeCalc f` coincides with the continuous
functional calculus `cfc f A`. -/
theorem numRangeCalc_eq_cfc_of_isStarNormal (A : Matrix n n ℂ) [IsStarNormal A] {f : ℂ → ℂ}
    (hfc : ContinuousOn f A.numericalRange)
    (hfd : DifferentiableOn ℂ f (interior A.numericalRange)) :
    A.numRangeCalc f = cfc f A := by
  have h1 : A.IsSpectralSetBound f (cfc f A) crouzeixPalenciaConst :=
    (isSpectralSetBound_cfc_of_isStarNormal A hfc).mono_const
      (by linarith [two_lt_crouzeixPalenciaConst])
  obtain ⟨_, P, hP_unif, _⟩ := A.crouzeix_palencia_isNumRangeCalc hfc hfd
  exact IsNumRangeCalc.numRangeCalc_eq ⟨h1, P, hP_unif,
    tendsto_aeval_of_isSpectralSetBound h1 hP_unif⟩

/-- When `f` is holomorphic on an open neighborhood `U` of `A.numericalRange`, `A.numRangeCalc f`
agrees with the Riesz–Dunford holomorphic functional calculus `PaperLib.Matrix.holoCalc U f A`. -/
theorem numRangeCalc_eq_holoCalc (A : Matrix n n ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hAU : A.numericalRange ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    A.numRangeCalc f = holoCalc U f A := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Matrix.ext fun i _ ↦ isEmptyElim i
  · let K : Set ℂ := A.numericalRange
    have hK_ne : K.Nonempty := A.numericalRange_nonempty_iff.mpr hn
    have hK_comp : IsCompact K := A.isCompact_numericalRange
    obtain ⟨δ, hδ_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU hAU
    let r : ℝ := δ / 2
    have hr_pos : 0 < r := half_pos hδ_pos
    let V : Set ℂ := K + Metric.ball (0 : ℂ) r
    let L : Set ℂ := K + Metric.closedBall (0 : ℂ) r
    have hV_open : IsOpen V := Metric.isOpen_ball.add_left
    have hKV : K ⊆ V := fun z hz ↦ ⟨z, hz, 0, Metric.mem_ball_self hr_pos, add_zero z⟩
    have hVL : V ⊆ L := Set.add_subset_add Subset.rfl Metric.ball_subset_closedBall
    have hLU : L ⊆ U := by
      rintro _ ⟨z, hz, w, hw, rfl⟩
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨z, hz, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hw.trans_lt (half_lt_self hδ_pos)
    have hL_comp : IsCompact L := hK_comp.add (isCompact_closedBall 0 r)
    have hL_conv : Convex ℝ L := A.convex_numericalRange.add (convex_closedBall 0 r)
    have hL_fill : TauCeti.filledHull L = L :=
      filledHull_eq_self_of_convex hL_conv
    have hfL_cont : ContinuousOn f L := hf.continuousOn.mono hLU
    have hfL_diff : DifferentiableOn ℂ f (interior L) := hf.mono (interior_subset.trans hLU)
    have hex_P : ∀ m : ℕ, ∃ P : ℂ[X], ∀ z ∈ L, ‖f z - P.eval z‖ < 1 / ((m : ℝ) + 1) := fun m ↦
      Complex.mergelyan_polynomial_approx hL_comp hL_fill hfL_cont hfL_diff (by positivity)
    choose P hP using hex_P
    have hP_unif_L : TendstoUniformlyOn (fun m z ↦ (P m).eval z) f atTop L := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [eventually_ge_atTop N] with m hm z hz
      rw [dist_eq_norm]
      have hm1 : 1 / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        nlinarith
      exact (hP m z hz).trans hm1
    have hspec_V : spectrum ℂ A ⊆ V := A.spectrum_subset_numericalRange.trans hKV
    have hholo_lim : Tendsto (fun m ↦ holoCalc V (fun z ↦ (P m).eval z) A) atTop
        (𝓝 (holoCalc V f A)) :=
      tendsto_holoCalc_of_tendstoUniformlyOn hV_open hspec_V
        (Eventually.of_forall fun m ↦ (P m).differentiable.differentiableOn)
        (hf.mono (hVL.trans hLU))
        (fun C hCV _ ↦ hP_unif_L.mono (hCV.trans hVL))
    have haeval_lim : Tendsto (fun m ↦ Polynomial.aeval A (P m)) atTop
        (𝓝 (holoCalc U f A)) := by
      simpa only [holoCalc_polynomial hV_open hspec_V,
        holoCalc_domain_indep hV_open hU hspec_V
          (A.spectrum_subset_numericalRange.trans hAU) (hf.mono (hVL.trans hLU)) hf] using
        hholo_lim
    have hP_unif_K : TendstoUniformlyOn (fun m z ↦ (P m).eval z) f atTop K :=
      hP_unif_L.mono (hKV.trans hVL)
    have hcalc := A.crouzeix_palencia_isNumRangeCalc (hf.continuousOn.mono hAU)
      (hf.mono (interior_subset.trans hAU))
    exact tendsto_nhds_unique (tendsto_aeval_of_isSpectralSetBound hcalc.1 hP_unif_K) haeval_lim

/-- **Crouzeix–Palencia Holomorphic Functional Calculus Norm Bound**: if `U` is an open
neighborhood of `A.numericalRange` and `f` is holomorphic on `U`, then
`‖PaperLib.Matrix.holoCalc U f A‖ ≤ (1 + √2) sup_{z ∈ W(A)} ‖f(z)‖`. -/
theorem crouzeix_palencia_norm_holoCalc_le (A : Matrix n n ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hAU : A.numericalRange ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ‖holoCalc U f A‖ ≤
      crouzeixPalenciaConst * sSup ((fun z ↦ ‖f z‖) '' A.numericalRange) := by
  rw [← A.numRangeCalc_eq_holoCalc hU hAU hf]
  exact A.crouzeix_palencia_norm_numRangeCalc_le (hf.continuousOn.mono hAU)
    (hf.mono (interior_subset.trans hAU))

/-- **Crouzeix–Palencia Analytic Functional Calculus Norm Bound**: if `f` is complex-analytic at
every point of `A.numericalRange`, then `A.numRangeCalc f = PaperLib.Matrix.analyticCalc f A` and
`‖PaperLib.Matrix.analyticCalc f A‖ ≤ (1 + √2) sup_{z ∈ W(A)} ‖f(z)‖`. -/
theorem crouzeix_palencia_norm_analyticCalc_le (A : Matrix n n ℂ) {f : ℂ → ℂ}
    (hf : ∀ z ∈ A.numericalRange, AnalyticAt ℂ f z) :
    A.numRangeCalc f = analyticCalc f A ∧
      ‖analyticCalc f A‖ ≤
        crouzeixPalenciaConst * sSup ((fun z ↦ ‖f z‖) '' A.numericalRange) := by
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ f z}
  have hU : IsOpen U := isOpen_analyticAt ℂ f
  have hAU : A.numericalRange ⊆ U := hf
  have hdiff : DifferentiableOn ℂ f U := fun z hz ↦ hz.differentiableAt.differentiableWithinAt
  rw [analyticCalc_def]
  exact ⟨A.numRangeCalc_eq_holoCalc hU hAU hdiff,
    A.crouzeix_palencia_norm_holoCalc_le hU hAU hdiff⟩

/-- **Crouzeix–Palencia Inverse Norm Bound**: if `0 ∉ A.numericalRange`, then `A` is invertible,
`A.numRangeCalc (fun z ↦ 1 / z) = A⁻¹`, and
`‖A⁻¹‖ ≤ (1 + √2) sup_{z ∈ W(A)} ‖1 / z‖`. -/
theorem crouzeix_palencia_norm_inv_le (A : Matrix n n ℂ) (h0 : (0 : ℂ) ∉ A.numericalRange) :
    IsUnit A ∧ A.numRangeCalc (fun z ↦ 1 / z) = A⁻¹ ∧
      ‖A⁻¹‖ ≤ crouzeixPalenciaConst * sSup ((fun z ↦ ‖1 / z‖) '' A.numericalRange) := by
  let U : Set ℂ := {(0 : ℂ)}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hAU : A.numericalRange ⊆ U := fun z hz h ↦ h0 (mem_singleton_iff.mp h ▸ hz)
  have hspecU : spectrum ℂ A ⊆ U := A.spectrum_subset_numericalRange.trans hAU
  have h0U : (0 : ℂ) ∉ U := fun h ↦ h (mem_singleton 0)
  obtain ⟨hdet, hinv⟩ := holoCalc_inv hU hspecU h0U
  have hisUnit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 / z) U :=
    differentiableOn_const (1 : ℂ) |>.div differentiableOn_id fun z hz ↦ hz
  have hcalc_eq : holoCalc U (fun z : ℂ ↦ 1 / z) A = A⁻¹ := by
    simpa [one_div] using hinv
  have hnum_eq : A.numRangeCalc (fun z ↦ 1 / z) = A⁻¹ :=
    (A.numRangeCalc_eq_holoCalc hU hAU hdiff).trans hcalc_eq
  refine ⟨hisUnit, hnum_eq, ?_⟩
  rw [← hcalc_eq]
  exact A.crouzeix_palencia_norm_holoCalc_le hU hAU hdiff

/-- **Crouzeix–Palencia Shift-Invert Inverse Bound**: if `A` is invertible and `γ * z - 1 ≠ 0` for
all `z ∈ A.numericalRange`, then `γ • 1 - A⁻¹` is invertible,
`A.numRangeCalc (fun z ↦ z / (γ * z - 1)) = (γ • 1 - A⁻¹)⁻¹`, and
`‖(γ • 1 - A⁻¹)⁻¹‖ ≤ (1 + √2) sup_{z ∈ W(A)} ‖z / (γ * z - 1)‖`. -/
theorem crouzeix_palencia_norm_shift_inv_le (A : Matrix n n ℂ) {γ : ℂ} (hA : IsUnit A)
    (hγ : ∀ z ∈ A.numericalRange, γ * z - 1 ≠ 0) :
    IsUnit (γ • (1 : Matrix n n ℂ) - A⁻¹) ∧
      A.numRangeCalc (fun z ↦ z / (γ * z - 1)) = (γ • (1 : Matrix n n ℂ) - A⁻¹)⁻¹ ∧
      ‖(γ • (1 : Matrix n n ℂ) - A⁻¹)⁻¹‖ ≤
        crouzeixPalenciaConst *
          sSup ((fun z ↦ ‖z / (γ * z - 1)‖) '' A.numericalRange) := by
  let U : Set ℂ := {z : ℂ | γ * z - 1 ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne_fun ((continuous_const.mul continuous_id).sub continuous_const) continuous_const
  have hAU : A.numericalRange ⊆ U := hγ
  have hspecU : spectrum ℂ A ⊆ U := A.spectrum_subset_numericalRange.trans hAU
  let g : ℂ → ℂ := fun z ↦ z / (γ * z - 1)
  have hlin_diff : DifferentiableOn ℂ (fun z : ℂ ↦ γ * z - 1) U :=
    (differentiableOn_id.const_mul γ).sub (differentiableOn_const 1)
  have hg_diff : DifferentiableOn ℂ g U :=
    differentiableOn_id.div hlin_diff fun z hz ↦ hz
  let G : Matrix n n ℂ := holoCalc U g A
  have hmul_eq : G * (γ • A - 1) = A := by
    let p_lin : ℂ[X] := Polynomial.C γ * Polynomial.X - 1
    have hlin_calc : holoCalc U (fun z : ℂ ↦ γ * z - 1) A = γ • A - 1 := by
      have hp_eq : (fun z : ℂ ↦ γ * z - 1) = fun z : ℂ ↦ p_lin.eval z := by
        ext z; simp [p_lin]
      rw [hp_eq, holoCalc_polynomial hU hspecU p_lin]
      simp [p_lin, Algebra.algebraMap_eq_smul_one]
    rw [← hlin_calc, ← holoCalc_mul hU hspecU hg_diff hlin_diff]
    refine (holoCalc_congr hU hspecU fun z hz ↦ ?_).trans (holoCalc_id hU hspecU)
    exact div_mul_cancel₀ z hz
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hright : G * (γ • (1 : Matrix n n ℂ) - A⁻¹) = 1 := by
    have hsub : (γ • A - 1) * A⁻¹ = γ • (1 : Matrix n n ℂ) - A⁻¹ := by
      rw [sub_mul, smul_mul_assoc, Matrix.mul_nonsing_inv A hdetA, one_mul]
    rw [← hsub, ← Matrix.mul_assoc, hmul_eq, Matrix.mul_nonsing_inv A hdetA]
  have hdet_prod : G.det * (γ • (1 : Matrix n n ℂ) - A⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hright, Matrix.det_one]
  have hdet_shift : IsUnit (γ • (1 : Matrix n n ℂ) - A⁻¹).det :=
    ⟨⟨(γ • (1 : Matrix n n ℂ) - A⁻¹).det, G.det, mul_comm G.det _ ▸ hdet_prod, hdet_prod⟩, rfl⟩
  have hisUnit_shift : IsUnit (γ • (1 : Matrix n n ℂ) - A⁻¹) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet_shift
  have hG_eq_inv : G = (γ • (1 : Matrix n n ℂ) - A⁻¹)⁻¹ :=
    Matrix.inv_eq_left_inv hright |>.symm
  have hnum_eq : A.numRangeCalc g = (γ • (1 : Matrix n n ℂ) - A⁻¹)⁻¹ :=
    (A.numRangeCalc_eq_holoCalc hU hAU hg_diff).trans hG_eq_inv
  refine ⟨hisUnit_shift, hnum_eq, ?_⟩
  rw [← hG_eq_inv]
  exact A.crouzeix_palencia_norm_holoCalc_le hU hAU hg_diff

/-- **Hypothesis Sharpness (`2 ≤ K`)**: no constant `K < 2` bounds `‖p(A)‖` by
`K * sup_{z ∈ W(A)} ‖p(z)‖` across all `2 × 2` complex matrices `A` and polynomials `p`, witnessed
by the nilpotent Jordan block `E_{0,1}` (`‖E_{0,1}‖ = 1`, `W(E_{0,1}) = closedBall 0 (1 / 2)`). -/
theorem not_forall_norm_aeval_le_lt_two_sSup_numericalRange {K : ℝ} (hK : K < 2) :
    ¬ (∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ[X]),
      ‖Polynomial.aeval A p‖ ≤ K * sSup ((fun z ↦ ‖p.eval z‖) '' A.numericalRange)) := by
  intro hall
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have h := hall A Polynomial.X
  rw [Polynomial.aeval_X, l2_opNorm_single_zero_one_fin_two] at h
  have hsup : sSup ((fun z ↦ ‖(Polynomial.X : ℂ[X]).eval z‖) '' A.numericalRange) = 1 / 2 := by
    have hrad : A.numericalRadius = 1 / 2 := numericalRadius_single_zero_one_fin_two
    rw [numericalRadius_def] at hrad
    simpa only [Polynomial.eval_X] using hrad
  rw [hsup] at h
  linarith

end NumRangeCalc

end Matrix
