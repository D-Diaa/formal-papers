module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.CalderonVaillancourt

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Parametric Integral Smoothness and Uniform Symbol Composition Bounds

General parametric-integral differentiation lemmas yielding `S⁰_{0,0}` regularity from uniform
`mixedDeriv` bounds, together with uniform derivative estimates for smooth compositions,
purely imaginary exponentials, and frequency/spatial pullbacks used in Friedrichs symmetrization.
-/

public section

noncomputable section

open MeasureTheory Real Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace Topology

namespace TauCeti.Symbol

section ParametricIntegral

variable {n : ℕ} {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem hasFDerivAt_integral_iteratedFDeriv [CompleteSpace F]
    {u : Ω → E → F} {m : ℕ}
    (hu : ∀ᵐ t ∂μ, ContDiff ℝ (m + 1) (u t))
    (hmeas₀ : ∀ x, AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ m (u t) x) μ)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ (m + 1) (u t) x) μ)
    {bound₀ bound : Ω → ℝ} (hb₀ : Integrable bound₀ μ) (hb : Integrable bound μ)
    (hub₀ : ∀ᵐ t ∂μ, ∀ x, ‖iteratedFDeriv ℝ m (u t) x‖ ≤ bound₀ t)
    (hub : ∀ᵐ t ∂μ, ∀ x, ‖iteratedFDeriv ℝ (m + 1) (u t) x‖ ≤ bound t)
    (x : E) :
    HasFDerivAt (fun x ↦ ∫ t, iteratedFDeriv ℝ m (u t) x ∂μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
        (∫ t, iteratedFDeriv ℝ (m + 1) (u t) x ∂μ)) x := by
  set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
  have hcomm : e (∫ t, iteratedFDeriv ℝ (m + 1) (u t) x ∂μ) =
      ∫ t, e (iteratedFDeriv ℝ (m + 1) (u t) x) ∂μ :=
    (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ E) F)
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
      e.toLinearIsometry fun t ↦ iteratedFDeriv ℝ (m + 1) (u t) x).symm
  rw [hcomm]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (F' := fun y t ↦ e (iteratedFDeriv ℝ (m + 1) (u t) y)) Filter.univ_mem
    (Filter.Eventually.of_forall hmeas₀) (hb₀.mono' (hmeas₀ x) (hub₀.mono fun t ht ↦ ht x))
    (e.continuous.comp_aestronglyMeasurable (hmeas x)) ?_ hb ?_
  · filter_upwards [hub] with t ht y _
    rw [LinearIsometryEquiv.norm_map]
    exact ht y
  · filter_upwards [hu] with t ht y _
    exact ((ht.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)) y).hasFDerivAt

private theorem continuous_integral_iteratedFDeriv {u : Ω → E → F} {k : ℕ}
    (hu : ∀ᵐ t ∂μ, ContDiff ℝ k (u t))
    (hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ k (u t) x) μ)
    {bound : Ω → ℝ} (hb : Integrable bound μ)
    (hub : ∀ᵐ t ∂μ, ∀ x, ‖iteratedFDeriv ℝ k (u t) x‖ ≤ bound t) :
    Continuous fun x ↦ ∫ t, iteratedFDeriv ℝ k (u t) x ∂μ := by
  refine continuous_of_dominated hmeas (fun x ↦ hub.mono fun t ht ↦ ht x) hb ?_
  filter_upwards [hu] with t ht using ht.continuous_iteratedFDeriv le_rfl

private theorem iteratedFDeriv_integral [CompleteSpace F] {u : Ω → E → F} {N : ℕ}
    (hu : ∀ᵐ t ∂μ, ContDiff ℝ N (u t))
    (hmeas : ∀ k ≤ N, ∀ x, AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ k (u t) x) μ)
    {bound : ℕ → Ω → ℝ} (hb : ∀ k ≤ N, Integrable (bound k) μ)
    (hub : ∀ k ≤ N, ∀ᵐ t ∂μ, ∀ x, ‖iteratedFDeriv ℝ k (u t) x‖ ≤ bound k t)
    {k : ℕ} (hk : k ≤ N) :
    iteratedFDeriv ℝ k (fun x ↦ ∫ t, u t x ∂μ) =
      fun x ↦ ∫ t, iteratedFDeriv ℝ k (u t) x ∂μ := by
  induction k with
  | zero =>
    funext x
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.integral_comp_comm _).symm
  | succ k ih =>
    funext x
    have hu' : ∀ᵐ t ∂μ, ContDiff ℝ (k + 1) (u t) :=
      hu.mono fun t ht ↦ ht.of_le (by exact_mod_cast hk)
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih (by omega),
      (hasFDerivAt_integral_iteratedFDeriv hu' (hmeas k (by omega)) (hmeas (k + 1) hk)
        (hb k (by omega)) (hb (k + 1) hk) (hub k (by omega)) (hub (k + 1) hk) x).fderiv,
      LinearIsometryEquiv.symm_apply_apply]

private theorem contDiff_integral_of_dominated [CompleteSpace F] {u : Ω → E → F}
    (hu : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (u t))
    (hmeas : ∀ k : ℕ, ∀ x, AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ k (u t) x) μ)
    {bound : ℕ → Ω → ℝ} (hb : ∀ k : ℕ, Integrable (bound k) μ)
    (hub : ∀ k : ℕ, ∀ᵐ t ∂μ, ∀ x, ‖iteratedFDeriv ℝ k (u t) x‖ ≤ bound k t) :
    ContDiff ℝ ∞ fun x ↦ ∫ t, u t x ∂μ := by
  rw [contDiff_infty]
  intro N
  have huN : ∀ᵐ t ∂μ, ContDiff ℝ N (u t) := hu.mono fun t ht ↦ ht.of_le (by simp)
  refine contDiff_iff_continuous_differentiable.2 ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk' : k ≤ N := by exact_mod_cast hk
    rw [iteratedFDeriv_integral huN (fun j _ ↦ hmeas j) (fun j _ ↦ hb j) (fun j _ ↦ hub j) hk']
    exact continuous_integral_iteratedFDeriv
      (huN.mono fun t ht ↦ ht.of_le (by exact_mod_cast hk')) (hmeas k) (hb k) (hub k)
  · have hk' : k + 1 ≤ N := by exact_mod_cast Order.add_one_le_of_lt hk
    rw [iteratedFDeriv_integral huN (fun j _ ↦ hmeas j) (fun j _ ↦ hb j) (fun j _ ↦ hub j)
      (by omega)]
    exact fun x ↦ (hasFDerivAt_integral_iteratedFDeriv
      (huN.mono fun t ht ↦ ht.of_le (by exact_mod_cast hk')) (hmeas k) (hmeas (k + 1))
      (hb k) (hb (k + 1)) (hub k) (hub (k + 1)) x).differentiableAt

/-- Partial iterated derivatives in the second variable vary continuously on an open set `U`
whenever `f` is smooth on `U ×ˢ univ`. -/
theorem continuousOn_iteratedFDeriv_prod_right_of_isOpen
    {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E₁} (hU : IsOpen U) {f : E₁ × E₂ → G}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ Set.univ)) (k : ℕ) (p : E₂) :
    ContinuousOn (fun t ↦ iteratedFDeriv ℝ k (fun q ↦ f (t, q)) p) U := by
  have h1 := hf.continuousOn_iteratedFDerivWithin_prod_right (hU.prod isOpen_univ).uniqueDiffOn
    k (by simp)
  have h2 := h1.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun t ht ↦ ⟨ht, Set.mem_univ p⟩)
  simpa only [Function.comp_def, id_eq, iteratedFDerivWithin_univ] using h2

private theorem norm_multilinear_prod_le_sum_mixedDirection {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ CoordinateSpace n × CoordinateSpace n) F) :
    ‖M‖ ≤ ∑ r : Fin k → Fin n ⊕ Fin n, ‖M fun i ↦ mixedDirection (r i)‖ := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  let coord : (Fin n ⊕ Fin n) → (CoordinateSpace n × CoordinateSpace n) → ℝ :=
    fun d w ↦ Sum.elim (fun j ↦ w.1 j) (fun j ↦ w.2 j) d
  have hv : v = fun i ↦ ∑ d : Fin n ⊕ Fin n, coord d (v i) • mixedDirection d := by
    funext i
    rw [Fintype.sum_sum_type]
    have h1 : (v i).1 = ∑ j : Fin n, (v i).1 j • EuclideanSpace.single j (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v i).1).symm
    have h2 : (v i).2 = ∑ j : Fin n, (v i).2 j • EuclideanSpace.single j (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v i).2).symm
    apply Prod.ext
    · simp [coord, mixedDirection_inl, mixedDirection_inr, Prod.fst_sum, ← h1]
    · simp [coord, mixedDirection_inl, mixedDirection_inr, Prod.snd_sum, ← h2]
  rw [hv, M.map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [M.map_smul_univ, norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  gcongr with i
  cases hri : r i with
  | inl j =>
    calc ‖coord (Sum.inl j) (v i)‖ = ‖(v i).1 j‖ := rfl
      _ ≤ ‖(v i).1‖ := PiLp.norm_apply_le (v i).1 j
      _ ≤ ‖v i‖ := norm_fst_le (v i)
      _ = ‖∑ d, coord d (v i) • mixedDirection d‖ := by rw [← congrFun hv i]
  | inr j =>
    calc ‖coord (Sum.inr j) (v i)‖ = ‖(v i).2 j‖ := rfl
      _ ≤ ‖(v i).2‖ := PiLp.norm_apply_le (v i).2 j
      _ ≤ ‖v i‖ := norm_snd_le (v i)
      _ = ‖∑ d, coord d (v i) • mixedDirection d‖ := by rw [← congrFun hv i]

private theorem norm_iteratedFDeriv_prod_le_sum_mixedDeriv {k : ℕ}
    {f : CoordinateSpace n × CoordinateSpace n → F} (hf : ContDiff ℝ k f)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ‖iteratedFDeriv ℝ k f p‖ ≤ ∑ r : Fin k → Fin n ⊕ Fin n,
      ‖mixedDeriv ((List.ofFn r).filterMap Sum.getLeft?)
        ((List.ofFn r).filterMap Sum.getRight?) f p.1 p.2‖ := by
  refine (norm_multilinear_prod_le_sum_mixedDirection (iteratedFDeriv ℝ k f p)).trans_eq ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmap : List.ofFn (fun i ↦ mixedDirection (r i)) = (List.ofFn r).map mixedDirection := by
    rw [List.map_ofFn]; rfl
  rw [← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hf, hmap,
    iteratedFDerivAlong_map_mixedDirection _ (by simpa using hf)]

/-- If a measurable family `u t` of smooth symbols has uniformly integrable mixed-derivative bounds
`‖mixedDeriv α β (u t) x ξ‖ ≤ bound (|α| + |β|) t`, then `p ↦ ∫ t, u t p ∂μ` lies in
`S⁰_{0,0}`. -/
theorem isUniformSymbol_zero_zero_zero_integral
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {u : Ω → CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hu : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (u t))
    (hmeas : ∀ k : ℕ, ∀ p, AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ k (u t) p) μ)
    {bound : ℕ → Ω → ℝ} (hb : ∀ k : ℕ, Integrable (bound k) μ)
    (hmix : ∀ α β : List (Fin n), ∀ᵐ t ∂μ, ∀ x ξ,
      ‖mixedDeriv α β (u t) x ξ‖ ≤ bound (α.length + β.length) t) :
    IsUniformSymbol 0 0 0 (fun p ↦ ∫ t, u t p ∂μ) := by
  have hub : ∀ k : ℕ, ∀ᵐ t ∂μ, ∀ p,
      ‖iteratedFDeriv ℝ k (u t) p‖ ≤ ((2 * n) ^ k : ℝ) * bound k t := by
    intro k
    have hall : ∀ᵐ t ∂μ, ∀ r : Fin k → Fin n ⊕ Fin n, ∀ x ξ,
        ‖mixedDeriv ((List.ofFn r).filterMap Sum.getLeft?)
          ((List.ofFn r).filterMap Sum.getRight?) (u t) x ξ‖ ≤ bound k t := by
      rw [ae_all_iff]
      intro r
      have hlen : ((List.ofFn r).filterMap Sum.getLeft?).length +
          ((List.ofFn r).filterMap Sum.getRight?).length = k := by
        have hperm : ∀ w : List (Fin n ⊕ Fin n),
            (w.filterMap Sum.getLeft?).length + (w.filterMap Sum.getRight?).length = w.length := by
          intro w
          induction w with
          | nil => simp
          | cons d w ih => cases d <;> simp [List.filterMap_cons] <;> omega
        simpa [List.length_ofFn] using hperm (List.ofFn r)
      simpa only [hlen] using hmix ((List.ofFn r).filterMap Sum.getLeft?)
        ((List.ofFn r).filterMap Sum.getRight?)
    filter_upwards [hu, hall] with t ht hr p
    refine (norm_iteratedFDeriv_prod_le_sum_mixedDeriv (ht.of_le (by simp)) p).trans ?_
    refine (Finset.sum_le_sum fun r _ ↦ hr r p.1 p.2).trans_eq ?_
    simp [Fintype.card_sum, two_mul]
  have hb' : ∀ k : ℕ, Integrable (fun t ↦ ((2 * n) ^ k : ℝ) * bound k t) μ :=
    fun k ↦ (hb k).const_mul _
  have hsmooth : ContDiff ℝ ∞ fun p ↦ ∫ t, u t p ∂μ :=
    contDiff_integral_of_dominated hu hmeas hb' hub
  rw [isUniformSymbol_zero_zero_zero_iff]
  refine ⟨hsmooth, fun α β ↦ ?_⟩
  let k := α.length + β.length
  refine ⟨∫ t, ((2 * n) ^ k : ℝ) * bound k t ∂μ, ?_, fun x ξ ↦ ?_⟩
  · refine integral_nonneg_of_ae ?_
    filter_upwards [hub k] with t ht using (norm_nonneg _).trans (ht (0, 0))
  · refine (norm_mixedDeriv_le α β (hsmooth.of_le (by simp)) x ξ).trans ?_
    rw [iteratedFDeriv_integral (hu.mono fun t ht ↦ ht.of_le (by simp))
      (fun j _ ↦ hmeas j) (fun j _ ↦ hb' j) (fun j _ ↦ hub j) le_rfl]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) (hb' k) (hub k |>.mono fun t ht ↦ ht (x, ξ)))

end ParametricIntegral

section UniformBounds

variable {n : ℕ}

private theorem one_add_norm_sq_pos (ζ : CoordinateSpace n) : (0 : ℝ) < 1 + ‖ζ‖ ^ 2 := by
  positivity

/-- Uniform order-`0` frequency-symbol composition: if `f p` maps into a compact subset `K` of an
open set `U`, `G` is smooth on `U`, and `‖D^j (f p) ζ‖ ≤ M_j ⟨ζ⟩^{-j}` uniformly in `p`, then
`‖D^k (G ∘ f p) ζ‖ ≤ C_k ⟨ζ⟩^{-k}` uniformly in `p`. -/
theorem exists_iteratedFDeriv_comp_bound_of_order_zero
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {U K : Set E₁} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {G : E₁ → E₂} (hG : ContDiffOn ℝ ∞ G U)
    {S : Type*} {f : S → CoordinateSpace n → E₁}
    (hf_smooth : ∀ p, ContDiff ℝ ∞ (f p))
    (hf_mem : ∀ p ζ, f p ζ ∈ K)
    (hf_bound : ∀ j : ℕ, 1 ≤ j → ∃ M : ℝ, 0 ≤ M ∧ ∀ p ζ,
      ‖iteratedFDeriv ℝ j (f p) ζ‖ ≤ M * (1 + ‖ζ‖ ^ 2) ^ (-(j : ℝ) / 2))
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ζ,
      ‖iteratedFDeriv ℝ k (fun ζ ↦ G (f p ζ)) ζ‖ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
  have hG_bd : ∀ i : ℕ, ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ i G U y‖ ≤ Cg := by
    intro i
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((hG.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).mono hKU)
    exact ⟨max C 0, le_max_right _ _, fun y hy ↦ (hC y hy).trans (le_max_left _ _)⟩
  choose Cg hCg0 hCg using hG_bd
  let C : ℝ := ∑ i ∈ Finset.range (k + 1), Cg i
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hCg0 i
  have hf_bd' : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ (1 ≤ j → ∀ p ζ,
      ‖iteratedFDeriv ℝ j (f p) ζ‖ ≤ M * (1 + ‖ζ‖ ^ 2) ^ (-(j : ℝ) / 2)) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨M, hM0, hM⟩ := hf_bound j hj
      exact ⟨M, hM0, fun _ ↦ hM⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
  choose M hM0 hM using hf_bd'
  let M' : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), M j
  have hM'1 : 1 ≤ M' := by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j := Finset.sum_nonneg fun j _ ↦ hM0 j
    linarith
  refine ⟨(k.factorial : ℝ) * C * M' ^ k, by positivity, fun p ζ ↦ ?_⟩
  let D : ℝ := M' * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ)
  have hD_pow : ∀ i : ℕ, D ^ i = M' ^ i * (1 + ‖ζ‖ ^ 2) ^ (-(i : ℝ) / 2) := by
    intro i
    rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ)) i,
      ← Real.rpow_mul (one_add_norm_sq_pos ζ).le]
    congr 2; ring
  have hcomp := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (g := G) (f := f p) (n := k) (N := ∞)
    (t := U) (by rintro _ ⟨ζ', rfl⟩; exact hKU (hf_mem p ζ')) hU.uniqueDiffOn hG (hf_smooth p)
    (by simp) ζ (C := C) (D := D)
    (fun i hi ↦ (hCg i (f p ζ) (hf_mem p ζ)).trans
      (Finset.single_le_sum (fun j _ ↦ hCg0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
    (fun i hi1 hik ↦ by
      rw [hD_pow i]
      refine (hM i hi1 p ζ).trans ?_
      have hMi : M i ≤ M' := by
        have h1 : M i ≤ ∑ j ∈ Finset.range (k + 1), M j :=
          Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hik))
        linarith
      have hMpow : M' ≤ M' ^ i := by
        calc M' = M' ^ 1 := (pow_one M').symm
          _ ≤ M' ^ i := pow_le_pow_right₀ hM'1 hi1
      exact mul_le_mul_of_nonneg_right (hMi.trans hMpow) (by positivity))
  refine hcomp.trans_eq ?_
  rw [hD_pow k]; ring

/-- Uniform derivative bound for purely imaginary exponentials `ζ ↦ exp(i f(p, ζ))` when
`‖D^j (f p) ζ‖ ≤ M_j W(p)` (`1 ≤ W(p)`). -/
theorem exists_iteratedFDeriv_cexp_imag_bound
    {S : Type*} {f : S → CoordinateSpace n → ℝ} {W : S → ℝ}
    (hW : ∀ p, 1 ≤ W p) (hf_smooth : ∀ p, ContDiff ℝ ∞ (f p))
    (hf_bound : ∀ j : ℕ, 1 ≤ j → ∃ M : ℝ, 0 ≤ M ∧ ∀ p ζ,
      ‖iteratedFDeriv ℝ j (f p) ζ‖ ≤ M * W p)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ζ,
      ‖iteratedFDeriv ℝ k (fun ζ ↦ Complex.exp ((f p ζ : ℂ) * Complex.I)) ζ‖ ≤
        C * W p ^ k := by
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
    simp [L, Complex.norm_I]
  have hf_bd' : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ (1 ≤ j → ∀ p ζ,
      ‖iteratedFDeriv ℝ j (f p) ζ‖ ≤ M * W p) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨M, hM0, hM⟩ := hf_bound j hj
      exact ⟨M, hM0, fun _ ↦ hM⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
  choose M hM0 hM using hf_bd'
  let M' : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), M j
  have hM'1 : 1 ≤ M' := by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j := Finset.sum_nonneg fun j _ ↦ hM0 j
    linarith
  refine ⟨(k.factorial : ℝ) * M' ^ k, by positivity, fun p ζ ↦ ?_⟩
  have hWp : 0 ≤ W p := zero_le_one.trans (hW p)
  have hMW1 : 1 ≤ M' * W p := one_le_mul_of_one_le_of_one_le hM'1 (hW p)
  have heq : (fun ζ ↦ Complex.exp ((f p ζ : ℂ) * Complex.I)) =
      Complex.exp ∘ (fun ζ ↦ L (f p ζ)) := by
    ext ζ; simp [L, mul_comm]
  rw [heq]
  have hcomp := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := Complex.exp)
    (f := fun ζ ↦ L (f p ζ)) (n := k) (N := ∞)
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ) (L.contDiff.comp (hf_smooth p))
    (by simp) ζ (C := 1) (D := M' * W p)
    (fun i _ ↦ by
      rw [TauCeti.norm_iteratedFDeriv_real_cexp]
      simp [L])
    (fun i hi1 hik ↦ by
      have h1 : ‖iteratedFDeriv ℝ i (fun ζ ↦ L (f p ζ)) ζ‖ ≤
          ‖L‖ * ‖iteratedFDeriv ℝ i (f p) ζ‖ :=
        L.norm_iteratedFDeriv_comp_left (hf_smooth p).contDiffAt (by simp)
      have h2 : M i ≤ M' := by
        have := Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hik))
        linarith
      have h3 : M' * W p ≤ (M' * W p) ^ i := by
        calc M' * W p = (M' * W p) ^ 1 := (pow_one _).symm
          _ ≤ (M' * W p) ^ i := pow_le_pow_right₀ hMW1 hi1
      calc ‖iteratedFDeriv ℝ i (fun ζ ↦ L (f p ζ)) ζ‖
          ≤ 1 * (M i * W p) := by
            refine h1.trans (mul_le_mul hL_norm (hM i hi1 p ζ) (norm_nonneg _) zero_le_one)
        _ ≤ M' * W p := by rw [one_mul]; gcongr
        _ ≤ (M' * W p) ^ i := h3)
  refine hcomp.trans_eq ?_
  rw [mul_one, mul_pow]; ring

private theorem coordinateDeriv_comp_add_left {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (α : List (Fin n)) (f : CoordinateSpace n → A) (c x : CoordinateSpace n) :
    coordinateDeriv α (fun y ↦ f (y + c)) x = coordinateDeriv α f (x + c) := by
  induction α generalizing x with
  | nil => simp [coordinateDeriv_nil]
  | cons j js ih =>
    rw [coordinateDeriv_cons, coordinateDeriv_cons]
    have hfun : coordinateDeriv js (fun y ↦ f (y + c)) = fun y ↦ coordinateDeriv js f (y + c) :=
      funext fun y ↦ ih y
    rw [hfun, fderiv_comp_add_right]

private theorem norm_iteratedFDeriv_coordinateDeriv_apply_le
    {f : CoordinateSpace n → CoordinateSpace n} (hf : ContDiff ℝ ∞ f)
    (j l : Fin n) (i : ℕ) (ζ : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ i (fun y ↦ coordinateDeriv [j] f y l) ζ‖ ≤
      ‖iteratedFDeriv ℝ (i + 1) f ζ‖ := by
  let projL : CoordinateSpace n →L[ℝ] ℝ := EuclideanSpace.proj l
  let evalJ : (CoordinateSpace n →L[ℝ] CoordinateSpace n) →L[ℝ] CoordinateSpace n :=
    ContinuousLinearMap.apply ℝ (CoordinateSpace n) (EuclideanSpace.single j (1 : ℝ))
  let T := projL.comp evalJ
  have hT : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    calc ‖projL (evalJ L)‖ ≤ ‖L (EuclideanSpace.single j (1 : ℝ))‖ := PiLp.norm_apply_le _ l
      _ ≤ ‖L‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := L.le_opNorm _
      _ = 1 * ‖L‖ := by simp
  have hfun : (fun y ↦ coordinateDeriv [j] f y l) = T ∘ fderiv ℝ f := by
    ext y; simp [T, projL, evalJ, coordinateDeriv_cons]
  rw [hfun]
  calc ‖iteratedFDeriv ℝ i (T ∘ fderiv ℝ f) ζ‖
      ≤ ‖T‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ f) ζ‖ :=
        T.norm_iteratedFDeriv_comp_left ((hf.fderiv_right (m := ∞) (by simp)).contDiffAt) (by simp)
    _ ≤ 1 * ‖iteratedFDeriv ℝ i (fderiv ℝ f) ζ‖ :=
        mul_le_mul_of_nonneg_right hT (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (i + 1) f ζ‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]

private theorem mixedDeriv_finsetSum {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {ι : Type*} (s : Finset ι) (f : ι → CoordinateSpace n × CoordinateSpace n → A)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (α β : List (Fin n)) (x ζ : CoordinateSpace n) :
    mixedDeriv α β (fun q ↦ ∑ i ∈ s, f i q) x ζ =
      ∑ i ∈ s, mixedDeriv α β (f i) x ζ := by
  induction s using Finset.cons_induction with
  | empty =>
    change mixedDeriv α β (0 : CoordinateSpace n × CoordinateSpace n → A) x ζ = 0
    simp [mixedDeriv_zero]
  | cons a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_cons_self a s)
    have hfs : ContDiff ℝ ∞ (fun q ↦ ∑ i ∈ s, f i q) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hsplit : (fun q ↦ ∑ i ∈ Finset.cons a s ha, f i q) =
        f a + fun q ↦ ∑ i ∈ s, f i q := by
      ext q; simp [Finset.sum_cons]
    rw [hsplit, mixedDeriv_add hfa hfs, ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      Finset.sum_cons]

/-- Uniform `S^m_{1,0}` bounds under a frequency pullback `(x, ζ) ↦ b(x, η p ζ)` when
`1 + ‖η p ζ‖² ≍ 1 + ‖ζ‖²` and `‖D^j (η p) ζ‖ ≤ M_j ⟨ζ⟩^{1 - j}` uniformly in `p`. -/
theorem exists_mixedDeriv_comp_eta
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {S : Type*} {η : S → CoordinateSpace n → CoordinateSpace n}
    (hη_smooth : ∀ p, ContDiff ℝ ∞ (η p))
    (hη_lo : ∀ p ζ, (1 / 2 : ℝ) * (1 + ‖ζ‖ ^ 2) ≤ 1 + ‖η p ζ‖ ^ 2)
    (hη_hi : ∀ p ζ, 1 + ‖η p ζ‖ ^ 2 ≤ 2 * (1 + ‖ζ‖ ^ 2))
    (hη_deriv : ∀ j : ℕ, 1 ≤ j → ∃ M : ℝ, 0 ≤ M ∧ ∀ p ζ,
      ‖iteratedFDeriv ℝ j (η p) ζ‖ ≤ M * (1 + ‖ζ‖ ^ 2) ^ ((1 - (j : ℝ)) / 2)) :
    ∀ (k : ℕ) (α β : List (Fin n)), β.length = k →
      ∀ (m : ℝ) (b : CoordinateSpace n × CoordinateSpace n → A),
        ContDiff ℝ ∞ b →
        (∀ α' β' : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
          ‖mixedDeriv α' β' b x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - (β'.length : ℝ)) / 2)) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ p x ζ,
          ‖mixedDeriv α β (fun q ↦ b (q.1, η p q.2)) x ζ‖ ≤
            C * (1 + ‖ζ‖ ^ 2) ^ ((m - (β.length : ℝ)) / 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro α β hlen m b hb_smooth hb_bound
  rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
  · obtain ⟨C, hC0, hC⟩ := hb_bound α []
    let K : ℝ := max ((1 / 2 : ℝ) ^ (m / 2)) ((2 : ℝ) ^ (m / 2))
    have hK0 : 0 ≤ K := le_max_of_le_left (by positivity)
    refine ⟨C * K, mul_nonneg hC0 hK0, fun p x ζ ↦ ?_⟩
    have hEq : mixedDeriv α [] (fun q ↦ b (q.1, η p q.2)) x ζ = mixedDeriv α [] b x (η p ζ) := by
      simp [mixedDeriv_def]
    rw [hEq]
    have hw : (1 + ‖η p ζ‖ ^ 2) ^ (m / 2) ≤ K * (1 + ‖ζ‖ ^ 2) ^ (m / 2) := by
      rcases le_total 0 m with hm | hm
      · calc (1 + ‖η p ζ‖ ^ 2) ^ (m / 2)
            ≤ (2 * (1 + ‖ζ‖ ^ 2)) ^ (m / 2) :=
              Real.rpow_le_rpow (by positivity) (hη_hi p ζ) (by positivity)
          _ = 2 ^ (m / 2) * (1 + ‖ζ‖ ^ 2) ^ (m / 2) := Real.mul_rpow (by positivity) (by positivity)
          _ ≤ K * (1 + ‖ζ‖ ^ 2) ^ (m / 2) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · calc (1 + ‖η p ζ‖ ^ 2) ^ (m / 2)
            ≤ ((1 / 2 : ℝ) * (1 + ‖ζ‖ ^ 2)) ^ (m / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (hη_lo p ζ) (by linarith)
          _ = (1 / 2 : ℝ) ^ (m / 2) * (1 + ‖ζ‖ ^ 2) ^ (m / 2) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ K * (1 + ‖ζ‖ ^ 2) ^ (m / 2) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc ‖mixedDeriv α [] b x (η p ζ)‖
        ≤ C * (1 + ‖η p ζ‖ ^ 2) ^ ((m - 0) / 2) := by simpa using hC x (η p ζ)
      _ = C * (1 + ‖η p ζ‖ ^ 2) ^ (m / 2) := by ring_nf
      _ ≤ C * (K * (1 + ‖ζ‖ ^ 2) ^ (m / 2)) := mul_le_mul_of_nonneg_left hw hC0
      _ = C * K * (1 + ‖ζ‖ ^ 2) ^ ((m - (List.length ([] : List (Fin n)) : ℝ)) / 2) := by
          simp [mul_assoc]
  · have hβ'lt : β'.length < k := by rw [← hlen]; simp
    let bl : Fin n → CoordinateSpace n × CoordinateSpace n → A :=
      fun l q ↦ coordinateDeriv [l] (fun ξ ↦ b (q.1, ξ)) q.2
    have hbl_smooth : ∀ l, ContDiff ℝ ∞ (bl l) := fun l ↦ hb_smooth.coordinateDeriv_snd [l]
    have hbl_bound : ∀ l (α' γ : List (Fin n)), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
        ‖mixedDeriv α' γ (bl l) x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (((m - 1) - (γ.length : ℝ)) / 2) := by
      intro l α' γ
      obtain ⟨C, hC0, hC⟩ := hb_bound α' (γ ++ [l])
      refine ⟨C, hC0, fun x ξ ↦ ?_⟩
      have hEq : mixedDeriv α' γ (bl l) x ξ = mixedDeriv α' (γ ++ [l]) b x ξ := by
        simp [mixedDeriv_def, bl, coordinateDeriv_append]
      rw [hEq]
      convert hC x ξ using 3
      simp [List.length_append]
      ring
    have hchain (p : S) (q : CoordinateSpace n × CoordinateSpace n) :
        coordinateDeriv [j] (fun ξ ↦ b (q.1, η p ξ)) q.2 =
          ∑ l : Fin n, (coordinateDeriv [j] (η p) q.2 l) • bl l (q.1, η p q.2) := by
      have hdiff_b : DifferentiableAt ℝ b (q.1, η p q.2) := hb_smooth.differentiable (by simp) _
      have hdiff_η : DifferentiableAt ℝ (η p) q.2 := (hη_smooth p).differentiable (by simp) _
      have hcomp : HasFDerivAt (fun ξ ↦ b (q.1, η p ξ))
          ((fderiv ℝ b (q.1, η p q.2)).comp
            ((0 : CoordinateSpace n →L[ℝ] CoordinateSpace n).prod (fderiv ℝ (η p) q.2))) q.2 :=
        hdiff_b.hasFDerivAt.comp q.2
          ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk hdiff_η.hasFDerivAt)
      rw [coordinateDeriv_cons, coordinateDeriv_nil, hcomp.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, zero_apply, fderiv_apply_eq_sum_coordinateDeriv hdiff_b]
      simp [bl, coordinateDeriv_cons]
    have hterm : ∀ l : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ p x ζ,
        ‖mixedDeriv α β' (fun q ↦ (coordinateDeriv [j] (η p) q.2 l) • bl l (q.1, η p q.2)) x ζ‖ ≤
          C * (1 + ‖ζ‖ ^ 2) ^ ((m - ((β' ++ [j]).length : ℝ)) / 2) := by
      intro l
      have hM_all : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ζ,
          ‖iteratedFDeriv ℝ i (fun y ↦ coordinateDeriv [j] (η p) y l) ζ‖ ≤
            M * (1 + ‖ζ‖ ^ 2) ^ (-(i : ℝ) / 2) := by
        intro i
        obtain ⟨M, hM0, hM⟩ := hη_deriv (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
        refine ⟨M, hM0, fun p ζ ↦
          (norm_iteratedFDeriv_coordinateDeriv_apply_le (hη_smooth p) j l i ζ).trans ?_⟩
        convert hM p ζ using 3
        push_cast; ring
      choose M hM0 hM using hM_all
      have hsub : ∀ (i : ℕ) (w : Fin (β'.length - i) → Fin n),
          ∃ D : ℝ, 0 ≤ D ∧ ∀ p x ζ,
            ‖mixedDeriv α (List.ofFn w) (fun q ↦ bl l (q.1, η p q.2)) x ζ‖ ≤
              D * (1 + ‖ζ‖ ^ 2) ^ (((m - 1) - ((β'.length - i : ℕ) : ℝ)) / 2) := by
        intro i w
        have hlt : (List.ofFn w).length < k := by
          rw [List.length_ofFn]; exact (Nat.sub_le _ _).trans_lt hβ'lt
        simpa [List.length_ofFn] using ih (List.ofFn w).length hlt α (List.ofFn w) rfl
          (m - 1) (bl l) (hbl_smooth l) (hbl_bound l)
      choose D hD0 hD using hsub
      refine ⟨∑ i ∈ Finset.range (β'.length + 1),
          (β'.length.choose i : ℝ) * M i * ∑ w : Fin (β'.length - i) → Fin n, D i w,
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 i))
          (Finset.sum_nonneg fun w _ ↦ hD0 i w),
        fun p x ζ ↦ ?_⟩
      have hψ_sm : ContDiff ℝ ∞ (fun y ↦ coordinateDeriv [j] (η p) y l) :=
        (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp ((hη_smooth p).coordinateDeriv [j])
      have hbl_p : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
          bl l (q.1, η p q.2)) :=
        (hbl_smooth l).comp (contDiff_fst.prodMk ((hη_smooth p).comp contDiff_snd))
      refine (norm_mixedDeriv_comp_snd_smul_le hψ_sm hbl_p α β' x ζ).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ β'.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hsum_w : ∑ w : Fin (β'.length - i) → Fin n,
            ‖mixedDeriv α (List.ofFn w) (fun q ↦ bl l (q.1, η p q.2)) x ζ‖ ≤
          (∑ w : Fin (β'.length - i) → Fin n, D i w) *
            (1 + ‖ζ‖ ^ 2) ^ (((m - 1) - ((β'.length - i : ℕ) : ℝ)) / 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun w _ ↦ hD i w p x ζ
      have hexp : (1 + ‖ζ‖ ^ 2) ^ (-(i : ℝ) / 2) *
          (1 + ‖ζ‖ ^ 2) ^ (((m - 1) - ((β'.length - i : ℕ) : ℝ)) / 2) =
          (1 + ‖ζ‖ ^ 2) ^ ((m - ((β' ++ [j]).length : ℝ)) / 2) := by
        rw [← Real.rpow_add (one_add_norm_sq_pos ζ), Nat.cast_sub hi_le, List.length_append]
        simp only [List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring_nf
      have hM0i : 0 ≤ M i := hM0 i
      calc (β'.length.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun y ↦ coordinateDeriv [j] (η p) y l) ζ‖ *
              ∑ w : Fin (β'.length - i) → Fin n,
                ‖mixedDeriv α (List.ofFn w) (fun q ↦ bl l (q.1, η p q.2)) x ζ‖
          ≤ (β'.length.choose i : ℝ) * (M i * (1 + ‖ζ‖ ^ 2) ^ (-(i : ℝ) / 2)) *
              ((∑ w : Fin (β'.length - i) → Fin n, D i w) *
                (1 + ‖ζ‖ ^ 2) ^ (((m - 1) - ((β'.length - i : ℕ) : ℝ)) / 2)) := by
            have := hM i p ζ
            gcongr
        _ = (β'.length.choose i : ℝ) * M i * (∑ w : Fin (β'.length - i) → Fin n, D i w) *
              ((1 + ‖ζ‖ ^ 2) ^ (-(i : ℝ) / 2) *
                (1 + ‖ζ‖ ^ 2) ^ (((m - 1) - ((β'.length - i : ℕ) : ℝ)) / 2)) := by ring
        _ = _ := by rw [hexp]
    choose Cl hCl0 hCl using hterm
    refine ⟨∑ l : Fin n, Cl l, Finset.sum_nonneg fun l _ ↦ hCl0 l, fun p x ζ ↦ ?_⟩
    have hstep : mixedDeriv α (β' ++ [j]) (fun q ↦ b (q.1, η p q.2)) x ζ =
        mixedDeriv α β' (fun q ↦ ∑ l : Fin n,
          (coordinateDeriv [j] (η p) q.2 l) • bl l (q.1, η p q.2)) x ζ := by
      simp only [mixedDeriv_def, coordinateDeriv_append]
      congr 1; funext y; congr 1; funext ξ; exact hchain p (y, ξ)
    have hsm_l (l : Fin n) : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
        (coordinateDeriv [j] (η p) q.2 l) • bl l (q.1, η p q.2)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp ((hη_smooth p).coordinateDeriv [j])).comp
        contDiff_snd).smul
        ((hbl_smooth l).comp (contDiff_fst.prodMk ((hη_smooth p).comp contDiff_snd)))
    rw [hstep, mixedDeriv_finsetSum Finset.univ _ (fun l _ ↦ hsm_l l), Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ hCl l p x ζ)

/-- Uniform `S⁰_{0,0}` pullback bounds for `(x, ζ) ↦ b (x + τ p ζ, η p ζ)` where `b ∈ S⁰_{0,0}`,
`‖D^j (τ p) ζ‖ ≤ M_j W(p)` (`1 ≤ W(p)`), and `‖D^j (η p) ζ‖ ≤ M'_j`. -/
theorem exists_mixedDeriv_comp_shift_S00
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {S : Type*} {τ η : S → CoordinateSpace n → CoordinateSpace n} {W : S → ℝ}
    (hW : ∀ p, 1 ≤ W p)
    (hτ_smooth : ∀ p, ContDiff ℝ ∞ (τ p))
    (hη_smooth : ∀ p, ContDiff ℝ ∞ (η p))
    (hτ_deriv : ∀ j : ℕ, 1 ≤ j → ∃ M : ℝ, 0 ≤ M ∧ ∀ p ζ,
      ‖iteratedFDeriv ℝ j (τ p) ζ‖ ≤ M * W p)
    (hη_deriv : ∀ j : ℕ, 1 ≤ j → ∃ M : ℝ, 0 ≤ M ∧ ∀ p ζ,
      ‖iteratedFDeriv ℝ j (η p) ζ‖ ≤ M) :
    ∀ (k : ℕ) (α β : List (Fin n)), β.length = k →
      ∀ (b : CoordinateSpace n × CoordinateSpace n → A),
        ContDiff ℝ ∞ b →
        (∀ α' β' : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
          ‖mixedDeriv α' β' b x ξ‖ ≤ C) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ p x ζ,
          ‖mixedDeriv α β (fun q ↦ b (q.1 + τ p q.2, η p q.2)) x ζ‖ ≤
            C * W p ^ β.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro α β hlen b hb_smooth hb_bound
  rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
  · obtain ⟨C, hC0, hC⟩ := hb_bound α []
    refine ⟨C, hC0, fun p x ζ ↦ ?_⟩
    have hEq : mixedDeriv α [] (fun q ↦ b (q.1 + τ p q.2, η p q.2)) x ζ =
        mixedDeriv α [] b (x + τ p ζ) (η p ζ) := by
      simp only [mixedDeriv_def, coordinateDeriv_nil]
      exact coordinateDeriv_comp_add_left α (fun y ↦ b (y, η p ζ)) (τ p ζ) x
    rw [hEq, List.length_nil, pow_zero, mul_one]
    exact hC (x + τ p ζ) (η p ζ)
  · have hβ'lt : β'.length < k := by rw [← hlen]; simp
    let bx : Fin n → CoordinateSpace n × CoordinateSpace n → A :=
      fun l q ↦ coordinateDeriv [l] (fun y ↦ b (y, q.2)) q.1
    let bξ : Fin n → CoordinateSpace n × CoordinateSpace n → A :=
      fun l q ↦ coordinateDeriv [l] (fun ξ ↦ b (q.1, ξ)) q.2
    have hbx_smooth : ∀ l, ContDiff ℝ ∞ (bx l) := fun l ↦ hb_smooth.coordinateDeriv_fst [l]
    have hbξ_smooth : ∀ l, ContDiff ℝ ∞ (bξ l) := fun l ↦ hb_smooth.coordinateDeriv_snd [l]
    have hbx_bound : ∀ l (α' γ : List (Fin n)), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
        ‖mixedDeriv α' γ (bx l) x ξ‖ ≤ C := by
      intro l α' γ
      obtain ⟨C, hC0, hC⟩ := hb_bound (α' ++ [l]) γ
      refine ⟨C, hC0, fun x ξ ↦ ?_⟩
      have hEq : mixedDeriv α' γ (bx l) x ξ = mixedDeriv (α' ++ [l]) γ b x ξ := by
        rw [mixedDeriv_eq_coordinateDeriv_snd (hbx_smooth l),
          mixedDeriv_eq_coordinateDeriv_snd hb_smooth]
        simp only [bx, coordinateDeriv_append]
      rw [hEq]; exact hC x ξ
    have hbξ_bound : ∀ l (α' γ : List (Fin n)), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
        ‖mixedDeriv α' γ (bξ l) x ξ‖ ≤ C := by
      intro l α' γ
      obtain ⟨C, hC0, hC⟩ := hb_bound α' (γ ++ [l])
      refine ⟨C, hC0, fun x ξ ↦ ?_⟩
      have hEq : mixedDeriv α' γ (bξ l) x ξ = mixedDeriv α' (γ ++ [l]) b x ξ := by
        simp [mixedDeriv_def, bξ, coordinateDeriv_append]
      rw [hEq]; exact hC x ξ
    have hchain (p : S) (q : CoordinateSpace n × CoordinateSpace n) :
        coordinateDeriv [j] (fun ξ ↦ b (q.1 + τ p ξ, η p ξ)) q.2 =
          (∑ l : Fin n, (coordinateDeriv [j] (τ p) q.2 l) • bx l (q.1 + τ p q.2, η p q.2)) +
          (∑ l : Fin n, (coordinateDeriv [j] (η p) q.2 l) • bξ l (q.1 + τ p q.2, η p q.2)) := by
      have hdiff_b : DifferentiableAt ℝ b (q.1 + τ p q.2, η p q.2) :=
        hb_smooth.differentiable (by simp) _
      have hdiff_τ : DifferentiableAt ℝ (τ p) q.2 := (hτ_smooth p).differentiable (by simp) _
      have hdiff_η : DifferentiableAt ℝ (η p) q.2 := (hη_smooth p).differentiable (by simp) _
      have hcomp : HasFDerivAt (fun ξ ↦ b (q.1 + τ p ξ, η p ξ))
          ((fderiv ℝ b (q.1 + τ p q.2, η p q.2)).comp
            ((fderiv ℝ (τ p) q.2).prod (fderiv ℝ (η p) q.2))) q.2 :=
        hdiff_b.hasFDerivAt.comp q.2
          (((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).add hdiff_τ.hasFDerivAt).congr_fderiv (by simp)
            |>.prodMk hdiff_η.hasFDerivAt)
      rw [coordinateDeriv_cons, coordinateDeriv_nil, hcomp.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderiv_apply_eq_sum_coordinateDeriv hdiff_b]
      simp [bx, bξ, coordinateDeriv_cons]
    have hterm_smul : ∀ (g : S → CoordinateSpace n → ℝ)
        (c : CoordinateSpace n × CoordinateSpace n → A)
        (hg_sm : ∀ p, ContDiff ℝ ∞ (g p))
        (hg_bd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ζ, ‖iteratedFDeriv ℝ i (g p) ζ‖ ≤ M * W p)
        (hc_sm : ContDiff ℝ ∞ c)
        (hc_bd : ∀ α' γ : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ‖mixedDeriv α' γ c x ξ‖ ≤ C),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ p x ζ,
          ‖mixedDeriv α β' (fun q ↦ g p q.2 • c (q.1 + τ p q.2, η p q.2)) x ζ‖ ≤
            C * W p ^ (β' ++ [j]).length := by
      intro g c hg_sm hg_bd hc_sm hc_bd
      choose M hM0 hM using hg_bd
      have hsub : ∀ (i : ℕ) (w : Fin (β'.length - i) → Fin n),
          ∃ D : ℝ, 0 ≤ D ∧ ∀ p x ζ,
            ‖mixedDeriv α (List.ofFn w) (fun q ↦ c (q.1 + τ p q.2, η p q.2)) x ζ‖ ≤
              D * W p ^ (β'.length - i) := by
        intro i w
        have hlt : (List.ofFn w).length < k := by
          rw [List.length_ofFn]; exact (Nat.sub_le _ _).trans_lt hβ'lt
        simpa [List.length_ofFn] using
          ih (List.ofFn w).length hlt α (List.ofFn w) rfl c hc_sm hc_bd
      choose D hD0 hD using hsub
      refine ⟨∑ i ∈ Finset.range (β'.length + 1),
          (β'.length.choose i : ℝ) * M i * ∑ w : Fin (β'.length - i) → Fin n, D i w,
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 i))
          (Finset.sum_nonneg fun w _ ↦ hD0 i w),
        fun p x ζ ↦ ?_⟩
      have hc_p : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
          c (q.1 + τ p q.2, η p q.2)) :=
        hc_sm.comp ((contDiff_fst.add ((hτ_smooth p).comp contDiff_snd)).prodMk
          ((hη_smooth p).comp contDiff_snd))
      refine (norm_mixedDeriv_comp_snd_smul_le (hg_sm p) hc_p α β' x ζ).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hWp : 0 ≤ W p := zero_le_one.trans (hW p)
      have hsum_w : ∑ w : Fin (β'.length - i) → Fin n,
            ‖mixedDeriv α (List.ofFn w) (fun q ↦ c (q.1 + τ p q.2, η p q.2)) x ζ‖ ≤
          (∑ w : Fin (β'.length - i) → Fin n, D i w) * W p ^ (β'.length - i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun w _ ↦ hD i w p x ζ
      have hWpow : W p * W p ^ (β'.length - i) ≤ W p ^ (β' ++ [j]).length := by
        rw [← pow_succ', List.length_append, List.length_singleton]
        exact pow_le_pow_right₀ (hW p) (Nat.succ_le_succ (Nat.sub_le _ _))
      have hM0i : 0 ≤ M i := hM0 i
      calc (β'.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g p) ζ‖ *
              ∑ w : Fin (β'.length - i) → Fin n,
                ‖mixedDeriv α (List.ofFn w) (fun q ↦ c (q.1 + τ p q.2, η p q.2)) x ζ‖
          ≤ (β'.length.choose i : ℝ) * (M i * W p) *
              ((∑ w : Fin (β'.length - i) → Fin n, D i w) * W p ^ (β'.length - i)) := by
            have := hM i p ζ
            gcongr
        _ = (β'.length.choose i : ℝ) * M i * (∑ w : Fin (β'.length - i) → Fin n, D i w) *
              (W p * W p ^ (β'.length - i)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hWpow
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM0i)
              (Finset.sum_nonneg fun w _ ↦ hD0 i w))
    have htx : ∀ l : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ p x ζ,
        ‖mixedDeriv α β' (fun q ↦
            (coordinateDeriv [j] (τ p) q.2 l) • bx l (q.1 + τ p q.2, η p q.2)) x ζ‖ ≤
          C * W p ^ (β' ++ [j]).length := fun l ↦
      hterm_smul (fun p y ↦ coordinateDeriv [j] (τ p) y l) (bx l)
        (fun p ↦ (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp ((hτ_smooth p).coordinateDeriv [j]))
        (fun i ↦ by
          obtain ⟨M, hM0, hM⟩ := hτ_deriv (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
          exact ⟨M, hM0, fun p ζ ↦
            (norm_iteratedFDeriv_coordinateDeriv_apply_le (hτ_smooth p) j l i ζ).trans (hM p ζ)⟩)
        (hbx_smooth l) (hbx_bound l)
    have htξ : ∀ l : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ p x ζ,
        ‖mixedDeriv α β' (fun q ↦
            (coordinateDeriv [j] (η p) q.2 l) • bξ l (q.1 + τ p q.2, η p q.2)) x ζ‖ ≤
          C * W p ^ (β' ++ [j]).length := fun l ↦
      hterm_smul (fun p y ↦ coordinateDeriv [j] (η p) y l) (bξ l)
        (fun p ↦ (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp ((hη_smooth p).coordinateDeriv [j]))
        (fun i ↦ by
          obtain ⟨M, hM0, hM⟩ := hη_deriv (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
          exact ⟨M, hM0, fun p ζ ↦
            (norm_iteratedFDeriv_coordinateDeriv_apply_le (hη_smooth p) j l i ζ).trans
              ((hM p ζ).trans (le_mul_of_one_le_right hM0 (hW p)))⟩)
        (hbξ_smooth l) (hbξ_bound l)
    choose Cx hCx0 hCx using htx
    choose Cξ hCξ0 hCξ using htξ
    refine ⟨(∑ l : Fin n, Cx l) + (∑ l : Fin n, Cξ l),
      add_nonneg (Finset.sum_nonneg fun l _ ↦ hCx0 l) (Finset.sum_nonneg fun l _ ↦ hCξ0 l),
      fun p x ζ ↦ ?_⟩
    have hstep : mixedDeriv α (β' ++ [j]) (fun q ↦ b (q.1 + τ p q.2, η p q.2)) x ζ =
        mixedDeriv α β' (fun q ↦
          (∑ l : Fin n, (coordinateDeriv [j] (τ p) q.2 l) • bx l (q.1 + τ p q.2, η p q.2)) +
          (∑ l : Fin n, (coordinateDeriv [j] (η p) q.2 l) •
            bξ l (q.1 + τ p q.2, η p q.2))) x ζ := by
      simp only [mixedDeriv_def, coordinateDeriv_append]
      congr 1; funext y; congr 1; funext ξ; exact hchain p (y, ξ)
    have hsm_x (l : Fin n) : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
        (coordinateDeriv [j] (τ p) q.2 l) • bx l (q.1 + τ p q.2, η p q.2)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp ((hτ_smooth p).coordinateDeriv [j])).comp
        contDiff_snd).smul
        ((hbx_smooth l).comp ((contDiff_fst.add ((hτ_smooth p).comp contDiff_snd)).prodMk
          ((hη_smooth p).comp contDiff_snd)))
    have hsm_ξ (l : Fin n) : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
        (coordinateDeriv [j] (η p) q.2 l) • bξ l (q.1 + τ p q.2, η p q.2)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp ((hη_smooth p).coordinateDeriv [j])).comp
        contDiff_snd).smul
        ((hbξ_smooth l).comp ((contDiff_fst.add ((hτ_smooth p).comp contDiff_snd)).prodMk
          ((hη_smooth p).comp contDiff_snd)))
    let fx : CoordinateSpace n × CoordinateSpace n → A := fun q ↦
      ∑ l : Fin n, (coordinateDeriv [j] (τ p) q.2 l) • bx l (q.1 + τ p q.2, η p q.2)
    let fξ : CoordinateSpace n × CoordinateSpace n → A := fun q ↦
      ∑ l : Fin n, (coordinateDeriv [j] (η p) q.2 l) • bξ l (q.1 + τ p q.2, η p q.2)
    have hadd := mixedDeriv_add (α := α) (β := β') (x := x) (ξ := ζ)
      (a := fx) (b := fξ) (ContDiff.sum fun l _ ↦ hsm_x l) (ContDiff.sum fun l _ ↦ hsm_ξ l)
    rw [hstep, show (fun q ↦ fx q + fξ q) = fx + fξ from rfl, hadd,
      mixedDeriv_finsetSum Finset.univ _ (fun l _ ↦ hsm_x l),
      mixedDeriv_finsetSum Finset.univ _ (fun l _ ↦ hsm_ξ l),
      add_mul, Finset.sum_mul, Finset.sum_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ hCx l p x ζ))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ hCξ l p x ζ)))

end UniformBounds

end TauCeti.Symbol
