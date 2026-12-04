module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceAreaCore1

@[expose] public section

namespace PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace ENNReal NNReal

/-!
# Gaussian Isoperimetric Surface Area of Convex Sets in ℝ^d

We define the inner `ε`-shrinking and upper Gaussian Minkowski perimeter of subsets of
`EuclideanSpace ℝ (Fin d)` under the standard Gaussian measure `stdGaussian`, and prove
Ball's / Nazarov's dimension-dependent bound `γ_d((∂A)^ε) ≤ 10 d^{1/4} ε` (and
`γ_d(A^ε \ A) ≤ 5 d^{1/4} ε`, `γ_d(A \ A^{-ε}) ≤ 5 d^{1/4} ε`,
`gaussianPerimeter A ≤ 5 d^{1/4}`) unconditionally for every convex set `A ⊆ ℝ^d`.
-/

private lemma polytope_radial_deriv_ineq {d m : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin d)} {t : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    (hnondeg : ∀ i j, u j = -u i → t i + t j ≠ 0) :
    (∑ i : Fin m with 0 < t i, t i * polytopeFacetArea u t i) -
      (∑ i : Fin m with t i < 0, (-t i) * polytopeFacetArea u t i) ≤
      ∫ x in halfspacePolytope u t, ((d : ℝ) - ‖x‖ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (stdGaussian _))
  set P := halfspacePolytope u t
  have hP_closed : IsClosed P := by
    have : P = ⋂ i : Fin m, {x | ⟪x, u i⟫_ℝ ≤ t i} := by
      ext x
      simp [P, halfspacePolytope]
    rw [this]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hP_meas : MeasurableSet P := hP_closed.measurableSet
  -- Sequence h_n = 1 / (n + 1) → 0⁺
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh_pos : ∀ n, 0 < h n := fun n => by positivity
  have hh_anti : Antitone h := fun a b hab =>
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hh_tendsto_zero : Tendsto h atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hh_tendsto : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_tendsto_zero
      (Eventually.of_forall hh_pos)
  -- Derivative of F(r) = μ.real {x | r⁻¹ • x ∈ P} at r = 1
  let F : ℝ → ℝ := fun r => μ.real {x | r⁻¹ • x ∈ P}
  have hF_deriv : HasDerivAt F (∫ x in P, ((d : ℝ) - ‖x‖ ^ 2) ∂μ) 1 :=
    hasDerivAt_stdGaussian_smul hP_meas
  have hF_tendsto_nhds :
      Tendsto (fun s : ℝ => (F (1 + s) - F 1) / s) (𝓝[>] 0)
        (𝓝 (∫ x in P, ((d : ℝ) - ‖x‖ ^ 2) ∂μ)) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hF_deriv
    have h2 := h1.mono_left
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx))
    refine h2.congr fun s => ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hF_tendsto :
      Tendsto (fun n => (F (1 + h n) - F 1) / h n) atTop
        (𝓝 (∫ x in P, ((d : ℝ) - ‖x‖ ^ 2) ∂μ)) :=
    hF_tendsto_nhds.comp hh_tendsto
  -- Scaled polytopes Ph n = {x | (1 + h n)⁻¹ • x ∈ P}
  let Ph : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n => {x | (1 + h n)⁻¹ • x ∈ P}
  have hPh_meas : ∀ n, MeasurableSet (Ph n) := fun n =>
    hP_meas.preimage (measurable_const_smul _)
  have hF_diff : ∀ n, F (1 + h n) - F 1 = μ.real (Ph n \ P) - μ.real (P \ Ph n) := fun n => by
    have hF1 : F 1 = μ.real P := by simp [F]
    rw [hF1]
    have hd1 : Disjoint (Ph n ∩ P) (Ph n \ P) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => hx2.2 hx1.2
    have hd2 : Disjoint (Ph n ∩ P) (P \ Ph n) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => hx2.2 hx1.1
    have h1 : μ.real (Ph n) = μ.real (Ph n ∩ P) + μ.real (Ph n \ P) := by
      rw [← measureReal_union hd1 ((hPh_meas n).diff hP_meas), Set.inter_union_sdiff]
    have h2 : μ.real P = μ.real (Ph n ∩ P) + μ.real (P \ Ph n) := by
      rw [← measureReal_union hd2 (hP_meas.diff (hPh_meas n))]
      congr 1; ext x; by_cases hx : x ∈ Ph n <;> simp [hx]
    change μ.real (Ph n) - μ.real P = _
    linarith
  -- Inner product bound ⟪u i, u j⟫ ≤ 1
  have h_inner_le : ∀ i j, ⟪u i, u j⟫_ℝ ≤ 1 := fun i j =>
    calc ⟪u i, u j⟫_ℝ ≤ |⟪u i, u j⟫_ℝ| := le_abs_self _
      _ ≤ ‖u i‖ * ‖u j‖ := abs_real_inner_le_norm (u i) (u j)
      _ = 1 := by rw [hu i, hu j, mul_one]
  -- Lower bound sets G i n and R i n for 0 < t i
  let G : (i : Fin m) → ℕ → Set (ℝ ∙ u i)ᗮ := fun i n =>
    {y : (ℝ ∙ u i)ᗮ | ∀ j, j ≠ i → ⟪t i • u i + (y : _), u j⟫_ℝ < t j - h n * (t i + |t j|)}
  let R : Fin m → ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun i n =>
    orthSplit (u i) ⁻¹' (Set.Ioc (t i) ((1 + h n) * t i) ×ˢ G i n)
  have hG_meas : ∀ i n, MeasurableSet (G i n) := fun i n => by
    have hopen : IsOpen (G i n) := by
      have : G i n = ⋂ (j : Fin m) (_ : j ≠ i), {y : (ℝ ∙ u i)ᗮ |
          ⟪t i • u i + (y : _), u j⟫_ℝ < t j - h n * (t i + |t j|)} := by
        ext y; simp [G]
      rw [this]
      exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_lt ((continuous_const.add continuous_subtype_val).inner continuous_const)
          continuous_const
    exact hopen.measurableSet
  have hR_meas : ∀ i n, MeasurableSet (R i n) := fun i n =>
    (measurableSet_Ioc.prod (hG_meas i n)).preimage (measurePreserving_orthSplit (hu i)).measurable
  have hR_measure : ∀ i n, μ.real (R i n) =
      (gaussianReal 0 1).real (Set.Ioc (t i) ((1 + h n) * t i)) *
        (stdGaussian (ℝ ∙ u i)ᗮ).real (G i n) := fun i n => by
    have hmp := measurePreserving_orthSplit (hu i)
    rw [← measureReal_prod_prod, ← hmp.measureReal_preimage
      (measurableSet_Ioc.prod (hG_meas i n)).nullMeasurableSet]
  -- Upper bound sets K i n and S i n for t i < 0
  let K : (i : Fin m) → ℕ → Set (ℝ ∙ u i)ᗮ := fun i n =>
    {y : (ℝ ∙ u i)ᗮ | ∀ j, ⟪t i • u i + (y : _), u j⟫_ℝ ≤ t j - h n * t i}
  let S : Fin m → ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun i n =>
    orthSplit (u i) ⁻¹' (Set.Ioc ((1 + h n) * t i) (t i) ×ˢ K i n)
  have hK_meas : ∀ i n, MeasurableSet (K i n) := fun i n => by
    have hclosed : IsClosed (K i n) := by
      have : K i n = ⋂ j : Fin m, {y : (ℝ ∙ u i)ᗮ |
          ⟪t i • u i + (y : _), u j⟫_ℝ ≤ t j - h n * t i} := by
        ext y; simp [K]
      rw [this]
      exact isClosed_iInter fun j =>
        isClosed_le ((continuous_const.add continuous_subtype_val).inner continuous_const)
          continuous_const
    exact hclosed.measurableSet
  have hS_measure : ∀ i n, μ.real (S i n) =
      (gaussianReal 0 1).real (Set.Ioc ((1 + h n) * t i) (t i)) *
        (stdGaussian (ℝ ∙ u i)ᗮ).real (K i n) := fun i n => by
    have hmp := measurePreserving_orthSplit (hu i)
    rw [← measureReal_prod_prod, ← hmp.measureReal_preimage
      (measurableSet_Ioc.prod (hK_meas i n)).nullMeasurableSet]
  -- Inclusion R i n ⊆ polytopeNormalTube u t i ∩ (Ph n \ P) for 0 < t i
  have hR_sub_tube : ∀ i, 0 < t i → ∀ n, R i n ⊆ polytopeNormalTube u t i := fun i hti n x hx => by
    simp only [R, G, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_ofPred_eq,
        orthSplit] at hx
    rcases hx with ⟨⟨hτ1, _⟩, hy⟩
    refine ⟨hτ1, fun j hji => ?_⟩
    have h1 := hy j hji
    have h2 : 0 < h n * (t i + |t j|) := mul_pos (hh_pos n) (by linarith [abs_nonneg (t j)])
    linarith
  have hR_sub_diff : ∀ i, 0 < t i → ∀ n, R i n ⊆ Ph n \ P := fun i hti n x hx => by
    simp only [R, G, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_ofPred_eq,
        orthSplit] at hx
    rcases hx with ⟨⟨hτ1, hτ2⟩, hy⟩
    refine ⟨?_, ?_⟩
    · intro j
      rw [inner_smul_left, RCLike.conj_to_real]
      have hpos : 0 < 1 + h n := by linarith [hh_pos n]
      rw [inv_mul_le_iff₀ hpos]
      by_cases hji : j = i
      · subst hji; exact hτ2
      · have hdecomp := eq_inner_smul_add_orthProj (hu i) x
        have hxj : ⟪x, u j⟫_ℝ =
            ⟪t i • u i + ((ℝ ∙ u i)ᗮ.orthogonalProjectionOnto x : _), u j⟫_ℝ +
              (⟪x, u i⟫_ℝ - t i) * ⟪u i, u j⟫_ℝ := by
          conv_lhs => rw [hdecomp]
          have : ⟪x, u i⟫_ℝ • u i + ((ℝ ∙ u i)ᗮ.orthogonalProjectionOnto x : _) =
              (t i • u i + ((ℝ ∙ u i)ᗮ.orthogonalProjectionOnto x : _)) +
              (⟪x, u i⟫_ℝ - t i) • u i := by
            rw [sub_smul]; abel
          rw [this, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        rw [hxj]
        have h1 := hy j hji
        have h2 : (⟪x, u i⟫_ℝ - t i) * ⟪u i, u j⟫_ℝ ≤ (⟪x, u i⟫_ℝ - t i) * 1 :=
          mul_le_mul_of_nonneg_left (h_inner_le i j) (by linarith)
        have h3 : -|t j| ≤ t j := neg_abs_le (t j)
        nlinarith [hh_pos n]
    · intro hxP
      have := hxP i
      linarith
  -- Lower bound on μ.real (Ph n \ P)
  have h_lower : ∀ n, ∑ i with 0 < t i, μ.real (R i n) ≤ μ.real (Ph n \ P) := fun n => by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter fun i : Fin m => 0 < t i))
        (fun i => R i n) := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact (pairwise_disjoint_polytopeNormalTube hu hij).mono
        (hR_sub_tube i hi n) (hR_sub_tube j hj n)
    rw [← measureReal_biUnion_finset hdisj (fun i _ => hR_meas i n)]
    refine measureReal_mono ?_ (measure_ne_top μ _)
    refine Set.iUnion₂_subset fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hR_sub_diff i hi n
  -- Upper bound on μ.real (P \ Ph n)
  have h_upper : ∀ n, μ.real (P \ Ph n) ≤ ∑ i with t i < 0, μ.real (S i n) := fun n => by
    calc μ.real (P \ Ph n)
        ≤ μ.real (⋃ i ∈ Finset.univ.filter (fun i : Fin m => t i < 0), S i n) := by
          refine measureReal_mono (fun x ⟨hxP, hxPh⟩ => ?_) (measure_ne_top μ _)
          simp only [Ph, Set.mem_ofPred_eq, P, halfspacePolytope, not_forall, not_le] at hxPh
          rcases hxPh with ⟨i, hi⟩
          rw [inner_smul_left, RCLike.conj_to_real] at hi
          have hpos : 0 < 1 + h n := by linarith [hh_pos n]
          have hgt : (1 + h n) * t i < ⟪x, u i⟫_ℝ := (lt_inv_mul_iff₀ hpos).mp hi
          have hle : ⟪x, u i⟫_ℝ ≤ t i := hxP i
          have hti : t i < 0 := by nlinarith [hh_pos n]
          refine Set.mem_biUnion (by simp [hti]) ⟨⟨hgt, hle⟩, fun j => ?_⟩
          dsimp only [orthSplit]
          have hdecomp := eq_inner_smul_add_orthProj (hu i) x
          have hxj : ⟪t i • u i + ((ℝ ∙ u i)ᗮ.orthogonalProjectionOnto x : _), u j⟫_ℝ =
              ⟪x, u j⟫_ℝ + (t i - ⟪x, u i⟫_ℝ) * ⟪u i, u j⟫_ℝ := by
            conv_rhs => lhs; rw [hdecomp]
            have : t i • u i + ((ℝ ∙ u i)ᗮ.orthogonalProjectionOnto x : _) =
                (⟪x, u i⟫_ℝ • u i + ((ℝ ∙ u i)ᗮ.orthogonalProjectionOnto x : _)) +
                (t i - ⟪x, u i⟫_ℝ) • u i := by
              rw [sub_smul]; abel
            rw [this, inner_add_left, inner_smul_left, RCLike.conj_to_real]
          rw [hxj]
          have h1 : ⟪x, u j⟫_ℝ ≤ t j := hxP j
          have h2 : (t i - ⟪x, u i⟫_ℝ) * ⟪u i, u j⟫_ℝ ≤ (t i - ⟪x, u i⟫_ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (h_inner_le i j) (by linarith)
          linarith
      _ ≤ ∑ i with t i < 0, μ.real (S i n) := measureReal_biUnion_finset_le _ _
  -- Limits of R i n / h n for 0 < t i
  have hR_lim : ∀ i, 0 < t i →
      Tendsto (fun n => μ.real (R i n) / h n) atTop (𝓝 (t i * polytopeFacetArea u t i)) := by
    intro i hti
    have h1 : Tendsto (fun n => (gaussianReal 0 1).real (Set.Ioc (t i) ((1 + h n) * t i)) / h n)
        atTop (𝓝 (t i * gaussianPDFReal 0 1 (t i))) := by
      have := (tendsto_gaussianReal_Ioc_right_div (t i) (t i) hti).comp hh_tendsto
      refine this.congr fun n => ?_
      dsimp only [Function.comp_apply]
      rw [show t i + t i * h n = (1 + h n) * t i by ring]
    have hG_mono : Monotone (G i) := fun a b hab y hy j hji => by
      have h1 := hy j hji
      have h2 : h b ≤ h a := hh_anti hab
      have h3 : 0 ≤ t i + |t j| := by linarith [abs_nonneg (t j)]
      nlinarith
    have hG_union : (⋃ n, G i n) = polytopeOpenFacet u t i := by
      ext y
      simp only [Set.mem_iUnion, G, polytopeOpenFacet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩ j hji
        have := hn j hji
        have hpos : 0 < h n * (t i + |t j|) :=
          mul_pos (hh_pos n) (by linarith [abs_nonneg (t j)])
        linarith
      · intro hy
        have h_ev : ∀ j : Fin m, ∀ᶠ n in atTop,
            j ≠ i → ⟪t i • u i + (y : _), u j⟫_ℝ < t j - h n * (t i + |t j|) := fun j => by
          by_cases hji : j ≠ i
          · have hlim : Tendsto (fun n => t j - h n * (t i + |t j|)) atTop (𝓝 (t j)) := by
              simpa using tendsto_const_nhds.sub (hh_tendsto_zero.mul_const (t i + |t j|))
            filter_upwards [hlim.eventually (Ioi_mem_nhds (hy j hji))] with n hn _
            exact hn
          · exact Eventually.of_forall fun _ h => (hji h).elim
        have h_all : ∀ᶠ n in atTop, ∀ j : Fin m,
            j ≠ i → ⟪t i • u i + (y : _), u j⟫_ℝ < t j - h n * (t i + |t j|) :=
          eventually_all.mpr h_ev
        exact h_all.exists
    have hG_lim : Tendsto (fun n => (stdGaussian (ℝ ∙ u i)ᗮ).real (G i n)) atTop
        (𝓝 ((stdGaussian (ℝ ∙ u i)ᗮ).real (polytopeFacet u t i))) := by
      rw [stdGaussian_real_polytopeFacet_eq_openFacet hu hinj hnondeg i, ← hG_union]
      have h_enn := tendsto_measure_iUnion_atTop (μ := stdGaussian (ℝ ∙ u i)ᗮ) hG_mono
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h_enn
    have hprod := h1.mul hG_lim
    refine hprod.congr' (Eventually.of_forall fun n => ?_) |> fun h' => by
      simpa [polytopeFacetArea, mul_assoc] using h'
    rw [hR_measure i n, mul_div_right_comm]
  -- Limits of S i n / h n for t i < 0
  have hS_lim : ∀ i, t i < 0 →
      Tendsto (fun n => μ.real (S i n) / h n) atTop (𝓝 ((-t i) * polytopeFacetArea u t i)) := by
    intro i hti
    have h1 : Tendsto (fun n => (gaussianReal 0 1).real (Set.Ioc ((1 + h n) * t i) (t i)) / h n)
        atTop (𝓝 ((-t i) * gaussianPDFReal 0 1 (t i))) := by
      have := (tendsto_gaussianReal_Ioc_left_div (t i) (-t i) (by linarith)).comp hh_tendsto
      refine this.congr fun n => ?_
      dsimp only [Function.comp_apply]
      rw [show t i - (-t i) * h n = (1 + h n) * t i by ring]
    have hK_anti : Antitone (K i) := fun a b hab y hy j => by
      have h1 := hy j
      have h2 : h b ≤ h a := hh_anti hab
      nlinarith
    have hK_inter : (⋂ n, K i n) = polytopeFacet u t i := by
      ext y
      simp only [Set.mem_iInter, K, polytopeFacet, halfspacePolytope, Set.mem_ofPred_eq]
      constructor
      · intro hy j
        have hlim : Tendsto (fun n => t j - h n * t i) atTop (𝓝 (t j)) := by
          simpa using tendsto_const_nhds.sub (hh_tendsto_zero.mul_const (t i))
        exact ge_of_tendsto hlim (Eventually.of_forall fun n => hy n j)
      · intro hy n j
        have := hy j
        nlinarith [hh_pos n]
    have hK_lim : Tendsto (fun n => (stdGaussian (ℝ ∙ u i)ᗮ).real (K i n)) atTop
        (𝓝 ((stdGaussian (ℝ ∙ u i)ᗮ).real (polytopeFacet u t i))) := by
      rw [← hK_inter]
      have h_enn := tendsto_measure_iInter_atTop (μ := stdGaussian (ℝ ∙ u i)ᗮ)
        (fun n => (hK_meas i n).nullMeasurableSet) hK_anti ⟨0, measure_ne_top _ _⟩
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h_enn
    have hprod := h1.mul hK_lim
    refine hprod.congr' (Eventually.of_forall fun n => ?_) |> fun h' => by
      simpa [polytopeFacetArea, mul_assoc] using h'
    rw [hS_measure i n, mul_div_right_comm]
  -- Combine limits via le_of_tendsto_of_tendsto
  have hsum_lim : ∀ (s : Finset (Fin m)) (f : Fin m → ℕ → ℝ) (L : Fin m → ℝ),
      (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) →
      Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := fun s f L hf => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))
  have hLHS_lim :
      Tendsto (fun n =>
        (∑ i with 0 < t i, μ.real (R i n) / h n) - (∑ i with t i < 0, μ.real (S i n) / h n))
        atTop
        (𝓝 ((∑ i with 0 < t i, t i * polytopeFacetArea u t i) -
          (∑ i with t i < 0, (-t i) * polytopeFacetArea u t i))) := by
    refine (hsum_lim _ _ _ fun i hi => ?_).sub (hsum_lim _ _ _ fun i hi => ?_)
    · exact hR_lim i (Finset.mem_filter.mp hi).2
    · exact hS_lim i (Finset.mem_filter.mp hi).2
  refine le_of_tendsto_of_tendsto hLHS_lim hF_tendsto (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [hF_diff n, sub_div, ← Finset.sum_div, ← Finset.sum_div]
  have hpos := hh_pos n
  exact sub_le_sub (div_le_div_of_nonneg_right (h_lower n) hpos.le)
    (div_le_div_of_nonneg_right (h_upper n) hpos.le)

/-- Ball–Nazarov Gaussian surface area bound for nondegenerate half-space polytopes. -/
theorem polytopeSurfaceArea_le {d m : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    (hnondeg : ∀ i j, u j = -u i → t i + t j ≠ 0) :
    polytopeSurfaceArea u t ≤ 5 * (d : ℝ) ^ (1 / 4 : ℝ) := by
  by_cases hd : d = 0
  · subst hd
    have hempty : IsEmpty (Fin m) := ⟨fun i => by
      have h0 : u i = 0 := Subsingleton.elim _ _
      have h1 := hu i
      simp [h0] at h1⟩
    simp [polytopeSurfaceArea]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  set M : ℝ := (d : ℝ) ^ (1 / 4 : ℝ) with hM_def
  have hM_ge_one : 1 ≤ M := Real.one_le_rpow hd_ge_one (by norm_num)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
  -- Step 1: Each normal tube is measurable (in fact open) and their measures sum to ≤ 1
  have htube_meas : ∀ i : Fin m, MeasurableSet (polytopeNormalTube u t i) := by
    intro i
    have hopen_facet : IsOpen (polytopeOpenFacet u t i) := by
      have h_eq : polytopeOpenFacet u t i =
          ⋂ j ∈ (Finset.univ.erase i),
            {y : (ℝ ∙ u i)ᗮ | ⟪t i • u i + (y : _), u j⟫_ℝ < t j} := by
        ext y
        simp [polytopeOpenFacet]
      rw [h_eq]
      exact isOpen_biInter_finset fun j _ =>
        isOpen_lt ((continuous_const.add continuous_subtype_val).inner continuous_const)
          continuous_const
    have hopen_tube : IsOpen (polytopeNormalTube u t i) := by
      change IsOpen ({x | t i < ⟪x, u i⟫_ℝ} ∩
        ((ℝ ∙ u i)ᗮ.orthogonalProjectionOnto ⁻¹' polytopeOpenFacet u t i))
      exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
        (hopen_facet.preimage (ℝ ∙ u i)ᗮ.orthogonalProjectionOnto.continuous)
    exact hopen_tube.measurableSet
  have hsum_tubes :
      ∑ i : Fin m, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (polytopeNormalTube u t i) ≤ 1
          := by
    have hdisj :
        Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) (polytopeNormalTube u t) :=
      fun i _ j _ hij => pairwise_disjoint_polytopeNormalTube hu hij
    rw [← measureReal_biUnion_finset hdisj (fun i _ => htube_meas i)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have htube_eq : ∀ i : Fin m,
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (polytopeNormalTube u t i) =
        (gaussianReal 0 1).real (Set.Ioi (t i)) *
          (stdGaussian (ℝ ∙ u i)ᗮ).real (polytopeFacet u t i) := by
    intro i
    rw [stdGaussian_real_polytopeNormalTube hu i,
      stdGaussian_real_polytopeFacet_eq_openFacet hu hinj hnondeg i]
  have harea_nonneg : ∀ i : Fin m, 0 ≤ polytopeFacetArea u t i := fun i =>
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) measureReal_nonneg
  -- Step 2: Bound the sum over t i ≤ M by M + 1
  have hsum_le : ∑ i : Fin m with t i ≤ M, polytopeFacetArea u t i ≤ M + 1 := by
    calc ∑ i : Fin m with t i ≤ M, polytopeFacetArea u t i
        ≤ ∑ i : Fin m with t i ≤ M,
            (M + 1) * (stdGaussian (EuclideanSpace ℝ (Fin d))).real (polytopeNormalTube u t i) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [polytopeFacetArea, htube_eq i, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (gaussianPDFReal_le_tail_of_le hM_nonneg hi.2)
            measureReal_nonneg
      _ = (M + 1) * ∑ i : Fin m with t i ≤ M,
            (stdGaussian (EuclideanSpace ℝ (Fin d))).real (polytopeNormalTube u t i) := by
          rw [← Finset.mul_sum]
      _ ≤ (M + 1) * ∑ i : Fin m,
            (stdGaussian (EuclideanSpace ℝ (Fin d))).real (polytopeNormalTube u t i) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => measureReal_nonneg)
      _ ≤ (M + 1) * 1 := mul_le_mul_of_nonneg_left hsum_tubes (by linarith)
      _ = M + 1 := mul_one _
  -- Step 3: Bound the negative-t weighted sum by 1
  have hsum_neg : ∑ i : Fin m with t i < 0, (-t i) * polytopeFacetArea u t i ≤ 1 := by
    calc ∑ i : Fin m with t i < 0, (-t i) * polytopeFacetArea u t i
        ≤ ∑ i : Fin m with t i < 0,
            (stdGaussian (EuclideanSpace ℝ (Fin d))).real (polytopeNormalTube u t i) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [polytopeFacetArea, htube_eq i, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (neg_mul_gaussianPDFReal_le_tail (le_of_lt hi.2))
            measureReal_nonneg
      _ ≤ ∑ i : Fin m, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (polytopeNormalTube u t i) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => measureReal_nonneg)
      _ ≤ 1 := hsum_tubes
  -- Step 4: Bound the radial integral by √(2d)
  have hint_norm_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hcoord : ∀ k : Fin d,
        Integrable (fun x : EuclideanSpace ℝ (Fin d) => (x k) ^ 2)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun k =>
      (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace.proj k) 2 (by norm_num)).integrable_sq
    have hsum_int : ∀ s : Finset (Fin d),
        Integrable (fun x : EuclideanSpace ℝ (Fin d) => ∑ k ∈ s, (x k) ^ 2)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        exact (hcoord a).add ih
    refine (hsum_int Finset.univ).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hint_sub : Integrable (fun x : EuclideanSpace ℝ (Fin d) => (d : ℝ) - ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_const (d : ℝ)).sub hint_norm_sq
  have hrad_int_le :
      ∫ x in halfspacePolytope u t, ((d : ℝ) - ‖x‖ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ Real.sqrt (2 * d) := by
    calc ∫ x in halfspacePolytope u t, ((d : ℝ) - ‖x‖ ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))
        ≤ ∫ x in halfspacePolytope u t, |(d : ℝ) - ‖x‖ ^ 2|
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
          integral_mono hint_sub.integrableOn hint_sub.abs.integrableOn (fun x => le_abs_self _)
      _ ≤ ∫ x : EuclideanSpace ℝ (Fin d), |(d : ℝ) - ‖x‖ ^ 2|
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
          setIntegral_le_integral hint_sub.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      _ ≤ Real.sqrt (2 * d) := integral_abs_sub_norm_sq_stdGaussian_le d
  -- Step 5: Bound the sum over M < t i by (√(2d) + 1) / M
  have hsum_gt : ∑ i : Fin m with ¬ t i ≤ M, polytopeFacetArea u t i ≤
      (Real.sqrt (2 * d) + 1) / M := by
    rw [le_div_iff₀ hM_pos]
    have hrad := polytope_radial_deriv_ineq hu hinj hnondeg
    calc (∑ i : Fin m with ¬ t i ≤ M, polytopeFacetArea u t i) * M
        = ∑ i : Fin m with ¬ t i ≤ M, M * polytopeFacetArea u t i := by
          rw [mul_comm, Finset.mul_sum]
      _ ≤ ∑ i : Fin m with ¬ t i ≤ M, t i * polytopeFacetArea u t i := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_filter, not_le] at hi
          exact mul_le_mul_of_nonneg_right (le_of_lt hi.2) (harea_nonneg i)
      _ ≤ ∑ i : Fin m with 0 < t i, t i * polytopeFacetArea u t i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨Finset.mem_univ i, lt_trans hM_pos (not_le.mp hi.2)⟩
          · intro i hi _
            rw [Finset.mem_filter] at hi
            exact mul_nonneg (le_of_lt hi.2) (harea_nonneg i)
      _ ≤ (∫ x in halfspacePolytope u t, ((d : ℝ) - ‖x‖ ^ 2)
            ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
            ∑ i : Fin m with t i < 0, (-t i) * polytopeFacetArea u t i := by linarith
      _ ≤ Real.sqrt (2 * d) + 1 := add_le_add hrad_int_le hsum_neg
  -- Step 6: Combine the two parts and simplify
  have hsqrt_le : Real.sqrt (2 * (d : ℝ)) ≤ 2 * M ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hM4 : M ^ 4 = (d : ℝ) := by
      rw [hM_def, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]
      norm_num
    nlinarith [hM4]
  have hdiv_le : (Real.sqrt (2 * (d : ℝ)) + 1) / M ≤ 2 * M + 1 := by
    rw [div_le_iff₀ hM_pos]
    nlinarith [hsqrt_le, hM_ge_one]
  calc polytopeSurfaceArea u t
      = (∑ i : Fin m with t i ≤ M, polytopeFacetArea u t i) +
          (∑ i : Fin m with ¬ t i ≤ M, polytopeFacetArea u t i) := by
        rw [polytopeSurfaceArea, Finset.sum_filter_add_sum_filter_not]
    _ ≤ (M + 1) + (Real.sqrt (2 * d) + 1) / M := add_le_add hsum_le hsum_gt
    _ ≤ (M + 1) + (2 * M + 1) := by linarith [hdiv_le]
    _ ≤ 5 * M := by linarith [hM_ge_one]

/-! ### Section 4: Lipschitz bound for parallel shifts of polytopes -/

private lemma continuous_stdGaussian_shiftedPolytope {d m : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (t : Fin m → ℝ) (hu : ∀ i, ‖u i‖ = 1) :
    Continuous (fun s : ℝ =>
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        (halfspacePolytope u (fun i => t i + s))) := by
  have hP_meas : ∀ s : ℝ, MeasurableSet (halfspacePolytope u (fun i => t i + s)) := by
    intro s
    have hEq : halfspacePolytope u (fun i => t i + s) =
        ⋂ i : Fin m, {x | ⟪x, u i⟫_ℝ ≤ t i + s} := by
      ext x
      simp [halfspacePolytope]
    rw [hEq]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [continuous_iff_continuousAt]
  intro s₀
  change Tendsto (fun s => (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      (halfspacePolytope u (fun i => t i + s))) (𝓝 s₀)
      (𝓝 ((stdGaussian (EuclideanSpace ℝ (Fin d))).real
        (halfspacePolytope u (fun i => t i + s₀))))
  simp_rw [← integral_indicator_one (hP_meas _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall fun s => (measurable_const.indicator (hP_meas s)).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun x => ?_)
    (integrable_const (1 : ℝ)) ?_
  · by_cases hx : x ∈ halfspacePolytope u (fun i => t i + s) <;> simp [hx]
  · have hnull : stdGaussian (EuclideanSpace ℝ (Fin d))
        (⋃ i : Fin m, {x | ⟪x, u i⟫_ℝ = t i + s₀}) = 0 :=
      measure_iUnion_null fun i => stdGaussian_hyperplane_eq_zero (hu i) (t i + s₀)
    have hae : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin d)),
        x ∉ ⋃ i : Fin m, {x | ⟪x, u i⟫_ℝ = t i + s₀} :=
      compl_mem_ae_iff.mpr hnull
    filter_upwards [hae] with x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hx
    refine tendsto_const_nhds.congr' ?_
    by_cases hmem : x ∈ halfspacePolytope u (fun i => t i + s₀)
    · have hlt : ∀ i : Fin m, ∀ᶠ s in 𝓝 s₀, ⟪x, u i⟫_ℝ < t i + s := fun i =>
        (continuous_const.add continuous_id).continuousAt.eventually
          (Ioi_mem_nhds (lt_of_le_of_ne (hmem i) (hx i)))
      filter_upwards [eventually_all.mpr hlt] with s hs
      have hmem' : x ∈ halfspacePolytope u (fun i => t i + s) := fun i => le_of_lt (hs i)
      simp [hmem, hmem']
    · simp only [halfspacePolytope, Set.mem_ofPred_eq, not_forall, not_le] at hmem
      rcases hmem with ⟨i, hi⟩
      have hgt : ∀ᶠ s in 𝓝 s₀, t i + s < ⟪x, u i⟫_ℝ :=
        (continuous_const.add continuous_id).continuousAt.eventually (Iio_mem_nhds hi)
      filter_upwards [hgt] with s hs
      have hmem₀ : x ∉ halfspacePolytope u (fun i => t i + s₀) := fun h => not_lt_of_ge (h i) hi
      have hmem' : x ∉ halfspacePolytope u (fun i => t i + s) := fun h => not_lt_of_ge (h i) hs
      simp [hmem₀, hmem']

private lemma dini_upper_shiftedPolytope {d m : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (t : Fin m → ℝ) (hu : ∀ i, ‖u i‖ = 1) (s : ℝ) :
    ∀ δ > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀,
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real
          (halfspacePolytope u (fun i => t i + (s + h))) -
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real
          (halfspacePolytope u (fun i => t i + s)) ≤
        (polytopeSurfaceArea u (fun i => t i + s) + δ) * h := by
  intro δ hδ
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := stdGaussian E
  let ts : Fin m → ℝ := fun i => t i + s
  have hP_meas : ∀ r : Fin m → ℝ, MeasurableSet (halfspacePolytope u r) := fun r => by
    have hclosed : IsClosed (halfspacePolytope u r) := by
      have heq : halfspacePolytope u r = ⋂ i : Fin m, {x : E | ⟪x, u i⟫_ℝ ≤ r i} := by
        ext x
        simp only [halfspacePolytope, Set.mem_iInter]
        rfl
      rw [heq]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_id.inner continuous_const) continuous_const
    exact hclosed.measurableSet
  -- Orthogonality decomposition: x = ⟪x, u i⟫ • u i + proj_{(ℝ ∙ u i)ᗮ} x
  have horth_decomp : ∀ (i : Fin m) (x : E),
      x = ⟪x, u i⟫_ℝ • u i + ((ℝ ∙ u i)ᗮ.orthogonalProjectionOnto x : E) := by
    intro i x
    set w : E := x - ⟪x, u i⟫_ℝ • u i
    have hw : w ∈ (ℝ ∙ u i)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp [w, inner_sub_left, inner_smul_left, hu i]
    have hu_orth : u i ∈ (ℝ ∙ u i)ᗮᗮ := by
      intro z hz
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hz
      exact hz
    have hproj : (ℝ ∙ u i)ᗮ.orthogonalProjectionOnto x = ⟨w, hw⟩ := by
      have hx : x = ⟪x, u i⟫_ℝ • u i + w := by simp [w]
      conv_lhs => rw [hx]
      rw [map_add, map_smul,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hu_orth,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw⟩]
      simp
    rw [hproj]
    simp [w]
  -- Enlarged facet F i h in (ℝ ∙ u i)ᗮ
  let F : ∀ i : Fin m, ℝ → Set (ℝ ∙ u i)ᗮ := fun i h =>
    {y : (ℝ ∙ u i)ᗮ | ∀ j : Fin m, ⟪ts i • u i + (y : E), u j⟫_ℝ ≤ ts j + 2 * h}
  have hF_meas : ∀ (i : Fin m) (h : ℝ), MeasurableSet (F i h) := fun i h => by
    have hclosed : IsClosed (F i h) := by
      have heq : F i h =
          ⋂ j : Fin m, {y : (ℝ ∙ u i)ᗮ | ⟪ts i • u i + (y : E), u j⟫_ℝ ≤ ts j + 2 * h} := by
        ext y; simp only [F, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [heq]
      exact isClosed_iInter fun j =>
        isClosed_le ((continuous_const.add continuous_subtype_val).inner continuous_const)
          continuous_const
    exact hclosed.measurableSet
  -- 1D Gaussian interval upper bound from continuity of gaussianPDFReal
  have hgauss_ioc : ∀ (a η : ℝ), 0 < η →
      ∃ h₁ > 0, ∀ h ∈ Set.Ioc 0 h₁,
        (gaussianReal 0 1).real (Set.Ioc a (a + h)) ≤ (gaussianPDFReal 0 1 a + η) * h := by
    intro a η hη
    have hcont : Continuous (gaussianPDFReal 0 1) := by
      rw [gaussianPDFReal_def]
      fun_prop
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := a)) η hη
    refine ⟨r / 2, half_pos hr, fun h hh => ?_⟩
    have hh0 : 0 < h := hh.1
    have hhr : h ≤ r / 2 := hh.2
    have hmeas_eq : (gaussianReal 0 1).real (Set.Ioc a (a + h)) =
        ∫ τ in Set.Ioc a (a + h), gaussianPDFReal 0 1 τ := by
      rw [Measure.real, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
      exact ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Ioc fun τ _ => gaussianPDFReal_nonneg 0 1 τ)
    rw [hmeas_eq]
    have hle : ∫ τ in Set.Ioc a (a + h), gaussianPDFReal 0 1 τ ≤
        ∫ _ in Set.Ioc a (a + h), (gaussianPDFReal 0 1 a + η) := by
      refine setIntegral_mono_on
        (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (integrableOn_const (by simp [Real.volume_Ioc]))
        measurableSet_Ioc fun τ hτ => ?_
      have hdist : dist τ a < r := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]
        linarith [hτ.2]
      have hlt := hball hdist
      rw [Real.dist_eq] at hlt
      linarith [(abs_lt.mp hlt).2]
    calc ∫ τ in Set.Ioc a (a + h), gaussianPDFReal 0 1 τ
        ≤ ∫ _ in Set.Ioc a (a + h), (gaussianPDFReal 0 1 a + η) := hle
      _ = volume.real (Set.Ioc a (a + h)) * (gaussianPDFReal 0 1 a + η) := by
          rw [setIntegral_const, smul_eq_mul]
      _ = (gaussianPDFReal 0 1 a + η) * h := by
          rw [Real.volume_real_Ioc_of_le (by linarith)]
          ring
  -- Continuity from above for F i h as h → 0⁺
  have hfacet_lim : ∀ (i : Fin m) (η : ℝ), 0 < η →
      ∃ h₂ > 0, ∀ h ∈ Set.Ioc 0 h₂,
        (stdGaussian (ℝ ∙ u i)ᗮ).real (F i h) ≤
          (stdGaussian (ℝ ∙ u i)ᗮ).real (polytopeFacet u ts i) + η := by
    intro i η hη
    let ν := stdGaussian (ℝ ∙ u i)ᗮ
    let A : ℕ → Set (ℝ ∙ u i)ᗮ := fun n => F i (1 / ((n : ℝ) + 1))
    have hanti : Antitone A := by
      intro n₁ n₂ hn y hy j
      have hle : (1 : ℝ) / ((n₂ : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith [hy j]
    have hinter : (⋂ n : ℕ, A n) = polytopeFacet u ts i := by
      ext y
      simp only [Set.mem_iInter, A, F, polytopeFacet, halfspacePolytope, Set.mem_ofPred_eq]
      constructor
      · intro hy j
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
        have h1 := hy n j
        linarith
      · intro hy n j
        have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith [hy j]
    have htend_enn : Tendsto (fun n => ν (A n)) atTop (𝓝 (ν (polytopeFacet u ts i))) := by
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun n => (hF_meas i _).nullMeasurableSet) hanti
        ⟨0, measure_ne_top ν _⟩
    have htend : Tendsto (fun n => ν.real (A n)) atTop (𝓝 (ν.real (polytopeFacet u ts i))) := by
      exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp htend_enn
    obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2
      (ν.real (polytopeFacet u ts i) + η) (by linarith) |>.exists
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun h hh => ?_⟩
    have hsub : F i h ⊆ A N := fun y hy j => by linarith [hy j, hh.2]
    exact (measureReal_mono hsub).trans hN.le
  -- Per-facet slab bound
  let ε₀ : ℝ := δ / ((m : ℝ) + 1)
  have hε₀ : 0 < ε₀ := div_pos hδ (by positivity)
  have hslab : ∀ i : Fin m, ∃ hi > 0, ∀ h ∈ Set.Ioc 0 hi,
      μ.real {x | x ∈ halfspacePolytope u (fun j => ts j + h) ∧ ts i < ⟪x, u i⟫_ℝ} ≤
        (polytopeFacetArea u ts i + ε₀) * h := by
    intro i
    let ν := stdGaussian (ℝ ∙ u i)ᗮ
    let p := gaussianPDFReal 0 1 (ts i)
    let q := ν.real (polytopeFacet u ts i)
    have hp : 0 ≤ p := gaussianPDFReal_nonneg 0 1 (ts i)
    obtain ⟨h₁, hh₁, hbound₁⟩ := hgauss_ioc (ts i) (ε₀ / 2) (half_pos hε₀)
    obtain ⟨h₂, hh₂, hbound₂⟩ := hfacet_lim i (ε₀ / (2 * (p + 1))) (by positivity)
    refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun h hh => ?_⟩
    have hh_nonneg : 0 ≤ h := hh.1.le
    have hh₁' : h ∈ Set.Ioc 0 h₁ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
    have hh₂' : h ∈ Set.Ioc 0 h₂ := ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
    set S := {x : E | x ∈ halfspacePolytope u (fun j => ts j + h) ∧ ts i < ⟪x, u i⟫_ℝ}
    have hsub : S ⊆ orthSplit (u i) ⁻¹' (Set.Ioc (ts i) (ts i + h) ×ˢ F i h) := by
      intro x hx
      refine ⟨⟨hx.2, hx.1 i⟩, fun j => ?_⟩
      dsimp only [orthSplit]
      have hx_eq := horth_decomp i x
      have hdiff : ts i • u i + ((ℝ ∙ u i)ᗮ.orthogonalProjectionOnto x : E) =
          x + (ts i - ⟪x, u i⟫_ℝ) • u i := by
        rw [sub_smul]
        nth_rw 2 [hx_eq]
        abel
      rw [hdiff, inner_add_left, inner_smul_left]
      simp only [conj_trivial]
      have hcs : |⟪u i, u j⟫_ℝ| ≤ 1 := by
        calc |⟪u i, u j⟫_ℝ| ≤ ‖u i‖ * ‖u j‖ := abs_real_inner_le_norm (u i) (u j)
          _ = 1 := by rw [hu i, hu j, mul_one]
      have habs : |ts i - ⟪x, u i⟫_ℝ| ≤ h := by
        rw [abs_of_neg (sub_neg.mpr hx.2)]
        linarith [hx.1 i]
      have hprod : (ts i - ⟪x, u i⟫_ℝ) * ⟪u i, u j⟫_ℝ ≤ h := by
        calc (ts i - ⟪x, u i⟫_ℝ) * ⟪u i, u j⟫_ℝ
            ≤ |(ts i - ⟪x, u i⟫_ℝ) * ⟪u i, u j⟫_ℝ| := le_abs_self _
          _ = |ts i - ⟪x, u i⟫_ℝ| * |⟪u i, u j⟫_ℝ| := abs_mul _ _
          _ ≤ h * 1 := mul_le_mul habs hcs (abs_nonneg _) hh_nonneg
          _ = h := mul_one h
      linarith [hx.1 j]
    have hmeas_prod : MeasurableSet (Set.Ioc (ts i) (ts i + h) ×ˢ F i h) :=
      measurableSet_Ioc.prod (hF_meas i h)
    have hmp := measurePreserving_orthSplit (hu i)
    have hS_le : μ.real S ≤
        (gaussianReal 0 1).real (Set.Ioc (ts i) (ts i + h)) * ν.real (F i h) := by
      calc μ.real S
          ≤ μ.real (orthSplit (u i) ⁻¹' (Set.Ioc (ts i) (ts i + h) ×ˢ F i h)) :=
            measureReal_mono hsub
        _ = ((gaussianReal 0 1).prod ν).real (Set.Ioc (ts i) (ts i + h) ×ˢ F i h) := by
            rw [Measure.real, hmp.measure_preimage hmeas_prod.nullMeasurableSet, Measure.real]
        _ = (gaussianReal 0 1).real (Set.Ioc (ts i) (ts i + h)) * ν.real (F i h) :=
            measureReal_prod_prod _ _
    have hν_le_one : ν.real (F i h) ≤ 1 := by
      calc ν.real (F i h) ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [ν]
    have hν_nonneg : 0 ≤ ν.real (F i h) := measureReal_nonneg
    have h1 := hbound₁ h hh₁'
    have h2 := hbound₂ h hh₂'
    have hp_mul : p * (ε₀ / (2 * (p + 1))) ≤ ε₀ / 2 := by
      have hp1 : 0 < p + 1 := by linarith
      have : p / (p + 1) ≤ 1 := (div_le_one hp1).mpr (by linarith)
      calc p * (ε₀ / (2 * (p + 1))) = (p / (p + 1)) * (ε₀ / 2) := by
            field_simp [hp1.ne']
        _ ≤ 1 * (ε₀ / 2) := mul_le_mul_of_nonneg_right this (by linarith)
        _ = ε₀ / 2 := one_mul _
    calc μ.real S
        ≤ (gaussianReal 0 1).real (Set.Ioc (ts i) (ts i + h)) * ν.real (F i h) := hS_le
      _ ≤ ((p + ε₀ / 2) * h) * ν.real (F i h) :=
          mul_le_mul_of_nonneg_right h1 hν_nonneg
      _ = (p * ν.real (F i h) + (ε₀ / 2) * ν.real (F i h)) * h := by ring
      _ ≤ (p * (q + ε₀ / (2 * (p + 1))) + (ε₀ / 2) * 1) * h := by
          gcongr
      _ = (p * q + p * (ε₀ / (2 * (p + 1))) + ε₀ / 2) * h := by ring
      _ ≤ (p * q + ε₀ / 2 + ε₀ / 2) * h := by gcongr
      _ = (polytopeFacetArea u ts i + ε₀) * h := by
          simp only [polytopeFacetArea, p, q, ν]
          ring
  -- Combine the m thresholds
  choose h_fun hh_pos hh_bound using hslab
  let S_h : Finset ℝ := insert 1 (Finset.univ.image h_fun)
  let h₀ : ℝ := S_h.min' (Finset.insert_nonempty _ _)
  have hh₀_pos : 0 < h₀ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · norm_num
    · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
      exact hh_pos i
  refine ⟨h₀, hh₀_pos, fun h hh => ?_⟩
  have hh_nonneg : 0 ≤ h := hh.1.le
  have hP_eq : halfspacePolytope u (fun i => t i + (s + h)) =
      halfspacePolytope u (fun i => ts i + h) := by
    ext x; simp [halfspacePolytope, ts, add_assoc]
  rw [hP_eq]
  have hsub_P : halfspacePolytope u ts ⊆ halfspacePolytope u (fun i => ts i + h) := fun x hx i => by
    linarith [hx i, hh.1]
  rw [← measureReal_sdiff hsub_P (hP_meas ts)]
  have hcover : halfspacePolytope u (fun i => ts i + h) \ halfspacePolytope u ts ⊆
      ⋃ i : Fin m, {x | x ∈ halfspacePolytope u (fun j => ts j + h) ∧ ts i < ⟪x, u i⟫_ℝ} := by
    intro x hx
    have hnot : ¬ ∀ i : Fin m, ⟪x, u i⟫_ℝ ≤ ts i := hx.2
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hx.1, hi⟩
  have hm_ε : (m : ℝ) * ε₀ ≤ δ := by
    simp only [ε₀]
    have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc (m : ℝ) * (δ / ((m : ℝ) + 1)) = ((m : ℝ) / ((m : ℝ) + 1)) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right h1 hδ.le
      _ = δ := one_mul δ
  calc μ.real (halfspacePolytope u (fun i => ts i + h) \ halfspacePolytope u ts)
      ≤ μ.real (⋃ i : Fin m,
          {x | x ∈ halfspacePolytope u (fun j => ts j + h) ∧ ts i < ⟪x, u i⟫_ℝ}) :=
        measureReal_mono hcover
    _ ≤ ∑ i : Fin m,
          μ.real {x | x ∈ halfspacePolytope u (fun j => ts j + h) ∧ ts i < ⟪x, u i⟫_ℝ} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ i : Fin m, (polytopeFacetArea u ts i + ε₀) * h := by
        refine Finset.sum_le_sum fun i _ => hh_bound i h ⟨hh.1, ?_⟩
        exact hh.2.trans (Finset.min'_le S_h (h_fun i)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem h_fun (Finset.mem_univ i))))
    _ = (polytopeSurfaceArea u ts + (m : ℝ) * ε₀) * h := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp [polytopeSurfaceArea]
    _ ≤ (polytopeSurfaceArea u ts + δ) * h := by gcongr

private lemma sub_le_mul_of_dini_upper_finite_except {g : ℝ → ℝ} {K : ℝ} {F : Finset ℝ}
    (hg : Continuous g)
    (hdini : ∀ s ∉ F, ∀ δ > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, g (s + h) - g s ≤ (K + δ) * h)
    {a b : ℝ} (hab : a ≤ b) :
    g b - g a ≤ K * (b - a) := by
  have h_base : ∀ {a b : ℝ}, a ≤ b → (∀ s ∈ Set.Ico a b, s ∉ F) →
      g b - g a ≤ K * (b - a) := by
    intro a b hab hF
    rcases eq_or_lt_of_le hab with rfl | hab'
    · simp
    · by_contra hlt
      push Not at hlt
      have hba : 0 < b - a := sub_pos.mpr hab'
      set δ : ℝ := (g b - g a - K * (b - a)) / (2 * (b - a))
      have hδ : 0 < δ := by positivity
      let S : Set ℝ := {x ∈ Set.Icc a b | g x - g a ≤ (K + δ) * (x - a)}
      have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, by simp⟩
      have hS_ne : S.Nonempty := ⟨a, haS⟩
      have hS_bdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (isClosed_le (hg.sub continuous_const)
          (continuous_const.mul (continuous_id.sub continuous_const)))
      set c := sSup S
      have hcS : c ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hcb : c = b := by
        by_contra hne
        have hlt_cb : c < b := lt_of_le_of_ne hcS.1.2 hne
        have hcF : c ∉ F := hF c ⟨hcS.1.1, hlt_cb⟩
        obtain ⟨h₀, hh₀, hh⟩ := hdini c hcF δ hδ
        set h := min h₀ (b - c)
        have hh_pos : 0 < h := lt_min hh₀ (sub_pos.mpr hlt_cb)
        have hh_mem : h ∈ Set.Ioc 0 h₀ := ⟨hh_pos, min_le_left _ _⟩
        have hch_le : c + h ≤ b := by linarith [min_le_right h₀ (b - c)]
        have hch_S : c + h ∈ S := by
          refine ⟨⟨by linarith [hcS.1.1], hch_le⟩, ?_⟩
          have h1 := hh h hh_mem
          have h2 := hcS.2
          linarith
        have hle : c + h ≤ c := le_csSup hS_bdd hch_S
        linarith
      have hbS : g b - g a ≤ (K + δ) * (b - a) := hcb ▸ hcS.2
      have hδ_mul : δ * (b - a) = (g b - g a - K * (b - a)) / 2 := by
        dsimp [δ]
        field_simp
      linarith
  have h_Ioo : ∀ {a b : ℝ}, a ≤ b → (∀ s ∈ Set.Ioo a b, s ∉ F) →
      g b - g a ≤ K * (b - a) := by
    intro a b hab hF
    rcases eq_or_lt_of_le hab with rfl | hab'
    · simp
    · have h1 : Tendsto (fun x => g b - g x) (𝓝[>] a) (𝓝 (g b - g a)) :=
        (continuous_const.sub hg).continuousWithinAt
      have h2 : Tendsto (fun x => K * (b - x)) (𝓝[>] a) (𝓝 (K * (b - a))) :=
        (continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt
      have hle : ∀ᶠ x in 𝓝[>] a, g b - g x ≤ K * (b - x) := by
        filter_upwards [Ioo_mem_nhdsGT hab'] with x hx
        exact h_base hx.2.le (fun s hs => hF s ⟨lt_of_lt_of_le hx.1 hs.1, hs.2⟩)
      exact le_of_tendsto_of_tendsto h1 h2 hle
  suffices ∀ n : ℕ, ∀ {a b : ℝ}, a ≤ b → (F.filter (fun x => a < x ∧ x < b)).card = n →
      g b - g a ≤ K * (b - a) from this _ hab rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab hcard
    by_cases hemp : (F.filter (fun x => a < x ∧ x < b)).Nonempty
    · obtain ⟨m, hm⟩ := hemp
      rw [Finset.mem_filter] at hm
      obtain ⟨hmF, ham, hmb⟩ := hm
      have hsub1 : F.filter (fun x => a < x ∧ x < m) ⊂ F.filter (fun x => a < x ∧ x < b) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨m, Finset.mem_filter.mpr ⟨hmF, ham, hmb⟩, by simp⟩
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1, hx.2.2.trans hmb⟩
      have hsub2 : F.filter (fun x => m < x ∧ x < b) ⊂ F.filter (fun x => a < x ∧ x < b) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨m, Finset.mem_filter.mpr ⟨hmF, ham, hmb⟩, by simp⟩
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, ham.trans hx.2.1, hx.2.2⟩
      have h1 := ih _ (hcard ▸ Finset.card_lt_card hsub1) ham.le rfl
      have h2 := ih _ (hcard ▸ Finset.card_lt_card hsub2) hmb.le rfl
      linarith
    · exact h_Ioo hab (fun s hs hsF => hemp ⟨s, Finset.mem_filter.mpr ⟨hsF, hs.1, hs.2⟩⟩)

/-- Parallel-shift Gaussian measure bound for arbitrary finite half-space polytopes. -/
theorem stdGaussian_shiftedPolytope_sub_le {d m : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) {a b : ℝ} (hab : a ≤ b) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (halfspacePolytope u (fun i => t i + b)) -
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (halfspacePolytope u (fun i => t i + a)) ≤
      5 * (d : ℝ) ^ (1 / 4 : ℝ) * (b - a) := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image u
  let e : Fin S.card ≃ {v // v ∈ S} := S.equivFin.symm
  let u' : Fin S.card → EuclideanSpace ℝ (Fin d) := fun k => (e k).1
  have hu' : ∀ k, ‖u' k‖ = 1 := by
    intro k
    rcases Finset.mem_image.mp (e k).2 with ⟨i, -, hi⟩
    dsimp only [u']
    rw [← hi]
    exact hu i
  have hinj' : Function.Injective u' := Subtype.val_injective.comp e.injective
  let I : Fin S.card → Finset (Fin m) := fun k => Finset.univ.filter (fun i => u i = u' k)
  have hI : ∀ k, (I k).Nonempty := by
    intro k
    rcases Finset.mem_image.mp (e k).2 with ⟨i, -, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let t' : Fin S.card → ℝ := fun k => (I k).inf' (hI k) t
  have hpoly : ∀ s : ℝ,
      halfspacePolytope u (fun i => t i + s) = halfspacePolytope u' (fun k => t' k + s) := by
    intro s
    ext x
    simp only [halfspacePolytope, Set.mem_ofPred_eq]
    constructor
    · intro hx k
      have hle : ⟪x, u' k⟫_ℝ - s ≤ t' k := by
        apply Finset.le_inf'
        intro i hi
        have hui : u i = u' k := (Finset.mem_filter.mp hi).2
        have hxi := hx i
        rw [hui] at hxi
        linarith
      linarith
    · intro hx i
      have hiS : u i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      let k := e.symm ⟨u i, hiS⟩
      have huk : u' k = u i := by simp [u', k]
      have hiI : i ∈ I k := Finset.mem_filter.mpr ⟨Finset.mem_univ i, huk.symm⟩
      have ht' : t' k ≤ t i := Finset.inf'_le t hiI
      have hxk := hx k
      rw [huk] at hxk
      linarith
  rw [hpoly b, hpoly a]
  let F : Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).image
      (fun p : Fin S.card × Fin S.card => -(t' p.1 + t' p.2) / 2)
  refine sub_le_mul_of_dini_upper_finite_except (F := F)
    (continuous_stdGaussian_shiftedPolytope t' hu') ?_ hab
  intro s hs δ hδ
  obtain ⟨h₀, hh₀, hbound⟩ := dini_upper_shiftedPolytope t' hu' s δ hδ
  refine ⟨h₀, hh₀, fun h hh => (hbound h hh).trans ?_⟩
  have hnondeg : ∀ i j, u' j = -u' i → (t' i + s) + (t' j + s) ≠ 0 := by
    intro i j _ hzero
    apply hs
    refine Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, ?_⟩
    linarith
  have hsa := polytopeSurfaceArea_le u' (fun k => t' k + s) hu' hinj' hnondeg
  have hhpos : 0 ≤ h := le_of_lt hh.1
  nlinarith

/-! ### Section 5: Polytope approximation and bounds for general convex sets -/

lemma interior_closure_eq_interior_of_convex {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Convex ℝ A) :
    interior (closure A) = interior A := by
  have hcoord : ∀ (u : EuclideanSpace ℝ (Fin d)) (j : Fin d), |u j| ≤ ‖u‖ := by
    intro u j
    have hsq : |u j| ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc |u j| ^ 2 = ‖u j‖ ^ 2 := by rw [Real.norm_eq_abs]
        _ ≤ ∑ i : Fin d, ‖u i‖ ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg ‖u i‖) (Finset.mem_univ j)
    nlinarith [abs_nonneg (u j), norm_nonneg u]
  have hstep : ∀ k : ℕ, k ≤ d →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ), 0 < ε → Metric.ball x ε ⊆ closure A →
        ∃ a ∈ A, (∀ i : Fin d, (i : ℕ) < k → a i = x i) ∧ ‖a - x‖ < ε := by
    intro k
    induction k with
    | zero =>
      intro _ x ε hε hball
      have hx : x ∈ closure A := hball (Metric.mem_ball_self hε)
      obtain ⟨a, haA, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
      refine ⟨a, haA, fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
      rwa [dist_comm, dist_eq_norm] at hdist
    | succ k ih =>
      intro hk x ε hε hball
      let j : Fin d := ⟨k, hk⟩
      let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
      have he_norm : ‖e‖ = 1 := by simp [e]
      have hε2 : 0 < ε / 2 := half_pos hε
      let xp := x + (ε / 2) • e
      let xm := x - (ε / 2) • e
      have hxp_ball : Metric.ball xp (ε / 2) ⊆ closure A := by
        intro y hy
        apply hball
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        have h1 : y - x = (y - xp) + (ε / 2) • e := by dsimp [xp]; abel
        rw [h1]
        calc ‖(y - xp) + (ε / 2) • e‖
            ≤ ‖y - xp‖ + ‖(ε / 2) • e‖ := norm_add_le _ _
          _ = ‖y - xp‖ + ε / 2 := by rw [norm_smul, he_norm, Real.norm_of_nonneg hε2.le, mul_one]
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := add_halves ε
      have hxm_ball : Metric.ball xm (ε / 2) ⊆ closure A := by
        intro y hy
        apply hball
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        have h1 : y - x = (y - xm) - (ε / 2) • e := by dsimp [xm]; abel
        rw [h1]
        calc ‖(y - xm) - (ε / 2) • e‖
            ≤ ‖y - xm‖ + ‖(ε / 2) • e‖ := norm_sub_le _ _
          _ = ‖y - xm‖ + ε / 2 := by rw [norm_smul, he_norm, Real.norm_of_nonneg hε2.le, mul_one]
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := add_halves ε
      obtain ⟨ap, hapA, hap_eq, hap_norm⟩ := ih (Nat.le_of_succ_le hk) xp (ε / 2) hε2 hxp_ball
      obtain ⟨am, hamA, ham_eq, ham_norm⟩ := ih (Nat.le_of_succ_le hk) xm (ε / 2) hε2 hxm_ball
      have hap_j : x j < ap j := by
        have h1 : |ap j - xp j| < ε / 2 := lt_of_le_of_lt (hcoord (ap - xp) j) hap_norm
        have h2 : xp j = x j + ε / 2 := by simp [xp, e]
        rw [h2] at h1
        linarith [(abs_lt.mp h1).1]
      have ham_j : am j < x j := by
        have h1 : |am j - xm j| < ε / 2 := lt_of_le_of_lt (hcoord (am - xm) j) ham_norm
        have h2 : xm j = x j - ε / 2 := by simp [xm, e]
        rw [h2] at h1
        linarith [(abs_lt.mp h1).2]
      have hden : 0 < ap j - am j := by linarith
      let t : ℝ := (x j - am j) / (ap j - am j)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      refine ⟨(1 - t) • am + t • ap, hA hamA hapA h1t ht0 (sub_add_cancel 1 t), ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hij : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          have hxp_i : xp i = x i := by simp [xp, e, hij]
          have hxm_i : xm i = x i := by simp [xm, e, hij]
          have h1 : ap i = x i := (hap_eq i hlt).trans hxp_i
          have h2 : am i = x i := (ham_eq i hlt).trans hxm_i
          simp [h1, h2]
          ring
        · have hij : i = j := Fin.ext heq
          subst hij
          change (1 - t) * am j + t * ap j = x j
          dsimp [t]
          field_simp [hden.ne']
          ring
      · have hap_x : ‖ap - x‖ < ε := by
          have h1 : ap - x = (ap - xp) + (ε / 2) • e := by dsimp [xp]; abel
          rw [h1]
          calc ‖(ap - xp) + (ε / 2) • e‖
              ≤ ‖ap - xp‖ + ‖(ε / 2) • e‖ := norm_add_le _ _
            _ = ‖ap - xp‖ + ε / 2 := by rw [norm_smul, he_norm, Real.norm_of_nonneg hε2.le, mul_one]
            _ < ε / 2 + ε / 2 := by linarith
            _ = ε := add_halves ε
        have ham_x : ‖am - x‖ < ε := by
          have h1 : am - x = (am - xm) - (ε / 2) • e := by dsimp [xm]; abel
          rw [h1]
          calc ‖(am - xm) - (ε / 2) • e‖
              ≤ ‖am - xm‖ + ‖(ε / 2) • e‖ := norm_sub_le _ _
            _ = ‖am - xm‖ + ε / 2 := by rw [norm_smul, he_norm, Real.norm_of_nonneg hε2.le, mul_one]
            _ < ε / 2 + ε / 2 := by linarith
            _ = ε := add_halves ε
        have hdiff : (1 - t) • am + t • ap - x = (1 - t) • (am - x) + t • (ap - x) := by
          module
        rw [hdiff]
        calc ‖(1 - t) • (am - x) + t • (ap - x)‖
            ≤ ‖(1 - t) • (am - x)‖ + ‖t • (ap - x)‖ := norm_add_le _ _
          _ = (1 - t) * ‖am - x‖ + t * ‖ap - x‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
          _ < (1 - t) * ε + t * ε := by
              have ht_pos : 0 < t := div_pos (by linarith) hden
              nlinarith
          _ = ε := by ring
  refine Set.Subset.antisymm ?_ (interior_mono subset_closure)
  refine interior_maximal ?_ isOpen_interior
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨a, haA, ha_eq, _⟩ := hstep d le_rfl x ε hε (hball.trans interior_subset)
  have hax : a = x := by
    ext i
    exact ha_eq i i.isLt
  rwa [← hax]

/-- Auxiliary helper declaration. -/
lemma exists_countable_halfspaces_of_closed_convex {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_ne_univ : K ≠ Set.univ) :
    ∃ (u : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ),
      (∀ n, ‖u n‖ = 1) ∧
      (∀ ε ≥ 0,
        (⋂ N : ℕ, halfspacePolytope (fun i : Fin N => u i) (fun i : Fin N => t i + ε)) =
          {x | Metric.infDist x K ≤ ε}) ∧
      (∀ ε > 0,
        (⋂ N : ℕ, halfspacePolytope (fun i : Fin N => u i) (fun i : Fin N => t i - ε)) =
          innerShrinking K ε) := by
  have hKc_ne : Kᶜ.Nonempty := Set.nonempty_compl.mpr hK_ne_univ
  have : Nonempty ↥Kᶜ := hKc_ne.to_subtype
  obtain ⟨q', hq'⟩ := TopologicalSpace.exists_dense_seq ↥Kᶜ
  let q : ℕ → EuclideanSpace ℝ (Fin d) := fun n => (q' n : EuclideanSpace ℝ (Fin d))
  have hq_mem : ∀ n, q n ∉ K := fun n => (q' n).2
  have hexists_proj : ∀ x : EuclideanSpace ℝ (Fin d), ∃ p ∈ K, ∀ y ∈ K, dist x p ≤ dist x y := by
    intro x
    obtain ⟨y₀, hy₀⟩ := hK_ne
    have hcomp : IsCompact (K ∩ Metric.closedBall x (dist x y₀)) :=
      (isCompact_closedBall x (dist x y₀)).inter_left hK_closed
    have hne : (K ∩ Metric.closedBall x (dist x y₀)).Nonempty :=
      ⟨y₀, hy₀, by simp [dist_comm]⟩
    obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne
      (continuous_const.dist continuous_id).continuousOn
    refine ⟨p, hp.1, fun y hy => ?_⟩
    by_cases hle : dist x y ≤ dist x y₀
    · exact hmin ⟨hy, by simpa [Metric.mem_closedBall, dist_comm] using hle⟩
    · have h1 : dist x p ≤ dist x y₀ := by
        simpa [Metric.mem_closedBall, dist_comm] using hp.2
      linarith
  have hproj_inner : ∀ x p, p ∈ K → (∀ y ∈ K, dist x p ≤ dist x y) →
      ∀ y ∈ K, ⟪x - p, y - p⟫_ℝ ≤ 0 := by
    intro x p hp hmin y hy
    by_contra hpos
    push Not at hpos
    set s : ℝ := min (1 / 2) (⟪x - p, y - p⟫_ℝ / (‖y - p‖ ^ 2 + 1))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hpos (by positivity))
    have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
    have hs_le_div : s ≤ ⟪x - p, y - p⟫_ℝ / (‖y - p‖ ^ 2 + 1) := min_le_right _ _
    have hz : (1 - s) • p + s • y ∈ K :=
      hK_conv hp hy (by linarith) (by linarith) (by ring)
    have hle : ‖x - p‖ ^ 2 ≤ ‖x - ((1 - s) • p + s • y)‖ ^ 2 := by
      have h := hmin _ hz
      rw [dist_eq_norm, dist_eq_norm] at h
      exact sq_le_sq' (by linarith [norm_nonneg (x - p), norm_nonneg (x - ((1 - s) • p + s • y))]) h
    have hsub : x - ((1 - s) • p + s • y) = (x - p) - s • (y - p) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hsub, norm_sub_sq_real (x - p) (s • (y - p)), norm_smul, Real.norm_of_nonneg hs_pos.le,
      inner_smul_right] at hle
    have h1 : 2 * s * ⟪x - p, y - p⟫_ℝ ≤ s ^ 2 * ‖y - p‖ ^ 2 := by nlinarith
    have h2 : 2 * ⟪x - p, y - p⟫_ℝ ≤ s * ‖y - p‖ ^ 2 := by nlinarith
    have h3 : s * (‖y - p‖ ^ 2 + 1) ≤ ⟪x - p, y - p⟫_ℝ :=
      (le_div_iff₀ (by positivity)).mp hs_le_div
    nlinarith
  choose p hp_mem hp_min using fun n => hexists_proj (q n)
  let u : ℕ → EuclideanSpace ℝ (Fin d) := fun n => ‖q n - p n‖⁻¹ • (q n - p n)
  let t : ℕ → ℝ := fun n => ⟪p n, u n⟫_ℝ
  have hqp_ne : ∀ n, q n - p n ≠ 0 := by
    intro n h0
    exact hq_mem n (sub_eq_zero.mp h0 ▸ hp_mem n)
  have hu : ∀ n, ‖u n‖ = 1 := by
    intro n
    have hpos : 0 < ‖q n - p n‖ := norm_pos_iff.mpr (hqp_ne n)
    simp only [u, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hK_le : ∀ n, ∀ y ∈ K, ⟪y, u n⟫_ℝ ≤ t n := by
    intro n y hy
    have h1 : ⟪q n - p n, y - p n⟫_ℝ ≤ 0 := hproj_inner (q n) (p n) (hp_mem n) (hp_min n) y hy
    have h2 : ⟪y - p n, u n⟫_ℝ ≤ 0 := by
      simp only [u, inner_smul_right]
      rw [real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) h1
    rw [inner_sub_left] at h2
    linarith
  have h_iInter_iff : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ (⋂ N : ℕ, halfspacePolytope (fun i : Fin N => u i) (fun i : Fin N => t i + c)) ↔
        ∀ n : ℕ, ⟪x, u n⟫_ℝ ≤ t n + c := by
    intro c x
    simp only [Set.mem_iInter, halfspacePolytope, Set.mem_ofPred_eq]
    constructor
    · intro h n
      exact h (n + 1) ⟨n, Nat.lt_succ_self n⟩
    · intro h N i
      exact h i
  have h_outer : ∀ ε ≥ 0,
      (⋂ N : ℕ, halfspacePolytope (fun i : Fin N => u i) (fun i : Fin N => t i + ε)) =
        {x | Metric.infDist x K ≤ ε} := by
    intro ε hε
    ext x
    rw [h_iInter_iff]
    simp only [Set.mem_ofPred_eq]
    obtain ⟨px, hpx_mem, hpx_min⟩ := hexists_proj x
    have hinf : Metric.infDist x K = dist x px :=
      le_antisymm (Metric.infDist_le_dist_of_mem hpx_mem) ((Metric.le_infDist hK_ne).mpr hpx_min)
    rw [hinf]
    constructor
    · intro hx
      by_contra hlt
      push Not at hlt
      have hx_not_mem : x ∉ K := by
        intro hxK
        have h0 : dist x px ≤ dist x x := hpx_min x hxK
        rw [dist_self] at h0
        linarith
      set δ : ℝ := (dist x px - ε) / 2 with hδ_def
      have hδ : 0 < δ := by positivity
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hq' ⟨x, hx_not_mem⟩ δ hδ
      have hdist_q : dist x (q n) < δ := hn
      have hqp_pos : 0 < ‖q n - p n‖ := norm_pos_iff.mpr (hqp_ne n)
      have h_self : ⟪q n - p n, u n⟫_ℝ = dist (q n) (p n) := by
        simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, dist_eq_norm]
        field_simp [hqp_pos.ne']
      have h_cs : -dist x (q n) ≤ ⟪x - q n, u n⟫_ℝ := by
        have h := abs_real_inner_le_norm (x - q n) (u n)
        rw [hu n, mul_one, ← dist_eq_norm] at h
        exact (abs_le.mp h).1
      have h_tri : dist x px ≤ dist x (q n) + dist (q n) (p n) :=
        (hpx_min (p n) (hp_mem n)).trans (dist_triangle x (q n) (p n))
      have h_split : ⟪x, u n⟫_ℝ - t n = ⟪q n - p n, u n⟫_ℝ + ⟪x - q n, u n⟫_ℝ := by
        simp only [t]
        rw [← inner_sub_left, ← inner_add_left]
        congr 1
        abel
      have hx_n := hx n
      linarith
    · intro hle n
      have h_cs : ⟪x - px, u n⟫_ℝ ≤ dist x px := by
        have h := abs_real_inner_le_norm (x - px) (u n)
        rw [hu n, mul_one, ← dist_eq_norm] at h
        exact (abs_le.mp h).2
      have h_px := hK_le n px hpx_mem
      have h_eq : ⟪x, u n⟫_ℝ = ⟪px, u n⟫_ℝ + ⟪x - px, u n⟫_ℝ := by
        rw [← inner_add_left]
        congr 1
        abel
      linarith
  refine ⟨u, t, hu, h_outer, ?_⟩
  intro ε hε
  ext x
  have h_sub_iff :
      x ∈ (⋂ N : ℕ, halfspacePolytope (fun i : Fin N => u i) (fun i : Fin N => t i - ε)) ↔
        ∀ n : ℕ, ⟪x, u n⟫_ℝ ≤ t n - ε := by
    simpa [sub_eq_add_neg] using h_iInter_iff (-ε) x
  rw [h_sub_iff]
  simp only [innerShrinking, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hball : Metric.closedBall x ε ⊆ K := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      have hy_in : y ∈ (⋂ N : ℕ, halfspacePolytope (fun i : Fin N => u i)
          (fun i : Fin N => t i + 0)) := by
        rw [h_iInter_iff]
        intro n
        have h_cs : ⟪y - x, u n⟫_ℝ ≤ dist y x := by
          have h := abs_real_inner_le_norm (y - x) (u n)
          rw [hu n, mul_one, ← dist_eq_norm] at h
          exact (abs_le.mp h).2
        have h_eq : ⟪y, u n⟫_ℝ = ⟪x, u n⟫_ℝ + ⟪y - x, u n⟫_ℝ := by
          rw [← inner_add_left]
          congr 1
          abel
        have hx_n := hx n
        linarith
      rw [h_outer 0 le_rfl] at hy_in
      simp only [Set.mem_ofPred_eq] at hy_in
      obtain ⟨py, hpy_mem, hpy_min⟩ := hexists_proj y
      have hinf : Metric.infDist y K = dist y py :=
        le_antisymm (Metric.infDist_le_dist_of_mem hpy_mem) ((Metric.le_infDist hK_ne).mpr hpy_min)
      rw [hinf] at hy_in
      have h0 : dist y py = 0 := le_antisymm hy_in dist_nonneg
      exact dist_eq_zero.mp h0 ▸ hpy_mem
    exact ⟨hball (Metric.mem_closedBall_self hε.le), hball⟩
  · rintro ⟨_, hball⟩ n
    have hy_mem : x + ε • u n ∈ K := by
      apply hball
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε.le, hu n, mul_one]
    have hy_le := hK_le n (x + ε • u n) hy_mem
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu n] at hy_le
    simp only [RCLike.conj_to_real, one_pow, mul_one] at hy_le
    linarith

end PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea
