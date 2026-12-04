module

public import PaperLib.Analysis.SectorialCalculus.McIntoshYagi

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Convex.Uniform.Basic

/-!
# McIntosh's Hilbert-Space $H^\infty$-Functional Calculus Characterization

Characterizes sectorial operators on complex Hilbert spaces admitting a bounded
$H^\infty(\Sigma_\theta)$ functional calculus via primal and dual sectorial square-function
estimates, establishes angle independence of the bounded $H^\infty$-calculus on Hilbert spaces
without injectivity assumptions, and develops the unrestricted `SatisfiesSquareFunctionEstimate`
characterization via `rangeClosurePart`.

## Main declarations

- **McIntosh's five-way Hilbert-space TFAE (`LinearPMap.IsSectorialOfAngle`)**:
  `hasBoundedHInftyCalculus_hilbert_tfae`,
  `hasBoundedHInftyCalculus_iff_forall_primal_dual`,
  `hasBoundedHInftyCalculus_iff_exists_primal_dual`,
  `hasBoundedHInftyCalculus_iff_forall_norm_equiv`,
  `hasBoundedHInftyCalculus_iff_exists_norm_equiv`.
- **Unrestricted angle independence on Hilbert spaces**:
  `LinearPMap.HasBoundedHInftyCalculus.of_angle_hilbert`,
  `LinearPMap.IsSectorialOfAngle.hasBoundedHInftyCalculus_iff_allAngles_hilbert`.
- **Square-function estimate predicate and unrestricted characterization**:
  `LinearPMap.SatisfiesSquareFunctionEstimate`,
  `LinearPMap.satisfiesSquareFunctionEstimate_iff`,
  `LinearPMap.SatisfiesSquareFunctionEstimate.isSectorialOfAngle`,
  `LinearPMap.IsSectorialOfAngle.sectorialSquareFunction_eq_rangeClosurePart`,
  `LinearPMap.IsSectorialOfAngle.satisfiesSquareFunctionEstimate_iff_rangeClosurePart`,
  `LinearPMap.IsSectorialOfAngle.satisfiesSquareFunctionEstimate_iff_forall`,
  `LinearPMap.IsSectorialOfAngle.satisfiesSquareFunctionEstimate_iff_forall_reflexive`,
  `LinearPMap.IsSectorialOfAngle.satisfiesSquareFunctionEstimate_iff_forall_hilbert`,
  `LinearPMap.IsSectorialOfAngle.dualSectorialSquareFunction_rangeClosurePart_le`,
  `LinearPMap.IsSectorialOfAngle.hasBoundedHInftyCalculus_iff_satisfiesSquareFunctionEstimate`.
- **Non-vacuity witnesses**:
  `LinearPMap.satisfiesSquareFunctionEstimate_diagOneTwoPMap`,
  `LinearPMap.satisfiesSquareFunctionEstimate_projFirstPMap`,
  `LinearPMap.not_satisfiesSquareFunctionEstimate_negIdPMap`.

## Source correspondence

- McIntosh (1986); Cowling–Doust–McIntosh–Yagi (1996); Haase Ch. 7; Chen–Sun, arXiv:1207.1174,
  Section 1.3 Theorem 1.9 (`th:SquareFunctHinftyCalculus`) and Remark 1.10
  (`rk:SquareFunctHinftyCalculus`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open Complex (HInftyBanachAlg HInftyZeroIdeal openSector bcfZeroExtend sectorRay
  hInftyRealDilate hInftyConjReflect sectorRegularizer)
open scoped ENNReal NNReal InnerProductSpace

/-! ### Private analytic, Rademacher, and Schur-kernel helpers -/

section PrivateHelpers

private lemma surjective_inclusionInDoubleDual_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ H) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

private lemma sectorRegularizer_ne_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    sectorRegularizer θ hθ ≠ 0 := fun h0 ↦ by
  have h1 : (1 : ℂ) ∈ openSector θ := by
    simpa using Complex.ofReal_mem_openSector zero_lt_one hθ0
  have hev := congrArg (fun f : HInftyBanachAlg (openSector θ) ↦ f.1 ⟨1, h1⟩) h0
  simp [Complex.coe_sectorRegularizer_apply] at hev

private lemma min_rpow_le_rpow {t s α : ℝ} (ht : 0 < t) (hlo : -s ≤ α) (hhi : α ≤ s) :
    min (t ^ s) (t ^ (-s)) ≤ t ^ α := by
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_ge ht ht1 hhi)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_le ht1.le hlo)

private lemma min_rpow_mono_exponent {t s₀ s : ℝ} (ht : 0 < t) (hs₀ : 0 ≤ s₀) (h : s₀ ≤ s) :
    min (t ^ s) (t ^ (-s)) ≤ min (t ^ s₀) (t ^ (-s₀)) :=
  le_min (min_rpow_le_rpow ht (by linarith) h) (min_rpow_le_rpow ht (by linarith) (by linarith))

private lemma min_rpow_mul_product_le {s a b x : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) :
    min ((a * x) ^ s) ((a * x) ^ (-s)) * min ((b * x) ^ s) ((b * x) ^ (-s)) ≤
      min ((a / b) ^ (s / 2)) ((b / a) ^ (s / 2)) *
        min ((Real.sqrt (a * b) * x) ^ (s / 2)) ((Real.sqrt (a * b) * x) ^ (-(s / 2))) := by
  have hax : 0 < a * x := mul_pos ha hx
  have hbx : 0 < b * x := mul_pos hb hx
  have hstep : ∀ σ₁ σ₂ : ℝ, σ₁ = 1 ∨ σ₁ = -1 → σ₂ = 1 ∨ σ₂ = -1 →
      min ((a * x) ^ s) ((a * x) ^ (-s)) * min ((b * x) ^ s) ((b * x) ^ (-s)) ≤
        (a / b) ^ (σ₁ * (s / 2)) * (Real.sqrt (a * b) * x) ^ (σ₂ * (s / 2)) :=
    fun σ₁ σ₂ h1 h2 ↦ by
      have hαβ : (-s ≤ σ₁ * (s / 2) + σ₂ * (s / 4) ∧ σ₁ * (s / 2) + σ₂ * (s / 4) ≤ s) ∧
          (-s ≤ -(σ₁ * (s / 2)) + σ₂ * (s / 4) ∧ -(σ₁ * (s / 2)) + σ₂ * (s / 4) ≤ s) := by
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      refine (mul_le_mul (min_rpow_le_rpow hax hαβ.1.1 hαβ.1.2)
        (min_rpow_le_rpow hbx hαβ.2.1 hαβ.2.2) (by positivity) (by positivity)).trans_eq ?_
      have hsqrt : Real.sqrt (a * b) * x = ((a * x) * (b * x)) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show a * x * (b * x) = (a * b) * x ^ 2 by ring,
          Real.mul_rpow (mul_pos ha hb).le (sq_nonneg x), ← Real.rpow_two x,
          ← Real.rpow_mul hx.le, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      rw [show a / b = (a * x) / (b * x) from (mul_div_mul_right a b hx.ne').symm, hsqrt,
        Real.div_rpow hax.le hbx.le, ← Real.rpow_mul (mul_pos hax hbx).le,
        Real.mul_rpow hax.le hbx.le, Real.rpow_add hax, Real.rpow_add hbx,
        Real.rpow_neg hbx.le, show (1 / 2 : ℝ) * (σ₂ * (s / 2)) = σ₂ * (s / 4) by ring]
      ring
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ min ((a / b) ^ (s / 2)) ((b / a) ^ (s / 2))),
    min_mul_of_nonneg _ _ (by positivity : 0 ≤ (Real.sqrt (a * b) * x) ^ (s / 2)),
    min_mul_of_nonneg _ _ (by positivity : 0 ≤ (Real.sqrt (a * b) * x) ^ (-(s / 2))),
    show (b / a) ^ (s / 2) = (a / b) ^ (-(s / 2)) by
      have hab : 0 ≤ a / b := div_nonneg ha.le hb.le
      rw [← inv_div a b, Real.inv_rpow hab, Real.rpow_neg hab]]
  exact le_min (le_min (by simpa using hstep 1 1 (.inl rfl) (.inl rfl))
      (by simpa using hstep (-1) 1 (.inr rfl) (.inl rfl)))
    (le_min (by simpa using hstep 1 (-1) (.inl rfl) (.inr rfl))
      (by simpa using hstep (-1) (-1) (.inr rfl) (.inr rfl)))

private lemma measurable_of_continuousOn_Ioi_eq_zero {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [Zero E] {f : ℝ → E}
    (hcont : ContinuousOn f (Ioi (0 : ℝ))) (hzero : ∀ t : ℝ, t ≤ 0 → f t = 0) :
    Measurable f := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hsplit : f ⁻¹' U = (Ioi (0 : ℝ) ∩ f ⁻¹' U) ∪ (Iic (0 : ℝ) ∩ f ⁻¹' U) := by
    ext t; simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iic, mem_preimage]
    rcases lt_or_ge 0 t with ht | ht <;> [exact ⟨fun h ↦ .inl ⟨ht, h⟩, fun h ↦ h.elim And.right
      fun h2 ↦ (not_le.mpr ht h2.1).elim⟩; exact ⟨fun h ↦ .inr ⟨ht, h⟩, fun h ↦ h.elim
      (fun h1 ↦ (not_lt.mpr ht h1.1).elim) And.right⟩]
  rw [hsplit]
  refine MeasurableSet.union (hcont.isOpen_inter_preimage isOpen_Ioi hU).measurableSet ?_
  by_cases h0 : (0 : E) ∈ U
  · rw [show Iic (0 : ℝ) ∩ f ⁻¹' U = Iic (0 : ℝ) from inter_eq_left.mpr fun t ht ↦ by
      rw [mem_preimage, hzero t ht]; exact h0]
    exact measurableSet_Iic
  · rw [show Iic (0 : ℝ) ∩ f ⁻¹' U = ∅ from eq_empty_iff_forall_notMem.mpr fun t ht ↦
      h0 (hzero t ht.1 ▸ ht.2)]
    exact MeasurableSet.empty

private lemma lintegral_posMulHaar_eq_iSup_Ioc_pow_two {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂posMulHaar =
      ⨆ N : ℕ, ∫⁻ t in Ioc ((2 : ℝ) ^ (-(N : ℤ))) ((2 : ℝ) ^ ((N : ℤ) + 1)), f t ∂posMulHaar := by
  let g : ℕ → ℝ → ℝ≥0∞ :=
    fun N ↦ (Ioc ((2 : ℝ) ^ (-(N : ℤ))) ((2 : ℝ) ^ ((N : ℤ) + 1))).indicator f
  have hmono : Monotone g := fun m n hmn t ↦ by
    dsimp only [g]
    by_cases hm : t ∈ Ioc ((2 : ℝ) ^ (-(m : ℤ))) ((2 : ℝ) ^ ((m : ℤ) + 1))
    · have hn : t ∈ Ioc ((2 : ℝ) ^ (-(n : ℤ))) ((2 : ℝ) ^ ((n : ℤ) + 1)) := by
        have hlo : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have hhi : (2 : ℝ) ^ ((m : ℤ) + 1) ≤ (2 : ℝ) ^ ((n : ℤ) + 1) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        exact ⟨lt_of_le_of_lt hlo hm.1, hm.2.trans hhi⟩
      rw [indicator_of_mem hm, indicator_of_mem hn]
    · rw [indicator_of_notMem hm]; exact bot_le
  have hmeas : ∀ N : ℕ, Measurable (g N) := fun N ↦ hf.indicator measurableSet_Ioc
  have hae : f =ᵐ[posMulHaar] fun t ↦ ⨆ N : ℕ, g N t := by
    filter_upwards [ae_pos_posMulHaar] with t ht
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt t
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt t⁻¹
    let N : ℕ := max N₁ N₂
    have htN : t ∈ Ioc ((2 : ℝ) ^ (-(N : ℤ))) ((2 : ℝ) ^ ((N : ℤ) + 1)) := by
      have hpow_ge : ∀ k : ℕ, (k : ℝ) < (2 : ℝ) ^ k := fun k ↦ by
        exact_mod_cast Nat.lt_two_pow_self (n := k)
      have hhi : t ≤ (2 : ℝ) ^ ((N : ℤ) + 1) := by
        have h1 : t < (2 : ℝ) ^ N := hN₁.trans ((Nat.cast_le.mpr (le_max_left N₁ N₂)).trans_lt
          (hpow_ge N))
        have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ ((N : ℤ) + 1) := by
          rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        exact h1.le.trans h2
      have hlo : (2 : ℝ) ^ (-(N : ℤ)) < t := by
        have h1 : t⁻¹ < (2 : ℝ) ^ N := hN₂.trans ((Nat.cast_le.mpr (le_max_right N₁ N₂)).trans_lt
          (hpow_ge N))
        rw [zpow_neg, zpow_natCast]
        exact (inv_lt_comm₀ ht (by positivity)).mp h1
      exact ⟨hlo, hhi⟩
    refine le_antisymm ?_ (iSup_le fun k ↦ indicator_le_self _ f t)
    exact le_iSup_of_le N (by rw [show g N t = f t from indicator_of_mem htN f])
  calc ∫⁻ t, f t ∂posMulHaar
      = ∫⁻ t, ⨆ N : ℕ, g N t ∂posMulHaar := lintegral_congr_ae hae
    _ = ⨆ N : ℕ, ∫⁻ t, g N t ∂posMulHaar := lintegral_iSup hmeas hmono
    _ = ⨆ N : ℕ, ∫⁻ t in Ioc ((2 : ℝ) ^ (-(N : ℤ))) ((2 : ℝ) ^ ((N : ℤ) + 1)), f t ∂posMulHaar :=
        by simp_rw [g, lintegral_indicator measurableSet_Ioc]

private lemma integrableOn_Ioc_posMulHaar_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (ha : 0 < a) {g : ℝ → E} (hg : ContinuousOn g (Ioi 0)) :
    IntegrableOn g (Ioc a b) posMulHaar := by
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ ht ↦ lt_of_lt_of_le ha ht.1
  have hsub' : Ioc a b ⊆ Ioi (0 : ℝ) := Ioc_subset_Icc_self.trans hsub
  rw [IntegrableOn, posMulHaar_def, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub',
    show (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) = fun t ↦ (Real.toNNReal t⁻¹ : ℝ≥0∞) from rfl,
    integrable_withDensity_iff_integrable_smul₀ (by fun_prop)]
  refine ((((continuousOn_id.inv₀ fun _ ht ↦ ne_of_gt (hsub ht)).smul
    (hg.mono hsub)).integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  change t⁻¹ • g t = (Real.toNNReal t⁻¹ : ℝ) • g t
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr (hsub' ht).le)]

private lemma sum_dyadic_min_rpow_le {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        min (((2 : ℝ) ^ k * u) ^ s) (((2 : ℝ) ^ k * u) ^ (-s)) ≤
      2 / (1 - (2 : ℝ) ^ (-s)) := by
  set r : ℝ := (2 : ℝ) ^ (-s)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos (-s)
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)
  have hsum_r : Summable (fun m : ℕ ↦ r ^ m) := summable_geometric_of_lt_one hr_pos.le hr_lt
  have htsum_r : ∑' m : ℕ, r ^ m = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr_pos.le hr_lt
  set k₀ : ℤ := ⌊-(Real.log u / Real.log 2)⌋
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk₀_le : (2 : ℝ) ^ k₀ * u ≤ 1 := by
    have h1 : (k₀ : ℝ) ≤ -(Real.log u / Real.log 2) := Int.floor_le _
    rw [← neg_div] at h1
    have h2 : (k₀ : ℝ) * Real.log 2 + Real.log u ≤ 0 := by
      have := (le_div_iff₀ hlog2).mp h1; linarith
    have h3 : Real.exp ((k₀ : ℝ) * Real.log 2 + Real.log u) ≤ 1 :=
      Real.exp_le_one_iff.mpr h2
    rwa [Real.exp_add, Real.exp_log hu, mul_comm (k₀ : ℝ), ← Real.rpow_def_of_pos two_pos,
      Real.rpow_intCast] at h3
  have hk₀_gt : 1 < (2 : ℝ) ^ (k₀ + 1) * u := by
    have h1 : -(Real.log u / Real.log 2) < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [← neg_div] at h1
    have h2 : 0 < ((k₀ : ℝ) + 1) * Real.log 2 + Real.log u := by
      have := (div_lt_iff₀ hlog2).mp h1; linarith
    have h3 : 1 < Real.exp (((k₀ : ℝ) + 1) * Real.log 2 + Real.log u) :=
      Real.one_lt_exp_iff.mpr h2
    rw [Real.exp_add, Real.exp_log hu, mul_comm ((k₀ : ℝ) + 1), ← Real.rpow_def_of_pos two_pos,
      show ((k₀ : ℝ) + 1) = ((k₀ + 1 : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast] at h3
    exact h3
  set S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k : ℤ ↦ k ≤ k₀)]
  have hlo : ∑ k ∈ S.filter (fun k : ℤ ↦ k ≤ k₀),
      min (((2 : ℝ) ^ k * u) ^ s) (((2 : ℝ) ^ k * u) ^ (-s)) ≤ (1 - r)⁻¹ := by
    have hle : ∑ k ∈ S.filter (fun k : ℤ ↦ k ≤ k₀),
        min (((2 : ℝ) ^ k * u) ^ s) (((2 : ℝ) ^ k * u) ^ (-s)) ≤
        ∑ k ∈ S.filter (fun k : ℤ ↦ k ≤ k₀), r ^ (k₀ - k).toNat := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_le : k ≤ k₀ := (Finset.mem_filter.mp hk).2
      set m : ℕ := (k₀ - k).toNat
      have hm : (m : ℤ) = k₀ - k := Int.toNat_of_nonneg (sub_nonneg.mpr hk_le)
      have hfac : (2 : ℝ) ^ k * u ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
        have hkeq : k = -(m : ℤ) + k₀ := by omega
        rw [hkeq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hk₀_le (zpow_nonneg two_pos.le _)).trans_eq (mul_one _)
      calc min (((2 : ℝ) ^ k * u) ^ s) (((2 : ℝ) ^ k * u) ^ (-s))
          ≤ ((2 : ℝ) ^ k * u) ^ s := min_le_left _ _
        _ ≤ ((2 : ℝ) ^ (-(m : ℤ))) ^ s :=
            Real.rpow_le_rpow (mul_nonneg (zpow_nonneg two_pos.le _) hu.le) hfac hs.le
        _ = r ^ m := by
            rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le,
              show ((-(m : ℤ) : ℤ) : ℝ) * s = (-s) * (m : ℕ) by push_cast; ring,
              Real.rpow_mul two_pos.le, Real.rpow_natCast]
    refine hle.trans ?_
    have hinj : Set.InjOn (fun k : ℤ ↦ (k₀ - k).toNat) (S.filter (fun k : ℤ ↦ k ≤ k₀) : Set ℤ) := by
      intro a ha b hb hab
      have ha' : a ≤ k₀ := (Finset.mem_filter.mp ha).2
      have hb' : b ≤ k₀ := (Finset.mem_filter.mp hb).2
      have h1 : ((k₀ - a).toNat : ℤ) = ((k₀ - b).toNat : ℤ) := by exact_mod_cast hab
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr ha'), Int.toNat_of_nonneg (sub_nonneg.mpr hb')] at h1
      omega
    rw [← Finset.sum_image (f := fun m : ℕ ↦ r ^ m) (g := fun k : ℤ ↦ (k₀ - k).toNat) hinj]
    exact (hsum_r.sum_le_tsum _ fun m _ ↦ pow_nonneg hr_pos.le m).trans_eq htsum_r
  have hhi : ∑ k ∈ S.filter (fun k : ℤ ↦ ¬ k ≤ k₀),
      min (((2 : ℝ) ^ k * u) ^ s) (((2 : ℝ) ^ k * u) ^ (-s)) ≤ (1 - r)⁻¹ := by
    have hle : ∑ k ∈ S.filter (fun k : ℤ ↦ ¬ k ≤ k₀),
        min (((2 : ℝ) ^ k * u) ^ s) (((2 : ℝ) ^ k * u) ^ (-s)) ≤
        ∑ k ∈ S.filter (fun k : ℤ ↦ ¬ k ≤ k₀), r ^ (k - (k₀ + 1)).toNat := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_gt : k₀ + 1 ≤ k := by have := (Finset.mem_filter.mp hk).2; omega
      set m : ℕ := (k - (k₀ + 1)).toNat
      have hm : (m : ℤ) = k - (k₀ + 1) := Int.toNat_of_nonneg (sub_nonneg.mpr hk_gt)
      have hfac : (2 : ℝ) ^ (m : ℤ) ≤ (2 : ℝ) ^ k * u := by
        have hkeq : k = (m : ℤ) + (k₀ + 1) := by omega
        rw [hkeq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]
        exact (mul_one ((2 : ℝ) ^ (m : ℤ))).symm.trans_le
          (mul_le_mul_of_nonneg_left hk₀_gt.le (zpow_nonneg two_pos.le _))
      calc min (((2 : ℝ) ^ k * u) ^ s) (((2 : ℝ) ^ k * u) ^ (-s))
          ≤ ((2 : ℝ) ^ k * u) ^ (-s) := min_le_right _ _
        _ ≤ ((2 : ℝ) ^ (m : ℤ)) ^ (-s) := by
            rw [Real.rpow_neg (mul_nonneg (zpow_nonneg two_pos.le _) hu.le),
              Real.rpow_neg (zpow_nonneg two_pos.le _)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (zpow_pos two_pos _) s)
              (Real.rpow_le_rpow (zpow_nonneg two_pos.le _) hfac hs.le)
        _ = r ^ m := by
            rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le,
              show ((m : ℤ) : ℝ) * (-s) = (-s) * (m : ℕ) by push_cast; ring,
              Real.rpow_mul two_pos.le, Real.rpow_natCast]
    refine hle.trans ?_
    have hinj : Set.InjOn (fun k : ℤ ↦ (k - (k₀ + 1)).toNat)
        (S.filter (fun k : ℤ ↦ ¬ k ≤ k₀) : Set ℤ) := by
      intro a ha b hb hab
      have ha' : k₀ + 1 ≤ a := by have := (Finset.mem_filter.mp ha).2; omega
      have hb' : k₀ + 1 ≤ b := by have := (Finset.mem_filter.mp hb).2; omega
      have h1 : ((a - (k₀ + 1)).toNat : ℤ) = ((b - (k₀ + 1)).toNat : ℤ) := by exact_mod_cast hab
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr ha'), Int.toNat_of_nonneg (sub_nonneg.mpr hb')] at h1
      omega
    rw [← Finset.sum_image (f := fun m : ℕ ↦ r ^ m) (g := fun k : ℤ ↦ (k - (k₀ + 1)).toNat) hinj]
    exact (hsum_r.sum_le_tsum _ fun m _ ↦ pow_nonneg hr_pos.le m).trans_eq htsum_r
  linarith [show (1 - r)⁻¹ + (1 - r)⁻¹ = 2 / (1 - r) by ring]

private lemma rademacher_orthogonality {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (v : Fin n → H) :
    ∑ ε : Fin n → Bool, ‖∑ j : Fin n, (if ε j then (1 : ℂ) else -1) • v j‖ ^ 2 =
      (2 : ℝ) ^ n * ∑ j : Fin n, ‖v j‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun ε ↦ (ε 0, fun j ↦ ε j.succ)
        left_inv := fun ⟨b, ε'⟩ ↦ by ext <;> simp
        right_inv := fun ε ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    rw [← Fintype.sum_equiv e (fun p ↦ ‖∑ j : Fin (n + 1),
        (if e p j then (1 : ℂ) else -1) • v j‖ ^ 2) _ (fun _ ↦ rfl),
      Fintype.sum_prod_type_right]
    have hpair : ∀ ε' : Fin n → Bool,
        ∑ b : Bool, ‖∑ j : Fin (n + 1), (if e (b, ε') j then (1 : ℂ) else -1) • v j‖ ^ 2 =
          2 * ‖∑ j : Fin n, (if ε' j then (1 : ℂ) else -1) • v j.succ‖ ^ 2 + 2 * ‖v 0‖ ^ 2 :=
      fun ε' ↦ by
        set w : H := ∑ j : Fin n, (if ε' j then (1 : ℂ) else -1) • v j.succ
        have hpara := parallelogram_law_with_norm (𝕜 := ℂ) w (v 0)
        rw [Fintype.sum_bool, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, ↓reduceIte,
          Bool.false_eq_true, one_smul, neg_smul]
        rw [show v 0 + w = w + v 0 by abel, show -v 0 + w = w - v 0 by abel]
        linarith
    simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, Fin.sum_univ_succ]
    ring

end PrivateHelpers

/-! ### McIntosh's Hilbert-space characterization of bounded $H^\infty$-calculus -/

namespace LinearPMap

namespace IsSectorialOfAngle

section HilbertMcIntoshNoComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} {ω : ℝ}

private lemma sectorCalc_hInfty_sum {ι : Type*} (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi) (s : Finset ι)
    (f : ι → HInftyBanachAlg (openSector θ)) (hf : ∀ i ∈ s, f i ∈ HInftyZeroIdeal θ) :
    A.sectorCalc ω θ (bcfZeroExtend (∑ i ∈ s, f i).1) =
      ∑ i ∈ s, A.sectorCalc ω θ (bcfZeroExtend (f i).1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : bcfZeroExtend (0 : HInftyBanachAlg (openSector θ)).1 = 0 := by
      ext z; by_cases hz : z ∈ openSector θ <;> simp [hz]
    rw [h0, sectorCalc_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_mem : f a ∈ HInftyZeroIdeal θ := hf a (Finset.mem_insert_self a s)
    have hs_mem : ∑ i ∈ s, f i ∈ HInftyZeroIdeal θ :=
      Ideal.sum_mem _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [sectorCalc_congr hA.nonneg hωθ
        (g := bcfZeroExtend (f a).1 + bcfZeroExtend (∑ i ∈ s, f i).1)
        (fun z hz ↦ by rw [Complex.bcfZeroExtend_add_of_mem _ _ hz, Pi.add_apply]),
      sectorCalc_add hA hωθ hθ (Complex.mem_hInftyZeroIdeal_iff.mp ha_mem) (f a).2.continuousOn
        (Complex.mem_hInftyZeroIdeal_iff.mp hs_mem) (∑ i ∈ s, f i).2.continuousOn,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_sectorialSquareFunction_le_of_hasBoundedHInftyCalculus
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (h : A.HasBoundedHInftyCalculus ω θ)
    {F : HInftyBanachAlg (openSector θ)} (hF : F ∈ HInftyZeroIdeal θ) :
    ∃ K > 0, ∀ x : H,
      A.sectorialSquareFunction ω θ F x ≤ ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞) := by
  obtain ⟨K₀, hK₀, hK₀b⟩ := h.exists_bound
  obtain ⟨s, hs, c, hc, hFb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hF)
  have hr_lt : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)
  set C₁ : ℝ := c * (2 / (1 - (2 : ℝ) ^ (-s)))
  have hC₁ : 0 < C₁ := mul_pos hc (div_pos zero_lt_two (sub_pos.mpr hr_lt))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := Real.sqrt (Real.log 2) * (K₀ * C₁)
  have hK : 0 < K := mul_pos (Real.sqrt_pos.mpr hlog2) (mul_pos hK₀ hC₁)
  refine ⟨K, hK, fun x ↦ ?_⟩
  let f : ℝ → ℝ≥0∞ := fun t ↦ (‖if ht : 0 < t then
    A.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate ht F).1) x else 0‖₊ : ℝ≥0∞) ^ 2
  have hf_meas : Measurable f :=
    (measurable_of_continuousOn_Ioi_eq_zero
      (ENNReal.continuous_coe.comp_continuousOn (continuous_nnNorm.comp_continuousOn
        (hA.continuousOn_sectorCalc_hInftyRealDilate_apply h.angle_lt h.lt_pi.le hF x)))
      fun t ht ↦ by simp [not_lt.mpr ht]).pow_const 2
  have hdyadic : ∀ (N : ℕ) (t : ℝ), 0 < t →
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f ((2 : ℝ) ^ k * t) ≤
        ENNReal.ofReal ((K₀ * C₁) ^ 2) * (‖x‖₊ : ℝ≥0∞) ^ 2 := fun N t ht ↦ by
    let e : Fin (2 * N + 1) → ℤ := fun j ↦ (j : ℤ) - N
    let v : Fin (2 * N + 1) → H := fun j ↦
      A.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate (mul_pos (zpow_pos two_pos (e j)) ht) F).1)
        x
    have hrad_le : ∀ ε : Fin (2 * N + 1) → Bool,
        ‖∑ j : Fin (2 * N + 1), (if ε j then (1 : ℂ) else -1) • v j‖ ≤ K₀ * C₁ * ‖x‖ := fun ε ↦ by
      let g : HInftyBanachAlg (openSector θ) := ∑ j : Fin (2 * N + 1),
        (if ε j then (1 : ℂ) else -1) •
          hInftyRealDilate (mul_pos (zpow_pos two_pos (e j)) ht) F
      have hg_term : ∀ j : Fin (2 * N + 1),
          (if ε j then (1 : ℂ) else -1) •
            hInftyRealDilate (mul_pos (zpow_pos two_pos (e j)) ht) F ∈ HInftyZeroIdeal θ :=
        fun j ↦ by
          rw [Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ (Complex.hInftyRealDilate_mem_hInftyZeroIdeal _ hF)
      have hg_mem : g ∈ HInftyZeroIdeal θ := Ideal.sum_mem _ fun j _ ↦ hg_term j
      have hg_norm : ‖g‖ ≤ C₁ := by
        refine (BoundedContinuousFunction.norm_le hC₁.le).mpr fun z ↦ ?_
        have hzn : 0 < ‖z.1‖ := norm_pos_iff.mpr (Complex.mem_openSector_iff.mp z.2).1
        have hval : g.1 z = ∑ j : Fin (2 * N + 1), (if ε j then (1 : ℂ) else -1) *
            bcfZeroExtend F.1 (((((2 : ℝ) ^ e j * t) : ℝ) : ℂ) * z.1) := by
          have hcoe : g.1 = ∑ j : Fin (2 * N + 1),
              (if ε j then (1 : ℂ) else -1) •
                (hInftyRealDilate (mul_pos (zpow_pos two_pos (e j)) ht) F).1 := by
            change (HInftyBanachAlg (openSector θ)).val g = _
            dsimp only [g]
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ rfl
          rw [hcoe, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.coe_hInftyRealDilate_apply,
            Complex.bcfZeroExtend_of_mem F.1
              ((Complex.ofReal_mul_mem_openSector_iff
                (mul_pos (zpow_pos two_pos (e j)) ht)).mpr z.2)]
        change ‖g.1 z‖ ≤ C₁
        rw [hval]
        calc ‖∑ j : Fin (2 * N + 1), (if ε j then (1 : ℂ) else -1) *
              bcfZeroExtend F.1 (((((2 : ℝ) ^ e j * t) : ℝ) : ℂ) * z.1)‖
            ≤ ∑ j : Fin (2 * N + 1), ‖(if ε j then (1 : ℂ) else -1) *
                bcfZeroExtend F.1 (((((2 : ℝ) ^ e j * t) : ℝ) : ℂ) * z.1)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j : Fin (2 * N + 1), c *
                min (((2 : ℝ) ^ e j * (t * ‖z.1‖)) ^ s) (((2 : ℝ) ^ e j * (t * ‖z.1‖)) ^ (-s)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hpos := mul_pos (zpow_pos two_pos (e j)) ht
              have hε1 : ‖(if ε j then (1 : ℂ) else -1)‖ = 1 := by cases ε j <;> simp
              rw [norm_mul, hε1, one_mul]
              have hb := hFb _ ((Complex.ofReal_mul_mem_openSector_iff hpos).mpr z.2)
              rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_assoc] at hb
          _ = c * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                min (((2 : ℝ) ^ k * (t * ‖z.1‖)) ^ s) (((2 : ℝ) ^ k * (t * ‖z.1‖)) ^ (-s)) := by
              rw [← Finset.mul_sum]; congr 1
              refine Finset.sum_bij (fun j _ ↦ e j)
                (fun j _ ↦ Finset.mem_Icc.mpr ⟨by dsimp [e]; omega, by dsimp [e]; omega⟩)
                (fun j₁ _ j₂ _ h ↦ Fin.ext (by dsimp [e] at h; omega))
                (fun k hk ↦ ⟨⟨(k + N).toNat, by
                    have := Finset.mem_Icc.mp hk; omega⟩,
                  Finset.mem_univ _, by have := Finset.mem_Icc.mp hk; dsimp [e]; omega⟩)
                (fun _ _ ↦ rfl)
          _ ≤ C₁ := mul_le_mul_of_nonneg_left
                (sum_dyadic_min_rpow_le hs (mul_pos ht hzn) N) hc.le
      have hcalc_eq : A.sectorCalc ω θ (bcfZeroExtend g.1) x =
          ∑ j : Fin (2 * N + 1), (if ε j then (1 : ℂ) else -1) • v j := by
        dsimp only [g]
        rw [hA.sectorCalc_hInfty_sum h.angle_lt h.lt_pi.le Finset.univ _ fun j _ ↦ hg_term j,
          sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sectorCalc_congr hA.nonneg h.angle_lt fun z hz ↦
            Complex.bcfZeroExtend_smul_of_mem _ _ hz, sectorCalc_smul, _root_.smul_apply]
      rw [← hcalc_eq]
      exact ((A.sectorCalc ω θ (bcfZeroExtend g.1)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right ((hK₀b g hg_mem).trans
          (mul_le_mul_of_nonneg_left hg_norm hK₀.le)) (norm_nonneg x))
    have hsum_real : ∑ j : Fin (2 * N + 1), ‖v j‖ ^ 2 ≤ (K₀ * C₁ * ‖x‖) ^ 2 := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * N + 1) := pow_pos two_pos _
      have hsum_eps : ∑ ε : Fin (2 * N + 1) → Bool,
          ‖∑ j : Fin (2 * N + 1), (if ε j then (1 : ℂ) else -1) • v j‖ ^ 2 ≤
          (2 : ℝ) ^ (2 * N + 1) * (K₀ * C₁ * ‖x‖) ^ 2 := by
        calc _ ≤ ∑ _ε : Fin (2 * N + 1) → Bool, (K₀ * C₁ * ‖x‖) ^ 2 :=
              Finset.sum_le_sum fun ε _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrad_le ε) 2
          _ = (2 : ℝ) ^ (2 * N + 1) * (K₀ * C₁ * ‖x‖) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [rademacher_orthogonality v] at hsum_eps
      exact le_of_mul_le_mul_left hsum_eps h2pos
    have hbij_eq : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f ((2 : ℝ) ^ k * t) =
        ENNReal.ofReal (∑ j : Fin (2 * N + 1), ‖v j‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      refine (Finset.sum_bij (fun j _ ↦ e j)
        (fun j _ ↦ Finset.mem_Icc.mpr ⟨by dsimp [e]; omega, by dsimp [e]; omega⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by dsimp [e] at h; omega))
        (fun k hk ↦ ⟨⟨(k + N).toNat, by have := Finset.mem_Icc.mp hk; omega⟩,
          Finset.mem_univ _, by have := Finset.mem_Icc.mp hk; dsimp [e]; omega⟩)
        (fun j _ ↦ by
          have hpos := mul_pos (zpow_pos two_pos (e j)) ht
          dsimp only [f, v]
          simp only [hpos, ↓reduceDIte, ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_coe_nnreal, coe_nnNorm])).symm
    rw [hbij_eq]
    refine (ENNReal.ofReal_le_ofReal hsum_real).trans_eq ?_
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg x),
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  have hsq_le : A.sectorialSquareFunction ω θ F x ^ 2 ≤
      (ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞)) ^ 2 := by
    rw [sectorialSquareFunction_sq]
    change ∫⁻ t, f t ∂posMulHaar ≤ _
    rw [lintegral_posMulHaar_eq_iSup_Ioc_pow_two hf_meas]
    refine iSup_le fun N ↦ ?_
    rw [lintegral_posMulHaar_Ioc_pow_two_eq hf_meas N]
    calc ∫⁻ t in Ioc (1 : ℝ) 2, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            f ((2 : ℝ) ^ k * t) ∂posMulHaar
        ≤ ∫⁻ _ in Ioc (1 : ℝ) 2, ENNReal.ofReal ((K₀ * C₁) ^ 2) * (‖x‖₊ : ℝ≥0∞) ^ 2 ∂posMulHaar :=
          setLIntegral_mono' measurableSet_Ioc fun t ht ↦ hdyadic N t (zero_lt_one.trans ht.1)
      _ = ENNReal.ofReal ((K₀ * C₁) ^ 2) * (‖x‖₊ : ℝ≥0∞) ^ 2 * posMulHaar (Ioc (1 : ℝ) 2) :=
          setLIntegral_const _ _
      _ = (ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞)) ^ 2 := by
          rw [posMulHaar_Ioc_one_two, mul_right_comm, ← ENNReal.ofReal_mul (sq_nonneg _),
            mul_pow (ENNReal.ofReal K), ← ENNReal.ofReal_pow hK.le]
          congr 2; dsimp only [K]; rw [mul_pow (Real.sqrt _), Real.sq_sqrt hlog2.le]; ring
  calc A.sectorialSquareFunction ω θ F x
      = (A.sectorialSquareFunction ω θ F x ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
          ENNReal.rpow_one]
    _ ≤ ((ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞)) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq_le (by positivity)
    _ = ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞) := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
          ENNReal.rpow_one]

private lemma norm_sectorCalc_realDilate_mul_realDilate_le (hA : A.IsSectorialOfAngle ω)
    {ϑ : ℝ} (hωϑ : ω < ϑ) (hϑ : ϑ ≤ Real.pi)
    {F G : HInftyBanachAlg (openSector ϑ)}
    (hF : F ∈ HInftyZeroIdeal ϑ) (hG : G ∈ HInftyZeroIdeal ϑ) :
    ∃ (δ M : ℝ), 0 < δ ∧ 0 < M ∧ ∀ {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t),
      ‖A.sectorCalc ω ϑ (bcfZeroExtend (hInftyRealDilate hτ F * hInftyRealDilate ht G).1)‖ ≤
        M * min ((τ / t) ^ δ) ((t / τ) ^ δ) := by
  obtain ⟨sF, hsF, cF, hcF, hFb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hF)
  obtain ⟨sG, hsG, cG, hcG, hGb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hG)
  set s₀ : ℝ := min sF sG; have hs₀ : 0 < s₀ := lt_min hsF hsG
  set δ : ℝ := s₀ / 2; have hδ : 0 < δ := half_pos hs₀
  let γ : ℝ := (ω + ϑ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγϑ : γ < ϑ := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  obtain ⟨K, _, hKb⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2) (by linarith) (by linarith)
  set Mγ : ℝ := max K 1
  have hMγ : 0 < Mγ := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hres : ∀ α : ℝ, |α| = γ → ∀ u : ℝ, 0 < u →
      ‖sectorRay α u • A.resolvent (sectorRay α u)‖ ≤ Mγ := fun α hα u hu ↦
    (hKb _ (Complex.sectorRay_notMem_closedSector hu (by linarith) (by linarith))).trans
      (le_max_left K 1)
  refine ⟨δ, 2 * cF * cG * Mγ / (Real.pi * δ), hδ, by positivity, fun {τ t} hτ ht ↦ ?_⟩
  rw [sectorCalc_def]
  refine (hA.norm_dunfordSectorIntegral_le_of_mul_decay hωγ hγϑ hϑ hδ
    (c := cF * cG * min ((τ / t) ^ δ) ((t / τ) ^ δ)) (by positivity)
    (a := Real.sqrt (τ * t)) (Real.sqrt_pos.mpr (mul_pos hτ ht))
    (hInftyRealDilate hτ F * hInftyRealDilate ht G).2.continuousOn
    (fun z hz ↦ ?_) (hres γ (abs_of_pos hγ0))
    (hres (-γ) (by rw [abs_neg, abs_of_pos hγ0]))).trans_eq (by ring)
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hz).1
  rw [Complex.bcfZeroExtend_mul_of_mem _ _ hz, norm_mul,
    Complex.bcfZeroExtend_of_mem (hInftyRealDilate hτ F).1 hz,
    Complex.bcfZeroExtend_of_mem (hInftyRealDilate ht G).1 hz,
    Complex.coe_hInftyRealDilate_apply, Complex.coe_hInftyRealDilate_apply,
    ← Complex.bcfZeroExtend_of_mem F.1 ((Complex.ofReal_mul_mem_openSector_iff hτ).mpr hz),
    ← Complex.bcfZeroExtend_of_mem G.1 ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hz)]
  have h1 : ‖bcfZeroExtend F.1 ((τ : ℂ) * z)‖ ≤ cF * min ((τ * ‖z‖) ^ s₀) ((τ * ‖z‖) ^ (-s₀)) := by
    have hb := hFb _ ((Complex.ofReal_mul_mem_openSector_iff hτ).mpr hz)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (min_rpow_mono_exponent (mul_pos hτ hzn) hs₀.le (min_le_left sF sG)) hcF.le)
  have h2 : ‖bcfZeroExtend G.1 ((t : ℂ) * z)‖ ≤ cG * min ((t * ‖z‖) ^ s₀) ((t * ‖z‖) ^ (-s₀)) := by
    have hb := hGb _ ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hz)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (min_rpow_mono_exponent (mul_pos ht hzn) hs₀.le (min_le_right sF sG)) hcG.le)
  have h12 : ‖bcfZeroExtend F.1 ((τ : ℂ) * z)‖ * ‖bcfZeroExtend G.1 ((t : ℂ) * z)‖ ≤
      (cF * cG) * (min ((τ * ‖z‖) ^ s₀) ((τ * ‖z‖) ^ (-s₀)) *
        min ((t * ‖z‖) ^ s₀) ((t * ‖z‖) ^ (-s₀))) :=
    (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact h12.trans ((mul_le_mul_of_nonneg_left (min_rpow_mul_product_le hs₀ hτ ht hzn)
    (mul_nonneg hcF.le hcG.le)).trans_eq (by dsimp only [δ]; ring))

end HilbertMcIntoshNoComplete

section HilbertMcIntoshPrivate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {ω : ℝ}

private lemma exists_riesz_squareFunction_rep (hA : A.IsSectorialOfAngle ω)
    {ϑ : ℝ} (hωϑ : ω < ϑ) (hϑ : ϑ < Real.pi)
    {F : HInftyBanachAlg (openSector ϑ)} (hF : F ∈ HInftyZeroIdeal ϑ)
    {C : ℝ} (hC : 0 < C)
    (hequiv : ∀ x : H, ENNReal.ofReal C⁻¹ * (‖x‖₊ : ℝ≥0∞) ≤ A.sectorialSquareFunction ω ϑ F x ∧
      A.sectorialSquareFunction ω ϑ F x ≤ ENNReal.ofReal C * (‖x‖₊ : ℝ≥0∞)) :
    ∃ J : H →L[ℂ] Lp H 2 posMulHaar,
      (∀ x : H, ENNReal.ofReal ‖J x‖ = A.sectorialSquareFunction ω ϑ F x) ∧
      ∀ y : H, ∃ u : Lp H 2 posMulHaar, ‖u‖ ≤ C * ‖y‖ ∧ ∀ z : H, ⟪u, J z⟫_ℂ = ⟪y, z⟫_ℂ := by
  let jFun : H → ℝ → H := fun x t ↦ if ht : 0 < t then
    A.sectorCalc ω ϑ (bcfZeroExtend (hInftyRealDilate ht F).1) x else 0
  have hj_aesm : ∀ x : H, AEStronglyMeasurable (jFun x) posMulHaar := fun x ↦ by
    rw [posMulHaar_def]
    exact ((hA.continuousOn_sectorCalc_hInftyRealDilate_apply hωϑ hϑ.le hF x).aestronglyMeasurable
      measurableSet_Ioi).mono_ac (withDensity_absolutelyContinuous _ _)
  have hj_eLp : ∀ x : H, eLpNorm (jFun x) 2 posMulHaar = A.sectorialSquareFunction ω ϑ F x :=
    fun x ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top (hj_aesm x),
        sectorialSquareFunction_def]
      simp only [ENNReal.toReal_ofNat]
      congr 1; exact lintegral_congr fun t ↦ by
        rw [eNorm_eq_nnNorm, ENNReal.rpow_two]
  have hj_memLp : ∀ x : H, MemLp (jFun x) 2 posMulHaar := fun x ↦ by
    rw [MemLp, hj_eLp x]
    exact (hequiv x).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  let Jlin : H →ₗ[ℂ] Lp H 2 posMulHaar :=
    { toFun := fun x ↦ (hj_memLp x).toLp (jFun x)
      map_add' := fun x y ↦ by
        refine Lp.ext ?_
        filter_upwards [(hj_memLp (x + y)).coeFn_toLp, Lp.coeFn_add ((hj_memLp x).toLp (jFun x))
          ((hj_memLp y).toLp (jFun y)), (hj_memLp x).coeFn_toLp, (hj_memLp y).coeFn_toLp]
          with t h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        dsimp only [jFun]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        refine Lp.ext ?_
        filter_upwards [(hj_memLp (c • x)).coeFn_toLp, Lp.coeFn_smul c ((hj_memLp x).toLp (jFun x)),
          (hj_memLp x).coeFn_toLp] with t h1 h2 h3
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3]
        dsimp only [jFun]; split_ifs <;> simp }
  have hJ_norm_eq : ∀ x : H, ENNReal.ofReal ‖Jlin x‖ = A.sectorialSquareFunction ω ϑ F x := fun x ↦
    by rw [show Jlin x = (hj_memLp x).toLp (jFun x) from rfl, Lp.norm_toLp, hj_eLp x,
      ENNReal.ofReal_toReal ((hequiv x).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)).ne]
  have hJ_le : ∀ x : H, ‖Jlin x‖ ≤ C * ‖x‖ := fun x ↦ by
    have h1 := (hJ_norm_eq x).le.trans (hequiv x).2
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_mul hC.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (norm_nonneg x))).mp h1
  have hJ_ge : ∀ x : H, ‖x‖ ≤ C * ‖Jlin x‖ := fun x ↦ by
    have h1 := (hequiv x).1.trans (hJ_norm_eq x).symm.le
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le)] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h1
    calc ‖x‖ = C * (C⁻¹ * ‖x‖) := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
      _ ≤ C * ‖Jlin x‖ := mul_le_mul_of_nonneg_left h2 hC.le
  let J : H →L[ℂ] Lp H 2 posMulHaar := LinearMap.mkContinuous Jlin C hJ_le
  have hJ_inj : Function.Injective J := fun x₁ x₂ h12 ↦ by
    have h0 : ‖x₁ - x₂‖ ≤ 0 := by
      have := hJ_ge (x₁ - x₂)
      change ‖x₁ - x₂‖ ≤ C * ‖J (x₁ - x₂)‖ at this
      rwa [J.map_sub, h12, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  let H₀ : Submodule ℂ (Lp H 2 posMulHaar) := LinearMap.range J.toLinearMap
  have hH₀_closed : _root_.IsClosed (H₀ : Set (Lp H 2 posMulHaar)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u v hu hv
    have hex : ∀ n : ℕ, ∃ x : H, J x = u n := fun n ↦ LinearMap.mem_range.mp (hu n)
    choose x hx using hex
    have hxc : CauchySeq x := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq (ε / C) (div_pos hε hC)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖x m - x n‖ ≤ C * ‖J (x m - x n)‖ := hJ_ge (x m - x n)
        _ = C * dist (u m) (u n) := by rw [J.map_sub, hx m, hx n, dist_eq_norm]
        _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN m hm n hn) hC
        _ = ε := mul_div_cancel₀ ε hC.ne'
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hxc
    have hJx : Tendsto (fun n ↦ u n) atTop (𝓝 (J x₀)) :=
      ((J.continuous.tendsto x₀).comp hx₀).congr fun n ↦ hx n
    rw [tendsto_nhds_unique hv hJx]
    exact LinearMap.mem_range_self J.toLinearMap x₀
  have : CompleteSpace H₀ := hH₀_closed.completeSpace_coe
  refine ⟨J, hJ_norm_eq, fun y ↦ ?_⟩
  have hchoose : ∀ v : H₀, J (Classical.choose v.2) = v.1 := fun v ↦ Classical.choose_spec v.2
  let φ : H₀ →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun v ↦ ⟪y, Classical.choose v.2⟫_ℂ
      map_add' := fun v₁ v₂ ↦ by
        have heq : Classical.choose (v₁ + v₂).2 =
            Classical.choose v₁.2 + Classical.choose v₂.2 := hJ_inj <| by
          rw [J.map_add, hchoose (v₁ + v₂), hchoose v₁, hchoose v₂]; rfl
        rw [heq, inner_add_right]
      map_smul' := fun c v ↦ by
        have heq : Classical.choose (c • v).2 = c • Classical.choose v.2 := hJ_inj <| by
          rw [J.map_smul, hchoose (c • v), hchoose v]; rfl
        rw [heq, inner_smul_right]; rfl }
    (C * ‖y‖)
    (fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖⟪y, Classical.choose v.2⟫_ℂ‖
          ≤ ‖y‖ * ‖Classical.choose v.2‖ := norm_inner_le_norm _ _
        _ ≤ ‖y‖ * (C * ‖J (Classical.choose v.2)‖) :=
            mul_le_mul_of_nonneg_left (hJ_ge _) (norm_nonneg y)
        _ = C * ‖y‖ * ‖v‖ := by rw [hchoose v]; change _ = C * ‖y‖ * ‖(v : Lp H 2 posMulHaar)‖
                                ring)
  let u₀ : H₀ := (InnerProductSpace.toDual ℂ H₀).symm φ
  refine ⟨(u₀ : Lp H 2 posMulHaar), ?_, fun z ↦ ?_⟩
  · change ‖u₀‖ ≤ C * ‖y‖
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC.le (norm_nonneg y)) _
  · let Jz : H₀ := ⟨J z, LinearMap.mem_range_self J.toLinearMap z⟩
    have h1 : ⟪u₀, Jz⟫_ℂ = φ Jz := InnerProductSpace.toDual_symm_apply
    change ⟪u₀, Jz⟫_ℂ = ⟪y, z⟫_ℂ
    rw [h1]
    dsimp only [φ, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    exact hJ_inj (hchoose Jz)

private lemma exists_dualSquareFunction_le_of_norm_equiv (hA : A.IsSectorialOfAngle ω)
    {ϑ : ℝ} (hωϑ : ω < ϑ) (hϑ : ϑ < Real.pi)
    {F : HInftyBanachAlg (openSector ϑ)} (hF : F ∈ HInftyZeroIdeal ϑ)
    {C : ℝ} (hC : 0 < C)
    (hequiv : ∀ x : H, ENNReal.ofReal C⁻¹ * (‖x‖₊ : ℝ≥0∞) ≤ A.sectorialSquareFunction ω ϑ F x ∧
      A.sectorialSquareFunction ω ϑ F x ≤ ENNReal.ofReal C * (‖x‖₊ : ℝ≥0∞)) :
    ∃ K > 0, ∀ y : H,
      A.dualSectorialSquareFunction ω ϑ F y ≤ ENNReal.ofReal K * (‖y‖₊ : ℝ≥0∞) := by
  obtain ⟨J, hJ_norm_eq, hriesz⟩ :=
    hA.exists_riesz_squareFunction_rep hωϑ hϑ hF hC hequiv
  set Fsharp := hInftyConjReflect ϑ F
  have hFsharp : Fsharp ∈ HInftyZeroIdeal ϑ := Complex.hInftyConjReflect_mem_hInftyZeroIdeal hF
  obtain ⟨δ, M₀, hδ, hM₀, hM₀b⟩ := hA.norm_sectorCalc_realDilate_mul_realDilate_le hωϑ hϑ.le hF
    hFsharp
  set K : ℝ := C * (M₀ * (2 / δ))
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun y ↦ ?_⟩
  obtain ⟨u, hu_norm, hu_eq⟩ := hriesz y
  let w : ℝ → H := fun t ↦ if ht : 0 < t then
    A.adjoint.sectorCalc ω ϑ (bcfZeroExtend (hInftyRealDilate ht F).1) y else 0
  have hw_cont : ContinuousOn w (Ioi (0 : ℝ)) :=
    hA.adjoint.continuousOn_sectorCalc_hInftyRealDilate_apply hωϑ hϑ.le hF y
  have hw_nn_meas : Measurable (fun t : ℝ ↦ (‖w t‖₊ : ℝ≥0∞)) :=
    measurable_of_continuousOn_Ioi_eq_zero
      (ENNReal.continuous_coe.comp_continuousOn (continuous_nnNorm.comp_continuousOn hw_cont))
      fun t ht ↦ by simp [w, not_lt.mpr ht]
  have hIoc_bound : ∀ (a b : ℝ), 0 < a → a ≤ b →
      ∫⁻ t in Ioc a b, (‖w t‖₊ : ℝ≥0∞) ^ 2 ∂posMulHaar ≤
        (ENNReal.ofReal K * (‖y‖₊ : ℝ≥0∞)) ^ 2 := fun a b ha hab ↦ by
    let g : ℝ → H := fun t ↦ if ht : 0 < t then
      A.sectorCalc ω ϑ (bcfZeroExtend (hInftyRealDilate ht Fsharp).1) (w t) else 0
    have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) :=
      ((hA.continuousOn_sectorCalc_hInftyRealDilate hωϑ hϑ.le hFsharp).clm_apply hw_cont).congr
        fun t (ht : 0 < t) ↦ by simp only [g, ht, ↓reduceDIte]
    have hg_int : IntegrableOn g (Ioc a b) posMulHaar :=
      integrableOn_Ioc_posMulHaar_of_continuousOn ha hg_cont
    have hw2_int : IntegrableOn (fun t : ℝ ↦ ‖w t‖ ^ 2) (Ioc a b) posMulHaar :=
      integrableOn_Ioc_posMulHaar_of_continuousOn ha (hw_cont.norm.pow 2)
    set I : ℝ := ∫ t in Ioc a b, ‖w t‖ ^ 2 ∂posMulHaar
    have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    have hI_lin : ∫⁻ t in Ioc a b, (‖w t‖₊ : ℝ≥0∞) ^ 2 ∂posMulHaar = ENNReal.ofReal I := by
      rw [ofReal_integral_eq_lintegral_ofReal hw2_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    let z : H := ∫ t in Ioc a b, g t ∂posMulHaar
    have hinner_eq : ⟪y, z⟫_ℂ = (I : ℂ) := by
      change (innerSL ℂ y) (∫ t in Ioc a b, g t ∂posMulHaar) =
        Complex.ofRealCLM (∫ t in Ioc a b, ‖w t‖ ^ 2 ∂posMulHaar)
      rw [← (innerSL ℂ y).integral_comp_comm hg_int, ← Complex.ofRealCLM.integral_comp_comm hw2_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 < t := lt_trans ha ht.1
      change ⟪y, g t⟫_ℂ = ((‖w t‖ ^ 2 : ℝ) : ℂ)
      dsimp only [g]
      simp only [ht0, ↓reduceDIte]
      rw [← ContinuousLinearMap.adjoint_inner_left,
        ← hA.sectorCalc_adjoint hωϑ hϑ.le
          (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht0 hFsharp),
        show hInftyConjReflect ϑ (hInftyRealDilate ht0 Fsharp) = hInftyRealDilate ht0 F by
          ext ζ; simp only [Complex.coe_hInftyConjReflect_apply, Complex.coe_hInftyRealDilate_apply,
            Fsharp, starRingEnd_self_apply]
          congr 1; exact Subtype.ext (by simp [map_mul, Complex.conj_ofReal])]
      have hw_eq : A.adjoint.sectorCalc ω ϑ (bcfZeroExtend (hInftyRealDilate ht0 F).1) y = w t := by
        dsimp only [w]; simp only [ht0, ↓reduceDIte]
      rw [hw_eq, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    have hJz_le : ‖J z‖ ≤ M₀ * (2 / δ) * Real.sqrt I := by
      have hschur : A.sectorialSquareFunction ω ϑ F z ≤
          ENNReal.ofReal (M₀ * (2 / δ)) *
            (∫⁻ t, ((Ioc a b).indicator (fun t ↦ (‖w t‖₊ : ℝ≥0∞)) t) ^ 2 ∂posMulHaar) ^
              (1 / 2 : ℝ) := by
        rw [sectorialSquareFunction_def]
        refine rpow_half_lintegral_sq_le_of_le_twoSidedPowerConv hδ hM₀.le
          (hw_nn_meas.indicator measurableSet_Ioc).aemeasurable
          fun τ hτ ↦ ?_
        simp only [hτ, ↓reduceDIte]
        set Tτ := A.sectorCalc ω ϑ (bcfZeroExtend (hInftyRealDilate hτ F).1)
        rw [show Tτ z = ∫ t in Ioc a b, Tτ (g t) ∂posMulHaar from
          (Tτ.integral_comp_comm hg_int).symm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        refine ((ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq
          (ofReal_integral_eq_lintegral_ofReal (Tτ.integrable_comp hg_int).norm
            (ae_of_all _ fun _ ↦ norm_nonneg _))).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : t ∈ Ioc a b
        · have ht0 : 0 < t := lt_trans ha ht.1
          rw [indicator_of_mem ht, indicator_of_mem ht, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
            ← ENNReal.ofReal_mul (le_min (Real.rpow_nonneg (div_nonneg hτ.le ht0.le) _)
              (Real.rpow_nonneg (div_nonneg ht0.le hτ.le) _)),
            ← ENNReal.ofReal_mul hM₀.le]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [g, Tτ]; simp only [ht0, ↓reduceDIte]
          rw [← ContinuousLinearMap.comp_apply,
            ← hA.sectorCalc_mul hωϑ hϑ.le (Complex.hInftyRealDilate_mem_hInftyZeroIdeal hτ hF)
              (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht0 hFsharp)]
          exact ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hM₀b hτ ht0) (norm_nonneg _))).trans_eq (mul_assoc _ _ _)
        · rw [indicator_of_notMem ht]; exact bot_le
      have hind_sq : (∫⁻ t, ((Ioc a b).indicator (fun t ↦ (‖w t‖₊ : ℝ≥0∞)) t) ^ 2 ∂posMulHaar) ^
          (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt I) := by
        rw [show (fun t : ℝ ↦ ((Ioc a b).indicator (fun t ↦ (‖w t‖₊ : ℝ≥0∞)) t) ^ 2) =
            (Ioc a b).indicator (fun t ↦ (‖w t‖₊ : ℝ≥0∞) ^ 2) by
              ext t; by_cases ht : t ∈ Ioc a b <;> simp [ht],
          lintegral_indicator measurableSet_Ioc, hI_lin, Real.sqrt_eq_rpow,
          ENNReal.ofReal_rpow_of_nonneg hI_nn (by norm_num)]
      rw [← hJ_norm_eq z, hind_sq, ← ENNReal.ofReal_mul (by positivity)] at hschur
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hschur
    have hI_le : I ≤ K * ‖y‖ * Real.sqrt I := by
      calc I = ‖⟪y, z⟫_ℂ‖ := by
            rw [hinner_eq, Complex.norm_real, Real.norm_of_nonneg hI_nn]
        _ = ‖⟪u, J z⟫_ℂ‖ := by rw [hu_eq z]
        _ ≤ ‖u‖ * ‖J z‖ := norm_inner_le_norm u (J z)
        _ ≤ (C * ‖y‖) * (M₀ * (2 / δ) * Real.sqrt I) :=
            mul_le_mul hu_norm hJz_le (norm_nonneg _) (by positivity)
        _ = K * ‖y‖ * Real.sqrt I := by dsimp only [K]; ring
    have hsqrt_le : Real.sqrt I ≤ K * ‖y‖ := by
      by_cases hI0 : Real.sqrt I = 0
      · rw [hI0]; exact mul_nonneg hK.le (norm_nonneg y)
      · have hpos : 0 < Real.sqrt I := lt_of_le_of_ne (Real.sqrt_nonneg I) (Ne.symm hI0)
        have hsq : Real.sqrt I * Real.sqrt I ≤ K * ‖y‖ * Real.sqrt I := by
          rwa [Real.mul_self_sqrt hI_nn]
        exact le_of_mul_le_mul_right hsq hpos
    have hI_sq : I ≤ (K * ‖y‖) ^ 2 := by
      rw [← Real.sq_sqrt hI_nn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg I) hsqrt_le 2
    rw [hI_lin]
    refine (ENNReal.ofReal_le_ofReal hI_sq).trans_eq ?_
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg K), ENNReal.ofReal_pow hK.le,
      ENNReal.ofReal_pow (norm_nonneg y), ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, mul_pow]
  have hf_meas : Measurable (fun t : ℝ ↦ (‖w t‖₊ : ℝ≥0∞) ^ 2) := hw_nn_meas.pow_const 2
  have hsq : A.dualSectorialSquareFunction ω ϑ F y ^ 2 ≤ (ENNReal.ofReal K * (‖y‖₊ : ℝ≥0∞)) ^ 2 :=
    by
      rw [dualSectorialSquareFunction_sq]
      change ∫⁻ t, (‖w t‖₊ : ℝ≥0∞) ^ 2 ∂posMulHaar ≤ _
      rw [lintegral_posMulHaar_eq_iSup_Ioc_pow_two hf_meas]
      exact iSup_le fun N ↦ hIoc_bound _ _ (zpow_pos two_pos _)
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  calc A.dualSectorialSquareFunction ω ϑ F y
      = (A.dualSectorialSquareFunction ω ϑ F y ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
          ENNReal.rpow_one]
    _ ≤ ((ENNReal.ofReal K * (‖y‖₊ : ℝ≥0∞)) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by positivity)
    _ = ENNReal.ofReal K * (‖y‖₊ : ℝ≥0∞) := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
          ENNReal.rpow_one]

end HilbertMcIntoshPrivate

section HilbertMcIntoshPublic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {ω : ℝ}

/-- **McIntosh's Hilbert-space characterization of bounded $H^\infty$-functional calculus**:
for an injective sectorial operator $A$ of angle $\omega \in [0, \pi)$ on a complex Hilbert space
$H$ and $\theta \in (\omega, \pi)$, the following five assertions are equivalent:
1. $A$ admits a bounded $H^\infty(\Sigma_\theta)$ functional calculus;
2. every pair of nonzero symbols $F \in H^\infty_0(\Sigma_{\vartheta_1})$,
   $G \in H^\infty_0(\Sigma_{\vartheta_2})$ ($\vartheta_1, \vartheta_2 \in (\omega, \pi)$) satisfies
   primal and dual square-function estimates $\|x\|_F \le K \|x\|$ and $\|x\|^*_G \le K \|x\|$;
3. some pair of nonzero symbols $F, G$ satisfies primal and dual square-function estimates;
4. every nonzero symbol $F \in H^\infty_0(\Sigma_\vartheta)$ ($\vartheta \in (\omega, \pi)$)
   defines an equivalent norm $C^{-1}\|x\| \le \|x\|_F \le C\|x\|$;
5. some nonzero symbol $F \in H^\infty_0(\Sigma_\vartheta)$ defines an equivalent norm. -/
theorem hasBoundedHInftyCalculus_hilbert_tfae (hA : A.IsSectorialOfAngle ω) (hker : A.ker = ⊥)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) :
    List.TFAE
      [A.HasBoundedHInftyCalculus ω θ,
       ∀ ϑ₁ ∈ Set.Ioo ω Real.pi, ∀ ϑ₂ ∈ Set.Ioo ω Real.pi,
         ∀ F : Complex.HInftyBanachAlg (Complex.openSector ϑ₁),
           F ∈ Complex.HInftyZeroIdeal ϑ₁ → F ≠ 0 →
         ∀ G : Complex.HInftyBanachAlg (Complex.openSector ϑ₂),
           G ∈ Complex.HInftyZeroIdeal ϑ₂ → G ≠ 0 →
         ∃ K > 0, ∀ x : H,
           A.sectorialSquareFunction ω ϑ₁ F x ≤ ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞) ∧
           A.dualSectorialSquareFunction ω ϑ₂ G x ≤ ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞),
       ∃ ϑ₁ ∈ Set.Ioo ω Real.pi, ∃ ϑ₂ ∈ Set.Ioo ω Real.pi,
         ∃ F : Complex.HInftyBanachAlg (Complex.openSector ϑ₁),
           F ∈ Complex.HInftyZeroIdeal ϑ₁ ∧ F ≠ 0 ∧
         ∃ G : Complex.HInftyBanachAlg (Complex.openSector ϑ₂),
           G ∈ Complex.HInftyZeroIdeal ϑ₂ ∧ G ≠ 0 ∧
         ∃ K > 0, ∀ x : H,
           A.sectorialSquareFunction ω ϑ₁ F x ≤ ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞) ∧
           A.dualSectorialSquareFunction ω ϑ₂ G x ≤ ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞),
       ∀ ϑ ∈ Set.Ioo ω Real.pi,
         ∀ F : Complex.HInftyBanachAlg (Complex.openSector ϑ),
           F ∈ Complex.HInftyZeroIdeal ϑ → F ≠ 0 →
         ∃ C > 0, ∀ x : H,
           ENNReal.ofReal C⁻¹ * (‖x‖₊ : ℝ≥0∞) ≤ A.sectorialSquareFunction ω ϑ F x ∧
           A.sectorialSquareFunction ω ϑ F x ≤ ENNReal.ofReal C * (‖x‖₊ : ℝ≥0∞),
       ∃ ϑ ∈ Set.Ioo ω Real.pi,
         ∃ F : Complex.HInftyBanachAlg (Complex.openSector ϑ),
           F ∈ Complex.HInftyZeroIdeal ϑ ∧ F ≠ 0 ∧
         ∃ C > 0, ∀ x : H,
           ENNReal.ofReal C⁻¹ * (‖x‖₊ : ℝ≥0∞) ≤ A.sectorialSquareFunction ω ϑ F x ∧
           A.sectorialSquareFunction ω ϑ F x ≤ ENNReal.ofReal C * (‖x‖₊ : ℝ≥0∞)] := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  set φ := sectorRegularizer θ hθ
  have hφ : φ ∈ HInftyZeroIdeal θ := Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ
  have hφ_ne : φ ≠ 0 := sectorRegularizer_ne_zero hθ0 hθ
  tfae_have 1 → 3 := fun h ↦ by
    obtain ⟨K₁, hK₁, h1⟩ := hA.exists_sectorialSquareFunction_le_of_hasBoundedHInftyCalculus h hφ
    obtain ⟨K₂, hK₂, h2⟩ := hA.adjoint.exists_sectorialSquareFunction_le_of_hasBoundedHInftyCalculus
      (hA.hasBoundedHInftyCalculus_adjoint h) hφ
    refine ⟨θ, ⟨hωθ, hθ⟩, θ, ⟨hωθ, hθ⟩, φ, hφ, hφ_ne, φ, hφ, hφ_ne, max K₁ K₂,
      lt_of_lt_of_le hK₁ (le_max_left K₁ K₂), fun x ↦ ⟨?_, ?_⟩⟩
    · exact (h1 x).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left K₁ K₂)) le_rfl)
    · rw [dualSectorialSquareFunction_def]
      exact (h2 x).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right K₁ K₂)) le_rfl)
  tfae_have 3 → 2 := fun ⟨ϑ₁, hϑ₁, ϑ₂, hϑ₂, F₀, hF₀, hF₀_ne, G₀, hG₀, hG₀_ne, K₀, hK₀, hK₀b⟩
      ϑ₁' hϑ₁' ϑ₂' hϑ₂' F hF hF_ne G hG hG_ne ↦ by
    obtain ⟨C₁, hC₁, hC₁e⟩ := hA.exists_sectorialSquareFunction_equiv_of_angles
      hϑ₁'.1 hϑ₁'.2 hϑ₁.1 hϑ₁.2 (hA.ker_eq_bot_iff_dense_range_hilbert.mp hker)
      hF hF_ne hF₀ hF₀_ne
    obtain ⟨C₂, hC₂, hC₂e⟩ := hA.exists_dualSectorialSquareFunction_equiv_of_angles
      hϑ₂'.1 hϑ₂'.2 hϑ₂.1 hϑ₂.2 hker hG hG_ne hG₀ hG₀_ne
    refine ⟨max (C₁ * K₀) (C₂ * K₀), lt_of_lt_of_le (mul_pos hC₁ hK₀) (le_max_left _ _),
      fun x ↦ ⟨?_, ?_⟩⟩
    · calc A.sectorialSquareFunction ω ϑ₁' F x
          ≤ ENNReal.ofReal C₁ * A.sectorialSquareFunction ω ϑ₁ F₀ x := (hC₁e x).2
        _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal K₀ * (‖x‖₊ : ℝ≥0∞)) :=
            mul_le_mul' le_rfl (hK₀b x).1
        _ = ENNReal.ofReal (C₁ * K₀) * (‖x‖₊ : ℝ≥0∞) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁.le]
        _ ≤ ENNReal.ofReal (max (C₁ * K₀) (C₂ * K₀)) * (‖x‖₊ : ℝ≥0∞) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
    · calc A.dualSectorialSquareFunction ω ϑ₂' G x
          ≤ ENNReal.ofReal C₂ * A.dualSectorialSquareFunction ω ϑ₂ G₀ x := (hC₂e x).2
        _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal K₀ * (‖x‖₊ : ℝ≥0∞)) :=
            mul_le_mul' le_rfl (hK₀b x).2
        _ = ENNReal.ofReal (C₂ * K₀) * (‖x‖₊ : ℝ≥0∞) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC₂.le]
        _ ≤ ENNReal.ofReal (max (C₁ * K₀) (C₂ * K₀)) * (‖x‖₊ : ℝ≥0∞) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl
  tfae_have 2 → 1 := fun hall ↦ by
    obtain ⟨K, hK, hKb⟩ := hall θ ⟨hωθ, hθ⟩ θ ⟨hωθ, hθ⟩ φ hφ hφ_ne φ hφ hφ_ne
    obtain ⟨C, hC, hpair⟩ := hA.exists_norm_inner_sectorCalc_le_mul_squareFunction hωθ hθ hker
      hφ hφ_ne hφ hφ_ne
    rw [hasBoundedHInftyCalculus_iff]
    refine ⟨hA, hωθ, hθ, C * K ^ 2, by positivity, fun f hf ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
    set y : H := A.sectorCalc ω θ (bcfZeroExtend f.1) x
    have h1 := (hpair f hf x y).trans (mul_le_mul' le_rfl (mul_le_mul' (hKb x).1 (hKb y).2))
    have hinner : ‖@inner ℂ H _ y y‖ = ‖y‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hinner, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm, coe_nnNorm] at h1
    have h2 : ENNReal.ofReal (‖y‖ ^ 2) ≤ ENNReal.ofReal (C * K ^ 2 * ‖f‖ * ‖x‖ * ‖y‖) := by
      refine h1.trans_eq ?_
      rw [← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul hK.le,
        ← ENNReal.ofReal_mul (mul_nonneg hK.le (norm_nonneg x)),
        ← ENNReal.ofReal_mul (mul_nonneg hC.le (norm_nonneg f))]
      congr 1; ring
    have h3 : ‖y‖ ^ 2 ≤ C * K ^ 2 * ‖f‖ * ‖x‖ * ‖y‖ :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    by_cases hy : ‖y‖ = 0
    · rw [hy]; positivity
    · exact le_of_mul_le_mul_right (by rwa [sq] at h3) (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy))
  tfae_have 2 → 4 := fun hall ϑ hϑ F hF hF_ne ↦ by
    obtain ⟨K, hK, hKb⟩ := hall ϑ hϑ ϑ hϑ F hF hF_ne F hF hF_ne
    obtain ⟨C₁, hC₁, hpair⟩ := hA.exists_norm_inner_le_mul_squareFunction hϑ.1 hϑ.2 hker
      hF hF_ne hF hF_ne
    set C : ℝ := max K (C₁ * K)
    have hC : 0 < C := lt_of_lt_of_le hK (le_max_left _ _)
    refine ⟨C, hC, fun x ↦ ⟨?_,
      (hKb x).1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)⟩⟩
    by_cases hx : x = 0
    · simp [hx]
    have hx_ne : (‖x‖₊ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hx)
    have h1 := (hpair x x).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hKb x).2))
    have hinner : ‖@inner ℂ H _ x x‖ = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hinner, ENNReal.ofReal_pow (norm_nonneg x),
      ← coe_nnNorm, ENNReal.ofReal_coe_nnreal, sq] at h1
    have h2 : (‖x‖₊ : ℝ≥0∞) * (‖x‖₊ : ℝ≥0∞) ≤
        (ENNReal.ofReal (C₁ * K) * A.sectorialSquareFunction ω ϑ F x) * (‖x‖₊ : ℝ≥0∞) := by
      refine h1.trans_eq ?_
      rw [ENNReal.ofReal_mul hC₁.le]
      ring
    have h3 : (‖x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (C₁ * K) * A.sectorialSquareFunction ω ϑ F x := by
      have := mul_le_mul' h2 (le_refl (‖x‖₊ : ℝ≥0∞)⁻¹)
      rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hx_ne ENNReal.coe_ne_top,
        mul_one, mul_one] at this
    calc ENNReal.ofReal C⁻¹ * (‖x‖₊ : ℝ≥0∞)
        ≤ ENNReal.ofReal (C₁ * K)⁻¹ * (‖x‖₊ : ℝ≥0∞) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal
            (inv_anti₀ (mul_pos hC₁ hK) (le_max_right _ _))) le_rfl
      _ ≤ ENNReal.ofReal (C₁ * K)⁻¹ *
            (ENNReal.ofReal (C₁ * K) * A.sectorialSquareFunction ω ϑ F x) :=
          mul_le_mul' le_rfl h3
      _ = A.sectorialSquareFunction ω ϑ F x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hC₁ hK).le),
            inv_mul_cancel₀ (mul_pos hC₁ hK).ne', ENNReal.ofReal_one, one_mul]
  tfae_have 4 → 5 := fun hall ↦ by
    obtain ⟨C, hC, hCb⟩ := hall θ ⟨hωθ, hθ⟩ φ hφ hφ_ne
    exact ⟨θ, ⟨hωθ, hθ⟩, φ, hφ, hφ_ne, C, hC, hCb⟩
  tfae_have 5 → 3 := fun ⟨ϑ, hϑ, F, hF, hF_ne, C, hC, hCb⟩ ↦ by
    obtain ⟨K, hK, hKb⟩ := hA.exists_dualSquareFunction_le_of_norm_equiv hϑ.1 hϑ.2 hF hC hCb
    exact ⟨ϑ, hϑ, ϑ, hϑ, F, hF, hF_ne, F, hF, hF_ne, max C K, lt_of_lt_of_le hC (le_max_left _ _),
      fun x ↦ ⟨(hCb x).2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl),
        (hKb x).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)⟩⟩
  tfae_finish

/-- Equivalence between bounded $H^\infty(\Sigma_\theta)$ calculus and universal primal-dual
square-function estimates for an injective sectorial operator on a complex Hilbert space. -/
theorem hasBoundedHInftyCalculus_iff_forall_primal_dual (hA : A.IsSectorialOfAngle ω)
    (hker : A.ker = ⊥) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) :
    A.HasBoundedHInftyCalculus ω θ ↔
      ∀ ϑ₁ ∈ Set.Ioo ω Real.pi, ∀ ϑ₂ ∈ Set.Ioo ω Real.pi,
        ∀ F : Complex.HInftyBanachAlg (Complex.openSector ϑ₁),
          F ∈ Complex.HInftyZeroIdeal ϑ₁ → F ≠ 0 →
        ∀ G : Complex.HInftyBanachAlg (Complex.openSector ϑ₂),
          G ∈ Complex.HInftyZeroIdeal ϑ₂ → G ≠ 0 →
        ∃ K > 0, ∀ x : H,
          A.sectorialSquareFunction ω ϑ₁ F x ≤ ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞) ∧
          A.dualSectorialSquareFunction ω ϑ₂ G x ≤ ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞) :=
  (hA.hasBoundedHInftyCalculus_hilbert_tfae hker hωθ hθ).out 1 2

/-- Equivalence between bounded $H^\infty(\Sigma_\theta)$ calculus and existential primal-dual
square-function estimates for an injective sectorial operator on a complex Hilbert space. -/
theorem hasBoundedHInftyCalculus_iff_exists_primal_dual (hA : A.IsSectorialOfAngle ω)
    (hker : A.ker = ⊥) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) :
    A.HasBoundedHInftyCalculus ω θ ↔
      ∃ ϑ₁ ∈ Set.Ioo ω Real.pi, ∃ ϑ₂ ∈ Set.Ioo ω Real.pi,
        ∃ F : Complex.HInftyBanachAlg (Complex.openSector ϑ₁),
          F ∈ Complex.HInftyZeroIdeal ϑ₁ ∧ F ≠ 0 ∧
        ∃ G : Complex.HInftyBanachAlg (Complex.openSector ϑ₂),
          G ∈ Complex.HInftyZeroIdeal ϑ₂ ∧ G ≠ 0 ∧
        ∃ K > 0, ∀ x : H,
          A.sectorialSquareFunction ω ϑ₁ F x ≤ ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞) ∧
          A.dualSectorialSquareFunction ω ϑ₂ G x ≤ ENNReal.ofReal K * (‖x‖₊ : ℝ≥0∞) :=
  (hA.hasBoundedHInftyCalculus_hilbert_tfae hker hωθ hθ).out 1 3

/-- Equivalence between bounded $H^\infty(\Sigma_\theta)$ calculus and universal two-sided
square-function norm equivalence for an injective sectorial operator on a complex Hilbert space. -/
theorem hasBoundedHInftyCalculus_iff_forall_norm_equiv (hA : A.IsSectorialOfAngle ω)
    (hker : A.ker = ⊥) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) :
    A.HasBoundedHInftyCalculus ω θ ↔
      ∀ ϑ ∈ Set.Ioo ω Real.pi,
        ∀ F : Complex.HInftyBanachAlg (Complex.openSector ϑ),
          F ∈ Complex.HInftyZeroIdeal ϑ → F ≠ 0 →
        ∃ C > 0, ∀ x : H,
          ENNReal.ofReal C⁻¹ * (‖x‖₊ : ℝ≥0∞) ≤ A.sectorialSquareFunction ω ϑ F x ∧
          A.sectorialSquareFunction ω ϑ F x ≤ ENNReal.ofReal C * (‖x‖₊ : ℝ≥0∞) :=
  (hA.hasBoundedHInftyCalculus_hilbert_tfae hker hωθ hθ).out 1 4

/-- Equivalence between bounded $H^\infty(\Sigma_\theta)$ calculus and existential two-sided
square-function norm equivalence for an injective sectorial operator on a complex Hilbert space. -/
theorem hasBoundedHInftyCalculus_iff_exists_norm_equiv (hA : A.IsSectorialOfAngle ω)
    (hker : A.ker = ⊥) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) :
    A.HasBoundedHInftyCalculus ω θ ↔
      ∃ ϑ ∈ Set.Ioo ω Real.pi,
        ∃ F : Complex.HInftyBanachAlg (Complex.openSector ϑ),
          F ∈ Complex.HInftyZeroIdeal ϑ ∧ F ≠ 0 ∧
        ∃ C > 0, ∀ x : H,
          ENNReal.ofReal C⁻¹ * (‖x‖₊ : ℝ≥0∞) ≤ A.sectorialSquareFunction ω ϑ F x ∧
          A.sectorialSquareFunction ω ϑ F x ≤ ENNReal.ofReal C * (‖x‖₊ : ℝ≥0∞) :=
  (hA.hasBoundedHInftyCalculus_hilbert_tfae hker hωθ hθ).out 1 5

end HilbertMcIntoshPublic

end IsSectorialOfAngle

/-! ### Angle independence of bounded $H^\infty$-calculus on Hilbert spaces -/

section AngleIndependence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Angle independence of bounded $H^\infty$-calculus on Hilbert spaces** (no injectivity
assumed): if a sectorial operator $A$ of angle $\omega$ on a complex Hilbert space admits a bounded
$H^\infty(\Sigma_{\theta_0})$ functional calculus for some $\theta_0 \in (\omega, \pi)$, then it
admits a bounded $H^\infty(\Sigma_\theta)$ functional calculus for every $\theta \in (\omega, \pi)$.
-/
theorem HasBoundedHInftyCalculus.of_angle_hilbert {A : H →ₗ.[ℂ] H} {ω θ₀ θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ₀) (hωθ : ω < θ) (hθ : θ < Real.pi) :
    A.HasBoundedHInftyCalculus ω θ := by
  have hA := h.isSectorialOfAngle
  have href := surjective_inclusionInDoubleDual_hilbert (H := H)
  have : CompleteSpace (LinearMap.range A.toFun).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have h0 : A.rangeClosurePart.HasBoundedHInftyCalculus ω θ₀ :=
    (hA.hasBoundedHInftyCalculus_iff_rangeClosurePart href).mp h
  have hA0 := hA.isSectorialOfAngle_rangeClosurePart
  have hpd := (hA0.hasBoundedHInftyCalculus_iff_exists_primal_dual
    hA.ker_rangeClosurePart_eq_bot h.angle_lt h.lt_pi).mp h0
  exact (hA.hasBoundedHInftyCalculus_iff_rangeClosurePart href).mpr
    ((hA0.hasBoundedHInftyCalculus_iff_exists_primal_dual
      hA.ker_rangeClosurePart_eq_bot hωθ hθ).mpr hpd)

/-- On a complex Hilbert space, a sectorial operator $A$ of angle $\omega$ (not necessarily
injective) admits a bounded $H^\infty(\Sigma_\theta)$ functional calculus for some
$\theta \in (\omega, \pi)$ iff it admits one for every $\theta \in (\omega, \pi)$. -/
theorem IsSectorialOfAngle.hasBoundedHInftyCalculus_iff_allAngles_hilbert
    {A : H →ₗ.[ℂ] H} {ω : ℝ} (hA : A.IsSectorialOfAngle ω) :
    (∃ θ ∈ Set.Ioo ω Real.pi, A.HasBoundedHInftyCalculus ω θ) ↔
      ∀ θ ∈ Set.Ioo ω Real.pi, A.HasBoundedHInftyCalculus ω θ :=
  ⟨fun ⟨_, _, h⟩ _ hθ ↦ h.of_angle_hilbert hθ.1 hθ.2,
    fun hall ↦ ⟨(ω + Real.pi) / 2, ⟨by linarith [hA.lt_pi], by linarith [hA.lt_pi]⟩,
      hall _ ⟨by linarith [hA.lt_pi], by linarith [hA.lt_pi]⟩⟩⟩

end AngleIndependence

/-! ### `SatisfiesSquareFunctionEstimate` and unrestricted Hilbert characterization -/

section SquareFunctionEstimate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A sectorial operator $A$ of angle $\omega$ on a complex normed space $X$ **satisfies a
square-function estimate** if there exist an angle $\vartheta \in (\omega, \pi)$, a nonzero symbol
$F \in H^\infty_0(\Sigma_\vartheta)$, and $C > 0$ such that $\|x\|_{A, F} \le C \|x\|$ for all
$x \in X$. -/
def SatisfiesSquareFunctionEstimate (A : X →ₗ.[ℂ] X) (ω : ℝ) : Prop :=
  A.IsSectorialOfAngle ω ∧
    ∃ ϑ ∈ Set.Ioo ω Real.pi,
      ∃ F : Complex.HInftyBanachAlg (Complex.openSector ϑ),
        F ∈ Complex.HInftyZeroIdeal ϑ ∧ F ≠ 0 ∧
        ∃ C > 0, ∀ x : X,
          A.sectorialSquareFunction ω ϑ F x ≤ ENNReal.ofReal C * (‖x‖₊ : ℝ≥0∞)

@[simp, grind =]
lemma satisfiesSquareFunctionEstimate_iff (A : X →ₗ.[ℂ] X) (ω : ℝ) :
    A.SatisfiesSquareFunctionEstimate ω ↔
      A.IsSectorialOfAngle ω ∧
        ∃ ϑ ∈ Set.Ioo ω Real.pi,
          ∃ F : Complex.HInftyBanachAlg (Complex.openSector ϑ),
            F ∈ Complex.HInftyZeroIdeal ϑ ∧ F ≠ 0 ∧
            ∃ C > 0, ∀ x : X,
              A.sectorialSquareFunction ω ϑ F x ≤ ENNReal.ofReal C * (‖x‖₊ : ℝ≥0∞) :=
  Iff.rfl

lemma SatisfiesSquareFunctionEstimate.isSectorialOfAngle {A : X →ₗ.[ℂ] X} {ω : ℝ}
    (h : A.SatisfiesSquareFunctionEstimate ω) : A.IsSectorialOfAngle ω := h.1

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- On a reflexive complex Banach space, the sectorial square function of $A$ at $x$ coincides with
the sectorial square function of `rangeClosurePart` at $x - P x \in \overline{\mathrm{ran}\, A}$,
where $P = \mathrm{kerProj}$ is the ergodic projection onto $\ker A$. -/
theorem sectorialSquareFunction_eq_rangeClosurePart (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {F : Complex.HInftyBanachAlg (Complex.openSector θ)} (hF : F ∈ Complex.HInftyZeroIdeal θ)
    (x : X) :
    A.sectorialSquareFunction ω θ F x =
      A.rangeClosurePart.sectorialSquareFunction ω θ F
        ⟨x - hA.kerProj href x, hA.sub_kerProj_mem_closure_range href x⟩ := by
  let : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual href
  let y : (LinearMap.range A.toFun).topologicalClosure :=
    ⟨x - hA.kerProj href x, hA.sub_kerProj_mem_closure_range href x⟩
  rw [sectorialSquareFunction_def, sectorialSquareFunction_def]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_posMulHaar] with t ht
  simp only [ht, ↓reduceDIte]
  have hFt := Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF
  have hker0 : A.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate ht F).1) (hA.kerProj href x) = 0 :=
    hA.sectorCalc_apply_of_mem_ker hωθ hθ hFt (hA.kerProj_mem_ker href x)
  have hfx : A.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate ht F).1) x =
      A.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate ht F).1) (y : X) := by
    rw [show (y : X) = x - hA.kerProj href x from rfl, ContinuousLinearMap.map_sub, hker0, sub_zero]
  rw [hfx, ← hA.sectorCalc_rangeClosurePart_apply hωθ hθ hFt y]
  rfl

/-- On a reflexive complex Banach space, $A$ satisfies a square-function estimate iff its injective
dense-range restriction `rangeClosurePart` does. -/
theorem satisfiesSquareFunctionEstimate_iff_rangeClosurePart (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    A.SatisfiesSquareFunctionEstimate ω ↔
      A.rangeClosurePart.SatisfiesSquareFunctionEstimate ω := by
  let : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual href
  refine ⟨fun ⟨_, ϑ, hϑ, F, hF, hF_ne, C, hC, hCb⟩ ↦
      ⟨hA.isSectorialOfAngle_rangeClosurePart, ϑ, hϑ, F, hF, hF_ne, C, hC, fun y ↦ ?_⟩,
    fun ⟨_, ϑ, hϑ, F, hF, hF_ne, C, hC, hCb⟩ ↦ ?_⟩
  · have hPy : hA.kerProj href (y : X) = 0 := hA.kerProj_apply_of_mem_closure_range href y.2
    have hy_eq : (⟨(y : X) - hA.kerProj href (y : X),
        hA.sub_kerProj_mem_closure_range href (y : X)⟩ :
        (LinearMap.range A.toFun).topologicalClosure) = y :=
      Subtype.ext (by change (y : X) - hA.kerProj href (y : X) = (y : X); rw [hPy, sub_zero])
    calc A.rangeClosurePart.sectorialSquareFunction ω ϑ F y
        = A.rangeClosurePart.sectorialSquareFunction ω ϑ F
            ⟨(y : X) - hA.kerProj href (y : X),
              hA.sub_kerProj_mem_closure_range href (y : X)⟩ := by rw [hy_eq]
      _ = A.sectorialSquareFunction ω ϑ F (y : X) :=
          (hA.sectorialSquareFunction_eq_rangeClosurePart href hϑ.1 hϑ.2.le hF (y : X)).symm
      _ ≤ ENNReal.ofReal C * (‖y‖₊ : ℝ≥0∞) := hCb (y : X)
  · set P := hA.kerProj href
    refine ⟨hA, ϑ, hϑ, F, hF, hF_ne, C * (1 + ‖P‖), mul_pos hC (by positivity), fun x ↦ ?_⟩
    rw [hA.sectorialSquareFunction_eq_rangeClosurePart href hϑ.1 hϑ.2.le hF x]
    refine (hCb _).trans ?_
    rw [ENNReal.ofReal_mul hC.le, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, coe_nnNorm,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      change ‖x - P x‖ ≤ (1 + ‖P‖) * ‖x‖; linarith [norm_sub_le x (P x), P.le_opNorm x])

/-- For a dense-range sectorial operator $A$ on a complex Banach space,
`SatisfiesSquareFunctionEstimate` holds iff the estimate holds for every angle
$\vartheta \in (\omega, \pi)$ and every nonzero $F \in H^\infty_0(\Sigma_\vartheta)$. -/
theorem satisfiesSquareFunctionEstimate_iff_forall [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) (hrange : Dense (LinearMap.range A.toFun : Set X)) :
    A.SatisfiesSquareFunctionEstimate ω ↔
      ∀ ϑ ∈ Set.Ioo ω Real.pi,
        ∀ F : Complex.HInftyBanachAlg (Complex.openSector ϑ),
          F ∈ Complex.HInftyZeroIdeal ϑ → F ≠ 0 →
        ∃ C > 0, ∀ x : X,
          A.sectorialSquareFunction ω ϑ F x ≤ ENNReal.ofReal C * (‖x‖₊ : ℝ≥0∞) := by
  refine ⟨fun ⟨_, ϑ₀, hϑ₀, F₀, hF₀, hF₀_ne, C₀, hC₀, hC₀b⟩ ϑ hϑ F hF hF_ne ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨C₁, hC₁, hC₁e⟩ := hA.exists_sectorialSquareFunction_equiv_of_angles
      hϑ.1 hϑ.2 hϑ₀.1 hϑ₀.2 hrange hF hF_ne hF₀ hF₀_ne
    refine ⟨C₁ * C₀, mul_pos hC₁ hC₀, fun x ↦ ?_⟩
    calc A.sectorialSquareFunction ω ϑ F x
        ≤ ENNReal.ofReal C₁ * A.sectorialSquareFunction ω ϑ₀ F₀ x := (hC₁e x).2
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₀ * (‖x‖₊ : ℝ≥0∞)) :=
          mul_le_mul' le_rfl (hC₀b x)
      _ = ENNReal.ofReal (C₁ * C₀) * (‖x‖₊ : ℝ≥0∞) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁.le]
  · set θ := (ω + Real.pi) / 2
    have hωθ : ω < θ := by dsimp only [θ]; linarith [hA.lt_pi]
    have hθπ : θ < Real.pi := by dsimp only [θ]; linarith [hA.lt_pi]
    have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
    obtain ⟨C, hC, hCb⟩ := hall θ ⟨hωθ, hθπ⟩ (sectorRegularizer θ hθπ)
      (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθπ) (sectorRegularizer_ne_zero hθ0 hθπ)
    exact ⟨hA, θ, ⟨hωθ, hθπ⟩, sectorRegularizer θ hθπ,
      Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθπ, sectorRegularizer_ne_zero hθ0 hθπ,
      C, hC, hCb⟩

/-- On a reflexive complex Banach space, `SatisfiesSquareFunctionEstimate` (without injectivity or
dense-range assumptions) is equivalent to holding for every angle $\vartheta \in (\omega, \pi)$ and
every nonzero $F \in H^\infty_0(\Sigma_\vartheta)$. -/
theorem satisfiesSquareFunctionEstimate_iff_forall_reflexive (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    A.SatisfiesSquareFunctionEstimate ω ↔
      ∀ ϑ ∈ Set.Ioo ω Real.pi,
        ∀ F : Complex.HInftyBanachAlg (Complex.openSector ϑ),
          F ∈ Complex.HInftyZeroIdeal ϑ → F ≠ 0 →
        ∃ C > 0, ∀ x : X,
          A.sectorialSquareFunction ω ϑ F x ≤ ENNReal.ofReal C * (‖x‖₊ : ℝ≥0∞) := by
  let : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual href
  have : CompleteSpace (LinearMap.range A.toFun).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨fun h ϑ hϑ F hF hF_ne ↦ ?_, fun hall ↦ ?_⟩
  · have h0 := (hA.satisfiesSquareFunctionEstimate_iff_rangeClosurePart href).mp h
    obtain ⟨C₀, hC₀, hC₀b⟩ :=
      ((hA.isSectorialOfAngle_rangeClosurePart.satisfiesSquareFunctionEstimate_iff_forall
        (hA.dense_range_rangeClosurePart href)).mp h0) ϑ hϑ F hF hF_ne
    set P := hA.kerProj href
    refine ⟨C₀ * (1 + ‖P‖), mul_pos hC₀ (by positivity), fun x ↦ ?_⟩
    rw [hA.sectorialSquareFunction_eq_rangeClosurePart href hϑ.1 hϑ.2.le hF x]
    refine (hC₀b _).trans ?_
    rw [ENNReal.ofReal_mul hC₀.le, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, coe_nnNorm,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      change ‖x - P x‖ ≤ (1 + ‖P‖) * ‖x‖; linarith [norm_sub_le x (P x), P.le_opNorm x])
  · set θ := (ω + Real.pi) / 2
    have hωθ : ω < θ := by dsimp only [θ]; linarith [hA.lt_pi]
    have hθπ : θ < Real.pi := by dsimp only [θ]; linarith [hA.lt_pi]
    have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
    obtain ⟨C, hC, hCb⟩ := hall θ ⟨hωθ, hθπ⟩ (sectorRegularizer θ hθπ)
      (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθπ) (sectorRegularizer_ne_zero hθ0 hθπ)
    exact ⟨hA, θ, ⟨hωθ, hθπ⟩, sectorRegularizer θ hθπ,
      Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθπ, sectorRegularizer_ne_zero hθ0 hθπ,
      C, hC, hCb⟩

end IsSectorialOfAngle

end SquareFunctionEstimate

section UnrestrictedHilbertCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsSectorialOfAngle

variable {A : H →ₗ.[ℂ] H} {ω : ℝ}

/-- On a complex Hilbert space, `SatisfiesSquareFunctionEstimate` (without injectivity) holds iff
the square-function estimate holds for every angle $\vartheta \in (\omega, \pi)$ and every nonzero
$F \in H^\infty_0(\Sigma_\vartheta)$. -/
theorem satisfiesSquareFunctionEstimate_iff_forall_hilbert (hA : A.IsSectorialOfAngle ω) :
    A.SatisfiesSquareFunctionEstimate ω ↔
      ∀ ϑ ∈ Set.Ioo ω Real.pi,
        ∀ F : Complex.HInftyBanachAlg (Complex.openSector ϑ),
          F ∈ Complex.HInftyZeroIdeal ϑ → F ≠ 0 →
        ∃ C > 0, ∀ x : H,
          A.sectorialSquareFunction ω ϑ F x ≤ ENNReal.ofReal C * (‖x‖₊ : ℝ≥0∞) :=
  hA.satisfiesSquareFunctionEstimate_iff_forall_reflexive surjective_inclusionInDoubleDual_hilbert

/-- **Dual square-function contraction onto $\overline{\mathrm{ran}\, A}$**: on a complex Hilbert
space, for any $y \in \overline{\mathrm{ran}\, A}$, the dual square function of
$A_0 = A|_{\overline{\mathrm{ran}\, A}}$ is dominated by that of $A$:
$\|y\|^*_{A_0, G} \le \|y\|^*_{A, G}$. -/
theorem dualSectorialSquareFunction_rangeClosurePart_le (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {G : Complex.HInftyBanachAlg (Complex.openSector θ)} (hG : G ∈ Complex.HInftyZeroIdeal θ)
    (y : (LinearMap.range A.toFun).topologicalClosure) :
    A.rangeClosurePart.dualSectorialSquareFunction ω θ G y ≤
      A.dualSectorialSquareFunction ω θ G (y : H) := by
  let H₀ := (LinearMap.range A.toFun).topologicalClosure
  have : CompleteSpace H₀ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : H₀.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace H₀
  rw [dualSectorialSquareFunction_def, dualSectorialSquareFunction_def,
    sectorialSquareFunction_def, sectorialSquareFunction_def]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [ae_pos_posMulHaar] with t ht
  simp only [ht, ↓reduceDIte]
  set Gt := hInftyRealDilate ht G
  have hGt : Gt ∈ HInftyZeroIdeal θ := Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hG
  set Gtsharp := hInftyConjReflect θ Gt
  have hGtsharp : Gtsharp ∈ HInftyZeroIdeal θ :=
    Complex.hInftyConjReflect_mem_hInftyZeroIdeal hGt
  have hproj : A.rangeClosurePart.adjoint.sectorCalc ω θ (bcfZeroExtend Gt.1) y =
      H₀.orthogonalProjectionOnto (A.adjoint.sectorCalc ω θ (bcfZeroExtend Gt.1) (y : H)) := by
    refine ext_inner_left ℂ fun x ↦ ?_
    have h1 : A.rangeClosurePart.adjoint.sectorCalc ω θ (bcfZeroExtend Gt.1) =
        (A.rangeClosurePart.sectorCalc ω θ (bcfZeroExtend Gtsharp.1)).adjoint := by
      conv_lhs => rw [← Complex.hInftyConjReflect_involutive θ Gt]
      exact hA.isSectorialOfAngle_rangeClosurePart.sectorCalc_adjoint hωθ hθ hGtsharp
    have h2 : A.adjoint.sectorCalc ω θ (bcfZeroExtend Gt.1) =
        (A.sectorCalc ω θ (bcfZeroExtend Gtsharp.1)).adjoint := by
      conv_lhs => rw [← Complex.hInftyConjReflect_involutive θ Gt]
      exact hA.sectorCalc_adjoint hωθ hθ hGtsharp
    rw [h1, ContinuousLinearMap.adjoint_inner_right, Submodule.coe_inner,
      hA.sectorCalc_rangeClosurePart_apply hωθ hθ hGtsharp x,
      ← ContinuousLinearMap.adjoint_inner_right, ← h2,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  refine pow_le_pow_left' (ENNReal.coe_le_coe.mpr ?_) 2
  rw [hproj]
  exact H₀.norm_orthogonalProjectionOnto_apply_le _

/-- **Unrestricted Hilbert-space characterization of bounded $H^\infty$-calculus**: a sectorial
operator $A$ of angle $\omega \in [0, \pi)$ on a complex Hilbert space $H$ (not necessarily
injective) admits a bounded $H^\infty(\Sigma_\theta)$ functional calculus ($\omega < \theta < \pi$)
if and only if both $A$ and $A^\dagger$ satisfy a square-function estimate. -/
theorem hasBoundedHInftyCalculus_iff_satisfiesSquareFunctionEstimate
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) :
    A.HasBoundedHInftyCalculus ω θ ↔
      A.SatisfiesSquareFunctionEstimate ω ∧ A.adjoint.SatisfiesSquareFunctionEstimate ω := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  set φ := sectorRegularizer θ hθ
  have hφ : φ ∈ HInftyZeroIdeal θ := Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ
  have hφ_ne : φ ≠ 0 := sectorRegularizer_ne_zero hθ0 hθ
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨K₁, hK₁, h1b⟩ :=
      hA.exists_sectorialSquareFunction_le_of_hasBoundedHInftyCalculus h hφ
    obtain ⟨K₂, hK₂, h2b⟩ :=
      hA.adjoint.exists_sectorialSquareFunction_le_of_hasBoundedHInftyCalculus
        (hA.hasBoundedHInftyCalculus_adjoint h) hφ
    exact ⟨⟨hA, θ, ⟨hωθ, hθ⟩, φ, hφ, hφ_ne, K₁, hK₁, h1b⟩,
      ⟨hA.adjoint, θ, ⟨hωθ, hθ⟩, φ, hφ, hφ_ne, K₂, hK₂, h2b⟩⟩
  · have href := surjective_inclusionInDoubleDual_hilbert (H := H)
    have : CompleteSpace (LinearMap.range A.toFun).topologicalClosure :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    obtain ⟨_, ϑ₁, hϑ₁, F, hF, hF_ne, K₁, hK₁, hK₁b⟩ :=
      (hA.satisfiesSquareFunctionEstimate_iff_rangeClosurePart href).mp h1
    obtain ⟨_, ϑ₂, hϑ₂, G, hG, hG_ne, K₂, hK₂, hK₂b⟩ := h2
    refine (hA.hasBoundedHInftyCalculus_iff_rangeClosurePart href).mpr
      ((hA.isSectorialOfAngle_rangeClosurePart.hasBoundedHInftyCalculus_iff_exists_primal_dual
        hA.ker_rangeClosurePart_eq_bot hωθ hθ).mpr
        ⟨ϑ₁, hϑ₁, ϑ₂, hϑ₂, F, hF, hF_ne, G, hG, hG_ne, max K₁ K₂,
          lt_of_lt_of_le hK₁ (le_max_left _ _), fun y ↦ ⟨?_, ?_⟩⟩)
    · exact (hK₁b y).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
    · have h2y : A.dualSectorialSquareFunction ω ϑ₂ G (y : H) ≤
          ENNReal.ofReal K₂ * (‖y‖₊ : ℝ≥0∞) := by
        rw [dualSectorialSquareFunction_def]
        exact hK₂b (y : H)
      exact (hA.dualSectorialSquareFunction_rangeClosurePart_le hϑ₂.1 hϑ₂.2.le hG y).trans
        (h2y.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl))

end IsSectorialOfAngle

end UnrestrictedHilbertCharacterization

/-! ### Non-vacuity positive and negative witnesses -/

section Witnesses

/-- Positive injective witness: `diagOneTwoPMap` ($\mathrm{diag}(1, 2)$ on $\mathbb{C}^2$)
satisfies a square-function estimate of angle $0$. -/
theorem satisfiesSquareFunctionEstimate_diagOneTwoPMap :
    diagOneTwoPMap.SatisfiesSquareFunctionEstimate 0 :=
  ((isSectorialOfAngle_diagOneTwoPMap.hasBoundedHInftyCalculus_iff_satisfiesSquareFunctionEstimate
    (θ := Real.pi / 2) (half_pos Real.pi_pos) (by linarith [Real.pi_pos])).mp
    (hasBoundedHInftyCalculus_diagOneTwoPMap (half_pos Real.pi_pos) (by linarith [Real.pi_pos]))).1

/-- Positive non-injective witness: `projFirstPMap` ($\mathrm{diag}(1, 0)$ on $\mathbb{C}^2$,
which has nontrivial kernel) satisfies a square-function estimate of angle $0$. -/
theorem satisfiesSquareFunctionEstimate_projFirstPMap :
    projFirstPMap.SatisfiesSquareFunctionEstimate 0 := by
  have hA := isSectorialOfAngle_projFirstPMap
  let Y := (LinearMap.range projFirstPMap.toFun).topologicalClosure
  have : CompleteSpace Y := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let A0 := projFirstPMap.rangeClosurePart
  have hA0 := hA.isSectorialOfAngle_rangeClosurePart
  have hdom : A0.domain = ⊤ := by
    have hcl : _root_.IsClosed (A0.domain : Set Y) :=
      Submodule.isClosed_of_finiteDimensional _
    have htop : (A0.domain : Set Y) = Set.univ := by
      rw [← hcl.closure_eq, hA0.dense_domain.closure_eq]
    exact SetLike.coe_injective htop
  have hmem_dom : ∀ y : Y, y ∈ A0.domain := fun y ↦ by rw [hdom]; trivial
  let Tlin : Y →ₗ[ℂ] Y :=
    { toFun := fun y ↦ A0 ⟨y, hmem_dom y⟩
      map_add' := fun u v ↦ A0.map_add ⟨u, hmem_dom u⟩ ⟨v, hmem_dom v⟩
      map_smul' := fun c v ↦ by simpa using A0.map_smul c ⟨v, hmem_dom v⟩ }
  let T : Y →L[ℂ] Y := Tlin.toContinuousLinearMap
  have h0_eq : ∀ u : A0.domain, A0 u = T (u : Y) := fun u ↦ by
    change A0 u = A0 ⟨(u : Y), hmem_dom (u : Y)⟩
    congr 1
  have hT_inj : Function.Injective Tlin := by
    intro u v huv
    have hsub : Tlin (u - v) = 0 := by rw [LinearMap.map_sub, huv, sub_self]
    have hmem : u - v ∈ A0.ker :=
      mem_ker_iff.mpr ⟨⟨u - v, hmem_dom (u - v)⟩, rfl, hsub⟩
    rw [hA.ker_rangeClosurePart_eq_bot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hT_bij : Function.Bijective Tlin := ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
  let Teq : Y ≃ₗ[ℂ] Y := LinearEquiv.ofBijective Tlin hT_bij
  let Tinv : Y →L[ℂ] Y := Teq.symm.toLinearMap.toContinuousLinearMap
  have h0_res : (0 : ℂ) ∈ A0.resolventSet := by
    refine mem_resolventSet_iff.mpr ⟨-Tinv, fun y ↦ hmem_dom (-Tinv y), fun y ↦ ?_, fun u ↦ ?_⟩
    · rw [zero_smul, zero_sub, h0_eq]
      change -T (-Tinv y) = y
      rw [ContinuousLinearMap.map_neg, neg_neg]
      exact Teq.apply_symm_apply y
    · rw [zero_smul, zero_sub, h0_eq, _root_.neg_apply, ContinuousLinearMap.map_neg, neg_neg]
      exact Teq.symm_apply_apply (u : Y)
  have hcalc0 : A0.HasBoundedHInftyCalculus 0 (Real.pi / 2) :=
    hA0.hasBoundedHInftyCalculus_of_bounded_invertible
      (half_pos Real.pi_pos) (by linarith [Real.pi_pos]) h0_res h0_eq
  have hcalc : projFirstPMap.HasBoundedHInftyCalculus 0 (Real.pi / 2) :=
    (hA.hasBoundedHInftyCalculus_iff_rangeClosurePart
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional).mpr hcalc0
  exact ((hA.hasBoundedHInftyCalculus_iff_satisfiesSquareFunctionEstimate
    (half_pos Real.pi_pos) (by linarith [Real.pi_pos])).mp hcalc).1

/-- Negative witness: on any nontrivial complex normed space `X`, `negIdPMap X` ($-I$) fails to
satisfy a square-function estimate of any angle. -/
theorem not_satisfiesSquareFunctionEstimate_negIdPMap (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] (ω : ℝ) :
    ¬ (negIdPMap X).SatisfiesSquareFunctionEstimate ω :=
  fun h ↦ not_isSectorialOfAngle_negIdPMap X ω h.isSectorialOfAngle

end Witnesses

end LinearPMap
