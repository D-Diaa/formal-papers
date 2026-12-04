module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.FDivergence.Contraction
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import TauCeti.Probability.Kernel.PMF

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# $\chi^2$ SDPI Tensorisation and Binary Symmetric Channel Contraction

Tensorisation of Pearson $\chi^2$ strong data-processing coefficients for parallel and finite
product Markov kernels (`chiSqDiv_comp_prod_le`, `fDivSDPI_chiSq_pi_le`), together with the exact
$\chi^2$ SDPI coefficient $(1 - 2\lambda)^2$ of the binary symmetric channel (`bscKernel`,
`bsc_chiSq_sdpi`).

## Main declarations

* `InformationTheory.chiSqDiv_comp_prod_le`: $\chi^2$ SDPI tensorisation for parallel kernel
  products `κ₁ ∥ₖ κ₂`.
* `InformationTheory.piKernelFin`, `InformationTheory.piKernelFin_apply`,
  `InformationTheory.fDivSDPI_chiSq_pi_le`: finite-product kernel `piKernelFin` and its $\chi^2$
  SDPI tensorisation over `Fin n`.
* `InformationTheory.bscKernel`, `InformationTheory.bsc_chiSq_sdpi`: binary symmetric channel
  Markov kernel and its exact $\chi^2$ SDPI coefficient `ENNReal.ofReal ((1 - 2 * lam) ^ 2)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### $\chi^2$ SDPI tensorisation and the binary symmetric channel -/

section ChiSqTensorisation

private lemma convexOn_chiSq : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ (t - 1) ^ 2) :=
  ((Even.convexOn_pow (by decide : Even 2)).comp_affineMap
    (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1)).subset (Set.subset_univ _) (convex_Ioi 0)

private lemma combine_prod_fin {β₁ β₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]
    {K : ℕ} {m₁ m₂ : Fin K → ℕ} {g₁ : ∀ k, β₁ → Fin (m₁ k)} {g₂ : ∀ k, β₂ → Fin (m₂ k)}
    (hg₁ : ∀ k, Measurable (g₁ k)) (hg₂ : ∀ k, Measurable (g₂ k))
    (T : ∀ k, Set (Fin (m₁ k) × Fin (m₂ k))) :
    ∃ (m n : ℕ) (G₁ : β₁ → Fin m) (G₂ : β₂ → Fin n) (S : Fin K → Set (Fin m × Fin n)),
      Measurable G₁ ∧ Measurable G₂ ∧
      ∀ k, Prod.map G₁ G₂ ⁻¹' S k = Prod.map (g₁ k) (g₂ k) ⁻¹' T k := by
  let e₁ := Fintype.equivFin (∀ k, Fin (m₁ k)); let e₂ := Fintype.equivFin (∀ k, Fin (m₂ k))
  exact ⟨_, _, fun x ↦ e₁ (g₁ · x), fun y ↦ e₂ (g₂ · y),
    fun k ↦ {p | (e₁.symm p.1 k, e₂.symm p.2 k) ∈ T k},
    Measurable.of_discrete.comp (measurable_pi_iff.mpr hg₁),
    Measurable.of_discrete.comp (measurable_pi_iff.mpr hg₂), fun k ↦ by ext ⟨x, y⟩; simp⟩

private lemma sq_le_mul_of_eps {a b : ℝ} (ha : 0 < a)
    (h : ∀ ε ∈ Set.Ioo 0 (a / 2), (a - ε) ^ 2 ≤ (a + ε) * b) : a ≤ b := by
  by_contra! hlt
  let d : ℝ := 2 * a + max 0 b + 1; let ε : ℝ := min (a / 4) (a * (a - b) / (2 * d))
  have hε0 : 0 < ε := lt_min (by linarith) (div_pos (mul_pos ha (sub_pos.mpr hlt)) (by positivity))
  have hε_bd : ε * (2 * d) ≤ a * (a - b) := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hmain := h ε ⟨hε0, (min_le_left _ _).trans_lt (by linarith)⟩
  nlinarith [le_max_right (0 : ℝ) b, sq_nonneg ε]

private lemma approx_set_prod_fin {β₁ β₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₀ : Measure (β₁ × β₂)) [IsFiniteMeasure μ₀] {A : Set (β₁ × β₂)} (hA : MeasurableSet A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m n : ℕ) (g₁ : β₁ → Fin m) (g₂ : β₂ → Fin n) (T : Set (Fin m × Fin n)),
      Measurable g₁ ∧ Measurable g₂ ∧
      μ₀ (symmDiff A ((Prod.map g₁ g₂) ⁻¹' T)) < ENNReal.ofReal δ := by
  let P : Set (β₁ × β₂) → Prop := fun S ↦ MeasurableSet S ∧
    ∀ δ : ℝ, 0 < δ → ∃ (m n : ℕ) (g₁ : β₁ → Fin m) (g₂ : β₂ → Fin n) (T : Set (Fin m × Fin n)),
      Measurable g₁ ∧ Measurable g₂ ∧ μ₀ (symmDiff S ((Prod.map g₁ g₂) ⁻¹' T)) < ENNReal.ofReal δ
  let mP : MeasurableSpace (β₁ × β₂) :=
    { MeasurableSet' := P
      measurableSet_empty := ⟨MeasurableSet.empty, fun _ hδ ↦ ⟨1, 1, fun _ ↦ 0, fun _ ↦ 0, ∅,
        measurable_const, measurable_const, by simpa using ENNReal.ofReal_pos.mpr hδ⟩⟩
      measurableSet_compl := fun _ hs ↦ ⟨hs.1.compl, fun δ hδ ↦ by
        obtain ⟨m, n, g₁, g₂, T, hg₁, hg₂, hμ⟩ := hs.2 δ hδ
        exact ⟨m, n, g₁, g₂, Tᶜ, hg₁, hg₂, by simpa [compl_symmDiff_compl] using hμ⟩⟩
      measurableSet_iUnion := fun f hf ↦ ⟨MeasurableSet.iUnion fun k ↦ (hf k).1, fun δ hδ ↦ by
        let E : ℕ → Set (β₁ × β₂) := fun N ↦ (⋃ k, f k) \ (⋃ k < N, f k)
        have hEm : ∀ N, MeasurableSet (E N) := fun N ↦ (MeasurableSet.iUnion fun k ↦
          (hf k).1).diff (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ (hf k).1)
        have hE_int : (⋂ N, E N) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx 0).1
          exact (Set.mem_iInter.mp hx (k + 1)).2 (Set.mem_iUnion₂.mpr ⟨k, Nat.lt_succ_self k, hk⟩)
        have htend := tendsto_measure_iInter_atTop (fun N ↦ (hEm N).nullMeasurableSet)
          (fun _ _ hij ↦ Set.sdiff_subset_sdiff_right (Set.iUnion₂_mono' fun k hk ↦
            ⟨k, hk.trans_le hij, le_rfl⟩)) ⟨0, measure_ne_top μ₀ _⟩
        rw [hE_int, measure_empty] at htend
        obtain ⟨N, hN⟩ := ((tendsto_order.1 htend).2 (ENNReal.ofReal (δ / 2))
          (ENNReal.ofReal_pos.mpr (half_pos hδ))).exists
        let δ' := δ / (2 * ((N : ℝ) + 1))
        choose m₁ m₂ g₁ g₂ T hg₁ hg₂ hT using
          fun k : Fin N ↦ (hf k.1).2 δ' (div_pos hδ (by positivity))
        obtain ⟨m, n, G₁, G₂, S, hG₁, hG₂, hS⟩ := combine_prod_fin hg₁ hg₂ T
        refine ⟨m, n, G₁, G₂, ⋃ k : Fin N, S k, hG₁, hG₂, ?_⟩
        have hinc : symmDiff (⋃ k, f k) ((Prod.map G₁ G₂) ⁻¹' (⋃ k, S k)) ⊆
            E N ∪ ⋃ k : Fin N, symmDiff (f k.1) ((Prod.map (g₁ k) (g₂ k)) ⁻¹' T k) := by
          rw [Set.preimage_iUnion]; simp_rw [hS]; rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
          · by_cases hxN : ∃ k : Fin N, x ∈ f k.1
            · obtain ⟨k, hk⟩ := hxN; exact Or.inr (Set.mem_iUnion.mpr
                ⟨k, Or.inl ⟨hk, fun h ↦ hx2 (Set.mem_iUnion.mpr ⟨k, h⟩)⟩⟩)
            · exact Or.inl ⟨hx1, fun h ↦ hxN (by
                obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp h; exact ⟨⟨k, hk⟩, hxk⟩)⟩
          · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx1; exact Or.inr (Set.mem_iUnion.mpr
              ⟨k, Or.inr ⟨hk, fun h ↦ hx2 (Set.mem_iUnion.mpr ⟨k, h⟩)⟩⟩)
        have hsum : (N : ℝ≥0∞) * ENNReal.ofReal δ' ≤ ENNReal.ofReal (δ / 2) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show (N : ℝ) * δ' = (δ / 2) * ((N : ℝ) / ((N : ℝ) + 1)) by dsimp [δ']; field_simp]
          exact mul_le_of_le_one_right (by linarith)
            ((div_le_one (by positivity)).mpr (by linarith))
        refine (measure_mono (μ := μ₀) hinc).trans_lt ((measure_union_le _ _).trans_lt ?_)
        refine (add_le_add le_rfl ((measure_iUnion_fintype_le μ₀ _).trans
          ((Finset.sum_le_sum fun k _ ↦ (hT k).le).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])))).trans_lt ?_
        exact ((ENNReal.add_lt_add_of_lt_of_le (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
          ENNReal.ofReal_ne_top) hN le_rfl).trans_le (add_le_add le_rfl hsum)).trans_eq
          (by rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves])⟩ }
  have hle : (@Prod.instMeasurableSpace β₁ β₂ _ _) ≤ mP := by
    rw [← generateFrom_prod]; refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, hs, t, ht, rfl⟩; refine ⟨hs.prod ht, fun δ hδ ↦ ?_⟩; classical
    refine ⟨2, 2, fun x ↦ if x ∈ s then 1 else 0, fun y ↦ if y ∈ t then 1 else 0, {(1, 1)},
      Measurable.ite hs measurable_const measurable_const,
      Measurable.ite ht measurable_const measurable_const, ?_⟩
    rw [show Prod.map (fun x ↦ if x ∈ s then (1 : Fin 2) else 0)
      (fun y ↦ if y ∈ t then (1 : Fin 2) else 0) ⁻¹' {(1, 1)} = s ×ˢ t by
        ext ⟨x, y⟩; simp [Prod.map]]; simp [ENNReal.ofReal_pos.mpr hδ]
  exact (hle A hA).2 δ hδ

private lemma chiSqDiv_le_iSup_map_prod {β₁ β₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]
    (P Q : Measure (β₁ × β₂)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    chiSqDiv P Q ≤ ⨆ (m : ℕ) (n : ℕ) (g₁ : β₁ → Fin m) (g₂ : β₂ → Fin n)
      (_ : Measurable g₁) (_ : Measurable g₂),
      chiSqDiv (P.map (Prod.map g₁ g₂)) (Q.map (Prod.map g₁ g₂)) := by
  let S : ℝ≥0∞ := ⨆ (m : ℕ) (n : ℕ) (g₁ : β₁ → Fin m) (g₂ : β₂ → Fin n)
    (_ : Measurable g₁) (_ : Measurable g₂),
    chiSqDiv (P.map (Prod.map g₁ g₂)) (Q.map (Prod.map g₁ g₂))
  change _ ≤ S; by_cases hS : S = ⊤; · rw [hS]; exact le_top
  have hI2 : hellingerIntegral 2 P Q ≤ S + 1 := by
    rw [hellingerIntegral_of_one_lt_of_ac one_lt_two hPQ]
    let f := SimpleFunc.eapprox (P.rnDeriv Q)
    have hsup : (fun y ↦ ⨆ K, f K y ^ (2 : ℝ)) = fun y ↦ P.rnDeriv Q y ^ (2 : ℝ) := by
      ext y; simp_rw [ENNReal.rpow_two]
      rw [← ENNReal.iSup_pow, SimpleFunc.iSup_eapprox_apply (P.measurable_rnDeriv Q) y]
    rw [← hsup, lintegral_iSup (fun K ↦ (f K).measurable.pow_const 2)
      (fun _ _ hK y ↦ ENNReal.rpow_le_rpow (SimpleFunc.monotone_eapprox _ hK y) zero_le_two)]
    refine iSup_le fun K ↦ ?_
    let s := f K; let r : (β₁ × β₂) → ℝ := fun y ↦ (s y).toReal
    have hr_lt : ∀ y, s y < ⊤ := fun y ↦ SimpleFunc.eapprox_lt_top _ K y
    have hr_le : ∀ y, s y ≤ P.rnDeriv Q y := fun y ↦
      (SimpleFunc.iSup_eapprox_apply (P.measurable_rnDeriv Q) y) ▸ le_iSup (fun n ↦ f n y) K
    have hr_meas : Measurable r := s.measurable.ennreal_toReal
    let M := Fintype.card s.range; let e : Fin M ≃ s.range := (Fintype.equivFin s.range).symm
    let c : Fin M → ℝ := fun j ↦ (e j).1.toReal; let C : ℝ := ∑ j : Fin M, c j
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hr_bd : ∀ y, 0 ≤ r y ∧ r y ≤ C := fun y ↦ ⟨ENNReal.toReal_nonneg, by
      let j : Fin M := e.symm ⟨s y, SimpleFunc.mem_range.mpr ⟨y, rfl⟩⟩
      have hj : c j = r y := congrArg (fun p : s.range ↦ p.1.toReal)
        (e.apply_symm_apply ⟨s y, SimpleFunc.mem_range.mpr ⟨y, rfl⟩⟩)
      exact hj ▸ Finset.single_le_sum (f := c) (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_univ j)⟩
    have hint_bd : ∀ (R : Measure (β₁ × β₂)) [IsProbabilityMeasure R] {u : (β₁ × β₂) → ℝ}
        (_ : Measurable u) {B : ℝ} (_ : ∀ y, 0 ≤ u y ∧ u y ≤ B), Integrable u R :=
      fun R _ u hu B hB ↦ (integrable_const B).mono' hu.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hB y).1]; exact (hB y).2)
    have hr2_int : Integrable (fun y ↦ r y ^ 2) Q := hint_bd Q (hr_meas.pow_const 2) fun y ↦
      ⟨sq_nonneg _, sq_le_sq' (by linarith [(hr_bd y).1]) (hr_bd y).2⟩
    let IK : ℝ := ∫ y, r y ^ 2 ∂Q
    have hIK_eq : ∫⁻ y, s y ^ (2 : ℝ) ∂Q = ENNReal.ofReal IK := by
      rw [ofReal_integral_eq_lintegral_ofReal hr2_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun y ↦ by
        rw [ENNReal.rpow_two, ENNReal.ofReal_pow (hr_bd y).1, ENNReal.ofReal_toReal (hr_lt y).ne]
    have hIK_le_P : IK ≤ ∫ y, r y ∂P := by
      have h1 : ENNReal.ofReal IK ≤ ∫⁻ y, P.rnDeriv Q y * ENNReal.ofReal (r y) ∂Q := by
        rw [← hIK_eq]; refine lintegral_mono fun y ↦ ?_
        rw [ENNReal.rpow_two, sq, ENNReal.ofReal_toReal (hr_lt y).ne, mul_comm (P.rnDeriv Q y)]
        exact mul_le_mul_of_nonneg_left (hr_le y) bot_le
      have h2 : ∫⁻ y, P.rnDeriv Q y * ENNReal.ofReal (r y) ∂Q = ENNReal.ofReal (∫ y, r y ∂P) := by
        change ∫⁻ y, (P.rnDeriv Q * (ENNReal.ofReal ∘ r)) y ∂Q = _
        rw [← lintegral_withDensity_eq_lintegral_mul₀ (P.measurable_rnDeriv Q).aemeasurable
            (ENNReal.measurable_ofReal.comp hr_meas).aemeasurable,
          Measure.withDensity_rnDeriv_eq P Q hPQ]
        exact (ofReal_integral_eq_lintegral_ofReal (hint_bd P hr_meas hr_bd)
          (ae_of_all _ fun y ↦ (hr_bd y).1)).symm
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun y ↦ (hr_bd y).1)).mp (h1.trans_eq h2)
    have hIK_real : IK ≤ S.toReal + 1 := by
      rcases le_or_gt IK 0 with hIK0 | hIK_pos; · exact hIK0.trans (by positivity)
      refine sq_le_mul_of_eps hIK_pos fun ε ⟨hε0, _⟩ ↦ ?_
      let δ : ℝ := ε / ((M : ℝ) * (C ^ 2 + C + 1) + 1)
      have hδ : 0 < δ := div_pos hε0 (by positivity)
      let A : Fin M → Set (β₁ × β₂) := fun j ↦ s ⁻¹' {(e j).1}
      have hAm : ∀ j, MeasurableSet (A j) := fun j ↦ s.measurableSet_preimage _
      choose m₁ m₂ g₁ g₂ T hg₁ hg₂ hT using
        fun j : Fin M ↦ approx_set_prod_fin (P + Q) (hAm j) hδ
      obtain ⟨m, n, G₁, G₂, S_fin, hG₁, hG₂, hBS⟩ := combine_prod_fin hg₁ hg₂ T
      let B : Fin M → Set (β₁ × β₂) := fun j ↦ (Prod.map (g₁ j) (g₂ j)) ⁻¹' T j; classical
      let φ' : Fin m × Fin n → ℝ := fun z ↦ ∑ j : Fin M, if z ∈ S_fin j then c j else 0
      let ψ : (β₁ × β₂) → ℝ := φ' ∘ Prod.map G₁ G₂
      have hψ_eq : ∀ y, ψ y = ∑ j : Fin M, if y ∈ B j then c j else 0 := fun y ↦ by
        simp [ψ, φ', ← hBS, B]
      have hψ_bd : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ C := fun y ↦ by
        rw [hψ_eq]; exact ⟨Finset.sum_nonneg fun j _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; rfl], Finset.sum_le_sum fun j _ ↦ by
            split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]⟩
      let E : Set (β₁ × β₂) := ⋃ j : Fin M, symmDiff (A j) (B j)
      have hEm : MeasurableSet E := MeasurableSet.iUnion fun j ↦
        (hAm j).symmDiff ((Set.toFinite (T j)).measurableSet.preimage ((hg₁ j).prodMap (hg₂ j)))
      have hE_PQ : (P + Q) E ≤ ENNReal.ofReal (M * δ) := (measure_iUnion_fintype_le _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ (hT j).le).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]))
      have hEc : ∀ y ∉ E, ψ y = r y := fun y hy ↦ by
        have hy' : ∀ j : Fin M, (y ∈ B j ↔ y ∈ A j) := fun j ↦ by
          by_contra hne; refine hy (Set.mem_iUnion.mpr ⟨j, ?_⟩)
          simp only [symmDiff, Set.mem_union, Set.mem_sdiff]; tauto
        let j₀ : Fin M := e.symm ⟨s y, SimpleFunc.mem_range.mpr ⟨y, rfl⟩⟩
        have hj₀_val : (e j₀).1 = s y := congrArg Subtype.val (e.apply_symm_apply _)
        have hj₀ : ∀ j : Fin M, (y ∈ A j ↔ j = j₀) := fun j ↦ by
          simp only [A, Set.mem_preimage, Set.mem_singleton_iff, ← hj₀_val]
          exact ⟨fun h ↦ (e.injective (Subtype.ext h)).symm, fun h ↦ h ▸ rfl⟩
        rw [hψ_eq]; simp_rw [hy', hj₀]; simp [c, hj₀_val, r]
      have hR_err : ∀ (R : Measure (β₁ × β₂)) [IsProbabilityMeasure R] (u v : (β₁ × β₂) → ℝ)
          (_ : Measurable u) (_ : Measurable v) {B : ℝ}, 0 ≤ B → (∀ y, 0 ≤ u y ∧ u y ≤ B) →
          (∀ y, 0 ≤ v y ∧ v y ≤ B) → B ≤ C ^ 2 + C + 1 → R E ≤ (P + Q) E →
          (∀ y ∉ E, u y = v y) → |∫ y, u y ∂R - ∫ y, v y ∂R| ≤ ε :=
        fun R _ u v hu hv B hB0 huB hvB hBC hRE hEq ↦ by
          have hRE' : R.real E ≤ M * δ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (hRE.trans hE_PQ)).trans_eq (ENNReal.toReal_ofReal (by positivity))
          have hCM : B * (M * δ) ≤ ε := (mul_le_mul_of_nonneg_right hBC (by positivity)).trans
            ((show (C ^ 2 + C + 1) * (M * δ) = ((M : ℝ) * (C ^ 2 + C + 1)) /
              ((M : ℝ) * (C ^ 2 + C + 1) + 1) * ε by dsimp [δ]; ring) ▸
                mul_le_of_le_one_left hε0.le ((div_le_one (by positivity)).mpr (by linarith)))
          have hiU := hint_bd R hu huB; have hiV := hint_bd R hv hvB
          calc |∫ y, u y ∂R - ∫ y, v y ∂R| ≤ ∫ y, |u y - v y| ∂R :=
                (integral_sub hiU hiV) ▸ abs_integral_le_integral_abs
            _ ≤ ∫ y, E.indicator (fun _ ↦ B) y ∂R := integral_mono (hiU.sub hiV).abs
                ((integrable_const B).indicator hEm) fun y ↦ by
                  by_cases hy : y ∈ E
                  · rw [Set.indicator_of_mem hy]
                    exact abs_sub_le_iff.mpr ⟨by linarith [(huB y).2, (hvB y).1],
                      by linarith [(huB y).1, (hvB y).2]⟩
                  · rw [Set.indicator_of_notMem hy, hEq y hy, sub_self, abs_zero]
            _ = B * R.real E := by
                rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ε := (mul_le_mul_of_nonneg_left hRE' hB0).trans hCM
      have hψ_meas : Measurable ψ := Measurable.of_discrete.comp (hG₁.prodMap hG₂)
      have hP_err : ∫ y, r y ∂P - ∫ y, ψ y ∂P ≤ ε := (le_abs_self _).trans (hR_err P r ψ hr_meas
        hψ_meas hC_nn hr_bd hψ_bd (by nlinarith [sq_nonneg C]) (by simp)
        (fun y hy ↦ (hEc y hy).symm))
      have hQ_err : ∫ y, ψ y ^ 2 ∂Q - IK ≤ ε := (le_abs_self _).trans (hR_err Q (fun y ↦ ψ y ^ 2)
        (fun y ↦ r y ^ 2) (hψ_meas.pow_const 2) (hr_meas.pow_const 2) (sq_nonneg C)
        (fun y ↦ ⟨sq_nonneg _, sq_le_sq' (by linarith [(hψ_bd y).1]) (hψ_bd y).2⟩)
        (fun y ↦ ⟨sq_nonneg _, sq_le_sq' (by linarith [(hr_bd y).1]) (hr_bd y).2⟩) (by linarith)
        (by simp) (fun y hy ↦ by rw [hEc y hy]))
      let P' := P.map (Prod.map G₁ G₂); let Q' := Q.map (Prod.map G₁ G₂)
      have hχ' : chiSqDiv P' Q' ≤ S := le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le G₁
        (le_iSup_of_le G₂ (le_iSup_of_le hG₁ (le_iSup_of_le hG₂ le_rfl)))))
      have hcs := abs_integral_le_sqrt_integral_sq_mul_sqrt_one_add_chiSqDiv
        (MemLp.of_discrete (μ := Q') (f := φ')) (hχ'.trans_lt (Ne.lt_top hS)).ne
      have hψP_bd : ∫ y, ψ y ∂P ≤ √(IK + ε) * √(1 + S.toReal) := by
        change ∫ y, φ' (Prod.map G₁ G₂ y) ∂P ≤ _
        rw [← integral_map (hG₁.prodMap hG₂).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
        refine (le_abs_self _).trans (hcs.trans ?_)
        rw [integral_map (hG₁.prodMap hG₂).aemeasurable
          (Measurable.of_discrete.pow_const 2).aestronglyMeasurable]
        exact mul_le_mul (Real.sqrt_le_sqrt (by change ∫ y, ψ y ^ 2 ∂Q ≤ IK + ε; linarith))
          (Real.sqrt_le_sqrt (add_le_add le_rfl (ENNReal.toReal_mono hS hχ')))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hstep := pow_le_pow_left₀ (by linarith)
        (show IK - ε ≤ √(IK + ε) * √(1 + S.toReal) by linarith) 2
      rwa [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        add_comm 1 S.toReal] at hstep
    rw [hIK_eq]; refine (ENNReal.ofReal_le_ofReal hIK_real).trans_eq ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hS,
      ENNReal.ofReal_one]
  rw [hellingerIntegral_two_eq_chiSqDiv_add_one] at hI2
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hI2

private lemma chiSqDiv_comp_prod_finite_right {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    [Finite β₁] [MeasurableSingletonClass β₁] [Finite β₂] [MeasurableSingletonClass β₂]
    (κ₁ : Kernel α₁ β₁) [IsMarkovKernel κ₁] (κ₂ : Kernel α₂ β₂) [IsMarkovKernel κ₂]
    (ν μ : Measure (α₁ × α₂)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hχ : chiSqDiv ν μ ≠ ⊤) :
    chiSqDiv ((κ₁ ∥ₖ κ₂) ∘ₘ ν) ((κ₁ ∥ₖ κ₂) ∘ₘ μ) ≤
      (1 - (1 - fDivSDPI (fun t : ℝ ↦ (t - 1) ^ 2) κ₁) *
        (1 - fDivSDPI (fun t : ℝ ↦ (t - 1) ^ 2) κ₂)) * chiSqDiv ν μ := by
  let _ := Fintype.ofFinite β₁; let _ := Fintype.ofFinite β₂
  let φ : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  let η₁ := fDivSDPI φ κ₁; let η₂ := fDivSDPI φ κ₂
  have hη₁ : η₁ ≤ 1 := fDivSDPI_le_one convexOn_chiSq (by simp) κ₁
  have hη₂ : η₂ ≤ 1 := fDivSDPI_le_one convexOn_chiSq (by simp) κ₂
  have hνμ : ν ≪ μ := absolutelyContinuous_of_chiSqDiv_ne_top hχ
  let P := (κ₁ ∥ₖ κ₂) ∘ₘ ν; let Q := (κ₁ ∥ₖ κ₂) ∘ₘ μ
  let ν₂ := ν.snd; let μ₂ := μ.snd; let P₂ := κ₂ ∘ₘ ν₂; let Q₂ := κ₂ ∘ₘ μ₂
  have hsnd_eq : ∀ ρ : Measure (α₁ × α₂), ((κ₁ ∥ₖ κ₂) ∘ₘ ρ).snd = κ₂ ∘ₘ ρ.snd := fun ρ ↦ by
    ext s hs; rw [Measure.snd_apply hs, ← Set.univ_prod,
      Measure.bind_apply (MeasurableSet.univ.prod hs) (Kernel.aemeasurable _),
      Measure.bind_apply hs κ₂.aemeasurable, Measure.snd,
      lintegral_map (κ₂.measurable_coe hs) measurable_snd]
    exact lintegral_congr fun x ↦ by rw [Kernel.parallelComp_apply_prod, measure_univ, one_mul]
  have hPsnd : P.snd = P₂ := hsnd_eq ν; have hQsnd : Q.snd = Q₂ := hsnd_eq μ
  have hrpow_id : ∀ a b : ℝ≥0∞, a ^ (2 : ℝ) * b ^ (1 - (2 : ℝ)) = a ^ 2 * b⁻¹ := fun a b ↦ by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
      show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, ENNReal.rpow_neg_one]
  have hmain : hellingerIntegral 2 P Q ≤
      (1 - η₁) * hellingerIntegral 2 P₂ Q₂ + η₁ * hellingerIntegral 2 ν μ := by
    rw [hellingerIntegral_fintype_of_ac zero_lt_two (hνμ.comp_right _),
      show hellingerIntegral 2 P₂ Q₂ = _ from
        hellingerIntegral_fintype_of_ac zero_lt_two ((hνμ.map measurable_snd).comp_right κ₂),
      hellingerIntegral_of_one_lt_of_ac one_lt_two hνμ]; simp_rw [hrpow_id]
    have hswap : ∑ p ∈ Finset.univ.filter (fun p : β₁ × β₂ ↦ 0 < Q {p}), P {p} ^ 2 * (Q {p})⁻¹ =
        ∑ y₂ ∈ Finset.univ.filter (fun y₂ : β₂ ↦ 0 < Q₂ {y₂}),
          ∑ y₁ ∈ Finset.univ.filter (fun y₁ : β₁ ↦ 0 < Q {(y₁, y₂)}),
            P {(y₁, y₂)} ^ 2 * (Q {(y₁, y₂)})⁻¹ := by
      simp_rw [Finset.sum_filter]; rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      by_cases hy₂ : 0 < Q₂ {y₂}; · simp [hy₂]
      simp only [hy₂, ↓reduceIte]; refine Finset.sum_eq_zero fun y₁ _ ↦ ?_
      have hQ0 : Q {(y₁, y₂)} = 0 := le_antisymm
        ((measure_mono (show ({(y₁, y₂)} : Set (β₁ × β₂)) ⊆ Set.univ ×ˢ {y₂} by simp)).trans_eq
          (by rw [Set.univ_prod, ← Measure.snd_apply (measurableSet_singleton y₂), hQsnd]
              exact le_antisymm (not_lt.mp hy₂) bot_le)) bot_le
      simp [hQ0]
    rw [hswap]
    have hsplit : ∀ y₂ ∈ Finset.univ.filter (fun y₂ : β₂ ↦ 0 < Q₂ {y₂}),
        ∑ y₁ ∈ Finset.univ.filter (fun y₁ : β₁ ↦ 0 < Q {(y₁, y₂)}),
            P {(y₁, y₂)} ^ 2 * (Q {(y₁, y₂)})⁻¹ ≤
          (1 - η₁) * (P₂ {y₂} ^ 2 * (Q₂ {y₂})⁻¹) +
          η₁ * ∫⁻ x, ν.rnDeriv μ x ^ (2 : ℝ) * κ₂ x.2 {y₂} ∂μ := fun y₂ hy₂ ↦ by
      have hy₂Q : 0 < Q₂ {y₂} := (Finset.mem_filter.mp hy₂).2
      have hQ₂_top : Q₂ {y₂} ≠ ⊤ := measure_ne_top _ _
      by_cases hy₂P : P₂ {y₂} = 0
      · have hzero : ∀ y₁ : β₁, P {(y₁, y₂)} = 0 := fun y₁ ↦ le_antisymm
          ((measure_mono (show ({(y₁, y₂)} : Set (β₁ × β₂)) ⊆ Set.univ ×ˢ {y₂} by simp)).trans_eq
            (by rw [Set.univ_prod, ← Measure.snd_apply (measurableSet_singleton y₂), hPsnd, hy₂P]))
          bot_le
        simp [hzero]
      have hy₂P_pos : 0 < P₂ {y₂} := pos_iff_ne_zero.mpr hy₂P
      have hP₂_top : P₂ {y₂} ≠ ⊤ := measure_ne_top _ _
      let p₂ := P₂ {y₂}; let q₂ := Q₂ {y₂}
      let g₂ : α₁ × α₂ → ℝ≥0∞ := fun x ↦ κ₂ x.2 {y₂}
      have hg₂ : Measurable g₂ :=
        (κ₂.measurable_coe (measurableSet_singleton y₂)).comp measurable_snd
      let nuC := p₂⁻¹ • ν.withDensity g₂; let muC := q₂⁻¹ • μ.withDensity g₂
      have hg₂_int : ∀ ρ : Measure (α₁ × α₂), [IsProbabilityMeasure ρ] →
          ∫⁻ x, g₂ x ∂ρ = (κ₂ ∘ₘ ρ.snd) {y₂} := fun ρ _ ↦ by
        rw [Measure.bind_apply (measurableSet_singleton y₂) κ₂.aemeasurable, Measure.snd,
          lintegral_map (κ₂.measurable_coe (measurableSet_singleton y₂)) measurable_snd]
      have hnuC_prob : IsProbabilityMeasure nuC := ⟨by
        rw [smul_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, smul_eq_mul,
          hg₂_int ν, ENNReal.inv_mul_cancel hy₂P_pos.ne' hP₂_top]⟩
      have hmuC_prob : IsProbabilityMeasure muC := ⟨by
        rw [smul_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, smul_eq_mul,
          hg₂_int μ, ENNReal.inv_mul_cancel hy₂Q.ne' hQ₂_top]⟩
      let w : α₁ × α₂ → ℝ≥0∞ := fun x ↦ (q₂ / p₂) * ν.rnDeriv μ x
      have hw : Measurable w := (ν.measurable_rnDeriv μ).const_mul _
      have hmuC_wd : muC.withDensity w = nuC := by
        have hc : q₂⁻¹ * (q₂ / p₂) = p₂⁻¹ := by
          rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel hy₂Q.ne' hQ₂_top, one_mul]
        have heq : q₂⁻¹ • (g₂ * w) = p₂⁻¹ • (ν.rnDeriv μ * g₂) := by
          ext x; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, w]
          rw [mul_left_comm (g₂ x), ← mul_assoc, ← mul_assoc, hc]; ring
        dsimp [muC, nuC]
        rw [withDensity_smul_measure, ← withDensity_mul μ hg₂ hw, ← withDensity_smul _ (hg₂.mul hw),
          heq, withDensity_smul _ ((ν.measurable_rnDeriv μ).mul hg₂),
          withDensity_mul μ (ν.measurable_rnDeriv μ) hg₂, Measure.withDensity_rnDeriv_eq ν μ hνμ]
      have hnuC_ac : nuC ≪ muC := hmuC_wd ▸ withDensity_absolutelyContinuous muC w
      let nu1 := nuC.map Prod.fst; let mu1 := muC.map Prod.fst
      have hcond : ∀ (ρ : Measure (α₁ × α₂)) (c : ℝ≥0∞) (y₁ : β₁),
          (κ₁ ∘ₘ ((c • ρ.withDensity g₂).map Prod.fst)) {y₁} =
            c * ((κ₁ ∥ₖ κ₂) ∘ₘ ρ) {(y₁, y₂)} := fun ρ c y₁ ↦ by
        have hκ₁ : Measurable (fun a : α₁ × α₂ ↦ κ₁ a.1 {y₁}) :=
          (κ₁.measurable_coe (measurableSet_singleton y₁)).comp measurable_fst
        rw [Measure.bind_apply (measurableSet_singleton y₁) κ₁.aemeasurable,
          lintegral_map (κ₁.measurable_coe (measurableSet_singleton y₁)) measurable_fst,
          lintegral_smul_measure, smul_eq_mul,
          lintegral_withDensity_eq_lintegral_mul₀ hg₂.aemeasurable hκ₁.aemeasurable,
          Measure.bind_apply (measurableSet_singleton (y₁, y₂)) (Kernel.aemeasurable _)]
        exact congrArg (c * ·) (lintegral_congr fun x ↦ by
          rw [Pi.mul_apply, Set.singleton_prod_singleton.symm, Kernel.parallelComp_apply_prod,
            mul_comm])
      have hI2_cond : hellingerIntegral 2 nuC muC =
          (q₂ * (p₂ ^ 2)⁻¹) * ∫⁻ x, ν.rnDeriv μ x ^ (2 : ℝ) * κ₂ x.2 {y₂} ∂μ := by
        rw [← hmuC_wd, hellingerIntegral_withDensity hw.aemeasurable zero_lt_two]; dsimp [muC]
        rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul₀
          hg₂.aemeasurable (hw.pow_const 2).aemeasurable]
        have hconst : q₂⁻¹ * (q₂ / p₂) ^ (2 : ℝ) = q₂ * (p₂ ^ 2)⁻¹ := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, div_eq_mul_inv, mul_pow,
            sq q₂, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hy₂Q.ne' hQ₂_top,
            one_mul, ENNReal.inv_pow]
        have heq_int : ∫⁻ x, (g₂ * fun x ↦ w x ^ (2 : ℝ)) x ∂μ =
            ∫⁻ x, (q₂ / p₂) ^ (2 : ℝ) * (ν.rnDeriv μ x ^ (2 : ℝ) * g₂ x) ∂μ :=
          lintegral_congr fun x ↦ by
            simp only [Pi.mul_apply, w, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
            ring
        rw [heq_int, lintegral_const_mul _ (f := fun x ↦ ν.rnDeriv μ x ^ (2 : ℝ) * g₂ x)
          (((ν.measurable_rnDeriv μ).pow_const 2).mul hg₂), ← mul_assoc, hconst]
      have hI2_fin : hellingerIntegral 2 nuC muC ≠ ⊤ := by
        rw [hI2_cond]; refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hQ₂_top
          (ENNReal.inv_ne_top.mpr (pow_ne_zero 2 hy₂P_pos.ne'))) ?_
        have hbd : ∫⁻ x, ν.rnDeriv μ x ^ (2 : ℝ) ∂μ ≠ ⊤ := by
          rw [← hellingerIntegral_of_one_lt_of_ac one_lt_two hνμ,
            hellingerIntegral_two_eq_chiSqDiv_add_one]
          exact ENNReal.add_ne_top.mpr ⟨hχ, ENNReal.one_ne_top⟩
        exact ((lintegral_mono fun x ↦ mul_le_of_le_one_right'
          (prob_le_one (μ := κ₂ x.2) (s := {y₂}))).trans_lt (Ne.lt_top hbd)).ne
      have hχ_nu1_fin : fDiv φ nu1 mu1 ≠ ⊤ := by
        have hle2 : chiSqDiv nuC muC ≠ ⊤ := fun htop ↦ by
          have := hellingerIntegral_two_eq_chiSqDiv_add_one (μ := nuC) (ν := muC)
          rw [htop, top_add] at this; exact hI2_fin this
        exact ((fDiv_map_le convexOn_chiSq (by simp) nuC muC measurable_fst).trans_lt
          (by rw [fDiv_sub_one_sq]; exact Ne.lt_top hle2)).ne
      have hsdpi : hellingerIntegral 2 (κ₁ ∘ₘ nu1) (κ₁ ∘ₘ mu1) ≤
          (1 - η₁) + η₁ * hellingerIntegral 2 nuC muC := by
        have h1 : chiSqDiv (κ₁ ∘ₘ nu1) (κ₁ ∘ₘ mu1) ≤ η₁ * chiSqDiv nuC muC := by
          rw [← fDiv_sub_one_sq, ← fDiv_sub_one_sq]
          exact (fDiv_comp_right_le_mul_fDivSDPI convexOn_chiSq (by simp) hχ_nu1_fin κ₁).trans
            (mul_le_mul_of_nonneg_left
              (fDiv_map_le convexOn_chiSq (by simp) nuC muC measurable_fst) bot_le)
        have h2 : chiSqDiv (κ₁ ∘ₘ nu1) (κ₁ ∘ₘ mu1) + 1 ≤
            (1 - η₁) + η₁ * (chiSqDiv nuC muC + 1) := by
          calc chiSqDiv (κ₁ ∘ₘ nu1) (κ₁ ∘ₘ mu1) + 1 ≤ η₁ * chiSqDiv nuC muC + 1 := by gcongr
            _ = η₁ * chiSqDiv nuC muC + ((1 - η₁) + η₁) := by rw [tsub_add_cancel_of_le hη₁]
            _ = (1 - η₁) + η₁ * (chiSqDiv nuC muC + 1) := by ring
        rwa [← hellingerIntegral_two_eq_chiSqDiv_add_one,
          ← hellingerIntegral_two_eq_chiSqDiv_add_one] at h2
      have hcancelP : p₂ ^ 2 * (p₂ ^ 2)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (pow_ne_zero 2 hy₂P_pos.ne') (ENNReal.pow_ne_top hP₂_top)
      have hcancelQ : q₂⁻¹ * q₂ = 1 := ENNReal.inv_mul_cancel hy₂Q.ne' hQ₂_top
      have hcond_sum : (p₂ ^ 2 * q₂⁻¹) * hellingerIntegral 2 (κ₁ ∘ₘ nu1) (κ₁ ∘ₘ mu1) =
          ∑ y₁ ∈ Finset.univ.filter (fun y₁ : β₁ ↦ 0 < Q {(y₁, y₂)}),
            P {(y₁, y₂)} ^ 2 * (Q {(y₁, y₂)})⁻¹ := by
        rw [hellingerIntegral_fintype_of_ac zero_lt_two
          ((hnuC_ac.map measurable_fst).comp_right κ₁)]
        dsimp only [nu1, mu1, nuC, muC]; simp_rw [hrpow_id, hcond ν p₂⁻¹, hcond μ q₂⁻¹]
        have hfilt : Finset.univ.filter (fun y₁ : β₁ ↦ 0 < q₂⁻¹ * Q {(y₁, y₂)}) =
            Finset.univ.filter (fun y₁ : β₁ ↦ 0 < Q {(y₁, y₂)}) := by
          ext y₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pos_iff_ne_zero, ne_eq,
            mul_eq_zero, ENNReal.inv_eq_zero]; exact not_congr (or_iff_right hQ₂_top)
        rw [hfilt, Finset.mul_sum]; refine Finset.sum_congr rfl fun y₁ hy₁ ↦ ?_
        rw [mul_pow, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hQ₂_top))
          (Or.inr (Finset.mem_filter.mp hy₁).2.ne'), inv_inv, ← ENNReal.inv_pow,
          show (p₂ ^ 2 * q₂⁻¹) * ((p₂ ^ 2)⁻¹ * P {(y₁, y₂)} ^ 2 * (q₂ * (Q {(y₁, y₂)})⁻¹)) =
            (p₂ ^ 2 * (p₂ ^ 2)⁻¹) * (q₂⁻¹ * q₂) * (P {(y₁, y₂)} ^ 2 * (Q {(y₁, y₂)})⁻¹) by ring,
          hcancelP, hcancelQ, one_mul, one_mul]
      rw [← hcond_sum]; refine (mul_le_mul_of_nonneg_left hsdpi bot_le).trans_eq ?_
      rw [mul_add, mul_comm _ (1 - η₁), mul_left_comm _ η₁, hI2_cond,
        show (p₂ ^ 2 * q₂⁻¹) * (q₂ * (p₂ ^ 2)⁻¹ * ∫⁻ x, ν.rnDeriv μ x ^ (2 : ℝ) * g₂ x ∂μ) =
          (p₂ ^ 2 * (p₂ ^ 2)⁻¹) * (q₂⁻¹ * q₂) * ∫⁻ x, ν.rnDeriv μ x ^ (2 : ℝ) * g₂ x ∂μ by ring,
        hcancelP, hcancelQ, one_mul, one_mul]
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; gcongr
    calc ∑ y₂ ∈ Finset.univ.filter (fun y₂ : β₂ ↦ 0 < Q₂ {y₂}),
            ∫⁻ x, ν.rnDeriv μ x ^ (2 : ℝ) * κ₂ x.2 {y₂} ∂μ
        ≤ ∑ y₂ : β₂, ∫⁻ x, ν.rnDeriv μ x ^ (2 : ℝ) * κ₂ x.2 {y₂} ∂μ :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
      _ = ∫⁻ x, ∑ y₂ : β₂, ν.rnDeriv μ x ^ (2 : ℝ) * κ₂ x.2 {y₂} ∂μ :=
          (lintegral_finsetSum _ fun y₂ _ ↦ ((ν.measurable_rnDeriv μ).pow_const 2).mul
            ((κ₂.measurable_coe (measurableSet_singleton y₂)).comp measurable_snd)).symm
      _ = ∫⁻ x, ν.rnDeriv μ x ^ (2 : ℝ) ∂μ := lintegral_congr fun x ↦ by
          rw [← Finset.mul_sum, sum_measure_singleton, Finset.coe_univ, measure_univ, mul_one]
  have hP₂Q₂_sdpi : chiSqDiv P₂ Q₂ ≤ η₂ * chiSqDiv ν μ := by
    rw [← fDiv_sub_one_sq, ← fDiv_sub_one_sq]
    have hν₂_fin : fDiv φ ν₂ μ₂ ≠ ⊤ := ((fDiv_map_le convexOn_chiSq (by simp) ν μ
      measurable_snd).trans_lt (Ne.lt_top (by rwa [fDiv_sub_one_sq]))).ne
    exact (fDiv_comp_right_le_mul_fDivSDPI convexOn_chiSq (by simp) hν₂_fin κ₂).trans
      (by gcongr; exact fDiv_map_le convexOn_chiSq (by simp) ν μ measurable_snd)
  have hcoef : (1 - η₁) * η₂ + η₁ = 1 - (1 - η₁) * (1 - η₂) :=
    ENNReal.eq_sub_of_add_eq ((mul_le_mul' tsub_le_self tsub_le_self).trans_lt
      (by norm_num : (1 : ℝ≥0∞) * 1 < ⊤)).ne (by
      rw [add_right_comm, ← mul_add, add_tsub_cancel_of_le hη₂, mul_one, tsub_add_cancel_of_le hη₁])
  have hchi : chiSqDiv P Q + 1 ≤ (1 - (1 - η₁) * (1 - η₂)) * chiSqDiv ν μ + 1 := calc
    chiSqDiv P Q + 1 = hellingerIntegral 2 P Q := hellingerIntegral_two_eq_chiSqDiv_add_one.symm
    _ ≤ (1 - η₁) * (chiSqDiv P₂ Q₂ + 1) + η₁ * (chiSqDiv ν μ + 1) := by
        simpa [hellingerIntegral_two_eq_chiSqDiv_add_one] using hmain
    _ ≤ (1 - η₁) * (η₂ * chiSqDiv ν μ + 1) + η₁ * (chiSqDiv ν μ + 1) := by gcongr
    _ = ((1 - η₁) * η₂ + η₁) * chiSqDiv ν μ + ((1 - η₁) + η₁) := by ring
    _ = (1 - (1 - η₁) * (1 - η₂)) * chiSqDiv ν μ + 1 := by rw [hcoef, tsub_add_cancel_of_le hη₁]
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hchi

/-- **Tensorisation of Pearson $\chi^2$ SDPI for parallel kernel products**. -/
theorem chiSqDiv_comp_prod_le {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (κ₁ : Kernel α₁ β₁) [IsMarkovKernel κ₁] (κ₂ : Kernel α₂ β₂) [IsMarkovKernel κ₂] :
    fDivSDPI (fun t : ℝ ↦ (t - 1) ^ 2) (κ₁ ∥ₖ κ₂) ≤
      1 - (1 - fDivSDPI (fun t : ℝ ↦ (t - 1) ^ 2) κ₁) *
        (1 - fDivSDPI (fun t : ℝ ↦ (t - 1) ^ 2) κ₂) := by
  let φ : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  rw [fDivSDPI_def]; simp_rw [fDivSDPIAt_def]
  refine iSup₂_le fun μ _ ↦ iSup₂_le fun ν _ ↦ iSup₂_le fun _ _ ↦ ?_
  by_cases hfin : fDiv φ ν μ = ⊤; · rw [hfin, ENNReal.div_top]; exact bot_le
  refine ENNReal.div_le_of_le_mul' ?_; rw [mul_comm, fDiv_sub_one_sq, fDiv_sub_one_sq]
  have hχ_fin : chiSqDiv ν μ ≠ ⊤ := by rwa [← fDiv_sub_one_sq]
  refine (chiSqDiv_le_iSup_map_prod ((κ₁ ∥ₖ κ₂) ∘ₘ ν) ((κ₁ ∥ₖ κ₂) ∘ₘ μ)
    ((absolutelyContinuous_of_chiSqDiv_ne_top hχ_fin).comp_right _)).trans ?_
  refine iSup₂_le fun m n ↦ iSup₂_le fun g₁ g₂ ↦ iSup₂_le fun hg₁ hg₂ ↦ ?_
  have hmap : ∀ ρ : Measure (α₁ × α₂),
      ((κ₁ ∥ₖ κ₂) ∘ₘ ρ).map (Prod.map g₁ g₂) = (κ₁.map g₁ ∥ₖ κ₂.map g₂) ∘ₘ ρ := fun ρ ↦ by
    rw [Measure.map_comp ρ _ (hg₁.prodMap hg₂)]; congr 1; ext x : 1
    rw [Kernel.map_apply _ (hg₁.prodMap hg₂), Kernel.parallelComp_apply,
      Kernel.parallelComp_apply, ← Measure.map_prod_map _ _ hg₁ hg₂,
      Kernel.map_apply _ hg₁, Kernel.map_apply _ hg₂]
  rw [hmap ν, hmap μ]
  have := Kernel.IsMarkovKernel.map κ₁ hg₁; have := Kernel.IsMarkovKernel.map κ₂ hg₂
  have hsub : 1 - (1 - fDivSDPI φ (κ₁.map g₁)) * (1 - fDivSDPI φ (κ₂.map g₂)) ≤
      1 - (1 - fDivSDPI φ κ₁) * (1 - fDivSDPI φ κ₂) :=
    tsub_le_tsub_left (mul_le_mul (tsub_le_tsub_left (fDivSDPI_map_le convexOn_chiSq (by simp)
      κ₁ hg₁) 1) (tsub_le_tsub_left (fDivSDPI_map_le convexOn_chiSq (by simp) κ₂ hg₂) 1)
      bot_le bot_le) 1
  exact (chiSqDiv_comp_prod_finite_right (κ₁.map g₁) (κ₂.map g₂) ν μ hχ_fin).trans
    (mul_le_mul_of_nonneg_right hsub bot_le)

universe u v

private lemma measurable_piKernelFin_aux : ∀ (n : ℕ) {α : Fin n → Type u} {β : Fin n → Type v}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)],
    Measurable (fun x : ∀ i, α i ↦ Measure.pi fun i ↦ κ i (x i))
  | 0, α, β, _, _, κ, _ => Measure.measurable_of_measurable_coe _ fun s _ ↦ by
    have heq : (fun x : ∀ i : Fin 0, α i ↦ (Measure.pi fun i ↦ κ i (x i)) s) =
        fun _ ↦ (Measure.pi fun i : Fin 0 ↦ κ i (i.elim0)) s := funext fun x ↦ by
      congr 1; exact congrArg Measure.pi (funext fun i ↦ i.elim0)
    rw [heq]; exact measurable_const
  | n + 1, α, β, _, _, κ, _ => by
    let κ_tail : Kernel (∀ j : Fin n, α (Fin.succAbove 0 j))
        (∀ j : Fin n, β (Fin.succAbove 0 j)) :=
      { toFun := fun x ↦ Measure.pi fun j ↦ κ (Fin.succAbove 0 j) (x j)
        measurable' := measurable_piKernelFin_aux n (fun j ↦ κ (Fin.succAbove 0 j)) }
    have : IsMarkovKernel κ_tail :=
      ⟨fun x ↦ show IsProbabilityMeasure (Measure.pi fun j ↦ κ (Fin.succAbove 0 j) (x j)) from
        inferInstance⟩
    let eα := MeasurableEquiv.piFinSuccAbove α 0; let eβ := MeasurableEquiv.piFinSuccAbove β 0
    let κ' : Kernel (∀ i, α i) (∀ i, β i) :=
      ((κ 0 ∥ₖ κ_tail).map eβ.symm).comap eα eα.measurable
    have heq : (fun x : ∀ i, α i ↦ Measure.pi fun i ↦ κ i (x i)) = κ' := by
      ext1 x
      rw [← (measurePreserving_piFinSuccAbove (fun i ↦ κ i (x i)) 0).symm.map_eq,
        Kernel.comap_apply, Kernel.map_apply _ eβ.symm.measurable, Kernel.parallelComp_apply]; rfl
    rw [heq]; exact κ'.measurable

/-- Finite product of Markov kernels on `Fin n`-indexed measurable spaces. -/
noncomputable def piKernelFin {n : ℕ} {α : Fin n → Type u} {β : Fin n → Type v}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (∀ i, α i) (∀ i, β i) where
  toFun x := Measure.pi fun i ↦ κ i (x i)
  measurable' := measurable_piKernelFin_aux n κ

instance instIsMarkovKernelPiKernelFin {n : ℕ} {α : Fin n → Type u} {β : Fin n → Type v}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piKernelFin κ) :=
  ⟨fun x ↦ show IsProbabilityMeasure (Measure.pi fun i ↦ κ i (x i)) from inferInstance⟩

/-- Pointwise evaluation of `piKernelFin`. -/
theorem piKernelFin_apply {n : ℕ} {α : Fin n → Type u} {β : Fin n → Type v}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] (x : ∀ i, α i) :
    piKernelFin κ x = Measure.pi fun i ↦ κ i (x i) := by rfl

/-- **Finite-product tensorisation of Pearson $\chi^2$ SDPI**. -/
theorem fDivSDPI_chiSq_pi_le : ∀ {n : ℕ} {α : Fin n → Type u} {β : Fin n → Type v}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)],
    fDivSDPI (fun t : ℝ ↦ (t - 1) ^ 2) (piKernelFin κ) ≤
      1 - ∏ i : Fin n, (1 - fDivSDPI (fun t : ℝ ↦ (t - 1) ^ 2) (κ i))
  | 0, α, β, _, _, κ, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, tsub_self, fDivSDPI_def]
    simp_rw [fDivSDPIAt_def]
    refine iSup₂_le fun μ _ ↦ iSup₂_le fun ν _ ↦ iSup₂_le fun _ _ ↦ ?_
    have heq : piKernelFin κ ∘ₘ ν = piKernelFin κ ∘ₘ μ := by
      ext s _; rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩; · simp
      rw [show s = Set.univ from Set.eq_univ_iff_forall.mpr fun y ↦
        (show y = x from funext fun i ↦ i.elim0) ▸ hx, measure_univ, measure_univ]
    rw [heq, fDiv_self (by simp), ENNReal.zero_div]
  | n + 1, α, β, _, _, κ, _ => by
    let φ : ℝ → ℝ := fun t ↦ (t - 1) ^ 2; have hφ1 : φ 1 = 0 := by simp [φ]
    let κ_tail := piKernelFin (fun j : Fin n ↦ κ (Fin.succAbove 0 j))
    let eα := MeasurableEquiv.piFinSuccAbove α 0; let eβ := MeasurableEquiv.piFinSuccAbove β 0
    have hpi : piKernelFin κ = ((κ 0 ∥ₖ κ_tail).map eβ.symm).comap eα eα.measurable := by
      ext1 x; rw [piKernelFin_apply, Kernel.comap_apply, Kernel.map_apply _ eβ.symm.measurable,
        Kernel.parallelComp_apply,
        ← (measurePreserving_piFinSuccAbove (fun i ↦ κ i (x i)) 0).symm.map_eq]; rfl
    have hih := fDivSDPI_chiSq_pi_le (fun j : Fin n ↦ κ (Fin.succAbove 0 j))
    have htail_eq : ∀ j : Fin n, fDivSDPI φ (κ (Fin.succAbove 0 j)) = fDivSDPI φ (κ j.succ) :=
      fun j ↦ congrArg (fun i ↦ fDivSDPI φ (κ i)) (Fin.succAbove_zero_apply j)
    change fDivSDPI φ _ ≤ 1 - ∏ j, (1 - fDivSDPI φ (κ (Fin.succAbove 0 j))) at hih
    simp_rw [htail_eq] at hih
    have hprod_le : ∏ j : Fin n, (1 - fDivSDPI φ (κ j.succ)) ≤ 1 :=
      Finset.prod_le_one (fun _ _ ↦ tsub_le_self)
    have hih' : ∏ j : Fin n, (1 - fDivSDPI φ (κ j.succ)) ≤ 1 - fDivSDPI φ κ_tail := by
      rw [ENNReal.le_sub_iff_add_le_right ((fDivSDPI_le_one convexOn_chiSq hφ1 _).trans_lt
        ENNReal.one_lt_top).ne (fDivSDPI_le_one convexOn_chiSq hφ1 _)]
      rwa [ENNReal.le_sub_iff_add_le_left (hprod_le.trans_lt ENNReal.one_lt_top).ne hprod_le] at hih
    have := Kernel.IsMarkovKernel.map (κ 0 ∥ₖ κ_tail) eβ.symm.measurable
    calc fDivSDPI φ (piKernelFin κ)
        = fDivSDPI φ (((κ 0 ∥ₖ κ_tail).map eβ.symm).comap eα eα.measurable) := by rw [hpi]
      _ ≤ fDivSDPI φ ((κ 0 ∥ₖ κ_tail).map eβ.symm) :=
          fDivSDPI_comap_le convexOn_chiSq hφ1 _ eα.measurable
      _ ≤ fDivSDPI φ (κ 0 ∥ₖ κ_tail) := fDivSDPI_map_le convexOn_chiSq hφ1 _ eβ.symm.measurable
      _ ≤ 1 - (1 - fDivSDPI φ (κ 0)) * (1 - fDivSDPI φ κ_tail) := chiSqDiv_comp_prod_le _ _
      _ ≤ 1 - (1 - fDivSDPI φ (κ 0)) * ∏ j : Fin n, (1 - fDivSDPI φ (κ j.succ)) :=
          tsub_le_tsub_left (mul_le_mul_of_nonneg_left hih' bot_le) 1
      _ = 1 - ∏ i : Fin (n + 1), (1 - fDivSDPI φ (κ i)) := by rw [Fin.prod_univ_succ]

/-- The **binary symmetric channel** $\mathrm{BSC}(\lambda)$ on `Bool` as a Markov kernel. -/
noncomputable def bscKernel (lam : ℝ) : Kernel Bool Bool :=
  Kernel.ofPMF (binarySymmetricChannel (min 1 (max 0 lam))
    (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _))

/-- Definitional unfolding of `bscKernel`. -/
theorem bscKernel_def (lam : ℝ) :
    bscKernel lam = Kernel.ofPMF (binarySymmetricChannel (min 1 (max 0 lam))
      (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)) := by rfl

instance instIsMarkovKernelBscKernel (lam : ℝ) : IsMarkovKernel (bscKernel lam) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Pointwise transition weight of `bscKernel lam` for `0 ≤ lam ≤ 1`. -/
@[simp, grind =]
theorem bscKernel_apply_singleton {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x y : Bool) :
    bscKernel lam x {y} = ENNReal.ofReal (if y = x then 1 - lam else lam) := by
  have hclamp : min 1 (max 0 lam) = lam := by rw [max_eq_right h0, min_eq_right h1]
  rw [bscKernel_def, Kernel.ofPMF_apply_singleton, binarySymmetricChannel_apply, hclamp]

private lemma bernoulli_true_singleton (p : unitInterval) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by decide)]
  exact (ENNReal.ofReal_eq_coe_nnreal p.2.1).symm

private lemma bernoulli_false_singleton (p : unitInterval) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by decide) rfl]
  exact (ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm p).2.1).symm.trans
    (by rw [unitInterval.coe_symm_eq])

private lemma measure_bool_eq_bernoulli (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    ρ = bernoulliMeasure true false ⟨ρ.real {true}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ := by
  refine Measure.ext_of_singleton fun b ↦ ?_; cases b
  · rw [bernoulli_false_singleton, show ({false} : Set Bool) = ({true} : Set Bool)ᶜ by
        ext x; cases x <;> simp,
      measure_compl (measurableSet_singleton true) (measure_ne_top _ _), measure_univ]
    simp [measureReal_def, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [bernoulli_true_singleton]
    simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma bscKernel_comp_bernoulli {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (p : unitInterval) :
    bscKernel lam ∘ₘ bernoulliMeasure true false p = bernoulliMeasure true false
      ⟨lam + (1 - 2 * lam) * (p : ℝ),
        ⟨by nlinarith [p.2.1, p.2.2], by nlinarith [p.2.1, p.2.2]⟩⟩ := by
  conv_lhs => rw [measure_bool_eq_bernoulli (bscKernel lam ∘ₘ bernoulliMeasure true false p)]
  congr 1; refine Subtype.ext ?_; dsimp only
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton true) (Kernel.aemeasurable _),
    lintegral_fintype, Fintype.sum_bool]
  simp only [bscKernel_apply_singleton h0 h1, Bool.true_eq_false, ↓reduceIte,
    bernoulli_true_singleton, bernoulli_false_singleton, ← ENNReal.ofReal_mul (sub_nonneg.mpr h1),
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr h1) p.2.1)
      (mul_nonneg h0 (sub_nonneg.mpr p.2.2))]
  rw [ENNReal.toReal_ofReal (by nlinarith [p.2.1, p.2.2])]; ring

/-- **Exact Pearson $\chi^2$ SDPI coefficient of the binary symmetric channel**: for `0 ≤ lam ≤ 1`,
`fDivSDPI (fun t ↦ (t - 1) ^ 2) (bscKernel lam) = ENNReal.ofReal ((1 - 2 * lam) ^ 2)`. -/
theorem bsc_chiSq_sdpi {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    fDivSDPI (fun t : ℝ ↦ (t - 1) ^ 2) (bscKernel lam) = ENNReal.ofReal ((1 - 2 * lam) ^ 2) := by
  let φ : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  apply le_antisymm
  · rw [fDivSDPI_def]; simp_rw [fDivSDPIAt_def]
    refine iSup₂_le fun μ _ ↦ iSup₂_le fun ν _ ↦ iSup₂_le fun hne _ ↦ ?_
    by_cases hfin : fDiv φ ν μ = ⊤; · rw [hfin, ENNReal.div_top]; exact bot_le
    refine ENNReal.div_le_of_le_mul' ?_; rw [mul_comm, fDiv_sub_one_sq, fDiv_sub_one_sq]
    have hνμ : ν ≪ μ := absolutelyContinuous_of_chiSqDiv_ne_top (by rwa [← fDiv_sub_one_sq])
    let p : unitInterval := ⟨ν.real {true}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    let q : unitInterval := ⟨μ.real {true}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    have hνeq : ν = bernoulliMeasure true false p := measure_bool_eq_bernoulli ν
    have hμeq : μ = bernoulliMeasure true false q := measure_bool_eq_bernoulli μ
    have hpq : (p : ℝ) ≠ (q : ℝ) := fun h ↦ hne (by rw [hνeq, hμeq]; congr 2; exact Subtype.ext h)
    have hq0 : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 fun hq ↦ hpq <| by
      have hνt : ν {true} = 0 :=
        hνμ (by rw [hμeq, bernoulli_true_singleton, ← hq, ENNReal.ofReal_zero])
      rw [hνeq, bernoulli_true_singleton, ENNReal.ofReal_eq_zero] at hνt; linarith [p.2.1]
    have hq1 : (q : ℝ) < 1 := lt_of_le_of_ne q.2.2 fun hq ↦ hpq <| by
      have hνf : ν {false} = 0 :=
        hνμ (by rw [hμeq, bernoulli_false_singleton, hq, sub_self, ENNReal.ofReal_zero])
      rw [hνeq, bernoulli_false_singleton, ENNReal.ofReal_eq_zero] at hνf; linarith [p.2.2]
    rw [hνeq, hμeq, bscKernel_comp_bernoulli h0 h1 p, bscKernel_comp_bernoulli h0 h1 q,
      chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p hq0 hq1]
    let p' : unitInterval := ⟨lam + (1 - 2 * lam) * (p : ℝ),
      ⟨by nlinarith [p.2.1, p.2.2], by nlinarith [p.2.1, p.2.2]⟩⟩
    let q' : unitInterval := ⟨lam + (1 - 2 * lam) * (q : ℝ),
      ⟨by nlinarith [q.2.1, q.2.2], by nlinarith [q.2.1, q.2.2]⟩⟩
    have hq'var : (q : ℝ) * (1 - q) ≤ (q' : ℝ) * (1 - q') := by
      have hid : (q' : ℝ) * (1 - q') - (q : ℝ) * (1 - q) =
          lam * (1 - lam) * (1 - 2 * q) ^ 2 := by dsimp [q']; ring
      nlinarith [sq_nonneg (1 - 2 * (q : ℝ)), mul_nonneg h0 (sub_nonneg.mpr h1)]
    rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p'
      (lt_of_le_of_ne q'.2.1 fun h ↦ by nlinarith [hq'var, sub_pos.mpr hq1, q'.2.2])
      (lt_of_le_of_ne q'.2.2 fun h ↦ by nlinarith [hq'var, sub_pos.mpr hq1, q'.2.1]),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show ((p' : ℝ) - q') ^ 2 = (1 - 2 * lam) ^ 2 * ((p : ℝ) - q) ^ 2 by dsimp [p', q']; ring,
      div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (inv_anti₀ (mul_pos hq0 (sub_pos.mpr hq1)) hq'var) (sq_nonneg _)) (sq_nonneg _)
  · let half : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
    let μ : Measure Bool := bernoulliMeasure true false half
    let ν : Measure Bool := bernoulliMeasure true false 1
    have hne : ν ≠ μ := fun h ↦ by
      have := congrArg (fun m : Measure Bool ↦ ENNReal.toReal (m {true})) h
      simp only [ν, μ, bernoulli_true_singleton,
        show ((1 : unitInterval) : ℝ) = 1 from rfl, ENNReal.ofReal_one, ENNReal.toReal_one] at this
      rw [ENNReal.toReal_ofReal half.2.1] at this; dsimp [half] at this; norm_num at this
    have hχ : fDiv φ ν μ = 1 := by
      rw [fDiv_sub_one_sq, chiSqDiv_bernoulliMeasure_of_pos_of_lt_one 1
        (by dsimp [half]; norm_num) (by dsimp [half]; norm_num)]
      dsimp [half]; norm_num [show ((1 : unitInterval) : ℝ) = 1 from rfl]
    have hle_sup : fDiv φ (bscKernel lam ∘ₘ ν) (bscKernel lam ∘ₘ μ) / fDiv φ ν μ ≤
        fDivSDPI φ (bscKernel lam) := by
      rw [fDivSDPI_def]; simp_rw [fDivSDPIAt_def]
      exact le_iSup_of_le μ (le_iSup_of_le inferInstance (le_iSup_of_le ν
        (le_iSup_of_le inferInstance (le_iSup_of_le hne
          (le_iSup_of_le (by rw [hχ]; exact one_ne_zero) le_rfl)))))
    refine le_trans ?_ hle_sup
    rw [hχ, div_one, fDiv_sub_one_sq, bscKernel_comp_bernoulli h0 h1 1,
      bscKernel_comp_bernoulli h0 h1 half]
    have hhalf : (⟨lam + (1 - 2 * lam) * (half : ℝ),
        ⟨by nlinarith [half.2.1, half.2.2], by nlinarith [half.2.1, half.2.2]⟩⟩ : unitInterval) =
        half := by ext; dsimp [half]; ring
    rw [hhalf, chiSqDiv_bernoulliMeasure_of_pos_of_lt_one _ (by dsimp [half]; norm_num)
      (by dsimp [half]; norm_num)]
    exact le_of_eq (congrArg ENNReal.ofReal (by dsimp [half]; norm_num; ring))

end ChiSqTensorisation

end InformationTheory
