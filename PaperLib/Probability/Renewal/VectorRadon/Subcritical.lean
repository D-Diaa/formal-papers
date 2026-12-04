module

public import PaperLib.Probability.Renewal.VectorRadon.NonLattice

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Subcritical Renewal Stability, Case (2), and Polynomial Renewal Transfers

Subcritical discrete-shift renewal stability (`perronRoot B < 1`), basic-class spectral radius
estimates for closed subgraphs of nonnegative matrices, **Case (2)** of the unconditional (Lean with
standard axioms) reducible discrete-shift renewal theorem (non-accessing states vanish at `+∞` and
preserve
`SummableUnitIntervalSup`), and the polynomial-rate renewal transfer lemmas for subcritical blocks
and higher-height basic classes used in `PaperLib.Probability.Renewal.VectorRadon.Reducible`.

## Main declarations

* `ProbabilityTheory.summableUnitIntervalSup_discreteRenewalSol_of_perronRoot_lt`,
  `ProbabilityTheory.tendsto_discreteRenewalSol_of_perronRoot_lt`.
* `Matrix.exists_isBasicClass_of_perronRoot_pos`, `Matrix.pow_submatrixClass_eq_of_closed`,
  `Matrix.perronRoot_submatrixClass_lt_of_closed_no_basicClass`.
* `ProbabilityTheory.summableUnitIntervalSup_discreteRenewalSol_of_not_hasBasicClassAccess`,
  `ProbabilityTheory.tendsto_discreteRenewalSol_of_not_hasBasicClassAccess`.
* `ProbabilityTheory.discreteRenewalSol_submatrixClass_eq`,
  `ProbabilityTheory.exists_bound_discreteRenewalSol_on_Iic`,
  `ProbabilityTheory.tendsto_rpow_neg_mul_sum_pow`,
  `ProbabilityTheory.tendsto_discreteRenewalSol_subcritical_transfer`,
  `ProbabilityTheory.tendsto_discreteRenewalSol_basic_succ_transfer`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Matrix NNReal ENNReal Topology MeasureTheory

namespace ProbabilityTheory

/-! ### 2. Subcritical renewal stability, basic-class spectral radius, and Case (2) -/

section SubcriticalAndBasicClass

variable {ι : Type*}

/-- On a matrix with spectral radius `perronRoot B < 1`, `discreteRenewalSol B T z` preserves
`SummableUnitIntervalSup` for any shift `T : ℝ`. -/
theorem summableUnitIntervalSup_discreteRenewalSol_of_perronRoot_lt [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hρ : Matrix.perronRoot B < 1)
    (T : ℝ) {z : ι → ℝ → ℝ} (hz : ∀ j, SummableUnitIntervalSup (z j)) (i : ι) :
    SummableUnitIntervalSup (discreteRenewalSol B T z i) := by
  obtain ⟨C, hC, r, ⟨hr0, hr1⟩, hpow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  let q (k : ℕ) : ℤ := ⌊-((k : ℝ) * T)⌋
  let a (j : ι) (k : ℕ) (m : ℤ) : ℝ :=
    C * r ^ k * (unitIntervalSup (z j) (m + q k) + unitIntervalSup (z j) (m + q k + 1))
  let S (j : ι) : ℝ := ∑' m : ℤ, unitIntervalSup (z j) m
  have hS_nn (j : ι) : 0 ≤ S j := tsum_nonneg fun m ↦ unitIntervalSup_nonneg (z j) m
  have ha_nn (j : ι) (k : ℕ) (m : ℤ) : 0 ≤ a j k m :=
    mul_nonneg (mul_nonneg hC.le (pow_nonneg hr0.le k))
      (add_nonneg (unitIntervalSup_nonneg _ _) (unitIntervalSup_nonneg _ _))
  have ha_summ_k (j : ι) (m : ℤ) : Summable (fun k : ℕ ↦ a j k m) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ha_nn j k m) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left (C * (2 * S j)))
    have h1 : unitIntervalSup (z j) (m + q k) ≤ S j :=
      (hz j).summable.le_tsum _ fun _ _ ↦ unitIntervalSup_nonneg _ _
    have h2 : unitIntervalSup (z j) (m + q k + 1) ≤ S j :=
      (hz j).summable.le_tsum _ fun _ _ ↦ unitIntervalSup_nonneg _ _
    have hle : unitIntervalSup (z j) (m + q k) + unitIntervalSup (z j) (m + q k + 1) ≤ 2 * S j := by
      linarith
    calc a j k m ≤ C * r ^ k * (2 * S j) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hC.le (pow_nonneg hr0.le k))
      _ = C * (2 * S j) * r ^ k := by ring
  have hpoint (m : ℤ) {x : ℝ} (hx : x ∈ Set.Ioc (m : ℝ) ((m : ℝ) + 1)) :
      |discreteRenewalSol B T z i x| ≤ ∑ j : ι, ∑' k : ℕ, a j k m := by
    have hz_le (j : ι) (k : ℕ) :
        |z j (x - (k : ℝ) * T)| ≤
          unitIntervalSup (z j) (m + q k) + unitIntervalSup (z j) (m + q k + 1) := by
      have hfl := Int.floor_le (-((k : ℝ) * T))
      have hfl1 := Int.lt_floor_add_one (-((k : ℝ) * T))
      by_cases hle : x - (k : ℝ) * T ≤ ((m + q k : ℤ) : ℝ) + 1
      · have hmem : x - (k : ℝ) * T ∈ Set.Ioc ((m + q k : ℤ) : ℝ) (((m + q k : ℤ) : ℝ) + 1) := by
          push_cast at hle ⊢; exact ⟨by linarith [hx.1], hle⟩
        exact ((hz j).abs_le_unitIntervalSup hmem).trans
          (le_add_of_nonneg_right (unitIntervalSup_nonneg _ _))
      · have hmem : x - (k : ℝ) * T ∈
            Set.Ioc ((m + q k + 1 : ℤ) : ℝ) (((m + q k + 1 : ℤ) : ℝ) + 1) := by
          push_cast at hle ⊢; exact ⟨by linarith, by linarith [hx.2]⟩
        exact ((hz j).abs_le_unitIntervalSup hmem).trans
          (le_add_of_nonneg_left (unitIntervalSup_nonneg _ _))
    have hterm_le (j : ι) (k : ℕ) : |(B ^ k) i j * z j (x - (k : ℝ) * T)| ≤ a j k m := by
      rw [abs_mul]
      exact mul_le_mul (hpow k i j) (hz_le j k) (abs_nonneg _)
        (mul_nonneg hC.le (pow_nonneg hr0.le k))
    have hterm_summ (j : ι) : Summable (fun k : ℕ ↦ |(B ^ k) i j * z j (x - (k : ℝ) * T)|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hterm_le j) (ha_summ_k j m)
    have habs_summ : Summable (fun k : ℕ ↦ |((B ^ k) *ᵥ (fun j ↦ z j (x - (k : ℝ) * T))) i|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ Finset.abs_sum_le_sum_abs _ _)
        (summable_sum fun j _ ↦ hterm_summ j)
    have hnorm_summ :
        Summable (fun k : ℕ ↦ ‖((B ^ k) *ᵥ (fun j ↦ z j (x - (k : ℝ) * T))) i‖) := by
      simpa only [Real.norm_eq_abs] using habs_summ
    calc |discreteRenewalSol B T z i x|
        ≤ ∑' k : ℕ, |((B ^ k) *ᵥ (fun j ↦ z j (x - (k : ℝ) * T))) i| := by
          rw [discreteRenewalSol_def]
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_summ
      _ ≤ ∑' k : ℕ, ∑ j : ι, |(B ^ k) i j * z j (x - (k : ℝ) * T)| :=
          habs_summ.tsum_le_tsum (fun k ↦ Finset.abs_sum_le_sum_abs _ _)
            (summable_sum fun j _ ↦ hterm_summ j)
      _ = ∑ j : ι, ∑' k : ℕ, |(B ^ k) i j * z j (x - (k : ℝ) * T)| :=
          Summable.tsum_finsetSum fun j _ ↦ hterm_summ j
      _ ≤ ∑ j : ι, ∑' k : ℕ, a j k m :=
          Finset.sum_le_sum fun j _ ↦ (hterm_summ j).tsum_le_tsum (hterm_le j) (ha_summ_k j m)
  refine ⟨fun m ↦ ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hpoint m hx⟩, ?_⟩
  have hsum_j (j : ι) : Summable (fun m : ℤ ↦ ∑' k : ℕ, a j k m) := by
    refine summable_of_sum_le (c := ∑' k : ℕ, C * (2 * S j) * r ^ k)
      (fun m ↦ tsum_nonneg fun k ↦ ha_nn j k m) fun F ↦ ?_
    rw [← Summable.tsum_finsetSum fun m _ ↦ ha_summ_k j m]
    refine (summable_sum fun m _ ↦ ha_summ_k j m).tsum_le_tsum (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left (C * (2 * S j)))
    calc ∑ m ∈ F, a j k m
        = C * r ^ k * (∑ m ∈ F, unitIntervalSup (z j) (m + q k) +
            ∑ m ∈ F, unitIntervalSup (z j) (m + q k + 1)) := by
          simp only [a, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ C * r ^ k * (S j + S j) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
            (mul_nonneg hC.le (pow_nonneg hr0.le k))
          · have h1 := ((hz j).summable.comp_injective (add_left_injective (q k))).sum_le_tsum F
              fun _ _ ↦ unitIntervalSup_nonneg _ _
            exact h1.trans_eq ((Equiv.addRight (q k)).tsum_eq (unitIntervalSup (z j)))
          · have h2 := ((hz j).summable.comp_injective (add_left_injective (q k + 1))).sum_le_tsum F
              fun _ _ ↦ unitIntervalSup_nonneg _ _
            have heq : (fun m : ℤ ↦ unitIntervalSup (z j) (m + q k + 1)) =
                (fun m : ℤ ↦ unitIntervalSup (z j) (m + (q k + 1))) := by ext m; congr 1; omega
            rw [heq]
            exact h2.trans_eq ((Equiv.addRight (q k + 1)).tsum_eq (unitIntervalSup (z j)))
      _ = C * (2 * S j) * r ^ k := by ring
  refine Summable.of_nonneg_of_le (fun m ↦ unitIntervalSup_nonneg _ m) (fun m ↦ ?_)
    (summable_sum (s := Finset.univ) fun j _ ↦ hsum_j j)
  exact unitIntervalSup_le
    (Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun k ↦ ha_nn j k m) (fun _ hx ↦ hpoint m hx)

/-- On a matrix with spectral radius `perronRoot B < 1`, `discreteRenewalSol B T z i x → 0`
as `x → +∞` for any shift `T : ℝ` whenever each component of `z` has `SummableUnitIntervalSup`. -/
theorem tendsto_discreteRenewalSol_of_perronRoot_lt [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hρ : Matrix.perronRoot B < 1)
    (T : ℝ) {z : ι → ℝ → ℝ} (hz : ∀ j, SummableUnitIntervalSup (z j)) (i : ι) :
    Tendsto (discreteRenewalSol B T z i) atTop (𝓝 0) :=
  (summableUnitIntervalSup_discreteRenewalSol_of_perronRoot_lt hρ T hz i).tendsto_atTop_zero

end SubcriticalAndBasicClass

end ProbabilityTheory

namespace Matrix

variable {ι : Type*}

private lemma perronRoot_eq_zero_of_isEmpty [Fintype ι] [IsEmpty ι] (B : Matrix ι ι ℝ) :
    perronRoot B = 0 := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]
  refine le_antisymm ?_ (gelfandRadius_nonneg _)
  have h1 : gelfandRadius (B.map Complex.ofReal) ^ 1 ≤ ‖(B.map Complex.ofReal) ^ 1‖ :=
    gelfandRadius_pow_le_norm_pow _ one_ne_zero
  rw [pow_one, pow_one, Matrix.linfty_opNorm_def] at h1
  simpa using h1

/-- Every finite nonnegative real matrix with strictly positive Perron root possesses at least one
basic communicating class. -/
theorem exists_isBasicClass_of_perronRoot_pos [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) (hpos : 0 < perronRoot B) :
    ∃ J : Set ι, IsBasicClass B J := by
  classical
  have hne_ι : Nonempty ι := by
    by_contra hemp
    have : IsEmpty ι := not_nonempty_iff.mp hemp
    linarith [perronRoot_eq_zero_of_isEmpty B]
  obtain ⟨r, hr, hspec, v, hv0, hvne, hBv⟩ := exists_mulVec_eq_smul_of_nonneg hB
  have hr_eq : r = perronRoot B := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
  subst hr_eq
  let E : Finset ι := Finset.univ.filter fun a ↦ 0 < v a
  have hE_ne : E.Nonempty := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hvne
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt_of_le_of_ne (hv0 a) (Ne.symm ha)⟩⟩
  let reach (a : ι) : Finset ι := Finset.univ.filter fun b ↦ b = a ∨ HasAccess B a b
  have hmem_reach (a b : ι) : b ∈ reach a ↔ b = a ∨ HasAccess B a b := by simp [reach]
  obtain ⟨x, hxE, hmin⟩ := Finset.exists_min_image E (fun a ↦ (reach a).card) hE_ne
  have hvx : 0 < v x := (Finset.mem_filter.mp hxE).2
  have hstep : ∀ a : ι, (a = x ∨ Communicates B x a) → ∀ b : ι, 0 < B a b → 0 < v b →
      HasAccess B x b ∧ (b = x ∨ HasAccess B b x) := by
    intro a ha b hab hvb
    have hxb : HasAccess B x b := by
      rcases ha with rfl | hcomm
      · exact hasAccess_of_pos hab
      · exact hcomm.1.trans hB (hasAccess_of_pos hab)
    have hsub : reach b ⊆ reach x := fun c hc ↦ (hmem_reach x c).mpr <| by
      rcases (hmem_reach b c).mp hc with rfl | hbc
      · exact Or.inr hxb
      · exact Or.inr (hxb.trans hB hbc)
    have heq : reach b = reach x :=
      Finset.eq_of_subset_of_card_le hsub (hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hvb⟩))
    have hx_in : x ∈ reach b := by rw [heq]; exact (hmem_reach x x).mpr (Or.inl rfl)
    exact ⟨hxb, ((hmem_reach b x).mp hx_in).imp Eq.symm id⟩
  have hsum_pos : 0 < ∑ b : ι, B x b * v b := by
    have h1 : (B *ᵥ v) x = perronRoot B * v x := congrFun hBv x
    rw [Matrix.mulVec, dotProduct] at h1
    rw [h1]; exact mul_pos hpos hvx
  obtain ⟨b₀, _, hb₀⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun b _ ↦ mul_nonneg (hB x b) (hv0 b)).mp hsum_pos
  have hBxb₀ : 0 < B x b₀ := lt_of_le_of_ne (hB x b₀) fun h0 ↦ hb₀.ne' (by rw [← h0, zero_mul])
  have hvb₀ : 0 < v b₀ := lt_of_le_of_ne (hv0 b₀) fun h0 ↦ hb₀.ne' (by rw [← h0, mul_zero])
  have hxx : HasAccess B x x := by
    obtain ⟨hxb₀, hb₀x⟩ := hstep x (Or.inl rfl) b₀ hBxb₀ hvb₀
    rcases hb₀x with rfl | hb₀x'
    · exact hxb₀
    · exact hxb₀.trans hB hb₀x'
  let J : Set ι := communicatingClass B x
  have hJ : IsCommunicatingClass B J := isCommunicatingClass_communicatingClass hB hxx
  have hxJ : x ∈ J := ⟨hxx, hxx⟩
  have _ : Fintype J := Fintype.ofFinite J
  let w : J → ℝ := fun a ↦ v a.1
  have hw0 : 0 ≤ w := fun a ↦ hv0 a.1
  have hwne : w ≠ 0 := fun h0 ↦ hvx.ne' (congrFun h0 ⟨x, hxJ⟩)
  have hBw : perronRoot B • w ≤ submatrixClass B J *ᵥ w := fun a ↦ by
    have hEq : (B *ᵥ v) a.1 = perronRoot B * v a.1 := congrFun hBv a.1
    rw [Pi.smul_apply, smul_eq_mul, show w a = v a.1 from rfl, ← hEq,
      Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    have hmap : ∑ b : J, submatrixClass B J a b * w b =
        ∑ b ∈ (Finset.univ : Finset J).map ⟨Subtype.val, Subtype.coe_injective⟩, B a.1 b * v b := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    refine le_of_eq (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
    have hbJ : b ∉ J := fun hmem ↦ hb (Finset.mem_map.mpr ⟨⟨b, hmem⟩, Finset.mem_univ _, rfl⟩)
    by_contra hne0
    have hBab : 0 < B a.1 b :=
      lt_of_le_of_ne (hB a.1 b) fun h0 ↦ hne0 (by rw [← h0, zero_mul])
    have hvb : 0 < v b :=
      lt_of_le_of_ne (hv0 b) fun h0 ↦ hne0 (by rw [← h0, mul_zero])
    obtain ⟨hxb, hbx⟩ := hstep a.1 (Or.inr a.2) b hBab hvb
    rcases hbx with rfl | hbx'
    · exact hbJ hxJ
    · exact hbJ ⟨hxb, hbx'⟩
  have hge : perronRoot B ≤ perronRoot (submatrixClass B J) := by
    have hspec_le := ofReal_le_spectralRadius_of_smul_le_mulVec
      (A := submatrixClass B J) (fun a b ↦ hB a.1 b.1) hw0 hwne hBw
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hspec_le
    exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg _)).mp hspec_le
  refine ⟨J, (isBasicClass_iff_of_fintype B J).mpr
    ⟨hJ, le_antisymm (perronRoot_submatrixClass_le hB J) hge⟩⟩

/-- Powers of a closed subset's principal submatrix match the ambient matrix powers on `S` and
vanish from `S` to `Sᶜ`. -/
theorem pow_submatrixClass_eq_of_closed [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {S : Set ι}
    (hS : ∀ a ∈ S, ∀ b : ι, 0 < A a b → b ∈ S) [Fintype S] (k : ℕ) :
    (∀ a ∈ S, ∀ b : ι, b ∉ S → (A ^ k) a b = 0) ∧
      (∀ a b : S, ((submatrixClass A S) ^ k) a b = (A ^ k) a.1 b.1) := by
  induction k with
  | zero =>
    refine ⟨fun a ha b hb ↦ by
        have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
        simp [hne],
      fun a b ↦ by
        by_cases h : a = b
        · subst h; simp
        · have h' : a.1 ≠ b.1 := fun heq ↦ h (Subtype.ext heq)
          simp [h, h']⟩
  | succ k ih =>
    have hzero : ∀ a ∈ S, ∀ b : ι, b ∉ S → (A ^ (k + 1)) a b = 0 := fun a ha b hb ↦ by
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c ∈ S
      · rw [ih.1 c hc b hb, mul_zero]
      · have hAc0 : A a c = 0 := le_antisymm (not_lt.mp fun hpos ↦ hc (hS a ha c hpos)) (hA a c)
        rw [hAc0, zero_mul]
    refine ⟨hzero, fun a b ↦ ?_⟩
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    have hmap : ∑ c : S, submatrixClass A S a c * ((submatrixClass A S) ^ k) c b =
        ∑ c ∈ (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.coe_injective⟩,
          A a.1 c * (A ^ k) c b.1 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [ih.2 c b]; rfl
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
    have hcS : c ∉ S := fun hmem ↦ hc (Finset.mem_map.mpr ⟨⟨c, hmem⟩, Finset.mem_univ _, rfl⟩)
    have hAc0 : A a.1 c = 0 := le_antisymm (not_lt.mp fun hpos ↦ hcS (hS a.1 a.2 c hpos)) (hA a.1 c)
    rw [hAc0, zero_mul]

/-- If `S ⊆ ι` is closed under positive transitions of a nonnegative matrix `A` with
`0 < perronRoot A` and contains no basic class of `A`, then
`perronRoot (submatrixClass A S) < perronRoot A`. -/
theorem perronRoot_submatrixClass_lt_of_closed_no_basicClass [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hpos : 0 < perronRoot A)
    (S : Set ι) [Fintype S] (hS_closed : ∀ a ∈ S, ∀ b : ι, 0 < A a b → b ∈ S)
    (hS_no : ∀ J : Set ι, IsBasicClass A J → Disjoint J S) :
    perronRoot (submatrixClass A S) < perronRoot A := by
  classical
  refine lt_of_le_of_ne (perronRoot_submatrixClass_le hA S) fun heq ↦ ?_
  have hBnn : ∀ a b : S, 0 ≤ submatrixClass A S a b := fun a b ↦ hA a.1 b.1
  have hBpos : 0 < perronRoot (submatrixClass A S) := heq ▸ hpos
  obtain ⟨K, hK⟩ := exists_isBasicClass_of_perronRoot_pos hBnn hBpos
  have hpow := pow_submatrixClass_eq_of_closed hA hS_closed
  have hacc_iff (a b : S) : HasAccess (submatrixClass A S) a b ↔ HasAccess A a.1 b.1 := by
    simp only [hasAccess_def, (hpow _).2]
  have hno_out (a : S) (b : ι) (hb : b ∉ S) : ¬ HasAccess A a.1 b := by
    rintro ⟨m, _, hm⟩; linarith [(hpow m).1 a.1 a.2 b hb]
  let J : Set ι := Subtype.val '' K
  have hJ_comm : IsCommunicatingClass A J := by
    refine ⟨hK.1.1.image Subtype.val, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have hcomm := hK.1.2.1 a ha b hb
      exact ⟨(hacc_iff a b).mp hcomm.1, (hacc_iff b a).mp hcomm.2⟩
    · rintro _ ⟨a, ha, rfl⟩ c hc ⟨hac, hca⟩
      by_cases hcS : c ∈ S
      · have hcK : (⟨c, hcS⟩ : S) ∉ K := fun hmem ↦ hc ⟨⟨c, hcS⟩, hmem, rfl⟩
        exact hK.1.2.2 a ha ⟨c, hcS⟩ hcK
          ⟨(hacc_iff a ⟨c, hcS⟩).mpr hac, (hacc_iff ⟨c, hcS⟩ a).mpr hca⟩
      · exact hno_out a c hcS hac
  have _ : Fintype K := Fintype.ofFinite K
  have _ : Fintype J := Fintype.ofFinite J
  have _ : Nonempty K := hK.1.1.to_subtype
  have _ : Nonempty J := hJ_comm.1.to_subtype
  have hirrK : (submatrixClass (submatrixClass A S) K).IsIrreducible :=
    isIrreducible_submatrixClass hBnn hK.1
  have hirrJ : (submatrixClass A J).IsIrreducible := isIrreducible_submatrixClass hA hJ_comm
  obtain ⟨r, hr, uK, huK, hKu⟩ := hirrK.exists_mulVec_eq_smul
  have hr_eq : r = perronRoot A := by
    have h1 := perronRoot_eq_of_isIrreducible_mulVec hirrK hr.le huK hKu
    have h2 := hK.2
    linarith
  let e : K ≃ J :=
    { toFun := fun a ↦ ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩
      invFun := fun b ↦
        ⟨⟨b.1, by rcases b.2 with ⟨a, _, ha⟩; exact ha ▸ a.2⟩,
         by rcases b.2 with ⟨a, haK, ha⟩
            exact (Subtype.ext ha.symm : (⟨b.1, _⟩ : S) = a).symm ▸ haK⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let uJ : J → ℝ := fun b ↦ uK (e.symm b)
  have huJ : ∀ b : J, 0 < uJ b := fun b ↦ huK (e.symm b)
  have hJu : submatrixClass A J *ᵥ uJ = r • uJ := by
    ext b
    have h1 := congrFun hKu (e.symm b)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← h1]
    exact (Equiv.sum_comp e.symm fun a : K ↦
        submatrixClass (submatrixClass A S) K (e.symm b) a * uK a).trans
      (Finset.sum_congr rfl fun c _ ↦ by
        simp only [submatrixClass_apply, e, Equiv.coe_fn_symm_mk])
  have hperJ : perronRoot (submatrixClass A J) = perronRoot A :=
    (perronRoot_eq_of_isIrreducible_mulVec hirrJ hr.le huJ hJu).trans hr_eq
  have hJ_basic : IsBasicClass A J := (isBasicClass_iff_of_fintype A J).mpr ⟨hJ_comm, hperJ⟩
  obtain ⟨a, ha⟩ := hK.1.1
  exact Set.disjoint_left.mp (hS_no J hJ_basic) ⟨a, ha, rfl⟩ a.2

end Matrix

namespace ProbabilityTheory

section Case2NonAccessing

variable {ι : Type*}

/-- **Case (2) (Non-accessing states — `SummableUnitIntervalSup` preservation)**: if `A ≥ 0`,
`perronRoot A = 1`, `z` satisfies `SummableUnitIntervalSup`, and state `j` accesses no
basic class of `A`, then `discreteRenewalSol A T z j` itself satisfies `SummableUnitIntervalSup`.
-/
theorem summableUnitIntervalSup_discreteRenewalSol_of_not_hasBasicClassAccess
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : Matrix.perronRoot A = 1) (T : ℝ) {z : ι → ℝ → ℝ}
    (hz : ∀ k, SummableUnitIntervalSup (z k)) {j : ι} (hj : ¬ Matrix.HasBasicClassAccess A j) :
    SummableUnitIntervalSup (discreteRenewalSol A T z j) := by
  classical
  let S : Set ι := {k : ι | k = j ∨ Matrix.HasAccess A j k}
  let _ : Fintype S := Fintype.ofFinite S
  have hS_closed : ∀ a ∈ S, ∀ b : ι, 0 < A a b → b ∈ S := fun a ha b hab ↦ by
    rcases ha with rfl | hja
    · exact Or.inr (Matrix.hasAccess_of_pos hab)
    · exact Or.inr (hja.trans hA (Matrix.hasAccess_of_pos hab))
  have hS_no : ∀ J : Set ι, Matrix.IsBasicClass A J → Disjoint J S := fun J hJ ↦
    Set.disjoint_left.mpr fun a haJ haS ↦ hj <| by
      rcases haS with rfl | hja
      · exact ⟨J, hJ, a, haJ, (hJ.1.2.1 a haJ a haJ).1⟩
      · exact ⟨J, hJ, a, haJ, hja⟩
  have hρS : Matrix.perronRoot (Matrix.submatrixClass A S) < 1 :=
    hρ ▸ Matrix.perronRoot_submatrixClass_lt_of_closed_no_basicClass
      hA (by linarith) S hS_closed hS_no
  have hpow := Matrix.pow_submatrixClass_eq_of_closed hA hS_closed
  have hsub := summableUnitIntervalSup_discreteRenewalSol_of_perronRoot_lt
    (B := Matrix.submatrixClass A S) hρS T (fun b ↦ hz b.1) ⟨j, Or.inl rfl⟩
  refine hsub.mono fun x ↦ le_of_eq (congrArg abs ?_)
  rw [discreteRenewalSol_def, discreteRenewalSol_def]
  refine tsum_congr fun k ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  have hmap : ∑ b : S, ((Matrix.submatrixClass A S) ^ k) ⟨j, Or.inl rfl⟩ b *
      z b.1 (x - (k : ℝ) * T) =
      ∑ b ∈ (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.coe_injective⟩,
        (A ^ k) j b * z b (x - (k : ℝ) * T) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [(hpow k).2 ⟨j, Or.inl rfl⟩ b]; rfl
  rw [hmap]
  exact (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ by
    have hbS : b ∉ S := fun hmem ↦ hb (Finset.mem_map.mpr ⟨⟨b, hmem⟩, Finset.mem_univ _, rfl⟩)
    rw [(hpow k).1 j (Or.inl rfl) b hbS, zero_mul]).symm

/-- **Case (2) of the reducible discrete-shift renewal theorem**: if `A ≥ 0`, `perronRoot A = 1`,
`z` satisfies `SummableUnitIntervalSup`, and state `j` accesses no basic class of `A`, then
`discreteRenewalSol A T z j x → 0` as `x → +∞`. -/
theorem tendsto_discreteRenewalSol_of_not_hasBasicClassAccess [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : Matrix.perronRoot A = 1)
    (T : ℝ) {z : ι → ℝ → ℝ} (hz : ∀ k, SummableUnitIntervalSup (z k))
    {j : ι} (hj : ¬ Matrix.HasBasicClassAccess A j) :
    Tendsto (discreteRenewalSol A T z j) atTop (𝓝 0) :=
  (summableUnitIntervalSup_discreteRenewalSol_of_not_hasBasicClassAccess
    hA hρ T hz hj).tendsto_atTop_zero

end Case2NonAccessing

/-! ### 3. Structural inequalities and polynomial-rate renewal transfer lemmas -/

section PolynomialRenewalTransfer

variable {ι : Type*}

/-- If state `j` accesses state `k` in a nonnegative matrix `A`, then `stateHeight A k ≤
stateHeight A j`. -/
theorem stateHeight_le_of_hasAccess [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {j k : ι} (hjk : Matrix.HasAccess A j k) :
    Matrix.stateHeight A k ≤ Matrix.stateHeight A j := by
  by_cases hk : Matrix.HasBasicClassAccess A k
  · obtain ⟨J₀, hJ₀, i₀, hi₀, hki₀⟩ := hk
    rw [Matrix.stateHeight_def]
    refine csSup_le ⟨Matrix.basicClassHeight A J₀, J₀, hJ₀, ⟨i₀, hi₀, hki₀⟩, rfl⟩ ?_
    rintro m ⟨J, hJ, ⟨i, hi, hki⟩, rfl⟩
    exact Matrix.basicClassHeight_le_stateHeight hA hJ hi (hjk.trans hA hki)
  · have hemp : {m : ℕ | ∃ J : Set ι, Matrix.IsBasicClass A J ∧
        (∃ i ∈ J, Matrix.HasAccess A k i) ∧ Matrix.basicClassHeight A J = m} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨J, hJ, hacc, _⟩ ↦ hk ⟨J, hJ, hacc⟩
    rw [Matrix.stateHeight_def, hemp, csSup_empty]
    exact Nat.zero_le _

/-- If state `j` accesses state `k` in a nonnegative matrix `A`, then `statePeriodLcm A k` divides
`statePeriodLcm A j`. -/
theorem statePeriodLcm_dvd_of_hasAccess [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {j k : ι} (hjk : Matrix.HasAccess A j k) :
    Matrix.statePeriodLcm A k ∣ Matrix.statePeriodLcm A j := by
  rw [Matrix.statePeriodLcm_dvd_iff hA]
  rintro J hJ ⟨x, hx, hkx⟩ _
  exact Matrix.matrixPeriod_dvd_statePeriodLcm hA hJ hx (hjk.trans hA hkx)

/-- Any external state `k ∉ J` accessed from a basic class `J` that itself accesses a basic class
has strictly smaller `stateHeight` than states in `J`. -/
theorem stateHeight_lt_of_isBasicClass_not_mem [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {J : Set ι} (hJ : Matrix.IsBasicClass A J)
    {j k : ι} (hj : j ∈ J) (hkJ : k ∉ J) (hjk : Matrix.HasAccess A j k)
    (hk : Matrix.HasBasicClassAccess A k) :
    Matrix.stateHeight A k < Matrix.stateHeight A j := by
  obtain ⟨K₀, hK₀, i₀, hi₀, hki₀⟩ := hk
  have hne : {m : ℕ | ∃ K : Set ι, Matrix.IsBasicClass A K ∧
      (∃ i ∈ K, Matrix.HasAccess A k i) ∧ Matrix.basicClassHeight A K = m}.Nonempty :=
    ⟨Matrix.basicClassHeight A K₀, K₀, hK₀, ⟨i₀, hi₀, hki₀⟩, rfl⟩
  have hbdd : BddAbove {m : ℕ | ∃ K : Set ι, Matrix.IsBasicClass A K ∧
      (∃ i ∈ K, Matrix.HasAccess A k i) ∧ Matrix.basicClassHeight A K = m} :=
    ⟨Fintype.card ι, fun m ⟨K, hK, _, hm⟩ ↦ by
      obtain ⟨L, hL, _, hlen⟩ := Matrix.exists_isBasicChain_basicClassHeight hA hK
      have := hL.length_le_card hA; omega⟩
  obtain ⟨K, hK, ⟨i, hi, hki⟩, hm⟩ := Nat.sSup_mem hne hbdd
  rw [Matrix.stateHeight_def, ← hm, Matrix.stateHeight_eq_basicClassHeight_of_mem hA hJ hj]
  have hneJK : J ≠ K := by
    rintro rfl
    exact hJ.1.2.2 j hj k hkJ ⟨hjk, hki.trans hA (hJ.1.2.1 i hi j hj).1⟩
  exact Matrix.basicClassHeight_lt_of_classAccess hA hJ hK hneJK ⟨j, hj, i, hi, hjk.trans hA hki⟩

/-- Block decomposition of `discreteRenewalSol A T z` onto any subset `J ⊆ ι`: restricting the
solution to `J` solves the renewal equation for `submatrixClass A J` with effective forcing
`z_J(x) = z(x) + ∑_{k ∉ J} A_{·, k} f_k(x - T)`. -/
theorem discreteRenewalSol_submatrixClass_eq [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ}
    (hvan : ∀ k (y : ℝ), y < 0 → z k y = 0) (J : Set ι) [Fintype J] [DecidablePred (· ∈ J)] :
    let zJ : J → ℝ → ℝ := fun a x ↦ z a.1 x +
      ∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∉ J), A a.1 k * discreteRenewalSol A T z k (x - T)
    (∀ a (y : ℝ), y < 0 → zJ a y = 0) ∧
      ∀ (a : J) (x : ℝ), discreteRenewalSol A T z a.1 x =
        discreteRenewalSol (Matrix.submatrixClass A J) T zJ a x := by
  intro zJ
  have hvanJ : ∀ a (y : ℝ), y < 0 → zJ a y = 0 := fun a y hy ↦ by
    dsimp only [zJ]
    rw [hvan a.1 y hy, zero_add]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [discreteRenewalSol_eq_zero_of_neg A hT hvan k (by linarith), mul_zero]
  refine ⟨hvanJ, fun a x ↦ ?_⟩
  have heq := eq_discreteRenewalSol_of_vanish_neg (Matrix.submatrixClass A J) hT hvanJ
    (f := fun b y ↦ discreteRenewalSol A T z b.1 y)
    (fun b y hy ↦ discreteRenewalSol_eq_zero_of_neg A hT hvan b.1 hy) fun b y _ ↦ ?_
  · exact congrFun (congrFun heq a) x
  · rw [satisfiesDiscreteRenewalEq_discreteRenewalSol A hT hvan b.1 y]
    dsimp only [zJ, Matrix.mulVec, dotProduct]
    have hsplit : ∑ k : ι, A b.1 k * discreteRenewalSol A T z k (y - T) =
        (∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∈ J),
            A b.1 k * discreteRenewalSol A T z k (y - T)) +
        (∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∉ J),
            A b.1 k * discreteRenewalSol A T z k (y - T)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : ι ↦ k ∈ J) _).symm
    have hJsum : ∑ c : J, Matrix.submatrixClass A J b c * discreteRenewalSol A T z c.1 (y - T) =
        ∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∈ J),
          A b.1 k * discreteRenewalSol A T z k (y - T) := by
      have hmap : ∑ c : J, A b.1 c.1 * discreteRenewalSol A T z c.1 (y - T) =
          ∑ k ∈ (Finset.univ : Finset J).map ⟨Subtype.val, Subtype.coe_injective⟩,
            A b.1 k * discreteRenewalSol A T z k (y - T) :=
        (Finset.sum_map Finset.univ ⟨Subtype.val, Subtype.coe_injective⟩
          (fun k ↦ A b.1 k * discreteRenewalSol A T z k (y - T))).symm
      refine hmap.trans (Finset.sum_congr ?_ fun _ _ ↦ rfl)
      ext k; simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
        Finset.mem_filter, Subtype.exists, exists_prop, exists_eq_right]
    rw [hsplit, ← hJsum]; ring

/-- Uniform bound for `discreteRenewalSol A T z` on any left half-line `(-∞, X]` when `z` vanishes
on `(-∞, 0)` and is uniformly bounded. -/
theorem exists_bound_discreteRenewalSol_on_Iic [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ}
    (hvan : ∀ k (y : ℝ), y < 0 → z k y = 0)
    (hz_bdd : ∃ Z ≥ 0, ∀ k (y : ℝ), |z k y| ≤ Z) (X : ℝ) :
    ∃ C ≥ 0, ∀ k (y : ℝ), y ≤ X → |discreteRenewalSol A T z k y| ≤ C := by
  obtain ⟨Z, hZ0, hZ⟩ := hz_bdd
  obtain ⟨N, hN⟩ := exists_nat_gt (max X 0 / T)
  have hXN : X < ((N : ℝ) + 1) * T := by
    have h1 := (div_lt_iff₀ hT).mp hN; linarith [le_max_left X 0]
  let fC (k : ι) : ℝ := ∑ n ∈ Finset.range (N + 1), ∑ l : ι, |(A ^ n) k l| * Z
  refine ⟨∑ k : ι, fC k, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hZ0, fun k y hy ↦ ?_⟩
  rw [discreteRenewalSol_eq_finset_sum A hT hvan k (N := N) (lt_of_le_of_lt hy hXN)]
  have hstep (n : ℕ) : |((A ^ n) *ᵥ (fun l ↦ z l (y - (n : ℝ) * T))) k| ≤
      ∑ l : ι, |(A ^ n) k l| * Z := by
    simp only [Matrix.mulVec, dotProduct]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun l _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hZ l _) (abs_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun n _ ↦ hstep n).trans <|
      Finset.single_le_sum (f := fC) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hZ0) (Finset.mem_univ k)

/-- Global polynomial envelope `|f y| ≤ K * (max y 1) ^ m` from local boundedness on left
half-lines and `x ^ (-m) * f x - p x → 0` with `p` bounded. -/
theorem exists_poly_bound_of_tendsto_rpow {f p : ℝ → ℝ} {m : ℕ}
    (hf_loc : ∀ X : ℝ, ∃ C ≥ 0, ∀ y ≤ X, |f y| ≤ C)
    (hp : ∃ M ≥ 0, ∀ x : ℝ, |p x| ≤ M)
    (hlim : Tendsto (fun x : ℝ ↦ x ^ (-(m : ℝ)) * f x - p x) atTop (𝓝 0)) :
    ∃ K ≥ 0, ∀ y : ℝ, |f y| ≤ K * (max y 1) ^ m := by
  obtain ⟨M, hM0, hM⟩ := hp
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  set X : ℝ := max X₀ 1
  obtain ⟨C, hC0, hC⟩ := hf_loc X
  refine ⟨max (M + 1) C, le_trans hC0 (le_max_right _ _), fun y ↦ ?_⟩
  by_cases hy : X ≤ y
  · have hy1 : 1 ≤ y := (le_max_right X₀ 1).trans hy
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have hd := hX₀ y ((le_max_left X₀ 1).trans hy)
    rw [Real.dist_eq, sub_zero] at hd
    have h1 : |y ^ (-(m : ℝ)) * f y| ≤ M + 1 := by
      have htri := abs_add_le (y ^ (-(m : ℝ)) * f y - p y) (p y)
      rw [sub_add_cancel] at htri; linarith [hM y]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _), Real.rpow_neg hy0.le,
      Real.rpow_natCast] at h1
    have h2 : |f y| ≤ (M + 1) * y ^ m := by
      have hp_pos : 0 < y ^ m := pow_pos hy0 m
      have := mul_le_mul_of_nonneg_right h1 hp_pos.le
      rwa [mul_comm ((y ^ m)⁻¹), mul_assoc, inv_mul_cancel₀ hp_pos.ne', mul_one] at this
    rw [max_eq_left hy1]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hy0.le m))
  · have hge1 : 1 ≤ (max y 1) ^ m := one_le_pow₀ (le_max_right y 1)
    exact (hC y (le_of_not_ge hy)).trans <|
      (le_mul_of_one_le_right hC0 hge1).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Shifting an asymptotic relation `x ^ (-m) * f x - p x → 0` by a fixed lag `c : ℝ`. -/
theorem tendsto_rpow_neg_shift {f p : ℝ → ℝ} {m : ℕ}
    (hp : ∃ M ≥ 0, ∀ x : ℝ, |p x| ≤ M)
    (hlim : Tendsto (fun x : ℝ ↦ x ^ (-(m : ℝ)) * f x - p x) atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (-(m : ℝ)) * f (x - c) - p (x - c)) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := hp
  have hrat : Tendsto (fun x : ℝ ↦ ((x - c) / x) ^ m) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 - c * x⁻¹) atTop (𝓝 (1 - c * 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul c)
    rw [mul_zero, sub_zero] at h1
    have h2 : Tendsto (fun x : ℝ ↦ (x - c) / x) atTop (𝓝 1) :=
      h1.congr' <| by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne']
    simpa using h2.pow m
  have hshift := hlim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -c)))
  have hterm1 : Tendsto (fun x : ℝ ↦
      ((x - c) / x) ^ m * ((x - c) ^ (-(m : ℝ)) * f (x - c) - p (x - c))) atTop (𝓝 0) := by
    simpa [Function.comp_apply, sub_eq_add_neg] using hrat.mul hshift
  have hterm2 : Tendsto (fun x : ℝ ↦ (((x - c) / x) ^ m - 1) * p (x - c)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ |((x - c) / x) ^ m - 1| * M) atTop (𝓝 0) := by
      have h1 := (hrat.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul_const M
      simpa using h1
    exact squeeze_zero_norm (fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM (x - c)) (abs_nonneg _)) hsub
  have hadd : Tendsto (fun x : ℝ ↦
      ((x - c) / x) ^ m * ((x - c) ^ (-(m : ℝ)) * f (x - c) - p (x - c)) +
        (((x - c) / x) ^ m - 1) * p (x - c)) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (max c 0)] with x hx
  have hx0 : 0 < x := (le_max_right c 0).trans_lt hx
  have hxc : 0 < x - c := sub_pos.mpr ((le_max_left c 0).trans_lt hx)
  rw [Real.rpow_neg hx0.le, Real.rpow_neg hxc.le, Real.rpow_natCast, Real.rpow_natCast, div_pow]
  have h1 : (x - c) ^ m / x ^ m * ((x - c) ^ m)⁻¹ = (x ^ m)⁻¹ := by
    field_simp [(pow_pos hx0 m).ne', (pow_pos hxc m).ne']
  calc (x - c) ^ m / x ^ m * (((x - c) ^ m)⁻¹ * f (x - c) - p (x - c)) +
        ((x - c) ^ m / x ^ m - 1) * p (x - c)
      = ((x - c) ^ m / x ^ m * ((x - c) ^ m)⁻¹) * f (x - c) - p (x - c) := by ring
    _ = (x ^ m)⁻¹ * f (x - c) - p (x - c) := by rw [h1]

/-- Lower-degree polynomial growth `x ^ (-m') * f x - p x → 0` with `m' < m` vanishes when scaled
by `x ^ (-m)`. -/
theorem tendsto_rpow_neg_of_lt {f p : ℝ → ℝ} {m' m : ℕ} (hlt : m' < m)
    (hp : ∃ M ≥ 0, ∀ x : ℝ, |p x| ≤ M)
    (hlim : Tendsto (fun x : ℝ ↦ x ^ (-(m' : ℝ)) * f x - p x) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ x ^ (-(m : ℝ)) * f x) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := hp
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have hpow0 : Tendsto (fun x : ℝ ↦ ((M + 1) * (x ^ (m - m'))⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (m - m')) atTop atTop :=
      tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hlt)
    simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (M + 1)
  refine squeeze_zero_norm' ?_ hpow0
  filter_upwards [eventually_ge_atTop (max X₀ 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right X₀ 1).trans hx)
  have hd := hX₀ x ((le_max_left X₀ 1).trans hx)
  rw [Real.dist_eq, sub_zero] at hd
  have h1 : |x ^ (-(m' : ℝ)) * f x| ≤ M + 1 := by
    have htri := abs_add_le (x ^ (-(m' : ℝ)) * f x - p x) (p x)
    rw [sub_add_cancel] at htri; linarith [hM x]
  have hpow_eq : x ^ m = x ^ m' * x ^ (m - m') := by
    rw [← pow_add, Nat.add_sub_of_le hlt.le]
  rw [Real.norm_eq_abs, Real.rpow_neg hx0.le, Real.rpow_natCast, hpow_eq,
    mul_inv, mul_comm ((x ^ m')⁻¹), mul_assoc,
    abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hx0 _))]
  have h1' : |(x ^ m')⁻¹ * f x| ≤ M + 1 := by
    rwa [Real.rpow_neg hx0.le, Real.rpow_natCast] at h1
  calc (x ^ (m - m'))⁻¹ * |(x ^ m')⁻¹ * f x|
      ≤ (x ^ (m - m'))⁻¹ * (M + 1) := mul_le_mul_of_nonneg_left h1' (by positivity)
    _ = (M + 1) * (x ^ (m - m'))⁻¹ := mul_comm _ _

/-- Periodicity lifts along divisibility of integer period multiples. -/
theorem periodic_of_dvd_mul {p : ℝ → ℝ} {d L : ℕ} {T : ℝ}
    (hp : Function.Periodic p ((d : ℝ) * T)) (hdvd : d ∣ L) :
    Function.Periodic p ((L : ℝ) * T) := by
  obtain ⟨k, rfl⟩ := hdvd
  have := hp.nat_mul k
  simpa [Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using this

/-- Purely algebraic Riemann-sum limit for shifted polynomial powers:
`x ^ (-(m + 1)) * ∑_{k = 0}^{⌊x / P⌋} 1_{0 ≤ x - (k P + r)} (x - (k P + r))^m → ((m + 1) * P)⁻¹`.
-/
theorem tendsto_rpow_neg_mul_sum_pow (m : ℕ) {P : ℝ} (hP : 0 < P) (r : ℝ) :
    Tendsto (fun x : ℝ ↦
      x ^ (-((m + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (Nat.floor (x / P) + 1),
          if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0)
      atTop (𝓝 (((m + 1 : ℝ) * P)⁻¹)) := by
  have h_alg (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      ((m : ℝ) + 1) * a ^ m * (b - a) ≤ b ^ (m + 1) - a ^ (m + 1) ∧
      b ^ (m + 1) - a ^ (m + 1) ≤ ((m : ℝ) + 1) * b ^ m * (b - a) := by
    have hfac : (∑ i ∈ Finset.range (m + 1), b ^ i * a ^ (m - i)) * (b - a) =
        b ^ (m + 1) - a ^ (m + 1) := by
      simpa [mul_comm] using geom_sum₂_mul b a (m + 1)
    rw [← hfac]
    have hle1 : ((m : ℝ) + 1) * a ^ m ≤ ∑ i ∈ Finset.range (m + 1), b ^ i * a ^ (m - i) := by
      have hconst : ((m : ℝ) + 1) * a ^ m = ∑ _ ∈ Finset.range (m + 1), a ^ m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      rw [hconst]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc a ^ m = a ^ i * a ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le him]
        _ ≤ b ^ i * a ^ (m - i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab i) (pow_nonneg ha _)
    have hle2 : ∑ i ∈ Finset.range (m + 1), b ^ i * a ^ (m - i) ≤ ((m : ℝ) + 1) * b ^ m := by
      have hconst : ((m : ℝ) + 1) * b ^ m = ∑ _ ∈ Finset.range (m + 1), b ^ m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      rw [hconst]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc b ^ i * a ^ (m - i) ≤ b ^ i * b ^ (m - i) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg (ha.trans hab) _)
        _ = b ^ m := by rw [← pow_add, Nat.add_sub_of_le him]
    exact ⟨mul_le_mul_of_nonneg_right hle1 (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_right hle2 (sub_nonneg.mpr hab)⟩
  set C : ℝ := max (-r) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hlim_lo : Tendsto (fun x : ℝ ↦
      ((x - r) ^ (m + 1) - C ^ (m + 1)) / (((m : ℝ) + 1) * P * x ^ (m + 1)))
      atTop (𝓝 (((m + 1 : ℝ) * P)⁻¹)) := by
    have hrat : Tendsto (fun x : ℝ ↦ ((x - r) / x) ^ (m + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 - r * x⁻¹) atTop (𝓝 (1 - r * 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul r)
      rw [mul_zero, sub_zero] at h1
      have h2 : Tendsto (fun x : ℝ ↦ (x - r) / x) atTop (𝓝 1) :=
        h1.congr' <| by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
      simpa using h2.pow (m + 1)
    have htail : Tendsto (fun x : ℝ ↦ C ^ (m + 1) * (x ^ (m + 1))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.succ_ne_zero m))).const_mul
        (C ^ (m + 1))
    have hcomb := (hrat.sub htail).mul_const (((m + 1 : ℝ) * P)⁻¹)
    rw [sub_zero, one_mul] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow]; field_simp [(pow_pos hx (m + 1)).ne', hP.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
  have hlim_hi : Tendsto (fun x : ℝ ↦
      ((x - r) ^ (m + 1) + ((m : ℝ) + 1) * P * (x - r) ^ m + ((m : ℝ) + 1) * P * 1) /
        (((m : ℝ) + 1) * P * x ^ (m + 1)))
      atTop (𝓝 (((m + 1 : ℝ) * P)⁻¹)) := by
    have hrat1 : Tendsto (fun x : ℝ ↦ ((x - r) / x) ^ (m + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 - r * x⁻¹) atTop (𝓝 (1 - r * 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul r)
      rw [mul_zero, sub_zero] at h1
      have h2 : Tendsto (fun x : ℝ ↦ (x - r) / x) atTop (𝓝 1) :=
        h1.congr' <| by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
      simpa using h2.pow (m + 1)
    have hrat2 : Tendsto (fun x : ℝ ↦ ((x - r) / x) ^ m * x⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 - r * x⁻¹) atTop (𝓝 (1 - r * 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul r)
      rw [mul_zero, sub_zero] at h1
      have h2 : Tendsto (fun x : ℝ ↦ (x - r) / x) atTop (𝓝 1) :=
        h1.congr' <| by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
      simpa using (h2.pow m).mul tendsto_inv_atTop_zero
    have hrat3 : Tendsto (fun x : ℝ ↦ (x ^ (m + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.succ_ne_zero m))
    have hcomb := ((hrat1.mul_const (((m + 1 : ℝ) * P)⁻¹)).add hrat2).add hrat3
    rw [one_mul, add_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, div_pow, pow_succ]
    field_simp [(pow_pos hx m).ne', hx.ne', hP.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [eventually_gt_atTop (max (r + P) 1)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hx.le)
    have hxr : 0 ≤ x - r := by linarith [(le_max_left (r + P) 1).trans hx.le]
    let N : ℕ := Nat.floor (x / P)
    let t (k : ℕ) : ℝ := max (x - ((k : ℝ) * P + r)) 0
    have hstep (k : ℕ) :
        t k ^ (m + 1) - t (k + 1) ^ (m + 1) ≤
          ((m : ℝ) + 1) * P *
            (if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0) := by
      have hmono : t (k + 1) ≤ t k := max_le_max_right 0 (by push_cast; nlinarith)
      have hdiff : t k - t (k + 1) ≤ P := by
        dsimp only [t]; push_cast
        by_cases h1 : 0 ≤ x - ((k : ℝ) * P + r)
        · rw [max_eq_left h1]
          linarith [le_max_left (x - (((k : ℝ) + 1) * P + r)) 0]
        · rw [max_eq_right (le_of_not_ge h1), max_eq_right (by nlinarith)]
          linarith
      by_cases h1 : 0 ≤ x - ((k : ℝ) * P + r)
      · rw [ite_eq_left h1]
        have htk : t k = x - ((k : ℝ) * P + r) := max_eq_left h1
        calc t k ^ (m + 1) - t (k + 1) ^ (m + 1)
            ≤ ((m : ℝ) + 1) * t k ^ m * (t k - t (k + 1)) :=
              (h_alg (t (k + 1)) (t k) (le_max_right _ _) hmono).2
          _ ≤ ((m : ℝ) + 1) * t k ^ m * P :=
              mul_le_mul_of_nonneg_left hdiff (by positivity)
          _ = ((m : ℝ) + 1) * P * (x - ((k : ℝ) * P + r)) ^ m := by rw [htk]; ring
      · rw [ite_eq_right h1, mul_zero]
        have ht0 : t k = 0 := max_eq_right (le_of_not_ge h1)
        have ht1 : t (k + 1) = 0 := max_eq_right (by push_cast; nlinarith)
        simp [ht0, ht1]
    have htele : t 0 ^ (m + 1) - t (N + 1) ^ (m + 1) =
        ∑ k ∈ Finset.range (N + 1), (t k ^ (m + 1) - t (k + 1) ^ (m + 1)) := by
      simpa using (Finset.sum_range_sub' (fun k ↦ t k ^ (m + 1)) (N + 1)).symm
    have hsum_ge : t 0 ^ (m + 1) - t (N + 1) ^ (m + 1) ≤
        ((m : ℝ) + 1) * P * ∑ k ∈ Finset.range (N + 1),
          (if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0) := by
      rw [htele, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hstep k
    have ht0_eq : t 0 = x - r := by simp [t, max_eq_left hxr]
    have htN_le : t (N + 1) ≤ C := by
      have hxN : x < ((N : ℝ) + 1) * P := (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one (x / P))
      refine max_le ?_ hC0
      push_cast; linarith [le_max_left (-r) 0]
    have htN_pow : t (N + 1) ^ (m + 1) ≤ C ^ (m + 1) :=
      pow_le_pow_left₀ (le_max_right _ _) htN_le (m + 1)
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast, div_le_iff₀ (by positivity)]
    have hden : 0 < ((m : ℝ) + 1) * P := by positivity
    calc (x - r) ^ (m + 1) - C ^ (m + 1)
        ≤ t 0 ^ (m + 1) - t (N + 1) ^ (m + 1) := by rw [ht0_eq]; linarith
      _ ≤ ((m : ℝ) + 1) * P * ∑ k ∈ Finset.range (N + 1),
            (if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0) := hsum_ge
      _ = (x ^ (m + 1))⁻¹ * (∑ k ∈ Finset.range (N + 1),
            (if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0)) *
            (((m : ℝ) + 1) * P * x ^ (m + 1)) := by
          have hpne : x ^ (m + 1) ≠ 0 := (pow_pos hx0 (m + 1)).ne'
          calc ((m : ℝ) + 1) * P * ∑ k ∈ Finset.range (N + 1),
                  (if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0)
              = ((x ^ (m + 1))⁻¹ * x ^ (m + 1)) * (((m : ℝ) + 1) * P *
                  ∑ k ∈ Finset.range (N + 1),
                    (if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0)) := by
                rw [inv_mul_cancel₀ hpne, one_mul]
            _ = _ := by ring
  · filter_upwards [eventually_gt_atTop (max (r + P) 1)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hx.le)
    have hxr : 0 ≤ x - r := by linarith [(le_max_left (r + P) 1).trans hx.le]
    let N : ℕ := Nat.floor (x / P)
    let t (k : ℕ) : ℝ := max (x - ((k : ℝ) * P + r)) 0
    -- For `k ≥ 1`, either `x - (k P + r) > 0` (so `t(k-1) - t(k) = P`) or `= 0` (at most one `k`)
    have hstep (k : ℕ) (hk : 1 ≤ k) :
        ((m : ℝ) + 1) * P *
            (if 0 < x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0) ≤
          t (k - 1) ^ (m + 1) - t k ^ (m + 1) := by
      by_cases h1 : 0 < x - ((k : ℝ) * P + r)
      · rw [ite_eq_left h1]
        have htk : t k = x - ((k : ℝ) * P + r) := max_eq_left h1.le
        have htk1 : t (k - 1) = x - ((k : ℝ) * P + r) + P := by
          have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk, Nat.cast_one]
          have hnn : 0 ≤ x - (((k - 1 : ℕ) : ℝ) * P + r) := by rw [hk']; nlinarith
          rw [show t (k - 1) = x - (((k - 1 : ℕ) : ℝ) * P + r) from max_eq_left hnn, hk']; ring
        have h1' := (h_alg (t k) (t (k - 1)) (by rw [htk]; exact h1.le)
          (by rw [htk, htk1]; linarith)).1
        rw [htk1, htk, add_sub_cancel_left] at h1'
        rw [htk1, htk]; linarith
      · rw [ite_eq_right h1, mul_zero]
        have hmono : t k ≤ t (k - 1) := max_le_max_right 0 <| by
          have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          nlinarith
        exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) hmono (m + 1))
    -- Separate `k = 0`, positive `x - (k P + r)`, and the at-most-one `k` where `x - (k P + r) = 0`
    have hsum_le :
        ∑ k ∈ Finset.range (N + 1),
            (if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0) ≤
          (x - r) ^ m + 1 +
            ∑ k ∈ Finset.range N,
              (if 0 < x - (((k + 1 : ℕ) : ℝ) * P + r) then
                (x - (((k + 1 : ℕ) : ℝ) * P + r)) ^ m else 0) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_add, ite_eq_left hxr]
      have hzero_count :
          ∑ k ∈ Finset.range N,
            ((if 0 ≤ x - (((k + 1 : ℕ) : ℝ) * P + r) then
                (x - (((k + 1 : ℕ) : ℝ) * P + r)) ^ m else 0) -
              (if 0 < x - (((k + 1 : ℕ) : ℝ) * P + r) then
                (x - (((k + 1 : ℕ) : ℝ) * P + r)) ^ m else 0)) ≤ 1 := by
        let S0 := (Finset.range N).filter fun k ↦ x - (((k + 1 : ℕ) : ℝ) * P + r) = 0
        have hcard : S0.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          have hEq : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) :=
            mul_right_cancel₀ hP.ne' (by linarith)
          exact_mod_cast (by exact_mod_cast hEq : a + 1 = b + 1) |> Nat.succ.inj
        calc ∑ k ∈ Finset.range N,
              ((if 0 ≤ x - (((k + 1 : ℕ) : ℝ) * P + r) then
                  (x - (((k + 1 : ℕ) : ℝ) * P + r)) ^ m else 0) -
                (if 0 < x - (((k + 1 : ℕ) : ℝ) * P + r) then
                  (x - (((k + 1 : ℕ) : ℝ) * P + r)) ^ m else 0))
            ≤ ∑ k ∈ Finset.range N, if k ∈ S0 then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              by_cases hgt : 0 < x - (((k + 1 : ℕ) : ℝ) * P + r)
              · rw [ite_eq_left hgt.le, ite_eq_left hgt, sub_self]; split_ifs <;> linarith
              · by_cases heq0 : x - (((k + 1 : ℕ) : ℝ) * P + r) = 0
                · have hmem : k ∈ S0 := Finset.mem_filter.mpr ⟨hk, heq0⟩
                  simp only [heq0, le_refl, ↓reduceIte, lt_self_iff_false, sub_zero, hmem]
                  cases m <;> norm_num
                · have hlt : x - (((k + 1 : ℕ) : ℝ) * P + r) < 0 :=
                    lt_of_le_of_ne (not_lt.mp hgt) heq0
                  rw [ite_eq_right (not_le.mpr hlt), ite_eq_right hgt, sub_self]
                  split_ifs <;> linarith
          _ = (S0.card : ℝ) := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ 1 := by exact_mod_cast hcard
      rw [Finset.sum_sub_distrib] at hzero_count; linarith
    have htail_le :
        ((m : ℝ) + 1) * P *
          ∑ k ∈ Finset.range N,
            (if 0 < x - (((k + 1 : ℕ) : ℝ) * P + r) then
              (x - (((k + 1 : ℕ) : ℝ) * P + r)) ^ m else 0) ≤
          (x - r) ^ (m + 1) := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range N,
              ((m : ℝ) + 1) * P *
                (if 0 < x - (((k + 1 : ℕ) : ℝ) * P + r) then
                  (x - (((k + 1 : ℕ) : ℝ) * P + r)) ^ m else 0)
          ≤ ∑ k ∈ Finset.range N, (t k ^ (m + 1) - t (k + 1) ^ (m + 1)) :=
            Finset.sum_le_sum fun k _ ↦ by simpa using hstep (k + 1) (Nat.succ_pos k)
        _ = t 0 ^ (m + 1) - t N ^ (m + 1) :=
            Finset.sum_range_sub' (fun k ↦ t k ^ (m + 1)) N
        _ ≤ (x - r) ^ (m + 1) := by
            have ht0 : t 0 = x - r := by simp [t, max_eq_left hxr]
            rw [ht0]; linarith [pow_nonneg (le_max_right (x - ((N : ℝ) * P + r)) 0) (m + 1)]
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ ((m : ℝ) + 1) * P)
    have hrew : (x ^ (m + 1))⁻¹ * (∑ k ∈ Finset.range (N + 1),
          if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0) *
          (((m : ℝ) + 1) * P * x ^ (m + 1)) =
        ((m : ℝ) + 1) * P * ∑ k ∈ Finset.range (N + 1),
          if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0 := by
      have hpne : x ^ (m + 1) ≠ 0 := (pow_pos hx0 (m + 1)).ne'
      calc (x ^ (m + 1))⁻¹ * (∑ k ∈ Finset.range (N + 1),
              if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0) *
              (((m : ℝ) + 1) * P * x ^ (m + 1))
          = ((x ^ (m + 1))⁻¹ * x ^ (m + 1)) * (((m : ℝ) + 1) * P *
              ∑ k ∈ Finset.range (N + 1),
                if 0 ≤ x - ((k : ℝ) * P + r) then (x - ((k : ℝ) * P + r)) ^ m else 0) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hpne, one_mul]
    rw [hrew]; linarith

/-- Polynomial-rate renewal transfer across a subcritical block (`perronRoot B < 1`): if the
forcing `w` satisfies `x ^ (-m) * w x - q x → 0` with `q` bounded and `P`-periodic, then
`x ^ (-m) * discreteRenewalSol B T w x - ∑' n, B ^ n *ᵥ q(x - n T) → 0`. -/
theorem tendsto_discreteRenewalSol_subcritical_transfer {J : Type*} [Fintype J]
    [DecidableEq J] {B : Matrix J J ℝ} (hρ : Matrix.perronRoot B < 1)
    {T P : ℝ} (hT : 0 < T) (m : ℕ) {w q : J → ℝ → ℝ}
    (hq_bdd : ∃ M ≥ 0, ∀ b x, |q b x| ≤ M) (hq_per : ∀ b, Function.Periodic (q b) P)
    (hw_poly : ∃ K ≥ 0, ∀ b y, |w b y| ≤ K * (max y 1) ^ m)
    (hw_lim : ∀ b, Tendsto (fun x : ℝ ↦ x ^ (-(m : ℝ)) * w b x - q b x) atTop (𝓝 0)) (a : J) :
    let p : ℝ → ℝ := fun x ↦ ∑' n : ℕ, ((B ^ n) *ᵥ (fun b ↦ q b (x - (n : ℝ) * T))) a
    (∃ M' ≥ 0, ∀ x, |p x| ≤ M') ∧ Function.Periodic p P ∧
      Tendsto (fun x : ℝ ↦ x ^ (-(m : ℝ)) * discreteRenewalSol B T w a x - p x) atTop (𝓝 0) := by
  obtain ⟨C, hC, r, ⟨hr0, hr1⟩, hpow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  obtain ⟨M, hM0, hM⟩ := hq_bdd
  obtain ⟨K, hK0, hK⟩ := hw_poly
  intro p
  have hterm_q (x : ℝ) (n : ℕ) :
      |((B ^ n) *ᵥ (fun b ↦ q b (x - (n : ℝ) * T))) a| ≤ (Fintype.card J : ℝ) * C * M * r ^ n := by
    calc |∑ b : J, (B ^ n) a b * q b (x - (n : ℝ) * T)|
        ≤ ∑ b : J, |(B ^ n) a b * q b (x - (n : ℝ) * T)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : J, C * r ^ n * M := Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hpow n a b) (hM b _) (abs_nonneg _) (by positivity)
      _ = (Fintype.card J : ℝ) * C * M * r ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hterm_w (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
      |x ^ (-(m : ℝ)) * ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a| ≤
        (Fintype.card J : ℝ) * C * K * r ^ n := by
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    calc x ^ (-(m : ℝ)) * |∑ b : J, (B ^ n) a b * w b (x - (n : ℝ) * T)|
        ≤ x ^ (-(m : ℝ)) * ∑ b : J, |(B ^ n) a b * w b (x - (n : ℝ) * T)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ x ^ (-(m : ℝ)) * ∑ _b : J, C * r ^ n * (K * x ^ m) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ ?_) (by positivity)
          rw [abs_mul]
          refine mul_le_mul (hpow n a b) ?_ (abs_nonneg _) (by positivity)
          have hnT : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT.le
          exact (hK b _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zero_le_one.trans (le_max_right _ _))
              (max_le (by linarith) hx) m) hK0)
      _ = (Fintype.card J : ℝ) * C * K * r ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.rpow_neg hx0.le,
            Real.rpow_natCast]
          field_simp [(pow_pos hx0 m).ne']
  have hgeom : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0.le hr1
  have hq_summ (x : ℝ) : Summable (fun n : ℕ ↦ ((B ^ n) *ᵥ (fun b ↦ q b (x - (n : ℝ) * T))) a) :=
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hterm_q x)
      (hgeom.mul_left ((Fintype.card J : ℝ) * C * M))).of_abs
  have hw_summ (x : ℝ) (hx : 1 ≤ x) :
      Summable (fun n : ℕ ↦ ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a) := by
    have h1 : Summable (fun n : ℕ ↦
        x ^ (-(m : ℝ)) * ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a) :=
      (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hterm_w x hx)
        (hgeom.mul_left ((Fintype.card J : ℝ) * C * K))).of_abs
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have h2 := h1.mul_left ((x ^ (-(m : ℝ)))⁻¹)
    have hrew : (fun n : ℕ ↦ (x ^ (-(m : ℝ)))⁻¹ *
        (x ^ (-(m : ℝ)) * ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a)) =
        fun n : ℕ ↦ ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a := by
      ext n; rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hx0 _).ne', one_mul]
    rwa [hrew] at h2
  refine ⟨⟨∑' n : ℕ, (Fintype.card J : ℝ) * C * M * r ^ n,
      tsum_nonneg fun n ↦ by positivity, fun x ↦ ?_⟩, fun x ↦ ?_, ?_⟩
  · have hns : Summable (fun n : ℕ ↦ ‖((B ^ n) *ᵥ (fun b ↦ q b (x - (n : ℝ) * T))) a‖) := by
      simpa only [Real.norm_eq_abs] using (hq_summ x).abs
    calc |p x| ≤ ∑' n : ℕ, |((B ^ n) *ᵥ (fun b ↦ q b (x - (n : ℝ) * T))) a| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
      _ ≤ ∑' n : ℕ, (Fintype.card J : ℝ) * C * M * r ^ n :=
          (hq_summ x).abs.tsum_le_tsum (hterm_q x) (hgeom.mul_left _)
  · dsimp only [p]
    refine tsum_congr fun n ↦ ?_
    congr 1; funext b
    rw [show x + P - (n : ℝ) * T = (x - (n : ℝ) * T) + P by ring, hq_per b]
  · rw [Metric.tendsto_atTop]; intro ε hε
    have htail_lim : Tendsto (fun N : ℕ ↦
        ∑' n : ℕ, (Fintype.card J : ℝ) * C * (K + M) * r ^ (n + N)) atTop (𝓝 0) := by
      simpa using tendsto_sum_nat_add (fun n : ℕ ↦ (Fintype.card J : ℝ) * C * (K + M) * r ^ n)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε))
    have htail_lt : (∑' n : ℕ, (Fintype.card J : ℝ) * C * (K + M) * r ^ (n + N)) < ε / 2 := by
      have hd := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hd
      exact hd
    have hpref_lim : Tendsto (fun x : ℝ ↦
        ∑ n ∈ Finset.range N, (x ^ (-(m : ℝ)) *
          ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a -
          ((B ^ n) *ᵥ (fun b ↦ q b (x - (n : ℝ) * T))) a)) atTop (𝓝 0) := by
      have hterm_lim (n : ℕ) : Tendsto (fun x : ℝ ↦
          x ^ (-(m : ℝ)) * ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a -
            ((B ^ n) *ᵥ (fun b ↦ q b (x - (n : ℝ) * T))) a) atTop (𝓝 0) := by
        have hs := tendsto_finsetSum Finset.univ fun b (_ : b ∈ Finset.univ) ↦
          (tendsto_rpow_neg_shift ⟨M, hM0, hM b⟩ (hw_lim b) ((n : ℝ) * T)).const_mul ((B ^ n) a b)
        simp only [mul_zero, Finset.sum_const_zero] at hs
        refine hs.congr fun x ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      simpa using tendsto_finsetSum (Finset.range N) fun n _ ↦ hterm_lim n
    obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hpref_lim (ε / 2) (half_pos hε)
    refine ⟨max X₀ 1, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
    have hdiff_summ : Summable (fun n : ℕ ↦
        x ^ (-(m : ℝ)) * ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a -
          ((B ^ n) *ᵥ (fun b ↦ q b (x - (n : ℝ) * T))) a) :=
      ((hw_summ x hx1).mul_left _).sub (hq_summ x)
    have hrew : x ^ (-(m : ℝ)) * discreteRenewalSol B T w a x - p x =
        ∑' n : ℕ, (x ^ (-(m : ℝ)) * ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a -
          ((B ^ n) *ᵥ (fun b ↦ q b (x - (n : ℝ) * T))) a) := by
      rw [discreteRenewalSol_def, ← tsum_mul_left,
        ← ((hw_summ x hx1).mul_left _).tsum_sub (hq_summ x)]
    rw [Real.dist_eq, sub_zero, hrew, ← hdiff_summ.sum_add_tsum_nat_add N]
    have h1 : |∑ n ∈ Finset.range N, (x ^ (-(m : ℝ)) *
          ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a -
          ((B ^ n) *ᵥ (fun b ↦ q b (x - (n : ℝ) * T))) a)| < ε / 2 := by
      simpa [Real.dist_eq] using hX₀ x ((le_max_left _ _).trans hx)
    have htail_summ : Summable (fun n : ℕ ↦
        x ^ (-(m : ℝ)) * ((B ^ (n + N)) *ᵥ (fun b ↦ w b (x - ((n + N : ℕ) : ℝ) * T))) a -
          ((B ^ (n + N)) *ᵥ (fun b ↦ q b (x - ((n + N : ℕ) : ℝ) * T))) a) :=
      hdiff_summ.comp_injective (add_left_injective N)
    have h2 : |∑' n : ℕ, (x ^ (-(m : ℝ)) *
          ((B ^ (n + N)) *ᵥ (fun b ↦ w b (x - ((n + N : ℕ) : ℝ) * T))) a -
          ((B ^ (n + N)) *ᵥ (fun b ↦ q b (x - ((n + N : ℕ) : ℝ) * T))) a)| ≤
        ∑' n : ℕ, (Fintype.card J : ℝ) * C * (K + M) * r ^ (n + N) := by
      have hns : Summable (fun n : ℕ ↦ ‖x ^ (-(m : ℝ)) *
          ((B ^ (n + N)) *ᵥ (fun b ↦ w b (x - ((n + N : ℕ) : ℝ) * T))) a -
          ((B ^ (n + N)) *ᵥ (fun b ↦ q b (x - ((n + N : ℕ) : ℝ) * T))) a‖) := by
        simpa only [Real.norm_eq_abs] using htail_summ.abs
      calc |∑' n : ℕ, _|
          ≤ ∑' n : ℕ, |x ^ (-(m : ℝ)) *
              ((B ^ (n + N)) *ᵥ (fun b ↦ w b (x - ((n + N : ℕ) : ℝ) * T))) a -
              ((B ^ (n + N)) *ᵥ (fun b ↦ q b (x - ((n + N : ℕ) : ℝ) * T))) a| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
        _ ≤ ∑' n : ℕ, (Fintype.card J : ℝ) * C * (K + M) * r ^ (n + N) := by
            refine htail_summ.abs.tsum_le_tsum (fun n ↦ ?_)
              ((hgeom.comp_injective (add_left_injective N)).mul_left _)
            calc |x ^ (-(m : ℝ)) *
                    ((B ^ (n + N)) *ᵥ (fun b ↦ w b (x - ((n + N : ℕ) : ℝ) * T))) a -
                    ((B ^ (n + N)) *ᵥ (fun b ↦ q b (x - ((n + N : ℕ) : ℝ) * T))) a|
                ≤ |x ^ (-(m : ℝ)) *
                    ((B ^ (n + N)) *ᵥ (fun b ↦ w b (x - ((n + N : ℕ) : ℝ) * T))) a| +
                  |((B ^ (n + N)) *ᵥ (fun b ↦ q b (x - ((n + N : ℕ) : ℝ) * T))) a| := abs_sub _ _
              _ ≤ (Fintype.card J : ℝ) * C * K * r ^ (n + N) +
                    (Fintype.card J : ℝ) * C * M * r ^ (n + N) :=
                  add_le_add (hterm_w x hx1 (n + N)) (hterm_q x (n + N))
              _ = (Fintype.card J : ℝ) * C * (K + M) * r ^ (n + N) := by ring
    exact (abs_add_le _ _).trans_lt (by linarith)

/-- Polynomial-rate renewal transfer across an irreducible basic class (`perronRoot B = 1`):
if the effective forcing `w` vanishes on `(-∞, 0)` and satisfies `x ^ (-m) * w x - q x → 0` with
`q` bounded and `(L * T)`-periodic (`matrixPeriod B ∣ L`), then `x ^ (-(m + 1)) * f x - p x → 0`
for an explicit bounded `(L * T)`-periodic function `p`. -/
theorem tendsto_discreteRenewalSol_basic_succ_transfer {J : Type*} [Fintype J]
    [DecidableEq J] [Nonempty J] {B : Matrix J J ℝ} (hB : B.IsIrreducible)
    (hρ : Matrix.perronRoot B = 1) {T : ℝ} (hT : 0 < T) {L : ℕ} (hL_pos : 0 < L)
    (hdvd : Matrix.matrixPeriod B ∣ L) (m : ℕ) {w q : J → ℝ → ℝ}
    (hvan : ∀ b (y : ℝ), y < 0 → w b y = 0)
    (hq_bdd : ∃ M ≥ 0, ∀ b x, |q b x| ≤ M)
    (hq_per : ∀ b, Function.Periodic (q b) ((L : ℝ) * T))
    (hw_poly : ∃ K ≥ 0, ∀ b y, |w b y| ≤ K * (max y 1) ^ m)
    (hw_lim : ∀ b, Tendsto (fun x : ℝ ↦ x ^ (-(m : ℝ)) * w b x - q b x) atTop (𝓝 0)) (a : J) :
    ∃ p : ℝ → ℝ, (∃ M' ≥ 0, ∀ x, |p x| ≤ M') ∧ Function.Periodic p ((L : ℝ) * T) ∧
      Tendsto (fun x : ℝ ↦
        x ^ (-((m + 1 : ℕ) : ℝ)) * discreteRenewalSol B T w a x - p x) atTop (𝓝 0) := by
  classical
  obtain ⟨r₀, u, v, hr₀, hu, hv, hBu, hvB, hvu⟩ := Matrix.exists_left_right_perron_eigenvectors hB
  have hr1 : r₀ = 1 := by
    linarith [Matrix.perronRoot_eq_of_isIrreducible_mulVec hB hr₀.le hu hBu]
  subst hr1; rw [one_smul] at hBu hvB
  obtain ⟨Mpow, hMpow0, hMpow⟩ := exists_bound_pow_of_isIrreducible_mulVec hB.nonneg hu hBu
  obtain ⟨M, hM0, hM⟩ := hq_bdd
  obtain ⟨K, hK0, hK⟩ := hw_poly
  set d := Matrix.matrixPeriod B
  have hd_pos : 0 < d := Matrix.one_le_matrixPeriod_of_isIrreducible hB
  obtain ⟨s, hs⟩ := hdvd
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simp at hs; omega
    · exact hpos
  let limMat (r : ℕ) (b : J) : ℝ :=
    if ((r : ℤ) ≡ (Matrix.firstPassageTime B a b : ℤ) [ZMOD (d : ℤ)]) then
      (d : ℝ) * u a * v b
    else 0
  have hpow_lim (r : ℕ) (b : J) :
      Tendsto (fun k : ℕ ↦ (B ^ (k * L + r)) a b) atTop (𝓝 (limMat r b)) := by
    have hrew (k : ℕ) : k * L + r = (k * s) * d + r := by rw [hs]; ring
    simp_rw [hrew]
    dsimp only [limMat]
    by_cases hmod : ((r : ℤ) ≡ (Matrix.firstPassageTime B a b : ℤ) [ZMOD (d : ℤ)])
    · rw [ite_eq_left hmod]
      have h1 : Tendsto (fun q : ℕ ↦ (B ^ (q * d + r)) a b) atTop (𝓝 ((d : ℝ) * u a * v b)) := by
        simpa only [inv_one, one_pow, one_mul] using
          Matrix.tendsto_pow_cyclic_of_isIrreducible hB zero_lt_one hu hv (by simpa using hBu)
            (by simpa using hvB) hvu a b r
            ((Matrix.exists_pow_cyclic_pos_iff_modEq hB a b r).mpr hmod)
      exact h1.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by nlinarith⟩)
    · rw [ite_eq_right hmod]
      have h0 : ∀ k : ℕ, (B ^ ((k * s) * d + r)) a b = 0 := fun k ↦
        Matrix.pow_cyclic_eq_zero_of_not_modEq hB a b r hmod (k * s)
      simp [h0]
  have hlim_le (r : ℕ) (b : J) : |limMat r b| ≤ Mpow :=
    le_of_tendsto (hpow_lim r b).abs
      (Eventually.of_forall fun k ↦ by
        rw [abs_of_nonneg (Matrix.pow_apply_nonneg hB.nonneg _ a b)]; exact hMpow _ a b)
  set P : ℝ := (L : ℝ) * T
  have hP : 0 < P := mul_pos (Nat.cast_pos.mpr hL_pos) hT
  let p : ℝ → ℝ := fun x ↦
    ∑ r ∈ Finset.range L, ∑ b : J,
      ((m + 1 : ℝ) * P)⁻¹ * (limMat r b * q b (x - (r : ℝ) * T))
  refine ⟨p, ⟨∑ r ∈ Finset.range L, ∑ b : J, ((m + 1 : ℝ) * P)⁻¹ * (Mpow * M),
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, fun x ↦ ?_⟩,
    fun x ↦ ?_, ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun r _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun b _ ↦ ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ((m + 1 : ℝ) * P)⁻¹)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hlim_le r b) (hM b _) (abs_nonneg _) hMpow0)
      (by positivity)
  · dsimp only [p]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show x + P - (r : ℝ) * T = (x - (r : ℝ) * T) + P by ring, hq_per b]
  · -- Prove convergence for each fixed `(r, b)`
    have hcoord (r : ℕ) (hr : r ∈ Finset.range L) (b : J) :
        Tendsto (fun x : ℝ ↦
          x ^ (-((m + 1 : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range (Nat.floor (x / P) + 1),
              (B ^ (k * L + r)) a b * w b (x - ((k * L + r : ℕ) : ℝ) * T)) -
            ((m + 1 : ℝ) * P)⁻¹ * (limMat r b * q b (x - (r : ℝ) * T)))
          atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      set C1 : ℝ := (2 * K + 1) * (P⁻¹ + 1)
      have hC1 : 0 < C1 := by positivity
      set C2 : ℝ := (Mpow + 1) * (P⁻¹ + 1)
      have hC2 : 0 < C2 := by positivity
      set δ₁ : ℝ := ε / (6 * C1)
      set δ₂ : ℝ := ε / (6 * C2)
      obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp (hpow_lim r b) δ₁ (by positivity)
      obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp (hw_lim b) δ₂ (by positivity)
      set X₁ : ℝ := max X₀ 1
      have hsum_lim := tendsto_rpow_neg_mul_sum_pow m hP ((r : ℝ) * T)
      obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hsum_lim
        (ε / (3 * (Mpow * M + 1))) (by positivity)
      set Kvan : ℝ := (k₀ : ℝ) * (2 * Mpow) * K +
        Mpow * ((Nat.ceil (X₁ / P) + 1 : ℕ) : ℝ) * (K * X₁ ^ m + M * X₁ ^ m)
      have hvan1 : Tendsto (fun x : ℝ ↦ Kvan * x⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul Kvan
      obtain ⟨X₃, hX₃⟩ := Metric.tendsto_atTop.mp hvan1 (ε / 6) (by positivity)
      refine ⟨max (max X₂ X₃) (max P 1), fun x hx ↦ ?_⟩
      have hx1 : 1 ≤ x := ((le_max_right P 1).trans (le_max_right _ _)).trans hx
      have hxP : P ≤ x := ((le_max_left P 1).trans (le_max_right _ _)).trans hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      set N : ℕ := Nat.floor (x / P)
      have hN_le : ((N : ℝ) + 1) ≤ (P⁻¹ + 1) * x := by
        have hfl : (N : ℝ) ≤ x / P := Nat.floor_le (div_nonneg hx0.le hP.le)
        rw [div_eq_mul_inv] at hfl; nlinarith
      have hq_shift (k : ℕ) : q b (x - ((k * L + r : ℕ) : ℝ) * T) = q b (x - (r : ℝ) * T) := by
        have heq : x - ((k * L + r : ℕ) : ℝ) * T =
            (x - (r : ℝ) * T) + (((-(k : ℤ)) : ℤ) : ℝ) * P := by push_cast [P]; ring
        rw [heq]
        simpa only [zsmul_eq_mul] using (hq_per b).int_mul (-(k : ℤ)) (x - (r : ℝ) * T)
      -- Split difference into E1 (matrix convergence) + E2 (forcing convergence) + E3 (sum limit)
      set S_pow : ℝ := ∑ k ∈ Finset.range (N + 1),
        if 0 ≤ x - ((k : ℝ) * P + (r : ℝ) * T) then (x - ((k : ℝ) * P + (r : ℝ) * T)) ^ m else 0
      have harg (k : ℕ) : x - ((k * L + r : ℕ) : ℝ) * T = x - ((k : ℝ) * P + (r : ℝ) * T) := by
        push_cast [P]; ring
      -- E1: `|x^{-(m+1)} ∑_{k ≤ N} ((B^{kL+r})_ab - limMat r b) w_b(y_k)|`
      have hE1 :
          |x ^ (-((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N + 1),
            ((B ^ (k * L + r)) a b - limMat r b) * w b (x - ((k * L + r : ℕ) : ℝ) * T)| ≤
          (k₀ : ℝ) * (2 * Mpow) * K * x⁻¹ + δ₁ * K * (P⁻¹ + 1) := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _), Real.rpow_neg hx0.le,
          Real.rpow_natCast]
        have hterm (k : ℕ) :
            |((B ^ (k * L + r)) a b - limMat r b) * w b (x - ((k * L + r : ℕ) : ℝ) * T)| ≤
              (if k < k₀ then 2 * Mpow else δ₁) * (K * x ^ m) := by
          rw [abs_mul]
          have hshift_nn : 0 ≤ ((k * L + r : ℕ) : ℝ) * T :=
            mul_nonneg (Nat.cast_nonneg _) hT.le
          have hw_le : |w b (x - ((k * L + r : ℕ) : ℝ) * T)| ≤ K * x ^ m :=
            (hK b _).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (zero_le_one.trans (le_max_right _ _))
                (max_le (by linarith) hx1) m) hK0)
          refine mul_le_mul ?_ hw_le (abs_nonneg _) (by split_ifs <;> positivity)
          split_ifs with hlt
          · have h1 := hMpow (k * L + r) a b
            have h2 := hlim_le r b
            have h3 := Matrix.pow_apply_nonneg hB.nonneg (k * L + r) a b
            exact (abs_sub _ _).trans (by rw [abs_of_nonneg h3]; linarith)
          · push Not at hlt
            simpa only [Real.dist_eq] using (hk₀ k hlt).le
        have hsum_split :
            ∑ k ∈ Finset.range (N + 1), (if k < k₀ then 2 * Mpow else δ₁) ≤
              (k₀ : ℝ) * (2 * Mpow) + ((N : ℝ) + 1) * δ₁ := by
          calc ∑ k ∈ Finset.range (N + 1), (if k < k₀ then 2 * Mpow else δ₁)
              ≤ ∑ k ∈ Finset.range (N + 1), ((if k < k₀ then 2 * Mpow else 0) + δ₁) :=
                Finset.sum_le_sum fun k _ ↦ by
                  split_ifs <;> linarith [hMpow0, (by positivity : 0 < δ₁)]
            _ = (∑ k ∈ Finset.range (N + 1), if k < k₀ then 2 * Mpow else 0) +
                  ((N : ℝ) + 1) * δ₁ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                push_cast; rfl
            _ ≤ (k₀ : ℝ) * (2 * Mpow) + ((N : ℝ) + 1) * δ₁ := by
                refine add_le_add ?_ le_rfl
                have hsub : ((Finset.range (N + 1)).filter (· < k₀)).card ≤ k₀ := by
                  calc ((Finset.range (N + 1)).filter (· < k₀)).card
                      ≤ (Finset.range k₀).card := Finset.card_le_card fun k hk ↦
                        Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
                    _ = k₀ := Finset.card_range k₀
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) (by positivity)
        calc (x ^ (m + 1))⁻¹ * |∑ k ∈ Finset.range (N + 1), _|
            ≤ (x ^ (m + 1))⁻¹ * ∑ k ∈ Finset.range (N + 1),
                (if k < k₀ then 2 * Mpow else δ₁) * (K * x ^ m) :=
              mul_le_mul_of_nonneg_left
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k))
                (by positivity)
          _ = (x ^ (m + 1))⁻¹ * ((∑ k ∈ Finset.range (N + 1), if k < k₀ then 2 * Mpow else δ₁) *
                (K * x ^ m)) := by rw [Finset.sum_mul]
          _ ≤ (x ^ (m + 1))⁻¹ * (((k₀ : ℝ) * (2 * Mpow) + ((N : ℝ) + 1) * δ₁) * (K * x ^ m)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsum_split (by positivity)) (by positivity)
          _ ≤ (x ^ (m + 1))⁻¹ * (((k₀ : ℝ) * (2 * Mpow) + (P⁻¹ + 1) * x * δ₁) * (K * x ^ m)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (add_le_add le_rfl (mul_le_mul_of_nonneg_right hN_le (by positivity)))
                (by positivity)) (by positivity)
          _ = (k₀ : ℝ) * (2 * Mpow) * K * x⁻¹ + δ₁ * K * (P⁻¹ + 1) := by
              rw [pow_succ]; field_simp [(pow_pos hx0 m).ne', hx0.ne']
      -- E2: `|x^{-(m+1)} * limMat r b * ∑_{k ≤ N} (w_b(y_k) - 1_{y_k ≥ 0} y_k^m q_b(x - r T))|`
      have hE2 :
          |x ^ (-((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N + 1),
            limMat r b * (w b (x - ((k * L + r : ℕ) : ℝ) * T) -
              (if 0 ≤ x - ((k : ℝ) * P + (r : ℝ) * T) then
                (x - ((k : ℝ) * P + (r : ℝ) * T)) ^ m else 0) * q b (x - (r : ℝ) * T))| ≤
          Mpow * ((Nat.ceil (X₁ / P) + 1 : ℕ) : ℝ) * (K * X₁ ^ m + M * X₁ ^ m) * x⁻¹ +
            Mpow * δ₂ * (P⁻¹ + 1) := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _), Real.rpow_neg hx0.le,
          Real.rpow_natCast]
        let S_mid : Finset ℕ := (Finset.range (N + 1)).filter fun k : ℕ ↦
          0 ≤ x - ((k : ℝ) * P + (r : ℝ) * T) ∧ x - ((k : ℝ) * P + (r : ℝ) * T) < X₁
        have hSmid_card : S_mid.card ≤ Nat.ceil (X₁ / P) + 1 := by
          set a₀ : ℤ := ⌊(x - (r : ℝ) * T - X₁) / P⌋ + 1
          have hsub : S_mid.image (fun k : ℕ ↦ (k : ℤ)) ⊆
              Finset.Icc a₀ (a₀ + (Nat.ceil (X₁ / P) : ℤ)) := fun z hz ↦ by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
            have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hk).2
            rw [Finset.mem_Icc]
            have h1 : (x - (r : ℝ) * T - X₁) / P < (k : ℝ) := (div_lt_iff₀ hP).mpr (by linarith)
            have h2 : (k : ℝ) ≤ (x - (r : ℝ) * T) / P := (le_div_iff₀ hP).mpr (by linarith)
            have h1z : ⌊(x - (r : ℝ) * T - X₁) / P⌋ < (k : ℤ) := by
              exact_mod_cast (Int.floor_le _).trans_lt h1
            have h2z : (k : ℤ) < a₀ + (Nat.ceil (X₁ / P) : ℤ) + 1 := by
              have hfl1 := Int.lt_floor_add_one ((x - (r : ℝ) * T - X₁) / P)
              have hcl := Nat.le_ceil (X₁ / P)
              have hdiff : (x - (r : ℝ) * T) / P = (x - (r : ℝ) * T - X₁) / P + X₁ / P := by
                field_simp [hP.ne']; ring
              exact_mod_cast (show (k : ℝ) < ((a₀ + (Nat.ceil (X₁ / P) : ℤ) + 1 : ℤ) : ℝ) by
                dsimp only [a₀]; push_cast; linarith)
            omega
          calc S_mid.card = (S_mid.image (fun k : ℕ ↦ (k : ℤ))).card :=
                (Finset.card_image_of_injective _ Nat.cast_injective).symm
            _ ≤ (Finset.Icc a₀ (a₀ + (Nat.ceil (X₁ / P) : ℤ))).card := Finset.card_le_card hsub
            _ = Nat.ceil (X₁ / P) + 1 := by rw [Int.card_Icc]; omega
        have hterm (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
            |limMat r b * (w b (x - ((k * L + r : ℕ) : ℝ) * T) -
              (if 0 ≤ x - ((k : ℝ) * P + (r : ℝ) * T) then
                (x - ((k : ℝ) * P + (r : ℝ) * T)) ^ m else 0) * q b (x - (r : ℝ) * T))| ≤
            Mpow * ((if k ∈ S_mid then (K * X₁ ^ m + M * X₁ ^ m) else 0) + δ₂ * x ^ m) := by
          rw [abs_mul, harg k]
          refine mul_le_mul (hlim_le r b) ?_ (abs_nonneg _) hMpow0
          set y : ℝ := x - ((k : ℝ) * P + (r : ℝ) * T)
          by_cases hy0 : y < 0
          · rw [hvan b y hy0, ite_eq_right (not_le.mpr hy0), zero_mul, sub_zero, abs_zero]
            split_ifs <;> positivity
          · push Not at hy0
            rw [ite_eq_left hy0]
            by_cases hyX : y < X₁
            · have hmem : k ∈ S_mid := Finset.mem_filter.mpr ⟨hk, hy0, hyX⟩
              rw [ite_eq_left hmem]
              have hX1 : 1 ≤ X₁ := le_max_right _ _
              have hw1 : |w b y| ≤ K * X₁ ^ m :=
                (hK b y).trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (zero_le_one.trans (le_max_right _ _))
                    (max_le hyX.le hX1) m) hK0)
              have hq1 : |y ^ m * q b (x - (r : ℝ) * T)| ≤ M * X₁ ^ m := by
                rw [abs_mul, abs_of_nonneg (pow_nonneg hy0 m), mul_comm]
                exact mul_le_mul (hM b _) (pow_le_pow_left₀ hy0 hyX.le m)
                  (pow_nonneg hy0 m) hM0
              exact (abs_sub _ _).trans (by linarith [(by positivity : 0 ≤ δ₂ * x ^ m)])
            · push Not at hyX
              have hy_pos : 0 < y :=
                lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hyX
              have hd := hX₀ y ((le_max_left X₀ 1).trans hyX)
              rw [Real.dist_eq, sub_zero, Real.rpow_neg hy_pos.le, Real.rpow_natCast] at hd
              have hq_eq : q b (x - (r : ℝ) * T) = q b y := by
                dsimp only [y]; rw [← harg k]; exact (hq_shift k).symm
              rw [hq_eq]
              have hfact : w b y - y ^ m * q b y = y ^ m * ((y ^ m)⁻¹ * w b y - q b y) := by
                field_simp [(pow_pos hy_pos m).ne']
              rw [hfact, abs_mul, abs_of_pos (pow_pos hy_pos m)]
              have hy_le_x : y ≤ x := by
                dsimp only [y]; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r]
              have hle : y ^ m * |(y ^ m)⁻¹ * w b y - q b y| ≤ δ₂ * x ^ m :=
                (mul_le_mul_of_nonneg_left hd.le (pow_nonneg hy0 m)).trans <| by
                  rw [mul_comm]; exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ hy0 hy_le_x m) (by positivity)
              have hnn : 0 ≤ if k ∈ S_mid then K * X₁ ^ m + M * X₁ ^ m else 0 := by
                split_ifs <;> positivity
              linarith
        calc (x ^ (m + 1))⁻¹ * |∑ k ∈ Finset.range (N + 1), _|
            ≤ (x ^ (m + 1))⁻¹ * ∑ k ∈ Finset.range (N + 1),
                Mpow * ((if k ∈ S_mid then K * X₁ ^ m + M * X₁ ^ m else 0) + δ₂ * x ^ m) :=
              mul_le_mul_of_nonneg_left
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (by positivity)
          _ = (x ^ (m + 1))⁻¹ * (Mpow *
                ((S_mid.card : ℝ) * (K * X₁ ^ m + M * X₁ ^ m) + ((N : ℝ) + 1) * (δ₂ * x ^ m))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]; push_cast; rfl
          _ ≤ (x ^ (m + 1))⁻¹ * (Mpow *
                (((Nat.ceil (X₁ / P) + 1 : ℕ) : ℝ) * (K * X₁ ^ m + M * X₁ ^ m) +
                  ((P⁻¹ + 1) * x) * (δ₂ * x ^ m))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_right
                    (by exact_mod_cast hSmid_card) (by positivity))
                  (mul_le_mul_of_nonneg_right hN_le (by positivity))) hMpow0) (by positivity)
          _ = Mpow * ((Nat.ceil (X₁ / P) + 1 : ℕ) : ℝ) * (K * X₁ ^ m + M * X₁ ^ m) *
                (x ^ m)⁻¹ * x⁻¹ + Mpow * δ₂ * (P⁻¹ + 1) := by
              rw [pow_succ]; field_simp [(pow_pos hx0 m).ne', hx0.ne']
          _ ≤ Mpow * ((Nat.ceil (X₁ / P) + 1 : ℕ) : ℝ) * (K * X₁ ^ m + M * X₁ ^ m) * x⁻¹ +
                Mpow * δ₂ * (P⁻¹ + 1) := by
              refine add_le_add ?_ le_rfl
              have hinv_le : (x ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx1)
              have hmul_le := mul_le_mul_of_nonneg_left hinv_le
                (by positivity : 0 ≤ Mpow * ((Nat.ceil (X₁ / P) + 1 : ℕ) : ℝ) *
                  (K * X₁ ^ m + M * X₁ ^ m))
              rw [mul_one] at hmul_le
              exact mul_le_mul_of_nonneg_right hmul_le (by positivity)
      -- E3: `|(x^{-(m+1)} * S_pow - ((m+1)P)⁻¹) * (limMat r b * q b (x - r T))|`
      have hE3 :
          |(x ^ (-((m + 1 : ℕ) : ℝ)) * S_pow - ((m + 1 : ℝ) * P)⁻¹) *
            (limMat r b * q b (x - (r : ℝ) * T))| < ε / 3 := by
        have hd := hX₂ x ((le_max_left X₂ X₃).trans ((le_max_left _ _).trans hx))
        rw [Real.dist_eq] at hd
        rw [abs_mul, abs_mul]
        have hcoef : |limMat r b| * |q b (x - (r : ℝ) * T)| ≤ Mpow * M :=
          mul_le_mul (hlim_le r b) (hM b _) (abs_nonneg _) hMpow0
        calc |x ^ (-((m + 1 : ℕ) : ℝ)) * S_pow - ((m + 1 : ℝ) * P)⁻¹| *
              (|limMat r b| * |q b (x - (r : ℝ) * T)|)
            ≤ (ε / (3 * (Mpow * M + 1))) * (Mpow * M) :=
              mul_le_mul hd.le hcoef (by positivity) (by positivity)
          _ < (ε / (3 * (Mpow * M + 1))) * (Mpow * M + 1) :=
              mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
          _ = ε / 3 := by field_simp [(by positivity : (0 : ℝ) < Mpow * M + 1).ne']
      -- Combine E1, E2, E3
      have hvan_x : Kvan * x⁻¹ < ε / 6 := by
        have hd := hX₃ x ((le_max_right X₂ X₃).trans ((le_max_left _ _).trans hx))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
        exact hd
      have hδ₁_lt : δ₁ * K * (P⁻¹ + 1) < ε / 6 := by
        have hlt : K * (P⁻¹ + 1) < C1 := by dsimp only [C1]; nlinarith
        calc δ₁ * K * (P⁻¹ + 1) = δ₁ * (K * (P⁻¹ + 1)) := by ring
          _ < δ₁ * C1 := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = ε / 6 := by dsimp only [δ₁]; field_simp [hC1.ne']
      have hδ₂_lt : Mpow * δ₂ * (P⁻¹ + 1) < ε / 6 := by
        have hlt : Mpow * (P⁻¹ + 1) < C2 := by dsimp only [C2]; nlinarith
        calc Mpow * δ₂ * (P⁻¹ + 1) = δ₂ * (Mpow * (P⁻¹ + 1)) := by ring
          _ < δ₂ * C2 := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = ε / 6 := by dsimp only [δ₂]; field_simp [hC2.ne']
      have hdecomp :
          x ^ (-((m + 1 : ℕ) : ℝ)) *
              (∑ k ∈ Finset.range (N + 1),
                (B ^ (k * L + r)) a b * w b (x - ((k * L + r : ℕ) : ℝ) * T)) -
            ((m + 1 : ℝ) * P)⁻¹ * (limMat r b * q b (x - (r : ℝ) * T)) =
          (x ^ (-((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N + 1),
            ((B ^ (k * L + r)) a b - limMat r b) * w b (x - ((k * L + r : ℕ) : ℝ) * T)) +
          (x ^ (-((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N + 1),
            limMat r b * (w b (x - ((k * L + r : ℕ) : ℝ) * T) -
              (if 0 ≤ x - ((k : ℝ) * P + (r : ℝ) * T) then
                (x - ((k : ℝ) * P + (r : ℝ) * T)) ^ m else 0) * q b (x - (r : ℝ) * T))) +
          (x ^ (-((m + 1 : ℕ) : ℝ)) * S_pow - ((m + 1 : ℝ) * P)⁻¹) *
            (limMat r b * q b (x - (r : ℝ) * T)) := by
        simp only [S_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hsum_eq :
            ∑ k ∈ Finset.range (N + 1),
              (x ^ (-((m + 1 : ℕ) : ℝ)) *
                  (((B ^ (k * L + r)) a b - limMat r b) * w b (x - ((k * L + r : ℕ) : ℝ) * T)) +
                x ^ (-((m + 1 : ℕ) : ℝ)) *
                  (limMat r b * (w b (x - ((k * L + r : ℕ) : ℝ) * T) -
                    (if 0 ≤ x - ((k : ℝ) * P + (r : ℝ) * T) then
                      (x - ((k : ℝ) * P + (r : ℝ) * T)) ^ m else 0) * q b (x - (r : ℝ) * T)))) =
            (∑ k ∈ Finset.range (N + 1), x ^ (-((m + 1 : ℕ) : ℝ)) *
                ((B ^ (k * L + r)) a b * w b (x - ((k * L + r : ℕ) : ℝ) * T))) -
              (∑ k ∈ Finset.range (N + 1), x ^ (-((m + 1 : ℕ) : ℝ)) *
                ((if 0 ≤ x - ((k : ℝ) * P + (r : ℝ) * T) then
                  (x - ((k : ℝ) * P + (r : ℝ) * T)) ^ m else 0) *
                  (limMat r b * q b (x - (r : ℝ) * T)))) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum_eq, sub_mul, Finset.sum_mul]
        have hsum2 :
            ∑ k ∈ Finset.range (N + 1), x ^ (-((m + 1 : ℕ) : ℝ)) *
              ((if 0 ≤ x - ((k : ℝ) * P + (r : ℝ) * T) then
                (x - ((k : ℝ) * P + (r : ℝ) * T)) ^ m else 0) *
                (limMat r b * q b (x - (r : ℝ) * T))) =
            ∑ k ∈ Finset.range (N + 1), x ^ (-((m + 1 : ℕ) : ℝ)) *
              (if 0 ≤ x - ((k : ℝ) * P + (r : ℝ) * T) then
                (x - ((k : ℝ) * P + (r : ℝ) * T)) ^ m else 0) *
                (limMat r b * q b (x - (r : ℝ) * T)) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum2]; ring
      rw [Real.dist_eq, sub_zero, hdecomp]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt ?_
      dsimp only [Kvan] at hvan_x
      linarith
    -- Sum over `r < L` and `b : J`
    have htotal := tendsto_finsetSum (Finset.range L) fun r hr ↦
      tendsto_finsetSum Finset.univ fun b (_ : b ∈ Finset.univ) ↦ hcoord r hr b
    simp only [Finset.sum_const_zero] at htotal
    refine htotal.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    set N : ℕ := Nat.floor (x / P)
    have hltN : x < (((N + 1) * L : ℕ) : ℝ) * T := by
      have h1 := (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one (x / P))
      push_cast [P] at h1 ⊢; linarith
    have hsol : discreteRenewalSol B T w a x =
        ∑ r ∈ Finset.range L, ∑ b : J, ∑ k ∈ Finset.range (N + 1),
          (B ^ (k * L + r)) a b * w b (x - ((k * L + r : ℕ) : ℝ) * T) := by
      rw [discreteRenewalSol_eq_finset_sum B hT hvan a (N := (N + 1) * L)
        (by push_cast at hltN ⊢; linarith)]
      have hdrop : ∑ n ∈ Finset.range ((N + 1) * L + 1),
            ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a =
          ∑ n ∈ Finset.range ((N + 1) * L),
            ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a := by
        rw [Finset.sum_range_succ, add_eq_left]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [hvan b _ (by linarith), mul_zero]
      rw [hdrop]
      have hdiv : ∑ n ∈ Finset.range ((N + 1) * L),
            ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a =
          ∑ r ∈ Finset.range L, ∑ k ∈ Finset.range (N + 1),
            ((B ^ (k * L + r)) *ᵥ (fun b ↦ w b (x - ((k * L + r : ℕ) : ℝ) * T))) a := by
        rw [Finset.sum_comm]
        have hbij : ∑ k ∈ Finset.range (N + 1), ∑ r ∈ Finset.range L,
              ((B ^ (k * L + r)) *ᵥ (fun b ↦ w b (x - ((k * L + r : ℕ) : ℝ) * T))) a =
            ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range L,
              ((B ^ (p.1 * L + p.2)) *ᵥ (fun b ↦ w b (x - ((p.1 * L + p.2 : ℕ) : ℝ) * T))) a :=
          (Finset.sum_product (Finset.range (N + 1)) (Finset.range L) (fun p : ℕ × ℕ ↦
            ((B ^ (p.1 * L + p.2)) *ᵥ (fun b ↦ w b (x - ((p.1 * L + p.2 : ℕ) : ℝ) * T))) a)).symm
        rw [hbij]
        refine (Finset.sum_bij (fun p _ ↦ p.1 * L + p.2)
          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)).symm
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          rw [Finset.mem_range]
          have : p.1 * L + p.2 < p.1 * L + L := Nat.add_lt_add_left hp.2 _
          have : (p.1 + 1) * L ≤ (N + 1) * L := Nat.mul_le_mul_right L hp.1
          linarith
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
          have h1 : p₁.1 = p₂.1 := by
            have := congrArg (· / L) h
            rw [Nat.mul_comm p₁.1 L, Nat.mul_comm p₂.1 L, Nat.mul_add_div hL_pos,
              Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hp₁.2, Nat.div_eq_of_lt hp₂.2] at this
            omega
          have h2 : p₁.2 = p₂.2 := by rw [h1] at h; omega
          exact Prod.ext h1 h2
        · rw [Finset.mem_range] at hn
          refine ⟨(n / L, n % L), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
            Finset.mem_range.mpr (Nat.mod_lt n hL_pos)⟩, ?_⟩
          · exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          · rw [mul_comm]; exact Nat.div_add_mod n L
      rw [hdiv]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_comm
    rw [hsol]
    dsimp only [p]
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]

end PolynomialRenewalTransfer

end ProbabilityTheory
