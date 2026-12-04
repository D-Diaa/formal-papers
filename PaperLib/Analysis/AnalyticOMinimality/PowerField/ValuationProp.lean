module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.ValuationAnalytic

/-!
# Miller–Bianconi Valuation Property for `ℝ_an`-Bounded Restricted Power Models

This module proves `Real.exists_rat_valuation_of_not_mem_valGroup`: in any model
`N ⊨ realExpansionTheory (restrictedPowerFamily K)`, if `B ≼ N` is an elementary substructure,
`b > 0` has Archimedean valuation outside `v(B)`, and `g : N → N` is `B`-definable with
`g b > 0`, then there exist `a ∈ B` (`a > 0`), `m : ℤ`, and `k : ℕ` (`0 < k`) such that
`isPosUnitVal ((g b) ^ k / (a * b ^ m))`.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Set Filter
open scoped Topology

/-! ### 7. The Valuation Property for `restrictedPowerFamily K` -/

section ValuationTheorem

variable {K : Subfield ℝ} {N : Type*}
  [Field N] [LinearOrder N] [IsStrictOrderedRing N]
  [(realExpansion (restrictedPowerFamily K)).Structure N]
  [CompatibleRealExpansion (restrictedPowerFamily K) N]
  [hN : N ⊨ realExpansionTheory (restrictedPowerFamily K)]

omit [IsStrictOrderedRing N] [CompatibleRealExpansion (restrictedPowerFamily K) N] hN in
/-- If `b > 0` has valuation outside `B`, then `b ∉ B`. -/
private lemma not_mem_of_not_isPosUnitVal_div
    (B : (realExpansion (restrictedPowerFamily K)).ElementarySubstructure N)
    {b : N} (hb : 0 < b)
    (hval : ∀ a ∈ (B : Set N), 0 < a → ¬ isPosUnitVal (b / a)) :
    b ∉ (B : Set N) := fun hbB ↦
  hval b hbB hb (by simpa only [div_self hb.ne'] using isPosUnitVal_one)

/-- Step 1 core: `g(2b) / g(b)` cannot exceed every natural number when `v(b) ∉ v(B)`. -/
private lemma not_all_nat_lt_div_double
    (B : (realExpansion (restrictedPowerFamily K)).ElementarySubstructure N)
    {b : N} (hb : 0 < b)
    (hval : ∀ a ∈ (B : Set N), 0 < a → ¬ isPosUnitVal (b / a))
    {g : N → N}
    (hg : (B : Set N).DefinableFun (realExpansion (restrictedPowerFamily K))
      (fun v : Fin 1 → N ↦ g (v 0)))
    (hgb : 0 < g b)
    (hbig : ∀ n : ℕ, (n : N) < g (2 * b) / g b) : False := by
  let F := restrictedPowerFamily K
  have hbB : b ∉ (B : Set N) := not_mem_of_not_isPosUnitVal_div B hb hval
  have _ : (realExpansion F).IsOMinimal N := isOMinimal_of_models_restrictedPowerFamily K N
  have _ : DenselyOrdered N := denselyOrdered_of_orderedField
  have _ : (realExpansion F).OrderedStructure N := orderedStructure_of_compatibleRealExpansion
  let _ : TopologicalSpace N := Preorder.topology N
  have _ : OrderTopology N := ⟨rfl⟩
  obtain ⟨Ig, hIg_open, hbIg, hIg_fr, hIg_def, _, hIg_mono⟩ :=
    exists_open_interval_constOrStrictMono_of_definableFun B hbB hg
  have h2b_Ig : 2 * b ∈ Ig := by
    have := mem_Icc_realEmbed_of_definable₁ B hb hval hIg_def hbIg one_pos le_rfl
      (by norm_num : (1 : ℝ) ≤ 2) (2 * b)
      (by rw [map_one, one_mul]; linarith) (by rw [map_ofNat])
    exact this
  have hgb_lt_g2b : g b < g (2 * b) := by
    have h1 : (1 : N) < g (2 * b) / g b := by simpa only [Nat.cast_one] using hbig 1
    exact (one_lt_div hgb).mp h1
  have hStrictInc : StrictMonoOn g Ig := by
    rcases hIg_mono with ⟨c₀, hc₀⟩ | hinc | hdec
    · exfalso
      have heq : g b = g (2 * b) := (hc₀ b hbIg).trans (hc₀ (2 * b) h2b_Ig).symm
      exact hgb_lt_g2b.ne heq
    · exact hinc
    · exfalso
      exact not_lt_of_gt (hdec hbIg h2b_Ig (by linarith)) hgb_lt_g2b
  have hSpos_def : (B : Set N).Definable₁ (realExpansion F) {u : N | 0 < g u} := by
    have h0B : (0 : N) ∈ (B : Set N) := by
      simpa only [map_zero] using realEmbed_mem_elementarySubstructure (F := F) B 0
    exact ((realExpansion F).definableFun_const (Fin 1) h0B).definable_lt hg
  obtain ⟨m, c, φ, _, hφ_graph⟩ := exists_formula_graph_of_definableFun B hg
  let Ψ : (realExpansion F).Formula (Fin (1 + (m + 3))) := superpolyWitnessFormula F φ
  let G : Set (Fin (m + 2) → ℝ) := {v | φ.Realize v}
  let W : Set (Fin (1 + (m + 3)) → ℝ) := {z | Ψ.Realize z}
  have hW_def : analyticOMinimalStructure.IsDefinable W :=
    isDefinable_analytic_of_formula_restrictedPower K Ψ
  have hW_mem : ∀ (t : ℝ) (w : Fin (m + 3) → ℝ), 0 < t → Fin.append ![t] w ∈ W →
      let c' : Fin m → ℝ := fun i ↦ w (i.castAdd 3)
      let x := w (Fin.natAdd m 0)
      let y₀ := w (Fin.natAdd m 1)
      let y₁ := w (Fin.natAdd m 2)
      0 < x ∧ 0 < y₀ ∧ 0 < y₁ ∧
      Fin.snoc (Fin.snoc c' x) y₀ ∈ G ∧
      Fin.snoc (Fin.snoc c' (t⁻¹ * x)) y₁ ∈ G ∧
      (∀ u, x ≤ u → t * u ≤ 2 * x → ∃ y, 0 < y ∧ Fin.snoc (Fin.snoc c' u) y ∈ G) ∧
      (∀ u y₁' y₂', x ≤ u → t * u ≤ 2 * x →
        Fin.snoc (Fin.snoc c' u) y₁' ∈ G →
        Fin.snoc (Fin.snoc c' u) y₂' ∈ G → y₁' = y₂') ∧
      (∀ u₁ u₂ y₁' y₂', x ≤ u₁ → u₁ < u₂ → t * u₂ ≤ 2 * x →
        Fin.snoc (Fin.snoc c' u₁) y₁' ∈ G →
        Fin.snoc (Fin.snoc c' u₂) y₂' ∈ G → y₁' < y₂') ∧
      (∀ u y₁' y₂', x ≤ u → t * u ≤ x →
        Fin.snoc (Fin.snoc c' u) y₁' ∈ G → Fin.snoc (Fin.snoc c' (2 * u)) y₂' ∈ G →
        y₁' ≤ t * y₂') := by
    intro t w ht0 hmem
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    obtain ⟨_, hx0, hy0, hy1, hG0, ⟨z, htz, hGz⟩, hEx, hFun, hMono, hDbl⟩ :=
      (realize_superpolyWitnessFormula φ t w).mp hmem
    have hz_eq : z = t⁻¹ * w (Fin.natAdd m 0) := by
      have := congrArg (t⁻¹ * ·) htz
      rwa [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at this
    rw [hz_eq] at hGz
    exact ⟨hx0, hy0, hy1, hG0, hGz, hEx, hFun, hMono, hDbl⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ w : Fin (m + 3) → ℝ, Fin.append ![t] w ∈ W := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / 2))] with t ht0 ht_half
    have ht_half' : t < 1 / 2 := ht_half
    have hR1 : (1 : ℝ) ≤ t⁻¹ := by
      have : t < 1 := by linarith
      exact (one_lt_inv₀ ht0 |>.mpr this).le
    have h2R1 : (1 : ℝ) ≤ 2 * t⁻¹ := by linarith
    have htN_pos : (0 : N) < realEmbed F N t := (realEmbed_pos_iff (F := F) (N := N)).mpr ht0
    have hDbl_def : (B : Set N).Definable₁ (realExpansion F)
        {u : N | g u ≤ realEmbed F N t * g (2 * u)} := by
      have hg2 :
          (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g (2 * v 0)) := by
        simpa only [map_ofNat] using definableFun_comp_scale B hg 2
      have hmul := definableFun_mul_unary (g₁ := fun _ ↦ realEmbed F N t)
        (g₂ := fun x ↦ g (2 * x)) B
        ((realExpansion F).definableFun_const (Fin 1)
          (realEmbed_mem_elementarySubstructure B t)) hg2
      exact hg.definable_le hmul
    have hb_Dbl : g b ≤ realEmbed F N t * g (2 * b) := by
      obtain ⟨n, hn⟩ := exists_nat_gt t⁻¹
      have h1 : realEmbed F N t⁻¹ < (n : N) := by
        rw [← map_natCast (realEmbed F N) n]
        exact (realEmbed_lt_iff (F := F) (N := N)).mpr hn
      have h2 : realEmbed F N t⁻¹ < g (2 * b) / g b := h1.trans (hbig n)
      rw [map_inv₀, lt_div_iff₀ hgb, inv_mul_lt_iff₀ htN_pos] at h2
      linarith
    let Φ : (realExpansion F).Formula (Fin 1) := reExSuffix Ψ
    have hN_sat : N ⊨ reEvalAtConst F t Φ := by
      rw [realize_reEvalAtConst, realize_reExSuffix]
      let y1N : N := g (realEmbed F N t⁻¹ * b)
      let wN : Fin (m + 3) → N := Fin.append c ![b, g b, y1N]
      have hw_c : (fun i : Fin m ↦ wN (i.castAdd 3)) = c := funext fun i ↦ by
        simp [wN, Fin.append_left]
      have hw_x : wN (Fin.natAdd m 0) = b := by simp [wN, Fin.append_right]
      have hw_y0 : wN (Fin.natAdd m 1) = g b := by simp [wN, Fin.append_right]
      have hw_y1 : wN (Fin.natAdd m 2) = y1N := by simp [wN, Fin.append_right]
      refine ⟨wN, ?_⟩
      rw [realize_superpolyWitnessFormula]
      dsimp only
      rw [hw_c, hw_x, hw_y0, hw_y1]
      have hmem_Ig : ∀ u : N, b ≤ u → realEmbed F N t * u ≤ 2 * b → u ∈ Ig := by
        intro u hu1 hu2
        refine mem_Icc_realEmbed_of_definable₁ B hb hval hIg_def hbIg one_pos le_rfl h2R1 u
          (by simpa only [map_one, one_mul] using hu1) ?_
        have h1 : u ≤ (realEmbed F N t)⁻¹ * (2 * b) :=
          (le_inv_mul_iff₀ htN_pos).mpr hu2
        have h2 : (realEmbed F N t)⁻¹ * (2 * b) = realEmbed F N (2 * t⁻¹) * b := by
          rw [map_mul, map_ofNat, map_inv₀]; ring
        rwa [← h2]
      have hmem_pos : ∀ u : N, b ≤ u → realEmbed F N t * u ≤ 2 * b → 0 < g u := by
        intro u hu1 hu2
        refine mem_Icc_realEmbed_of_definable₁ B hb hval hSpos_def hgb one_pos le_rfl h2R1 u
          (by simpa only [map_one, one_mul] using hu1) ?_
        have h1 : u ≤ (realEmbed F N t)⁻¹ * (2 * b) :=
          (le_inv_mul_iff₀ htN_pos).mpr hu2
        have h2 : (realEmbed F N t)⁻¹ * (2 * b) = realEmbed F N (2 * t⁻¹) * b := by
          rw [map_mul, map_ofNat, map_inv₀]; ring
        rwa [← h2]
      have hmem_Dbl : ∀ u : N, b ≤ u → realEmbed F N t * u ≤ b →
          g u ≤ realEmbed F N t * g (2 * u) := fun u hu1 hu2 ↦ by
        refine mem_Icc_realEmbed_of_definable₁ B hb hval hDbl_def hb_Dbl one_pos le_rfl hR1 u
          (by simpa only [map_one, one_mul] using hu1) ?_
        have h1 : u ≤ (realEmbed F N t)⁻¹ * b := (le_inv_mul_iff₀ htN_pos).mpr hu2
        rwa [← map_inv₀] at h1
      have hy1_pos : 0 < y1N := by
        refine hmem_pos (realEmbed F N t⁻¹ * b) ?_ ?_
        · have := mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) hR1) hb.le
          simpa only [map_one, one_mul] using this
        · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ht0.ne', map_one, one_mul]; linarith
      refine ⟨htN_pos, hb, hgb, hy1_pos, (hφ_graph b (g b)).mp rfl,
        ⟨realEmbed F N t⁻¹ * b,
          by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ht0.ne', map_one, one_mul],
          (hφ_graph _ _).mp rfl⟩, ?_, ?_, ?_, ?_⟩
      · intro u hu1 hu2
        exact ⟨g u, hmem_pos u hu1 hu2, (hφ_graph u (g u)).mp rfl⟩
      · intro u y1' y2' _ _ h1 h2
        exact ((hφ_graph u y1').mpr h1).symm.trans ((hφ_graph u y2').mpr h2)
      · intro u1 u2 y1' y2' hu1 hu12 hu2 h1 h2
        rw [← (hφ_graph u1 y1').mpr h1, ← (hφ_graph u2 y2').mpr h2]
        have hu1_le : realEmbed F N t * u1 ≤ 2 * b :=
          (mul_le_mul_of_nonneg_left hu12.le htN_pos.le).trans hu2
        exact hStrictInc (hmem_Ig u1 hu1 hu1_le) (hmem_Ig u2 (hu1.trans hu12.le) hu2) hu12
      · intro u y1' y2' hu1 hu2 h1 h2
        rw [← (hφ_graph u y1').mpr h1, ← (hφ_graph (2 * u) y2').mpr h2]
        exact hmem_Dbl u hu1 hu2
    have hR_sat : ℝ ⊨ reEvalAtConst F t Φ := realize_real_of_model _ hN_sat
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    rw [realize_reEvalAtConst, realEmbed_real, realize_reExSuffix] at hR_sat
    exact hR_sat
  exact not_eventually_superpoly_doubling_analytic hW_def hW_mem hev

/-- Step 1: `isPosUnitVal (g (2 * b) / g b)` for any `B`-definable `g` with `0 < g b`. -/
private lemma isPosUnitVal_div_double
    (B : (realExpansion (restrictedPowerFamily K)).ElementarySubstructure N)
    {b : N} (hb : 0 < b)
    (hval : ∀ a ∈ (B : Set N), 0 < a → ¬ isPosUnitVal (b / a))
    {g : N → N}
    (hg : (B : Set N).DefinableFun (realExpansion (restrictedPowerFamily K))
      (fun v : Fin 1 → N ↦ g (v 0)))
    (hgb : 0 < g b) :
    isPosUnitVal (g (2 * b) / g b) := by
  let F := restrictedPowerFamily K
  have _ : (realExpansion F).IsOMinimal N := isOMinimal_of_models_restrictedPowerFamily K N
  have _ : (realExpansion F).OrderedStructure N := orderedStructure_of_compatibleRealExpansion
  have hSpos_def : (B : Set N).Definable₁ (realExpansion F) {u : N | 0 < g u} := by
    have h0B : (0 : N) ∈ (B : Set N) := by
      simpa only [map_zero] using realEmbed_mem_elementarySubstructure (F := F) B 0
    exact ((realExpansion F).definableFun_const (Fin 1) h0B).definable_lt hg
  have hg2b : 0 < g (2 * b) := by
    exact mem_Icc_realEmbed_of_definable₁ B hb hval hSpos_def hgb one_pos le_rfl
      (by norm_num : (1 : ℝ) ≤ 2) (2 * b)
      (by rw [map_one, one_mul]; linarith) (by rw [map_ofNat])
  by_contra hnot
  have hpos : 0 < g (2 * b) / g b := div_pos hg2b hgb
  by_cases hhi : ∃ n : ℕ, 0 < n ∧ g (2 * b) / g b ≤ (n : N)
  · rcases hhi with ⟨n₁, hn₁, hle₁⟩
    by_cases hlo : ∃ n : ℕ, 0 < n ∧ (n : N)⁻¹ ≤ g (2 * b) / g b
    · rcases hlo with ⟨n₂, hn₂, hge₂⟩
      let n : ℕ := max n₁ n₂
      have hn : 0 < n := lt_of_lt_of_le hn₁ (le_max_left _ _)
      refine hnot ⟨n, hn, ?_, ?_⟩
      · have hle : (n₂ : N) ≤ (n : N) := Nat.cast_le.mpr (le_max_right _ _)
        exact (inv_anti₀ (Nat.cast_pos.mpr hn₂) hle).trans hge₂
      · exact hle₁.trans (Nat.cast_le.mpr (le_max_left _ _))
    · push Not at hlo
      have hbig_inv : ∀ n : ℕ, (n : N) < (g (2 * b))⁻¹ / (g b)⁻¹ := by
        intro n
        have hlt : g (2 * b) / g b < ((n + 1 : ℕ) : N)⁻¹ := hlo (n + 1) (Nat.succ_pos n)
        have heq : (g (2 * b))⁻¹ / (g b)⁻¹ = (g (2 * b) / g b)⁻¹ := by
          rw [div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
        rw [heq]
        have h1 : ((n + 1 : ℕ) : N) < (g (2 * b) / g b)⁻¹ := by
          have := inv_strictAnti₀ hpos hlt
          simpa only [inv_inv] using this
        have h2 : (n : N) < ((n + 1 : ℕ) : N) := by push_cast; linarith
        exact h2.trans h1
      exact not_all_nat_lt_div_double (g := fun x ↦ (g x)⁻¹) B hb hval
        (definableFun_inv_unary B hg) (inv_pos.mpr hgb) hbig_inv
  · push Not at hhi
    have hbig : ∀ n : ℕ, (n : N) < g (2 * b) / g b := fun n ↦ by
      have h1 : ((n + 1 : ℕ) : N) < g (2 * b) / g b := hhi (n + 1) (Nat.succ_pos n)
      have h2 : (n : N) < ((n + 1 : ℕ) : N) := by push_cast; linarith
      exact h2.trans h1
    exact not_all_nat_lt_div_double B hb hval hg hgb hbig

/-- Step 1 extension: `isPosUnitVal (g (realEmbed t * b) / g b)` for every real `t > 0`. -/
private lemma isPosUnitVal_div_scale
    (B : (realExpansion (restrictedPowerFamily K)).ElementarySubstructure N)
    {b : N} (hb : 0 < b)
    (hval : ∀ a ∈ (B : Set N), 0 < a → ¬ isPosUnitVal (b / a))
    {g : N → N}
    (hg : (B : Set N).DefinableFun (realExpansion (restrictedPowerFamily K))
      (fun v : Fin 1 → N ↦ g (v 0)))
    (hgb : 0 < g b) {t : ℝ} (ht : 0 < t) :
    isPosUnitVal (g (realEmbed (restrictedPowerFamily K) N t * b) / g b) := by
  let F := restrictedPowerFamily K
  have hbB : b ∉ (B : Set N) := not_mem_of_not_isPosUnitVal_div B hb hval
  have _ : (realExpansion F).IsOMinimal N := isOMinimal_of_models_restrictedPowerFamily K N
  have _ : (realExpansion F).OrderedStructure N := orderedStructure_of_compatibleRealExpansion
  let _ : TopologicalSpace N := Preorder.topology N
  have _ : OrderTopology N := ⟨rfl⟩
  have hSpos_def : (B : Set N).Definable₁ (realExpansion F) {u : N | 0 < g u} := by
    have h0B : (0 : N) ∈ (B : Set N) := by
      simpa only [map_zero] using realEmbed_mem_elementarySubstructure (F := F) B 0
    exact ((realExpansion F).definableFun_const (Fin 1) h0B).definable_lt hg
  have hg_pos_all : ∀ s : ℝ, 0 < s → 0 < g (realEmbed F N s * b) := fun s hs ↦ by
    refine mem_Icc_realEmbed_of_definable₁ B hb hval hSpos_def hgb
      (lt_min hs one_pos) (min_le_right s 1) (le_max_right s 1) (realEmbed F N s * b) ?_ ?_
    · exact mul_le_mul_of_nonneg_right
        (realEmbed_le_of_le (F := F) (N := N) (min_le_left s 1)) hb.le
    · exact mul_le_mul_of_nonneg_right
        (realEmbed_le_of_le (F := F) (N := N) (le_max_left s 1)) hb.le
  have hpow2 : ∀ n : ℕ, isPosUnitVal (g (realEmbed F N ((2 : ℝ) ^ n) * b) / g b) := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, map_one, one_mul, div_self hgb.ne'] using isPosUnitVal_one
    | succ n ih =>
      let g' : N → N := fun x ↦ g (realEmbed F N ((2 : ℝ) ^ n) * x)
      have hg' : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g' (v 0)) :=
        definableFun_comp_scale B hg ((2 : ℝ) ^ n)
      have hstep : isPosUnitVal (g' (2 * b) / g' b) :=
        isPosUnitVal_div_double B hb hval hg' (hg_pos_all _ (by positivity))
      have hprod := hstep.mul ih
      have heq : g' (2 * b) / g' b * (g (realEmbed F N ((2 : ℝ) ^ n) * b) / g b) =
          g (realEmbed F N ((2 : ℝ) ^ (n + 1)) * b) / g b := by
        have hpos' : g' b ≠ 0 := (hg_pos_all _ (by positivity)).ne'
        have harg : realEmbed F N ((2 : ℝ) ^ n) * (2 * b) =
            realEmbed F N ((2 : ℝ) ^ (n + 1)) * b := by
          rw [pow_succ, map_mul, map_ofNat]; ring
        dsimp only [g'] at hpos' ⊢
        rw [harg, div_mul_div_cancel₀ hpos']
      rwa [heq] at hprod
  have hpow2_neg :
      ∀ n : ℕ, isPosUnitVal (g (realEmbed F N (((2 : ℝ) ^ n)⁻¹) * b) / g b) := by
    intro n
    induction n with
    | zero =>
      simpa only [pow_zero, inv_one, map_one, one_mul, div_self hgb.ne'] using isPosUnitVal_one
    | succ n ih =>
      let g' : N → N := fun x ↦ g (realEmbed F N (((2 : ℝ) ^ (n + 1))⁻¹) * x)
      have hg' : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g' (v 0)) :=
        definableFun_comp_scale B hg (((2 : ℝ) ^ (n + 1))⁻¹)
      have hstep : isPosUnitVal (g' (2 * b) / g' b) :=
        isPosUnitVal_div_double B hb hval hg' (hg_pos_all _ (by positivity))
      have hprod := hstep.inv.mul ih
      have heq : (g' (2 * b) / g' b)⁻¹ * (g (realEmbed F N (((2 : ℝ) ^ n)⁻¹) * b) / g b) =
          g (realEmbed F N (((2 : ℝ) ^ (n + 1))⁻¹) * b) / g b := by
        have harg : realEmbed F N (((2 : ℝ) ^ (n + 1))⁻¹) * (2 * b) =
            realEmbed F N (((2 : ℝ) ^ n)⁻¹) * b := by
          have : (((2 : ℝ) ^ (n + 1))⁻¹) * 2 = ((2 : ℝ) ^ n)⁻¹ := by
            rw [pow_succ]; field_simp
          rw [← mul_assoc, ← map_ofNat (realEmbed F N) 2, ← map_mul, this]
        have hpos' : g (realEmbed F N (((2 : ℝ) ^ n)⁻¹) * b) ≠ 0 :=
          (hg_pos_all _ (by positivity)).ne'
        dsimp only [g']
        rw [harg, inv_div, div_mul_div_cancel₀ hpos']
      rwa [heq] at hprod
  obtain ⟨Ig, _, hbIg, _, hIg_def, _, hIg_mono⟩ :=
    exists_open_interval_constOrStrictMono_of_definableFun B hbB hg
  have hIg_all : ∀ s : ℝ, 0 < s → realEmbed F N s * b ∈ Ig := fun s hs ↦
    mem_Icc_realEmbed_of_definable₁ B hb hval hIg_def hbIg
      (lt_min hs one_pos) (min_le_right _ _) (le_max_right _ _) (realEmbed F N s * b)
      (mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) (min_le_left _ _)) hb.le)
      (mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) (le_max_left _ _)) hb.le)
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, ((2 : ℝ) ^ n)⁻¹ ≤ t ∧ t ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max t t⁻¹)
    have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have ht_le : t ≤ (2 : ℝ) ^ n := ((le_max_left t t⁻¹).trans hn.le).trans hn_le_pow
    have hinv_le : t⁻¹ ≤ (2 : ℝ) ^ n := ((le_max_right t t⁻¹).trans hn.le).trans hn_le_pow
    refine ⟨n, ?_, ht_le⟩
    have := inv_anti₀ (inv_pos.mpr ht) hinv_le
    simpa only [inv_inv] using this
  have hlo_x : realEmbed F N (((2 : ℝ) ^ n)⁻¹) * b ≤ realEmbed F N t * b :=
    mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) hn1) hb.le
  have hhi_x : realEmbed F N t * b ≤ realEmbed F N ((2 : ℝ) ^ n) * b :=
    mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) hn2) hb.le
  rcases hIg_mono with ⟨c₀, hc₀⟩ | hinc | hdec
  · have heq : g (realEmbed F N t * b) = g b :=
      (hc₀ _ (hIg_all t ht)).trans (hc₀ b hbIg).symm
    change isPosUnitVal (g (realEmbed F N t * b) / g b)
    rw [heq, div_self hgb.ne']
    exact isPosUnitVal_one
  · exact isPosUnitVal_of_le_of_le (hpow2_neg n) (hpow2 n)
      (div_le_div_of_nonneg_right (hinc.monotoneOn (hIg_all _ (by positivity)) (hIg_all t ht) hlo_x)
        hgb.le)
      (div_le_div_of_nonneg_right (hinc.monotoneOn (hIg_all t ht) (hIg_all _ (by positivity)) hhi_x)
        hgb.le)
  · exact isPosUnitVal_of_le_of_le (hpow2 n) (hpow2_neg n)
      (div_le_div_of_nonneg_right (hdec.antitoneOn (hIg_all t ht) (hIg_all _ (by positivity)) hhi_x)
        hgb.le)
      (div_le_div_of_nonneg_right (hdec.antitoneOn (hIg_all _ (by positivity)) (hIg_all t ht) hlo_x)
        hgb.le)

/-- Step 2 rationality helper: when `1 < stdPart (g (2 * b) / g b)`, its log base 2 is rational. -/
private lemma exists_rat_log_stdPart_double_of_one_lt
    (B : (realExpansion (restrictedPowerFamily K)).ElementarySubstructure N)
    {b : N} (hb : 0 < b)
    (hval : ∀ a ∈ (B : Set N), 0 < a → ¬ isPosUnitVal (b / a))
    {g : N → N}
    (hg : (B : Set N).DefinableFun (realExpansion (restrictedPowerFamily K))
      (fun v : Fin 1 → N ↦ g (v 0)))
    (hgb : 0 < g b)
    (hgt1 : 1 < stdPart (restrictedPowerFamily K) (g (2 * b) / g b)) :
    ∃ q : ℚ,
      Real.log (stdPart (restrictedPowerFamily K) (g (2 * b) / g b)) / Real.log 2 = (q : ℝ) := by
  let F := restrictedPowerFamily K
  let lam : ℝ := stdPart F (g (2 * b) / g b)
  have _ : (realExpansion F).IsOMinimal N := isOMinimal_of_models_restrictedPowerFamily K N
  have _ : DenselyOrdered N := denselyOrdered_of_orderedField
  have _ : (realExpansion F).OrderedStructure N := orderedStructure_of_compatibleRealExpansion
  let _ := Preorder.topology N; have _ : OrderTopology N := ⟨rfl⟩
  have hbB := not_mem_of_not_isPosUnitVal_div B hb hval
  have hunit2 : isPosUnitVal (g (2 * b) / g b) := isPosUnitVal_div_double B hb hval hg hgb
  have hfin2 : isFiniteVal (g (2 * b) / g b) := hunit2.isFiniteVal
  obtain ⟨Ig, _, hbIg, _, hIg_def, _, hIg_mono⟩ :=
    exists_open_interval_constOrStrictMono_of_definableFun B hbB hg
  have h2b_Ig : 2 * b ∈ Ig :=
    mem_Icc_realEmbed_of_definable₁ B hb hval hIg_def hbIg one_pos le_rfl
      (by norm_num : (1 : ℝ) ≤ 2) (2 * b)
      (by rw [map_one, one_mul]; linarith) (by rw [map_ofNat])
  have hgb_lt_g2b : g b < g (2 * b) := by
    have h1 : (1 : N) < g (2 * b) / g b := by
      have hmid := realEmbed_le_of_lt_stdPart hfin2 (show (1 + lam) / 2 < lam by linarith)
      have hlt : realEmbed F N 1 < realEmbed F N ((1 + lam) / 2) :=
        (realEmbed_lt_iff (F := F) (N := N)).mpr (by linarith)
      rw [map_one] at hlt
      exact lt_of_lt_of_le hlt hmid
    exact (one_lt_div hgb).mp h1
  have hStrictInc : StrictMonoOn g Ig := by
    rcases hIg_mono with ⟨c₀, hc₀⟩ | hinc | hdec
    · exfalso; exact hgb_lt_g2b.ne ((hc₀ b hbIg).trans (hc₀ (2 * b) h2b_Ig).symm)
    · exact hinc
    · exfalso; exact not_lt_of_gt (hdec hbIg h2b_Ig (by linarith)) hgb_lt_g2b
  have hSpos_def : (B : Set N).Definable₁ (realExpansion F) {u : N | 0 < g u} := by
    have h0B : (0 : N) ∈ (B : Set N) := by
      simpa only [map_zero] using realEmbed_mem_elementarySubstructure (F := F) B 0
    exact ((realExpansion F).definableFun_const (Fin 1) h0B).definable_lt hg
  obtain ⟨m, c, φ, _, hφ_graph⟩ := exists_formula_graph_of_definableFun B hg
  let Ψ : (realExpansion F).Formula (Fin (1 + (m + 3))) := approxDoublingWitnessFormula F lam φ
  let G : Set (Fin (m + 2) → ℝ) := {v | φ.Realize v}
  let W : Set (Fin (1 + (m + 3)) → ℝ) := {z | Ψ.Realize z}
  have hW_def : analyticOMinimalStructure.IsDefinable W :=
    isDefinable_analytic_of_formula_restrictedPower K Ψ
  have hW_mem : ∀ (t : ℝ) (w : Fin (m + 3) → ℝ), 0 < t → Fin.append ![t] w ∈ W →
      let c' : Fin m → ℝ := fun i ↦ w (i.castAdd 3)
      let x := w (Fin.natAdd m 0)
      let y₀ := w (Fin.natAdd m 1)
      let y₁ := w (Fin.natAdd m 2)
      0 < x ∧ 0 < y₀ ∧ 0 < y₁ ∧
      Fin.snoc (Fin.snoc c' x) y₀ ∈ G ∧
      Fin.snoc (Fin.snoc c' (t⁻¹ * x)) y₁ ∈ G ∧
      (∀ u, x ≤ u → t * u ≤ 2 * x → ∃ y, 0 < y ∧ Fin.snoc (Fin.snoc c' u) y ∈ G) ∧
      (∀ u y₁' y₂', x ≤ u → t * u ≤ 2 * x →
        Fin.snoc (Fin.snoc c' u) y₁' ∈ G →
        Fin.snoc (Fin.snoc c' u) y₂' ∈ G → y₁' = y₂') ∧
      (∀ u₁ u₂ y₁' y₂', x ≤ u₁ → u₁ < u₂ → t * u₂ ≤ 2 * x →
        Fin.snoc (Fin.snoc c' u₁) y₁' ∈ G →
        Fin.snoc (Fin.snoc c' u₂) y₂' ∈ G → y₁' < y₂') ∧
      (∀ u y₁' y₂', x ≤ u → t * u ≤ x →
        Fin.snoc (Fin.snoc c' u) y₁' ∈ G → Fin.snoc (Fin.snoc c' (2 * u)) y₂' ∈ G →
        (lam - t) * y₁' ≤ y₂' ∧ y₂' ≤ (lam + t) * y₁') := by
    intro t w ht0 hmem
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    obtain ⟨_, hx0, hy0, hy1, hG0, ⟨z, htz, hGz⟩, hEx, hFun, hMono, hDbl⟩ :=
      (realize_approxDoublingWitnessFormula lam φ t w).mp hmem
    have hz_eq : z = t⁻¹ * w (Fin.natAdd m 0) := by
      have := congrArg (t⁻¹ * ·) htz
      rwa [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at this
    rw [hz_eq] at hGz
    exact ⟨hx0, hy0, hy1, hG0, hGz, hEx, hFun, hMono, hDbl⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ w : Fin (m + 3) → ℝ, Fin.append ![t] w ∈ W := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / 2))] with t ht0 ht_half
    have ht_half' : t < 1 / 2 := ht_half
    have hR1 : (1 : ℝ) ≤ t⁻¹ := by
      have : t < 1 := by linarith
      exact (one_lt_inv₀ ht0 |>.mpr this).le
    have h2R1 : (1 : ℝ) ≤ 2 * t⁻¹ := by linarith
    have htN_pos : (0 : N) < realEmbed F N t := (realEmbed_pos_iff (F := F) (N := N)).mpr ht0
    have hDbl_def : (B : Set N).Definable₁ (realExpansion F)
        {u : N | (realEmbed F N lam - realEmbed F N t) * g u ≤ g (2 * u) ∧
          g (2 * u) ≤ (realEmbed F N lam + realEmbed F N t) * g u} := by
      have hg2 :
          (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g (2 * v 0)) := by
        simpa only [map_ofNat] using definableFun_comp_scale B hg 2
      have hlo_c : (B : Set N).DefinableFun (realExpansion F)
          (fun _ : Fin 1 → N ↦ realEmbed F N lam - realEmbed F N t) := by
        have hmem : realEmbed F N lam - realEmbed F N t ∈ (B : Set N) := by
          rw [← map_sub]; exact realEmbed_mem_elementarySubstructure B (lam - t)
        exact (realExpansion F).definableFun_const (Fin 1) hmem
      have hhi_c : (B : Set N).DefinableFun (realExpansion F)
          (fun _ : Fin 1 → N ↦ realEmbed F N lam + realEmbed F N t) := by
        have hmem : realEmbed F N lam + realEmbed F N t ∈ (B : Set N) := by
          rw [← map_add]; exact realEmbed_mem_elementarySubstructure B (lam + t)
        exact (realExpansion F).definableFun_const (Fin 1) hmem
      have hlo_m := definableFun_mul_unary (g₁ := fun _ ↦ realEmbed F N lam - realEmbed F N t)
        (g₂ := g) B hlo_c hg
      have hhi_m := definableFun_mul_unary (g₁ := fun _ ↦ realEmbed F N lam + realEmbed F N t)
        (g₂ := g) B hhi_c hg
      exact (hlo_m.definable_le hg2).inter (hg2.definable_le hhi_m)
    have hb_Dbl : (realEmbed F N lam - realEmbed F N t) * g b ≤ g (2 * b) ∧
        g (2 * b) ≤ (realEmbed F N lam + realEmbed F N t) * g b := by
      have h1 : realEmbed F N (lam - t) ≤ g (2 * b) / g b :=
        realEmbed_le_of_lt_stdPart hfin2 (sub_lt_self lam ht0)
      have h2 : g (2 * b) / g b < realEmbed F N (lam + t) :=
        lt_realEmbed_of_stdPart_lt hfin2 (lt_add_of_pos_right lam ht0)
      rw [map_sub] at h1; rw [map_add] at h2
      exact ⟨(le_div_iff₀ hgb).mp h1, ((div_lt_iff₀ hgb).mp h2).le⟩
    let Φ : (realExpansion F).Formula (Fin 1) := reExSuffix Ψ
    have hN_sat : N ⊨ reEvalAtConst F t Φ := by
      rw [realize_reEvalAtConst, realize_reExSuffix]
      let y1N : N := g (realEmbed F N t⁻¹ * b)
      let wN : Fin (m + 3) → N := Fin.append c ![b, g b, y1N]
      have hw_c : (fun i : Fin m ↦ wN (i.castAdd 3)) = c := funext fun i ↦ by
        simp [wN, Fin.append_left]
      have hw_x : wN (Fin.natAdd m 0) = b := by simp [wN, Fin.append_right]
      have hw_y0 : wN (Fin.natAdd m 1) = g b := by simp [wN, Fin.append_right]
      have hw_y1 : wN (Fin.natAdd m 2) = y1N := by simp [wN, Fin.append_right]
      refine ⟨wN, ?_⟩
      rw [realize_approxDoublingWitnessFormula]
      dsimp only
      rw [hw_c, hw_x, hw_y0, hw_y1]
      have hmem_Ig : ∀ u : N, b ≤ u → realEmbed F N t * u ≤ 2 * b → u ∈ Ig := by
        intro u hu1 hu2
        refine mem_Icc_realEmbed_of_definable₁ B hb hval hIg_def hbIg one_pos le_rfl h2R1 u
          (by simpa only [map_one, one_mul] using hu1) ?_
        have h1 : u ≤ (realEmbed F N t)⁻¹ * (2 * b) := (le_inv_mul_iff₀ htN_pos).mpr hu2
        have h2 : (realEmbed F N t)⁻¹ * (2 * b) = realEmbed F N (2 * t⁻¹) * b := by
          rw [map_mul, map_ofNat, map_inv₀]; ring
        rwa [← h2]
      have hmem_pos : ∀ u : N, b ≤ u → realEmbed F N t * u ≤ 2 * b → 0 < g u := by
        intro u hu1 hu2
        refine mem_Icc_realEmbed_of_definable₁ B hb hval hSpos_def hgb one_pos le_rfl h2R1 u
          (by simpa only [map_one, one_mul] using hu1) ?_
        have h1 : u ≤ (realEmbed F N t)⁻¹ * (2 * b) := (le_inv_mul_iff₀ htN_pos).mpr hu2
        have h2 : (realEmbed F N t)⁻¹ * (2 * b) = realEmbed F N (2 * t⁻¹) * b := by
          rw [map_mul, map_ofNat, map_inv₀]; ring
        rwa [← h2]
      have hmem_Dbl : ∀ u : N, b ≤ u → realEmbed F N t * u ≤ b →
          (realEmbed F N lam - realEmbed F N t) * g u ≤ g (2 * u) ∧
          g (2 * u) ≤ (realEmbed F N lam + realEmbed F N t) * g u := fun u hu1 hu2 ↦ by
        refine mem_Icc_realEmbed_of_definable₁ B hb hval hDbl_def hb_Dbl one_pos le_rfl hR1 u
          (by simpa only [map_one, one_mul] using hu1) ?_
        have h1 : u ≤ (realEmbed F N t)⁻¹ * b := (le_inv_mul_iff₀ htN_pos).mpr hu2
        rwa [← map_inv₀] at h1
      have hy1_pos : 0 < y1N := by
        refine hmem_pos (realEmbed F N t⁻¹ * b) ?_ ?_
        · have := mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) hR1) hb.le
          simpa only [map_one, one_mul] using this
        · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ht0.ne', map_one, one_mul]; linarith
      refine ⟨htN_pos, hb, hgb, hy1_pos, (hφ_graph b (g b)).mp rfl,
        ⟨realEmbed F N t⁻¹ * b,
          by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ht0.ne', map_one, one_mul],
          (hφ_graph _ _).mp rfl⟩, ?_, ?_, ?_, ?_⟩
      · intro u hu1 hu2
        exact ⟨g u, hmem_pos u hu1 hu2, (hφ_graph u (g u)).mp rfl⟩
      · intro u y1' y2' _ _ h1 h2
        exact ((hφ_graph u y1').mpr h1).symm.trans ((hφ_graph u y2').mpr h2)
      · intro u1 u2 y1' y2' hu1 hu12 hu2 h1 h2
        rw [← (hφ_graph u1 y1').mpr h1, ← (hφ_graph u2 y2').mpr h2]
        have hu1_le : realEmbed F N t * u1 ≤ 2 * b :=
          (mul_le_mul_of_nonneg_left hu12.le htN_pos.le).trans hu2
        exact hStrictInc (hmem_Ig u1 hu1 hu1_le) (hmem_Ig u2 (hu1.trans hu12.le) hu2) hu12
      · intro u y1' y2' hu1 hu2 h1 h2
        rw [← (hφ_graph u y1').mpr h1, ← (hφ_graph (2 * u) y2').mpr h2]
        exact hmem_Dbl u hu1 hu2
    have hR_sat : ℝ ⊨ reEvalAtConst F t Φ := realize_real_of_model _ hN_sat
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    rw [realize_reEvalAtConst, realEmbed_real, realize_reExSuffix] at hR_sat
    exact hR_sat
  exact exists_rat_log_div_log_two_analytic hgt1 hW_def hW_mem hev

/-- **Miller–Bianconi Valuation Property for `restrictedPowerFamily K`**:
In any model `N ⊨ realExpansionTheory (restrictedPowerFamily K)`, if `B ≼ N` is an elementary
substructure, `b > 0` has Archimedean valuation outside `v(B)`, and `g : N → N` is `B`-definable
with `0 < g b`, then there exist `a ∈ B` (`0 < a`), `m : ℤ`, and `k : ℕ` (`0 < k`) such that
`isPosUnitVal ((g b) ^ k / (a * b ^ m))`. -/
theorem exists_rat_valuation_of_not_mem_valGroup
    (B : (realExpansion (restrictedPowerFamily K)).ElementarySubstructure N)
    {b : N} (hb : 0 < b)
    (hval : ∀ a ∈ (B : Set N), 0 < a → ¬ isPosUnitVal (b / a))
    {g : N → N}
    (hg : (B : Set N).DefinableFun (realExpansion (restrictedPowerFamily K))
      (fun v : Fin 1 → N ↦ g (v 0)))
    (hgb : 0 < g b) :
    ∃ a ∈ (B : Set N), 0 < a ∧ ∃ (m : ℤ) (k : ℕ), 0 < k ∧
      isPosUnitVal ((g b) ^ k / (a * b ^ m)) := by
  let F := restrictedPowerFamily K
  have _ : (realExpansion F).IsOMinimal N := isOMinimal_of_models_restrictedPowerFamily K N
  have _ : DenselyOrdered N := denselyOrdered_of_orderedField
  have _ : (realExpansion F).OrderedStructure N := orderedStructure_of_compatibleRealExpansion
  let _ := Preorder.topology N; have _ : OrderTopology N := ⟨rfl⟩
  have hbB := not_mem_of_not_isPosUnitVal_div B hb hval
  -- Step 1 + Step 2: define `H(t) := stdPart (g (t * b) / g b)` and prove `H(t) = t ^ q`
  let H : ℝ → ℝ := fun t ↦ stdPart F (g (realEmbed F N t * b) / g b)
  have hunit : ∀ t : ℝ, 0 < t → isPosUnitVal (g (realEmbed F N t * b) / g b) := fun t ht ↦
    isPosUnitVal_div_scale B hb hval hg hgb ht
  have hH_pos : ∀ t : ℝ, 0 < t → 0 < H t := fun t ht ↦
    stdPart_pos_of_isPosUnitVal (hunit t ht)
  have hH_mul : ∀ s t : ℝ, 0 < s → 0 < t → H (s * t) = H s * H t := by
    intro s t hs ht
    let ψ : N → N := fun x ↦ g (realEmbed F N s * x) / g x
    have hψ : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ ψ (v 0)) :=
      definableFun_div_unary (g₁ := fun x ↦ g (realEmbed F N s * x)) (g₂ := g) B
        (definableFun_comp_scale B hg s) hg
    have hfin1 : isFiniteVal (ψ b) := (hunit s hs).isFiniteVal
    have hunit_st_t : isPosUnitVal (ψ (realEmbed F N t * b)) := by
      have heq : ψ (realEmbed F N t * b) =
          (g (realEmbed F N (s * t) * b) / g b) * (g (realEmbed F N t * b) / g b)⁻¹ := by
        dsimp only [ψ]
        rw [← mul_assoc, ← map_mul, inv_div, div_mul_div_cancel₀ hgb.ne']
      rw [heq]
      exact (hunit (s * t) (mul_pos hs ht)).mul (hunit t ht).inv
    have hstd_eq : stdPart F (ψ (realEmbed F N t * b)) = H s :=
      stdPart_eq_on_cut_of_definableFun B hb hval hψ ht hfin1 hunit_st_t.isFiniteVal
    have hprod_eq : g (realEmbed F N (s * t) * b) / g b =
        ψ (realEmbed F N t * b) * (g (realEmbed F N t * b) / g b) := by
      have hg_tb_pos : 0 < g (realEmbed F N t * b) := by
        have := (hunit t ht).pos
        exact (div_pos_iff_of_pos_right hgb).mp this
      dsimp only [ψ]
      rw [← mul_assoc, ← map_mul, div_mul_div_cancel₀ hg_tb_pos.ne']
    change stdPart F (g (realEmbed F N (s * t) * b) / g b) = _
    rw [hprod_eq, stdPart_mul hunit_st_t.isFiniteVal (hunit t ht).isFiniteVal
      hunit_st_t.pos.le (hunit t ht).pos.le, hstd_eq]
  have hH_mono : (∀ s t : ℝ, 0 < s → s ≤ t → H s ≤ H t) ∨
      (∀ s t : ℝ, 0 < s → s ≤ t → H t ≤ H s) := by
    obtain ⟨Ig, _, hbIg, _, hIg_def, _, hIg_mono⟩ :=
      exists_open_interval_constOrStrictMono_of_definableFun B hbB hg
    have hIg_all : ∀ s : ℝ, 0 < s → realEmbed F N s * b ∈ Ig := fun s hs ↦
      mem_Icc_realEmbed_of_definable₁ B hb hval hIg_def hbIg
        (lt_min hs one_pos) (min_le_right s 1) (le_max_right s 1) (realEmbed F N s * b)
        (mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) (min_le_left s 1)) hb.le)
        (mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) (le_max_left s 1)) hb.le)
    rcases hIg_mono with ⟨c₀, hc₀⟩ | hinc | hdec
    · left; intro s t hs hst
      have h1 : g (realEmbed F N s * b) = g (realEmbed F N t * b) :=
        (hc₀ _ (hIg_all s hs)).trans (hc₀ _ (hIg_all t (lt_of_lt_of_le hs hst))).symm
      simp only [H, h1, le_refl]
    · left; intro s t hs hst
      exact stdPart_mono (hunit s hs).isFiniteVal (hunit t (lt_of_lt_of_le hs hst)).isFiniteVal
        (div_le_div_of_nonneg_right
          (hinc.monotoneOn (hIg_all s hs) (hIg_all t (lt_of_lt_of_le hs hst))
            (mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) hst) hb.le))
          hgb.le)
    · right; intro s t hs hst
      exact stdPart_mono (hunit t (lt_of_lt_of_le hs hst)).isFiniteVal (hunit s hs).isFiniteVal
        (div_le_div_of_nonneg_right
          (hdec.antitoneOn (hIg_all s hs) (hIg_all t (lt_of_lt_of_le hs hst))
            (mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) hst) hb.le))
          hgb.le)
  have hH2_eq : H 2 = stdPart F (g (2 * b) / g b) := by
    simp only [H, map_ofNat]
  obtain ⟨q, hq⟩ : ∃ q : ℚ, Real.log (H 2) / Real.log 2 = (q : ℝ) := by
    rcases lt_trichotomy (H 2) 1 with hlt1 | heq1 | hgt1
    · have hH2_pos : 0 < H 2 := hH_pos 2 (by norm_num)
      have hstd_inv : stdPart F ((g (2 * b) / g b)⁻¹) = (H 2)⁻¹ := by
        have h1 : (g (2 * b) / g b)⁻¹ = (1 : N) / (g (2 * b) / g b) := (one_div _).symm
        rw [h1, stdPart_div isPosUnitVal_one (isPosUnitVal_div_double B hb hval hg hgb)]
        have h1_std : stdPart F (1 : N) = 1 := by
          simpa only [map_one] using stdPart_realEmbed (F := F) (N := N) 1
        rw [h1_std, one_div, hH2_eq]
      have hinv_gt1 : 1 < stdPart F ((g (2 * b))⁻¹ / (g b)⁻¹) := by
        have heq : (g (2 * b))⁻¹ / (g b)⁻¹ = (g (2 * b) / g b)⁻¹ := by
          rw [div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
        rw [heq, hstd_inv]
        exact (one_lt_inv₀ hH2_pos).mpr hlt1
      obtain ⟨q', hq'⟩ := exists_rat_log_stdPart_double_of_one_lt
        (g := fun x ↦ (g x)⁻¹) B hb hval (definableFun_inv_unary B hg)
        (inv_pos.mpr hgb) hinv_gt1
      have heq : stdPart F ((g (2 * b))⁻¹ / (g b)⁻¹) = (H 2)⁻¹ := by
        have h1 : (g (2 * b))⁻¹ / (g b)⁻¹ = (g (2 * b) / g b)⁻¹ := by
          rw [div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
        rw [h1, hstd_inv]
      rw [heq, Real.log_inv, neg_div] at hq'
      exact ⟨-q', by push_cast; linarith⟩
    · exact ⟨0, by rw [heq1, Real.log_one, zero_div, Rat.cast_zero]⟩
    · rw [hH2_eq] at hgt1 ⊢
      exact exists_rat_log_stdPart_double_of_one_lt B hb hval hg hgb hgt1
  have hH_pow : ∀ t : ℝ, 0 < t → H t = t ^ (q : ℝ) := fun t ht ↦ by
    rw [eq_rpow_of_mul_mono_or_anti hH_pos hH_mul hH_mono ht, hq]
  -- Step 3: `φ(x) := (g x) ^ k / x ^ m` has `stdPart (φ(t*b)/φ(b)) = 1`, so `v(φ b) ∈ v(B)`
  let m : ℤ := q.num
  let k : ℕ := q.den
  have hk_pos : 0 < k := q.den_pos
  let φ : N → N := fun x ↦ (g x) ^ k / x ^ m
  have hφ_def : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ φ (v 0)) :=
    definableFun_div_unary (g₁ := fun x ↦ (g x) ^ k) (g₂ := fun x ↦ x ^ m) B
      (definableFun_pow_unary B hg k)
      (definableFun_zpow_unary (g := id) B (Set.DefinableFun.proj (realExpansion F) (i := 0)) m)
  have hφb_pos : 0 < φ b := div_pos (pow_pos hgb k) (zpow_pos hb m)
  have hφ_std1 : ∀ t : ℝ, 0 < t →
      stdPart F (φ (realEmbed F N t * b) / φ b) = 1 := by
    intro t ht
    have htN_pos : (0 : N) < realEmbed F N t := (realEmbed_pos_iff (F := F) (N := N)).mpr ht
    have hdecomp : φ (realEmbed F N t * b) / φ b =
        (g (realEmbed F N t * b) / g b) ^ k * (realEmbed F N (t ^ (-m))) := by
      dsimp only [φ]
      rw [mul_zpow, map_zpow₀, zpow_neg]
      have hgb_ne : (g b) ^ k ≠ 0 := (pow_pos hgb k).ne'
      have hbm_ne : b ^ m ≠ 0 := (zpow_pos hb m).ne'
      have htm_ne : (realEmbed F N t) ^ m ≠ 0 := (zpow_pos htN_pos m).ne'
      rw [div_pow]
      field_simp [hgb_ne, hbm_ne, htm_ne]
    have hpow_std : ∀ n : ℕ,
        stdPart F ((g (realEmbed F N t * b) / g b) ^ n) = (H t) ^ n := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, pow_zero]
        simpa only [map_one] using stdPart_realEmbed (F := F) (N := N) 1
      | succ n ih =>
        have hfin_n : isFiniteVal ((g (realEmbed F N t * b) / g b) ^ n) :=
          ((hunit t ht).pow n).isFiniteVal
        rw [pow_succ, pow_succ, stdPart_mul hfin_n (hunit t ht).isFiniteVal
          ((hunit t ht).pow n).pos.le (hunit t ht).pos.le, ih]
    rw [hdecomp, stdPart_mul ((hunit t ht).pow k).isFiniteVal
      (isFiniteVal_realEmbed (F := F) (N := N) (t ^ (-m)))
      ((hunit t ht).pow k).pos.le
      ((realEmbed_pos_iff (F := F) (N := N)).mpr (zpow_pos ht _)).le,
      hpow_std k, stdPart_realEmbed, hH_pow t ht]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_intCast, ← Real.rpow_add ht]
    have hexp0 : (q : ℝ) * (k : ℝ) + (-m : ℤ) = 0 := by
      rw [Rat.cast_def]
      have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
      dsimp only [m, k]
      push_cast
      field_simp [hk_ne]
      ring
    rw [hexp0, Real.rpow_zero]
  have hex_a : ∃ a ∈ (B : Set N), 0 < a ∧ isPosUnitVal (φ b / a) := by
    classical
    by_contra hno
    push Not at hno
    let y : N := φ b
    have hyB : y ∉ (B : Set N) := fun hyB ↦
      hno y hyB hφb_pos (by
        change isPosUnitVal (φ b / φ b)
        rw [div_self hφb_pos.ne']
        exact isPosUnitVal_one)
    obtain ⟨I, _, hbI, _, hI_def, _, hI_mono⟩ :=
      exists_open_interval_constOrStrictMono_of_definableFun B hbB hφ_def
    have hex_snoc : ∀ {d : ℕ} {Q : Set (Fin (d + 1) → N)},
        (B : Set N).Definable (realExpansion F) Q →
        (B : Set N).Definable (realExpansion F)
          {w : Fin d → N | ∃ z : N, Fin.snoc w z ∈ Q} := by
      intro d Q hQ
      have hmap : (B : Set N).DefinableMap (realExpansion F)
          (fun v : Fin d ⊕ Fin 1 → N ↦
            Fin.snoc (fun i : Fin d ↦ v (Sum.inl i)) (v (Sum.inr 0))) := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using Set.DefinableFun.proj (realExpansion F) (i := Sum.inr (0 : Fin 1))
        · simpa using Set.DefinableFun.proj (realExpansion F) (i := Sum.inl j)
      convert (hQ.preimage_map hmap).exists_of_finite using 1
      ext w
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨fun _ ↦ z, hz⟩, fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩⟩
    have hJ_def : (B : Set N).Definable₁ (realExpansion F) (φ '' I) := by
      have hQ : (B : Set N).Definable (realExpansion F)
          {w : Fin 2 → N | w 1 ∈ I ∧ φ (w 1) = w 0} := by
        have hI1 : (B : Set N).Definable (realExpansion F) {w : Fin 2 → N | w 1 ∈ I} :=
          hI_def.preimage_map (F := fun w : Fin 2 → N ↦ ![w 1]) fun j ↦ by
            fin_cases j; exact Set.DefinableFun.proj (realExpansion F) (i := (1 : Fin 2))
        have hφ1 : (B : Set N).DefinableFun (realExpansion F) (fun w : Fin 2 → N ↦ φ (w 1)) :=
          hφ_def.comp (g := fun w : Fin 2 → N ↦ ![w 1]) fun j ↦ by
            fin_cases j; exact Set.DefinableFun.proj (realExpansion F) (i := (1 : Fin 2))
        exact hI1.inter
          (hφ1.ofPred_eq (Set.DefinableFun.proj (realExpansion F) (i := (0 : Fin 2))))
      rw [Set.Definable₁]
      convert hex_snoc hQ using 1
      ext w
      simp [Fin.snoc]
    -- `φ` cannot be constant on `I` (else `y ∈ dcl B = B`)
    have hnot_const : ¬ ∃ c₀ : N, ∀ x ∈ I, φ x = c₀ := by
      rintro ⟨c₀, hc₀⟩
      have heqJ : φ '' I = {y} := by
        ext z
        simp only [mem_image, mem_singleton_iff]
        refine ⟨fun ⟨x, hxI, hxz⟩ ↦ hxz ▸ (hc₀ x hxI).trans (hc₀ b hbI).symm,
          fun hz ↦ ⟨b, hbI, hz.symm⟩⟩
      rw [heqJ] at hJ_def
      apply hyB
      rw [← B.dcl_eq, mem_dcl_iff]
      exact hJ_def
    have hinj : Set.InjOn φ I := by
      rcases hI_mono with hc | hinc | hdec
      · exact absurd hc hnot_const
      · exact hinc.injOn
      · exact hdec.injOn
    have h2y_mem : 2 * y ∈ φ '' I :=
      mem_Icc_realEmbed_of_definable₁ B hφb_pos hno hJ_def ⟨b, hbI, rfl⟩
        one_pos le_rfl (by norm_num : (1 : ℝ) ≤ 2) (2 * y)
        (by rw [map_one, one_mul]; linarith) (by rw [map_ofNat])
    -- Define the `B`-definable local inverse `φ_inv` on `φ '' I` (0 outside)
    let φ_inv : N → N := fun z ↦
      if h : ∃ x ∈ I, φ x = z then Classical.choose h else 0
    have hφ_inv_spec : ∀ z ∈ φ '' I, φ_inv z ∈ I ∧ φ (φ_inv z) = z := fun z hz ↦ by
      dsimp only [φ_inv]
      have hz' : ∃ x ∈ I, φ x = z := hz
      rw [dite_eq_left_of_eq_true (eq_true hz')]
      exact Classical.choose_spec hz'
    have hφ_inv_left : ∀ x ∈ I, φ_inv (φ x) = x := fun x hxI ↦ by
      have ⟨hmem, heq⟩ := hφ_inv_spec (φ x) ⟨x, hxI, rfl⟩
      exact hinj hmem hxI heq
    have hφ_inv_def : (B : Set N).DefinableFun (realExpansion F)
        (fun v : Fin 1 → N ↦ φ_inv (v 0)) := by
      rw [← definable₂_graph_iff_definableFun, Set.Definable₂]
      have h0B : (0 : N) ∈ (B : Set N) := by
        simpa only [map_zero] using realEmbed_mem_elementarySubstructure (F := F) B 0
      have hI1 : (B : Set N).Definable (realExpansion F) {w : Fin 2 → N | w 1 ∈ I} :=
        hI_def.preimage_map (F := fun w : Fin 2 → N ↦ ![w 1]) fun j ↦ by
          fin_cases j; exact Set.DefinableFun.proj (realExpansion F) (i := (1 : Fin 2))
      have hφ1 : (B : Set N).DefinableFun (realExpansion F) (fun w : Fin 2 → N ↦ φ (w 1)) :=
        hφ_def.comp (g := fun w : Fin 2 → N ↦ ![w 1]) fun j ↦ by
          fin_cases j; exact Set.DefinableFun.proj (realExpansion F) (i := (1 : Fin 2))
      have hJ0 : (B : Set N).Definable (realExpansion F) {w : Fin 2 → N | w 0 ∈ φ '' I} :=
        hJ_def.preimage_map (F := fun w : Fin 2 → N ↦ ![w 0]) fun j ↦ by
          fin_cases j; exact Set.DefinableFun.proj (realExpansion F) (i := (0 : Fin 2))
      have hw10 : (B : Set N).Definable (realExpansion F) {w : Fin 2 → N | w 1 = 0} :=
        (Set.DefinableFun.proj (realExpansion F) (i := (1 : Fin 2))).ofPred_eq
          ((realExpansion F).definableFun_const (Fin 2) h0B)
      convert (hI1.inter (hφ1.ofPred_eq (Set.DefinableFun.proj _ (i := (0 : Fin 2))))).union
          (hJ0.compl.inter hw10) using 1
      ext w
      simp only [Function.graph, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
      by_cases hw0 : w 0 ∈ φ '' I
      · simp only [hw0, not_true_eq_false, false_and, or_false]
        refine ⟨fun heq ↦ ?_, fun ⟨hw1I, hφw1⟩ ↦ ?_⟩
        · rw [← heq]; exact hφ_inv_spec (w 0) hw0
        · rw [← hφw1, hφ_inv_left (w 1) hw1I]
      · simp only [hw0, not_false_eq_true, true_and]
        have hnone : ¬ (w 1 ∈ I ∧ φ (w 1) = w 0) := fun ⟨h1, h2⟩ ↦ hw0 ⟨w 1, h1, h2⟩
        simp only [hnone, false_or]
        have hzero : φ_inv (w 0) = 0 :=
          dite_eq_right_of_eq_false (eq_false (show ¬ ∃ x ∈ I, φ x = w 0 from hw0))
        rw [hzero, eq_comm]
    -- Apply Step 1 to `φ_inv` at `y`!
    have hφ_inv_y : φ_inv y = b := hφ_inv_left b hbI
    have hunit_inv : isPosUnitVal (φ_inv (2 * y) / b) := by
      have h := isPosUnitVal_div_double (g := φ_inv) B hφb_pos hno hφ_inv_def
        (by rw [hφ_inv_y]; exact hb)
      rwa [hφ_inv_y] at h
    rcases hunit_inv with ⟨n, hn, hlo, hhi⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlo_x : realEmbed F N (n : ℝ)⁻¹ * b ≤ φ_inv (2 * y) := by
      rw [map_inv₀, map_natCast]
      exact (le_div_iff₀ hb).mp hlo
    have hhi_x : φ_inv (2 * y) ≤ realEmbed F N (n : ℝ) * b := by
      rw [map_natCast]
      exact (div_le_iff₀ hb).mp hhi
    have hI_all : ∀ s : ℝ, 0 < s → realEmbed F N s * b ∈ I := fun s hs ↦
      mem_Icc_realEmbed_of_definable₁ B hb hval hI_def hbI
        (lt_min hs one_pos) (min_le_right s 1) (le_max_right s 1) (realEmbed F N s * b)
        (mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) (min_le_left s 1)) hb.le)
        (mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) (le_max_left s 1)) hb.le)
    have h2y_I : φ_inv (2 * y) ∈ I := (hφ_inv_spec (2 * y) h2y_mem).1
    have hφ_2y : φ (φ_inv (2 * y)) = 2 * y := (hφ_inv_spec (2 * y) h2y_mem).2
    have hfin_2 : isFiniteVal ((2 : N)) :=
      ⟨2, by rw [abs_of_pos (by norm_num : (0 : N) < 2)]; norm_cast⟩
    have hstd_2 : stdPart F (2 : N) = 2 := by
      simpa only [map_ofNat] using stdPart_realEmbed (F := F) (N := N) 2
    have hfin_scale :
        ∀ s : ℝ, 0 < s → isFiniteVal (φ (realEmbed F N s * b) / φ b) := fun s hs ↦ by
      have hsN : (0 : N) < realEmbed F N s := (realEmbed_pos_iff (F := F) (N := N)).mpr hs
      have hdecomp : φ (realEmbed F N s * b) / φ b =
          (g (realEmbed F N s * b) / g b) ^ k * realEmbed F N (s ^ (-m)) := by
        dsimp only [φ]
        rw [mul_zpow, map_zpow₀, zpow_neg, div_pow]
        have hgb_ne : (g b) ^ k ≠ 0 := (pow_pos hgb k).ne'
        have hbm_ne : b ^ m ≠ 0 := (zpow_pos hb m).ne'
        have hsm_ne : (realEmbed F N s) ^ m ≠ 0 := (zpow_pos hsN m).ne'
        field_simp [hgb_ne, hbm_ne, hsm_ne]
      rw [hdecomp]
      exact ((hunit s hs).pow k).isFiniteVal.mul (isFiniteVal_realEmbed (F := F) (N := N) _)
    have h2_div : φ (φ_inv (2 * y)) / φ b = 2 := by
      rw [hφ_2y]; dsimp only [y]; rw [mul_div_cancel_right₀ _ hφb_pos.ne']
    rcases hI_mono with hc | hinc | hdec
    · exact absurd hc hnot_const
    · have hle : (2 : N) ≤ φ (realEmbed F N (n : ℝ) * b) / φ b := by
        rw [← h2_div]
        exact div_le_div_of_nonneg_right
          (hinc.monotoneOn h2y_I (hI_all (n : ℝ) hn_pos) hhi_x) hφb_pos.le
      have hstd := stdPart_mono (F := F) hfin_2 (hfin_scale (n : ℝ) hn_pos) hle
      rw [hstd_2, hφ_std1 (n : ℝ) hn_pos] at hstd
      linarith
    · have hle : (2 : N) ≤ φ (realEmbed F N (n : ℝ)⁻¹ * b) / φ b := by
        rw [← h2_div]
        exact div_le_div_of_nonneg_right
          (hdec.antitoneOn (hI_all (n : ℝ)⁻¹ (inv_pos.mpr hn_pos)) h2y_I hlo_x) hφb_pos.le
      have hstd := stdPart_mono (F := F) hfin_2 (hfin_scale (n : ℝ)⁻¹ (inv_pos.mpr hn_pos)) hle
      rw [hstd_2, hφ_std1 (n : ℝ)⁻¹ (inv_pos.mpr hn_pos)] at hstd
      linarith
  obtain ⟨a, haB, ha0, hunit_a⟩ := hex_a
  refine ⟨a, haB, ha0, m, k, hk_pos, ?_⟩
  have heq : (g b) ^ k / (a * b ^ m) = φ b / a := by
    dsimp only [φ]
    rw [div_div, mul_comm (b ^ m) a]
  rwa [heq]

end ValuationTheorem

end Real
