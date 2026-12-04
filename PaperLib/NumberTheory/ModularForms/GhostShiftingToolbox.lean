module

public import PaperLib.NumberTheory.ModularForms.GhostPolygonVertices

/-!
# Ghost Vertex Subdomains, Berkovich Slope Gaps, and Near-Steinberg Shifting

This module formalizes the rigid-analytic vertex subdomains `Vtx_n` and `Vtx_n^δ`, Berkovich
residue-field vertex transfer and uniform slope-gap lower bounds, and the near-Steinberg shifting
toolbox on `\overline{nS}_{w_⋆, k_α}`.

## Main Definitions and Results

* `ModularForm.GhostSeries.vtxSubdomain` and `vtxClosedSubdomain`: open vertex locus outside all
  near-Steinberg intervals and its closed `δ`-exhaustion
  (`iUnion_vtxClosedSubdomain_eq_vtxSubdomain`).
* `ModularForm.GhostSeries.berkovich_isGhostPolygonVertex_of_mem_vtx` and
  `berkovich_exists_pos_slope_gap_on_vtx`: Berkovich residue-field vertex transfer and uniform
  compactness slope-gap lower bound.
* `ModularForm.GhostSeries.ghostExp_eq_half_new_sub_abs`,
  `padicNormAddVal_ghostHatFactor_pair_eval`, `isGhostDeltaVertex_nearSteinbergRadius`,
  `ghostDelta_add_mul_val_ge_of_nearSteinberg`, and `ghostShifting_differs_by_linear`:
  punctured valuation identities and affine-linear shifting on `\overline{nS}_{w_⋆, k_α}`.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace ModularForm.GhostSeries

/-! ### 1. Vertex subdomains, `δ`-exhaustions, and Berkovich compactness -/

/-- Rigid-analytic vertex locus `Vtx_n^{(ε)} ⊆ {w_⋆ ∈ K | ‖w_⋆‖ < 1}` where `n` avoids every
near-Steinberg open interval `nS_{w_⋆, k}`. -/
def vtxSubdomain (p : ℕ) [Fact p.Prime] (a s : ℕ) (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (n : ℕ) : Set K :=
  {w_star : K |
    ‖w_star‖ < 1 ∧ ∀ k_bullet : ℕ, (n : ℝ) ∉ nearSteinbergInterval p a s w_star k_bullet}

@[simp]
theorem mem_vtxSubdomain_iff (p : ℕ) [Fact p.Prime] (a s : ℕ) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (n : ℕ) (w_star : K) :
    w_star ∈ vtxSubdomain p a s K n ↔
      ‖w_star‖ < 1 ∧ ∀ k_bullet : ℕ, (n : ℝ) ∉ nearSteinbergInterval p a s w_star k_bullet :=
  Iff.rfl

/-- Convexity of `\underline{Δ}_k` implies monotonicity of `ghostDeltaIncrement p a s k_bullet L`
for `1 ≤ L₁ ≤ L₂` with `2 * L₂ ≤ d_k^new`. -/
theorem ghostDeltaIncrement_mono {p : ℕ} [Fact p.Prime] (a s k_bullet : ℕ) {L₁ L₂ : ℕ}
    (h1 : 1 ≤ L₁) (h12 : L₁ ≤ L₂) (h2 : 2 * (L₂ : ℤ) ≤ newClassicalRank p a s k_bullet) :
    ghostDeltaIncrement p a s k_bullet L₁ ≤ ghostDeltaIncrement p a s k_bullet L₂ := by
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hL2_max : L₂ ≤ L_max := by dsimp [L_max]; omega
  have hconv := TauCeti.isConvexSeq_lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
  obtain ⟨_, htwo⟩ := TauCeti.isConvexSeq_iff_two_mul_le.mp hconv
  have hstep : ∀ r : ℕ, 1 ≤ r → r + 1 ≤ L_max →
      ghostDeltaIncrement p a s k_bullet r ≤ ghostDeltaIncrement p a s k_bullet (r + 1) := by
    intro r hr1 hr_max
    rw [ghostDeltaIncrement_eq, ghostDeltaIncrement_eq, ghostDelta_eq, ghostDelta_eq,
      ghostDelta_eq, ghostDelta_eq, ghostDeltaSeq_eq]
    dsimp only
    set m : ℕ := L_max + r - 1
    have hi0 : ((L_max : ℤ) + ((r : ℤ) - 1)).toNat = m := by dsimp [m]; omega
    have hi1 : ((L_max : ℤ) + (r : ℤ)).toNat = m + 1 := by dsimp [m]; omega
    have hi2 : ((L_max : ℤ) + ((r + 1 : ℕ) : ℤ) - 1).toNat = m + 1 := by dsimp [m]; omega
    have hi2' : ((L_max : ℤ) + (((r + 1 : ℕ) : ℤ) - 1)).toNat = m + 1 := by dsimp [m]; omega
    have hi3 : ((L_max : ℤ) + ((r + 1 : ℕ) : ℤ)).toNat = m + 2 := by dsimp [m]; omega
    have hm0_ne : TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet) m ≠ ⊤ := by
      rw [← ghostDeltaSeq_eq]
      exact ghostDeltaSeq_ne_top (by dsimp [m, L_max] at hr_max ⊢; omega)
    have hm2_ne :
        TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet) (m + 2) ≠ ⊤ := by
      rw [← ghostDeltaSeq_eq]
      exact ghostDeltaSeq_ne_top (by dsimp [m, L_max] at hr_max ⊢; omega)
    have hmid := htwo m hm0_ne hm2_ne
    change (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
          (((L_max : ℤ) + (r : ℤ)).toNat)).untop₀ -
        (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
          (((L_max : ℤ) + ((r : ℤ) - 1)).toNat)).untop₀ ≤
      (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
          (((L_max : ℤ) + ((r + 1 : ℕ) : ℤ)).toNat)).untop₀ -
        (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
          (((L_max : ℤ) + (((r + 1 : ℕ) : ℤ) - 1)).toNat)).untop₀
    rw [hi0, hi1, hi2', hi3]
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h2
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hst := hstep (L₁ + d) (by omega) (by omega)
    simpa [Nat.add_assoc] using ih'.trans hst

/-- Ghost multiplicity exact formula when `ghostExp p a s n k_bullet ≠ 0`:
`1 ≤ n`, `m_n(k) = d_k^new / 2 - |n - d_k^Iw / 2|`, and `2 |n - d_k^Iw / 2| + 2 ≤ d_k^new`. -/
theorem ghostExp_eq_half_new_sub_abs {p a s n k_bullet : ℕ}
    (hexp : ghostExp p a s n k_bullet ≠ 0) :
    1 ≤ n ∧
      (ghostExp p a s n k_bullet : ℤ) =
        newClassicalRank p a s k_bullet / 2 -
          |(n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ∧
      2 * |(n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| + 2 ≤
        newClassicalRank p a s k_bullet := by
  rw [ghostExp_eq] at hexp ⊢
  by_cases hn0 : n = 0
  · simp [hn0] at hexp
  simp only [hn0, ↓reduceIte] at hexp ⊢
  set d_ur := unramifiedClassicalRank p a s k_bullet
  set c : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  have hnew : newClassicalRank p a s k_bullet = 2 * (c - d_ur) := by
    rw [newClassicalRank_eq]; dsimp [c, d_ur]; ring
  have hhalf : newClassicalRank p a s k_bullet / 2 = c - d_ur := by
    rw [hnew, mul_comm, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  by_cases hcond : d_ur < (n : ℤ) ∧ (n : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s - d_ur
  · rw [ite_eq_left hcond]
    have hhi : 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s - d_ur = 2 * c - d_ur := by
      dsimp [c]; ring
    rw [hhi] at hcond ⊢
    refine ⟨by omega, ?_, ?_⟩
    · rw [hhalf]
      rcases le_total (n : ℤ) c with hle | hge
      · rw [abs_of_nonpos (by omega), min_eq_left (by omega)]
        omega
      · rw [abs_of_nonneg (by omega), min_eq_right (by omega)]
        omega
    · rw [hnew]
      rcases le_total (n : ℤ) c with hle | hge
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
  · simp [hcond] at hexp

/-- Single-threshold characterization of `(n : ℝ) ∈ nearSteinbergInterval p a s w_star k_bullet`
for `1 ≤ n` in terms of `ghostExp p a s n k_bullet ≠ 0` and the increment at
`|n - d_k^Iw / 2| + 1`. -/
theorem mem_nearSteinbergInterval_nat_iff_increment {p : ℕ} [Fact p.Prime] (a s : ℕ) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) (k_bullet : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ∈ nearSteinbergInterval p a s w_star k_bullet) ↔
      ghostExp p a s n k_bullet ≠ 0 ∧
        (w_star =
            algebraMap ℚ_[p] K
              ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) ∨
          ghostDeltaIncrement p a s k_bullet
              (Int.natAbs ((n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)) + 1) ≤
            (padicNormAddVal p K
              (w_star -
                algebraMap ℚ_[p] K
                  ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) := by
  rw [mem_nearSteinbergInterval_nat_iff]
  set c : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  set L₀ : ℕ := Int.natAbs ((n : ℤ) - c) + 1
  have hL0_z : (L₀ : ℤ) = |(n : ℤ) - c| + 1 := by
    dsimp [L₀]; push_cast; rfl
  constructor
  · rintro ⟨L, _, h2L, habs, hval⟩
    have hL0_le : L₀ ≤ L := by omega
    have h2L0 : 2 * (L₀ : ℤ) ≤ newClassicalRank p a s k_bullet := by omega
    have hexp_ne : ghostExp p a s n k_bullet ≠ 0 := by
      rw [ghostExp_eq]
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      have hnew := newClassicalRank_eq p a s k_bullet
      have hcond : unramifiedClassicalRank p a s k_bullet < (n : ℤ) ∧
          (n : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k_bullet := by
        rcases le_total (n : ℤ) c with hle | hge
        · have : |(n : ℤ) - c| = c - (n : ℤ) := by rw [abs_of_nonpos (by omega)]; ring
          dsimp [c] at this habs ⊢; omega
        · have : |(n : ℤ) - c| = (n : ℤ) - c := abs_of_nonneg (by omega)
          dsimp [c] at this habs ⊢; omega
      rw [ite_eq_left hcond]
      omega
    refine ⟨hexp_ne, ?_⟩
    rcases hval with rfl | hinc
    · exact Or.inl rfl
    · exact Or.inr ((ghostDeltaIncrement_mono a s k_bullet (by dsimp [L₀]; omega) hL0_le h2L).trans
        hinc)
  · rintro ⟨hexp_ne, hval⟩
    obtain ⟨_, _, h2abs⟩ := ghostExp_eq_half_new_sub_abs hexp_ne
    have hnew := newClassicalRank_eq p a s k_bullet
    refine ⟨L₀, by dsimp [L₀]; omega, by dsimp [c] at hL0_z; omega, by omega, hval⟩

/-- Vertex characterization of `vtxSubdomain`: for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and
`1 ≤ n`, `w_star ∈ vtxSubdomain p a s K n` iff `‖w_star‖ < 1` and `IsGhostPolygonVertex`. -/
theorem mem_vtxSubdomain_iff_isGhostPolygonVertex {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {n : ℕ} (hn : 1 ≤ n) (w_star : K) :
    w_star ∈ vtxSubdomain p a s K n ↔ ‖w_star‖ < 1 ∧ IsGhostPolygonVertex p a s w_star n := by
  rw [mem_vtxSubdomain_iff]
  constructor
  · rintro ⟨hw, hnot⟩
    rw [(ltxz_ghost_near_steinberg_vertices p hp ha1 ha2 hs hw).2.1 n hn]
    exact ⟨hw, fun ⟨kb, hkb⟩ ↦ hnot kb hkb⟩
  · rintro ⟨hw, hvtx⟩
    rw [(ltxz_ghost_near_steinberg_vertices p hp ha1 ha2 hs hw).2.1 n hn] at hvtx
    exact ⟨hw, fun kb hkb ↦ hvtx ⟨kb, hkb⟩⟩

/-- Closed `δ`-subdomain `Vtx_n^{(ε), δ}` cut out by `‖w_⋆‖ ≤ p^{-δ}` and finitely many complement
disk inequalities `v_p(w_⋆ - w_k) ≤ Δ_{k, |n - d_k^Iw / 2| + 1} - Δ_{k, |n - d_k^Iw / 2|} - δ`
whenever `m_n(k) ≠ 0`. -/
def vtxClosedSubdomain (p : ℕ) [Fact p.Prime] (a s : ℕ) (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (n : ℕ) (δ : ℝ) : Set K :=
  {w_star : K | ‖w_star‖ ≤ (p : ℝ) ^ (-δ) ∧
    ∀ k_bullet : ℕ, ghostExp p a s n k_bullet ≠ 0 →
      padicNormAddVal p K
          (w_star -
            algebraMap ℚ_[p] K
              ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])) ≤
        ((ghostDeltaIncrement p a s k_bullet
            (Int.natAbs ((n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)) + 1) - δ : ℝ) :
          WithTop ℝ)}

@[simp]
theorem mem_vtxClosedSubdomain_iff (p : ℕ) [Fact p.Prime] (a s : ℕ) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (n : ℕ) (δ : ℝ) (w_star : K) :
    w_star ∈ vtxClosedSubdomain p a s K n δ ↔
      ‖w_star‖ ≤ (p : ℝ) ^ (-δ) ∧
        ∀ k_bullet : ℕ, ghostExp p a s n k_bullet ≠ 0 →
          padicNormAddVal p K
              (w_star -
                algebraMap ℚ_[p] K
                  ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])) ≤
            ((ghostDeltaIncrement p a s k_bullet
                (Int.natAbs ((n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)) + 1) - δ : ℝ) :
              WithTop ℝ) :=
  Iff.rfl

/-- Rational `δ`-exhaustion `⋃_{q ∈ ℚ_{> 0}} Vtx_n^q = Vtx_n` (`main.tex:1895`). -/
theorem iUnion_vtxClosedSubdomain_eq_vtxSubdomain {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] {n : ℕ} (hn : 1 ≤ n) :
    (⋃ q : {q : ℚ // 0 < q}, vtxClosedSubdomain p a s K n (q.1 : ℝ)) =
      vtxSubdomain p a s K n := by
  classical
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  ext w_star
  rw [Set.mem_iUnion, mem_vtxSubdomain_iff]
  constructor
  · rintro ⟨⟨q, hq_pos⟩, hmem⟩
    rw [mem_vtxClosedSubdomain_iff] at hmem
    have hqr_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hpow_lt1 : (p : ℝ) ^ (-(q : ℝ)) < 1 := by
      rw [← Real.rpow_zero (p : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
    refine ⟨hmem.1.trans_lt hpow_lt1, fun kb hns ↦ ?_⟩
    rw [mem_nearSteinbergInterval_nat_iff_increment a s w_star kb hn] at hns
    have hle := hmem.2 kb hns.1
    set diff_k := w_star -
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])
    rcases hns.2 with heq | hinc
    · have h0 : diff_k = 0 := sub_eq_zero.mpr heq
      rw [h0, AddValuation.map_zero] at hle
      exact WithTop.not_top_le_coe _ hle
    · have hne : diff_k ≠ 0 := by
        intro h0
        rw [h0, AddValuation.map_zero] at hle
        exact WithTop.not_top_le_coe _ hle
      rw [padicNormAddVal_apply_of_ne_zero hne, WithTop.coe_le_coe] at hle
      rw [padicNormAddVal_apply_of_ne_zero hne, WithTop.untop₀_coe] at hinc
      linarith
  · rintro ⟨hw_lt1, hnot_ns⟩
    let δ₀ : ℝ :=
      if hw0 : w_star = 0 then 1 else -Real.log ‖w_star‖ / Real.log (p : ℝ)
    have hδ₀_pos : 0 < δ₀ := by
      dsimp [δ₀]
      split_ifs with hw0
      · exact zero_lt_one
      · exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hw0) hw_lt1)) hlogp
    have hw_le_δ₀ : ∀ δ : ℝ, δ ≤ δ₀ → ‖w_star‖ ≤ (p : ℝ) ^ (-δ) := by
      intro δ hδ
      by_cases hw0 : w_star = 0
      · rw [hw0, norm_zero]
        exact (Real.rpow_pos_of_pos hp0 (-δ)).le
      · have hδ₀_eq : δ₀ = -Real.log ‖w_star‖ / Real.log (p : ℝ) := dite_eq_right hw0
        have hw_rpow : ‖w_star‖ = (p : ℝ) ^ (-δ₀) := by
          have hw_pos : 0 < ‖w_star‖ := norm_pos_iff.mpr hw0
          rw [Real.rpow_def_of_pos hp0, hδ₀_eq]
          have hmul : Real.log (p : ℝ) * (-(-Real.log ‖w_star‖ / Real.log (p : ℝ))) =
              Real.log ‖w_star‖ := by
            field_simp [hlogp.ne']
          rw [hmul, Real.exp_log hw_pos]
        rw [hw_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    let S_supp : Finset ℕ :=
      (Finset.range (ghostSupportBound p n)).filter fun kb ↦ ghostExp p a s n kb ≠ 0
    let gapFun : ℕ → ℝ := fun kb ↦
      ghostDeltaIncrement p a s kb
          (Int.natAbs ((n : ℤ) - ((kb : ℤ) + 1 - deltaShift p a s)) + 1) -
        (padicNormAddVal p K
          (w_star -
            algebraMap ℚ_[p] K
              ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀
    have hgap_pos : ∀ kb ∈ S_supp,
        w_star ≠
          algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) ∧
        0 < gapFun kb := by
      intro kb hkb
      have hexp := (Finset.mem_filter.mp hkb).2
      have hnot := hnot_ns kb
      rw [mem_nearSteinbergInterval_nat_iff_increment a s w_star kb hn] at hnot
      push Not at hnot
      obtain ⟨hne, hlt⟩ := hnot hexp
      exact ⟨hne, sub_pos.mpr hlt⟩
    let δ_target : ℝ := S_supp.fold min δ₀ gapFun
    have hδ_target_pos : 0 < δ_target := by
      dsimp [δ_target]
      suffices ∀ T : Finset ℕ, (∀ kb ∈ T, 0 < gapFun kb) → 0 < T.fold min δ₀ gapFun by
        exact this S_supp fun kb hkb ↦ (hgap_pos kb hkb).2
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simpa using hδ₀_pos
      | @insert k T hkT ih =>
        intro hpos_ins
        rw [Finset.fold_insert hkT]
        exact lt_min (hpos_ins k (Finset.mem_insert_self k T))
          (ih fun m hm ↦ hpos_ins m (Finset.mem_insert_of_mem hm))
    have hfold_le : δ_target ≤ δ₀ ∧ ∀ kb ∈ S_supp, δ_target ≤ gapFun kb := by
      dsimp [δ_target]
      suffices ∀ T : Finset ℕ, T.fold min δ₀ gapFun ≤ δ₀ ∧
          ∀ kb ∈ T, T.fold min δ₀ gapFun ≤ gapFun kb by
        exact this S_supp
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert k T hkT ih =>
        rw [Finset.fold_insert hkT]
        refine ⟨(min_le_right _ _).trans ih.1, fun kb hkb ↦ ?_⟩
        rcases Finset.mem_insert.mp hkb with rfl | hmemT
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih.2 kb hmemT)
    obtain ⟨q, hq_gt0, hq_lt⟩ := exists_rat_btwn hδ_target_pos
    have hq_pos : 0 < q := by exact_mod_cast hq_gt0
    refine ⟨⟨q, hq_pos⟩, ?_⟩
    rw [mem_vtxClosedSubdomain_iff]
    refine ⟨hw_le_δ₀ (q : ℝ) (hq_lt.le.trans hfold_le.1), fun kb hexp ↦ ?_⟩
    have hkb_lt : kb < ghostSupportBound p n := by
      by_contra hge
      exact hexp (ghostExp_eq_zero_of_ge_bound hp ha hs (Nat.le_of_not_lt hge))
    have hkb_mem : kb ∈ S_supp := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb_lt, hexp⟩
    obtain ⟨hne_w, _⟩ := hgap_pos kb hkb_mem
    have hne_sub : w_star -
        algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      sub_ne_zero.mpr hne_w
    have hq_le_gap : (q : ℝ) ≤ gapFun kb := hq_lt.le.trans (hfold_le.2 kb hkb_mem)
    dsimp [gapFun] at hq_le_gap
    rw [padicNormAddVal_apply_of_ne_zero hne_sub, WithTop.untop₀_coe] at hq_le_gap
    rw [padicNormAddVal_apply_of_ne_zero hne_sub, WithTop.coe_le_coe]
    linarith

/-- **Berkovich residue-field vertex transfer** (`C:Berkovich argument (1)`): over any seminormed
`ℚ_[p]`-algebra `A` with `‖1‖ = 1` and `w : A`, if `z : BerkovichSpectrum A` maps `w` into
`vtxSubdomain p a s z.toBerkovichSeminorm.ResidueField n` (`1 ≤ n`), then `(n, v_p^{(z)}(g_n(w)))`
is a strict vertex of `z.newtonPolygon p (evalGhostSeries ... w)`. -/
theorem berkovich_isGhostPolygonVertex_of_mem_vtx {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {A : Type*} [SeminormedCommRing A]
    [NormOneClass A] [NormedAlgebra ℚ_[p] A] (w : A) (z : BerkovichSpectrum A) {n : ℕ}
    (hn : 1 ≤ n)
    (hz : z.toBerkovichSeminorm.residueFieldHom w ∈
      vtxSubdomain p a s z.toBerkovichSeminorm.ResidueField n) :
    let F := evalGhostSeries p a s ((algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] ℚ_[p])) w
    z.newtonPolygon p F (n - 1) ≠ ⊤ ∧
      z.newtonPolygon p F (n + 1) ≠ ⊤ ∧
      TauCeti.unitSlope (z.newtonPolygon p F) (n - 1) <
        TauCeti.unitSlope (z.newtonPolygon p F) n ∧
      z.newtonPolygon p F n = z.toBerkovichSeminorm.padicAddValuation p (F.coeff n) := by
  intro F
  set Kz := z.toBerkovichSeminorm.ResidueField
  set φ : A →+* Kz := z.toBerkovichSeminorm.residueFieldHom
  have hmap_F : PowerSeries.map φ F =
      evalGhostSeries p a s ((algebraMap ℚ_[p] Kz).comp (algebraMap ℤ_[p] ℚ_[p])) (φ w) := by
    ext m
    rw [PowerSeries.coeff_map, coeff_evalGhostSeries, coeff_evalGhostSeries, Polynomial.hom_eval₂]
    rfl
  have hNP_eq : z.newtonPolygon p F = ghostNewtonPolygon p a s (φ w) := by
    rw [BerkovichSpectrum.newtonPolygon_eq_map_residueField, hmap_F, ghostNewtonPolygon_eq]
  obtain ⟨_, hvtx⟩ :=
    (mem_vtxSubdomain_iff_isGhostPolygonVertex hp ha1 ha2 hs hn (φ w)).mp hz
  have htouch := ghostNewtonPolygon_eq_at_vertex hvtx
  rw [isGhostPolygonVertex_iff] at hvtx
  rw [hNP_eq]
  refine ⟨hvtx.2.1, hvtx.2.2.1, hvtx.2.2.2, ?_⟩
  rw [htouch, coeff_evalGhostSeries, ← BerkovichSeminorm.padicNormAddVal_residueFieldHom p
    z.toBerkovichSeminorm, Polynomial.hom_eval₂]
  rfl

/-- **Berkovich compactness uniform slope-gap bound** (`C:Berkovich argument (2)`): over any
ultrametric normed `ℚ_[p]`-algebra `A` with `‖1‖ = 1` and `w : A` (`‖w‖ < 1`), if every
`z : BerkovichSpectrum A` maps `w` into `vtxSubdomain` at `n ≥ 1`, then there exists `ε > 0`
bounding `unitSlope n - unitSlope (n - 1)` from below across all `z : BerkovichSpectrum A`. -/
theorem berkovich_exists_pos_slope_gap_on_vtx {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {A : Type*} [NormedCommRing A]
    [NormOneClass A] [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A] {w : A} (hw : ‖w‖ < 1)
    {n : ℕ} (hn : 1 ≤ n)
    (hvtx : ∀ z : BerkovichSpectrum A,
      z.toBerkovichSeminorm.residueFieldHom w ∈
        vtxSubdomain p a s z.toBerkovichSeminorm.ResidueField n) :
    let F := evalGhostSeries p a s ((algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] ℚ_[p])) w
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : BerkovichSpectrum A,
      ε ≤ TauCeti.unitSlope (z.newtonPolygon p F) n -
        TauCeti.unitSlope (z.newtonPolygon p F) (n - 1) := by
  intro F
  have hF0 : PowerSeries.constantCoeff F = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalGhostSeries,
      ghostCoeffPoly_zero, Polynomial.eval₂_one]
  have hF_entire : ∀ r : ℝ, 0 < r → F.IsRestricted r := fun _ hr ↦
    isRestricted_evalGhostSeries hp ha1 ha2 hs hw hr
  have hgen : ∀ m₀ : ℕ, ∃ n₁ ≥ m₀, ∃ h : ℕ → A,
      ∑ i ∈ Finset.Icc m₀ n₁, F.coeff i * h i = 1 := by
    intro m₀
    obtain ⟨N, hN_ge, P, Q, hPQ⟩ :=
      exists_isCoprime_ghostCoeffPoly (a := a) (s := s) (by omega) (by omega) hs m₀
    let ψ : Polynomial ℚ_[p] →+* A := Polynomial.eval₂RingHom (algebraMap ℚ_[p] A) w
    have hev := congrArg ψ hPQ
    simp only [map_add, map_mul, map_one] at hev
    have hmap_eval : ∀ idx : ℕ,
        ψ ((ghostCoeffPoly p a s idx).map (algebraMap ℤ_[p] ℚ_[p])) = F.coeff idx := by
      intro idx
      dsimp [ψ, F]
      rw [coeff_evalGhostSeries, Polynomial.eval₂_map]
    rw [hmap_eval m₀, hmap_eval N] at hev
    rcases eq_or_lt_of_le hN_ge with rfl | hlt
    · refine ⟨m₀, le_rfl, fun _ ↦ ψ P + ψ Q, ?_⟩
      rw [Finset.Icc_self, Finset.sum_singleton]
      linear_combination hev
    · refine ⟨N, hlt.le, fun i ↦ if i = m₀ then ψ P else if i = N then ψ Q else 0, ?_⟩
      have hsub : ({m₀, N} : Finset ℕ) ⊆ Finset.Icc m₀ N := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiN
        · exact Finset.mem_Icc.mpr ⟨le_rfl, hlt.le⟩
        · rw [Finset.mem_singleton.mp hiN]; exact Finset.mem_Icc.mpr ⟨hlt.le, le_rfl⟩
      have hsum_eq :
          (∑ i ∈ Finset.Icc m₀ N, F.coeff i *
              (if i = m₀ then ψ P else if i = N then ψ Q else 0)) =
            ∑ i ∈ ({m₀, N} : Finset ℕ), F.coeff i *
              (if i = m₀ then ψ P else if i = N then ψ Q else 0) := by
        symm
        refine Finset.sum_subset hsub fun i _ hi_not ↦ ?_
        have h1 : i ≠ m₀ := fun h ↦ hi_not (by simp [h])
        have h2 : i ≠ N := fun h ↦ hi_not (by simp [h])
        simp [h1, h2]
      rw [hsum_eq, Finset.sum_pair hlt.ne]
      simp only [↓reduceIte, hlt.ne.symm]
      linear_combination hev
  refine BerkovichSpectrum.exists_pos_le_slope_diff_of_forall_lt p hF0 hF_entire hn
    (Or.inr (hgen (n - 1))) (hgen n) (hgen (n + 1)) fun z ↦ ?_
  exact (berkovich_isGhostPolygonVertex_of_mem_vtx hp ha1 ha2 hs w z hn (hvtx z)).2.2.1

/-! ### 2. Punctured valuation identities and near-Steinberg shifting toolbox -/

private lemma padicNormAddVal_mul_untop₀ {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    (padicNormAddVal p F (x * y)).untop₀ =
      (padicNormAddVal p F x).untop₀ + (padicNormAddVal p F y).untop₀ := by
  have hv : padicNormAddVal p F (x * y) =
      padicNormAddVal p F x + padicNormAddVal p F y := AddValuation.map_mul _ x y
  rw [padicNormAddVal_apply_of_ne_zero (mul_ne_zero hx hy),
    padicNormAddVal_apply_of_ne_zero hx, padicNormAddVal_apply_of_ne_zero hy,
    ← WithTop.coe_add, WithTop.coe_eq_coe] at hv
  rw [padicNormAddVal_apply_of_ne_zero (mul_ne_zero hx hy),
    padicNormAddVal_apply_of_ne_zero hx, padicNormAddVal_apply_of_ne_zero hy,
    WithTop.untop₀_coe, WithTop.untop₀_coe, WithTop.untop₀_coe, hv]

private lemma padicNormAddVal_pow_untop₀_local {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
    [IsUltrametricDist F] {x : F} {m : ℕ} (hxm : x ^ m ≠ 0) :
    (padicNormAddVal p F (x ^ m)).untop₀ = (m : ℝ) * (padicNormAddVal p F x).untop₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ'] at hxm ⊢
    have hx : x ≠ 0 := left_ne_zero_of_mul hxm
    have hm : x ^ m ≠ 0 := right_ne_zero_of_mul hxm
    rw [padicNormAddVal_mul_untop₀ hx hm, ih hm]
    push_cast; ring

private lemma nearSteinbergRadius_spec {p : ℕ} [Fact p.Prime] {a s : ℕ} {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} {k_bullet : ℕ}
    (hL : 1 ≤ nearSteinbergRadius p a s w_star k_bullet) :
    let L := nearSteinbergRadius p a s w_star k_bullet
    let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    let w_k : K :=
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    L ≤ L_max ∧
      2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet ∧
      (w_star = w_k ∨
        ghostDeltaIncrement p a s k_bullet L ≤ (padicNormAddVal p K (w_star - w_k)).untop₀) ∧
      (∀ r : ℕ, L < r → r ≤ L_max →
        w_star ≠ w_k ∧
          (padicNormAddVal p K (w_star - w_k)).untop₀ <
            ghostDeltaIncrement p a s k_bullet r) := by
  classical
  intro L L_max w_k
  let P_pred : ℕ → Prop := fun r ↦
    w_star = w_k ∨
      ghostDeltaIncrement p a s k_bullet r ≤ (padicNormAddVal p K (w_star - w_k)).untop₀
  let S := (Finset.Icc 1 L_max).filter P_pred
  have hL_sup : nearSteinbergRadius p a s w_star k_bullet = S.sup id := by
    rw [nearSteinbergRadius_eq]; dsimp only
    congr 1; ext r; simp only [S, P_pred, w_k, @Finset.mem_filter]; rfl
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : nearSteinbergRadius p a s w_star k_bullet = 0 := by rw [hL_sup, hemp]; rfl
    omega
  obtain ⟨r_max, hr_mem, hr_eq⟩ := S.exists_mem_eq_sup hS_ne id
  have hL_eq_rm : L = r_max := by dsimp [L, id] at hr_eq ⊢; rw [hL_sup, hr_eq]
  have hL_mem : L ∈ S := hL_eq_rm ▸ hr_mem
  obtain ⟨hL_icc, hL_pred⟩ := (Finset.mem_filter.mp hL_mem).imp Finset.mem_Icc.mp id
  have h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet := by
    have := newClassicalRank_eq p a s k_bullet
    have hnn : 0 ≤ newClassicalRank p a s k_bullet := by
      by_contra hneg
      have h0 : L_max = 0 := by dsimp [L_max]; omega
      omega
    dsimp [L_max] at hL_icc; omega
  refine ⟨hL_icc.2, h2L, hL_pred, fun r hr_gt hr_le ↦ ?_⟩
  have hr_not_S : r ∉ S := by
    intro hmem
    have hle : id r ≤ S.sup id := Finset.le_sup (f := id) hmem
    dsimp [id] at hle
    rw [← hL_sup] at hle
    dsimp [L] at hr_gt; omega
  have hr_icc : r ∈ Finset.Icc 1 L_max := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
  have hnot_P : ¬ P_pred r := fun hp ↦ hr_not_S (Finset.mem_filter.mpr ⟨hr_icc, hp⟩)
  dsimp [P_pred] at hnot_P
  push Not at hnot_P
  exact hnot_P

/-- Exact valuation of the doubly-punctured ghost polynomial `g_{n, \{k, k_0\}}(w_k)` for
`k_0 ≠ k_bullet` and `n ≥ (k_bullet + 1 - δ_ε).toNat` (in particular whenever `n ≥ d_k^ur` or
`m_n(k) ≠ 0`, `L:useful facts (1)`). -/
theorem padicNormAddVal_ghostHatFactor_pair_eval {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) (n : ℕ) {k_bullet k₀ : ℕ} (hne : k₀ ≠ k_bullet) :
    let ℓ : ℤ := (n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)
    (padicNormAddVal p ℚ_[p]
      (((ghostHatFactor p a s n {k_bullet, k₀}).eval
          (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ =
      ghostDeltaPrime p a s k_bullet ℓ +
        ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (ℓ : ℝ) -
        (ghostExp p a s n k₀ : ℝ) *
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
  intro ℓ
  have hp2_ne : p ≠ 2 := by omega
  have hfac1 := ghostCoeffPoly_eq_ghostHatFactor_mul hp ha hs n {k_bullet}
  have hfac2 := ghostCoeffPoly_eq_ghostHatFactor_mul hp ha hs n {k_bullet, k₀}
  rw [Finset.prod_singleton] at hfac1
  rw [Finset.prod_pair hne.symm] at hfac2
  set P_pow : Polynomial ℤ_[p] :=
    (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k_bullet : ℤ))) ^
      ghostExp p a s n k_bullet
  have hP_ne : P_pow ≠ 0 := ((Polynomial.monic_X_sub_C _).pow _).ne_zero
  have hhat_eq : ghostHatFactor p a s n {k_bullet} =
      ghostHatFactor p a s n {k_bullet, k₀} *
        (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k₀ : ℤ))) ^
          ghostExp p a s n k₀ := by
    refine mul_right_cancel₀ hP_ne ?_
    rw [← hfac1, hfac2]
    dsimp [P_pow]
    ring
  set wk := weightPoint p (ghostWeight p a s k_bullet : ℤ)
  set wk0 := weightPoint p (ghostWeight p a s k₀ : ℤ)
  have hev1_ne : (((ghostHatFactor p a s n {k_bullet}).eval wk : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    eval_ghostHatFactor_ne_zero hp n (Finset.mem_singleton_self _)
  have hev2_ne : (((ghostHatFactor p a s n {k_bullet, k₀}).eval wk : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    eval_ghostHatFactor_ne_zero hp n (Finset.mem_insert_self _ _)
  have hwk_sub_ne : (wk : ℚ_[p]) - (wk0 : ℚ_[p]) ≠ 0 := by
    intro h0
    have hw_eq : wk = wk0 := PadicInt.coe_inj.mp (sub_eq_zero.mp h0)
    have hgw_eq := weightPoint_injective hp2_ne hw_eq
    rw [ghostWeight_eq, ghostWeight_eq] at hgw_eq
    have hmul : ((p - 1 : ℕ) : ℤ) * (k_bullet : ℤ) = ((p - 1 : ℕ) : ℤ) * (k₀ : ℤ) := by
      push_cast at hgw_eq ⊢; linarith
    exact hne (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul)).symm
  have heval_eq : (((ghostHatFactor p a s n {k_bullet}).eval wk : ℤ_[p]) : ℚ_[p]) =
      (((ghostHatFactor p a s n {k_bullet, k₀}).eval wk : ℤ_[p]) : ℚ_[p]) *
        ((wk : ℚ_[p]) - (wk0 : ℚ_[p])) ^ ghostExp p a s n k₀ := by
    rw [hhat_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_sub]
  have hpow_ne : ((wk : ℚ_[p]) - (wk0 : ℚ_[p])) ^ ghostExp p a s n k₀ ≠ 0 :=
    pow_ne_zero _ hwk_sub_ne
  have hval_split :
      (padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s n {k_bullet}).eval wk : ℤ_[p]) : ℚ_[p])).untop₀ =
      (padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s n {k_bullet, k₀}).eval wk : ℤ_[p]) : ℚ_[p])).untop₀ +
      (ghostExp p a s n k₀ : ℝ) *
        (padicNormAddVal p ℚ_[p] ((wk : ℚ_[p]) - (wk0 : ℚ_[p]))).untop₀ := by
    rw [heval_eq, padicNormAddVal_mul_untop₀ hev2_ne hpow_ne,
      padicNormAddVal_pow_untop₀_local hpow_ne]
  have hidx_n : ((k_bullet : ℤ) + 1 - deltaShift p a s + ℓ).toNat = n := by
    dsimp [ℓ]; omega
  have hdp : ghostDeltaPrime p a s k_bullet ℓ =
      (padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s n {k_bullet}).eval wk : ℤ_[p]) : ℚ_[p])).untop₀ -
        ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (ℓ : ℝ) := by
    rw [ghostDeltaPrime_eq, hidx_n, ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase]
  linarith

/-- Whenever `L = nearSteinbergRadius p a s w_star k_bullet ≥ 1`, `(L, Δ'_{k, L})` is a vertex of
`\underline{Δ}_k` (`IsGhostDeltaVertex p a s k_bullet (L : ℤ)`), so `Δ_{k, L} = Δ'_{k, L}`. -/
theorem isGhostDeltaVertex_nearSteinbergRadius {p : ℕ} [Fact p.Prime] {a s : ℕ} {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} {k_bullet : ℕ}
    (hL : 1 ≤ nearSteinbergRadius p a s w_star k_bullet) :
    IsGhostDeltaVertex p a s k_bullet (nearSteinbergRadius p a s w_star k_bullet : ℤ) := by
  obtain ⟨hL_le_max, _, hL_pred, hL_above⟩ := nearSteinbergRadius_spec hL
  set L := nearSteinbergRadius p a s w_star k_bullet
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  rw [isGhostDeltaVertex_iff]
  dsimp only
  rcases eq_or_lt_of_le hL_le_max with h_eq | h_lt
  · left
    rw [abs_of_nonneg (Nat.cast_nonneg _), h_eq]
  · right
    obtain ⟨hne_w, hv_lt⟩ := hL_above (L + 1) (by omega) h_lt
    have hstrict_inc : ghostDeltaIncrement p a s k_bullet L <
        ghostDeltaIncrement p a s k_bullet (L + 1) := (hL_pred.resolve_left hne_w).trans_lt hv_lt
    refine ⟨by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h_lt, ?_⟩
    rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def]
    rw [ghostDeltaIncrement_eq, ghostDeltaIncrement_eq, ghostDelta_eq, ghostDelta_eq,
      ghostDelta_eq, ghostDelta_eq] at hstrict_inc
    dsimp only at hstrict_inc
    have hi0 : ((L_max : ℤ) + ((L : ℤ) - 1)).toNat = ((L_max : ℤ) + (L : ℤ)).toNat - 1 := by omega
    have hi1 : ((L_max : ℤ) + (L : ℤ)).toNat - 1 + 1 = ((L_max : ℤ) + (L : ℤ)).toNat := by omega
    have hi2 : ((L_max : ℤ) + (((L + 1 : ℕ) : ℤ) - 1)).toNat = ((L_max : ℤ) + (L : ℤ)).toNat := by
      omega
    have hi3 : ((L_max : ℤ) + ((L + 1 : ℕ) : ℤ)).toNat = ((L_max : ℤ) + (L : ℤ)).toNat + 1 := by
      omega
    change (ghostDeltaSeq p a s k_bullet (((L_max : ℤ) + (L : ℤ)).toNat)).untop₀ -
          (ghostDeltaSeq p a s k_bullet (((L_max : ℤ) + ((L : ℤ) - 1)).toNat)).untop₀ <
        (ghostDeltaSeq p a s k_bullet (((L_max : ℤ) + ((L + 1 : ℕ) : ℤ)).toNat)).untop₀ -
          (ghostDeltaSeq p a s k_bullet (((L_max : ℤ) + (((L + 1 : ℕ) : ℤ) - 1)).toNat)).untop₀
      at hstrict_inc
    rw [hi0, hi2, hi3] at hstrict_inc
    rw [hi1]
    exact hstrict_inc

/-- Convexity inequality around `L = nearSteinbergRadius p a s w_star k_bullet ≥ 1` (`w_star ≠ w_k`,
`L:useful facts (2)`): for every `0 ≤ L' ≤ d_k^new / 2`,
`Δ_{k, L} ≤ Δ_{k, L'} + (L - L') * v_p(w_⋆ - w_k)`. -/
theorem ghostDelta_add_mul_val_ge_of_nearSteinberg {p : ℕ} [Fact p.Prime] {a s : ℕ} {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} {k_bullet : ℕ}
    (hL : 1 ≤ nearSteinbergRadius p a s w_star k_bullet)
    (hw_ne : w_star ≠
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))
    {L' : ℕ} (hL' : 2 * (L' : ℤ) ≤ newClassicalRank p a s k_bullet) :
    let L := nearSteinbergRadius p a s w_star k_bullet
    let w_k :=
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    ghostDelta p a s k_bullet (L : ℤ) ≤
      ghostDelta p a s k_bullet (L' : ℤ) +
        ((L : ℝ) - (L' : ℝ)) * (padicNormAddVal p K (w_star - w_k)).untop₀ := by
  intro L w_k
  obtain ⟨_, h2L, hL_pred, hL_above⟩ := nearSteinbergRadius_spec hL
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  set v : ℝ := (padicNormAddVal p K (w_star - w_k)).untop₀
  have hinc_le_v : ghostDeltaIncrement p a s k_bullet L ≤ v := hL_pred.resolve_left hw_ne
  rcases le_or_gt L' L with hle | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    suffices ∀ m : ℕ, L' + m ≤ L →
        ghostDelta p a s k_bullet ((L' + m : ℕ) : ℤ) - ghostDelta p a s k_bullet (L' : ℤ) ≤
          (m : ℝ) * v by
      have h := this d hd.symm.le
      rw [← hd] at h
      have hcast : ((d : ℝ)) = (L : ℝ) - (L' : ℝ) := by rw [hd]; push_cast; ring
      rw [hcast] at h; linarith
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm_le
      have ih' := ih (by omega)
      have hstep : ghostDeltaIncrement p a s k_bullet (L' + m + 1) ≤ v :=
        (ghostDeltaIncrement_mono a s k_bullet (by omega) hm_le h2L).trans hinc_le_v
      rw [ghostDeltaIncrement_eq] at hstep
      have hsub1 : ((L' + m + 1 : ℕ) : ℤ) - 1 = ((L' + m : ℕ) : ℤ) := by omega
      rw [hsub1] at hstep
      have harg : ((L' + (m + 1) : ℕ) : ℤ) = ((L' + m + 1 : ℕ) : ℤ) := by omega
      have hcm : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [harg, hcm]
      linarith
  · have hL'_max : L' ≤ L_max := by dsimp [L_max]; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
    suffices ∀ m : ℕ, L + m ≤ L_max →
        (m : ℝ) * v ≤
          ghostDelta p a s k_bullet ((L + m : ℕ) : ℤ) - ghostDelta p a s k_bullet (L : ℤ) by
      have h := this d (hd ▸ hL'_max)
      rw [← hd] at h
      have hcast : (d : ℝ) = (L' : ℝ) - (L : ℝ) := by rw [hd]; push_cast; ring
      rw [hcast] at h; linarith
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm_max
      have ih' := ih (by omega)
      have hv_lt : v < ghostDeltaIncrement p a s k_bullet (L + m + 1) :=
        (hL_above (L + m + 1) (by omega) hm_max).2
      rw [ghostDeltaIncrement_eq] at hv_lt
      have hsub1 : ((L + m + 1 : ℕ) : ℤ) - 1 = ((L + m : ℕ) : ℤ) := by omega
      rw [hsub1] at hv_lt
      have harg : ((L + (m + 1) : ℕ) : ℤ) = ((L + m + 1 : ℕ) : ℤ) := by omega
      have hcm : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [harg, hcm]
      linarith

private lemma padicNormAddVal_algebraMap_padic {p : ℕ} [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (x : ℚ_[p]) :
    padicNormAddVal p K (algebraMap ℚ_[p] K x) = padicNormAddVal p ℚ_[p] x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hxK : algebraMap ℚ_[p] K x ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ_[p] K) (RingHom.injective _)).mpr hx
    rw [padicNormAddVal_apply_of_ne_zero hxK, padicNormAddVal_apply_of_ne_zero hx, norm_algebraMap']

private lemma norm_lt_of_padicNormAddVal_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : (padicNormAddVal p K y).untop₀ < (padicNormAddVal p K x).untop₀) :
    ‖x‖ < ‖y‖ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  rw [padicNormAddVal_apply_of_ne_zero hx, padicNormAddVal_apply_of_ne_zero hy,
    WithTop.untop₀_coe, WithTop.untop₀_coe, div_lt_div_iff_of_pos_right hlogp, neg_lt_neg_iff]
    at hlt
  exact (Real.log_lt_log_iff (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)).mp hlt

private lemma norm_add_eq_right_of_norm_lt {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} (hlt : ‖a‖ < ‖b‖) : ‖a + b‖ = ‖b‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans (max_eq_right hlt.le).le) ?_
  have h := IsUltrametricDist.norm_add_le_max (-a) (a + b)
  rw [neg_add_cancel_left, norm_neg] at h
  rcases max_cases ‖a‖ ‖a + b‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith

/-- **Near-Steinberg shifting theorem** (`P:shifting points wstar to wk (2)`): for `7 ≤ p`,
`1 ≤ a ≤ p - 4`, `s < p - 1`, `‖w_star‖ < 1`, `L = nearSteinbergRadius p a s w_star k_α ≥ 1`, and
`k_α ∈ S`, if `w_star` does not vanish on `g_{n', \hat S}` across
`\overline{nS}_{w_⋆, k_α} = [d_{k_α}^Iw / 2 - L, d_{k_α}^Iw / 2 + L]`, then
`v_p(g_{n', \hat S}(w_⋆)) - v_p(g_{n', \hat S}(w_{k_α}))` is an affine-linear function of `n'` on
`[d_{k_α}^Iw / 2 - L, d_{k_α}^Iw / 2 + L]`. -/
theorem ghostShifting_differs_by_linear {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ < 1)
    {k_α : ℕ} (hL : 1 ≤ nearSteinbergRadius p a s w_star k_α)
    {S : Finset ℕ} (hkS : k_α ∈ S)
    (hno_root : ∀ kb ∉ S,
      w_star = algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) →
      ∀ n' : ℕ, |(n' : ℤ) - ((k_α : ℤ) + 1 - deltaShift p a s)| ≤
        (nearSteinbergRadius p a s w_star k_α : ℤ) →
      ghostExp p a s n' kb = 0) :
    let L := nearSteinbergRadius p a s w_star k_α
    let c_α : ℤ := (k_α : ℤ) + 1 - deltaShift p a s
    let ι_K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
    ∃ u v : ℝ, ∀ n' : ℕ, |(n' : ℤ) - c_α| ≤ (L : ℤ) →
      Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n' S) ≠ 0 ∧
        (padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n' S))).untop₀ -
          (padicNormAddVal p ℚ_[p]
            (((ghostHatFactor p a s n' S).eval
                (weightPoint p (ghostWeight p a s k_α : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ =
          u * (n' : ℝ) + v := by
  classical
  intro L c_α ι_K
  have hp2 : 2 < p := by omega
  have hp2_ne : p ≠ 2 := by omega
  set wk_α_zp := weightPoint p (ghostWeight p a s k_α : ℤ)
  set wk_α_K : K := algebraMap ℚ_[p] K (wk_α_zp : ℚ_[p])
  by_cases hw_eq_α : w_star = wk_α_K
  · refine ⟨0, 0, fun n' _ ↦ ?_⟩
    have hev_eq : Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n' S) =
        algebraMap ℚ_[p] K (((ghostHatFactor p a s n' S).eval wk_α_zp : ℤ_[p]) : ℚ_[p]) := by
      rw [hw_eq_α]
      have h1 : Polynomial.eval₂ ι_K wk_α_K (ghostHatFactor p a s n' S) =
          algebraMap ℚ_[p] K
            (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) (wk_α_zp : ℚ_[p])
              (ghostHatFactor p a s n' S)) :=
        (Polynomial.hom_eval₂ (ghostHatFactor p a s n' S) (algebraMap ℤ_[p] ℚ_[p])
          (algebraMap ℚ_[p] K) wk_α_zp).symm
      have h2 : Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) (wk_α_zp : ℚ_[p])
          (ghostHatFactor p a s n' S) =
          (((ghostHatFactor p a s n' S).eval wk_α_zp : ℤ_[p]) : ℚ_[p]) := by
        simpa [Polynomial.eval₂_id] using
          (Polynomial.hom_eval₂ (ghostHatFactor p a s n' S) (RingHom.id ℤ_[p])
            (algebraMap ℤ_[p] ℚ_[p]) wk_α_zp).symm
      rw [h1, h2]
    have hne_qp := eval_ghostHatFactor_ne_zero (a := a) (s := s) hp2 n' hkS
    have hne_K : Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n' S) ≠ 0 := by
      rw [hev_eq]
      exact (map_ne_zero_iff (algebraMap ℚ_[p] K) (RingHom.injective _)).mpr hne_qp
    refine ⟨hne_K, ?_⟩
    rw [hev_eq, padicNormAddVal_algebraMap_padic]
    ring
  · obtain ⟨_, _, hL_pred, _⟩ := nearSteinbergRadius_spec hL
    have hinc_α : ghostDeltaIncrement p a s k_α L ≤
        (padicNormAddVal p K (w_star - wk_α_K)).untop₀ := hL_pred.resolve_left hw_eq_α
    set N_sup : ℕ := ghostSupportBound p (c_α + (L : ℤ)).toNat
    let R_set : Finset ℕ := (Finset.range N_sup) \ S
    have hlin_mega := (ltxz_ghost_near_steinberg_vertices p hp ha1 ha2 hs hw).2.2.2.2 k_α
    have hfac_linear : ∀ kb ∈ R_set, ∃ u_b v_b : ℝ, ∀ n' : ℕ, |(n' : ℤ) - c_α| ≤ (L : ℤ) →
        let w_kb_zp := weightPoint p (ghostWeight p a s kb : ℤ)
        let w_kb_K : K := algebraMap ℚ_[p] K (w_kb_zp : ℚ_[p])
        (w_star - w_kb_K) ^ ghostExp p a s n' kb ≠ 0 ∧
        (padicNormAddVal p K ((w_star - w_kb_K) ^ ghostExp p a s n' kb)).untop₀ -
          (padicNormAddVal p ℚ_[p]
            (((wk_α_zp : ℚ_[p]) - (w_kb_zp : ℚ_[p])) ^ ghostExp p a s n' kb)).untop₀ =
          u_b * (n' : ℝ) + v_b := by
      intro kb hkb_mem
      have hkb_not_S : kb ∉ S := (Finset.mem_sdiff.mp hkb_mem).2
      have hkb_ne_α : kb ≠ k_α := fun heq ↦ hkb_not_S (heq ▸ hkS)
      set w_kb_zp := weightPoint p (ghostWeight p a s kb : ℤ)
      set w_kb_K : K := algebraMap ℚ_[p] K (w_kb_zp : ℚ_[p])
      have hdiff_qp_ne : (w_kb_zp : ℚ_[p]) - (wk_α_zp : ℚ_[p]) ≠ 0 := by
        intro h0
        have hw_eq := weightPoint_injective hp2_ne (PadicInt.coe_inj.mp (sub_eq_zero.mp h0))
        rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
        have hmul : ((p - 1 : ℕ) : ℤ) * (kb : ℤ) = ((p - 1 : ℕ) : ℤ) * (k_α : ℤ) := by
          push_cast at hw_eq ⊢; linarith
        exact hkb_ne_α (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul))
      have hdiff_qp_symm : (wk_α_zp : ℚ_[p]) - (w_kb_zp : ℚ_[p]) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hdiff_qp_ne (sub_eq_zero.mpr h.symm)
      have hval_symm : padicNormAddVal p ℚ_[p] ((w_kb_zp : ℚ_[p]) - (wk_α_zp : ℚ_[p])) =
          padicNormAddVal p ℚ_[p] ((wk_α_zp : ℚ_[p]) - (w_kb_zp : ℚ_[p])) := by
        rw [padicNormAddVal_apply_of_ne_zero hdiff_qp_ne,
          padicNormAddVal_apply_of_ne_zero hdiff_qp_symm, norm_sub_rev]
      rcases lt_or_ge
          (padicNormAddVal p ℚ_[p] ((w_kb_zp : ℚ_[p]) - (wk_α_zp : ℚ_[p]))).untop₀
          (padicNormAddVal p K (w_star - wk_α_K)).untop₀ with hlt_val | hge_val
      · refine ⟨0, 0, fun n' _ ↦ ?_⟩
        have hsub_map : wk_α_K - w_kb_K =
            algebraMap ℚ_[p] K ((wk_α_zp : ℚ_[p]) - (w_kb_zp : ℚ_[p])) :=
          (map_sub (algebraMap ℚ_[p] K) (wk_α_zp : ℚ_[p]) (w_kb_zp : ℚ_[p])).symm
        have hdiff_K_ne : wk_α_K - w_kb_K ≠ 0 := by
          rw [hsub_map]
          exact (map_ne_zero_iff (algebraMap ℚ_[p] K) (RingHom.injective _)).mpr hdiff_qp_symm
        have hval_K_eq : (padicNormAddVal p K (wk_α_K - w_kb_K)).untop₀ =
            (padicNormAddVal p ℚ_[p] ((w_kb_zp : ℚ_[p]) - (wk_α_zp : ℚ_[p]))).untop₀ := by
          rw [hsub_map, padicNormAddVal_algebraMap_padic, hval_symm]
        have hnorm_lt : ‖w_star - wk_α_K‖ < ‖wk_α_K - w_kb_K‖ :=
          norm_lt_of_padicNormAddVal_lt (sub_ne_zero.mpr hw_eq_α) hdiff_K_ne
            (by rwa [hval_K_eq])
        have hsplit_sub : w_star - w_kb_K = (w_star - wk_α_K) + (wk_α_K - w_kb_K) := by ring
        have hnorm_eq : ‖w_star - w_kb_K‖ = ‖wk_α_K - w_kb_K‖ := by
          rw [hsplit_sub]
          exact norm_add_eq_right_of_norm_lt hnorm_lt
        have hw_kb_ne : w_star - w_kb_K ≠ 0 :=
          norm_pos_iff.mp (by rw [hnorm_eq]; exact norm_pos_iff.mpr hdiff_K_ne)
        have hpow_ne_K : (w_star - w_kb_K) ^ ghostExp p a s n' kb ≠ 0 :=
          pow_ne_zero _ hw_kb_ne
        have hpow_ne_qp : ((wk_α_zp : ℚ_[p]) - (w_kb_zp : ℚ_[p])) ^ ghostExp p a s n' kb ≠ 0 :=
          pow_ne_zero _ hdiff_qp_symm
        refine ⟨hpow_ne_K, ?_⟩
        rw [padicNormAddVal_pow_untop₀_local hpow_ne_K, padicNormAddVal_pow_untop₀_local hpow_ne_qp]
        have hv_base_eq : (padicNormAddVal p K (w_star - w_kb_K)).untop₀ =
            (padicNormAddVal p ℚ_[p] ((wk_α_zp : ℚ_[p]) - (w_kb_zp : ℚ_[p]))).untop₀ := by
          rw [padicNormAddVal_apply_of_ne_zero hw_kb_ne,
            padicNormAddVal_apply_of_ne_zero hdiff_qp_symm, WithTop.untop₀_coe,
            WithTop.untop₀_coe, hnorm_eq, hsub_map, norm_algebraMap']
        rw [hv_base_eq]
        ring
      · obtain ⟨u_z, v_z, huv⟩ := hlin_mega kb hkb_ne_α hL (hinc_α.trans hge_val)
        by_cases hw_eq_kb : w_star = w_kb_K
        · refine ⟨0, 0, fun n' hn' ↦ ?_⟩
          have hexp0 : ghostExp p a s n' kb = 0 := hno_root kb hkb_not_S hw_eq_kb n' hn'
          simp [hexp0]
        · set δ_kb : ℝ :=
            (padicNormAddVal p K (w_star - w_kb_K)).untop₀ -
              (padicNormAddVal p ℚ_[p] ((wk_α_zp : ℚ_[p]) - (w_kb_zp : ℚ_[p]))).untop₀
          refine ⟨(u_z : ℝ) * δ_kb, (v_z : ℝ) * δ_kb, fun n' hn' ↦ ?_⟩
          have hw_kb_ne : w_star - w_kb_K ≠ 0 := sub_ne_zero.mpr hw_eq_kb
          have hpow_ne_K : (w_star - w_kb_K) ^ ghostExp p a s n' kb ≠ 0 :=
            pow_ne_zero _ hw_kb_ne
          have hpow_ne_qp : ((wk_α_zp : ℚ_[p]) - (w_kb_zp : ℚ_[p])) ^ ghostExp p a s n' kb ≠ 0 :=
            pow_ne_zero _ hdiff_qp_symm
          refine ⟨hpow_ne_K, ?_⟩
          rw [padicNormAddVal_pow_untop₀_local hpow_ne_K,
            padicNormAddVal_pow_untop₀_local hpow_ne_qp]
          have hexp_r : (ghostExp p a s n' kb : ℝ) = (u_z : ℝ) * (n' : ℝ) + (v_z : ℝ) := by
            exact_mod_cast huv n' hn'
          rw [hexp_r]
          dsimp [δ_kb]
          ring
    choose u_fn v_fn huv_fn using hfac_linear
    refine ⟨∑ kb ∈ R_set.attach, u_fn kb.1 kb.2, ∑ kb ∈ R_set.attach, v_fn kb.1 kb.2,
      fun n' hn' ↦ ?_⟩
    have hhat_R : ghostHatFactor p a s n' S =
        ∏ kb ∈ R_set,
          (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
            ghostExp p a s n' kb := by
      rw [ghostHatFactor_eq]
      have hle_bound : ghostSupportBound p n' ≤ N_sup := by
        dsimp [N_sup]
        rw [ghostSupportBound_eq, ghostSupportBound_eq]
        have habs := abs_le.mp hn'
        have hn'_le : n' ≤ (c_α + (L : ℤ)).toNat := by omega
        exact Nat.mul_le_mul_left _ (by omega)
      have hsub_sdiff : (Finset.range (ghostSupportBound p n')) \ S ⊆ R_set :=
        Finset.sdiff_subset_sdiff (Finset.range_mono hle_bound) (Finset.Subset.refl S)
      refine Finset.prod_subset hsub_sdiff fun kb hkb_R hnot_in ↦ ?_
      obtain ⟨_, hkb_not_S⟩ := Finset.mem_sdiff.mp hkb_R
      have hkb_ge : ghostSupportBound p n' ≤ kb := by
        by_contra hlt
        exact hnot_in (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hlt),
          hkb_not_S⟩)
      rw [ghostExp_eq_zero_of_ge_bound hp2 (by omega) hs hkb_ge, pow_zero]
    rw [hhat_R, ← Finset.prod_attach]
    let prodPoly : Finset {kb // kb ∈ R_set} → Polynomial ℤ_[p] := fun T ↦
      ∏ kb ∈ T,
        (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s kb.1 : ℤ))) ^
          ghostExp p a s n' kb.1
    suffices ∀ T : Finset {kb // kb ∈ R_set},
        Polynomial.eval₂ ι_K w_star (prodPoly T) ≠ 0 ∧
        ((((prodPoly T).eval wk_α_zp : ℤ_[p]) : ℚ_[p]) ≠ 0) ∧
        (padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (prodPoly T))).untop₀ -
          (padicNormAddVal p ℚ_[p] ((((prodPoly T).eval wk_α_zp : ℤ_[p]) : ℚ_[p]))).untop₀ =
          (∑ kb ∈ T, u_fn kb.1 kb.2) * (n' : ℝ) + ∑ kb ∈ T, v_fn kb.1 kb.2 by
      obtain ⟨h1, _, h3⟩ := this R_set.attach
      exact ⟨h1, h3⟩
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp [prodPoly, Polynomial.eval₂_one]
    | @insert kb T hkbT ih =>
      obtain ⟨ih_K, ih_qp, ih_eq⟩ := ih
      obtain ⟨hfac_K_ne, hfac_diff⟩ := huv_fn kb.1 kb.2 n' hn'
      have hkb_ne_α : kb.1 ≠ k_α := fun heq ↦ (Finset.mem_sdiff.mp kb.2).2 (heq ▸ hkS)
      have hfac_qp_ne : (((wk_α_zp : ℚ_[p]) -
          (weightPoint p (ghostWeight p a s kb.1 : ℤ) : ℚ_[p])) ^
            ghostExp p a s n' kb.1) ≠ 0 := by
        refine pow_ne_zero _ (sub_ne_zero.mpr fun h0 ↦ ?_)
        have hw_eq := weightPoint_injective hp2_ne (PadicInt.coe_inj.mp h0)
        rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
        have hmul : ((p - 1 : ℕ) : ℤ) * (k_α : ℤ) = ((p - 1 : ℕ) : ℤ) * (kb.1 : ℤ) := by
          push_cast at hw_eq ⊢; linarith
        exact hkb_ne_α (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul)).symm
      have hprod_ins : prodPoly (insert kb T) =
          (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s kb.1 : ℤ))) ^
            ghostExp p a s n' kb.1 * prodPoly T :=
        Finset.prod_insert hkbT
      have hev_fac_K : Polynomial.eval₂ ι_K w_star
          ((Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s kb.1 : ℤ))) ^
            ghostExp p a s n' kb.1) =
          (w_star - algebraMap ℚ_[p] K
            ((weightPoint p (ghostWeight p a s kb.1 : ℤ) : ℤ_[p]) : ℚ_[p])) ^
              ghostExp p a s n' kb.1 := by
        rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        rfl
      have hev_fac_qp : ((((Polynomial.X -
          Polynomial.C (weightPoint p (ghostWeight p a s kb.1 : ℤ))) ^
            ghostExp p a s n' kb.1).eval wk_α_zp : ℤ_[p]) : ℚ_[p]) =
          ((wk_α_zp : ℚ_[p]) - (weightPoint p (ghostWeight p a s kb.1 : ℤ) : ℚ_[p])) ^
            ghostExp p a s n' kb.1 := by
        simp
      rw [hprod_ins, Finset.sum_insert hkbT, Finset.sum_insert hkbT,
        Polynomial.eval₂_mul, Polynomial.eval_mul, PadicInt.coe_mul, hev_fac_K, hev_fac_qp]
      refine ⟨mul_ne_zero hfac_K_ne ih_K, mul_ne_zero hfac_qp_ne ih_qp, ?_⟩
      rw [padicNormAddVal_mul_untop₀ hfac_K_ne ih_K,
        padicNormAddVal_mul_untop₀ hfac_qp_ne ih_qp]
      linarith

end ModularForm.GhostSeries
