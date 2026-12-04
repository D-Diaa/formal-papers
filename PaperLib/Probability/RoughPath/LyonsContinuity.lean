module

public import PaperLib.Probability.RoughPath.LyonsDiffControl

/-!
# Continuity and Group-Likeness of Lyons's Signature Extension

In Lean with standard axioms, local uniform continuity of the full signature extension
`roughSignature` with respect to both the inhomogeneous $p$-variation metric on
`GeometricPRoughPath` and time on $[a, b]$, together with group-likeness in $G(\mathbb{R}^d)$
(`IsGroupLike (roughSignature X s t)`).

## Main declarations

- `ProbabilityTheory.roughSignature_tendstoUniformly_level`: uniform convergence at every level
  $k \le M$ on $[a, b]^2$ as $\mathbf{X} \to \mathbf{X}_0$ in `GeometricPRoughPath`.
- `ProbabilityTheory.continuous_roughSignature_level`,
  `ProbabilityTheory.continuous_roughSignature_time`: continuity of $\mathbf{X} \mapsto
  S(\mathbf{X})_{s, t}^{(k)}$ and $t \mapsto S(\mathbf{X})_{s, t}^{(k)}$.
- `ProbabilityTheory.isGroupLike_roughSignature`: group-likeness $S(\mathbf{X})_{s, t} \in
  G(\mathbb{R}^d)$ for every geometric $p$-rough path $\mathbf{X}$.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ContinuityAndGroupLike

/-- **Local uniform continuity of `roughSignature` at every level $k \ge 1$**:
as $X \to X_0$ in `GeometricPRoughPath d hp a b`, `roughSignature X s t k → roughSignature X₀ s t k`
uniformly in $(s, t) \in [a, b]^2$. -/
theorem roughSignature_tendstoUniformly_level {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (X₀ : GeometricPRoughPath d hp a b) :
    ∀ M : ℕ, ∀ ε > 0, ∃ δ > 0, ∀ (X : GeometricPRoughPath d hp a b), dist X X₀ < δ →
      ∀ k ≤ M, ∀ s t : Set.Icc a b,
        ‖roughSignature X s t k - roughSignature X₀ s t k‖ < ε := by
  have hgap : 0 < ((⌊p⌋₊ + 1 : ℕ) : ℝ) - p := by
    push_cast; exact sub_pos.mpr (Nat.lt_floor_add_one p)
  set α : ℝ := min (1 / 2 : ℝ) ((((⌊p⌋₊ + 1 : ℕ) : ℝ) - p) / 2)
  have hα_pos : 0 < α := lt_min (by norm_num) (half_pos hgap)
  have hα_half : α ≤ 1 / 2 := min_le_left _ _
  have hθ_gt : ∀ M0 : ℕ, ⌊p⌋₊ ≤ M0 → 1 < (((M0 + 1 : ℕ) : ℝ) - α) / p := fun M0 hM0 ↦ by
    rw [one_lt_div (zero_lt_one.trans_le hp)]
    have hle : ((⌊p⌋₊ + 1 : ℕ) : ℝ) ≤ ((M0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hM0
    have hα_gap : α ≤ (((⌊p⌋₊ + 1 : ℕ) : ℝ) - p) / 2 := min_le_right _ _
    linarith
  have hord_bd : ∀ M : ℕ, ∃ D : ℕ → ℝ, (∀ k, 0 ≤ D k) ∧
      ∀ (X : GeometricPRoughPath d hp a b), dist X X₀ ≤ 1 →
        ∀ k, 1 ≤ k → k ≤ M → ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
          ‖roughSignatureLevelLeAux X.1 M s t k - roughSignatureLevelLeAux X₀.1 M s t k‖ ≤
            D k * (roughDiffControl X.1 X₀.1 (a, b) : ℝ) ^ (α / p) *
              ((roughControl X.1 (s, t) : ℝ) + (roughControl X₀.1 (s, t) : ℝ)) ^
                (((k : ℝ) - α) / p) := by
    intro M
    induction M with
    | zero =>
      refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ k hk1 hk0 ↦ absurd (hk1.trans hk0) (by omega)⟩
    | succ M0 ih =>
      obtain ⟨D0, hD0_nn, hD0_bd⟩ := ih
      by_cases hM1 : M0 + 1 ≤ ⌊p⌋₊
      · refine ⟨fun _ ↦ 2, fun _ ↦ zero_le_two, fun X _ k hk1 hkM {s t} has hst htb ↦ ?_⟩
        have hs : s ∈ Set.Icc a b := ⟨has, hst.trans htb⟩
        have ht : t ∈ Set.Icc a b := ⟨has.trans hst, htb⟩
        have heqX : roughSignatureLevelLeAux X.1 (M0 + 1) s t k =
            X.1.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩ := by
          funext w; rw [roughSignatureLevelLeAux_base X.1 hM1]; simp [hkM, hs, ht]
        have heqX₀ : roughSignatureLevelLeAux X₀.1 (M0 + 1) s t k =
            X₀.1.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩ := by
          funext w; rw [roughSignatureLevelLeAux_base X₀.1 hM1]; simp [hkM, hs, ht]
        rw [heqX, heqX₀]
        have hdiff_le := (norm_sub_pRoughPath_le_roughDiffControl hp X.1 X₀.1
          (k := ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩) hk1 has hst htb).trans
          (Real.rpow_le_rpow (NNReal.coe_nonneg _) (by
            have hωdiff := isControlOn_roughDiffControl hp X.1 X₀.1
            have hab : a ≤ b := has.trans (hst.trans htb)
            exact_mod_cast hωdiff.mono_endpoints (Set.left_mem_Icc.mpr hab) hs ht
              (Set.right_mem_Icc.mpr hab) has hst htb) (by positivity))
        have hsum_le : ‖X.1.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩ -
            X₀.1.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩‖ ≤
            2 * ((roughControl X.1 (s, t) : ℝ) + (roughControl X₀.1 (s, t) : ℝ)) ^
              ((k : ℝ) / p) := by
          have h1 := norm_pRoughPath_le_roughControl X.1
            (k := ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩) hk1 has hst htb
          have h2 := norm_pRoughPath_le_roughControl X₀.1
            (k := ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩) hk1 has hst htb
          have h1' : ‖X.1.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩‖ ≤
              ((roughControl X.1 (s, t) : ℝ) + (roughControl X₀.1 (s, t) : ℝ)) ^ ((k : ℝ) / p) :=
            h1.trans (Real.rpow_le_rpow (NNReal.coe_nonneg _)
              (le_add_of_nonneg_right (NNReal.coe_nonneg _)) (by positivity))
          have h2' : ‖X₀.1.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩‖ ≤
              ((roughControl X.1 (s, t) : ℝ) + (roughControl X₀.1 (s, t) : ℝ)) ^ ((k : ℝ) / p) :=
            h2.trans (Real.rpow_le_rpow (NNReal.coe_nonneg _)
              (le_add_of_nonneg_left (NNReal.coe_nonneg _)) (by positivity))
          exact (norm_sub_le _ _).trans ((add_le_add h1' h2').trans_eq (two_mul _).symm)
        set A : ℝ := (roughDiffControl X.1 X₀.1 (a, b) : ℝ) ^ ((k : ℝ) / p)
        set B : ℝ :=
          ((roughControl X.1 (s, t) : ℝ) + (roughControl X₀.1 (s, t) : ℝ)) ^ ((k : ℝ) / p)
        set z : ℝ := ‖X.1.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩ -
          X₀.1.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩‖
        have hA0 : 0 ≤ A := Real.rpow_nonneg (NNReal.coe_nonneg _) _
        have hB0 : 0 ≤ B := Real.rpow_nonneg
          (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) _
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1_le_k : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        have hθ0 : 0 ≤ α / (k : ℝ) := div_nonneg hα_pos.le hk_pos.le
        have hθ1 : α / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (hα_half.trans (by linarith))
        have h1mθ0 : 0 ≤ 1 - α / (k : ℝ) := sub_nonneg.mpr hθ1
        have h1mθ1 : 1 - α / (k : ℝ) ≤ 1 := by linarith
        have hz_interp : z ≤ A ^ (α / (k : ℝ)) * (2 * B) ^ (1 - α / (k : ℝ)) := by
          have hz_split : z = z ^ (α / (k : ℝ)) * z ^ (1 - α / (k : ℝ)) := by
            rcases eq_or_lt_of_le (norm_nonneg (X.1.toFun ⟨s, hs⟩ ⟨t, ht⟩
              ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩ -
              X₀.1.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩)) with h0 | hz_pos
            · have hz0 : z = 0 := h0.symm
              rw [hz0, Real.zero_rpow (by positivity), zero_mul]
            · change 0 < z at hz_pos
              rw [← Real.rpow_add hz_pos, add_sub_cancel, Real.rpow_one]
          rw [hz_split]
          exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hdiff_le hθ0)
            (Real.rpow_le_rpow (norm_nonneg _) hsum_le h1mθ0) (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg hA0 _)
        have h2pow : (2 : ℝ) ^ (1 - α / (k : ℝ)) ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1mθ1
          simpa using this
        have hA_pow : A ^ (α / (k : ℝ)) = (roughDiffControl X.1 X₀.1 (a, b) : ℝ) ^ (α / p) := by
          rw [← Real.rpow_mul (NNReal.coe_nonneg _)]
          congr 1; field_simp [hk_pos.ne']
        have hB_pow : B ^ (1 - α / (k : ℝ)) =
            ((roughControl X.1 (s, t) : ℝ) + (roughControl X₀.1 (s, t) : ℝ)) ^
              (((k : ℝ) - α) / p) := by
          rw [← Real.rpow_mul (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
          congr 1; field_simp [hk_pos.ne']
        calc z ≤ A ^ (α / (k : ℝ)) * (2 * B) ^ (1 - α / (k : ℝ)) := hz_interp
          _ = (2 : ℝ) ^ (1 - α / (k : ℝ)) * A ^ (α / (k : ℝ)) * B ^ (1 - α / (k : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) hB0]; ring
          _ ≤ 2 * (roughDiffControl X.1 X₀.1 (a, b) : ℝ) ^ (α / p) *
                ((roughControl X.1 (s, t) : ℝ) + (roughControl X₀.1 (s, t) : ℝ)) ^
                  (((k : ℝ) - α) / p) := by
              rw [hA_pow, hB_pow]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2pow
                (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
                (Real.rpow_nonneg (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) _)
      · have hM0 : ⌊p⌋₊ ≤ M0 := by omega
        have hθ := hθ_gt M0 hM0
        obtain ⟨C0, hC0_nn, hC0_bd⟩ := roughSignature_ball_bound hp X₀ M0
        set Kdiff : ℝ := ∑ j : Fin M0,
          (D0 (j.1 + 1) * C0 (M0 - j.1) + C0 (j.1 + 1) * D0 (M0 - j.1))
        have hKdiff : 0 ≤ Kdiff := Finset.sum_nonneg fun j _ ↦
          add_nonneg (mul_nonneg (hD0_nn _) (hC0_nn _)) (mul_nonneg (hC0_nn _) (hD0_nn _))
        set Dnext : ℝ := Kdiff * RoughPath.sewingConst ((((M0 + 1 : ℕ) : ℝ) - α) / p)
        have hDnext : 0 ≤ Dnext := mul_nonneg hKdiff (RoughPath.sewingConst_pos hθ).le
        refine ⟨fun k ↦ if k ≤ M0 then D0 k else Dnext,
          fun k ↦ by by_cases hk : k ≤ M0 <;> simp [hk, hD0_nn k, hDnext],
          fun X hdist k hk1 hkM {s t} has hst htb ↦ ?_⟩
        rcases le_or_gt k M0 with hk0 | hgt0
        · simp only [hk0, ↓reduceIte]
          have heqX : roughSignatureLevelLeAux X.1 (M0 + 1) s t k =
              roughSignatureLevelLeAux X.1 M0 s t k := by
            funext w; rw [roughSignatureLevelLeAux_succ X.1 hM0]; simp [hk0]
          have heqX₀ : roughSignatureLevelLeAux X₀.1 (M0 + 1) s t k =
              roughSignatureLevelLeAux X₀.1 M0 s t k := by
            funext w; rw [roughSignatureLevelLeAux_succ X₀.1 hM0]; simp [hk0]
          rw [heqX, heqX₀]; exact hD0_bd X hdist k hk1 hk0 has hst htb
        · have hk1' : k = M0 + 1 := by omega
          subst hk1'
          simp only [show ¬ (M0 + 1 ≤ M0) by omega, ↓reduceIte]
          let prevX := roughSignatureLevelLeAux X.1 M0
          let prevX₀ := roughSignatureLevelLeAux X₀.1 M0
          let ΞX := lyonsNextGerm prevX a M0
          let ΞX₀ := lyonsNextGerm prevX₀ a M0
          let ωSum : ℝ × ℝ → ℝ≥0 := fun st ↦ roughControl X.1 st + roughControl X₀.1 st
          have hωSum : RoughPath.IsControlOn ωSum (Set.Icc a b) :=
            (isControlOn_roughControl X.1).add (isControlOn_roughControl X₀.1)
          have hωSum_cont : ContinuousOn ωSum (Set.Icc a b ×ˢ Set.Icc a b) :=
            (continuousOn_roughControl_geometric hp X).add
              (continuousOn_roughControl_geometric hp X₀)
          set η : ℝ := (roughDiffControl X.1 X₀.1 (a, b) : ℝ) ^ (α / p)
          have hη : 0 ≤ η := Real.rpow_nonneg (NNReal.coe_nonneg _) _
          set K_bnd : ℝ := (∑ j : Fin M0, C0 (j.1 + 1) * C0 (M0 - j.1)) *
            (ωSum (a, b) : ℝ) ^ (α / p)
          have hK_bnd : 0 ≤ K_bnd := mul_nonneg (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (hC0_nn _) (hC0_nn _)) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
          have hcob_single : ∀ (Y : GeometricPRoughPath d hp a b), dist Y X₀ ≤ 1 →
              (∀ st, (roughControl Y.1 st : ℝ) ≤ (ωSum st : ℝ)) →
              ∀ ⦃u v z : ℝ⦄, u ∈ Set.Icc a b → v ∈ Set.Icc a b → z ∈ Set.Icc a b →
                u ≤ v → v ≤ z →
                ‖RoughPath.germCoboundary (lyonsNextGerm (roughSignatureLevelLeAux Y.1 M0) a M0)
                    (u, v, z)‖ ≤
                  K_bnd * (ωSum (u, z) : ℝ) ^ ((((M0 + 1 : ℕ) : ℝ) - α) / p) := by
            intro Y hdistY hY_le u v z hu hv hz huv hvz
            refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
            rw [lyons_germCoboundary_eq _ M0
              (fun {_ _} h1 h2 ↦ roughSignatureLevelLeAux_zero Y.1 M0 h1 h2)
              (roughSignatureLevelLeAux_properties hp Y M0).1 hu hv hz w,
              Real.norm_eq_abs, abs_neg]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hstep : ∀ j : Fin M0,
                |roughSignatureLevelLeAux Y.1 M0 u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                    roughSignatureLevelLeAux Y.1 M0 v z (M0 - j.1)
                      (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| ≤
                  C0 (j.1 + 1) * C0 (M0 - j.1) *
                    (ωSum (u, z) : ℝ) ^ (((M0 + 1 : ℕ) : ℝ) / p) := fun j ↦ by
              rw [abs_mul]
              have h1 : |roughSignatureLevelLeAux Y.1 M0 u v (j.1 + 1)
                    (fun i ↦ w ⟨i.1, by omega⟩)| ≤
                  C0 (j.1 + 1) * (ωSum (u, z) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) :=
                ((norm_le_pi_norm _ _).trans (hC0_bd Y hdistY (j.1 + 1) (by omega) (by omega)
                  hu.1 huv hv.2)).trans (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (NNReal.coe_nonneg _)
                      ((hY_le _).trans (by
                        exact_mod_cast hωSum.mono_endpoints hu hu hv hz le_rfl huv hvz))
                      (by positivity)) (hC0_nn _))
              have h2 : |roughSignatureLevelLeAux Y.1 M0 v z (M0 - j.1)
                    (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| ≤
                  C0 (M0 - j.1) * (ωSum (u, z) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p) :=
                ((norm_le_pi_norm _ _).trans (hC0_bd Y hdistY (M0 - j.1) (by omega) (by omega)
                  hv.1 hvz hz.2)).trans (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (NNReal.coe_nonneg _)
                      ((hY_le _).trans (by
                        exact_mod_cast hωSum.mono_endpoints hu hv hz hz huv hvz le_rfl))
                      (by positivity)) (hC0_nn _))
              refine (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (hC0_nn _)
                (Real.rpow_nonneg (NNReal.coe_nonneg _) _))).trans_eq ?_
              have hexp : (((j.1 + 1 : ℕ) : ℝ) / p) + (((M0 - j.1 : ℕ) : ℝ) / p) =
                  ((M0 + 1 : ℕ) : ℝ) / p := by
                have hj_le : j.1 ≤ M0 := j.isLt.le
                have hnat : j.1 + 1 + (M0 - j.1) = M0 + 1 := by omega
                rw [← add_div, ← Nat.cast_add, hnat]
              calc C0 (j.1 + 1) * (ωSum (u, z) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) *
                      (C0 (M0 - j.1) * (ωSum (u, z) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p))
                  = (C0 (j.1 + 1) * C0 (M0 - j.1)) *
                      ((ωSum (u, z) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) *
                        (ωSum (u, z) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p)) := by ring
                _ = C0 (j.1 + 1) * C0 (M0 - j.1) *
                      (ωSum (u, z) : ℝ) ^ (((M0 + 1 : ℕ) : ℝ) / p) := by
                    congr 1
                    rcases eq_or_lt_of_le (NNReal.coe_nonneg (ωSum (u, z))) with h0 | hpos
                    · rw [← h0, Real.zero_rpow (by positivity), zero_mul,
                        Real.zero_rpow (by positivity)]
                    · rw [← Real.rpow_add hpos, hexp]
            refine (Finset.sum_le_sum fun j _ ↦ hstep j).trans ?_
            rw [← Finset.sum_mul]
            have hab : a ≤ b := hu.1.trans (huv.trans (hvz.trans hz.2))
            have hω_ab : (ωSum (u, z) : ℝ) ≤ (ωSum (a, b) : ℝ) := by
              exact_mod_cast hωSum.mono_endpoints (Set.left_mem_Icc.mpr hab) hu hz
                (Set.right_mem_Icc.mpr hab) hu.1 (huv.trans hvz) hz.2
            have hsplit : (ωSum (u, z) : ℝ) ^ (((M0 + 1 : ℕ) : ℝ) / p) =
                (ωSum (u, z) : ℝ) ^ (α / p) *
                  (ωSum (u, z) : ℝ) ^ ((((M0 + 1 : ℕ) : ℝ) - α) / p) := by
              rcases eq_or_lt_of_le (NNReal.coe_nonneg (ωSum (u, z))) with h0 | hpos
              · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), zero_mul]
              · rw [← Real.rpow_add hpos]; congr 1; ring
            rw [hsplit]
            have hpow_le : (ωSum (u, z) : ℝ) ^ (α / p) ≤ (ωSum (a, b) : ℝ) ^ (α / p) :=
              Real.rpow_le_rpow (NNReal.coe_nonneg _) hω_ab (by positivity)
            dsimp only [K_bnd]
            calc (∑ j : Fin M0, C0 (j.1 + 1) * C0 (M0 - j.1)) *
                    ((ωSum (u, z) : ℝ) ^ (α / p) *
                      (ωSum (u, z) : ℝ) ^ ((((M0 + 1 : ℕ) : ℝ) - α) / p))
                ≤ (∑ j : Fin M0, C0 (j.1 + 1) * C0 (M0 - j.1)) *
                    ((ωSum (a, b) : ℝ) ^ (α / p) *
                      (ωSum (u, z) : ℝ) ^ ((((M0 + 1 : ℕ) : ℝ) - α) / p)) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le
                    (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
                    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hC0_nn _) (hC0_nn _))
              _ = _ := by ring
          have hcobX := hcob_single X hdist (fun st ↦ by
            simp only [ωSum, NNReal.coe_add]
            exact le_add_of_nonneg_right (NNReal.coe_nonneg _))
          have hcobX₀ := hcob_single X₀ (by rw [dist_self]; exact zero_le_one) (fun st ↦ by
            simp only [ωSum, NNReal.coe_add]
            exact le_add_of_nonneg_left (NNReal.coe_nonneg _))
          have hcob_diff : ∀ ⦃u v z : ℝ⦄, u ∈ Set.Icc a b → v ∈ Set.Icc a b → z ∈ Set.Icc a b →
              u ≤ v → v ≤ z → ‖RoughPath.germCoboundary (ΞX - ΞX₀) (u, v, z)‖ ≤
                (Kdiff * η) * (ωSum (u, z) : ℝ) ^ ((((M0 + 1 : ℕ) : ℝ) - α) / p) := by
            intro u v z hu hv hz huv hvz
            rw [RoughPath.germCoboundary_sub]
            refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
            rw [Pi.sub_apply]
            change |RoughPath.germCoboundary (lyonsNextGerm prevX a M0) (u, v, z) w -
              RoughPath.germCoboundary (lyonsNextGerm prevX₀ a M0) (u, v, z) w| ≤ _
            rw [lyons_germCoboundary_eq prevX M0
                (fun {_ _} h1 h2 ↦ roughSignatureLevelLeAux_zero X.1 M0 h1 h2)
                (roughSignatureLevelLeAux_properties hp X M0).1 hu hv hz w,
              lyons_germCoboundary_eq prevX₀ M0
                (fun {_ _} h1 h2 ↦ roughSignatureLevelLeAux_zero X₀.1 M0 h1 h2)
                (roughSignatureLevelLeAux_properties hp X₀ M0).1 hu hv hz w,
              neg_sub_neg, ← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            dsimp only [Kdiff]; rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hdiff1 : |prevX u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) -
                  prevX₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| ≤
                D0 (j.1 + 1) * η * (ωSum (u, z) : ℝ) ^ ((((j.1 + 1 : ℕ) : ℝ) - α) / p) := by
              have hmono_ω : (ωSum (u, v) : ℝ) ≤ (ωSum (u, z) : ℝ) := by
                exact_mod_cast hωSum.mono_endpoints hu hu hv hz le_rfl huv hvz
              have hexp_nn : 0 ≤ (((j.1 + 1 : ℕ) : ℝ) - α) / p := by
                have : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.1
                have : 0 ≤ ((j.1 + 1 : ℕ) : ℝ) - α := by linarith
                positivity
              exact ((norm_le_pi_norm (prevX u v (j.1 + 1) - prevX₀ u v (j.1 + 1)) _).trans
                (hD0_bd X hdist (j.1 + 1) (by omega) (by omega) hu.1 huv hv.2)).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
                  (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) hmono_ω hexp_nn)
                  (mul_nonneg (hD0_nn _) hη))
            have hbd2 : |prevX v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| ≤
                C0 (M0 - j.1) * (ωSum (u, z) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p) :=
              ((norm_le_pi_norm (prevX v z (M0 - j.1)) _).trans
                (hC0_bd X hdist (M0 - j.1) (by omega) (by omega) hv.1 hvz hz.2)).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (NNReal.coe_nonneg _)
                  ((le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans
                    (by exact_mod_cast hωSum.mono_endpoints hu hv hz hz huv hvz le_rfl))
                  (by positivity)) (hC0_nn _))
            have hbd1 : |prevX₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| ≤
                C0 (j.1 + 1) * (ωSum (u, z) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) :=
              ((norm_le_pi_norm (prevX₀ u v (j.1 + 1)) _).trans
                (hC0_bd X₀ (by rw [dist_self]; exact zero_le_one) (j.1 + 1) (by omega) (by omega)
                  hu.1 huv hv.2)).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (NNReal.coe_nonneg _)
                  ((le_add_of_nonneg_left (NNReal.coe_nonneg _)).trans
                    (by exact_mod_cast hωSum.mono_endpoints hu hu hv hz le_rfl huv hvz))
                  (by positivity)) (hC0_nn _))
            have hdiff2 : |prevX v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                  prevX₀ v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| ≤
                D0 (M0 - j.1) * η * (ωSum (u, z) : ℝ) ^ ((((M0 - j.1 : ℕ) : ℝ) - α) / p) := by
              have hmono_ω : (ωSum (v, z) : ℝ) ≤ (ωSum (u, z) : ℝ) := by
                exact_mod_cast hωSum.mono_endpoints hu hv hz hz huv hvz le_rfl
              have hM_ge : 1 ≤ M0 - j.1 := by have := j.isLt; omega
              have hexp_nn : 0 ≤ (((M0 - j.1 : ℕ) : ℝ) - α) / p := by
                have : (1 : ℝ) ≤ ((M0 - j.1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hM_ge
                have : 0 ≤ ((M0 - j.1 : ℕ) : ℝ) - α := by linarith
                positivity
              exact ((norm_le_pi_norm (prevX v z (M0 - j.1) - prevX₀ v z (M0 - j.1)) _).trans
                (hD0_bd X hdist (M0 - j.1) (by omega) (by omega) hv.1 hvz hz.2)).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
                  (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) hmono_ω hexp_nn)
                  (mul_nonneg (hD0_nn _) hη))
            have hsplit_eq : prevX₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                  prevX₀ v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                  prevX u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                    prevX v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) =
                -(prevX u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) -
                    prevX₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)) *
                  prevX v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                prevX₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                  (prevX v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                    prevX₀ v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)) := by ring
            rw [hsplit_eq]
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_neg, abs_mul]
            have hterm1 : |prevX u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) -
                    prevX₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| *
                  |prevX v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| ≤
                D0 (j.1 + 1) * C0 (M0 - j.1) * η *
                  (ωSum (u, z) : ℝ) ^ ((((M0 + 1 : ℕ) : ℝ) - α) / p) := by
              refine (mul_le_mul hdiff1 hbd2 (abs_nonneg _) (mul_nonneg (mul_nonneg (hD0_nn _) hη)
                (Real.rpow_nonneg (NNReal.coe_nonneg _) _))).trans_eq ?_
              have hj_le : j.1 ≤ M0 := j.isLt.le
              have hnat : j.1 + 1 + (M0 - j.1) = M0 + 1 := by omega
              have hexp : ((((j.1 + 1 : ℕ) : ℝ) - α) / p) + (((M0 - j.1 : ℕ) : ℝ) / p) =
                  (((M0 + 1 : ℕ) : ℝ) - α) / p := by
                rw [← add_div, sub_add_eq_add_sub, ← Nat.cast_add, hnat]
              calc D0 (j.1 + 1) * η * (ωSum (u, z) : ℝ) ^ ((((j.1 + 1 : ℕ) : ℝ) - α) / p) *
                      (C0 (M0 - j.1) * (ωSum (u, z) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p))
                  = D0 (j.1 + 1) * C0 (M0 - j.1) * η *
                      ((ωSum (u, z) : ℝ) ^ ((((j.1 + 1 : ℕ) : ℝ) - α) / p) *
                        (ωSum (u, z) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p)) := by ring
                _ = D0 (j.1 + 1) * C0 (M0 - j.1) * η *
                      (ωSum (u, z) : ℝ) ^ ((((M0 + 1 : ℕ) : ℝ) - α) / p) := by
                    congr 1
                    have hθ_ne : ((((M0 + 1 : ℕ) : ℝ) - α) / p) ≠ 0 := by linarith
                    have h1_ne : ((((j.1 + 1 : ℕ) : ℝ) - α) / p) ≠ 0 := by
                      have : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.1
                      have : 0 < ((j.1 + 1 : ℕ) : ℝ) - α := by linarith
                      exact div_ne_zero this.ne' (zero_lt_one.trans_le hp).ne'
                    rcases eq_or_lt_of_le (NNReal.coe_nonneg (ωSum (u, z))) with h0 | hpos
                    · rw [← h0, Real.zero_rpow h1_ne, zero_mul, Real.zero_rpow hθ_ne]
                    · rw [← Real.rpow_add hpos, hexp]
            have hterm2 : |prevX₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| *
                  |prevX v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                    prevX₀ v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| ≤
                C0 (j.1 + 1) * D0 (M0 - j.1) * η *
                  (ωSum (u, z) : ℝ) ^ ((((M0 + 1 : ℕ) : ℝ) - α) / p) := by
              have hexp_nn2 : 0 ≤ (((j.1 + 1 : ℕ) : ℝ) / p) := by positivity
              refine (mul_le_mul hbd1 hdiff2 (abs_nonneg _)
                (mul_nonneg (hC0_nn _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _))).trans_eq ?_
              have hj_le : j.1 ≤ M0 := j.isLt.le
              have hnat : j.1 + 1 + (M0 - j.1) = M0 + 1 := by omega
              have hexp : (((j.1 + 1 : ℕ) : ℝ) / p) + ((((M0 - j.1 : ℕ) : ℝ) - α) / p) =
                  (((M0 + 1 : ℕ) : ℝ) - α) / p := by
                rw [← add_div, ← add_sub_assoc, ← Nat.cast_add, hnat]
              calc C0 (j.1 + 1) * (ωSum (u, z) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) *
                      (D0 (M0 - j.1) * η * (ωSum (u, z) : ℝ) ^ ((((M0 - j.1 : ℕ) : ℝ) - α) / p))
                  = C0 (j.1 + 1) * D0 (M0 - j.1) * η *
                      ((ωSum (u, z) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) *
                        (ωSum (u, z) : ℝ) ^ ((((M0 - j.1 : ℕ) : ℝ) - α) / p)) := by ring
                _ = C0 (j.1 + 1) * D0 (M0 - j.1) * η *
                      (ωSum (u, z) : ℝ) ^ ((((M0 + 1 : ℕ) : ℝ) - α) / p) := by
                    congr 1
                    rcases eq_or_lt_of_le (NNReal.coe_nonneg (ωSum (u, z))) with h0 | hpos
                    · rw [← h0, Real.zero_rpow (by positivity), zero_mul,
                        Real.zero_rpow (by positivity)]
                    · rw [← Real.rpow_add hpos, hexp]
            exact (add_le_add hterm1 hterm2).trans_eq (by ring)
          have hs : s ∈ Set.Icc a b := ⟨has, hst.trans htb⟩
          have ht : t ∈ Set.Icc a b := ⟨has.trans hst, htb⟩
          have heqX : roughSignatureLevelLeAux X.1 (M0 + 1) s t (M0 + 1) =
              RoughPath.sewingMap ΞX (s, t) - ΞX (s, t) := by
            funext w; rw [roughSignatureLevelLeAux_succ X.1 hM0]; simp [hst, prevX, ΞX]
          have heqX₀ : roughSignatureLevelLeAux X₀.1 (M0 + 1) s t (M0 + 1) =
              RoughPath.sewingMap ΞX₀ (s, t) - ΞX₀ (s, t) := by
            funext w; rw [roughSignatureLevelLeAux_succ X₀.1 hM0]; simp [hst, prevX₀, ΞX₀]
          rw [heqX, heqX₀]
          have hsub_sew :=
            RoughPath.sewingMap_sub hωSum hωSum_cont hθ hK_bnd hK_bnd hcobX hcobX₀ hs ht
          change RoughPath.sewingMap (ΞX - ΞX₀) (s, t) =
            RoughPath.sewingMap ΞX (s, t) - RoughPath.sewingMap ΞX₀ (s, t) at hsub_sew
          have hrew : (RoughPath.sewingMap ΞX (s, t) - ΞX (s, t)) -
              (RoughPath.sewingMap ΞX₀ (s, t) - ΞX₀ (s, t)) =
              RoughPath.sewingMap (ΞX - ΞX₀) (s, t) - (ΞX - ΞX₀) (s, t) := by
            rw [hsub_sew]; simp [Pi.sub_apply]; abel
          rw [hrew]
          exact (RoughPath.norm_sewingMap_sub_le_of_control hωSum hωSum_cont hθ
            (mul_nonneg hKdiff hη) hcob_diff hs ht hst).trans_eq
            (by dsimp only [Dnext, ωSum]; push_cast; ring)
  intro M ε hε
  by_cases hab : a ≤ b
  · have hord_unif : ∀ ε' > 0, ∃ δ > 0, ∀ (X : GeometricPRoughPath d hp a b), dist X X₀ < δ →
        ∀ k ≤ M, ∀ {u v : Set.Icc a b}, u ≤ v →
          ‖roughSignature X u v k - roughSignature X₀ u v k‖ < ε' := by
      intro ε' hε'
      obtain ⟨D, hD_nn, hD_bd⟩ := hord_bd M
      set B₀ : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        (pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X₀.1 k.1) a b + 1) ^ (p / (k.1 : ℝ))
      have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ by
        exact Real.rpow_nonneg (add_nonneg (pVarOn_nonneg ..) zero_le_one) _
      set M_ctrl : ℝ := 2 * B₀ + 1
      have hM_ctrl : 0 < M_ctrl := by positivity
      let C_D : ℝ := Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ M⟩, Finset.mem_univ _⟩
        (fun k : Fin (M + 1) ↦ D k.1 * M_ctrl ^ (((k.1 : ℝ) - α) / p)) + 1
      have hC_D : 0 < C_D := by
        have h0 : 0 ≤ Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ M⟩, Finset.mem_univ _⟩
            (fun k : Fin (M + 1) ↦ D k.1 * M_ctrl ^ (((k.1 : ℝ) - α) / p)) :=
          (mul_nonneg (hD_nn 0) (Real.rpow_nonneg hM_ctrl.le _)).trans
            (Finset.le_sup' (fun k : Fin (M + 1) ↦ D k.1 * M_ctrl ^ (((k.1 : ℝ) - α) / p))
              (Finset.mem_univ ⟨0, Nat.zero_lt_succ M⟩))
        linarith
      set target : ℝ := (ε' / C_D) ^ (p / α)
      have htarget : 0 < target := Real.rpow_pos_of_pos (div_pos hε' hC_D) _
      let N_terms : ℝ := ((Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1)).card : ℝ) + 1
      have hN_terms : 0 < N_terms := by positivity
      refine ⟨min 1 (target / N_terms), lt_min zero_lt_one (div_pos htarget hN_terms),
        fun X hdist k hk {u v} huv ↦ ?_⟩
      rcases eq_or_ne k 0 with rfl | hk_ne
      · have hzero : roughSignature X u v 0 - roughSignature X₀ u v 0 = 0 := by
          funext w; rw [Pi.sub_apply, roughSignature_zero_level, roughSignature_zero_level]
          exact sub_self 1
        rwa [hzero, norm_zero]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
        have hdist1 : dist X X₀ ≤ 1 := hdist.le.trans (min_le_left _ _)
        have hbd := hD_bd X hdist1 k hk1 hk u.2.1 huv v.2.2
        have heqX : roughSignature X u v k = roughSignatureLevelLeAux X.1 M u.1 v.1 k :=
          funext fun w ↦ (roughSignatureLevelLeAux_cohere X.1 M u.1 v.1 hk w).symm
        have heqX₀ : roughSignature X₀ u v k = roughSignatureLevelLeAux X₀.1 M u.1 v.1 k :=
          funext fun w ↦ (roughSignatureLevelLeAux_cohere X₀.1 M u.1 v.1 hk w).symm
        rw [heqX, heqX₀]
        have hsum_ctrl : (roughControl X.1 (u.1, v.1) : ℝ) + (roughControl X₀.1 (u.1, v.1) : ℝ) ≤
            M_ctrl := by
          have h1 := roughControl_le_ball hp X₀.1 X.1 hdist1 u.2.1 huv v.2.2
          have h2 := roughControl_le_ball hp X₀.1 X₀.1 (by rw [dist_self]; exact zero_le_one)
            u.2.1 huv v.2.2
          linarith
        have hpow_ctrl : ((roughControl X.1 (u.1, v.1) : ℝ) + (roughControl X₀.1 (u.1, v.1) : ℝ)) ^
            (((k : ℝ) - α) / p) ≤ M_ctrl ^ (((k : ℝ) - α) / p) := by
          refine Real.rpow_le_rpow (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
            hsum_ctrl ?_
          have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
          have : 0 ≤ (k : ℝ) - α := by linarith
          positivity
        have hD_le : D k * M_ctrl ^ (((k : ℝ) - α) / p) < C_D := by
          have hsup := Finset.le_sup' (fun j : Fin (M + 1) ↦ D j.1 * M_ctrl ^ (((j.1 : ℝ) - α) / p))
            (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (M + 1)))
          dsimp only at hsup; linarith
        have hdiff_lt : (roughDiffControl X.1 X₀.1 (a, b) : ℝ) < target := by
          refine (roughDiffControl_le_of_dist hp X.1 X₀.1 hab).trans_lt ?_
          have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ j.1),
              (dist X.1 X₀.1) ^ (p / (j.1 : ℝ)) ≤ target / N_terms := fun j hj ↦ by
            have hj1 : 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
            have hq1 : 1 ≤ p / (j.1 : ℝ) := one_le_div_of_le_floor hp hj1
            have hd_nn : 0 ≤ dist X.1 X₀.1 := dist_nonneg
            have hpow1 := Real.rpow_le_rpow_of_exponent_ge' hd_nn hdist1 (by positivity) hq1
            rw [Real.rpow_one] at hpow1
            exact hpow1.trans (hdist.le.trans (min_le_right _ _))
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ j.1),
                (dist X.1 X₀.1) ^ (p / (j.1 : ℝ))
              ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ j.1),
                  (target / N_terms) := Finset.sum_le_sum hterm
            _ = ((Finset.univ.filter (fun j : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ j.1)).card : ℝ) *
                  (target / N_terms) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ < N_terms * (target / N_terms) := by gcongr; linarith
            _ = target := mul_div_cancel₀ target hN_terms.ne'
        have hη_lt : (roughDiffControl X.1 X₀.1 (a, b) : ℝ) ^ (α / p) < ε' / C_D := by
          have hp_pos : 0 < p := zero_lt_one.trans_le hp
          have hpow := Real.rpow_lt_rpow (NNReal.coe_nonneg _) hdiff_lt (div_pos hα_pos hp_pos)
          simpa [target, ← Real.rpow_mul (div_pos hε' hC_D).le, hp_pos.ne', hα_pos.ne'] using hpow
        calc ‖roughSignatureLevelLeAux X.1 M u.1 v.1 k -
              roughSignatureLevelLeAux X₀.1 M u.1 v.1 k‖
            ≤ D k * (roughDiffControl X.1 X₀.1 (a, b) : ℝ) ^ (α / p) *
                ((roughControl X.1 (u.1, v.1) : ℝ) + (roughControl X₀.1 (u.1, v.1) : ℝ)) ^
                  (((k : ℝ) - α) / p) := hbd
          _ ≤ (D k * M_ctrl ^ (((k : ℝ) - α) / p)) *
                (roughDiffControl X.1 X₀.1 (a, b) : ℝ) ^ (α / p) := by
              have hmul : (D k * (roughDiffControl X.1 X₀.1 (a, b) : ℝ) ^ (α / p)) *
                    ((roughControl X.1 (u.1, v.1) : ℝ) + (roughControl X₀.1 (u.1, v.1) : ℝ)) ^
                      (((k : ℝ) - α) / p) ≤
                  (D k * (roughDiffControl X.1 X₀.1 (a, b) : ℝ) ^ (α / p)) *
                    M_ctrl ^ (((k : ℝ) - α) / p) :=
                mul_le_mul_of_nonneg_left hpow_ctrl (mul_nonneg (hD_nn k)
                  (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
              exact hmul.trans_eq (by ring)
          _ ≤ C_D * (roughDiffControl X.1 X₀.1 (a, b) : ℝ) ^ (α / p) :=
              mul_le_mul_of_nonneg_right hD_le.le (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
          _ < C_D * (ε' / C_D) := mul_lt_mul_of_pos_left hη_lt hC_D
          _ = ε' := mul_div_cancel₀ ε' hC_D.ne'
    have hinv_eq : ∀ (X : GeometricPRoughPath d hp a b) (s t : Set.Icc a b),
        roughSignature X s t = fullTensorInv (roughSignature X t s) := fun X s t ↦ by
      have h1 := roughSignature_chen X t s t
      rw [roughSignature_diag] at h1
      have h3 := congrArg (fullTensorMul (fullTensorInv (roughSignature X t s))) h1
      rw [← fullTensorMul_assoc,
        fullTensorInv_fullTensorMul (fun w ↦ roughSignature_zero_level X t s w),
        fullTensorOne_mul, mul_fullTensorOne] at h3
      exact h3
    have hX₀_ord_bd : ∀ j : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ {u v : Set.Icc a b}, u ≤ v →
        ‖roughSignature X₀ u v j‖ ≤ R := fun j ↦ by
      cases j with
      | zero =>
        refine ⟨2, zero_lt_two, fun {u v} _ ↦ ?_⟩
        refine (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun w ↦ ?_
        rw [roughSignature_zero_level]; norm_num
      | succ m =>
        obtain ⟨C_m, hCm0, hCm⟩ := (roughSignatureLevelLeAux_properties hp X₀ (m + 1)).2
          (m + 1) (by omega) le_rfl
        refine ⟨C_m * (roughControl X₀.1 (a, b) : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p) + 1,
          by have := mul_nonneg hCm0
              (Real.rpow_nonneg (NNReal.coe_nonneg (roughControl X₀.1 (a, b)))
                (((m + 1 : ℕ) : ℝ) / p)); linarith,
          fun {u v} huv ↦ ?_⟩
        have heq : roughSignature X₀ u v (m + 1) =
            roughSignatureLevelLeAux X₀.1 (m + 1) u.1 v.1 (m + 1) := rfl
        rw [heq]
        have hω0 := isControlOn_roughControl X₀.1
        have hmono : (roughControl X₀.1 (u.1, v.1) : ℝ) ≤ (roughControl X₀.1 (a, b) : ℝ) := by
          exact_mod_cast hω0.mono_endpoints (Set.left_mem_Icc.mpr hab) u.2 v.2
            (Set.right_mem_Icc.mpr hab) u.2.1 huv v.2.2
        have hpow_le : (roughControl X₀.1 (u.1, v.1) : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p) ≤
            (roughControl X₀.1 (a, b) : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p) :=
          Real.rpow_le_rpow (NNReal.coe_nonneg _) hmono (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hpow_le hCm0
        exact (hCm u.2.1 huv v.2.2).trans (hmul.trans (le_add_of_nonneg_right zero_le_one))
    have hinv_diff : ∀ N : ℕ, ∀ η > 0, ∃ γ > 0, ∀ (X : GeometricPRoughPath d hp a b),
        (∀ j ≤ N, ∀ {u v : Set.Icc a b}, u ≤ v →
          ‖roughSignature X u v j - roughSignature X₀ u v j‖ < γ) →
        ∀ k ≤ N, ∀ {u v : Set.Icc a b}, u ≤ v →
          ‖fullTensorInv (roughSignature X u v) k - fullTensorInv (roughSignature X₀ u v) k‖ <
            η := by
      intro N
      induction N using Nat.strong_induction_on with
      | ind N ihN =>
        intro η hη
        cases N with
        | zero =>
          refine ⟨1, zero_lt_one, fun X _ k hk {u v} _ ↦ ?_⟩
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
          have hz : fullTensorInv (roughSignature X u v) 0 -
              fullTensorInv (roughSignature X₀ u v) 0 = 0 := by
            funext w; simp [fullTensorInv_zero]
          rwa [hz, norm_zero]
        | succ m =>
          choose R_sig hRsig_pos hRsig using fun r : Fin (m + 2) ↦ hX₀_ord_bd r.1
          have hRinv : ∃ R_inv : ℝ, 0 < R_inv ∧ ∀ r ≤ m, ∀ {u v : Set.Icc a b}, u ≤ v →
              ‖fullTensorInv (roughSignature X₀ u v) r‖ ≤ R_inv := by
            have h1 : ∀ r : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ {u v : Set.Icc a b}, u ≤ v →
                ‖fullTensorInv (roughSignature X₀ u v) r‖ ≤ R := fun r ↦ by
              induction r using Nat.strong_induction_on with
              | ind r ihr =>
                cases r with
                | zero =>
                  refine ⟨2, zero_lt_two, fun {u v} _ ↦ ?_⟩
                  refine (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun w ↦ ?_
                  simp [fullTensorInv_zero]
                | succ r0 =>
                  choose R1 hR1_pos hR1 using fun j : Fin (r0 + 1) ↦ hX₀_ord_bd (j.1 + 1)
                  choose R2 hR2_pos hR2 using fun j : Fin (r0 + 1) ↦ ihr (r0 - j.1) (by omega)
                  refine ⟨∑ j : Fin (r0 + 1), R1 j * R2 j + 1, by
                    have hsum0 : 0 ≤ ∑ j : Fin (r0 + 1), R1 j * R2 j :=
                      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hR1_pos j).le (hR2_pos j).le
                    linarith, fun {u v} huv ↦ ?_⟩
                  refine (pi_norm_le_iff_of_nonneg (by
                    have hsum0 : 0 ≤ ∑ j : Fin (r0 + 1), R1 j * R2 j :=
                      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hR1_pos j).le (hR2_pos j).le
                    linarith)).mpr fun w ↦ ?_
                  rw [fullTensorInv_succ, Real.norm_eq_abs, abs_neg]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (le_add_of_nonneg_right zero_le_one)
                  rw [abs_mul]
                  exact mul_le_mul ((norm_le_pi_norm _ _).trans (hR1 j huv))
                    ((norm_le_pi_norm _ _).trans (hR2 j huv)) (abs_nonneg _) (hR1_pos j).le
            choose Rr hRr_pos hRr using fun r : Fin (m + 1) ↦ h1 r.1
            refine ⟨Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ Rr + 1, by
              have h0 := (hRr_pos 0).le.trans (Finset.le_sup' Rr (Finset.mem_univ 0))
              linarith, fun r hr {u v} huv ↦ ?_⟩
            exact (hRr ⟨r, Nat.lt_succ_of_le hr⟩ huv).trans
              ((Finset.le_sup' Rr (Finset.mem_univ ⟨r, Nat.lt_succ_of_le hr⟩)).trans (by linarith))
          obtain ⟨R_inv, hRinv_pos, hRinv_bd⟩ := hRinv
          set R_sig_max : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ R_sig + 1
          have hRsig_max : 0 < R_sig_max := by
            have := (hRsig_pos 0).le.trans (Finset.le_sup' R_sig (Finset.mem_univ 0)); linarith
          set K_inv : ℝ := ((m + 1 : ℕ) : ℝ) * (R_sig_max + 1 + R_inv) + 1
          have hK_inv : 0 < K_inv := by positivity
          obtain ⟨γ1, hγ1, ih1⟩ := ihN m (Nat.lt_succ_self m) (min 1 (η / (2 * K_inv)))
            (lt_min zero_lt_one (div_pos hη (by positivity)))
          refine ⟨min (min γ1 1) (η / (2 * K_inv)),
            lt_min (lt_min hγ1 zero_lt_one) (div_pos hη (by positivity)),
            fun X hclose k hk {u v} huv ↦ ?_⟩
          rcases le_or_gt k m with hkm | hkm
          · have hclose_m : ∀ j ≤ m, ∀ {u' v' : Set.Icc a b}, u' ≤ v' →
                ‖roughSignature X u' v' j - roughSignature X₀ u' v' j‖ < γ1 := fun j hj _ _ huv' ↦
              (hclose j (hj.trans (Nat.le_succ m)) huv').trans_le
                ((min_le_left _ _).trans (min_le_left _ _))
            have hdiv : η / (2 * K_inv) ≤ η := by
              have h2K : 1 ≤ 2 * K_inv := by dsimp only [K_inv]; nlinarith
              exact div_le_self hη.le h2K
            exact (ih1 X hclose_m k hkm huv).trans_le ((min_le_right _ _).trans hdiv)
          · have hkm1 : k = m + 1 := by omega
            subst hkm1
            have hclose_m : ∀ j ≤ m, ∀ {u' v' : Set.Icc a b}, u' ≤ v' →
                ‖roughSignature X u' v' j - roughSignature X₀ u' v' j‖ < γ1 := fun j hj _ _ huv' ↦
              (hclose j (hj.trans (Nat.le_succ m)) huv').trans_le
                ((min_le_left _ _).trans (min_le_left _ _))
            refine (pi_norm_lt_iff hη).mpr fun w ↦ ?_
            rw [Real.norm_eq_abs, Pi.sub_apply, fullTensorInv_succ, fullTensorInv_succ,
              neg_sub_neg, ← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
            have hterm : ∀ j : Fin (m + 1),
                |roughSignature X₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                    fullTensorInv (roughSignature X₀ u v) (m - j.1)
                      (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                  roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                    fullTensorInv (roughSignature X u v) (m - j.1)
                      (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| <
                η / ((m + 1 : ℕ) : ℝ) := fun j ↦ by
              have hsplit : roughSignature X₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                    fullTensorInv (roughSignature X₀ u v) (m - j.1)
                      (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                  roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                    fullTensorInv (roughSignature X u v) (m - j.1)
                      (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) =
                  -(roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) -
                      roughSignature X₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)) *
                    fullTensorInv (roughSignature X₀ u v) (m - j.1)
                      (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                  roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                    (fullTensorInv (roughSignature X u v) (m - j.1)
                        (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                      fullTensorInv (roughSignature X₀ u v) (m - j.1)
                        (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)) := by ring
              rw [hsplit]
              refine (abs_sub _ _).trans_lt ?_
              rw [abs_mul, abs_neg, abs_mul]
              have hd1 : |roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) -
                    roughSignature X₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| <
                  η / (2 * K_inv) :=
                ((norm_le_pi_norm (roughSignature X u v (j.1 + 1) -
                  roughSignature X₀ u v (j.1 + 1)) _).trans_lt
                  (hclose (j.1 + 1) (by omega) huv)).trans_le (min_le_right _ _)
              have hb2 : |fullTensorInv (roughSignature X₀ u v) (m - j.1)
                    (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| ≤ R_inv :=
                (norm_le_pi_norm _ _).trans (hRinv_bd (m - j.1) (Nat.sub_le m j.1) huv)
              have hd2 : |fullTensorInv (roughSignature X u v) (m - j.1)
                      (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                    fullTensorInv (roughSignature X₀ u v) (m - j.1)
                      (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| <
                  η / (2 * K_inv) :=
                ((norm_le_pi_norm (fullTensorInv (roughSignature X u v) (m - j.1) -
                  fullTensorInv (roughSignature X₀ u v) (m - j.1)) _).trans_lt
                  (ih1 X hclose_m (m - j.1) (Nat.sub_le m j.1) huv)).trans_le (min_le_right _ _)
              have hb1 : |roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| ≤
                  R_sig_max + 1 := by
                have hdiff1 : |roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) -
                      roughSignature X₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| ≤ 1 :=
                  ((norm_le_pi_norm (roughSignature X u v (j.1 + 1) -
                    roughSignature X₀ u v (j.1 + 1)) _).trans
                    (hclose (j.1 + 1) (by omega) huv).le).trans
                    ((min_le_left _ _).trans (min_le_right _ _))
                have hb0 : |roughSignature X₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| ≤
                    R_sig_max :=
                  ((norm_le_pi_norm _ _).trans (hRsig ⟨j.1 + 1, by omega⟩ huv)).trans
                    ((Finset.le_sup' R_sig (Finset.mem_univ ⟨j.1 + 1, by omega⟩)).trans
                      (le_add_of_nonneg_right zero_le_one))
                have htri := abs_sub_abs_le_abs_sub
                  (roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩))
                  (roughSignature X₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩))
                linarith [htri]
              have ht1 : |roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) -
                      roughSignature X₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| *
                    |fullTensorInv (roughSignature X₀ u v) (m - j.1)
                      (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| ≤
                  (η / (2 * K_inv)) * R_inv :=
                mul_le_mul hd1.le hb2 (abs_nonneg _) (by positivity)
              have ht2 : |roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| *
                    |fullTensorInv (roughSignature X u v) (m - j.1)
                        (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                      fullTensorInv (roughSignature X₀ u v) (m - j.1)
                        (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| <
                  (R_sig_max + 1) * (η / (2 * K_inv)) := by
                have hpos : 0 < R_sig_max + 1 := by linarith
                calc |roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| * _
                    ≤ (R_sig_max + 1) * _ :=
                      mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
                  _ < (R_sig_max + 1) * (η / (2 * K_inv)) :=
                      mul_lt_mul_of_pos_left hd2 hpos
              have hsum_lt : (η / (2 * K_inv)) * R_inv + (R_sig_max + 1) * (η / (2 * K_inv)) <
                  η / ((m + 1 : ℕ) : ℝ) := by
                have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
                calc (η / (2 * K_inv)) * R_inv + (R_sig_max + 1) * (η / (2 * K_inv))
                    = (η / (2 * K_inv)) * (R_sig_max + 1 + R_inv) := by ring
                  _ < (η / (2 * K_inv)) * ((2 * K_inv) / ((m + 1 : ℕ) : ℝ)) := by
                      refine mul_lt_mul_of_pos_left ?_ (div_pos hη (by positivity))
                      rw [lt_div_iff₀ hm1]
                      dsimp only [K_inv]; nlinarith
                  _ = η / ((m + 1 : ℕ) : ℝ) := by field_simp [K_inv, hm1.ne']
              linarith
            calc ∑ j : Fin (m + 1),
                  |roughSignature X₀ u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                      fullTensorInv (roughSignature X₀ u v) (m - j.1)
                        (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
                    roughSignature X u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                      fullTensorInv (roughSignature X u v) (m - j.1)
                        (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)|
                < ∑ _j : Fin (m + 1), (η / ((m + 1 : ℕ) : ℝ)) :=
                  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hterm j
              _ = η := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                  exact mul_div_cancel₀ η (by positivity)
    obtain ⟨γ, hγ, hγ_bd⟩ := hinv_diff M ε hε
    obtain ⟨δ, hδ, hδ_bd⟩ := hord_unif (min ε γ) (lt_min hε hγ)
    refine ⟨δ, hδ, fun X hdist k hk s t ↦ ?_⟩
    rcases le_total s t with hst | hts
    · exact (hδ_bd X hdist k hk hst).trans_le (min_le_left _ _)
    · rw [hinv_eq X s t, hinv_eq X₀ s t]
      exact hγ_bd X (fun j hj {u v} huv ↦ (hδ_bd X hdist j hj huv).trans_le (min_le_right _ _))
        k hk hts
  · refine ⟨1, zero_lt_one, fun _ _ _ _ s _ ↦ absurd (s.2.1.trans s.2.2) hab⟩

/-- **Continuity of Lyons's extension in $\mathbf{X}$**: for every level $k \ge 0$ and fixed
$s, t \in [a, b]$, the map $\mathbf{X} \mapsto S(\mathbf{X})_{s, t}^{(k)}$ is continuous on
`GeometricPRoughPath d hp a b`. -/
theorem continuous_roughSignature_level {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (s t : Set.Icc a b) (k : ℕ) :
    Continuous (fun X : GeometricPRoughPath d hp a b ↦ roughSignature X s t k) :=
  Metric.continuous_iff.mpr fun X₀ ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := roughSignature_tendstoUniformly_level hp X₀ k ε hε
    exact ⟨δ, hδ, fun {X} hdist ↦ h X hdist k le_rfl s t⟩

/-- **Joint continuity in time** of every level $k$ of `roughSignature`:
for any geometric $p$-rough path $\mathbf{X}$, $t \mapsto S(\mathbf{X})_{s, t}^{(k)}$ is
continuous on $[a, b]$. -/
theorem continuous_roughSignature_time {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (X : GeometricPRoughPath d hp a b) (s : Set.Icc a b) (k : ℕ) :
    Continuous (fun t : Set.Icc a b ↦ roughSignature X s t k) := by
  refine continuous_iff_seqContinuous.mpr fun t_seq t₀ ht_lim ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ := roughSignature_tendstoUniformly_level hp X k (ε / 3) (by positivity)
  obtain ⟨Z, hZ_mem, hZ_tend⟩ := mem_closure_iff_seq_limit.mp X.2
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hZ_tend δ hδ
  obtain ⟨z, hz, hZ_eq⟩ := hZ_mem N₁
  let Zg : GeometricPRoughPath d hp a b := smoothGeometricPRoughPath hp a b z hz
  have hZg_eq : Zg.1 = Z N₁ := hZ_eq.symm
  have hdist_Zg : dist Zg X < δ := by
    change dist Zg.1 X.1 < δ; rw [hZg_eq]; exact hN₁ N₁ le_rfl
  have hcont_Zg : Continuous (fun r : Set.Icc a b ↦ roughSignature Zg s r k) := by
    have heq : (fun r : Set.Icc a b ↦ roughSignature Zg s r k) =
        fun r : Set.Icc a b ↦ smoothSignatureLevel z k s.1 r.1 := funext fun r ↦ by
      rw [roughSignature_smooth hp z hz s r]; rfl
    rw [heq]
    exact continuous_pi fun w ↦
      (continuous_smoothSignatureLevel hz k s.1 w).comp continuous_subtype_val
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hcont_Zg.continuousAt.tendsto.comp ht_lim)
    (ε / 3) (by positivity)
  refine ⟨N₂, fun n hn ↦ ?_⟩
  have h1 : dist (roughSignature X s (t_seq n) k) (roughSignature Zg s (t_seq n) k) < ε / 3 := by
    rw [dist_eq_norm, norm_sub_rev]; exact hδ_bd Zg hdist_Zg k le_rfl s (t_seq n)
  have h2 : dist (roughSignature Zg s (t_seq n) k) (roughSignature Zg s t₀ k) < ε / 3 := hN₂ n hn
  have h3 : dist (roughSignature Zg s t₀ k) (roughSignature X s t₀ k) < ε / 3 := by
    rw [dist_eq_norm]; exact hδ_bd Zg hdist_Zg k le_rfl s t₀
  calc dist (roughSignature X s (t_seq n) k) (roughSignature X s t₀ k)
      ≤ dist (roughSignature X s (t_seq n) k) (roughSignature Zg s (t_seq n) k) +
          dist (roughSignature Zg s (t_seq n) k) (roughSignature X s t₀ k) := dist_triangle ..
    _ ≤ dist (roughSignature X s (t_seq n) k) (roughSignature Zg s (t_seq n) k) +
          (dist (roughSignature Zg s (t_seq n) k) (roughSignature Zg s t₀ k) +
            dist (roughSignature Zg s t₀ k) (roughSignature X s t₀ k)) :=
        add_le_add_right (dist_triangle (roughSignature Zg s (t_seq n) k)
          (roughSignature Zg s t₀ k) (roughSignature X s t₀ k)) _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- **Group-likeness of `roughSignature`**: for every geometric $p$-rough path
$\mathbf{X} \in \mathscr{C}^p_g([a, b], \mathbb{R}^d)$ and every $s, t \in [a, b]$,
$S(\mathbf{X})_{s, t} \in G(\mathbb{R}^d)$ (`IsGroupLike (roughSignature X s t)`). -/
theorem isGroupLike_roughSignature {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (X : GeometricPRoughPath d hp a b) (s t : Set.Icc a b) :
    IsGroupLike (roughSignature X s t) := by
  obtain ⟨Z, hZ_mem, hZ_tend⟩ := mem_closure_iff_seq_limit.mp X.2
  choose zn hzn hZ_eq using hZ_mem
  have hgl : ∀ n,
      IsGroupLike (roughSignature (smoothGeometricPRoughPath hp a b (zn n) (hzn n)) s t) :=
    fun n ↦ by
      rw [roughSignature_smooth hp (zn n) (hzn n) s t]
      exact isGroupLike_smoothFullSignature (hzn n) s.1 t.1
  have hlim : ∀ k w, Tendsto
      (fun n ↦ roughSignature (smoothGeometricPRoughPath hp a b (zn n) (hzn n)) s t k w)
      atTop (𝓝 (roughSignature X s t k w)) := fun k w ↦ by
    have hcont : Continuous (fun Y : GeometricPRoughPath d hp a b ↦ roughSignature Y s t k w) :=
      (continuous_apply w).comp (continuous_roughSignature_level hp s t k)
    have hZ_lim : Tendsto
        (fun n ↦ smoothGeometricPRoughPath hp a b (zn n) (hzn n)) atTop (𝓝 X) := by
      rw [tendsto_subtype_rng]
      have hZ_eq' : (fun n ↦ (smoothGeometricPRoughPath hp a b (zn n) (hzn n)).1) = Z :=
        funext fun n ↦ (hZ_eq n).symm
      rw [hZ_eq']
      exact hZ_tend
    exact hcont.continuousAt.tendsto.comp hZ_lim
  exact isGroupLike_of_tendsto (Eventually.of_forall hgl) hlim

end ContinuityAndGroupLike

end ProbabilityTheory
