module

public import PaperLib.Probability.EmpiricalProcess.VCSubgraphMaximal

import PaperLib.Probability.EmpiricalProcess.Bousquet
import PaperLib.Probability.EmpiricalProcess.TalagrandInequality
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Localized VC-Subgraph Complexity and Fast-Rate Empirical Least-Squares Oracle Inequalities

Non-asymptotic localized empirical process theory and fast-rate excess risk oracle bounds for
empirical risk minimization with squared loss over bounded VC-subgraph (bounded pseudo-dimension)
function classes $\mathcal{F} \subseteq (\alpha \to \mathbb{R})$:
1. **Localized VC-subgraph complexity** (`\label{sec:vcls_localized}`,
   `\label{thm:vcls_localized_bound}`): empirical $L^2(\hat{P}_x)$ Dudley chaining plus
   Ledoux–Talagrand variance comparison yields
   $\mathbb{E}\|\hat{P}_X - P\|_{\mathcal{G}_r} \lesssim r \sqrt{(d+1)\log(n+2)/n} +
   B (d+1)\log(n+2)/n$.
2. **Bousquet concentration and dyadic peeling** (`\label{sec:vcls_peeling}`,
   `\label{thm:vcls_high_prob_oracle}`): Talagrand contraction for $(f - f_0)^2$, Bousquet's
   upper-tail inequality on $L^2(P)$-shells, and dyadic peeling over $r_k = 2^{k+1} \rho$.
3. **Expected fast-rate oracle bound** (`\label{sec:vcls_oracle}`,
   `\label{thm:vcls_fast_rate_oracle}`): layer-cake integration establishes the Massart–Nédélec /
   Klemelä fast-rate oracle inequality
   $\mathbb{E}\| \hat{f}_X - f_0 \|_{L^2(P)}^2 \le 2 \inf_{f \in \mathcal{F}}
   \|f - f_0\|_{L^2(P)}^2 + C (B^2 + B) \frac{(d + 1) \log(n + 2)}{n} + 2 \varepsilon$.
4. **Non-vacuity witness** (`\label{sec:vcls_witnesses}`, `\label{prop:vcls_witnesses}`):
   concrete `[Nontrivial]` witness on $(\mathbb{R}, \mu_{\mathrm{rad}})$.

## Main declarations

- `ProbabilityTheory.HasPseudoDimLe.insert_zero`,
  `ProbabilityTheory.HasPseudoDimLe.integral_empiricalSupDiscrepancy_localized_le`.
- `ProbabilityTheory.HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_localized_ge_le`,
  `ProbabilityTheory.HasPseudoDimLe.measureReal_empiricalLeastSquares_oracle_le`.
- `ProbabilityTheory.HasPseudoDimLe.integral_empiricalLeastSquares_oracle_le`,
  `ProbabilityTheory.HasPseudoDimLe.integral_empiricalLeastSquares_oracle_le_sInf`.
- `ProbabilityTheory.exists_vcLeastSquares_fastRate_witness`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Localized VC-Subgraph Complexity Bound -/

section LocalizedVC

/-- Inserting the zero function into a class of pseudo-dimension at most $d$ yields a class of
pseudo-dimension at most $d + 1$. -/
theorem HasPseudoDimLe.insert_zero {α : Type*} {ℱ : Set (α → ℝ)} {d : ℕ}
    (hp : HasPseudoDimLe ℱ d) : HasPseudoDimLe (insert (0 : α → ℝ) ℱ) (d + 1) := by
  classical
  rw [hasPseudoDimLe_def] at hp ⊢
  intro S hS hshat
  obtain ⟨p₀, hp₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine hp (S.erase p₀) (by rw [Finset.card_erase_of_mem hp₀S, hS]; omega) fun T hT ↦ ?_
  have hp₀_not_T : p₀ ∉ T := fun hp₀T ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp (hT hp₀T))).1 rfl
  have hT_sub_S : T ⊆ (S : Set (α × ℝ)) :=
    hT.trans (Finset.coe_subset.mpr (Finset.erase_subset _ _))
  obtain ⟨C₁, hC₁_mem, hEq₁⟩ := hshat hT_sub_S
  obtain ⟨C₂, hC₂_mem, hEq₂⟩ := hshat (insert_subset (Finset.mem_coe.mpr hp₀S) hT_sub_S)
  have hC_ne : C₁ ≠ C₂ := fun hC ↦ hp₀_not_T ((hEq₁.symm.trans (hC ▸ hEq₂)) ▸ mem_insert p₀ T)
  obtain ⟨C, hC_mem, hC_eq⟩ : ∃ C ∈ subgraphClass ℱ, (S : Set (α × ℝ)) ∩ C = T ∨
      (S : Set (α × ℝ)) ∩ C = insert p₀ T := by
    rcases mem_subgraphClass_iff.mp hC₁_mem with ⟨f₁, rfl | hf₁', rfl⟩
    · rcases mem_subgraphClass_iff.mp hC₂_mem with ⟨f₂, rfl | hf₂', rfl⟩
      · exact absurd rfl hC_ne
      · exact ⟨subgraphSet f₂, subgraphSet_mem_subgraphClass hf₂', Or.inr hEq₂⟩
    · exact ⟨subgraphSet f₁, subgraphSet_mem_subgraphClass hf₁', Or.inl hEq₁⟩
  refine ⟨C, hC_mem, Subset.antisymm ?_ ?_⟩
  · rintro q ⟨hqS', hqC⟩
    have hq_ne : q ≠ p₀ := (Finset.mem_erase.mp (Finset.mem_coe.mp hqS')).1
    have hqS : q ∈ (S : Set (α × ℝ)) := Finset.coe_subset.mpr (Finset.erase_subset _ _) hqS'
    rcases hC_eq with h1 | h2
    · exact h1 ▸ ⟨hqS, hqC⟩
    · exact (mem_insert_iff.mp (h2 ▸ ⟨hqS, hqC⟩)).resolve_left hq_ne
  · intro q hqT
    refine ⟨Finset.mem_coe.mpr (Finset.mem_coe.mp (hT hqT)), ?_⟩
    exact hC_eq.elim (fun h1 ↦ (h1.symm ▸ hqT).2) (fun h2 ↦ (h2.symm ▸ mem_insert_of_mem p₀ hqT).2)

private lemma half_le_log_add_two (n : ℕ) : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
  have h1 : Real.exp 1 ≤ 4 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := (sq_le_sq₀ (Real.exp_pos _).le zero_le_two).mp
    (by rw [← Real.exp_nat_mul]; norm_num; linarith)
  simpa using Real.log_le_log (Real.exp_pos _)
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : Real.exp (1 / 2 : ℝ) ≤ (n : ℝ) + 2)

private lemma integrable_of_abs_le_const {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hbdd : ∀ z, |f z| ≤ B) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all P fun z ↦ by simpa using hbdd z)

private lemma integrable_sq_of_abs_le_const {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hbdd : ∀ z, |f z| ≤ B) :
    Integrable (fun z ↦ (f z) ^ 2) P :=
  Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (B ^ 2) (ae_of_all P fun z ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f z)), ← sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (hbdd z) 2)

private lemma integral_sq_sub_mean_sq {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hbdd : ∀ z, |f z| ≤ B) :
    ∫ y, (f y - ∫ z, f z ∂P) ^ 2 ∂P = (∫ y, (f y) ^ 2 ∂P) - (∫ z, f z ∂P) ^ 2 := by
  have h1 := integrable_of_abs_le_const P hf hbdd
  have h2 := integrable_sq_of_abs_le_const P hf hbdd
  rw [show (fun y : α ↦ (f y - ∫ z, f z ∂P) ^ 2) =
      fun y ↦ (f y) ^ 2 - 2 * (∫ z, f z ∂P) * f y + (∫ z, f z ∂P) ^ 2 from funext fun _ ↦ by ring,
    integral_add (f := fun y ↦ (f y) ^ 2 - 2 * (∫ z, f z ∂P) * f y)
      (g := fun _ ↦ (∫ z, f z ∂P) ^ 2) (h2.sub (h1.const_mul _)) (integrable_const _),
    integral_sub (f := fun y ↦ (f y) ^ 2) (g := fun y ↦ 2 * (∫ z, f z ∂P) * f y)
      h2 (h1.const_mul _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring

private lemma sum_sq_le_card_mul_sq {n : ℕ} {g : Fin n → ℝ} {C : ℝ} (hg : ∀ i, |g i| ≤ C) :
    ∑ i : Fin n, (g i) ^ 2 ≤ (n : ℝ) * C ^ 2 :=
  (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ C ^ 2) fun i _ ↦ by
    rw [← sq_abs (g i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg i) 2).trans_eq (by simp)

private lemma integrable_iSup_sum_sq {α ι : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] [Nonempty ι] [Countable ι] {n : ℕ} {G : ι → α → ℝ}
    (hmeas : ∀ j, Measurable (G j)) {C : ℝ} (hbdd : ∀ j z, |G j z| ≤ C) :
    Integrable (fun x : Fin n → α ↦ ⨆ j : ι, ∑ i : Fin n, (G j (x i)) ^ 2)
      (Measure.pi (fun _ : Fin n ↦ P)) :=
  Integrable.of_bound
    (Measurable.iSup fun j : ι ↦ Finset.measurable_sum Finset.univ fun i _ ↦
      ((hmeas j).comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
    ((n : ℝ) * C ^ 2) (ae_of_all _ fun x ↦ by
      have hnn : 0 ≤ ⨆ j : ι, ∑ i : Fin n, (G j (x i)) ^ 2 :=
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans
          (le_ciSup ⟨(n : ℝ) * C ^ 2, by
            rintro _ ⟨j, rfl⟩; exact sum_sq_le_card_mul_sq fun i ↦ hbdd j (x i)⟩
            (Classical.arbitrary ι))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact ciSup_le fun j ↦ sum_sq_le_card_mul_sq fun i ↦ hbdd j (x i))

private lemma abs_rad_avg_le_empiricalL2 {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    (g : α → ℝ) (ε : Fin n → ℤˣ) :
    |((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)| ≤
      empiricalL2Dist x g 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (sq_le_sq₀ (abs_nonneg _) (empiricalL2Dist_nonneg _ _ _)).mp ?_
  rw [empiricalL2Dist_sq, empiricalExpectation_def, Fintype.card_fin, abs_mul, mul_pow,
    abs_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_pow, sq_abs]
  simp only [Pi.zero_apply, sub_zero]
  have hcs : (∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (x i)) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, (g (x i)) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n ↦ ((ε i : ℤ) : ℝ)) (fun i : Fin n ↦ g (x i))
    have hunit : ∑ i : Fin n, (((ε i : ℤ) : ℝ)) ^ 2 = (n : ℝ) := by
      have hterm : ∀ i : Fin n, (((ε i : ℤ) : ℝ)) ^ 2 = 1 := fun i ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      simp [hterm]
    rwa [hunit] at h1
  calc ((n : ℝ) ^ 2)⁻¹ * (∑ i, ((ε i : ℤ) : ℝ) * g (x i)) ^ 2
      ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∑ i, (g (x i)) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (n : ℝ)⁻¹ * ∑ i, (g (x i)) ^ 2 := by field_simp [hn_pos.ne']

private lemma absEmpiricalRademacherComplexity_localized_finset_le {α : Type*} {n d : ℕ}
    (hn : 0 < n) {𝒢 : Set (α → ℝ)} (hpdim : HasPseudoDimLe 𝒢 (d + 1)) (_h0 : (0 : α → ℝ) ∈ 𝒢)
    {B R : ℝ} (hB : 0 < B) (hR_le_B : R ≤ B) (hR_large : B / (n : ℝ) < R)
    (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ B) (x : Fin n → α)
    (heL2_le_R : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ R)
    {S : Finset (α → ℝ)} (hS0 : (0 : α → ℝ) ∈ S) (hS_sub : (S : Set (α → ℝ)) ⊆ 𝒢) :
    absEmpiricalRademacherComplexity (S : Set (α → ℝ)) x ≤
      432 * √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) * R := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) := half_le_log_add_two n
  have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hR_pos : 0 < R := lt_trans (by positivity) hR_large
  let D : ℝ := 2 * R
  have hD_pos : 0 < D := by positivity
  have hdud := absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral x hS0
    hD_pos.le fun f hf g hg ↦ (empiricalL2Dist_triangle x f 0 g).trans
      (by rw [empiricalL2Dist_comm x 0 g]; linarith [heL2_le_R f (hS_sub hf),
        heL2_le_R g (hS_sub hg)])
  rw [Fintype.card_fin] at hdud
  let A : Set (EmpiricalL2 x) := toEmpiricalL2 x '' (S : Set (α → ℝ))
  let Fconst : α → ℝ := fun _ ↦ B
  have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have henvB : ∀ g ∈ 𝒢, ∀ i : Fin n, |g (x i)| ≤ Fconst (x i) := fun g hg i ↦ hbdd g hg (x i)
  have hFB_eq : empiricalL2Dist x Fconst 0 = B := by
    rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
    simp only [Fconst, Pi.zero_apply, sub_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hn_pos.ne', Real.sqrt_sq hB.le]
  let g_int : ℝ → ℝ := fun ε ↦
    √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2)) * (12 + 3 * (ε / D) ^ (-1 / 2 : ℝ))
  have hint_lhs : IntervalIntegrable
      (fun ε ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))))
      volume 0 D :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hD_pos.le).mpr
      (integrableOn_absDudleyEntropyIntegrand_of_finite (S.finite_toSet.image _) D)
  have hint_comp : IntervalIntegrable (fun ε : ℝ ↦ (ε / D) ^ (-1 / 2 : ℝ)) volume 0 D := by
    refine ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul
      (D ^ (1 / 2 : ℝ))).congr fun ε hε ↦ ?_
    rw [Set.uIoc_of_le hD_pos.le] at hε
    rw [Real.div_rpow hε.1.le hD_pos.le, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg hD_pos.le, div_inv_eq_mul, mul_comm]
  have hint_rhs : IntervalIntegrable g_int volume 0 D :=
    ((intervalIntegrable_const (c := (12 : ℝ))).add (hint_comp.const_mul 3)).const_mul _
  have hpt : ∀ ε ∈ Set.Ioo 0 D,
      √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))) ≤ g_int ε := by
    intro ε hε
    let w : ℝ := ε / D
    have hw_pos : 0 < w := div_pos hε.1 hD_pos
    have hw_le1 : w ≤ 1 := (div_le_one hD_pos).mpr hε.2.le
    have hε2_pos : 0 < ε / 2 := half_pos hε.1
    have htop := hpdim.coveringNumber_toEmpiricalL2_ne_top (F := Fconst) x henvB hε2_pos
    have hcov_sub : Metric.coveringNumber (Real.toNNReal ε) A ≤
        Metric.coveringNumber (Real.toNNReal (ε / 2)) (toEmpiricalL2 x '' 𝒢) := by
      have hr : Real.toNNReal ε = 2 * Real.toNNReal (ε / 2) := by
        ext; push_cast
        rw [Real.coe_toNNReal ε hε.1.le, Real.coe_toNNReal (ε / 2) hε2_pos.le]; ring
      rw [hr]
      refine (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ A).trans
        (le_trans ?_ (Metric.externalCoveringNumber_le_coveringNumber _ _))
      unfold Metric.externalCoveringNumber
      exact iInf₂_mono' fun C hC ↦ ⟨C, fun a ha ↦ hC ((image_mono hS_sub) ha), le_rfl⟩
    have hvw := (Nat.cast_le.mpr (ENat.toNat_le_toNat hcov_sub htop)).trans
      (hpdim.coveringNumber_toEmpiricalL2_le_of_le (F := Fconst) x henvB hε2_pos
        (by rw [hFB_eq]; linarith [hε.2]))
    rw [hFB_eq] at hvw
    have hratio_eq : 8 * Real.exp 1 * B ^ 2 / (ε / 2) ^ 2 =
        8 * Real.exp 1 * (B / R) ^ 2 * (1 / w) ^ 2 := by
      have hε_eq : ε = 2 * R * w := by dsimp [w, D]; field_simp [hR_pos.ne']
      rw [hε_eq]; field_simp [hR_pos.ne', hw_pos.ne']
    rw [hratio_eq] at hvw
    have h2N_pos : 0 < 2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ) := by
      have hAne : A.Nonempty := ⟨toEmpiricalL2 x 0, mem_image_of_mem _ hS0⟩
      have hpos_cov : 0 < Metric.coveringNumber (Real.toNNReal ε) A :=
        Metric.coveringNumber_pos_iff.mpr hAne
      have hnat_pos : 0 < (Metric.coveringNumber (Real.toNNReal ε) A).toNat :=
        Nat.pos_of_ne_zero fun h0' ↦ hpos_cov.ne'
          ((ENat.natCast_toNat (ne_top_of_le_ne_top htop hcov_sub)).symm.trans (by simp [h0']))
      positivity
    have hBR_ge1 : 1 ≤ B / R := (one_le_div hR_pos).mpr hR_le_B
    have hBR_lt : B / R ≤ ((n : ℝ) + 2) ^ 2 := by
      have h1 : B / R < (n : ℝ) := (div_lt_iff₀ hR_pos).mpr
        (by linarith [(div_lt_iff₀ hn_pos).mp hR_large, mul_comm R (n : ℝ)])
      have hsq : (n : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hlog1 : Real.log (2 * Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1)) ≤ 12 * ((d : ℝ) + 1) := by
      have h1 : 2 * Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1) ≤ 12 * ((d : ℝ) + 1) := by
        push_cast; nlinarith
      exact (Real.log_le_log (by positivity) h1).trans
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    have hlog2 : Real.log (8 * Real.exp 1 * (B / R) ^ 2 * (1 / w) ^ 2) ≤
        24 + 4 * Real.log ((n : ℝ) + 2) + 2 * Real.log (1 / w) := by
      rw [show 8 * Real.exp 1 * (B / R) ^ 2 * (1 / w) ^ 2 =
          (8 * Real.exp 1) * ((B / R) ^ 2 * (1 / w) ^ 2) by ring,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow]
      have hlog8 : Real.log 8 ≤ 8 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h3 : Real.log (B / R) ≤ 2 * Real.log ((n : ℝ) + 2) :=
        ((Real.log_le_log (by positivity) hBR_lt).trans_eq (Real.log_pow _ 2)).trans_eq
          (by ring)
      push_cast; linarith
    have hlog_nn : 0 ≤ Real.log (1 / w) := Real.log_nonneg ((one_le_div hw_pos).mpr hw_le1)
    have hlog_tot : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)) ≤
        ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) * (128 + 8 * Real.log (1 / w)) := by
      have hd2_le : ((d + 1 : ℕ) : ℝ) ≤ 2 * ((d : ℝ) + 1) := by push_cast; linarith
      have hlog2_nn : 0 ≤ Real.log (8 * Real.exp 1 * (B / R) ^ 2 * (1 / w) ^ 2) := by
        refine Real.log_nonneg ?_
        have h1 : 1 ≤ 8 * Real.exp 1 := by linarith [Real.one_le_exp zero_le_one]
        have h2 : 1 ≤ (B / R) ^ 2 := one_le_pow₀ hBR_ge1
        have h3 : 1 ≤ (1 / w) ^ 2 := one_le_pow₀ ((one_le_div hw_pos).mpr hw_le1)
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ 8 * Real.exp 1 * (B / R) ^ 2 * (1 / w) ^ 2 :=
              mul_le_mul (mul_le_mul h1 h2 zero_le_one (by positivity)) h3 zero_le_one
                (by positivity)
      have hsub_step : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)) ≤
          ((d : ℝ) + 1) * (60 + 8 * Real.log ((n : ℝ) + 2) + 4 * Real.log (1 / w)) := by
        calc Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))
            ≤ Real.log ((2 * Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1)) *
                (8 * Real.exp 1 * (B / R) ^ 2 * (1 / w) ^ 2) ^ (d + 1)) :=
              Real.log_le_log h2N_pos (by linarith)
          _ = Real.log (2 * Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1)) +
                ((d + 1 : ℕ) : ℝ) * Real.log (8 * Real.exp 1 * (B / R) ^ 2 * (1 / w) ^ 2) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          _ ≤ 12 * ((d : ℝ) + 1) + 2 * ((d : ℝ) + 1) *
                (24 + 4 * Real.log ((n : ℝ) + 2) + 2 * Real.log (1 / w)) := by nlinarith
          _ = ((d : ℝ) + 1) * (60 + 8 * Real.log ((n : ℝ) + 2) + 4 * Real.log (1 / w)) := by ring
      have hp1 : 0 ≤ ((d : ℝ) + 1) * (120 * Real.log ((n : ℝ) + 2) - 60) := by nlinarith
      have hp2 : 0 ≤ 4 * ((d : ℝ) + 1) * (2 * Real.log ((n : ℝ) + 2) - 1) * Real.log (1 / w) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) hlog_nn
      linarith [show ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) * (128 + 8 * Real.log (1 / w)) =
        ((d : ℝ) + 1) * (60 + 8 * Real.log ((n : ℝ) + 2) + 4 * Real.log (1 / w)) +
        ((d : ℝ) + 1) * (120 * Real.log ((n : ℝ) + 2) - 60) +
        4 * ((d : ℝ) + 1) * (2 * Real.log ((n : ℝ) + 2) - 1) * Real.log (1 / w) by ring]
    have hsqrt_sum : √(128 + 8 * Real.log (1 / w)) ≤ 12 + 3 * √(Real.log (1 / w)) := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [Real.sq_sqrt hlog_nn, Real.sqrt_nonneg (Real.log (1 / w)),
        sq_nonneg (√(Real.log (1 / w)) - 1)]
    have hlog_rpow : √(Real.log (1 / w)) ≤ w ^ (-1 / 2 : ℝ) := by
      have hlg : Real.log (1 / w) ≤ 1 / w :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      calc √(Real.log (1 / w)) ≤ √(1 / w) := Real.sqrt_le_sqrt hlg
        _ = (1 / w) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ = w ^ (-1 / 2 : ℝ) := by
            rw [one_div, Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le]; norm_num
    calc √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)))
        ≤ √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) * (128 + 8 * Real.log (1 / w))) :=
          Real.sqrt_le_sqrt hlog_tot
      _ = √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2)) * √(128 + 8 * Real.log (1 / w)) :=
          Real.sqrt_mul (by positivity) _
      _ ≤ √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2)) * (12 + 3 * √(Real.log (1 / w))) :=
          mul_le_mul_of_nonneg_left hsqrt_sum (Real.sqrt_nonneg _)
      _ ≤ √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2)) * (12 + 3 * w ^ (-1 / 2 : ℝ)) := by gcongr
  have hint_g : ∫ ε in (0 : ℝ)..D, g_int ε =
      36 * √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2)) * R := by
    dsimp [g_int]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hint_comp.const_mul 3),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul]
    have hch : ∫ ε in (0 : ℝ)..D, (ε / D) ^ (-1 / 2 : ℝ) = D * 2 := by
      have hc := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := D)
        (fun w : ℝ ↦ w ^ (-1 / 2 : ℝ)) hD_pos.ne'
      rw [zero_div, div_self hD_pos.ne',
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))] at hc
      norm_num at hc; linarith
    rw [hch]; dsimp [D]; ring
  rw [absDudleyEntropyIntegral_eq_intervalIntegral hD_pos.le] at hdud
  have hent := (intervalIntegral.integral_mono_on_of_le_Ioo hD_pos.le
    hint_lhs hint_rhs hpt).trans_eq hint_g
  refine (hdud.trans (mul_le_mul_of_nonneg_left hent (by positivity))).trans_eq ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), div_eq_mul_inv]; ring

private lemma absEmpiricalRademacherComplexity_localized_le {α : Type*} {n d : ℕ} (hn : 0 < n)
    {𝒢 : Set (α → ℝ)} (hpdim : HasPseudoDimLe 𝒢 (d + 1)) (h0 : (0 : α → ℝ) ∈ 𝒢)
    (hcount : 𝒢.Countable) {B : ℝ} (hB : 0 < B) (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ B)
    (x : Fin n → α) :
    let R : ℝ := √((n : ℝ)⁻¹ * (⨆ g : 𝒢, ∑ i : Fin n, (g.1 (x i)) ^ 2))
    absEmpiricalRademacherComplexity 𝒢 x ≤
      432 * √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) * R +
        2 * B * (((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) := by
  intro R
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h𝒢_ne : 𝒢.Nonempty := ⟨0, h0⟩
  have : Nonempty 𝒢 := h𝒢_ne.to_subtype
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) := half_le_log_add_two n
  have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let L : ℝ := √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ))
  have hsup_bdd : BddAbove (range fun g : 𝒢 ↦ ∑ i : Fin n, (g.1 (x i)) ^ 2) :=
    ⟨(n : ℝ) * B ^ 2, by rintro _ ⟨g, rfl⟩; exact sum_sq_le_card_mul_sq fun i ↦ hbdd g.1 g.2 (x i)⟩
  have hR_le_B : R ≤ B := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hB.le)
    rw [inv_mul_le_iff₀ hn_pos]
    exact ciSup_le fun g ↦ sum_sq_le_card_mul_sq fun i ↦ hbdd g.1 g.2 (x i)
  have heL2_le_R : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ R := fun g hg ↦ by
    refine (sq_le_sq₀ (empiricalL2Dist_nonneg _ _ _) (Real.sqrt_nonneg _)).mp ?_
    rw [empiricalL2Dist_sq, empiricalExpectation_def, Fintype.card_fin]
    have hsup_nn : 0 ≤ (n : ℝ)⁻¹ * ⨆ h : 𝒢, ∑ i : Fin n, (h.1 (x i)) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le)
        ((Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (le_ciSup hsup_bdd ⟨0, h0⟩))
    rw [Real.sq_sqrt hsup_nn]; simp only [Pi.zero_apply, sub_zero]
    exact mul_le_mul_of_nonneg_left (le_ciSup hsup_bdd ⟨g, hg⟩) (inv_nonneg.mpr hn_pos.le)
  rcases le_or_gt R (B / (n : ℝ)) with hR_small | hR_large
  · have hrad_le : absEmpiricalRademacherComplexity 𝒢 x ≤ B / (n : ℝ) := by
      rw [absEmpiricalRademacherComplexity_def]
      refine (Finset.expect_le_expect (g := fun _ ↦ B / (n : ℝ)) fun ε _ ↦
        csSup_le (h𝒢_ne.image _) ?_).trans_eq ?_
      · rintro _ ⟨g, hg, rfl⟩
        exact (abs_rad_avg_le_empiricalL2 hn x g ε).trans ((heL2_le_R g hg).trans hR_small)
      · convert Finset.expect_const Finset.univ_nonempty (B / (n : ℝ)); exact ⟨fun _ ↦ 1⟩
    have hBn_le : B / (n : ℝ) ≤ 2 * B * (((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hn_pos hn_pos]
      have hprod1 : 1 ≤ ((d : ℝ) + 1) * (2 * Real.log ((n : ℝ) + 2)) := by nlinarith
      nlinarith [mul_pos hB hn_pos]
    linarith [show 0 ≤ 432 * L * R by positivity]
  · obtain ⟨u, rfl⟩ := hcount.exists_eq_range h𝒢_ne
    let rad : (Fin n → ℤˣ) → (α → ℝ) → ℝ :=
      fun ε f ↦ |((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|
    classical
    rw [absEmpiricalRademacherComplexity_def]
    let S : ℕ → Finset (α → ℝ) := fun m ↦ insert 0 ((Finset.range (m + 1)).image u)
    have hS0 : ∀ m, (0 : α → ℝ) ∈ S m := fun m ↦ Finset.mem_insert_self _ _
    have hS_sub : ∀ m, (S m : Set (α → ℝ)) ⊆ range u := fun m g hg ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hg) with rfl | hg'
      · exact h0
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg'; exact mem_range_self k
    have hlim_exp : Tendsto (fun m : ℕ ↦ 𝔼 ε : Fin n → ℤˣ, sSup (rad ε '' (S m : Set (α → ℝ))))
        atTop (𝓝 (𝔼 ε : Fin n → ℤˣ, sSup (rad ε '' range u))) := by
      simp_rw [Fintype.expect_eq_sum_div_card]
      refine (tendsto_finsetSum Finset.univ fun ε _ ↦ ?_).div_const _
      let term : ℕ → ℝ := fun k ↦ max (rad ε 0) (rad ε (u k))
      have hsup_eq : (fun m : ℕ ↦ sSup (rad ε '' (S m : Set (α → ℝ)))) =
          fun m ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one term :=
        funext fun m ↦ by
          rw [← Finset.sup'_eq_csSup_image (S m) ⟨0, hS0 m⟩]
          refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun g hg ↦ ?_)
            ((Finset.sup'_le_iff _ _).mpr fun k hk ↦ ?_)
          · rcases Finset.mem_insert.mp hg with rfl | hg'
            · exact (le_max_left (rad ε 0) (rad ε (u 0))).trans
                (Finset.le_sup' term (Finset.mem_range.mpr (Nat.succ_pos m)))
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg'
              exact (le_max_right (rad ε 0) (rad ε (u k))).trans (Finset.le_sup' term hk)
          · exact max_le (Finset.le_sup' _ (hS0 m))
              (Finset.le_sup' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)))
      rw [hsup_eq]
      have hrad_bd : ∀ f ∈ range u, rad ε f ≤ B := fun f hf ↦ by
        dsimp [rad]; rw [Fintype.card_fin, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (g := fun _ ↦ B) fun i _ ↦ ?_)) (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
        · rcases Int.units_eq_one_or (ε i) with hε | hε
          · rw [hε]; simp only [Units.val_one, Int.cast_one, one_mul]; exact hbdd f hf (x i)
          · rw [hε]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
              neg_one_mul, abs_neg]; exact hbdd f hf (x i)
        · simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
      have hbd_rng : BddAbove (range term) :=
        ⟨B, by rintro _ ⟨k, rfl⟩; exact max_le (hrad_bd 0 h0) (hrad_bd _ (mem_range_self k))⟩
      have hlub : IsLUB
          (range fun m ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one term)
          (sSup (rad ε '' range u)) := by
        have hsup_eq_rng : sSup (rad ε '' range u) = sSup (range term) := by
          refine le_antisymm
            (csSup_le ((range_nonempty u).image _) fun _ ⟨_, ⟨k, rfl⟩, hEq⟩ ↦
              hEq ▸ (le_max_right (rad ε 0) _).trans (le_csSup hbd_rng ⟨k, rfl⟩))
            (csSup_le (range_nonempty _) fun _ ⟨k, hEq⟩ ↦ hEq ▸ max_le
              (le_csSup ⟨B, by rintro _ ⟨f, hf, rfl⟩; exact hrad_bd f hf⟩ (mem_image_of_mem _ h0))
              (le_csSup ⟨B, by rintro _ ⟨f, hf, rfl⟩; exact hrad_bd f hf⟩
                (mem_image_of_mem _ (mem_range_self k))))
        rw [hsup_eq_rng]
        exact ⟨by rintro _ ⟨m, rfl⟩; exact (Finset.sup'_le_iff _ _).mpr fun k _ ↦
            le_csSup hbd_rng ⟨k, rfl⟩,
          fun _ hb ↦ csSup_le (range_nonempty _) fun _ ⟨k, hEq⟩ ↦ hEq ▸
            (Finset.le_sup' term (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hb ⟨k, rfl⟩)⟩
      exact tendsto_atTop_isLUB (fun _ _ hmn ↦ Finset.sup'_mono (f := term)
        (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one) hlub
    have hpt_m : ∀ m : ℕ, (𝔼 ε : Fin n → ℤˣ, sSup (rad ε '' (S m : Set (α → ℝ)))) ≤
        432 * √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) * R +
          2 * B * (((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) := fun m ↦ by
      have h1 := absEmpiricalRademacherComplexity_localized_finset_le hn hpdim h0 hB hR_le_B
        hR_large hbdd x heL2_le_R (hS0 m) (hS_sub m)
      rw [absEmpiricalRademacherComplexity_def] at h1
      convert le_add_of_le_of_nonneg h1
        (show 0 ≤ 2 * B * (((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) by positivity)
    convert le_of_tendsto hlim_exp (Eventually.of_forall hpt_m)

private lemma integral_sq_sup_localized_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℋ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℋ)
    (hcnt : ℋ.Countable) (hmeas : ∀ g ∈ ℋ, Measurable g) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ g ∈ ℋ, ∀ z, |g z| ≤ B) {r : ℝ} (hl2 : ∀ g ∈ ℋ, ∫ z, (g z) ^ 2 ∂P ≤ r ^ 2) :
    ∫ x : Fin n → α, (⨆ g : ℋ, ∑ i : Fin n, (g.1 (x i)) ^ 2) ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      4 * (n : ℝ) * r ^ 2 + 128 * B * (n : ℝ) *
        ∫ x : Fin n → α, absEmpiricalRademacherComplexity ℋ x ∂Measure.pi (fun _ : Fin n ↦ P) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Pn : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ P)
  have : Nonempty ℋ := ⟨⟨0, h0⟩⟩
  have : Countable ℋ := hcnt.to_subtype
  let W_sup : (Fin n → α) → ℝ := fun x ↦ ⨆ g : ℋ, ∑ i : Fin n, (g.1 (x i)) ^ 2
  let g_c : ℋ → α → ℝ := fun g z ↦ g.1 z - ∫ y, g.1 y ∂P
  have hg_c_meas : ∀ g : ℋ, Measurable (g_c g) := fun g ↦ (hmeas g.1 g.2).sub measurable_const
  have hg_c_bdd : ∀ g : ℋ, ∀ z, |g_c g z| ≤ 2 * B := fun g z ↦ by
    have hint_g := integrable_of_abs_le_const P (hmeas g.1 g.2) (hbdd g.1 g.2)
    have hmean_le : |∫ y, g.1 y ∂P| ≤ B := (norm_integral_le_integral_norm g.1).trans
      ((integral_mono hint_g.norm (integrable_const B) fun y ↦ by
        simpa using hbdd g.1 g.2 y).trans_eq (by simp))
    dsimp [g_c]; linarith [abs_sub (g.1 z) (∫ y, g.1 y ∂P), hbdd g.1 g.2 z]
  have hg_c_mean : ∀ (g : ℋ) (i : Fin n), ∫ x : Fin n → α, g_c g (x i) ∂Pn = 0 := fun g i ↦ by
    rw [← integral_map (measurable_pi_apply i).aemeasurable (hg_c_meas g).aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq]
    have hint_g := integrable_of_abs_le_const P (hmeas g.1 g.2) (hbdd g.1 g.2)
    dsimp [g_c]; rw [integral_sub hint_g (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hlt := integral_iSup_sum_sq_le_iSup_sum_integral_sq_add_sixteen_mul (μ := Pn)
    (X := fun (i : Fin n) (x : Fin n → α) ↦ x i) (fun i ↦ measurable_pi_apply i)
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P) fun _ ↦ aemeasurable_id)
    hg_c_meas (by positivity : 0 ≤ 2 * B) hg_c_bdd hg_c_mean
  have hW_le_W_c : ∀ x : Fin n → α,
      W_sup x ≤ 2 * (⨆ g : ℋ, ∑ i : Fin n, (g_c g (x i)) ^ 2) + 2 * (n : ℝ) * r ^ 2 := fun x ↦ by
    have hbdd_c : BddAbove (range fun g : ℋ ↦ ∑ i : Fin n, (g_c g (x i)) ^ 2) :=
      ⟨(n : ℝ) * (2 * B) ^ 2, by
        rintro _ ⟨g, rfl⟩; exact sum_sq_le_card_mul_sq fun i ↦ hg_c_bdd g (x i)⟩
    refine ciSup_le fun g ↦ ?_
    have hexp := integral_sq_sub_mean_sq P (hmeas g.1 g.2) (hbdd g.1 g.2)
    have hvar : 0 ≤ ∫ y, (g.1 y - ∫ z, g.1 z ∂P) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hmean_sq : (∫ y, g.1 y ∂P) ^ 2 ≤ r ^ 2 := by rw [hexp] at hvar; linarith [hl2 g.1 g.2]
    have hsum_sq : ∑ i : Fin n, (g.1 (x i)) ^ 2 ≤
        2 * ∑ i : Fin n, (g_c g (x i)) ^ 2 + 2 * (n : ℝ) * r ^ 2 := by
      calc ∑ i : Fin n, (g.1 (x i)) ^ 2
          ≤ ∑ i : Fin n, (2 * (g_c g (x i)) ^ 2 + 2 * (∫ y, g.1 y ∂P) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by
              dsimp [g_c]; nlinarith [sq_nonneg (g.1 (x i) - 2 * ∫ y, g.1 y ∂P)]
        _ = 2 * ∑ i : Fin n, (g_c g (x i)) ^ 2 + 2 * (n : ℝ) * (∫ y, g.1 y ∂P) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]; ring
        _ ≤ 2 * ∑ i : Fin n, (g_c g (x i)) ^ 2 + 2 * (n : ℝ) * r ^ 2 := by nlinarith
    linarith [le_ciSup hbdd_c g]
  have hσc_le : (⨆ g : ℋ, ∑ i : Fin n, ∫ x : Fin n → α, (g_c g (x i)) ^ 2 ∂Pn) ≤
      (n : ℝ) * r ^ 2 := by
    refine ciSup_le fun g ↦ (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ r ^ 2)
      fun i _ ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    let sq_gc : α → ℝ := fun y ↦ (g_c g y) ^ 2
    change ∫ x : Fin n → α, sq_gc (x i) ∂Pn ≤ r ^ 2
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      ((hg_c_meas g).pow_const 2).aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq]
    have hexp := integral_sq_sub_mean_sq P (hmeas g.1 g.2) (hbdd g.1 g.2)
    change ∫ y, (g.1 y - ∫ z, g.1 z ∂P) ^ 2 ∂P ≤ r ^ 2
    rw [hexp]; linarith [hl2 g.1 g.2, sq_nonneg (∫ z, g.1 z ∂P)]
  have hZc_eq : ∫ x : Fin n → α, (⨆ g : ℋ, |∑ i : Fin n, g_c g (x i)|) ∂Pn =
      (n : ℝ) * ∫ x : Fin n → α, empiricalSupDiscrepancy P ℋ x ∂Pn := by
    have hpt : ∀ x : Fin n → α, (⨆ g : ℋ, |∑ i : Fin n, g_c g (x i)|) =
        (n : ℝ) * empiricalSupDiscrepancy P ℋ x := fun x ↦ by
      have hterm_eq : ∀ g (hg : g ∈ ℋ),
          |empiricalExpectation x g - ∫ z, g z ∂P| =
            (n : ℝ)⁻¹ * |∑ i : Fin n, g_c ⟨g, hg⟩ (x i)| := fun g hg ↦ by
        have hsum_c : ∑ i : Fin n, g_c ⟨g, hg⟩ (x i) =
            (∑ i : Fin n, g (x i)) - (n : ℝ) * ∫ z, g z ∂P := by
          dsimp [g_c]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [empiricalExpectation_def, Fintype.card_fin, hsum_c,
          ← abs_of_nonneg (inv_nonneg.mpr hn_pos.le), ← abs_mul]
        congr 1; simp [abs_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hn_pos.ne']
      rw [empiricalSupDiscrepancy_def]
      have himg : ((fun g ↦ |empiricalExpectation x g - ∫ z, g z ∂P|) '' ℋ) =
          range fun g : ℋ ↦ (n : ℝ)⁻¹ * |∑ i : Fin n, g_c g (x i)| := by
        ext y; simp only [mem_image, mem_range, Subtype.exists]
        exact ⟨by rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, (hterm_eq g hg).symm⟩,
          by rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, hterm_eq g hg⟩⟩
      have hbd_g : BddAbove (range fun g : ℋ ↦ |∑ i : Fin n, g_c g (x i)|) :=
        ⟨(n : ℝ) * (2 * B), by
          rintro _ ⟨g, rfl⟩
          exact ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ hg_c_bdd g (x i))).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])⟩
      have hbd_g2 : BddAbove (range fun g : ℋ ↦ (n : ℝ)⁻¹ * |∑ i : Fin n, g_c g (x i)|) :=
        ⟨2 * B, by
          rintro _ ⟨g', rfl⟩; rw [inv_mul_le_iff₀ hn_pos]
          exact ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ hg_c_bdd g' (x i))).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])⟩
      have hsup_mul : sSup (range fun g : ℋ ↦ (n : ℝ)⁻¹ * |∑ i : Fin n, g_c g (x i)|) =
          (n : ℝ)⁻¹ * sSup (range fun g : ℋ ↦ |∑ i : Fin n, g_c g (x i)|) := by
        refine le_antisymm (csSup_le (range_nonempty _) (by
          rintro _ ⟨g, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hbd_g ⟨g, rfl⟩) (inv_nonneg.mpr hn_pos.le))) ?_
        rw [inv_mul_le_iff₀ hn_pos]; refine csSup_le (range_nonempty _) (by
          rintro _ ⟨g, rfl⟩; rw [← inv_mul_le_iff₀ hn_pos]; exact le_csSup hbd_g2 ⟨g, rfl⟩)
      rw [iSup, himg, hsup_mul, mul_inv_cancel_left₀ hn_pos.ne']
    simp_rw [hpt, integral_const_mul]
  have hW_int := integrable_iSup_sum_sq P (n := n)
    (fun g : ℋ ↦ hmeas g.1 g.2) (fun g : ℋ ↦ hbdd g.1 g.2)
  have hWc_int := integrable_iSup_sum_sq P (n := n) hg_c_meas hg_c_bdd
  have hint_mono := integral_mono hW_int ((hWc_int.const_mul 2).add (integrable_const _)) hW_le_W_c
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add (hWc_int.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_mono
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) P hcnt
    hmeas hB.le hbdd
  rw [absPopulationRademacherComplexity_def] at hsym
  dsimp only [Pn] at hlt hint_mono hZc_eq
  rw [hZc_eq] at hlt
  refine hint_mono.trans ((add_le_add (mul_le_mul_of_nonneg_left (hlt.trans (add_le_add hσc_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsym hn_pos.le)
      (by positivity)))) zero_le_two) le_rfl).trans_eq (by ring))

private lemma integral_absEmpiricalRademacherComplexity_localized_le {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {f₀ : α → ℝ} (hf₀ : Measurable f₀) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z - f₀ z| ≤ B) {r : ℝ} (hr : 0 < r)
    (hsep : HasCountablePointwiseDense
      { g : α → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 }) :
    ∫ x : Fin n → α, absEmpiricalRademacherComplexity
        { g : α → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 } x
      ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      50000000 * (r * √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) +
        B * ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Pn : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ P)
  let 𝒢_r : Set (α → ℝ) :=
    { g : α → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 }
  rcases 𝒢_r.eq_empty_or_nonempty with hemp | hne_𝒢
  · change ∫ x : Fin n → α, absEmpiricalRademacherComplexity 𝒢_r x ∂Pn ≤ _
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [hemp]; simp only [absEmpiricalRademacherComplexity_empty, integral_zero]; positivity
  let 𝒢₀ : Set (α → ℝ) := insert (0 : α → ℝ) 𝒢_r
  have h𝒢r_pdim : HasPseudoDimLe 𝒢_r d :=
    (hpdim.sub_fun f₀).mono_left <| by rintro _ ⟨f, hf, hEq, _⟩; exact ⟨f, hf, hEq.symm⟩
  have h𝒢₀_pdim : HasPseudoDimLe 𝒢₀ (d + 1) := h𝒢r_pdim.insert_zero
  have h𝒢₀_meas : ∀ g ∈ 𝒢₀, Measurable g := by
    rintro g (rfl | ⟨f, hf, rfl, _⟩)
    · exact measurable_const
    · exact (hmeas f hf).sub hf₀
  have h𝒢₀_bdd : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ B := by
    rintro g (rfl | ⟨f, hf, rfl, _⟩) z
    · simp [hB.le]
    · exact hbdd f hf z
  have h𝒢₀_l2 : ∀ g ∈ 𝒢₀, ∫ z, (g z) ^ 2 ∂P ≤ r ^ 2 := by
    rintro g (rfl | ⟨f, _, rfl, hl2⟩)
    · simp [sq_nonneg r]
    · exact hl2
  obtain ⟨ℋ_r, hℋ_sub, hℋ_cnt, hℋ_lim⟩ := hsep
  let ℋ : Set (α → ℝ) := insert (0 : α → ℝ) ℋ_r
  have hℋ_sub0 : ℋ ⊆ 𝒢₀ := insert_subset_insert hℋ_sub
  have hℋ_cnt0 : ℋ.Countable := hℋ_cnt.insert 0
  have hℋ_lim0 : ∀ g ∈ 𝒢₀, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℋ) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (g z)) := by
    rintro g (rfl | hg)
    · exact ⟨fun _ ↦ 0, fun _ ↦ mem_insert 0 _, fun _ ↦ tendsto_const_nhds⟩
    · obtain ⟨u, hu, hlim⟩ := hℋ_lim g hg
      exact ⟨u, fun k ↦ mem_insert_of_mem 0 (hu k), hlim⟩
  let L : ℝ := √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ))
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  have : Nonempty ℋ := ⟨⟨0, mem_insert 0 _⟩⟩
  have : Countable ℋ := hℋ_cnt0.to_subtype
  let W_sup : (Fin n → α) → ℝ := fun x ↦ ⨆ g : ℋ, ∑ i : Fin n, (g.1 (x i)) ^ 2
  let R_fn : (Fin n → α) → ℝ := fun x ↦ √((n : ℝ)⁻¹ * W_sup x)
  have hW_meas : Measurable W_sup := Measurable.iSup fun g : ℋ ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((h𝒢₀_meas g.1 (hℋ_sub0 g.2)).comp (measurable_pi_apply i)).pow_const 2
  have hW_bdd : ∀ x : Fin n → α, 0 ≤ W_sup x ∧ W_sup x ≤ (n : ℝ) * B ^ 2 := fun x ↦
    ⟨(Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans
      (le_ciSup ⟨(n : ℝ) * B ^ 2, by
        rintro _ ⟨g, rfl⟩; exact sum_sq_le_card_mul_sq fun i ↦ h𝒢₀_bdd g.1 (hℋ_sub0 g.2) (x i)⟩
        ((⟨0, mem_insert 0 _⟩ : ℋ))),
      ciSup_le fun g ↦ sum_sq_le_card_mul_sq fun i ↦ h𝒢₀_bdd g.1 (hℋ_sub0 g.2) (x i)⟩
  have hW_int := integrable_iSup_sum_sq P (n := n)
    (fun g : ℋ ↦ h𝒢₀_meas g.1 (hℋ_sub0 g.2)) (fun g : ℋ ↦ h𝒢₀_bdd g.1 (hℋ_sub0 g.2))
  have hR_int : Integrable R_fn Pn := Integrable.of_bound
    ((measurable_const.mul hW_meas).sqrt).aestronglyMeasurable B (ae_of_all Pn fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hB.le)
      rw [inv_mul_le_iff₀ hn_pos]; exact (hW_bdd x).2)
  have hrad_int : Integrable (fun x : Fin n → α ↦ absEmpiricalRademacherComplexity ℋ x) Pn :=
    Integrable.of_bound (measurable_absEmpiricalRademacherComplexity hℋ_cnt0
      (fun g hg ↦ h𝒢₀_meas g (hℋ_sub0 hg))).aestronglyMeasurable B (ae_of_all Pn fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ _)]
        exact absEmpiricalRademacherComplexity_le_of_bdd hB.le
          (fun g hg i ↦ h𝒢₀_bdd g (hℋ_sub0 hg) (x i)))
  let E_rad : ℝ := ∫ x : Fin n → α, absEmpiricalRademacherComplexity ℋ x ∂Pn
  have hE_rad_nn : 0 ≤ E_rad := integral_nonneg fun _ ↦ absEmpiricalRademacherComplexity_nonneg _ _
  have hW_exp_le := integral_sq_sup_localized_le P hn (mem_insert 0 _) hℋ_cnt0
    (fun g hg ↦ h𝒢₀_meas g (hℋ_sub0 hg)) hB (fun g hg z ↦ h𝒢₀_bdd g (hℋ_sub0 hg) z)
    (fun g hg ↦ h𝒢₀_l2 g (hℋ_sub0 hg))
  have hR_sq_exp : ∫ x : Fin n → α, R_fn x ∂Pn ≤ √(4 * r ^ 2 + 128 * B * E_rad) := by
    let m : ℝ := ∫ x : Fin n → α, R_fn x ∂Pn
    have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
    have hR2_eq : (fun x : Fin n → α ↦ R_fn x ^ 2) = fun x ↦ (n : ℝ)⁻¹ * W_sup x :=
      funext fun x ↦ Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hn_pos.le) (hW_bdd x).1)
    have hR2_int : Integrable (fun x : Fin n → α ↦ R_fn x ^ 2) Pn := by
      rw [hR2_eq]; exact hW_int.const_mul _
    have hvar_nn : 0 ≤ ∫ x : Fin n → α, (R_fn x - m) ^ 2 ∂Pn := integral_nonneg fun _ ↦ sq_nonneg _
    have hvar_eq : ∫ x : Fin n → α, (R_fn x - m) ^ 2 ∂Pn =
        (∫ x : Fin n → α, R_fn x ^ 2 ∂Pn) - m ^ 2 := by
      rw [show (fun x : Fin n → α ↦ (R_fn x - m) ^ 2) =
          fun x ↦ R_fn x ^ 2 - 2 * m * R_fn x + m ^ 2 from funext fun _ ↦ by ring,
        integral_add (f := fun x ↦ R_fn x ^ 2 - 2 * m * R_fn x) (g := fun _ ↦ m ^ 2)
          (hR2_int.sub (hR_int.const_mul _)) (integrable_const _),
        integral_sub (f := fun x ↦ R_fn x ^ 2) (g := fun x ↦ 2 * m * R_fn x)
          hR2_int (hR_int.const_mul (2 * m)),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      change (∫ x, R_fn x ^ 2 ∂Pn) - 2 * m * m + m ^ 2 = (∫ x, R_fn x ^ 2 ∂Pn) - m ^ 2; ring
    rw [hvar_eq] at hvar_nn
    have hm2_le : m ^ 2 ≤ ∫ x : Fin n → α, R_fn x ^ 2 ∂Pn := sub_nonneg.mp hvar_nn
    refine (sq_le_sq₀ hm_nn (Real.sqrt_nonneg _)).mp ?_
    have hR2_int_eq : ∫ x : Fin n → α, R_fn x ^ 2 ∂Pn = (n : ℝ)⁻¹ * ∫ x : Fin n → α, W_sup x ∂Pn :=
      (integral_congr_ae (ae_of_all Pn fun x ↦ congr_fun hR2_eq x)).trans
        (integral_const_mul _ _)
    rw [Real.sq_sqrt (show 0 ≤ 4 * r ^ 2 + 128 * B * E_rad by positivity)]
    have hinv_le : (n : ℝ)⁻¹ * ∫ x : Fin n → α, W_sup x ∂Pn ≤ 4 * r ^ 2 + 128 * B * E_rad := by
      rw [inv_mul_le_iff₀ hn_pos]
      dsimp only [Pn, ℋ] at hW_exp_le ⊢
      linarith [show (n : ℝ) * (4 * r ^ 2 + 128 * B * E_rad) =
        4 * (n : ℝ) * r ^ 2 + 128 * B * (n : ℝ) * E_rad by ring]
    linarith
  have hsqrt_split : √(4 * r ^ 2 + 128 * B * E_rad) ≤ 2 * r + 8 * √2 * √(B * E_rad) := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity),
      show (2 * r + 8 * √2 * √(B * E_rad)) ^ 2 =
        4 * r ^ 2 + 32 * √2 * r * √(B * E_rad) + 64 * (√2) ^ 2 * (√(B * E_rad)) ^ 2 by ring,
      Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
    nlinarith [show 0 ≤ r * √(B * E_rad) by positivity, Real.sqrt_nonneg 2]
  have hamgm : 432 * L * (8 * √2 * √(B * E_rad)) ≤
      (1 / 2 : ℝ) * E_rad + 24000000 * B * L ^ 2 := by
    have hprod : √E_rad * √B = √(B * E_rad) := by
      rw [← Real.sqrt_mul hE_rad_nn B]; congr 1; ring
    have hsq_exp : 0 ≤ (√E_rad) ^ 2 - 2 * (3456 * √2 * L) * (√E_rad * √B) +
        (3456 ^ 2 * (√2) ^ 2 * (√B) ^ 2) * L ^ 2 := by
      linarith [sq_nonneg (√E_rad - 3456 * √2 * √B * L),
        show (√E_rad - 3456 * √2 * √B * L) ^ 2 =
          (√E_rad) ^ 2 - 2 * (3456 * √2 * L) * (√E_rad * √B) +
          (3456 ^ 2 * (√2) ^ 2 * (√B) ^ 2) * L ^ 2 by ring]
    rw [Real.sq_sqrt hE_rad_nn, Real.sq_sqrt hB.le, Real.sq_sqrt zero_le_two, hprod] at hsq_exp
    have hbl2_nn : 0 ≤ B * L ^ 2 := by positivity
    linarith [show 432 * L * (8 * √2 * √(B * E_rad)) = (3456 * √2 * L) * √(B * E_rad) by ring]
  have hL_sq : L ^ 2 = ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))) hn_pos.le)
  have hpt_add : ∀ x : Fin n → α,
      absEmpiricalRademacherComplexity ℋ x ≤ 432 * L * R_fn x + 2 * B * L ^ 2 := fun x ↦
    (absEmpiricalRademacherComplexity_localized_le hn (h𝒢₀_pdim.mono_left hℋ_sub0)
      (mem_insert 0 _) hℋ_cnt0 hB (fun g hg z ↦ h𝒢₀_bdd g (hℋ_sub0 hg) z) x).trans_eq
      (by dsimp only [L, R_fn, W_sup]; rw [hL_sq])
  have hE_rad_le_R : E_rad ≤ 432 * L * (∫ x : Fin n → α, R_fn x ∂Pn) + 2 * B * L ^ 2 := by
    refine (integral_mono hrad_int ((hR_int.const_mul (432 * L)).add
      (integrable_const (2 * B * L ^ 2))) hpt_add).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (f := fun x ↦ 432 * L * R_fn x) (g := fun _ ↦ 2 * B * L ^ 2)
        (hR_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hE_rad_final : E_rad ≤ 50000000 * (r * L + B * L ^ 2) := by
    have hBL2_nn : 0 ≤ B * L ^ 2 := by positivity
    have hstep1 : E_rad ≤ 432 * L * (2 * r + 8 * √2 * √(B * E_rad)) + 2 * B * L ^ 2 := by
      have := hE_rad_le_R.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hR_sq_exp.trans hsqrt_split) (by positivity)) le_rfl); linarith
    have hstep2 : (1 / 2 : ℝ) * E_rad ≤ 864 * r * L + 24001000 * B * L ^ 2 := by
      linarith [show 432 * L * (2 * r + 8 * √2 * √(B * E_rad)) =
        864 * r * L + 432 * L * (8 * √2 * √(B * E_rad)) by ring]
    linarith [show 0 ≤ r * L by positivity]
  have hrad_𝒢_eq : ∀ x : Fin n → α,
      absEmpiricalRademacherComplexity 𝒢₀ x = absEmpiricalRademacherComplexity ℋ x :=
    fun x ↦ absEmpiricalRademacherComplexity_eq_of_pointwiseDense_of_envelope (F := fun _ ↦ B)
      hℋ_sub0 x (fun g hg i ↦ h𝒢₀_bdd g hg (x i)) hℋ_lim0
  have hrad_r_int : Integrable (fun x : Fin n → α ↦ absEmpiricalRademacherComplexity 𝒢_r x) Pn :=
    Integrable.of_bound ((measurable_absEmpiricalRademacherComplexity hℋ_cnt
      (fun g hg ↦ h𝒢₀_meas g (hℋ_sub0 (mem_insert_of_mem 0 hg)))).aestronglyMeasurable.congr
        (ae_of_all Pn fun x ↦ (absEmpiricalRademacherComplexity_eq_of_pointwiseDense_of_envelope
          (F := fun _ ↦ B) hℋ_sub x
          (fun g hg i ↦ h𝒢₀_bdd g (mem_insert_of_mem 0 hg) (x i)) hℋ_lim).symm))
      B (ae_of_all Pn fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ _)]
        exact absEmpiricalRademacherComplexity_le_of_bdd hB.le
          (fun g hg i ↦ h𝒢₀_bdd g (mem_insert_of_mem 0 hg) (x i)))
  have hmono_int : ∫ x : Fin n → α, absEmpiricalRademacherComplexity 𝒢_r x ∂Pn ≤ E_rad :=
    (integral_mono hrad_r_int (hrad_int.congr (ae_of_all Pn fun x ↦ (hrad_𝒢_eq x).symm))
      fun x ↦ absEmpiricalRademacherComplexity_mono (subset_insert 0 𝒢_r)
        ⟨B, fun g hg i ↦ h𝒢₀_bdd g hg (x i)⟩).trans_eq
      (integral_congr_ae (ae_of_all Pn hrad_𝒢_eq))
  refine hmono_int.trans (hE_rad_final.trans_eq ?_); rw [hL_sq]; ring

/-- **Localized VC-subgraph empirical discrepancy bound**: on the $L^2(P)$-localized difference
class $\mathcal{G}_r = \{f - f_0 : f \in \mathcal{F},\, \|f - f_0\|_{L^2(P)} \le r\}$, combining
localized Dudley chaining with Ledoux–Talagrand's weak-vs-strong variance inequality yields
$\mathbb{E}\|\hat{P}_X - P\|_{\mathcal{G}_r} \le 10^8 \bigl(r \sqrt{(d+1)\log(n+2)/n} +
B (d+1)\log(n+2)/n\bigr)$. -/
theorem HasPseudoDimLe.integral_empiricalSupDiscrepancy_localized_le {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {f₀ : α → ℝ} (hf₀ : Measurable f₀) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z - f₀ z| ≤ B) {r : ℝ} (hr : 0 < r)
    (hsep : HasCountablePointwiseDense
      { g : α → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 }) :
    ∫ x : Fin n → α,
        empiricalSupDiscrepancy P
          { g : α → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 } x
        ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      100000000 * (r * √(((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) +
        B * ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let 𝒢_r : Set (α → ℝ) :=
    { g : α → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 }
  obtain ⟨ℋ_r, hℋ_sub, hℋ_cnt, hℋ_lim⟩ := hsep
  have h𝒢_meas : ∀ g ∈ 𝒢_r, Measurable g := by rintro _ ⟨f, hf, rfl, _⟩; exact (hmeas f hf).sub hf₀
  have h𝒢_bdd : ∀ g ∈ 𝒢_r, ∀ z, |g z| ≤ B := by rintro _ ⟨f, hf, rfl, _⟩ z; exact hbdd f hf z
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) P hℋ_cnt
    (fun g hg ↦ h𝒢_meas g (hℋ_sub hg)) hB.le (fun g hg ↦ h𝒢_bdd g (hℋ_sub hg))
  rw [absPopulationRademacherComplexity_def] at hsym
  have hrad_le := integral_absEmpiricalRademacherComplexity_localized_le P hn hpdim hmeas hf₀ hB
    hbdd hr ⟨ℋ_r, hℋ_sub, hℋ_cnt, hℋ_lim⟩
  rw [show (fun x ↦ empiricalSupDiscrepancy P 𝒢_r x) = fun x ↦ empiricalSupDiscrepancy P ℋ_r x from
    funext fun x ↦ empiricalSupDiscrepancy_eq_of_pointwiseDense_of_integrable P hℋ_sub h𝒢_meas
      (integrable_const (μ := P) B) h𝒢_bdd hℋ_lim x]
  have hrad_eq :
      ∫ x : Fin n → α, absEmpiricalRademacherComplexity ℋ_r x ∂Measure.pi (fun _ : Fin n ↦ P) =
      ∫ x : Fin n → α, absEmpiricalRademacherComplexity 𝒢_r x ∂Measure.pi (fun _ : Fin n ↦ P) :=
    integral_congr_ae (ae_of_all _ fun x ↦
      (absEmpiricalRademacherComplexity_eq_of_pointwiseDense_of_envelope (F := fun _ ↦ B)
        hℋ_sub x (fun g hg i ↦ h𝒢_bdd g hg (x i)) hℋ_lim).symm)
  rw [hrad_eq] at hsym
  refine hsym.trans ((mul_le_mul_of_nonneg_left hrad_le zero_le_two).trans_eq (by ring))

end LocalizedVC

/-! ### 2. Bousquet Localized Concentration and Dyadic Peeling -/

section Peeling

private lemma abs_sq_sub_sq_le_two_mul {B a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |a ^ 2 - b ^ 2| ≤ 2 * B * |a - b| := by
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le a b).trans (by linarith)) (abs_nonneg _)

/-- High-probability localized squared-loss deviation bound via Talagrand contraction and
Bousquet's upper-tail concentration inequality. -/
theorem HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_localized_ge_le {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {f₀ : α → ℝ} (hf₀ : Measurable f₀) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z - f₀ z| ≤ B) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hsep : HasCountablePointwiseDense
      { g : α → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 }) :
    let L2 : ℝ := ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)
    let E_loc : ℝ := 400000000 * B * (r * √L2 + B * L2)
    let ℒ_r : Set (α → ℝ) :=
      { h : α → ℝ | ∃ f ∈ ℱ, h = (fun z ↦ (f z - f₀ z) ^ 2) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 }
    (Measure.pi fun _ : Fin n ↦ P).real
        { x : Fin n → α | E_loc + s ≤ empiricalSupDiscrepancy P ℒ_r x } ≤
      Real.exp (-((n : ℝ) * s ^ 2 / (2 * B ^ 2 * (r ^ 2 + 2 * E_loc) + (2 / 3) * B ^ 2 * s))) := by
  classical
  intro L2 E_loc ℒ_r
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Pn : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ P)
  let 𝒢_r : Set (α → ℝ) :=
    { g : α → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 }
  obtain ⟨ℋ_r, hℋ_sub, hℋ_cnt, hℋ_lim⟩ := hsep
  rcases 𝒢_r.eq_empty_or_nonempty with hemp | hne_𝒢
  · have hℒ_emp : ℒ_r = ∅ := by
      ext h; simp only [ℒ_r, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨f, hf, _, hl2⟩
      have hmem : (fun z ↦ f z - f₀ z) ∈ 𝒢_r := ⟨f, hf, rfl, hl2⟩; rw [hemp] at hmem; exact hmem
    have hL2_pos : 0 < L2 := by dsimp [L2]; have := half_le_log_add_two n; positivity
    have hE_pos : 0 < E_loc := by dsimp [E_loc]; positivity
    rw [show { x : Fin n → α | E_loc + s ≤ empiricalSupDiscrepancy P ℒ_r x } = ∅ by
      ext x; simp [hℒ_emp]; linarith, measureReal_empty]
    exact (Real.exp_pos _).le
  have hℋ_ne : ℋ_r.Nonempty := by
    obtain ⟨g, hg⟩ := hne_𝒢; obtain ⟨u, hu, _⟩ := hℋ_lim g hg; exact ⟨u 0, hu 0⟩
  let φ : ℝ → ℝ := fun t ↦ (max (-B) (min B t)) ^ 2
  have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [min_eq_right hB.le, max_eq_right (by linarith)]; norm_num
  have hφ_lip : ∀ a b : ℝ, |φ a - φ b| ≤ 2 * B * |a - b| := fun a b ↦ by
    let ca := max (-B) (min B a); let cb := max (-B) (min B b)
    have hca : |ca| ≤ B := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hcb : |cb| ≤ B := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hcab : |ca - cb| ≤ |a - b| := by
      have hmin : |min B a - min B b| ≤ |a - b| := by
        rcases le_total B a with ha1 | ha1 <;> rcases le_total B b with hb1 | hb1
        · simp [min_eq_left ha1, min_eq_left hb1]
        · rw [min_eq_left ha1, min_eq_right hb1, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · rw [min_eq_right ha1, min_eq_left hb1, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · simp [min_eq_right ha1, min_eq_right hb1]
      rcases le_total (-B) (min B a) with ha2 | ha2 <;>
        rcases le_total (-B) (min B b) with hb2 | hb2
      · simpa [ca, cb, max_eq_right ha2, max_eq_right hb2] using hmin
      · rw [show ca = min B a from max_eq_right ha2, show cb = -B from max_eq_left hb2,
          abs_of_nonneg (by linarith)]
        exact (by linarith : min B a - -B ≤ min B a - min B b).trans ((le_abs_self _).trans hmin)
      · rw [show ca = -B from max_eq_left ha2, show cb = min B b from max_eq_right hb2,
          abs_of_nonpos (by linarith)]
        exact (by linarith : -(-B - min B b) ≤ min B b - min B a).trans
          ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hmin))
      · simp [ca, cb, max_eq_left ha2, max_eq_left hb2]
    exact (abs_sq_sub_sq_le_two_mul hca hcb).trans (mul_le_mul_of_nonneg_left hcab (by positivity))
  let ℒ_ℋ : Set (α → ℝ) := (fun g z ↦ (g z) ^ 2) '' ℋ_r
  have hℒ_ℋ_sub : ℒ_ℋ ⊆ ℒ_r := by
    rintro _ ⟨g, hg, rfl⟩; obtain ⟨f, hf, rfl, hl2⟩ := hℋ_sub hg; exact ⟨f, hf, rfl, hl2⟩
  have hℒ_meas : ∀ h ∈ ℒ_r, Measurable h := by
    rintro _ ⟨f, hf, rfl, _⟩; exact ((hmeas f hf).sub hf₀).pow_const 2
  have hℒ_bdd : ∀ h ∈ ℒ_r, ∀ z, |h z| ≤ B ^ 2 := by
    rintro _ ⟨f, hf, rfl, _⟩ z
    simp only
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (f z - f₀ z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbdd f hf z) 2
  have hℒ_lim : ∀ h ∈ ℒ_r, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℒ_ℋ) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (h z)) := by
    rintro _ ⟨f, hf, rfl, hl2⟩
    obtain ⟨u, hu, hlim⟩ := hℋ_lim (fun z ↦ f z - f₀ z) ⟨f, hf, rfl, hl2⟩
    exact ⟨fun k z ↦ (u k z) ^ 2, fun k ↦ mem_image_of_mem _ (hu k), fun z ↦ (hlim z).pow 2⟩
  have hdisc_ℒ_eq : ∀ x : Fin n → α,
      empiricalSupDiscrepancy P ℒ_r x = empiricalSupDiscrepancy P ℒ_ℋ x :=
    fun x ↦ empiricalSupDiscrepancy_eq_of_pointwiseDense_of_integrable P hℒ_ℋ_sub hℒ_meas
      (integrable_const (μ := P) (B ^ 2)) hℒ_bdd hℒ_lim x
  have hℒ_ℋ_eq_φ : ℒ_ℋ = (fun g z ↦ φ (g z)) '' ℋ_r := by
    ext h; simp only [ℒ_ℋ, mem_image]
    refine exists_congr fun g ↦ and_congr_right fun hg ↦ ?_
    obtain ⟨f, hf, rfl, _⟩ := hℋ_sub hg
    have hfun : (fun z ↦ (f z - f₀ z) ^ 2) = fun z ↦ φ (f z - f₀ z) := funext fun z ↦ by
      have hb := abs_le.mp (hbdd f hf z); dsimp [φ]; rw [min_eq_right hb.2, max_eq_right hb.1]
    rw [hfun]
  have h𝒢_bdd : ∀ g ∈ 𝒢_r, ∀ z, |g z| ≤ B := by
    rintro g ⟨f, hf, rfl, _⟩ z; exact hbdd f hf z
  have hrad_𝒢_eq : ∀ x : Fin n → α,
      absEmpiricalRademacherComplexity 𝒢_r x = absEmpiricalRademacherComplexity ℋ_r x :=
    fun x ↦ absEmpiricalRademacherComplexity_eq_of_pointwiseDense_of_envelope (F := fun _ ↦ B)
      hℋ_sub x (fun g hg i ↦ h𝒢_bdd g hg (x i)) hℋ_lim
  have hcontr : ∀ x : Fin n → α, absEmpiricalRademacherComplexity ℒ_ℋ x ≤
      4 * B * absEmpiricalRademacherComplexity 𝒢_r x := fun x ↦ by
    rw [hℒ_ℋ_eq_φ, hrad_𝒢_eq x]
    have hc := absEmpiricalRademacherComplexity_comp_lipschitz_le (ℱ := ℋ_r) (x := x)
      ⟨B, fun g hg i ↦ h𝒢_bdd g (hℋ_sub hg) (x i)⟩ (by positivity : 0 ≤ 2 * B) φ hφ_lip hφ0
    nlinarith [absEmpiricalRademacherComplexity_nonneg ℋ_r x]
  have hE_ℒ_le : ∫ x : Fin n → α, empiricalSupDiscrepancy P ℒ_ℋ x ∂Pn ≤ E_loc := by
    have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) P
      (hℋ_cnt.image _) (fun h hh ↦ hℒ_meas h (hℒ_ℋ_sub hh)) (sq_nonneg B)
      (fun h hh ↦ hℒ_bdd h (hℒ_ℋ_sub hh))
    rw [absPopulationRademacherComplexity_def] at hsym
    have h𝒢_meas : ∀ g ∈ 𝒢_r, Measurable g := by
      rintro g ⟨f, hf, rfl, _⟩; exact (hmeas f hf).sub hf₀
    have hrad_𝒢_int : Integrable (fun x : Fin n → α ↦ absEmpiricalRademacherComplexity 𝒢_r x) Pn :=
      Integrable.of_bound ((measurable_absEmpiricalRademacherComplexity hℋ_cnt
        (fun g hg ↦ h𝒢_meas g (hℋ_sub hg))).aestronglyMeasurable.congr
          (ae_of_all Pn fun x ↦ (hrad_𝒢_eq x).symm))
        B (ae_of_all Pn fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ _)]
          exact absEmpiricalRademacherComplexity_le_of_bdd hB.le (fun g hg i ↦ h𝒢_bdd g hg (x i)))
    have hrad_ℒ_int : Integrable (fun x : Fin n → α ↦ absEmpiricalRademacherComplexity ℒ_ℋ x) Pn :=
      Integrable.of_bound (measurable_absEmpiricalRademacherComplexity (hℋ_cnt.image _)
        (fun h hh ↦ hℒ_meas h (hℒ_ℋ_sub hh))).aestronglyMeasurable
        (B ^ 2) (ae_of_all Pn fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ _)]
          exact absEmpiricalRademacherComplexity_le_of_bdd (sq_nonneg B)
            (fun h hh i ↦ hℒ_bdd h (hℒ_ℋ_sub hh) (x i)))
    have hrad_int_le : ∫ x : Fin n → α, absEmpiricalRademacherComplexity ℒ_ℋ x ∂Pn ≤
        4 * B * ∫ x : Fin n → α, absEmpiricalRademacherComplexity 𝒢_r x ∂Pn := by
      rw [← integral_const_mul]; exact integral_mono hrad_ℒ_int (hrad_𝒢_int.const_mul _) hcontr
    have hloc := integral_absEmpiricalRademacherComplexity_localized_le P hn hpdim hmeas hf₀ hB
      hbdd hr ⟨ℋ_r, hℋ_sub, hℋ_cnt, hℋ_lim⟩
    have hloc' : ∫ x : Fin n → α, absEmpiricalRademacherComplexity 𝒢_r x ∂Pn ≤
        50000000 * (r * √L2 + B * L2) := hloc.trans_eq (by dsimp [L2]; ring)
    calc ∫ x : Fin n → α, empiricalSupDiscrepancy P ℒ_ℋ x ∂Pn
        ≤ 2 * ∫ x : Fin n → α, absEmpiricalRademacherComplexity ℒ_ℋ x ∂Pn := hsym
      _ ≤ 2 * (4 * B * ∫ x : Fin n → α, absEmpiricalRademacherComplexity 𝒢_r x ∂Pn) :=
          mul_le_mul_of_nonneg_left hrad_int_le zero_le_two
      _ ≤ 2 * (4 * B * (50000000 * (r * √L2 + B * L2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hloc' (by positivity)) zero_le_two
      _ = E_loc := by dsimp [E_loc, L2]; ring
  have : Nonempty ℋ_r := hℋ_ne.to_subtype
  have : Countable ℋ_r := hℋ_cnt.to_subtype
  let f_cen : ℋ_r → α → ℝ := fun j z ↦ (j.1 z) ^ 2 - ∫ y, (j.1 y) ^ 2 ∂P
  have hf_cen_meas : ∀ j : ℋ_r, Measurable (f_cen j) := fun j ↦
    ((hℒ_meas _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)))).sub measurable_const
  have hf_cen_bdd : ∀ j : ℋ_r, ∀ z, |f_cen j z| ≤ B ^ 2 := fun j z ↦ by
    have h1_le : (j.1 z) ^ 2 ≤ B ^ 2 := by
      have h0 := hℒ_bdd _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)) z
      rwa [abs_of_nonneg (sq_nonneg _)] at h0
    have hint_j := integrable_of_abs_le_const P (hℒ_meas _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)))
      (hℒ_bdd _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)))
    have hmean_nn : 0 ≤ ∫ y, (j.1 y) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hmean_le : ∫ y, (j.1 y) ^ 2 ∂P ≤ B ^ 2 :=
      (integral_mono hint_j (integrable_const (B ^ 2)) fun y ↦ by
        have := hℒ_bdd _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)) y
        rwa [abs_of_nonneg (sq_nonneg _)] at this).trans_eq (by simp)
    dsimp [f_cen]; rw [abs_le]; constructor <;> linarith [sq_nonneg (j.1 z)]
  have hf_cen_mean : ∀ (j : ℋ_r) (i : Fin n), ∫ x : Fin n → α, f_cen j (x i) ∂Pn = 0 := fun j i ↦ by
    rw [← integral_map (measurable_pi_apply i).aemeasurable (hf_cen_meas j).aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq]
    have hint_j := integrable_of_abs_le_const P (hℒ_meas _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)))
      (hℒ_bdd _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)))
    dsimp [f_cen]; rw [integral_sub hint_j (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hbousq := measureReal_iSup_abs_sum_ge_le_bousquet (μ := Pn)
    (X := fun (i : Fin n) (x : Fin n → α) ↦ x i) (fun i ↦ measurable_pi_apply i)
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P) fun _ ↦ aemeasurable_id)
    hf_cen_meas (sq_nonneg B) hf_cen_bdd hf_cen_mean (by positivity : 0 ≤ (n : ℝ) * s)
  dsimp only at hbousq
  have hZ_eq : ∀ x : Fin n → α,
      (⨆ j : ℋ_r, |∑ i : Fin n, f_cen j (x i)|) = (n : ℝ) * empiricalSupDiscrepancy P ℒ_ℋ x :=
    fun x ↦ by
      have hterm_eq : ∀ g (hg : g ∈ ℋ_r),
          |empiricalExpectation x (fun z ↦ (g z) ^ 2) - ∫ z, (g z) ^ 2 ∂P| =
            (n : ℝ)⁻¹ * |∑ i : Fin n, f_cen ⟨g, hg⟩ (x i)| := fun g hg ↦ by
        have hsum_c : ∑ i : Fin n, f_cen ⟨g, hg⟩ (x i) =
            (∑ i : Fin n, (g (x i)) ^ 2) - (n : ℝ) * ∫ z, (g z) ^ 2 ∂P := by
          dsimp [f_cen]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [empiricalExpectation_def, Fintype.card_fin, hsum_c,
          ← abs_of_nonneg (inv_nonneg.mpr hn_pos.le), ← abs_mul]
        congr 1; simp [abs_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hn_pos.ne']
      rw [empiricalSupDiscrepancy_def]
      have himg : ((fun h ↦ |empiricalExpectation x h - ∫ z, h z ∂P|) '' ℒ_ℋ) =
          range fun j : ℋ_r ↦ (n : ℝ)⁻¹ * |∑ i : Fin n, f_cen j (x i)| := by
        ext y; simp only [ℒ_ℋ, mem_image, mem_range, Subtype.exists]
        exact ⟨by rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, (hterm_eq g hg).symm⟩,
          by rintro ⟨g, hg, rfl⟩; exact ⟨fun z ↦ (g z) ^ 2, ⟨g, hg, rfl⟩, hterm_eq g hg⟩⟩
      have hbd_j : BddAbove (range fun j : ℋ_r ↦ |∑ i : Fin n, f_cen j (x i)|) :=
        ⟨(n : ℝ) * B ^ 2, by
          rintro _ ⟨j, rfl⟩
          exact ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ hf_cen_bdd j (x i))).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])⟩
      have hbd_j2 : BddAbove (range fun j : ℋ_r ↦ (n : ℝ)⁻¹ * |∑ i : Fin n, f_cen j (x i)|) :=
        ⟨B ^ 2, by
          rintro _ ⟨j, rfl⟩; rw [inv_mul_le_iff₀ hn_pos]
          exact ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ hf_cen_bdd j (x i))).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])⟩
      have hsup_mul : (⨆ j : ℋ_r, (n : ℝ)⁻¹ * |∑ i : Fin n, f_cen j (x i)|) =
          (n : ℝ)⁻¹ * (⨆ j : ℋ_r, |∑ i : Fin n, f_cen j (x i)|) := by
        refine le_antisymm (ciSup_le fun j ↦
          mul_le_mul_of_nonneg_left (le_ciSup hbd_j j) (inv_nonneg.mpr hn_pos.le)) ?_
        rw [inv_mul_le_iff₀ hn_pos]; refine ciSup_le fun j ↦ ?_
        rw [← inv_mul_le_iff₀ hn_pos]; exact le_ciSup hbd_j2 j
      rw [himg]
      change (⨆ j : ℋ_r, |∑ i : Fin n, f_cen j (x i)|) =
        (n : ℝ) * (⨆ j : ℋ_r, (n : ℝ)⁻¹ * |∑ i : Fin n, f_cen j (x i)|)
      rw [hsup_mul, mul_inv_cancel_left₀ hn_pos.ne']
  have hσ_le : (⨆ j : ℋ_r, ∑ i : Fin n, ∫ x : Fin n → α, (f_cen j (x i)) ^ 2 ∂Pn) ≤
      (n : ℝ) * B ^ 2 * r ^ 2 := by
    refine ciSup_le fun j ↦ (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ B ^ 2 * r ^ 2)
      fun i _ ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
    let sq_fcen : α → ℝ := fun y ↦ (f_cen j y) ^ 2
    have hmap_eq : ∫ x : Fin n → α, sq_fcen (x i) ∂Pn = ∫ y : α, sq_fcen y ∂P := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable
        ((hf_cen_meas j).pow_const 2).aestronglyMeasurable,
        (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq]
    change ∫ x : Fin n → α, sq_fcen (x i) ∂Pn ≤ B ^ 2 * r ^ 2
    rw [hmap_eq]
    have hint_j2 := integrable_of_abs_le_const P (hℒ_meas _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)))
      (hℒ_bdd _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)))
    have hint_j4 := integrable_sq_of_abs_le_const P (hℒ_meas _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)))
      (hℒ_bdd _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)))
    have hexp := integral_sq_sub_mean_sq P (hℒ_meas _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)))
      (hℒ_bdd _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)))
    have h4_le : ∫ y, ((j.1 y) ^ 2) ^ 2 ∂P ≤ B ^ 2 * ∫ y, (j.1 y) ^ 2 ∂P :=
      (integral_mono hint_j4 (hint_j2.const_mul (B ^ 2)) fun y ↦ by
        have hb := hℒ_bdd _ (hℒ_ℋ_sub (mem_image_of_mem _ j.2)) y
        rw [abs_of_nonneg (sq_nonneg _)] at hb; nlinarith [sq_nonneg (j.1 y)]).trans_eq
        (integral_const_mul _ _)
    obtain ⟨f, _, hjeq, hl2⟩ := hℋ_sub j.2
    dsimp only [sq_fcen, f_cen]; rw [hjeq] at hexp h4_le ⊢
    rw [hexp]; nlinarith [sq_nonneg (∫ z, (f z - f₀ z) ^ 2 ∂P)]
  have hEZ_le : ∫ x', (⨆ j : ℋ_r, |∑ i : Fin n, f_cen j (x' i)|) ∂Pn ≤ (n : ℝ) * E_loc := by
    simp_rw [hZ_eq, integral_const_mul]; exact mul_le_mul_of_nonneg_left hE_ℒ_le hn_pos.le
  have hsub_ev : { x : Fin n → α | E_loc + s ≤ empiricalSupDiscrepancy P ℒ_r x } ⊆
      { x : Fin n → α | (∫ x', ⨆ j : ℋ_r, |∑ i : Fin n, f_cen j (x' i)| ∂Pn) + (n : ℝ) * s ≤
        ⨆ j : ℋ_r, |∑ i : Fin n, f_cen j (x i)| } := by
    intro x hx; simp only [mem_ofPred_eq] at hx ⊢
    rw [hdisc_ℒ_eq x] at hx; rw [hZ_eq x]
    have := mul_le_mul_of_nonneg_left hx hn_pos.le; linarith
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [sq, mul_zero, zero_div, neg_zero, Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  refine (measureReal_mono hsub_ev).trans (hbousq.trans (Real.exp_le_exp.mpr (neg_le_neg ?_)))
  have hL2_pos : 0 < L2 := by dsimp [L2]; have := half_le_log_add_two n; positivity
  have hden_pos : 0 < 2 * B ^ 2 * (r ^ 2 + 2 * E_loc) + (2 / 3) * B ^ 2 * s := by
    dsimp [E_loc]; positivity
  have hden_le : 2 * ((⨆ j : ℋ_r, ∑ i : Fin n, ∫ x : Fin n → α, (f_cen j (x i)) ^ 2 ∂Pn) +
      2 * B ^ 2 * ∫ x', ⨆ j : ℋ_r, |∑ i : Fin n, f_cen j (x' i)| ∂Pn) +
      (2 / 3) * B ^ 2 * ((n : ℝ) * s) ≤
      (n : ℝ) * (2 * B ^ 2 * (r ^ 2 + 2 * E_loc) + (2 / 3) * B ^ 2 * s) := by nlinarith
  have hden1_pos : 0 < 2 * ((⨆ j : ℋ_r, ∑ i : Fin n, ∫ x : Fin n → α, (f_cen j (x i)) ^ 2 ∂Pn) +
      2 * B ^ 2 * ∫ x', ⨆ j : ℋ_r, |∑ i : Fin n, f_cen j (x' i)| ∂Pn) +
      (2 / 3) * B ^ 2 * ((n : ℝ) * s) := by
    have hσ_nn : 0 ≤ ⨆ j : ℋ_r, ∑ i : Fin n, ∫ x : Fin n → α, (f_cen j (x i)) ^ 2 ∂Pn :=
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
        (le_ciSup ⟨(n : ℝ) * (B ^ 2) ^ 2, by
          rintro _ ⟨j, rfl⟩
          exact (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ (B ^ 2) ^ 2) fun i _ ↦
            (integral_mono (integrable_sq_of_abs_le_const Pn
              ((hf_cen_meas j).comp (measurable_pi_apply i)) fun x ↦ hf_cen_bdd j (x i))
              (integrable_const ((B ^ 2) ^ 2)) fun x ↦ by
                simp only [Function.comp_apply]; rw [← sq_abs (f_cen j (x i))]
                exact pow_le_pow_left₀ (abs_nonneg _) (hf_cen_bdd j (x i)) 2).trans_eq
              (by simp)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])⟩
          (⟨_, hℋ_ne.some_mem⟩ : ℋ_r))
    have hEZ_nn : 0 ≤ ∫ x', ⨆ j : ℋ_r, |∑ i : Fin n, f_cen j (x' i)| ∂Pn :=
      integral_nonneg fun x' ↦ by
        rw [hZ_eq x']; exact mul_nonneg hn_pos.le (empiricalSupDiscrepancy_nonneg _ _ _)
    positivity
  rw [div_le_div_iff₀ (by positivity) hden1_pos]
  exact (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans_eq (by ring)

/-- **High-probability fast-rate empirical least-squares oracle inequality** via dyadic peeling
over $L^2(P)$-shells $r_k = 2^{k+1} \rho$. -/
theorem HasPseudoDimLe.measureReal_empiricalLeastSquares_oracle_le {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {f₀ : α → ℝ} (hf₀ : Measurable f₀) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z - f₀ z| ≤ B) {f_star : α → ℝ} (hf_star : f_star ∈ ℱ)
    (hsep : ∀ r : ℝ, 0 < r → HasCountablePointwiseDense
      { g : α → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 })
    {f_hat : (Fin n → α) → (α → ℝ)} (hf_hat_mem : ∀ x, f_hat x ∈ ℱ)
    {ε u : ℝ} (hε : 0 ≤ ε) (hu : 0 < u)
    (hf_hat_erm : ∀ x, empiricalExpectation x (fun z ↦ (f_hat x z - f₀ z) ^ 2) ≤
      empiricalExpectation x (fun z ↦ (f_star z - f₀ z) ^ 2) + ε) :
    let L2 : ℝ := ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)
    (Measure.pi fun _ : Fin n ↦ P).real
        { x : Fin n → α | 2 * (∫ z, (f_star z - f₀ z) ^ 2 ∂P) +
          10 ^ 20 * B ^ 2 * L2 + 2 * ε + u < ∫ z, (f_hat x z - f₀ z) ^ 2 ∂P } ≤
      2 * Real.exp (-((n : ℝ) * u / (576 * B ^ 2))) := by
  classical
  intro L2
  set C20 : ℝ := 10 ^ 20
  have hC20_pos : 0 < C20 := by positivity
  have hC20_ge : (10000000000 : ℝ) ^ 2 ≤ C20 := by dsimp [C20]; norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) := half_le_log_add_two n
  have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hL2_pos : 0 < L2 := by dsimp [L2]; positivity
  have hnL2_ge : (1 / 2 : ℝ) ≤ (n : ℝ) * L2 := by
    dsimp [L2]; rw [mul_div_cancel₀ _ hn_pos.ne']; nlinarith
  let Pn : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ P)
  let risk : (α → ℝ) → ℝ := fun f ↦ ∫ z, (f z - f₀ z) ^ 2 ∂P
  have hrisk_nn : ∀ f, 0 ≤ risk f := fun f ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let ρ : ℝ := √(2 * risk f_star + C20 * B ^ 2 * L2 + 2 * ε + u)
  have hρ_sq : ρ ^ 2 = 2 * risk f_star + C20 * B ^ 2 * L2 + 2 * ε + u :=
    Real.sq_sqrt (by have := hrisk_nn f_star; positivity)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by have := hrisk_nn f_star; positivity)
  have h4_ge : ∀ m : ℕ, (m : ℝ) + 1 ≤ ((2 : ℝ) ^ m) ^ 2 := fun m ↦ by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ (2 : ℝ) m, mul_pow, Nat.cast_add, Nat.cast_one]
      have : (1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      linarith
  let shell : ℕ → Set (Fin n → α) := fun k ↦
    { x | ((2 : ℝ) ^ k * ρ) ^ 2 < risk (f_hat x) ∧ risk (f_hat x) ≤ ((2 : ℝ) ^ (k + 1) * ρ) ^ 2 }
  have hunion : { x : Fin n → α | ρ ^ 2 < risk (f_hat x) } ⊆ ⋃ k : ℕ, shell k := by
    intro x hx; simp only [mem_ofPred_eq] at hx
    have hex : ∃ m : ℕ, risk (f_hat x) ≤ ((2 : ℝ) ^ m * ρ) ^ 2 := by
      obtain ⟨m, hm⟩ := exists_nat_gt (risk (f_hat x) / ρ ^ 2)
      refine ⟨m, ?_⟩; rw [mul_pow, ← div_le_iff₀ (sq_pos_of_pos hρ_pos)]
      exact hm.le.trans (by linarith [h4_ge m])
    let m := Nat.find hex
    have hm_le : risk (f_hat x) ≤ ((2 : ℝ) ^ m * ρ) ^ 2 := Nat.find_spec hex
    have hm_ne0 : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero, one_mul] at hm_le; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
    rw [hk] at hm_le
    exact mem_iUnion.mpr ⟨k, not_le.mp (Nat.find_min hex (show k < m by omega)), hm_le⟩
  have hshell_le : ∀ k : ℕ, Pn.real (shell k) ≤
      Real.exp (-(((k : ℝ) + 1) * ((n : ℝ) * u / (576 * B ^ 2) + 1))) := fun k ↦ by
    let r_k : ℝ := (2 : ℝ) ^ (k + 1) * ρ
    let b_k : ℝ := (2 : ℝ) ^ k * ρ
    have hrk_pos : 0 < r_k := by dsimp [r_k]; positivity
    have hbk_pos : 0 < b_k := by dsimp [b_k]; positivity
    have hrk_eq : r_k = 2 * b_k := by dsimp [r_k, b_k]; ring
    have hbk_ge_ρ : ρ ≤ b_k := le_mul_of_one_le_left hρ_pos.le (one_le_pow₀ (by norm_num))
    let E_k : ℝ := 400000000 * B * (r_k * √L2 + B * L2)
    let s_k : ℝ := (1 / 8 : ℝ) * b_k ^ 2
    have hEk_le : E_k ≤ (1 / 8 : ℝ) * b_k ^ 2 := by
      have hbk_sq_ge_ρ : ρ ^ 2 ≤ b_k ^ 2 := (sq_le_sq₀ hρ_pos.le hbk_pos.le).mpr hbk_ge_ρ
      have hbk_sq : C20 * B ^ 2 * L2 ≤ b_k ^ 2 := by have := hrisk_nn f_star; linarith [hρ_sq]
      have hbk_ge_L : 10000000000 * B * √L2 ≤ b_k := by
        refine (sq_le_sq₀ (by positivity) hbk_pos.le).mp ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt hL2_pos.le]
        have h10 : (10000000000 : ℝ) ^ 2 * B ^ 2 * L2 ≤ C20 * B ^ 2 * L2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC20_ge (sq_nonneg B)) hL2_pos.le
        linarith
      have hterm1 : 800000000 * B * b_k * √L2 ≤ (1 / 10 : ℝ) * b_k ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hbk_ge_L (show 0 ≤ (1 / 10 : ℝ) * b_k by positivity)
        linarith [show (1 / 10 : ℝ) * b_k * (10000000000 * B * √L2) =
          1000000000 * B * b_k * √L2 by ring,
          show (1 / 10 : ℝ) * b_k * b_k = (1 / 10 : ℝ) * b_k ^ 2 by ring,
          show 0 ≤ B * b_k * √L2 by positivity]
      have hterm2 : 400000000 * B ^ 2 * L2 ≤ (1 / 100 : ℝ) * b_k ^ 2 := by
        have h100 : 400000000 * B ^ 2 * L2 ≤ (1 / 100 : ℝ) * (C20 * B ^ 2 * L2) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (show (400000000 : ℝ) ≤ (1 / 100 : ℝ) * C20 by linarith [hC20_ge])
            (sq_nonneg B)) hL2_pos.le).trans_eq (by ring)
        linarith
      dsimp [E_k]; rw [hrk_eq]
      linarith [sq_nonneg b_k, show 400000000 * B * (2 * b_k * √L2 + B * L2) =
        800000000 * B * b_k * √L2 + 400000000 * B ^ 2 * L2 by ring]
    let ℒ_k : Set (α → ℝ) :=
      { h : α → ℝ | ∃ f ∈ ℱ, h = (fun z ↦ (f z - f₀ z) ^ 2) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r_k ^ 2 }
    have hsub_k : shell k ⊆ { x : Fin n → α | E_k + s_k ≤ empiricalSupDiscrepancy P ℒ_k x } := by
      intro x ⟨hx_lo, hx_hi⟩
      have hbk_sq_ge_ρ : ρ ^ 2 ≤ b_k ^ 2 := (sq_le_sq₀ hρ_pos.le hbk_pos.le).mpr hbk_ge_ρ
      have hstar_mem : (fun z ↦ (f_star z - f₀ z) ^ 2) ∈ ℒ_k := by
        refine ⟨f_star, hf_star, rfl, ?_⟩
        have h1 : risk f_star ≤ (1 / 2 : ℝ) * b_k ^ 2 := by
          have := hrisk_nn f_star; linarith [hρ_sq, show 0 ≤ C20 * B ^ 2 * L2 by positivity]
        rw [hrk_eq]; linarith [sq_nonneg b_k, show (2 * b_k) ^ 2 = 4 * b_k ^ 2 by ring]
      have hbdd_ℒ : BddAbove ((fun h ↦ |empiricalExpectation x h - ∫ z, h z ∂P|) '' ℒ_k) :=
        ⟨2 * B ^ 2, by
          rintro _ ⟨_, ⟨f, hf, rfl, _⟩, rfl⟩
          have h1 : |empiricalExpectation x (fun z ↦ (f z - f₀ z) ^ 2)| ≤ B ^ 2 := by
            rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
            exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (g := fun _ ↦ B ^ 2) fun i _ ↦ by
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (f (x i) - f₀ (x i))]
                exact pow_le_pow_left₀ (abs_nonneg _) (hbdd f hf (x i)) 2))
              (inv_nonneg.mpr hn_pos.le)).trans_eq
              (by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne'])
          have h2 : |∫ z, (f z - f₀ z) ^ 2 ∂P| ≤ B ^ 2 := by
            rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
            exact (integral_mono
              (integrable_sq_of_abs_le_const P ((hmeas f hf).sub hf₀) (hbdd f hf))
              (integrable_const (B ^ 2)) fun z ↦ by
                simp only [Pi.sub_apply]; rw [← sq_abs (f z - f₀ z)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hbdd f hf z) 2).trans_eq (by simp)
          exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))⟩
      have hd1 : risk (f_hat x) - empiricalExpectation x (fun z ↦ (f_hat x z - f₀ z) ^ 2) ≤
          empiricalSupDiscrepancy P ℒ_k x :=
        (le_abs_self _).trans ((abs_sub_comm _ _).trans_le
          (le_csSup hbdd_ℒ (mem_image_of_mem _ ⟨f_hat x, hf_hat_mem x, rfl, hx_hi⟩)))
      have hd2 : empiricalExpectation x (fun z ↦ (f_star z - f₀ z) ^ 2) - risk f_star ≤
          empiricalSupDiscrepancy P ℒ_k x :=
        (le_abs_self _).trans (le_csSup hbdd_ℒ (mem_image_of_mem _ hstar_mem))
      have herm := hf_hat_erm x
      have hhalf : risk f_star + ε ≤ (1 / 2 : ℝ) * b_k ^ 2 := by
        have := hrisk_nn f_star; linarith [hρ_sq, show 0 ≤ C20 * B ^ 2 * L2 by positivity]
      dsimp [s_k]; linarith
    have hbousq_k := hpdim.measureReal_empiricalSupDiscrepancy_localized_ge_le P hn hmeas hf₀ hB
      hbdd (r := r_k) (s := s_k) hrk_pos (by positivity) (hsep r_k hrk_pos)
    dsimp only [E_k, s_k, ℒ_k] at hsub_k ⊢
    refine (measureReal_mono hsub_k).trans (hbousq_k.trans (Real.exp_le_exp.mpr (neg_le_neg ?_)))
    have hden_le : 2 * B ^ 2 * (r_k ^ 2 + 2 * (400000000 * B * (r_k * √L2 + B * L2))) +
        (2 / 3) * B ^ 2 * ((1 / 8 : ℝ) * b_k ^ 2) ≤ 9 * B ^ 2 * b_k ^ 2 := by
      have hmul_Ek : 4 * B ^ 2 * (400000000 * B * (r_k * √L2 + B * L2)) ≤
          4 * B ^ 2 * ((1 / 8 : ℝ) * b_k ^ 2) := mul_le_mul_of_nonneg_left hEk_le (by positivity)
      rw [hrk_eq] at hmul_Ek ⊢
      linarith [show 0 ≤ B ^ 2 * b_k ^ 2 by positivity,
        show 2 * B ^ 2 * ((2 * b_k) ^ 2 + 2 * (400000000 * B * (2 * b_k * √L2 + B * L2))) +
          (2 / 3) * B ^ 2 * ((1 / 8 : ℝ) * b_k ^ 2) =
          8 * B ^ 2 * b_k ^ 2 + 4 * B ^ 2 * (400000000 * B * (2 * b_k * √L2 + B * L2)) +
          (1 / 12 : ℝ) * B ^ 2 * b_k ^ 2 by ring]
    have hden_pos : 0 < 2 * B ^ 2 * (r_k ^ 2 + 2 * (400000000 * B * (r_k * √L2 + B * L2))) +
        (2 / 3) * B ^ 2 * ((1 / 8 : ℝ) * b_k ^ 2) := by positivity
    have hbk_sq_ge : ((k : ℝ) + 1) * (u + 1152 * B ^ 2 * L2) ≤ b_k ^ 2 := by
      have h1 : u + 1152 * B ^ 2 * L2 ≤ ρ ^ 2 := by
        have := hrisk_nn f_star
        have h1152 : 1152 * B ^ 2 * L2 ≤ C20 * B ^ 2 * L2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (show (1152 : ℝ) ≤ C20 by linarith [hC20_ge]) (sq_nonneg B)) hL2_pos.le
        linarith [hρ_sq]
      calc ((k : ℝ) + 1) * (u + 1152 * B ^ 2 * L2)
          ≤ ((2 : ℝ) ^ k) ^ 2 * ρ ^ 2 := mul_le_mul (h4_ge k) h1 (by positivity) (by positivity)
        _ = b_k ^ 2 := by dsimp [b_k]; ring
    rw [le_div_iff₀ hden_pos]
    calc ((k : ℝ) + 1) * ((n : ℝ) * u / (576 * B ^ 2) + 1) *
          (2 * B ^ 2 * (r_k ^ 2 + 2 * (400000000 * B * (r_k * √L2 + B * L2))) +
            (2 / 3) * B ^ 2 * ((1 / 8 : ℝ) * b_k ^ 2))
        ≤ ((k : ℝ) + 1) * ((n : ℝ) * u / (576 * B ^ 2) + 1) * (9 * B ^ 2 * b_k ^ 2) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = (1 / 64 : ℝ) * (n : ℝ) * (((k : ℝ) + 1) * (u + 576 * B ^ 2 / (n : ℝ))) * b_k ^ 2 := by
          field_simp [hB.ne', hn_pos.ne']; ring
      _ ≤ (1 / 64 : ℝ) * (n : ℝ) * (((k : ℝ) + 1) * (u + 1152 * B ^ 2 * L2)) * b_k ^ 2 := by
          have hL_inv : 576 * B ^ 2 / (n : ℝ) ≤ 1152 * B ^ 2 * L2 := by
            rw [div_le_iff₀ hn_pos]
            calc 576 * B ^ 2 = (1152 * B ^ 2) * (1 / 2 : ℝ) := by ring
              _ ≤ (1152 * B ^ 2) * ((n : ℝ) * L2) :=
                  mul_le_mul_of_nonneg_left hnL2_ge (by positivity)
              _ = 1152 * B ^ 2 * L2 * (n : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hL_inv) (by positivity)) (by positivity))
            (sq_nonneg b_k)
      _ ≤ (1 / 64 : ℝ) * (n : ℝ) * b_k ^ 2 * b_k ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbk_sq_ge (by positivity))
            (sq_nonneg b_k)
      _ = (n : ℝ) * ((1 / 8 : ℝ) * b_k ^ 2) ^ 2 := by ring
  let a : ℝ := (n : ℝ) * u / (576 * B ^ 2) + 1
  have ha_ge1 : 1 ≤ a := by dsimp [a]; linarith [show 0 ≤ (n : ℝ) * u / (576 * B ^ 2) by positivity]
  have hexp_lt_half : Real.exp (-a) < 1 / 2 := by
    have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc Real.exp (-a) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ < 1 / 2 := by rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hexp_lt_one : Real.exp (-a) < 1 := by linarith
  have hterm_eq : ∀ k : ℕ, Real.exp (-(((k : ℝ) + 1) * a)) = Real.exp (-a) * (Real.exp (-a)) ^ k :=
    fun k ↦ by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hsum_geom : Summable (fun k : ℕ ↦ Real.exp (-(((k : ℝ) + 1) * a))) := by
    simp_rw [hterm_eq]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt_one).mul_left _
  have htsum_le : ∑' k : ℕ, Real.exp (-(((k : ℝ) + 1) * a)) ≤
      2 * Real.exp (-((n : ℝ) * u / (576 * B ^ 2))) := by
    simp_rw [hterm_eq]; rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt_one]
    have h1 : Real.exp (-a) * (1 - Real.exp (-a))⁻¹ ≤ 2 * Real.exp (-a) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; nlinarith [Real.exp_pos (-a)]
    have h2 : Real.exp (-a) ≤ Real.exp (-((n : ℝ) * u / (576 * B ^ 2))) :=
      Real.exp_le_exp.mpr (by dsimp [a]; linarith)
    linarith
  have hsum_shell : Summable (fun k : ℕ ↦ Pn.real (shell k)) :=
    hsum_geom.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hshell_le
  have htsum_shell : ∑' k : ℕ, Pn.real (shell k) ≤ 2 * Real.exp (-((n : ℝ) * u / (576 * B ^ 2))) :=
    (Summable.tsum_le_tsum hshell_le hsum_shell hsum_geom).trans htsum_le
  have hiUnion_le : Pn.real (⋃ k : ℕ, shell k) ≤ ∑' k : ℕ, Pn.real (shell k) := by
    have h_ne_top : (∑' k : ℕ, Pn (shell k)) ≠ ⊤ := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine ne_of_lt (lt_of_le_of_lt (iSup_le fun N ↦ ?_)
        (@ENNReal.ofReal_lt_top (2 * Real.exp (-((n : ℝ) * u / (576 * B ^ 2))))))
      rw [Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_toReal (measure_ne_top Pn (shell k))).symm]
      simp_rw [← measureReal_def]; rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
      exact ENNReal.ofReal_le_ofReal
        ((hsum_shell.sum_le_tsum (Finset.range N) (fun _ _ ↦ measureReal_nonneg)).trans htsum_shell)
    rw [measureReal_def]
    exact (ENNReal.toReal_mono h_ne_top (measure_iUnion_le shell)).trans_eq
      (ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top Pn (shell k))
  rw [show { x : Fin n → α | 2 * risk f_star + C20 * B ^ 2 * L2 + 2 * ε + u < risk (f_hat x) } =
    { x : Fin n → α | ρ ^ 2 < risk (f_hat x) } by ext x; simp [hρ_sq]]
  exact (measureReal_mono hunion).trans (hiUnion_le.trans htsum_shell)

end Peeling

/-! ### 3. Expected Fast-Rate Empirical Least-Squares Oracle Inequality -/

section OracleExpectation

/-- **Expected fast-rate empirical least-squares oracle inequality** relative to any $f^* \in
\mathcal{F}$:
$\mathbb{E}\|\hat{f}_X - f_0\|_{L^2(P)}^2 \le 2 \|f^* - f_0\|_{L^2(P)}^2 +
(10^{20} + 4608) B^2 \frac{(d + 1)\log(n + 2)}{n} + 2\varepsilon$. -/
theorem HasPseudoDimLe.integral_empiricalLeastSquares_oracle_le {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {f₀ : α → ℝ} (hf₀ : Measurable f₀) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z - f₀ z| ≤ B) {f_star : α → ℝ} (hf_star : f_star ∈ ℱ)
    (hsep : ∀ r : ℝ, 0 < r → HasCountablePointwiseDense
      { g : α → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 })
    {f_hat : (Fin n → α) → (α → ℝ)} (hf_hat_mem : ∀ x, f_hat x ∈ ℱ)
    (hf_hat_meas : Measurable (Function.uncurry f_hat))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hf_hat_erm : ∀ x, empiricalExpectation x (fun z ↦ (f_hat x z - f₀ z) ^ 2) ≤
      empiricalExpectation x (fun z ↦ (f_star z - f₀ z) ^ 2) + ε) :
    ∫ x : Fin n → α, (∫ z, (f_hat x z - f₀ z) ^ 2 ∂P) ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      2 * (∫ z, (f_star z - f₀ z) ^ 2 ∂P) +
        (10 ^ 20 + 4608) * B ^ 2 * (((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) +
        2 * ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log ((n : ℝ) + 2) :=
    lt_of_lt_of_le (by norm_num) (half_le_log_add_two n)
  let Pn : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ P)
  let L2 : ℝ := ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)
  have hL2_pos : 0 < L2 := by dsimp [L2]; positivity
  have hnL2_ge : (1 / 2 : ℝ) ≤ (n : ℝ) * L2 := by
    dsimp [L2]; rw [mul_div_cancel₀ _ hn_pos.ne']
    nlinarith [half_le_log_add_two n, Nat.cast_nonneg (α := ℝ) d]
  let Y : (Fin n → α) → ℝ := fun x ↦ ∫ z, (f_hat x z - f₀ z) ^ 2 ∂P
  have hY_meas : Measurable Y :=
    (((hf_hat_meas.sub (hf₀.comp measurable_snd)).pow_const
      2).stronglyMeasurable.integral_prod_right').measurable
  have hY_bdd : ∀ x, 0 ≤ Y x ∧ Y x ≤ B ^ 2 := fun x ↦
    ⟨integral_nonneg fun _ ↦ sq_nonneg _,
      (integral_mono (integrable_sq_of_abs_le_const P ((hmeas _ (hf_hat_mem x)).sub hf₀)
        (hbdd _ (hf_hat_mem x))) (integrable_const (B ^ 2)) fun z ↦ by
        simp only [Pi.sub_apply]; rw [← sq_abs (f_hat x z - f₀ z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbdd _ (hf_hat_mem x) z) 2).trans_eq (by simp)⟩
  let c₀ : ℝ := 2 * (∫ z, (f_star z - f₀ z) ^ 2 ∂P) + 10 ^ 20 * B ^ 2 * L2 + 2 * ε
  have hc₀_nn : 0 ≤ c₀ := by
    have : 0 ≤ ∫ z, (f_star z - f₀ z) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp [c₀]; positivity
  let Z : (Fin n → α) → ℝ := fun x ↦ max 0 (Y x - c₀)
  have hZ_bdd : ∀ x, 0 ≤ Z x ∧ Z x ≤ B ^ 2 := fun x ↦
    ⟨le_max_left _ _, max_le (sq_nonneg B) (by linarith [(hY_bdd x).2, hc₀_nn])⟩
  have hZ_int : Integrable Z Pn := Integrable.of_bound
    (measurable_const.max (hY_meas.sub measurable_const)).aestronglyMeasurable (B ^ 2)
    (ae_of_all Pn fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hZ_bdd x).1]; exact (hZ_bdd x).2)
  let κ : ℝ := (n : ℝ) / (1152 * B ^ 2)
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hint_Z : ∫ x, Z x ∂Pn ≤ 2304 * B ^ 2 / (n : ℝ) := by
    let g_upper : ℝ → ℝ := fun t ↦ 2 * Real.exp (-κ * t)
    have hg_int : IntervalIntegrable g_upper volume 0 (B ^ 2) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 (B ^ 2)
    rw [hZ_int.integral_eq_integral_Ioc_meas_le (M := B ^ 2)
      (ae_of_all Pn fun _ ↦ le_max_left _ _)
      (ae_of_all Pn fun x ↦ max_le (sq_nonneg B) (by linarith [(hY_bdd x).2, hc₀_nn])),
      ← intervalIntegral.integral_of_le (sq_nonneg B)]
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (sq_nonneg B)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg B)).mpr
        ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono'
          (Antitone.measurable fun _ _ hst ↦
            measureReal_mono fun _ h ↦ hst.trans h).aestronglyMeasurable
          (ae_of_all _ fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
            exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)))
      hg_int fun t ht ↦ ?_).trans ?_
    · have hsub : { x : Fin n → α | t ≤ Z x } ⊆ { x : Fin n → α | c₀ + t / 2 < Y x } := by
        intro x hx; simp only [Z, mem_ofPred_eq, le_max_iff] at hx ⊢
        rcases hx with h0 | hpos <;> linarith [ht.1]
      exact (measureReal_mono hsub).trans ((hpdim.measureReal_empiricalLeastSquares_oracle_le P hn
        hmeas hf₀ hB hbdd hf_star hsep hf_hat_mem hε (half_pos ht.1) hf_hat_erm).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [κ]; ring_nf; exact le_rfl))
          zero_le_two))
    · dsimp only [g_upper]; rw [intervalIntegral.integral_const_mul]
      have hch := intervalIntegral.integral_comp_mul_left (fun s ↦ Real.exp s) (a := (0 : ℝ))
        (b := B ^ 2) (c := -κ) (neg_ne_zero.mpr hκ_pos.ne')
      rw [integral_exp, mul_zero, Real.exp_zero, smul_eq_mul] at hch
      rw [hch, show (-κ)⁻¹ = -(1152 * B ^ 2 / (n : ℝ)) by dsimp [κ]; rw [inv_neg, inv_div]]
      have hprod : 0 ≤ (2304 * B ^ 2 / (n : ℝ)) * Real.exp (-κ * B ^ 2) := by positivity
      linarith [show 2 * (-(1152 * B ^ 2 / (n : ℝ)) * (Real.exp (-κ * B ^ 2) - 1)) =
        2304 * B ^ 2 / (n : ℝ) - (2304 * B ^ 2 / (n : ℝ)) * Real.exp (-κ * B ^ 2) by ring]
  have hY_le_Z : ∫ x, Y x ∂Pn ≤ c₀ + ∫ x, Z x ∂Pn := by
    refine (integral_mono (Integrable.of_bound hY_meas.aestronglyMeasurable (B ^ 2)
      (ae_of_all Pn fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hY_bdd x).1]; exact (hY_bdd x).2))
      ((integrable_const c₀).add hZ_int) fun x ↦
        le_add_of_sub_left_le (le_max_right _ _)).trans_eq ?_
    simp only [Pi.add_apply]; rw [integral_add (integrable_const c₀) hZ_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hinv_le : 2304 * B ^ 2 / (n : ℝ) ≤ 4608 * B ^ 2 * L2 := by
    rw [div_le_iff₀ hn_pos]; nlinarith [sq_nonneg B]
  calc ∫ x : Fin n → α, Y x ∂Pn ≤ c₀ + ∫ x, Z x ∂Pn := hY_le_Z
    _ ≤ c₀ + 4608 * B ^ 2 * L2 := by linarith
    _ = 2 * (∫ z, (f_star z - f₀ z) ^ 2 ∂P) + (10 ^ 20 + 4608) * B ^ 2 * L2 + 2 * ε := by
        dsimp [c₀]; ring

/-- **Infimum form of the expected fast-rate empirical least-squares oracle inequality** over
any nonempty VC-subgraph class $\mathcal{F}$ bounded by $|f - f_0| \le B$:
$\mathbb{E}\|\hat{f}_X - f_0\|_{L^2(P)}^2 \le 2 \inf_{f \in \mathcal{F}} \|f - f_0\|_{L^2(P)}^2 +
(10^{20} + 4608)(B^2 + B)\frac{(d + 1)\log(n + 2)}{n} + 2\varepsilon$. -/
theorem HasPseudoDimLe.integral_empiricalLeastSquares_oracle_le_sInf {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty) {d : ℕ} (hpdim : HasPseudoDimLe ℱ d)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {f₀ : α → ℝ} (hf₀ : Measurable f₀) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z - f₀ z| ≤ B)
    (hsep : ∀ r : ℝ, 0 < r → HasCountablePointwiseDense
      { g : α → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 })
    {f_hat : (Fin n → α) → (α → ℝ)} (hf_hat_mem : ∀ x, f_hat x ∈ ℱ)
    (hf_hat_meas : Measurable (Function.uncurry f_hat))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hf_hat_erm : ∀ x, ∀ f ∈ ℱ, empiricalExpectation x (fun z ↦ (f_hat x z - f₀ z) ^ 2) ≤
      empiricalExpectation x (fun z ↦ (f z - f₀ z) ^ 2) + ε) :
    ∫ x : Fin n → α, (∫ z, (f_hat x z - f₀ z) ^ 2 ∂P) ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      2 * (⨅ f : ℱ, ∫ z, (f.1 z - f₀ z) ^ 2 ∂P) +
        (10 ^ 20 + 4608) * (B ^ 2 + B) *
          (((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)) + 2 * ε := by
  have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := lt_of_lt_of_le (by norm_num) (half_le_log_add_two n)
  let L2 : ℝ := ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) / (n : ℝ)
  have hB2_le : B ^ 2 * L2 ≤ (B ^ 2 + B) * L2 :=
    mul_le_mul_of_nonneg_right (by linarith [hB.le]) (by dsimp [L2]; positivity)
  have : Nonempty ℱ := hne.to_subtype
  have hle_inf :
      (∫ x : Fin n → α, (∫ z, (f_hat x z - f₀ z) ^ 2 ∂P) ∂Measure.pi (fun _ : Fin n ↦ P) -
        (10 ^ 20 + 4608) * (B ^ 2 + B) * L2 - 2 * ε) / 2 ≤
      ⨅ f : ℱ, ∫ z, (f.1 z - f₀ z) ^ 2 ∂P := le_ciInf fun f ↦ by
    linarith [hpdim.integral_empiricalLeastSquares_oracle_le P hn hmeas hf₀ hB hbdd f.2
      hsep hf_hat_mem hf_hat_meas hε fun x ↦ hf_hat_erm x f.1 f.2]
  linarith

end OracleExpectation

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

/-- `[Nontrivial]` non-vacuity witness on $(\mathbb{R}, \mu_{\mathrm{rad}})$ for the fast-rate
empirical least-squares oracle inequality over constant functions in $[0, 1]$ (`d = 1`, `B = 1`). -/
theorem exists_vcLeastSquares_fastRate_witness :
    ∃ (ℱ : Set (ℝ → ℝ)) (f₀ : ℝ → ℝ) (f_hat : ∀ {n : ℕ}, (Fin n → ℝ) → (ℝ → ℝ)),
      Nontrivial ℝ ∧ IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
        ℱ.Nonempty ∧ HasPseudoDimLe ℱ 1 ∧
        (∀ (n : ℕ) (_hn : 0 < n),
          (∀ x : Fin n → ℝ, f_hat x ∈ ℱ) ∧
          Measurable (Function.uncurry (@f_hat n)) ∧
          ∫ x : Fin n → ℝ, (∫ z, (f_hat x z - f₀ z) ^ 2 ∂TauCeti.Probability.rademacherMeasure)
              ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) ≤
            2 * (⨅ f : ℱ, ∫ z, (f.1 z - f₀ z) ^ 2 ∂TauCeti.Probability.rademacherMeasure) +
              (10 ^ 20 + 4608) * 2 * ((2 : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ))) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ℱ : Set (ℝ → ℝ) := { f : ℝ → ℝ | ∃ c ∈ Icc (0 : ℝ) 1, f = fun _ ↦ c }
  let f₀ : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let f_hat : ∀ {n : ℕ}, (Fin n → ℝ) → (ℝ → ℝ) := fun {_} _ _ ↦ (1 / 2 : ℝ)
  have hp1 : HasPseudoDimLe ℱ 1 :=
    hasPseudoDimLe_constRealClass_one.mono_left <| by rintro _ ⟨c, _, rfl⟩; exact ⟨c, rfl⟩
  have hne : ℱ.Nonempty := ⟨f₀, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨ℱ, f₀, @f_hat, inferInstance, inferInstance, hne, hp1, fun n hn ↦
    ⟨fun _ ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, measurable_const, ?_⟩⟩
  have hor := hp1.integral_empiricalLeastSquares_oracle_le_sInf P hn hne
    (by rintro _ ⟨c, _, rfl⟩; exact measurable_const) measurable_const zero_lt_one
    (by rintro _ ⟨c, hc, rfl⟩ z; change |(c : ℝ) - (1 / 2 : ℝ)| ≤ 1
        exact abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    (fun r _ ↦ by
      rw [show { g : ℝ → ℝ | ∃ f ∈ ℱ, g = (fun z ↦ f z - f₀ z) ∧ ∫ z, (f z - f₀ z) ^ 2 ∂P ≤ r ^ 2 }
          = (fun c : ℝ ↦ fun _ : ℝ ↦ c - 1 / 2) ''
              { c ∈ Icc (0 : ℝ) 1 | (c - 1 / 2) ^ 2 ≤ r ^ 2 } by
        ext g; simp only [ℱ, f₀, mem_image, mem_ofPred_eq]
        exact ⟨by rintro ⟨_, ⟨c, hc, rfl⟩, rfl, hcr⟩; refine ⟨c, ⟨hc, ?_⟩, rfl⟩
                  simpa [integral_const, probReal_univ] using hcr,
          by rintro ⟨c, ⟨hc, hcr⟩, rfl⟩; refine ⟨fun _ ↦ c, ⟨c, hc, rfl⟩, rfl, ?_⟩
             simpa [integral_const, probReal_univ] using hcr⟩]
      exact hasCountablePointwiseDense_image_of_continuous _ _ fun _ ↦
        continuous_id.sub continuous_const)
    (fun _ ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩) measurable_const le_rfl fun x f _ ↦ by
      rw [show empiricalExpectation x (fun z ↦ (f_hat x z - f₀ z) ^ 2) = 0 by
        simp [empiricalExpectation_def, f_hat, f₀], empiricalExpectation_def, add_zero]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg (f (x i) - 1 / 2))
  dsimp only [P, f₀, f_hat] at hor ⊢
  refine hor.trans_eq ?_; rw [mul_zero, add_zero]; congr 1; push_cast; ring
end Witnesses
end ProbabilityTheory
