module

public import PaperLib.Analysis.Coagulation.SpatialMaximal

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Diagonal Subsequence Local Existence for Spatial Coagulation

This module proves `thm:coag-spatial-subseq`
(`Coagulation.spatialCoag_subseq_existence`): for any countable nonempty site space $S$, bounded
nonnegative interaction kernel $0 \le G(x, y) \le B$, and nonnegative initial datum
$\lambda_0$ with $0 < M_2(0) < \infty$, the diagonal subsequence extracted from
`Coagulation.truncSolSeq` produces a classical solution $\lambda$ of the spatial multiplicative
Smoluchowski equations on $[0, (B M_2(0))^{-1})$ (or $[0, \infty)$ when $B = 0$) satisfying:

1. $\lambda_0(i, x)$ initial data preservation and uniform convergence on compact subintervals;
2. local mass non-increase $m_1(x, t) \le m_1(x, 0)$, global Riccati barrier
   $M_2(t) \le m_2\text{-barrier}(t)$, and local second-moment Gr\"onwall bound
   $m_2(x, t) \le m_2(x, 0) \exp\bigl(B \int_0^t M_2(s)\,ds\bigr)$;
3. whenever $M_4(0) < \infty$, global third- and fourth-moment Gr\"onwall bounds together with
   conditions (A1), (A2), and `HasSizeSeriesUniformControl` on every $[0, T)$ with
   $T < (B M_2(0))^{-1}$ (or every $T > 0$ when $B = 0$).

## Main declarations

* `Coagulation.spatialCoag_subseq_existence`: diagonal subsequence local existence on $[0, T_*)$
  (`thm:coag-spatial-subseq`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coagulation

section SpatialSubseq

variable {S : Type*}

private lemma exists_finset_tail_lt_of_summable_nonneg {ι : Type*} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hs : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ι, (∑' i, f i) - ∑ i ∈ F, f i < ε := by
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hs.hasSum ε hε)
  refine ⟨F, ?_⟩
  have h := hF F subset_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hs.sum_le_tsum F fun _ _ ↦ hf _))]
    at h
  exact h

private lemma tendstoUniformlyOn_finset_sum {ι α : Type*} {l : Filter ι}
    {u : Finset α} {f : ι → α → ℝ → ℝ} {g : α → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ a ∈ u, TendstoUniformlyOn (fun n t ↦ f n a t) (g a) l s) :
    TendstoUniformlyOn (fun n t ↦ ∑ a ∈ u, f n a t) (fun t ↦ ∑ a ∈ u, g a t) l s := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun n t _ ↦ by simpa using hε
  | @insert a u ha ih =>
    rw [Metric.tendstoUniformlyOn_iff] at ih ⊢
    intro ε hε
    have ha_u := Metric.tendstoUniformlyOn_iff.1 (hf a (Finset.mem_insert_self a u))
      (ε / 2) (half_pos hε)
    have hu_u := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) (ε / 2) (half_pos hε)
    filter_upwards [ha_u, hu_u] with n h1 h2 t ht
    simp only [Finset.sum_insert ha, Real.dist_eq] at h1 h2 ⊢
    calc |g a t + ∑ x ∈ u, g x t - (f n a t + ∑ x ∈ u, f n x t)|
        = |(g a t - f n a t) + (∑ x ∈ u, g x t - ∑ x ∈ u, f n x t)| := by ring_nf
      _ ≤ |g a t - f n a t| + |∑ x ∈ u, g x t - ∑ x ∈ u, f n x t| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h1 t ht) (h2 t ht)
      _ = ε := add_halves ε

private lemma tendstoUniformlyOn_const_mul {ι : Type*} {l : Filter ι} {c : ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (hf : TendstoUniformlyOn f g l s) :
    TendstoUniformlyOn (fun n t ↦ c * f n t) (fun t ↦ c * g t) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
  intro ε hε
  let M : ℝ := |c| + 1
  have hM : 0 < M := by positivity
  filter_upwards [hf (ε / M) (div_pos hε hM)] with n hn t ht
  simp only [Real.dist_eq, ← mul_sub, abs_mul] at hn ⊢
  calc |c| * |g t - f n t| ≤ M * |g t - f n t| := by
        gcongr; dsimp [M]; linarith [abs_nonneg c]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hn t ht) hM
    _ = ε := mul_div_cancel₀ _ hM.ne'

private lemma tendstoUniformlyOn_mul_bdd {ι : Type*} {l : Filter ι}
    {f₁ f₂ : ι → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {s : Set ℝ}
    (hf₁ : TendstoUniformlyOn f₁ g₁ l s) (hf₂ : TendstoUniformlyOn f₂ g₂ l s)
    (hb₁ : ∃ C₁ : ℝ, ∀ t ∈ s, |g₁ t| ≤ C₁) (hb₂ : ∃ C₂ : ℝ, ∀ t ∈ s, |g₂ t| ≤ C₂) :
    TendstoUniformlyOn (fun n t ↦ f₁ n t * f₂ n t) (fun t ↦ g₁ t * g₂ t) l s := by
  obtain ⟨C₁, hC₁⟩ := hb₁
  obtain ⟨C₂, hC₂⟩ := hb₂
  let M₁ : ℝ := max 0 C₁ + 1
  let M₂ : ℝ := max 0 C₂ + 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hf₁ hf₂ ⊢
  intro ε hε
  have h2M₂ : 0 < 2 * M₂ := by positivity
  have h2M₁ : 0 < 2 * (M₁ + 1) := by positivity
  filter_upwards [hf₁ (min 1 (ε / (2 * M₂))) (lt_min zero_lt_one (div_pos hε h2M₂)),
    hf₂ (ε / (2 * (M₁ + 1))) (div_pos hε h2M₁)] with n h1 h2 t ht
  simp only [Real.dist_eq] at h1 h2 ⊢
  have hd1 := h1 t ht
  have hd2 := h2 t ht
  have hd1_lt1 : |g₁ t - f₁ n t| < 1 := lt_of_lt_of_le hd1 (min_le_left _ _)
  have hd1_eps : |g₁ t - f₁ n t| < ε / (2 * M₂) := lt_of_lt_of_le hd1 (min_le_right _ _)
  have hf1_bd : |f₁ n t| ≤ M₁ + 1 := by
    have htri : |f₁ n t| ≤ |g₁ t| + |g₁ t - f₁ n t| := by
      simpa [sub_sub_cancel] using abs_sub (g₁ t) (g₁ t - f₁ n t)
    have hg1 : |g₁ t| ≤ M₁ :=
      (hC₁ t ht).trans ((le_max_right (0 : ℝ) C₁).trans (by dsimp [M₁]; linarith))
    linarith
  have hg2_bd : |g₂ t| ≤ M₂ :=
    (hC₂ t ht).trans ((le_max_right (0 : ℝ) C₂).trans (by dsimp [M₂]; linarith))
  calc |g₁ t * g₂ t - f₁ n t * f₂ n t|
      = |(g₁ t - f₁ n t) * g₂ t + f₁ n t * (g₂ t - f₂ n t)| := by ring_nf
    _ ≤ |(g₁ t - f₁ n t) * g₂ t| + |f₁ n t * (g₂ t - f₂ n t)| := abs_add_le _ _
    _ = |g₁ t - f₁ n t| * |g₂ t| + |f₁ n t| * |g₂ t - f₂ n t| := by rw [abs_mul, abs_mul]
    _ ≤ |g₁ t - f₁ n t| * M₂ + (M₁ + 1) * |g₂ t - f₂ n t| := by gcongr
    _ < (ε / (2 * M₂)) * M₂ + (M₁ + 1) * (ε / (2 * (M₁ + 1))) := by gcongr
    _ = ε / 2 + ε / 2 := by
        congr 1
        · field_simp
        · field_simp
    _ = ε := add_halves ε

private lemma summable_truncSolSeq_pow (N : ℕ+) {G : S → S → ℝ} {B : ℝ} [Nonempty S]
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤)
    (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (y : S) :
    Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m *
      truncSolSeq N hG h0 hM2_loc hM2_glob t k y :=
  summable_of_ne_finset_zero (s := Finset.Icc (1 : ℕ+) N) fun k hk ↦ by
    rw [Finset.mem_Icc, not_and_or] at hk
    rcases hk with h1 | h2
    · exfalso; exact h1 k.pos
    · rw [((truncSol_props N hG h0 hM2_loc hM2_glob).1.2.2.2.1 t ht0 k y).2
        (lt_of_not_ge h2), mul_zero]

private lemma globalMomentENN_truncSolSeq_lt_top (N : ℕ+) {G : S → S → ℝ} {B : ℝ} [Nonempty S]
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) :
    globalMomentENN (truncSolSeq N hG h0 hM2_loc hM2_glob) m t < ⊤ := by
  have hIC1 : globalMomentENN (fun _ ↦ lam0) 1 0 < ⊤ := truncSol_clamp_radius h0 hM2_glob
  have hIC1_sum : Summable fun y : S ↦ localMoment (fun _ ↦ lam0) 1 y 0 :=
    ((globalMomentENN_lt_top_iff h0).1 hIC1).2
  have hpkg := truncSol_props N hG h0 hM2_loc hM2_glob
  rw [globalMomentENN_lt_top_iff fun k y ↦ (hpkg.1.2.2.2.1 t ht0 k y).1]
  refine ⟨fun y ↦ summable_truncSolSeq_pow N hG h0 hM2_loc hM2_glob m ht0 y, ?_⟩
  refine (hIC1_sum.mul_left (((N : ℕ) : ℝ) ^ (m - 1))).of_nonneg_of_le
    (fun y ↦ localMoment_nonneg fun k ↦ (hpkg.1.2.2.2.1 t ht0 k y).1) fun y ↦ ?_
  have hsm := summable_truncSolSeq_pow N hG h0 hM2_loc hM2_glob m ht0 y
  have hs1 := summable_truncSolSeq_pow N hG h0 hM2_loc hM2_glob 1 ht0 y
  have hcompl_zero :
      (∑' k : (↑(Finset.Icc (1 : ℕ+) N : Set ℕ+)ᶜ : Set ℕ+),
        ((k.1 : ℕ) : ℝ) ^ m * truncSolSeq N hG h0 hM2_loc hM2_glob t k.1 y) = 0 := by
    have h0_term (k : (↑(Finset.Icc (1 : ℕ+) N : Set ℕ+)ᶜ : Set ℕ+)) :
        ((k.1 : ℕ) : ℝ) ^ m * truncSolSeq N hG h0 hM2_loc hM2_glob t k.1 y = 0 := by
      have hk := k.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, not_and_or] at hk
      rcases hk with h1 | h2
      · exfalso; exact h1 k.1.pos
      · rw [(hpkg.1.2.2.2.1 t ht0 k.1 y).2 (lt_of_not_ge h2), mul_zero]
    simp_rw [h0_term]; exact tsum_zero
  rw [localMoment_def, ← hsm.sum_add_tsum_compl (s := Finset.Icc (1 : ℕ+) N), hcompl_zero, add_zero]
  have hm1_r := (hpkg.2.1 t ht0 y).1.trans (hpkg.2.1 t ht0 y).2.1
  calc ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ m *
        truncSolSeq N hG h0 hM2_loc hM2_glob t k y
      ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((N : ℕ) : ℝ) ^ (m - 1) *
          (((k : ℕ) : ℝ) * truncSolSeq N hG h0 hM2_loc hM2_glob t k y) :=
        Finset.sum_le_sum fun k hk ↦ by
          have hkN : ((k : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) :=
            Nat.cast_le.2 (Finset.mem_Icc.1 hk).2
          have hnn := (hpkg.1.2.2.2.1 t ht0 k y).1
          calc ((k : ℕ) : ℝ) ^ m * truncSolSeq N hG h0 hM2_loc hM2_glob t k y
              = ((k : ℕ) : ℝ) ^ (m - 1) * (((k : ℕ) : ℝ) *
                  truncSolSeq N hG h0 hM2_loc hM2_glob t k y) := by
                rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
            _ ≤ ((N : ℕ) : ℝ) ^ (m - 1) * (((k : ℕ) : ℝ) *
                  truncSolSeq N hG h0 hM2_loc hM2_glob t k y) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkN _)
                  (mul_nonneg (by positivity) hnn)
    _ = ((N : ℕ) : ℝ) ^ (m - 1) * ∑ k ∈ Finset.Icc (1 : ℕ+) N,
          ((k : ℕ) : ℝ) * truncSolSeq N hG h0 hM2_loc hM2_glob t k y :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((N : ℕ) : ℝ) ^ (m - 1) * localMoment (fun _ ↦ lam0) 1 y 0 := by
        gcongr
        have h1 : (∑ k ∈ Finset.Icc (1 : ℕ+) N,
            ((k : ℕ) : ℝ) * truncSolSeq N hG h0 hM2_loc hM2_glob t k y) ≤
            localMoment (truncSolSeq N hG h0 hM2_loc hM2_glob) 1 y t := by
          rw [localMoment_def]
          simpa only [pow_one] using hs1.sum_le_tsum (Finset.Icc (1 : ℕ+) N)
            fun k _ ↦ mul_nonneg (by positivity) (hpkg.1.2.2.2.1 t ht0 k y).1
        exact h1.trans hm1_r

private lemma preGelThreshold_imp_cond {B M20 s : ℝ} (hB0 : 0 ≤ B) (hM20 : 0 < M20)
    (hs : ENNReal.ofReal s < preGelThreshold B M20) : B = 0 ∨ B * M20 * s < 1 := by
  by_cases hB : B = 0
  · exact Or.inl hB
  · right
    have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
    have hs_lt : s < (B * M20)⁻¹ :=
      (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 (mul_pos hBpos hM20))).1
        (by simpa [preGelThreshold_def, hB] using hs)
    calc B * M20 * s < (B * M20) * (B * M20)⁻¹ :=
          mul_lt_mul_of_pos_left hs_lt (mul_pos hBpos hM20)
      _ = 1 := mul_inv_cancel₀ (mul_pos hBpos hM20).ne'

private lemma div_sub_le_m2Barrier {B M20 s : ℝ} :
    M20 / (1 - B * M20 * s) ≤ m2Barrier B M20 s := by
  rw [m2Barrier_def]
  split_ifs with hB
  · simp [hB]
  · exact le_rfl

private lemma fatou_trunc_m1 [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤)
    {N : ℕ → ℕ+} {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (hlim : ∀ k x, Tendsto (fun r ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob t k x)
      atTop (𝓝 (lam t k x))) (x : S) :
    localMomentENN lam 1 x t < ⊤ ∧
      localMoment lam 1 x t ≤ localMoment (fun _ ↦ lam0) 1 x 0 :=
  fatou_localMoment_le (lam_seq := fun r ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob)
    (fun r k ↦ ((truncSol_props (N r) hG h0 hM2_loc hM2_glob).1.2.2.2.1 t ht0 k x).1)
    (fun k ↦ hlim k x)
    (fun r ↦ (localMomentENN_lt_top_iff fun k ↦
      ((truncSol_props (N r) hG h0 hM2_loc hM2_glob).1.2.2.2.1 t ht0 k x).1).2
      (summable_truncSolSeq_pow (N r) hG h0 hM2_loc hM2_glob 1 ht0 x))
    (fun r ↦ ((truncSol_props (N r) hG h0 hM2_loc hM2_glob).2.1 t ht0 x).1.trans
      ((truncSol_props (N r) hG h0 hM2_loc hM2_glob).2.1 t ht0 x).2.1)

private lemma fatou_trunc_m2 [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤)
    {N : ℕ → ℕ+} {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (hM2_pos : 0 < globalMoment (fun _ ↦ lam0) 2 0)
    (ht_bar : ENNReal.ofReal t < preGelThreshold B (globalMoment (fun _ ↦ lam0) 2 0))
    (hlim : ∀ k x, Tendsto (fun r ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob t k x)
      atTop (𝓝 (lam t k x))) :
    globalMomentENN lam 2 t < ⊤ ∧
      globalMoment lam 2 t ≤ m2Barrier B (globalMoment (fun _ ↦ lam0) 2 0) t :=
  fatou_globalMoment_le (lam_seq := fun r ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob)
    (fun r k y ↦ ((truncSol_props (N r) hG h0 hM2_loc hM2_glob).1.2.2.2.1 t ht0 k y).1)
    hlim
    (fun r ↦ globalMomentENN_truncSolSeq_lt_top (N r) hG h0 hM2_loc hM2_glob (by omega) ht0)
    (fun r ↦ ((truncSol_props (N r) hG h0 hM2_loc hM2_glob).2.2.1 t ht0
      (preGelThreshold_imp_cond hG.nonneg_bound hM2_pos ht_bar)).trans div_sub_le_m2Barrier)

private lemma integral_globalMoment_two_le [Nonempty S] {G : S → S → ℝ} {B C₀ : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam : ℝ → ℕ+ → S → ℝ} {T₁ t : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (ht0 : 0 ≤ t) (htT : t < T₁)
    (hM2_fin : ∀ s ∈ Icc 0 t, globalMomentENN lam 2 s < ⊤)
    (hM2_bdd : ∀ s ∈ Icc 0 t, globalMoment lam 2 s ≤ C₀) :
    (∫ s in (0 : ℝ)..t, globalMoment lam 2 s) ≤ t * C₀ := by
  have hT₁ : 0 < T₁ := ht0.trans_lt htT
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hIC1_loc : ∀ x, localMomentENN lam 1 x 0 < ⊤ :=
    fun x ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne x
  have hIC1_sum : Summable fun x : S ↦ localMoment lam 1 x 0 :=
    ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 hIC1).2
  let g : ℕ+ → ℝ → ℝ := fun K s ↦ ∑' x : S, ∑ k ∈ Finset.Icc (1 : ℕ+) K,
    ((k : ℕ) : ℝ) ^ 2 * lam s k x
  have hg_cont (K : ℕ+) : ContinuousOn (g K) (Icc 0 t) := by
    refine continuousOn_tsum (fun x ↦ continuousOn_finsetSum _ fun k _ ↦
      continuousOn_const.mul (fun s hs ↦
        (hsol.2.2.2.2 s ⟨hs.1, hs.2.trans_lt htT⟩ k x).continuousWithinAt.mono
          (Icc_subset_Ico_right htT))) (hIC1_sum.mul_left ((K : ℕ) : ℝ)) fun x s hs ↦ ?_
    have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt htT⟩
    have hm1 := localMoment_one_le_init hsol hG.1 hIC1_loc hs' x
    have hsum1 : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) * lam s k x := by
      simpa only [pow_one] using (localMomentENN_lt_top_iff (fun k ↦ hsol.1 s hs' k x)).1 hm1.1
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (by positivity) (hsol.1 s hs' k x))]
    calc ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) ^ 2 * lam s k x
        ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((K : ℕ) : ℝ) * (((k : ℕ) : ℝ) * lam s k x) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hkK : ((k : ℕ) : ℝ) ≤ ((K : ℕ) : ℝ) :=
              Nat.cast_le.2 (Finset.mem_Icc.1 hk).2
            calc ((k : ℕ) : ℝ) ^ 2 * lam s k x
                = ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) * lam s k x) := by ring
              _ ≤ ((K : ℕ) : ℝ) * (((k : ℕ) : ℝ) * lam s k x) := by
                  gcongr; exact mul_nonneg (by positivity) (hsol.1 s hs' k x)
      _ = ((K : ℕ) : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) * lam s k x :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((K : ℕ) : ℝ) * localMoment lam 1 x 0 := by
          gcongr
          have h1 : ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) * lam s k x ≤
              localMoment lam 1 x s := by
            rw [localMoment_def]
            simpa only [pow_one] using hsum1.sum_le_tsum (Finset.Icc (1 : ℕ+) K)
              fun k _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' k x)
          exact h1.trans hm1.2
  have hg_lim : ∀ᵐ s ∂(volume.restrict (Icc 0 t)),
      Tendsto (fun K : ℕ+ ↦ g K s) atTop (𝓝 (globalMoment lam 2 s)) := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_
    have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt htT⟩
    have hglob := (globalMomentENN_lt_top_iff (fun k x ↦ hsol.1 s hs' k x)).1 (hM2_fin s hs)
    rw [globalMoment_def]
    refine tendsto_tsum_of_dominated_convergence hglob.2 (fun x ↦ ?_) ?_
    · rw [localMoment_def]
      exact tendsto_sum_Icc_pnat_tsum (hglob.1 x)
    · filter_upwards with K x
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (by positivity) (hsol.1 s hs' k x)), localMoment_def]
      exact (hglob.1 x).sum_le_tsum (Finset.Icc (1 : ℕ+) K)
        fun k _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' k x)
  have hM2_aesm : AEStronglyMeasurable (globalMoment lam 2) (volume.restrict (Icc 0 t)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun K ↦ (hg_cont K).aestronglyMeasurable measurableSet_Icc) hg_lim
  have hM2_int : IntervalIntegrable (globalMoment lam 2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    refine Integrable.mono'
      (integrableOn_const (C := C₀) (hs := isCompact_Icc.measure_lt_top.ne))
      hM2_aesm ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt htT⟩
    rw [Real.norm_of_nonneg (globalMoment_nonneg fun k x ↦ hsol.1 s hs' k x)]
    exact hM2_bdd s hs
  have hi := intervalIntegral.integral_mono_on ht0 hM2_int intervalIntegrable_const hM2_bdd
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hi

private lemma isSpatialCoagSol_of_truncSubseq [Nonempty S]
    {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_pos : 0 < globalMoment (fun _ ↦ lam0) 2 0)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤)
    {N : ℕ → ℕ+} {lam : ℝ → ℕ+ → S → ℝ} (hN_mono : StrictMono N)
    (hlam_nn : ∀ t ≥ 0, ENNReal.ofReal t < preGelThreshold B (globalMoment (fun _ ↦ lam0) 2 0) →
      ∀ i x, 0 ≤ lam t i x)
    (hlam_unif : ∀ i x, ∀ T₀ ≥ 0,
      ENNReal.ofReal T₀ < preGelThreshold B (globalMoment (fun _ ↦ lam0) 2 0) →
      let hM2_loc : ∀ y, localMomentENN (fun _ ↦ lam0) 2 y 0 < ⊤ :=
        fun y ↦ ENNReal.lt_top_of_tsum_ne_top hM2_glob.ne y
      TendstoUniformlyOn (fun r t ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob t i x)
        (fun t ↦ lam t i x) atTop (Icc 0 T₀))
    {T : ℝ} (hT_pos : 0 < T)
    (hT_le : ENNReal.ofReal T ≤ preGelThreshold B (globalMoment (fun _ ↦ lam0) 2 0)) :
    IsSpatialCoagSol G lam T := by
  let M20 : ℝ := globalMoment (fun _ ↦ lam0) 2 0
  let hM2_loc : ∀ y, localMomentENN (fun _ ↦ lam0) 2 y 0 < ⊤ :=
    fun y ↦ ENNReal.lt_top_of_tsum_ne_top hM2_glob.ne y
  have hIC1 : globalMomentENN (fun _ ↦ lam0) 1 0 < ⊤ := truncSol_clamp_radius h0 hM2_glob
  have hIC1_sum : Summable fun y : S ↦ localMoment (fun _ ↦ lam0) 1 y 0 :=
    ((globalMomentENN_lt_top_iff h0).1 hIC1).2
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have ht_lt_bar {t : ℝ} (ht : t ∈ Ico 0 T) : ENNReal.ofReal t < preGelThreshold B M20 :=
    ((ENNReal.ofReal_lt_ofReal_iff hT_pos).2 ht.2).trans_le hT_le
  have hm1_t {t : ℝ} (ht : t ∈ Ico 0 T) (y : S) :
      localMomentENN lam 1 y t < ⊤ ∧
        localMoment lam 1 y t ≤ localMoment (fun _ ↦ lam0) 1 y 0 :=
    fatou_trunc_m1 hG h0 hM2_loc hM2_glob ht.1
      (fun k z ↦ (hlam_unif k z t ht.1 (ht_lt_bar ht)).tendsto_at (right_mem_Icc.2 ht.1)) y
  have hM2_t {t : ℝ} (ht : t ∈ Ico 0 T) :
      globalMomentENN lam 2 t < ⊤ ∧ globalMoment lam 2 t ≤ m2Barrier B M20 t :=
    fatou_trunc_m2 hG h0 hM2_loc hM2_glob ht.1 hM2_pos (ht_lt_bar ht)
      (fun k z ↦ (hlam_unif k z t ht.1 (ht_lt_bar ht)).tendsto_at (right_mem_Icc.2 ht.1))
  refine ⟨fun t ht i x ↦ hlam_nn t ht.1 (ht_lt_bar ht) i x,
    fun t ht i x ↦ ?_, fun t ht x y ↦ ?_, fun t ht x ↦ ?_, fun t₀ ht₀ i x ↦ ?_⟩
  · have hnn : ∀ k y, 0 ≤ lam t k y := fun k y ↦ hlam_nn t ht.1 (ht_lt_bar ht) k y
    have hm1_sum (y : S) : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) * lam t k y := by
      simpa only [pow_one] using (localMomentENN_lt_top_iff (fun k ↦ hnn k y)).1 (hm1_t ht y).1
    refine (hIC1_sum.mul_left (B * localMoment (fun _ ↦ lam0) 1 x 0)).of_nonneg_of_le
      (fun y ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
          (hnn j x)) (hnn (i - j) y)) fun y ↦ ?_
    calc ∑ j ∈ Finset.Ico (1 : ℕ+) i,
          (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
            G x y * lam t j x * lam t (i - j) y
        ≤ ∑ j ∈ Finset.Ico (1 : ℕ+) i,
            B * (((j : ℕ) : ℝ) * lam t j x) * localMoment (fun _ ↦ lam0) 1 y 0 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hdiv : ((j : ℕ) : ℝ) / ((i : ℕ) : ℝ) ≤ 1 :=
            (div_le_one (by positivity)).2 (Nat.cast_le.2 hj.2.le)
          have hsub_le : (((i - j : ℕ+) : ℕ) : ℝ) * lam t (i - j) y ≤
              localMoment (fun _ ↦ lam0) 1 y 0 := by
            have h1 : (((i - j : ℕ+) : ℕ) : ℝ) * lam t (i - j) y ≤ localMoment lam 1 y t := by
              rw [localMoment_def]
              simpa only [pow_one] using (hm1_sum y).le_tsum (i - j) fun k _ ↦
                mul_nonneg (by positivity) (hnn k y)
            exact h1.trans (hm1_t ht y).2
          have := hG.le x y; have := hG.nonneg x y; have := hnn j x; have := hnn (i - j) y
          calc (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) *
                (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                G x y * lam t j x * lam t (i - j) y
              ≤ 1 * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                  B * lam t j x * lam t (i - j) y := by gcongr
            _ = B * (((j : ℕ) : ℝ) * lam t j x) *
                  ((((i - j : ℕ+) : ℕ) : ℝ) * lam t (i - j) y) := by ring
            _ ≤ B * (((j : ℕ) : ℝ) * lam t j x) * localMoment (fun _ ↦ lam0) 1 y 0 := by
                gcongr
      _ = B * (∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam t j x) *
            localMoment (fun _ ↦ lam0) 1 y 0 := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ B * localMoment (fun _ ↦ lam0) 1 x 0 * localMoment (fun _ ↦ lam0) 1 y 0 := by
          have hsub : ∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam t j x ≤
              localMoment (fun _ ↦ lam0) 1 x 0 := by
            have h1 : ∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam t j x ≤
                localMoment lam 1 x t := by
              rw [localMoment_def]
              simpa only [pow_one] using (hm1_sum x).sum_le_tsum (Finset.Ico (1 : ℕ+) i)
                fun j _ ↦ mul_nonneg (by positivity) (hnn j x)
            exact h1.trans (hm1_t ht x).2
          have hmy0 : 0 ≤ localMoment (fun _ ↦ lam0) 1 y 0 :=
            localMoment_nonneg fun k ↦ h0 k y
          gcongr
  · have hnn : ∀ k, 0 ≤ lam t k y := fun k ↦ hlam_nn t ht.1 (ht_lt_bar ht) k y
    have hm1_sum : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * lam t j y := by
      simpa only [pow_one] using (localMomentENN_lt_top_iff hnn).1 (hm1_t ht y).1
    refine (hm1_sum.mul_left B).of_nonneg_of_le
      (fun j ↦ mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn j)) fun j ↦ ?_
    have := hG.le x y; have := hnn j
    calc ((j : ℕ) : ℝ) * G x y * lam t j y
        ≤ ((j : ℕ) : ℝ) * B * lam t j y := by gcongr
      _ = B * (((j : ℕ) : ℝ) * lam t j y) := by ring
  · have hnn : ∀ k y, 0 ≤ lam t k y := fun k y ↦ hlam_nn t ht.1 (ht_lt_bar ht) k y
    refine (hIC1_sum.mul_left B).of_nonneg_of_le
      (fun y ↦ tsum_nonneg fun j ↦ mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
        (hnn j y)) fun y ↦ ?_
    have hm1_sum : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * lam t j y := by
      simpa only [pow_one] using (localMomentENN_lt_top_iff fun j ↦ hnn j y).1 (hm1_t ht y).1
    have hrew : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y) =
        G x y * localMoment lam 1 y t := by
      rw [localMoment_def]; simp_rw [pow_one, ← hm1_sum.tsum_mul_left (G x y)]
      exact tsum_congr fun j ↦ by ring
    rw [hrew]
    exact mul_le_mul (hG.le x y) (hm1_t ht y).2 (localMoment_nonneg fun j ↦ hnn j y) hB0
  · let T₀ : ℝ := (t₀ + T) / 2
    have ht₀_lt_T₀ : t₀ < T₀ := by dsimp [T₀]; linarith [ht₀.2]
    have hT₀_lt_T : T₀ < T := by dsimp [T₀]; linarith [ht₀.2]
    have hT₀_nn : 0 ≤ T₀ := ht₀.1.trans ht₀_lt_T₀.le
    have hT₀_bar : ENNReal.ofReal T₀ < preGelThreshold B M20 :=
      ((ENNReal.ofReal_lt_ofReal_iff hT_pos).2 hT₀_lt_T).trans_le hT_le
    have ht₀_icc : t₀ ∈ Icc 0 T₀ := ⟨ht₀.1, ht₀_lt_T₀.le⟩
    let f : ℕ → ℝ → ℝ := fun r s ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob s i x
    let f' : ℕ → ℝ → ℝ := fun r s ↦
      if (i : ℕ) ≤ (N r : ℕ) then
        (∑' y : S, ∑ j ∈ Finset.Ico (1 : ℕ+) i,
          (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
            G x y * truncSolSeq (N r) hG h0 hM2_loc hM2_glob s j x *
            truncSolSeq (N r) hG h0 hM2_loc hM2_glob s (i - j) y) -
        ((i : ℕ) : ℝ) * truncSolSeq (N r) hG h0 hM2_loc hM2_glob s i x *
          ∑' y : S, ∑ k ∈ Finset.Icc (1 : ℕ+) (N r),
            ((k : ℕ) : ℝ) * G x y * truncSolSeq (N r) hG h0 hM2_loc hM2_glob s k y
      else 0
    have hf_der : ∀ᶠ r in atTop, ∀ s ∈ Icc 0 T₀,
        HasDerivWithinAt (f r) (f' r s) (Icc 0 T₀) s := by
      rw [Filter.eventually_atTop]
      refine ⟨(i : ℕ), fun r hr s hs ↦ ?_⟩
      have hiN : (i : ℕ) ≤ (N r : ℕ) := hr.trans (hN_mono.id_le r)
      let j₀ : Fin (N r) := ⟨(i : ℕ) - 1, by have := i.pos; omega⟩
      have hj₀ : truncSize j₀ = i := Subtype.ext (by
        change (i : ℕ) - 1 + 1 = (i : ℕ); have := i.pos; omega)
      have hd := (truncSol_props (N r) hG h0 hM2_loc hM2_glob).1.2.2.2.2.2.1 s hs.1 j₀ x
      rw [hj₀] at hd
      refine hd.hasDerivWithinAt.congr_deriv ?_
      dsimp [f']
      split_ifs
      rfl
    have hf_lim : ∀ s ∈ Icc 0 T₀, Tendsto (fun r ↦ f r s) atTop (𝓝 (lam s i x)) :=
      fun s hs ↦ (hlam_unif i x T₀ hT₀_nn hT₀_bar).tendsto_at hs
    have hf'_unif : TendstoUniformlyOn f' (fun s ↦ spatialCoagRHS G lam s i x)
        atTop (Icc 0 T₀) := by
      by_cases hB_eq : B = 0
      · have hG0 : ∀ y z, G y z = 0 := fun y z ↦
          le_antisymm (by simpa [hB_eq] using hG.le y z) (hG.nonneg y z)
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        refine Eventually.of_forall fun r s _ ↦ ?_
        have hfr : f' r s = 0 := by dsimp [f']; split_ifs <;> simp [hG0]
        have hrhs : spatialCoagRHS G lam s i x = 0 := by
          simp [spatialCoagRHS_def, spatialCoagGain_def, spatialCoagLoss_def, hG0]
        simpa [Real.dist_eq, hfr, hrhs] using hε
      · have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB_eq)
        let C₀ : ℝ := m2Barrier B M20 T₀
        have hC₀_nn : 0 ≤ C₀ := m2Barrier_nonneg hB0 hM2_pos hT₀_bar
        let m1x : ℝ := localMoment (fun _ ↦ lam0) 1 x 0
        have hm1x_nn : 0 ≤ m1x := localMoment_nonneg fun k ↦ h0 k x
        let W : ℝ := B * m1x + B * ((i : ℕ) : ℝ) * m1x + 1
        have hW_pos : 0 < W := by positivity
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨F, hF⟩ := exists_finset_tail_lt_of_summable_nonneg
          (fun y ↦ localMoment_nonneg fun k ↦ h0 k y) hIC1_sum
          (div_pos (by linarith : 0 < ε / 8) hW_pos)
        let C_K : ℝ := max 1 (B * ((i : ℕ) : ℝ) * m1x * C₀)
        have hCK_pos : 0 < C_K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
        obtain ⟨nK, hnK⟩ := exists_nat_one_div_lt (div_pos (by linarith : 0 < ε / 8) hCK_pos)
        let K : ℕ+ := ⟨max (i : ℕ) (nK + 1), by omega⟩
        have hi_le_K : (i : ℕ) ≤ (K : ℕ) := le_max_left _ _
        have hK_tail : (B * ((i : ℕ) : ℝ) * m1x * C₀) / ((K : ℕ) : ℝ) < ε / 8 := by
          have hn1_le_K : ((nK : ℝ) + 1) ≤ ((K : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
          have h1K : 1 / ((K : ℕ) : ℝ) < (ε / 8) / C_K := by
            refine (one_div_le_one_div_of_le (by positivity) hn1_le_K).trans_lt ?_
            simpa using hnK
          calc (B * ((i : ℕ) : ℝ) * m1x * C₀) / ((K : ℕ) : ℝ)
              = (1 / ((K : ℕ) : ℝ)) * (B * ((i : ℕ) : ℝ) * m1x * C₀) := by ring
            _ ≤ (1 / ((K : ℕ) : ℝ)) * C_K := by gcongr; exact le_max_right 1 _
            _ < ((ε / 8) / C_K) * C_K := mul_lt_mul_of_pos_right h1K hCK_pos
            _ = ε / 8 := div_mul_cancel₀ _ hCK_pos.ne'
        let G_fin : (ℝ → ℕ+ → S → ℝ) → ℝ → ℝ := fun μ s ↦
          ∑ y ∈ F, ∑ j ∈ Finset.Ico (1 : ℕ+) i,
            (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
              G x y * μ s j x * μ s (i - j) y
        let L_fin : (ℝ → ℕ+ → S → ℝ) → ℝ → ℝ := fun μ s ↦
          ((i : ℕ) : ℝ) * μ s i x * ∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) K,
            ((k : ℕ) : ℝ) * G x y * μ s k y
        have hlam_bd (k : ℕ+) (y : S) : ∃ C : ℝ, ∀ s ∈ Icc 0 T₀, |lam s k y| ≤ C := by
          refine ⟨localMoment (fun _ ↦ lam0) 1 y 0, fun s hs ↦ ?_⟩
          have hs' : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt hT₀_lt_T⟩
          have hnn_s := fun j z ↦ hlam_nn s hs'.1 (ht_lt_bar hs') j z
          rw [abs_of_nonneg (hnn_s k y)]
          have hm1s := (localMomentENN_lt_top_iff fun j ↦ hnn_s j y).1 (hm1_t hs' y).1
          have h1 : lam s k y ≤ localMoment lam 1 y s := by
            rw [localMoment_def]
            have hk1 : lam s k y ≤ ((k : ℕ) : ℝ) ^ 1 * lam s k y := by
              have : (1 : ℝ) ≤ ((k : ℕ) : ℝ) ^ 1 := by
                have : (1 : ℕ) ≤ (k : ℕ) := k.pos; simpa using (Nat.cast_le (α := ℝ)).2 this
              exact le_mul_of_one_le_left (hnn_s k y) this
            exact hk1.trans (hm1s.le_tsum k fun j _ ↦ mul_nonneg (by positivity) (hnn_s j y))
          exact h1.trans (hm1_t hs' y).2
        have hG_fin_unif : TendstoUniformlyOn
            (fun r s ↦ G_fin (truncSolSeq (N r) hG h0 hM2_loc hM2_glob) s)
            (G_fin lam) atTop (Icc 0 T₀) := by
          refine tendstoUniformlyOn_finset_sum fun y _ ↦ tendstoUniformlyOn_finset_sum fun j _ ↦ ?_
          have hpair := tendstoUniformlyOn_mul_bdd
            (hlam_unif j x T₀ hT₀_nn hT₀_bar) (hlam_unif (i - j) y T₀ hT₀_nn hT₀_bar)
            (hlam_bd j x) (hlam_bd (i - j) y)
          let c : ℝ := (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) *
            (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) * G x y
          simpa only [c, mul_assoc] using tendstoUniformlyOn_const_mul (c := c) hpair
        have hL_fin_unif : TendstoUniformlyOn
            (fun r s ↦ L_fin (truncSolSeq (N r) hG h0 hM2_loc hM2_glob) s)
            (L_fin lam) atTop (Icc 0 T₀) := by
          have hsum_unif : TendstoUniformlyOn
              (fun r s ↦ ∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) K,
                ((k : ℕ) : ℝ) * G x y * truncSolSeq (N r) hG h0 hM2_loc hM2_glob s k y)
              (fun s ↦ ∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) K,
                ((k : ℕ) : ℝ) * G x y * lam s k y) atTop (Icc 0 T₀) := by
            refine tendstoUniformlyOn_finset_sum fun y _ ↦
              tendstoUniformlyOn_finset_sum fun k _ ↦ ?_
            let c : ℝ := ((k : ℕ) : ℝ) * G x y
            simpa only [c, mul_assoc] using
              tendstoUniformlyOn_const_mul (c := c) (hlam_unif k y T₀ hT₀_nn hT₀_bar)
          have hleft_unif := tendstoUniformlyOn_const_mul (c := ((i : ℕ) : ℝ))
            (hlam_unif i x T₀ hT₀_nn hT₀_bar)
          obtain ⟨Ci, hCi⟩ := hlam_bd i x
          have hL_bd1 : ∃ C : ℝ, ∀ s ∈ Icc 0 T₀, |((i : ℕ) : ℝ) * lam s i x| ≤ C :=
            ⟨((i : ℕ) : ℝ) * Ci, fun s hs ↦ by
              rw [abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hCi s hs) (by positivity)⟩
          have hL_bd2 : ∃ C : ℝ, ∀ s ∈ Icc 0 T₀,
              |∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) K,
                ((k : ℕ) : ℝ) * G x y * lam s k y| ≤ C := by
            refine ⟨B * globalMoment (fun _ ↦ lam0) 1 0, fun s hs ↦ ?_⟩
            have hs' : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt hT₀_lt_T⟩
            have hnn_s := fun j z ↦ hlam_nn s hs'.1 (ht_lt_bar hs') j z
            rw [abs_of_nonneg (Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun k _ ↦
              mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn_s k y))]
            calc ∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) * G x y * lam s k y
                ≤ ∑ y ∈ F, B * localMoment (fun _ ↦ lam0) 1 y 0 := by
                  refine Finset.sum_le_sum fun y _ ↦ ?_
                  have hm1s := (localMomentENN_lt_top_iff fun j ↦ hnn_s j y).1 (hm1_t hs' y).1
                  calc ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) * G x y * lam s k y
                      ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) K, B * (((k : ℕ) : ℝ) * lam s k y) :=
                        Finset.sum_le_sum fun k _ ↦ by
                          have := hG.le x y; have := hnn_s k y
                          calc ((k : ℕ) : ℝ) * G x y * lam s k y
                              ≤ ((k : ℕ) : ℝ) * B * lam s k y := by gcongr
                            _ = B * (((k : ℕ) : ℝ) * lam s k y) := by ring
                    _ = B * ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) * lam s k y :=
                        (Finset.mul_sum _ _ _).symm
                    _ ≤ B * localMoment (fun _ ↦ lam0) 1 y 0 := by
                        gcongr
                        have h1 : ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) * lam s k y ≤
                            localMoment lam 1 y s := by
                          rw [localMoment_def]
                          simpa only [pow_one] using hm1s.sum_le_tsum (Finset.Icc (1 : ℕ+) K)
                            fun k _ ↦ mul_nonneg (by positivity) (hnn_s k y)
                        exact h1.trans (hm1_t hs' y).2
              _ = B * ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0 := (Finset.mul_sum _ _ _).symm
              _ ≤ B * globalMoment (fun _ ↦ lam0) 1 0 := by
                  gcongr; rw [globalMoment_def]
                  exact hIC1_sum.sum_le_tsum F fun y _ ↦ localMoment_nonneg fun k ↦ h0 k y
          exact tendstoUniformlyOn_mul_bdd hleft_unif hsum_unif hL_bd1 hL_bd2
        have hG_unif := (Metric.tendstoUniformlyOn_iff.1 hG_fin_unif) (ε / 8) (by positivity)
        have hL_unif := (Metric.tendstoUniformlyOn_iff.1 hL_fin_unif) (ε / 8) (by positivity)
        filter_upwards [hG_unif, hL_unif, Filter.eventually_ge_atTop (K : ℕ)] with
          r hrG hrL hrK s hs
        have hKN : (K : ℕ) ≤ (N r : ℕ) := hrK.trans (hN_mono.id_le r)
        have hiN : (i : ℕ) ≤ (N r : ℕ) := hi_le_K.trans hKN
        have hs' : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt hT₀_lt_T⟩
        have hs_bar : ENNReal.ofReal s < preGelThreshold B M20 :=
          ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hT₀_bar)
        let lamN := truncSolSeq (N r) hG h0 hM2_loc hM2_glob
        have hpkg := truncSol_props (N r) hG h0 hM2_loc hM2_glob
        have hG_tail_N :
            |(∑' y : S, ∑ j ∈ Finset.Ico (1 : ℕ+) i,
              (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                G x y * lamN s j x * lamN s (i - j) y) - G_fin lamN s| < ε / 8 := by
          have hs_loc := summable_truncSolSeq_pow (N r) hG h0 hM2_loc hM2_glob 1 hs.1
          have hpt_y (y : S) :
              (∑ j ∈ Finset.Ico (1 : ℕ+) i,
                (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                  G x y * lamN s j x * lamN s (i - j) y) ≤
              B * m1x * localMoment (fun _ ↦ lam0) 1 y 0 := by
            have hm1_y := (hpkg.2.1 s hs.1 y).1.trans (hpkg.2.1 s hs.1 y).2.1
            have hm1_x := (hpkg.2.1 s hs.1 x).1.trans (hpkg.2.1 s hs.1 x).2.1
            calc _ ≤ ∑ j ∈ Finset.Ico (1 : ℕ+) i,
                    B * (((j : ℕ) : ℝ) * lamN s j x) * localMoment (fun _ ↦ lam0) 1 y 0 := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  rw [Finset.mem_Ico] at hj
                  have hdiv : ((j : ℕ) : ℝ) / ((i : ℕ) : ℝ) ≤ 1 :=
                    (div_le_one (by positivity)).2 (Nat.cast_le.2 hj.2.le)
                  have hsub_le : (((i - j : ℕ+) : ℕ) : ℝ) * lamN s (i - j) y ≤
                      localMoment (fun _ ↦ lam0) 1 y 0 := by
                    have h1 : (((i - j : ℕ+) : ℕ) : ℝ) * lamN s (i - j) y ≤
                        localMoment lamN 1 y s := by
                      rw [localMoment_def]
                      simpa only [pow_one] using (hs_loc y).le_tsum (i - j) fun k _ ↦
                        mul_nonneg (by positivity) (hpkg.1.2.2.2.1 s hs.1 k y).1
                    exact h1.trans hm1_y
                  have := hG.le x y; have := hG.nonneg x y
                  have := (hpkg.1.2.2.2.1 s hs.1 j x).1
                  have := (hpkg.1.2.2.2.1 s hs.1 (i - j) y).1
                  calc (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) *
                        (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                        G x y * lamN s j x * lamN s (i - j) y
                      ≤ 1 * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                          B * lamN s j x * lamN s (i - j) y := by gcongr
                    _ = B * (((j : ℕ) : ℝ) * lamN s j x) *
                          ((((i - j : ℕ+) : ℕ) : ℝ) * lamN s (i - j) y) := by ring
                    _ ≤ B * (((j : ℕ) : ℝ) * lamN s j x) *
                          localMoment (fun _ ↦ lam0) 1 y 0 := by
                        gcongr
              _ = B * (∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lamN s j x) *
                    localMoment (fun _ ↦ lam0) 1 y 0 := by rw [← Finset.sum_mul, ← Finset.mul_sum]
              _ ≤ B * m1x * localMoment (fun _ ↦ lam0) 1 y 0 := by
                  have hsub : ∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lamN s j x ≤ m1x := by
                    have h1 : ∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lamN s j x ≤
                        localMoment lamN 1 x s := by
                      rw [localMoment_def]
                      simpa only [pow_one] using (hs_loc x).sum_le_tsum (Finset.Ico (1 : ℕ+) i)
                        fun j _ ↦ mul_nonneg (by positivity) (hpkg.1.2.2.2.1 s hs.1 j x).1
                    exact h1.trans hm1_x
                  have hmy0 : 0 ≤ localMoment (fun _ ↦ lam0) 1 y 0 :=
                    localMoment_nonneg fun k ↦ h0 k y
                  gcongr
          have hsum_y : Summable fun y : S ↦ ∑ j ∈ Finset.Ico (1 : ℕ+) i,
              (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                G x y * lamN s j x * lamN s (i - j) y :=
            (hIC1_sum.mul_left (B * m1x)).of_nonneg_of_le
              (fun y ↦ Finset.sum_nonneg fun j _ ↦
                mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
                  (hpkg.1.2.2.2.1 s hs.1 j x).1) (hpkg.1.2.2.2.1 s hs.1 (i - j) y).1) hpt_y
          have hdiff_nn : 0 ≤ (∑' y : S, ∑ j ∈ Finset.Ico (1 : ℕ+) i,
              (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                G x y * lamN s j x * lamN s (i - j) y) - G_fin lamN s :=
            sub_nonneg.2 (hsum_y.sum_le_tsum F fun y _ ↦ Finset.sum_nonneg fun j _ ↦
              mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
                (hpkg.1.2.2.2.1 s hs.1 j x).1) (hpkg.1.2.2.2.1 s hs.1 (i - j) y).1)
          rw [abs_of_nonneg hdiff_nn, ← hsum_y.sum_add_tsum_compl, add_sub_cancel_left]
          have hsub_compl := hsum_y.subtype (fun y ↦ y ∉ F)
          have hmaj_compl := (hIC1_sum.mul_left (B * m1x)).subtype (fun y ↦ y ∉ F)
          have hB_tsum :
              (∑' y : (↑(F : Set S)ᶜ : Set S), B * m1x * localMoment (fun _ ↦ lam0) 1 y.1 0) =
                B * m1x * ∑' y : (↑(F : Set S)ᶜ : Set S), localMoment (fun _ ↦ lam0) 1 y.1 0 :=
            (hIC1_sum.subtype _).tsum_mul_left (B * m1x)
          have hBW0 : B * m1x ≤ W := by
            have : 0 ≤ B * ((i : ℕ) : ℝ) * m1x := by positivity
            dsimp [W]; linarith
          calc (∑' y : {y : S // y ∉ F}, ∑ j ∈ Finset.Ico (1 : ℕ+) i,
                (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                  G x y * lamN s j x * lamN s (i - j) y)
              ≤ ∑' y : {y : S // y ∉ F}, B * m1x * localMoment (fun _ ↦ lam0) 1 y 0 :=
                hsub_compl.tsum_le_tsum (fun y ↦ hpt_y y.1) hmaj_compl
            _ = ∑' y : (↑(F : Set S)ᶜ : Set S),
                  B * m1x * localMoment (fun _ ↦ lam0) 1 y.1 0 := rfl
            _ = B * m1x * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                  ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) := by
                rw [hB_tsum, ← hIC1_sum.sum_add_tsum_compl, add_sub_cancel_left]
            _ ≤ W * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                  ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) := by
                have htail_nn : 0 ≤ (∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                    ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0 :=
                  sub_nonneg.2 (hIC1_sum.sum_le_tsum F fun y _ ↦ localMoment_nonneg fun k ↦ h0 k y)
                exact mul_le_mul_of_nonneg_right hBW0 htail_nn
            _ < W * (ε / (8 * W)) :=
                mul_lt_mul_of_pos_left (by simpa only [div_div] using hF) hW_pos
            _ = ε / 8 := by field_simp
        have hG_tail_lam : |spatialCoagGain G lam s i x - G_fin lam s| < ε / 8 := by
          have hnn_s := fun k z ↦ hlam_nn s hs'.1 (ht_lt_bar hs') k z
          have hm1_sum (z : S) : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) * lam s k z := by
            simpa only [pow_one] using
              (localMomentENN_lt_top_iff fun k ↦ hnn_s k z).1 (hm1_t hs' z).1
          have hpt_y (y : S) :
              (∑ j ∈ Finset.Ico (1 : ℕ+) i,
                (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                  G x y * lam s j x * lam s (i - j) y) ≤
              B * m1x * localMoment (fun _ ↦ lam0) 1 y 0 := by
            calc _ ≤ ∑ j ∈ Finset.Ico (1 : ℕ+) i,
                    B * (((j : ℕ) : ℝ) * lam s j x) * localMoment (fun _ ↦ lam0) 1 y 0 := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  rw [Finset.mem_Ico] at hj
                  have hdiv : ((j : ℕ) : ℝ) / ((i : ℕ) : ℝ) ≤ 1 :=
                    (div_le_one (by positivity)).2 (Nat.cast_le.2 hj.2.le)
                  have hsub_le : (((i - j : ℕ+) : ℕ) : ℝ) * lam s (i - j) y ≤
                      localMoment (fun _ ↦ lam0) 1 y 0 := by
                    have h1 : (((i - j : ℕ+) : ℕ) : ℝ) * lam s (i - j) y ≤
                        localMoment lam 1 y s := by
                      rw [localMoment_def]
                      simpa only [pow_one] using (hm1_sum y).le_tsum (i - j) fun k _ ↦
                        mul_nonneg (by positivity) (hnn_s k y)
                    exact h1.trans (hm1_t hs' y).2
                  have := hG.le x y; have := hG.nonneg x y
                  have := hnn_s j x; have := hnn_s (i - j) y
                  calc (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) *
                        (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                        G x y * lam s j x * lam s (i - j) y
                      ≤ 1 * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                          B * lam s j x * lam s (i - j) y := by gcongr
                    _ = B * (((j : ℕ) : ℝ) * lam s j x) *
                          ((((i - j : ℕ+) : ℕ) : ℝ) * lam s (i - j) y) := by ring
                    _ ≤ B * (((j : ℕ) : ℝ) * lam s j x) * localMoment (fun _ ↦ lam0) 1 y 0 := by
                        gcongr
              _ = B * (∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam s j x) *
                    localMoment (fun _ ↦ lam0) 1 y 0 := by rw [← Finset.sum_mul, ← Finset.mul_sum]
              _ ≤ B * m1x * localMoment (fun _ ↦ lam0) 1 y 0 := by
                  have hsub : ∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam s j x ≤ m1x := by
                    have h1 : ∑ j ∈ Finset.Ico (1 : ℕ+) i, ((j : ℕ) : ℝ) * lam s j x ≤
                        localMoment lam 1 x s := by
                      rw [localMoment_def]
                      simpa only [pow_one] using (hm1_sum x).sum_le_tsum (Finset.Ico (1 : ℕ+) i)
                        fun j _ ↦ mul_nonneg (by positivity) (hnn_s j x)
                    exact h1.trans (hm1_t hs' x).2
                  have hmy0 : 0 ≤ localMoment (fun _ ↦ lam0) 1 y 0 :=
                    localMoment_nonneg fun k ↦ h0 k y
                  gcongr
          have hsum_y : Summable fun y : S ↦ ∑ j ∈ Finset.Ico (1 : ℕ+) i,
              (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                G x y * lam s j x * lam s (i - j) y :=
            (hIC1_sum.mul_left (B * m1x)).of_nonneg_of_le
              (fun y ↦ Finset.sum_nonneg fun j _ ↦
                mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
                  (hnn_s j x)) (hnn_s (i - j) y)) hpt_y
          rw [spatialCoagGain_def]
          have hdiff_nn : 0 ≤ (∑' y : S, ∑ j ∈ Finset.Ico (1 : ℕ+) i,
              (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                G x y * lam s j x * lam s (i - j) y) - G_fin lam s :=
            sub_nonneg.2 (hsum_y.sum_le_tsum F fun y _ ↦ Finset.sum_nonneg fun j _ ↦
              mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
                (hnn_s j x)) (hnn_s (i - j) y))
          rw [abs_of_nonneg hdiff_nn, ← hsum_y.sum_add_tsum_compl, add_sub_cancel_left]
          have hsub_compl := hsum_y.subtype (fun y ↦ y ∉ F)
          have hmaj_compl := (hIC1_sum.mul_left (B * m1x)).subtype (fun y ↦ y ∉ F)
          have hB_tsum :
              (∑' y : (↑(F : Set S)ᶜ : Set S), B * m1x * localMoment (fun _ ↦ lam0) 1 y.1 0) =
                B * m1x * ∑' y : (↑(F : Set S)ᶜ : Set S), localMoment (fun _ ↦ lam0) 1 y.1 0 :=
            (hIC1_sum.subtype _).tsum_mul_left (B * m1x)
          have hBW0 : B * m1x ≤ W := by
            have : 0 ≤ B * ((i : ℕ) : ℝ) * m1x := by positivity
            dsimp [W]; linarith
          calc (∑' y : {y : S // y ∉ F}, ∑ j ∈ Finset.Ico (1 : ℕ+) i,
                (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
                  G x y * lam s j x * lam s (i - j) y)
              ≤ ∑' y : {y : S // y ∉ F}, B * m1x * localMoment (fun _ ↦ lam0) 1 y 0 :=
                hsub_compl.tsum_le_tsum (fun y ↦ hpt_y y.1) hmaj_compl
            _ = ∑' y : (↑(F : Set S)ᶜ : Set S),
                  B * m1x * localMoment (fun _ ↦ lam0) 1 y.1 0 := rfl
            _ = B * m1x * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                  ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) := by
                rw [hB_tsum, ← hIC1_sum.sum_add_tsum_compl, add_sub_cancel_left]
            _ ≤ W * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                  ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) := by
                have htail_nn : 0 ≤ (∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                    ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0 :=
                  sub_nonneg.2 (hIC1_sum.sum_le_tsum F fun y _ ↦ localMoment_nonneg fun k ↦ h0 k y)
                exact mul_le_mul_of_nonneg_right hBW0 htail_nn
            _ < W * (ε / (8 * W)) :=
                mul_lt_mul_of_pos_left (by simpa only [div_div] using hF) hW_pos
            _ = ε / 8 := by field_simp
        have hL_tail_N :
            |(((i : ℕ) : ℝ) * lamN s i x * ∑' y : S, ∑ k ∈ Finset.Icc (1 : ℕ+) (N r),
              ((k : ℕ) : ℝ) * G x y * lamN s k y) - L_fin lamN s| < ε / 4 := by
          have hs_loc := summable_truncSolSeq_pow (N r) hG h0 hM2_loc hM2_glob 1 hs.1
          have hpt_y (y : S) :
              (∑ k ∈ Finset.Icc (1 : ℕ+) (N r), ((k : ℕ) : ℝ) * G x y * lamN s k y) ≤
              B * localMoment (fun _ ↦ lam0) 1 y 0 := by
            calc _ ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) (N r), B * (((k : ℕ) : ℝ) * lamN s k y) :=
                  Finset.sum_le_sum fun k _ ↦ by
                    have := hG.le x y; have := (hpkg.1.2.2.2.1 s hs.1 k y).1
                    calc ((k : ℕ) : ℝ) * G x y * lamN s k y
                        ≤ ((k : ℕ) : ℝ) * B * lamN s k y := by gcongr
                      _ = B * (((k : ℕ) : ℝ) * lamN s k y) := by ring
              _ = B * ∑ k ∈ Finset.Icc (1 : ℕ+) (N r), ((k : ℕ) : ℝ) * lamN s k y :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ B * localMoment (fun _ ↦ lam0) 1 y 0 := by
                  gcongr
                  have h1 : (∑ k ∈ Finset.Icc (1 : ℕ+) (N r), ((k : ℕ) : ℝ) * lamN s k y) ≤
                      localMoment lamN 1 y s := by
                    rw [localMoment_def]
                    simpa only [pow_one] using (hs_loc y).sum_le_tsum (Finset.Icc (1 : ℕ+) (N r))
                      fun k _ ↦ mul_nonneg (by positivity) (hpkg.1.2.2.2.1 s hs.1 k y).1
                  exact h1.trans ((hpkg.2.1 s hs.1 y).1.trans (hpkg.2.1 s hs.1 y).2.1)
          have hsum_y : Summable fun y : S ↦ ∑ k ∈ Finset.Icc (1 : ℕ+) (N r),
              ((k : ℕ) : ℝ) * G x y * lamN s k y :=
            (hIC1_sum.mul_left B).of_nonneg_of_le
              (fun y ↦ Finset.sum_nonneg fun k _ ↦
                mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
                  (hpkg.1.2.2.2.1 s hs.1 k y).1) hpt_y
          have hsub_K : Finset.Icc (1 : ℕ+) K ⊆ Finset.Icc (1 : ℕ+) (N r) :=
            Finset.Icc_subset_Icc_right (Subtype.coe_le_coe.1 hKN)
          have hdiff_nn : 0 ≤ (((i : ℕ) : ℝ) * lamN s i x * ∑' y : S,
              ∑ k ∈ Finset.Icc (1 : ℕ+) (N r), ((k : ℕ) : ℝ) * G x y * lamN s k y) -
              L_fin lamN s := by
            dsimp [L_fin]; rw [← mul_sub]
            refine mul_nonneg (mul_nonneg (by positivity) (hpkg.1.2.2.2.1 s hs.1 i x).1) ?_
            have h1 : (∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) * G x y * lamN s k y) ≤
                ∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) (N r), ((k : ℕ) : ℝ) * G x y * lamN s k y :=
              Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub_K
                fun k _ _ ↦ mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
                  (hpkg.1.2.2.2.1 s hs.1 k y).1
            exact sub_nonneg.2 (h1.trans (hsum_y.sum_le_tsum F fun y _ ↦
              Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
                (hpkg.1.2.2.2.1 s hs.1 k y).1))
          have hix_le : ((i : ℕ) : ℝ) * lamN s i x ≤ m1x := by
            have h1 : ((i : ℕ) : ℝ) * lamN s i x ≤ localMoment lamN 1 x s := by
              rw [localMoment_def]
              simpa only [pow_one] using (hs_loc x).le_tsum i fun k _ ↦
                mul_nonneg (by positivity) (hpkg.1.2.2.2.1 s hs.1 k x).1
            exact h1.trans ((hpkg.2.1 s hs.1 x).1.trans (hpkg.2.1 s hs.1 x).2.1)
          have hF_split : (∑' y : S, ∑ k ∈ Finset.Icc (1 : ℕ+) (N r),
              ((k : ℕ) : ℝ) * G x y * lamN s k y) -
              (∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) * G x y * lamN s k y) =
              (∑' y : {y : S // y ∉ F}, ∑ k ∈ Finset.Icc (1 : ℕ+) (N r),
                ((k : ℕ) : ℝ) * G x y * lamN s k y) +
              ∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) (N r) \ Finset.Icc (1 : ℕ+) K,
                ((k : ℕ) : ℝ) * G x y * lamN s k y := by
            rw [← hsum_y.sum_add_tsum_compl, add_comm, add_sub_assoc, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.sum_sdiff hsub_K, add_sub_cancel_right]
          have htail_y_le : (∑' y : {y : S // y ∉ F}, ∑ k ∈ Finset.Icc (1 : ℕ+) (N r),
              ((k : ℕ) : ℝ) * G x y * lamN s k y) ≤
              B * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) := by
            have hsub_compl := hsum_y.subtype (fun y ↦ y ∉ F)
            have hmaj_compl := (hIC1_sum.mul_left B).subtype (fun y ↦ y ∉ F)
            have hB_tsum :
                (∑' y : (↑(F : Set S)ᶜ : Set S), B * localMoment (fun _ ↦ lam0) 1 y.1 0) =
                B * ∑' y : (↑(F : Set S)ᶜ : Set S), localMoment (fun _ ↦ lam0) 1 y.1 0 :=
              (hIC1_sum.subtype _).tsum_mul_left B
            calc _ ≤ ∑' y : {y : S // y ∉ F}, B * localMoment (fun _ ↦ lam0) 1 y 0 :=
                  hsub_compl.tsum_le_tsum (fun y ↦ hpt_y y.1) hmaj_compl
              _ = ∑' y : (↑(F : Set S)ᶜ : Set S), B * localMoment (fun _ ↦ lam0) 1 y.1 0 := rfl
              _ = B * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                    ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) := by
                  rw [hB_tsum, ← hIC1_sum.sum_add_tsum_compl, add_sub_cancel_left]
          have htail_k_le :
              (∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) (N r) \ Finset.Icc (1 : ℕ+) K,
                ((k : ℕ) : ℝ) * G x y * lamN s k y) ≤
              B * C₀ / ((K : ℕ) : ℝ) := by
            have hK_pos : (0 : ℝ) < ((K : ℕ) : ℝ) := by positivity
            have hM2_le : globalMoment lamN 2 s ≤ C₀ :=
              ((hpkg.2.2.1 s hs.1 (preGelThreshold_imp_cond hB0 hM2_pos hs_bar)).trans
                div_sub_le_m2Barrier).trans (m2Barrier_mono hB0 hM2_pos hs.2 hT₀_bar)
            have hs2 := summable_truncSolSeq_pow (N r) hG h0 hM2_loc hM2_glob 2 hs.1
            have hsum_M2 := ((globalMomentENN_lt_top_iff fun k y ↦
              (hpkg.1.2.2.2.1 s hs.1 k y).1).1
              (globalMomentENN_truncSolSeq_lt_top (N r) hG h0 hM2_loc hM2_glob
                (by omega : 1 ≤ 2) hs.1)).2
            calc ∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) (N r) \ Finset.Icc (1 : ℕ+) K,
                  ((k : ℕ) : ℝ) * G x y * lamN s k y
                ≤ ∑ y ∈ F, (B / ((K : ℕ) : ℝ)) * localMoment lamN 2 y s := by
                  refine Finset.sum_le_sum fun y _ ↦ ?_
                  calc ∑ k ∈ Finset.Icc (1 : ℕ+) (N r) \ Finset.Icc (1 : ℕ+) K,
                        ((k : ℕ) : ℝ) * G x y * lamN s k y
                      ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) (N r) \ Finset.Icc (1 : ℕ+) K,
                          (B / ((K : ℕ) : ℝ)) * (((k : ℕ) : ℝ) ^ 2 * lamN s k y) := by
                        refine Finset.sum_le_sum fun k hk ↦ ?_
                        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc, not_and_or] at hk
                        have hkK : ((K : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by
                          rcases hk.2 with h1 | h2
                          · exfalso; exact h1 k.pos
                          · exact Nat.cast_le.2 (le_of_not_ge h2)
                        have := hG.le x y; have := (hpkg.1.2.2.2.1 s hs.1 k y).1
                        calc ((k : ℕ) : ℝ) * G x y * lamN s k y
                            ≤ ((k : ℕ) : ℝ) * B * lamN s k y := by gcongr
                          _ = (B / ((K : ℕ) : ℝ)) *
                                (((k : ℕ) : ℝ) * ((K : ℕ) : ℝ) * lamN s k y) := by
                              field_simp
                          _ ≤ (B / ((K : ℕ) : ℝ)) * (((k : ℕ) : ℝ) ^ 2 * lamN s k y) := by
                              gcongr; nlinarith
                    _ = (B / ((K : ℕ) : ℝ)) *
                          ∑ k ∈ Finset.Icc (1 : ℕ+) (N r) \ Finset.Icc (1 : ℕ+) K,
                          ((k : ℕ) : ℝ) ^ 2 * lamN s k y := (Finset.mul_sum _ _ _).symm
                    _ ≤ (B / ((K : ℕ) : ℝ)) * localMoment lamN 2 y s := by
                        gcongr; rw [localMoment_def]
                        exact (hs2 y).sum_le_tsum _ fun k _ ↦
                          mul_nonneg (by positivity) (hpkg.1.2.2.2.1 s hs.1 k y).1
              _ = (B / ((K : ℕ) : ℝ)) * ∑ y ∈ F, localMoment lamN 2 y s :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ (B / ((K : ℕ) : ℝ)) * globalMoment lamN 2 s := by
                  gcongr; rw [globalMoment_def]
                  exact hsum_M2.sum_le_tsum F fun y _ ↦
                    localMoment_nonneg fun k ↦ (hpkg.1.2.2.2.1 s hs.1 k y).1
              _ ≤ (B / ((K : ℕ) : ℝ)) * C₀ := by gcongr
              _ = B * C₀ / ((K : ℕ) : ℝ) := by ring
          rw [abs_of_nonneg hdiff_nn]
          dsimp [L_fin]; rw [← mul_sub, hF_split]
          have hsum_nn : 0 ≤ (∑' y : {y : S // y ∉ F}, ∑ k ∈ Finset.Icc (1 : ℕ+) (N r),
              ((k : ℕ) : ℝ) * G x y * lamN s k y) +
              ∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) (N r) \ Finset.Icc (1 : ℕ+) K,
                ((k : ℕ) : ℝ) * G x y * lamN s k y :=
            add_nonneg (tsum_nonneg fun y ↦ Finset.sum_nonneg fun k _ ↦
              mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
                (hpkg.1.2.2.2.1 s hs.1 k y).1)
              (Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun k _ ↦
                mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
                  (hpkg.1.2.2.2.1 s hs.1 k y).1)
          have htail_nn : 0 ≤ (∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
              ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0 :=
            sub_nonneg.2 (hIC1_sum.sum_le_tsum F fun y _ ↦ localMoment_nonneg fun k ↦ h0 k y)
          have hBW : B * ((i : ℕ) : ℝ) * m1x ≤ W := by
            have : 0 ≤ B * m1x := mul_nonneg hB0 hm1x_nn
            dsimp [W]; linarith
          calc ((i : ℕ) : ℝ) * lamN s i x * _
              ≤ ((i : ℕ) : ℝ) * m1x * (B * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                  ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) + B * C₀ / ((K : ℕ) : ℝ)) := by
                have hi1 : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast i.pos
                exact mul_le_mul (hix_le.trans (le_mul_of_one_le_left hm1x_nn hi1))
                  (add_le_add htail_y_le htail_k_le) hsum_nn (by positivity)
            _ = (B * ((i : ℕ) : ℝ) * m1x) * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                  ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) +
                (B * ((i : ℕ) : ℝ) * m1x * C₀) / ((K : ℕ) : ℝ) := by ring
            _ < W * (ε / (8 * W)) + ε / 8 := by
                refine add_lt_add ?_ hK_tail
                refine (mul_le_mul_of_nonneg_right hBW htail_nn).trans_lt ?_
                exact mul_lt_mul_of_pos_left (by simpa only [div_div] using hF) hW_pos
            _ = ε / 4 := by field_simp; norm_num
        have hL_tail_lam : |spatialCoagLoss G lam s i x - L_fin lam s| < ε / 4 := by
          have hnn_s := fun k z ↦ hlam_nn s hs'.1 (ht_lt_bar hs') k z
          have hm1_sum (z : S) : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) * lam s k z := by
            simpa only [pow_one] using
              (localMomentENN_lt_top_iff fun k ↦ hnn_s k z).1 (hm1_t hs' z).1
          have hm2_sum (z : S) : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ 2 * lam s k z :=
            (localMomentENN_lt_top_iff fun k ↦ hnn_s k z).1
              (ENNReal.lt_top_of_tsum_ne_top (hM2_t hs').1.ne z)
          have hM2_sum := ((globalMomentENN_lt_top_iff hnn_s).1 (hM2_t hs').1).2
          have hinner_sum (y : S) : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) * G x y * lam s k y := by
            refine ((hm1_sum y).mul_left B).of_nonneg_of_le
              (fun k ↦ mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn_s k y))
              fun k ↦ ?_
            have := hG.le x y; have := hnn_s k y
            calc ((k : ℕ) : ℝ) * G x y * lam s k y ≤ ((k : ℕ) : ℝ) * B * lam s k y := by gcongr
              _ = B * (((k : ℕ) : ℝ) * lam s k y) := by ring
          have hpt_y (y : S) :
              (∑' k : ℕ+, ((k : ℕ) : ℝ) * G x y * lam s k y) ≤
              B * localMoment (fun _ ↦ lam0) 1 y 0 := by
            have hrew : (∑' k : ℕ+, ((k : ℕ) : ℝ) * G x y * lam s k y) =
                G x y * localMoment lam 1 y s := by
              rw [localMoment_def]; simp_rw [pow_one, ← (hm1_sum y).tsum_mul_left (G x y)]
              exact tsum_congr fun k ↦ by ring
            rw [hrew]
            exact mul_le_mul (hG.le x y) (hm1_t hs' y).2 (localMoment_nonneg fun k ↦ hnn_s k y) hB0
          have hsum_y : Summable fun y : S ↦ ∑' k : ℕ+, ((k : ℕ) : ℝ) * G x y * lam s k y :=
            (hIC1_sum.mul_left B).of_nonneg_of_le
              (fun y ↦ tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
                (hnn_s k y)) hpt_y
          have hdiff_nn : 0 ≤ spatialCoagLoss G lam s i x - L_fin lam s := by
            rw [spatialCoagLoss_def]; dsimp [L_fin]; rw [← mul_sub]
            refine mul_nonneg (mul_nonneg (by positivity) (hnn_s i x)) ?_
            have h1 : (∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) * G x y * lam s k y) ≤
                ∑ y ∈ F, ∑' k : ℕ+, ((k : ℕ) : ℝ) * G x y * lam s k y :=
              Finset.sum_le_sum fun y _ ↦ (hinner_sum y).sum_le_tsum _ fun k _ ↦
                mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn_s k y)
            exact sub_nonneg.2 (h1.trans (hsum_y.sum_le_tsum F fun y _ ↦
              tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
                (hnn_s k y)))
          have hix_le : ((i : ℕ) : ℝ) * lam s i x ≤ m1x := by
            have h1 : ((i : ℕ) : ℝ) * lam s i x ≤ localMoment lam 1 x s := by
              rw [localMoment_def]
              simpa only [pow_one] using (hm1_sum x).le_tsum i fun k _ ↦
                mul_nonneg (by positivity) (hnn_s k x)
            exact h1.trans (hm1_t hs' x).2
          have hF_split : (∑' y : S, ∑' k : ℕ+, ((k : ℕ) : ℝ) * G x y * lam s k y) -
              (∑ y ∈ F, ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) * G x y * lam s k y) =
              (∑' y : {y : S // y ∉ F}, ∑' k : ℕ+, ((k : ℕ) : ℝ) * G x y * lam s k y) +
              ∑ y ∈ F, ∑' k : {k : ℕ+ // k ∉ Finset.Icc (1 : ℕ+) K},
                ((k : ℕ) : ℝ) * G x y * lam s k y := by
            rw [← hsum_y.sum_add_tsum_compl, add_comm, add_sub_assoc, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← (hinner_sum y).sum_add_tsum_compl, add_sub_cancel_left]; rfl
          have htail_y_le :
              (∑' y : {y : S // y ∉ F}, ∑' k : ℕ+, ((k : ℕ) : ℝ) * G x y * lam s k y) ≤
              B * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) := by
            have hsub_compl := hsum_y.subtype (fun y ↦ y ∉ F)
            have hmaj_compl := (hIC1_sum.mul_left B).subtype (fun y ↦ y ∉ F)
            have hB_tsum :
                (∑' y : (↑(F : Set S)ᶜ : Set S), B * localMoment (fun _ ↦ lam0) 1 y.1 0) =
                B * ∑' y : (↑(F : Set S)ᶜ : Set S), localMoment (fun _ ↦ lam0) 1 y.1 0 :=
              (hIC1_sum.subtype _).tsum_mul_left B
            calc _ ≤ ∑' y : {y : S // y ∉ F}, B * localMoment (fun _ ↦ lam0) 1 y 0 :=
                  hsub_compl.tsum_le_tsum (fun y ↦ hpt_y y.1) hmaj_compl
              _ = ∑' y : (↑(F : Set S)ᶜ : Set S), B * localMoment (fun _ ↦ lam0) 1 y.1 0 := rfl
              _ = B * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                    ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) := by
                  rw [hB_tsum, ← hIC1_sum.sum_add_tsum_compl, add_sub_cancel_left]
          have htail_k_le :
              (∑ y ∈ F, ∑' k : {k : ℕ+ // k ∉ Finset.Icc (1 : ℕ+) K},
                ((k : ℕ) : ℝ) * G x y * lam s k y) ≤
              B * C₀ / ((K : ℕ) : ℝ) := by
            have hK_pos : (0 : ℝ) < ((K : ℕ) : ℝ) := by positivity
            have hM2_le : globalMoment lam 2 s ≤ C₀ :=
              (hM2_t hs').2.trans (m2Barrier_mono hB0 hM2_pos hs.2 hT₀_bar)
            calc ∑ y ∈ F, ∑' k : {k : ℕ+ // k ∉ Finset.Icc (1 : ℕ+) K},
                  ((k : ℕ) : ℝ) * G x y * lam s k y
                ≤ ∑ y ∈ F, (B / ((K : ℕ) : ℝ)) * localMoment lam 2 y s := by
                  refine Finset.sum_le_sum fun y _ ↦ ?_
                  have hsub_k := (hinner_sum y).subtype (fun k ↦ k ∉ Finset.Icc (1 : ℕ+) K)
                  have hmaj_k := ((hm2_sum y).mul_left (B / ((K : ℕ) : ℝ))).subtype
                    (fun k ↦ k ∉ Finset.Icc (1 : ℕ+) K)
                  calc _ ≤ ∑' k : {k : ℕ+ // k ∉ Finset.Icc (1 : ℕ+) K},
                        (B / ((K : ℕ) : ℝ)) * (((k : ℕ) : ℝ) ^ 2 * lam s k y) :=
                        hsub_k.tsum_le_tsum (fun k ↦ ?_) hmaj_k
                    _ ≤ ∑' k : ℕ+, (B / ((K : ℕ) : ℝ)) * (((k : ℕ) : ℝ) ^ 2 * lam s k y) := by
                        have hfull := (hm2_sum y).mul_left (B / ((K : ℕ) : ℝ))
                        rw [← hfull.sum_add_tsum_compl (s := Finset.Icc (1 : ℕ+) K)]
                        exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦
                          mul_nonneg (by positivity) (mul_nonneg (by positivity) (hnn_s k y)))
                    _ = (B / ((K : ℕ) : ℝ)) * localMoment lam 2 y s := by
                        rw [localMoment_def, ((hm2_sum y).tsum_mul_left _)]
                  · have hk := k.2
                    rw [Finset.mem_Icc, not_and_or] at hk
                    have hkK : ((K : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by
                      rcases hk with h1 | h2
                      · exfalso; exact h1 k.1.pos
                      · exact Nat.cast_le.2 (le_of_not_ge h2)
                    have := hG.le x y; have := hnn_s k.1 y
                    calc ((k : ℕ) : ℝ) * G x y * lam s k.1 y
                        ≤ ((k : ℕ) : ℝ) * B * lam s k.1 y := by gcongr
                      _ = (B / ((K : ℕ) : ℝ)) * (((k : ℕ) : ℝ) * ((K : ℕ) : ℝ) * lam s k.1 y) := by
                          field_simp
                      _ ≤ (B / ((K : ℕ) : ℝ)) * (((k : ℕ) : ℝ) ^ 2 * lam s k.1 y) := by
                          gcongr; nlinarith
              _ = (B / ((K : ℕ) : ℝ)) * ∑ y ∈ F, localMoment lam 2 y s :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ (B / ((K : ℕ) : ℝ)) * globalMoment lam 2 s := by
                  gcongr; rw [globalMoment_def]
                  exact hM2_sum.sum_le_tsum F fun y _ ↦ localMoment_nonneg fun k ↦ hnn_s k y
              _ ≤ (B / ((K : ℕ) : ℝ)) * C₀ := by gcongr
              _ = B * C₀ / ((K : ℕ) : ℝ) := by ring
          rw [abs_of_nonneg hdiff_nn, spatialCoagLoss_def]
          dsimp [L_fin]; rw [← mul_sub, hF_split]
          have hsum_nn :
              0 ≤ (∑' y : {y : S // y ∉ F}, ∑' k : ℕ+, ((k : ℕ) : ℝ) * G x y * lam s k y) +
              ∑ y ∈ F, ∑' k : {k : ℕ+ // k ∉ Finset.Icc (1 : ℕ+) K},
                ((k : ℕ) : ℝ) * G x y * lam s k y :=
            add_nonneg (tsum_nonneg fun y ↦ tsum_nonneg fun k ↦
              mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn_s k y))
              (Finset.sum_nonneg fun y _ ↦ tsum_nonneg fun k ↦
                mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn_s k y))
          have htail_nn : 0 ≤ (∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
              ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0 :=
            sub_nonneg.2 (hIC1_sum.sum_le_tsum F fun y _ ↦ localMoment_nonneg fun k ↦ h0 k y)
          have hBW : B * ((i : ℕ) : ℝ) * m1x ≤ W := by
            have : 0 ≤ B * m1x := mul_nonneg hB0 hm1x_nn
            dsimp [W]; linarith
          calc ((i : ℕ) : ℝ) * lam s i x * _
              ≤ ((i : ℕ) : ℝ) * m1x * (B * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                  ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) + B * C₀ / ((K : ℕ) : ℝ)) := by
                have hi1 : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast i.pos
                exact mul_le_mul (hix_le.trans (le_mul_of_one_le_left hm1x_nn hi1))
                  (add_le_add htail_y_le htail_k_le) hsum_nn (by positivity)
            _ = (B * ((i : ℕ) : ℝ) * m1x) * ((∑' y : S, localMoment (fun _ ↦ lam0) 1 y 0) -
                  ∑ y ∈ F, localMoment (fun _ ↦ lam0) 1 y 0) +
                (B * ((i : ℕ) : ℝ) * m1x * C₀) / ((K : ℕ) : ℝ) := by ring
            _ < W * (ε / (8 * W)) + ε / 8 := by
                refine add_lt_add ?_ hK_tail
                refine (mul_le_mul_of_nonneg_right hBW htail_nn).trans_lt ?_
                exact mul_lt_mul_of_pos_left (by simpa only [div_div] using hF) hW_pos
            _ = ε / 4 := by field_simp; norm_num
        rw [Real.dist_eq, abs_sub_comm]
        dsimp [f']
        split_ifs
        simp only [spatialCoagRHS_def]
        have hrGs : |G_fin lamN s - G_fin lam s| < ε / 8 := by
          simpa [Real.dist_eq, abs_sub_comm] using hrG s hs
        have hrLs : |L_fin lamN s - L_fin lam s| < ε / 8 := by
          simpa [Real.dist_eq, abs_sub_comm] using hrL s hs
        have htri (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) :
            |(a1 - b1) - (a4 - b4)| ≤
              |a1 - a2| + |a2 - a3| + |a4 - a3| + |b1 - b2| + |b2 - b3| + |b4 - b3| := by
          have hid : (a1 - b1) - (a4 - b4) =
              (a1 - a2) + (a2 - a3) - (a4 - a3) - (b1 - b2) - (b2 - b3) + (b4 - b3) := by ring
          rw [hid]
          linarith
            [abs_add_le ((a1 - a2) + (a2 - a3) - (a4 - a3) - (b1 - b2) - (b2 - b3)) (b4 - b3),
            abs_sub ((a1 - a2) + (a2 - a3) - (a4 - a3) - (b1 - b2)) (b2 - b3),
            abs_sub ((a1 - a2) + (a2 - a3) - (a4 - a3)) (b1 - b2),
            abs_sub ((a1 - a2) + (a2 - a3)) (a4 - a3),
            abs_add_le (a1 - a2) (a2 - a3)]
        exact (htri _ (G_fin lamN s) (G_fin lam s) (spatialCoagGain G lam s i x)
          _ (L_fin lamN s) (L_fin lam s) (spatialCoagLoss G lam s i x)).trans_lt (by linarith)
    have hd_icc := hasDerivWithinAt_Icc_of_tendstoUniformlyOn ht₀_icc hf'_unif hf_der hf_lim
    have hnhds : Icc 0 T₀ ∈ 𝓝[Ico 0 T] t₀ :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Ico 0 T) (Iio_mem_nhds ht₀_lt_T₀))
        fun u hu ↦ ⟨hu.1.1, hu.2.le⟩
    exact hd_icc.mono_of_mem_nhdsWithin hnhds

/-- **Diagonal subsequence local existence** (`thm:coag-spatial-subseq`): from any
nonnegative initial datum $\lambda_0$ with $0 < M_2(0) < \infty$, there exists a strictly
increasing subsequence $(N_r)$ of truncated solutions converging uniformly on compact subintervals
of $[0, T_*)$ ($T_* = (B M_2(0))^{-1}$ if $B > 0$, $T_* = \infty$ if $B = 0$) to a classical
solution $\lambda$ preserving $\lambda_0$, satisfying $m_1(x, t) \le m_1(x, 0)$,
$M_2(t) \le m_2\text{-barrier}(t)$, and $m_2(x, t) \le m_2(x, 0)\exp(B\int_0^t M_2(s)\,ds)$, and
propagating finite $M_3, M_4$ and conditions (A1), (A2), and `HasSizeSeriesUniformControl` on
every $[0, T)$ with $T < T_*$ whenever $M_4(0) < \infty$. -/
theorem spatialCoag_subseq_existence [Countable S] [Nonempty S]
    {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_pos : 0 < globalMoment (fun _ ↦ lam0) 2 0)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) :
    let M20 : ℝ := globalMoment (fun _ ↦ lam0) 2 0
    let hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤ :=
      fun x ↦ ENNReal.lt_top_of_tsum_ne_top hM2_glob.ne x
    ∃ (N : ℕ → ℕ+) (lam : ℝ → ℕ+ → S → ℝ),
      StrictMono N ∧
      lam 0 = lam0 ∧
      (∀ t ≥ 0, ENNReal.ofReal t < preGelThreshold B M20 → ∀ i x, 0 ≤ lam t i x) ∧
      (∀ i x, ∀ T₀ ≥ 0, ENNReal.ofReal T₀ < preGelThreshold B M20 →
        TendstoUniformlyOn (fun r t ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob t i x)
          (fun t ↦ lam t i x) atTop (Icc 0 T₀)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ preGelThreshold B M20 →
        IsSpatialCoagSol G lam T) ∧
      (∀ t ≥ 0, ENNReal.ofReal t < preGelThreshold B M20 →
        (∀ x, localMomentENN lam 1 x t < ⊤ ∧
          localMoment lam 1 x t ≤ localMoment (fun _ ↦ lam0) 1 x 0) ∧
        (globalMomentENN lam 1 t < ⊤ ∧
          globalMoment lam 1 t ≤ globalMoment (fun _ ↦ lam0) 1 0) ∧
        (globalMomentENN lam 2 t < ⊤ ∧
          globalMoment lam 2 t ≤ m2Barrier B M20 t) ∧
        (∀ x, localMomentENN lam 2 x t < ⊤ ∧
          localMoment lam 2 x t ≤
            localMoment (fun _ ↦ lam0) 2 x 0 *
              Real.exp (B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s))) ∧
      (globalMomentENN (fun _ ↦ lam0) 4 0 < ⊤ →
        (∀ t ≥ 0, ENNReal.ofReal t < preGelThreshold B M20 →
          (globalMomentENN lam 3 t < ⊤ ∧
            globalMoment lam 3 t ≤
              globalMoment (fun _ ↦ lam0) 3 0 *
                Real.exp (3 * B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s)) ∧
          (globalMomentENN lam 4 t < ⊤ ∧
            globalMoment lam 4 t ≤
              globalMoment (fun _ ↦ lam0) 4 0 *
                Real.exp (7 * B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s))) ∧
        (∀ T : ℝ, 0 < T → ENNReal.ofReal T < preGelThreshold B M20 →
          HasUniformFirstMomentControl G lam T ∧
            HasUniformSecondMomentControl G lam T ∧
            HasSizeSeriesUniformControl G lam T)) := by
  intro M20 hM2_loc
  obtain ⟨N, lam, hN_mono, hlam_nn, hlam_unif⟩ :=
    spatialCoag_diagonal_subseq hG h0 hM2_glob
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hTstar_pos : 0 < preGelThreshold B M20 := preGelThreshold_pos hB0 hM2_pos
  have hIC1 : globalMomentENN (fun _ ↦ lam0) 1 0 < ⊤ := truncSol_clamp_radius h0 hM2_glob
  have hIC1_sum : Summable fun y : S ↦ localMoment (fun _ ↦ lam0) 1 y 0 :=
    ((globalMomentENN_lt_top_iff h0).1 hIC1).2
  have hlam0 : lam 0 = lam0 := by
    ext i x
    have hlim := (hlam_unif i x 0 le_rfl (by simpa using hTstar_pos)).tendsto_at
      (right_mem_Icc.2 le_rfl)
    have hev : ∀ᶠ r in atTop,
        truncSolSeq (N r) hG h0 hM2_loc hM2_glob 0 i x = lam0 i x := by
      rw [Filter.eventually_atTop]
      refine ⟨(i : ℕ), fun r hr ↦ ?_⟩
      have hiN : (i : ℕ) ≤ (N r : ℕ) := hr.trans (hN_mono.id_le r)
      let j₀ : Fin (N r) := ⟨(i : ℕ) - 1, by have := i.pos; omega⟩
      have hj₀ : truncSize j₀ = i := Subtype.ext (by
        change (i : ℕ) - 1 + 1 = (i : ℕ); have := i.pos; omega)
      simpa only [hj₀] using
        (truncSol_props (N r) hG h0 hM2_loc hM2_glob).1.2.2.2.2.1 j₀ x
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hsol_all : ∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ preGelThreshold B M20 →
      IsSpatialCoagSol G lam T :=
    fun T hT_pos hT_le ↦
      isSpatialCoagSol_of_truncSubseq hG h0 hM2_pos hM2_glob hN_mono hlam_nn hlam_unif hT_pos hT_le
  have hex_super (t : ℝ) (ht0 : 0 ≤ t) (ht_bar : ENNReal.ofReal t < preGelThreshold B M20) :
      ∃ T : ℝ, t < T ∧ 0 < T ∧ ENNReal.ofReal T ≤ preGelThreshold B M20 := by
    by_cases hB_eq : B = 0
    · refine ⟨t + 1, by linarith, by linarith, ?_⟩
      simp [preGelThreshold_def, hB_eq]
    · have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB_eq)
      have ht_real : t < (B * M20)⁻¹ :=
        (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 (mul_pos hB_pos hM2_pos))).1
          (by simpa [preGelThreshold_def, hB_eq] using ht_bar)
      refine ⟨(B * M20)⁻¹, ht_real, inv_pos.2 (mul_pos hB_pos hM2_pos), ?_⟩
      simp [preGelThreshold_def, hB_eq]
  have hmom_t (t : ℝ) (ht0 : 0 ≤ t) (ht_bar : ENNReal.ofReal t < preGelThreshold B M20) :
      (∀ x, localMomentENN lam 1 x t < ⊤ ∧
        localMoment lam 1 x t ≤ localMoment (fun _ ↦ lam0) 1 x 0) ∧
      (globalMomentENN lam 1 t < ⊤ ∧
        globalMoment lam 1 t ≤ globalMoment (fun _ ↦ lam0) 1 0) ∧
      (globalMomentENN lam 2 t < ⊤ ∧
        globalMoment lam 2 t ≤ m2Barrier B M20 t) ∧
      (∀ x, localMomentENN lam 2 x t < ⊤ ∧
        localMoment lam 2 x t ≤
          localMoment (fun _ ↦ lam0) 2 x 0 *
            Real.exp (B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s)) := by
    have hm1 (x : S) := fatou_trunc_m1 hG h0 hM2_loc hM2_glob ht0
      (fun k z ↦ (hlam_unif k z t ht0 ht_bar).tendsto_at (right_mem_Icc.2 ht0)) x
    have hM1 : globalMomentENN lam 1 t < ⊤ ∧
        globalMoment lam 1 t ≤ globalMoment (fun _ ↦ lam0) 1 0 :=
      fatou_globalMoment_le (lam_seq := fun r ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob)
        (fun r k y ↦ ((truncSol_props (N r) hG h0 hM2_loc hM2_glob).1.2.2.2.1 t ht0 k y).1)
        (fun k y ↦ (hlam_unif k y t ht0 ht_bar).tendsto_at (right_mem_Icc.2 ht0))
        (fun r ↦ globalMomentENN_truncSolSeq_lt_top (N r) hG h0 hM2_loc hM2_glob (by omega) ht0)
        (fun r ↦ ((truncSol_props (N r) hG h0 hM2_loc hM2_glob).2.1 t ht0
          (Classical.arbitrary S)).2.2)
    have hM2 := fatou_trunc_m2 hG h0 hM2_loc hM2_glob ht0 hM2_pos ht_bar
      (fun k z ↦ (hlam_unif k z t ht0 ht_bar).tendsto_at (right_mem_Icc.2 ht0))
    refine ⟨hm1, hM1, hM2, fun x ↦ ?_⟩
    refine ⟨ENNReal.lt_top_of_tsum_ne_top hM2.1.ne x, ?_⟩
    obtain ⟨T, htT, hT_pos, hT_le⟩ := hex_super t ht0 ht_bar
    have hsolT := hsol_all T hT_pos hT_le
    have hgr := spatialCoag_local_m2_gronwall (C₀ := m2Barrier B M20 t) hG ht0 htT hsolT
      (fun s hs y ↦ by
        have hs_bar : ENNReal.ofReal s < preGelThreshold B M20 :=
          (ENNReal.ofReal_le_ofReal hs.2).trans_lt ht_bar
        have hm1_0_eq : localMoment lam 1 y 0 = localMoment (fun _ ↦ lam0) 1 y 0 := by
          simp only [localMoment_def, hlam0]
        rw [hm1_0_eq]
        exact (fatou_trunc_m1 hG h0 hM2_loc hM2_glob hs.1
          (fun k z ↦ (hlam_unif k z s hs.1 hs_bar).tendsto_at (right_mem_Icc.2 hs.1)) y).2)
      (by simpa only [localMoment_def, hlam0] using hIC1_sum)
      (fun s hs ↦ by
        have hs_bar : ENNReal.ofReal s < preGelThreshold B M20 :=
          (ENNReal.ofReal_le_ofReal hs.2).trans_lt ht_bar
        exact (fatou_trunc_m2 hG h0 hM2_loc hM2_glob hs.1 hM2_pos hs_bar
          (fun k z ↦ (hlam_unif k z s hs.1 hs_bar).tendsto_at (right_mem_Icc.2 hs.1))).1)
      (fun s hs ↦ by
        have hs_bar : ENNReal.ofReal s < preGelThreshold B M20 :=
          (ENNReal.ofReal_le_ofReal hs.2).trans_lt ht_bar
        exact ((fatou_trunc_m2 hG h0 hM2_loc hM2_glob hs.1 hM2_pos hs_bar
          (fun k z ↦ (hlam_unif k z s hs.1 hs_bar).tendsto_at (right_mem_Icc.2 hs.1))).2).trans
          (m2Barrier_mono hB0 hM2_pos hs.2 ht_bar))
      hB0 x (right_mem_Icc.2 ht0)
    have hm2_0_eq : localMoment lam 2 x 0 = localMoment (fun _ ↦ lam0) 2 x 0 := by
      simp only [localMoment_def, hlam0]
    rwa [hm2_0_eq] at hgr
  refine ⟨N, lam, hN_mono, hlam0, hlam_nn, hlam_unif, hsol_all, hmom_t, fun hM4_glob ↦ ?_⟩
  have hM3_glob : globalMomentENN (fun _ ↦ lam0) 3 0 < ⊤ :=
    (globalMomentENN_mono_degree (by omega : 3 ≤ 4) h0).trans_lt hM4_glob
  have hM4_fatou_t (t : ℝ) (ht0 : 0 ≤ t) (ht_bar : ENNReal.ofReal t < preGelThreshold B M20) :
      globalMomentENN lam 4 t < ⊤ ∧
        globalMoment lam 4 t ≤
          globalMoment (fun _ ↦ lam0) 4 0 * Real.exp (7 * B * t * m2Barrier B M20 t) := by
    refine fatou_globalMoment_le (lam_seq := fun r ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob)
      (fun r k y ↦ ((truncSol_props (N r) hG h0 hM2_loc hM2_glob).1.2.2.2.1 t ht0 k y).1)
      (fun k y ↦ (hlam_unif k y t ht0 ht_bar).tendsto_at (right_mem_Icc.2 ht0))
      (fun r ↦ globalMomentENN_truncSolSeq_lt_top (N r) hG h0 hM2_loc hM2_glob (by omega) ht0)
      (fun r ↦ ?_)
    have h4 := (truncSol_props (N r) hG h0 hM2_loc hM2_glob).2.2.2.2.2 hM4_glob t ht0
    refine h4.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (globalMoment_nonneg fun k y ↦ h0 k y))
    have hint : (∫ s in (0 : ℝ)..t,
        globalMoment (truncSolSeq (N r) hG h0 hM2_loc hM2_glob) 2 s) ≤
        t * m2Barrier B M20 t := by
      have hcont : ContinuousOn
          (fun s ↦ globalMoment (truncSolSeq (N r) hG h0 hM2_loc hM2_glob) 2 s) (uIcc 0 t) := by
        rw [uIcc_of_le ht0]
        simp_rw [globalMoment_truncSolSeq]
        intro s hs
        exact ((truncGlobalMomentCLM S (N r) 2).continuous.continuousAt.comp
          ((truncSol_props (N r) hG h0 hM2_loc hM2_glob).1.2.1
            s hs.1).continuousAt).continuousWithinAt
      have hle_s : ∀ s ∈ Icc 0 t,
          globalMoment (truncSolSeq (N r) hG h0 hM2_loc hM2_glob) 2 s ≤ m2Barrier B M20 t := by
        intro s hs
        have hs_bar : ENNReal.ofReal s < preGelThreshold B M20 :=
          (ENNReal.ofReal_le_ofReal hs.2).trans_lt ht_bar
        exact (((truncSol_props (N r) hG h0 hM2_loc hM2_glob).2.2.1 s hs.1
          (preGelThreshold_imp_cond hB0 hM2_pos hs_bar)).trans div_sub_le_m2Barrier).trans
          (m2Barrier_mono hB0 hM2_pos hs.2 ht_bar)
      have hi := intervalIntegral.integral_mono_on ht0 hcont.intervalIntegrable
        (intervalIntegrable_const (μ := volume)) hle_s
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hi
    have h7B : 0 ≤ 7 * B := by positivity
    calc 7 * B * ∫ s in (0 : ℝ)..t,
          globalMoment (truncSolSeq (N r) hG h0 hM2_loc hM2_glob) 2 s
        ≤ 7 * B * (t * m2Barrier B M20 t) := mul_le_mul_of_nonneg_left hint h7B
      _ = 7 * B * t * m2Barrier B M20 t := by ring
  have hmom34 (t : ℝ) (ht0 : 0 ≤ t) (ht_bar : ENNReal.ofReal t < preGelThreshold B M20) :
      (globalMomentENN lam 3 t < ⊤ ∧
        globalMoment lam 3 t ≤
          globalMoment (fun _ ↦ lam0) 3 0 *
            Real.exp (3 * B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s)) ∧
      (globalMomentENN lam 4 t < ⊤ ∧
        globalMoment lam 4 t ≤
          globalMoment (fun _ ↦ lam0) 4 0 *
            Real.exp (7 * B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s)) := by
    obtain ⟨T, htT, hT_pos, hT_le⟩ := hex_super t ht0 ht_bar
    have hsolT := hsol_all T hT_pos hT_le
    have hM2_fin_T : ∀ s ∈ Ico 0 T, globalMomentENN lam 2 s < ⊤ := fun s hs ↦
      (hmom_t s hs.1 (((ENNReal.ofReal_lt_ofReal_iff hT_pos).2 hs.2).trans_le hT_le)).2.2.1.1
    have hM2_bdd_T : ∀ T₀ ∈ Ico 0 T, BddAbove (globalMoment lam 2 '' Icc 0 T₀) := by
      intro T₀ hT₀
      have hT₀_bar : ENNReal.ofReal T₀ < preGelThreshold B M20 :=
        ((ENNReal.ofReal_lt_ofReal_iff hT_pos).2 hT₀.2).trans_le hT_le
      refine ⟨m2Barrier B M20 T₀, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hs_bar : ENNReal.ofReal s < preGelThreshold B M20 :=
        (ENNReal.ofReal_le_ofReal hs.2).trans_lt hT₀_bar
      exact ((hmom_t s hs.1 hs_bar).2.2.1.2).trans (m2Barrier_mono hB0 hM2_pos hs.2 hT₀_bar)
    have hIC1_lam : globalMomentENN lam 1 0 < ⊤ := by
      simpa only [globalMomentENN_def, localMomentENN_def, hlam0] using hIC1
    have hIC4_lam : globalMomentENN lam 4 0 < ⊤ := by
      simpa only [globalMomentENN_def, localMomentENN_def, hlam0] using hM4_glob
    have hM3_0_eq : globalMoment lam 3 0 = globalMoment (fun _ ↦ lam0) 3 0 := by
      simp only [globalMoment_def, localMoment_def, hlam0]
    have hM4_0_eq : globalMoment lam 4 0 = globalMoment (fun _ ↦ lam0) 4 0 := by
      simp only [globalMoment_def, localMoment_def, hlam0]
    have h3 := globalMomentENN_three_le hsolT hG hIC1_lam
      ((globalMomentENN_mono_degree (by omega : 3 ≤ 4)
        (fun i x ↦ hsolT.1 0 ⟨le_rfl, hT_pos⟩ i x)).trans_lt
        hIC4_lam)
      hM2_fin_T hM2_bdd_T ⟨ht0, htT⟩
    have h4 := globalMomentENN_four_le hsolT hG hIC1_lam hIC4_lam
      hM2_fin_T hM2_bdd_T ⟨ht0, htT⟩
    rw [hM3_0_eq] at h3
    rw [hM4_0_eq] at h4
    exact ⟨h3, h4⟩
  refine ⟨hmom34, fun T hT_pos hT_lt ↦ ?_⟩
  have hsolT := hsol_all T hT_pos hT_lt.le
  have hIC1_lam : globalMomentENN lam 1 0 < ⊤ := by
    simpa only [globalMomentENN_def, localMomentENN_def, hlam0] using hIC1
  have h4_fin_T : ∀ t ∈ Ico 0 T, globalMomentENN lam 4 t < ⊤ := fun t ht ↦
    (hM4_fatou_t t ht.1 (((ENNReal.ofReal_lt_ofReal_iff hT_pos).2 ht.2).trans hT_lt)).1
  let C2_T : ℝ := m2Barrier B M20 T
  have hC2_T_nn : 0 ≤ C2_T := m2Barrier_nonneg hB0 hM2_pos hT_lt
  have hM2_le_T : ∀ t ∈ Ico 0 T, globalMoment lam 2 t ≤ C2_T := by
    intro t ht
    have ht_bar : ENNReal.ofReal t < preGelThreshold B M20 :=
      ((ENNReal.ofReal_lt_ofReal_iff hT_pos).2 ht.2).trans hT_lt
    exact ((hmom_t t ht.1 ht_bar).2.2.1.2).trans (m2Barrier_mono hB0 hM2_pos ht.2.le hT_lt)
  have h4_bdd_T : BddAbove (globalMoment lam 4 '' Ico 0 T) := by
    refine ⟨globalMoment (fun _ ↦ lam0) 4 0 * Real.exp (7 * B * T * C2_T), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht_bar : ENNReal.ofReal t < preGelThreshold B M20 :=
      ((ENNReal.ofReal_lt_ofReal_iff hT_pos).2 ht.2).trans hT_lt
    have h4t := (hM4_fatou_t t ht.1 ht_bar).2
    refine h4t.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (globalMoment_nonneg fun k y ↦ h0 k y))
    have hbar_le : m2Barrier B M20 t ≤ C2_T := m2Barrier_mono hB0 hM2_pos ht.2.le hT_lt
    have hbar_nn : 0 ≤ m2Barrier B M20 t := m2Barrier_nonneg hB0 hM2_pos ht_bar
    have h7B : 0 ≤ 7 * B := by positivity
    calc 7 * B * t * m2Barrier B M20 t
        = 7 * B * (t * m2Barrier B M20 t) := by ring
      _ ≤ 7 * B * (T * C2_T) := by gcongr; exact ht.2.le
      _ = 7 * B * T * C2_T := by ring
  have hmaj_T : ∀ t ∈ Ico 0 T, ∀ x : S,
      localMoment lam 2 x t ≤ localMoment (fun _ ↦ lam0) 2 x 0 * Real.exp (B * T * C2_T) := by
    intro t ht x
    have ht_bar : ENNReal.ofReal t < preGelThreshold B M20 :=
      ((ENNReal.ofReal_lt_ofReal_iff hT_pos).2 ht.2).trans hT_lt
    refine ((hmom_t t ht.1 ht_bar).2.2.2 x).2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (localMoment_nonneg fun k ↦ h0 k x))
    have hint : (∫ s in (0 : ℝ)..t, globalMoment lam 2 s) ≤ t * C2_T :=
      integral_globalMoment_two_le hG hsolT hIC1_lam ht.1 ht.2
        (fun s hs ↦ (hmom_t s hs.1
          (((ENNReal.ofReal_lt_ofReal_iff hT_pos).2 (hs.2.trans_lt ht.2)).trans hT_lt)).2.2.1.1)
        (fun s hs ↦ hM2_le_T s ⟨hs.1, hs.2.trans_lt ht.2⟩)
    calc B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s
        ≤ B * (t * C2_T) := mul_le_mul_of_nonneg_left hint hB0
      _ ≤ B * (T * C2_T) := by gcongr; exact ht.2.le
      _ = B * T * C2_T := by ring
  have hM2_sum0 : Summable fun x : S ↦ localMoment (fun _ ↦ lam0) 2 x 0 :=
    ((globalMomentENN_lt_top_iff h0).1 hM2_glob).2
  refine ⟨hasUniformFirstMomentControl_of_momentFour hsolT hG hIC1_lam h4_fin_T h4_bdd_T,
    hasUniformSecondMomentControl_of_momentFour hsolT hG h4_fin_T h4_bdd_T
      ⟨fun x ↦ localMoment (fun _ ↦ lam0) 2 x 0 * Real.exp (B * T * C2_T),
        hM2_sum0.mul_right _, hmaj_T⟩,
    hasSizeSeriesUniformControl_of_momentFour hsolT hG h4_fin_T
      (fun T₀ hT₀ ↦ h4_bdd_T.mono (Set.image_mono (Icc_subset_Ico_right hT₀.2)))
      fun T₀ hT₀ ↦ ⟨fun x ↦ localMoment (fun _ ↦ lam0) 2 x 0 * Real.exp (B * T * C2_T),
        hM2_sum0.mul_right _, fun t ht x ↦ hmaj_T t ⟨ht.1, ht.2.trans_lt hT₀.2⟩ x⟩⟩

end SpatialSubseq

end Coagulation
