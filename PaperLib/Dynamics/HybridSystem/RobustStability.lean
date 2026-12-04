module

public import PaperLib.Dynamics.HybridSystem.Caratheodory

import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Graphical Prefix Compactness and Semiglobal Practical Robust $\mathcal{KL}$-Stability

Graphical prefix compactness and semiglobal practical robust $\mathcal{KL}$-stability for hybrid
inclusions:

1. **Graphical prefix compactness**:
   `Dynamics.HybridInclusion.exists_subseq_prefix_caratheodoryLimit` extracts a Carathéodory limit
   solution on a compact hybrid prefix from uniformly bounded $\rho_n$-perturbed Carathéodory
   solutions with $\rho_n \to 0$ via finite-slice rescaling, Arzelà–Ascoli subsequence extraction,
   and convex set-averaging under `SatisfiesBasicConditions`.
2. **Semiglobal practical robust $\mathcal{KL}$-stability**:
   `Dynamics.HybridInclusion.robust_kl_bound_of_basin_enlarge` proves that on any open subset
   $B \subseteq E$ carrying a proper indicator $\omega$ of $A$ on $B$, nominal Carathéodory
   $\mathcal{KL}$-stability on $B$ under `SatisfiesBasicConditions` implies semiglobal practical
   $\mathcal{KL}$-stability for $\mathcal{H}_\delta$: for every compact $K \subseteq B$ and every
   $\kappa > 0$, there exists $\delta > 0$ such that all Carathéodory solutions of
   `H.enlarge δ` starting in $K$ remain in $B$ and satisfy
   $\omega(\varphi(t, j)) \le \beta(\omega(\varphi(0, 0)), t + j) + \kappa$.
3. **State-dependent, global, and deterministic corollaries**:
   `Dynamics.HybridInclusion.robust_kl_bound_of_enlargeState` and
   `Dynamics.HybridInclusion.robust_kl_bound_of_scaled_continuous` extend practical robustness to
   state-dependent enlargements `H.enlargeState ρ`, while
   `Dynamics.HybridInclusion.exists_pos_delta_enlarge_kl_bound_univ`,
   `Dynamics.HybridInclusion.exists_pos_delta_enlarge_infDist_kl_bound`, and
   `Dynamics.HybridInclusion.exists_pos_delta_enlarge_infDist_kl_bound_ofDeterministic` specialize
   to global Euclidean distance bounds from `IsCaratheodoryUGpAS` and classical `IsUGpAS`.

## Main declarations

- `Dynamics.HybridInclusion.exists_subseq_prefix_caratheodoryLimit`
- `Dynamics.HybridInclusion.robust_kl_bound_of_basin_enlarge`
- `Dynamics.HybridInclusion.robust_kl_bound_of_enlargeState`
- `Dynamics.HybridInclusion.robust_kl_bound_of_scaled_continuous`
- `Dynamics.HybridInclusion.exists_pos_delta_enlarge_kl_bound_univ`
- `Dynamics.HybridInclusion.exists_pos_delta_enlarge_infDist_kl_bound`
- `Dynamics.HybridInclusion.exists_pos_delta_enlarge_infDist_kl_bound_ofDeterministic`
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction NNReal Pointwise Topology

namespace Dynamics

open PaperLib.Dynamics

namespace HybridInclusion

section GraphicalCompactnessAndRobustKL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Arzelà–Ascoli subsequence extraction on `[0, 1]` for uniformly bounded, uniformly Lipschitz
curves in a metric space. -/
private lemma exists_subseq_unif_Icc01 {M : ℝ≥0} {K : Set E} (hK : IsCompact K)
    {γn : ℕ → ℝ → E} (hmem : ∀ n, ∀ s ∈ Set.Icc (0 : ℝ) 1, γn n s ∈ K)
    (hlip : ∀ n, LipschitzOnWith M (γn n) (Set.Icc (0 : ℝ) 1)) :
    ∃ (sub : ℕ → ℕ) (γ : ℝ → E), StrictMono sub ∧ LipschitzOnWith M γ (Set.Icc (0 : ℝ) 1) ∧
      TendstoUniformlyOn (fun k ↦ γn (sub k)) γ atTop (Set.Icc (0 : ℝ) 1) := by
  classical
  let f : ℕ → (Set.Icc (0 : ℝ) 1) →ᵇ E := fun n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ γn n t.1, (hlip n).continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have heq : Equicontinuous (fun (p : Set.range f) (t : Set.Icc (0 : ℝ) 1) ↦ p.1 t) := by
    intro t; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / ((M : ℝ) + 1), by positivity, fun s hst ⟨_, n, rfl⟩ ↦ ?_⟩
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hlip n)) t.1 t.2 s.1 s.2
    have hpos : 0 < (M : ℝ) + 1 := by positivity
    rw [dist_comm] at hst
    exact h1.trans_lt <| (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt <|
      (mul_lt_mul_of_pos_left hst hpos).trans_eq (by field_simp [hpos.ne'])
  have hcomp : IsCompact (closure (Set.range f)) :=
    BoundedContinuousFunction.arzela_ascoli K hK (Set.range f)
      (by rintro _ t ⟨n, rfl⟩; exact hmem n t.1 t.2) heq
  obtain ⟨f_lim, _, sub, hsub, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  let γ : ℝ → E := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then f_lim ⟨t, ht⟩ else 0
  have hunif : TendstoUniformlyOn (fun k ↦ γn (sub k)) γ atTop (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    have hdist : dist (f (sub k) ⟨t, ht⟩) (f_lim ⟨t, ht⟩) < ε :=
      (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hN k hk)
    rw [dist_comm] at hdist
    simpa only [γ, dite_eq_left ht, f, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk] using hdist
  have hγ_lip : LipschitzOnWith M γ (Set.Icc (0 : ℝ) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    exact le_of_tendsto ((hunif.tendsto_at hs).dist (hunif.tendsto_at ht))
      (Eventually.of_forall fun k ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hlip (sub k))) s hs t ht)
  exact ⟨sub, γ, hsub, hγ_lip, hunif⟩

omit [NormedSpace ℝ E] in
/-- Finite-tuple simultaneous subsequence extraction for jump times `τ_n(0..J+1)` in `[0, T]` and
rescaled slice curves `ψ_n(j, ·)` on `[0, 1]` for `j ≤ J`. -/
private lemma exists_subseq_times_and_slices {J : ℕ} {T : ℝ} {M : ℝ≥0}
    {K : Set E} (hK : IsCompact K) {τn : ℕ → ℕ → ℝ} {ψn : ℕ → ℕ → ℝ → E}
    (hτ_mem : ∀ n, ∀ j ≤ J + 1, τn n j ∈ Set.Icc (0 : ℝ) T)
    (hψ_mem : ∀ n, ∀ j ≤ J, ∀ s ∈ Set.Icc (0 : ℝ) 1, ψn n j s ∈ K)
    (hψ_lip : ∀ n, ∀ j ≤ J, LipschitzOnWith M (ψn n j) (Set.Icc (0 : ℝ) 1)) :
    ∃ (sub : ℕ → ℕ) (τ : ℕ → ℝ) (ψ : ℕ → ℝ → E), StrictMono sub ∧
      (∀ j ≤ J + 1, Tendsto (fun k ↦ τn (sub k) j) atTop (𝓝 (τ j))) ∧
      (∀ j ≤ J, LipschitzOnWith M (ψ j) (Set.Icc (0 : ℝ) 1) ∧
        TendstoUniformlyOn (fun k ↦ ψn (sub k) j) (ψ j) atTop (Set.Icc (0 : ℝ) 1)) := by
  have hunif_sub : ∀ {fn : ℕ → ℝ → E} {f : ℝ → E} {sub : ℕ → ℕ},
      TendstoUniformlyOn fn f atTop (Set.Icc (0 : ℝ) 1) → StrictMono sub →
      TendstoUniformlyOn (fun k ↦ fn (sub k)) f atTop (Set.Icc (0 : ℝ) 1) := by
    intro fn f sub h hsub
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε; exact (hsub.tendsto_atTop.eventually (h ε hε))
  have htimes : ∀ m : ℕ, m ≤ J + 1 →
      ∃ (sub : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono sub ∧
        ∀ j ≤ m, Tendsto (fun k ↦ τn (sub k) j) atTop (𝓝 (τ j)) := by
    intro m; induction m with
    | zero =>
      intro _
      obtain ⟨t0, _, sub, hsub, hlim⟩ := isCompact_Icc.tendsto_subseq fun n ↦ hτ_mem n 0 (by omega)
      exact ⟨sub, fun _ ↦ t0, hsub, fun j hj ↦ by
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; exact hlim⟩
    | succ m ih =>
      intro hm
      obtain ⟨sub₁, τ₁, hsub₁, hlim₁⟩ := ih (by omega)
      obtain ⟨tm, _, sub₂, hsub₂, hlim₂⟩ :=
        isCompact_Icc.tendsto_subseq fun k ↦ hτ_mem (sub₁ k) (m + 1) hm
      refine ⟨sub₁ ∘ sub₂, fun j ↦ if j = m + 1 then tm else τ₁ j, hsub₁.comp hsub₂, fun j hj ↦ ?_⟩
      by_cases hjm : j = m + 1
      · subst hjm; simpa [Function.comp_def] using hlim₂
      · simpa [hjm, Function.comp_def] using (hlim₁ j (by omega)).comp hsub₂.tendsto_atTop
  obtain ⟨sub₀, τ, hsub₀, hτ_lim⟩ := htimes (J + 1) le_rfl
  have hslices : ∀ m : ℕ, m ≤ J →
      ∃ (sub : ℕ → ℕ) (ψ : ℕ → ℝ → E), StrictMono sub ∧
        ∀ j ≤ m, LipschitzOnWith M (ψ j) (Set.Icc (0 : ℝ) 1) ∧
          TendstoUniformlyOn (fun k ↦ ψn (sub₀ (sub k)) j) (ψ j) atTop (Set.Icc (0 : ℝ) 1) := by
    intro m; induction m with
    | zero =>
      intro _
      obtain ⟨sub, γ, hsub, hlip, hunif⟩ := exists_subseq_unif_Icc01 hK
        (fun n s hs ↦ hψ_mem (sub₀ n) 0 (Nat.zero_le J) s hs)
        (fun n ↦ hψ_lip (sub₀ n) 0 (Nat.zero_le J))
      exact ⟨sub, fun _ ↦ γ, hsub, fun j hj ↦ by
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; exact ⟨hlip, hunif⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨sub₁, ψ₁, hsub₁, hlim₁⟩ := ih (by omega)
      obtain ⟨sub₂, γ, hsub₂, hlip₂, hunif₂⟩ := exists_subseq_unif_Icc01 hK
        (fun n s hs ↦ hψ_mem (sub₀ (sub₁ n)) (m + 1) hm s hs)
        (fun n ↦ hψ_lip (sub₀ (sub₁ n)) (m + 1) hm)
      refine ⟨sub₁ ∘ sub₂, fun j ↦ if j = m + 1 then γ else ψ₁ j, hsub₁.comp hsub₂, fun j hj ↦ ?_⟩
      by_cases hjm : j = m + 1
      · subst hjm; simpa [Function.comp_def] using ⟨hlip₂, hunif₂⟩
      · simpa [hjm, Function.comp_def] using ⟨(hlim₁ j (by omega)).1,
          hunif_sub (hlim₁ j (by omega)).2 hsub₂⟩
  obtain ⟨sub₁, ψ, hsub₁, hψ_lim⟩ := hslices J le_rfl
  exact ⟨sub₀ ∘ sub₁, τ, ψ, hsub₀.comp hsub₁,
    fun j hj ↦ (hτ_lim j hj).comp hsub₁.tendsto_atTop, hψ_lim⟩

/-- **Graphical Prefix Compactness**: given a hybrid inclusion `H` satisfying
`SatisfiesBasicConditions` on a finite-dimensional real normed space `E`, a compact set `K ⊆ E`,
perturbation radii `ρ_n → 0` with `0 ≤ ρ_n`, and Carathéodory solutions `(E_n, φ_n)` of
`H.enlarge (ρ_n)` taking values in `K` on prefixes anchored at `(T_n, J_n) ∈ E_n` with
`T_n ≤ T_max` and `J_n ≤ J_max`, there exist a strictly increasing subsequence `sub`, an anchor
`(T, J)` with `J_n = J` along `sub` and `T_n → T`, a truncation schedule `τ`, and a Carathéodory
solution `(E_lim, φ_lim)` of `H` on the compact prefix `E_lim = ⋃ j ≤ J, [τ j, τ (j + 1)] × {j}`
such that:
- `φ_n(0, 0) → φ_lim(0, 0)`,
- `φ_n(T_n, J) → φ_lim(T, J)`, and
- `∀ p ∈ E_lim, φ_lim p ∈ K`. -/
theorem exists_subseq_prefix_caratheodoryLimit [FiniteDimensional ℝ E] {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions) {K : Set E} (hK : IsCompact K)
    {ρn : ℕ → ℝ} (hρ_nn : ∀ n, 0 ≤ ρn n) (hρ_lim : Tendsto ρn atTop (𝓝 0))
    {En : ℕ → Set (ℝ × ℕ)} {φn : ℕ → ℝ × ℕ → E}
    (hsol : ∀ n, (H.enlarge (ρn n)).IsCaratheodorySolution (En n) (φn n))
    {Tn : ℕ → ℝ} {Jn : ℕ → ℕ} {Tmax : ℝ} {Jmax : ℕ}
    (hanchor : ∀ n, (Tn n, Jn n) ∈ En n)
    (hT_le : ∀ n, Tn n ≤ Tmax) (hJ_le : ∀ n, Jn n ≤ Jmax)
    (hK_mem : ∀ n, ∀ p ∈ En n, p.1 ≤ Tn n → p.2 ≤ Jn n → φn n p ∈ K) :
    ∃ (sub : ℕ → ℕ) (T : ℝ) (J : ℕ) (τ : ℕ → ℝ) (E_lim : Set (ℝ × ℕ)) (φ_lim : ℝ × ℕ → E),
      StrictMono sub ∧
      (∀ k, Jn (sub k) = J) ∧
      Tendsto (fun k ↦ Tn (sub k)) atTop (𝓝 T) ∧
      H.IsCaratheodorySolution E_lim φ_lim ∧
      (0, 0) ∈ E_lim ∧ (T, J) ∈ E_lim ∧
      E_lim = ⋃ j ≤ J, Set.Icc (τ j) (τ (j + 1)) ×ˢ {j} ∧
      τ 0 = 0 ∧ τ (J + 1) = T ∧ (∀ j ≤ J, τ j ≤ τ (j + 1)) ∧
      (∀ p ∈ E_lim, φ_lim p ∈ K) ∧
      Tendsto (fun k ↦ φn (sub k) (0, 0)) atTop (𝓝 (φ_lim (0, 0))) ∧
      Tendsto (fun k ↦ φn (sub k) (Tn (sub k), J)) atTop (𝓝 (φ_lim (T, J))) := by
  classical
  obtain ⟨Jf, hinf_f⟩ := Finite.exists_infinite_fiber
    (fun n : ℕ ↦ (⟨Jn n, Nat.lt_succ_of_le (hJ_le n)⟩ : Fin (Jmax + 1)))
  let J : ℕ := Jf.1
  have hinf_set : ((fun n : ℕ ↦ (⟨Jn n, Nat.lt_succ_of_le (hJ_le n)⟩ : Fin (Jmax + 1))) ⁻¹'
      {Jf}).Infinite := Set.infinite_coe_iff.mp hinf_f
  have hinf : ∀ m : ℕ, ∃ n > m, Jn n = J := fun m ↦ by
    obtain ⟨n, hn, hgt⟩ := hinf_set.exists_gt m
    exact ⟨n, hgt, congrArg Fin.val hn⟩
  let subJ : ℕ → ℕ :=
    Nat.rec (Classical.choose (hinf 0)) (fun _ prev ↦ Classical.choose (hinf prev))
  have hsubJ_mono : StrictMono subJ :=
    strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hinf (subJ n))).1
  have hsubJ_eq : ∀ n, Jn (subJ n) = J := fun n ↦ by
    induction n with
    | zero => exact (Classical.choose_spec (hinf 0)).2
    | succ n _ => exact (Classical.choose_spec (hinf (subJ n))).2
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hρ_lim.comp hsubJ_mono.tendsto_atTop) 1 zero_lt_one
  let sub₀ : ℕ → ℕ := fun n ↦ subJ (n + N₀)
  have hsub₀_mono : StrictMono sub₀ :=
    hsubJ_mono.comp (strictMono_nat_of_lt_succ fun n ↦ by omega)
  have hρ_le1 : ∀ n, ρn (sub₀ n) ≤ 1 := fun n ↦ by
    have h1 := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    change dist (ρn (sub₀ n)) 0 < 1 at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ_nn _)] at h1; exact h1.le
  have hJ_const : ∀ n, Jn (sub₀ n) = J := fun n ↦ hsubJ_eq (n + N₀)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_on_compact_of_isLocallyBoundedOn
    hH.isLocallyBoundedSetValuedOn_flowMap hH.isClosed_flowSet hK.cthickening
  have hTmax_nn : 0 ≤ Tmax := ((hsol (sub₀ 0)).isHybridTimeDomain.nonneg_of_mem
    (hanchor (sub₀ 0))).trans (hT_le (sub₀ 0))
  have htrunc_ex : ∀ n, ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ τ (J + 1) = Tn (sub₀ n) ∧
      (∀ j ≤ J, τ j ≤ τ (j + 1)) ∧
      En (sub₀ n) ∩ (Set.Icc 0 (Tn (sub₀ n)) ×ˢ Set.Iic J) =
        ⋃ j ≤ J, Set.Icc (τ j) (τ (j + 1)) ×ˢ {j} := fun n ↦ by
    have ha := hanchor (sub₀ n); rw [hJ_const n] at ha
    exact (hsol (sub₀ n)).isHybridTimeDomain.exists_truncation_of_mem ha
  choose τn hτn0 hτn_end hτn_step hτn_eq using htrunc_ex
  have hτn_mono : ∀ n ⦃a b : ℕ⦄, a ≤ b → b ≤ J + 1 → τn n a ≤ τn n b := fun n a b hab hb ↦ by
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      exact (ih (Nat.le_of_succ_le hb)).trans (hτn_step n m (Nat.le_of_succ_le_succ hb))
  have hτn_mem : ∀ n, ∀ j ≤ J + 1, τn n j ∈ Set.Icc (0 : ℝ) Tmax := fun n j hj ↦
    ⟨hτn0 n ▸ hτn_mono n (Nat.zero_le j) hj,
      (hτn_mono n hj le_rfl).trans ((hτn_end n).le.trans (hT_le (sub₀ n)))⟩
  have hmem_En : ∀ n, ∀ j ≤ J, ∀ t ∈ Set.Icc (τn n j) (τn n (j + 1)), (t, j) ∈ En (sub₀ n) := by
    intro n j hj t ht
    have h1 : (t, j) ∈ ⋃ q ≤ J, Set.Icc (τn n q) (τn n (q + 1)) ×ˢ {q} :=
      Set.mem_iUnion₂.mpr ⟨j, hj, ht, rfl⟩
    rw [← hτn_eq n] at h1; exact h1.1
  have hK_slice : ∀ n, ∀ j ≤ J, ∀ t ∈ Set.Icc (τn n j) (τn n (j + 1)),
      φn (sub₀ n) (t, j) ∈ K := by
    intro n j hj t ht
    have ht_le : t ≤ Tn (sub₀ n) :=
      ht.2.trans ((hτn_mono n (Nat.succ_le_succ hj) le_rfl).trans_eq (hτn_end n))
    exact hK_mem (sub₀ n) (t, j) (hmem_En n j hj t ht) ht_le (by rw [hJ_const n]; exact hj)
  have hvel_bd : ∀ n, ∀ x ∈ K, ∀ v ∈ (H.enlarge (ρn (sub₀ n))).flowMap x, ‖v‖ ≤ M₀ + 1 := by
    intro n x hx v hv
    rcases hv with ⟨u, hu_cl, w, hw_ball, rfl⟩
    have hu_norm : ‖u‖ ≤ M₀ := by
      have hsub : ⋃ y ∈ H.flowSet ∩ Metric.closedBall x (ρn (sub₀ n)), H.flowMap y ⊆
          Metric.closedBall (0 : E) M₀ := by
        intro q hq; obtain ⟨y, ⟨hyC, hyx⟩, hqy⟩ := Set.mem_iUnion₂.mp hq
        have hyK1 : y ∈ Metric.cthickening 1 K :=
          Metric.mem_cthickening_of_dist_le y x 1 K hx
            ((Metric.mem_closedBall.mp hyx).trans (hρ_le1 n))
        simpa [Metric.mem_closedBall, dist_zero_right] using hM₀ y ⟨hyK1, hyC⟩ q hqy
      have hcl_u := closure_minimal
        ((convex_closedBall (0 : E) M₀).convexHull_subset_iff.mpr hsub)
        Metric.isClosed_closedBall hu_cl
      simpa [Metric.mem_closedBall, dist_zero_right] using hcl_u
    have hw_norm : ‖w‖ ≤ 1 := by
      have h1 : ‖w‖ ≤ ρn (sub₀ n) :=
        by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
      exact h1.trans (hρ_le1 n)
    exact (norm_add_le u w).trans (add_le_add hu_norm hw_norm)
  set Lvel : ℝ := M₀ + 1
  have hLvel_nn : 0 ≤ Lvel := by dsimp [Lvel]; linarith
  have hslice_lip : ∀ n, ∀ j ≤ J, ∀ a b : ℝ,
      a ∈ Set.Icc (τn n j) (τn n (j + 1)) → b ∈ Set.Icc (τn n j) (τn n (j + 1)) →
      dist (φn (sub₀ n) (a, j)) (φn (sub₀ n) (b, j)) ≤ Lvel * |a - b| := by
    intro n j hj a b ha hb
    wlog hab : a ≤ b generalizing a b
    · rw [dist_comm, abs_sub_comm]; exact this b a hb ha (le_of_not_ge hab)
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hsub_ab : Set.Icc a b ⊆ hybridTimeSlice (En (sub₀ n)) j := fun t ht ↦
        hmem_En n j hj t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      obtain ⟨v, hv_int, hv_rep⟩ := (hsol (sub₀ n)).isAbsolutelyContinuousOn hlt.le hsub_ab
      have hne_j : (hybridTimeSlice (En (sub₀ n)) j).Nontrivial :=
        ⟨a, hsub_ab ⟨le_rfl, hlt.le⟩, b, hsub_ab ⟨hlt.le, le_rfl⟩, hlt.ne⟩
      have hIoo_sub : Set.Ioo a b ⊆ interior (hybridTimeSlice (En (sub₀ n)) j) :=
        (interior_Icc (a := a) (b := b)) ▸ interior_mono hsub_ab
      have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hlt.le hv_int hv_rep
      have hae_f := ae_restrict_of_ae_restrict_of_subset hIoo_sub
        ((hsol (sub₀ n)).ae_deriv_mem_flowMap hne_j)
      have hae_v : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → ‖v t‖ ≤ Lvel := by
        have hae_Ioo : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), ‖v t‖ ≤ Lvel := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self hae_d,
            hae_f, ae_restrict_mem isOpen_Ioo.measurableSet] with t hdt hft ht_oo
          rw [← hdt.deriv]
          exact hvel_bd n (φn (sub₀ n) (t, j))
            (hK_slice n j hj t ⟨ha.1.trans ht_oo.1.le, ht_oo.2.le.trans hb.2⟩) _ hft
        rw [ae_restrict_iff' isOpen_Ioo.measurableSet] at hae_Ioo
        have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [hae_Ioo, hne_b] with t ht htb hmem
        rw [Set.uIoc_of_le hlt.le] at hmem
        exact ht ⟨hmem.1, hmem.2.lt_of_ne htb⟩
      have hdiff : φn (sub₀ n) (b, j) - φn (sub₀ n) (a, j) = ∫ t in a..b, v t := by
        have h1 := hv_rep b ⟨hlt.le, le_rfl⟩; dsimp only at h1; rw [h1, add_sub_cancel_left]
      rw [dist_comm, dist_eq_norm, hdiff, abs_sub_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_v
  let ψn : ℕ → ℕ → ℝ → E := fun n j s ↦
    φn (sub₀ n) ((1 - s) * τn n j + s * τn n (j + 1), j)
  let Mres : ℝ≥0 := ⟨Lvel * Tmax, mul_nonneg hLvel_nn hTmax_nn⟩
  have hψ_mem : ∀ n, ∀ j ≤ J, ∀ s ∈ Set.Icc (0 : ℝ) 1, ψn n j s ∈ K := fun n j hj s hs ↦
    hK_slice n j hj _ ⟨by nlinarith [hτn_step n j hj, hs.1, hs.2],
      by nlinarith [hτn_step n j hj, hs.1, hs.2]⟩
  have hψ_lip : ∀ n, ∀ j ≤ J, LipschitzOnWith Mres (ψn n j) (Set.Icc (0 : ℝ) 1) := by
    intro n j hj
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun s₁ hs₁ s₂ hs₂ ↦ ?_
    have hpt1 : (1 - s₁) * τn n j + s₁ * τn n (j + 1) ∈ Set.Icc (τn n j) (τn n (j + 1)) :=
      ⟨by nlinarith [hτn_step n j hj, hs₁.1, hs₁.2],
        by nlinarith [hτn_step n j hj, hs₁.1, hs₁.2]⟩
    have hpt2 : (1 - s₂) * τn n j + s₂ * τn n (j + 1) ∈ Set.Icc (τn n j) (τn n (j + 1)) :=
      ⟨by nlinarith [hτn_step n j hj, hs₂.1, hs₂.2],
        by nlinarith [hτn_step n j hj, hs₂.1, hs₂.2]⟩
    have h1 := hslice_lip n j hj _ _ hpt1 hpt2
    have hsub_eq : ((1 - s₁) * τn n j + s₁ * τn n (j + 1)) -
        ((1 - s₂) * τn n j + s₂ * τn n (j + 1)) =
        (s₁ - s₂) * (τn n (j + 1) - τn n j) := by ring
    rw [hsub_eq, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hτn_step n j hj))] at h1
    have hlen_le : τn n (j + 1) - τn n j ≤ Tmax := by
      linarith [(hτn_mem n (j + 1) (Nat.succ_le_succ hj)).2, (hτn_mem n j (by omega)).1]
    calc dist (ψn n j s₁) (ψn n j s₂)
        ≤ Lvel * (|s₁ - s₂| * (τn n (j + 1) - τn n j)) := h1
      _ ≤ Lvel * (|s₁ - s₂| * Tmax) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen_le (abs_nonneg _)) hLvel_nn
      _ = (Mres : ℝ) * dist s₁ s₂ := by
          change Lvel * (|s₁ - s₂| * Tmax) = (Lvel * Tmax) * dist s₁ s₂
          rw [Real.dist_eq]; ring
  obtain ⟨sub₁, τ, ψ, hsub₁_mono, hτ_lim, hψ_lim⟩ :=
    exists_subseq_times_and_slices hK hτn_mem hψ_mem hψ_lip
  let sub : ℕ → ℕ := sub₀ ∘ sub₁
  have hsub_mono : StrictMono sub := hsub₀_mono.comp hsub₁_mono
  have hτ0 : τ 0 = 0 := tendsto_nhds_unique (hτ_lim 0 (Nat.zero_le _))
    (by simp [hτn0])
  have hτ_step : ∀ j ≤ J, τ j ≤ τ (j + 1) := fun j hj ↦
    le_of_tendsto_of_tendsto (hτ_lim j (by omega)) (hτ_lim (j + 1) (Nat.succ_le_succ hj))
      (Eventually.of_forall fun k ↦ hτn_step (sub₁ k) j hj)
  have hτ_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ J + 1 → τ a ≤ τ b := fun a b hab hb ↦ by
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      exact (ih (Nat.le_of_succ_le hb)).trans (hτ_step m (Nat.le_of_succ_le_succ hb))
  set T : ℝ := τ (J + 1)
  have hT_lim : Tendsto (fun k ↦ Tn (sub k)) atTop (𝓝 T) := by
    simpa [sub, hτn_end] using hτ_lim (J + 1) le_rfl
  let E_lim : Set (ℝ × ℕ) := ⋃ j ≤ J, Set.Icc (τ j) (τ (j + 1)) ×ˢ {j}
  let φ_lim : ℝ × ℕ → E := fun p ↦
    if hlen : τ p.2 < τ (p.2 + 1) then
      ψ p.2 ((p.1 - τ p.2) / (τ (p.2 + 1) - τ p.2))
    else ψ p.2 0
  have hE_htd : IsHybridTimeDomain E_lim := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨t, j⟩ hp; obtain ⟨m, _, ht, hmj⟩ := Set.mem_iUnion₂.mp hp
      have hmj' : j = m := Set.mem_singleton_iff.mp hmj; subst hmj'
      exact (hτ0 ▸ hτ_mono (Nat.zero_le j) (by omega)).trans ht.1
    · intro p q hp hq hpq
      obtain ⟨m₁, hm₁J, hp_Icc, hm₁p⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨m₂, hm₂J, hq_Icc, hm₂q⟩ := Set.mem_iUnion₂.mp hq
      have hp2 : p.2 = m₁ := Set.mem_singleton_iff.mp hm₁p
      have hq2 : q.2 = m₂ := Set.mem_singleton_iff.mp hm₂q
      exact hp_Icc.2.trans ((hτ_mono (Nat.succ_le_of_lt (by omega)) (by omega)).trans hq_Icc.1)
    · rintro T' J' hTJ'
      obtain ⟨m, hmJ, hT'_Icc, hmJ'⟩ := Set.mem_iUnion₂.mp hTJ'
      have h1 : J' = m := Set.mem_singleton_iff.mp hmJ'; subst h1
      let σ : ℕ → ℝ := fun k ↦ if k ≤ J' then τ k else T'
      refine ⟨σ, by simp [σ, hτ0], by simp [σ], fun k hk ↦ ?_, ?_⟩
      · rcases lt_or_eq_of_le hk with hlt | rfl
        · simp only [σ, hk, Nat.succ_le_of_lt hlt, ↓reduceIte]; exact hτ_step k (by omega)
        · simp only [σ, le_rfl, show ¬ k + 1 ≤ k by omega, ↓reduceIte]; exact hT'_Icc.1
      · ext ⟨t, j⟩; simp only [E_lim, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_Iic,
          Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
        constructor
        · rintro ⟨⟨q, _, ⟨ht1, ht2⟩, rfl⟩, ⟨_, htT'⟩, hjJ'⟩
          refine ⟨j, hjJ', ⟨by simp [σ, hjJ', ht1], ?_⟩, rfl⟩
          rcases lt_or_eq_of_le hjJ' with hlt | rfl
          · simp only [σ, Nat.succ_le_of_lt hlt, ↓reduceIte]; exact ht2
          · simp only [σ, show ¬ j + 1 ≤ j by omega, ↓reduceIte]; exact htT'
        · rintro ⟨q, hqJ', ⟨ht1, ht2⟩, rfl⟩
          simp only [σ, hqJ', ↓reduceIte] at ht1
          have ht0 : 0 ≤ t := (hτ0 ▸ hτ_mono (Nat.zero_le j) (by omega)).trans ht1
          rcases lt_or_eq_of_le hqJ' with hlt | rfl
          · simp only [σ, Nat.succ_le_of_lt hlt, ↓reduceIte] at ht2
            exact ⟨⟨j, hlt.le.trans hmJ, ⟨ht1, ht2⟩, rfl⟩,
              ⟨ht0, ht2.trans ((hτ_mono (Nat.succ_le_of_lt hlt) (by omega)).trans hT'_Icc.1)⟩,
              hqJ'⟩
          · simp only [σ, show ¬ j + 1 ≤ j by omega, ↓reduceIte] at ht2
            exact ⟨⟨j, hmJ, ⟨ht1, ht2.trans hT'_Icc.2⟩, rfl⟩, ⟨ht0, ht2⟩, le_rfl⟩
  have hslice_Elim : ∀ j ≤ J, hybridTimeSlice E_lim j = Set.Icc (τ j) (τ (j + 1)) := by
    intro j hj; ext t; simp only [mem_hybridTimeSlice_iff, E_lim, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff, exists_prop]
    exact ⟨by rintro ⟨m, _, ht, rfl⟩; exact ht, fun ht ↦ ⟨j, hj, ht, rfl⟩⟩
  have hslice_Elim_gt : ∀ j, J < j → hybridTimeSlice E_lim j = ∅ := by
    intro j hj; ext t; simp only [mem_hybridTimeSlice_iff, E_lim, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff, exists_prop, Set.mem_empty_iff_false, iff_false]
    rintro ⟨m, hmJ, _, rfl⟩; omega
  have hψ_const_of_eq : ∀ j ≤ J, τ j = τ (j + 1) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ j s = ψ j 0 := by
    intro j hj heq s hs
    have hdist : Tendsto (fun k ↦ dist (ψn (sub₁ k) j s) (ψn (sub₁ k) j 0)) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun k ↦ Lvel * (τn (sub₁ k) (j + 1) - τn (sub₁ k) j))
        (fun _ ↦ dist_nonneg) (fun k ↦ ?_) ?_
      · have hpt1 : (1 - s) * τn (sub₁ k) j + s * τn (sub₁ k) (j + 1) ∈
            Set.Icc (τn (sub₁ k) j) (τn (sub₁ k) (j + 1)) :=
          ⟨by nlinarith [hτn_step (sub₁ k) j hj, hs.1, hs.2],
            by nlinarith [hτn_step (sub₁ k) j hj, hs.1, hs.2]⟩
        have hpt0 : τn (sub₁ k) j ∈ Set.Icc (τn (sub₁ k) j) (τn (sub₁ k) (j + 1)) :=
          ⟨le_rfl, hτn_step (sub₁ k) j hj⟩
        have h1 := hslice_lip (sub₁ k) j hj _ _ hpt1 hpt0
        have hdiff_eq : ((1 - s) * τn (sub₁ k) j + s * τn (sub₁ k) (j + 1)) - τn (sub₁ k) j =
            s * (τn (sub₁ k) (j + 1) - τn (sub₁ k) j) := by ring
        have hψ0 : ψn (sub₁ k) j 0 = φn (sub₀ (sub₁ k)) (τn (sub₁ k) j, j) := by simp [ψn]
        rw [hψ0]
        refine h1.trans ?_
        rw [hdiff_eq, abs_mul, abs_of_nonneg hs.1,
          abs_of_nonneg (sub_nonneg.mpr (hτn_step (sub₁ k) j hj))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (sub_nonneg.mpr (hτn_step (sub₁ k) j hj)) hs.2) hLvel_nn
      · have hzero : Tendsto (fun k ↦ Lvel * (τn (sub₁ k) (j + 1) - τn (sub₁ k) j))
            atTop (𝓝 (Lvel * (τ (j + 1) - τ j))) :=
          ((hτ_lim (j + 1) (Nat.succ_le_succ hj)).sub (hτ_lim j (by omega))).const_mul Lvel
        simpa [heq] using hzero
    exact dist_eq_zero.mp (tendsto_nhds_unique
      (((hψ_lim j hj).2.tendsto_at hs).dist ((hψ_lim j hj).2.tendsto_at ⟨le_rfl, zero_le_one⟩))
      hdist)
  have hφ_left : ∀ j ≤ J, φ_lim (τ j, j) = ψ j 0 := fun j _ ↦ by
    dsimp [φ_lim]; split_ifs with hlt <;> simp
  have hφ_right : ∀ j ≤ J, φ_lim (τ (j + 1), j) = ψ j 1 := fun j hj ↦ by
    dsimp [φ_lim]; split_ifs with hlt
    · rw [div_self (sub_ne_zero.mpr hlt.ne')]
    · exact (hψ_const_of_eq j hj (le_antisymm (hτ_step j hj) (not_lt.mp hlt)) 1
        ⟨zero_le_one, le_rfl⟩).symm
  have hφ_lim_slice_lip : ∀ j ≤ J, LipschitzOnWith ⟨Lvel, hLvel_nn⟩ (fun t ↦ φ_lim (t, j))
      (Set.Icc (τ j) (τ (j + 1))) := by
    intro j hj
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_
    by_cases hlt : τ j < τ (j + 1)
    · have hlen_pos : 0 < τ (j + 1) - τ j := sub_pos.mpr hlt
      set s₁ : ℝ := (t₁ - τ j) / (τ (j + 1) - τ j)
      set s₂ : ℝ := (t₂ - τ j) / (τ (j + 1) - τ j)
      have hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr ht₁.1) hlen_pos.le,
          (div_le_one hlen_pos).mpr (sub_le_sub_right ht₁.2 _)⟩
      have hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr ht₂.1) hlen_pos.le,
          (div_le_one hlen_pos).mpr (sub_le_sub_right ht₂.2 _)⟩
      have hconv : Tendsto (fun k ↦ dist (ψn (sub₁ k) j s₁) (ψn (sub₁ k) j s₂)) atTop
          (𝓝 (dist (φ_lim (t₁, j)) (φ_lim (t₂, j)))) := by
        simpa [φ_lim, hlt, s₁, s₂] using
          ((hψ_lim j hj).2.tendsto_at hs₁).dist ((hψ_lim j hj).2.tendsto_at hs₂)
      have hbd_lim : Tendsto
          (fun k ↦ Lvel * (|s₁ - s₂| * (τn (sub₁ k) (j + 1) - τn (sub₁ k) j)))
          atTop (𝓝 (Lvel * dist t₁ t₂)) := by
        have h1 := (((hτ_lim (j + 1) (Nat.succ_le_succ hj)).sub
          (hτ_lim j (by omega))).const_mul |s₁ - s₂|).const_mul Lvel
        have heq : |s₁ - s₂| * (τ (j + 1) - τ j) = dist t₁ t₂ := by
          rw [Real.dist_eq, show s₁ - s₂ = (t₁ - t₂) / (τ (j + 1) - τ j) by
            dsimp [s₁, s₂]; ring, abs_div, abs_of_pos hlen_pos, div_mul_cancel₀ _ hlen_pos.ne']
        simpa [heq, mul_comm] using h1
      refine le_of_tendsto_of_tendsto hconv hbd_lim (Eventually.of_forall fun k ↦ ?_)
      have hpt1 : (1 - s₁) * τn (sub₁ k) j + s₁ * τn (sub₁ k) (j + 1) ∈
          Set.Icc (τn (sub₁ k) j) (τn (sub₁ k) (j + 1)) :=
        ⟨by nlinarith [hτn_step (sub₁ k) j hj, hs₁.1, hs₁.2],
          by nlinarith [hτn_step (sub₁ k) j hj, hs₁.1, hs₁.2]⟩
      have hpt2 : (1 - s₂) * τn (sub₁ k) j + s₂ * τn (sub₁ k) (j + 1) ∈
          Set.Icc (τn (sub₁ k) j) (τn (sub₁ k) (j + 1)) :=
        ⟨by nlinarith [hτn_step (sub₁ k) j hj, hs₂.1, hs₂.2],
          by nlinarith [hτn_step (sub₁ k) j hj, hs₂.1, hs₂.2]⟩
      have h1 := hslice_lip (sub₁ k) j hj _ _ hpt1 hpt2
      have hsub_eq : ((1 - s₁) * τn (sub₁ k) j + s₁ * τn (sub₁ k) (j + 1)) -
          ((1 - s₂) * τn (sub₁ k) j + s₂ * τn (sub₁ k) (j + 1)) =
          (s₁ - s₂) * (τn (sub₁ k) (j + 1) - τn (sub₁ k) j) := by ring
      rw [hsub_eq, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hτn_step (sub₁ k) j hj))] at h1
      exact h1
    · simp only [φ_lim, hlt, ↓reduceDIte, dist_self]
      exact mul_nonneg hLvel_nn dist_nonneg
  have hφ_lim_K : ∀ p ∈ E_lim, φ_lim p ∈ K := by
    rintro ⟨t, j⟩ hp; obtain ⟨m, hmJ, ht, hmj⟩ := Set.mem_iUnion₂.mp hp
    have hmj' : j = m := Set.mem_singleton_iff.mp hmj; subst hmj'
    by_cases hlt : τ j < τ (j + 1)
    · have hlen_pos : 0 < τ (j + 1) - τ j := sub_pos.mpr hlt
      set s : ℝ := (t - τ j) / (τ (j + 1) - τ j)
      have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr ht.1) hlen_pos.le,
          (div_le_one hlen_pos).mpr (sub_le_sub_right ht.2 _)⟩
      have hlim := (hψ_lim j hmJ).2.tendsto_at hs
      simpa [φ_lim, hlt, s] using hK.isClosed.mem_of_tendsto hlim
        (Eventually.of_forall fun k ↦ hψ_mem (sub₁ k) j hmJ s hs)
    · have hlim := (hψ_lim j hmJ).2.tendsto_at ⟨le_rfl, zero_le_one⟩
      simpa [φ_lim, hlt] using hK.isClosed.mem_of_tendsto hlim
        (Eventually.of_forall fun k ↦ hψ_mem (sub₁ k) j hmJ 0 ⟨le_rfl, zero_le_one⟩)
  have hlim_sol : H.IsCaratheodorySolution E_lim φ_lim := by
    refine ⟨⟨hE_htd, fun j ↦ ?_⟩, fun j hj ↦ ?_, fun t j htj htj1 ↦ ?_⟩
    · by_cases hjJ : j ≤ J
      · rw [hslice_Elim j hjJ]; exact (hφ_lim_slice_lip j hjJ).continuousOn
      · rw [hslice_Elim_gt j (by omega)]; exact continuousOn_empty _
    · have hjJ : j ≤ J := by
        by_contra hgt; rw [hslice_Elim_gt j (by omega)] at hj; exact hj.nonempty.ne_empty rfl
      rw [hslice_Elim j hjJ] at hj ⊢
      have hlt : τ j < τ (j + 1) := by
        obtain ⟨u, hu, v, hv, hne⟩ := hj
        rcases lt_or_gt_of_ne hne with huv | hvu
        · exact hu.1.trans_lt (huv.trans_le hv.2)
        · exact hv.1.trans_lt (hvu.trans_le hu.2)
      have hlen_pos : 0 < τ (j + 1) - τ j := sub_pos.mpr hlt
      have hunif_comp : ∀ a b : ℝ, τ j < a → b < τ (j + 1) →
          (∀ᶠ k in atTop, τn (sub₁ k) j < a ∧ b < τn (sub₁ k) (j + 1)) ∧
          TendstoUniformlyOn (fun k t ↦ φn (sub k) (t, j)) (fun t ↦ φ_lim (t, j))
            atTop (Set.Icc a b) := by
        intro a b ha hb
        have hev_a : ∀ᶠ k in atTop, τn (sub₁ k) j < a :=
          (hτ_lim j (by omega)).eventually (gt_mem_nhds ha)
        have hev_b : ∀ᶠ k in atTop, b < τn (sub₁ k) (j + 1) :=
          (hτ_lim (j + 1) (Nat.succ_le_succ hjJ)).eventually (lt_mem_nhds hb)
        refine ⟨hev_a.and hev_b, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
        have hψu := Metric.tendstoUniformlyOn_iff.mp (hψ_lim j hjJ).2 (ε / 2) (half_pos hε)
        set δ₁ : ℝ := ε / (4 * (Lvel + 1))
        have hδ₁ : 0 < δ₁ := div_pos hε (by positivity)
        have hτ1 := (hτ_lim j (by omega)).eventually (Metric.ball_mem_nhds (τ j) hδ₁)
        have hτ2 := (hτ_lim (j + 1) (Nat.succ_le_succ hjJ)).eventually
          (Metric.ball_mem_nhds (τ (j + 1)) hδ₁)
        filter_upwards [hev_a, hev_b, hψu, hτ1, hτ2] with k hka hkb hψk h1k h2k t ht
        set s : ℝ := (t - τ j) / (τ (j + 1) - τ j)
        have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [ht.1]) hlen_pos.le,
            (div_le_one hlen_pos).mpr (by linarith [ht.2])⟩
        have ht_eq : (1 - s) * τ j + s * τ (j + 1) = t := by
          dsimp [s]; field_simp [hlen_pos.ne']; ring
        set tk : ℝ := (1 - s) * τn (sub₁ k) j + s * τn (sub₁ k) (j + 1)
        have htk_Icc : tk ∈ Set.Icc (τn (sub₁ k) j) (τn (sub₁ k) (j + 1)) :=
          ⟨by nlinarith [hτn_step (sub₁ k) j hjJ, hs.1, hs.2],
            by nlinarith [hτn_step (sub₁ k) j hjJ, hs.1, hs.2]⟩
        have ht_Icc : t ∈ Set.Icc (τn (sub₁ k) j) (τn (sub₁ k) (j + 1)) :=
          ⟨hka.le.trans ht.1, ht.2.trans hkb.le⟩
        have hd1 : dist (φ_lim (t, j)) (ψn (sub₁ k) j s) < ε / 2 := by
          simpa [φ_lim, hlt, s] using hψk s hs
        have hd2 : dist (ψn (sub₁ k) j s) (φn (sub k) (t, j)) ≤ Lvel * |tk - t| :=
          hslice_lip (sub₁ k) j hjJ tk t htk_Icc ht_Icc
        have htk_t : |tk - t| < 2 * δ₁ := by
          have heq : tk - t = (1 - s) * (τn (sub₁ k) j - τ j) +
              s * (τn (sub₁ k) (j + 1) - τ (j + 1)) := by dsimp [tk]; linarith [ht_eq]
          rw [heq]
          have ha1 : |τn (sub₁ k) j - τ j| < δ₁ := by simpa [Real.dist_eq] using h1k
          have ha2 : |τn (sub₁ k) (j + 1) - τ (j + 1)| < δ₁ := by simpa [Real.dist_eq] using h2k
          calc |(1 - s) * (τn (sub₁ k) j - τ j) + s * (τn (sub₁ k) (j + 1) - τ (j + 1))|
              ≤ |(1 - s) * (τn (sub₁ k) j - τ j)| +
                  |s * (τn (sub₁ k) (j + 1) - τ (j + 1))| := abs_add_le _ _
            _ = (1 - s) * |τn (sub₁ k) j - τ j| +
                  s * |τn (sub₁ k) (j + 1) - τ (j + 1)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
            _ ≤ 1 * |τn (sub₁ k) j - τ j| + 1 * |τn (sub₁ k) (j + 1) - τ (j + 1)| :=
                add_le_add (mul_le_mul_of_nonneg_right (by linarith [hs.1]) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _))
            _ < 2 * δ₁ := by linarith
        have hd2_lt : dist (ψn (sub₁ k) j s) (φn (sub k) (t, j)) < ε / 2 := by
          have hmul : Lvel * (2 * δ₁) < ε / 2 := by
            have hlt1 : Lvel < Lvel + 1 := lt_add_one Lvel
            have h2 : (Lvel + 1) * (2 * δ₁) = ε / 2 := by dsimp [δ₁]; field_simp; ring
            nlinarith
          exact hd2.trans_lt ((mul_le_mul_of_nonneg_left htk_t.le hLvel_nn).trans_lt hmul)
        exact (dist_triangle (φ_lim (t, j)) (ψn (sub₁ k) j s) (φn (sub k) (t, j))).trans_lt
          (by linarith)
      have hflow_mem : ∀ t ∈ Set.Ioo (τ j) (τ (j + 1)), φ_lim (t, j) ∈ H.flowSet := by
        intro t ht
        obtain ⟨hev_ab, hunif⟩ := hunif_comp t t ht.1 ht.2
        have hlim_t := hunif.tendsto_at ⟨le_rfl, le_rfl⟩
        have hdist_C : ∀ᶠ k in atTop,
            ∃ y ∈ H.flowSet, dist (φn (sub k) (t, j)) y ≤ ρn (sub k) := by
          filter_upwards [hev_ab] with k ⟨hka, hkb⟩
          have ht_int : t ∈ interior (hybridTimeSlice (En (sub k)) j) := by
            have hsub_k : Set.Icc (τn (sub₁ k) j) (τn (sub₁ k) (j + 1)) ⊆
                hybridTimeSlice (En (sub k)) j := fun u hu ↦ hmem_En (sub₁ k) j hjJ u hu
            exact interior_mono hsub_k (by rw [interior_Icc]; exact ⟨hka, hkb⟩)
          exact (hsol (sub k)).mem_flowSet ht_int
        have hC_ne : H.flowSet.Nonempty := by
          obtain ⟨_, y, hy, _⟩ := hdist_C.exists; exact ⟨y, hy⟩
        refine (hH.isClosed_flowSet.mem_iff_infDist_zero hC_ne).mpr
          (le_antisymm ?_ Metric.infDist_nonneg)
        refine le_of_tendsto_of_tendsto
          (((Metric.continuous_infDist_pt H.flowSet).tendsto _).comp hlim_t)
          (hρ_lim.comp hsub_mono.tendsto_atTop) ?_
        filter_upwards [hdist_C] with k ⟨y, hy, hd⟩
        exact (Metric.infDist_le_dist_of_mem hy).trans hd
      refine ⟨fun a b hab hsub ↦ ?_, fun t ht ↦ hflow_mem t (by rwa [interior_Icc] at ht), ?_⟩
      · obtain ⟨v, hv_int, hv_rep, _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab
          ((hφ_lim_slice_lip j hjJ).mono hsub)
        exact ⟨v, hv_int, hv_rep⟩
      · rw [interior_Icc]
        obtain ⟨v_lim, hv_int, hv_rep, _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hlt.le
          (hφ_lim_slice_lip j hjJ)
        have hae_diff : ∀ᵐ t ∂volume.restrict (Set.Ioo (τ j) (τ (j + 1))),
            HasDerivAt (fun s ↦ φ_lim (s, j)) (v_lim t) t :=
          ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self
            (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hlt.le hv_int hv_rep)
        filter_upwards [hae_diff, ae_restrict_mem isOpen_Ioo.measurableSet] with t₀ hd₀ ht₀
        rw [hd₀.deriv]
        have hx₀_C : φ_lim (t₀, j) ∈ H.flowSet := hflow_mem t₀ ht₀
        have hF_cl : IsClosed (H.flowMap (φ_lim (t₀, j))) :=
          (hH.isOuterSemicontinuousOn_flowMap (φ_lim (t₀, j)) hx₀_C).isClosed_apply hx₀_C
        have hF_usc :
            IsUpperSemicontinuousSetValuedWithinAt H.flowMap H.flowSet (φ_lim (t₀, j)) :=
          (hH.isOuterSemicontinuousOn_flowMap (φ_lim (t₀, j))
            hx₀_C).isUpperSemicontinuousSetValuedWithinAt
            (hH.isLocallyBoundedSetValuedOn_flowMap (φ_lim (t₀, j)) hx₀_C)
        rw [← hF_cl.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δu, hδu, hM_usc⟩ := hF_usc (ε / 4) (by positivity)
        have hslope_lim := HasDerivAt.tendsto_slope_zero_right hd₀
        have hev_h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ),
            dist (h⁻¹ • (φ_lim (t₀ + h, j) - φ_lim (t₀, j))) (v_lim t₀) < ε / 4 :=
          hslope_lim.eventually (Metric.ball_mem_nhds _ (by positivity))
        have hev_h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 (min (τ (j + 1) - t₀)
            (δu / (3 * (Lvel + 1)))) :=
          Ioo_mem_nhdsGT (lt_min (sub_pos.mpr ht₀.2) (div_pos hδu (by positivity)))
        obtain ⟨h, hh_slope, hh_pos, hh_lt⟩ := (hev_h1.and hev_h2).exists
        have ht₀h_lt : t₀ + h < τ (j + 1) := by linarith [lt_of_lt_of_le hh_lt (min_le_left _ _)]
        obtain ⟨hev_ab, hunif⟩ := hunif_comp t₀ (t₀ + h) ht₀.1 ht₀h_lt
        have hev_ρ : ∀ᶠ k in atTop, ρn (sub k) < min (δu / 3) (ε / 4) :=
          (hρ_lim.comp hsub_mono.tendsto_atTop).eventually
            (Iio_mem_nhds (lt_min (by positivity) (by positivity)))
        have hev_unif : ∀ᶠ k in atTop, ∀ t ∈ Set.Icc t₀ (t₀ + h),
            dist (φ_lim (t, j)) (φn (sub k) (t, j)) < min (δu / 3) (h * ε / 8) :=
          (Metric.tendstoUniformlyOn_iff.mp hunif) (min (δu / 3) (h * ε / 8))
            (lt_min (by positivity) (by positivity))
        obtain ⟨k, ⟨hka, hkb⟩, hkρ, hkunif⟩ := (hev_ab.and (hev_ρ.and hev_unif)).exists
        have hIcc_sub : Set.Icc t₀ (t₀ + h) ⊆ hybridTimeSlice (En (sub k)) j := fun u hu ↦
          hmem_En (sub₁ k) j hjJ u ⟨hka.le.trans hu.1, hu.2.trans hkb.le⟩
        have hIcc_int : Set.Icc t₀ (t₀ + h) ⊆ interior (hybridTimeSlice (En (sub k)) j) := by
          have hsub_k : Set.Icc (τn (sub₁ k) j) (τn (sub₁ k) (j + 1)) ⊆
              hybridTimeSlice (En (sub k)) j := fun u hu ↦ hmem_En (sub₁ k) j hjJ u hu
          intro u hu
          exact interior_mono hsub_k
            (by rw [interior_Icc]; exact ⟨hka.trans_le hu.1, hu.2.trans_lt hkb⟩)
        obtain ⟨vk, hvk_int, hvk_rep⟩ := (hsol (sub k)).isAbsolutelyContinuousOn
          (j := j) (a := t₀) (b := t₀ + h) (by linarith) hIcc_sub
        have hae_dk := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt (by linarith) hvk_int hvk_rep
        have hne_k : (hybridTimeSlice (En (sub k)) j).Nontrivial :=
          ⟨t₀, hIcc_sub ⟨le_rfl, by linarith⟩, t₀ + h, hIcc_sub ⟨by linarith, le_rfl⟩, by linarith⟩
        have hae_fk := ae_restrict_of_ae_restrict_of_subset hIcc_int
          ((hsol (sub k)).ae_deriv_mem_flowMap hne_k)
        have hF_comp : IsCompact (H.flowMap (φ_lim (t₀, j))) :=
          Metric.isCompact_of_isClosed_isBounded hF_cl
            ((hH.isLocallyBoundedSetValuedOn_flowMap (φ_lim (t₀, j)) hx₀_C).isBounded_apply hx₀_C)
        let S_tgt : Set E := H.flowMap (φ_lim (t₀, j)) + Metric.closedBall (0 : E) (ε / 2)
        have hS_conv : Convex ℝ S_tgt :=
          (hH.flowMap_convex hx₀_C).add (convex_closedBall (0 : E) (ε / 2))
        have hS_cl : IsClosed S_tgt :=
          (hF_comp.add (isCompact_closedBall (0 : E) (ε / 2))).isClosed
        have hae_in_S : ∀ᵐ s ∂volume.restrict (Set.Ioc t₀ (t₀ + h)), vk s ∈ S_tgt := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_dk,
            ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_fk,
            ae_restrict_mem measurableSet_Ioc] with s hds hfs hs_ioc
          rw [← hds.deriv]
          rcases hfs with ⟨u, hu_cl, w, hw_ball, huw⟩
          rw [← huw]
          have hsub_u : ⋃ y ∈ H.flowSet ∩ Metric.closedBall (φn (sub k) (s, j)) (ρn (sub k)),
              H.flowMap y ⊆ H.flowMap (φ_lim (t₀, j)) + Metric.closedBall (0 : E) (ε / 4) := by
            intro q hq; obtain ⟨y, ⟨hyC, hys⟩, hqy⟩ := Set.mem_iUnion₂.mp hq
            have hd_y : dist y (φ_lim (t₀, j)) < δu := by
              have h1 : dist y (φn (sub k) (s, j)) < δu / 3 :=
                (Metric.mem_closedBall.mp hys).trans_lt (hkρ.trans_le (min_le_left _ _))
              have h2 : dist (φn (sub k) (s, j)) (φ_lim (s, j)) < δu / 3 := by
                rw [dist_comm]
                exact (hkunif s ⟨hs_ioc.1.le, hs_ioc.2⟩).trans_le (min_le_left _ _)
              have h3 : dist (φ_lim (s, j)) (φ_lim (t₀, j)) < δu / 3 := by
                have hlip_s := (lipschitzOnWith_iff_dist_le_mul.mp (hφ_lim_slice_lip j hjJ))
                  s ⟨ht₀.1.le.trans hs_ioc.1.le, hs_ioc.2.trans ht₀h_lt.le⟩
                  t₀ ⟨ht₀.1.le, ht₀.2.le⟩
                have hs_t₀ : dist s t₀ ≤ h := by
                  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ioc.1.le)]
                  linarith [hs_ioc.2]
                have hmul : Lvel * h < δu / 3 := by
                  have hlt1 : h < δu / (3 * (Lvel + 1)) := hh_lt.trans_le (min_le_right _ _)
                  have hlt2 : (Lvel + 1) * h < δu / 3 := by
                    calc (Lvel + 1) * h < (Lvel + 1) * (δu / (3 * (Lvel + 1))) :=
                          mul_lt_mul_of_pos_left hlt1 (by positivity)
                      _ = δu / 3 := by field_simp
                  nlinarith
                exact (hlip_s.trans (mul_le_mul_of_nonneg_left hs_t₀ hLvel_nn)).trans_lt hmul
              linarith [dist_triangle y (φn (sub k) (s, j)) (φ_lim (s, j)),
                dist_triangle y (φ_lim (s, j)) (φ_lim (t₀, j))]
            obtain ⟨z, hzF, hqz⟩ := Metric.mem_thickening_iff.mp (hM_usc y hyC hd_y hqy)
            refine ⟨z, hzF, q - z, ?_, add_sub_cancel z q⟩
            rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact hqz.le
          have hS4_conv :
              Convex ℝ (H.flowMap (φ_lim (t₀, j)) + Metric.closedBall (0 : E) (ε / 4)) :=
            (hH.flowMap_convex hx₀_C).add (convex_closedBall (0 : E) (ε / 4))
          have hS4_cl :
              IsClosed (H.flowMap (φ_lim (t₀, j)) + Metric.closedBall (0 : E) (ε / 4)) :=
            (hF_comp.add (isCompact_closedBall (0 : E) (ε / 4))).isClosed
          obtain ⟨z, hzF, r, hr_ball, rfl⟩ :=
            closure_minimal (hS4_conv.convexHull_subset_iff.mpr hsub_u) hS4_cl hu_cl
          refine ⟨z, hzF, r + w, ?_, (add_assoc z r w).symm⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hr_ball hw_ball ⊢
          have hw_le : ‖w‖ ≤ ε / 4 := hw_ball.trans (hkρ.le.trans (min_le_right _ _))
          exact (norm_add_le r w).trans (by linarith)
        have havg_mem : h⁻¹ • (φn (sub k) (t₀ + h, j) - φn (sub k) (t₀, j)) ∈ S_tgt := by
          have hdiff_k : φn (sub k) (t₀ + h, j) - φn (sub k) (t₀, j) =
              ∫ s in Set.Ioc t₀ (t₀ + h), vk s := by
            have h1 := hvk_rep (t₀ + h) ⟨by linarith, le_rfl⟩
            dsimp only at h1
            rw [h1, add_sub_cancel_left, intervalIntegral.integral_of_le (by linarith)]
          have havg_eq : h⁻¹ • (φn (sub k) (t₀ + h, j) - φn (sub k) (t₀, j)) =
              ⨍ s in Set.Ioc t₀ (t₀ + h), vk s ∂volume := by
            rw [setAverage_eq, hdiff_k, Real.volume_real_Ioc_of_le (by linarith),
              add_sub_cancel_left]
          rw [havg_eq]
          exact hS_conv.set_average_mem hS_cl
            (by rw [Real.volume_Ioc]; simp [hh_pos])
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
            hae_in_S ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hvk_int)
        obtain ⟨z, hzF, r, hr_ball, hz_eq⟩ := havg_mem
        refine ⟨z, hzF, ?_⟩
        have hnorm_r : ‖r‖ ≤ ε / 2 :=
          by simpa [Metric.mem_closedBall, dist_zero_right] using hr_ball
        have hd_k_lim : dist (h⁻¹ • (φn (sub k) (t₀ + h, j) - φn (sub k) (t₀, j)))
            (h⁻¹ • (φ_lim (t₀ + h, j) - φ_lim (t₀, j))) < ε / 4 := by
          rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
          have halg : (φn (sub k) (t₀ + h, j) - φn (sub k) (t₀, j)) -
              (φ_lim (t₀ + h, j) - φ_lim (t₀, j)) =
              (φn (sub k) (t₀ + h, j) - φ_lim (t₀ + h, j)) +
              (φ_lim (t₀, j) - φn (sub k) (t₀, j)) := by abel
          rw [halg]
          have hd_end : ‖φn (sub k) (t₀ + h, j) - φ_lim (t₀ + h, j)‖ < h * ε / 8 := by
            rw [← dist_eq_norm, dist_comm]
            exact (hkunif (t₀ + h) ⟨by linarith, le_rfl⟩).trans_le (min_le_right _ _)
          have hd_start : ‖φ_lim (t₀, j) - φn (sub k) (t₀, j)‖ < h * ε / 8 := by
            rw [← dist_eq_norm]
            exact (hkunif t₀ ⟨le_rfl, by linarith⟩).trans_le (min_le_right _ _)
          have hsum_lt : ‖(φn (sub k) (t₀ + h, j) - φ_lim (t₀ + h, j)) +
              (φ_lim (t₀, j) - φn (sub k) (t₀, j))‖ < h * ε / 4 :=
            (norm_add_le _ _).trans_lt (by linarith)
          calc h⁻¹ * ‖(φn (sub k) (t₀ + h, j) - φ_lim (t₀ + h, j)) +
                (φ_lim (t₀, j) - φn (sub k) (t₀, j))‖
              < h⁻¹ * (h * ε / 4) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hh_pos)
            _ = ε / 4 := by field_simp [hh_pos.ne']
        have hd_z : dist (h⁻¹ • (φn (sub k) (t₀ + h, j) - φn (sub k) (t₀, j))) z ≤ ε / 2 := by
          rw [← hz_eq, dist_eq_norm, add_sub_cancel_left]; exact hnorm_r
        rw [dist_comm] at hh_slope hd_k_lim
        have htri1 := dist_triangle (v_lim t₀)
          (h⁻¹ • (φ_lim (t₀ + h, j) - φ_lim (t₀, j)))
          (h⁻¹ • (φn (sub k) (t₀ + h, j) - φn (sub k) (t₀, j)))
        have htri2 := dist_triangle (v_lim t₀)
          (h⁻¹ • (φn (sub k) (t₀ + h, j) - φn (sub k) (t₀, j))) z
        linarith
    · obtain ⟨m₁, hm₁J, ht₁, hm₁j⟩ := Set.mem_iUnion₂.mp htj
      obtain ⟨m₂, hm₂J, ht₂, hm₂j⟩ := Set.mem_iUnion₂.mp htj1
      have h1 : j = m₁ := Set.mem_singleton_iff.mp hm₁j; subst h1
      have h2 : j + 1 = m₂ := Set.mem_singleton_iff.mp hm₂j; subst h2
      have ht_eq : t = τ (j + 1) := le_antisymm ht₁.2 ht₂.1
      subst ht_eq
      have hpre_lim : Tendsto (fun k ↦ φn (sub k) (τn (sub₁ k) (j + 1), j)) atTop
          (𝓝 (φ_lim (τ (j + 1), j))) := by
        rw [hφ_right j hm₁J]
        have heq : (fun k ↦ φn (sub k) (τn (sub₁ k) (j + 1), j)) =
            fun k ↦ ψn (sub₁ k) j 1 := by ext k; simp [ψn, sub]
        rw [heq]; exact (hψ_lim j hm₁J).2.tendsto_at ⟨zero_le_one, le_rfl⟩
      have hpost_lim : Tendsto (fun k ↦ φn (sub k) (τn (sub₁ k) (j + 1), j + 1)) atTop
          (𝓝 (φ_lim (τ (j + 1), j + 1))) := by
        rw [hφ_left (j + 1) hm₂J]
        have heq : (fun k ↦ φn (sub k) (τn (sub₁ k) (j + 1), j + 1)) =
            fun k ↦ ψn (sub₁ k) (j + 1) 0 := by ext k; simp [ψn, sub]
        rw [heq]; exact (hψ_lim (j + 1) hm₂J).2.tendsto_at ⟨le_rfl, zero_le_one⟩
      have hjump_k : ∀ k, (∃ y ∈ H.jumpSet,
          dist y (φn (sub k) (τn (sub₁ k) (j + 1), j)) ≤ ρn (sub k) ∧
          ∃ w ∈ H.jumpMap y,
            dist (φn (sub k) (τn (sub₁ k) (j + 1), j + 1)) w ≤ ρn (sub k)) := fun k ↦ by
        have h1 := hmem_En (sub₁ k) j hm₁J (τn (sub₁ k) (j + 1))
          ⟨hτn_step (sub₁ k) j hm₁J, le_rfl⟩
        have h2 := hmem_En (sub₁ k) (j + 1) hm₂J (τn (sub₁ k) (j + 1))
          ⟨le_rfl, hτn_step (sub₁ k) (j + 1) hm₂J⟩
        exact (hsol (sub k)).mem_jumpMap h1 h2
      choose yk hyk_D hyk_d wk hwk_G hwk_d using hjump_k
      have hyk_lim : Tendsto yk atTop (𝓝 (φ_lim (τ (j + 1), j))) := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hpre_lim (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hρ_lim.comp hsub_mono.tendsto_atTop)
          (ε / 2) (half_pos hε)
        refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
        have h1 := hyk_d k
        have h2 := hN₂ k (le_trans (le_max_right _ _) hk)
        change dist (ρn (sub k)) 0 < ε / 2 at h2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ_nn _)] at h2
        linarith [dist_triangle (yk k) (φn (sub k) (τn (sub₁ k) (j + 1), j))
          (φ_lim (τ (j + 1), j)), hN₁ k (le_trans (le_max_left _ _) hk)]
      have hwk_lim : Tendsto wk atTop (𝓝 (φ_lim (τ (j + 1), j + 1))) := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hpost_lim (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hρ_lim.comp hsub_mono.tendsto_atTop)
          (ε / 2) (half_pos hε)
        refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
        have h1 := hwk_d k; rw [dist_comm] at h1
        have h2 := hN₂ k (le_trans (le_max_right _ _) hk)
        change dist (ρn (sub k)) 0 < ε / 2 at h2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ_nn _)] at h2
        linarith [dist_triangle (wk k) (φn (sub k) (τn (sub₁ k) (j + 1), j + 1))
          (φ_lim (τ (j + 1), j + 1)), hN₁ k (le_trans (le_max_left _ _) hk)]
      have hx_D : φ_lim (τ (j + 1), j) ∈ H.jumpSet :=
        hH.isClosed_jumpSet.mem_of_tendsto hyk_lim (Eventually.of_forall hyk_D)
      exact ⟨hx_D, hH.isOuterSemicontinuousOn_jumpMap _ hx_D hyk_D hyk_lim hwk_G hwk_lim⟩
  have h0_mem : (0, 0) ∈ E_lim :=
    Set.mem_iUnion₂.mpr ⟨0, Nat.zero_le J, ⟨hτ0.le, hτ0 ▸ hτ_step 0 (Nat.zero_le J)⟩, rfl⟩
  have hTJ_mem : (T, J) ∈ E_lim :=
    Set.mem_iUnion₂.mpr ⟨J, le_rfl, ⟨hτ_step J le_rfl, le_rfl⟩, rfl⟩
  have h0_lim : Tendsto (fun k ↦ φn (sub k) (0, 0)) atTop (𝓝 (φ_lim (0, 0))) := by
    have heq : (fun k ↦ φn (sub k) (0, 0)) = fun k ↦ ψn (sub₁ k) 0 0 := by
      ext k; simp [ψn, sub, hτn0]
    rw [heq]
    have h0' : φ_lim (0, 0) = ψ 0 0 := by simpa [hτ0] using hφ_left 0 (Nat.zero_le J)
    rw [h0']; exact (hψ_lim 0 (Nat.zero_le J)).2.tendsto_at ⟨le_rfl, zero_le_one⟩
  have hTJ_lim : Tendsto (fun k ↦ φn (sub k) (Tn (sub k), J)) atTop (𝓝 (φ_lim (T, J))) := by
    have heq : (fun k ↦ φn (sub k) (Tn (sub k), J)) = fun k ↦ ψn (sub₁ k) J 1 := by
      ext k; simp [ψn, sub, hτn_end]
    rw [heq, show T = τ (J + 1) from rfl, hφ_right J le_rfl]
    exact (hψ_lim J le_rfl).2.tendsto_at ⟨zero_le_one, le_rfl⟩
  exact ⟨sub, T, J, τ, E_lim, φ_lim, hsub_mono, fun k ↦ hJ_const (sub₁ k), hT_lim,
    hlim_sol, h0_mem, hTJ_mem, rfl, hτ0, rfl, hτ_step, hφ_lim_K, h0_lim, hTJ_lim⟩

omit [NormedSpace ℝ E] in
/-- On a compact subset `K` of an open set `B`, there is a positive safety margin `ε > 0`
such that `Metric.cthickening ε K ⊆ B`. -/
private lemma exists_pos_cthickening_subset_of_isCompact_isOpen {K B : Set E}
    (hK : IsCompact K) (hB : IsOpen B) (hKB : K ⊆ B) :
    ∃ ε > (0 : ℝ), Metric.cthickening ε K ⊆ B := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, by simp⟩
  · have hcov : ∀ x : K, ∃ r > (0 : ℝ), Metric.ball x.1 (2 * r) ⊆ B := fun ⟨x, hx⟩ ↦ by
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hB x (hKB hx)
      exact ⟨r / 2, half_pos hr,
        by simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hb⟩
    choose r hr_pos hr_sub using hcov
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (r x))
      (fun _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
    have hs_ne : s.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩
      obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hs hx₀)
      exact ⟨y, hy⟩
    have hinf_pos : 0 < s.inf' hs_ne r := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hr_pos x
    refine ⟨(s.inf' hs_ne r) / 2, half_pos hinf_pos, fun y hy ↦ ?_⟩
    have hlt : Metric.infDist y K < s.inf' hs_ne r :=
      (ENNReal.toReal_le_of_le_ofReal (half_pos hinf_pos).le
        (Metric.mem_cthickening_iff.mp hy)).trans_lt (half_lt_self hinf_pos)
    obtain ⟨z, hzK, hyz⟩ := (Metric.infDist_lt_iff hKne).mp hlt
    obtain ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp (hs hzK)
    have hle_r : s.inf' hs_ne r ≤ r x := Finset.inf'_le r hxs
    have hzx' : dist z x.1 < r x := Metric.mem_ball.mp hzx
    exact hr_sub x (Metric.mem_ball.mpr (by linarith [dist_triangle y z x.1]))

/-- Finite-horizon semiglobal practical robust $\mathcal{KL}$-stability on open basins with
proper indicators. -/
private lemma finite_horizon_robust_kl_bound [FiniteDimensional ℝ E] {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions) {A B : Set E} (hB_open : IsOpen B)
    {ω : E → ℝ} (hω : IsProperIndicatorOn ω A B) {β : ℝ → ℝ → ℝ} (hβ : IsRelaxedClassKL β)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hnom : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      H.IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ B →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
          φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)))
    {K₀ : Set E} (hK₀ : IsCompact K₀) (hK₀B : K₀ ⊆ B)
    {T_hor ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      (H.enlarge δ).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K₀ →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → t + (j : ℝ) ≤ T_hor →
          φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)) + ε := by
  classical
  rcases K₀.eq_empty_or_nonempty with rfl | hK₀_ne
  · exact ⟨1, zero_lt_one, fun _ _ _ _ h0 ↦ h0.elim⟩
  obtain ⟨x_max, _, hmax⟩ := hK₀.exists_isMaxOn hK₀_ne (hω.continuousOn.mono hK₀B)
  set r₀ : ℝ := max (ω x_max) 1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK₀_ω : ∀ x ∈ K₀, ω x ≤ r₀ := fun x hx ↦ (hmax hx).trans (le_max_left _ _)
  set c_trap : ℝ := max r₀ (β r₀ 0) + 1
  have hc_trap_pos : 0 < c_trap := by linarith [le_max_left r₀ (β r₀ 0)]
  let S_trap : Set E := {x ∈ B | ω x ≤ c_trap}
  have hS_comp : IsCompact S_trap := hω.isCompact_sublevel_of_nonneg hc_trap_pos.le
  let U_trap : Set E := {x ∈ B | ω x < c_trap}
  have hU_open : IsOpen U_trap := hω.continuousOn.isOpen_inter_preimage hB_open isOpen_Iio
  have hU_sub_S : U_trap ⊆ S_trap := fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hK₀_sub_U : K₀ ⊆ U_trap := fun x hx ↦
    ⟨hK₀B hx, by linarith [hK₀_ω x hx, le_max_left r₀ (β r₀ 0)]⟩
  obtain ⟨ε_B, _, _⟩ := exists_pos_cthickening_subset_of_isCompact_isOpen hS_comp hB_open
    (fun _ hx ↦ hx.1)
  let K_box : Set E := Metric.cthickening ε_B S_trap
  have hKbox1_comp : IsCompact (Metric.cthickening 1 K_box) := hS_comp.cthickening.cthickening
  obtain ⟨M_G, _, hM_G⟩ := exists_bound_on_compact_of_isLocallyBoundedOn
    hH.isLocallyBoundedSetValuedOn_jumpMap hH.isClosed_jumpSet hKbox1_comp
  let K_all : Set E := S_trap ∪ Metric.closedBall (0 : E) (M_G + 1)
  have hKall_comp : IsCompact K_all := hS_comp.union (isCompact_closedBall (0 : E) (M_G + 1))
  have hS_sub_Kall : S_trap ⊆ K_all := Set.subset_union_left
  have hstay : ∃ δ₁ > (0 : ℝ), δ₁ ≤ 1 ∧ ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      (H.enlarge δ₁).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K₀ →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → t + (j : ℝ) ≤ T_hor → φ (t, j) ∈ S_trap := by
    by_contra hnot_stay; push Not at hnot_stay
    have hex_bad : ∀ n : ℕ, ∃ (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) (t : ℝ) (j : ℕ),
        (H.enlarge (1 / ((n : ℝ) + 1))).IsCaratheodorySolution E_dom φ ∧
        (0, 0) ∈ E_dom ∧ φ (0, 0) ∈ K₀ ∧ (t, j) ∈ E_dom ∧ t + (j : ℝ) ≤ T_hor ∧
        φ (t, j) ∉ S_trap := fun n ↦ by
      obtain ⟨E_dom, φ, hsol, h0, hinit, t, j, hmem, hhor, hout⟩ :=
        hnot_stay (1 / ((n : ℝ) + 1)) (by positivity)
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      exact ⟨E_dom, φ, t, j, hsol, h0, hinit, hmem, hhor, hout⟩
    choose En φn t_bad j_bad hsol_n _ hinit_n hbad_mem hbad_hor hbad_out using hex_bad
    have hexit : ∀ n : ℕ, ∃ (Te : ℝ) (Je : ℕ), (Te, Je) ∈ En n ∧ Te + (Je : ℝ) ≤ T_hor ∧
        φn n (Te, Je) ∉ U_trap ∧
        (∀ p ∈ En n, p.1 ≤ Te → p.2 ≤ Je → φn n p ∈ K_all) := by
      intro n
      obtain ⟨τ, hτ0, hτ_end, hτ_step, hτ_eq⟩ :=
        (hsol_n n).isHybridTimeDomain.exists_truncation_of_mem (hbad_mem n)
      have hmem_tr : ∀ j ≤ j_bad n, ∀ s ∈ Set.Icc (τ j) (τ (j + 1)), (s, j) ∈ En n := by
        intro j hj s hs
        have h1 : (s, j) ∈ ⋃ q ≤ j_bad n, Set.Icc (τ q) (τ (q + 1)) ×ˢ {q} :=
          Set.mem_iUnion₂.mpr ⟨j, hj, hs, rfl⟩
        rw [← hτ_eq] at h1; exact h1.1
      have hτ_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ j_bad n + 1 → τ a ≤ τ b := fun a b hab hb ↦ by
        induction hab with
        | refl => exact le_rfl
        | @step m _ ih =>
          exact (ih (Nat.le_of_succ_le hb)).trans (hτ_step m (Nat.le_of_succ_le_succ hb))
      have hj_ex : ∃ j : ℕ, j ≤ j_bad n ∧
          ∃ s ∈ Set.Icc (τ j) (τ (j + 1)), φn n (s, j) ∉ U_trap :=
        ⟨j_bad n, le_rfl, t_bad n, ⟨hτ_end ▸ hτ_step (j_bad n) le_rfl, hτ_end.ge⟩,
          fun hu ↦ hbad_out n (hU_sub_S hu)⟩
      let j₀ : ℕ := Nat.find hj_ex
      have hj₀_spec := Nat.find_spec hj_ex
      have hj₀_le : j₀ ≤ j_bad n := hj₀_spec.1
      have hprev_U : ∀ j < j₀, ∀ s ∈ Set.Icc (τ j) (τ (j + 1)), φn n (s, j) ∈ U_trap := by
        intro j hj s hs; by_contra hnot_U
        exact Nat.find_min hj_ex hj ⟨hj.le.trans hj₀_le, s, hs, hnot_U⟩
      by_cases hstart : φn n (τ j₀, j₀) ∉ U_trap
      · refine ⟨τ j₀, j₀, hmem_tr j₀ hj₀_le (τ j₀) ⟨le_rfl, hτ_step j₀ hj₀_le⟩,
          ?_, hstart, ?_⟩
        · have h1 : τ j₀ ≤ t_bad n :=
            (hτ_mono (hj₀_le.trans (Nat.le_succ _)) le_rfl).trans_eq hτ_end
          have h2 : (j₀ : ℝ) ≤ (j_bad n : ℝ) := by exact_mod_cast hj₀_le
          linarith [hbad_hor n]
        · rintro ⟨pt, pj⟩ hp hp1 hp2
          have hp_in : (pt, pj) ∈ En n ∩ (Set.Icc 0 (t_bad n) ×ˢ Set.Iic (j_bad n)) :=
            ⟨hp, ⟨(hsol_n n).isHybridTimeDomain.nonneg_of_mem hp,
              hp1.trans ((hτ_mono (hj₀_le.trans (Nat.le_succ _)) le_rfl).trans_eq hτ_end)⟩,
              Set.mem_Iic.mpr (hp2.trans hj₀_le)⟩
          rw [hτ_eq, Set.mem_iUnion₂] at hp_in
          rcases hp_in with ⟨m, _, hm_Icc, hmp⟩
          have h1 : pj = m := Set.mem_singleton_iff.mp hmp; subst h1
          rcases lt_or_eq_of_le hp2 with hlt | heq
          · exact hS_sub_Kall (hU_sub_S (hprev_U pj hlt pt hm_Icc))
          · subst heq
            obtain rfl : pt = τ j₀ := le_antisymm hp1 hm_Icc.1
            rcases Nat.eq_zero_or_pos j₀ with hj0_zero | hj0_pos
            · exfalso; rw [hj0_zero, hτ0] at hstart; exact hstart (hK₀_sub_U (hinit_n n))
            · have hlt1 : j₀ - 1 < j₀ := Nat.sub_lt hj0_pos zero_lt_one
              have hsucc : j₀ - 1 + 1 = j₀ := Nat.sub_add_cancel hj0_pos
              have hpre_mem : (τ j₀, j₀ - 1) ∈ En n :=
                hmem_tr (j₀ - 1) (hlt1.le.trans hj₀_le) (τ j₀)
                  ⟨hsucc ▸ hτ_step (j₀ - 1) (hlt1.le.trans hj₀_le), hsucc ▸ le_rfl⟩
              have hpre_U : φn n (τ j₀, j₀ - 1) ∈ U_trap :=
                hprev_U (j₀ - 1) hlt1 (τ j₀)
                  ⟨hsucc ▸ hτ_step (j₀ - 1) (hlt1.le.trans hj₀_le), hsucc ▸ le_rfl⟩
              have hcur_mem : (τ j₀, j₀) ∈ En n :=
                hmem_tr j₀ hj₀_le (τ j₀) ⟨le_rfl, hτ_step j₀ hj₀_le⟩
              have hjm := (hsol_n n).mem_jumpMap hpre_mem (by rw [hsucc]; exact hcur_mem)
              obtain ⟨y, hyD, hdy, w, hwG, hdw⟩ := hjm
              have hdw' : dist (φn n (τ j₀, j₀)) w ≤ 1 / ((n : ℝ) + 1) := by
                simpa [hsucc] using hdw
              have hρ_le1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
                div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
              have hy_Kbox1 : y ∈ Metric.cthickening 1 K_box :=
                Metric.mem_cthickening_of_dist_le y (φn n (τ j₀, j₀ - 1)) 1 K_box
                  (Metric.self_subset_cthickening (δ := ε_B) S_trap (hU_sub_S hpre_U))
                  (hdy.trans hρ_le1)
              have hw_norm : ‖w‖ ≤ M_G := hM_G y ⟨hy_Kbox1, hyD⟩ w hwG
              have hpost_norm : ‖φn n (τ j₀, j₀)‖ ≤ M_G + 1 := by
                have h1 : ‖φn n (τ j₀, j₀) - w‖ ≤ 1 := by
                  rw [← dist_eq_norm]; exact hdw'.trans hρ_le1
                have h2 : ‖φn n (τ j₀, j₀)‖ ≤ ‖φn n (τ j₀, j₀) - w‖ + ‖w‖ := by
                  simpa [sub_add_cancel] using norm_add_le (φn n (τ j₀, j₀) - w) w
                linarith
              exact Set.mem_union_right _
                (by simpa [Metric.mem_closedBall, dist_zero_right] using hpost_norm)
      · push Not at hstart
        let BadT : Set ℝ := {s ∈ Set.Icc (τ j₀) (τ (j₀ + 1)) | φn n (s, j₀) ∉ U_trap}
        have hBadT_ne : BadT.Nonempty := by
          obtain ⟨s, hs, hns⟩ := hj₀_spec.2; exact ⟨s, hs, hns⟩
        have hBadT_comp : IsCompact BadT := by
          have hcont : ContinuousOn (fun s ↦ φn n (s, j₀)) (Set.Icc (τ j₀) (τ (j₀ + 1))) :=
            (hsol_n n).isHybridArc.continuousOn_Icc (fun s hs ↦ hmem_tr j₀ hj₀_le s hs)
          exact isCompact_Icc.of_isClosed_subset
            (hcont.preimage_isClosed_of_isClosed isClosed_Icc hU_open.isClosed_compl)
            fun _ hx ↦ hx.1
        obtain ⟨t_ex, ht_ex_mem, ht_ex_min⟩ :=
          hBadT_comp.exists_isMinOn hBadT_ne continuousOn_id
        have hlt_U : ∀ s ∈ Set.Ico (τ j₀) t_ex, φn n (s, j₀) ∈ U_trap := fun s hs ↦ by
          by_contra hnot_U
          have hle : t_ex ≤ s := ht_ex_min ⟨⟨hs.1, hs.2.le.trans ht_ex_mem.1.2⟩, hnot_U⟩
          linarith [hs.2]
        have ht_ex_gt : τ j₀ < t_ex :=
          lt_of_le_of_ne ht_ex_mem.1.1 fun heq ↦ ht_ex_mem.2 (heq ▸ hstart)
        have htex_in_S : φn n (t_ex, j₀) ∈ S_trap := by
          have hcont : ContinuousOn (fun s ↦ φn n (s, j₀)) (Set.Icc (τ j₀) t_ex) :=
            (hsol_n n).isHybridArc.continuousOn_Icc fun s hs ↦
              hmem_tr j₀ hj₀_le s ⟨hs.1, hs.2.trans ht_ex_mem.1.2⟩
          have hcl : IsClosed {s ∈ Set.Icc (τ j₀) t_ex | φn n (s, j₀) ∈ S_trap} :=
            hcont.preimage_isClosed_of_isClosed isClosed_Icc hS_comp.isClosed
          have hsub : closure (Set.Ico (τ j₀) t_ex) ⊆
              {s ∈ Set.Icc (τ j₀) t_ex | φn n (s, j₀) ∈ S_trap} :=
            closure_minimal (fun s hs ↦ ⟨⟨hs.1, hs.2.le⟩, hU_sub_S (hlt_U s hs)⟩) hcl
          rw [closure_Ico ht_ex_gt.ne] at hsub
          exact (hsub ⟨ht_ex_gt.le, le_rfl⟩).2
        refine ⟨t_ex, j₀, hmem_tr j₀ hj₀_le t_ex ht_ex_mem.1, ?_, ht_ex_mem.2, ?_⟩
        · have h1 : t_ex ≤ t_bad n :=
            ht_ex_mem.1.2.trans ((hτ_mono (Nat.succ_le_succ hj₀_le) le_rfl).trans_eq hτ_end)
          have h2 : (j₀ : ℝ) ≤ (j_bad n : ℝ) := by exact_mod_cast hj₀_le
          linarith [hbad_hor n]
        · rintro ⟨pt, pj⟩ hp hp1 hp2
          have hp_in : (pt, pj) ∈ En n ∩ (Set.Icc 0 (t_bad n) ×ˢ Set.Iic (j_bad n)) :=
            ⟨hp, ⟨(hsol_n n).isHybridTimeDomain.nonneg_of_mem hp,
              hp1.trans (ht_ex_mem.1.2.trans
                ((hτ_mono (Nat.succ_le_succ hj₀_le) le_rfl).trans_eq hτ_end))⟩,
              Set.mem_Iic.mpr (hp2.trans hj₀_le)⟩
          rw [hτ_eq, Set.mem_iUnion₂] at hp_in
          rcases hp_in with ⟨m, _, hm_Icc, hmp⟩
          have h1 : pj = m := Set.mem_singleton_iff.mp hmp; subst h1
          rcases lt_or_eq_of_le hp2 with hlt | rfl
          · exact hS_sub_Kall (hU_sub_S (hprev_U pj hlt pt hm_Icc))
          · rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
            · exact hS_sub_Kall htex_in_S
            · exact hS_sub_Kall (hU_sub_S (hlt_U pt ⟨hm_Icc.1, hp1_lt⟩))
    choose Te Je hTe_mem hTe_hor hTe_out hTe_Kall using hexit
    have hTe_le : ∀ n, Te n ≤ T_hor := fun n ↦ by
      linarith [hTe_hor n, Nat.cast_nonneg (α := ℝ) (Je n)]
    have hJe_le : ∀ n, Je n ≤ Nat.floor T_hor := fun n ↦
      Nat.le_floor
        (by linarith [hTe_hor n, (hsol_n n).isHybridTimeDomain.nonneg_of_mem (hTe_mem n)])
    obtain ⟨sub, T, J, _, E_lim, φ_lim, _, hJ_eq, _, hlim_sol, h0_lim, hTJ_lim,
        _, _, _, _, _, h0_conv, hTJ_conv⟩ :=
      exists_subseq_prefix_caratheodoryLimit hH hKall_comp
        (ρn := fun n ↦ 1 / ((n : ℝ) + 1)) (fun _ ↦ by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat hsol_n hTe_mem hTe_le hJe_le hTe_Kall
    have hinit_lim : φ_lim (0, 0) ∈ K₀ :=
      hK₀.isClosed.mem_of_tendsto h0_conv (Eventually.of_forall fun k ↦ hinit_n (sub k))
    have hnom_lim := hnom hlim_sol h0_lim (hK₀B hinit_lim) hTJ_lim
    have hlim_U : φ_lim (T, J) ∈ U_trap := by
      refine ⟨hnom_lim.1, ?_⟩
      have hω0 : ω (φ_lim (0, 0)) ≤ r₀ := hK₀_ω _ hinit_lim
      have hT0 : 0 ≤ T + (J : ℝ) :=
        add_nonneg (hlim_sol.isHybridTimeDomain.nonneg_of_mem hTJ_lim) (Nat.cast_nonneg J)
      have hβ_le : β (ω (φ_lim (0, 0))) (T + (J : ℝ)) ≤ β r₀ 0 :=
        hβ.le_of_le_of_ge (hω.nonneg (hK₀B hinit_lim)) hω0 le_rfl hT0
      linarith [hnom_lim.2, le_max_right r₀ (β r₀ 0)]
    obtain ⟨k, hk⟩ := (hTJ_conv.eventually (hU_open.mem_nhds hlim_U)).exists
    exact hTe_out (sub k) (by rwa [hJ_eq k])
  obtain ⟨δ₁, hδ₁_pos, _, hδ₁_stay⟩ := hstay
  by_contra hnot; push Not at hnot
  have hex : ∀ n : ℕ, ∃ (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) (t : ℝ) (j : ℕ),
      (H.enlarge (min δ₁ (1 / ((n : ℝ) + 1)))).IsCaratheodorySolution E_dom φ ∧
      (0, 0) ∈ E_dom ∧ φ (0, 0) ∈ K₀ ∧ (t, j) ∈ E_dom ∧ t + (j : ℝ) ≤ T_hor ∧
      ¬ (φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)) + ε) := fun n ↦ by
    obtain ⟨E_dom, φ, hsol, h0, hinit, t, j, hmem, hhor, hviol⟩ :=
      hnot (min δ₁ (1 / ((n : ℝ) + 1))) (lt_min hδ₁_pos (by positivity))
    exact ⟨E_dom, φ, t, j, hsol, h0, hinit, hmem, hhor,
      fun ⟨hb1, hb2⟩ ↦ by have := hviol hb1; linarith⟩
  choose En φn Tn Jn hsol_n h0_n hinit_n hmem_n hhor_n hviol_n using hex
  have hS_all : ∀ n, ∀ p ∈ En n, p.1 ≤ Tn n → p.2 ≤ Jn n → φn n p ∈ S_trap := by
    intro n p hp hp1 hp2
    have hsol1 : (H.enlarge δ₁).IsCaratheodorySolution (En n) (φn n) :=
      (hsol_n n).enlarge_mono (min_le_left _ _)
    have hp_hor : p.1 + (p.2 : ℝ) ≤ T_hor := by
      have h2 : (p.2 : ℝ) ≤ (Jn n : ℝ) := by exact_mod_cast hp2
      linarith [hhor_n n]
    exact hδ₁_stay hsol1 (h0_n n) (hinit_n n) hp hp_hor
  have hρ_lim : Tendsto (fun n : ℕ ↦ min δ₁ (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ le_min hδ₁_pos.le (by positivity)) (fun _ ↦ min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hT_le : ∀ n, Tn n ≤ T_hor := fun n ↦ by
    linarith [hhor_n n, Nat.cast_nonneg (α := ℝ) (Jn n)]
  have hJ_le : ∀ n, Jn n ≤ Nat.floor T_hor := fun n ↦
    Nat.le_floor
      (by linarith [hhor_n n, (hsol_n n).isHybridTimeDomain.nonneg_of_mem (hmem_n n)])
  obtain ⟨sub, T, J, _, E_lim, φ_lim, _, hJ_eq, hT_lim, hlim_sol, h0_lim, hTJ_lim,
      _, _, _, _, _, h0_conv, hTJ_conv⟩ :=
    exists_subseq_prefix_caratheodoryLimit hH hS_comp
      (fun _ ↦ le_min hδ₁_pos.le (by positivity)) hρ_lim hsol_n hmem_n hT_le hJ_le hS_all
  have hinit_lim : φ_lim (0, 0) ∈ K₀ :=
    hK₀.isClosed.mem_of_tendsto h0_conv (Eventually.of_forall fun k ↦ hinit_n (sub k))
  have hnom_lim := hnom hlim_sol h0_lim (hK₀B hinit_lim) hTJ_lim
  have hω0_lim : Tendsto (fun k ↦ ω (φn (sub k) (0, 0))) atTop (𝓝 (ω (φ_lim (0, 0)))) :=
    (hω.continuousOn.continuousAt (hB_open.mem_nhds (hK₀B hinit_lim))).tendsto.comp h0_conv
  have hωTJ_lim : Tendsto (fun k ↦ ω (φn (sub k) (Tn (sub k), J))) atTop
      (𝓝 (ω (φ_lim (T, J)))) :=
    (hω.continuousOn.continuousAt (hB_open.mem_nhds hnom_lim.1)).tendsto.comp hTJ_conv
  have hs_lim : Tendsto (fun k ↦ Tn (sub k) + (J : ℝ)) atTop (𝓝 (T + (J : ℝ))) :=
    hT_lim.add tendsto_const_nhds
  have hpair_lim : Tendsto (fun k ↦ (ω (φn (sub k) (0, 0)), Tn (sub k) + (J : ℝ))) atTop
      (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (ω (φ_lim (0, 0)), T + (J : ℝ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hω0_lim.prodMk_nhds hs_lim)
      (Eventually.of_forall fun k ↦ ⟨hω.nonneg (hK₀B (hinit_n (sub k))),
        add_nonneg ((hsol_n (sub k)).isHybridTimeDomain.nonneg_of_mem (hmem_n (sub k)))
          (Nat.cast_nonneg J)⟩)
  have hβ_lim : Tendsto (fun k ↦ β (ω (φn (sub k) (0, 0))) (Tn (sub k) + (J : ℝ))) atTop
      (𝓝 (β (ω (φ_lim (0, 0))) (T + (J : ℝ)))) :=
    (hβ_cont (ω (φ_lim (0, 0)), T + (J : ℝ)) ⟨hω.nonneg (hK₀B hinit_lim),
      add_nonneg (hlim_sol.isHybridTimeDomain.nonneg_of_mem hTJ_lim)
        (Nat.cast_nonneg J)⟩).tendsto.comp hpair_lim
  have hviol_ge : ∀ k, β (ω (φn (sub k) (0, 0))) (Tn (sub k) + (J : ℝ)) + ε <
      ω (φn (sub k) (Tn (sub k), J)) := fun k ↦ by
    have hmem_B : φn (sub k) (Tn (sub k), J) ∈ B :=
      (hS_all (sub k) (Tn (sub k), J) (hJ_eq k ▸ hmem_n (sub k)) le_rfl (hJ_eq k).ge).1
    have hv := hviol_n (sub k); rw [hJ_eq k] at hv
    exact lt_of_not_ge fun hle ↦ hv ⟨hmem_B, hle⟩
  have hlim_ge : β (ω (φ_lim (0, 0))) (T + (J : ℝ)) + ε ≤ ω (φ_lim (T, J)) :=
    le_of_tendsto_of_tendsto (hβ_lim.add tendsto_const_nhds) hωTJ_lim
      (Eventually.of_forall fun k ↦ (hviol_ge k).le)
  linarith [hnom_lim.2]

/-- **Semiglobal Practical Robust $\mathcal{KL}$-Stability on Open Basins with Proper Indicators**:
Suppose `H` satisfies `SatisfiesBasicConditions` on a finite-dimensional real normed space `E`,
`B` is an open subset of `E`, `ω` is a proper indicator of `A` on `B`, `β` is a jointly continuous
relaxed class-$\mathcal{KL}$ function on `[0, ∞) × [0, ∞)`, and every Carathéodory solution
`(E_dom, φ)` of the nominal inclusion `H` starting in `B` remains in `B` and satisfies
`ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + j)`.
Then for every compact initial set `K ⊆ B` and every practical tolerance `κ > 0`, there exists
`δ > 0` such that every Carathéodory solution `(E_dom, φ)` of `H.enlarge δ` starting in `K`
remains in `B` and satisfies
`ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + j) + κ` for all `(t, j) ∈ E_dom`. -/
theorem robust_kl_bound_of_basin_enlarge [FiniteDimensional ℝ E] {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions)
    {A B : Set E} (hB_open : IsOpen B) {ω : E → ℝ} (hω : IsProperIndicatorOn ω A B)
    {β : ℝ → ℝ → ℝ} (hβ : IsRelaxedClassKL β)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hnom : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      H.IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ B →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
          φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)))
    {K : Set E} (hK : IsCompact K) (hKB : K ⊆ B) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > (0 : ℝ), ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      (H.enlarge δ).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
          φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)) + κ := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ _ _ _ h0 ↦ h0.elim⟩
  obtain ⟨x_max, _, hmax⟩ := hK.exists_isMaxOn hKne (hω.continuousOn.mono hKB)
  set r₀ : ℝ := max (ω x_max) 1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_ω : ∀ x ∈ K, ω x ≤ r₀ := fun x hx ↦ (hmax hx).trans (le_max_left _ _)
  obtain ⟨r_s, hr_s_pos, hr_s⟩ := hβ.exists_pos_forall_lt le_rfl (half_pos hκ)
  set r_in : ℝ := min (r_s / 2) (min (κ / 2) r₀)
  have hr_in_pos : 0 < r_in := lt_min (half_pos hr_s_pos) (lt_min (half_pos hκ) hr₀_pos)
  have hβ_rin : β r_in 0 < κ / 2 :=
    hr_s r_in ⟨hr_in_pos.le, (min_le_left _ _).trans_lt (half_lt_self hr_s_pos)⟩
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (hβ.tendsto_atTop_right hr₀_pos.le)
    (r_in / 2) (half_pos hr_in_pos)
  set T_star : ℝ := max T₁ 1
  have hT_pos : 0 < T_star := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hβ_Tstar : β r₀ T_star < r_in / 2 := by
    have h1 := hT₁ T_star (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg hr₀_pos.le hT_pos.le)] at h1
  let K_big : Set E := {x ∈ B | ω x ≤ r₀}
  have hKbig_comp : IsCompact K_big := hω.isCompact_sublevel_of_nonneg hr₀_pos.le
  have hKbig_sub : K_big ⊆ B := fun _ hx ↦ hx.1
  have hK_sub_big : K ⊆ K_big := fun x hx ↦ ⟨hKB hx, hK_ω x hx⟩
  set ε_fin : ℝ := min (κ / 2) (r_in / 2)
  have hε_fin_pos : 0 < ε_fin := lt_min (half_pos hκ) (half_pos hr_in_pos)
  obtain ⟨δ, hδ_pos, hfin⟩ := finite_horizon_robust_kl_bound hH hB_open hω hβ hβ_cont hnom
    hKbig_comp hKbig_sub (T_hor := T_star + 1) (ε := ε_fin) hε_fin_pos
  refine ⟨δ, hδ_pos, fun E_dom φ hsol h0 hinit t j hp ↦ ?_⟩
  have hshort_step : ∀ {ta t' : ℝ} {ja j' : ℕ},
      (ta, ja) ∈ E_dom → (t', j') ∈ E_dom → ta ≤ t' → ja ≤ j' →
      φ (ta, ja) ∈ B → ω (φ (ta, ja)) ≤ r_in →
      (t' + (j' : ℝ)) - (ta + (ja : ℝ)) ≤ T_star + 1 →
      φ (t', j') ∈ B ∧ ω (φ (t', j')) ≤ κ :=
    fun {ta t' ja j'} hta ht' htat hjaj htaB hta_ω hshort ↦ by
      have hsh := hsol.shiftHybridDomain hta
      have h0_sh := zero_mem_shiftHybridDomain_of_mem hta
      have hp_sh : (t' - ta, j' - ja) ∈ Dynamics.shiftHybridDomain E_dom ta ja := by
        simp [sub_nonneg.mpr htat, add_sub_cancel, Nat.add_sub_of_le hjaj, ht']
      have hinit_sh : φ (ta + 0, ja + 0) ∈ K_big := by
        simpa using ⟨htaB, hta_ω.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
      have hhor_sh : (t' - ta) + ((j' - ja : ℕ) : ℝ) ≤ T_star + 1 := by
        rw [Nat.cast_sub hjaj]; linarith
      have hb := hfin hsh h0_sh hinit_sh hp_sh hhor_sh
      rw [show (ta + (t' - ta), ja + (j' - ja)) = (t', j') from
        Prod.ext (add_sub_cancel ta t') (Nat.add_sub_of_le hjaj),
        show (ta + 0, ja + 0) = (ta, ja) by simp] at hb
      refine ⟨hb.1, hb.2.trans ?_⟩
      have hβ_le : β (ω (φ (ta, ja))) (t' - ta + ((j' - ja : ℕ) : ℝ)) ≤ β r_in 0 :=
        hβ.le_of_le_of_ge (hω.nonneg htaB) hta_ω le_rfl
          (add_nonneg (sub_nonneg.mpr htat) (Nat.cast_nonneg _))
      linarith [hβ_rin, min_le_left (κ / 2) (r_in / 2)]
  have htrap_tail : ∀ m : ℕ, ∀ ⦃ta t : ℝ⦄ ⦃ja j : ℕ⦄,
      (ta, ja) ∈ E_dom → (t, j) ∈ E_dom → ta ≤ t → ja ≤ j →
      φ (ta, ja) ∈ B → ω (φ (ta, ja)) ≤ r_in →
      (t + (j : ℝ)) - (ta + (ja : ℝ)) ≤ ((m : ℝ) + 1) * T_star + 1 →
      φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ κ := by
    intro m; induction m with
    | zero =>
      intro ta t ja j hta ht htat hjaj htaB hta_ω hspan
      exact hshort_step hta ht htat hjaj htaB hta_ω
        (by simp only [Nat.cast_zero, zero_add, one_mul] at hspan; exact hspan)
    | succ m ih =>
      intro ta t ja j hta ht htat hjaj htaB hta_ω hspan
      by_cases hshort : (t + (j : ℝ)) - (ta + (ja : ℝ)) ≤ T_star + 1
      · exact hshort_step hta ht htat hjaj htaB hta_ω hshort
      · push Not at hshort
        obtain ⟨s, k, hsk, htas, hst, hjak, hkj, hsk_lo, hsk_hi⟩ :=
          Dynamics.IsHybridTimeDomain.exists_step_le_add hsol.isHybridTimeDomain
            hta ht htat hjaj hT_pos (by linarith)
        have hsh := hsol.shiftHybridDomain hta
        have h0_sh := zero_mem_shiftHybridDomain_of_mem hta
        have hsk_sh : (s - ta, k - ja) ∈ Dynamics.shiftHybridDomain E_dom ta ja := by
          simp [sub_nonneg.mpr htas, add_sub_cancel, Nat.add_sub_of_le hjak, hsk]
        have hinit_sh : φ (ta + 0, ja + 0) ∈ K_big := by
          simpa using ⟨htaB, hta_ω.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
        have hhor_sh : (s - ta) + ((k - ja : ℕ) : ℝ) ≤ T_star + 1 := by
          rw [Nat.cast_sub hjak]; linarith
        have hb := hfin hsh h0_sh hinit_sh hsk_sh hhor_sh
        rw [show (ta + (s - ta), ja + (k - ja)) = (s, k) from
          Prod.ext (add_sub_cancel ta s) (Nat.add_sub_of_le hjak),
          show (ta + 0, ja + 0) = (ta, ja) by simp] at hb
        have hsk_ω : ω (φ (s, k)) ≤ r_in := by
          have hts_ge : T_star ≤ s - ta + ((k - ja : ℕ) : ℝ) := by
            rw [Nat.cast_sub hjak]; linarith
          have hβ_le : β (ω (φ (ta, ja))) (s - ta + ((k - ja : ℕ) : ℝ)) ≤ β r₀ T_star :=
            hβ.le_of_le_of_ge (hω.nonneg htaB)
              (hta_ω.trans ((min_le_right _ _).trans (min_le_right _ _))) hT_pos.le hts_ge
          linarith [hb.2, hβ_Tstar, min_le_right (κ / 2) (r_in / 2)]
        exact ih hsk ht hst hkj hb.1 hsk_ω (by push_cast at hspan; linarith)
  by_cases hshort : t + (j : ℝ) ≤ T_star + 1
  · have hb := hfin hsol h0 (hK_sub_big hinit) hp hshort
    exact ⟨hb.1, hb.2.trans (by linarith [min_le_left (κ / 2) (r_in / 2)])⟩
  · push Not at hshort
    have ht0 : 0 ≤ t := hsol.isHybridTimeDomain.nonneg_of_mem hp
    obtain ⟨s, k, hsk, _, hst, _, hkj, hsk_lo, hsk_hi⟩ :=
      Dynamics.IsHybridTimeDomain.exists_step_le_add hsol.isHybridTimeDomain
        h0 hp ht0 (Nat.zero_le j) hT_pos (by simp; linarith)
    simp only [Nat.cast_zero, zero_add] at hsk_lo hsk_hi
    have hb := hfin hsol h0 (hK_sub_big hinit) hsk hsk_hi
    have hsk_ω : ω (φ (s, k)) ≤ r_in := by
      have hβ_le : β (ω (φ (0, 0))) (s + (k : ℝ)) ≤ β r₀ T_star :=
        hβ.le_of_le_of_ge (hω.nonneg (hKB hinit)) (hK_ω _ hinit) hT_pos.le hsk_lo
      linarith [hb.2, hβ_Tstar, min_le_right (κ / 2) (r_in / 2)]
    obtain ⟨m, hm⟩ := exists_nat_gt (((t + (j : ℝ)) - (s + (k : ℝ))) / T_star)
    have hspan : (t + (j : ℝ)) - (s + (k : ℝ)) ≤ ((m : ℝ) + 1) * T_star + 1 := by
      linarith [(div_lt_iff₀ hT_pos).mp hm]
    have htail := htrap_tail m hsk hp hst hkj hb.1 hsk_ω hspan
    have hβ_nn : 0 ≤ β (ω (φ (0, 0))) (t + (j : ℝ)) :=
      hβ.nonneg (hω.nonneg (hKB hinit)) (add_nonneg ht0 (Nat.cast_nonneg j))
    exact ⟨htail.1, by linarith [htail.2]⟩

/-- State-dependent perturbation version of `robust_kl_bound_of_basin_enlarge`: for any
state-dependent perturbation radius `ρ : E → ℝ` bounded above by `δ`, every Carathéodory
solution of `H.enlargeState ρ` starting in compact `K ⊆ B` stays in `B` and satisfies the
practical $\mathcal{KL}$ bound. -/
theorem robust_kl_bound_of_enlargeState [FiniteDimensional ℝ E] {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions)
    {A B : Set E} (hB_open : IsOpen B) {ω : E → ℝ} (hω : IsProperIndicatorOn ω A B)
    {β : ℝ → ℝ → ℝ} (hβ : IsRelaxedClassKL β)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hnom : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      H.IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ B →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
          φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)))
    {K : Set E} (hK : IsCompact K) (hKB : K ⊆ B) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > (0 : ℝ), ∀ (ρ : E → ℝ), (∀ x, ρ x ≤ δ) →
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
        (H.enlargeState ρ).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)) + κ := by
  obtain ⟨δ, hδ, hbd⟩ :=
    robust_kl_bound_of_basin_enlarge hH hB_open hω hβ hβ_cont hnom hK hKB hκ
  exact ⟨δ, hδ, fun ρ hρ _ φ hsol h0 hinit _ _ hp ↦
    hbd (hsol.enlarge_of_enlargeState fun p _ ↦ hρ (φ p)) h0 hinit hp⟩

/-- Scaled state-dependent perturbation corollary (`x ↦ c * ρ₀ x`): if `ρ₀` is bounded above by
`Mρ` on `E`, small scalings `c ∈ [0, c*]` preserve semiglobal practical $\mathcal{KL}$-stability. -/
theorem robust_kl_bound_of_scaled_continuous [FiniteDimensional ℝ E] {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions) {A B : Set E} (hB_open : IsOpen B) {ω : E → ℝ}
    (hω : IsProperIndicatorOn ω A B) {β : ℝ → ℝ → ℝ} (hβ : IsRelaxedClassKL β)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hnom : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      H.IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ B →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
          φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)))
    {ρ₀ : E → ℝ} {Mρ : ℝ} (hρ₀_le : ∀ x, ρ₀ x ≤ Mρ)
    {K : Set E} (hK : IsCompact K) (hKB : K ⊆ B) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c_star > (0 : ℝ), ∀ c ∈ Set.Icc (0 : ℝ) c_star,
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
        (H.enlargeState (fun x ↦ c * ρ₀ x)).IsCaratheodorySolution E_dom φ →
        (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)) + κ := by
  obtain ⟨δ, hδ, hbd⟩ :=
    robust_kl_bound_of_enlargeState hH hB_open hω hβ hβ_cont hnom hK hKB hκ
  set M' : ℝ := max Mρ 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨δ / M', div_pos hδ hM'_pos, fun c hc _ _ hsol h0 hinit _ _ hp ↦
    hbd (fun x ↦ c * ρ₀ x) (fun x ↦ ?_) hsol h0 hinit hp⟩
  calc c * ρ₀ x ≤ c * M' := mul_le_mul_of_nonneg_left ((hρ₀_le x).trans (le_max_left _ _)) hc.1
    _ ≤ (δ / M') * M' := mul_le_mul_of_nonneg_right hc.2 hM'_pos.le
    _ = δ := div_mul_cancel₀ δ hM'_pos.ne'

/-- Global specialization of `robust_kl_bound_of_basin_enlarge` to `B = Set.univ`. -/
theorem exists_pos_delta_enlarge_kl_bound_univ [FiniteDimensional ℝ E] {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions) {A : Set E} {ω : E → ℝ}
    (hω : IsProperIndicatorOn ω A Set.univ) {β : ℝ → ℝ → ℝ} (hβ : IsRelaxedClassKL β)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hnom : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      H.IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
          ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)))
    {K : Set E} (hK : IsCompact K) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > (0 : ℝ), ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      (H.enlarge δ).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
          ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)) + κ := by
  obtain ⟨δ, hδ, hbd⟩ := robust_kl_bound_of_basin_enlarge hH isOpen_univ hω hβ hβ_cont
    (fun _ _ hsol h0 _ _ _ hp ↦ ⟨Set.mem_univ _, hnom hsol h0 hp⟩) hK (Set.subset_univ _) hκ
  exact ⟨δ, hδ, fun _ _ hsol h0 hinit _ _ hp ↦ (hbd hsol h0 hinit hp).2⟩

/-- **Euclidean distance semiglobal practical robust $\mathcal{KL}$-stability from
`IsCaratheodoryUGpAS`**. -/
theorem exists_pos_delta_enlarge_infDist_kl_bound [FiniteDimensional ℝ E] {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions) {A : Set E} (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hug : H.IsCaratheodoryUGpAS A) :
    ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
      ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
      ∀ {K : Set E}, IsCompact K → ∀ {κ : ℝ}, 0 < κ →
        ∃ δ > (0 : ℝ), ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
          (H.enlarge δ).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
            ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
              Metric.infDist (φ (t, j)) A ≤
                β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) + κ := by
  obtain ⟨β, hβ_kl, hβ_cont, hnom⟩ := hug.exists_continuousOn_isRelaxedClassKL
  refine ⟨β, hβ_kl, hβ_cont, fun {K} hK {κ} hκ ↦ ?_⟩
  exact exists_pos_delta_enlarge_kl_bound_univ hH
    (isProperIndicatorOn_infDist_univ hA_comp hA_ne) hβ_kl hβ_cont hnom hK hκ

/-- **Classical deterministic specialization of `exists_pos_delta_enlarge_infDist_kl_bound`**. -/
theorem exists_pos_delta_enlarge_infDist_kl_bound_ofDeterministic [FiniteDimensional ℝ E]
    {C D : Set E} {f g : E → E}
    (hC : IsClosed C) (hD : IsClosed D) (hf : ContinuousOn f C) (hg : ContinuousOn g D)
    {A : Set E} (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hug : (ofDeterministic C f D g).IsUGpAS A) :
    ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
      ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
      ∀ {K : Set E}, IsCompact K → ∀ {κ : ℝ}, 0 < κ →
        ∃ δ > (0 : ℝ), ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
          ((ofDeterministic C f D g).enlarge δ).IsSolution E_dom φ →
          (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
            ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
              Metric.infDist (φ (t, j)) A ≤
                β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) + κ := by
  have hH := satisfiesBasicConditions_ofDeterministic hC hD hf hg
  have hcar_ug := (isCaratheodoryUGpAS_ofDeterministic_iff hC hf).mpr hug
  obtain ⟨β, hβ_kl, hβ_cont, hrob⟩ :=
    exists_pos_delta_enlarge_infDist_kl_bound hH hA_comp hA_ne hcar_ug
  refine ⟨β, hβ_kl, hβ_cont, fun {K} hK {κ} hκ ↦ ?_⟩
  obtain ⟨δ, hδ, hbd⟩ := hrob hK hκ
  exact ⟨δ, hδ, fun _ _ hsol h0 hinit _ _ hp ↦
    hbd (hsol.isCaratheodorySolution_enlarge hδ.le hH.isClosed_flowSet
      hH.isLocallyBoundedSetValuedOn_flowMap) h0 hinit hp⟩

end GraphicalCompactnessAndRobustKL

end HybridInclusion

end Dynamics
