module

public import PaperLib.Dynamics.Ergodic.NonlinearMarkovChain.Convergence

/-!
# Centered Convergence and Uniqueness for Uniformly Connected Nonlinear Markov Chains

This module establishes centered orbit convergence and uniqueness up to basepoint shift for
monotone, $\ell^\infty$-non-expansive, uniformly connected nonlinear Markov chains on closed
constant-shift-invariant domains $\Omega \subseteq (X \to \mathbb{R})$ and globally on
$X \to \mathbb{R}$, without assuming constant additivity.

The proof decomposes subsequence behavior modulo the uniform connectedness step $n_0$ into three
asymptotic regimes for the anchor sequence $(P^{m_k n_0 + i} f)(x_0)$: bounded (reducing to fixed
points of $P^{n_0}$), diverging to $+\infty$ (passing to the constant-additive recession operator
$Q u(x) = \inf_{r \in \mathbb{R}} (P^{n_0}(u + r \mathbf{1})(x) - r)$), and diverging to $-\infty$
(reduced to the $+\infty$ regime via order-preserving negation conjugation $\tilde{P}(u) = -P(-u)$).
Combining uniqueness of centered cluster points with properness of closed subsets $\Omega \subseteq
\mathbb{R}^X$ and bounded step sizes yields full centered orbit convergence.

## Main declarations

- `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_of_isNLMCUniformConnectedOn`: centered orbit
  convergence on an admissible domain $\Omega$ under monotonicity, $\ell^\infty$ non-expansion,
  and uniform connectedness.
- `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_unique_of_isNLMCUniformConnectedOn`: uniqueness of
  centered limits up to basepoint shift on $\Omega$ under uniform connectedness.
- `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_of_isNLMCUniformConnected`: global centered orbit
  convergence on $X \to \mathbb{R}$ under monotonicity, $\ell^\infty$ non-expansion, and uniform
  connectedness.
- `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_unique_of_isNLMCUniformConnected`: global uniqueness
  of centered limits up to basepoint shift on $X \to \mathbb{R}$ under uniform connectedness.

## Source correspondence

- Theorem `\label{thm:nlmc-uc-convergence-on}`:
  `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_of_isNLMCUniformConnectedOn`
- Theorem `\label{thm:nlmc-uc-unique-on}`:
  `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_unique_of_isNLMCUniformConnectedOn`
- Corollary `\label{cor:nlmc-uc-convergence-global}`:
  `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_of_isNLMCUniformConnected`
- Corollary `\label{cor:nlmc-uc-unique-global}`:
  `PaperLib.Dynamics.tendsto_nlmcCenteredOrbit_unique_of_isNLMCUniformConnected`
-/

public section

namespace PaperLib.Dynamics

open Filter Set Metric

section Helpers

variable {X : Type*}

private noncomputable def maxDiff [Fintype X] [Nonempty X] (f : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

private theorem le_maxDiff [Fintype X] [Nonempty X] (f : X → ℝ) (x : X) : f x ≤ maxDiff f :=
  Finset.le_sup' f (Finset.mem_univ x)

private theorem exists_eq_maxDiff [Fintype X] [Nonempty X] (f : X → ℝ) :
    ∃ x : X, f x = maxDiff f :=
  let ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f; ⟨x, hx.symm⟩

private theorem continuous_maxDiff [Fintype X] [Nonempty X] : Continuous (maxDiff (X := X)) := by
  refine continuous_iff_continuousAt.2 fun f ↦ Metric.continuousAt_iff.2 fun ε hε ↦
    ⟨ε, hε, fun {g} hgf ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hn : ‖g - f‖ < ε := by simpa [dist_eq_norm] using hgf
  have h1 : maxDiff g ≤ maxDiff f + ‖g - f‖ := by
    rcases exists_eq_maxDiff g with ⟨x, hx⟩
    have hle : |g x - f x| ≤ ‖g - f‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (g - f) x
    linarith [le_abs_self (g x - f x), le_maxDiff f x]
  have h2 : maxDiff f ≤ maxDiff g + ‖g - f‖ := by
    rcases exists_eq_maxDiff f with ⟨x, hx⟩
    have hle : |g x - f x| ≤ ‖g - f‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (g - f) x
    linarith [neg_le_abs (g x - f x), le_maxDiff g x]
  exact ⟨by linarith, by linarith⟩

private noncomputable def minDiff [Fintype X] [Nonempty X] (f : X → ℝ) : ℝ :=
  -maxDiff (fun x ↦ -f x)

private theorem minDiff_le [Fintype X] [Nonempty X] (f : X → ℝ) (x : X) : minDiff f ≤ f x := by
  dsimp only [minDiff]; linarith [le_maxDiff (fun y ↦ -f y) x]

private theorem antitone_maxDiff_sub_iterateOn_of_nonneg [Fintype X] [Nonempty X]
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (hΩ : IsShiftInvariantSet Ω)
    (hmaps : MapsTo P Ω Ω) (hmono : MonotoneOn P Ω) (hnonexp : IsSupNonexpansiveOn P Ω)
    {f : X → ℝ} (hf : f ∈ Ω)
    (hpos : ∀ n : ℕ, 0 ≤ maxDiff (fun x ↦ (P^[n + 1] f) x - (P^[n] f) x)) :
    Antitone (fun n : ℕ ↦ maxDiff (fun x ↦ (P^[n + 1] f) x - (P^[n] f) x)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rcases exists_eq_maxDiff (fun x ↦ (P^[n + 2] f) x - (P^[n + 1] f) x) with ⟨x, hx⟩
    set lam := maxDiff (fun y ↦ (P^[n + 1] f) y - (P^[n] f) y)
    have hle : P^[n + 1] f ≤ fun y ↦ (P^[n] f) y + lam := fun y ↦ by
      linarith [le_maxDiff (fun z ↦ (P^[n + 1] f) z - (P^[n] f) z) y]
    have hP₁ : (P^[n + 2] f) x ≤ P (fun y ↦ (P^[n] f) y + lam) x := by
      rw [Function.iterate_succ_apply' P (n + 1) f]
      exact hmono (hmaps.iterate (n + 1) hf) (hΩ.add_const (hmaps.iterate n hf) lam) hle x
    have hP₂ : P (fun y ↦ (P^[n] f) y + lam) x ≤ (P^[n + 1] f) x + lam := by
      rw [Function.iterate_succ_apply' P n f]
      exact hnonexp.add_const_le hΩ (hmaps.iterate n hf) (hpos n) x
    linarith

private theorem unbounded_above_subseq (s : ℕ → ℝ) (hnot : ¬ BddAbove (Set.range s)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k ↦ s (ψ k)) atTop atTop := by
  have hmax : ∀ K : ℕ, ∃ k ≥ K, (K : ℝ) < s k := fun K ↦ by
    by_contra hno; push Not at hno; apply hnot
    refine ⟨max (K : ℝ) (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (K + 1) ↦ s j.1)), ?_⟩
    rintro _ ⟨k, rfl⟩; by_cases hk : k < K
    · exact (Finset.le_sup' (fun j : Fin (K + 1) ↦ s j.1)
        (Finset.mem_univ ⟨k, by omega⟩)).trans (le_max_right _ _)
    · exact (hno k (by omega)).trans (le_max_left _ _)
  choose ψ₀ hψ₀_ge hψ₀_lt using hmax
  let ψ : ℕ → ℕ := Nat.rec (ψ₀ 0) fun k prev ↦ ψ₀ (max (k + 1) (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
    change ψ k < ψ₀ (max (k + 1) (ψ k + 1))
    have := hψ₀_ge (max (k + 1) (ψ k + 1))
    omega
  refine ⟨ψ, hψ_mono, tendsto_atTop.2 fun B ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt B
  refine eventually_atTop.2 ⟨K + 1, fun k hk ↦ ?_⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change B ≤ s (ψ₀ (max (k' + 1) (ψ k' + 1)))
  have hlt := hψ₀_lt (max (k' + 1) (ψ k' + 1))
  have hle : (K : ℝ) ≤ (max (k' + 1) (ψ k' + 1) : ℕ) := by
    exact_mod_cast (by omega : K ≤ max (k' + 1) (ψ k' + 1))
  linarith

private theorem extract_subseq_regime [Finite X] {P : (X → ℝ) → (X → ℝ)} {n₀ : ℕ} (hn₀ : 0 < n₀)
    (f g : X → ℝ) (x₀ : X) (hcluster : MapClusterPt g atTop (nlmcCenteredOrbit P f x₀)) :
    ∃ (i : ℕ) (mseq : ℕ → ℕ), i < n₀ ∧ StrictMono mseq ∧
      Tendsto (fun k ↦ nlmcCenteredOrbit P f x₀ (mseq k * n₀ + i)) atTop (nhds g) ∧
      ((∃ a : ℝ, Tendsto (fun k ↦ (P^[mseq k * n₀ + i] f) x₀) atTop (nhds a)) ∨
        Tendsto (fun k ↦ (P^[mseq k * n₀ + i] f) x₀) atTop atTop ∨
        Tendsto (fun k ↦ -(P^[mseq k * n₀ + i] f) x₀) atTop atTop) := by
  classical
  let _ := Fintype.ofFinite X
  have hsub : ∀ k : ℕ, ∃ n ≥ k, ‖nlmcCenteredOrbit P f x₀ n - g‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    rcases (Filter.frequently_atTop.1 ((mapClusterPt_iff_frequently.1 hcluster) _
      (Metric.ball_mem_nhds g (by positivity : 0 < 1 / ((k : ℝ) + 1))))) k with ⟨n, hn, hm⟩
    exact ⟨n, hn, by simpa [Metric.mem_ball, dist_eq_norm] using hm⟩
  choose n_raw hn_ge hn_lt using hsub
  let seq : ℕ → ℕ := Nat.rec (n_raw 0) fun k prev ↦ n_raw (max (k + 1) (prev + 1))
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun k ↦ by
    change seq k < n_raw (max (k + 1) (seq k + 1))
    have := hn_ge (max (k + 1) (seq k + 1))
    omega
  have hseq_tend : Tendsto (fun k ↦ nlmcCenteredOrbit P f x₀ (seq k)) atTop (nhds g) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K + 1, fun k hk ↦ ?_⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hden : (1 : ℝ) / ((max (k' + 1) (seq k' + 1) : ℕ) + 1 : ℝ) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : K + 1 ≤ max (k' + 1) (seq k' + 1) + 1))
    change dist (nlmcCenteredOrbit P f x₀ (n_raw (max (k' + 1) (seq k' + 1)))) g < ε
    rw [dist_eq_norm]; exact (hn_lt (max (k' + 1) (seq k' + 1))).trans (hden.trans_lt hK)
  have hmod_inf : ∃ i < n₀, Set.Infinite {k : ℕ | seq k % n₀ = i} := by
    by_contra hfin; push Not at hfin
    have hu : (Set.univ : Set ℕ) = ⋃ i : Fin n₀, {k : ℕ | seq k % n₀ = i.1} := by
      ext k; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact ⟨⟨seq k % n₀, Nat.mod_lt _ hn₀⟩, rfl⟩
    exact Set.infinite_univ (hu ▸ Set.finite_iUnion fun (i : Fin n₀) ↦ hfin i.1 i.2)
  rcases hmod_inf with ⟨i, hi, hinf⟩
  have hnext_ex : ∀ M : ℕ, ∃ k > M, seq k % n₀ = i := fun M ↦ by
    rcases hinf.exists_gt M with ⟨k, hk_mem, hk_gt⟩
    exact ⟨k, hk_gt, hk_mem⟩
  choose next hnext_gt hnext_mod using hnext_ex
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next prev
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k)
  have hφ_mod : ∀ k : ℕ, seq (φ k) % n₀ = i
    | 0 => hnext_mod 0
    | k + 1 => hnext_mod (φ k)
  let mseq : ℕ → ℕ := fun k ↦ seq (φ k) / n₀
  have hmseq_eq : ∀ k : ℕ, mseq k * n₀ + i = seq (φ k) := fun k ↦ by
    have hmod := hφ_mod k
    have hdiv : (seq (φ k) / n₀) * n₀ + seq (φ k) % n₀ = seq (φ k) := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    dsimp only [mseq]; omega
  have hmseq_mono : StrictMono mseq := strictMono_nat_of_lt_succ fun k ↦ by
    have := hseq_mono (hφ_mono (Nat.lt_succ_self k))
    have := hmseq_eq k; have := hmseq_eq (k + 1); nlinarith
  have hm_tend : Tendsto (fun k ↦ nlmcCenteredOrbit P f x₀ (mseq k * n₀ + i)) atTop (nhds g) := by
    simp_rw [hmseq_eq]; exact hseq_tend.comp hφ_mono.tendsto_atTop
  let rseq : ℕ → ℝ := fun k ↦ (P^[mseq k * n₀ + i] f) x₀
  by_cases ha : BddAbove (Set.range rseq)
  · by_cases hb : BddBelow (Set.range rseq)
    · rcases ha with ⟨M₁, hM₁⟩; rcases hb with ⟨M₂, hM₂⟩
      have hr_mem : ∀ k, rseq k ∈ Metric.closedBall (0 : ℝ) (max |M₁| |M₂|) := fun k ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        exact ⟨by linarith [hM₂ ⟨k, rfl⟩, neg_abs_le M₂, le_max_right |M₁| |M₂|],
          by linarith [hM₁ ⟨k, rfl⟩, le_abs_self M₁, le_max_left |M₁| |M₂|]⟩
      rcases (isCompact_closedBall (0 : ℝ) (max |M₁| |M₂|)).tendsto_subseq hr_mem with
        ⟨a, _, ψ, hψ, ha_tend⟩
      refine ⟨i, mseq ∘ ψ, hi, hmseq_mono.comp hψ, ?_, Or.inl ⟨a, ha_tend⟩⟩
      exact hm_tend.comp hψ.tendsto_atTop
    · rcases unbounded_above_subseq (fun k ↦ -rseq k) (fun ⟨B, hB⟩ ↦
        hb ⟨-B, by rintro _ ⟨k, rfl⟩; linarith [hB ⟨k, rfl⟩]⟩) with ⟨ψ, hψ, hneg⟩
      refine ⟨i, mseq ∘ ψ, hi, hmseq_mono.comp hψ, ?_, Or.inr (Or.inr hneg)⟩
      exact hm_tend.comp hψ.tendsto_atTop
  · rcases unbounded_above_subseq rseq ha with ⟨ψ, hψ, hpos⟩
    exact ⟨i, mseq ∘ ψ, hi, hmseq_mono.comp hψ, hm_tend.comp hψ.tendsto_atTop,
      Or.inr (Or.inl hpos)⟩

private theorem norm_iterate_sub_iterate_add_le [Fintype X] {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hmaps : MapsTo P Ω Ω) (hnonexp : IsSupNonexpansiveOn P Ω)
    {f : X → ℝ} (hf : f ∈ Ω) {n₀ : ℕ} (hn₀ : 0 < n₀) (i n : ℕ) :
    ‖P^[n] f - (P^[n₀])^[n / n₀] (P^[i] f)‖ ≤ n₀ * ‖P f - f‖ + ‖f - P^[i] f‖ := by
  have h1 : ‖P^[n] f - P^[n + i] f‖ ≤ ‖f - P^[i] f‖ := by
    have := hnonexp.iterate hmaps n hf (hmaps.iterate i hf)
    rwa [← Function.iterate_add_apply] at this
  have h2 : ‖P^[n + i] f - (P^[n₀])^[n / n₀] (P^[i] f)‖ ≤ n₀ * ‖P f - f‖ := by
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mul_comm n₀ (n / n₀)]
    have hsum : ∀ d : ℕ, ‖P^[(n / n₀) * n₀ + i + d] f - P^[(n / n₀) * n₀ + i] f‖ ≤
        d * ‖P f - f‖ := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
          have hs : ‖P^[(n / n₀) * n₀ + i + (d + 1)] f - P^[(n / n₀) * n₀ + i + d] f‖ ≤
              ‖P f - f‖ := by
            have := hnonexp.iterate hmaps ((n / n₀) * n₀ + i + d) (hmaps hf) hf
            rwa [← Function.iterate_succ_apply P ((n / n₀) * n₀ + i + d) f,
              show ((n / n₀) * n₀ + i + d).succ = (n / n₀) * n₀ + i + (d + 1) by omega] at this
          have htri := norm_add_le
            (P^[(n / n₀) * n₀ + i + (d + 1)] f - P^[(n / n₀) * n₀ + i + d] f)
            (P^[(n / n₀) * n₀ + i + d] f - P^[(n / n₀) * n₀ + i] f)
          rw [sub_add_sub_cancel] at htri; push_cast; linarith
    have hdiv : (n / n₀) * n₀ + n % n₀ = n := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hmod : n % n₀ < n₀ := Nat.mod_lt n hn₀
    have hltq : ((n % n₀ : ℕ) : ℝ) ≤ n₀ := by exact_mod_cast le_of_lt hmod
    have hd := hsum (n % n₀)
    rw [show (n / n₀) * n₀ + i + n % n₀ = n + i by omega] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right hltq (norm_nonneg _))
  have htri := norm_add_le (P^[n] f - P^[n + i] f) (P^[n + i] f - (P^[n₀])^[n / n₀] (P^[i] f))
  rw [sub_add_sub_cancel] at htri; linarith

private theorem abs_iterate_le_of_bdd_subseq [Fintype X] {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hmaps : MapsTo P Ω Ω) (hnonexp : IsSupNonexpansiveOn P Ω)
    {n₀ i : ℕ} (hn₀ : 0 < n₀) {f₁ f₂ : X → ℝ} (hf₁ : f₁ ∈ Ω) (hf₂ : f₂ ∈ Ω)
    {B : ℝ} (hB : ∀ m : ℕ, ‖(P^[n₀])^[m] (P^[i] f₁)‖ ≤ B) (x : X) (n : ℕ) :
    |(P^[n] f₂) x| ≤ B + n₀ * ‖P f₁ - f₁‖ + ‖f₁ - P^[i] f₁‖ + ‖f₂ - f₁‖ := by
  have hni := norm_iterate_sub_iterate_add_le hmaps hnonexp hf₁ hn₀ i n
  have htri := norm_add_le (P^[n] f₁ - (P^[n₀])^[n / n₀] (P^[i] f₁))
    ((P^[n₀])^[n / n₀] (P^[i] f₁))
  rw [sub_add_cancel] at htri
  have hn1 : ‖P^[n] f₁‖ ≤ B + n₀ * ‖P f₁ - f₁‖ + ‖f₁ - P^[i] f₁‖ := by linarith [hB (n / n₀)]
  have hx1 : |(P^[n] f₂) x - (P^[n] f₁) x| ≤ ‖f₂ - f₁‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ x).trans (hnonexp.iterate hmaps n hf₂ hf₁)
  have hx2 : |(P^[n] f₁) x| ≤ B + n₀ * ‖P f₁ - f₁‖ + ‖f₁ - P^[i] f₁‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (P^[n] f₁) x).trans hn1
  rw [abs_le]
  exact ⟨by linarith [(abs_le.1 hx1).1, (abs_le.1 hx2).1],
    by linarith [(abs_le.1 hx1).2, (abs_le.1 hx2).2]⟩

private theorem bdd_norm_of_tendsto [Fintype X] {u : ℕ → X → ℝ} {g : X → ℝ}
    (ht : Tendsto u atTop (nhds g)) : ∃ B : ℝ, ∀ m : ℕ, ‖u m‖ ≤ B := by
  rcases (Metric.tendsto_atTop.1 ht) 1 one_pos with ⟨M, hM⟩
  refine ⟨max (‖g‖ + 1) (Finset.univ.sup' Finset.univ_nonempty
    (fun m : Fin (M + 1) ↦ ‖u m.1‖)), fun m ↦ ?_⟩
  by_cases hm : m ≤ M
  · exact (Finset.le_sup' (fun m : Fin (M + 1) ↦ ‖u m.1‖)
      (Finset.mem_univ ⟨m, by omega⟩)).trans (le_max_right _ _)
  · have htri := norm_add_le g (u m - g); rw [add_sub_cancel] at htri
    have hlt : ‖u m - g‖ < 1 := by simpa [dist_eq_norm] using hM m (by omega)
    exact (by linarith : ‖u m‖ ≤ ‖g‖ + 1).trans (le_max_left _ _)

private def negConj (P : (X → ℝ) → (X → ℝ)) (u : X → ℝ) : X → ℝ := -P (-u)

private theorem negConj_iterate (P : (X → ℝ) → (X → ℝ)) :
    ∀ (n : ℕ) (u : X → ℝ), (negConj P)^[n] u = -P^[n] (-u)
  | 0, _ => by simp
  | n + 1, u => by
      rw [Function.iterate_succ_apply', negConj_iterate P n u, Function.iterate_succ_apply']
      simp [negConj]

private theorem negConj_mapsTo {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hmaps : MapsTo P Ω Ω) : MapsTo (negConj P) (Neg.neg '' Ω) (Neg.neg '' Ω) := by
  rintro _ ⟨u, hu, rfl⟩; exact ⟨P u, hmaps hu, by simp [negConj]⟩

private theorem negConj_monotoneOn {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hmono : MonotoneOn P Ω) : MonotoneOn (negConj P) (Neg.neg '' Ω) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv x
  have hvu : v ≤ u := fun y ↦ neg_le_neg_iff.1 (huv y)
  simp only [negConj, Pi.neg_apply, neg_neg, neg_le_neg_iff]; exact hmono hv hu hvu x

private theorem negConj_isSupNonexpansiveOn [Fintype X] {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hnonexp : IsSupNonexpansiveOn P Ω) :
    IsSupNonexpansiveOn (negConj P) (Neg.neg '' Ω) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have h1 : negConj P (-u) - negConj P (-v) = -(P u - P v) := by ext x; simp [negConj]; ring
  have h2 : (-u : X → ℝ) - (-v) = -(u - v) := by ext x; simp; ring
  rw [h1, h2, norm_neg, norm_neg]; exact hnonexp hu hv

private theorem negConj_isUniformConnectedWithOn {n₀ : ℕ} {ε₀ : ℝ}
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hconn : IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω) :
    IsNLMCUniformConnectedWithOn n₀ ε₀ (negConj P) (Neg.neg '' Ω) := by
  refine ⟨hconn.1, hconn.2.1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ x δ hδ huv hvx y
  have huv' : u ≤ v := fun z ↦ neg_le_neg_iff.1 (huv z)
  have hux : u x + δ ≤ v x := by simp only [Pi.neg_apply] at hvx; linarith
  have hstep := hconn.2.2 hv hu x δ hδ huv' hux y
  simp only [negConj_iterate, neg_neg, Pi.neg_apply]; linarith

private theorem nlmcCenteredOrbit_negConj (P : (X → ℝ) → (X → ℝ)) (f : X → ℝ) (x₀ : X) (n : ℕ) :
    nlmcCenteredOrbit (negConj P) (-f) x₀ n = -nlmcCenteredOrbit P f x₀ n := by
  ext y; simp [nlmcCenteredOrbit_apply, negConj_iterate]; ring

private theorem monotoneOn_iterate {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hmaps : MapsTo P Ω Ω) (hmono : MonotoneOn P Ω) : ∀ n : ℕ, MonotoneOn P^[n] Ω
  | 0 => fun _ _ _ _ h ↦ h
  | n + 1 => fun _ hf _ hg hle ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono (hmaps.iterate n hf) (hmaps.iterate n hg)
        (monotoneOn_iterate hmaps hmono n hf hg hle)

private noncomputable def shiftInfLimit (P : (X → ℝ) → (X → ℝ)) (h : X → ℝ) (x : X) : ℝ :=
  ⨅ r : ℝ, (P (fun y ↦ h y + r) x - r)

private theorem shiftInfLimit_bddBelow [Fintype X] {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsShiftInvariantSet Ω) (hnonexp : IsSupNonexpansiveOn P Ω)
    {g : X → ℝ} (hg : g ∈ Ω) {rseq : ℕ → ℝ} (hr_inf : Tendsto rseq atTop atTop)
    {useq : ℕ → X → ℝ} (hu_mem : ∀ k, useq k ∈ Ω)
    (hu_diff : Tendsto (fun k ↦ fun y ↦ useq k y - rseq k) atTop (nhds g))
    {C : ℝ} (hC : ∀ k, ‖P (useq k) - useq k‖ ≤ C) (h : X → ℝ) (hh : h ∈ Ω) (x : X) :
    BddBelow (Set.range fun r : ℝ ↦ P (fun y ↦ h y + r) x - r) := by
  have hg_b : ∃ B : ℝ, ∀ k, B ≤ P (fun y ↦ g y + rseq k) x - rseq k := by
    rcases (Metric.tendsto_atTop.1 hu_diff) 1 one_pos with ⟨K, hK⟩
    refine ⟨min (Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (K + 1) ↦
        P (fun y ↦ g y + rseq k.1) x - rseq k.1)) (g x - C - 2), fun k ↦ ?_⟩
    by_cases hk : k ≤ K
    · exact (min_le_left _ _).trans (Finset.inf'_le (fun k : Fin (K + 1) ↦
        P (fun y ↦ g y + rseq k.1) x - rseq k.1) (Finset.mem_univ ⟨k, by omega⟩))
    · have hk1 : ‖(fun y ↦ useq k y - rseq k) - g‖ < 1 := by
        simpa [dist_eq_norm] using hK k (by omega)
      have heq : useq k - (fun y ↦ g y + rseq k) = (fun y ↦ useq k y - rseq k) - g := by
        ext y; dsimp; ring
      have h1 : |P (useq k) x - P (fun y ↦ g y + rseq k) x| ≤ 1 := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ x).trans
          ((hnonexp (hu_mem k) (hΩ.add_const hg (rseq k))).trans (by rw [heq]; exact le_of_lt hk1))
      have h2 : |P (useq k) x - useq k x| ≤ C := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (P (useq k) - useq k) x).trans (hC k)
      have h3 : |useq k x - rseq k - g x| < 1 := by
        simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm ((fun y ↦ useq k y - rseq k) - g) x).trans_lt hk1
      exact (min_le_right _ _).trans
        (by linarith [(abs_le.1 h1).2, (abs_le.1 h2).1, (abs_lt.1 h3).1])
  rcases hg_b with ⟨B, hB⟩; refine ⟨B - ‖h - g‖, ?_⟩; rintro _ ⟨r, rfl⟩
  rcases (hr_inf.eventually (eventually_ge_atTop r)).exists with ⟨k, hk⟩
  have hanti_r := hnonexp.antitone_shift_sub hΩ hh x hk
  have hnorm_hg : ‖(fun y ↦ h y + rseq k) - (fun y ↦ g y + rseq k)‖ = ‖h - g‖ := by
    congr 1; ext y; dsimp; ring
  have hdiff : |P (fun y ↦ h y + rseq k) x - P (fun y ↦ g y + rseq k) x| ≤ ‖h - g‖ := by
    have := (norm_le_pi_norm (P (fun y ↦ h y + rseq k) - P (fun y ↦ g y + rseq k)) x).trans
      (hnonexp (hΩ.add_const hh (rseq k)) (hΩ.add_const hg (rseq k)))
    rwa [hnorm_hg, Pi.sub_apply, Real.norm_eq_abs] at this
  linarith [hB k, (abs_le.1 hdiff).1]

end Helpers

section UniformConnectedConvergence

variable {X : Type*} [Fintype X] [Nonempty X]

private theorem case2_pos_infty_convergence {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)}
    (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω) (hmono : MonotoneOn P Ω)
    (hnonexp : IsSupNonexpansiveOn P Ω) {ε₀ : ℝ}
    (hconn : IsNLMCUniformConnectedWithOn 1 ε₀ P Ω) {F g : X → ℝ} (hF : F ∈ Ω) (hg : g ∈ Ω)
    {mseq : ℕ → ℕ} (hm_inf : Tendsto mseq atTop atTop) {x₀ : X}
    (hr_inf : Tendsto (fun k ↦ (P^[mseq k] F) x₀) atTop atTop)
    (hu_diff : Tendsto (fun k ↦ fun y ↦ (P^[mseq k] F) y - (P^[mseq k] F) x₀) atTop (nhds g)) :
    ∃ Q : (X → ℝ) → (X → ℝ),
      MapsTo Q Ω Ω ∧ MonotoneOn Q Ω ∧ IsConstAdditiveOn Q Ω ∧ IsSupNonexpansiveOn Q Ω ∧
      IsNLMCUniformConnectedWithOn 1 ε₀ Q Ω ∧
      (∀ u ∈ Ω, Tendsto (fun s : ℝ ↦ fun x ↦ P (fun y ↦ u y + s) x - s) atTop (nhds (Q u))) ∧
      (∃ c : ℝ, 0 ≤ c ∧ Q g = fun y ↦ g y + c) := by
  let rseq : ℕ → ℝ := fun k ↦ (P^[mseq k] F) x₀
  let Q : (X → ℝ) → (X → ℝ) := shiftInfLimit P
  have hC : ∀ k, ‖P (P^[mseq k] F) - P^[mseq k] F‖ ≤ ‖P F - F‖ := fun k ↦ by
    have := hnonexp.iterate hmaps (mseq k) (hmaps hF) hF
    rwa [← Function.iterate_succ_apply P (mseq k) F,
      Function.iterate_succ_apply' P (mseq k) F] at this
  have hQ_tend : ∀ h ∈ Ω, Tendsto (fun r : ℝ ↦ fun x ↦ P (fun y ↦ h y + r) x - r) atTop
      (nhds (Q h)) := fun h hh ↦ tendsto_pi_nhds.2 fun x ↦
    tendsto_atTop_ciInf (hnonexp.antitone_shift_sub hΩ.isShiftInvariantSet hh x)
      (shiftInfLimit_bddBelow hΩ.isShiftInvariantSet hnonexp hg hr_inf
        (fun k ↦ hmaps.iterate (mseq k) hF) hu_diff hC h hh x)
  have hQ_mem : MapsTo Q Ω Ω := fun h hh ↦ hΩ.isClosed.mem_of_tendsto (hQ_tend h hh)
    (Eventually.of_forall fun r ↦ hΩ.isShiftInvariantSet.sub_const
      (hmaps (hΩ.isShiftInvariantSet.add_const hh r)) r)
  have hQ_mono : MonotoneOn Q Ω := fun h₁ hh₁ h₂ hh₂ hle x ↦
    le_of_tendsto_of_tendsto' (tendsto_pi_nhds.1 (hQ_tend h₁ hh₁) x)
      (tendsto_pi_nhds.1 (hQ_tend h₂ hh₂) x) fun r ↦ by
        linarith [hmono (hΩ.isShiftInvariantSet.add_const hh₁ r)
          (hΩ.isShiftInvariantSet.add_const hh₂ r) (fun y ↦ by linarith [hle y]) x]
  have hQ_add : IsConstAdditiveOn Q Ω := fun h hh c ↦ by
    ext x
    have ht1 : Tendsto (fun r : ℝ ↦ P (fun y ↦ h y + (c + r)) x - (c + r) + c) atTop
        (nhds (Q (fun y ↦ h y + c) x)) := by
      have ht := tendsto_pi_nhds.1 (hQ_tend _ (hΩ.isShiftInvariantSet.add_const hh c)) x
      have heq : (fun r : ℝ ↦ P (fun y ↦ (h y + c) + r) x - r) =
          fun r : ℝ ↦ P (fun y ↦ h y + (c + r)) x - (c + r) + c := by
        ext r; rw [show P (fun y ↦ h y + (c + r)) = P (fun y ↦ (h y + c) + r) from
          congr_arg P (funext fun y ↦ by ring)]; ring
      rwa [heq] at ht
    have ht2 := ((tendsto_pi_nhds.1 (hQ_tend h hh) x).add_const c).comp
      (tendsto_atTop_add_const_left atTop c tendsto_id)
    exact tendsto_nhds_unique ht1 ht2
  have hQ_nonexp := isSupNonexpansiveOn_of_monotoneOn_isConstAdditiveOn hΩ.isShiftInvariantSet
    hQ_mono hQ_add
  have hQ_conn : IsNLMCUniformConnectedWithOn 1 ε₀ Q Ω := ⟨Nat.one_pos, hconn.2.1,
    fun f₁ hf₁ f₂ hf₂ x δ hδ hle hgx y ↦ le_of_tendsto_of_tendsto'
      ((tendsto_pi_nhds.1 (hQ_tend f₂ hf₂) y).add_const (ε₀ * δ))
      (tendsto_pi_nhds.1 (hQ_tend f₁ hf₁) y) fun r ↦ by
        have hstep := hconn.2.2 (hΩ.isShiftInvariantSet.add_const hf₁ r)
          (hΩ.isShiftInvariantSet.add_const hf₂ r) x δ hδ (fun z ↦ by linarith [hle z])
          (by linarith) y
        simp only [Function.iterate_one] at hstep; linarith⟩
  have hQ_iter_lim : ∀ l : ℕ,
      Tendsto (fun k ↦ fun y ↦ (P^[mseq k + l] F) y - rseq k) atTop (nhds (Q^[l] g)) := fun l ↦ by
    induction l with
    | zero => simpa [rseq] using hu_diff
    | succ l ih =>
        have hstep : Tendsto (fun k y ↦ P (fun z ↦ Q^[l] g z + rseq k) y - rseq k) atTop
            (nhds (Q^[l + 1] g)) := by
          rw [Function.iterate_succ_apply']
          exact (hQ_tend (Q^[l] g) (hQ_mem.iterate l hg)).comp hr_inf
        rw [tendsto_pi_nhds] at hstep ⊢; intro y
        have hsub : Tendsto (fun k ↦ ((P^[mseq k + (l + 1)] F) y - rseq k) -
            (P (fun z ↦ (Q^[l] g) z + rseq k) y - rseq k)) atTop (nhds 0) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          rcases (Metric.tendsto_atTop.1 ih) ε hε with ⟨K, hK⟩
          refine ⟨K, fun k hk ↦ ?_⟩
          have hnorm_eq : ‖P^[mseq k + l] F - fun z ↦ (Q^[l] g) z + rseq k‖ =
              ‖(fun z ↦ (P^[mseq k + l] F) z - rseq k) - Q^[l] g‖ :=
            congr_arg norm (funext fun z ↦ by dsimp; ring)
          have hle := hnonexp.abs_sub_le (hmaps.iterate (mseq k + l) hF)
            (hΩ.isShiftInvariantSet.add_const (hQ_mem.iterate l hg) (rseq k)) y
          rw [← Function.iterate_succ_apply' P (mseq k + l) F,
            show (mseq k + l).succ = mseq k + (l + 1) by omega, hnorm_eq] at hle
          have hk' : ‖(fun z ↦ (P^[mseq k + l] F) z - rseq k) - Q^[l] g‖ < ε := by
            simpa [dist_eq_norm] using hK k hk
          rw [Real.dist_eq, sub_zero,
            show ((P^[mseq k + (l + 1)] F) y - rseq k) -
              (P (fun z ↦ (Q^[l] g) z + rseq k) y - rseq k) =
              (P^[mseq k + (l + 1)] F) y - P (fun z ↦ (Q^[l] g) z + rseq k) y by ring]
          exact hle.trans_lt hk'
        simpa [sub_add_sub_cancel] using hsub.add (hstep y)
  have hmax_pos : ∀ m : ℕ, 0 ≤ maxDiff (fun y ↦ (P^[m + 1] F) y - (P^[m] F) y) := fun m ↦ by
    by_contra hlt; push Not at hlt
    have hPm : P^[m + 1] F ≤ P^[m] F := fun y ↦ by
      linarith [le_maxDiff (fun z ↦ (P^[m + 1] F) z - (P^[m] F) z) y]
    have hle_m : ∀ n ≥ m, (P^[n] F) x₀ ≤ (P^[m] F) x₀ := fun n hn ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction j with
      | zero => simp
      | succ j ih =>
          have hPmj := monotoneOn_iterate hmaps hmono j (hmaps.iterate (m + 1) hF)
            (hmaps.iterate m hF) hPm x₀
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
            show j + (m + 1) = m + (j + 1) by omega, add_comm j m] at hPmj
          exact hPmj.trans (ih (by omega))
    rcases ((hm_inf.eventually (eventually_ge_atTop m)).and
      (hr_inf.eventually (eventually_gt_atTop ((P^[m] F) x₀)))).exists with ⟨k', hk'1, hk'2⟩
    exact not_lt_of_ge (hle_m (mseq k') hk'1) hk'2
  have hanti_max := antitone_maxDiff_sub_iterateOn_of_nonneg hΩ.isShiftInvariantSet hmaps hmono
    hnonexp hF hmax_pos
  let lam := ⨅ m, maxDiff (fun y ↦ (P^[m + 1] F) y - (P^[m] F) y)
  have hlam : Tendsto (fun m ↦ maxDiff (fun y ↦ (P^[m + 1] F) y - (P^[m] F) y))
      atTop (nhds lam) :=
    tendsto_atTop_ciInf hanti_max ⟨0, by rintro _ ⟨m, rfl⟩; exact hmax_pos m⟩
  have hQ_max_eq : ∀ l : ℕ, maxDiff (fun y ↦ Q (Q^[l] g) y - (Q^[l] g) y) = lam := fun l ↦ by
    have hdl : Tendsto (fun k ↦ fun y ↦ (P^[mseq k + l + 1] F) y - (P^[mseq k + l] F) y) atTop
        (nhds (Q (Q^[l] g) - Q^[l] g)) := by
      have heq : (fun k y ↦ (P^[mseq k + l + 1] F) y - (P^[mseq k + l] F) y) =
          fun k ↦ (fun y ↦ (P^[mseq k + (l + 1)] F) y - rseq k) -
            (fun y ↦ (P^[mseq k + l] F) y - rseq k) := by
        ext k y; simp only [Pi.sub_apply, add_assoc]; ring
      rw [heq, ← Function.iterate_succ_apply' Q l g]
      exact (hQ_iter_lim (l + 1)).sub (hQ_iter_lim l)
    have hm_shift : Tendsto (fun k ↦ mseq k + l) atTop atTop :=
      tendsto_atTop.2 fun b ↦ (hm_inf.eventually (eventually_ge_atTop b)).mono fun k hk ↦ by omega
    exact tendsto_nhds_unique (continuous_maxDiff.continuousAt.tendsto.comp hdl)
      (hlam.comp hm_shift)
  have hQg : Q g = fun y ↦ g y + lam := by
    ext y
    have h0 : maxDiff (fun w ↦ Q g w - g w) = lam := by simpa using hQ_max_eq 0
    have hle : Q g ≤ fun z ↦ g z + lam := fun z ↦ by
      linarith [le_maxDiff (fun w ↦ Q g w - g w) z]
    by_contra hne
    have hδ : 0 < g y + lam - Q g y := sub_pos.2 (lt_of_le_of_ne (hle y) hne)
    have hstep := hQ_conn.2.2 (hΩ.isShiftInvariantSet.add_const hg lam) (hQ_mem hg)
      y (g y + lam - Q g y) hδ hle (by linarith)
    rcases exists_eq_maxDiff (fun z ↦ Q (Q g) z - Q g z) with ⟨z, hz⟩
    have h1 : maxDiff (fun z ↦ Q (Q g) z - Q g z) = lam := by simpa using hQ_max_eq 1
    have hsz := hstep z; simp only [Function.iterate_one, congr_fun (hQ_add g hg lam) z] at hsz
    linarith [mul_pos hQ_conn.2.1 hδ]
  exact ⟨Q, hQ_mem, hQ_mono, hQ_add, hQ_nonexp, hQ_conn, hQ_tend, lam, le_ciInf hmax_pos, hQg⟩

private theorem shift_eq_of_fixedPt_uniformConnected {Pt : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hΩ : IsShiftInvariantSet Ω) (hPt_nonexp : IsSupNonexpansiveOn Pt Ω)
    {ε₀ : ℝ} (hPt_conn : IsNLMCUniformConnectedWithOn 1 ε₀ Pt Ω)
    {u₁ u₂ : X → ℝ} (hu₁ : u₁ ∈ Ω) (hu₂ : u₂ ∈ Ω) (h1 : Pt u₁ = u₁) (h2 : Pt u₂ = u₂) :
    ∃ c : ℝ, u₁ = fun y ↦ u₂ y + c := by
  have haux : ∀ {v₁ v₂ : X → ℝ}, v₁ ∈ Ω → v₂ ∈ Ω → Pt v₁ = v₁ → Pt v₂ = v₂ →
      0 ≤ maxDiff (fun y ↦ v₁ y - v₂ y) →
      v₁ = fun y ↦ v₂ y + maxDiff (fun y ↦ v₁ y - v₂ y) := by
    intro v₁ v₂ hv₁ hv₂ hfv₁ hfv₂ hmax
    set α := maxDiff (fun y ↦ v₁ y - v₂ y)
    have hle : v₁ ≤ fun y ↦ v₂ y + α := fun y ↦ by linarith [le_maxDiff (fun z ↦ v₁ z - v₂ z) y]
    ext y; by_contra hne
    have hδ : 0 < v₂ y + α - v₁ y := sub_pos.2 (lt_of_le_of_ne (hle y) hne)
    have hstep := hPt_conn.2.2 (hΩ.add_const hv₂ α) hv₁ y (v₂ y + α - v₁ y) hδ hle (by linarith)
    rcases exists_eq_maxDiff (fun z ↦ v₁ z - v₂ z) with ⟨z, hz⟩
    have hsz := hstep z; simp only [Function.iterate_one, hfv₁] at hsz
    have hP := hPt_nonexp.add_const_le hΩ hv₂ hmax z; rw [hfv₂] at hP
    linarith [mul_pos hPt_conn.2.1 hδ]
  by_cases h0 : 0 ≤ maxDiff (fun y ↦ u₁ y - u₂ y)
  · exact ⟨_, haux hu₁ hu₂ h1 h2 h0⟩
  · obtain ⟨x'⟩ := ‹Nonempty X›
    have hβ : 0 ≤ maxDiff (fun y ↦ u₂ y - u₁ y) :=
      by linarith [(le_maxDiff (fun y ↦ u₁ y - u₂ y) x').trans_lt (not_le.1 h0),
        le_maxDiff (fun y ↦ u₂ y - u₁ y) x']
    exact ⟨-maxDiff (fun y ↦ u₂ y - u₁ y),
      by ext y; linarith [congr_fun (haux hu₂ hu₁ h2 h1 hβ) y]⟩

private theorem cluster_unique_nonneg_regime {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω) (hmono : MonotoneOn P Ω)
    (hnonexp : IsSupNonexpansiveOn P Ω) {n₀ : ℕ} {ε₀ : ℝ}
    (hconn : IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω)
    {f₁ f₂ g₁ g₂ : X → ℝ} (hf₁ : f₁ ∈ Ω) (hf₂ : f₂ ∈ Ω) {x₁ x₂ : X}
    (hcluster₁ : MapClusterPt g₁ atTop (nlmcCenteredOrbit P f₁ x₁))
    (hcluster₂ : MapClusterPt g₂ atTop (nlmcCenteredOrbit P f₂ x₂))
    {i₁ : ℕ} {mseq₁ : ℕ → ℕ} (hm₁_mono : StrictMono mseq₁)
    (hm₁_tend : Tendsto (fun k ↦ nlmcCenteredOrbit P f₁ x₁ (mseq₁ k * n₀ + i₁)) atTop (nhds g₁))
    (hreg₁ : (∃ a : ℝ, Tendsto (fun k ↦ (P^[mseq₁ k * n₀ + i₁] f₁) x₁) atTop (nhds a)) ∨
      Tendsto (fun k ↦ (P^[mseq₁ k * n₀ + i₁] f₁) x₁) atTop atTop) :
    g₂ = fun y ↦ g₁ y - g₁ x₂ := by
  have hg₁ := mapClusterPt_nlmcCenteredOrbit_mem hΩ hmaps hf₁ hcluster₁
  have hg₂ := mapClusterPt_nlmcCenteredOrbit_mem hΩ hmaps hf₂ hcluster₂
  have hx₂_self := mapClusterPt_nlmcCenteredOrbit_self hcluster₂
  let Pt : (X → ℝ) → (X → ℝ) := P^[n₀]
  have hPt_maps : MapsTo Pt Ω Ω := hmaps.iterate n₀
  have hPt_mono : MonotoneOn Pt Ω := monotoneOn_iterate hmaps hmono n₀
  have hPt_nonexp : IsSupNonexpansiveOn Pt Ω := hnonexp.iterate hmaps n₀
  have hPt_conn : IsNLMCUniformConnectedWithOn 1 ε₀ Pt Ω := hconn.iterate_one
  have hPt_strict : IsCoordStrictMonoOn Pt Ω := hconn.isCoordStrictMonoOn_iterate
  rcases extract_subseq_regime hconn.1 f₂ g₂ x₂ hcluster₂ with
    ⟨i₂, mseq₂, _, hm₂_mono, hm₂_tend, hreg₂⟩
  have hPt_iter : ∀ (f : X → ℝ) (i m : ℕ), Pt^[m] (P^[i] f) = P^[m * n₀ + i] f := fun f i m ↦ by
    dsimp only [Pt]; rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mul_comm n₀ m]
  have h_pt_conv : ∀ {f g : X → ℝ}, f ∈ Ω → ∀ {x : X} {i : ℕ} {mseq : ℕ → ℕ},
      StrictMono mseq →
      Tendsto (fun k ↦ nlmcCenteredOrbit P f x (mseq k * n₀ + i)) atTop (nhds g) →
      ∀ {a : ℝ}, Tendsto (fun k ↦ (P^[mseq k * n₀ + i] f) x) atTop (nhds a) →
      Pt (fun y ↦ g y + a) = (fun y ↦ g y + a) ∧
        Tendsto (fun m ↦ Pt^[m] (P^[i] f)) atTop (nhds (fun y ↦ g y + a)) := by
    intro f g hf x i mseq hm hm_t a ha
    have ht : Tendsto (fun k ↦ Pt^[mseq k] (P^[i] f)) atTop (nhds (fun y ↦ g y + a)) := by
      have heq : (fun k ↦ Pt^[mseq k] (P^[i] f)) =
          fun k y ↦ nlmcCenteredOrbit P f x (mseq k * n₀ + i) y +
            (P^[mseq k * n₀ + i] f) x := by
        ext k y; rw [hPt_iter, nlmcCenteredOrbit_apply]; ring
      rw [heq, tendsto_pi_nhds]; exact fun y ↦ (tendsto_pi_nhds.1 hm_t y).add ha
    have hcl : MapClusterPt (fun y ↦ g y + a) atTop (fun m ↦ Pt^[m] (P^[i] f)) := by
      rw [mapClusterPt_iff_frequently]; intro s hs; rw [Filter.frequently_atTop]; intro N
      rcases ((ht.eventually hs).and
        (hm.tendsto_atTop.eventually (eventually_ge_atTop N))).exists with ⟨k, hks, hkN⟩
      exact ⟨mseq k, hkN, hks⟩
    exact tendsto_iterate_of_mapClusterPtOn hΩ hPt_maps hPt_strict hPt_nonexp
      (hmaps.iterate i hf) hcl
  have hfin : ∀ {c : ℝ}, (g₁ = fun y ↦ g₂ y + c) → g₂ = fun y ↦ g₁ y - g₁ x₂ := fun hc ↦ by
    ext y; linarith [congr_fun hc y, congr_fun hc x₂]
  rcases hreg₁ with ⟨a₁, ha₁⟩ | hpos₁
  · rcases h_pt_conv hf₁ hm₁_mono hm₁_tend ha₁ with ⟨hfix₁, hconv₁⟩
    rcases bdd_norm_of_tendsto hconv₁ with ⟨B₁, hB₁⟩
    have hbound := abs_iterate_le_of_bdd_subseq hmaps hnonexp hconn.1 hf₁ hf₂ hB₁ x₂
    rcases (isCompact_closedBall (0 : ℝ) (B₁ + n₀ * ‖P f₁ - f₁‖ + ‖f₁ - P^[i₁] f₁‖ +
        ‖f₂ - f₁‖)).tendsto_subseq (fun k ↦ by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hbound (mseq₂ k * n₀ + i₂)) with
      ⟨b, _, φ, hφ, hb⟩
    rcases h_pt_conv hf₂ (hm₂_mono.comp hφ) (hm₂_tend.comp hφ.tendsto_atTop) hb with ⟨hfix₂, _⟩
    rcases shift_eq_of_fixedPt_uniformConnected hΩ.isShiftInvariantSet hPt_nonexp hPt_conn
      (hΩ.isShiftInvariantSet.add_const hg₁ a₁) (hΩ.isShiftInvariantSet.add_const hg₂ b)
      hfix₁ hfix₂ with ⟨c, hc⟩
    exact hfin (c := c + (b - a₁)) (by ext y; linarith [congr_fun hc y])
  · rcases hreg₂ with ⟨a₂, ha₂⟩ | hpos₂ | hneg₂
    · exfalso
      rcases h_pt_conv hf₂ hm₂_mono hm₂_tend ha₂ with ⟨_, hconv₂⟩
      rcases bdd_norm_of_tendsto hconv₂ with ⟨B₂, hB₂⟩
      have hbound := abs_iterate_le_of_bdd_subseq hmaps hnonexp hconn.1 hf₂ hf₁ hB₂ x₁
      rcases (hpos₁.eventually (eventually_gt_atTop (B₂ + n₀ * ‖P f₂ - f₂‖ +
        ‖f₂ - P^[i₂] f₂‖ + ‖f₁ - f₂‖))).exists with ⟨k, hk⟩
      linarith [(le_abs_self _).trans (hbound (mseq₁ k * n₀ + i₁))]
    · have hm₁' : Tendsto (fun k ↦ fun y ↦ (Pt^[mseq₁ k] (P^[i₁] f₁)) y -
          (Pt^[mseq₁ k] (P^[i₁] f₁)) x₁) atTop (nhds g₁) := by
        have heq : (fun k y ↦ (Pt^[mseq₁ k] (P^[i₁] f₁)) y -
            (Pt^[mseq₁ k] (P^[i₁] f₁)) x₁) =
            fun k ↦ nlmcCenteredOrbit P f₁ x₁ (mseq₁ k * n₀ + i₁) := by
          ext k y; simp [hPt_iter]
        rwa [heq]
      have hm₂' : Tendsto (fun k ↦ fun y ↦ (Pt^[mseq₂ k] (P^[i₂] f₂)) y -
          (Pt^[mseq₂ k] (P^[i₂] f₂)) x₂) atTop (nhds g₂) := by
        have heq : (fun k y ↦ (Pt^[mseq₂ k] (P^[i₂] f₂)) y -
            (Pt^[mseq₂ k] (P^[i₂] f₂)) x₂) =
            fun k ↦ nlmcCenteredOrbit P f₂ x₂ (mseq₂ k * n₀ + i₂) := by
          ext k y; simp [hPt_iter]
        rwa [heq]
      rcases case2_pos_infty_convergence hΩ hPt_maps hPt_mono hPt_nonexp hPt_conn
        (hmaps.iterate i₁ hf₁) hg₁ hm₁_mono.tendsto_atTop (by simpa [hPt_iter] using hpos₁)
        hm₁' with ⟨Q, hQ_mem, _, hQ_add, hQ_nonexp, hQ_conn, hQ_tend, c₁, _, hQg₁⟩
      rcases case2_pos_infty_convergence hΩ hPt_maps hPt_mono hPt_nonexp hPt_conn
        (hmaps.iterate i₂ hf₂) hg₂ hm₂_mono.tendsto_atTop (by simpa [hPt_iter] using hpos₂)
        hm₂' with ⟨Q₂, _, _, _, _, _, hQ₂_tend, c₂, _, hQ₂g₂⟩
      have hQg₂ : Q g₂ = fun y ↦ g₂ y + c₂ := by
        rw [tendsto_nhds_unique (hQ_tend g₂ hg₂) (hQ₂_tend g₂ hg₂)]; exact hQ₂g₂
      have hc_eq := add_const_eq_of_isSupNonexpansiveOn hQ_mem hQ_nonexp hQ_add hg₁ hg₂ hQg₁ hQg₂
      subst hc_eq
      let α := maxDiff (fun y ↦ g₁ y - g₂ y)
      have hshift : g₁ = fun y ↦ g₂ y + α := by
        have hle : g₁ ≤ fun y ↦ g₂ y + α := fun y ↦ by linarith [le_maxDiff (fun z ↦ g₁ z - g₂ z) y]
        ext y; by_contra hne
        have hδ : 0 < g₂ y + α - g₁ y := sub_pos.2 (lt_of_le_of_ne (hle y) hne)
        have hstep := hQ_conn.2.2 (hΩ.isShiftInvariantSet.add_const hg₂ α) hg₁ y
          (g₂ y + α - g₁ y) hδ hle (by linarith)
        rcases exists_eq_maxDiff (fun z ↦ g₁ z - g₂ z) with ⟨z, hz⟩
        have hsz := hstep z; simp only [Function.iterate_one, congr_fun hQg₁ z] at hsz
        rw [congr_fun (hQ_add g₂ hg₂ α) z, congr_fun hQg₂ z] at hsz
        linarith [mul_pos hQ_conn.2.1 hδ]
      exact hfin hshift
    · exfalso
      have hm₁' : Tendsto (fun k ↦ fun y ↦ (Pt^[mseq₁ k] (P^[i₁] f₁)) y -
          (Pt^[mseq₁ k] (P^[i₁] f₁)) x₁) atTop (nhds g₁) := by
        have heq : (fun k y ↦ (Pt^[mseq₁ k] (P^[i₁] f₁)) y -
            (Pt^[mseq₁ k] (P^[i₁] f₁)) x₁) =
            fun k ↦ nlmcCenteredOrbit P f₁ x₁ (mseq₁ k * n₀ + i₁) := by
          ext k y; simp [hPt_iter]
        rwa [heq]
      rcases case2_pos_infty_convergence hΩ hPt_maps hPt_mono hPt_nonexp hPt_conn
        (hmaps.iterate i₁ hf₁) hg₁ hm₁_mono.tendsto_atTop (by simpa [hPt_iter] using hpos₁)
        hm₁' with ⟨Q, _, _, hQ_add, _, _, hQ_tend, c₁, hc₁_nn, hQg₁⟩
      have hPt_ge_Q : ∀ u ∈ Ω, Q u ≤ Pt u := fun u hu y ↦ by
        refine le_of_tendsto (tendsto_pi_nhds.1 (hQ_tend u hu) y)
          (eventually_atTop.2 ⟨0, fun r hr ↦ ?_⟩)
        simpa using hPt_nonexp.antitone_shift_sub hΩ.isShiftInvariantSet hu y hr
      let M := minDiff (fun y ↦ (P^[i₁] f₁) y - g₁ y)
      have hM_mem : (fun y ↦ g₁ y + M) ∈ Ω := hΩ.isShiftInvariantSet.add_const hg₁ M
      have hM_step : (fun y ↦ g₁ y + M) ≤ Pt (fun y ↦ g₁ y + M) := fun y ↦ by
        have h1 := hPt_ge_Q (fun y ↦ g₁ y + M) hM_mem y
        have h2 : Q (fun y ↦ g₁ y + M) y = g₁ y + c₁ + M := by
          rw [congr_fun (hQ_add g₁ hg₁ M) y, congr_fun hQg₁ y]
        linarith
      have hPt_below : ∀ m : ℕ, (fun y ↦ g₁ y + M) ≤ Pt^[m] (P^[i₁] f₁) := fun m ↦ by
        induction m with
        | zero => intro y; simp only [Function.iterate_zero, id_eq]
                  linarith [minDiff_le (fun z ↦ (P^[i₁] f₁) z - g₁ z) y]
        | succ m ih =>
            rw [Function.iterate_succ_apply']
            exact hM_step.trans (hPt_mono hM_mem (hPt_maps.iterate m (hmaps.iterate i₁ hf₁)) ih)
      have hP_below : ∀ n : ℕ, g₁ x₂ + M - (n₀ * ‖P f₁ - f₁‖ + ‖f₁ - P^[i₁] f₁‖) - ‖f₁ - f₂‖ ≤
          (P^[n] f₂) x₂ := fun n ↦ by
        have hx_d := (norm_le_pi_norm _ x₂).trans
          (norm_iterate_sub_iterate_add_le hmaps hnonexp hf₁ hconn.1 i₁ n)
        have hx_12 := (norm_le_pi_norm (P^[n] f₁ - P^[n] f₂) x₂).trans
          (hnonexp.iterate hmaps n hf₁ hf₂)
        rw [Pi.sub_apply, Real.norm_eq_abs] at hx_d hx_12
        have hq : g₁ x₂ + M ≤ (P^[n₀])^[n / n₀] (P^[i₁] f₁) x₂ := hPt_below (n / n₀) x₂
        linarith [(abs_le.1 hx_d).1, (abs_le.1 hx_12).2]
      rcases (hneg₂.eventually (eventually_gt_atTop (-(g₁ x₂ + M -
        (n₀ * ‖P f₁ - f₁‖ + ‖f₁ - P^[i₁] f₁‖) - ‖f₁ - f₂‖)))).exists with ⟨k, hk⟩
      linarith [hP_below (mseq₂ k * n₀ + i₂)]

private theorem cluster_unique_of_isNLMCUniformConnectedOn {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω) (hmono : MonotoneOn P Ω)
    (hnonexp : IsSupNonexpansiveOn P Ω) {n₀ : ℕ} {ε₀ : ℝ}
    (hconn : IsNLMCUniformConnectedWithOn n₀ ε₀ P Ω)
    {f₁ f₂ g₁ g₂ : X → ℝ} (hf₁ : f₁ ∈ Ω) (hf₂ : f₂ ∈ Ω) {x₁ x₂ : X}
    (hcluster₁ : MapClusterPt g₁ atTop (nlmcCenteredOrbit P f₁ x₁))
    (hcluster₂ : MapClusterPt g₂ atTop (nlmcCenteredOrbit P f₂ x₂)) :
    g₂ = fun y ↦ g₁ y - g₁ x₂ := by
  rcases extract_subseq_regime hconn.1 f₁ g₁ x₁ hcluster₁ with
    ⟨i₁, mseq₁, _, hm₁_mono, hm₁_tend, ⟨a₁, ha₁⟩ | hpos₁ | hneg₁⟩
  · exact cluster_unique_nonneg_regime hΩ hmaps hmono hnonexp hconn hf₁ hf₂ hcluster₁ hcluster₂
      hm₁_mono hm₁_tend (Or.inl ⟨a₁, ha₁⟩)
  · exact cluster_unique_nonneg_regime hΩ hmaps hmono hnonexp hconn hf₁ hf₂ hcluster₁ hcluster₂
      hm₁_mono hm₁_tend (Or.inr hpos₁)
  · have hcl₁ : MapClusterPt (-g₁) atTop (nlmcCenteredOrbit (negConj P) (-f₁) x₁) := by
      have heq : nlmcCenteredOrbit (negConj P) (-f₁) x₁ =
          fun n ↦ -nlmcCenteredOrbit P f₁ x₁ n := by
        ext n y; exact congr_fun (nlmcCenteredOrbit_negConj P f₁ x₁ n) y
      rw [heq]; exact hcluster₁.continuousAt_comp continuous_neg.continuousAt
    have hcl₂ : MapClusterPt (-g₂) atTop (nlmcCenteredOrbit (negConj P) (-f₂) x₂) := by
      have heq : nlmcCenteredOrbit (negConj P) (-f₂) x₂ =
          fun n ↦ -nlmcCenteredOrbit P f₂ x₂ n := by
        ext n y; exact congr_fun (nlmcCenteredOrbit_negConj P f₂ x₂ n) y
      rw [heq]; exact hcluster₂.continuousAt_comp continuous_neg.continuousAt
    have hm₁_neg : Tendsto (fun k ↦ nlmcCenteredOrbit (negConj P) (-f₁) x₁ (mseq₁ k * n₀ + i₁))
        atTop (nhds (-g₁)) := by
      have heq : (fun k ↦ nlmcCenteredOrbit (negConj P) (-f₁) x₁ (mseq₁ k * n₀ + i₁)) =
          fun k ↦ -nlmcCenteredOrbit P f₁ x₁ (mseq₁ k * n₀ + i₁) := by
        ext k y; exact congr_fun (nlmcCenteredOrbit_negConj P f₁ x₁ (mseq₁ k * n₀ + i₁)) y
      rw [heq]; exact hm₁_tend.neg
    have hres := cluster_unique_nonneg_regime hΩ.neg_image (negConj_mapsTo hmaps)
      (negConj_monotoneOn hmono) (negConj_isSupNonexpansiveOn hnonexp)
      (negConj_isUniformConnectedWithOn hconn) ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩ hcl₁ hcl₂
      hm₁_mono hm₁_neg (Or.inr (by
        have : (fun k ↦ ((negConj P)^[mseq₁ k * n₀ + i₁] (-f₁)) x₁) =
            fun k ↦ -(P^[mseq₁ k * n₀ + i₁] f₁) x₁ := by ext k; simp [negConj_iterate]
        rw [this]; exact hneg₁))
    ext y; have := congr_fun hres y; simp only [Pi.neg_apply] at this; linarith

/-- Under monotonicity, $\ell^\infty$ non-expansion, and uniform connectedness on an admissible
domain `Ω` over a finite nonempty state space `X`, any finite accumulation point `g` of
`nlmcCenteredOrbit P f x₀` (`f ∈ Ω`) is the limit of the centered orbit. -/
theorem tendsto_nlmcCenteredOrbit_of_isNLMCUniformConnectedOn {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω) (hmono : MonotoneOn P Ω)
    (hnonexp : IsSupNonexpansiveOn P Ω) (hconn : IsNLMCUniformConnectedOn P Ω)
    {f g : X → ℝ} (hf : f ∈ Ω) {x₀ : X}
    (hcluster : MapClusterPt g atTop (nlmcCenteredOrbit P f x₀)) :
    Tendsto (nlmcCenteredOrbit P f x₀) atTop (nhds g) := by
  rcases hconn with ⟨n₀, ε₀, hconn⟩
  have huniq : ∀ y : Ω, MapClusterPt y atTop (fun n ↦ (⟨nlmcCenteredOrbit P f x₀ n,
        nlmcCenteredOrbit_mem hΩ.isShiftInvariantSet hmaps hf x₀ n⟩ : Ω)) →
      y = ⟨g, mapClusterPt_nlmcCenteredOrbit_mem hΩ hmaps hf hcluster⟩ := by
    rintro ⟨y, _⟩ hy_cl
    have heq := cluster_unique_of_isNLMCUniformConnectedOn hΩ hmaps hmono hnonexp hconn hf hf
      hcluster (hy_cl.continuousAt_comp continuous_subtype_val.continuousAt)
    have hg0 : g x₀ = 0 := mapClusterPt_nlmcCenteredOrbit_self hcluster
    exact Subtype.ext (by ext z; rw [congr_fun heq z, hg0, sub_zero])
  have : ProperSpace Ω := ProperSpace.of_isClosed hΩ.isClosed
  have hcl_sub : MapClusterPt (⟨g, mapClusterPt_nlmcCenteredOrbit_mem hΩ hmaps hf hcluster⟩ : Ω)
      atTop (fun n ↦ (⟨nlmcCenteredOrbit P f x₀ n,
        nlmcCenteredOrbit_mem hΩ.isShiftInvariantSet hmaps hf x₀ n⟩ : Ω)) := by
    rw [mapClusterPt_iff_frequently] at hcluster ⊢; intro s hs
    rcases (mem_nhds_subtype _ _ _).1 hs with ⟨t, ht, hsub⟩
    exact (hcluster t ht).mono fun n hn ↦ hsub hn
  have hstep : ∀ k : ℕ, dist
      (⟨nlmcCenteredOrbit P f x₀ k,
        nlmcCenteredOrbit_mem hΩ.isShiftInvariantSet hmaps hf x₀ k⟩ : Ω)
      (⟨nlmcCenteredOrbit P f x₀ (k + 1),
        nlmcCenteredOrbit_mem hΩ.isShiftInvariantSet hmaps hf x₀ (k + 1)⟩ : Ω) ≤
      2 * ‖P f - f‖ := fun k ↦ by
    change ‖nlmcCenteredOrbit P f x₀ k - nlmcCenteredOrbit P f x₀ (k + 1)‖ ≤ 2 * ‖P f - f‖
    have hnorm : ‖P^[k] f - P^[k + 1] f‖ ≤ ‖P f - f‖ := by
      rw [norm_sub_rev]
      have h := hnonexp.iterate hmaps k (hmaps hf) hf
      rwa [← Function.iterate_succ_apply P k f] at h
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro y
    have h1 := (norm_le_pi_norm (P^[k] f - P^[k + 1] f) y).trans hnorm
    have h2 := (norm_le_pi_norm (P^[k] f - P^[k + 1] f) x₀).trans hnorm
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1 h2
    rw [Pi.sub_apply, nlmcCenteredOrbit_apply, nlmcCenteredOrbit_apply, Real.norm_eq_abs,
      show ((P^[k] f) y - (P^[k] f) x₀) - ((P^[k + 1] f) y - (P^[k + 1] f) x₀) =
        ((P^[k] f) y - (P^[k + 1] f) y) - ((P^[k] f) x₀ - (P^[k + 1] f) x₀) by ring]
    exact (abs_sub _ _).trans (by linarith)
  exact continuous_subtype_val.continuousAt.tendsto.comp
    (tendsto_of_unique_mapClusterPt_dist_le hcl_sub huniq hstep)

/-- Under monotonicity, $\ell^\infty$ non-expansion, and uniform connectedness on an admissible
domain `Ω`, any two centered accumulation points `g₁` (at `x₁`) and `g₂` (at `x₂`) are limits of
their centered orbits and satisfy `g₂ y = g₁ y - g₁ x₂`. -/
theorem tendsto_nlmcCenteredOrbit_unique_of_isNLMCUniformConnectedOn
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (hΩ : IsNLMCDomain Ω) (hmaps : MapsTo P Ω Ω)
    (hmono : MonotoneOn P Ω) (hnonexp : IsSupNonexpansiveOn P Ω)
    (hconn : IsNLMCUniformConnectedOn P Ω) {f₁ f₂ g₁ g₂ : X → ℝ} (hf₁ : f₁ ∈ Ω) (hf₂ : f₂ ∈ Ω)
    {x₁ x₂ : X} (hcluster₁ : MapClusterPt g₁ atTop (nlmcCenteredOrbit P f₁ x₁))
    (hcluster₂ : MapClusterPt g₂ atTop (nlmcCenteredOrbit P f₂ x₂)) :
    Tendsto (nlmcCenteredOrbit P f₁ x₁) atTop (nhds g₁) ∧
      Tendsto (nlmcCenteredOrbit P f₂ x₂) atTop (nhds g₂) ∧
      g₂ = fun y ↦ g₁ y - g₁ x₂ := by
  rcases hconn with ⟨n₀, ε₀, hconn'⟩
  exact ⟨tendsto_nlmcCenteredOrbit_of_isNLMCUniformConnectedOn hΩ hmaps hmono hnonexp
      ⟨n₀, ε₀, hconn'⟩ hf₁ hcluster₁,
    tendsto_nlmcCenteredOrbit_of_isNLMCUniformConnectedOn hΩ hmaps hmono hnonexp
      ⟨n₀, ε₀, hconn'⟩ hf₂ hcluster₂,
    cluster_unique_of_isNLMCUniformConnectedOn hΩ hmaps hmono hnonexp hconn' hf₁ hf₂
      hcluster₁ hcluster₂⟩

/-- Global form on `X → ℝ`: under monotonicity, $\ell^\infty$ non-expansion, and uniform
connectedness, any finite accumulation point `g` of `nlmcCenteredOrbit P f x₀` is the limit of the
centered orbit. -/
theorem tendsto_nlmcCenteredOrbit_of_isNLMCUniformConnected {P : (X → ℝ) → (X → ℝ)}
    (hmono : Monotone P) (hnonexp : IsSupNonexpansive P) (hconn : IsNLMCUniformConnected P)
    {f g : X → ℝ} {x₀ : X} (hcluster : MapClusterPt g atTop (nlmcCenteredOrbit P f x₀)) :
    Tendsto (nlmcCenteredOrbit P f x₀) atTop (nhds g) :=
  tendsto_nlmcCenteredOrbit_of_isNLMCUniformConnectedOn isNLMCDomain_univ
    (mapsTo_univ P Set.univ) (hmono.monotoneOn Set.univ)
    ((isSupNonexpansive_iff_on_univ P).1 hnonexp)
    ((isNLMCUniformConnected_iff_on_univ P).1 hconn) trivial hcluster

/-- Global uniqueness on `X → ℝ`: under monotonicity, $\ell^\infty$ non-expansion, and uniform
connectedness, any two centered accumulation points `g₁` (at `x₁`) and `g₂` (at `x₂`) are limits
of their centered orbits and satisfy `g₂ y = g₁ y - g₁ x₂`. -/
theorem tendsto_nlmcCenteredOrbit_unique_of_isNLMCUniformConnected {P : (X → ℝ) → (X → ℝ)}
    (hmono : Monotone P) (hnonexp : IsSupNonexpansive P) (hconn : IsNLMCUniformConnected P)
    {f₁ f₂ g₁ g₂ : X → ℝ} {x₁ x₂ : X}
    (hcluster₁ : MapClusterPt g₁ atTop (nlmcCenteredOrbit P f₁ x₁))
    (hcluster₂ : MapClusterPt g₂ atTop (nlmcCenteredOrbit P f₂ x₂)) :
    Tendsto (nlmcCenteredOrbit P f₁ x₁) atTop (nhds g₁) ∧
      Tendsto (nlmcCenteredOrbit P f₂ x₂) atTop (nhds g₂) ∧
      g₂ = fun y ↦ g₁ y - g₁ x₂ :=
  tendsto_nlmcCenteredOrbit_unique_of_isNLMCUniformConnectedOn isNLMCDomain_univ
    (mapsTo_univ P Set.univ) (hmono.monotoneOn Set.univ)
    ((isSupNonexpansive_iff_on_univ P).1 hnonexp)
    ((isNLMCUniformConnected_iff_on_univ P).1 hconn) trivial trivial hcluster₁ hcluster₂

end UniformConnectedConvergence

end PaperLib.Dynamics
