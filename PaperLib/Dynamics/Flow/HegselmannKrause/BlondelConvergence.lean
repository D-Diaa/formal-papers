module

public import PaperLib.Dynamics.Flow.HegselmannKrause.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Continuous-Time Hegselmann–Krause Equilibrium Convergence and Terminal Cluster Consensus

This module proves the equilibrium-convergence, terminal-cluster consensus, and almost-everywhere
non-boundary existence theorems (Blondel, Hendrickx, and Tsitsiklis 2010; Hendrickx 2008) for the
continuous-time Hegselmann–Krause bounded-confidence opinion dynamics model
$$
  \frac{\mathrm{d}}{\mathrm{d}t} x_i(t)
  = \sum_{j : |x_i(t) - x_j(t)| < r} \bigl(x_j(t) - x_i(t)\bigr),
  \qquad i \in \{0, \dots, n - 1\},
$$
with positive confidence threshold $r > 0$:

1. **Finite-switching equilibrium convergence**
   (`PaperLib.Dynamics.HasFiniteHKSwitching.exists_tendsto_equilibria`,
   `PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol.exists_tendsto_equilibria`):
   every regular Carathéodory solution (or trajectory with finite Hegselmann–Krause switching) on
   $[t_0, \infty)$ with $r > 0$ converges exponentially after its terminal switching time
   $T \ge t_0$ to the terminal cluster-mean profile $x^* \in F_r(n)$.
2. **Eventual topology stabilization and intra-cluster consensus**
   (`PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol`
   `.exists_terminal_switching_and_cluster_consensus`):
   every regular Carathéodory solution with $r > 0$ eventually stabilizes its interaction graph and
   cluster partition after a terminal switching time $T \ge t_0$, and all agents belonging to the
   same terminal cluster $C_r(x(T), i)$ converge to a common asymptotic opinion $x^*_i = x^*_j$.
3. **Lebesgue nullity of switching hyperplanes and two-agent a.e. global existence**
   (`PaperLib.Dynamics.ae_abs_sub_ne`,
   `PaperLib.Dynamics.ae_exists_hegselmannKrauseCaratheodorySol_fin_two`,
   `PaperLib.Dynamics.ae_exists_hegselmannKrauseCaratheodorySol_tendsto_equilibria_fin_two`):
   for every $n \in \mathbb{N}$ and $r \in \mathbb{R}$, Lebesgue-almost every initial profile
   $x_0 \in \mathbb{R}^n$ satisfies $|x_0(i) - x_0(j)| \ne r$ for all $i \ne j$; in particular, for
   $n = 2$ and $r > 0$, Lebesgue-almost every initial profile admits a global regular Carathéodory
   solution on $[t_0, \infty)$ converging to an equilibrium in $F_r(2)$.

## Main results

- `PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol.hasFiniteHKSwitching`.
- `PaperLib.Dynamics.HasFiniteHKSwitching.exists_tendsto_equilibria`.
- `PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol.exists_tendsto_equilibria`.
- `PaperLib.Dynamics.IsHegselmannKrauseCaratheodorySol`
  `.exists_terminal_switching_and_cluster_consensus`.
- `PaperLib.Dynamics.ae_abs_sub_ne`.
- `PaperLib.Dynamics.ae_exists_hegselmannKrauseCaratheodorySol_fin_two`.
- `PaperLib.Dynamics.ae_exists_hegselmannKrauseCaratheodorySol_tendsto_equilibria_fin_two`.

## References

- V. D. Blondel, J. M. Hendrickx, and J. N. Tsitsiklis, *Continuous-Time Average-Preserving
  Opinion Dynamics with Opinion-Dependent Communications*, SIAM J. Control Optim. 48 (2010),
  5214–5240. DOI: `10.1137/090766188`.
- S. R. Etesami and T. Başar, *Game-Theoretic Analysis of the Hegselmann–Krause Model for Opinion
  Dynamics in Finite Dimensions*, IEEE Trans. Automat. Control 60 (2015), 1886–1897.
  DOI: `10.1109/TAC.2015.2394954`.
-/

public section

namespace PaperLib.Dynamics

/-- Every regular Carathéodory solution of the threshold-`r` Hegselmann–Krause dynamics on
`[t₀, ∞)` has finite Hegselmann–Krause switching on `[t₀, ∞)`. -/
theorem IsHegselmannKrauseCaratheodorySol.hasFiniteHKSwitching {n : ℕ} {r t₀ : ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsHegselmannKrauseCaratheodorySol r x t₀) :
    HasFiniteHKSwitching r x t₀ :=
  hx.2.2.2

private theorem hasDerivAt_finset_sum {α : Type*} (S : Finset α) (f : α → ℝ → ℝ)
    (f' : α → ℝ) {t : ℝ} (hf : ∀ i ∈ S, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ ∑ i ∈ S, f i s) (∑ i ∈ S, f' i) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (0 : ℝ)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_sum_finset {α : Type*} (S : Finset α) (f : α → ℝ → ℝ) (a : α → ℝ)
    (hf : ∀ i ∈ S, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ S, f i t) Filter.atTop (nhds (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem antitoneOn_Ici_of_deriv_nonpos {f f' : ℝ → ℝ} {T : ℝ}
    (hfc : ContinuousOn f (Set.Ici T))
    (hderiv : ∀ t > T, HasDerivAt f (f' t) t)
    (hnonpos : ∀ t > T, f' t ≤ 0) :
    AntitoneOn f (Set.Ici T) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hsub : Set.Icc a b ⊆ Set.Ici T := fun z hz ↦ le_trans ha hz.1
    have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t :=
      fun t ht ↦ hderiv t (lt_of_le_of_lt ha ht.1)
    rcases exists_hasDerivAt_eq_slope f f' hlt (hfc.mono hsub) hdiff with ⟨c, hc, hslope⟩
    have hc_gt : T < c := lt_of_le_of_lt ha hc.1
    have hle : f' c ≤ 0 := hnonpos c hc_gt
    rw [hslope, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hle
    linarith

private theorem eq_on_Ici_of_hasDerivAt_zero {f : ℝ → ℝ} {T : ℝ}
    (hfc : ContinuousOn f (Set.Ici T))
    (hderiv : ∀ t > T, HasDerivAt f 0 t) {t : ℝ} (ht : T ≤ t) :
    f t = f T := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rfl
  · have hsub : Set.Icc T t ⊆ Set.Ici T := fun z hz ↦ hz.1
    rcases exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt (hfc.mono hsub)
      (fun s hs ↦ hderiv s hs.1) with ⟨_, _, hslope⟩
    rw [eq_comm, div_eq_iff (sub_ne_zero.mpr hlt.ne'), zero_mul, sub_eq_zero] at hslope
    exact hslope

private theorem hegselmannKrauseField_eq_of_boundedConfidenceGraph_eq {n : ℕ} {r : ℝ}
    {x w : Fin n → ℝ}
    (hG : boundedConfidenceGraph r x = boundedConfidenceGraph r w) (y : Fin n → ℝ)
    (hxy : y = x) (i : Fin n) :
    hegselmannKrauseField r x i =
      ∑ j ∈ boundedConfidenceNeighbors r w i, (y j - y i) := by
  classical
  subst hxy
  rw [hegselmannKrauseField_apply]
  simp only [boundedConfidenceNeighbors_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have hadj : (boundedConfidenceGraph r y).Adj i j ↔ (boundedConfidenceGraph r w).Adj i j := by
      rw [hG]
    rw [boundedConfidenceGraph_adj, boundedConfidenceGraph_adj] at hadj
    have hlt : |y i - y j| < r ↔ |w i - w j| < r :=
      ⟨fun h ↦ (hadj.mp ⟨hij, h⟩).2, fun h ↦ (hadj.mpr ⟨hij, h⟩).2⟩
    simp only [hlt]

private theorem mem_cluster_of_mem_neighbors {n : ℕ} {r : ℝ} {w : Fin n → ℝ} {i j k : Fin n}
    (hj : j ∈ boundedConfidenceCluster r w i)
    (hk : k ∈ boundedConfidenceNeighbors r w j) :
    k ∈ boundedConfidenceCluster r w i := by
  rw [boundedConfidenceCluster_eq_of_mem r w hj, mem_boundedConfidenceCluster_iff]
  rw [mem_boundedConfidenceNeighbors_iff] at hk
  rcases eq_or_ne j k with rfl | hjk
  · exact SimpleGraph.Reachable.refl j
  · exact SimpleGraph.Adj.reachable ⟨hjk, hk⟩

private theorem sum_cluster_cross_neighbors_eq_zero {n : ℕ} (r : ℝ) (w y : Fin n → ℝ)
    (i : Fin n) :
    ∑ j ∈ boundedConfidenceCluster r w i,
      ∑ k ∈ boundedConfidenceNeighbors r w j, (y k - y j) = 0 := by
  classical
  let C := boundedConfidenceCluster r w i
  have hrew :
      (∑ j ∈ C, ∑ k ∈ boundedConfidenceNeighbors r w j, (y k - y j)) =
        ∑ j ∈ C, ∑ k ∈ C, if |w j - w k| < r then y k - y j else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, mem_boundedConfidenceNeighbors_iff]
    exact ⟨fun hk ↦ ⟨mem_cluster_of_mem_neighbors hj
      ((mem_boundedConfidenceNeighbors_iff r w j k).mpr hk), hk⟩, fun hk ↦ hk.2⟩
  rw [hrew]
  have hswap :
      (∑ j ∈ C, ∑ k ∈ C, if |w j - w k| < r then y k - y j else 0) =
        ∑ j ∈ C, ∑ k ∈ C, if |w j - w k| < r then y j - y k else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [abs_sub_comm]
  have hadd :
      (∑ j ∈ C, ∑ k ∈ C, if |w j - w k| < r then y k - y j else 0) +
        (∑ j ∈ C, ∑ k ∈ C, if |w j - w k| < r then y j - y k else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs <;> ring
  linarith

private theorem sum_mul_sub_cross_boundedConfidence_eq_neg_half_sum {n : ℕ} (r : ℝ)
    (w z : Fin n → ℝ) :
    ∑ i : Fin n, z i * (∑ j ∈ boundedConfidenceNeighbors r w i, (z j - z i)) =
      -(1 / 2 : ℝ) *
        ∑ i : Fin n, ∑ j ∈ boundedConfidenceNeighbors r w i, (z i - z j) ^ 2 := by
  classical
  have hL :
      ∑ i : Fin n, z i * (∑ j ∈ boundedConfidenceNeighbors r w i, (z j - z i)) =
        ∑ i : Fin n, ∑ j : Fin n, if |w i - w j| < r then z i * (z j - z i) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, boundedConfidenceNeighbors_def, Finset.sum_filter]
  have hR :
      (∑ i : Fin n, ∑ j ∈ boundedConfidenceNeighbors r w i, (z i - z j) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, if |w i - w j| < r then (z i - z j) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [boundedConfidenceNeighbors_def, Finset.sum_filter]
  rw [hL, hR]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, if |w i - w j| < r then z i * (z j - z i) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if |w i - w j| < r then z j * (z i - z j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_sub_comm]
  have hadd :
      (∑ i : Fin n, ∑ j : Fin n, if |w i - w j| < r then z i * (z j - z i) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if |w i - w j| < r then z j * (z i - z j) else 0) =
        -(∑ i : Fin n, ∑ j : Fin n, if |w i - w j| < r then (z i - z j) ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  linarith

private theorem sq_sub_le_sum_neighbors_of_adj {n : ℕ} {r : ℝ} {w y : Fin n → ℝ}
    {u v : Fin n} (hadj : (boundedConfidenceGraph r w).Adj u v) :
    (y u - y v) ^ 2 ≤
      ∑ a : Fin n, ∑ b ∈ boundedConfidenceNeighbors r w a, (y a - y b) ^ 2 := by
  have hmem : v ∈ boundedConfidenceNeighbors r w u :=
    (mem_boundedConfidenceNeighbors_iff r w u v).mpr
      ((boundedConfidenceGraph_adj r w u v).mp hadj).2
  have h1 : (y u - y v) ^ 2 ≤ ∑ b ∈ boundedConfidenceNeighbors r w u, (y u - y b) ^ 2 :=
    Finset.single_le_sum (fun b _ ↦ sq_nonneg (y u - y b)) hmem
  have h2 :
      (∑ b ∈ boundedConfidenceNeighbors r w u, (y u - y b) ^ 2) ≤
        ∑ a : Fin n, ∑ b ∈ boundedConfidenceNeighbors r w a, (y a - y b) ^ 2 :=
    Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (y a - y b))
      (Finset.mem_univ u)
  exact le_trans h1 h2

private theorem walk_sq_sub_le_four_pow_mul_sum {n : ℕ} {r : ℝ} {w : Fin n → ℝ}
    (y : Fin n → ℝ) {u v : Fin n} (p : (boundedConfidenceGraph r w).Walk u v) :
    (y u - y v) ^ 2 ≤
      (4 : ℝ) ^ p.length *
        ∑ a : Fin n, ∑ b ∈ boundedConfidenceNeighbors r w a, (y a - y b) ^ 2 := by
  let D := ∑ a : Fin n, ∑ b ∈ boundedConfidenceNeighbors r w a, (y a - y b) ^ 2
  have hD_nonneg : 0 ≤ D :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (y a - y b)
  change (y u - y v) ^ 2 ≤ (4 : ℝ) ^ p.length * D
  induction p with
  | nil =>
    simpa using hD_nonneg
  | @cons u u' v hadj p' ih =>
    have hadj_le : (y u - y u') ^ 2 ≤ D := sq_sub_le_sum_neighbors_of_adj hadj
    have hpow_ge : (1 : ℝ) ≤ (4 : ℝ) ^ p'.length := one_le_pow₀ (by norm_num)
    have hadj_pow : (y u - y u') ^ 2 ≤ (4 : ℝ) ^ p'.length * D := by
      have h1 : 1 * D ≤ (4 : ℝ) ^ p'.length * D :=
        mul_le_mul_of_nonneg_right hpow_ge hD_nonneg
      linarith
    have hquad : (y u - y v) ^ 2 ≤ 2 * (y u - y u') ^ 2 + 2 * (y u' - y v) ^ 2 := by
      have h0 : 0 ≤ ((y u - y u') - (y u' - y v)) ^ 2 := sq_nonneg _
      linarith
    simp only [SimpleGraph.Walk.length_cons, pow_succ]
    linarith

private theorem cluster_sq_sub_le_four_pow_mul_sum {n : ℕ} {r : ℝ} {w : Fin n → ℝ}
    (y : Fin n → ℝ) {u v : Fin n} (hv : v ∈ boundedConfidenceCluster r w u) :
    (y u - y v) ^ 2 ≤
      (4 : ℝ) ^ n *
        ∑ a : Fin n, ∑ b ∈ boundedConfidenceNeighbors r w a, (y a - y b) ^ 2 := by
  let D := ∑ a : Fin n, ∑ b ∈ boundedConfidenceNeighbors r w a, (y a - y b) ^ 2
  have hD_nonneg : 0 ≤ D :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (y a - y b)
  rw [mem_boundedConfidenceCluster_iff] at hv
  rcases hv with ⟨p⟩
  have hpath : p.bypass.IsPath := p.bypass_isPath
  have hlen : p.bypass.length ≤ n := by
    have hlt := hpath.length_lt
    rw [Fintype.card_fin] at hlt
    exact Nat.le_of_lt hlt
  have h1 := walk_sq_sub_le_four_pow_mul_sum y p.bypass
  have h2 : (4 : ℝ) ^ p.bypass.length ≤ (4 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) hlen
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hD_nonneg)

private theorem sq_sub_mean_le_sum_sq_sub {n : ℕ} (S : Finset (Fin n)) (y : Fin n → ℝ)
    {u : Fin n} (hu : u ∈ S) {c : ℝ} (hc : ∑ v ∈ S, y v = (S.card : ℝ) * c) :
    (y u - c) ^ 2 ≤ ∑ v ∈ S, (y u - y v) ^ 2 := by
  have hcard_ge : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨u, hu⟩
  have hident :
      (∑ v ∈ S, (y u - y v) ^ 2) - (S.card : ℝ) * (y u - c) ^ 2 =
        ∑ v ∈ S, (y v - c) ^ 2 := by
    have hterm :
        ∀ v : Fin n,
          (y u - y v) ^ 2 - (y u - c) ^ 2 - (y v - c) ^ 2 =
            2 * (y u - c) * (c - y v) := fun v ↦ by ring
    have hsum :
        ∑ v ∈ S, ((y u - y v) ^ 2 - (y u - c) ^ 2 - (y v - c) ^ 2) =
          2 * (y u - c) * ((S.card : ℝ) * c - ∑ v ∈ S, y v) := by
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hc, sub_self, mul_zero] at hsum
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  have hrem_nonneg : 0 ≤ ∑ v ∈ S, (y v - c) ^ 2 :=
    Finset.sum_nonneg fun v _ ↦ sq_nonneg (y v - c)
  have h1 : (y u - c) ^ 2 ≤ (S.card : ℝ) * (y u - c) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hcard_ge (sq_nonneg (y u - c))
    linarith
  linarith

/-- **Blondel–Hendrickx–Tsitsiklis Finite-Switching Equilibrium Convergence Theorem** (Blondel,
Hendrickx, and Tsitsiklis, *SIAM J. Control Optim.* 48(8), 2010, Theorem 2; Hendrickx 2008):
every trajectory `x : ℝ → Fin n → ℝ` with finite Hegselmann–Krause switching on `[t₀, ∞)`
converges as `t → ∞` to an equilibrium profile `x_star ∈ hegselmannKrauseEquilibria r n`. -/
theorem HasFiniteHKSwitching.exists_tendsto_equilibria {n : ℕ} {r t₀ : ℝ}
    {x : ℝ → Fin n → ℝ} (hx : HasFiniteHKSwitching r x t₀) :
    ∃ x_star ∈ hegselmannKrauseEquilibria r n,
      Filter.Tendsto x Filter.atTop (nhds x_star) := by
  rcases hx with ⟨hcont, _, m, τ, hτ₀, hmono, _, hterm_graph, hterm_cl⟩
  let T : ℝ := τ (Fin.last m)
  have ht₀T : t₀ ≤ T := by
    rw [← hτ₀]
    exact hmono.monotone (Fin.zero_le _)
  let w₀ : Fin n → ℝ := x (T + 1)
  have hcl_w₀ : ∀ t ≥ T, ∀ i : Fin n,
      boundedConfidenceCluster r (x t) i = boundedConfidenceCluster r w₀ i := by
    intro t ht i
    rw [hterm_cl t ht i, ← hterm_cl (T + 1) (by linarith) i]
  let C : Fin n → Finset (Fin n) := fun i ↦ boundedConfidenceCluster r w₀ i
  have hC_card_pos : ∀ i : Fin n, 0 < ((C i).card : ℝ) := fun i ↦ by
    exact_mod_cast (boundedConfidenceCluster_nonempty r w₀ i).card_pos
  have hC_card_ne : ∀ i : Fin n, ((C i).card : ℝ) ≠ 0 := fun i ↦ (hC_card_pos i).ne'
  let x_star : Fin n → ℝ := fun i ↦ (∑ j ∈ C i, x T j) / ((C i).card : ℝ)
  have hx_star_eq : ∀ i : Fin n, ∀ j ∈ C i, x_star i = x_star j := by
    intro i j hj
    have hCeq : C i = C j := boundedConfidenceCluster_eq_of_mem r w₀ hj
    dsimp [x_star]
    rw [hCeq]
  have hcont_coord : ∀ j : Fin n, ContinuousOn (fun s ↦ x s j) (Set.Ici T) := fun j ↦
    ((continuous_apply j).comp_continuousOn hcont).mono fun s hs ↦ le_trans ht₀T hs
  have hsum_const : ∀ t ≥ T, ∀ i : Fin n,
      ∑ j ∈ C i, x t j = ((C i).card : ℝ) * x_star i := by
    intro t ht i
    have hcont_sum : ContinuousOn (fun s ↦ ∑ j ∈ C i, x s j) (Set.Ici T) := by
      classical
      induction C i using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (hcont_coord j).add ih
    have hderiv_sum : ∀ s > T, HasDerivAt (fun τ ↦ ∑ j ∈ C i, x τ j) 0 s := by
      intro s hs
      have hd := hasDerivAt_finset_sum (C i) (fun j τ ↦ x τ j)
        (fun j ↦ hegselmannKrauseField r (x s) j) (fun j _ ↦ (hterm_graph s hs).2 j)
      have hzero : ∑ j ∈ C i, hegselmannKrauseField r (x s) j = 0 := by
        have hrew :
            ∑ j ∈ C i, hegselmannKrauseField r (x s) j =
              ∑ j ∈ C i, ∑ k ∈ boundedConfidenceNeighbors r w₀ j, (x s k - x s j) :=
          Finset.sum_congr rfl fun j _ ↦
            hegselmannKrauseField_eq_of_boundedConfidenceGraph_eq (hterm_graph s hs).1 (x s) rfl j
        rw [hrew, sum_cluster_cross_neighbors_eq_zero]
      rwa [hzero] at hd
    rw [eq_on_Ici_of_hasDerivAt_zero hcont_sum hderiv_sum ht]
    dsimp [x_star]
    rw [mul_div_cancel₀ _ (hC_card_ne i)]
  let Φ : ℝ → ℝ := fun t ↦ ∑ i : Fin n, (x t i - x_star i) ^ 2
  let D : ℝ → ℝ := fun t ↦
    ∑ i : Fin n, ∑ j ∈ boundedConfidenceNeighbors r w₀ i, (x t i - x t j) ^ 2
  have hΦ_nonneg : ∀ t : ℝ, 0 ≤ Φ t := fun t ↦
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (x t i - x_star i)
  have hΦ_cont : ContinuousOn Φ (Set.Ici T) := by
    classical
    change ContinuousOn (fun s ↦ ∑ i ∈ (Finset.univ : Finset (Fin n)), (x s i - x_star i) ^ 2)
      (Set.Ici T)
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (((hcont_coord j).sub continuousOn_const).pow 2).add ih
  have hΦ_deriv : ∀ t > T, HasDerivAt Φ (-D t) t := by
    intro t ht
    have hterm : ∀ i : Fin n,
        HasDerivAt (fun s ↦ (x s i - x_star i) ^ 2)
          (2 * (x t i - x_star i) * hegselmannKrauseField r (x t) i) t := by
      intro i
      have h1 := ((hterm_graph t ht).2 i).sub_const (x_star i)
      have h2 := h1.mul h1
      convert h2 using 1
      · ext s
        simp only [Pi.mul_apply]
        ring
      · ring
    have hsum := hasDerivAt_finset_sum Finset.univ (fun i s ↦ (x s i - x_star i) ^ 2)
      (fun i ↦ 2 * (x t i - x_star i) * hegselmannKrauseField r (x t) i)
      (fun i _ ↦ hterm i)
    have hval :
        (∑ i : Fin n, 2 * (x t i - x_star i) * hegselmannKrauseField r (x t) i) = -D t := by
      have hrew :
          (∑ i : Fin n, 2 * (x t i - x_star i) * hegselmannKrauseField r (x t) i) =
            2 * ∑ i : Fin n, (x t i - x_star i) *
              (∑ j ∈ boundedConfidenceNeighbors r w₀ i,
                ((x t j - x_star j) - (x t i - x_star i))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc,
          hegselmannKrauseField_eq_of_boundedConfidenceGraph_eq (hterm_graph t ht).1 (x t) rfl i]
        congr 2
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_cl : j ∈ C i :=
          mem_cluster_of_mem_neighbors (self_mem_boundedConfidenceCluster r w₀ i) hj
        rw [hx_star_eq i j hj_cl]
        ring
      rw [hrew,
        sum_mul_sub_cross_boundedConfidence_eq_neg_half_sum r w₀ (fun i ↦ x t i - x_star i)]
      have hD_eq :
          (∑ i : Fin n, ∑ j ∈ boundedConfidenceNeighbors r w₀ i,
            ((x t i - x_star i) - (x t j - x_star j)) ^ 2) = D t := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_cl : j ∈ C i :=
          mem_cluster_of_mem_neighbors (self_mem_boundedConfidenceCluster r w₀ i) hj
        rw [hx_star_eq i j hj_cl]
        ring
      rw [hD_eq]
      ring
    rwa [hval] at hsum
  let K : ℝ := ((n : ℝ) ^ 2 + 1) * (4 : ℝ) ^ n
  have hK_pos : 0 < K := by
    dsimp [K]
    positivity
  have hΦ_le_KD : ∀ t ≥ T, Φ t ≤ K * D t := by
    intro t ht
    have hD_nonneg : 0 ≤ D t :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (x t a - x t b)
    have hcoord_le : ∀ i : Fin n, (x t i - x_star i) ^ 2 ≤ (n : ℝ) * (4 : ℝ) ^ n * D t := by
      intro i
      have h1 : (x t i - x_star i) ^ 2 ≤ ∑ j ∈ C i, (x t i - x t j) ^ 2 :=
        sq_sub_mean_le_sum_sq_sub (C i) (x t) (self_mem_boundedConfidenceCluster r w₀ i)
          (hsum_const t ht i)
      have h2 : (∑ j ∈ C i, (x t i - x t j) ^ 2) ≤ ∑ _j ∈ C i, ((4 : ℝ) ^ n * D t) :=
        Finset.sum_le_sum fun j hj ↦ cluster_sq_sub_le_four_pow_mul_sum (x t) hj
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have hcard_le : ((C i).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (C i).card_le_univ.trans (by simp)
      have h3 : ((C i).card : ℝ) * ((4 : ℝ) ^ n * D t) ≤ (n : ℝ) * ((4 : ℝ) ^ n * D t) :=
        mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by positivity) hD_nonneg)
      linarith
    have hsum_le :
        Φ t ≤ ∑ _i : Fin n, ((n : ℝ) * (4 : ℝ) ^ n * D t) :=
      Finset.sum_le_sum fun i _ ↦ hcoord_le i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hextra : 0 ≤ (4 : ℝ) ^ n * D t := mul_nonneg (by positivity) hD_nonneg
    dsimp [K]
    linarith
  let α : ℝ := K⁻¹
  have hα_pos : 0 < α := inv_pos.mpr hK_pos
  let Ψ : ℝ → ℝ := fun t ↦ Real.exp (α * (t - T)) * Φ t
  have hΨ_cont : ContinuousOn Ψ (Set.Ici T) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul hΦ_cont
  have hΨ_antitone : AntitoneOn Ψ (Set.Ici T) := by
    refine antitoneOn_Ici_of_deriv_nonpos hΨ_cont
      (f' := fun t ↦ Real.exp (α * (t - T)) * (α * Φ t - D t))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have h1 : HasDerivAt (fun s : ℝ ↦ α * (s - T)) α t := by
        simpa using ((hasDerivAt_id t).sub_const T).const_mul α
      have h2 := h1.exp.mul (hΦ_deriv t ht)
      convert h2 using 1
      ring
    · have hexp_nonneg : 0 ≤ Real.exp (α * (t - T)) := (Real.exp_pos _).le
      have hbound : α * Φ t - D t ≤ 0 := by
        have hle := hΦ_le_KD t ht.le
        have hmul := mul_le_mul_of_nonneg_left hle hα_pos.le
        have hαK : α * (K * D t) = D t := by
          dsimp [α]
          rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hexp_nonneg hbound
  have hΦ_bound : ∀ t ≥ T, Φ t ≤ Real.exp (-α * (t - T)) * Φ T := by
    intro t ht
    have hle : Ψ t ≤ Ψ T := hΨ_antitone (le_rfl : T ∈ Set.Ici T) ht ht
    dsimp [Ψ] at hle
    rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-α * (t - T))).le
    have hexp_cancel :
        Real.exp (-α * (t - T)) * (Real.exp (α * (t - T)) * Φ t) = Φ t := by
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : -α * (t - T) + α * (t - T) = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    rwa [hexp_cancel] at hmul
  have hΦ_tendsto : Filter.Tendsto Φ Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ ↦ -α * (t - T)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos)
        (Filter.tendsto_id.atTop_add tendsto_const_nhds)
    have hexp :
        Filter.Tendsto (fun t : ℝ ↦ Real.exp (-α * (t - T)) * Φ T) Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const (Φ T)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Filter.Eventually.of_forall hΦ_nonneg) ?_
    filter_upwards [Filter.eventually_ge_atTop T] with t ht
    exact hΦ_bound t ht
  have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds x_star) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    rcases Metric.tendsto_atTop.mp hΦ_tendsto (ε ^ 2) hε2 with ⟨T₁, hT₁⟩
    refine ⟨T₁, fun t ht ↦ ?_⟩
    have hΦ_lt : Φ t < ε ^ 2 := by
      have hdist := hT₁ t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΦ_nonneg t)] at hdist
      exact hdist
    have hi_le : (x t i - x_star i) ^ 2 ≤ Φ t :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x t j - x_star j)) (Finset.mem_univ i)
    have hi_lt : (x t i - x_star i) ^ 2 < ε ^ 2 := lt_of_le_of_lt hi_le hΦ_lt
    rw [Real.dist_eq]
    have habs : |x t i - x_star i| < |ε| := sq_lt_sq.mp hi_lt
    rwa [abs_of_pos hε] at habs
  have hx_star_mem : x_star ∈ hegselmannKrauseEquilibria r n := by
    intro i j
    by_cases hj : j ∈ C i
    · exact Or.inl (hx_star_eq i j hj)
    · right
      have hcoord : ∀ k : Fin n, Filter.Tendsto (fun t ↦ x t k) Filter.atTop (nhds (x_star k)) :=
        tendsto_pi_nhds.mp hx_tendsto
      have habs_tendsto :
          Filter.Tendsto (fun t ↦ |x t i - x t j|) Filter.atTop (nhds |x_star i - x_star j|) :=
        ((hcoord i).sub (hcoord j)).abs
      refine ge_of_tendsto habs_tendsto ?_
      filter_upwards [Filter.eventually_gt_atTop T] with t ht
      by_contra! hlt
      have hadj : (boundedConfidenceGraph r (x t)).Adj i j := by
        refine ⟨?_, hlt⟩
        rintro rfl
        exact hj (self_mem_boundedConfidenceCluster r w₀ i)
      have hmem : j ∈ boundedConfidenceCluster r (x t) i := by
        rw [mem_boundedConfidenceCluster_iff]
        exact hadj.reachable
      rw [hcl_w₀ t ht.le i] at hmem
      exact hj hmem
  exact ⟨x_star, hx_star_mem, hx_tendsto⟩

/-- Every regular Carathéodory solution of the threshold-`r` Hegselmann–Krause dynamics on
`[t₀, ∞)` converges as `t → ∞` to an equilibrium profile
`x_star ∈ hegselmannKrauseEquilibria r n`. -/
theorem IsHegselmannKrauseCaratheodorySol.exists_tendsto_equilibria {n : ℕ} {r t₀ : ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsHegselmannKrauseCaratheodorySol r x t₀) :
    ∃ x_star ∈ hegselmannKrauseEquilibria r n,
      Filter.Tendsto x Filter.atTop (nhds x_star) :=
  hx.hasFiniteHKSwitching.exists_tendsto_equilibria

private theorem deriv_limit_eq_zero_of_tendsto {f f' : ℝ → ℝ} {T c L : ℝ}
    (hderiv : ∀ t > T, HasDerivAt f (f' t) t)
    (hf : Filter.Tendsto f Filter.atTop (nhds c))
    (hf' : Filter.Tendsto f' Filter.atTop (nhds L)) :
    L = 0 := by
  by_contra hL
  have hpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hL)
  rcases Metric.tendsto_atTop.mp hf' (|L| / 2) hpos with ⟨T₁, hT₁⟩
  have hdiff : Filter.Tendsto (fun t : ℝ ↦ f (t + 1) - f t) Filter.atTop (nhds 0) := by
    have hshift : Filter.Tendsto (fun t : ℝ ↦ f (t + 1)) Filter.atTop (nhds c) :=
      hf.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id)
    simpa using hshift.sub hf
  rcases Metric.tendsto_atTop.mp hdiff (|L| / 2) hpos with ⟨T₂, hT₂⟩
  let t : ℝ := max (T + 1) (max T₁ T₂)
  have ht_gt : T < t := lt_of_lt_of_le (lt_add_one T) (le_max_left _ _)
  have ht_T₁ : T₁ ≤ t := le_trans (le_max_left T₁ T₂) (le_max_right _ _)
  have ht_T₂ : T₂ ≤ t := le_trans (le_max_right T₁ T₂) (le_max_right _ _)
  have hcont_on : ContinuousOn f (Set.Icc t (t + 1)) := by
    intro s hs
    exact (hderiv s (lt_of_lt_of_le ht_gt hs.1)).continuousAt.continuousWithinAt
  have hderiv_on : ∀ s ∈ Set.Ioo t (t + 1), HasDerivAt f (f' s) s :=
    fun s hs ↦ hderiv s (lt_trans ht_gt hs.1)
  rcases exists_hasDerivAt_eq_slope f f' (lt_add_one t) hcont_on hderiv_on with
    ⟨ξ, hξ_mem, hξ_eq⟩
  have hξ_eq' : f' ξ = f (t + 1) - f t := by
    rw [hξ_eq, add_sub_cancel_left, div_one]
  have h1 : |f' ξ - L| < |L| / 2 := by
    simpa [Real.dist_eq] using hT₁ ξ (le_trans ht_T₁ hξ_mem.1.le)
  have h2 : |f' ξ| < |L| / 2 := by
    rw [hξ_eq']
    simpa [Real.dist_eq] using hT₂ t ht_T₂
  have htri : |L| ≤ |f' ξ - L| + |f' ξ| := by
    have h := abs_add_le (L - f' ξ) (f' ξ)
    rw [sub_add_cancel, abs_sub_comm] at h
    exact h
  linarith

/-- Eventual topology stabilization and intra-cluster consensus along any Hegselmann–Krause
Carathéodory solution: there exist a terminal switching time `T ≥ t₀` and an equilibrium
`x_star ∈ hegselmannKrauseEquilibria r n` such that `x(t) → x_star` as `t → ∞`, the interaction
graph is constant on `(T, ∞)`, `x` is a classical solution on `(T, ∞)`, the cluster partition is
constant on `[T, ∞)`, and any two agents `i, j` in the same terminal cluster
`boundedConfidenceCluster r (x T) i` converge to the same limit `x_star i = x_star j`. -/
theorem IsHegselmannKrauseCaratheodorySol.exists_terminal_switching_and_cluster_consensus
    {n : ℕ} {r t₀ : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsHegselmannKrauseCaratheodorySol r x t₀) :
    ∃ (T : ℝ) (x_star : Fin n → ℝ),
      t₀ ≤ T ∧
        x_star ∈ hegselmannKrauseEquilibria r n ∧
        Filter.Tendsto x Filter.atTop (nhds x_star) ∧
        (∀ t > T,
          boundedConfidenceGraph r (x t) = boundedConfidenceGraph r (x (T + 1)) ∧
            ∀ i : Fin n,
              HasDerivAt (fun s ↦ x s i) (hegselmannKrauseField r (x t) i) t) ∧
        (∀ t ≥ T, ∀ i : Fin n,
          boundedConfidenceCluster r (x t) i = boundedConfidenceCluster r (x T) i) ∧
        (∀ i : Fin n, ∀ j ∈ boundedConfidenceCluster r (x T) i, x_star i = x_star j) := by
  rcases hx.hasFiniteHKSwitching with ⟨_, _, m, τ, hτ₀, hmono, _, hterm_graph, hterm_cl⟩
  rcases hx.exists_tendsto_equilibria with ⟨x_star, hx_star, hlim⟩
  let T : ℝ := τ (Fin.last m)
  have hT : t₀ ≤ T := by
    rw [← hτ₀]
    exact hmono.monotone (Fin.zero_le _)
  refine ⟨T, x_star, hT, hx_star, hlim, hterm_graph, hterm_cl, ?_⟩
  have hcoord : ∀ k : Fin n, Filter.Tendsto (fun t ↦ x t k) Filter.atTop (nhds (x_star k)) :=
    tendsto_pi_nhds.mp hlim
  have hfield_lim :
      ∀ k : Fin n,
        ∑ l ∈ (boundedConfidenceGraph r (x (T + 1))).neighborFinset k,
          (x_star l - x_star k) = 0 := by
    intro k
    have hfield_tendsto :
        Filter.Tendsto (fun t ↦ hegselmannKrauseField r (x t) k) Filter.atTop
          (nhds (∑ l ∈ (boundedConfidenceGraph r (x (T + 1))).neighborFinset k,
            (x_star l - x_star k))) := by
      have hsum_tendsto :
          Filter.Tendsto
            (fun t ↦ ∑ l ∈ (boundedConfidenceGraph r (x (T + 1))).neighborFinset k,
              (x t l - x t k))
            Filter.atTop
            (nhds (∑ l ∈ (boundedConfidenceGraph r (x (T + 1))).neighborFinset k,
              (x_star l - x_star k))) :=
        tendsto_sum_finset _ (fun l t ↦ x t l - x t k) (fun l ↦ x_star l - x_star k)
          fun l _ ↦ (hcoord l).sub (hcoord k)
      refine hsum_tendsto.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop T] with t ht
      have hneig_eq :
          (boundedConfidenceGraph r (x (T + 1))).neighborFinset k =
            (boundedConfidenceGraph r (x t)).neighborFinset k := by
        ext l
        simp only [SimpleGraph.mem_neighborFinset, (hterm_graph t ht).1]
        rfl
      rw [hegselmannKrauseField_eq_sum_neighborFinset, hneig_eq]
    exact deriv_limit_eq_zero_of_tendsto
      (fun t ht ↦ (hterm_graph t ht).2 k) (hcoord k) hfield_tendsto
  have hfield_neig :
      ∀ k : Fin n,
        ∑ l ∈ boundedConfidenceNeighbors r (x (T + 1)) k, (x_star l - x_star k) = 0 := by
    intro k
    rw [← hfield_lim k]
    symm
    refine Finset.sum_subset (fun l hl ↦ ?_) (fun l hl hnot ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset, boundedConfidenceGraph_adj] at hl
      exact (mem_boundedConfidenceNeighbors_iff r (x (T + 1)) k l).mpr hl.2
    · rw [mem_boundedConfidenceNeighbors_iff] at hl
      rw [SimpleGraph.mem_neighborFinset, boundedConfidenceGraph_adj, not_and] at hnot
      have hlk : l = k := Classical.not_not.mp fun hkl ↦ hnot (Ne.symm hkl) hl
      rw [hlk, sub_self]
  have hsq_zero :
      (∑ k : Fin n, ∑ l ∈ boundedConfidenceNeighbors r (x (T + 1)) k,
        (x_star k - x_star l) ^ 2) = 0 := by
    have hmul :
        ∑ k : Fin n, x_star k *
          (∑ l ∈ boundedConfidenceNeighbors r (x (T + 1)) k, (x_star l - x_star k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hfield_neig k, mul_zero]
    rw [sum_mul_sub_cross_boundedConfidence_eq_neg_half_sum] at hmul
    linarith
  have hadj_eq :
      ∀ {u v : Fin n},
        (boundedConfidenceGraph r (x (T + 1))).Adj u v → x_star u = x_star v := by
    intro u v hadj
    have hlt : |x (T + 1) u - x (T + 1) v| < r :=
      ((boundedConfidenceGraph_adj r (x (T + 1)) u v).mp hadj).2
    have h0 : ∑ l ∈ boundedConfidenceNeighbors r (x (T + 1)) u, (x_star u - x_star l) ^ 2 = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg (x_star a - x_star b))] at hsq_zero
      exact hsq_zero u (Finset.mem_univ u)
    have h1 : (x_star u - x_star v) ^ 2 = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg (x_star u - x_star b))] at h0
      exact h0 v ((mem_boundedConfidenceNeighbors_iff r (x (T + 1)) u v).mpr hlt)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
  have hwalk_eq :
      ∀ {u v : Fin n},
        (boundedConfidenceGraph r (x (T + 1))).Walk u v → x_star u = x_star v := by
    intro u v w
    induction w with
    | nil => rfl
    | @cons u w_mid v hadj _ ih => exact (hadj_eq hadj).trans ih
  intro i j hj
  have hcl_eq :
      boundedConfidenceCluster r (x (T + 1)) i = boundedConfidenceCluster r (x T) i :=
    hterm_cl (T + 1) (by linarith) i
  rw [← hcl_eq, mem_boundedConfidenceCluster_iff] at hj
  rcases hj with ⟨w⟩
  exact hwalk_eq w

/-! ### Lebesgue nullity of switching hyperplanes and two-agent a.e. global existence -/

private theorem volume_sub_eq_const_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℝ) :
    MeasureTheory.volume {x₀ : Fin n → ℝ | x₀ i - x₀ j = c} = 0 := by
  classical
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := by
      rw [htop]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    change (Pi.single i (1 : ℝ) : Fin n → ℝ) i - (Pi.single i (1 : ℝ) : Fin n → ℝ) j = 0 at hmem
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero] at hmem
    exact one_ne_zero hmem
  have hker_zero :
      MeasureTheory.volume (LinearMap.ker L : Set (Fin n → ℝ)) = 0 :=
    MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker L) hker_ne_top
  let v : Fin n → ℝ := -(c • Pi.single i (1 : ℝ))
  have hsub :
      {x₀ : Fin n → ℝ | x₀ i - x₀ j = c} ⊆
        (fun x₀ : Fin n → ℝ ↦ x₀ + v) ⁻¹' (LinearMap.ker L : Set (Fin n → ℝ)) := by
    intro x₀ hx₀
    change x₀ i - x₀ j = c at hx₀
    rw [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
    change (x₀ + v) i - (x₀ + v) j = 0
    dsimp [v]
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
    linarith
  have htrans :
      MeasureTheory.volume
        ((fun x₀ : Fin n → ℝ ↦ x₀ + v) ⁻¹' (LinearMap.ker L : Set (Fin n → ℝ))) = 0 := by
    rw [MeasureTheory.measure_preimage_add_right, hker_zero]
  exact MeasureTheory.measure_mono_null hsub htrans

private theorem volume_abs_sub_eq_const_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    MeasureTheory.volume {x₀ : Fin n → ℝ | |x₀ i - x₀ j| = r} = 0 := by
  have hsub :
      {x₀ : Fin n → ℝ | |x₀ i - x₀ j| = r} ⊆
        {x₀ : Fin n → ℝ | x₀ i - x₀ j = r} ∪ {x₀ : Fin n → ℝ | x₀ i - x₀ j = -r} := by
    intro x₀ hx₀
    change |x₀ i - x₀ j| = r at hx₀
    rcases le_or_gt 0 (x₀ i - x₀ j) with hnonneg | hneg
    · left
      change x₀ i - x₀ j = r
      rw [← hx₀, abs_of_nonneg hnonneg]
    · right
      change x₀ i - x₀ j = -r
      rw [← hx₀, abs_of_neg hneg, neg_neg]
  exact MeasureTheory.measure_mono_null hsub
    (MeasureTheory.measure_union_null
      (volume_sub_eq_const_zero hij r) (volume_sub_eq_const_zero hij (-r)))

/-- For every finite population size `n : ℕ` and threshold `r : ℝ`, Lebesgue-almost every initial
opinion profile `x₀ : Fin n → ℝ` lies strictly off all pairwise switching hyperplanes
`|x₀ i - x₀ j| = r` (`i ≠ j`). -/
theorem ae_abs_sub_ne (n : ℕ) (r : ℝ) :
    ∀ᵐ x₀ ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)),
      ∀ i j : Fin n, i ≠ j → |x₀ i - x₀ j| ≠ r := by
  rw [MeasureTheory.ae_all_iff]
  intro i
  rw [MeasureTheory.ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne hij)
  · have hnull :
        MeasureTheory.volume {x₀ : Fin n → ℝ | ¬(i ≠ j → |x₀ i - x₀ j| ≠ r)} = 0 := by
      refine MeasureTheory.measure_mono_null (fun x₀ hx₀ ↦ ?_)
        (volume_abs_sub_eq_const_zero hij r)
      change ¬(i ≠ j → |x₀ i - x₀ j| ≠ r) at hx₀
      rw [not_imp, Classical.not_not] at hx₀
      exact hx₀.2
    exact MeasureTheory.ae_iff.mpr hnull

/-- For a two-agent population (`n = 2`) with positive confidence threshold `0 < r` and initial
time `t₀ : ℝ`, Lebesgue-almost every initial opinion profile `x₀ : Fin 2 → ℝ` admits a global
regular Carathéodory solution `x : ℝ → Fin 2 → ℝ` on `[t₀, ∞)` with `x t₀ = x₀`. -/
theorem ae_exists_hegselmannKrauseCaratheodorySol_fin_two {r t₀ : ℝ} (hr : 0 < r) :
    ∀ᵐ x₀ ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → ℝ)),
      ∃ x : ℝ → Fin 2 → ℝ,
        x t₀ = x₀ ∧ IsHegselmannKrauseCaratheodorySol r x t₀ := by
  filter_upwards [ae_abs_sub_ne 2 r] with x₀ hx₀
  rcases exists_caratheodorySol_fin_two_of_abs_sub_ne (t₀ := t₀) hr x₀
    (hx₀ 0 1 (by decide)) with ⟨x, _, hx₀_eq, hsol, _, _, _⟩
  exact ⟨x, hx₀_eq, hsol⟩

/-- For a two-agent population (`n = 2`) with positive confidence threshold `0 < r` and initial
time `t₀ : ℝ`, Lebesgue-almost every initial opinion profile `x₀ : Fin 2 → ℝ` admits a global
regular Carathéodory solution `x : ℝ → Fin 2 → ℝ` on `[t₀, ∞)` with `x t₀ = x₀` that converges as
`t → ∞` to an equilibrium profile `x_star ∈ hegselmannKrauseEquilibria r 2`. -/
theorem ae_exists_hegselmannKrauseCaratheodorySol_tendsto_equilibria_fin_two {r t₀ : ℝ}
    (hr : 0 < r) :
    ∀ᵐ x₀ ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → ℝ)),
      ∃ (x : ℝ → Fin 2 → ℝ) (x_star : Fin 2 → ℝ),
        x t₀ = x₀ ∧
          IsHegselmannKrauseCaratheodorySol r x t₀ ∧
          x_star ∈ hegselmannKrauseEquilibria r 2 ∧
          Filter.Tendsto x Filter.atTop (nhds x_star) := by
  filter_upwards [ae_exists_hegselmannKrauseCaratheodorySol_fin_two (t₀ := t₀) hr] with
    x₀ ⟨x, hx₀_eq, hx⟩
  rcases hx.exists_tendsto_equilibria with ⟨x_star, hx_star, hlim⟩
  exact ⟨x, x_star, hx₀_eq, hx, hx_star, hlim⟩

end PaperLib.Dynamics
