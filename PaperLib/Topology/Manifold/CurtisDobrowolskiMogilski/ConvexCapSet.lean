module

public import PaperLib.Topology.Manifold.CurtisDobrowolskiMogilski.CapSetUniqueness
public import PaperLib.Topology.Manifold.CurtisDobrowolskiMogilski.ConvexDiscreteCells
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Monoid

/-!
# Compact-Absorbing Property for Sigma-Compact Convex Subsets

This module proves that if $C$ is a $\sigma$-compact convex subset of a Fréchet space $E$
containing an infinite-dimensional compact convex core $K_0 \subseteq C$, and
$\phi : \overline{C} \simeq_t \ell_2$ is a homeomorphism onto `TopologicalSpace.ell2Space`, then
$\phi(C) \subseteq \ell_2$ is a compact-absorbing set
(`PaperLib.Topology.InfiniteDimensionalManifolds.IsCompactAbsorbingSet`).

## Main Result

- `isCompactAbsorbingSet_image_of_sigmaCompact_convex`: the image in $\ell_2$ of a
  $\sigma$-compact convex subset $C \subseteq E$ containing an infinite-dimensional compact convex
  subset $K_0 \subseteq C$ is compact-absorbing in $\ell_2$.

## References

- D. Curtis, T. Dobrowolski, and J. Mogilski, "Some applications of the topological
  characterizations of the sigma-compact spaces $\ell_2^f$ and $\Sigma$", *Transactions of the
  American Mathematical Society* **284** (1984), no. 2, 837–846, §2–§3.
  DOI: `10.1090/S0002-9947-1984-0743748-7`.
- C. Bessaga and A. Pełczyński, *Selected Topics in Infinite-Dimensional Topology*,
  Monografie Matematyczne **58**, PWN, Warsaw, 1975.
- K. Sakai, *Topology of Infinite-Dimensional Manifolds*, Springer Monographs in Mathematics,
  Springer, 2020. DOI: `10.1007/978-981-15-7575-4`.
-/

open BoundedContinuousFunction Filter Set Topology TopologicalSpace

universe u

public section

namespace PaperLib.Topology.InfiniteDimensionalManifolds

/-! ### 1. Compact Uniform Continuity and Seminorm Balls -/

private lemma exists_delta_of_isCompact_continuous {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {S : Set X} (hS : IsCompact S) {f : X → Y} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ z : X, dist x z < δ → dist (f x) (f z) < ε := by
  have hloc : ∀ x : S, ∃ r : ℝ, 0 < r ∧ ∀ z : X, dist x.1 z < 2 * r → dist (f x.1) (f z) < ε / 2 :=
    fun x ↦ by
      obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x.1))
        (ε / 2) (half_pos hε)
      refine ⟨δ / 2, half_pos hδ, fun z hz ↦ ?_⟩
      rw [dist_comm] at hz
      have h' := hmap (by linarith)
      rwa [dist_comm] at h'
  choose r hr_pos hr_map using hloc
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover (fun x : S ↦ Metric.ball x.1 (r x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  by_cases hs_empty : s.Nonempty
  · let δ : ℝ := s.inf' hs_empty r
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_empty).mpr fun x _ ↦ hr_pos x
    refine ⟨δ, hδ_pos, fun x hx z hxz ↦ ?_⟩
    obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hδ_le : δ ≤ r y := Finset.inf'_le r hys
    have hxy' : dist y.1 x < r y := by simpa [Metric.mem_ball, dist_comm] using hxy
    have hyz : dist y.1 z < 2 * r y :=
      lt_of_le_of_lt (dist_triangle y.1 x z) (by linarith)
    have h1 : dist (f y.1) (f x) < ε / 2 := hr_map y x (by linarith [hr_pos y])
    have h2 : dist (f y.1) (f z) < ε / 2 := hr_map y z hyz
    have htri := dist_triangle (f x) (f y.1) (f z)
    rw [dist_comm (f x) (f y.1)] at htri
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
    refine ⟨1, zero_lt_one, fun x hx _ _ ↦ ?_⟩
    have := hs hx
    simp [hs_empty] at this

private def semBall {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (m : ℕ) : Set E :=
  { v | ∀ k ≤ m, p k v < (1 / 2 : ℝ) ^ m }

private lemma zero_mem_semBall {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (m : ℕ) : (0 : E) ∈ semBall p m := fun k _ ↦ by
  rw [map_zero]; positivity

private lemma isOpen_semBall {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p) (m : ℕ) :
    IsOpen (semBall p m) := by
  have heq : semBall p m = ⋂ k ∈ Finset.range (m + 1), { v : E | p k v < (1 / 2 : ℝ) ^ m } := by
    ext v; simp [semBall]
  rw [heq]
  exact (Finset.finite_toSet _).isOpen_biInter fun k _ ↦
    isOpen_lt (hp.continuous_seminorm k) continuous_const

private lemma convex_semBall {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (m : ℕ) : Convex ℝ (semBall p m) := fun x hx y hy a b ha hb hab k hk ↦ by
  calc p k (a • x + b • y)
      ≤ p k (a • x) + p k (b • y) := map_add_le_add (p k) _ _
    _ = a * p k x + b * p k y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * (1 / 2 : ℝ) ^ m + b * (1 / 2 : ℝ) ^ m := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy k hk
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · have ha1 : a = 1 := by linarith
            subst ha1; simpa using hx k hk
          · exact add_lt_add (mul_lt_mul_of_pos_left (hx k hk) ha')
              (mul_lt_mul_of_pos_left (hy k hk) hb')
    _ = (1 / 2 : ℝ) ^ m := by rw [← add_mul, hab, one_mul]

private lemma neg_mem_semBall {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (m : ℕ) {v : E} (hv : v ∈ semBall p m) : -v ∈ semBall p m :=
  fun k hk ↦ by rw [map_neg_eq_map]; exact hv k hk

private lemma semBall_antitone {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : semBall p m₂ ⊆ semBall p m₁ :=
  fun v hv k hk ↦ lt_of_lt_of_le (hv k (hk.trans hm))
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)

private lemma frechetDist_lt_of_mem_semBall {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (m : ℕ) {v : E} (hv : v ∈ semBall p m) :
    frechetDist p 0 v < 3 * (1 / 2 : ℝ) ^ m := by
  have htail := frechetDist_le_range_add_tail p 0 v (m + 1)
  have hsum : ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k * min 1 (p k (0 - v)) <
      2 * (1 / 2 : ℝ) ^ m := by
    have hlt : ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k * min 1 (p k (0 - v)) <
        ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ m := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpk : min 1 (p k (0 - v)) < (1 / 2 : ℝ) ^ m := by
        rw [zero_sub, map_neg_eq_map]
        exact (min_le_right _ _).trans_lt (hv k hkm)
      exact mul_lt_mul_of_pos_left hpk (by positivity)
    have hle : ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ m ≤
        2 * (1 / 2 : ℝ) ^ m := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((summable_geometric_two.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq
          tsum_geometric_two) (by positivity)
    exact lt_of_lt_of_le hlt hle
  have hpow : 2 * (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by rw [pow_succ]; ring
  linarith

private lemma add_mem_semBall_of_mem_succ {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (m : ℕ) {u v : E}
    (hu : u ∈ semBall p (m + 1)) (hv : v ∈ semBall p (m + 1)) : u + v ∈ semBall p m :=
  fun k hk ↦ by
    have h1 := hu k (hk.trans (Nat.le_succ m))
    have h2 := hv k (hk.trans (Nat.le_succ m))
    have hpow : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
      rw [pow_succ]; ring
    exact lt_of_le_of_lt (map_add_le_add (p k) u v) (by linarith)

/-! ### 2. Step 1: Pushing $K \setminus B$ Off $B$ in $\ell_2$ -/

private lemma exists_push_off_closed {K B : Set ell2Space}
    (hK : IsCompact K) (hB_cl : IsClosed B) (hBK : B ⊆ K) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ q : ↥K → ell2Space,
      Continuous q ∧ (∀ x : ↥K, x.1 ∈ B → q x = x.1) ∧
      (∀ x : ↥K, x.1 ∉ B → q x ∉ B) ∧ (∀ x : ↥K, dist (q x) x.1 < ε₁) := by
  by_cases hB_ne : B.Nonempty
  · obtain ⟨N, Φ, _, hΦs_uc, _, hΦ_zero⟩ :=
      exists_uniformHomeomorph_into_fst_of_isCompact hK zero_lt_one
    obtain ⟨σ, hσ_pos, hσ⟩ := Metric.uniformContinuous_iff.mp hΦs_uc ε₁ hε₁
    let s : ↥K → ℝ := fun x ↦ min (σ / 2) (Metric.infDist x.1 B)
    have hs_cont : Continuous s :=
      continuous_const.min ((Metric.continuous_infDist_pt B).comp continuous_subtype_val)
    have hs_nonneg : ∀ x : ↥K, 0 ≤ s x := fun x ↦
      le_min (by positivity) Metric.infDist_nonneg
    have hs_lt : ∀ x : ↥K, s x < σ := fun x ↦
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hσ_pos)
    have hs_zero_of_mem : ∀ x : ↥K, x.1 ∈ B → s x = 0 := fun x hx ↦ by
      have h0 : Metric.infDist x.1 B = 0 := Metric.infDist_zero_of_mem hx
      simp [s, h0, (half_pos hσ_pos).le]
    have hs_pos_of_notMem : ∀ x : ↥K, x.1 ∉ B → 0 < s x := fun x hx ↦
      lt_min (half_pos hσ_pos) ((hB_cl.notMem_iff_infDist_pos hB_ne).mp hx)
    let eN : ell2Space := lp.single 2 (N + 1) (1 : ℝ)
    have heN_norm : ‖eN‖ = 1 := by simp [eN, lp.norm_single]
    have heN_coord : eN (N + 1) = 1 := by simp [eN, lp.single_apply]
    let q : ↥K → ell2Space := fun x ↦ Φ.symm (Φ x.1 + s x • eN)
    have hq_cont : Continuous q :=
      Φ.symm.continuous.comp
        ((Φ.continuous.comp continuous_subtype_val).add (hs_cont.smul continuous_const))
    refine ⟨q, hq_cont, fun x hx ↦ ?_, fun x hx hqB ↦ ?_, fun x ↦ ?_⟩
    · simp [q, hs_zero_of_mem x hx]
    · have h0_b : Φ (q x) (N + 1) = 0 := by
        have h := hΦ_zero (q x) (hBK hqB) 0
        simpa using h
      have h0_x : Φ x.1 (N + 1) = 0 := by
        have h := hΦ_zero x.1 x.2 0
        simpa using h
      have hval : Φ (q x) (N + 1) = s x := by
        dsimp only [q]
        rw [Φ.apply_symm_apply, lp.coeFn_add, lp.coeFn_smul]
        simp [h0_x, heN_coord]
      linarith [hs_pos_of_notMem x hx]
    · have hdist_in : dist (Φ x.1 + s x • eN) (Φ x.1) < σ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hs_nonneg x),
          heN_norm, mul_one]
        exact hs_lt x
      have := hσ hdist_in
      simpa [q] using this
  · rw [Set.not_nonempty_iff_eq_empty] at hB_ne
    refine ⟨Subtype.val, continuous_subtype_val, fun _ hx ↦ by simp [hB_ne] at hx,
      fun _ _ h ↦ by simp [hB_ne] at h, fun x ↦ by simpa using hε₁⟩

/-! ### 3. Step 2: Locally Finite Convex Approximation Off $B$ -/

private lemma exists_locallyFinite_convex_approx {E : Type u} [AddCommGroup E] [Module ℝ E]
    [tE : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T0Space E]
    {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p)
    {C : Set E} (hC_conv : Convex ℝ C)
    {K B : Set ell2Space} (hK : IsCompact K) (hB_cl : IsClosed B)
    {f₁ : ↥K → E} (hf₁_cont : Continuous f₁) (hf₁_cl : ∀ x, f₁ x ∈ closure C)
    (hf₁_B : ∀ x : ↥K, x.1 ∈ B → f₁ x ∈ C)
    (hf₁_off : ∀ x : ↥K, x.1 ∉ B → f₁ x ∉ f₁ '' { y : ↥K | y.1 ∈ B })
    {δ : ℝ} (hδ : 0 < δ) :
    let _ : MetricSpace E := frechetMetricSpace hp
    ∃ g : ↥K → E,
      Continuous g ∧ (∀ x, g x ∈ C) ∧
      (∀ x : ↥K, x.1 ∈ B → g x = f₁ x) ∧
      (∀ x : ↥K, x.1 ∉ B → g x ∉ f₁ '' { y : ↥K | y.1 ∈ B }) ∧
      (∀ x : ↥K, dist (g x) (f₁ x) < δ / 4) ∧
      ∀ M : Set ↥K, IsCompact M → (∀ x ∈ M, x.1 ∉ B) →
        ∃ F : Set E, F.Finite ∧ F ⊆ C ∧ g '' M ⊆ affineSpan ℝ F := by
  classical
  let _ : MetricSpace E := frechetMetricSpace hp
  have _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let U₀ : Set ↥K := { x : ↥K | x.1 ∉ B }
  have hU₀_open : IsOpen U₀ := hB_cl.isOpen_compl.preimage continuous_subtype_val
  let Btilde : Set E := f₁ '' { y : ↥K | y.1 ∈ B }
  have hBtilde_comp : IsCompact Btilde :=
    (hB_cl.preimage continuous_subtype_val).isCompact.image hf₁_cont
  have hBtilde_cl : IsClosed Btilde := hBtilde_comp.isClosed
  let η : ↥U₀ → ℝ := fun x ↦
    if Btilde.Nonempty then min (δ / 4) (Metric.infDist (f₁ x.1) Btilde / 3) else δ / 4
  have hη_pos : ∀ x : ↥U₀, 0 < η x := fun x ↦ by
    dsimp only [η]
    split_ifs with hne
    · refine lt_min (by positivity) ?_
      have hpos := (hBtilde_cl.notMem_iff_infDist_pos hne).mp (hf₁_off x.1 x.2)
      linarith
    · positivity
  have hm_ex : ∀ x : ↥U₀, ∃ m : ℕ, 3 * (1 / 2 : ℝ) ^ m < η x / 2 := fun x ↦ by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < η x / 6 by linarith [hη_pos x])
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, by linarith⟩
  choose m hm_lt using hm_ex
  have hc_ex : ∀ x : ↥U₀, ∃ c ∈ C, c - f₁ x.1 ∈ semBall p (m x + 1) := fun x ↦ by
    let O : Set E := (fun z ↦ z - f₁ x.1) ⁻¹' semBall p (m x + 1)
    have hO_open : IsOpen O :=
      (isOpen_semBall hp (m x + 1)).preimage (continuous_id.sub continuous_const)
    have hO_mem : f₁ x.1 ∈ O := by simpa [O] using zero_mem_semBall p (m x + 1)
    obtain ⟨c, hcO, hcC⟩ := mem_closure_iff.mp (hf₁_cl x.1) O hO_open hO_mem
    exact ⟨c, hcC, hcO⟩
  choose c hc_mem hc_close using hc_ex
  let V : ↥U₀ → Set ↥U₀ := fun i ↦
    { y : ↥U₀ | f₁ y.1 - f₁ i.1 ∈ semBall p (m i + 1) }
  have hV_open : ∀ i : ↥U₀, IsOpen (V i) := fun i ↦
    (isOpen_semBall hp (m i + 1)).preimage
      ((hf₁_cont.comp continuous_subtype_val).sub continuous_const)
  have hV_cov : (Set.univ : Set ↥U₀) ⊆ ⋃ i : ↥U₀, V i := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, by simpa [V] using zero_mem_semBall p (m y + 1)⟩
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate (s := Set.univ) isClosed_univ V
    hV_open hV_cov
  let gU : ↥U₀ → E := fun y ↦ ∑ᶠ i : ↥U₀, ρ i y • c i
  have hgU_local : ∀ y : ↥U₀, ∃ t : Finset ↥U₀, ∃ s ∈ 𝓝 y,
      ∀ z ∈ s, gU z = ∑ i ∈ t, ρ i z • c i ∧ (∑ i ∈ t, ρ i z = 1) ∧
        (Function.support fun i ↦ ρ i z) ⊆ (t : Set ↥U₀) := fun y ↦ by
    obtain ⟨t, ht⟩ := ρ.exists_finset_nhds y
    refine ⟨t, { z | ∑ i ∈ t, ρ i z = 1 ∧ (Function.support fun i ↦ ρ i z) ⊆ (t : Set ↥U₀) },
      ht, fun z hz ↦ ?_⟩
    have hsupp_smul : (Function.support fun i ↦ ρ i z • c i) ⊆ (t : Set ↥U₀) := fun i hi ↦
      hz.2 (fun h0 ↦ hi (by simp [h0]))
    exact ⟨finsum_eq_sum_of_support_subset _ hsupp_smul, hz.1, hz.2⟩
  have hgU_cont : Continuous gU := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨t, s, hs, hts⟩ := hgU_local y
    have hfin : Continuous (fun z : ↥U₀ ↦ ∑ i ∈ t, ρ i z • c i) :=
      continuous_finsetSum t fun i _ ↦ (ρ i).continuous.smul continuous_const
    exact hfin.continuousAt.congr (Filter.mem_of_superset hs fun z hz ↦ (hts z hz).1.symm)
  have hgU_props : ∀ y : ↥U₀, gU y ∈ C ∧
      ∃ i₀ : ↥U₀, y ∈ V i₀ ∧ gU y - f₁ y.1 ∈ semBall p (m i₀) := fun y ↦ by
    obtain ⟨t, s, hs, hts⟩ := hgU_local y
    obtain ⟨hsum_eq, hsum1, hsupp⟩ := hts y (mem_of_mem_nhds hs)
    let tpos : Finset ↥U₀ := t.filter fun i ↦ ρ i y ≠ 0
    have hsum1_pos : ∑ i ∈ tpos, ρ i y = 1 := by
      rw [← hsum1]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        simp only [tpos, Finset.mem_filter, not_and, not_not] at hi
        exact hi ‹_›
    have htpos_ne : tpos.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hsum1_pos
    have hgU_eq_pos : gU y = ∑ i ∈ tpos, ρ i y • c i := by
      rw [hsum_eq]
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ by
        simp only [tpos, Finset.mem_filter, not_and, not_not] at hni
        simp [hni hi]
    have hgU_C : gU y ∈ C := by
      rw [hgU_eq_pos]
      exact hC_conv.sum_mem (fun i _ ↦ ρ.nonneg i y) hsum1_pos fun i _ ↦ hc_mem i
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image tpos m htpos_ne
    have hy_mem : ∀ i ∈ tpos, y ∈ V i := fun i hi ↦ by
      have hne : ρ i y ≠ 0 := (Finset.mem_filter.mp hi).2
      exact hρ_sub i (subset_tsupport (ρ i) hne)
    have hdiff_eq : gU y - f₁ y.1 = ∑ i ∈ tpos, ρ i y • (c i - f₁ y.1) := by
      rw [hgU_eq_pos]
      calc (∑ i ∈ tpos, ρ i y • c i) - f₁ y.1
          = (∑ i ∈ tpos, ρ i y • c i) - (∑ i ∈ tpos, ρ i y) • f₁ y.1 := by rw [hsum1_pos, one_smul]
        _ = ∑ i ∈ tpos, ρ i y • (c i - f₁ y.1) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    have hdiff_mem : gU y - f₁ y.1 ∈ semBall p (m i₀) := by
      rw [hdiff_eq]
      refine (convex_semBall p (m i₀)).sum_mem (fun i _ ↦ ρ.nonneg i y) hsum1_pos fun i hi ↦ ?_
      have h1 : c i - f₁ i.1 ∈ semBall p (m i + 1) := hc_close i
      have h2 : f₁ i.1 - f₁ y.1 ∈ semBall p (m i + 1) := by
        simpa [neg_sub] using neg_mem_semBall p (m i + 1) (hy_mem i hi)
      have hadd : c i - f₁ y.1 ∈ semBall p (m i) := by
        have heq : c i - f₁ y.1 = (c i - f₁ i.1) + (f₁ i.1 - f₁ y.1) := by abel
        rw [heq]
        exact add_mem_semBall_of_mem_succ p (m i) h1 h2
      exact semBall_antitone p (hi₀_min i hi) hadd
    exact ⟨hgU_C, i₀, hy_mem i₀ hi₀_mem, hdiff_mem⟩
  have hgU_dist_delta : ∀ y : ↥U₀, dist (gU y) (f₁ y.1) < δ / 4 := fun y ↦ by
    obtain ⟨_, i₀, _, hdiff⟩ := hgU_props y
    have hdist : dist (gU y) (f₁ y.1) < 3 * (1 / 2 : ℝ) ^ (m i₀) := by
      rw [frechetMetricSpace_dist, frechetDist_sub_eq]
      exact frechetDist_lt_of_mem_semBall p (m i₀) hdiff
    have hη_le : η i₀ ≤ δ / 4 := by
      dsimp only [η]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    linarith [hm_lt i₀]
  have hgU_dist_B : ∀ y : ↥U₀, Btilde.Nonempty →
      dist (gU y) (f₁ y.1) < Metric.infDist (f₁ y.1) Btilde / 3 := fun y hne ↦ by
    obtain ⟨_, i₀, hyVi₀, hdiff⟩ := hgU_props y
    have hdist : dist (gU y) (f₁ y.1) < 3 * (1 / 2 : ℝ) ^ (m i₀) := by
      rw [frechetMetricSpace_dist, frechetDist_sub_eq]
      exact frechetDist_lt_of_mem_semBall p (m i₀) hdiff
    have hdist_f : dist (f₁ y.1) (f₁ i₀.1) < 3 * (1 / 2 : ℝ) ^ (m i₀ + 1) := by
      rw [frechetMetricSpace_dist, frechetDist_sub_eq]
      exact frechetDist_lt_of_mem_semBall p (m i₀ + 1) hyVi₀
    have hpow : 3 * (1 / 2 : ℝ) ^ (m i₀ + 1) = (3 * (1 / 2 : ℝ) ^ (m i₀)) / 2 := by
      rw [pow_succ]; ring
    have hη_le : η i₀ ≤ Metric.infDist (f₁ i₀.1) Btilde / 3 := by
      simp only [η, hne, ↓reduceIte]; exact min_le_right _ _
    have htri := Metric.infDist_le_infDist_add_dist (x := f₁ i₀.1) (y := f₁ y.1) (s := Btilde)
    rw [dist_comm (f₁ i₀.1) (f₁ y.1)] at htri
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m i₀) := by positivity
    linarith [hm_lt i₀]
  let g : ↥K → E := fun x ↦ if hx : x.1 ∈ B then f₁ x else gU ⟨x, hx⟩
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀.1 ∈ B
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hf₁_cont.continuousAt (x := x₀))
        (ε / 2) (half_pos hε)
      refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
      have hf_close : dist (f₁ x) (f₁ x₀) < ε / 2 := hr hx
      have hgx₀ : g x₀ = f₁ x₀ := by simp only [g, hx₀, ↓reduceDIte]
      rw [hgx₀]
      by_cases hxB : x.1 ∈ B
      · simp only [g, hxB, ↓reduceDIte]; linarith
      · simp only [g, hxB, ↓reduceDIte]
        have hne : Btilde.Nonempty := ⟨f₁ x₀, ⟨x₀, hx₀, rfl⟩⟩
        have hinf : Metric.infDist (f₁ x) Btilde ≤ dist (f₁ x) (f₁ x₀) :=
          Metric.infDist_le_dist_of_mem ⟨x₀, hx₀, rfl⟩
        have h1 := hgU_dist_B ⟨x, hxB⟩ hne
        have htri := dist_triangle (gU ⟨x, hxB⟩) (f₁ x) (f₁ x₀)
        linarith
    · have hU₀_nhds : U₀ ∈ 𝓝 x₀ := hU₀_open.mem_nhds hx₀
      have hcont_at : ContinuousAt (fun x : ↥K ↦ g x) x₀ := by
        have hcomp : ContinuousAt (fun y : ↥U₀ ↦ gU y) ⟨x₀, hx₀⟩ := hgU_cont.continuousAt
        rw [Metric.continuousAt_iff] at hcomp ⊢
        intro ε hε
        obtain ⟨r, hr_pos, hr⟩ := hcomp ε hε
        obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp hU₀_nhds
        refine ⟨min r r₂, lt_min hr_pos hr₂_pos, fun x hx ↦ ?_⟩
        have hxU : x.1 ∉ B := hr₂ (lt_of_lt_of_le hx (min_le_right _ _))
        have hgx : g x = gU ⟨x, hxU⟩ := by simp only [g, hxU, ↓reduceDIte]
        have hgx₀ : g x₀ = gU ⟨x₀, hx₀⟩ := by simp only [g, hx₀, ↓reduceDIte]
        rw [hgx, hgx₀]
        exact hr (lt_of_lt_of_le hx (min_le_left _ _))
      exact hcont_at
  refine ⟨g, hg_cont, fun x ↦ ?_, fun x hx ↦ by simp only [g, hx, ↓reduceDIte],
    fun x hx ↦ ?_, fun x ↦ ?_, fun M hM hMU ↦ ?_⟩
  · by_cases hx : x.1 ∈ B
    · simp only [g, hx, ↓reduceDIte]; exact hf₁_B x hx
    · simp only [g, hx, ↓reduceDIte]; exact (hgU_props ⟨x, hx⟩).1
  · simp only [g, hx, ↓reduceDIte]
    intro hmem
    have hne : Btilde.Nonempty := ⟨gU ⟨x, hx⟩, hmem⟩
    have hinf_le : Metric.infDist (f₁ x) Btilde ≤ dist (f₁ x) (gU ⟨x, hx⟩) :=
      Metric.infDist_le_dist_of_mem hmem
    have hpos : 0 < Metric.infDist (f₁ x) Btilde :=
      (hBtilde_cl.notMem_iff_infDist_pos hne).mp (hf₁_off x hx)
    have hlt := hgU_dist_B ⟨x, hx⟩ hne
    rw [dist_comm] at hinf_le
    linarith
  · by_cases hx : x.1 ∈ B
    · simp only [g, hx, ↓reduceDIte, dist_self]; positivity
    · simp only [g, hx, ↓reduceDIte]; exact hgU_dist_delta ⟨x, hx⟩
  · let M' : Set ↥U₀ := Subtype.val ⁻¹' M
    have hM'_comp : IsCompact M' := by
      rw [Topology.IsInducing.isCompact_iff Topology.IsInducing.subtypeVal]
      have himg : Subtype.val '' M' = M :=
        Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe_subtype]; exact hMU)
      rwa [himg]
    have hloc : ∀ y : ↥U₀, ∃ (t : Finset ↥U₀) (O : Set ↥U₀), IsOpen O ∧ y ∈ O ∧
        ∀ z ∈ O, gU z = ∑ i ∈ t, ρ i z • c i ∧ ∑ i ∈ t, ρ i z = 1 := fun y ↦ by
      obtain ⟨t, s, hs, hts⟩ := hgU_local y
      obtain ⟨O, hOs, hO_open, hyO⟩ := mem_nhds_iff.mp hs
      exact ⟨t, O, hO_open, hyO, fun z hz ↦ ⟨(hts z (hOs hz)).1, (hts z (hOs hz)).2.1⟩⟩
    choose t O hO_open hyO hO_eq using hloc
    obtain ⟨fin, hfin⟩ := hM'_comp.elim_finite_subcover O hO_open fun y _ ↦
      Set.mem_iUnion.mpr ⟨y, hyO y⟩
    let T : Finset ↥U₀ := fin.biUnion t
    refine ⟨c '' (T : Set ↥U₀), (T.finite_toSet).image c, ?_, ?_⟩
    · rintro _ ⟨i, -, rfl⟩; exact hc_mem i
    · rintro _ ⟨x, hxM, rfl⟩
      have hxU : x.1 ∉ B := hMU x hxM
      have hgx : g x = gU ⟨x, hxU⟩ := by simp only [g, hxU, ↓reduceDIte]
      rw [hgx]
      obtain ⟨a, ha_fin, hxOa⟩ := Set.mem_iUnion₂.mp (hfin (show (⟨x, hxU⟩ : ↥U₀) ∈ M' from hxM))
      obtain ⟨hsum_eq, hsum1⟩ := hO_eq a ⟨x, hxU⟩ hxOa
      rw [hsum_eq]
      exact (AffineSubspace.convex (affineSpan ℝ (c '' (T : Set ↥U₀)))).sum_mem
        (fun i _ ↦ ρ.nonneg i _) hsum1 fun i hi ↦
          subset_affineSpan ℝ _
            ⟨i, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, ha_fin, hi⟩), rfl⟩

/-! ### 4. Step 3: Continuous Convex Mixing Weight Vanishing Precisely on $B$ -/

private lemma exists_continuous_weight {E : Type u} [AddCommGroup E] [Module ℝ E]
    [tE : TopologicalSpace E] [IsTopologicalAddGroup E] [T0Space E]
    {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p)
    {K B : Set ell2Space} (hK : IsCompact K)
    {K₀ : Set E} (hK₀_comp : IsCompact K₀)
    {g : ↥K → E} (hg_cont : Continuous g)
    {Btilde : Set E} (hBtilde_cl : IsClosed Btilde)
    (hg_B : ∀ x : ↥K, x.1 ∈ B → g x ∈ Btilde)
    (hg_off : ∀ x : ↥K, x.1 ∉ B → g x ∉ Btilde)
    {δ : ℝ} (hδ : 0 < δ) :
    let _ : MetricSpace E := frechetMetricSpace hp
    ∃ t : ↥K → ℝ,
      Continuous t ∧ (∀ x, 0 ≤ t x ∧ t x ≤ 1 / 2) ∧
      (∀ x : ↥K, t x = 0 ↔ x.1 ∈ B) ∧
      (∀ (x : ↥K) (w : E), w ∈ K₀ → dist ((1 - t x) • g x + t x • w) (g x) < δ / 4) ∧
      (∀ (x : ↥K) (w : E), w ∈ K₀ → x.1 ∉ B → (1 - t x) • g x + t x • w ∉ Btilde) := by
  classical
  let _ : MetricSpace E := frechetMetricSpace hp
  have _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let diffSet : Set E := (fun q : E × ↥K ↦ q.1 - g q.2) '' (K₀ ×ˢ Set.univ)
  have hdiff_comp : IsCompact diffSet :=
    (hK₀_comp.prod isCompact_univ).image (continuous_fst.sub (hg_cont.comp continuous_snd))
  have hCk_ex : ∀ k : ℕ, ∃ Ck : ℝ, 1 ≤ Ck ∧ ∀ (x : ↥K) (w : E), w ∈ K₀ → p k (w - g x) ≤ Ck :=
    fun k ↦ by
      obtain ⟨M, hM⟩ := (hdiff_comp.image (hp.continuous_seminorm k)).isBounded.subset_closedBall 0
      refine ⟨max 1 (|M| + 1), le_max_left _ _, fun x w hw ↦ ?_⟩
      have hmem : p k (w - g x) ∈ Metric.closedBall (0 : ℝ) M :=
        hM ⟨w - g x, ⟨(w, x), ⟨hw, Set.mem_univ x⟩, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at hmem
      exact le_trans hmem (le_trans (by linarith [le_abs_self M]) (le_max_right _ _))
  choose Ck hCk_ge hCk_bound using hCk_ex
  let R : ↥K → ℝ := fun x ↦
    if Btilde.Nonempty then min (δ / 4) (Metric.infDist (g x) Btilde / 2) else δ / 4
  have hR_cont : Continuous R := by
    by_cases hne : Btilde.Nonempty
    · have hR_eq : R = fun x ↦ min (δ / 4) (Metric.infDist (g x) Btilde / 2) :=
        funext fun x ↦ by simp only [R, hne, ↓reduceIte]
      rw [hR_eq]
      exact continuous_const.min (((Metric.continuous_infDist_pt Btilde).comp hg_cont).div_const 2)
    · have hR_eq : R = fun _ ↦ δ / 4 := funext fun x ↦ by simp only [R, hne, ↓reduceIte]
      rw [hR_eq]; exact continuous_const
  have hR_nonneg : ∀ x, 0 ≤ R x := fun x ↦ by
    dsimp only [R]; split_ifs
    · exact le_min (by positivity) (by linarith [Metric.infDist_nonneg (x := g x) (s := Btilde)])
    · positivity
  have hR_le_delta : ∀ x, R x ≤ δ / 4 := fun x ↦ by
    dsimp only [R]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hR_zero_iff : ∀ x : ↥K, R x = 0 ↔ x.1 ∈ B := fun x ↦ by
    dsimp only [R]
    split_ifs with hne
    · constructor
      · intro h0
        by_contra hxB
        have hpos : 0 < Metric.infDist (g x) Btilde :=
          (hBtilde_cl.notMem_iff_infDist_pos hne).mp (hg_off x hxB)
        have hmin : 0 < min (δ / 4) (Metric.infDist (g x) Btilde / 2) :=
          lt_min (by positivity) (by linarith)
        linarith
      · intro hxB
        have h0 : Metric.infDist (g x) Btilde = 0 := Metric.infDist_zero_of_mem (hg_B x hxB)
        rw [h0, zero_div, min_eq_right (by positivity)]
    · constructor
      · intro h0; linarith
      · intro hxB; exact absurd ⟨g x, hg_B x hxB⟩ hne
  let term : ℕ → ↥K → ℝ := fun k x ↦ max 0 ((1 / 2 : ℝ) ^ k - R x / 16) * Ck k
  have hterm_zero : ∀ (x : ↥K) (N : ℕ), (1 / 2 : ℝ) ^ N ≤ R x / 16 →
      ∀ k ≥ N, term k x = 0 := fun x N hN k hk ↦ by
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hle : (1 / 2 : ℝ) ^ k - R x / 16 ≤ 0 := by linarith
    simp only [term, max_eq_left hle, zero_mul]
  let M : ↥K → ℝ := fun x ↦ 1 + ∑' k : ℕ, term k x
  have hM_ge_one : ∀ x, 1 ≤ M x := fun x ↦ by
    have hnn : 0 ≤ ∑' k : ℕ, term k x :=
      tsum_nonneg fun k ↦ mul_nonneg (le_max_left _ _) (by linarith [hCk_ge k])
    linarith
  let t : ↥K → ℝ := fun x ↦ if R x = 0 then 0 else min (1 / 2) (R x / (16 * M x))
  have ht_nonneg : ∀ x, 0 ≤ t x := fun x ↦ by
    dsimp only [t]; split_ifs
    · exact le_rfl
    · exact le_min (by norm_num) (div_nonneg (hR_nonneg x) (by linarith [hM_ge_one x]))
  have ht_le_half : ∀ x, t x ≤ 1 / 2 := fun x ↦ by
    dsimp only [t]; split_ifs
    · norm_num
    · exact min_le_left _ _
  have ht_le_R : ∀ x, t x ≤ R x / 16 := fun x ↦ by
    dsimp only [t]; split_ifs with h0
    · rw [h0]; norm_num
    · refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by linarith [hM_ge_one x]) (by norm_num)]
      nlinarith [hR_nonneg x, hM_ge_one x]
  have ht_zero_iff : ∀ x : ↥K, t x = 0 ↔ x.1 ∈ B := fun x ↦ by
    rw [← hR_zero_iff x]
    dsimp only [t]
    split_ifs with h0
    · exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
    · constructor
      · intro ht0
        have hRpos : 0 < R x := lt_of_le_of_ne (hR_nonneg x) (Ne.symm h0)
        have hpos : 0 < min (1 / 2 : ℝ) (R x / (16 * M x)) :=
          lt_min (by norm_num) (div_pos hRpos (by linarith [hM_ge_one x]))
        linarith
      · intro h; exact absurd h h0
  have ht_cont : Continuous t := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases h0 : R x₀ = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hR_cont.continuousAt (x := x₀))
        (16 * ε) (by positivity)
      refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
      have hRx : R x < 16 * ε := by
        have := hr hx
        rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (hR_nonneg x)] at this
        exact this
      have ht0 : t x₀ = 0 := by simp only [t, h0, ↓reduceIte]
      rw [ht0, Real.dist_eq, sub_zero, abs_of_nonneg (ht_nonneg x)]
      linarith [ht_le_R x]
    · have hR₀_pos : 0 < R x₀ := lt_of_le_of_ne (hR_nonneg x₀) (Ne.symm h0)
      let U : Set ↥K := { x | R x₀ / 2 < R x }
      have hU_open : IsOpen U := isOpen_lt continuous_const hR_cont
      have hx₀_U : x₀ ∈ U := half_lt_self hR₀_pos
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < R x₀ / 32 by linarith)
        (by norm_num : (1 / 2 : ℝ) < 1)
      let Mfin : ↥K → ℝ := fun x ↦ 1 + ∑ k ∈ Finset.range N, term k x
      have hMfin_cont : Continuous Mfin :=
        continuous_const.add (continuous_finsetSum _ fun k _ ↦
          (continuous_const.max (continuous_const.sub (hR_cont.div_const 16))).mul continuous_const)
      have hMeq : Set.EqOn M Mfin U := fun x hx ↦ by
        dsimp only [M, Mfin]; congr 1
        refine tsum_eq_sum fun k hk ↦ hterm_zero x N ?_ k (not_lt.mp (by simpa using hk))
        have : R x₀ / 2 < R x := hx
        linarith
      have hM_at : ContinuousAt M x₀ :=
        (hMfin_cont.continuousOn.congr (fun x hx ↦ hMeq hx)).continuousAt (hU_open.mem_nhds hx₀_U)
      have hgt : ContinuousAt (fun x ↦ min (1 / 2 : ℝ) (R x / (16 * M x))) x₀ :=
        continuousAt_const.min
          (hR_cont.continuousAt.div (continuousAt_const.mul hM_at) (by linarith [hM_ge_one x₀]))
      refine hgt.congr (Filter.mem_of_superset (hU_open.mem_nhds hx₀_U) fun x hx ↦ ?_)
      have hRx_ne : R x ≠ 0 := by have : R x₀ / 2 < R x := hx; linarith
      change min (1 / 2) (R x / (16 * M x)) = t x
      simp only [t, hRx_ne, ↓reduceIte]
  have hdisp : ∀ (x : ↥K) (w : E), w ∈ K₀ → 0 < R x →
      dist ((1 - t x) • g x + t x • w) (g x) < R x := fun x w hw hRpos ↦ by
    have hdiff : (1 - t x) • g x + t x • w - g x = t x • (w - g x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [frechetMetricSpace_dist, frechetDist_sub_eq, hdiff]
    have hex : ∃ N : ℕ, (1 / 2 : ℝ) ^ N ≤ R x / 8 := by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < R x / 8 by linarith)
        (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨N, hN.le⟩
    let N : ℕ := Nat.find hex
    have hN_le : (1 / 2 : ℝ) ^ N ≤ R x / 8 := Nat.find_spec hex
    have hN_min : ∀ k < N, R x / 8 < (1 / 2 : ℝ) ^ k := fun k hk ↦ not_le.mp (Nat.find_min hex hk)
    have htail := frechetDist_le_range_add_tail p 0 (t x • (w - g x)) N
    have hterm_summ : Summable fun k : ℕ ↦ term k x := by
      obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show 0 < R x / 16 by linarith)
        (by norm_num : (1 / 2 : ℝ) < 1)
      exact summable_of_ne_finset_zero (s := Finset.range N₀) fun k hk ↦
        hterm_zero x N₀ hN₀.le k (not_lt.mp (by simpa using hk))
    have hsum_le : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * min 1 (p k (0 - t x • (w - g x))) ≤
        2 * t x * (∑ k ∈ Finset.range N, term k x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_gt : R x / 8 < (1 / 2 : ℝ) ^ k := hN_min k (Finset.mem_range.mp hk)
      have hcoeff : (1 / 2 : ℝ) ^ k ≤ 2 * max 0 ((1 / 2 : ℝ) ^ k - R x / 16) := by
        have hpos : (1 / 2 : ℝ) ^ k / 2 ≤ (1 / 2 : ℝ) ^ k - R x / 16 := by linarith
        have hmax : (1 / 2 : ℝ) ^ k - R x / 16 ≤ max 0 ((1 / 2 : ℝ) ^ k - R x / 16) :=
          le_max_right _ _
        linarith
      have hpk : min 1 (p k (0 - t x • (w - g x))) ≤ t x * Ck k := by
        rw [zero_sub, map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg (ht_nonneg x)]
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (hCk_bound k x w hw)
          (ht_nonneg x))
      calc (1 / 2 : ℝ) ^ k * min 1 (p k (0 - t x • (w - g x)))
          ≤ (1 / 2 : ℝ) ^ k * (t x * Ck k) := mul_le_mul_of_nonneg_left hpk (by positivity)
        _ ≤ (2 * max 0 ((1 / 2 : ℝ) ^ k - R x / 16)) * (t x * Ck k) :=
            mul_le_mul_of_nonneg_right hcoeff
              (mul_nonneg (ht_nonneg x) (by linarith [hCk_ge k]))
        _ = 2 * t x * term k x := by dsimp [term]; ring
    have hpart_le : ∑ k ∈ Finset.range N, term k x ≤ M x := by
      have h1 := hterm_summ.sum_le_tsum (Finset.range N) fun k _ ↦
        mul_nonneg (le_max_left _ _) (by linarith [hCk_ge k])
      dsimp only [M]; linarith
    have htM_le : t x * M x ≤ R x / 16 := by
      have hle : t x ≤ R x / (16 * M x) := by
        simp only [t, hRpos.ne', ↓reduceIte]; exact min_le_right _ _
      have hMpos : 0 < M x := by linarith [hM_ge_one x]
      have := mul_le_mul_of_nonneg_right hle hMpos.le
      have heq : R x / (16 * M x) * M x = R x / 16 := by field_simp
      linarith
    have hmain : 2 * t x * (∑ k ∈ Finset.range N, term k x) ≤ R x / 8 := by
      calc 2 * t x * (∑ k ∈ Finset.range N, term k x)
          ≤ 2 * t x * M x := mul_le_mul_of_nonneg_left hpart_le (by linarith [ht_nonneg x])
        _ = 2 * (t x * M x) := by ring
        _ ≤ R x / 8 := by linarith
    linarith
  refine ⟨t, ht_cont, fun x ↦ ⟨ht_nonneg x, ht_le_half x⟩, ht_zero_iff, fun x w hw ↦ ?_,
    fun x w hw hxB hmem ↦ ?_⟩
  · by_cases h0 : R x = 0
    · have ht0 : t x = 0 := by simp only [t, h0, ↓reduceIte]
      rw [ht0]; simp only [sub_zero, one_smul, zero_smul, add_zero, dist_self]; positivity
    · have hRpos : 0 < R x := lt_of_le_of_ne (hR_nonneg x) (Ne.symm h0)
      exact lt_of_lt_of_le (hdisp x w hw hRpos) (hR_le_delta x)
  · have hne : Btilde.Nonempty := ⟨_, hmem⟩
    have hRpos : 0 < R x := lt_of_le_of_ne (hR_nonneg x) (Ne.symm ((hR_zero_iff x).not.mpr hxB))
    have hlt := hdisp x w hw hRpos
    have hR_le : R x ≤ Metric.infDist (g x) Btilde / 2 := by
      simp only [R, hne, ↓reduceIte]; exact min_le_right _ _
    have hinf_le : Metric.infDist (g x) Btilde ≤ dist (g x) ((1 - t x) • g x + t x • w) :=
      Metric.infDist_le_dist_of_mem hmem
    have hinf_pos : 0 < Metric.infDist (g x) Btilde :=
      (hBtilde_cl.notMem_iff_infDist_pos hne).mp (hg_off x hxB)
    rw [dist_comm] at hinf_le
    linarith

/-! ### 5. Step 4: Finite Affine Approximation, Separating Compact Pairs, and Baire Category -/

private lemma exists_notMem_affineSpan_of_not_module_finite' {E : Type u} [AddCommGroup E]
    [Module ℝ E] {K s : Set E} (hs : s.Finite) (hK_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    ∃ q ∈ K, q ∉ affineSpan ℝ s := by
  by_contra! hsub
  have hle : vectorSpan ℝ K ≤ vectorSpan ℝ s :=
    (vectorSpan_mono ℝ hsub).trans_eq
      ((AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ s)).symm.trans
        (direction_affineSpan ℝ s))
  have _ : FiniteDimensional ℝ (vectorSpan ℝ s) := finiteDimensional_vectorSpan_of_finite ℝ hs
  exact hK_inf
    (Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))

private lemma exists_finite_affine_approx_semBall {E : Type u} [AddCommGroup E] [Module ℝ E]
    [tE : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T0Space E]
    {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p)
    {K₀ : Set E} (hK₀_comp : IsCompact K₀) (hK₀_conv : Convex ℝ K₀) (m : ℕ) :
    let _ : MetricSpace E := frechetMetricSpace hp
    ∃ (F₀ : Set E) (S : ↥K₀ → ↥K₀), F₀.Finite ∧ F₀ ⊆ K₀ ∧ Continuous S ∧
      (∀ y : ↥K₀, (S y).1 ∈ affineSpan ℝ F₀) ∧
      (∀ y : ↥K₀, (S y).1 - y.1 ∈ semBall p m) := by
  classical
  let _ : MetricSpace E := frechetMetricSpace hp
  let V : Set E := semBall p m
  have hV_open : IsOpen V := isOpen_semBall hp m
  let T : ↥K₀ → Set E := fun q ↦ (fun y ↦ y - q.1) ⁻¹' V
  have hT_open : ∀ q : ↥K₀, IsOpen (T q) := fun q ↦
    hV_open.preimage (continuous_id.sub continuous_const)
  have hK₀_cov : K₀ ⊆ ⋃ q : ↥K₀, T q := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by simpa [T, V] using zero_mem_semBall p m⟩
  obtain ⟨t, ht⟩ := hK₀_comp.elim_finite_subcover T hT_open hK₀_cov
  let U : ↥K₀ → Set ↥K₀ := fun q ↦ Subtype.val ⁻¹' T q
  have hU_open : ∀ q : ↥K₀, IsOpen (U q) := fun q ↦ (hT_open q).preimage continuous_subtype_val
  let ψ : ↥K₀ → ↥K₀ → ℝ := fun q y ↦ if (U q)ᶜ = ∅ then 1 else Metric.infDist y (U q)ᶜ
  have hψ_cont : ∀ q : ↥K₀, Continuous (ψ q) := fun q ↦ by
    by_cases h : (U q)ᶜ = ∅
    · rw [show ψ q = fun _ ↦ 1 from funext fun _ ↦ by simp only [ψ, h, ↓reduceIte]]
      exact continuous_const
    · rw [show ψ q = fun y ↦ Metric.infDist y (U q)ᶜ from funext fun _ ↦ by
        simp only [ψ, h, ↓reduceIte]]
      exact Metric.continuous_infDist_pt (U q)ᶜ
  have hψ_nonneg : ∀ q y : ↥K₀, 0 ≤ ψ q y := fun q y ↦ by
    dsimp only [ψ]; split_ifs
    · exact zero_le_one
    · exact Metric.infDist_nonneg
  have hψ_pos_iff : ∀ q y : ↥K₀, 0 < ψ q y ↔ y ∈ U q := fun q y ↦ by
    dsimp only [ψ]; split_ifs with h
    · refine ⟨fun _ ↦ ?_, fun _ ↦ zero_lt_one⟩
      by_contra hy
      have : y ∈ (U q)ᶜ := hy
      rw [h] at this; exact this
    · have hne : (U q)ᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr h
      simpa using ((hU_open q).isClosed_compl.notMem_iff_infDist_pos hne).symm
  let D : ↥K₀ → ℝ := fun y ↦ ∑ q ∈ t, ψ q y
  have hD_cont : Continuous D := continuous_finsetSum t fun q _ ↦ hψ_cont q
  have hD_pos : ∀ y : ↥K₀, 0 < D y := fun y ↦ by
    obtain ⟨q₀, hq₀t, hq₀⟩ := Set.mem_iUnion₂.mp (ht y.2)
    exact Finset.sum_pos' (fun q _ ↦ hψ_nonneg q y) ⟨q₀, hq₀t, (hψ_pos_iff q₀ y).mpr hq₀⟩
  let φ : ↥K₀ → ↥K₀ → ℝ := fun q y ↦ ψ q y / D y
  have hφ_cont : ∀ q : ↥K₀, Continuous (φ q) := fun q ↦
    (hψ_cont q).div hD_cont fun y ↦ (hD_pos y).ne'
  have hφ_nonneg : ∀ q y : ↥K₀, 0 ≤ φ q y := fun q y ↦ div_nonneg (hψ_nonneg q y) (hD_pos y).le
  have hφ_sum : ∀ y : ↥K₀, ∑ q ∈ t, φ q y = 1 := fun y ↦ by
    dsimp only [φ]; rw [← Finset.sum_div, div_self (hD_pos y).ne']
  have hφ_supp : ∀ q y : ↥K₀, φ q y ≠ 0 → q.1 - y.1 ∈ V := fun q y hne ↦ by
    have hψ_ne : ψ q y ≠ 0 := fun h0 ↦ hne (by simp [φ, h0])
    have hyU : y ∈ U q := (hψ_pos_iff q y).mp ((hψ_nonneg q y).lt_of_ne' hψ_ne)
    simpa [neg_sub] using neg_mem_semBall p m hyU
  let S_val : ↥K₀ → E := fun y ↦ ∑ q ∈ t, φ q y • q.1
  have hS_mem : ∀ y : ↥K₀, S_val y ∈ K₀ := fun y ↦
    hK₀_conv.sum_mem (fun q _ ↦ hφ_nonneg q y) (hφ_sum y) (fun q _ ↦ q.2)
  let S : ↥K₀ → ↥K₀ := fun y ↦ ⟨S_val y, hS_mem y⟩
  have hS_cont : Continuous S :=
    (continuous_finsetSum t fun q _ ↦ (hφ_cont q).smul continuous_const).subtype_mk _
  refine ⟨Subtype.val '' (t : Set ↥K₀), S, t.finite_toSet.image Subtype.val,
    by rintro _ ⟨q, -, rfl⟩; exact q.2, hS_cont, fun y ↦ ?_, fun y ↦ ?_⟩
  · exact (AffineSubspace.convex _).sum_mem (fun q _ ↦ hφ_nonneg q y) (hφ_sum y)
      fun q hq ↦ subset_affineSpan ℝ _ ⟨q, hq, rfl⟩
  · have heq : (S y).1 - y.1 =
        ∑ q ∈ t, φ q y • (if φ q y ≠ 0 then q.1 - y.1 else (0 : E)) := by
      calc (S y).1 - y.1 = (∑ q ∈ t, φ q y • q.1) - (∑ q ∈ t, φ q y) • y.1 := by
            rw [hφ_sum y, one_smul]
        _ = ∑ q ∈ t, φ q y • (q.1 - y.1) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun q _ ↦ (smul_sub _ _ _).symm
        _ = ∑ q ∈ t, φ q y • (if φ q y ≠ 0 then q.1 - y.1 else (0 : E)) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            split_ifs with hq
            · rfl
            · push Not at hq; simp [hq]
    rw [heq]
    refine (convex_semBall p m).sum_mem (fun q _ ↦ hφ_nonneg q y) (hφ_sum y) fun q _ ↦ ?_
    split_ifs with hq
    · exact hφ_supp q y hq
    · exact zero_mem_semBall p m

private lemma exists_separating_compact_pairs {X : Type} [MetricSpace X] [CompactSpace X]
    {U₀ : Set X} (hU₀_open : IsOpen U₀) :
    ∃ (ι : Type) (_ : Countable ι) (V W : ι → Set X),
      (∀ i, IsCompact (V i) ∧ IsCompact (W i) ∧ V i ⊆ U₀ ∧ W i ⊆ U₀ ∧ Disjoint (V i) (W i)) ∧
      ∀ x ∈ U₀, ∀ y ∈ U₀, x ≠ y → ∃ i : ι, x ∈ V i ∧ y ∈ W i := by
  classical
  have _ : SeparableSpace X := inferInstance
  obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense X
  have _ : Countable ↥D := hD_cnt.to_subtype
  let B : (↥D × ℕ) → Set X := fun p ↦ Metric.closedBall p.1.1 (1 / ((p.2 : ℝ) + 1))
  let ι : Type := { q : (↥D × ℕ) × (↥D × ℕ) //
    B q.1 ⊆ U₀ ∧ B q.2 ⊆ U₀ ∧ Disjoint (B q.1) (B q.2) }
  have hι_cnt : Countable ι := inferInstance
  refine ⟨ι, hι_cnt, fun i ↦ B i.1.1, fun i ↦ B i.1.2, fun i ↦
    ⟨Metric.isClosed_closedBall.isCompact, Metric.isClosed_closedBall.isCompact,
      i.2.1, i.2.2.1, i.2.2.2⟩, fun x hxU y hyU hxy ↦ ?_⟩
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hU₀_open x hxU
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hU₀_open y hyU
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  let r : ℝ := min (min r₁ r₂) (dist x y) / 6
  have hr_pos : 0 < r := by positivity
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
  have hball_x : (Metric.ball x (1 / ((k : ℝ) + 1))).Nonempty :=
    ⟨x, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨dx, hdx_ball, hdx_D⟩ := hD_dense.inter_open_nonempty _ Metric.isOpen_ball hball_x
  have hball_y : (Metric.ball y (1 / ((k : ℝ) + 1))).Nonempty :=
    ⟨y, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨dy, hdy_ball, hdy_D⟩ := hD_dense.inter_open_nonempty _ Metric.isOpen_ball hball_y
  have hdx_lt : dist dx x < 1 / ((k : ℝ) + 1) := by simpa [Metric.mem_ball] using hdx_ball
  have hdy_lt : dist dy y < 1 / ((k : ℝ) + 1) := by simpa [Metric.mem_ball] using hdy_ball
  have hBx_sub : B (⟨dx, hdx_D⟩, k) ⊆ U₀ := fun z hz ↦ by
    have hz1 : dist z dx ≤ 1 / ((k : ℝ) + 1) := by simpa [B, Metric.mem_closedBall] using hz
    have hzx : dist z x < r₁ := by
      have htri := dist_triangle z dx x
      have hr_le : r ≤ r₁ / 6 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
      linarith
    exact hr₁ hzx
  have hBy_sub : B (⟨dy, hdy_D⟩, k) ⊆ U₀ := fun z hz ↦ by
    have hz1 : dist z dy ≤ 1 / ((k : ℝ) + 1) := by simpa [B, Metric.mem_closedBall] using hz
    have hzy : dist z y < r₂ := by
      have htri := dist_triangle z dy y
      have hr_le : r ≤ r₂ / 6 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
      linarith
    exact hr₂ hzy
  have hdisj : Disjoint (B (⟨dx, hdx_D⟩, k)) (B (⟨dy, hdy_D⟩, k)) := by
    rw [Set.disjoint_left]
    intro z hzx hzy
    have h1 : dist z dx ≤ 1 / ((k : ℝ) + 1) := by simpa [B, Metric.mem_closedBall] using hzx
    have h2 : dist z dy ≤ 1 / ((k : ℝ) + 1) := by simpa [B, Metric.mem_closedBall] using hzy
    have htri1 := dist_triangle x dx z
    have htri2 := dist_triangle z dy y
    have htri3 := dist_triangle x z y
    rw [dist_comm x dx, dist_comm dx z] at htri1
    have hr_le : r ≤ dist x y / 6 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  refine ⟨⟨((⟨dx, hdx_D⟩, k), (⟨dy, hdy_D⟩, k)), hBx_sub, hBy_sub, hdisj⟩, ?_, ?_⟩
  · simpa [B, Metric.mem_closedBall, dist_comm] using hdx_lt.le
  · simpa [B, Metric.mem_closedBall, dist_comm] using hdy_lt.le

/-! ### 6. Main Compact-Absorbing Theorem -/

/-- **Convex compact-absorbing set theorem**: if `E` is a Fréchet space, $C \subseteq E$ is a
$\sigma$-compact convex subset containing a compact convex subset $K_0 \subseteq C$ whose affine
vector span over $\mathbb{R}$ is infinite-dimensional, and $\phi : \overline{C} \simeq_t \ell_2$
is a homeomorphism onto `TopologicalSpace.ell2Space`, then the image of $C$ under $\phi$ is a
compact-absorbing set
(`PaperLib.Topology.InfiniteDimensionalManifolds.IsCompactAbsorbingSet`) in $\ell_2$. -/
theorem isCompactAbsorbingSet_image_of_sigmaCompact_convex
    {E : Type u} [AddCommGroup E] [Module ℝ E] [tE : TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    {C K₀ : Set E} (hσ : IsSigmaCompact C) (hC_conv : Convex ℝ C)
    (hK₀_sub : K₀ ⊆ C) (hK₀_comp : IsCompact K₀) (hK₀_conv : Convex ℝ K₀)
    (hK₀_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K₀))
    (φ : ↥(closure C) ≃ₜ ell2Space) :
    IsCompactAbsorbingSet (φ '' ((Subtype.val : ↥(closure C) → E) ⁻¹' C)) := by
  classical
  let A : Set ell2Space := φ '' ((Subtype.val : ↥(closure C) → E) ⁻¹' C)
  have hA_sigma : IsSigmaCompact A := by
    obtain ⟨F, hF_comp, hF_eq⟩ := hσ
    refine ⟨fun n ↦ φ '' ((Subtype.val : ↥(closure C) → E) ⁻¹' F n), fun n ↦ ?_, ?_⟩
    · have hFn_sub : F n ⊆ closure C := (hF_eq ▸ subset_iUnion F n).trans subset_closure
      have hpre_comp : IsCompact ((Subtype.val : ↥(closure C) → E) ⁻¹' F n) := by
        rw [Topology.IsInducing.isCompact_iff Topology.IsInducing.subtypeVal]
        have himg : Subtype.val '' ((Subtype.val : ↥(closure C) → E) ⁻¹' F n) = F n :=
          Set.image_preimage_eq_iff.mpr (by simpa using hFn_sub)
        rw [himg]; exact hF_comp n
      exact hpre_comp.image φ.continuous
    · rw [← Set.image_iUnion, ← Set.preimage_iUnion, hF_eq]
  rw [isCompactAbsorbingSet_iff]
  refine ⟨hA_sigma, fun K B hK hB_cl hBK hBA ε hε ↦ ?_⟩
  by_cases hK_ne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨Subtype.val, continuous_subtype_val, Subtype.coe_injective, ?_,
      fun x _ ↦ rfl, fun x ↦ False.elim (by simpa [hK_ne] using x.2)⟩
    rintro _ ⟨x, rfl⟩; exact False.elim (by simpa [hK_ne] using x.2)
  obtain ⟨p, hp⟩ := exists_countable_seminormFamily E
  let _ : MetricSpace E := frechetMetricSpace hp
  have _ : CompleteSpace E := completeSpace_frechetMetricSpace hp
  have _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have _ : Nonempty ↥K := hK_ne.to_subtype
  have _ : CompactSpace ↥K₀ := isCompact_iff_compactSpace.mp hK₀_comp
  have hK₀_ne : K₀.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h; subst h
    rw [vectorSpan_empty] at hK₀_inf; exact hK₀_inf inferInstance
  have _ : Nonempty ↥K₀ := hK₀_ne.to_subtype
  have _ : CompleteSpace ↥K₀ := hK₀_comp.isClosed.completeSpace_coe
  -- Step 0: Compact uniform continuity radii for `φ` and `φ.symm`
  let Ktilde : Set ↥(closure C) := φ.symm '' K
  have hKtilde_comp : IsCompact Ktilde := hK.image φ.symm.continuous
  obtain ⟨δ, hδ_pos, hδ_phi⟩ := exists_delta_of_isCompact_continuous hKtilde_comp φ.continuous hε
  obtain ⟨ε₁, hε₁_pos, hε₁_phis⟩ :=
    exists_delta_of_isCompact_continuous hK φ.symm.continuous (show 0 < δ / 4 by positivity)
  -- Step 1: Push `K \ B` off `B` in `ℓ_2`, then pull back to `closure C`
  obtain ⟨q, hq_cont, hq_B, hq_off, hq_close⟩ := exists_push_off_closed hK hB_cl hBK hε₁_pos
  let f₁ : ↥K → E := fun x ↦ (φ.symm (q x)).1
  have hf₁_cont : Continuous f₁ := continuous_subtype_val.comp (φ.symm.continuous.comp hq_cont)
  have hf₁_cl : ∀ x, f₁ x ∈ closure C := fun x ↦ (φ.symm (q x)).2
  have hf₁_B_eq : ∀ x : ↥K, x.1 ∈ B → f₁ x = (φ.symm x.1).1 := fun x hx ↦ by
    dsimp only [f₁]; rw [hq_B x hx]
  have hf₁_B_mem : ∀ x : ↥K, x.1 ∈ B → f₁ x ∈ C := fun x hx ↦ by
    rw [hf₁_B_eq x hx]
    obtain ⟨y, hyC, hyx⟩ := hBA hx
    have : φ.symm x.1 = y := by rw [← hyx, φ.symm_apply_apply]
    rwa [this]
  have hf₁_off : ∀ x : ↥K, x.1 ∉ B → f₁ x ∉ f₁ '' { y : ↥K | y.1 ∈ B } := fun x hx hmem ↦ by
    obtain ⟨y, hyB, hy_eq⟩ := hmem
    have hq_eq : q x = y.1 := by
      have hsub : φ.symm (q x) = φ.symm y.1 := Subtype.ext (by
        rw [← hf₁_B_eq y hyB]; exact hy_eq.symm)
      exact φ.symm.injective hsub
    exact hq_off x hx (hq_eq ▸ hyB)
  have hf₁_close : ∀ x : ↥K, dist (f₁ x) (φ.symm x.1).1 < δ / 4 := fun x ↦ by
    have h1 := hε₁_phis x.1 x.2 (q x) (by rw [dist_comm]; exact hq_close x)
    rw [dist_comm]; exact h1
  -- Step 2: Locally finite convex approximation `g : K → C`
  obtain ⟨g, hg_cont, hg_C, hg_B_eq, hg_off, hg_close, hg_aff⟩ :=
    exists_locallyFinite_convex_approx hp hC_conv hK hB_cl hf₁_cont hf₁_cl hf₁_B_mem hf₁_off hδ_pos
  -- Step 3: Continuous weight `t : K → [0, 1/2]` vanishing precisely on `B`
  let Btilde : Set E := f₁ '' { y : ↥K | y.1 ∈ B }
  have hBtilde_cl : IsClosed Btilde :=
    ((hB_cl.preimage continuous_subtype_val).isCompact.image hf₁_cont).isClosed
  have hg_B_mem : ∀ x : ↥K, x.1 ∈ B → g x ∈ Btilde := fun x hx ↦ by
    rw [hg_B_eq x hx]; exact ⟨x, hx, rfl⟩
  obtain ⟨t, ht_cont, ht_range, ht_zero_iff, ht_disp, ht_off⟩ :=
    exists_continuous_weight hp hK hK₀_comp hg_cont hBtilde_cl hg_B_mem hg_off hδ_pos
  -- Step 4: Baire category in `↥K →ᵇ ↥K₀` for injectivity on `U₀`
  let U₀ : Set ↥K := { x : ↥K | x.1 ∉ B }
  have hU₀_open : IsOpen U₀ := hB_cl.isOpen_compl.preimage continuous_subtype_val
  let e_val : (↥K →ᵇ ↥K₀) → ↥K → E := fun h x ↦ (1 - t x) • g x + t x • (h x).1
  have he_cont : ∀ h : ↥K →ᵇ ↥K₀, Continuous (e_val h) := fun h ↦
    ((continuous_const.sub ht_cont).smul hg_cont).add
      (ht_cont.smul (continuous_subtype_val.comp h.continuous))
  have he_C : ∀ (h : ↥K →ᵇ ↥K₀) (x : ↥K), e_val h x ∈ C := fun h x ↦
    hC_conv (hg_C x) (hK₀_sub (h x).2) (by linarith [(ht_range x).2]) (ht_range x).1 (by ring)
  obtain ⟨ι, hι_cnt, V, W, hVW_props, hVW_sep⟩ := exists_separating_compact_pairs hU₀_open
  let O : ι → Set (↥K →ᵇ ↥K₀) := fun i ↦ { h | Disjoint (e_val h '' V i) (e_val h '' W i) }
  have hO_open : ∀ i : ι, IsOpen (O i) := fun i ↦ by
    rw [Metric.isOpen_iff]
    intro h hh
    by_cases hne : (V i).Nonempty ∧ (W i).Nonempty
    · have hVW_comp : IsCompact (V i ×ˢ W i) := (hVW_props i).1.prod (hVW_props i).2.1
      have hVW_ne : (V i ×ˢ W i).Nonempty := hne.1.prod hne.2
      let dVW : ↥K × ↥K → ℝ := fun p ↦ dist (e_val h p.1) (e_val h p.2)
      have hdVW_cont : Continuous dVW :=
        ((he_cont h).comp continuous_fst).dist ((he_cont h).comp continuous_snd)
      obtain ⟨p₀, hp₀, hp₀_min⟩ := hVW_comp.exists_isMinOn hVW_ne hdVW_cont.continuousOn
      have hm_pos : 0 < dVW p₀ := by
        refine dist_pos.mpr fun heq ↦ ?_
        exact Set.disjoint_left.mp hh ⟨p₀.1, hp₀.1, rfl⟩ ⟨p₀.2, hp₀.2, heq.symm⟩
      refine ⟨dVW p₀ / 2, half_pos hm_pos, fun h' hh' ↦ ?_⟩
      change Disjoint (e_val h' '' V i) (e_val h' '' W i)
      rw [Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, heq⟩
      have hmove : ∀ x : ↥K, dist (e_val h' x) (e_val h x) < dVW p₀ / 2 := fun x ↦ by
        have hdiff : e_val h' x - e_val h x = t x • ((h' x).1 - (h x).1) := by
          dsimp only [e_val]; rw [smul_sub]; abel
        rw [frechetMetricSpace_dist, frechetDist_sub_eq, hdiff]
        calc frechetDist p 0 (t x • ((h' x).1 - (h x).1))
            ≤ frechetDist p 0 ((h' x).1 - (h x).1) :=
              frechetDist_smul_le p (ht_range x).1 (by linarith [(ht_range x).2]) _
          _ = dist (h' x) (h x) := by
              change frechetDist p 0 ((h' x).1 - (h x).1) = frechetDist p (h' x).1 (h x).1
              exact (frechetDist_sub_eq p (h' x).1 (h x).1).symm
          _ ≤ dist h' h := BoundedContinuousFunction.dist_coe_le_dist x
          _ < dVW p₀ / 2 := Metric.mem_ball.mp hh'
      have htri1 := dist_triangle (e_val h v) (e_val h' v) (e_val h w)
      have hmin : dVW p₀ ≤ dist (e_val h v) (e_val h w) :=
        hp₀_min (show (v, w) ∈ V i ×ˢ W i from ⟨hv, hw⟩)
      have hv_m := hmove v
      have hw_m := hmove w
      rw [dist_comm (e_val h v) (e_val h' v)] at htri1
      rw [heq] at hw_m
      linarith
    · refine ⟨1, zero_lt_one, fun h' _ ↦ ?_⟩
      change Disjoint (e_val h' '' V i) (e_val h' '' W i)
      rw [not_and_or] at hne
      rcases hne with hV | hW
      · rw [Set.not_nonempty_iff_eq_empty.mp hV, Set.image_empty]; simp
      · rw [Set.not_nonempty_iff_eq_empty.mp hW, Set.image_empty]; simp
  have hO_dense : ∀ i : ι, Dense (O i) := fun i ↦ by
    rw [Metric.dense_iff]
    intro h r hr
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < r / 12 by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨F₀, S, hF₀_fin, _, hS_cont, hS_aff, hS_diff⟩ :=
      exists_finite_affine_approx_semBall hp hK₀_comp hK₀_conv m
    have hS_dist : ∀ y : ↥K₀, dist (S y) y < r / 4 := fun y ↦ by
      change frechetDist p (S y).1 y.1 < r / 4
      rw [frechetDist_sub_eq]
      exact (frechetDist_lt_of_mem_semBall p m (hS_diff y)).trans (by linarith)
    have hVW_U : ∀ x ∈ V i ∪ W i, x.1 ∉ B := fun x hx ↦
      hx.elim (fun h ↦ (hVW_props i).2.2.1 h) (fun h ↦ (hVW_props i).2.2.2.1 h)
    obtain ⟨F₁, hF₁_fin, _, hg_span⟩ :=
      hg_aff (V i ∪ W i) ((hVW_props i).1.union (hVW_props i).2.1) hVW_U
    obtain ⟨q₀, hq₀_K₀, hq₀_notMem⟩ :=
      exists_notMem_affineSpan_of_not_module_finite' (hF₀_fin.union hF₁_fin) hK₀_inf
    -- Choose `λ ∈ (0, 1/2]` so `dist (0, λ • (q₀ - y)) < r / 4` uniformly for `y ∈ K₀`
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < r / 16 by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hBk_ex : ∀ k : ℕ, ∃ Bk : ℝ, 0 ≤ Bk ∧ ∀ y ∈ K₀, p k (q₀ - y) ≤ Bk := fun k ↦ by
      have hcomp : IsCompact ((fun y ↦ p k (q₀ - y)) '' K₀) :=
        hK₀_comp.image ((hp.continuous_seminorm k).comp (continuous_const.sub continuous_id))
      obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall 0
      refine ⟨max 0 (|M| + 1), le_max_left _ _, fun y hy ↦ ?_⟩
      have hmem : p k (q₀ - y) ∈ Metric.closedBall (0 : ℝ) M := hM ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at hmem
      exact le_trans hmem (le_trans (by linarith [le_abs_self M]) (le_max_right _ _))
    choose Bk hBk_nn hBk_le using hBk_ex
    let Msum : ℝ := 1 + ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * Bk k
    have hMsum_pos : 1 ≤ Msum := by
      have hnn : 0 ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * Bk k :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hBk_nn k)
      dsimp only [Msum]; linarith
    let lam : ℝ := min (1 / 2) (r / (16 * Msum))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr (by linarith))
    have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
    have hlam_small : ∀ y ∈ K₀, frechetDist p 0 (lam • (q₀ - y)) < r / 4 := fun y hy ↦ by
      have htail := frechetDist_le_range_add_tail p 0 (lam • (q₀ - y)) N
      have hsum : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * min 1 (p k (0 - lam • (q₀ - y))) ≤
          lam * Msum := by
        have h1 : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * min 1 (p k (0 - lam • (q₀ - y))) ≤
            ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * (lam * Bk k) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [zero_sub, map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg hlam_pos.le]
          exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (hBk_le k y hy) hlam_pos.le)
        have h2 : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * (lam * Bk k) =
            lam * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * Bk k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        have h3 : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * Bk k ≤ Msum := by
          dsimp only [Msum]; linarith
        calc _ ≤ lam * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * Bk k := h2 ▸ h1
          _ ≤ lam * Msum := mul_le_mul_of_nonneg_left h3 hlam_pos.le
      have hlamM : lam * Msum ≤ r / 16 := by
        have hle : lam ≤ r / (16 * Msum) := min_le_right _ _
        have hMpos : 0 < Msum := by linarith
        have := mul_le_mul_of_nonneg_right hle hMpos.le
        have heq : r / (16 * Msum) * Msum = r / 16 := by field_simp
        linarith
      linarith
    obtain ⟨τ, hτ_V, hτ_W, hτ_Icc⟩ := exists_continuous_zero_one_of_isClosed
      (hVW_props i).1.isClosed (hVW_props i).2.1.isClosed (hVW_props i).2.2.2.2
    let h'_fun : ↥K → ↥K₀ := fun x ↦
      ⟨(1 - lam * τ x) • (S (h x)).1 + (lam * τ x) • q₀,
        hK₀_conv (S (h x)).2 hq₀_K₀
          (by nlinarith [(hτ_Icc x).1, (hτ_Icc x).2])
          (mul_nonneg hlam_pos.le (hτ_Icc x).1) (by ring)⟩
    have hh'_cont : Continuous h'_fun := by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (continuous_const.mul τ.continuous)).smul
        (continuous_subtype_val.comp (hS_cont.comp h.continuous))).add
        ((continuous_const.mul τ.continuous).smul continuous_const)
    let h' : ↥K →ᵇ ↥K₀ := BoundedContinuousFunction.mkOfCompact ⟨h'_fun, hh'_cont⟩
    refine ⟨h', ?_, ?_⟩
    · rw [Metric.mem_ball, BoundedContinuousFunction.dist_lt_iff_of_compact hr]
      intro x
      have h1 : dist (h' x) (S (h x)) < r / 4 := by
        change frechetDist p (h'_fun x).1 (S (h x)).1 < r / 4
        have hdiff : (h'_fun x).1 - (S (h x)).1 = τ x • (lam • (q₀ - (S (h x)).1)) := by
          dsimp only [h'_fun]
          rw [smul_smul, sub_smul, one_smul, smul_sub, mul_comm (τ x) lam]; abel
        rw [frechetDist_sub_eq, hdiff]
        exact (frechetDist_smul_le p (hτ_Icc x).1 (hτ_Icc x).2 _).trans_lt
          (hlam_small (S (h x)).1 (S (h x)).2)
      have h2 : dist (S (h x)) (h x) < r / 4 := hS_dist (h x)
      exact lt_of_le_of_lt (dist_triangle (h' x) (S (h x)) (h x)) (by linarith)
    · change Disjoint (e_val h' '' V i) (e_val h' '' W i)
      rw [Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, heq⟩
      have hF₀_sub : affineSpan ℝ F₀ ≤ affineSpan ℝ (F₀ ∪ F₁) :=
        affineSpan_mono ℝ Set.subset_union_left
      have hF₁_sub : affineSpan ℝ F₁ ≤ affineSpan ℝ (F₀ ∪ F₁) :=
        affineSpan_mono ℝ Set.subset_union_right
      have hgv : g v ∈ affineSpan ℝ (F₀ ∪ F₁) :=
        hF₁_sub (hg_span ⟨v, Or.inl hv, rfl⟩)
      have hgw : g w ∈ affineSpan ℝ (F₀ ∪ F₁) :=
        hF₁_sub (hg_span ⟨w, Or.inr hw, rfl⟩)
      have hSv : (S (h v)).1 ∈ affineSpan ℝ (F₀ ∪ F₁) := hF₀_sub (hS_aff (h v))
      have hSw : (S (h w)).1 ∈ affineSpan ℝ (F₀ ∪ F₁) := hF₀_sub (hS_aff (h w))
      have hτv : τ v = 0 := hτ_V hv
      have hτw : τ w = 1 := hτ_W hw
      have hev_mem : e_val h' v ∈ affineSpan ℝ (F₀ ∪ F₁) := by
        have hhv : (h' v).1 = (S (h v)).1 := by simp [h', h'_fun, hτv]
        dsimp only [e_val]
        rw [hhv]
        exact (AffineSubspace.convex _) hgv hSv (by linarith [(ht_range v).2])
          (ht_range v).1 (by ring)
      have htw_pos : 0 < t w := lt_of_le_of_ne (ht_range w).1
        (Ne.symm ((ht_zero_iff w).not.mpr ((hVW_props i).2.2.2.1 hw)))
      let μ : ℝ := t w * lam
      have hμ_pos : 0 < μ := mul_pos htw_pos hlam_pos
      have hμ_lt_one : μ < 1 := by nlinarith [(ht_range w).2, hlam_le_half]
      have h1μ_pos : 0 < 1 - μ := by linarith
      let z : E := ((1 - t w) / (1 - μ)) • g w + ((t w * (1 - lam)) / (1 - μ)) • (S (h w)).1
      have hz_mem : z ∈ affineSpan ℝ (F₀ ∪ F₁) := by
        refine (AffineSubspace.convex _) hgw hSw
          (div_nonneg (by linarith [(ht_range w).2]) h1μ_pos.le)
          (div_nonneg (mul_nonneg htw_pos.le (by linarith)) h1μ_pos.le) ?_
        have hne : 1 - t w * lam ≠ 0 := h1μ_pos.ne'
        dsimp only [μ]; field_simp [hne]; ring
      have hew_eq : e_val h' w = (1 - μ) • z + μ • q₀ := by
        have hhw : (h' w).1 = (1 - lam) • (S (h w)).1 + lam • q₀ := by
          simp [h', h'_fun, hτw]
        dsimp only [e_val, z]
        rw [hhw, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ h1μ_pos.ne', mul_div_cancel₀ _ h1μ_pos.ne']
        dsimp only [μ]; abel
      have hq₀_eq : q₀ = μ⁻¹ • (e_val h' v - z) + z := by
        have hsub : e_val h' v - z = μ • (q₀ - z) := by
          rw [← heq, hew_eq, sub_smul, one_smul, smul_sub]; abel
        rw [hsub, inv_smul_smul₀ hμ_pos.ne', sub_add_cancel]
      have hq₀_mem : q₀ ∈ affineSpan ℝ (F₀ ∪ F₁) := by
        rw [hq₀_eq]
        exact AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (F₀ ∪ F₁)) μ⁻¹ hev_mem hz_mem hz_mem
      exact hq₀_notMem hq₀_mem
  have hdense_inter : Dense (⋂ i : ι, O i) := dense_iInter_of_isOpen hO_open hO_dense
  have _ : Nonempty (↥K →ᵇ ↥K₀) :=
    ⟨BoundedContinuousFunction.const ↥K ⟨hK₀_ne.choose, hK₀_ne.choose_spec⟩⟩
  obtain ⟨h, hh_inter⟩ := hdense_inter.nonempty
  -- Assemble the continuous injection `e := φ ∘ e_val h`
  let e_sub : ↥K → ↥(closure C) := fun x ↦ ⟨e_val h x, subset_closure (he_C h x)⟩
  have he_sub_cont : Continuous e_sub := (he_cont h).subtype_mk _
  let e : ↥K → ell2Space := fun x ↦ φ (e_sub x)
  have he_inj : Function.Injective e := by
    intro x y hxy
    have hval : e_val h x = e_val h y := congrArg Subtype.val (φ.injective hxy)
    by_cases hxB : x.1 ∈ B
    · by_cases hyB : y.1 ∈ B
      · have htx : t x = 0 := (ht_zero_iff x).mpr hxB
        have hty : t y = 0 := (ht_zero_iff y).mpr hyB
        have hfx : e_val h x = (φ.symm x.1).1 := by
          dsimp only [e_val]; rw [htx]; simp [hg_B_eq x hxB, hf₁_B_eq x hxB]
        have hfy : e_val h y = (φ.symm y.1).1 := by
          dsimp only [e_val]; rw [hty]; simp [hg_B_eq y hyB, hf₁_B_eq y hyB]
        rw [hfx, hfy] at hval
        exact Subtype.ext (φ.symm.injective (Subtype.ext hval))
      · have htx : t x = 0 := (ht_zero_iff x).mpr hxB
        have hmem_x : e_val h x ∈ Btilde := by
          dsimp only [e_val]
          rw [htx]; simp only [sub_zero, one_smul, zero_smul, add_zero, hg_B_eq x hxB]
          exact ⟨x, hxB, rfl⟩
        have hmem_y : (1 - t y) • g y + t y • (h y).1 ∈ Btilde := by
          change e_val h y ∈ Btilde; rwa [← hval]
        exact absurd hmem_y (ht_off y (h y).1 (h y).2 hyB)
    · by_cases hyB : y.1 ∈ B
      · have hty : t y = 0 := (ht_zero_iff y).mpr hyB
        have hmem_y : e_val h y ∈ Btilde := by
          dsimp only [e_val]
          rw [hty]; simp only [sub_zero, one_smul, zero_smul, add_zero, hg_B_eq y hyB]
          exact ⟨y, hyB, rfl⟩
        have hmem_x : (1 - t x) • g x + t x • (h x).1 ∈ Btilde := by
          change e_val h x ∈ Btilde; rwa [hval]
        exact absurd hmem_x (ht_off x (h x).1 (h x).2 hxB)
      · by_contra hne
        obtain ⟨i, hxV, hyW⟩ := hVW_sep x hxB y hyB hne
        have hOi : h ∈ O i := Set.mem_iInter.mp hh_inter i
        exact Set.disjoint_left.mp hOi ⟨x, hxV, rfl⟩ ⟨y, hyW, hval.symm⟩
  refine ⟨e, φ.continuous.comp he_sub_cont, he_inj, ?_, fun x hxB ↦ ?_, fun x ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨e_sub x, he_C h x, rfl⟩
  · have htx : t x = 0 := (ht_zero_iff x).mpr hxB
    have hsub_eq : e_sub x = φ.symm x.1 := Subtype.ext (by
      change e_val h x = (φ.symm x.1).1
      dsimp only [e_val]; rw [htx]; simp [hg_B_eq x hxB, hf₁_B_eq x hxB])
    dsimp only [e]; rw [hsub_eq, φ.apply_symm_apply]
  · have hdist_sub : dist (φ.symm x.1) (e_sub x) < δ := by
      change dist (φ.symm x.1).1 (e_val h x) < δ
      have h1 : dist (e_val h x) (g x) < δ / 4 := ht_disp x (h x).1 (h x).2
      have h2 : dist (g x) (f₁ x) < δ / 4 := hg_close x
      have h3 : dist (f₁ x) (φ.symm x.1).1 < δ / 4 := hf₁_close x
      have htri1 := dist_triangle (e_val h x) (g x) (f₁ x)
      have htri2 := dist_triangle (e_val h x) (f₁ x) (φ.symm x.1).1
      rw [dist_comm]
      linarith
    have hphi := hδ_phi (φ.symm x.1) ⟨x.1, x.2, rfl⟩ (e_sub x) hdist_sub
    rw [φ.apply_symm_apply, dist_comm] at hphi
    exact hphi

end PaperLib.Topology.InfiniteDimensionalManifolds

end
