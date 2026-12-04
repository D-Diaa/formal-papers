module

public import PaperLib.Probability.RandomAssignment.Wastlund.BirkhoffPatch
public import PaperLib.Probability.RandomAssignment.Wastlund.WalkupMatching

/-!
# Small-Edge Upper Bound for Unit-Scale Weibull Random Assignments

This module combines the $\lambda$-relaxed partial matching (`CavityConvergence`), three-way
independent Weibull splitting (`WeibullSplit`), sequential greedy vertex attachment
(`BirkhoffPatch`), and Walkup's high-probability sparse perfect matching (`WalkupMatching`) via
Birkhoff's theorem to prove that for every $d \ge 1$, $\varepsilon > 0$, and $\delta_0 > 0$, with
probability tending to $1$ under `weibullMatrixMeasure d n` there exists a perfect matching
$\sigma$ whose every edge has weight $\le \delta_0$ and whose rescaled cost is
$< \mathrm{wastlundLimitVal}\,d + \varepsilon$.

## Main declaration

- `ProbabilityTheory.tendsto_prob_weibull_small_edge_upper_bound`: high-probability small-edge
  upper bound for `weibullMatrixMeasure d n`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal

namespace ProbabilityTheory

public section

/-! ### 1. Fixed-matching Stage 2 + Stage 3 failure probability bound -/

private lemma isPartialMatching_card_image_fst {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    {M : Finset (ι × ι)} (hM : IsPartialMatching A B M) :
    (M.image Prod.fst).card = M.card :=
  Finset.card_image_of_injOn fun e₁ h1 e₂ h2 h ↦ hM.2.1 e₁ h1 e₂ h2 h

/-- For a fixed partial matching `M` with `1 ≤ m = n - M.card` and `100 * m ≤ n`, packages the
deterministic `2 * k` blocks and Stage 2 + Stage 3 failure probability bound on `(Z₂, Z₃)`. -/
private lemma fixed_matching_patch_prob_le {d ε δ₀ α ρ C_cost η : ℝ} {n m N₀ : ℕ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hδ₀ : 0 < δ₀) (hα : 0 < α) (hρ0 : 0 < ρ) (hρ4 : ρ < 1 / 4)
    (hC_pos : 0 < C_cost) (hη_pos : 0 < η) (hη_small : η ≤ 1 / 100)
    (hm_pos : 0 < m) (hm_le : (m : ℝ) ≤ η * (n : ℝ)) (hn_ge_N0 : N₀ * N₀ ≤ n)
    (hWalkup : ∀ N : ℕ, N₀ ≤ N →
      (weibullMatrixMeasure d N).real
        {W : Fin N → Fin N → ℝ | ¬ ∃ eW : Equiv.Perm (Fin N),
          (∀ u, W u (eW u) ≤ (48 * Real.log (N : ℝ) / (N : ℝ)) ^ (1 / d)) ∧
          matchingCost W eW ≤ C_cost * (N : ℝ) ^ (1 - 1 / d)} < α / 4)
    (hη_cost3 : ρ ^ (-(1 / d)) * C_cost * Real.sqrt η ≤ ε / 4)
    (hη_markov : 256 * ρ ^ (-(1 / d)) * Real.sqrt η / ε ≤ α / 4)
    (hN_edge2 : 2 * (n : ℝ) *
      exp (-(Real.sqrt (n : ℝ) / 16) * (δ₀ / ρ ^ (-(1 / d))) ^ d) ≤ α / 8)
    (hN_edge3 : ∀ N : ℕ, Nat.sqrt n ≤ N → 20 ≤ N →
      ρ ^ (-(1 / d)) * (48 * Real.log (N : ℝ) / (N : ℝ)) ^ (1 / d) ≤ δ₀)
    (hN0_20 : 20 ≤ N₀)
    {M : Finset (Fin n × Fin n)} (hM : IsPartialMatching Finset.univ Finset.univ M)
    (hM_card : n - M.card = m)
    {Z₁ : Fin n → Fin n → ℝ} (hZ₁_nn : ∀ i j, 0 ≤ Z₁ i j)
    (hZ₁_edge : ∀ e ∈ M, (1 - 2 * ρ) ^ (-(1 / d)) * Z₁ e.1 e.2 ≤ δ₀)
    (hZ₁_cost : (1 - 2 * ρ) ^ (-(1 / d)) * (∑ e ∈ M, Z₁ e.1 e.2) /
      (n : ℝ) ^ (1 - 1 / d) < wastlundLimitVal d + ε / 2) :
    ((weibullMatrixMeasure d n).prod (weibullMatrixMeasure d n)).real
        {p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) |
          ¬ ∃ σ : Equiv.Perm (Fin n),
            (∀ i, split3 d ρ n (Z₁, p) i (σ i) ≤ δ₀) ∧
            matchingCost (split3 d ρ n (Z₁, p)) σ / (n : ℝ) ^ (1 - 1 / d) <
              wastlundLimitVal d + ε} ≤
      5 * α / 8 := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  set c₂ : ℝ := ρ ^ (-(1 / d))
  have hc₂_pos : 0 < c₂ := rpow_pos_of_pos hρ0 _
  have h100m : 100 * m ≤ n := by
    have : (100 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      calc (100 : ℝ) * (m : ℝ) ≤ 100 * (η * (n : ℝ)) := by linarith
        _ ≤ 100 * ((1 / 100) * (n : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hη_small (Nat.cast_nonneg n)
            linarith
        _ = (n : ℝ) := by ring
    exact_mod_cast this
  have hn_pos : 0 < n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set k : ℕ := Nat.sqrt (n / m) + 1
  set N : ℕ := k * m
  set q : ℕ := (n - m) / (2 * k)
  have hsqrt_ge10 : 10 ≤ Nat.sqrt (n / m) := by
    rw [Nat.le_sqrt]
    have : 100 ≤ n / m := (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
    omega
  have hk_ge11 : 11 ≤ k := by omega
  have hk_pos : 0 < k := by omega
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hn_lt_mkk : n < m * k * k := by
    have hlt : n / m < k * k := by
      simpa only [k, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (n / m)
    have hdiv := Nat.div_add_mod n m
    have hmod := Nat.mod_lt n hm_pos
    calc n = m * (n / m) + n % m := hdiv.symm
      _ < m * (n / m) + m := Nat.add_lt_add_left hmod _
      _ = m * (n / m + 1) := by ring
      _ ≤ m * (k * k) := Nat.mul_le_mul_left m hlt
      _ = m * k * k := by ring
  have hmkk_le : 100 * (m * k * k) ≤ 121 * n := by
    have h1 : 10 * k ≤ 11 * Nat.sqrt (n / m) := by omega
    have h2 : 100 * (k * k) ≤ 121 * (Nat.sqrt (n / m) * Nat.sqrt (n / m)) := by
      calc 100 * (k * k) = (10 * k) * (10 * k) := by ring
        _ ≤ (11 * Nat.sqrt (n / m)) * (11 * Nat.sqrt (n / m)) := Nat.mul_le_mul h1 h1
        _ = 121 * (Nat.sqrt (n / m) * Nat.sqrt (n / m)) := by ring
    have h3 : Nat.sqrt (n / m) * Nat.sqrt (n / m) ≤ n / m := Nat.sqrt_le (n / m)
    have h4 : m * (n / m) ≤ n := Nat.mul_div_le n m
    calc 100 * (m * k * k) = m * (100 * (k * k)) := by ring
      _ ≤ m * (121 * (Nat.sqrt (n / m) * Nat.sqrt (n / m))) := Nat.mul_le_mul_left m h2
      _ ≤ m * (121 * (n / m)) := Nat.mul_le_mul_left m (Nat.mul_le_mul_left 121 h3)
      _ = 121 * (m * (n / m)) := by ring
      _ ≤ 121 * n := Nat.mul_le_mul_left 121 h4
  have hN_le_n : N ≤ n := by
    have h1 : 1100 * N ≤ 100 * (m * k * k) := by
      calc 1100 * N = 100 * (m * 11 * k) := by dsimp [N]; ring
        _ ≤ 100 * (m * k * k) :=
          Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right k (Nat.mul_le_mul_left m hk_ge11))
    omega
  have hN_ge_sqrt : Nat.sqrt n ≤ N := by
    have h1 : n < N * N := by
      have : m * k * k ≤ N * N := by
        calc m * k * k = m * (k * k) := by ring
          _ ≤ (m * m) * (k * k) :=
            Nat.mul_le_mul_right (k * k) (Nat.le_mul_of_pos_right m hm_pos)
          _ = N * N := by dsimp [N]; ring
      omega
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    by_contra hlt; push Not at hlt
    have : N * N < Nat.sqrt n * Nat.sqrt n := Nat.mul_lt_mul'' hlt hlt
    omega
  have hN_ge_N0 : N₀ ≤ N := by
    have h1 : N₀ ≤ Nat.sqrt n := Nat.le_sqrt.mpr hn_ge_N0
    omega
  have hN_ge_20 : 20 ≤ N := hN0_20.trans hN_ge_N0
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h9mk : 9 * (m * k) ≤ n := by
    have h1 : 1100 * (m * k) ≤ 100 * (m * k * k) := by
      calc 1100 * (m * k) = 100 * (m * 11 * k) := by ring
        _ ≤ 100 * (m * k * k) :=
          Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right k (Nat.mul_le_mul_left m hk_ge11))
    omega
  have h8kqm : n ≤ 8 * k * (q - m) ∧ m < q := by
    have hdiv : 2 * k * q + (n - m) % (2 * k) = n - m := Nat.div_add_mod (n - m) (2 * k)
    have hmod : (n - m) % (2 * k) < 2 * k := Nat.mod_lt (n - m) (by omega)
    have h2kq : n - m < 2 * k * q + 2 * k := by omega
    have hle1 : m + 2 * k + 2 * k * m ≤ 5 * (m * k) := by
      have hm_le_mk : m ≤ m * k := Nat.le_mul_of_pos_right m hk_pos
      have h2k_le : 2 * k ≤ 2 * (m * k) := by
        calc 2 * k = 2 * (1 * k) := by ring
          _ ≤ 2 * (m * k) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right k hm_pos)
      have h2km : 2 * k * m = 2 * (m * k) := by ring
      omega
    have h2 : 2 * k * m < 2 * k * q := by omega
    have hmq : m < q := Nat.lt_of_mul_lt_mul_left h2
    have hsub : 2 * k * (q - m) = 2 * k * q - 2 * k * m := Nat.mul_sub_left_distrib (2 * k) q m
    have hmul4 : 4 * (2 * k * (q - m)) = 8 * k * (q - m) := by ring
    exact ⟨by omega, hmq⟩
  have h2kq_le : 2 * k * q ≤ n - m := Nat.mul_div_le (n - m) (2 * k)
  -- Deterministic sets and bijections from `M`
  set I_A : Finset (Fin n) := M.image Prod.fst
  set I_B : Finset (Fin n) := M.image Prod.snd
  set U_A : Finset (Fin n) := Finset.univ \ I_A
  set U_B : Finset (Fin n) := Finset.univ \ I_B
  have hIA_card : I_A.card = n - m := by
    have h1 : I_A.card = M.card := isPartialMatching_card_image_fst hM
    have h2 : M.card ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using isPartialMatching_card_le_left hM
    omega
  have hIB_card : I_B.card = n - m := by
    have h1 : I_B.card = M.card := by
      have hs := isPartialMatching_card_image_fst (isPartialMatching_swap hM)
      have himg : (M.image Prod.swap).image Prod.fst = I_B := by
        ext j; simp [I_B, Prod.exists]
      rw [himg, Finset.card_image_of_injective M Prod.swap_injective] at hs
      exact hs
    have h2 : M.card ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using isPartialMatching_card_le_left hM
    omega
  have hUA_card : U_A.card = m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIA_card]
    omega
  have hUB_card : U_B.card = m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIB_card]
    omega
  classical
  let φ : Fin n → Fin n := fun i ↦
    if h : ∃ j : Fin n, (i, j) ∈ M then h.choose else i
  have hφ_mem : ∀ i ∈ I_A, (i, φ i) ∈ M := fun i hi ↦ by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hi
    have hex : ∃ j, (a, j) ∈ M := ⟨b, hab⟩
    simpa only [φ, dite_eq_left hex] using hex.choose_spec
  have hφ_inj : Set.InjOn φ I_A := fun x hx y hy hxy ↦
    (Prod.mk.inj (hM.2.2 (x, φ x) (hφ_mem x hx) (y, φ y) (hφ_mem y hy) hxy)).1
  let eUA : Fin m ≃ {x : Fin n // x ∈ U_A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUA_card])).symm
  let eUB : Fin m ≃ {x : Fin n // x ∈ U_B} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUB_card])).symm
  let eIA : Fin (n - m) ≃ {x : Fin n // x ∈ I_A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIA_card])).symm
  let uA : Fin m → Fin n := fun t ↦ (eUA t).1
  let uB : Fin m → Fin n := fun t ↦ (eUB t).1
  have huA_inj : Function.Injective uA := fun t₁ t₂ h ↦ eUA.injective (Subtype.ext h)
  have huB_inj : Function.Injective uB := fun t₁ t₂ h ↦ eUB.injective (Subtype.ext h)
  have huA_img : Finset.univ.image uA = U_A := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, uA]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (eUA t).2, fun hx ↦ ⟨eUA.symm ⟨x, hx⟩, by simp⟩⟩
  have huB_img : Finset.univ.image uB = U_B := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, uB]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (eUB t).2, fun hx ↦ ⟨eUB.symm ⟨x, hx⟩, by simp⟩⟩
  let blkP : Fin k → Finset (Fin n) := fun r ↦
    (Finset.univ : Finset (Fin q)).image fun s ↦
      (eIA ⟨r.val * q + s.val, by
        calc r.val * q + s.val < r.val * q + q := Nat.add_lt_add_left s.isLt _
          _ = (r.val + 1) * q := by ring
          _ ≤ k * q := Nat.mul_le_mul_right q r.isLt
          _ ≤ 2 * k * q := by
              calc k * q = 1 * (k * q) := by ring
                _ ≤ 2 * (k * q) := Nat.mul_le_mul_right (k * q) (by omega)
                _ = 2 * k * q := by ring
          _ ≤ n - m := h2kq_le⟩).1
  let blkQ : Fin k → Finset (Fin n) := fun r ↦
    (Finset.univ : Finset (Fin q)).image fun s ↦
      (eIA ⟨(k + r.val) * q + s.val, by
        calc (k + r.val) * q + s.val < (k + r.val) * q + q := Nat.add_lt_add_left s.isLt _
          _ = (k + r.val + 1) * q := by ring
          _ ≤ (2 * k) * q := Nat.mul_le_mul_right q (by omega)
          _ ≤ n - m := h2kq_le⟩).1
  have hblkP_sub : ∀ r, blkP r ⊆ I_A := fun r x hx ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx; exact (eIA _).2
  have hblkQ_sub : ∀ r, blkQ r ⊆ I_A := fun r x hx ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx; exact (eIA _).2
  have hblkP_card : ∀ r, (blkP r).card = q := fun r ↦ by
    rw [Finset.card_image_of_injective _ (fun s₁ s₂ h ↦ by
      have h1 := congrArg Fin.val (eIA.injective (Subtype.ext h))
      dsimp only at h1; exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
  have hblkQ_card : ∀ r, (blkQ r).card = q := fun r ↦ by
    rw [Finset.card_image_of_injective _ (fun s₁ s₂ h ↦ by
      have h1 := congrArg Fin.val (eIA.injective (Subtype.ext h))
      dsimp only at h1; exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
  have hblkP_disj : Pairwise (Function.onFun Disjoint blkP) := fun r₁ r₂ hne ↦
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨s₂, _, hs₂⟩ := Finset.mem_image.mp h2
      have h1 := congrArg Fin.val (eIA.injective (Subtype.ext hs₂))
      dsimp only at h1
      have : r₁.val = r₂.val := by
        by_contra hrv
        rcases lt_or_gt_of_ne hrv with hlt | hgt
        · have : r₁.val * q + s₁.val < r₂.val * q + s₂.val := by
            calc r₁.val * q + s₁.val < r₁.val * q + q := Nat.add_lt_add_left s₁.isLt _
              _ = (r₁.val + 1) * q := by ring
              _ ≤ r₂.val * q := Nat.mul_le_mul_right q hlt
              _ ≤ r₂.val * q + s₂.val := Nat.le_add_right _ _
          omega
        · have : r₂.val * q + s₂.val < r₁.val * q + s₁.val := by
            calc r₂.val * q + s₂.val < r₂.val * q + q := Nat.add_lt_add_left s₂.isLt _
              _ = (r₂.val + 1) * q := by ring
              _ ≤ r₁.val * q := Nat.mul_le_mul_right q hgt
              _ ≤ r₁.val * q + s₁.val := Nat.le_add_right _ _
          omega
      exact hne (Fin.ext this)
  have hblkQ_disj : Pairwise (Function.onFun Disjoint blkQ) := fun r₁ r₂ hne ↦
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨s₂, _, hs₂⟩ := Finset.mem_image.mp h2
      have h1 := congrArg Fin.val (eIA.injective (Subtype.ext hs₂))
      dsimp only at h1
      have : r₁.val = r₂.val := by
        by_contra hrv
        rcases lt_or_gt_of_ne hrv with hlt | hgt
        · have : (k + r₁.val) * q + s₁.val < (k + r₂.val) * q + s₂.val := by
            calc (k + r₁.val) * q + s₁.val < (k + r₁.val) * q + q :=
                  Nat.add_lt_add_left s₁.isLt _
              _ = (k + r₁.val + 1) * q := by ring
              _ ≤ (k + r₂.val) * q := Nat.mul_le_mul_right q (by omega)
              _ ≤ (k + r₂.val) * q + s₂.val := Nat.le_add_right _ _
          omega
        · have : (k + r₂.val) * q + s₂.val < (k + r₁.val) * q + s₁.val := by
            calc (k + r₂.val) * q + s₂.val < (k + r₂.val) * q + q :=
                  Nat.add_lt_add_left s₂.isLt _
              _ = (k + r₂.val + 1) * q := by ring
              _ ≤ (k + r₁.val) * q := Nat.mul_le_mul_right q (by omega)
              _ ≤ (k + r₁.val) * q + s₁.val := Nat.le_add_right _ _
          omega
      exact hne (Fin.ext this)
  have hblkPQ_disj : ∀ r₁ r₂, Disjoint (blkP r₁) (blkQ r₂) := fun r₁ r₂ ↦
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨s₂, _, hs₂⟩ := Finset.mem_image.mp h2
      have h1 := congrArg Fin.val (eIA.injective (Subtype.ext hs₂))
      dsimp only at h1
      have : r₁.val * q + s₁.val < (k + r₂.val) * q + s₂.val := by
        calc r₁.val * q + s₁.val < r₁.val * q + q := Nat.add_lt_add_left s₁.isLt _
          _ = (r₁.val + 1) * q := by ring
          _ ≤ (k + r₂.val) * q := Nat.mul_le_mul_right q (by omega)
          _ ≤ (k + r₂.val) * q + s₂.val := Nat.le_add_right _ _
      omega
  -- Stage 2 greedy maps on `Z₂`
  let fAof : (Fin n → Fin n → ℝ) → Fin N → Fin n := fun Z₂ u ↦
    greedyPick uA φ (blkP (finProdFinEquiv.symm u).1) Z₂ (finProdFinEquiv.symm u).2
  let fBof : (Fin n → Fin n → ℝ) → Fin N → Fin n := fun Z₂ v ↦
    greedyPick uB id (blkQ (finProdFinEquiv.symm v).1) (fun i j ↦ Z₂ j i)
      (finProdFinEquiv.symm v).2
  have hfA_prop : ∀ Z₂, Function.Injective (fAof Z₂) ∧ ∀ u, fAof Z₂ u ∈ I_A := fun Z₂ ↦ by
    refine ⟨fun u₁ u₂ h ↦ ?_,
      fun u ↦ hblkP_sub _ (greedyPick_mem _ _ _ _ (by rw [hblkP_card]; omega) _)⟩
    set p₁ := finProdFinEquiv.symm u₁
    set p₂ := finProdFinEquiv.symm u₂
    have hm1 : fAof Z₂ u₁ ∈ blkP p₁.1 :=
      greedyPick_mem _ _ _ _ (by rw [hblkP_card]; omega) p₁.2
    have hm2 : fAof Z₂ u₂ ∈ blkP p₂.1 :=
      greedyPick_mem _ _ _ _ (by rw [hblkP_card]; omega) p₂.2
    have hr : p₁.1 = p₂.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hblkP_disj hne) hm1 (h ▸ hm2)
    have ht : p₁.2 = p₂.2 := by
      apply greedyPick_injective uA φ (blkP p₁.1) Z₂ (by rw [hblkP_card]; omega)
      simpa only [fAof, p₁, p₂, ← hr] using h
    exact finProdFinEquiv.symm.injective (Prod.ext hr ht)
  have hfB_prop : ∀ Z₂, Function.Injective (fBof Z₂) ∧ ∀ v, fBof Z₂ v ∈ I_A := fun Z₂ ↦ by
    refine ⟨fun v₁ v₂ h ↦ ?_,
      fun v ↦ hblkQ_sub _ (greedyPick_mem _ _ _ _ (by rw [hblkQ_card]; omega) _)⟩
    set p₁ := finProdFinEquiv.symm v₁
    set p₂ := finProdFinEquiv.symm v₂
    have hm1 : fBof Z₂ v₁ ∈ blkQ p₁.1 :=
      greedyPick_mem _ _ _ _ (by rw [hblkQ_card]; omega) p₁.2
    have hm2 : fBof Z₂ v₂ ∈ blkQ p₂.1 :=
      greedyPick_mem _ _ _ _ (by rw [hblkQ_card]; omega) p₂.2
    have hr : p₁.1 = p₂.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hblkQ_disj hne) hm1 (h ▸ hm2)
    have ht : p₁.2 = p₂.2 := by
      apply greedyPick_injective uB id (blkQ p₁.1) (fun i j ↦ Z₂ j i)
        (by rw [hblkQ_card]; omega)
      simpa only [fBof, p₁, p₂, ← hr] using h
    exact finProdFinEquiv.symm.injective (Prod.ext hr ht)
  have hfAB_disj : ∀ Z₂ u v, fAof Z₂ u ≠ fBof Z₂ v := fun Z₂ u v h ↦ by
    have hm1 : fAof Z₂ u ∈ blkP (finProdFinEquiv.symm u).1 :=
      greedyPick_mem _ _ _ _ (by rw [hblkP_card]; exact h8kqm.2.le) _
    have hm2 : fBof Z₂ v ∈ blkQ (finProdFinEquiv.symm v).1 :=
      greedyPick_mem _ _ _ _ (by rw [hblkQ_card]; exact h8kqm.2.le) _
    exact Finset.disjoint_left.mp (hblkPQ_disj _ _) hm1 (h ▸ hm2)
  -- Stage 2 cost functional `G2 Z₂` and bad event `Bad₂`
  let G2 : (Fin n → Fin n → ℝ) → ℝ := fun Z₂ ↦
    (c₂ / ((k : ℝ) * (n : ℝ) ^ (1 - 1 / d))) *
      ((∑ u : Fin N, Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fAof Z₂ u))) +
       (∑ v : Fin N, Z₂ (fBof Z₂ v) (uB (finProdFinEquiv.symm v).2)))
  let P2 := weibullMatrixMeasure d n
  let _ : IsProbabilityMeasure P2 := isProbabilityMeasure_weibullMatrixMeasure hd_pos n
  let _ : IsProbabilityMeasure (P2.prod P2) := inferInstance
  set τ : ℝ := δ₀ / c₂
  have hτ_pos : 0 < τ := div_pos hδ₀ hc₂_pos
  have hG2_exp : Integrable G2 P2 ∧ ∫ Z₂, G2 Z₂ ∂P2 ≤ 64 * c₂ * Real.sqrt η := by
    have hA_rt : ∀ (r : Fin k) (t : Fin m),
        Integrable (fun Z₂ ↦ Z₂ (uA t) (φ (greedyPick uA φ (blkP r) Z₂ t))) P2 ∧
        ∫ Z₂, Z₂ (uA t) (φ (greedyPick uA φ (blkP r) Z₂ t)) ∂P2 ≤
          2 * ((q - m : ℕ) : ℝ) ^ (-(1 / d)) := fun r t ↦ by
      have hb := greedyPick_weight_bounds hd (by rw [hblkP_card]; exact h8kqm.2)
        huA_inj (hφ_inj.mono (hblkP_sub r)) t
      rw [hblkP_card] at hb
      exact ⟨hb.1, hb.2.1⟩
    have hB_rt : ∀ (r : Fin k) (t : Fin m),
        Integrable (fun Z₂ ↦
          Z₂ (greedyPick uB id (blkQ r) (fun i j ↦ Z₂ j i) t) (uB t)) P2 ∧
        ∫ Z₂, Z₂ (greedyPick uB id (blkQ r) (fun i j ↦ Z₂ j i) t) (uB t) ∂P2 ≤
          2 * ((q - m : ℕ) : ℝ) ^ (-(1 / d)) := fun r t ↦ by
      have hb := greedyPick_weight_bounds hd (by rw [hblkQ_card]; exact h8kqm.2)
        huB_inj (Set.injOn_id (blkQ r : Set (Fin n))) t
      rw [hblkQ_card] at hb
      have htr := measurePreserving_transpose_weibullMatrixMeasure hd_pos n
      refine ⟨htr.integrable_comp_of_integrable hb.1, ?_⟩
      have hmap_eq := htr.map_eq
      have heq := integral_map htr.measurable.aemeasurable
        (f := fun Z : Fin n → Fin n → ℝ ↦ Z (uB t) (id (greedyPick uB id (blkQ r) Z t)))
        (by rw [hmap_eq]; exact hb.1.aestronglyMeasurable)
      rw [hmap_eq] at heq
      exact heq.symm.le.trans hb.2.1
    have hsumA_int : Integrable (fun Z₂ ↦ ∑ u : Fin N,
        Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fAof Z₂ u))) P2 :=
      integrable_finsetSum Finset.univ fun u _ ↦ hA_rt _ _ |>.1
    have hsumB_int : Integrable (fun Z₂ ↦ ∑ v : Fin N,
        Z₂ (fBof Z₂ v) (uB (finProdFinEquiv.symm v).2)) P2 :=
      integrable_finsetSum Finset.univ fun v _ ↦ hB_rt _ _ |>.1
    refine ⟨(hsumA_int.add hsumB_int).const_mul _, ?_⟩
    rw [integral_const_mul, integral_add hsumA_int hsumB_int,
      integral_finsetSum Finset.univ fun u _ ↦ (hA_rt _ _).1,
      integral_finsetSum Finset.univ fun v _ ↦ (hB_rt _ _).1]
    have hsum_le :
        (∑ u : Fin N, ∫ Z₂, Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fAof Z₂ u)) ∂P2) +
        (∑ v : Fin N, ∫ Z₂, Z₂ (fBof Z₂ v) (uB (finProdFinEquiv.symm v).2) ∂P2) ≤
        4 * (k : ℝ) * (m : ℝ) * ((q - m : ℕ) : ℝ) ^ (-(1 / d)) := by
      have h1 :
          ∑ u : Fin N, ∫ Z₂, Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fAof Z₂ u)) ∂P2 ≤
          (N : ℝ) * (2 * ((q - m : ℕ) : ℝ) ^ (-(1 / d))) := by
        refine (Finset.sum_le_sum fun u _ ↦ (hA_rt _ _).2).trans_eq ?_
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have h2 :
          ∑ v : Fin N, ∫ Z₂, Z₂ (fBof Z₂ v) (uB (finProdFinEquiv.symm v).2) ∂P2 ≤
          (N : ℝ) * (2 * ((q - m : ℕ) : ℝ) ^ (-(1 / d))) := by
        refine (Finset.sum_le_sum fun v _ ↦ (hB_rt _ _).2).trans_eq ?_
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hNcast : (N : ℝ) = (k : ℝ) * (m : ℝ) := Nat.cast_mul k m
      rw [hNcast] at h1 h2
      linarith
    have hqm_pos : (0 : ℝ) < ((q - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqm_ge : (n : ℝ) / (8 * (k : ℝ)) ≤ ((q - m : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : (n : ℝ) ≤ 8 * (k : ℝ) * ((q - m : ℕ) : ℝ) := by exact_mod_cast h8kqm.1
      linarith
    have hqm_rpow : ((q - m : ℕ) : ℝ) ^ (-(1 / d)) ≤
        (8 * (k : ℝ)) * (n : ℝ) ^ (-(1 / d)) := by
      have h1 : ((q - m : ℕ) : ℝ) ^ (-(1 / d)) ≤ ((n : ℝ) / (8 * (k : ℝ))) ^ (-(1 / d)) :=
        rpow_le_rpow_of_nonpos (by positivity) hqm_ge (neg_nonpos.mpr (by positivity))
      have h2 : ((n : ℝ) / (8 * (k : ℝ))) ^ (-(1 / d)) =
          (8 * (k : ℝ)) ^ (1 / d) * (n : ℝ) ^ (-(1 / d)) := by
        rw [div_rpow hn_pos_r.le (by positivity), rpow_neg hn_pos_r.le, rpow_neg (by positivity),
          div_inv_eq_mul, mul_comm]
      have h3 : (8 * (k : ℝ)) ^ (1 / d) ≤ 8 * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        have h8k1 : (1 : ℝ) ≤ 8 * (k : ℝ) := by linarith
        have h1d : 1 / d ≤ 1 := (div_le_one hd_pos).mpr hd
        calc (8 * (k : ℝ)) ^ (1 / d) ≤ (8 * (k : ℝ)) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le h8k1 h1d
          _ = 8 * (k : ℝ) := rpow_one _
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right h3 (rpow_nonneg hn_pos_r.le _)))
    have hmk_div : (m : ℝ) * (k : ℝ) / (n : ℝ) ≤ 2 * Real.sqrt η := by
      have hsq : ((m : ℝ) * (k : ℝ) / (n : ℝ)) ^ 2 ≤ (2 * Real.sqrt η) ^ 2 := by
        have hmkk_r : 100 * ((m : ℝ) * (k : ℝ) * (k : ℝ)) ≤ 121 * (n : ℝ) := by
          exact_mod_cast hmkk_le
        have hmkk2 : (m : ℝ) * (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
          have : (m : ℝ) * (k : ℝ) ^ 2 = (m : ℝ) * (k : ℝ) * (k : ℝ) := by ring
          linarith
        have hrhs : (2 * Real.sqrt η) ^ 2 = 4 * η := by
          rw [mul_pow, Real.sq_sqrt hη_pos.le]; norm_num
        rw [hrhs, div_pow, div_le_iff₀ (sq_pos_of_pos hn_pos_r)]
        calc ((m : ℝ) * (k : ℝ)) ^ 2 = (m : ℝ) * ((m : ℝ) * (k : ℝ) ^ 2) := by ring
          _ ≤ (η * (n : ℝ)) * (2 * (n : ℝ)) :=
              mul_le_mul hm_le hmkk2 (by positivity) (by positivity)
          _ ≤ 4 * η * (n : ℝ) ^ 2 := by
              have : 0 ≤ η * (n : ℝ) ^ 2 := by positivity
              linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hpow_n : (n : ℝ) ^ (-(1 / d)) / (n : ℝ) ^ (1 - 1 / d) = 1 / (n : ℝ) := by
      rw [← rpow_sub hn_pos_r]
      have hexp : -(1 / d) - (1 - 1 / d) = -1 := by ring
      rw [hexp, rpow_neg_one, one_div]
    calc (c₂ / ((k : ℝ) * (n : ℝ) ^ (1 - 1 / d))) *
          ((∑ u : Fin N, ∫ Z₂, Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fAof Z₂ u)) ∂P2) +
           (∑ v : Fin N, ∫ Z₂, Z₂ (fBof Z₂ v) (uB (finProdFinEquiv.symm v).2) ∂P2))
        ≤ (c₂ / ((k : ℝ) * (n : ℝ) ^ (1 - 1 / d))) *
            (4 * (k : ℝ) * (m : ℝ) * ((q - m : ℕ) : ℝ) ^ (-(1 / d))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (c₂ / ((k : ℝ) * (n : ℝ) ^ (1 - 1 / d))) *
            (4 * (k : ℝ) * (m : ℝ) * ((8 * (k : ℝ)) * (n : ℝ) ^ (-(1 / d)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hqm_rpow (by positivity)) (by positivity)
      _ = 32 * c₂ * ((m : ℝ) * (k : ℝ) / (n : ℝ)) := by
          have hn1d_ne : (n : ℝ) ^ (1 - 1 / d) ≠ 0 := (rpow_pos_of_pos hn_pos_r _).ne'
          calc (c₂ / ((k : ℝ) * (n : ℝ) ^ (1 - 1 / d))) *
                (4 * (k : ℝ) * (m : ℝ) * ((8 * (k : ℝ)) * (n : ℝ) ^ (-(1 / d))))
              = 32 * c₂ * ((m : ℝ) * (k : ℝ)) *
                  ((n : ℝ) ^ (-(1 / d)) / (n : ℝ) ^ (1 - 1 / d)) := by
                field_simp [hk_pos_r.ne', hn1d_ne]; ring
            _ = 32 * c₂ * ((m : ℝ) * (k : ℝ) / (n : ℝ)) := by
                rw [hpow_n]; ring
      _ ≤ 32 * c₂ * (2 * Real.sqrt η) :=
          mul_le_mul_of_nonneg_left hmk_div (by positivity)
      _ = 64 * c₂ * Real.sqrt η := by ring
  set Bad2_cost : Set (Fin n → Fin n → ℝ) := {Z₂ | ε / 4 ≤ G2 Z₂}
  set Bad2_edge : Set (Fin n → Fin n → ℝ) :=
    (⋃ u : Fin N, {Z₂ | τ < Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fAof Z₂ u))}) ∪
    (⋃ v : Fin N, {Z₂ | τ < Z₂ (fBof Z₂ v) (uB (finProdFinEquiv.symm v).2)})
  set Bad2_pos : Set (Fin n → Fin n → ℝ) := {Z₂ | ¬ ∀ i j, 0 ≤ Z₂ i j}
  set Bad2 : Set (Fin n → Fin n → ℝ) := Bad2_cost ∪ Bad2_edge ∪ Bad2_pos
  have hP_pos2 : P2.real Bad2_pos = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_nonneg_weibullMatrixMeasure hd_pos n), ENNReal.toReal_zero]
  have hP_cost2 : P2.real Bad2_cost ≤ α / 4 := by
    have hnn : 0 ≤ᵐ[P2] G2 :=
      (ae_nonneg_weibullMatrixMeasure hd_pos n).mono fun Z₂ hZ₂ ↦
        mul_nonneg (by positivity)
          (add_nonneg (Finset.sum_nonneg fun _ _ ↦ hZ₂ _ _)
            (Finset.sum_nonneg fun _ _ ↦ hZ₂ _ _))
    have hmk := mul_meas_ge_le_integral_of_nonneg hnn hG2_exp.1 (ε / 4)
    have hdiv : P2.real Bad2_cost ≤ 64 * c₂ * Real.sqrt η / (ε / 4) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hmk.trans hG2_exp.2
    refine hdiv.trans (by
      have heq : 64 * c₂ * Real.sqrt η / (ε / 4) = 256 * c₂ * Real.sqrt η / ε := by ring
      rw [heq]; exact hη_markov)
  have hP_edge2 : P2.real Bad2_edge ≤ α / 8 := by
    have hqm_sqrt : Real.sqrt (n : ℝ) / 16 ≤ ((q - m : ℕ) : ℝ) := by
      have hk_sq : (k : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : (k : ℝ) ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos_r.le]
          have h2 : (m : ℝ) * (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
            have h3 : 100 * ((m : ℝ) * (k : ℝ) * (k : ℝ)) ≤ 121 * (n : ℝ) := by
              exact_mod_cast hmkk_le
            have h4 : (m : ℝ) * (k : ℝ) ^ 2 = (m : ℝ) * (k : ℝ) * (k : ℝ) := by ring
            linarith
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          have hk2_le : (k : ℝ) ^ 2 ≤ (m : ℝ) * (k : ℝ) ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) hm1
          linarith
        exact le_of_sq_le_sq h1 (by positivity)
      have h8r : (n : ℝ) ≤ 8 * (k : ℝ) * ((q - m : ℕ) : ℝ) := by exact_mod_cast h8kqm.1
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos_r
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hn_pos_r.le
      have hprod : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ≤
          (16 * Real.sqrt (n : ℝ)) * ((q - m : ℕ) : ℝ) := by
        calc Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := hsqn
          _ ≤ 8 * (k : ℝ) * ((q - m : ℕ) : ℝ) := h8r
          _ ≤ 8 * (2 * Real.sqrt (n : ℝ)) * ((q - m : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          _ = (16 * Real.sqrt (n : ℝ)) * ((q - m : ℕ) : ℝ) := by ring
      have hcancel : Real.sqrt (n : ℝ) ≤ 16 * ((q - m : ℕ) : ℝ) := by
        have hmul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ≤
            Real.sqrt (n : ℝ) * (16 * ((q - m : ℕ) : ℝ)) := by linarith
        exact le_of_mul_le_mul_left hmul hsqrt_pos
      linarith
    have hexp_le : exp (-((q - m : ℕ) : ℝ) * τ ^ d) ≤
        exp (-(Real.sqrt (n : ℝ) / 16) * τ ^ d) := by
      apply Real.exp_le_exp.mpr
      have hneg : -((q - m : ℕ) : ℝ) ≤ -(Real.sqrt (n : ℝ) / 16) := neg_le_neg hqm_sqrt
      exact mul_le_mul_of_nonneg_right hneg (rpow_nonneg hτ_pos.le d)
    have hA_tail : ∀ u : Fin N,
        P2.real {Z₂ | τ < Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fAof Z₂ u))} ≤
          exp (-(Real.sqrt (n : ℝ) / 16) * τ ^ d) := fun u ↦ by
      have hb := (greedyPick_weight_bounds hd (by rw [hblkP_card]; exact h8kqm.2)
        huA_inj (hφ_inj.mono (hblkP_sub (finProdFinEquiv.symm u).1))
        (finProdFinEquiv.symm u).2).2.2 τ hτ_pos
      rw [hblkP_card] at hb
      exact hb.trans hexp_le
    have hB_tail : ∀ v : Fin N,
        P2.real {Z₂ | τ < Z₂ (fBof Z₂ v) (uB (finProdFinEquiv.symm v).2)} ≤
          exp (-(Real.sqrt (n : ℝ) / 16) * τ ^ d) := fun v ↦ by
      have hb := (greedyPick_weight_bounds hd (by rw [hblkQ_card]; exact h8kqm.2)
        huB_inj (Set.injOn_id (blkQ (finProdFinEquiv.symm v).1 : Set (Fin n)))
        (finProdFinEquiv.symm v).2).2.2 τ hτ_pos
      rw [hblkQ_card] at hb
      have htr := measurePreserving_transpose_weibullMatrixMeasure hd_pos n
      have hmeas_b : MeasurableSet
          {Z : Fin n → Fin n → ℝ | τ < Z (uB (finProdFinEquiv.symm v).2)
            (id (greedyPick uB id (blkQ (finProdFinEquiv.symm v).1) Z
              (finProdFinEquiv.symm v).2))} := by
        have hdecomp : {Z : Fin n → Fin n → ℝ | τ < Z (uB (finProdFinEquiv.symm v).2)
            (id (greedyPick uB id (blkQ (finProdFinEquiv.symm v).1) Z
              (finProdFinEquiv.symm v).2))} =
            ⋃ x₀ : Fin n, {Z | greedyPick uB id (blkQ (finProdFinEquiv.symm v).1) Z
              (finProdFinEquiv.symm v).2 = x₀} ∩
              {Z | τ < Z (uB (finProdFinEquiv.symm v).2) x₀} := by
          ext Z; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, id_eq]
          exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨x₀, hx₀, h⟩ ↦ hx₀ ▸ h⟩
        rw [hdecomp]
        exact MeasurableSet.iUnion fun x₀ ↦
          (measurableSet_greedyPick_eq _ _ _ _ x₀).inter
            (measurableSet_lt measurable_const
              ((measurable_pi_apply x₀).comp (measurable_pi_apply _)))
      have hpre_eq : (fun (Z : Fin n → Fin n → ℝ) i j ↦ Z j i) ⁻¹' {Z : Fin n → Fin n → ℝ |
          τ < Z (uB (finProdFinEquiv.symm v).2)
            (id (greedyPick uB id (blkQ (finProdFinEquiv.symm v).1) Z
              (finProdFinEquiv.symm v).2))} =
          {Z₂ : Fin n → Fin n → ℝ | τ < Z₂ (fBof Z₂ v) (uB (finProdFinEquiv.symm v).2)} := rfl
      rw [measureReal_def, ← hpre_eq, htr.measure_preimage hmeas_b.nullMeasurableSet,
        ← measureReal_def]
      exact hb.trans hexp_le
    refine (measureReal_union_le _ _).trans ?_
    have hu1 : P2.real (⋃ u : Fin N,
        {Z₂ | τ < Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fAof Z₂ u))}) ≤
        (N : ℝ) * exp (-(Real.sqrt (n : ℝ) / 16) * τ ^ d) := by
      have h1 :
          (⋃ u : Fin N, {Z₂ : Fin n → Fin n → ℝ |
            τ < Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fAof Z₂ u))}) =
          ⋃ u ∈ (Finset.univ : Finset (Fin N)),
            {Z₂ : Fin n → Fin n → ℝ |
              τ < Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fAof Z₂ u))} := by simp
      rw [h1]
      refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
      refine (Finset.sum_le_sum fun u _ ↦ hA_tail u).trans_eq ?_
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hu2 : P2.real (⋃ v : Fin N,
        {Z₂ | τ < Z₂ (fBof Z₂ v) (uB (finProdFinEquiv.symm v).2)}) ≤
        (N : ℝ) * exp (-(Real.sqrt (n : ℝ) / 16) * τ ^ d) := by
      have h1 :
          (⋃ v : Fin N, {Z₂ : Fin n → Fin n → ℝ |
            τ < Z₂ (fBof Z₂ v) (uB (finProdFinEquiv.symm v).2)}) =
          ⋃ v ∈ (Finset.univ : Finset (Fin N)),
            {Z₂ : Fin n → Fin n → ℝ |
              τ < Z₂ (fBof Z₂ v) (uB (finProdFinEquiv.symm v).2)} := by simp
      rw [h1]
      refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
      refine (Finset.sum_le_sum fun v _ ↦ hB_tail v).trans_eq ?_
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hN_le_nr : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN_le_n
    have hexp_nn : 0 ≤ exp (-(Real.sqrt (n : ℝ) / 16) * τ ^ d) := (Real.exp_pos _).le
    have hle : (N : ℝ) * exp (-(Real.sqrt (n : ℝ) / 16) * τ ^ d) +
        (N : ℝ) * exp (-(Real.sqrt (n : ℝ) / 16) * τ ^ d) ≤
        2 * (n : ℝ) * exp (-(Real.sqrt (n : ℝ) / 16) * τ ^ d) := by
      have hmul := mul_le_mul_of_nonneg_right hN_le_nr hexp_nn
      linarith
    exact (add_le_add hu1 hu2).trans (hle.trans hN_edge2)
  -- Partition `Z₂` over finitely many pairs `(fA, fB)` for Stage 3 Walkup
  let pairIdx : Finset ((Fin N → Fin n) × (Fin N → Fin n)) :=
    Finset.univ.filter fun fg ↦
      Function.Injective fg.1 ∧ (∀ u, fg.1 u ∈ I_A) ∧
      Function.Injective fg.2 ∧ (∀ v, fg.2 v ∈ I_A) ∧
      ∀ u v, fg.1 u ≠ fg.2 v
  let F2 : ((Fin N → Fin n) × (Fin N → Fin n)) → Set (Fin n → Fin n → ℝ) :=
    fun fg ↦ {Z₂ | fAof Z₂ = fg.1 ∧ fBof Z₂ = fg.2}
  have hF2_meas : ∀ fg, MeasurableSet (F2 fg) := fun fg ↦ by
    have heq : F2 fg = (⋂ u : Fin N, {Z₂ | fAof Z₂ u = fg.1 u}) ∩
        (⋂ v : Fin N, {Z₂ | fBof Z₂ v = fg.2 v}) := by
      ext Z₂; simp [F2, funext_iff]
    rw [heq]
    refine (MeasurableSet.iInter fun u ↦ measurableSet_greedyPick_eq _ _ _ _ _).inter
      (MeasurableSet.iInter fun v ↦ ?_)
    have htr_m : Measurable (fun (Z : Fin n → Fin n → ℝ) i j ↦ Z j i) :=
      (measurePreserving_transpose_weibullMatrixMeasure hd_pos n).measurable
    exact htr_m (measurableSet_greedyPick_eq _ _ _ _ _)
  have hF2_disj : Pairwise (Function.onFun Disjoint F2) := fun fg₁ fg₂ hne ↦
    Set.disjoint_left.mpr fun Z₂ h1 h2 ↦
      hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  let BadW : Set (Fin N → Fin N → ℝ) :=
    {W | ¬ ∃ eW : Equiv.Perm (Fin N),
      (∀ u, W u (eW u) ≤ (48 * Real.log (N : ℝ) / (N : ℝ)) ^ (1 / d)) ∧
      matchingCost W eW ≤ C_cost * (N : ℝ) ^ (1 - 1 / d)}
  have hBadW_meas : MeasurableSet BadW := by
    have heq : BadW = (⋃ eW : Equiv.Perm (Fin N),
        (⋂ u : Fin N, {W : Fin N → Fin N → ℝ |
          W u (eW u) ≤ (48 * Real.log (N : ℝ) / (N : ℝ)) ^ (1 / d)}) ∩
        {W : Fin N → Fin N → ℝ |
          matchingCost W eW ≤ C_cost * (N : ℝ) ^ (1 - 1 / d)})ᶜ := by
      ext W
      simp only [BadW, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_iInter]
    rw [heq]
    refine (MeasurableSet.iUnion fun eW ↦ (MeasurableSet.iInter fun u ↦ ?_).inter ?_).compl
    · exact measurableSet_le ((measurable_pi_apply (eW u)).comp (measurable_pi_apply u))
        measurable_const
    · exact measurableSet_le (Finset.measurable_sum Finset.univ fun u _ ↦
        (measurable_pi_apply (eW u)).comp (measurable_pi_apply u)) measurable_const
  let Bad3 : ((Fin N → Fin n) × (Fin N → Fin n)) → Set (Fin n → Fin n → ℝ) :=
    fun fg ↦ (fun Z₃ u v ↦ Z₃ (fg.1 u) (φ (fg.2 v))) ⁻¹' BadW ∪
      {Z₃ | ¬ ∀ i j, 0 ≤ Z₃ i j}
  have hP_bad3 : ∀ fg ∈ pairIdx, P2.real (Bad3 fg) ≤ α / 4 := fun fg hfg ↦ by
    have hp := (Finset.mem_filter.mp hfg).2
    have hφg_inj : Function.Injective (fun v ↦ φ (fg.2 v)) := fun v₁ v₂ h ↦
      hp.2.2.1 (hφ_inj (hp.2.2.2.1 v₁) (hp.2.2.2.1 v₂) h)
    have hmp_sub := measurePreserving_submatrix_weibull hd_pos hp.1 hφg_inj
    have h1 : P2.real ((fun Z₃ u v ↦ Z₃ (fg.1 u) (φ (fg.2 v))) ⁻¹' BadW) < α / 4 := by
      rw [measureReal_def, hmp_sub.measure_preimage hBadW_meas.nullMeasurableSet,
        ← measureReal_def]
      exact hWalkup N hN_ge_N0
    refine (measureReal_union_le _ _).trans ?_
    rw [hP_pos2, add_zero]
    exact h1.le
  -- Cover the target bad set on `(Z₂, Z₃)` by `(Bad2 ×ˢ univ) ∪ ⋃ fg, (F2 fg ×ˢ Bad3 fg)`
  have hcover : {p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) |
        ¬ ∃ σ : Equiv.Perm (Fin n),
          (∀ i, split3 d ρ n (Z₁, p) i (σ i) ≤ δ₀) ∧
          matchingCost (split3 d ρ n (Z₁, p)) σ / (n : ℝ) ^ (1 - 1 / d) <
            wastlundLimitVal d + ε} ⊆
      (Bad2 ×ˢ Set.univ) ∪ ⋃ fg ∈ pairIdx, (F2 fg ×ˢ Bad3 fg) := by
    rintro ⟨Z₂, Z₃⟩ hbad
    by_contra hnot
    simp only [mem_union, not_or, mem_prod, mem_univ, and_true, mem_iUnion, not_exists] at hnot
    obtain ⟨hnot2, hnot3⟩ := hnot
    simp only [Bad2, Bad2_cost, Bad2_edge, Bad2_pos, mem_union, not_or, mem_iUnion, not_exists,
      mem_ofPred_eq, not_le, not_lt, not_not] at hnot2
    obtain ⟨⟨hcost2, hedge2A, hedge2B⟩, hZ₂_nn⟩ := hnot2
    let fg : (Fin N → Fin n) × (Fin N → Fin n) := (fAof Z₂, fBof Z₂)
    have hfg_mem : fg ∈ pairIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hfA_prop Z₂).1, (hfA_prop Z₂).2, (hfB_prop Z₂).1, (hfB_prop Z₂).2, hfAB_disj Z₂⟩
    have hnot_fg := hnot3 fg hfg_mem
    have hZ₃_good : Z₃ ∉ Bad3 fg := fun h ↦ hnot_fg ⟨⟨rfl, rfl⟩, h⟩
    simp only [Bad3, BadW, mem_union, not_or, mem_preimage, mem_ofPred_eq, not_not] at hZ₃_good
    obtain ⟨⟨eW, heW_edge, heW_cost⟩, hZ₃_nn⟩ := hZ₃_good
    set Y := split3 d ρ n (Z₁, (Z₂, Z₃))
    have hY_nn : ∀ i j, 0 ≤ Y i j := fun i j ↦ by
      dsimp only [Y]; rw [split3_apply]
      exact le_min (mul_nonneg (rpow_nonneg (by linarith) _) (hZ₁_nn i j))
        (le_min (mul_nonneg hc₂_pos.le (hZ₂_nn i j)) (mul_nonneg hc₂_pos.le (hZ₃_nn i j)))
    have hY_le1 : ∀ i j, Y i j ≤ (1 - 2 * ρ) ^ (-(1 / d)) * Z₁ i j := fun i j ↦ by
      dsimp only [Y]; rw [split3_apply]; exact min_le_left _ _
    have hY_le2 : ∀ i j, Y i j ≤ c₂ * Z₂ i j := fun i j ↦ by
      dsimp only [Y]; rw [split3_apply]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hY_le3 : ∀ i j, Y i j ≤ c₂ * Z₃ i j := fun i j ↦ by
      dsimp only [Y]; rw [split3_apply]; exact (min_le_right _ _).trans (min_le_right _ _)
    have hM_e : ∀ e ∈ M, Y e.1 e.2 ≤ δ₀ := fun e he ↦
      (hY_le1 e.1 e.2).trans (hZ₁_edge e he)
    have hgA_e : ∀ u, Y (uA (finProdFinEquiv.symm u).2) (φ (fg.1 u)) ≤ δ₀ := fun u ↦ by
      refine (hY_le2 _ _).trans ?_
      have := mul_le_mul_of_nonneg_left (hedge2A u) hc₂_pos.le
      rwa [mul_div_cancel₀ δ₀ hc₂_pos.ne'] at this
    have hgB_e : ∀ v, Y (fg.2 v) (uB (finProdFinEquiv.symm v).2) ≤ δ₀ := fun v ↦ by
      refine (hY_le2 _ _).trans ?_
      have := mul_le_mul_of_nonneg_left (hedge2B v) hc₂_pos.le
      rwa [mul_div_cancel₀ δ₀ hc₂_pos.ne'] at this
    have hW_e : ∀ u, Y (fg.1 u) (φ (fg.2 (eW u))) ≤ δ₀ := fun u ↦
      (hY_le3 _ _).trans
        ((mul_le_mul_of_nonneg_left (heW_edge u) hc₂_pos.le).trans
          (hN_edge3 N hN_ge_sqrt hN_ge_20))
    obtain ⟨σ, hσ_edge, hσ_cost⟩ :=
      exists_perm_of_partialMatching_and_gadgets hm_pos hk_pos hM
        hφ_mem huA_inj huA_img huB_inj huB_img (hfA_prop Z₂).1 (hfA_prop Z₂).2
        (hfB_prop Z₂).1 (hfB_prop Z₂).2 (hfAB_disj Z₂) eW hY_nn hM_e hgA_e hW_e hgB_e
    have hcost_lt : matchingCost Y σ / (n : ℝ) ^ (1 - 1 / d) < wastlundLimitVal d + ε := by
      have hn1d_pos : 0 < (n : ℝ) ^ (1 - 1 / d) := rpow_pos_of_pos hn_pos_r _
      have h1 : (∑ e ∈ M, Y e.1 e.2) / (n : ℝ) ^ (1 - 1 / d) <
          wastlundLimitVal d + ε / 2 := by
        have hle : ∑ e ∈ M, Y e.1 e.2 ≤
            (1 - 2 * ρ) ^ (-(1 / d)) * ∑ e ∈ M, Z₁ e.1 e.2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun e _ ↦ hY_le1 e.1 e.2
        exact (div_le_div_of_nonneg_right hle hn1d_pos.le).trans_lt hZ₁_cost
      have h2 : (1 / (k : ℝ)) *
          ((∑ u : Fin N, Y (uA (finProdFinEquiv.symm u).2) (φ (fg.1 u))) +
           (∑ v : Fin N, Y (fg.2 v) (uB (finProdFinEquiv.symm v).2))) /
          (n : ℝ) ^ (1 - 1 / d) < ε / 4 := by
        have hleA : ∑ u : Fin N, Y (uA (finProdFinEquiv.symm u).2) (φ (fg.1 u)) ≤
            c₂ * ∑ u : Fin N, Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fg.1 u)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ ↦ hY_le2 _ _
        have hleB : ∑ v : Fin N, Y (fg.2 v) (uB (finProdFinEquiv.symm v).2) ≤
            c₂ * ∑ v : Fin N, Z₂ (fg.2 v) (uB (finProdFinEquiv.symm v).2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun v _ ↦ hY_le2 _ _
        have hle2 : (1 / (k : ℝ)) *
            ((∑ u : Fin N, Y (uA (finProdFinEquiv.symm u).2) (φ (fg.1 u))) +
             (∑ v : Fin N, Y (fg.2 v) (uB (finProdFinEquiv.symm v).2))) /
            (n : ℝ) ^ (1 - 1 / d) ≤ G2 Z₂ := by
          have : (1 / (k : ℝ)) *
              (c₂ * (∑ u : Fin N, Z₂ (uA (finProdFinEquiv.symm u).2) (φ (fg.1 u))) +
               c₂ * (∑ v : Fin N, Z₂ (fg.2 v) (uB (finProdFinEquiv.symm v).2))) /
              (n : ℝ) ^ (1 - 1 / d) = G2 Z₂ := by
            dsimp only [G2, fg]; ring
          rw [← this]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add hleA hleB) (by positivity)) hn1d_pos.le
        exact hle2.trans_lt hcost2
      have h3 : (1 / (k : ℝ)) * (∑ u : Fin N, Y (fg.1 u) (φ (fg.2 (eW u)))) /
          (n : ℝ) ^ (1 - 1 / d) ≤ ε / 4 := by
        have hleW : ∑ u : Fin N, Y (fg.1 u) (φ (fg.2 (eW u))) ≤
            c₂ * (C_cost * (N : ℝ) ^ (1 - 1 / d)) := by
          have hsumW : ∑ u : Fin N, Y (fg.1 u) (φ (fg.2 (eW u))) ≤
              c₂ * matchingCost (fun u v ↦ Z₃ (fg.1 u) (φ (fg.2 v))) eW := by
            rw [matchingCost_apply, Finset.mul_sum]
            exact Finset.sum_le_sum fun u _ ↦ hY_le3 _ _
          exact hsumW.trans (mul_le_mul_of_nonneg_left heW_cost hc₂_pos.le)
        have hN_pow : (N : ℝ) ^ (1 - 1 / d) ≤ (n : ℝ) ^ (1 - 1 / d) :=
          rpow_le_rpow hN_pos_r.le (Nat.cast_le.mpr hN_le_n)
            (sub_nonneg.mpr ((div_le_one hd_pos).mpr hd))
        have hinvk : 1 / (k : ℝ) ≤ Real.sqrt η := by
          have hsq : (1 / (k : ℝ)) ^ 2 ≤ (Real.sqrt η) ^ 2 := by
            rw [Real.sq_sqrt hη_pos.le, div_pow, one_pow,
              div_le_iff₀ (sq_pos_of_pos hk_pos_r)]
            have h1 : (n : ℝ) < (m : ℝ) * (k : ℝ) * (k : ℝ) := by exact_mod_cast hn_lt_mkk
            have h2 : (n : ℝ) < (n : ℝ) * (η * (k : ℝ) ^ 2) := by
              calc (n : ℝ) < (m : ℝ) * (k : ℝ) * (k : ℝ) := h1
                _ = (m : ℝ) * (k : ℝ) ^ 2 := by ring
                _ ≤ (η * (n : ℝ)) * (k : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
                _ = (n : ℝ) * (η * (k : ℝ) ^ 2) := by ring
            have h3 : (n : ℝ) * 1 < (n : ℝ) * (η * (k : ℝ) ^ 2) := by linarith
            exact (lt_of_mul_lt_mul_left h3 hn_pos_r.le).le
          exact le_of_sq_le_sq hsq (Real.sqrt_nonneg η)
        calc (1 / (k : ℝ)) * (∑ u : Fin N, Y (fg.1 u) (φ (fg.2 (eW u)))) /
              (n : ℝ) ^ (1 - 1 / d)
            ≤ (1 / (k : ℝ)) * (c₂ * (C_cost * (N : ℝ) ^ (1 - 1 / d))) /
                (n : ℝ) ^ (1 - 1 / d) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hleW (by positivity)) hn1d_pos.le
          _ ≤ (1 / (k : ℝ)) * (c₂ * (C_cost * (n : ℝ) ^ (1 - 1 / d))) /
                (n : ℝ) ^ (1 - 1 / d) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hN_pow hC_pos.le) hc₂_pos.le)
                  (by positivity)) hn1d_pos.le
          _ = c₂ * C_cost * (1 / (k : ℝ)) := by field_simp [hn1d_pos.ne']
          _ ≤ c₂ * C_cost * Real.sqrt η :=
              mul_le_mul_of_nonneg_left hinvk (by positivity)
          _ ≤ ε / 4 := hη_cost3
      have hdiv := div_le_div_of_nonneg_right hσ_cost hn1d_pos.le
      have halg : ((∑ e ∈ M, Y e.1 e.2) +
          (1 / (k : ℝ)) *
            ((∑ u : Fin N, Y (uA (finProdFinEquiv.symm u).2) (φ (fg.1 u))) +
             (∑ u : Fin N, Y (fg.1 u) (φ (fg.2 (eW u)))) +
             (∑ v : Fin N, Y (fg.2 v) (uB (finProdFinEquiv.symm v).2)))) /
            (n : ℝ) ^ (1 - 1 / d) =
          (∑ e ∈ M, Y e.1 e.2) / (n : ℝ) ^ (1 - 1 / d) +
          (1 / (k : ℝ)) *
            ((∑ u : Fin N, Y (uA (finProdFinEquiv.symm u).2) (φ (fg.1 u))) +
             (∑ v : Fin N, Y (fg.2 v) (uB (finProdFinEquiv.symm v).2))) /
            (n : ℝ) ^ (1 - 1 / d) +
          (1 / (k : ℝ)) * (∑ u : Fin N, Y (fg.1 u) (φ (fg.2 (eW u)))) /
            (n : ℝ) ^ (1 - 1 / d) := by
        ring
      linarith
    exact hbad ⟨σ, hσ_edge, hcost_lt⟩
  -- Sum the rectangle measures via `measureReal_prod_prod`
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  have hpart1 : (P2.prod P2).real (Bad2 ×ˢ Set.univ) ≤ 3 * α / 8 := by
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    have h1 := measureReal_union_le (μ := P2) (Bad2_cost ∪ Bad2_edge) Bad2_pos
    have h2 := measureReal_union_le (μ := P2) Bad2_cost Bad2_edge
    linarith
  have hpart2 : (P2.prod P2).real (⋃ fg ∈ pairIdx, (F2 fg ×ˢ Bad3 fg)) ≤ α / 4 := by
    refine (measureReal_biUnion_finset_le pairIdx _).trans ?_
    have hterm : ∀ fg ∈ pairIdx,
        (P2.prod P2).real (F2 fg ×ˢ Bad3 fg) ≤ P2.real (F2 fg) * (α / 4) := fun fg hfg ↦ by
      rw [measureReal_prod_prod]
      exact mul_le_mul_of_nonneg_left (hP_bad3 fg hfg) measureReal_nonneg
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsum_le1 : ∑ fg ∈ pairIdx, P2.real (F2 fg) ≤ 1 := by
      rw [← measureReal_biUnion_finset (hF2_disj.set_pairwise _) (fun fg _ ↦ hF2_meas fg)]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    exact mul_le_of_le_one_left (by positivity) hsum_le1
  linarith

/-! ### 2. Main small-edge upper bound for `weibullMatrixMeasure d n` -/

/-- **High-probability small-edge upper bound for unit-scale Weibull edge weights**: for every
`d ≥ 1`, `ε > 0`, and `δ₀ > 0`, with probability tending to `1` there exists a perfect
matching `σ` whose every edge is `≤ δ₀` and whose rescaled cost is
`< wastlundLimitVal d + ε`. -/
theorem tendsto_prob_weibull_small_edge_upper_bound {d ε δ₀ : ℝ} (hd : 1 ≤ d)
    (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    Tendsto (fun n : ℕ ↦ (weibullMatrixMeasure d n).real
      {Y : Fin n → Fin n → ℝ | ¬ ∃ σ : Equiv.Perm (Fin n),
        (∀ i, Y i (σ i) ≤ δ₀) ∧
        matchingCost Y σ / (n : ℝ) ^ (1 - 1 / d) < wastlundLimitVal d + ε})
      atTop (𝓝 0) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hL_nn : 0 ≤ wastlundLimitVal d := wastlundLimitVal_nonneg hd
  rw [Metric.tendsto_atTop]
  intro α hα
  -- Step 1: Walkup constants for failure tolerance `α / 4`
  obtain ⟨C_cost, hC_pos, N₀, hN0_20, hWalkup⟩ :=
    walkup_matching_exists_prob_lt hd (by positivity : 0 < α / 4)
  -- Step 2: Splitting weight `ρ ∈ (0, 1 / 4)` with `(1 - 2 ρ)^(-1/d) (L + ε/4) < L + ε/2`
  have hρ_lim : Tendsto
      (fun ρ : ℝ ↦ (1 - 2 * ρ) ^ (-(1 / d)) * (wastlundLimitVal d + ε / 4))
      (𝓝[>] 0) (𝓝 (wastlundLimitVal d + ε / 4)) := by
    have hc : ContinuousAt
        (fun ρ : ℝ ↦ (1 - 2 * ρ) ^ (-(1 / d)) * (wastlundLimitVal d + ε / 4)) 0 := by
      refine (ContinuousAt.rpow_const ?_ (Or.inl (by norm_num))).mul continuousAt_const
      exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    simpa only [mul_zero, sub_zero, one_rpow, one_mul] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have hρ_ev : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      (0 < ρ ∧ ρ < 1 / 4) ∧
      (1 - 2 * ρ) ^ (-(1 / d)) * (wastlundLimitVal d + ε / 4) < wastlundLimitVal d + ε / 2 :=
    Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))
      (hρ_lim.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨ρ, ⟨hρ0, hρ4⟩, hρ_cost⟩ := hρ_ev.exists
  set c₁ : ℝ := (1 - 2 * ρ) ^ (-(1 / d))
  set c₂ : ℝ := ρ ^ (-(1 / d))
  have hc₁_pos : 0 < c₁ := rpow_pos_of_pos (by linarith) _
  have hc₂_pos : 0 < c₂ := rpow_pos_of_pos hρ0 _
  -- Step 3: Unmatched-fraction threshold `η ∈ (0, 1 / 100]`
  set sη : ℝ := min (1 / 10) (min (ε / (4 * c₂ * C_cost)) (α * ε / (1024 * c₂)))
  have hsη_pos : 0 < sη := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set η : ℝ := sη ^ 2
  have hη_pos : 0 < η := sq_pos_of_pos hsη_pos
  have hsqrt_η : Real.sqrt η = sη := Real.sqrt_sq hsη_pos.le
  have hη_small : η ≤ 1 / 100 := by
    have h1 : sη ≤ 1 / 10 := min_le_left _ _
    have : sη ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith
    linarith
  have hη_cost3 : c₂ * C_cost * Real.sqrt η ≤ ε / 4 := by
    rw [hsqrt_η]
    have h1 : sη ≤ ε / (4 * c₂ * C_cost) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ c₂ * C_cost)
    refine h2.trans_eq ?_
    field_simp [hc₂_pos.ne', hC_pos.ne']
  have hη_markov : 256 * c₂ * Real.sqrt η / ε ≤ α / 4 := by
    rw [hsqrt_η]
    have h1 : sη ≤ α * ε / (1024 * c₂) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 256 * c₂)) hε.le
    refine h2.trans_eq ?_
    field_simp [hc₂_pos.ne', hε.ne']; ring
  -- Step 4: Stage 1 relaxed-matching cutoff `lam > 1`
  obtain ⟨lam, hlam1, hlam_lim⟩ :=
    exists_lam_prob_relaxed_good_tendsto_zero hd (by positivity : 0 < ε / 4) hη_pos
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlam_lim (α / 4) (by positivity)
  -- Step 5: Asymptotic thresholds for small edges in Stages 1, 2, 3
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((c₁ * (2 * lam) / δ₀) ^ d)
  set c_e2 : ℝ := (δ₀ / c₂) ^ d / 16
  have hc_e2_pos : 0 < c_e2 := by positivity
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (384 / (c_e2 ^ 4 * α))
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt ((96 / (δ₀ / c₂) ^ d) ^ 2)
  set N_final : ℕ := max (max (max (N₀ * N₀) N₁) (max N₂ N₃)) (max (N₄ * N₄) 1)
  refine ⟨N_final, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := (le_max_right _ 1).trans ((le_max_right _ _).trans hn)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_N0 : N₀ * N₀ ≤ n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hn_N1 : N₁ ≤ n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hn_N2 : N₂ ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn_N3 : N₃ ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn_N4 : N₄ * N₄ ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h1_edge : c₁ * (2 * lam) / (n : ℝ) ^ (1 / d) ≤ δ₀ := by
    have hgt : (c₁ * (2 * lam) / δ₀) ^ d < (n : ℝ) := hN₂.trans_le (Nat.cast_le.mpr hn_N2)
    have hpow : c₁ * (2 * lam) / δ₀ ≤ (n : ℝ) ^ (1 / d) := by
      have := rpow_le_rpow (by positivity) hgt.le (by positivity : (0 : ℝ) ≤ 1 / d)
      rwa [← rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne', rpow_one] at this
    rw [div_le_iff₀ (rpow_pos_of_pos hn_pos_r _)]
    have := (div_le_iff₀ hδ₀).mp hpow
    linarith
  have h2_edge : 2 * (n : ℝ) *
      exp (-(Real.sqrt (n : ℝ) / 16) * (δ₀ / c₂) ^ d) ≤ α / 8 := by
    have h4 := Real.pow_div_factorial_le_exp (c_e2 * Real.sqrt (n : ℝ)) (by positivity) 4
    have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfact] at h4
    have hexp_eq : -(Real.sqrt (n : ℝ) / 16) * (δ₀ / c₂) ^ d =
        -(c_e2 * Real.sqrt (n : ℝ)) := by
      dsimp only [c_e2]; ring
    rw [hexp_eq, Real.exp_neg]
    have hpow4 : (c_e2 * Real.sqrt (n : ℝ)) ^ 4 = c_e2 ^ 4 * (n : ℝ) ^ 2 := by
      rw [mul_pow]
      congr 1
      calc (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos_r.le]
    rw [hpow4] at h4
    have hinv : (exp (c_e2 * Real.sqrt (n : ℝ)))⁻¹ ≤ 24 / (c_e2 ^ 4 * (n : ℝ) ^ 2) := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      calc (24 / (c_e2 ^ 4 * (n : ℝ) ^ 2))⁻¹ = c_e2 ^ 4 * (n : ℝ) ^ 2 / 24 := by
            field_simp [hc_e2_pos.ne', hn_pos_r.ne']
        _ ≤ exp (c_e2 * Real.sqrt (n : ℝ)) := h4
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hsim : 2 * (n : ℝ) * (24 / (c_e2 ^ 4 * (n : ℝ) ^ 2)) =
        48 / (c_e2 ^ 4 * (n : ℝ)) := by
      field_simp [hc_e2_pos.ne', hn_pos_r.ne']; ring
    rw [hsim] at hmul
    refine hmul.trans ?_
    have hgt : 384 / (c_e2 ^ 4 * α) < (n : ℝ) := hN₃.trans_le (Nat.cast_le.mpr hn_N3)
    rw [div_lt_iff₀ (by positivity)] at hgt
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3_edge : ∀ N : ℕ, Nat.sqrt n ≤ N → 20 ≤ N →
      c₂ * (48 * Real.log (N : ℝ) / (N : ℝ)) ^ (1 / d) ≤ δ₀ := fun N hN_sq hN20 ↦ by
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ge_N4 : N₄ ≤ N := (Nat.le_sqrt.mpr hn_N4).trans hN_sq
    have hlog : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos_r)
      have h2 : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
        rw [Real.log_sqrt hN_pos_r.le]; ring
      linarith
    have hfrac : 48 * Real.log (N : ℝ) / (N : ℝ) ≤ 96 / Real.sqrt (N : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt hN_pos_r.le
      rw [div_le_div_iff₀ hN_pos_r (Real.sqrt_pos.mpr hN_pos_r)]
      calc 48 * Real.log (N : ℝ) * Real.sqrt (N : ℝ)
          ≤ 48 * (2 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ = 96 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = 96 * (N : ℝ) := by rw [hsq]
    have hsmall : 96 / Real.sqrt (N : ℝ) ≤ (δ₀ / c₂) ^ d := by
      have hgt : (96 / (δ₀ / c₂) ^ d) ^ 2 < (N : ℝ) :=
        hN₄.trans_le (Nat.cast_le.mpr hN_ge_N4)
      have hsq : 96 / (δ₀ / c₂) ^ d ≤ Real.sqrt (N : ℝ) := by
        have := Real.sqrt_le_sqrt hgt.le
        rwa [Real.sqrt_sq (by positivity)] at this
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hN_pos_r)]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (δ₀ / c₂) ^ d)).mp hsq
      linarith
    have hpow : (48 * Real.log (N : ℝ) / (N : ℝ)) ^ (1 / d) ≤ δ₀ / c₂ := by
      have h1 := rpow_le_rpow (by positivity) (hfrac.trans hsmall)
        (by positivity : (0 : ℝ) ≤ 1 / d)
      rwa [← rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne', rpow_one] at h1
    exact (mul_le_mul_of_nonneg_left hpow hc₂_pos.le).trans_eq
      (mul_div_cancel₀ δ₀ hc₂_pos.ne')
  -- Step 6: Push forward via `measurePreserving_split3`
  let P1 := weibullMatrixMeasure d n
  let _ : IsProbabilityMeasure P1 := isProbabilityMeasure_weibullMatrixMeasure hd_pos n
  let _ : IsProbabilityMeasure (P1.prod P1) := inferInstance
  let _ : IsProbabilityMeasure (P1.prod (P1.prod P1)) := inferInstance
  set BadY : Set (Fin n → Fin n → ℝ) :=
    {Y | ¬ ∃ σ : Equiv.Perm (Fin n),
      (∀ i, Y i (σ i) ≤ δ₀) ∧
      matchingCost Y σ / (n : ℝ) ^ (1 - 1 / d) < wastlundLimitVal d + ε}
  have hBadY_meas : MeasurableSet BadY := by
    have heq : BadY = (⋃ σ : Equiv.Perm (Fin n),
        (⋂ i : Fin n, {Y : Fin n → Fin n → ℝ | Y i (σ i) ≤ δ₀}) ∩
        {Y : Fin n → Fin n → ℝ |
          matchingCost Y σ / (n : ℝ) ^ (1 - 1 / d) < wastlundLimitVal d + ε})ᶜ := by
      ext Y
      simp only [BadY, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_iInter]
    rw [heq]
    refine (MeasurableSet.iUnion fun σ ↦ (MeasurableSet.iInter fun i ↦ ?_).inter ?_).compl
    · exact measurableSet_le ((measurable_pi_apply (σ i)).comp (measurable_pi_apply i))
        measurable_const
    · exact measurableSet_lt ((Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply (σ i)).comp (measurable_pi_apply i)).div_const _) measurable_const
  have hmp3 := measurePreserving_split3 hd_pos hρ0 hρ4 n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  rw [measureReal_def, ← hmp3.measure_preimage hBadY_meas.nullMeasurableSet, ← measureReal_def]
  -- Stage 1 bad set on `Z₁`
  set Bad1_rel : Set (Fin n → Fin n → ℝ) :=
    {Z₁ | wastlundLimitVal d + ε / 4 ≤
        minPartialCost lam Finset.univ Finset.univ (rescaledW d n Z₁) / (n : ℝ) ∨
      ∃ M, IsPartialMatching Finset.univ Finset.univ M ∧
        partialCost lam Finset.univ Finset.univ (rescaledW d n Z₁) M =
          minPartialCost lam Finset.univ Finset.univ (rescaledW d n Z₁) ∧
        η ≤ ((n : ℝ) - (M.card : ℝ)) / (n : ℝ)}
  set Bad1_pos : Set (Fin n → Fin n → ℝ) := {Z₁ | ¬ ∀ i j, 0 ≤ Z₁ i j}
  set Bad1 : Set (Fin n → Fin n → ℝ) := Bad1_rel ∪ Bad1_pos
  have hP_pos1 : P1.real Bad1_pos = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_nonneg_weibullMatrixMeasure hd_pos n), ENNReal.toReal_zero]
  have hP_bad1 : P1.real Bad1 < α / 4 := by
    have hdist := hN₁ n hn_N1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact (measureReal_union_le _ _).trans_lt (by rw [hP_pos1, add_zero]; exact hdist)
  -- For each `Z₁ ∉ Bad1`, bound the fiber measure over `(Z₂, Z₃)`
  have hfiber_le : ∀ Z₁ : Fin n → Fin n → ℝ, Z₁ ∉ Bad1 →
      (P1.prod P1).real {p | split3 d ρ n (Z₁, p) ∈ BadY} ≤ 5 * α / 8 := by
    intro Z₁ hnot1
    simp only [Bad1, Bad1_rel, Bad1_pos, mem_union, not_or, mem_ofPred_eq, not_le, not_exists,
      not_and, not_not] at hnot1
    obtain ⟨⟨hcost1, hunm1⟩, hZ₁_nn⟩ := hnot1
    set M := optMatching lam (rescaledW d n Z₁)
    have hM := (optMatching_spec lam (rescaledW d n Z₁)).1
    have hopt := (optMatching_spec lam (rescaledW d n Z₁)).2
    have hM_card_le : M.card ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using isPartialMatching_card_le_left hM
    have hZ₁_edge : ∀ e ∈ M, c₁ * Z₁ e.1 e.2 ≤ δ₀ := fun e he ↦ by
      have hw := weight_le_two_mul_of_mem_optimal hM hopt he
      rw [rescaledW_apply] at hw
      have hZ_le : Z₁ e.1 e.2 ≤ 2 * lam / (n : ℝ) ^ (1 / d) :=
        (le_div_iff₀ (rpow_pos_of_pos hn_pos_r _)).mpr (by linarith)
      exact (mul_le_mul_of_nonneg_left hZ_le hc₁_pos.le).trans
        (by rw [← mul_div_assoc]; exact h1_edge)
    have hZ₁_cost : c₁ * (∑ e ∈ M, Z₁ e.1 e.2) / (n : ℝ) ^ (1 - 1 / d) <
        wastlundLimitVal d + ε / 2 := by
      have hsum_le : ∑ e ∈ M, rescaledW d n Z₁ e.1 e.2 ≤
          minPartialCost lam Finset.univ Finset.univ (rescaledW d n Z₁) := by
        rw [← hopt, partialCost_apply]
        simp only [Finset.card_univ, Fintype.card_fin]
        have hM_le_r : (M.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hM_card_le
        have hpen : 0 ≤ lam * ((n : ℝ) + (n : ℝ) - 2 * (M.card : ℝ)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hres_eq : (∑ e ∈ M, rescaledW d n Z₁ e.1 e.2) / (n : ℝ) =
          (∑ e ∈ M, Z₁ e.1 e.2) / (n : ℝ) ^ (1 - 1 / d) := by
        have h1 : ∑ e ∈ M, rescaledW d n Z₁ e.1 e.2 =
            (n : ℝ) ^ (1 / d) * ∑ e ∈ M, Z₁ e.1 e.2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ ↦ rescaledW_apply d n Z₁ e.1 e.2
        rw [h1, div_eq_div_iff hn_pos_r.ne' (rpow_pos_of_pos hn_pos_r _).ne']
        have hmul : (n : ℝ) ^ (1 / d) * (n : ℝ) ^ (1 - 1 / d) = (n : ℝ) := by
          rw [← rpow_add hn_pos_r, add_sub_cancel, rpow_one]
        calc (n : ℝ) ^ (1 / d) * (∑ e ∈ M, Z₁ e.1 e.2) * (n : ℝ) ^ (1 - 1 / d)
            = (∑ e ∈ M, Z₁ e.1 e.2) * ((n : ℝ) ^ (1 / d) * (n : ℝ) ^ (1 - 1 / d)) := by
              ring
          _ = (∑ e ∈ M, Z₁ e.1 e.2) * (n : ℝ) := by rw [hmul]
      have hlt : (∑ e ∈ M, Z₁ e.1 e.2) / (n : ℝ) ^ (1 - 1 / d) <
          wastlundLimitVal d + ε / 4 := by
        rw [← hres_eq]
        exact (div_le_div_of_nonneg_right hsum_le hn_pos_r.le).trans_lt hcost1
      rw [mul_div_assoc]
      exact (mul_lt_mul_of_pos_left hlt hc₁_pos).trans hρ_cost
    by_cases hm0 : n - M.card = 0
    · -- Already a perfect matching
      have hM_eq_n : M.card = n := by omega
      have hIA_univ : M.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _
        (by rw [isPartialMatching_card_image_fst hM, Fintype.card_fin, hM_eq_n])
      classical
      let fM : Fin n → Fin n := fun i ↦
        if h : ∃ j : Fin n, (i, j) ∈ M then h.choose else i
      have hfM_mem : ∀ i, (i, fM i) ∈ M := fun i ↦ by
        have hi : i ∈ M.image Prod.fst := hIA_univ ▸ Finset.mem_univ i
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hi
        have hex : ∃ j, (a, j) ∈ M := ⟨b, hab⟩
        simpa only [fM, dite_eq_left hex] using hex.choose_spec
      have hfM_inj : Function.Injective fM := fun i₁ i₂ h ↦
        (Prod.mk.inj (hM.2.2 (i₁, fM i₁) (hfM_mem i₁) (i₂, fM i₂) (hfM_mem i₂) h)).1
      let σ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective fM (Finite.injective_iff_bijective.mp hfM_inj)
      have hemp : {p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) |
          split3 d ρ n (Z₁, p) ∈ BadY} = ∅ := by
        ext p
        simp only [mem_ofPred_eq, BadY, mem_empty_iff_false, iff_false, not_not]
        refine ⟨σ, fun i ↦ ?_, ?_⟩
        · rw [split3_apply]; exact (min_le_left _ _).trans (hZ₁_edge (i, σ i) (hfM_mem i))
        · have hM_img : M = Finset.univ.image (fun i ↦ (i, σ i)) := by
            ext ⟨i, j⟩
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
            exact ⟨fun hij ↦ ⟨i, rfl, (Prod.mk.inj (hM.2.1 _ (hfM_mem i) _ hij rfl)).2⟩,
              fun ⟨x, hx1, hx2⟩ ↦ hx1 ▸ hx2 ▸ hfM_mem x⟩
          have hcost_le :
              matchingCost (split3 d ρ n (Z₁, p)) σ ≤ c₁ * ∑ e ∈ M, Z₁ e.1 e.2 := by
            rw [matchingCost_apply, hM_img,
              Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1), Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ by rw [split3_apply]; exact min_le_left _ _
          have hn1d_pos : 0 < (n : ℝ) ^ (1 - 1 / d) := rpow_pos_of_pos hn_pos_r _
          exact ((div_le_div_of_nonneg_right hcost_le hn1d_pos.le).trans_lt hZ₁_cost).trans
            (by linarith)
      rw [hemp, measureReal_empty]
      positivity
    · -- `1 ≤ m = n - M.card ≤ η * n`: apply `fixed_matching_patch_prob_le`
      have hm_pos : 0 < n - M.card := Nat.pos_of_ne_zero hm0
      have hm_lt : ((n : ℝ) - (M.card : ℝ)) / (n : ℝ) < η := hunm1 M hM hopt
      have hm_le : ((n - M.card : ℕ) : ℝ) ≤ η * (n : ℝ) := by
        rw [Nat.cast_sub hM_card_le]
        exact ((div_lt_iff₀ hn_pos_r).mp hm_lt).le
      exact fixed_matching_patch_prob_le hd hε hδ₀ hα hρ0 hρ4 hC_pos hη_pos hη_small hm_pos
        hm_le hn_N0 hWalkup hη_cost3 hη_markov h2_edge h3_edge hN0_20 hM rfl hZ₁_nn hZ₁_edge
        hZ₁_cost
  -- Integrate the fiber bound over `Z₁` via `Measure.prod_apply`
  have hpre_meas : MeasurableSet (split3 d ρ n ⁻¹' BadY) := hmp3.measurable hBadY_meas
  rw [measureReal_def, Measure.prod_apply hpre_meas]
  have hlint : ∫⁻ Z₁, (P1.prod P1) (Prod.mk Z₁ ⁻¹' (split3 d ρ n ⁻¹' BadY)) ∂P1 ≤
      P1 Bad1 + ENNReal.ofReal (5 * α / 8) := by
    have hpt : ∀ Z₁, (P1.prod P1) (Prod.mk Z₁ ⁻¹' (split3 d ρ n ⁻¹' BadY)) ≤
        Bad1.indicator (fun _ ↦ (1 : ℝ≥0∞)) Z₁ + ENNReal.ofReal (5 * α / 8) :=
      fun Z₁ ↦ by
        by_cases h1 : Z₁ ∈ Bad1
        · rw [indicator_of_mem h1]
          exact (prob_le_one (μ := P1.prod P1)).trans le_self_add
        · rw [indicator_of_notMem h1, zero_add]
          have hfb := hfiber_le Z₁ h1
          rw [← ENNReal.ofReal_toReal (measure_ne_top (P1.prod P1) _), ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal hfb
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have hBad1_meas : MeasurableSet Bad1 := by
      have hBad1_rel_meas : MeasurableSet Bad1_rel := by
        have heq : Bad1_rel =
            {Z₁ | wastlundLimitVal d + ε / 4 ≤
              minPartialCost lam Finset.univ Finset.univ (rescaledW d n Z₁) / (n : ℝ)} ∪
            ⋃ M ∈ (partialMatchings (Finset.univ : Finset (Fin n)) Finset.univ).filter
              (fun M ↦ η ≤ ((n : ℝ) - (M.card : ℝ)) / (n : ℝ)),
              {Z₁ | partialCost lam Finset.univ Finset.univ (rescaledW d n Z₁) M =
                minPartialCost lam Finset.univ Finset.univ (rescaledW d n Z₁)} := by
          ext Z₁
          simp only [Bad1_rel, mem_ofPred_eq, mem_union, mem_iUnion, Finset.mem_filter,
            mem_partialMatchings_iff]
          constructor
          · rintro (h | ⟨M, hM, hopt, hunm⟩)
            · exact Or.inl h
            · exact Or.inr ⟨M, ⟨hM, hunm⟩, hopt⟩
          · rintro (h | ⟨M, ⟨hM, hunm⟩, hopt⟩)
            · exact Or.inl h
            · exact Or.inr ⟨M, hM, hopt, hunm⟩
        rw [heq]
        have hres := (continuous_rescaledW d n).measurable
        have hmm := (continuous_minPartialCost lam Finset.univ Finset.univ).measurable.comp hres
        refine (measurableSet_le measurable_const (hmm.div_const _)).union ?_
        refine Finset.measurableSet_biUnion _ fun M _ ↦ measurableSet_eq_fun ?_ hmm
        have : (fun Z₁ ↦ partialCost lam Finset.univ Finset.univ (rescaledW d n Z₁) M) =
            (fun Z₁ ↦ (∑ e ∈ M, rescaledW d n Z₁ e.1 e.2) +
              lam * ((Finset.univ : Finset (Fin n)).card + (Finset.univ : Finset (Fin n)).card -
                2 * (M.card : ℝ))) := funext fun Z₁ ↦ partialCost_apply lam _ _ _ M
        rw [this]
        exact (Finset.measurable_sum M fun p _ ↦
          ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).comp hres).add
            measurable_const
      have hBad1_pos_meas : MeasurableSet Bad1_pos := by
        have heq : Bad1_pos = (⋂ i : Fin n, ⋂ j : Fin n,
            {Z₁ : Fin n → Fin n → ℝ | 0 ≤ Z₁ i j})ᶜ := by
          ext Z₁; simp only [Bad1_pos, mem_ofPred_eq, mem_compl_iff, mem_iInter]
        rw [heq]
        refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).compl
        exact measurableSet_le measurable_const
          ((measurable_pi_apply j).comp (measurable_pi_apply i))
      exact hBad1_rel_meas.union hBad1_pos_meas
    rw [lintegral_indicator_const hBad1_meas, one_mul]
  have htoReal :
      (∫⁻ Z₁, (P1.prod P1) (Prod.mk Z₁ ⁻¹' (split3 d ρ n ⁻¹' BadY)) ∂P1).toReal ≤
      P1.real Bad1 + 5 * α / 8 := by
    have hne : P1 Bad1 + ENNReal.ofReal (5 * α / 8) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
    refine (ENNReal.toReal_mono hne hlint).trans ?_
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ← measureReal_def, ENNReal.toReal_ofReal (by positivity)]
  linarith

end

end ProbabilityTheory
