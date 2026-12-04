module

public import PaperLib.Probability.RandomWalk.RandomEnvironment.EscapeDichotomy

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Non-Ballistic Coordinate Asymptotics and Reflection Equivariance for I.I.D. RWRE

Companion module to `DirectionalTransience` proving Zerner's non-ballistic upper bound
`limsup (X_n · e_i) / n ≤ 0` almost surely on `{¬ (X_n · e_i → +∞)}` for arbitrary i.i.d.
nearest-neighbor random walks in random environments without ellipticity, together with coordinate
reflection equivariance transferring both directional and non-ballistic asymptotics from `+e_i` to
`-e_i`.

## Mathematical overview

1. **Multiscale hyperplane visit-diameter lemma (`zerner_visitDiam_density_pos`)**:
   For a trajectory `x : ℕ → Site d`, a level `m : ℕ`, and a slab width `L : ℕ`, let
   `visitTimes i m L x` be the finite set of times in `[T_m(x), T_{m + L}(x))` at which `x n i = m`,
   and let `visitDiam i m L x` be its diameter `(visitTimes i m L x).max' - T_m(x)`. Disjointness of
   `visitTimes i m L x` across `m` bounds `∑_{m ≤ M} #(visitTimes i m L x) ≤ T_{M + L}(x)`, while
   interval telescoping bounds `∑_{m ≤ M} visitDiam i m L x ≤ L * T_{M + L}(x)`. If a
   nearest-neighbor path violates `(x n i) / n ≤ δ` infinitely often (`δ > 0`), any putative choice
   of scales `L_0 < L_1 < ⋯ < L_{i_0}` with asymptotically `< 1 / 3` fraction of small-diameter
   levels forces `#(visitTimes i m L_j x) < #(visitTimes i m L_{j + 1} x)` on `> 1 / 3` of levels
   at each scale step, contradicting the total visit budget `T_{M + L_{i_0}}(x) < (2 / δ) (M + 1)`.
2. **Mod-`L` slab factorization and Borel–Cantelli upper bound
   (`ae_eventually_coord_div_le_of_not_tendsto_atTop`)**:
   - When `ℙ(backtrackTime i = ⊤) ≠ 0`, `annealed_unbounded_not_transient_eq_zero` implies that
     almost every trajectory not diverging to `+∞` in coordinate `i` is bounded above in coordinate
     `i`, whence `(x n i) / n ≤ ε` eventually.
   - When `ℙ(backtrackTime i = ⊤) = 0`, continuity from above yields
     `ℙ(hitLevel i (L - 1) < backtrackTime i) → 0` as `L → ∞`. Along each residue class
     `m = q * L + rem` (`rem < L`), non-overlapping slab monotonicity and
     `annealedPathLaw_prefix_gap_le_of_nonneg_local` bound every `k`-fold intersection of
     small-diameter events by `η(c, L)^k`. Binomial `powersetCard` moment bounds on dyadic blocks
     `Q_k = 2^(4 + k)` combined with Borel–Cantelli force fewer than `(1 / 3) (M + 1)`
     small-diameter levels for all sufficiently large `M`, contradicting
     `zerner_visitDiam_density_pos` unless `(x n i) / n ≤ ε` eventually.
3. **Coordinate reflection equivariance (`map_flipPath_annealedPathLaw_infinitePi`)**:
   Reflecting site coordinate `i` (`flipSite i`), step sign at axis `i` (`flipStep i`), local step
   measures (`flipLocalEnv i`), environments (`flipEnv i`), and trajectories (`flipPath i`)
   transports `annealedPathLaw (Measure.infinitePi fun _ ↦ ν)` to
   `annealedPathLaw (Measure.infinitePi fun _ ↦ ν.map (flipLocalEnv i))`.

## Main declarations

- `ProbabilityTheory.RWRE.visitTimes`, `ProbabilityTheory.RWRE.visitDiam`,
  `ProbabilityTheory.RWRE.visitDiam_detOrbit_const`
- `ProbabilityTheory.RWRE.zerner_visitDiam_density_pos`
- `ProbabilityTheory.RWRE.ae_eventually_coord_div_le_of_not_tendsto_atTop`
- `ProbabilityTheory.RWRE.flipSite`, `ProbabilityTheory.RWRE.flipStep`,
  `ProbabilityTheory.RWRE.flipLocalEnv`, `ProbabilityTheory.RWRE.flipEnv`,
  `ProbabilityTheory.RWRE.flipPath`, `ProbabilityTheory.RWRE.map_flipPath_quenchedPathLaw`,
  `ProbabilityTheory.RWRE.map_flipEnv_infinitePi`,
  `ProbabilityTheory.RWRE.map_flipPath_annealedPathLaw_infinitePi`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Topology

namespace ProbabilityTheory.RWRE

/-! ### 1. Hyperplane Visit Sets, Visit Diameter, and Zerner's Multiscale Path Lemma -/

/-- Finite set of times in `[(hitLevel i m x).toNat, (hitLevel i (m + L) x).toNat)` at which
trajectory `x` lies in the hyperplane `{z | z i = m}`. -/
def visitTimes {d : ℕ} (i : Fin d) (m L : ℕ) (x : ℕ → Site d) : Finset ℕ :=
  (Finset.Ico (hitLevel i (m : ℤ) x).toNat (hitLevel i ((m + L : ℕ) : ℤ) x).toNat).filter
    fun n ↦ x n i = (m : ℤ)

/-- Diameter `(visitTimes i m L x).max' - (hitLevel i m x).toNat` of the visit-time set in
hyperplane `m` before first passage to `m + L` (`0` when `visitTimes i m L x` is empty). -/
def visitDiam {d : ℕ} (i : Fin d) (m L : ℕ) (x : ℕ → Site d) : ℕ :=
  if h : (visitTimes i m L x).Nonempty then
    (visitTimes i m L x).max' h - (hitLevel i (m : ℤ) x).toNat
  else 0

/-- Deterministic witness: along the ballistic orbit in direction `(i, true)`, each hyperplane `m`
is visited only once before `m + L + 1`, so `visitDiam` vanishes identically. -/
theorem visitDiam_detOrbit_const {d : ℕ} (i : Fin d) (m L : ℕ) :
    visitDiam i m (L + 1) (detOrbit fun _ : Site d ↦ (i, true)) = 0 := by
  let x := detOrbit fun _ : Site d ↦ (i, true)
  have hxcoord : ∀ n : ℕ, x n i = (n : ℤ) := by
    intro n; induction n with
    | zero => simp [x]
    | succ n ih => simp [x, detOrbit_succ, ih]
  have hhit : ∀ k : ℕ, hitLevel i (k : ℤ) x = (k : ℕ∞) := fun k ↦ by
    rw [hitLevel_eq_coe_iff]
    refine ⟨by simp [hxcoord], fun j hj ↦ ?_⟩
    rw [hxcoord]; exact_mod_cast hj
  have hvt : visitTimes i m (L + 1) x = {m} := by
    ext n
    simp only [visitTimes, hhit m, hhit (m + (L + 1)), ENat.toNat_natCast, Finset.mem_filter,
      Finset.mem_Ico, hxcoord, Int.ofNat_inj, Finset.mem_singleton]
    omega
  change visitDiam i m (L + 1) x = 0
  simp [visitDiam, hvt, hhit m]

private theorem hitLevel_le_coe_of_le {d : ℕ} (i : Fin d) {a : ℤ} {x : ℕ → Site d} {t : ℕ}
    (hge : a ≤ x t i) : hitLevel i a x ≤ (t : ℕ∞) := by
  have hne : hitLevel i a x ≠ ⊤ := (hitLevel_ne_top_iff i a x).mpr ⟨t, hge⟩
  set s := (hitLevel i a x).toNat
  have hs : hitLevel i a x = (s : ℕ∞) := (ENat.natCast_toNat hne).symm
  rw [hs, Nat.cast_le]
  by_contra! hlt
  exact not_le_of_gt (((hitLevel_eq_coe_iff i a x s).mp hs).2 t hlt) hge

private theorem hitLevel_mono {d : ℕ} (i : Fin d) {a b : ℤ} (hab : a ≤ b) (x : ℕ → Site d) :
    hitLevel i a x ≤ hitLevel i b x := by
  rcases eq_or_ne (hitLevel i b x) ⊤ with hb | hb
  · rw [hb]; exact le_top
  · set t := (hitLevel i b x).toNat
    have ht : hitLevel i b x = (t : ℕ∞) := (ENat.natCast_toNat hb).symm
    have hge := le_trans hab ((hitLevel_eq_coe_iff i b x t).mp ht).1
    rw [ht]
    exact hitLevel_le_coe_of_le i hge

private theorem hitLevel_nat_coord_eq {d : ℕ} {i : Fin d} {x : ℕ → Site d}
    (hnn : IsNearestNeighborPath x) {m t : ℕ} (ht : hitLevel i (m : ℤ) x = (t : ℕ∞)) :
    x t i = (m : ℤ) := by
  have hx0i : x 0 i = 0 := by rw [((isNearestNeighborPath_iff _).mp hnn).1]; rfl
  obtain ⟨hge, hlt⟩ := (hitLevel_eq_coe_iff i (m : ℤ) x t).mp ht
  rcases eq_or_ne t 0 with rfl | ht0
  · omega
  · have hprev := hlt (t - 1) (by omega)
    have hstep := abs_sub_coord_le_one_of_isNearestNeighborPath hnn (t - 1) i
    rw [show t - 1 + 1 = t by omega, abs_le] at hstep; omega

private theorem mem_visitTimes_hitLevel_of_ne_top {d : ℕ} {i : Fin d} {x : ℕ → Site d}
    (hnn : IsNearestNeighborPath x) {m L : ℕ} (hL : 1 ≤ L)
    (hfin : hitLevel i ((m + L : ℕ) : ℤ) x ≠ ⊤) :
    (hitLevel i (m : ℤ) x).toNat ∈ visitTimes i m L x := by
  have hm_le : hitLevel i (m : ℤ) x ≤ hitLevel i ((m + L : ℕ) : ℤ) x :=
    hitLevel_mono i (by omega) x
  have hm_fin : hitLevel i (m : ℤ) x ≠ ⊤ := ne_top_of_le_ne_top hfin hm_le
  set t₀ := (hitLevel i (m : ℤ) x).toNat
  set t₁ := (hitLevel i ((m + L : ℕ) : ℤ) x).toNat
  have ht₀ : hitLevel i (m : ℤ) x = (t₀ : ℕ∞) := (ENat.natCast_toNat hm_fin).symm
  have ht₁ : hitLevel i ((m + L : ℕ) : ℤ) x = (t₁ : ℕ∞) := (ENat.natCast_toNat hfin).symm
  have hle_nat : t₀ ≤ t₁ := by rwa [ht₀, ht₁, Nat.cast_le] at hm_le
  have hxt₀ : x t₀ i = (m : ℤ) := hitLevel_nat_coord_eq hnn ht₀
  have hxt₁ : x t₁ i = ((m + L : ℕ) : ℤ) := hitLevel_nat_coord_eq hnn ht₁
  have hne : t₀ ≠ t₁ := fun h ↦ by rw [h] at hxt₀; omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, lt_of_le_of_ne hle_nat hne⟩, hxt₀⟩

private theorem visitTimes_subset_of_le {d : ℕ} {i : Fin d} {x : ℕ → Site d} {m L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) (hfin : hitLevel i ((m + L₂ : ℕ) : ℤ) x ≠ ⊤) :
    visitTimes i m L₁ x ⊆ visitTimes i m L₂ x := by
  intro n hn
  obtain ⟨hico, hxn⟩ := Finset.mem_filter.mp hn
  obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hico
  have hmono : hitLevel i ((m + L₁ : ℕ) : ℤ) x ≤ hitLevel i ((m + L₂ : ℕ) : ℤ) x :=
    hitLevel_mono i (by omega) x
  have hfin₁ : hitLevel i ((m + L₁ : ℕ) : ℤ) x ≠ ⊤ := ne_top_of_le_ne_top hfin hmono
  have hle_toNat : (hitLevel i ((m + L₁ : ℕ) : ℤ) x).toNat ≤
      (hitLevel i ((m + L₂ : ℕ) : ℤ) x).toNat :=
    (ENat.toNat_le_toNat hmono hfin)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, lt_of_lt_of_le hlt hle_toNat⟩, hxn⟩

private theorem visitDiam_mono_and_strict_card {d : ℕ} {i : Fin d} {x : ℕ → Site d}
    (hnn : IsNearestNeighborPath x) {m L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂)
    (hfin : hitLevel i ((m + L₂ : ℕ) : ℤ) x ≠ ⊤) :
    visitDiam i m L₁ x ≤ visitDiam i m L₂ x ∧
      (visitDiam i m L₁ x < visitDiam i m L₂ x →
        (visitTimes i m L₁ x).card + 1 ≤ (visitTimes i m L₂ x).card) := by
  have hfin₁ : hitLevel i ((m + L₁ : ℕ) : ℤ) x ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (hitLevel_mono i (by omega) x)
  have hne₁ : (visitTimes i m L₁ x).Nonempty :=
    ⟨_, mem_visitTimes_hitLevel_of_ne_top hnn hL₁ hfin₁⟩
  have hne₂ : (visitTimes i m L₂ x).Nonempty :=
    ⟨_, mem_visitTimes_hitLevel_of_ne_top hnn (le_trans hL₁ hL) hfin⟩
  have hsub : visitTimes i m L₁ x ⊆ visitTimes i m L₂ x := visitTimes_subset_of_le hL hfin
  have hmax_le : (visitTimes i m L₁ x).max' hne₁ ≤ (visitTimes i m L₂ x).max' hne₂ :=
    Finset.max'_le _ _ _ fun u hu ↦ Finset.le_max' _ _ (hsub hu)
  have hd_le : visitDiam i m L₁ x ≤ visitDiam i m L₂ x := by
    simp only [visitDiam, hne₁, hne₂, ↓reduceDIte]
    exact Nat.sub_le_sub_right hmax_le _
  refine ⟨hd_le, fun hlt ↦ ?_⟩
  simp only [visitDiam, hne₁, hne₂, ↓reduceDIte] at hlt
  have hmax_lt : (visitTimes i m L₁ x).max' hne₁ < (visitTimes i m L₂ x).max' hne₂ := by omega
  have hnot_mem : (visitTimes i m L₂ x).max' hne₂ ∉ visitTimes i m L₁ x := fun hm ↦
    not_le_of_gt hmax_lt (Finset.le_max' _ _ hm)
  exact Finset.card_lt_card ⟨hsub, fun hrev ↦ hnot_mem (hrev (Finset.max'_mem _ hne₂))⟩

private theorem sum_card_visitTimes_le {d : ℕ} {i : Fin d} {x : ℕ → Site d} {M L : ℕ}
    (hfin : hitLevel i ((M + L : ℕ) : ℤ) x ≠ ⊤) :
    ∑ m ∈ Finset.range (M + 1), (visitTimes i m L x).card ≤
      (hitLevel i ((M + L : ℕ) : ℤ) x).toNat := by
  have hdisj : ((Finset.range (M + 1) : Set ℕ)).PairwiseDisjoint
      (fun m ↦ visitTimes i m L x) := fun m₁ _ m₂ _ hne ↦
    Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne <| Int.ofNat_inj.mp <|
      (Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2
  rw [← Finset.card_biUnion hdisj]
  have hsub : (Finset.range (M + 1)).biUnion (fun m ↦ visitTimes i m L x) ⊆
      Finset.range (hitLevel i ((M + L : ℕ) : ℤ) x).toNat := by
    intro n hn
    obtain ⟨m, hm, hnm⟩ := Finset.mem_biUnion.mp hn
    have hmM : m ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnm).1).2
    have hle_toNat : (hitLevel i ((m + L : ℕ) : ℤ) x).toNat ≤
        (hitLevel i ((M + L : ℕ) : ℤ) x).toNat :=
      ENat.toNat_le_toNat (hitLevel_mono i (by omega) x) hfin
    exact Finset.mem_range.mpr (lt_of_lt_of_le hlt hle_toNat)
  exact le_trans (Finset.card_le_card hsub) (by simp)

private theorem sum_telescoping_mono {τ : ℕ → ℕ} (hmono : ∀ k₁ k₂, k₁ ≤ k₂ → τ k₁ ≤ τ k₂)
    (M L : ℕ) :
    ∑ m ∈ Finset.range (M + 1), (τ (m + L) - τ m) ≤ L * τ (M + L) := by
  have hstep : ∀ m k : ℕ, τ (m + k) - τ m =
      ∑ j ∈ Finset.Ico m (m + k), (τ (j + 1) - τ j) := by
    intro m k; induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ← ih]
      have h1 : τ m ≤ τ (m + k) := hmono m (m + k) (by omega)
      have h2 : τ (m + k) ≤ τ (m + k + 1) := hmono (m + k) (m + k + 1) (by omega)
      omega
  simp_rw [hstep _ L]
  have hsub_ico (m : ℕ) (hm : m ∈ Finset.range (M + 1)) :
      Finset.Ico m (m + L) ⊆ Finset.range (M + L) := fun j hj ↦ by
    have := Finset.mem_range.mp hm
    have := (Finset.mem_Ico.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  have hswap : ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.Ico m (m + L), (τ (j + 1) - τ j) =
      ∑ j ∈ Finset.range (M + L),
        ((Finset.range (M + 1)).filter (fun m ↦ j ∈ Finset.Ico m (m + L))).card *
          (τ (j + 1) - τ j) := by
    calc ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.Ico m (m + L), (τ (j + 1) - τ j)
        = ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + L),
            if j ∈ Finset.Ico m (m + L) then τ (j + 1) - τ j else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (hsub_ico m hm)]
      _ = ∑ j ∈ Finset.range (M + L), ∑ m ∈ Finset.range (M + 1),
            if j ∈ Finset.Ico m (m + L) then τ (j + 1) - τ j else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [hswap]
  calc ∑ j ∈ Finset.range (M + L),
          ((Finset.range (M + 1)).filter (fun m ↦ j ∈ Finset.Ico m (m + L))).card *
            (τ (j + 1) - τ j)
      ≤ ∑ j ∈ Finset.range (M + L), L * (τ (j + 1) - τ j) := by
        refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ ?_
        have hsub_f : (Finset.range (M + 1)).filter (fun m ↦ j ∈ Finset.Ico m (m + L)) ⊆
            Finset.Ico (j + 1 - L) (j + 1) := fun m hm ↦ by
          have hj := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).2
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact le_trans (Finset.card_le_card hsub_f) (by simp; omega)
    _ = L * ∑ j ∈ Finset.range (M + L), (τ (j + 1) - τ j) := (Finset.mul_sum _ _ _).symm
    _ = L * (τ (M + L) - τ 0) := by
        have h0 := hstep 0 (M + L)
        have hrange : Finset.Ico 0 (M + L) = Finset.range (M + L) := by ext j; simp
        rw [zero_add, hrange] at h0
        rw [← h0]
    _ ≤ L * τ (M + L) := Nat.mul_le_mul_left L (Nat.sub_le _ _)

private theorem sum_visitDiam_le {d : ℕ} {i : Fin d} {x : ℕ → Site d} {M L : ℕ}
    (hfin : hitLevel i ((M + L : ℕ) : ℤ) x ≠ ⊤) :
    ∑ m ∈ Finset.range (M + 1), visitDiam i m L x ≤
      L * (hitLevel i ((M + L : ℕ) : ℤ) x).toNat := by
  let τ : ℕ → ℕ := fun k ↦
    if k ≤ M + L then (hitLevel i (k : ℤ) x).toNat else (hitLevel i ((M + L : ℕ) : ℤ) x).toNat
  have hmono : ∀ k₁ k₂, k₁ ≤ k₂ → τ k₁ ≤ τ k₂ := fun k₁ k₂ hk ↦ by
    dsimp only [τ]
    split_ifs with h1 h2 h2
    · exact ENat.toNat_le_toNat (hitLevel_mono i (by omega) x)
        (ne_top_of_le_ne_top hfin (hitLevel_mono i (by omega) x))
    · exact ENat.toNat_le_toNat (hitLevel_mono i (by omega) x) hfin
    · omega
    · exact le_rfl
  calc ∑ m ∈ Finset.range (M + 1), visitDiam i m L x
      ≤ ∑ m ∈ Finset.range (M + 1), (τ (m + L) - τ m) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmM : m ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        have hτm : τ m = (hitLevel i (m : ℤ) x).toNat := by
          dsimp only [τ]
          split_ifs with h
          · rfl
          · omega
        have hτmL : τ (m + L) = (hitLevel i ((m + L : ℕ) : ℤ) x).toNat := by
          dsimp only [τ]
          split_ifs with h
          · rfl
          · omega
        rw [hτm, hτmL]
        by_cases hne : (visitTimes i m L x).Nonempty
        · simp only [visitDiam, hne, ↓reduceDIte]
          have hmem := Finset.max'_mem (visitTimes i m L x) hne
          have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2
          omega
        · simp [visitDiam, hne]
    _ ≤ L * τ (M + L) := sum_telescoping_mono hmono M L
    _ = L * (hitLevel i ((M + L : ℕ) : ℤ) x).toNat := by
        dsimp only [τ]; split_ifs <;> rfl

private theorem zerner_scale_step_and_sum {d : ℕ} {i : Fin d} {x : ℕ → Site d}
    (hnn : IsNearestNeighborPath x) {δ : ℝ} {Lseq : ℕ → {l : ℕ // 1 ≤ l}}
    (hnext_gt : ∀ j, (Lseq j).1 < (Lseq (j + 1)).1)
    (hLseq_mono : ∀ j₁ j₂, j₁ ≤ j₂ → (Lseq j₁).1 ≤ (Lseq j₂).1)
    {i₀ M : ℕ} (hfin_top : hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x ≠ ⊤)
    (hT_bound : ((hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x).toNat : ℝ) <
      (2 / δ) * ((M + 1 : ℕ) : ℝ))
    (hlow_all : ∀ j ∈ Finset.range i₀,
      (((Finset.range (M + 1)).filter
        (fun m ↦ hitLevel i ((m + (Lseq (j + 1)).1 : ℕ) : ℤ) x ≠ ⊤ ∧
          visitDiam i m (Lseq (j + 1)).1 x ≤
            Nat.ceil (6 * ((Lseq j).1 : ℝ) / δ) + 1)).card : ℝ) <
        (1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ)) :
    (∀ j < i₀, (1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ) <
      (((Finset.range (M + 1)).filter
        (fun m ↦ visitDiam i m (Lseq j).1 x < visitDiam i m (Lseq (j + 1)).1 x)).card : ℝ)) ∧
    ∑ j ∈ Finset.range i₀,
      ((Finset.range (M + 1)).filter
        (fun m ↦ visitDiam i m (Lseq j).1 x < visitDiam i m (Lseq (j + 1)).1 x)).card ≤
      (hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x).toNat := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · set c_j := Nat.ceil (6 * ((Lseq j).1 : ℝ) / δ) + 1
    have hfin_j1 : hitLevel i ((M + (Lseq (j + 1)).1 : ℕ) : ℤ) x ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_top
        (hitLevel_mono i (by have := hLseq_mono (j + 1) i₀ (by omega); omega) x)
    have hfin_j : hitLevel i ((M + (Lseq j).1 : ℕ) : ℤ) x ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_j1
        (hitLevel_mono i (by have := hLseq_mono j (j + 1) (by omega); omega) x)
    let S_high := (Finset.range (M + 1)).filter (fun m ↦ c_j ≤ visitDiam i m (Lseq j).1 x)
    let S_low := (Finset.range (M + 1)).filter
      (fun m ↦ hitLevel i ((m + (Lseq (j + 1)).1 : ℕ) : ℤ) x ≠ ⊤ ∧
        visitDiam i m (Lseq (j + 1)).1 x ≤ c_j)
    let S_inc := (Finset.range (M + 1)).filter
      (fun m ↦ visitDiam i m (Lseq j).1 x < visitDiam i m (Lseq (j + 1)).1 x)
    have hcover : Finset.range (M + 1) ⊆ S_high ∪ S_low ∪ S_inc := by
      intro m hm
      have hmM : m ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      have hfm : hitLevel i ((m + (Lseq (j + 1)).1 : ℕ) : ℤ) x ≠ ⊤ :=
        ne_top_of_le_ne_top hfin_j1 (hitLevel_mono i (by omega) x)
      by_cases h1 : c_j ≤ visitDiam i m (Lseq j).1 x
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1⟩))
      · by_cases h2 : visitDiam i m (Lseq (j + 1)).1 x ≤ c_j
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hm, hfm, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, by omega⟩)
    have hcard_sum : M + 1 ≤ S_high.card + S_low.card + S_inc.card := by
      calc M + 1 = (Finset.range (M + 1)).card := by simp
        _ ≤ (S_high ∪ S_low ∪ S_inc).card := Finset.card_le_card hcover
        _ ≤ (S_high ∪ S_low).card + S_inc.card := Finset.card_union_le _ _
        _ ≤ S_high.card + S_low.card + S_inc.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hhigh_mul : c_j * S_high.card ≤ (Lseq j).1 *
        (hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x).toNat := by
      calc c_j * S_high.card
          = ∑ _m ∈ S_high, c_j := by simp [mul_comm]
        _ ≤ ∑ m ∈ S_high, visitDiam i m (Lseq j).1 x :=
            Finset.sum_le_sum fun m hm ↦ (Finset.mem_filter.mp hm).2
        _ ≤ ∑ m ∈ Finset.range (M + 1), visitDiam i m (Lseq j).1 x :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ (Lseq j).1 * (hitLevel i ((M + (Lseq j).1 : ℕ) : ℤ) x).toNat :=
            sum_visitDiam_le hfin_j
        _ ≤ (Lseq j).1 * (hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x).toNat :=
            Nat.mul_le_mul_left _ (ENat.toNat_le_toNat
              (hitLevel_mono i (by have := hLseq_mono j i₀ (by omega); omega) x) hfin_top)
    have hcj_gt : 6 * ((Lseq j).1 : ℝ) / δ < (c_j : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [c_j]; push_cast; linarith)
    have hhigh_lt : (S_high.card : ℝ) < (1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ) := by
      have hcj_pos : (0 : ℝ) < c_j := by positivity
      have h1 : (c_j : ℝ) * (S_high.card : ℝ) ≤
          ((Lseq j).1 : ℝ) * ((hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x).toNat : ℝ) := by
        exact_mod_cast hhigh_mul
      have h2 : ((Lseq j).1 : ℝ) * ((hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x).toNat : ℝ) ≤
          ((Lseq j).1 : ℝ) * ((2 / δ) * ((M + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hT_bound.le (Nat.cast_nonneg _)
      have h3 : ((Lseq j).1 : ℝ) * ((2 / δ) * ((M + 1 : ℕ) : ℝ)) <
          (c_j : ℝ) * ((1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
        have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have h4 : 2 * ((Lseq j).1 : ℝ) / δ < (1 / 3 : ℝ) * (c_j : ℝ) := by
          have h6 : 6 * ((Lseq j).1 : ℝ) / δ = 3 * (2 * ((Lseq j).1 : ℝ) / δ) := by ring
          linarith
        calc ((Lseq j).1 : ℝ) * ((2 / δ) * ((M + 1 : ℕ) : ℝ))
            = (2 * ((Lseq j).1 : ℝ) / δ) * ((M + 1 : ℕ) : ℝ) := by ring
          _ < ((1 / 3 : ℝ) * (c_j : ℝ)) * ((M + 1 : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_right h4 hM1_pos
          _ = (c_j : ℝ) * ((1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ)) := by ring
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (le_trans h1 h2) h3) hcj_pos.le
    have hlow_lt : (S_low.card : ℝ) < (1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ) :=
      hlow_all j (Finset.mem_range.mpr hj)
    have hsumR : ((M + 1 : ℕ) : ℝ) ≤ (S_high.card : ℝ) + (S_low.card : ℝ) + (S_inc.card : ℝ) := by
      exact_mod_cast hcard_sum
    linarith
  · calc ∑ j ∈ Finset.range i₀,
            ((Finset.range (M + 1)).filter
              (fun m ↦ visitDiam i m (Lseq j).1 x < visitDiam i m (Lseq (j + 1)).1 x)).card
        = ∑ j ∈ Finset.range i₀, ∑ m ∈ Finset.range (M + 1),
            if visitDiam i m (Lseq j).1 x < visitDiam i m (Lseq (j + 1)).1 x then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range i₀,
            if visitDiam i m (Lseq j).1 x < visitDiam i m (Lseq (j + 1)).1 x then 1 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range i₀,
            ((visitTimes i m (Lseq (j + 1)).1 x).card - (visitTimes i m (Lseq j).1 x).card) := by
          refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun j hj ↦ ?_
          split_ifs with hlt
          · have hmM : m ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
            have hj_lt : j < i₀ := Finset.mem_range.mp hj
            have hfin_m : hitLevel i ((m + (Lseq (j + 1)).1 : ℕ) : ℤ) x ≠ ⊤ :=
              ne_top_of_le_ne_top hfin_top
                (hitLevel_mono i (by have := hLseq_mono (j + 1) i₀ (by omega); omega) x)
            have hcard_lt := (visitDiam_mono_and_strict_card hnn (Lseq j).2
              (le_of_lt (hnext_gt j)) hfin_m).2 hlt
            omega
          · exact Nat.zero_le _
      _ ≤ ∑ m ∈ Finset.range (M + 1), (visitTimes i m (Lseq i₀).1 x).card := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmM : m ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
          have htele : ∀ k ≤ i₀, ∑ j ∈ Finset.range k,
              ((visitTimes i m (Lseq (j + 1)).1 x).card - (visitTimes i m (Lseq j).1 x).card) ≤
              (visitTimes i m (Lseq k).1 x).card := by
            intro k hk; induction k with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ]
              have hfk : hitLevel i ((m + (Lseq (k + 1)).1 : ℕ) : ℤ) x ≠ ⊤ :=
                ne_top_of_le_ne_top hfin_top
                  (hitLevel_mono i (by have := hLseq_mono (k + 1) i₀ hk; omega) x)
              have hmono_c : (visitTimes i m (Lseq k).1 x).card ≤
                  (visitTimes i m (Lseq (k + 1)).1 x).card :=
                Finset.card_le_card (visitTimes_subset_of_le (le_of_lt (hnext_gt k)) hfk)
              have := ih (by omega)
              omega
          exact htele i₀ le_rfl
      _ ≤ (hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x).toNat := sum_card_visitTimes_le hfin_top

/-- **Zerner's Multiscale Visit-Diameter Lemma** (Zerner, *Electron. Comm. Probab.* 7, 2002,
Lemma 3): if a nearest-neighbor trajectory `x` fails to satisfy `(x n i) / n ≤ δ` eventually
(`δ > 0`), then there exists a finite diameter cutoff `c : ℕ` such that for every slab width
`L ≥ 1`, the fraction of levels `0 ≤ m ≤ M` with `hitLevel i (m + L) x ≠ ⊤` and
`visitDiam i m L x ≤ c` exceeds `1 / 3` for infinitely many `M`. -/
theorem zerner_visitDiam_density_pos {d : ℕ} {i : Fin d} {x : ℕ → Site d}
    (hnn : IsNearestNeighborPath x) {δ : ℝ} (hδ : 0 < δ)
    (hfast : ¬ ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (x n i : ℝ) ≤ δ) :
    ∃ c : ℕ, ∀ L : ℕ, 1 ≤ L →
      ¬ ∀ᶠ M in atTop,
        (((Finset.range (M + 1)).filter
          (fun m ↦ hitLevel i ((m + L : ℕ) : ℤ) x ≠ ⊤ ∧ visitDiam i m L x ≤ c)).card : ℝ) <
          (1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ) := by
  by_contra! hall
  have hstep_scale : ∀ L_prev : ℕ, 1 ≤ L_prev →
      ∃ L_next : ℕ, L_prev < L_next ∧ ∀ᶠ M in atTop,
        (((Finset.range (M + 1)).filter
          (fun m ↦ hitLevel i ((m + L_next : ℕ) : ℤ) x ≠ ⊤ ∧
            visitDiam i m L_next x ≤ Nat.ceil (6 * (L_prev : ℝ) / δ) + 1)).card : ℝ) <
          (1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ) := by
    intro L_prev _
    set c := Nat.ceil (6 * (L_prev : ℝ) / δ) + 1
    obtain ⟨L₀, hL₀_ge, hL₀_ev⟩ := hall c
    let L_next := max (L_prev + 1) L₀
    refine ⟨L_next, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), ?_⟩
    filter_upwards [hL₀_ev] with M hM
    have hsub : (Finset.range (M + 1)).filter
        (fun m ↦ hitLevel i ((m + L_next : ℕ) : ℤ) x ≠ ⊤ ∧ visitDiam i m L_next x ≤ c) ⊆
      (Finset.range (M + 1)).filter
        (fun m ↦ hitLevel i ((m + L₀ : ℕ) : ℤ) x ≠ ⊤ ∧ visitDiam i m L₀ x ≤ c) := by
      intro m hm
      obtain ⟨hmr, hfin, hd⟩ := Finset.mem_filter.mp hm
      have hle : L₀ ≤ L_next := le_max_right _ _
      exact Finset.mem_filter.mpr ⟨hmr,
        ne_top_of_le_ne_top hfin (hitLevel_mono i (by omega) x),
        le_trans (visitDiam_mono_and_strict_card hnn hL₀_ge hle hfin).1 hd⟩
    exact lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub) hM
  choose nextL hnext_gt hnext_ev using hstep_scale
  let Lseq : ℕ → {l : ℕ // 1 ≤ l} := fun j ↦
    Nat.rec ⟨1, le_rfl⟩ (fun _ prev ↦
      ⟨nextL prev.1 prev.2, le_of_lt (lt_of_le_of_lt prev.2 (hnext_gt prev.1 prev.2))⟩) j
  let i₀ : ℕ := Nat.ceil (6 / δ) + 1
  have hev_all : ∀ᶠ M in atTop, ∀ j ∈ Finset.range i₀,
      (((Finset.range (M + 1)).filter
        (fun m ↦ hitLevel i ((m + (Lseq (j + 1)).1 : ℕ) : ℤ) x ≠ ⊤ ∧
          visitDiam i m (Lseq (j + 1)).1 x ≤
            Nat.ceil (6 * ((Lseq j).1 : ℝ) / δ) + 1)).card : ℝ) <
        (1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ) :=
    Filter.eventually_all_finset (Finset.range i₀) |>.mpr fun j _ ↦
      hnext_ev (Lseq j).1 (Lseq j).2
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_all
  rw [Filter.eventually_atTop] at hfast
  push Not at hfast
  let r_min : ℝ := 4 * ((Lseq i₀).1 + (M₀ + 1) : ℝ) / δ
  set N_min : ℕ := Nat.ceil r_min + 1
  obtain ⟨n, hn_ge, hn_gt⟩ := hfast N_min
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) hn_ge)
  have hxn_gt : δ * (n : ℝ) < (x n i : ℝ) := by
    have h1 := (lt_inv_mul_iff₀ hn_pos).mp hn_gt
    linarith [mul_comm (n : ℝ) δ]
  have hδn_gt : 4 * ((Lseq i₀).1 + (M₀ + 1) : ℝ) < δ * (n : ℝ) := by
    have hlt_ceil : r_min < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil r_min)
      (Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self _) hn_ge))
    have h1 := (div_lt_iff₀ hδ).mp hlt_ceil
    linarith [mul_comm (n : ℝ) δ]
  have hxni_pos : 0 ≤ x n i := by
    have : (0 : ℝ) < (x n i : ℝ) := lt_trans (by positivity) (lt_trans hδn_gt hxn_gt)
    exact_mod_cast this.le
  set K : ℕ := (x n i).toNat
  have hK_eq : (K : ℝ) = (x n i : ℝ) := by
    have : (K : ℤ) = x n i := Int.toNat_of_nonneg hxni_pos
    exact_mod_cast this
  set M : ℕ := K / 2
  have hKR : 4 * ((Lseq i₀).1 + (M₀ + 1) : ℝ) < (K : ℝ) := by linarith
  have hKN : 4 * ((Lseq i₀).1 + (M₀ + 1)) < K := by exact_mod_cast hKR
  have hM_ge_M₀ : M₀ ≤ M := by omega
  have hM_L_le_K : M + (Lseq i₀).1 ≤ K := by omega
  have hhit_le_n : hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x ≤ (n : ℕ∞) := by
    refine hitLevel_le_coe_of_le i ?_
    have : ((M + (Lseq i₀).1 : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hM_L_le_K
    have hKz : (K : ℤ) = x n i := Int.toNat_of_nonneg hxni_pos
    omega
  have hfin_top : hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) hhit_le_n
  have hT_le_n : (hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x).toNat ≤ n := by
    simpa using ENat.toNat_le_toNat hhit_le_n (ENat.natCast_ne_top n)
  have hT_bound : ((hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x).toNat : ℝ) <
      (2 / δ) * ((M + 1 : ℕ) : ℝ) := by
    have hKR2 : (K : ℝ) < 2 * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (show K < 2 * (M + 1) by omega)
    have hδn : δ * (n : ℝ) < 2 * ((M + 1 : ℕ) : ℝ) := by linarith
    have hn_lt : (n : ℝ) < (2 / δ) * ((M + 1 : ℕ) : ℝ) := by
      calc (n : ℝ) = (1 / δ) * (δ * (n : ℝ)) := by field_simp
        _ < (1 / δ) * (2 * ((M + 1 : ℕ) : ℝ)) := mul_lt_mul_of_pos_left hδn (by positivity)
        _ = (2 / δ) * ((M + 1 : ℕ) : ℝ) := by ring
    exact lt_of_le_of_lt (by exact_mod_cast hT_le_n) hn_lt
  have hLseq_mono : ∀ j₁ j₂, j₁ ≤ j₂ → (Lseq j₁).1 ≤ (Lseq j₂).1 := by
    intro j₁ j₂ hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    clear hj
    induction r with
    | zero => simp
    | succ r ih =>
      exact le_trans ih (le_of_lt (hnext_gt (Lseq (j₁ + r)).1 (Lseq (j₁ + r)).2))
  obtain ⟨hstrict_gt, hsum_inc_le⟩ := zerner_scale_step_and_sum hnn
    (fun j ↦ hnext_gt (Lseq j).1 (Lseq j).2) hLseq_mono hfin_top hT_bound (hM₀ M hM_ge_M₀)
  have hsum_gt : (i₀ : ℝ) * ((1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ)) <
      ((hitLevel i ((M + (Lseq i₀).1 : ℕ) : ℤ) x).toNat : ℝ) := by
    have hi₀_pos : 0 < i₀ := by dsimp [i₀]; omega
    have hlt_sum : ∑ _j ∈ Finset.range i₀, (1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ) <
        ∑ j ∈ Finset.range i₀,
          (((Finset.range (M + 1)).filter
            (fun m ↦ visitDiam i m (Lseq j).1 x <
              visitDiam i m (Lseq (j + 1)).1 x)).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
        fun j hj ↦ hstrict_gt j (Finset.mem_range.mp hj)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt_sum
    exact lt_of_lt_of_le hlt_sum (by exact_mod_cast hsum_inc_le)
  have hi₀_gt : 6 / δ < (i₀ : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [i₀]; push_cast; linarith)
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hcontra : (2 / δ) * ((M + 1 : ℕ) : ℝ) < (i₀ : ℝ) * ((1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
    have : 2 / δ < (i₀ : ℝ) * (1 / 3 : ℝ) := by
      have : 6 / δ = 3 * (2 / δ) := by ring
      linarith
    calc (2 / δ) * ((M + 1 : ℕ) : ℝ)
        < ((i₀ : ℝ) * (1 / 3 : ℝ)) * ((M + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_right this hM1_pos
      _ = (i₀ : ℝ) * ((1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ)) := by ring
  linarith

/-! ### 2. Mod-`L` Slab Factorization and Non-Ballistic Coordinate Upper Bound -/

private abbrev BadDiam {d : ℕ} (i : Fin d) (m L c : ℕ) (x : ℕ → Site d) : Prop :=
  hitLevel i ((m + L : ℕ) : ℤ) x ≠ ⊤ ∧ visitDiam i m L x ≤ c

private theorem badDiam_prefix_congr {d : ℕ} (i : Fin d) (m L c t : ℕ)
    {x y : ℕ → Site d} (htx : (m + L : ℤ) ≤ x t i) (hxy : ∀ j ≤ t, x j = y j) :
    BadDiam i m L c x ↔ BadDiam i m L c y := by
  have hcast : ((m + L : ℕ) : ℤ) = (m : ℤ) + (L : ℤ) := by push_cast; ring
  have hle_t : hitLevel i ((m + L : ℕ) : ℤ) x ≤ (t : ℕ∞) :=
    hitLevel_le_coe_of_le i (by omega)
  have hfin_x : hitLevel i ((m + L : ℕ) : ℤ) x ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top t) hle_t
  have hfin_m_x : hitLevel i (m : ℤ) x ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_x (hitLevel_mono i (by omega) x)
  set t₁ := (hitLevel i ((m + L : ℕ) : ℤ) x).toNat
  set t₀ := (hitLevel i (m : ℤ) x).toNat
  have ht₁_eq : hitLevel i ((m + L : ℕ) : ℤ) x = (t₁ : ℕ∞) := (ENat.natCast_toNat hfin_x).symm
  have ht₀_eq : hitLevel i (m : ℤ) x = (t₀ : ℕ∞) := (ENat.natCast_toNat hfin_m_x).symm
  have ht₁_le : t₁ ≤ t := by rwa [ht₁_eq, Nat.cast_le] at hle_t
  have ht₀_le : t₀ ≤ t₁ := by
    have := hitLevel_mono i (show (m : ℤ) ≤ ((m + L : ℕ) : ℤ) by omega) x
    rwa [ht₀_eq, ht₁_eq, Nat.cast_le] at this
  have ht₁_y : hitLevel i ((m + L : ℕ) : ℤ) y = (t₁ : ℕ∞) :=
    (hitLevel_prefix_congr i _ t₁ fun j hj ↦ hxy j (le_trans hj ht₁_le)).mp ht₁_eq
  have ht₀_y : hitLevel i (m : ℤ) y = (t₀ : ℕ∞) :=
    (hitLevel_prefix_congr i _ t₀ fun j hj ↦ hxy j (le_trans hj (le_trans ht₀_le ht₁_le))).mp ht₀_eq
  have hvt_eq : visitTimes i m L x = visitTimes i m L y := by
    ext n
    simp only [visitTimes, ht₀_eq, ht₁_eq, ht₀_y, ht₁_y, ENat.toNat_natCast, Finset.mem_filter,
      Finset.mem_Ico]
    refine and_congr_right fun hn ↦ ?_
    rw [hxy n (le_trans (le_of_lt hn.2) ht₁_le)]
  have hd_eq : visitDiam i m L x = visitDiam i m L y := by
    simp only [visitDiam, hvt_eq, ht₀_eq, ht₀_y]
  have hfin_y : hitLevel i ((m + L : ℕ) : ℤ) y ≠ ⊤ := ht₁_y ▸ ENat.natCast_ne_top t₁
  simp only [BadDiam, hd_eq]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hfin_y, h⟩, fun ⟨_, h⟩ ↦ ⟨hfin_x, h⟩⟩

private theorem measurableSet_badDiam {d : ℕ} (i : Fin d) (m L c : ℕ) :
    MeasurableSet {x : ℕ → Site d | BadDiam i m L c x} := by
  have heq : {x : ℕ → Site d | BadDiam i m L c x} =
      ⋃ t : ℕ, {x | hitLevel i ((m + L : ℕ) : ℤ) x = (t : ℕ∞) ∧ BadDiam i m L c x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hx ↦ ⟨(hitLevel i ((m + L : ℕ) : ℤ) x).toNat,
      (ENat.natCast_toNat hx.1).symm, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
  rw [heq]
  refine MeasurableSet.iUnion fun t ↦ measurableSet_of_prefix_congr t fun x y hxy ↦ ?_
  have hhit := hitLevel_prefix_congr i ((m + L : ℕ) : ℤ) t hxy
  refine ⟨fun ⟨htx, hbx⟩ ↦ ⟨hhit.mp htx, ?_⟩, fun ⟨hty, hby⟩ ↦ ⟨hhit.mpr hty, ?_⟩⟩
  · have hge := ((hitLevel_eq_coe_iff i ((m + L : ℕ) : ℤ) x t).mp htx).1
    exact (badDiam_prefix_congr i m L c t (by exact_mod_cast hge) hxy).mp hbx
  · have hge := ((hitLevel_eq_coe_iff i ((m + L : ℕ) : ℤ) y t).mp hty).1
    exact (badDiam_prefix_congr i m L c t (by exact_mod_cast hge)
      fun j hj ↦ (hxy j hj).symm).mp hby

private theorem badDiam_witness_gap {d : ℕ} {i : Fin d} {x : ℕ → Site d}
    (hnn : IsNearestNeighborPath x) {m L c t : ℕ} (hL : 1 ≤ L)
    (ht : hitLevel i (m : ℤ) x = (t : ℕ∞)) (hbad : BadDiam i m L c x) :
    ∃ r ∈ Finset.Icc 1 (c + 1),
      x t i ≤ x (t + r) i ∧
        hitLevel i ((L - 1 : ℕ) : ℤ) (pathDelta (t + r) x) <
          backtrackTime i (pathDelta (t + r) x) := by
  have hne : (visitTimes i m L x).Nonempty := ⟨_, mem_visitTimes_hitLevel_of_ne_top hnn hL hbad.1⟩
  set s := (visitTimes i m L x).max' hne
  set t₁ := (hitLevel i ((m + L : ℕ) : ℤ) x).toNat
  have ht₁ : hitLevel i ((m + L : ℕ) : ℤ) x = (t₁ : ℕ∞) := (ENat.natCast_toNat hbad.1).symm
  have hs_mem : s ∈ visitTimes i m L x := Finset.max'_mem _ hne
  obtain ⟨hs_ico, hxs⟩ := Finset.mem_filter.mp hs_mem
  obtain ⟨hts_raw, hst₁_raw⟩ := Finset.mem_Ico.mp hs_ico
  have hst₁ : s < t₁ := hst₁_raw
  have ht_toNat : (hitLevel i (m : ℤ) x).toNat = t := by simp [ht]
  have hts : t ≤ s := ht_toNat ▸ hts_raw
  have hs_sub : s - t ≤ c := by
    have hd := hbad.2
    simp only [visitDiam, hne, ↓reduceDIte, ht_toNat] at hd
    exact hd
  have htr : t + (s + 1 - t) = s + 1 := by omega
  have hxt : x t i = (m : ℤ) := hitLevel_nat_coord_eq hnn ht
  have hxt₁ : x t₁ i = (m : ℤ) + (L : ℤ) := by
    have h := hitLevel_nat_coord_eq hnn ht₁
    push_cast at h; exact h
  have habove : ∀ n, s + 1 ≤ n → n ≤ t₁ → (m : ℤ) + 1 ≤ x n i := by
    intro n hsn hnt₁
    by_contra! hle_m
    have hhit_after : ∃ u, n ≤ u ∧ u < t₁ ∧ x u i = (m : ℤ) := by
      rcases eq_or_lt_of_le (show x n i ≤ (m : ℤ) by omega) with heq | hlt_m
      · exact ⟨n, le_rfl, lt_of_le_of_ne hnt₁ (fun h ↦ by rw [h] at heq; omega), heq⟩
      · let S := (Finset.Icc n t₁).filter (fun u ↦ (m : ℤ) ≤ x u i)
        have hSne : S.Nonempty := ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnt₁, le_rfl⟩,
          by omega⟩⟩
        set u := S.min' hSne
        have hu_mem : u ∈ S := Finset.min'_mem S hSne
        obtain ⟨hu_icc, hu_ge⟩ := Finset.mem_filter.mp hu_mem
        obtain ⟨hun, hut₁⟩ := Finset.mem_Icc.mp hu_icc
        have hun_lt : n < u := by
          by_cases hnu : n = u
          · rw [← hnu] at hu_ge; omega
          · exact lt_of_le_of_ne hun hnu
        have hu_prev_not : u - 1 ∉ S := fun hm ↦
          not_le_of_gt (show u - 1 < u by omega) (Finset.min'_le S _ hm)
        have hu_prev_lt : x (u - 1) i < (m : ℤ) := by
          by_contra! hge_p
          exact hu_prev_not (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge_p⟩)
        have hstep1 := abs_sub_coord_le_one_of_isNearestNeighborPath hnn (u - 1) i
        rw [show u - 1 + 1 = u by omega, abs_le] at hstep1
        have hxu_eq : x u i = (m : ℤ) := by omega
        have hut₁_lt : u < t₁ := lt_of_le_of_ne hut₁ fun hut_eq ↦ by
          rw [hut_eq] at hxu_eq; omega
        exact ⟨u, le_of_lt hun_lt, hut₁_lt, hxu_eq⟩
    obtain ⟨u, hnu, hut₁, hxu⟩ := hhit_after
    have hu_vt : u ∈ visitTimes i m L x := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by rw [ht_toNat]; omega, hut₁⟩, hxu⟩
    have := Finset.le_max' _ _ hu_vt
    omega
  have hxs1_ge : (m : ℤ) + 1 ≤ x (s + 1) i := habove (s + 1) le_rfl (by omega)
  have hxs1_eq : x (s + 1) i = (m : ℤ) + 1 := by
    have hstep1 := abs_sub_coord_le_one_of_isNearestNeighborPath hnn s i
    rw [abs_le] at hstep1; omega
  refine ⟨s + 1 - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [htr]; omega, ?_⟩
  rw [htr, hitLevel_lt_backtrackTime_iff]
  refine ⟨t₁ - (s + 1), ?_, fun k hk ↦ ?_⟩
  · rw [hitLevel_eq_coe_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp only [pathDelta_apply, Pi.sub_apply, show s + 1 + (t₁ - (s + 1)) = t₁ by omega,
        hxt₁, hxs1_eq]
      omega
    · have hj_lt : s + 1 + j < t₁ := by omega
      have hlt_t₁ := ((hitLevel_eq_coe_iff i ((m + L : ℕ) : ℤ) x t₁).mp ht₁).2 (s + 1 + j) hj_lt
      simp only [pathDelta_apply, Pi.sub_apply, hxs1_eq]
      omega
  · simp only [pathDelta_apply, Pi.sub_apply, add_zero, sub_self, sub_nonneg]
    have hk_ge := habove (s + 1 + k) (by omega) (by omega)
    omega

private theorem annealed_biInter_badDiam_le_pow {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    {L rem c : ℕ} (hL : 1 ≤ L) (A : Finset ℕ) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
        {x | ∀ q ∈ A, BadDiam i (q * L + rem) L c x} ≤
      ((∑ r ∈ Finset.Icc 1 (c + 1), (Fintype.card (Step d) : ℝ≥0∞) ^ r) *
        annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
          {y | hitLevel i ((L - 1 : ℕ) : ℤ) y < backtrackTime i y}) ^ A.card := by
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  let P := annealedPathLaw Q
  have : NeZero d := neZero_of_measure_localEnv ν
  let C : Set (ℕ → Site d) := {y | hitLevel i ((L - 1 : ℕ) : ℤ) y < backtrackTime i y}
  let η : ℝ≥0∞ := (∑ r ∈ Finset.Icc 1 (c + 1), (Fintype.card (Step d) : ℝ≥0∞) ^ r) * P C
  have hC_meas : MeasurableSet C := measurableSet_hitLevel_lt_backtrackTime i _
  suffices ∀ n : ℕ, ∀ B : Finset ℕ, B.card = n →
      P {x | ∀ q ∈ B, BadDiam i (q * L + rem) L c x} ≤ η ^ n from this A.card A rfl
  intro n
  induction n with
  | zero =>
    intro B hB0
    rw [Finset.card_eq_zero.mp hB0, pow_zero]
    exact le_trans (measure_mono (Set.subset_univ _)) (by simp [P])
  | succ n ih =>
    intro B hBn
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    let q_max := B.max' hBne
    let B' := B.erase q_max
    have hB'_card : B'.card = n := by
      dsimp only [B']
      rw [Finset.card_erase_of_mem (Finset.max'_mem B hBne)]; omega
    let m_star := q_max * L + rem
    let P_t (t : ℕ) (x : ℕ → Site d) : Prop :=
      hitLevel i (m_star : ℤ) x = (t : ℕ∞) ∧ ∀ q ∈ B', BadDiam i (q * L + rem) L c x
    have hPt_congr (t : ℕ) : ∀ x y : ℕ → Site d, (∀ j ≤ t, x j = y j) → (P_t t x ↔ P_t t y) := by
      intro x y hxy
      have hh := hitLevel_prefix_congr i (m_star : ℤ) t hxy
      refine ⟨fun ⟨htx, hbx⟩ ↦ ⟨hh.mp htx, fun q hq ↦ ?_⟩,
        fun ⟨hty, hby⟩ ↦ ⟨hh.mpr hty, fun q hq ↦ ?_⟩⟩
      · have hq_lt : q < q_max := lt_of_le_of_ne (Finset.le_max' B q (Finset.mem_erase.mp hq).2)
          (Finset.mem_erase.mp hq).1
        have hm_le : (q * L + rem) + L ≤ m_star := by
          dsimp [m_star]; calc q * L + rem + L = (q + 1) * L + rem := by ring
            _ ≤ q_max * L + rem := Nat.add_le_add_right (Nat.mul_le_mul_right L hq_lt) rem
        have hge := ((hitLevel_eq_coe_iff i (m_star : ℤ) x t).mp htx).1
        exact (badDiam_prefix_congr i (q * L + rem) L c t (by omega) hxy).mp (hbx q hq)
      · have hq_lt : q < q_max := lt_of_le_of_ne (Finset.le_max' B q (Finset.mem_erase.mp hq).2)
          (Finset.mem_erase.mp hq).1
        have hm_le : (q * L + rem) + L ≤ m_star := by
          dsimp [m_star]; calc q * L + rem + L = (q + 1) * L + rem := by ring
            _ ≤ q_max * L + rem := Nat.add_le_add_right (Nat.mul_le_mul_right L hq_lt) rem
        have hge := ((hitLevel_eq_coe_iff i (m_star : ℤ) y t).mp hty).1
        exact (badDiam_prefix_congr i (q * L + rem) L c t (by omega)
          fun j hj ↦ (hxy j hj).symm).mp (hby q hq)
    have hsub : {x | IsNearestNeighborPath x ∧ ∀ q ∈ B, BadDiam i (q * L + rem) L c x} ⊆
        ⋃ t : ℕ, ⋃ r ∈ Finset.Icc 1 (c + 1),
          {x | P_t t x ∧ x t i ≤ x (t + r) i ∧ pathDelta (t + r) x ∈ C} := by
      rintro x ⟨hnn, hBx⟩
      have hbad_max : BadDiam i m_star L c x := hBx q_max (Finset.max'_mem B hBne)
      have hm_fin : hitLevel i (m_star : ℤ) x ≠ ⊤ :=
        ne_top_of_le_ne_top hbad_max.1 (hitLevel_mono i (by omega) x)
      set t := (hitLevel i (m_star : ℤ) x).toNat
      have ht : hitLevel i (m_star : ℤ) x = (t : ℕ∞) := (ENat.natCast_toNat hm_fin).symm
      obtain ⟨r, hr_mem, hxt_le, hC_mem⟩ := badDiam_witness_gap hnn hL ht hbad_max
      exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion₂.mpr ⟨r, hr_mem,
        ⟨ht, fun q hq ↦ hBx q (Finset.mem_of_mem_erase hq)⟩, hxt_le, hC_mem⟩⟩
    have hnn0 : P {x | ¬ IsNearestNeighborPath x} = 0 :=
      ae_iff.mp (ae_isNearestNeighborPath_annealedPathLaw Q)
    have hP_eq_nn : P {x | ∀ q ∈ B, BadDiam i (q * L + rem) L c x} ≤
        P {x | IsNearestNeighborPath x ∧ ∀ q ∈ B, BadDiam i (q * L + rem) L c x} := by
      calc P {x | ∀ q ∈ B, BadDiam i (q * L + rem) L c x}
          ≤ P ({x | IsNearestNeighborPath x ∧ ∀ q ∈ B, BadDiam i (q * L + rem) L c x} ∪
              {x | ¬ IsNearestNeighborPath x}) :=
            measure_mono fun x hx ↦ by
              by_cases h : IsNearestNeighborPath x
              · exact Or.inl ⟨h, hx⟩
              · exact Or.inr h
        _ ≤ P {x | IsNearestNeighborPath x ∧ ∀ q ∈ B, BadDiam i (q * L + rem) L c x} + 0 := by
            rw [← hnn0]; exact measure_union_le _ _
        _ = _ := add_zero _
    have h_step_t (t : ℕ) :
        P (⋃ r ∈ Finset.Icc 1 (c + 1),
            {x | P_t t x ∧ x t i ≤ x (t + r) i ∧ pathDelta (t + r) x ∈ C}) ≤
          η * P {x | P_t t x} := by
      calc P (⋃ r ∈ Finset.Icc 1 (c + 1),
              {x | P_t t x ∧ x t i ≤ x (t + r) i ∧ pathDelta (t + r) x ∈ C})
          ≤ ∑ r ∈ Finset.Icc 1 (c + 1),
              P {x | P_t t x ∧ x t i ≤ x (t + r) i ∧ pathDelta (t + r) x ∈ C} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ r ∈ Finset.Icc 1 (c + 1),
              ((Fintype.card (Step d) : ℝ≥0∞) ^ r) * P {x | P_t t x} * P C := by
            refine Finset.sum_le_sum fun r _ ↦
              annealedPathLaw_prefix_gap_le_of_nonneg_local i ν t r (hPt_congr t)
                (fun x _ hx j hj ↦ lt_of_lt_of_le
                  (((hitLevel_eq_coe_iff i (m_star : ℤ) x t).mp hx.1).2 j hj)
                  ((hitLevel_eq_coe_iff i (m_star : ℤ) x t).mp hx.1).1)
                hC_meas (fun _ _ hω ↦ quenchedPathLaw_hitLevel_lt_backtrackTime_congr hω _)
        _ = η * P {x | P_t t x} := by
            dsimp only [η]
            simp only [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ac_rfl
    have hsum_Pt : ∑' t : ℕ, P {x | P_t t x} ≤
        P {x | ∀ q ∈ B', BadDiam i (q * L + rem) L c x} := by
      have hPt_disj : Pairwise fun t₁ t₂ : ℕ ↦ Disjoint {x | P_t t₁ x} {x | P_t t₂ x} :=
        fun _ _ h12 ↦ Set.disjoint_left.mpr fun _ hx1 hx2 ↦
          h12 (ENat.natCast_inj.mp (hx1.1.symm.trans hx2.1))
      rw [← measure_iUnion hPt_disj fun t ↦ measurableSet_of_prefix_congr t (hPt_congr t)]
      exact measure_mono fun x hx ↦ let ⟨_, ht⟩ := Set.mem_iUnion.mp hx; ht.2
    calc P {x | ∀ q ∈ B, BadDiam i (q * L + rem) L c x}
        ≤ P (⋃ t : ℕ, ⋃ r ∈ Finset.Icc 1 (c + 1),
            {x | P_t t x ∧ x t i ≤ x (t + r) i ∧ pathDelta (t + r) x ∈ C}) :=
          le_trans hP_eq_nn (measure_mono hsub)
      _ ≤ ∑' t : ℕ, P (⋃ r ∈ Finset.Icc 1 (c + 1),
            {x | P_t t x ∧ x t i ≤ x (t + r) i ∧ pathDelta (t + r) x ∈ C}) :=
          measure_iUnion_le _
      _ ≤ ∑' t : ℕ, η * P {x | P_t t x} := tsum_le_tsum h_step_t
      _ = η * ∑' t : ℕ, P {x | P_t t x} := ENNReal.tsum_mul_left
      _ ≤ η * P {x | ∀ q ∈ B', BadDiam i (q * L + rem) L c x} := mul_le_mul_right hsum_Pt η
      _ ≤ η * η ^ n := mul_le_mul_right (ih B' hB'_card) η
      _ = η ^ (n + 1) := by rw [pow_succ']

private theorem two_mul_le_two_pow_succ (k : ℕ) (hk : 1 ≤ k) : 2 * (k + 1) ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · decide
    · have := ih (by omega)
      calc 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by ring
        _ ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := le_trans (by decide : 2 ≤ 2 ^ 1)
            (Nat.pow_le_pow_right (by omega) (by omega))
          omega
        _ = 2 ^ (m + 1 + 1) := by ring

private theorem pow_le_descFactorial_of_two_mul_le {s k : ℕ}
    (hs : 2 * (k + 1) ≤ s) (h2k : 2 ^ (k + 1) ≤ s) :
    (2 ^ k) ^ (k + 1) ≤ s.descFactorial (k + 1) := by
  have haux : ∀ r ≤ k + 1, (2 ^ k) ^ r ≤ s.descFactorial r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Nat.descFactorial_succ]
      have hsub : 2 ^ k ≤ s - r := by
        have h2pow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
        omega
      exact Nat.mul_le_mul hsub (ih (by omega))
  exact haux (k + 1) le_rfl

private theorem measure_dyadic_bad_tail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} [∀ x : Ω, DecidablePred fun q ↦ x ∈ E q]
    (hE_meas : ∀ q, MeasurableSet (E q))
    {η : ℝ≥0∞} (hinter : ∀ A : Finset ℕ, μ {x | ∀ q ∈ A, x ∈ E q} ≤ η ^ A.card)
    {k : ℕ} (hk : 1 ≤ k) :
    μ {x | 2 ^ (k + 1) ≤
        ((Finset.range (2 ^ (k + 4))).filter (fun q ↦ x ∈ E q)).card} ≤
      ((16 : ℝ≥0∞) * η) ^ (k + 1) := by
  set Q := 2 ^ (k + 4)
  set m := k + 1
  set s₀ := 2 ^ (k + 1)
  let cnt (x : Ω) : ℕ := ((Finset.range Q).filter (fun q ↦ x ∈ E q)).card
  let f (x : Ω) : ℝ≥0∞ := ((cnt x).choose m : ℝ≥0∞)
  have hpointwise : ∀ x : Ω, f x = ∑ A ∈ (Finset.range Q).powersetCard m,
      {y : Ω | ∀ q ∈ A, y ∈ E q}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
    dsimp only [f, cnt]
    rw [← Finset.card_powersetCard m ((Finset.range Q).filter (fun q ↦ x ∈ E q))]
    have hpow_eq : ((Finset.range Q).filter (fun q ↦ x ∈ E q)).powersetCard m =
        ((Finset.range Q).powersetCard m).filter (fun A ↦ ∀ q ∈ A, x ∈ E q) := by
      ext A
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      exact ⟨fun ⟨hsub, hcard⟩ ↦ ⟨⟨fun q hq ↦ (hsub hq).1, hcard⟩, fun q hq ↦ (hsub hq).2⟩,
        fun ⟨⟨hsub, hcard⟩, hall⟩ ↦ ⟨fun q hq ↦ ⟨hsub hq, hall q hq⟩, hcard⟩⟩
    rw [hpow_eq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs with hA
    · rw [Nat.cast_one, Set.indicator_of_mem (show x ∈ {y | ∀ q ∈ A, y ∈ E q} from hA)]
    · rw [Nat.cast_zero, Set.indicator_of_notMem (show x ∉ {y | ∀ q ∈ A, y ∈ E q} from hA)]
  have hA_meas (A : Finset ℕ) : MeasurableSet {y : Ω | ∀ q ∈ A, y ∈ E q} := by
    have heq : {y : Ω | ∀ q ∈ A, y ∈ E q} = ⋂ q ∈ A, E q := by ext y; simp
    rw [heq]
    exact MeasurableSet.biInter A.countable_toSet fun q _ ↦ hE_meas q
  have hf_meas : Measurable f := by
    rw [funext hpointwise]
    exact Finset.measurable_sum _ fun A _ ↦ measurable_const.indicator (hA_meas A)
  have hlint_le : ∫⁻ x, f x ∂μ ≤ (Q.choose m : ℝ≥0∞) * η ^ m := by
    simp only [hpointwise]
    have hsum_lint : ∀ S : Finset (Finset ℕ),
        ∫⁻ x, ∑ A ∈ S, {y : Ω | ∀ q ∈ A, y ∈ E q}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ =
          ∑ A ∈ S, μ {y : Ω | ∀ q ∈ A, y ∈ E q} := fun S ↦ by
      refine Finset.cons_induction_on S (by simp) fun A S _ ih ↦ ?_
      simp_rw [Finset.sum_cons]
      rw [lintegral_add_left (measurable_const.indicator (hA_meas A)),
        lintegral_indicator_const (hA_meas A) 1, one_mul, ih]
    rw [hsum_lint]
    calc ∑ A ∈ (Finset.range Q).powersetCard m, μ {y : Ω | ∀ q ∈ A, y ∈ E q}
        ≤ ∑ A ∈ (Finset.range Q).powersetCard m, η ^ m := by
          refine Finset.sum_le_sum fun A hA ↦ ?_
          have hc := (Finset.mem_powersetCard.mp hA).2
          simpa [hc] using hinter A
      _ = (Q.choose m : ℝ≥0∞) * η ^ m := by
          simp [Finset.card_powersetCard]
  have hmarkov : (s₀.choose m : ℝ≥0∞) * μ {x | s₀ ≤ cnt x} ≤ (Q.choose m : ℝ≥0∞) * η ^ m := by
    have hsub_m : {x : Ω | s₀ ≤ cnt x} ⊆ {x : Ω | (s₀.choose m : ℝ≥0∞) ≤ f x} := by
      intro x (hx : s₀ ≤ cnt x)
      change (s₀.choose m : ℝ≥0∞) ≤ ((cnt x).choose m : ℝ≥0∞)
      exact Nat.cast_le.mpr (Nat.choose_le_choose m hx)
    calc (s₀.choose m : ℝ≥0∞) * μ {x | s₀ ≤ cnt x}
        ≤ (s₀.choose m : ℝ≥0∞) * μ {x | (s₀.choose m : ℝ≥0∞) ≤ f x} :=
          mul_le_mul_right (measure_mono hsub_m) _
      _ ≤ ∫⁻ x, f x ∂μ := mul_meas_ge_le_lintegral hf_meas _
      _ ≤ (Q.choose m : ℝ≥0∞) * η ^ m := hlint_le
  have hlow_nat : (2 ^ k) ^ m ≤ m.factorial * s₀.choose m := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact pow_le_descFactorial_of_two_mul_le (two_mul_le_two_pow_succ k hk) le_rfl
  have hhigh_nat : m.factorial * Q.choose m ≤ 16 ^ m * (2 ^ k) ^ m := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have hQ : Q = 16 * 2 ^ k := by dsimp [Q]; ring
    calc Q.descFactorial m ≤ Q ^ m := Nat.descFactorial_le_pow Q m
      _ = 16 ^ m * (2 ^ k) ^ m := by rw [hQ, mul_pow]
  let C_k : ℝ≥0∞ := ((2 ^ k) ^ m : ℕ)
  have hCk_ne0 : C_k ≠ 0 := by dsimp [C_k]; positivity
  have hCk_top : C_k ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmul_ineq : C_k * μ {x | s₀ ≤ cnt x} ≤ C_k * ((16 : ℝ≥0∞) * η) ^ m := by
    calc C_k * μ {x | s₀ ≤ cnt x}
        ≤ ((m.factorial * s₀.choose m : ℕ) : ℝ≥0∞) * μ {x | s₀ ≤ cnt x} :=
          mul_le_mul_left (Nat.cast_le.mpr hlow_nat) _
      _ = (m.factorial : ℝ≥0∞) * ((s₀.choose m : ℝ≥0∞) * μ {x | s₀ ≤ cnt x}) := by
          push_cast; ac_rfl
      _ ≤ (m.factorial : ℝ≥0∞) * ((Q.choose m : ℝ≥0∞) * η ^ m) :=
          mul_le_mul_right hmarkov _
      _ = ((m.factorial * Q.choose m : ℕ) : ℝ≥0∞) * η ^ m := by push_cast; ac_rfl
      _ ≤ ((16 ^ m * (2 ^ k) ^ m : ℕ) : ℝ≥0∞) * η ^ m :=
          mul_le_mul_left (Nat.cast_le.mpr hhigh_nat) _
      _ = C_k * ((16 : ℝ≥0∞) * η) ^ m := by
          dsimp only [C_k]; rw [mul_pow]; push_cast; ring
  calc μ {x | s₀ ≤ cnt x}
      = C_k⁻¹ * (C_k * μ {x | s₀ ≤ cnt x}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hCk_ne0 hCk_top, one_mul]
    _ ≤ C_k⁻¹ * (C_k * ((16 : ℝ≥0∞) * η) ^ m) := mul_le_mul_right hmul_ineq _
    _ = ((16 : ℝ≥0∞) * η) ^ m := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hCk_ne0 hCk_top, one_mul]

private theorem eventually_card_lt_third_of_dyadic_rem {P : ℕ → Prop} [DecidablePred P]
    {L : ℕ} (hL : 1 ≤ L)
    (hrem : ∀ rem ∈ Finset.range L, ∀ᶠ k in atTop,
      ((Finset.range (2 ^ (k + 4))).filter (fun q ↦ P (q * L + rem))).card < 2 ^ (k + 1)) :
    ∀ᶠ M in atTop,
      (((Finset.range (M + 1)).filter P).card : ℝ) < (1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ) := by
  have hev_k : ∀ᶠ k in atTop, ∀ rem ∈ Finset.range L,
      ((Finset.range (2 ^ (k + 4))).filter (fun q ↦ P (q * L + rem))).card < 2 ^ (k + 1) :=
    Filter.eventually_all_finset (Finset.range L) |>.mpr hrem
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_k
  rw [Filter.eventually_atTop]
  refine ⟨L * 2 ^ (K₀ + 4), fun M hM ↦ ?_⟩
  let S_k := (Finset.range (M + 2)).filter (fun k ↦ L * 2 ^ (k + 4) ≤ M + 1)
  have hK₀_mem : K₀ ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have h1 : K₀ < 2 ^ (K₀ + 4) := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : 2 ^ (K₀ + 4) ≤ L * 2 ^ (K₀ + 4) := Nat.le_mul_of_pos_left _ hL
    omega), by omega⟩
  have hSk_ne : S_k.Nonempty := ⟨K₀, hK₀_mem⟩
  set k := S_k.max' hSk_ne
  have hk_low : L * 2 ^ (k + 4) ≤ M + 1 := (Finset.mem_filter.mp (Finset.max'_mem S_k hSk_ne)).2
  have hk_ge_K₀ : K₀ ≤ k := Finset.le_max' S_k K₀ hK₀_mem
  have hk_up : M + 1 < L * 2 ^ ((k + 1) + 4) := by
    by_contra! hge
    have hk1_lt : k + 1 < M + 2 := by
      have h1 : k + 1 < 2 ^ ((k + 1) + 4) := lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : 2 ^ ((k + 1) + 4) ≤ L * 2 ^ ((k + 1) + 4) := Nat.le_mul_of_pos_left _ hL
      omega
    have hle_max : k + 1 ≤ k := Finset.le_max' S_k (k + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hge⟩)
    omega
  have hcard_split : ((Finset.range (M + 1)).filter P).card ≤
      ∑ rem ∈ Finset.range L,
        ((Finset.range (2 ^ ((k + 1) + 4))).filter (fun q ↦ P (q * L + rem))).card := by
    let U := (Finset.range L).sigma fun _ ↦ Finset.range (2 ^ ((k + 1) + 4))
    calc ((Finset.range (M + 1)).filter P).card
        ≤ (U.filter (fun p ↦ P (p.2 * L + p.1))).card := by
          refine Finset.card_le_card_of_injOn (fun m ↦ ⟨m % L, m / L⟩) (fun m hm ↦ ?_)
            (fun m₁ _ m₂ _ heq ↦ ?_)
          · obtain ⟨hm_r, hbm⟩ := Finset.mem_filter.mp hm
            have hm_lt : m < L * 2 ^ ((k + 1) + 4) :=
              lt_of_lt_of_le (Finset.mem_range.mp hm_r) hk_up.le
            have hdiv_lt : m / L < 2 ^ ((k + 1) + 4) := Nat.div_lt_of_lt_mul hm_lt
            have hmod_lt : m % L < L := Nat.mod_lt m hL
            have hdecomp : m / L * L + m % L = m := by
              have := Nat.div_add_mod m L; linarith [mul_comm L (m / L)]
            exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hmod_lt,
              Finset.mem_range.mpr hdiv_lt⟩, by rwa [hdecomp]⟩
          · injection heq with hmod hdiv
            have h1 := Nat.div_add_mod m₁ L
            rw [hdiv, hmod] at h1
            exact h1.symm.trans (Nat.div_add_mod m₂ L)
      _ = ∑ rem ∈ Finset.range L,
            ((Finset.range (2 ^ ((k + 1) + 4))).filter (fun q ↦ P (q * L + rem))).card := by
          dsimp only [U]
          simp_rw [Finset.card_filter]
          exact Finset.sum_sigma _ _ _
  have hsum_lt : ∑ rem ∈ Finset.range L,
      ((Finset.range (2 ^ ((k + 1) + 4))).filter (fun q ↦ P (q * L + rem))).card ≤
      L * 2 ^ (k + 2) := by
    calc ∑ rem ∈ Finset.range L,
            ((Finset.range (2 ^ ((k + 1) + 4))).filter (fun q ↦ P (q * L + rem))).card
        ≤ ∑ _rem ∈ Finset.range L, 2 ^ (k + 2) :=
          Finset.sum_le_sum fun rem hrem ↦ le_of_lt (hK₀ (k + 1) (by omega) rem hrem)
      _ = L * 2 ^ (k + 2) := by simp
  have hbound_nat : 4 * ((Finset.range (M + 1)).filter P).card ≤ M + 1 := by
    have h1 : 4 * (L * 2 ^ (k + 2)) = L * 2 ^ (k + 4) := by ring
    have h2 := le_trans hcard_split hsum_lt
    omega
  have hbound_R : 4 * (((Finset.range (M + 1)).filter P).card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
    exact_mod_cast hbound_nat
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  linarith

private theorem ae_eventually_card_badDiam_lt_third_of_backtrack_zero {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    (hbt0 : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {y | backtrackTime i y = ⊤} = 0) (c : ℕ) :
    ∃ L : ℕ, 1 ≤ L ∧
      ∀ᵐ x ∂annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν),
        ∀ᶠ M in atTop,
          (((Finset.range (M + 1)).filter (fun m ↦ BadDiam i m L c x)).card : ℝ) <
            (1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ) := by
  let P := annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
  let C_esc (n : ℕ) : Set (ℕ → Site d) :=
    {y | hitLevel i ((n + 1 : ℕ) : ℤ) y < backtrackTime i y}
  have hanti : Antitone C_esc := fun n₁ n₂ hn y hy ↦
    lt_of_le_of_lt (hitLevel_mono i (by omega) y) hy
  have hinter_sub : (⋂ n : ℕ, C_esc n) ⊆ {y | backtrackTime i y = ⊤} := by
    intro y hy
    by_contra hne
    set b := (backtrackTime i y).toNat
    have hb : backtrackTime i y = (b : ℕ∞) := (ENat.natCast_toNat hne).symm
    let M_y : ℤ := ((Finset.range (b + 1)).image (fun j ↦ y j i)).max' (by simp)
    set n₀ : ℕ := (max M_y 0).toNat
    have hy_n₀ : hitLevel i ((n₀ + 1 : ℕ) : ℤ) y < (b : ℕ∞) := by
      have hmem : hitLevel i ((n₀ + 1 : ℕ) : ℤ) y < backtrackTime i y := Set.mem_iInter.mp hy n₀
      rwa [hb] at hmem
    have hfin_h : hitLevel i ((n₀ + 1 : ℕ) : ℤ) y ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top b) hy_n₀.le
    set u := (hitLevel i ((n₀ + 1 : ℕ) : ℤ) y).toNat
    have hu : hitLevel i ((n₀ + 1 : ℕ) : ℤ) y = (u : ℕ∞) := (ENat.natCast_toNat hfin_h).symm
    have hub : u < b := ENat.natCast_lt_natCast.mp (hu ▸ hy_n₀)
    have hyu_ge := ((hitLevel_eq_coe_iff i ((n₀ + 1 : ℕ) : ℤ) y u).mp hu).1
    have hyu_le : y u i ≤ M_y :=
      Finset.le_max' ((Finset.range (b + 1)).image (fun j ↦ y j i)) (y u i)
        (Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr (by omega), rfl⟩)
    have : M_y ≤ (n₀ : ℤ) := by
      have : (n₀ : ℤ) = max M_y 0 := Int.toNat_of_nonneg (le_max_right _ _)
      omega
    omega
  have hinter_zero : P (⋂ n : ℕ, C_esc n) = 0 := measure_mono_null hinter_sub hbt0
  have htend_zero : Tendsto (fun n : ℕ ↦ P (C_esc n)) atTop (𝓝 0) := by
    rw [← hinter_zero]
    exact MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_hitLevel_lt_backtrackTime i _).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  let W : ℝ≥0∞ := 16 * ∑ r ∈ Finset.Icc 1 (c + 1), (Fintype.card (Step d) : ℝ≥0∞) ^ r
  have hW_top : W ≠ ⊤ := ENNReal.mul_ne_top (by simp)
    (ENNReal.sum_ne_top.mpr fun r _ ↦ ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  have htend_mul : Tendsto (fun n : ℕ ↦ W * P (C_esc n)) atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul htend_zero (Or.inr hW_top)
  have hev_half : ∀ᶠ n in atTop, W * P (C_esc n) < (2⁻¹ : ℝ≥0∞) :=
    htend_mul.eventually (Iio_mem_nhds (by simp))
  obtain ⟨n₀, hn₀⟩ := hev_half.exists
  let L := n₀ + 2
  refine ⟨L, by omega, ?_⟩
  have hL_sub : L - 1 = n₀ + 1 := by omega
  let η : ℝ≥0∞ := (∑ r ∈ Finset.Icc 1 (c + 1), (Fintype.card (Step d) : ℝ≥0∞) ^ r) *
    P {y | hitLevel i ((L - 1 : ℕ) : ℤ) y < backtrackTime i y}
  have h16η : (16 : ℝ≥0∞) * η ≤ 2⁻¹ := by
    have heq_W : (16 : ℝ≥0∞) * η = W * P (C_esc n₀) := by
      dsimp only [W, η, C_esc]; rw [hL_sub]; ac_rfl
    rw [heq_W]; exact le_of_lt hn₀
  have hae_rem : ∀ rem ∈ Finset.range L, ∀ᵐ x ∂P, ∀ᶠ k in atTop,
      ((Finset.range (2 ^ (k + 4))).filter (fun q ↦ BadDiam i (q * L + rem) L c x)).card <
        2 ^ (k + 1) := by
    intro rem _
    let B_bad (k : ℕ) : Set (ℕ → Site d) :=
      if k = 0 then ∅
      else {x | 2 ^ (k + 1) ≤
        ((Finset.range (2 ^ (k + 4))).filter (fun q ↦ BadDiam i (q * L + rem) L c x)).card}
    have htsum_ne_top : (∑' k : ℕ, P (B_bad k)) ≠ ⊤ := by
      have hle_geom : ∀ k : ℕ, P (B_bad k) ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [B_bad]
        · simp only [B_bad, hk0, ↓reduceIte]
          calc P {x | 2 ^ (k + 1) ≤
                  ((Finset.range (2 ^ (k + 4))).filter
                    (fun q ↦ BadDiam i (q * L + rem) L c x)).card}
              ≤ ((16 : ℝ≥0∞) * η) ^ (k + 1) :=
                measure_dyadic_bad_tail_le P
                  (fun q ↦ measurableSet_badDiam i (q * L + rem) L c)
                  (fun A ↦ annealed_biInter_badDiam_le_pow i ν (by omega) A)
                  (Nat.pos_of_ne_zero hk0)
            _ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := pow_le_pow_left' h16η (k + 1)
            _ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
                rw [pow_succ']
                exact mul_le_of_le_one_left' (by norm_num)
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_geom)
      rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_ne_top
    filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with x hx
    filter_upwards [hx, eventually_ge_atTop 1] with k hk_not hk1
    have hk0 : k ≠ 0 := by omega
    simp only [B_bad, hk0, ↓reduceIte, Set.mem_ofPred_eq] at hk_not
    exact Nat.lt_of_not_ge hk_not
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range L))).mpr hae_rem] with x hx
  exact eventually_card_lt_third_of_dyadic_rem (by omega) hx

/-- **Non-Ballistic Coordinate Upper Bound**: for every coordinate `i : Fin d`, every single-site
probability measure `ν` on `LocalEnv d`, and every `ε > 0`, under
`annealedPathLaw (Measure.infinitePi fun _ ↦ ν)` almost every trajectory not diverging to `+∞` in
coordinate `i` eventually satisfies `(n : ℝ)⁻¹ * (x n i : ℝ) ≤ ε`. -/
theorem ae_eventually_coord_div_le_of_not_tendsto_atTop {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν),
      ¬ Tendsto (fun n : ℕ ↦ x n i) atTop atTop →
        ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (x n i : ℝ) ≤ ε := by
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  let P := annealedPathLaw Q
  by_cases hbt : P {y | backtrackTime i y = ⊤} = 0
  · have hae_c : ∀ c : ℕ, ∀ᵐ x ∂P, ∃ L : ℕ, 1 ≤ L ∧ ∀ᶠ M in atTop,
        (((Finset.range (M + 1)).filter
          (fun m ↦ hitLevel i ((m + L : ℕ) : ℤ) x ≠ ⊤ ∧ visitDiam i m L x ≤ c)).card : ℝ) <
          (1 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ) := fun c ↦ by
      obtain ⟨L, hL1, haeL⟩ := ae_eventually_card_badDiam_lt_third_of_backtrack_zero i ν hbt c
      exact haeL.mono fun x hx ↦ ⟨L, hL1, hx⟩
    filter_upwards [ae_isNearestNeighborPath_annealedPathLaw Q, ae_all_iff.mpr hae_c] with
      x hnn hxc _
    by_contra hnot_ev
    obtain ⟨c, hc⟩ := zerner_visitDiam_density_pos hnn hε hnot_ev
    obtain ⟨L, hL1, hL_ev⟩ := hxc c
    exact hc L hL1 hL_ev
  · have hunb_null : ∀ᵐ x ∂P,
        ¬ ((∀ m : ℤ, ∃ n : ℕ, m ≤ x n i) ∧ ¬ Tendsto (fun n : ℕ ↦ x n i) atTop atTop) :=
      ae_iff.mpr (by simpa only [Classical.not_not] using
        annealed_unbounded_not_transient_eq_zero i ν hbt)
    filter_upwards [hunb_null] with x hx hnot_tr
    have hbdd : ¬ ∀ m : ℤ, ∃ n : ℕ, m ≤ x n i := fun hunb ↦ hx ⟨hunb, hnot_tr⟩
    push Not at hbdd
    obtain ⟨M_ub, hM_ub⟩ := hbdd
    have hlim0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (M_ub : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (M_ub : ℝ)
    filter_upwards [hlim0.eventually (Iic_mem_nhds hε), eventually_ge_atTop 1] with n hn _
    have hle : (x n i : ℝ) ≤ (M_ub : ℝ) := by exact_mod_cast le_of_lt (hM_ub n)
    exact le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) hn

/-! ### 3. Coordinate Reflection Equivariance -/

/-- Lattice reflection flipping the sign of coordinate `i : Fin d`. -/
def flipSite {d : ℕ} (i : Fin d) (z : Site d) : Site d := Function.update z i (-z i)

/-- Step reflection reversing the sign of axis-`i` steps and fixing orthogonal steps. -/
def flipStep {d : ℕ} (i : Fin d) (e : Step d) : Step d :=
  if e.1 = i then (e.1, !e.2) else e

/-- Local environment reflection pushing a local step measure forward along `flipStep i`. -/
def flipLocalEnv {d : ℕ} (i : Fin d) (μ : LocalEnv d) : LocalEnv d :=
  ⟨(μ : Measure (Step d)).map (flipStep i),
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance⟩

/-- Full environment reflection Conjugating site lookup by `flipSite i` and local step laws by
`flipLocalEnv i`. -/
def flipEnv {d : ℕ} (i : Fin d) (ω : Env d) : Env d :=
  fun z ↦ flipLocalEnv i (ω (flipSite i z))

/-- Trajectory reflection applying `flipSite i` at each time step. -/
def flipPath {d : ℕ} (i : Fin d) (x : ℕ → Site d) : ℕ → Site d :=
  fun n ↦ flipSite i (x n)

/-- Evaluating `flipSite i z` at `i` negates `z i`. -/
@[simp] theorem flipSite_apply_self {d : ℕ} (i : Fin d) (z : Site d) :
    flipSite i z i = -z i := by simp [flipSite]

/-- Evaluating `flipPath i x` at time `n` and coordinate `i` negates `x n i`. -/
@[simp] theorem flipPath_apply_self {d : ℕ} (i : Fin d) (x : ℕ → Site d) (n : ℕ) :
    flipPath i x n i = -x n i := by simp [flipPath]

/-- `flipSite i` is an involution on `Site d`. -/
@[simp] theorem flipSite_flipSite {d : ℕ} (i : Fin d) (z : Site d) :
    flipSite i (flipSite i z) = z := by
  ext j; by_cases hj : j = i <;> simp [flipSite, hj]

private theorem flipSite_zero {d : ℕ} (i : Fin d) : flipSite i (0 : Site d) = 0 := by
  ext j; by_cases hj : j = i <;> simp [flipSite, hj]

private theorem flipSite_sub {d : ℕ} (i : Fin d) (x y : Site d) :
    flipSite i (x - y) = flipSite i x - flipSite i y := by
  ext j; by_cases hj : j = i <;> simp [flipSite, hj]; ring

private theorem stepVec_flipStep {d : ℕ} (i : Fin d) (e : Step d) :
    stepVec d (flipStep i e) = flipSite i (stepVec d e) := by
  ext j
  rcases e with ⟨k, b⟩
  by_cases hki : k = i
  · subst hki
    by_cases hjk : j = k
    · subst hjk; cases b <;> simp [flipStep, flipSite]
    · simp [flipStep, flipSite, hjk]
  · by_cases hji : j = i
    · subst hji; simp [flipStep, flipSite, hki, Ne.symm hki]
    · simp [flipStep, flipSite, hki, hji]

/-- `flipPath i` is Borel-measurable on trajectory space. -/
@[fun_prop] theorem measurable_flipPath {d : ℕ} (i : Fin d) :
    Measurable (flipPath i : (ℕ → Site d) → ℕ → Site d) :=
  measurable_pi_iff.mpr fun n ↦ Measurable.of_discrete.comp (measurable_pi_apply n)

/-- `flipLocalEnv i` is Borel-measurable on `LocalEnv d`. -/
@[fun_prop] theorem measurable_flipLocalEnv {d : ℕ} (i : Fin d) :
    Measurable (flipLocalEnv i : LocalEnv d → LocalEnv d) :=
  Measurable.subtype_mk
    ((Measure.measurable_map (flipStep i) Measurable.of_discrete).comp measurable_subtype_coe)

/-- `flipEnv i` is Borel-measurable on `Env d`. -/
@[fun_prop] theorem measurable_flipEnv {d : ℕ} (i : Fin d) :
    Measurable (flipEnv i : Env d → Env d) :=
  measurable_pi_iff.mpr fun z ↦
    (measurable_flipLocalEnv i).comp (measurable_pi_apply (flipSite i z))

/-- Pushing `quenchedPathLaw ω` forward along `flipPath i` equals
`quenchedPathLaw (flipEnv i ω)`. -/
theorem map_flipPath_quenchedPathLaw {d : ℕ} (i : Fin d) (ω : Env d) :
    (quenchedPathLaw ω).map (flipPath i) = quenchedPathLaw (flipEnv i ω) := by
  let M : Measure (ℕ → Site d) := (quenchedPathLaw ω).map (flipPath i)
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff (measurable_flipPath i).aemeasurable).mpr inferInstance
  have hlaw : HasLaw (fun x n ↦ x n) (quenchedPathLaw (flipEnv i ω)) M := by
    rw [quenchedPathLaw_def, TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (Measure.dirac (0 : Site d)) (rwreKernel (flipEnv i ω))
      (fun n ↦ (measurable_pi_apply n).aemeasurable)]
    intro n w
    rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
      (fun k ↦ (measurable_pi_apply k).aemeasurable) w]
    have hcyl_meas (u : Fin (n + 1) → Site d) :
        MeasurableSet {x : ℕ → Site d | ∀ k : Fin (n + 1), x k.1 = u k} := by
      have heq : {x : ℕ → Site d | ∀ k : Fin (n + 1), x k.1 = u k} =
          ⋂ k : Fin (n + 1), (fun x : ℕ → Site d ↦ x k.1) ⁻¹' {u k} := by ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply k.1) (measurableSet_singleton _)
    dsimp only [M]
    rw [Measure.map_apply (measurable_flipPath i) (hcyl_meas w)]
    let w' : Fin (n + 1) → Site d := fun k ↦ flipSite i (w k)
    have hpre : flipPath i ⁻¹' {x : ℕ → Site d | ∀ k : Fin (n + 1), x k.1 = w k} =
        {x : ℕ → Site d | ∀ k : Fin (n + 1), x k.1 = w' k} := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, flipPath, w']
      refine forall_congr' fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [← h, flipSite_flipSite]
      · rw [h, flipSite_flipSite]
    have hpref := quenchedPathLaw_prefixLaw_singleton ω n w'
    rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
      (fun k ↦ (measurable_pi_apply k).aemeasurable) w'] at hpref
    rw [hpre, hpref]
    have hdirac : Measure.dirac (0 : Site d) {w' 0} = Measure.dirac (0 : Site d) {w 0} := by
      simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
        Set.mem_singleton_iff, w']
      congr 1
      exact propext ⟨fun h ↦ by rw [← flipSite_zero i, h, flipSite_flipSite],
        fun h ↦ by rw [← h, flipSite_zero]⟩
    rw [hdirac]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← stepLaw_apply_singleton_eq_rwreKernel, ← stepLaw_apply_singleton_eq_rwreKernel,
      stepLaw_def, stepLaw_def]
    have hcoe : ((flipEnv i ω (w k.castSucc) : LocalEnv d) : Measure (Step d)) =
        ((ω (flipSite i (w k.castSucc)) : LocalEnv d) : Measure (Step d)).map (flipStep i) := rfl
    rw [hcoe]
    dsimp only [w']
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    congr 1; ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, stepVec_flipStep,
      ← flipSite_sub]
    exact ⟨fun h ↦ by rw [h, flipSite_flipSite], fun h ↦ by rw [← h, flipSite_flipSite]⟩
  simpa [M] using hlaw.map_eq

/-- Pushing an i.i.d. product environment law `Measure.infinitePi (fun _ ↦ ν)` forward along
`flipEnv i` yields `Measure.infinitePi (fun _ ↦ ν.map (flipLocalEnv i))`. -/
theorem map_flipEnv_infinitePi {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : Site d ↦ ν).map (flipEnv i) =
      Measure.infinitePi fun _ : Site d ↦ ν.map (flipLocalEnv i) := by
  let e : Site d ≃ Site d := ⟨flipSite i, flipSite i, flipSite_flipSite i, flipSite_flipSite i⟩
  have hcomp : (flipEnv i : Env d → Env d) =
      (fun ω z ↦ flipLocalEnv i (ω z)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Site d ↦ LocalEnv d) e) := by
    ext ω z
    simp [flipEnv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, e]
  have hm1 : Measurable (fun ω : Env d ↦ fun z : Site d ↦ flipLocalEnv i (ω z)) :=
    measurable_pi_iff.mpr fun z ↦ (measurable_flipLocalEnv i).comp (measurable_pi_apply z)
  have hm2 : Measurable (MeasurableEquiv.piCongrLeft (fun _ : Site d ↦ LocalEnv d) e) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Site d ↦ LocalEnv d) e).measurable
  have hmap_perm : (Measure.infinitePi fun _ : Site d ↦ ν).map
      (MeasurableEquiv.piCongrLeft (fun _ : Site d ↦ LocalEnv d) e) =
      Measure.infinitePi fun _ : Site d ↦ ν :=
    Measure.infinitePi_map_piCongrLeft (μ := fun _ : Site d ↦ ν) e
  rw [hcomp, ← Measure.map_map hm1 hm2, hmap_perm,
    Measure.infinitePi_map_pi (fun _ : Site d ↦ ν) fun _ ↦ measurable_flipLocalEnv i]

/-- **Annealed Reflection Equivariance**: pushing `annealedPathLaw (Measure.infinitePi fun _ ↦ ν)`
forward along `flipPath i` equals
`annealedPathLaw (Measure.infinitePi fun _ ↦ ν.map (flipLocalEnv i))`. -/
theorem map_flipPath_annealedPathLaw_infinitePi {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] :
    (annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)).map (flipPath i) =
      annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν.map (flipLocalEnv i)) := by
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  have : IsProbabilityMeasure (ν.map (flipLocalEnv i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_flipLocalEnv i).aemeasurable).mpr
      inferInstance
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_flipPath i) hs,
    annealedPathLaw_apply Q ((measurable_flipPath i) hs),
    ← map_flipEnv_infinitePi i ν,
    annealedPathLaw_apply (Q.map (flipEnv i)) hs,
    lintegral_map (f := fun ω ↦ quenchedPathLaw ω s)
      ((Measure.measurable_coe hs).comp measurable_quenchedPathLaw) (measurable_flipEnv i)]
  refine lintegral_congr fun ω ↦ ?_
  rw [← map_flipPath_quenchedPathLaw i ω, Measure.map_apply (measurable_flipPath i) hs]

end ProbabilityTheory.RWRE

end

end
