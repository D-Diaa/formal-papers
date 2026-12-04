module

public import PaperLib.Analysis.QuantitativeRectifiability.HarmonicAbsorption
public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzGraphRiesz

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.Zorn
import Mathlib.Topology.Bases

/-!
# Big-Pieces Stability and Iterated BPLG Riesz Square-Function Bounds

This module proves the David–Semmes big-pieces stability theorem for off-set Riesz layer potential
square functions and lifts the uniform Lipschitz-graph estimate
(`MeasureTheory.exists_lintegral_rieszTheta_le_of_isRotatedLipschitzGraphWith`) through every
depth $k \in \mathbb{N}$ of `MeasureTheory.HasIteratedBPLGWith`:

1. **Finite-scale Borel Christ dyadic tree & local $T(b)$ Carleson bootstrapping**
   (`MeasureTheory.exists_isCarlesonWeightOn_of_bigPieces`): on any $(n, C)$-ADR set $E$ whose
   balls $B(x, r)$ ($x \in E, 0 < r \le \mathrm{diam}(E)$) contain big pieces of $(n, C_F)$-ADR
   sets $F$ satisfying a uniform coordinate `rieszTheta` $L^2$ square-function bound with constant
   $C_{\mathrm{SF}}$, the constant-input weight
   $x \mapsto \mathrm{dist}(x, E)^{-1} |\Theta_{j,k}^E(1)(x)|^2$ satisfies
   `MeasureTheory.IsCarlesonWeightOn n A_BP E` with $A_{\mathrm{BP}}(n, C, C_F, C_{\mathrm{SF}},
   \varepsilon) > 0$.
2. **Big-Pieces Stability Theorem** (`MeasureTheory.exists_lintegral_rieszTheta_le_of_bigPieces`):
   combining the Carleson packing estimate with Theorem 1C
   (`MeasureTheory.exists_lintegral_rieszTheta_le_of_carleson`) yields the uniform coordinate
   `rieszTheta` $L^2$ square-function bound on $E$.
3. **Induction over iterated BPLG**
   (`MeasureTheory.exists_lintegral_rieszTheta_le_of_hasIteratedBPLGWith` and
   `MeasureTheory.exists_lintegral_vectorRiesz_le_of_hasIteratedBPLGWith`): induction on depth
   $k \in \mathbb{N}$ yields the vector Riesz layer potential $L^2$ square-function estimate on
   every set satisfying `MeasureTheory.HasIteratedBPLGWith n k C ε M E`.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Maximal Separated Nets and Finite-Scale Christ Dyadic Tree -/

section BigPiecesCarleson

/-- Helper wrapper supplying an explicit `Countable` instance to `MeasurableSet.iUnion`. -/
private lemma measurableSet_iUnion_aux {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {s : ι → Set α} (hm : ∀ i, MeasurableSet (s i)) : MeasurableSet (⋃ i, s i) :=
  MeasurableSet.iUnion hm

/-- Helper wrapper supplying an explicit `Countable` instance to `measure_iUnion`. -/
private lemma measure_iUnion_aux {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (μ : Measure α) {s : ι → Set α} (hd : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (hm : ∀ i, MeasurableSet (s i)) : μ (⋃ i, s i) = ∑' i, μ (s i) :=
  measure_iUnion hd hm

/-- Helper wrapper supplying an explicit `Countable` instance to `lintegral_iUnion_le`. -/
private lemma lintegral_iUnion_le_aux {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (μ : Measure α) (s : ι → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i, s i, f x ∂μ ≤ ∑' i, ∫⁻ x in s i, f x ∂μ :=
  lintegral_iUnion_le s f

/-- Iterated ancestor map along a level-indexed parent function `parent : ℕ → α → α`,
climbing from level `m` up to level `j` whenever `j ≤ m`. -/
private def dyadicAnc {α : Type*} (parent : ℕ → α → α) (j : ℕ) : ℕ → α → α
  | 0, q => q
  | m + 1, q => if j ≤ m then dyadicAnc parent j m (parent m q) else q

/-- Every nonempty subset $E \subseteq \mathbb{R}^{n+1}$ admits a countable nonempty maximal
$s$-separated net $X \subseteq E$ for every scale $s > 0$. -/
private lemma exists_maximal_net {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_ne : E.Nonempty)
    {s : ℝ} (hs : 0 < s) :
    ∃ X : Set (EuclideanSpace ℝ (Fin (n + 1))),
      X ⊆ E ∧ X.Nonempty ∧ X.Countable ∧
        X.Pairwise (fun p q ↦ s ≤ dist p q) ∧
        ∀ y ∈ E, ∃ p ∈ X, dist y p < s := by
  let S : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    {A | A ⊆ E ∧ A.Pairwise (fun p q ↦ s ≤ dist p q)}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ A ∈ c, A ⊆ ub :=
    fun c hcS hc ↦ by
      refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun A hA ↦ (hcS hA).1, ?_⟩,
        fun A hA ↦ Set.subset_sUnion_of_mem hA⟩
      intro p hp q hq hpq
      rcases Set.mem_sUnion.mp hp with ⟨A₁, hA₁, hpA₁⟩
      rcases Set.mem_sUnion.mp hq with ⟨A₂, hA₂, hqA₂⟩
      rcases hc.total hA₁ hA₂ with h12 | h21
      · exact (hcS hA₂).2 (h12 hpA₁) hqA₂ hpq
      · exact (hcS hA₁).2 hpA₁ (h21 hqA₂) hpq
  obtain ⟨X, hX_max⟩ := zorn_subset S hchain
  have hX_sub : X ⊆ E := hX_max.prop.1
  have hX_sep : X.Pairwise (fun p q ↦ s ≤ dist p q) := hX_max.prop.2
  have hX_cov : ∀ y ∈ E, ∃ p ∈ X, dist y p < s := fun y hy ↦ by
    by_contra hno
    push Not at hno
    have hy_not : y ∉ X := fun hyX ↦ by
      have h0 := hno y hyX
      rw [dist_self] at h0
      linarith
    have hins : insert y X ∈ S := by
      refine ⟨Set.insert_subset hy hX_sub, ?_⟩
      exact Set.pairwise_insert.mpr ⟨hX_sep, fun p hp _ ↦
        ⟨hno p hp, by rw [dist_comm]; exact hno p hp⟩⟩
    have heq : X = insert y X := hX_max.eq_of_subset hins (Set.subset_insert y X)
    exact hy_not (heq ▸ Set.mem_insert y X)
  have hX_ne : X.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hE_ne
    obtain ⟨p, hp, _⟩ := hX_cov y₀ hy₀
    exact ⟨p, hp⟩
  have hX_disj : X.PairwiseDisjoint (fun p ↦ Metric.ball p (s / 2)) :=
    fun p hp q hq hpq ↦ by
      refine Set.disjoint_left.mpr fun z hzp hzq ↦ ?_
      have h1 : s ≤ dist p q := hX_sep hp hq hpq
      have h2 : dist z p < s / 2 := Metric.mem_ball.mp hzp
      have h3 : dist z q < s / 2 := Metric.mem_ball.mp hzq
      have htri : dist p q ≤ dist p z + dist z q := dist_triangle p z q
      rw [dist_comm p z] at htri
      linarith
  have hX_cnt : X.Countable :=
    hX_disj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      (fun p _ ↦ ⟨p, Metric.mem_ball_self (half_pos hs)⟩)
  exact ⟨X, hX_sub, hX_ne, hX_cnt, hX_sep, hX_cov⟩

/-- Packaged finite-scale Borel Christ dyadic tree of cubes `Q j p ⊆ E` and Carleson boxes
`T j p ⊆ nearSet E` at scales `r / 8 ^ j` (`0 ≤ j ≤ N`) with bottom scale `2 * rad N < δ`. -/
private structure DyadicBoxSystem (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (C r δ : ℝ) where
  N : ℕ
  rad : ℕ → ℝ
  X : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))
  anc : ℕ → ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))
  piTildeN : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))
  Q : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1)))
  T : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1)))
  rad_zero : rad 0 = r
  rad_pos : ∀ j, 0 < rad j
  rad_succ : ∀ j, rad (j + 1) = rad j / 8
  rad_anti : Antitone rad
  rad_le_r : ∀ j, rad j ≤ r
  two_rad_N_lt : 2 * rad N < δ
  X_sub : ∀ j, X j ⊆ E
  X_cnt : ∀ j, (X j).Countable
  anc_trans : ∀ {j k m}, j ≤ k → k ≤ m → ∀ q, anc j k (anc k m q) = anc j m q
  anc_mem : ∀ {j m}, j ≤ m → ∀ {q}, q ∈ X m → anc j m q ∈ X j
  piTildeN_mem : ∀ x, piTildeN x ∈ X N
  Q_meas : ∀ j p, MeasurableSet (Q j p)
  T_meas : ∀ j p, MeasurableSet (T j p)
  Q_mono : ∀ {j m}, j ≤ m → m ≤ N → ∀ {q}, Q m q ⊆ Q j (anc j m q)
  Q_disj_same : ∀ {j p₁ p₂}, p₁ ≠ p₂ → Disjoint (Q j p₁) (Q j p₂)
  Q_anc_of_inter : ∀ {j m}, j ≤ m → m ≤ N →
    ∀ {p q y}, y ∈ Q j p → y ∈ Q m q → anc j m q = p
  T_mem_iff : ∀ {j p x}, x ∈ T j p ↔
    x ∈ nearSet E ∧ δ ≤ Metric.infDist x E ∧ Metric.infDist x E ≤ r ∧
      Metric.infDist x E ≤ 16 * rad j ∧ anc j N (piTildeN x) = p
  Q_inner : ∀ {j}, j ≤ N → ∀ {p}, p ∈ X j → E ∩ Metric.ball p (rad j / 4) ⊆ Q j p
  Q_outer : ∀ {j}, j ≤ N → ∀ {p}, Q j p ⊆ E ∩ Metric.ball p (2 * rad j)
  T_dist : ∀ {j}, j ≤ N → ∀ {p x}, x ∈ T j p → dist x p < Metric.infDist x E + 2 * rad j
  Q_low : ∀ {j}, j ≤ N → ∀ {p}, p ∈ X j →
    ENNReal.ofReal (C⁻¹ * (rad j / 4) ^ n) ≤ μH[n] (Q j p)
  Q_up : ∀ {j}, j ≤ N → ∀ {p},
    μH[n] (Q j p) ≤ ENNReal.ofReal (((10 : ℝ) ^ (n + 1) * C) * (2 * rad j) ^ n)
  Q_pos : ∀ {j}, j ≤ N → ∀ {p}, p ∈ X j → 0 < μH[n] (Q j p)
  Q_lt_top : ∀ {j}, j ≤ N → ∀ {p}, μH[n] (Q j p) < ∞

/-- Construction of a finite-scale Borel Christ dyadic box system on any $(n, C)$-ADR set $E$
for any top scale $0 < r \le \mathrm{diam}(E)$ and lower cutoff $0 < \delta < r$. -/
private lemma exists_dyadicBoxSystem {n : ℕ} (hn : 1 ≤ n)
    {C r δ : ℝ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E) (hr : 0 < r) (hr_diam : ENNReal.ofReal r ≤ Metric.ediam E)
    (hδ_pos : 0 < δ) :
    Nonempty (DyadicBoxSystem n E C r δ) := by
  classical
  have hC : 0 < C := hE.pos_constant
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * (r / (8 : ℝ) ^ N) < δ := by
    have htend : Tendsto (fun m : ℕ ↦ ((1 / 8 : ℝ) ^ m)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpos : 0 < δ / (2 * r) := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend (δ / (2 * r)) hpos)
    refine ⟨N, ?_⟩
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [one_div, inv_pow] at h1
    have h2 : (2 * r) * ((8 : ℝ) ^ N)⁻¹ < (2 * r) * (δ / (2 * r)) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    calc 2 * (r / (8 : ℝ) ^ N) = (2 * r) * ((8 : ℝ) ^ N)⁻¹ := by ring
      _ < (2 * r) * (δ / (2 * r)) := h2
      _ = δ := by field_simp
  let rad (j : ℕ) : ℝ := r / (8 : ℝ) ^ j
  have hrad_zero : rad 0 = r := by dsimp only [rad]; simp
  have hrad_pos (j : ℕ) : 0 < rad j := by dsimp only [rad]; positivity
  have hrad_succ (j : ℕ) : rad (j + 1) = rad j / 8 := by
    dsimp only [rad]; rw [pow_succ]; ring
  have hrad_anti : Antitone rad := fun a b hab ↦ by
    dsimp only [rad]
    exact div_le_div_of_nonneg_left hr.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hab)
  have hrad_le_r (j : ℕ) : rad j ≤ r := by simpa [rad] using hrad_anti (Nat.zero_le j)
  have hnet (j : ℕ) := exists_maximal_net hE.nonempty (hrad_pos j)
  let X (j : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) := (hnet j).choose
  have hX_sub (j : ℕ) : X j ⊆ E := (hnet j).choose_spec.1
  have hX_ne (j : ℕ) : (X j).Nonempty := (hnet j).choose_spec.2.1
  have hX_cnt (j : ℕ) : (X j).Countable := (hnet j).choose_spec.2.2.1
  have hX_sep (j : ℕ) : (X j).Pairwise (fun p q ↦ rad j ≤ dist p q) :=
    (hnet j).choose_spec.2.2.2.1
  have hX_cov (j : ℕ) : ∀ y ∈ E, ∃ p ∈ X j, dist y p < rad j :=
    (hnet j).choose_spec.2.2.2.2
  obtain ⟨e, he_range⟩ := (hX_cnt N).exists_eq_range (hX_ne N)
  have he_mem (i : ℕ) : e i ∈ X N := he_range ▸ Set.mem_range_self i
  let parent (j : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) :
      EuclideanSpace ℝ (Fin (n + 1)) :=
    if h1 : ∃ p ∈ X j, dist q p < rad j / 2 then h1.choose
    else if h2 : ∃ p ∈ X j, dist q p < rad j then h2.choose
    else q
  have hparent_mem (j : ℕ) {q : EuclideanSpace ℝ (Fin (n + 1))} (hq : q ∈ X (j + 1)) :
      parent j q ∈ X j := by
    dsimp only [parent]
    split_ifs with h1 h2
    · exact h1.choose_spec.1
    · exact h2.choose_spec.1
    · exfalso; exact h2 (hX_cov j q (hX_sub (j + 1) hq))
  have hparent_dist (j : ℕ) {q : EuclideanSpace ℝ (Fin (n + 1))} (hq : q ∈ X (j + 1)) :
      dist q (parent j q) < rad j := by
    dsimp only [parent]
    split_ifs with h1 h2
    · exact h1.choose_spec.2.trans (half_lt_self (hrad_pos j))
    · exact h2.choose_spec.2
    · exfalso; exact h2 (hX_cov j q (hX_sub (j + 1) hq))
  have hparent_eq_of_lt (j : ℕ) {q p : EuclideanSpace ℝ (Fin (n + 1))}
      (hp : p ∈ X j) (hdist : dist q p < rad j / 2) :
      parent j q = p := by
    dsimp only [parent]
    split_ifs with h1 h2
    · by_contra hne
      have hsep : rad j ≤ dist h1.choose p := hX_sep j h1.choose_spec.1 hp hne
      have htri : dist h1.choose p ≤ dist h1.choose q + dist q p := dist_triangle _ q p
      rw [dist_comm h1.choose q] at htri
      linarith [h1.choose_spec.2]
    · exact absurd ⟨p, hp, hdist⟩ h1
    · exact absurd ⟨p, hp, hdist⟩ h1
  let anc : ℕ → ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    dyadicAnc parent
  have hanc_self (j : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) : anc j j q = q := by
    cases j with
    | zero => rfl
    | succ m =>
      dsimp only [anc, dyadicAnc]
      split_ifs with h
      · omega
      · rfl
  have hanc_succ {j m : ℕ} (hjm : j ≤ m) (q : EuclideanSpace ℝ (Fin (n + 1))) :
      anc j (m + 1) q = anc j m (parent m q) := by
    dsimp only [anc, dyadicAnc]
    split_ifs
    rfl
  have hanc_trans {j k m : ℕ} (hjk : j ≤ k) (hkm : k ≤ m)
      (q : EuclideanSpace ℝ (Fin (n + 1))) :
      anc j k (anc k m q) = anc j m q := by
    induction m generalizing q with
    | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkm
      subst hk0
      rw [hanc_self]
    | succ m ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · rw [hanc_self]
      · have hkm' : k ≤ m := Nat.le_of_lt_succ hlt
        rw [hanc_succ hkm', hanc_succ (hjk.trans hkm'), ih hkm']
  have hanc_mem {j m : ℕ} (hjm : j ≤ m) {q : EuclideanSpace ℝ (Fin (n + 1))}
      (hq : q ∈ X m) : anc j m q ∈ X j := by
    induction m generalizing q with
    | zero =>
      have hj0 : j = 0 := Nat.le_zero.mp hjm
      subst hj0; simpa [hanc_self] using hq
    | succ m ih =>
      rcases eq_or_lt_of_le hjm with rfl | hlt
      · rwa [hanc_self]
      · have hjm' : j ≤ m := Nat.le_of_lt_succ hlt
        rw [hanc_succ hjm']
        exact ih hjm' (hparent_mem m hq)
  have hanc_dist {j m : ℕ} (hjm : j ≤ m) {q : EuclideanSpace ℝ (Fin (n + 1))}
      (hq : q ∈ X m) : dist q (anc j m q) ≤ (8 / 7 : ℝ) * (rad j - rad m) := by
    induction m generalizing q with
    | zero =>
      have hj0 : j = 0 := Nat.le_zero.mp hjm
      subst hj0; simp [hanc_self]
    | succ m ih =>
      rcases eq_or_lt_of_le hjm with rfl | hlt
      · simp [hanc_self]
      · have hjm' : j ≤ m := Nat.le_of_lt_succ hlt
        rw [hanc_succ hjm']
        have h1 : dist q (parent m q) < rad m := hparent_dist m hq
        have h2 : dist (parent m q) (anc j m (parent m q)) ≤ (8 / 7 : ℝ) * (rad j - rad m) :=
          ih hjm' (hparent_mem m hq)
        have htri := dist_triangle q (parent m q) (anc j m (parent m q))
        have hs := hrad_succ m
        linarith
  let πN (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
    if h : ∃ p ∈ X N, dist y p < rad N / 2 then h.choose
    else e (sInf {i : ℕ | dist y (e i) < rad N})
  have hπN_mem {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ E) : πN y ∈ X N := by
    dsimp only [πN]
    split_ifs with h
    · exact h.choose_spec.1
    · exact he_mem _
  have hπN_dist {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ E) :
      dist y (πN y) < rad N := by
    dsimp only [πN]
    split_ifs with h
    · exact h.choose_spec.2.trans (half_lt_self (hrad_pos N))
    · have hne : {i : ℕ | dist y (e i) < rad N}.Nonempty := by
        obtain ⟨p, hp, hdp⟩ := hX_cov N y hy
        rw [he_range] at hp
        rcases hp with ⟨i, rfl⟩
        exact ⟨i, hdp⟩
      exact Nat.sInf_mem hne
  have hπN_eq_of_lt {y p : EuclideanSpace ℝ (Fin (n + 1))}
      (hp : p ∈ X N) (hdist : dist y p < rad N / 2) : πN y = p := by
    dsimp only [πN]
    split_ifs with h
    · by_contra hne
      have hsep : rad N ≤ dist h.choose p := hX_sep N h.choose_spec.1 hp hne
      have htri : dist h.choose p ≤ dist h.choose y + dist y p := dist_triangle _ y p
      rw [dist_comm h.choose y] at htri
      linarith [h.choose_spec.2]
    · exact absurd ⟨p, hp, hdist⟩ h
  let piTildeN (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
    e (sInf {i : ℕ | dist x (e i) < Metric.infDist x E + rad N})
  have hpiTildeN_mem (x : EuclideanSpace ℝ (Fin (n + 1))) : piTildeN x ∈ X N := he_mem _
  have hpiTildeN_dist (x : EuclideanSpace ℝ (Fin (n + 1))) :
      dist x (piTildeN x) < Metric.infDist x E + rad N := by
    have hne : {i : ℕ | dist x (e i) < Metric.infDist x E + rad N}.Nonempty := by
      obtain ⟨y, hyE, hxy⟩ := exists_dist_eq_infDist hE.isClosed hE.nonempty x
      obtain ⟨p, hp, hyp⟩ := hX_cov N y hyE
      rw [he_range] at hp
      rcases hp with ⟨i, rfl⟩
      exact ⟨i, (dist_triangle x y (e i)).trans_lt (by linarith)⟩
    exact Nat.sInf_mem hne
  let Q (j : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
      Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {y ∈ E | anc j N (πN y) = p}
  let T (j : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
      Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {x ∈ nearSet E | δ ≤ Metric.infDist x E ∧ Metric.infDist x E ≤ r ∧
      Metric.infDist x E ≤ 16 * rad j ∧ anc j N (piTildeN x) = p}
  have hQ_meas_N (q : EuclideanSpace ℝ (Fin (n + 1))) (hq : q ∈ X N) :
      MeasurableSet (Q N q) := by
    let S₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      ⋃ p ∈ X N, Metric.ball p (rad N / 2)
    have hS₀_meas : MeasurableSet S₀ :=
      (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet
    have hEq : Q N q = (E ∩ Metric.ball q (rad N / 2)) ∪
        ((E \ S₀) ∩ ⋃ m ∈ {m : ℕ | e m = q},
          Metric.ball (e m) (rad N) \ ⋃ i < m, Metric.ball (e i) (rad N)) := by
      ext y
      simp only [Q, hanc_self, mem_ofPred_eq, mem_union, mem_inter_iff, Set.mem_sdiff,
        mem_iUnion, Metric.mem_ball, S₀]
      constructor
      · rintro ⟨hyE, hπ⟩
        by_cases h1 : ∃ p ∈ X N, dist y p < rad N / 2
        · left
          refine ⟨hyE, ?_⟩
          obtain ⟨p, hp, hdp⟩ := h1
          have hpq : p = q := (hπN_eq_of_lt hp hdp).symm.trans hπ
          rwa [← hpq]
        · right
          refine ⟨⟨hyE, fun ⟨p, hp, hdp⟩ ↦ h1 ⟨p, hp, hdp⟩⟩, ?_⟩
          let m₀ : ℕ := sInf {i : ℕ | dist y (e i) < rad N}
          have hne : {i : ℕ | dist y (e i) < rad N}.Nonempty := by
            obtain ⟨p, hp, hdp⟩ := hX_cov N y hyE
            rw [he_range] at hp; rcases hp with ⟨i, rfl⟩; exact ⟨i, hdp⟩
          have hm₀_mem : dist y (e m₀) < rad N := Nat.sInf_mem hne
          have hem₀ : e m₀ = q := by
            simpa [πN, dite_eq_right_iff.mpr fun h ↦ absurd h h1, m₀] using hπ
          refine ⟨m₀, hem₀, hm₀_mem, fun ⟨i, hi, hdi⟩ ↦ ?_⟩
          have hle : m₀ ≤ i := Nat.sInf_le hdi
          omega
      · rintro (⟨hyE, hdyq⟩ | ⟨⟨hyE, hnotS⟩, ⟨m, hem, hdym, hmin⟩⟩)
        · exact ⟨hyE, hπN_eq_of_lt hq hdyq⟩
        · refine ⟨hyE, ?_⟩
          have h1 : ¬ ∃ p ∈ X N, dist y p < rad N / 2 := fun ⟨p, hp, hdp⟩ ↦
            hnotS ⟨p, hp, hdp⟩
          have hm_eq : sInf {i : ℕ | dist y (e i) < rad N} = m := by
            have hle : sInf {i : ℕ | dist y (e i) < rad N} ≤ m := Nat.sInf_le hdym
            have hmem : dist y (e (sInf {i : ℕ | dist y (e i) < rad N})) < rad N :=
              Nat.sInf_mem (s := {i : ℕ | dist y (e i) < rad N}) ⟨m, hdym⟩
            by_contra hne
            have hlt : sInf {i : ℕ | dist y (e i) < rad N} < m := lt_of_le_of_ne hle hne
            exact hmin ⟨_, hlt, hmem⟩
          simp [πN, dite_eq_right_iff.mpr fun h ↦ absurd h h1, hm_eq, hem]
    rw [hEq]
    refine (hE.isClosed.measurableSet.inter measurableSet_ball).union ?_
    refine (hE.isClosed.measurableSet.diff hS₀_meas).inter ?_
    refine MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ ?_
    exact measurableSet_ball.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ measurableSet_ball)
  have hQ_meas (j : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) : MeasurableSet (Q j p) := by
    have hEq : Q j p = ⋃ q ∈ {q ∈ X N | anc j N q = p}, Q N q := by
      ext y
      simp only [Q, hanc_self, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hyE, hanc⟩
        exact ⟨πN y, ⟨hπN_mem hyE, hanc⟩, ⟨hyE, rfl⟩⟩
      · rintro ⟨q, ⟨_, hanc⟩, ⟨hyE, rfl⟩⟩
        exact ⟨hyE, hanc⟩
    rw [hEq]
    refine MeasurableSet.biUnion ((hX_cnt N).mono fun _ h ↦ h.1) fun q hq ↦
      hQ_meas_N q hq.1
  have hpiTildeN_meas (q : EuclideanSpace ℝ (Fin (n + 1))) :
      MeasurableSet {x : EuclideanSpace ℝ (Fin (n + 1)) | piTildeN x = q} := by
    let U (i : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      {x | dist x (e i) < Metric.infDist x E + rad N}
    have hU_meas (i : ℕ) : MeasurableSet (U i) :=
      (isOpen_lt (continuous_id.dist continuous_const)
        ((Metric.continuous_infDist_pt E).add continuous_const)).measurableSet
    have hEq : {x | piTildeN x = q} = ⋃ m ∈ {m : ℕ | e m = q}, U m \ ⋃ i < m, U i := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, Set.mem_sdiff, U]
      constructor
      · intro hπ
        let m₀ : ℕ := sInf {i : ℕ | dist x (e i) < Metric.infDist x E + rad N}
        have hm₀_mem : dist x (e m₀) < Metric.infDist x E + rad N := hpiTildeN_dist x
        refine ⟨m₀, hπ, hm₀_mem, fun ⟨i, hi, hdi⟩ ↦ ?_⟩
        have hle : m₀ ≤ i := Nat.sInf_le hdi
        omega
      · rintro ⟨m, hem, hxm, hmin⟩
        have hm_eq : sInf {i : ℕ | dist x (e i) < Metric.infDist x E + rad N} = m := by
          have hle : sInf {i : ℕ | dist x (e i) < Metric.infDist x E + rad N} ≤ m :=
            Nat.sInf_le hxm
          have hmem : dist x (e (sInf {i : ℕ | dist x (e i) < Metric.infDist x E + rad N})) <
              Metric.infDist x E + rad N :=
            Nat.sInf_mem (s := {i : ℕ | dist x (e i) < Metric.infDist x E + rad N}) ⟨m, hxm⟩
          by_contra hne
          have hlt := lt_of_le_of_ne hle hne
          exact hmin ⟨_, hlt, hmem⟩
        simpa [piTildeN, hm_eq] using hem
    rw [hEq]
    refine MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ ?_
    exact (hU_meas m).diff (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hU_meas i)
  have hT_meas (j : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) : MeasurableSet (T j p) := by
    have hanc_meas : MeasurableSet {x | anc j N (piTildeN x) = p} := by
      have hEq : {x | anc j N (piTildeN x) = p} =
          ⋃ q ∈ {q ∈ X N | anc j N q = p}, {x | piTildeN x = q} := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro h; exact ⟨piTildeN x, ⟨hpiTildeN_mem x, h⟩, rfl⟩
        · rintro ⟨q, ⟨_, hq⟩, rfl⟩; exact hq
      rw [hEq]
      exact MeasurableSet.biUnion ((hX_cnt N).mono fun _ h ↦ h.1) fun q _ ↦ hpiTildeN_meas q
    have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin (n + 1)) | δ ≤ Metric.infDist x E} :=
      (isClosed_le continuous_const (Metric.continuous_infDist_pt E)).measurableSet
    have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin (n + 1)) | Metric.infDist x E ≤ r} :=
      (isClosed_le (Metric.continuous_infDist_pt E) continuous_const).measurableSet
    have h3 : MeasurableSet {x : EuclideanSpace ℝ (Fin (n + 1)) |
        Metric.infDist x E ≤ 16 * rad j} :=
      (isClosed_le (Metric.continuous_infDist_pt E) continuous_const).measurableSet
    exact (measurableSet_nearSet hE.isClosed).inter (h1.inter (h2.inter (h3.inter hanc_meas)))
  have hQ_inner {j : ℕ} (hj : j ≤ N) {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X j) :
      E ∩ Metric.ball p (rad j / 4) ⊆ Q j p := fun y ⟨hyE, hyd⟩ ↦ by
    refine ⟨hyE, ?_⟩
    have hyp : dist y p < rad j / 4 := Metric.mem_ball.mp hyd
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hanc_self]
      exact hπN_eq_of_lt hp (by linarith [hrad_pos j])
    · have hj1 : j + 1 ≤ N := hlt
      set qN := πN y
      have hqN : qN ∈ X N := hπN_mem hyE
      have hyqN : dist y qN < rad N := hπN_dist hyE
      set q1 := anc (j + 1) N qN
      have hq1_dist : dist qN q1 ≤ (8 / 7 : ℝ) * (rad (j + 1) - rad N) := hanc_dist hj1 hqN
      have hq1p : dist q1 p < rad j / 2 := by
        have htri1 : dist q1 p ≤ dist q1 y + dist y p := dist_triangle q1 y p
        have htri2 : dist q1 y ≤ dist q1 qN + dist qN y := dist_triangle q1 qN y
        rw [dist_comm q1 qN, dist_comm qN y] at htri2
        have hs := hrad_succ j
        have hjpos := hrad_pos j
        have hNpos := hrad_pos N
        linarith
      have hpar : parent j q1 = p := hparent_eq_of_lt j hp hq1p
      calc anc j N qN = anc j (j + 1) (anc (j + 1) N qN) :=
            (hanc_trans (Nat.le_succ j) hj1 qN).symm
        _ = anc j j (parent j q1) := hanc_succ le_rfl q1
        _ = parent j q1 := hanc_self j _
        _ = p := hpar
  have hQ_outer {j : ℕ} (hj : j ≤ N) {p : EuclideanSpace ℝ (Fin (n + 1))} :
      Q j p ⊆ E ∩ Metric.ball p (2 * rad j) := fun y ⟨hyE, hanc⟩ ↦ by
    refine ⟨hyE, Metric.mem_ball.mpr ?_⟩
    have h1 : dist y (πN y) < rad N := hπN_dist hyE
    have h2 : dist (πN y) p ≤ (8 / 7 : ℝ) * (rad j - rad N) := by
      simpa [hanc] using hanc_dist hj (hπN_mem hyE)
    have htri := dist_triangle y (πN y) p
    have hjp := hrad_pos j
    have hNp := hrad_pos N
    linarith
  have hT_dist {j : ℕ} (hj : j ≤ N) {p x : EuclideanSpace ℝ (Fin (n + 1))}
      (hx : x ∈ T j p) : dist x p < Metric.infDist x E + 2 * rad j := by
    have h1 : dist x (piTildeN x) < Metric.infDist x E + rad N := hpiTildeN_dist x
    have h2 : dist (piTildeN x) p ≤ (8 / 7 : ℝ) * (rad j - rad N) := by
      simpa [hx.2.2.2.2] using hanc_dist hj (hpiTildeN_mem x)
    have htri := dist_triangle x (piTildeN x) p
    have hjp := hrad_pos j
    have hNp := hrad_pos N
    linarith
  have hQ_low {j : ℕ} (hj : j ≤ N) {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X j) :
      ENNReal.ofReal (C⁻¹ * (rad j / 4) ^ n) ≤ μH[n] (Q j p) := by
    have hdiam_j : ENNReal.ofReal (rad j / 4) ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (by linarith [hrad_le_r j, hrad_pos j])).trans hr_diam
    exact (hE.lower_bound (hX_sub j hp) (by positivity) hdiam_j).trans
      (measure_mono (hQ_inner hj hp))
  have hQ_up {j : ℕ} (hj : j ≤ N) {p : EuclideanSpace ℝ (Fin (n + 1))} :
      μH[n] (Q j p) ≤ ENNReal.ofReal (((10 : ℝ) ^ (n + 1) * C) * (2 * rad j) ^ n) :=
    (measure_mono (hQ_outer hj)).trans (hE.upper_bound_all hn p (by positivity))
  refine ⟨{
    N := N
    rad := rad
    X := X
    anc := anc
    piTildeN := piTildeN
    Q := Q
    T := T
    rad_zero := hrad_zero
    rad_pos := hrad_pos
    rad_succ := hrad_succ
    rad_anti := hrad_anti
    rad_le_r := hrad_le_r
    two_rad_N_lt := hN
    X_sub := hX_sub
    X_cnt := hX_cnt
    anc_trans := fun {_ _ _} hjk hkm q ↦ hanc_trans hjk hkm q
    anc_mem := fun {_ _} hjm {_} hq ↦ hanc_mem hjm hq
    piTildeN_mem := hpiTildeN_mem
    Q_meas := hQ_meas
    T_meas := hT_meas
    Q_mono := fun {_ _} hjm hm {_} y hy ↦ ⟨hy.1, by rw [← hanc_trans hjm hm, hy.2]⟩
    Q_disj_same := fun {_ _ _} hne ↦ Set.disjoint_left.mpr fun y h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    Q_anc_of_inter := fun {_ _} hjm hm {p q y} h1 h2 ↦ by
      calc anc _ _ q = anc _ _ (anc _ N (πN y)) := by rw [h2.2]
        _ = anc _ N (πN y) := hanc_trans hjm hm _
        _ = p := h1.2
    T_mem_iff := Iff.rfl
    Q_inner := fun {_} hj {_} hp ↦ hQ_inner hj hp
    Q_outer := fun {_} hj {_} ↦ hQ_outer hj
    T_dist := fun {_} hj {_ _} hx ↦ hT_dist hj hx
    Q_low := fun {_} hj {_} hp ↦ hQ_low hj hp
    Q_up := fun {_} hj {_} ↦ hQ_up hj
    Q_pos := fun {_} hj {_} hp ↦ (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hQ_low hj hp)
    Q_lt_top := fun {_} hj {_} ↦ (hQ_up hj).trans_lt ENNReal.ofReal_lt_top
  }⟩

/-- Single-cube local $T(b)$ stopping-time self-improvement inequality on a finite-scale dyadic
box system `D`: for every cube `Q k p` (`k ≤ D.N`, `p ∈ D.X k`),
`∫_{T k p} w ≤ (M₁ / δ₀² + (1 - c₁) A) μH(Q k p)`. -/
private lemma dyadicBoxSystem_boot_cube {n : ℕ} (hn : 1 ≤ n)
    {C C_F C_SF ε M₁ r δ : ℝ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hC : 0 < C) (hε : 0 < ε) (hM₁_pos : 0 < M₁)
    (hr : 0 < r) (hr_diam : ENNReal.ofReal r ≤ Metric.ediam E)
    (hE : IsADRegularSetWith n C E)
    (hTest :
      ∀ ⦃E' F : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsADRegularSetWith n C E' → IsADRegularSetWith n C_F F →
          (∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
            MemLp f 2 (μH[n].restrict F) →
            ∫⁻ z in Fᶜ, ENNReal.ofReal ((rieszTheta n j k F f z) ^ 2 / Metric.infDist z F)
                ∂volume ≤
              ENNReal.ofReal C_SF * ∫⁻ y in F, ENNReal.ofReal (f y ^ 2) ∂μH[n]) →
          ∀ (j k : Fin (n + 1)) {y₀ : EuclideanSpace ℝ (Fin (n + 1))}, y₀ ∈ E' →
            ∀ {r₀ : ℝ}, 0 < r₀ → ∀ {G : Set (EuclideanSpace ℝ (Fin (n + 1)))},
              MeasurableSet G → G ⊆ E' → G ⊆ F → G ⊆ Metric.ball y₀ r₀ →
              ∫⁻ x in nearSet E',
                  ENNReal.ofReal
                    ((rTentAvg n E' (G.indicator (fun _ ↦ (1 : ℝ))) x) ^ 2 *
                      ((rieszThetaOne n j k E' x) ^ 2 / Metric.infDist x E')) ∂volume ≤
                ENNReal.ofReal M₁ * μH[n] G)
    (hBP :
      ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ∈ E →
        ∀ ⦃r' : ℝ⦄, 0 < r' → ENNReal.ofReal r' ≤ Metric.ediam E →
          ∃ F : Set (EuclideanSpace ℝ (Fin (n + 1))),
            IsADRegularSetWith n C_F F ∧
            (∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
              MemLp f 2 (μH[n].restrict F) →
              ∫⁻ z in Fᶜ, ENNReal.ofReal ((rieszTheta n j k F f z) ^ 2 / Metric.infDist z F)
                  ∂volume ≤
                ENNReal.ofReal C_SF * ∫⁻ y in F, ENNReal.ofReal (f y ^ 2) ∂μH[n]) ∧
            ENNReal.ofReal (ε * r' ^ n) ≤ μH[n] (E ∩ Metric.ball x r' ∩ F))
    (j₀ k₀ : Fin (n + 1)) (D : DyadicBoxSystem n E C r δ)
    (A : ℝ≥0∞)
    (hA_le_box : ∀ {j : ℕ}, j ≤ D.N →
      ∀ {p : EuclideanSpace ℝ (Fin (n + 1))}, p ∈ D.X j →
        ∫⁻ x in D.T j p,
            ENNReal.ofReal ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E) ∂volume ≤
          A * μH[n] (D.Q j p))
    (k : ℕ) (hk : k ≤ D.N) {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ D.X k) :
    let C_up : ℝ := (10 : ℝ) ^ (n + 1) * C
    let C_W : ℝ := 2 * (20 : ℝ) ^ (n + 1) * (8 : ℝ) ^ n * C
    let c₀ : ℝ := min (1 / 2 : ℝ) (ε / ((8 : ℝ) ^ n * C_up))
    let c₁ : ℝ := c₀ / (2 - c₀)
    let δ₀ : ℝ := c₀ / (2 * C * (64 : ℝ) ^ n * C_W)
    ∫⁻ x in D.T k p,
        ENNReal.ofReal ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E) ∂volume ≤
      (ENNReal.ofReal (M₁ / δ₀ ^ 2) + ENNReal.ofReal (1 - c₁) * A) * μH[n] (D.Q k p) := by
  classical
  intro C_up C_W c₀ c₁ δ₀
  have hCup_pos : 0 < C_up := by dsimp only [C_up]; positivity
  have hCW_pos : 0 < C_W := by dsimp only [C_W]; positivity
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le_half : c₀ ≤ 1 / 2 := min_le_left _ _
  have hc₀_le_rat : c₀ ≤ ε / ((8 : ℝ) ^ n * C_up) := min_le_right _ _
  have h2subc₀_pos : 0 < 2 - c₀ := by linarith
  have hc₁_pos : 0 < c₁ := div_pos hc₀_pos h2subc₀_pos
  have hc₁_lt_one : c₁ < 1 := by
    dsimp only [c₁]; rw [div_lt_one h2subc₀_pos]; linarith
  have h1subc₁ : 1 - c₁ = (1 - c₀) / (1 - c₀ / 2) := by
    dsimp only [c₁]
    have hden : (1 : ℝ) - c₀ / 2 ≠ 0 := by linarith
    field_simp; ring
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  let w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E)
  have hdiam_k : ENNReal.ofReal (D.rad k / 4) ≤ Metric.ediam E :=
    (ENNReal.ofReal_le_ofReal (by linarith [D.rad_le_r k, D.rad_pos k])).trans hr_diam
  obtain ⟨F, hF_adr, hF_sf, hF_meas⟩ :=
    hBP (D.X_sub k hp) (by have := D.rad_pos k; positivity) hdiam_k
  let G : Set (EuclideanSpace ℝ (Fin (n + 1))) := E ∩ Metric.ball p (D.rad k / 4) ∩ F
  have hG_meas : MeasurableSet G :=
    (hE.isClosed.measurableSet.inter measurableSet_ball).inter hF_adr.isClosed.measurableSet
  have hGE : G ⊆ E := fun _ h ↦ h.1.1
  have hGF : G ⊆ F := fun _ h ↦ h.2
  have hGB : G ⊆ Metric.ball p (D.rad k / 4) := fun _ h ↦ h.1.2
  have hGQ : G ⊆ D.Q k p := fun _ h ↦ D.Q_inner hk hp h.1
  have hG_low : ENNReal.ofReal c₀ * μH[n] (D.Q k p) ≤ μH[n] G := by
    calc ENNReal.ofReal c₀ * μH[n] (D.Q k p)
        ≤ ENNReal.ofReal c₀ * ENNReal.ofReal (C_up * (2 * D.rad k) ^ n) :=
          mul_le_mul_right (D.Q_up hk) _
      _ = ENNReal.ofReal (c₀ * (C_up * (2 * D.rad k) ^ n)) :=
          (ENNReal.ofReal_mul hc₀_pos.le).symm
      _ ≤ ENNReal.ofReal (ε * (D.rad k / 4) ^ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : (2 * D.rad k) ^ n = (8 : ℝ) ^ n * (D.rad k / 4) ^ n := by
            rw [← mul_pow]; congr 1; ring
          rw [hpow]
          have hrk_pos := D.rad_pos k
          calc c₀ * (C_up * ((8 : ℝ) ^ n * (D.rad k / 4) ^ n))
              ≤ (ε / ((8 : ℝ) ^ n * C_up)) *
                  (C_up * ((8 : ℝ) ^ n * (D.rad k / 4) ^ n)) := by gcongr
            _ = ε * (D.rad k / 4) ^ n := by field_simp
      _ ≤ μH[n] G := hF_meas
  let StopSet : Set (Fin (D.N + 1) × EuclideanSpace ℝ (Fin (n + 1))) :=
    {s | s.2 ∈ D.X s.1.val ∧ k ≤ s.1.val ∧ D.anc k s.1.val s.2 = p ∧
      μH[n] (G ∩ D.Q s.1.val s.2) < ENNReal.ofReal (c₀ / 2) * μH[n] (D.Q s.1.val s.2) ∧
      ∀ l : ℕ, k ≤ l → l < s.1.val →
        ENNReal.ofReal (c₀ / 2) * μH[n] (D.Q l (D.anc l s.1.val s.2)) ≤
          μH[n] (G ∩ D.Q l (D.anc l s.1.val s.2))}
  have hStop_cnt : StopSet.Countable := by
    have hsub : StopSet ⊆ ⋃ m : Fin (D.N + 1), (fun q ↦ (m, q)) '' D.X m.val := by
      rintro ⟨m, q⟩ hs
      exact Set.mem_iUnion.mpr ⟨m, ⟨q, hs.1, rfl⟩⟩
    exact (Set.countable_iUnion fun m : Fin (D.N + 1) ↦ (D.X_cnt m.val).image _).mono hsub
  have hStop_subQ (s : StopSet) : D.Q s.1.1.val s.1.2 ⊆ D.Q k p := by
    have h1 := D.Q_mono s.2.2.1 (Nat.le_of_lt_succ s.1.1.isLt) (q := s.1.2)
    rwa [s.2.2.2.1] at h1
  have hStop_disjQ : Pairwise (fun s₁ s₂ : StopSet ↦
      Disjoint (D.Q s₁.1.1.val s₁.1.2) (D.Q s₂.1.1.val s₂.1.2)) := fun s₁ s₂ hne ↦ by
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    apply Subtype.ext
    rcases lt_trichotomy s₁.1.1.val s₂.1.1.val with hlt | heq | hgt
    · exfalso
      have hanc_eq : D.anc s₁.1.1.val s₂.1.1.val s₂.1.2 = s₁.1.2 :=
        D.Q_anc_of_inter hlt.le (Nat.le_of_lt_succ s₂.1.1.isLt) hy₁ hy₂
      have hge := s₂.2.2.2.2.2 s₁.1.1.val s₁.2.2.1 hlt
      rw [hanc_eq] at hge
      exact not_le_of_gt s₁.2.2.2.2.1 hge
    · have h1 : s₁.1.1 = s₂.1.1 := Fin.ext heq
      have h2 : s₁.1.2 = s₂.1.2 := by
        by_contra hne'
        rw [← heq] at hy₂
        exact Set.disjoint_left.mp (D.Q_disj_same hne') hy₁ hy₂
      exact Prod.ext h1 h2
    · exfalso
      have hanc_eq : D.anc s₂.1.1.val s₁.1.1.val s₁.1.2 = s₂.1.2 :=
        D.Q_anc_of_inter hgt.le (Nat.le_of_lt_succ s₁.1.1.isLt) hy₂ hy₁
      have hge := s₁.2.2.2.2.2 s₂.1.1.val s₂.2.2.1 hgt
      rw [hanc_eq] at hge
      exact not_le_of_gt s₂.2.2.2.2.1 hge
  have hStop_sum_le :
      ∑' s : StopSet, μH[n] (D.Q s.1.1.val s.1.2) ≤
        ENNReal.ofReal (1 - c₁) * μH[n] (D.Q k p) := by
    have hQkp_ne : μH[n] (D.Q k p) ≠ ∞ := (D.Q_lt_top hk).ne
    have hdiff_kp : μH[n] (D.Q k p \ G) ≤ ENNReal.ofReal (1 - c₀) * μH[n] (D.Q k p) := by
      have hadd : μH[n] (D.Q k p \ G) + μH[n] G = μH[n] (D.Q k p) := by
        rw [← measure_union disjoint_sdiff_self_left hG_meas, Set.sdiff_union_of_subset hGQ]
      have hG_ne : μH[n] G ≠ ∞ := ((measure_mono hGQ).trans_lt (D.Q_lt_top hk)).ne
      have hdiff_ne : μH[n] (D.Q k p \ G) ≠ ∞ :=
        ((measure_mono Set.sdiff_subset).trans_lt (D.Q_lt_top hk)).ne
      have h1 : (μH[n] (D.Q k p \ G)).toReal + (μH[n] G).toReal = (μH[n] (D.Q k p)).toReal := by
        rw [← ENNReal.toReal_add hdiff_ne hG_ne, hadd]
      have h2 : c₀ * (μH[n] (D.Q k p)).toReal ≤ (μH[n] G).toReal := by
        have := ENNReal.toReal_mono hG_ne hG_low
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀_pos.le] at this
      have h3 : (μH[n] (D.Q k p \ G)).toReal ≤ (1 - c₀) * (μH[n] (D.Q k p)).toReal := by
        linarith
      calc μH[n] (D.Q k p \ G) = ENNReal.ofReal (μH[n] (D.Q k p \ G)).toReal :=
            (ENNReal.ofReal_toReal hdiff_ne).symm
        _ ≤ ENNReal.ofReal ((1 - c₀) * (μH[n] (D.Q k p)).toReal) :=
            ENNReal.ofReal_le_ofReal h3
        _ = ENNReal.ofReal (1 - c₀) * μH[n] (D.Q k p) := by
            rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hQkp_ne]
    have hterm_s (s : StopSet) :
        ENNReal.ofReal (1 - c₀ / 2) * μH[n] (D.Q s.1.1.val s.1.2) ≤
          μH[n] (D.Q s.1.1.val s.1.2 \ G) := by
      have hs_ne : μH[n] (D.Q s.1.1.val s.1.2) ≠ ∞ :=
        (D.Q_lt_top (Nat.le_of_lt_succ s.1.1.isLt)).ne
      have hGs_ne : μH[n] (G ∩ D.Q s.1.1.val s.1.2) ≠ ∞ :=
        ((measure_mono Set.inter_subset_right).trans_lt
          (D.Q_lt_top (Nat.le_of_lt_succ s.1.1.isLt))).ne
      have hds_ne : μH[n] (D.Q s.1.1.val s.1.2 \ G) ≠ ∞ :=
        ((measure_mono Set.sdiff_subset).trans_lt
          (D.Q_lt_top (Nat.le_of_lt_succ s.1.1.isLt))).ne
      have hadd : μH[n] (D.Q s.1.1.val s.1.2 \ G) + μH[n] (G ∩ D.Q s.1.1.val s.1.2) =
          μH[n] (D.Q s.1.1.val s.1.2) := by
        have hdis : Disjoint (D.Q s.1.1.val s.1.2 \ G) (G ∩ D.Q s.1.1.val s.1.2) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
        have hun : (D.Q s.1.1.val s.1.2 \ G) ∪ (G ∩ D.Q s.1.1.val s.1.2) =
            D.Q s.1.1.val s.1.2 := by
          ext y; by_cases hy : y ∈ G <;> simp [hy]
        rw [← measure_union hdis (hG_meas.inter (D.Q_meas _ _)), hun]
      have h1 : (μH[n] (D.Q s.1.1.val s.1.2 \ G)).toReal +
          (μH[n] (G ∩ D.Q s.1.1.val s.1.2)).toReal =
          (μH[n] (D.Q s.1.1.val s.1.2)).toReal := by
        rw [← ENNReal.toReal_add hds_ne hGs_ne, hadd]
      have h2 : (μH[n] (G ∩ D.Q s.1.1.val s.1.2)).toReal ≤
          (c₀ / 2) * (μH[n] (D.Q s.1.1.val s.1.2)).toReal := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs_ne)
          s.2.2.2.2.1.le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
      have h3 : (1 - c₀ / 2) * (μH[n] (D.Q s.1.1.val s.1.2)).toReal ≤
          (μH[n] (D.Q s.1.1.val s.1.2 \ G)).toReal := by linarith
      calc ENNReal.ofReal (1 - c₀ / 2) * μH[n] (D.Q s.1.1.val s.1.2)
          = ENNReal.ofReal ((1 - c₀ / 2) * (μH[n] (D.Q s.1.1.val s.1.2)).toReal) := by
            rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hs_ne]
        _ ≤ ENNReal.ofReal (μH[n] (D.Q s.1.1.val s.1.2 \ G)).toReal :=
            ENNReal.ofReal_le_ofReal h3
        _ = μH[n] (D.Q s.1.1.val s.1.2 \ G) := ENNReal.ofReal_toReal hds_ne
    have hdisj_diff : Pairwise (fun s₁ s₂ : StopSet ↦
        Disjoint (D.Q s₁.1.1.val s₁.1.2 \ G) (D.Q s₂.1.1.val s₂.1.2 \ G)) :=
      fun s₁ s₂ hne ↦ (hStop_disjQ hne).mono Set.sdiff_subset Set.sdiff_subset
    have hsum_step :
        ENNReal.ofReal (1 - c₀ / 2) * ∑' s : StopSet, μH[n] (D.Q s.1.1.val s.1.2) ≤
          ENNReal.ofReal (1 - c₀) * μH[n] (D.Q k p) := by
      calc ENNReal.ofReal (1 - c₀ / 2) * ∑' s : StopSet, μH[n] (D.Q s.1.1.val s.1.2)
          = ∑' s : StopSet, ENNReal.ofReal (1 - c₀ / 2) * μH[n] (D.Q s.1.1.val s.1.2) :=
            ENNReal.tsum_mul_left.symm
        _ ≤ ∑' s : StopSet, μH[n] (D.Q s.1.1.val s.1.2 \ G) := tsum_le_tsum hterm_s
        _ = μH[n] (⋃ s : StopSet, D.Q s.1.1.val s.1.2 \ G) :=
            (@measure_iUnion_aux _ _ _ hStop_cnt.to_subtype μH[n] _ hdisj_diff
              fun s ↦ (D.Q_meas _ _).diff hG_meas).symm
        _ ≤ μH[n] (D.Q k p \ G) :=
            measure_mono (Set.iUnion_subset fun s ↦ Set.sdiff_subset_sdiff_left (hStop_subQ s))
        _ ≤ ENNReal.ofReal (1 - c₀) * μH[n] (D.Q k p) := hdiff_kp
    have h1half_pos : (0 : ℝ) < 1 - c₀ / 2 := by linarith
    calc ∑' s : StopSet, μH[n] (D.Q s.1.1.val s.1.2)
        = ENNReal.ofReal (1 - c₀ / 2)⁻¹ *
            (ENNReal.ofReal (1 - c₀ / 2) * ∑' s : StopSet, μH[n] (D.Q s.1.1.val s.1.2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1half_pos.le),
            inv_mul_cancel₀ h1half_pos.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (1 - c₀ / 2)⁻¹ * (ENNReal.ofReal (1 - c₀) * μH[n] (D.Q k p)) :=
          mul_le_mul_right hsum_step _
      _ = ENNReal.ofReal (1 - c₁) * μH[n] (D.Q k p) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1half_pos.le), h1subc₁]
          congr 2; ring
  let T_stop : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⋃ s : StopSet, D.T s.1.1.val s.1.2
  let T_good : Set (EuclideanSpace ℝ (Fin (n + 1))) := D.T k p \ T_stop
  have hTgood_meas : MeasurableSet T_good :=
    (D.T_meas k p).diff
      (@measurableSet_iUnion_aux _ _ _ hStop_cnt.to_subtype _ fun s ↦ D.T_meas s.1.1.val s.1.2)
  have htent_low : ∀ x ∈ T_good,
      δ₀ ≤ rTentAvg n E (G.indicator (fun _ ↦ (1 : ℝ))) x := fun x ⟨hxT, hxNot⟩ ↦ by
    have hxT' := D.T_mem_iff.mp hxT
    set t : ℝ := Metric.infDist x E
    have ht_pos : 0 < t := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hxT'.1.1
    let S_filt : Finset ℕ := (Finset.range (D.N + 1)).filter (fun j ↦ t ≤ 16 * D.rad j)
    have hk_in : k ∈ S_filt :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hxT'.2.2.2.1⟩
    let m : ℕ := S_filt.max' ⟨k, hk_in⟩
    have hm_in : m ∈ S_filt := Finset.max'_mem S_filt ⟨k, hk_in⟩
    have hm_le_N : m ≤ D.N :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm_in).1)
    have hkm : k ≤ m := Finset.le_max' S_filt k hk_in
    have ht_le_m : t ≤ 16 * D.rad m := (Finset.mem_filter.mp hm_in).2
    have h2m_lt_t : 2 * D.rad m < t := by
      rcases eq_or_lt_of_le hm_le_N with hmN | hm_lt
      · rw [hmN]; exact D.two_rad_N_lt.trans_le hxT'.2.1
      · have hm1_not : m + 1 ∉ S_filt := fun hmem ↦ by
          have := Finset.le_max' S_filt (m + 1) hmem
          omega
        have hnot_le : ¬ (t ≤ 16 * D.rad (m + 1)) := fun hle ↦
          hm1_not (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm_lt), hle⟩)
        rw [not_le, D.rad_succ m] at hnot_le
        linarith
    let ql (l : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) := D.anc l D.N (D.piTildeN x)
    have hx_Tl (l : ℕ) (_hkl : k ≤ l) (hlm : l ≤ m) : x ∈ D.T l (ql l) := by
      refine D.T_mem_iff.mpr ⟨hxT'.1, hxT'.2.1, hxT'.2.2.1, ?_, rfl⟩
      exact ht_le_m.trans (mul_le_mul_of_nonneg_left (D.rad_anti hlm) (by norm_num))
    have hGm_ge :
        ENNReal.ofReal (c₀ / 2) * μH[n] (D.Q m (ql m)) ≤ μH[n] (G ∩ D.Q m (ql m)) := by
      by_contra hlt
      rw [not_le] at hlt
      let S_bad : Finset ℕ := (Finset.Icc k m).filter (fun l ↦
        μH[n] (G ∩ D.Q l (ql l)) < ENNReal.ofReal (c₀ / 2) * μH[n] (D.Q l (ql l)))
      have hm_bad : m ∈ S_bad :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkm, le_rfl⟩, hlt⟩
      let l₀ : ℕ := S_bad.min' ⟨m, hm_bad⟩
      have hl₀_in : l₀ ∈ S_bad := Finset.min'_mem S_bad ⟨m, hm_bad⟩
      have hl₀_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl₀_in).1
      have hl₀_lt :
          μH[n] (G ∩ D.Q l₀ (ql l₀)) <
            ENNReal.ofReal (c₀ / 2) * μH[n] (D.Q l₀ (ql l₀)) :=
        (Finset.mem_filter.mp hl₀_in).2
      have hl₀_N : l₀ ≤ D.N := hl₀_Icc.2.trans hm_le_N
      have hs_mem : (⟨l₀, Nat.lt_succ_of_le hl₀_N⟩, ql l₀) ∈ StopSet := by
        refine ⟨D.anc_mem hl₀_N (D.piTildeN_mem x), hl₀_Icc.1, ?_, hl₀_lt, ?_⟩
        · calc D.anc k l₀ (ql l₀) = D.anc k D.N (D.piTildeN x) :=
                D.anc_trans hl₀_Icc.1 hl₀_N _
            _ = p := hxT'.2.2.2.2
        · intro l hkl hll₀
          have hll₀' : l < l₀ := hll₀
          have hql : D.anc l l₀ (ql l₀) = ql l := D.anc_trans hll₀'.le hl₀_N _
          rw [hql]
          by_contra hbad_l
          rw [not_le] at hbad_l
          have hl_in : l ∈ S_bad :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hkl, hll₀'.le.trans hl₀_Icc.2⟩, hbad_l⟩
          have hle_min : l₀ ≤ l := Finset.min'_le S_bad l hl_in
          omega
      exact hxNot (Set.mem_iUnion.mpr
        ⟨⟨⟨⟨l₀, Nat.lt_succ_of_le hl₀_N⟩, ql l₀⟩, hs_mem⟩,
          hx_Tl l₀ hl₀_Icc.1 hl₀_Icc.2⟩)
    have hGm_tn : ENNReal.ofReal (c₀ / (2 * C * (64 : ℝ) ^ n) * t ^ n) ≤
        μH[n] (G ∩ D.Q m (ql m)) := by
      have hql_mem : ql m ∈ D.X m := D.anc_mem hm_le_N (D.piTildeN_mem x)
      calc ENNReal.ofReal (c₀ / (2 * C * (64 : ℝ) ^ n) * t ^ n)
          ≤ ENNReal.ofReal ((c₀ / 2) * (C⁻¹ * (D.rad m / 4) ^ n)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hrt : t / 64 ≤ D.rad m / 4 := by linarith
            have hpow : (t / 64) ^ n ≤ (D.rad m / 4) ^ n :=
              pow_le_pow_left₀ (by positivity) hrt n
            calc c₀ / (2 * C * (64 : ℝ) ^ n) * t ^ n
                = (c₀ / 2) * (C⁻¹ * (t / 64) ^ n) := by rw [div_pow]; field_simp
              _ ≤ (c₀ / 2) * (C⁻¹ * (D.rad m / 4) ^ n) := by gcongr
        _ = ENNReal.ofReal (c₀ / 2) * ENNReal.ofReal (C⁻¹ * (D.rad m / 4) ^ n) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (c₀ / 2) * μH[n] (D.Q m (ql m)) :=
            mul_le_mul_right (D.Q_low hm_le_N hql_mem) _
        _ ≤ μH[n] (G ∩ D.Q m (ql m)) := hGm_ge
    have hker_one :
        ∀ z ∈ G ∩ D.Q m (ql m), 1 ≤ rTentKer E x z := fun z ⟨_, hzQ⟩ ↦ by
      have hxz : ‖x - z‖ ≤ 4 * t := by
        rw [← dist_eq_norm]
        have h1 : dist x (ql m) < t + 2 * D.rad m := D.T_dist hm_le_N (hx_Tl m hkm le_rfl)
        have h2 : dist z (ql m) < 2 * D.rad m :=
          Metric.mem_ball.mp (D.Q_outer hm_le_N hzQ).2
        have htri : dist x z ≤ dist x (ql m) + dist (ql m) z := dist_triangle x (ql m) z
        rw [dist_comm (ql m) z] at htri
        linarith
      exact one_le_tentKernel_of_le ht_pos hxz
    have hGm_meas : MeasurableSet (G ∩ D.Q m (ql m)) := hG_meas.inter (D.Q_meas m (ql m))
    have hGm_subE : G ∩ D.Q m (ql m) ⊆ E := fun _ h ↦ hGE h.1
    have hGm_fin : μH[n] (G ∩ D.Q m (ql m)) < ∞ :=
      (measure_mono Set.inter_subset_right).trans_lt (D.Q_lt_top hm_le_N)
    have hint_ge : c₀ / (2 * C * (64 : ℝ) ^ n) * t ^ n ≤
        ∫ y in E, rTentKer E x y * G.indicator (fun _ ↦ (1 : ℝ)) y ∂μH[n] := by
      have h1 : IntegrableOn (fun y ↦ rTentKer E x y * G.indicator (fun _ ↦ (1 : ℝ)) y)
          E μH[n] := by
        refine (hE.integrableOn_tentKernel hn hxT'.1.1).mono' ?_ ?_
        · exact ((hE.integrableOn_tentKernel hn hxT'.1.1).aestronglyMeasurable.mul
            (measurable_const.indicator hG_meas).aestronglyMeasurable)
        · filter_upwards with y
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rTentKer_nonneg E x y)]
          by_cases hy : y ∈ G <;> simp [hy, rTentKer_nonneg E x y]
      have h2 : μH[n].real (G ∩ D.Q m (ql m)) ≤
          ∫ y in G ∩ D.Q m (ql m),
            rTentKer E x y * G.indicator (fun _ ↦ (1 : ℝ)) y ∂μH[n] := by
        calc μH[n].real (G ∩ D.Q m (ql m))
            = ∫ _ in G ∩ D.Q m (ql m), (1 : ℝ) ∂μH[n] := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ ∫ y in G ∩ D.Q m (ql m),
                rTentKer E x y * G.indicator (fun _ ↦ (1 : ℝ)) y ∂μH[n] := by
              refine setIntegral_mono_on (integrableOn_const hGm_fin.ne)
                (h1.mono_set hGm_subE) hGm_meas fun y hy ↦ ?_
              rw [Set.indicator_of_mem hy.1, mul_one]
              exact hker_one y hy
      have h3 : ∫ y in G ∩ D.Q m (ql m),
            rTentKer E x y * G.indicator (fun _ ↦ (1 : ℝ)) y ∂μH[n] ≤
          ∫ y in E, rTentKer E x y * G.indicator (fun _ ↦ (1 : ℝ)) y ∂μH[n] :=
        setIntegral_mono_set h1
          (ae_of_all _ fun y ↦ mul_nonneg (rTentKer_nonneg E x y)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y))
          (ae_of_all _ fun _ hy ↦ hGm_subE hy)
      have h4 : c₀ / (2 * C * (64 : ℝ) ^ n) * t ^ n ≤ μH[n].real (G ∩ D.Q m (ql m)) := by
        rw [Measure.real]
        have := ENNReal.toReal_mono hGm_fin.ne hGm_tn
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      exact h4.trans (h2.trans h3)
    have hW_pos : 0 < tentWeight n E x := hE.tentWeight_pos hn hxT'.1
    have hW_up : tentWeight n E x ≤ C_W * t ^ n := (hE.tentWeight_bounds hn hxT'.1).2
    have hint_nonneg :
        0 ≤ ∫ y in E, rTentKer E x y * G.indicator (fun _ ↦ (1 : ℝ)) y ∂μH[n] :=
      (by positivity : (0 : ℝ) ≤ c₀ / (2 * C * (64 : ℝ) ^ n) * t ^ n).trans hint_ge
    rw [tentAvg_def, ← div_eq_inv_mul]
    calc δ₀ = (c₀ / (2 * C * (64 : ℝ) ^ n) * t ^ n) / (C_W * t ^ n) := by
          dsimp only [δ₀]; field_simp
      _ ≤ (∫ y in E, rTentKer E x y * G.indicator (fun _ ↦ (1 : ℝ)) y ∂μH[n]) /
            tentWeight n E x :=
          div_le_div₀ hint_nonneg hint_ge hW_pos hW_up
  have hgood_le : ∫⁻ x in T_good, w x ∂volume ≤
      ENNReal.ofReal (M₁ / δ₀ ^ 2) * μH[n] (D.Q k p) := by
    have hpt_g : ∀ x ∈ T_good,
        w x ≤ ENNReal.ofReal (δ₀⁻¹ ^ 2) *
          ENNReal.ofReal ((rTentAvg n E (G.indicator (fun _ ↦ (1 : ℝ))) x) ^ 2 *
            ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E)) := fun x hx ↦ by
      have hx' := D.T_mem_iff.mp hx.1
      have ht_pos : 0 < Metric.infDist x E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx'.1.1
      have hsq : δ₀ ^ 2 ≤ (rTentAvg n E (G.indicator (fun _ ↦ (1 : ℝ))) x) ^ 2 :=
        pow_le_pow_left₀ hδ₀_pos.le (htent_low x hx) 2
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E
          = δ₀⁻¹ ^ 2 *
              (δ₀ ^ 2 * ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E)) := by
            field_simp
        _ ≤ δ₀⁻¹ ^ 2 * ((rTentAvg n E (G.indicator (fun _ ↦ (1 : ℝ))) x) ^ 2 *
              ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E)) := by gcongr
    have hTgood_sub : T_good ⊆ nearSet E := fun _ hx ↦ (D.T_mem_iff.mp hx.1).1
    have hrad_k_pos : 0 < D.rad k / 4 := by have := D.rad_pos k; positivity
    calc ∫⁻ x in T_good, w x ∂volume
        ≤ ∫⁻ x in T_good, ENNReal.ofReal (δ₀⁻¹ ^ 2) *
            ENNReal.ofReal ((rTentAvg n E (G.indicator (fun _ ↦ (1 : ℝ))) x) ^ 2 *
              ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E)) ∂volume :=
          setLIntegral_mono' hTgood_meas hpt_g
      _ = ENNReal.ofReal (δ₀⁻¹ ^ 2) *
            ∫⁻ x in T_good,
              ENNReal.ofReal ((rTentAvg n E (G.indicator (fun _ ↦ (1 : ℝ))) x) ^ 2 *
                ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E)) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (δ₀⁻¹ ^ 2) *
            ∫⁻ x in nearSet E,
              ENNReal.ofReal ((rTentAvg n E (G.indicator (fun _ ↦ (1 : ℝ))) x) ^ 2 *
                ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E)) ∂volume :=
          mul_le_mul_right (lintegral_mono_set hTgood_sub) _
      _ ≤ ENNReal.ofReal (δ₀⁻¹ ^ 2) * (ENNReal.ofReal M₁ * μH[n] G) :=
          mul_le_mul_right
            (hTest hE hF_adr hF_sf j₀ k₀ (D.X_sub k hp) hrad_k_pos hG_meas hGE hGF hGB) _
      _ ≤ ENNReal.ofReal (M₁ / δ₀ ^ 2) * μH[n] (D.Q k p) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have hcoef : δ₀⁻¹ ^ 2 * M₁ = M₁ / δ₀ ^ 2 := by field_simp
          rw [hcoef]
          exact mul_le_mul_right (measure_mono hGQ) _
  have hstop_le : ∫⁻ x in T_stop, w x ∂volume ≤
      (ENNReal.ofReal (1 - c₁) * A) * μH[n] (D.Q k p) := by
    calc ∫⁻ x in T_stop, w x ∂volume
        ≤ ∑' s : StopSet, ∫⁻ x in D.T s.1.1.val s.1.2, w x ∂volume :=
          @lintegral_iUnion_le_aux _ _ _ hStop_cnt.to_subtype volume _ w
      _ ≤ ∑' s : StopSet, A * μH[n] (D.Q s.1.1.val s.1.2) :=
          tsum_le_tsum fun s ↦ hA_le_box (Nat.le_of_lt_succ s.1.1.isLt) s.2.1
      _ = A * ∑' s : StopSet, μH[n] (D.Q s.1.1.val s.1.2) := ENNReal.tsum_mul_left
      _ ≤ A * (ENNReal.ofReal (1 - c₁) * μH[n] (D.Q k p)) := mul_le_mul_right hStop_sum_le _
      _ = (ENNReal.ofReal (1 - c₁) * A) * μH[n] (D.Q k p) := by
          rw [← mul_assoc, mul_comm A]
  calc ∫⁻ x in D.T k p, w x ∂volume
      ≤ ∫⁻ x in T_good ∪ T_stop, w x ∂volume :=
        lintegral_mono_set (fun x hx ↦ by
          by_cases h : x ∈ T_stop
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩)
    _ ≤ (∫⁻ x in T_good, w x ∂volume) + ∫⁻ x in T_stop, w x ∂volume :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (M₁ / δ₀ ^ 2) * μH[n] (D.Q k p) +
          (ENNReal.ofReal (1 - c₁) * A) * μH[n] (D.Q k p) := add_le_add hgood_le hstop_le
    _ = (ENNReal.ofReal (M₁ / δ₀ ^ 2) + ENNReal.ofReal (1 - c₁) * A) * μH[n] (D.Q k p) :=
        (add_mul _ _ _).symm

/-- Truncated Carleson box estimate at cutoff $\delta \in (0, r)$ obtained by taking the finite
supremum $A < \infty$ over a finite-scale dyadic box system `D`, absorbing $(1 - c_1) A$, and
covering $B(y_0, r) \cap \mathrm{nearSet}(E) \cap \{\delta \le \mathrm{dist}(\cdot, E)\}$ by
top-level boxes. -/
private lemma dyadicBoxSystem_truncated_bound {n : ℕ} (hn : 1 ≤ n)
    {C C_F C_SF ε M₁ r δ : ℝ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hC : 0 < C) (hε : 0 < ε) (hM₁_pos : 0 < M₁)
    (hr : 0 < r) (hr_diam : ENNReal.ofReal r ≤ Metric.ediam E) (hδ_pos : 0 < δ)
    (hE : IsADRegularSetWith n C E)
    (hTest :
      ∀ ⦃E' F : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsADRegularSetWith n C E' → IsADRegularSetWith n C_F F →
          (∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
            MemLp f 2 (μH[n].restrict F) →
            ∫⁻ z in Fᶜ, ENNReal.ofReal ((rieszTheta n j k F f z) ^ 2 / Metric.infDist z F)
                ∂volume ≤
              ENNReal.ofReal C_SF * ∫⁻ y in F, ENNReal.ofReal (f y ^ 2) ∂μH[n]) →
          ∀ (j k : Fin (n + 1)) {y₀ : EuclideanSpace ℝ (Fin (n + 1))}, y₀ ∈ E' →
            ∀ {r₀ : ℝ}, 0 < r₀ → ∀ {G : Set (EuclideanSpace ℝ (Fin (n + 1)))},
              MeasurableSet G → G ⊆ E' → G ⊆ F → G ⊆ Metric.ball y₀ r₀ →
              ∫⁻ x in nearSet E',
                  ENNReal.ofReal
                    ((rTentAvg n E' (G.indicator (fun _ ↦ (1 : ℝ))) x) ^ 2 *
                      ((rieszThetaOne n j k E' x) ^ 2 / Metric.infDist x E')) ∂volume ≤
                ENNReal.ofReal M₁ * μH[n] G)
    (hBP :
      ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ∈ E →
        ∀ ⦃r' : ℝ⦄, 0 < r' → ENNReal.ofReal r' ≤ Metric.ediam E →
          ∃ F : Set (EuclideanSpace ℝ (Fin (n + 1))),
            IsADRegularSetWith n C_F F ∧
            (∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
              MemLp f 2 (μH[n].restrict F) →
              ∫⁻ z in Fᶜ, ENNReal.ofReal ((rieszTheta n j k F f z) ^ 2 / Metric.infDist z F)
                  ∂volume ≤
                ENNReal.ofReal C_SF * ∫⁻ y in F, ENNReal.ofReal (f y ^ 2) ∂μH[n]) ∧
            ENNReal.ofReal (ε * r' ^ n) ≤ μH[n] (E ∩ Metric.ball x r' ∩ F))
    (j₀ k₀ : Fin (n + 1)) {y₀ : EuclideanSpace ℝ (Fin (n + 1))} (hy₀ : y₀ ∈ E)
    (D : DyadicBoxSystem n E C r δ) :
    let C_up : ℝ := (10 : ℝ) ^ (n + 1) * C
    let C_W : ℝ := 2 * (20 : ℝ) ^ (n + 1) * (8 : ℝ) ^ n * C
    let c₀ : ℝ := min (1 / 2 : ℝ) (ε / ((8 : ℝ) ^ n * C_up))
    let c₁ : ℝ := c₀ / (2 - c₀)
    let δ₀ : ℝ := c₀ / (2 * C * (64 : ℝ) ^ n * C_W)
    let A_BP : ℝ := (M₁ / (c₁ * δ₀ ^ 2)) * C_up * (6 : ℝ) ^ n
    ∫⁻ x in Metric.ball y₀ r ∩ nearSet E ∩ {x | δ ≤ Metric.infDist x E},
        ENNReal.ofReal ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E) ∂volume ≤
      ENNReal.ofReal (A_BP * r ^ n) := by
  classical
  intro C_up C_W c₀ c₁ δ₀ A_BP
  have hCup_pos : 0 < C_up := by dsimp only [C_up]; positivity
  have hCW_pos : 0 < C_W := by dsimp only [C_W]; positivity
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le_half : c₀ ≤ 1 / 2 := min_le_left _ _
  have h2subc₀_pos : 0 < 2 - c₀ := by linarith
  have hc₁_pos : 0 < c₁ := div_pos hc₀_pos h2subc₀_pos
  have hc₁_lt_one : c₁ < 1 := by
    dsimp only [c₁]; rw [div_lt_one h2subc₀_pos]; linarith
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  set A_tree : ℝ := M₁ / (c₁ * δ₀ ^ 2)
  have hAtree_pos : 0 < A_tree := by dsimp only [A_tree]; positivity
  let w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E)
  let A : ℝ≥0∞ :=
    ⨆ (j : Fin (D.N + 1)), ⨆ (p : EuclideanSpace ℝ (Fin (n + 1))) (_ : p ∈ D.X j.val),
      (∫⁻ x in D.T j.val p, w x ∂volume) / μH[n] (D.Q j.val p)
  have hA_le_box {j : ℕ} (hj : j ≤ D.N) {p : EuclideanSpace ℝ (Fin (n + 1))}
      (hp : p ∈ D.X j) : ∫⁻ x in D.T j p, w x ∂volume ≤ A * μH[n] (D.Q j p) := by
    have h1 : (∫⁻ x in D.T j p, w x ∂volume) / μH[n] (D.Q j p) ≤ A :=
      le_iSup_of_le ⟨j, Nat.lt_succ_of_le hj⟩
        (le_iSup_of_le p (le_iSup_of_le hp le_rfl))
    calc ∫⁻ x in D.T j p, w x ∂volume
        = ((∫⁻ x in D.T j p, w x ∂volume) / μH[n] (D.Q j p)) * μH[n] (D.Q j p) :=
          (ENNReal.div_mul_cancel (D.Q_pos hj hp).ne' (D.Q_lt_top hj).ne).symm
      _ ≤ A * μH[n] (D.Q j p) := mul_le_mul_left h1 _
  have hA_lt_top : A < ∞ := by
    set M₀ : ℝ :=
      2 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C
    have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
    set ω : ℝ := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
    have hω_pos : 0 < ω :=
      div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
        (Real.Gamma_pos_of_pos (by positivity))
    set B_fin : ℝ := (M₀ ^ 2 / δ) * (18 : ℝ) ^ (n + 1) * ω * (C * (4 : ℝ) ^ n) * r
    have hB_pos : 0 ≤ B_fin := by dsimp only [B_fin]; positivity
    have hB_le : A ≤ ENNReal.ofReal B_fin := by
      refine iSup_le fun j ↦ iSup_le fun p ↦ iSup_le fun hp ↦ ?_
      have hj : j.val ≤ D.N := Nat.le_of_lt_succ j.isLt
      have hT_sub : D.T j.val p ⊆ Metric.ball p (18 * D.rad j.val) := fun x hx ↦ by
        rw [Metric.mem_ball]
        have h1 := D.T_dist hj hx
        have hx' := D.T_mem_iff.mp hx
        linarith [hx'.2.2.2.1]
      have hw_bd : ∀ x ∈ D.T j.val p, w x ≤ ENNReal.ofReal (M₀ ^ 2 / δ) := fun x hx ↦ by
        have hx' := D.T_mem_iff.mp hx
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : |rieszThetaOne n j₀ k₀ E x| ≤ M₀ :=
          hE.abs_rieszThetaOne_le hn j₀ k₀ hx'.1.1
        have hsq : (rieszThetaOne n j₀ k₀ E x) ^ 2 ≤ M₀ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        exact div_le_div₀ (by positivity) hsq hδ_pos hx'.2.1
      have hint_le : ∫⁻ x in D.T j.val p, w x ∂volume ≤
          ENNReal.ofReal ((M₀ ^ 2 / δ) * ((18 * D.rad j.val) ^ (n + 1) * ω)) := by
        have hradj_pos := D.rad_pos j.val
        calc ∫⁻ x in D.T j.val p, w x ∂volume
            ≤ ∫⁻ _ in D.T j.val p, ENNReal.ofReal (M₀ ^ 2 / δ) ∂volume :=
              setLIntegral_mono' (D.T_meas j.val p) hw_bd
          _ = ENNReal.ofReal (M₀ ^ 2 / δ) * volume (D.T j.val p) := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (M₀ ^ 2 / δ) * volume (Metric.ball p (18 * D.rad j.val)) :=
              mul_le_mul_right (measure_mono hT_sub) _
          _ = ENNReal.ofReal ((M₀ ^ 2 / δ) * ((18 * D.rad j.val) ^ (n + 1) * ω)) := by
              rw [EuclideanSpace.volume_ball, Fintype.card_fin,
                ← ENNReal.ofReal_pow (by positivity),
                ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
      have hreal_bd : (M₀ ^ 2 / δ) * ((18 * D.rad j.val) ^ (n + 1) * ω) ≤
          B_fin * (C⁻¹ * (D.rad j.val / 4) ^ n) := by
        have hrj_le : D.rad j.val ≤ r := D.rad_le_r j.val
        have hpos_j := D.rad_pos j.val
        have hpow : (18 * D.rad j.val) ^ (n + 1) =
            (18 : ℝ) ^ (n + 1) * (D.rad j.val ^ n * D.rad j.val) := by
          rw [mul_pow, pow_succ (D.rad j.val) n]
        calc (M₀ ^ 2 / δ) * ((18 * D.rad j.val) ^ (n + 1) * ω)
            = (M₀ ^ 2 / δ) * (18 : ℝ) ^ (n + 1) * ω * (C * (4 : ℝ) ^ n) * D.rad j.val *
                (C⁻¹ * (D.rad j.val / 4) ^ n) := by
              rw [hpow, div_pow]; field_simp
          _ ≤ B_fin * (C⁻¹ * (D.rad j.val / 4) ^ n) := by
              dsimp only [B_fin]; gcongr
      rw [ENNReal.div_le_iff_le_mul (Or.inl (D.Q_pos hj hp).ne')
        (Or.inl (D.Q_lt_top hj).ne)]
      calc ∫⁻ x in D.T j.val p, w x ∂volume
          ≤ ENNReal.ofReal ((M₀ ^ 2 / δ) * ((18 * D.rad j.val) ^ (n + 1) * ω)) := hint_le
        _ ≤ ENNReal.ofReal (B_fin * (C⁻¹ * (D.rad j.val / 4) ^ n)) :=
            ENNReal.ofReal_le_ofReal hreal_bd
        _ = ENNReal.ofReal B_fin * ENNReal.ofReal (C⁻¹ * (D.rad j.val / 4) ^ n) :=
            ENNReal.ofReal_mul hB_pos
        _ ≤ ENNReal.ofReal B_fin * μH[n] (D.Q j.val p) :=
            mul_le_mul_right (D.Q_low hj hp) _
    exact hB_le.trans_lt ENNReal.ofReal_lt_top
  have hA_boot : A ≤ ENNReal.ofReal (M₁ / δ₀ ^ 2) + ENNReal.ofReal (1 - c₁) * A := by
    refine iSup_le fun j ↦ iSup_le fun p ↦ iSup_le fun hp ↦ ?_
    have hj : j.val ≤ D.N := Nat.le_of_lt_succ j.isLt
    rw [ENNReal.div_le_iff_le_mul (Or.inl (D.Q_pos hj hp).ne') (Or.inl (D.Q_lt_top hj).ne)]
    exact dyadicBoxSystem_boot_cube hn hC hε hM₁_pos hr hr_diam hE hTest hBP j₀ k₀ D A
      hA_le_box j.val hj hp
  have hA_le_tree : A ≤ ENNReal.ofReal A_tree := by
    have hA_ne : A ≠ ∞ := hA_lt_top.ne
    have hrhs_ne : ENNReal.ofReal (M₁ / δ₀ ^ 2) + ENNReal.ofReal (1 - c₁) * A ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_ne⟩
    have hreal : A.toReal ≤ M₁ / δ₀ ^ 2 + (1 - c₁) * A.toReal := by
      have h1 := ENNReal.toReal_mono hrhs_ne hA_boot
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_ne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by linarith)] at h1
      exact h1
    have hreal2 : A.toReal ≤ A_tree := by
      dsimp only [A_tree]
      have hcA : c₁ * A.toReal ≤ M₁ / δ₀ ^ 2 := by linarith
      rw [le_div_iff₀ (by positivity)]
      calc A.toReal * (c₁ * δ₀ ^ 2) = (c₁ * A.toReal) * δ₀ ^ 2 := by ring
        _ ≤ (M₁ / δ₀ ^ 2) * δ₀ ^ 2 := by gcongr
        _ = M₁ := by field_simp
    calc A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA_ne).symm
      _ ≤ ENNReal.ofReal A_tree := ENNReal.ofReal_le_ofReal hreal2
  let TopSet : Set (EuclideanSpace ℝ (Fin (n + 1))) := {p ∈ D.X 0 | dist p y₀ < 4 * r}
  have hTop_cnt : TopSet.Countable := (D.X_cnt 0).mono fun _ h ↦ h.1
  have hcov_top : Metric.ball y₀ r ∩ nearSet E ∩ {x | δ ≤ Metric.infDist x E} ⊆
      ⋃ p : TopSet, D.T 0 p.1 := fun x ⟨⟨hxB, hxNear⟩, hxδ⟩ ↦ by
    have ht_lt : Metric.infDist x E < r :=
      (Metric.infDist_le_dist_of_mem hy₀).trans_lt (Metric.mem_ball.mp hxB)
    have hxT0 : x ∈ D.T 0 (D.anc 0 D.N (D.piTildeN x)) := by
      refine D.T_mem_iff.mpr ⟨hxNear, hxδ, ht_lt.le, ?_, rfl⟩
      rw [D.rad_zero]; linarith
    have hp_dist : dist (D.anc 0 D.N (D.piTildeN x)) y₀ < 4 * r := by
      have h1 : dist x (D.anc 0 D.N (D.piTildeN x)) < Metric.infDist x E + 2 * D.rad 0 :=
        D.T_dist (Nat.zero_le D.N) hxT0
      have h2 : dist x y₀ < r := Metric.mem_ball.mp hxB
      have htri : dist (D.anc 0 D.N (D.piTildeN x)) y₀ ≤
          dist (D.anc 0 D.N (D.piTildeN x)) x + dist x y₀ := dist_triangle _ x y₀
      rw [dist_comm (D.anc 0 D.N (D.piTildeN x)) x] at htri
      rw [D.rad_zero] at h1
      linarith
    exact Set.mem_iUnion.mpr
      ⟨⟨D.anc 0 D.N (D.piTildeN x), D.anc_mem (Nat.zero_le D.N) (D.piTildeN_mem x), hp_dist⟩,
        hxT0⟩
  have hTop_disj : Pairwise (fun p₁ p₂ : TopSet ↦ Disjoint (D.Q 0 p₁.1) (D.Q 0 p₂.1)) :=
    fun _ _ hne ↦ D.Q_disj_same fun h ↦ hne (Subtype.ext h)
  have hTop_sub : (⋃ p : TopSet, D.Q 0 p.1) ⊆ E ∩ Metric.ball y₀ (6 * r) := fun y hy ↦ by
    rcases Set.mem_iUnion.mp hy with ⟨p, hyQ⟩
    have h1 := D.Q_outer (Nat.zero_le D.N) hyQ
    refine ⟨h1.1, Metric.mem_ball.mpr ?_⟩
    have hdy : dist y p.1 < 2 * r := by simpa [D.rad_zero] using Metric.mem_ball.mp h1.2
    have htri : dist y y₀ ≤ dist y p.1 + dist p.1 y₀ := dist_triangle y p.1 y₀
    linarith [p.2.2]
  calc ∫⁻ x in Metric.ball y₀ r ∩ nearSet E ∩ {x | δ ≤ Metric.infDist x E},
          w x ∂volume
      ≤ ∫⁻ x in ⋃ p : TopSet, D.T 0 p.1, w x ∂volume := lintegral_mono_set hcov_top
    _ ≤ ∑' p : TopSet, ∫⁻ x in D.T 0 p.1, w x ∂volume :=
        @lintegral_iUnion_le_aux _ _ _ hTop_cnt.to_subtype volume _ w
    _ ≤ ∑' p : TopSet, ENNReal.ofReal A_tree * μH[n] (D.Q 0 p.1) :=
        tsum_le_tsum fun p ↦ (hA_le_box (Nat.zero_le D.N) p.2.1).trans
          (mul_le_mul_left hA_le_tree _)
    _ = ENNReal.ofReal A_tree * ∑' p : TopSet, μH[n] (D.Q 0 p.1) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal A_tree * μH[n] (⋃ p : TopSet, D.Q 0 p.1) := by
        rw [@measure_iUnion_aux _ _ _ hTop_cnt.to_subtype μH[n] _ hTop_disj
          fun p ↦ D.Q_meas 0 p.1]
    _ ≤ ENNReal.ofReal A_tree * μH[n] (E ∩ Metric.ball y₀ (6 * r)) :=
        mul_le_mul_right (measure_mono hTop_sub) _
    _ ≤ ENNReal.ofReal A_tree * ENNReal.ofReal (C_up * (6 * r) ^ n) :=
        mul_le_mul_right (hE.upper_bound_all hn y₀ (by positivity)) _
    _ = ENNReal.ofReal (A_BP * r ^ n) := by
        rw [← ENNReal.ofReal_mul hAtree_pos.le]
        congr 1; dsimp only [A_BP, A_tree]; rw [mul_pow]; ring

/-- **Local $T(b)$ Carleson Bootstrapping via Finite-Scale Borel Christ Dyadic Tree**:
Suppose $E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$) is $(n, C)$-ADR and every ball $B(x, r)$
($x \in E, 0 < r \le \mathrm{diam}(E)$) meets some $(n, C_F)$-ADR set $F$ satisfying the uniform
coordinate `rieszTheta` $L^2$ square-function bound with constant $C_{\mathrm{SF}}$ in
$\mathcal{H}^n$-measure at least $\varepsilon r^n$. Then for every $j, k \in \mathrm{Fin}(n+1)$,
the constant-input square-function weight
$x \mapsto \mathrm{dist}(x, E)^{-1} |\Theta_{j,k}^E(1)(x)|^2$ satisfies
`MeasureTheory.IsCarlesonWeightOn n A_BP E` with $A_{\mathrm{BP}} = A_{\mathrm{BP}}(n, C, C_F,
C_{\mathrm{SF}}, \varepsilon) > 0$. -/
theorem exists_isCarlesonWeightOn_of_bigPieces (n : ℕ) (hn : 1 ≤ n)
    {C : ℝ} (C_F : ℝ) {C_SF ε : ℝ} (hC : 0 < C) (hCSF : 0 < C_SF) (hε : 0 < ε) :
    ∃ A_BP : ℝ, 0 < A_BP ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        (∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ∈ E →
          ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
            ∃ F : Set (EuclideanSpace ℝ (Fin (n + 1))),
              IsADRegularSetWith n C_F F ∧
              (∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
                MemLp f 2 (μH[n].restrict F) →
                ∫⁻ z in Fᶜ, ENNReal.ofReal ((rieszTheta n j k F f z) ^ 2 / Metric.infDist z F)
                    ∂volume ≤
                  ENNReal.ofReal C_SF * ∫⁻ y in F, ENNReal.ofReal (f y ^ 2) ∂μH[n]) ∧
              ENNReal.ofReal (ε * r ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ F)) →
        ∀ j k : Fin (n + 1), IsCarlesonWeightOn n A_BP E
          (fun x ↦ ENNReal.ofReal ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E)) := by
  classical
  obtain ⟨M₁, hM₁_pos, hTest⟩ :=
    exists_lintegral_tentAvg_indicator_sq_mul_le n hn C_F hC hCSF
  let C_up : ℝ := (10 : ℝ) ^ (n + 1) * C
  let C_W : ℝ := 2 * (20 : ℝ) ^ (n + 1) * (8 : ℝ) ^ n * C
  let c₀ : ℝ := min (1 / 2 : ℝ) (ε / ((8 : ℝ) ^ n * C_up))
  let c₁ : ℝ := c₀ / (2 - c₀)
  let δ₀ : ℝ := c₀ / (2 * C * (64 : ℝ) ^ n * C_W)
  let A_BP : ℝ := (M₁ / (c₁ * δ₀ ^ 2)) * C_up * (6 : ℝ) ^ n
  have hCup_pos : 0 < C_up := by dsimp only [C_up]; positivity
  have hCW_pos : 0 < C_W := by dsimp only [C_W]; positivity
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le_half : c₀ ≤ 1 / 2 := min_le_left _ _
  have hc₁_pos : 0 < c₁ := div_pos hc₀_pos (by linarith)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  refine ⟨A_BP, by dsimp only [A_BP]; positivity,
    fun E hE hBP j₀ k₀ y₀ hy₀ r hr hr_diam ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E)
  let D (m : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {x | r / ((m : ℝ) + 2) ≤ Metric.infDist x E}
  have hD_meas (m : ℕ) : MeasurableSet (D m) :=
    (isClosed_le continuous_const (Metric.continuous_infDist_pt E)).measurableSet
  have hw_aem : AEMeasurable w (volume.restrict (Metric.ball y₀ r ∩ nearSet E)) := by
    have hnear_sub : Metric.ball y₀ r ∩ nearSet E ⊆ Eᶜ := fun _ hx ↦ hx.2.1
    have hcont : ContinuousOn (fun x ↦ (rieszThetaOne n j₀ k₀ E x) ^ 2 / Metric.infDist x E)
        (Metric.ball y₀ r ∩ nearSet E) :=
      (((hE.continuousOn_rieszThetaOne hn j₀ k₀).mono hnear_sub).pow 2).div
        (Metric.continuous_infDist_pt E).continuousOn fun x hx ↦
          ((hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.2.1).ne'
    exact (hcont.aestronglyMeasurable
      (measurableSet_ball.inter (measurableSet_nearSet hE.isClosed))).aemeasurable.ennreal_ofReal
  let fseq (m : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := (D m).indicator w
  have hf_meas (m : ℕ) :
      AEMeasurable (fseq m) (volume.restrict (Metric.ball y₀ r ∩ nearSet E)) :=
    hw_aem.indicator (hD_meas m)
  have hf_mono : ∀ x, Monotone (fun m ↦ fseq m x) := fun x m₁ m₂ hle ↦ by
    dsimp only [fseq]
    by_cases h1 : x ∈ D m₁
    · have h2 : x ∈ D m₂ := by
        have hden : r / ((m₂ : ℝ) + 2) ≤ r / ((m₁ : ℝ) + 2) :=
          div_le_div_of_nonneg_left hr.le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hle 2)
        exact hden.trans h1
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h1]; exact bot_le
  have hsup_eq :
      ∀ x ∈ Metric.ball y₀ r ∩ nearSet E, (⨆ m : ℕ, fseq m x) = w x := fun x hx ↦ by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun m ↦ ?_
      dsimp only [fseq]
      by_cases hm : x ∈ D m
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    · have ht_pos : 0 < Metric.infDist x E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.2.1
      obtain ⟨m, hm⟩ := exists_nat_gt (r / Metric.infDist x E)
      have hxDm : x ∈ D m := by
        change r / ((m : ℝ) + 2) ≤ Metric.infDist x E
        rw [div_le_iff₀ (by positivity)]
        have hm2 : r / Metric.infDist x E ≤ (m : ℝ) + 2 := by linarith
        calc r = Metric.infDist x E * (r / Metric.infDist x E) := by field_simp
          _ ≤ Metric.infDist x E * ((m : ℝ) + 2) := by gcongr
      refine le_iSup_of_le m ?_
      dsimp only [fseq]; rw [Set.indicator_of_mem hxDm]
  calc ∫⁻ x in Metric.ball y₀ r ∩ nearSet E, w x ∂volume
      = ∫⁻ x in Metric.ball y₀ r ∩ nearSet E, (⨆ m : ℕ, fseq m x) ∂volume :=
        setLIntegral_congr_fun (measurableSet_ball.inter (measurableSet_nearSet hE.isClosed))
          fun x hx ↦ (hsup_eq x hx).symm
    _ = ⨆ m : ℕ, ∫⁻ x in Metric.ball y₀ r ∩ nearSet E, fseq m x ∂volume :=
        lintegral_iSup' hf_meas (ae_of_all _ hf_mono)
    _ ≤ ENNReal.ofReal (A_BP * r ^ n) := by
        refine iSup_le fun m ↦ ?_
        have hδ_pos : 0 < r / ((m : ℝ) + 2) := by positivity
        obtain ⟨S⟩ := exists_dyadicBoxSystem hn hE hr hr_diam hδ_pos
        dsimp only [fseq]
        rw [lintegral_indicator (hD_meas m), Measure.restrict_restrict (hD_meas m),
          Set.inter_comm]
        exact dyadicBoxSystem_truncated_bound hn hC hε hM₁_pos hr hr_diam hδ_pos hE hTest
          hBP j₀ k₀ hy₀ S

end BigPiecesCarleson

/-! ### Section 2: Big-Pieces Stability and Iterated BPLG Induction -/

section BigPiecesStability

/-- **Big-Pieces Stability Theorem for Coordinate Riesz Square Functions**:
If $E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$) is $(n, C)$-ADR and every ball $B(x, r)$
($x \in E, 0 < r \le \mathrm{diam}(E)$) contains an $\varepsilon r^n$-piece of some
$(n, C_F)$-ADR set $F$ satisfying the coordinate `rieszTheta` $L^2$ square-function bound with
constant $C_{\mathrm{SF}}$, then $E$ itself satisfies the coordinate `rieszTheta` $L^2$
square-function bound with constant $C_{\mathrm{BP}}(n, C, C_F, C_{\mathrm{SF}}, \varepsilon)
> 0$. -/
theorem exists_lintegral_rieszTheta_le_of_bigPieces (n : ℕ) (hn : 1 ≤ n)
    {C : ℝ} (C_F : ℝ) {C_SF ε : ℝ} (hC : 0 < C) (hCSF : 0 < C_SF) (hε : 0 < ε) :
    ∃ C_BP : ℝ, 0 < C_BP ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        (∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ∈ E →
          ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
            ∃ F : Set (EuclideanSpace ℝ (Fin (n + 1))),
              IsADRegularSetWith n C_F F ∧
              (∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
                MemLp f 2 (μH[n].restrict F) →
                ∫⁻ z in Fᶜ, ENNReal.ofReal ((rieszTheta n j k F f z) ^ 2 / Metric.infDist z F)
                    ∂volume ≤
                  ENNReal.ofReal C_SF * ∫⁻ y in F, ENNReal.ofReal (f y ^ 2) ∂μH[n]) ∧
              ENNReal.ofReal (ε * r ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ F)) →
        ∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
          MemLp f 2 (μH[n].restrict E) →
          ∫⁻ x in Eᶜ,
              ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ∂volume ≤
            ENNReal.ofReal C_BP * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  obtain ⟨A_BP, hABP_pos, hCarl⟩ :=
    exists_isCarlesonWeightOn_of_bigPieces n hn C_F hC hCSF hε
  obtain ⟨C₀, C₁, hC₀_pos, hC₁_pos, hT1⟩ :=
    exists_lintegral_rieszTheta_le_of_carleson n hn hC
  exact ⟨C₀ + C₁ * A_BP, by positivity, fun E hE hBP j k f hf ↦
    hT1 hE j k hABP_pos.le (hCarl hE hBP j k) hf⟩

/-- **Coordinate Riesz Square-Function Bound on Iterated BPLG Sets**:
For every dimension $n \ge 1$, depth $k \in \mathbb{N}$, and parameters $C, \varepsilon, M > 0$,
there exists $C_{\mathrm{SF}}(n, k, C, \varepsilon, M) > 0$ such that every set
$E \subseteq \mathbb{R}^{n+1}$ satisfying `MeasureTheory.HasIteratedBPLGWith n k C ε M E`
obeys the uniform coordinate `rieszTheta` $L^2$ square-function estimate. -/
theorem exists_lintegral_rieszTheta_le_of_hasIteratedBPLGWith (n : ℕ) (hn : 1 ≤ n)
    (k : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    ∃ C_SF : ℝ, 0 < C_SF ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, HasIteratedBPLGWith n k C ε M E →
        ∀ (j k' : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
          MemLp f 2 (μH[n].restrict E) →
          ∫⁻ x in Eᶜ,
              ENNReal.ofReal ((rieszTheta n j k' E f x) ^ 2 / Metric.infDist x E) ∂volume ≤
            ENNReal.ofReal C_SF * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  induction k generalizing C with
  | zero =>
    obtain ⟨C_LG, hCLG_pos, hLG⟩ :=
      exists_lintegral_rieszTheta_le_of_isRotatedLipschitzGraphWith n hn M
    exact ⟨C_LG, hCLG_pos, fun E hE j k' f hf ↦ hLG hE.2.2.2 j k' hf⟩
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨C_LG, hCLG_pos, hLG⟩ :=
        exists_lintegral_rieszTheta_le_of_isRotatedLipschitzGraphWith n hn M
      obtain ⟨C_BP, hCBP_pos, hBP⟩ :=
        exists_lintegral_rieszTheta_le_of_bigPieces n hn (lipschitzGraphADRConst n M)
          hC hCLG_pos hε
      refine ⟨C_BP, hCBP_pos, fun E hE j k' f hf ↦ ?_⟩
      have hE1 : HasBPLGWith n C ε M E := hasIteratedBPLGWith_one_iff.mp hE
      refine hBP hE1.isADRegularSetWith (fun x hx r hr hr_diam ↦ ?_) j k' hf
      obtain ⟨Γ, hΓ, hmeas⟩ := hE1.exists_graph hx hr hr_diam
      exact ⟨Γ, hΓ.isADRegularSetWith,
        fun j₁ k₁ f₁ hf₁ ↦ hLG hΓ j₁ k₁ hf₁, hmeas⟩
    | succ k' =>
      obtain ⟨C_prev, hCprev_pos, hprev⟩ := ih hM
      obtain ⟨C_BP, hCBP_pos, hBP⟩ :=
        exists_lintegral_rieszTheta_le_of_bigPieces n hn (M : ℝ) hC hCprev_pos hε
      refine ⟨C_BP, hCBP_pos, fun E hE j k₁ f hf ↦ ?_⟩
      have hE2 := hasIteratedBPLGWith_add_two_iff.mp hE
      refine hBP hE2.1 (fun x hx r hr hr_diam ↦ ?_) j k₁ hf
      obtain ⟨Ω, hΩ, hmeas⟩ := hE2.2.2.2 hx hr hr_diam
      exact ⟨Ω, hΩ.isADRegularSetWith,
        fun j₁ k₂ f₁ hf₁ ↦ hprev hΩ j₁ k₂ hf₁, hmeas⟩

/-- **Vector Riesz Layer Potential Square-Function Bound on Iterated BPLG Sets**:
For every dimension $n \ge 1$, depth $k \in \mathbb{N}$, and parameters $C, \varepsilon, M > 0$,
there exists $C_{\mathrm{Riesz}}(n, k, C, \varepsilon, M) > 0$ such that every set
$E \subseteq \mathbb{R}^{n+1}$ satisfying `MeasureTheory.HasIteratedBPLGWith n k C ε M E`
obeys the full vector Riesz layer potential $L^2$ Carleson square-function estimate
$$\int_{E^c} \mathrm{dist}(x, E) \lVert D(\mathcal{R}_E f)(x) \rVert^2 \, dx
  \le C_{\mathrm{Riesz}} \int_E f(y)^2 \, d\mathcal{H}^n(y).$$ -/
theorem exists_lintegral_vectorRiesz_le_of_hasIteratedBPLGWith (n : ℕ) (hn : 1 ≤ n)
    (k : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    ∃ C_Riesz : ℝ, 0 < C_Riesz ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, HasIteratedBPLGWith n k C ε M E →
        ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
          ∫⁻ x in Eᶜ,
              ENNReal.ofReal (Metric.infDist x E *
                ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
            ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  obtain ⟨C_SF, hCSF_pos, hcoord⟩ :=
    exists_lintegral_rieszTheta_le_of_hasIteratedBPLGWith n hn k hC hε hM
  set N2 : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  have hN2_pos : 0 < N2 := by positivity
  refine ⟨N2 * C_SF, by positivity, fun E hE f hf ↦ ?_⟩
  have hE_adr : IsADRegularSetWith n C E := hE.isADRegularSetWith
  have hmeas_jk (j k' : Fin (n + 1)) : AEMeasurable
      (fun x ↦ ENNReal.ofReal ((rieszTheta n j k' E f x) ^ 2 / Metric.infDist x E))
      (volume.restrict Eᶜ) := by
    have hcont : ContinuousOn
        (fun x ↦ (rieszTheta n j k' E f x) ^ 2 / Metric.infDist x E) Eᶜ :=
      ((hE_adr.continuousOn_rieszTheta hn j k' hf).pow 2).div
        (Metric.continuous_infDist_pt E).continuousOn fun x hx ↦
          ((hE_adr.isClosed.notMem_iff_infDist_pos hE_adr.nonempty).mp hx).ne'
    exact (hcont.aestronglyMeasurable
      hE_adr.isClosed.measurableSet.compl).aemeasurable.ennreal_ofReal
  have hpt : ∀ x ∈ Eᶜ,
      ENNReal.ofReal (Metric.infDist x E *
        ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ≤
      ∑ j : Fin (n + 1), ∑ k' : Fin (n + 1),
        ENNReal.ofReal ((rieszTheta n j k' E f x) ^ 2 / Metric.infDist x E) := fun x hx ↦ by
    have ht_pos : 0 < Metric.infDist x E :=
      (hE_adr.isClosed.notMem_iff_infDist_pos hE_adr.nonempty).mp hx
    have hhs := norm_fderiv_vectorRieszLayerPotential_sq_le ⟨C, hE_adr⟩ hf hx
    have hsum_eq :
        Metric.infDist x E * ∑ j : Fin (n + 1), ∑ k' : Fin (n + 1),
          (∫ y in E, rieszDerivKernel n j k' (x - y) * f y ∂μH[n]) ^ 2 =
        ∑ j : Fin (n + 1), ∑ k' : Fin (n + 1),
          (rieszTheta n j k' E f x) ^ 2 / Metric.infDist x E := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [rieszTheta_def]; field_simp
    have hreal : Metric.infDist x E * ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2 ≤
        ∑ j : Fin (n + 1), ∑ k' : Fin (n + 1),
          (rieszTheta n j k' E f x) ^ 2 / Metric.infDist x E :=
      (mul_le_mul_of_nonneg_left hhs ht_pos.le).trans_eq hsum_eq
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun k' _ ↦ by positivity]
    refine Finset.sum_congr rfl fun j _ ↦
      ENNReal.ofReal_sum_of_nonneg fun k' _ ↦ by positivity
  calc ∫⁻ x in Eᶜ,
        ENNReal.ofReal (Metric.infDist x E *
          ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume
      ≤ ∫⁻ x in Eᶜ, ∑ j : Fin (n + 1), ∑ k' : Fin (n + 1),
          ENNReal.ofReal ((rieszTheta n j k' E f x) ^ 2 / Metric.infDist x E) ∂volume :=
        setLIntegral_mono' hE_adr.isClosed.measurableSet.compl hpt
    _ = ∑ j : Fin (n + 1), ∑ k' : Fin (n + 1),
          ∫⁻ x in Eᶜ, ENNReal.ofReal ((rieszTheta n j k' E f x) ^ 2 / Metric.infDist x E)
            ∂volume := by
        rw [lintegral_finsetSum' _ fun j _ ↦
          Finset.aemeasurable_fun_sum _ fun k' _ ↦ hmeas_jk j k']
        refine Finset.sum_congr rfl fun j _ ↦
          lintegral_finsetSum' _ fun k' _ ↦ hmeas_jk j k'
    _ ≤ ∑ _j : Fin (n + 1), ∑ _k' : Fin (n + 1),
          ENNReal.ofReal C_SF * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k' _ ↦
          hcoord hE j k' hf
    _ = ENNReal.ofReal (N2 * C_SF) * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc]
        have hcard :
            ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal N2 := by
          dsimp only [N2]
          rw [sq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        rw [hcard, ← ENNReal.ofReal_mul hN2_pos.le]

end BigPiecesStability

end MeasureTheory
