module

public import PaperLib.Geometry.Metric.Alexandrov.BishopGromov
public import PaperLib.Geometry.Metric.Alexandrov.Strainer
public import Mathlib.Data.Nat.Log

/-!
# Unconditional Doubling, Angular Total Boundedness, and SRA-Freeness for Alexandrov Spaces

This module combines the Burago–Gromov–Perelman regular-ball theorem
(`PaperLib.Geometry.Metric.Alexandrov.Strainer`) with synthetic Bishop–Gromov Hausdorff measure
comparison (`PaperLib.Geometry.Metric.Alexandrov.BishopGromov`) to remove the auxiliary
Hausdorff-measure hypothesis unconditionally for every $n$-dimensional Alexandrov space of
curvature bounded below by $k \in \mathbb{R}$. It also establishes the general pigeonhole covering
criterion upgrading local $\mathrm{SRA}(\alpha)$-freeness on small balls to uniform
$\mathrm{SRA}(\alpha)$-freeness on arbitrarily large balls in doubling metric spaces.

## Main declarations

- `Metric.IsAlexandrovSpaceOfDim.hasPosFiniteBallHausdorffMeasure_of_nonpos`,
  `Metric.IsAlexandrovSpaceOfDim.hasPosFiniteBallHausdorffMeasure`: every $n$-dimensional
  Alexandrov space of curvature $\ge k$ ($k \in \mathbb{R}$, no `[Nonempty X]` assumption) has
  positive finite $n$-dimensional Hausdorff measure on every positive-radius open ball.
- `Metric.IsAlexandrovSpaceOfDim.isDoublingWith_of_nonneg`,
  `Metric.IsAlexandrovSpaceOfDim.isDoubling_of_nonneg`,
  `Metric.IsAlexandrovSpaceOfDim.isDoublingWith_ball_of_nonpos`,
  `Metric.IsAlexandrovSpaceOfDim.isDoublingWith_ball`: unconditional uniform global doubling
  ($k \ge 0$, constant $12^n$) and ball doubling ($k \in \mathbb{R}$).
- `Metric.IsAlexandrovSpaceOfDim.isATBWith_of_nonneg`,
  `Metric.IsAlexandrovSpaceOfDim.isATB_of_nonneg`,
  `Metric.IsAlexandrovSpaceOfDim.isATBAtWith_of_neg`,
  `Metric.IsAlexandrovSpaceOfDim.exists_isATBAtWith`,
  `Metric.IsAlexandrovSpaceOfDim.isLocallyATB`: unconditional uniform global ($k \ge 0$) and local
  ($k \in \mathbb{R}$) angular total boundedness.
- `Metric.isSraFree_of_finite_cover`, `Metric.dyadicCoverSteps`,
  `Metric.isSraFree_ball_of_isDoublingWith_ball`: general pigeonhole upgrades from local
  $\mathrm{SRA}(\alpha)$-freeness to global/ball $\mathrm{SRA}(\alpha)$-freeness.
- `Metric.alexandrovZeroSraConst`, `Metric.alexandrovBallSraConst`,
  `Metric.IsAlexandrovSpaceOfDim.isSraFree_of_nonneg`,
  `Metric.IsAlexandrovSpaceOfDim.isSraFree_ball_of_neg`,
  `Metric.IsAlexandrovSpaceOfDim.exists_isSraFree_ball`: unconditional uniform global ($k \ge 0$)
  and ball ($k \in \mathbb{R}$) $\mathrm{SRA}(\alpha)$-freeness for $n$-dimensional Alexandrov
  spaces.
- `Metric.isSraFree_of_isLocallyATB_proper_ball`: qualitative ball $\mathrm{SRA}(\alpha)$-freeness
  in proper locally $\mathrm{ATB}(\varepsilon)$ metric spaces.
- `Metric.isSraFree_euclideanSpace_of_alexandrov`,
  `Metric.isDoublingWith_euclideanSpace_of_alexandrov`,
  `Metric.not_isAlexandrovSpaceOfDim_boundedContinuousFunction`: nontrivial positive and negative
  witnesses.
-/

public section

open Set Filter
open scoped ENNReal Topology

namespace Metric

/-! ### 1. Positive Finite Ball Hausdorff Measure on Alexandrov Spaces -/

section HausdorffMeasure

variable {X : Type*} [MetricSpace X]

/-- Every $n$-dimensional Alexandrov space of curvature bounded below by $k \le 0$ has positive
finite $n$-dimensional Hausdorff measure on every positive-radius open ball (handling the empty
space case when $n = 0$ without requiring `[Nonempty X]`). -/
theorem IsAlexandrovSpaceOfDim.hasPosFiniteBallHausdorffMeasure_of_nonpos {k : ℝ} (hk : k ≤ 0)
    {n : ℕ} (h : IsAlexandrovSpaceOfDim k n X) :
    HasPosFiniteBallHausdorffMeasure n X := by
  by_cases hne : Nonempty X
  · let _ : MeasurableSpace X := borel X
    have _ : BorelSpace X := ⟨rfl⟩
    have halex : IsAlexandrovSpace k X := (isAlexandrovSpaceOfDim_iff.mp h).1
    have hdim : dimH (Set.univ : Set X) = (n : ℝ≥0∞) := (isAlexandrovSpaceOfDim_iff.mp h).2
    have _ : TauCeti.IsGeodesicSpace X := halex.isGeodesicSpace
    have hcbb : IsCBB k X := (isAlexandrovSpace_iff.mp halex).2.2.2
    obtain ⟨m, -, p, ρ, hρ, hpos, hlt⟩ :=
      exists_ball_pos_finite_hausdorffMeasure_of_isAlexandrovSpaceOfDim hk h
    have hm_dim : dimH (Set.univ : Set X) = (m : ℝ≥0∞) :=
      dimH_univ_eq_of_exists_ball_of_isCBB hk hcbb hρ hpos hlt
    have hmn : m = n := by
      have hcast : (m : ℝ≥0∞) = (n : ℝ≥0∞) := hm_dim.symm.trans hdim
      exact Nat.cast_inj.mp hcast
    subst hmn
    exact hasPosFiniteBallHausdorffMeasure_of_exists_ball_of_isCBB hk hcbb hρ hpos hlt
  · have : IsEmpty X := not_nonempty_iff.mp hne
    rw [hasPosFiniteBallHausdorffMeasure_def]
    intro _ _ x
    exact IsEmpty.elim this x

/-- Every $n$-dimensional Alexandrov space of curvature bounded below by any $k \in \mathbb{R}$
has positive finite $n$-dimensional Hausdorff measure on every positive-radius open ball. -/
theorem IsAlexandrovSpaceOfDim.hasPosFiniteBallHausdorffMeasure {k : ℝ} {n : ℕ}
    (h : IsAlexandrovSpaceOfDim k n X) :
    HasPosFiniteBallHausdorffMeasure n X :=
  (h.mono (min_le_left k 0)).hasPosFiniteBallHausdorffMeasure_of_nonpos (min_le_right k 0)

end HausdorffMeasure

/-! ### 2. Unconditional Uniform Doubling and Angular Total Boundedness -/

section DoublingAndATB

variable {X : Type*} [MetricSpace X]

/-- Every $n$-dimensional Alexandrov space of nonnegative curvature ($k \ge 0$) is globally metric
doubling with explicit uniform constant $12^n$. -/
theorem IsAlexandrovSpaceOfDim.isDoublingWith_of_nonneg {k : ℝ} (hk : 0 ≤ k) {n : ℕ}
    (h : IsAlexandrovSpaceOfDim k n X) :
    IsDoublingWith (12 ^ n) X := by
  have h0 : IsAlexandrovSpaceOfDim 0 n X := h.mono hk
  have halex : IsAlexandrovSpace 0 X := (isAlexandrovSpaceOfDim_iff.mp h0).1
  have _ : TauCeti.IsGeodesicSpace X := halex.isGeodesicSpace
  exact isDoublingWith_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure
    (isAlexandrovSpace_iff.mp halex).2.2.2 h0.hasPosFiniteBallHausdorffMeasure

/-- Qualitative global metric doubling for every $n$-dimensional Alexandrov space of nonnegative
curvature ($k \ge 0$). -/
theorem IsAlexandrovSpaceOfDim.isDoubling_of_nonneg {k : ℝ} (hk : 0 ≤ k) {n : ℕ}
    (h : IsAlexandrovSpaceOfDim k n X) :
    IsDoubling X :=
  (h.isDoublingWith_of_nonneg hk).isDoubling

/-- Every open ball $B(p, R)$ ($R > 0$) in an $n$-dimensional Alexandrov space of curvature
$\ge k$ ($k \le 0$) is metric doubling with explicit constant `cbbBallDoublingConst n k R`. -/
theorem IsAlexandrovSpaceOfDim.isDoublingWith_ball_of_nonpos {k : ℝ} (hk : k ≤ 0) {n : ℕ}
    (h : IsAlexandrovSpaceOfDim k n X) (p : X) {R : ℝ} (hR : 0 < R) :
    IsDoublingWith (cbbBallDoublingConst n k R) (ball p R) := by
  have halex : IsAlexandrovSpace k X := (isAlexandrovSpaceOfDim_iff.mp h).1
  have _ : TauCeti.IsGeodesicSpace X := halex.isGeodesicSpace
  exact isDoublingWith_ball_of_isCBB_of_hasPosFiniteBallHausdorffMeasure hk
    (isAlexandrovSpace_iff.mp halex).2.2.2 h.hasPosFiniteBallHausdorffMeasure p hR

/-- Every open ball $B(p, R)$ ($R > 0$) in an $n$-dimensional Alexandrov space of curvature
$\ge k$ ($k \in \mathbb{R}$) is metric doubling with explicit constant
`cbbBallDoublingConst n (min k 0) R`. -/
theorem IsAlexandrovSpaceOfDim.isDoublingWith_ball {k : ℝ} {n : ℕ}
    (h : IsAlexandrovSpaceOfDim k n X) (p : X) {R : ℝ} (hR : 0 < R) :
    IsDoublingWith (cbbBallDoublingConst n (min k 0) R) (ball p R) :=
  (h.mono (min_le_left k 0)).isDoublingWith_ball_of_nonpos (min_le_right k 0) p hR

/-- Every $n$-dimensional Alexandrov space of nonnegative curvature ($k \ge 0$) satisfies global
angular total boundedness `Metric.IsATBWith ε (cbbZeroAtbConst n ε) X` for every `ε > 0`. -/
theorem IsAlexandrovSpaceOfDim.isATBWith_of_nonneg {k : ℝ} (hk : 0 ≤ k) {n : ℕ}
    (h : IsAlexandrovSpaceOfDim k n X) {ε : ℝ} (hε : 0 < ε) :
    IsATBWith ε (cbbZeroAtbConst n ε) X := by
  have h0 : IsAlexandrovSpaceOfDim 0 n X := h.mono hk
  have halex : IsAlexandrovSpace 0 X := (isAlexandrovSpaceOfDim_iff.mp h0).1
  have _ : TauCeti.IsGeodesicSpace X := halex.isGeodesicSpace
  exact isATBWith_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure
    (isAlexandrovSpace_iff.mp halex).2.2.2 h0.hasPosFiniteBallHausdorffMeasure hε

/-- Every $n$-dimensional Alexandrov space of nonnegative curvature ($k \ge 0$) is globally
`ATB(ε)` for every `ε > 0`. -/
theorem IsAlexandrovSpaceOfDim.isATB_of_nonneg {k : ℝ} (hk : 0 ≤ k) {n : ℕ}
    (h : IsAlexandrovSpaceOfDim k n X) {ε : ℝ} (hε : 0 < ε) :
    IsATB ε X :=
  (h.isATBWith_of_nonneg hk hε).isATB

/-- Every point of an $n$-dimensional Alexandrov space of curvature $\ge k$ ($k < 0$) satisfies
`Metric.IsATBAtWith ε (cbbNegAtbConst n ε) (1 / Real.sqrt (-k)) p` for every `ε > 0`. -/
theorem IsAlexandrovSpaceOfDim.isATBAtWith_of_neg {k : ℝ} (hk : k < 0) {n : ℕ}
    (h : IsAlexandrovSpaceOfDim k n X) {ε : ℝ} (hε : 0 < ε) (p : X) :
    IsATBAtWith ε (cbbNegAtbConst n ε) (1 / Real.sqrt (-k)) p := by
  have halex : IsAlexandrovSpace k X := (isAlexandrovSpaceOfDim_iff.mp h).1
  have _ : TauCeti.IsGeodesicSpace X := halex.isGeodesicSpace
  exact isATBAtWith_of_isCBB_of_neg_of_hasPosFiniteBallHausdorffMeasure hk
    (isAlexandrovSpace_iff.mp halex).2.2.2 h.hasPosFiniteBallHausdorffMeasure hε p

/-- Uniform local `ATB(ε)` scale and cardinality constants across all $n$-dimensional Alexandrov
spaces of curvature $\ge k$ for arbitrary $k \in \mathbb{R}$ and $\varepsilon > 0$. -/
theorem IsAlexandrovSpaceOfDim.exists_isATBAtWith.{u} (k : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (r : ℝ), 0 < r ∧
      ∀ {Y : Type u} [MetricSpace Y], IsAlexandrovSpaceOfDim k n Y →
        ∀ p : Y, IsATBAtWith ε L r p := by
  by_cases hk : k < 0
  · refine ⟨cbbNegAtbConst n ε, 1 / Real.sqrt (-k),
      one_div_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hk)), ?_⟩
    intro Y _ hY p
    exact hY.isATBAtWith_of_neg hk hε p
  · refine ⟨cbbZeroAtbConst n ε, 1, zero_lt_one, ?_⟩
    intro Y _ hY p
    exact (hY.isATBWith_of_nonneg (not_lt.mp hk) hε).isATBAtWith 1 p

/-- Every $n$-dimensional Alexandrov space of curvature $\ge k$ ($k \in \mathbb{R}$) is locally
`ATB(ε)` for every `ε > 0`. -/
theorem IsAlexandrovSpaceOfDim.isLocallyATB {k : ℝ} {n : ℕ}
    (h : IsAlexandrovSpaceOfDim k n X) {ε : ℝ} (hε : 0 < ε) :
    IsLocallyATB ε X := by
  have hmin : IsAlexandrovSpaceOfDim (min k 0) n X := h.mono (min_le_left k 0)
  have halex : IsAlexandrovSpace (min k 0) X := (isAlexandrovSpaceOfDim_iff.mp hmin).1
  have _ : TauCeti.IsGeodesicSpace X := halex.isGeodesicSpace
  exact isLocallyATB_of_isCBB_of_hasPosFiniteBallHausdorffMeasure (min_le_right k 0)
    (isAlexandrovSpace_iff.mp halex).2.2.2 hmin.hasPosFiniteBallHausdorffMeasure hε

end DoublingAndATB

/-! ### 3. Pigeonhole Upgrade from Local to Ball SRA-Freeness -/

section LocalToBallSra

/-- **Finite-cover pigeonhole lemma for `SRA`-freeness**: if a pseudometric space $X$ is covered by
a finite family of subsets indexed by `s : Finset ι`, each of which is `(N, α)`-`SRA`-free, then
$X$ is `(s.card * (N - 1) + 1, α)`-`SRA`-free. -/
theorem isSraFree_of_finite_cover {X ι : Type*} [PseudoMetricSpace X] {α : ℝ} {N : ℕ}
    {s : Finset ι} {U : ι → Set X}
    (hcov : ∀ x : X, ∃ i ∈ s, x ∈ U i)
    (hfree : ∀ i ∈ s, IsSraFree N α (U i)) :
    IsSraFree (s.card * (N - 1) + 1) α X := by
  classical
  rw [isSraFree_def]
  intro Y hYcard hYsra
  choose f hf_mem hf_in using fun x : X ↦ hcov x
  by_cases hN : N = 0
  · subst hN
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, -⟩ := hYne
    exact not_isSraFree_zero α (hfree (f x) (hf_mem x))
  · have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN
    have hex : ∃ i ∈ s, N ≤ (Y.filter (fun x ↦ f x = i)).card := by
      by_contra hno
      push Not at hno
      have hle : ∀ i ∈ s, (Y.filter (fun x ↦ f x = i)).card ≤ N - 1 := fun i hi ↦ by
        have := hno i hi; omega
      have hpart : Y.card = ∑ i ∈ s, (Y.filter (fun x ↦ f x = i)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := f)
          (fun x _ ↦ hf_mem x)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      have hsum_le : ∑ i ∈ s, (Y.filter (fun x ↦ f x = i)).card ≤ s.card * (N - 1) := by
        calc ∑ i ∈ s, (Y.filter (fun x ↦ f x = i)).card
            ≤ ∑ _i ∈ s, (N - 1) := Finset.sum_le_sum hle
          _ = s.card * (N - 1) := by simp
      omega
    obtain ⟨i, hi, hcard_ge⟩ := hex
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_ge
    have hTin : ∀ x ∈ T, x ∈ U i := fun x hx ↦ by
      have hx' := Finset.mem_filter.mp (hTsub hx)
      rw [← hx'.2]
      exact hf_in x
    let emb : {x // x ∈ T} ↪ U i :=
      ⟨fun x ↦ ⟨x.1, hTin x.1 x.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : U i ↦ z.1) h)⟩
    let T' : Finset (U i) := T.attach.map emb
    have hT'card : T'.card = N := by simp [T', hTcard]
    have hT'sra : IsSraOn α (T' : Set (U i)) := by
      rw [isSraOn_iff]
      intro a ha b hb c hc
      simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
        T'] at ha hb hc
      obtain ⟨ax, hax, rfl⟩ := ha
      obtain ⟨bx, hbx, rfl⟩ := hb
      obtain ⟨cx, hcx, rfl⟩ := hc
      have haxY : ax ∈ (Y : Set X) := (Finset.mem_filter.mp (hTsub hax)).1
      have hbxY : bx ∈ (Y : Set X) := (Finset.mem_filter.mp (hTsub hbx)).1
      have hcxY : cx ∈ (Y : Set X) := (Finset.mem_filter.mp (hTsub hcx)).1
      exact isSraOn_iff.mp hYsra ax haxY bx hbxY cx hcxY
    exact (isSraFree_def N α (U i) ▸ hfree i hi) T' hT'card hT'sra

/-- Number of dyadic halvings needed so that $R / 2^t < \rho$ for positive $R, \rho$. -/
noncomputable def dyadicCoverSteps (R ρ : ℝ) : ℕ :=
  Nat.clog 2 (⌊2 * R / ρ⌋₊ + 1)

lemma dyadicCoverSteps_def (R ρ : ℝ) :
    dyadicCoverSteps R ρ = Nat.clog 2 (⌊2 * R / ρ⌋₊ + 1) := by
  rfl

@[simp]
lemma dyadicCoverSteps_zero (ρ : ℝ) : dyadicCoverSteps 0 ρ = 0 := by
  rw [dyadicCoverSteps_def]
  simp

/-- Dyadic halving guarantee: $R / 2^{\mathrm{dyadicCoverSteps}(R, \rho)} < \rho / 2$ for
$R \in \mathbb{R}$ and $0 < \rho$. -/
theorem div_two_pow_dyadicCoverSteps_lt (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    R / (2 : ℝ) ^ dyadicCoverSteps R ρ < ρ / 2 := by
  have hle_nat : ⌊2 * R / ρ⌋₊ + 1 ≤ 2 ^ dyadicCoverSteps R ρ :=
    Nat.le_pow_clog (by norm_num) _
  have hlt_real : 2 * R / ρ < (2 : ℝ) ^ dyadicCoverSteps R ρ := by
    have h1 : 2 * R / ρ < ((⌊2 * R / ρ⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : ((⌊2 * R / ρ⌋₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ dyadicCoverSteps R ρ := by
      exact_mod_cast hle_nat
    linarith
  have hpow : (0 : ℝ) < (2 : ℝ) ^ dyadicCoverSteps R ρ := by positivity
  rw [div_lt_div_iff₀ hpow (by norm_num : (0 : ℝ) < 2)]
  have hmul : 2 * R < (2 : ℝ) ^ dyadicCoverSteps R ρ * ρ := (div_lt_iff₀ hρ).mp hlt_real
  linarith

/-- **Doubling-ball local-to-ball `SRA`-free upgrade**: if `ball x R` ($R > 0$) is metric doubling
with constant $L$, and every open ball `ball y ρ` ($y \in B(x, R)$, $\rho > 0$) is
$(N, \alpha)$-`SRA`-free, then `ball x R` is
$(L^{\mathrm{dyadicCoverSteps}(R, \rho)} (N - 1) + 1, \alpha)$-`SRA`-free. -/
theorem isSraFree_ball_of_isDoublingWith_ball {X : Type*} [PseudoMetricSpace X] {L N : ℕ}
    {α R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) {x : X}
    (hD : IsDoublingWith L (ball x R))
    (hloc : ∀ y ∈ ball x R, IsSraFree N α (ball y ρ)) :
    IsSraFree (L ^ dyadicCoverSteps R ρ * (N - 1) + 1) α (ball x R) := by
  classical
  set t := dyadicCoverSteps R ρ
  have hrad : R / (2 : ℝ) ^ t < ρ :=
    (div_two_pow_dyadicCoverSteps_lt R hρ).trans (half_lt_self hρ)
  let x₀ : ball x R := ⟨x, mem_ball_self hR⟩
  obtain ⟨s, hs_card, hs_cov⟩ := hD.exists_finset_cover_pow t x₀ hR
  let U : ball x R → Set (ball x R) := fun c ↦ {z : ball x R | dist z.1 c.1 < ρ}
  have hcov : ∀ z : ball x R, ∃ c ∈ s, z ∈ U c := by
    intro z
    have hz_cb : z ∈ closedBall x₀ R := by
      rw [mem_closedBall, Subtype.dist_eq]
      exact (mem_ball.mp z.2).le
    obtain ⟨c, hc_mem, hzc⟩ := mem_iUnion₂.mp (hs_cov hz_cb)
    exact ⟨c, hc_mem, lt_of_le_of_lt (by simpa [mem_closedBall, Subtype.dist_eq] using hzc) hrad⟩
  have hfree_U : ∀ c ∈ s, IsSraFree N α (U c) := fun c _ ↦ by
    have hfreec := hloc c.1 c.2
    rw [isSraFree_def] at hfreec ⊢
    intro Y hYcard hYsra
    let emb : U c ↪ ball c.1 ρ :=
      ⟨fun u ↦ ⟨u.1.1, mem_ball.mpr u.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ball c.1 ρ ↦ z.1) h))⟩
    refine hfreec (Y.map emb) (by simp [hYcard]) ?_
    rw [isSraOn_iff]
    intro a ha b hb d hd
    simp only [Finset.mem_coe, Finset.mem_map] at ha hb hd
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨d', hd', rfl⟩ := hd
    exact isSraOn_iff.mp hYsra a' ha' b' hb' d' hd'
  have hcover := isSraFree_of_finite_cover hcov hfree_U
  exact hcover.mono_card (by
    have hmul : s.card * (N - 1) ≤ L ^ t * (N - 1) := Nat.mul_le_mul_right (N - 1) hs_card
    omega)

end LocalToBallSra

/-! ### 4. Uniform SRA-Freeness for Alexandrov Spaces and Proper Locally ATB Spaces -/

section AlexandrovSraFree

/-- Explicit uniform `SRA(α)`-freeness cardinality bound for $n$-dimensional Alexandrov spaces of
nonnegative curvature ($k \ge 0$). -/
noncomputable def alexandrovZeroSraConst (n : ℕ) (α : ℝ) : ℕ :=
  Finset.hypergraphRamsey₂ 3 (cbbZeroAtbConst n (Real.arccos α / 2) + 1)
    (cbbZeroAtbConst n (Real.arccos α / 2) + 1)

lemma alexandrovZeroSraConst_def (n : ℕ) (α : ℝ) :
    alexandrovZeroSraConst n α =
      Finset.hypergraphRamsey₂ 3 (cbbZeroAtbConst n (Real.arccos α / 2) + 1)
        (cbbZeroAtbConst n (Real.arccos α / 2) + 1) := by
  rfl

/-- Explicit uniform `SRA(α)`-freeness cardinality bound for open balls $B(x, R)$ in
$n$-dimensional Alexandrov spaces of curvature $\ge k$ ($k < 0$). -/
noncomputable def alexandrovBallSraConst (n : ℕ) (k R α : ℝ) : ℕ :=
  let L := cbbBallDoublingConst n k R
  let r := 1 / Real.sqrt (-k)
  let N := Finset.hypergraphRamsey₂ 3 (cbbNegAtbConst n (Real.arccos α / 2) + 1)
    (cbbNegAtbConst n (Real.arccos α / 2) + 1)
  L ^ dyadicCoverSteps R (r / 2) * (N - 1) + 1

lemma alexandrovBallSraConst_def (n : ℕ) (k R α : ℝ) :
    alexandrovBallSraConst n k R α =
      cbbBallDoublingConst n k R ^ dyadicCoverSteps R ((1 / Real.sqrt (-k)) / 2) *
        (Finset.hypergraphRamsey₂ 3 (cbbNegAtbConst n (Real.arccos α / 2) + 1)
          (cbbNegAtbConst n (Real.arccos α / 2) + 1) - 1) + 1 := by
  rfl

@[simp]
lemma alexandrovBallSraConst_pos (n : ℕ) (k R α : ℝ) :
    0 < alexandrovBallSraConst n k R α := by
  rw [alexandrovBallSraConst_def]
  exact Nat.succ_pos _

@[simp]
lemma one_le_alexandrovBallSraConst (n : ℕ) (k R α : ℝ) :
    1 ≤ alexandrovBallSraConst n k R α :=
  alexandrovBallSraConst_pos n k R α

/-- Every $n$-dimensional Alexandrov space of nonnegative curvature ($k \ge 0$) is globally
`(alexandrovZeroSraConst n α, α)`-`SRA`-free for every $0 \le \alpha < 1$. -/
theorem IsAlexandrovSpaceOfDim.isSraFree_of_nonneg {X : Type*} [MetricSpace X] {k : ℝ}
    (hk : 0 ≤ k) {n : ℕ} (h : IsAlexandrovSpaceOfDim k n X) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) :
    IsSraFree (alexandrovZeroSraConst n α) α X := by
  have hε : 0 < Real.arccos α / 2 := half_pos (Real.arccos_pos.mpr hα₁)
  exact isSraFree_of_isATBWith hα₀ hα₁.le le_rfl (h.isATBWith_of_nonneg hk hε)

/-- Every open ball $B(x, R)$ ($R > 0$) in an $n$-dimensional Alexandrov space of curvature
$\ge k$ ($k < 0$) is `(alexandrovBallSraConst n k R α, α)`-`SRA`-free for every
$0 \le \alpha < 1$. -/
theorem IsAlexandrovSpaceOfDim.isSraFree_ball_of_neg {X : Type*} [MetricSpace X] {k : ℝ}
    (hk : k < 0) {n : ℕ} (h : IsAlexandrovSpaceOfDim k n X) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (x : X) {R : ℝ} (hR : 0 < R) :
    IsSraFree (alexandrovBallSraConst n k R α) α (ball x R) := by
  have hε : 0 < Real.arccos α / 2 := half_pos (Real.arccos_pos.mpr hα₁)
  have hr : 0 < (1 / Real.sqrt (-k)) / 2 :=
    half_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hk)))
  have hD := h.isDoublingWith_ball_of_nonpos hk.le x hR
  have hloc : ∀ y ∈ ball x R,
      IsSraFree (Finset.hypergraphRamsey₂ 3 (cbbNegAtbConst n (Real.arccos α / 2) + 1)
        (cbbNegAtbConst n (Real.arccos α / 2) + 1)) α (ball y ((1 / Real.sqrt (-k)) / 2)) :=
    fun y _ ↦ isSraFree_ball_half_of_forall_isATBAtWith hα₀ hα₁.le le_rfl
      (h.isATBAtWith_of_neg hk hε) y
  exact isSraFree_ball_of_isDoublingWith_ball hR hr hD hloc

/-- Uniform ball `SRA(α)`-freeness across all $n$-dimensional Alexandrov spaces of curvature
$\ge k$ for arbitrary $k \in \mathbb{R}$, $R \in \mathbb{R}$, and $0 \le \alpha < 1$. -/
theorem IsAlexandrovSpaceOfDim.exists_isSraFree_ball.{u} (n : ℕ) (k R : ℝ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃ N : ℕ, ∀ {X : Type u} [MetricSpace X], IsAlexandrovSpaceOfDim k n X →
      ∀ x : X, IsSraFree N α (ball x R) := by
  by_cases hR : 0 < R
  · by_cases hk : k < 0
    · exact ⟨alexandrovBallSraConst n k R α, fun h x ↦ h.isSraFree_ball_of_neg hk hα₀ hα₁ x hR⟩
    · exact ⟨alexandrovZeroSraConst n α, fun h x ↦
        (h.isSraFree_of_nonneg (not_lt.mp hk) hα₀ hα₁).subtype (ball x R)⟩
  · refine ⟨1, fun _ x ↦ ?_⟩
    rw [isSraFree_def]
    intro Y hYcard _
    obtain ⟨y, -⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    have hlt : dist y.1 x < R := mem_ball.mp y.2
    linarith [dist_nonneg (x := y.1) (y := x)]

/-- Every open ball in a proper locally `ATB(ε)` metric space (`0 ≤ α < 1`,
`ε ≤ arccos α / 2`) is `(k, α)`-`SRA`-free for some `k : ℕ`. -/
theorem isSraFree_of_isLocallyATB_proper_ball {X : Type*} [MetricSpace X] [ProperSpace X]
    {α ε : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hε : ε ≤ Real.arccos α / 2)
    (hATB : IsLocallyATB ε X) (x : X) (R : ℝ) :
    ∃ k : ℕ, IsSraFree k α (ball x R) := by
  classical
  have hcomp : IsCompact (closedBall x R) := isCompact_closedBall x R
  choose L r hr hloc using fun p : X ↦ (isLocallyATB_iff.mp hATB) p
  have hopen : ∀ p : X, IsOpen (ball p (r p / 2)) := fun _ ↦ isOpen_ball
  have hcov : closedBall x R ⊆ ⋃ p : X, ball p (r p / 2) := fun z _ ↦
    mem_iUnion.mpr ⟨z, mem_ball_self (half_pos (hr z))⟩
  obtain ⟨s, hs_cov⟩ := hcomp.elim_finite_subcover (fun p ↦ ball p (r p / 2)) hopen hcov
  set N : ℕ :=
    s.sup (fun p ↦ Finset.hypergraphRamsey₂ 3 (L p + 1) (L p + 1)) + 1
  refine ⟨s.card * (N - 1) + 1, ?_⟩
  let U : X → Set (ball x R) := fun p ↦ {z : ball x R | z.1 ∈ ball p (r p / 2)}
  have hcov_ball : ∀ z : ball x R, ∃ p ∈ s, z ∈ U p := fun z ↦ by
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hs_cov (ball_subset_closedBall z.2))
    exact ⟨p, hp, hzp⟩
  refine isSraFree_of_finite_cover hcov_ball fun p hp ↦ ?_
  have hfree_p : IsSraFree (Finset.hypergraphRamsey₂ 3 (L p + 1) (L p + 1)) α
      (ball p (r p / 2)) := by
    refine isSraFree_ball_of_forall_isATBAtWith hα₀ hα₁ hε p fun q hq ↦ ?_
    have hq_r : q ∈ ball p (r p) := ball_subset_ball (by linarith [hr p]) hq
    simpa only [mul_div_cancel₀ (r p) (two_ne_zero : (2 : ℝ) ≠ 0)] using hloc p q hq_r
  have hle_N : Finset.hypergraphRamsey₂ 3 (L p + 1) (L p + 1) ≤ N :=
    le_trans (Finset.le_sup (f := fun q ↦ Finset.hypergraphRamsey₂ 3 (L q + 1) (L q + 1)) hp)
      (Nat.le_succ _)
  have hfree_N : IsSraFree N α (ball p (r p / 2)) := hfree_p.mono_card hle_N
  let emb : U p → ball p (r p / 2) := fun z ↦ ⟨z.1.1, z.2⟩
  have hiso : Isometry emb := fun _ _ ↦ rfl
  exact hfree_N.of_isometry hiso

end AlexandrovSraFree

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `EuclideanSpace ℝ (Fin n)` is globally `(alexandrovZeroSraConst n α, α)`-
`SRA`-free for every `n : ℕ` and `0 ≤ α < 1`. -/
theorem isSraFree_euclideanSpace_of_alexandrov (n : ℕ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    IsSraFree (alexandrovZeroSraConst n α) α (EuclideanSpace ℝ (Fin n)) :=
  (isAlexandrovSpaceOfDim_euclideanSpace_of_nonpos le_rfl n).isSraFree_of_nonneg le_rfl hα₀ hα₁

/-- Positive witness: `EuclideanSpace ℝ (Fin n)` is globally metric doubling with constant `12 ^ n`
via the Alexandrov space theorem. -/
theorem isDoublingWith_euclideanSpace_of_alexandrov (n : ℕ) :
    IsDoublingWith (12 ^ n) (EuclideanSpace ℝ (Fin n)) :=
  (isAlexandrovSpaceOfDim_euclideanSpace_of_nonpos le_rfl n).isDoublingWith_of_nonneg le_rfl

/-- Negative witness: `BoundedContinuousFunction ℕ ℝ` is not an $n$-dimensional Alexandrov space
of curvature $\ge k$ for any `k : ℝ` and `n : ℕ`. -/
theorem not_isAlexandrovSpaceOfDim_boundedContinuousFunction (k : ℝ) (n : ℕ) :
    ¬ IsAlexandrovSpaceOfDim k n (BoundedContinuousFunction ℕ ℝ) := fun h ↦
  not_isLocallyATB_boundedContinuousFunction_nat_real (ε := Real.pi / 3) le_rfl
    (h.isLocallyATB (by positivity))

end Witnesses

end Metric

end
