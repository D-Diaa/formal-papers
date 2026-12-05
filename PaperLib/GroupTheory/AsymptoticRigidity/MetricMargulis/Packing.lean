module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import Mathlib.Combinatorics.Additive.ApproximateSubgroup

import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup

/-!
# Metric Packing, Metrically Proper Actions, Almost Stabilizers, and Orbit Tripling

Metric-packing properties (`Metric.HasBoundedFourOnePacking` and
`Metric.HasUniformSmallScalePacking`), maximal $r$-separated net coverings, metrically proper
isometric actions (`MulAction.IsMetricallyProperAction`), almost stabilizers
(`MulAction.almostStabilizer`), orbit-return approximate subgroups, and shifted ternary
small-tripling scale extraction in arbitrary pseudometric and metric spaces.

## Main declarations

* `Metric.HasBoundedFourOnePacking`, `Metric.HasUniformSmallScalePacking`,
  `Metric.HasUniformSmallScalePacking.exists_closedBall_cover`,
  `Metric.HasUniformSmallScalePacking.hasBoundedFourOnePacking`,
  `Metric.hasBoundedFourOnePacking_real`, `Metric.hasUniformSmallScalePacking_real`,
  `Metric.exists_not_hasBoundedFourOnePacking`, `Metric.exists_not_hasUniformSmallScalePacking`.
* `MulAction.orbitReturnSet`, `MulAction.IsMetricallyProperAction`,
  `MulAction.almostStabilizerGenSet`, `MulAction.almostStabilizer`,
  `MulAction.almostStabilizer_smul`, `MulAction.dist_smul_le_of_mem_pow_almostStabilizerGenSet`,
  `MulAction.exists_isMetricallyProperAction`, `MulAction.exists_not_isMetricallyProperAction`.
* `Metric.isApproximateSubgroup_orbitReturnSet_two`,
  `Metric.ncard_pow_orbitReturnSet_le_of_hasUniformSmallScalePacking`,
  `Group.exists_tripling_scale_of_bounded_ncard_pow_le`.
-/

@[expose] public section

open Set
open scoped Pointwise

/-! ### Metric Packing Definitions, Maximal Nets, and Separation Witnesses -/
namespace Metric
section MetricPackingDefs
/-- A pseudometric space `X` has **bounded $(4, 1)$-packing** with constant $K \in \mathbb{R}$ if
every closed ball $\overline{B}(x, 4)$ can be covered by at most $K$ closed unit balls
$\overline{B}(y, 1)$. -/
def HasBoundedFourOnePacking (X : Type*) [PseudoMetricSpace X] (K : ℝ) : Prop :=
  ∀ x : X, ∃ F : Set X, F.Finite ∧ (F.ncard : ℝ) ≤ K ∧ closedBall x 4 ⊆ ⋃ y ∈ F, closedBall y 1

/-- Definitional unfolding of `Metric.HasBoundedFourOnePacking`. -/
theorem hasBoundedFourOnePacking_def (X : Type*) [PseudoMetricSpace X] (K : ℝ) :
    HasBoundedFourOnePacking X K = (∀ x : X, ∃ F : Set X,
      F.Finite ∧ (F.ncard : ℝ) ≤ K ∧ closedBall x 4 ⊆ ⋃ y ∈ F, closedBall y 1) := rfl

/-- A pseudometric space `X` has **uniform small-scale packing** $(K, r_0, D)$ if $K > 0$,
$r_0 > 0$, $D \ge 0$, and for every $x \in X$, all radii $0 < r \le R \le r_0$, and every
$r$-separated subset $Y \subseteq \overline{B}(x, R)$ ($\forall y_1 \ne y_2 \in Y,\
d(y_1, y_2) > r$), $Y$ is finite with $|Y| \le K (R / r)^D$. -/
def HasUniformSmallScalePacking (X : Type*) [PseudoMetricSpace X] (K r₀ D : ℝ) : Prop :=
  0 < K ∧ 0 < r₀ ∧ 0 ≤ D ∧ ∀ (x : X) {r R : ℝ}, 0 < r → r ≤ R → R ≤ r₀ → ∀ Y : Set X,
    Y ⊆ closedBall x R → Y.Pairwise (r < dist · ·) → Y.Finite ∧ (Y.ncard : ℝ) ≤ K * (R / r) ^ D

/-- Definitional unfolding of `Metric.HasUniformSmallScalePacking`. -/
theorem hasUniformSmallScalePacking_def (X : Type*) [PseudoMetricSpace X] (K r₀ D : ℝ) :
    HasUniformSmallScalePacking X K r₀ D = (0 < K ∧ 0 < r₀ ∧ 0 ≤ D ∧
      ∀ (x : X) {r R : ℝ}, 0 < r → r ≤ R → R ≤ r₀ → ∀ Y : Set X,
        Y ⊆ closedBall x R → Y.Pairwise (r < dist · ·) →
          Y.Finite ∧ (Y.ncard : ℝ) ≤ K * (R / r) ^ D) := rfl
section ImplicitX
variable {X : Type*} [PseudoMetricSpace X]
/-- Unfolding characterization of `Metric.HasBoundedFourOnePacking`. -/
@[simp, grind =] theorem hasBoundedFourOnePacking_iff {K : ℝ} :
    HasBoundedFourOnePacking X K ↔ ∀ x : X, ∃ F : Set X,
      F.Finite ∧ (F.ncard : ℝ) ≤ K ∧ closedBall x 4 ⊆ ⋃ y ∈ F, closedBall y 1 := Iff.rfl

/-- Monotonicity of `Metric.HasBoundedFourOnePacking` in $K_1 \le K_2$. -/
theorem HasBoundedFourOnePacking.mono {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂)
    (h : HasBoundedFourOnePacking X K₁) : HasBoundedFourOnePacking X K₂ := fun x ↦
  let ⟨F, hFfin, hFcard, hFcov⟩ := h x; ⟨F, hFfin, hFcard.trans hK, hFcov⟩

/-- On any nonempty pseudometric space `X`, `Metric.HasBoundedFourOnePacking X K` forces
$1 \le K$. -/
theorem HasBoundedFourOnePacking.one_le [Nonempty X] {K : ℝ} (h : HasBoundedFourOnePacking X K) :
    1 ≤ K := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨F, hFfin, hFcard, hFcov⟩ := h x₀
  obtain ⟨y, hyF, -⟩ := Set.mem_iUnion₂.mp (hFcov (mem_closedBall_self (by norm_num)))
  exact (Nat.one_le_cast.mpr ((Set.ncard_pos hFfin).mpr ⟨y, hyF⟩)).trans hFcard

/-- Unfolding characterization of `Metric.HasUniformSmallScalePacking`. -/
@[simp, grind =] theorem hasUniformSmallScalePacking_iff {K r₀ D : ℝ} :
    HasUniformSmallScalePacking X K r₀ D ↔ 0 < K ∧ 0 < r₀ ∧ 0 ≤ D ∧
      ∀ (x : X) {r R : ℝ}, 0 < r → r ≤ R → R ≤ r₀ → ∀ Y : Set X,
        Y ⊆ closedBall x R → Y.Pairwise (r < dist · ·) →
          Y.Finite ∧ (Y.ncard : ℝ) ≤ K * (R / r) ^ D := Iff.rfl

/-- Maximal $r$-separated net covering: under `Metric.HasUniformSmallScalePacking X K r₀ D`, every
closed ball $\overline{B}(x, R)$ ($0 < r \le R \le r_0$) is covered by at most $K (R / r)^D$ closed
balls $\overline{B}(y, r)$ centered at a finite subset $F \subseteq \overline{B}(x, R)$. -/
theorem HasUniformSmallScalePacking.exists_closedBall_cover {K r₀ D : ℝ}
    (h : HasUniformSmallScalePacking X K r₀ D) (x : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hRr₀ : R ≤ r₀) :
    ∃ F : Set X, F.Finite ∧ F ⊆ closedBall x R ∧
      (F.ncard : ℝ) ≤ K * (R / r) ^ D ∧ closedBall x R ⊆ ⋃ y ∈ F, closedBall y r := by
  let 𝒮 : Set (Set X) := {Y : Set X | Y ⊆ closedBall x R ∧ Y.Pairwise (r < dist · ·)}
  obtain ⟨F, hF⟩ := zorn_subset 𝒮 fun c hc hchain ↦
    ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hc hs).1,
      fun y₁ ⟨s₁, hs₁, hy₁⟩ y₂ ⟨s₂, hs₂, hy₂⟩ hne ↦
        (hchain.total hs₁ hs₂).elim (fun h₁₂ ↦ (hc hs₂).2 (h₁₂ hy₁) hy₂ hne)
          (fun h₂₁ ↦ (hc hs₁).2 hy₁ (h₂₁ hy₂) hne)⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  obtain ⟨hFfin, hFcard⟩ := h.2.2.2 x hr hrR hRr₀ F hF.prop.1 hF.prop.2
  refine ⟨F, hFfin, hF.prop.1, hFcard, fun z hz ↦ ?_⟩
  by_contra hz_not; simp only [Set.mem_iUnion, mem_closedBall, not_exists, not_le] at hz_not
  have hzF : z ∉ F := fun hm ↦ by have h0 := hz_not z hm; rw [dist_self] at h0; linarith
  have hins : insert z F ∈ 𝒮 := ⟨Set.insert_subset hz hF.prop.1, by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact (hab rfl).elim
    · exact hz_not b hb
    · rw [dist_comm]; exact hz_not a ha
    · exact hF.prop.2 ha hb hab⟩
  exact hzF (hF.2 hins (Set.subset_insert z F) (Set.mem_insert z F))

/-- Specializing `Metric.HasUniformSmallScalePacking` at $R = 4$ and $r = 1$ (when $r_0 \ge 4$)
yields `Metric.HasBoundedFourOnePacking` with constant $K \cdot 4^D$. -/
theorem HasUniformSmallScalePacking.hasBoundedFourOnePacking {K r₀ D : ℝ}
    (h : HasUniformSmallScalePacking X K r₀ D) (hr₀ : 4 ≤ r₀) :
    HasBoundedFourOnePacking X (K * (4 : ℝ) ^ D) := fun x ↦ by
  obtain ⟨F, hFfin, -, hFcard, hFcov⟩ :=
    h.exists_closedBall_cover x zero_lt_one (by norm_num) hr₀
  exact ⟨F, hFfin, by simpa only [div_one] using hFcard, hFcov⟩
end ImplicitX
end MetricPackingDefs
section MetricPackingWitnesses
/-- Positive `[Nontrivial]` witness on $\mathbb{R}$: `Metric.HasBoundedFourOnePacking ℝ 4`. -/
theorem hasBoundedFourOnePacking_real : HasBoundedFourOnePacking ℝ 4 := fun x ↦ by
  let F : Finset ℝ := {x - 3, x - 1, x + 1, x + 3}
  refine ⟨(F : Set ℝ), F.finite_toSet, ?_, fun t ht ↦ ?_⟩
  · rw [Set.ncard_coe_finset]
    exact_mod_cast (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ (by simp)
  · rcases Set.mem_Icc.mp (Real.closedBall_eq_Icc ▸ ht) with ⟨ht_lo, ht_hi⟩
    rw [Set.mem_iUnion₂]
    by_cases h1 : t ≤ x - 2
    · exact ⟨x - 3, by simp [F], Real.closedBall_eq_Icc.symm ▸ ⟨by linarith, by linarith⟩⟩
    · by_cases h2 : t ≤ x
      · exact ⟨x - 1, by simp [F], Real.closedBall_eq_Icc.symm ▸ ⟨by linarith, by linarith⟩⟩
      · by_cases h3 : t ≤ x + 2
        · exact ⟨x + 1, by simp [F], Real.closedBall_eq_Icc.symm ▸ ⟨by linarith, by linarith⟩⟩
        · exact ⟨x + 3, by simp [F], Real.closedBall_eq_Icc.symm ▸ ⟨by linarith, by linarith⟩⟩

/-- Positive `[Nontrivial]` witness on $\mathbb{R}$: for $r_0 > 0$,
`Metric.HasUniformSmallScalePacking ℝ 3 r₀ 1`. -/
theorem hasUniformSmallScalePacking_real {r₀ : ℝ} (hr₀ : 0 < r₀) :
    HasUniformSmallScalePacking ℝ 3 r₀ 1 := by
  classical
  refine ⟨by norm_num, hr₀, zero_le_one, fun x {r R} hr hrR _ Y hYsub hYsep ↦ ?_⟩
  let idx : ℝ → ℕ := fun y ↦ ⌊(y - (x - R)) / r⌋₊
  have hinj : Set.InjOn idx Y := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    by_contra hne
    have hsep : r < |y₁ - y₂| := by simpa only [Real.dist_eq] using hYsep hy₁ hy₂ hne
    rcases Set.mem_Icc.mp (Real.closedBall_eq_Icc ▸ hYsub hy₁) with ⟨h₁_lo, -⟩
    rcases Set.mem_Icc.mp (Real.closedBall_eq_Icc ▸ hYsub hy₂) with ⟨h₂_lo, -⟩
    have h1_lo : (idx y₁ : ℝ) ≤ (y₁ - (x - R)) / r := Nat.floor_le (div_nonneg (by linarith) hr.le)
    have h1_hi : (y₁ - (x - R)) / r < (idx y₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2_lo : (idx y₁ : ℝ) ≤ (y₂ - (x - R)) / r :=
      heq ▸ Nat.floor_le (div_nonneg (by linarith) hr.le)
    have h2_hi : (y₂ - (x - R)) / r < (idx y₁ : ℝ) + 1 := heq ▸ Nat.lt_floor_add_one _
    have hdiff : (y₁ - y₂) / r = (y₁ - (x - R)) / r - (y₂ - (x - R)) / r := by ring
    have habs : |y₁ - y₂| < r := abs_lt.mpr
      ⟨by linarith [(lt_div_iff₀ hr).mp (by linarith : -1 < (y₁ - y₂) / r)],
       by linarith [(div_lt_iff₀ hr).mp (by linarith : (y₁ - y₂) / r < 1)]⟩
    linarith
  let B : Finset ℕ := Finset.range (⌊2 * R / r⌋₊ + 1)
  have hsub : idx '' Y ⊆ (B : Set ℕ) := by
    rintro _ ⟨y, hy, rfl⟩
    rcases Set.mem_Icc.mp (Real.closedBall_eq_Icc ▸ hYsub hy) with ⟨-, hy_hi⟩
    have hle : (y - (x - R)) / r ≤ 2 * R / r := div_le_div_of_nonneg_right (by linarith) hr.le
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hle)))
  have hYfin : Y.Finite := (B.finite_toSet.subset hsub).of_finite_image hinj
  refine ⟨hYfin, ?_⟩
  let FY : Finset ℝ := hYfin.toFinset
  have hsubF : FY.image idx ⊆ B := fun k hk ↦
    Finset.mem_coe.mp (hsub (by simpa [FY, hYfin.coe_toFinset] using Finset.mem_coe.mpr hk))
  have hcard_nat : Y.ncard ≤ ⌊2 * R / r⌋₊ + 1 := by
    have hFY : Y.ncard = FY.card := by rw [← Set.ncard_coe_finset FY, hYfin.coe_toFinset]
    have himg : (FY.image idx).card = FY.card :=
      Finset.card_image_of_injOn (by simpa [FY, hYfin.coe_toFinset] using hinj)
    rw [hFY, ← himg]; exact (Finset.card_le_card hsubF).trans (by simp [B])
  have hfl : (⌊2 * R / r⌋₊ : ℝ) ≤ 2 * (R / r) := by
    have := hr.trans_le hrR
    simpa only [mul_div_assoc] using Nat.floor_le (by positivity : 0 ≤ 2 * R / r)
  have h1 : (1 : ℝ) ≤ R / r := (one_le_div hr).mpr hrR
  have hcast : (Y.ncard : ℝ) ≤ (⌊2 * R / r⌋₊ : ℝ) + 1 := by exact_mod_cast hcard_nat
  rw [Real.rpow_one]; linarith

private structure DyadicStar where
  scale : ℕ
  idx : ℕ
  deriving DecidableEq

private noncomputable def dyadicStarWeight (p : DyadicStar) : ℝ := 4 * (2 : ℝ)⁻¹ ^ p.scale

private lemma dyadicStarWeight_pos (p : DyadicStar) : 0 < dyadicStarWeight p :=
  mul_pos (by norm_num) (pow_pos (by norm_num) p.scale)

private lemma dyadicStarMax_pos (p q : DyadicStar) :
    0 < max (dyadicStarWeight p) (dyadicStarWeight q) :=
  (dyadicStarWeight_pos p).trans_le (le_max_left _ _)

private noncomputable instance instMetricSpaceDyadicStar : MetricSpace DyadicStar where
  dist p q := if p = q then 0 else max (dyadicStarWeight p) (dyadicStarWeight q)
  dist_self p := by simp
  dist_comm p q := by by_cases h : p = q <;> simp [h, eq_comm, max_comm]
  dist_triangle p q r := by
    by_cases hpq : p = q
    · subst hpq; simp
    · by_cases hqr : q = r
      · subst hqr; simp [hpq]
      · by_cases hpr : p = r
        · subst hpr; simp only [↓reduceIte, hpq, hqr]
          linarith [dyadicStarMax_pos p q, dyadicStarMax_pos q p]
        · simp only [hpq, hqr, hpr, ↓reduceIte]
          exact max_le
            (by linarith [le_max_left (dyadicStarWeight p) (dyadicStarWeight q),
              dyadicStarMax_pos q r])
            (by linarith [le_max_right (dyadicStarWeight q) (dyadicStarWeight r),
              dyadicStarMax_pos p q])
  eq_of_dist_eq_zero {p q} h := by
    by_contra hpq; simp only [hpq, ↓reduceIte] at h; linarith [dyadicStarMax_pos p q]

@[simp] private lemma dist_dyadicStar (p q : DyadicStar) :
    dist p q = if p = q then 0 else max (dyadicStarWeight p) (dyadicStarWeight q) := rfl

private instance instNontrivialDyadicStar : Nontrivial DyadicStar := ⟨⟨0, 0⟩, ⟨0, 1⟩, by decide⟩

private def dyadicStarFiber (k : ℕ) : Set DyadicStar := Set.range (DyadicStar.mk k)

private lemma infinite_dyadicStarFiber (k : ℕ) : (dyadicStarFiber k).Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦ by injection h

private lemma dyadicStarFiber_subset_closedBall (k : ℕ) :
    dyadicStarFiber k ⊆ closedBall ⟨k, 0⟩ (4 * (2 : ℝ)⁻¹ ^ k) := by
  rintro _ ⟨n, rfl⟩; rw [mem_closedBall, dist_dyadicStar]
  by_cases hn : (⟨k, n⟩ : DyadicStar) = ⟨k, 0⟩
  · simp only [hn, ↓reduceIte]; positivity
  · simp [hn, dyadicStarWeight]

private lemma pairwise_dyadicStarFiber (k : ℕ) :
    (dyadicStarFiber k).Pairwise (2 * (2 : ℝ)⁻¹ ^ k < dist · ·) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  simp only [dist_dyadicStar, hne, ↓reduceIte, dyadicStarWeight, max_self]; linarith

/-- Negative `[Nontrivial]` witness: there exists a nontrivial metric space failing
`Metric.HasBoundedFourOnePacking X K` for every real constant $K$. -/
theorem exists_not_hasBoundedFourOnePacking :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X),
      ∀ K : ℝ, ¬ HasBoundedFourOnePacking X K := by
  refine ⟨DyadicStar, inferInstance, inferInstance, fun K h ↦ ?_⟩
  obtain ⟨F, hFfin, -, hFcov⟩ := h ⟨0, 0⟩
  have hcov0 : dyadicStarFiber 0 ⊆ ⋃ y ∈ F, (closedBall y 1 ∩ dyadicStarFiber 0) := fun p hp ↦ by
    obtain ⟨y, hyF, hpy⟩ :=
      Set.mem_iUnion₂.mp (hFcov (by simpa using dyadicStarFiber_subset_closedBall 0 hp))
    exact Set.mem_iUnion₂.mpr ⟨y, hyF, hpy, hp⟩
  have hsub : ∀ y : DyadicStar, (closedBall y 1 ∩ dyadicStarFiber 0).Subsingleton := by
    intro y u hu v hv; by_contra huv
    have hgt : 2 < dist u v := by simpa using pairwise_dyadicStarFiber 0 hu.2 hv.2 huv
    have hd1 : dist u y ≤ 1 := mem_closedBall.mp hu.1
    have hd2 : dist y v ≤ 1 := dist_comm v y ▸ mem_closedBall.mp hv.1
    linarith [dist_triangle u y v]
  exact infinite_dyadicStarFiber 0 ((hFfin.biUnion fun y _ ↦ (hsub y).finite).subset hcov0)

/-- Negative `[Nontrivial]` witness: there exists a single nontrivial metric space failing
`Metric.HasUniformSmallScalePacking X K r₀ D` for all $K, r_0, D \in \mathbb{R}$. -/
theorem exists_not_hasUniformSmallScalePacking :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X),
      ∀ K r₀ D : ℝ, ¬ HasUniformSmallScalePacking X K r₀ D := by
  refine ⟨DyadicStar, inferInstance, inferInstance, fun K r₀ D h ↦ ?_⟩
  have hr₀ : 0 < r₀ := h.2.1
  obtain ⟨k, hk_nat⟩ := exists_nat_gt (4 / r₀)
  have hk : 4 / r₀ < (2 : ℝ) ^ k :=
    hk_nat.trans (by exact_mod_cast Nat.lt_pow_self (n := k) (by decide : 1 < 2))
  let R : ℝ := 4 * (2 : ℝ)⁻¹ ^ k
  let r : ℝ := 2 * (2 : ℝ)⁻¹ ^ k
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hRr₀ : R ≤ r₀ := by
    have hmul : 4 < (2 : ℝ) ^ k * r₀ := (div_lt_iff₀ hr₀).mp hk
    have hdiv : 4 / (2 : ℝ) ^ k < r₀ := (div_lt_iff₀ hpow).mpr (by linarith)
    simpa only [R, inv_pow, div_eq_mul_inv] using hdiv.le
  have hpos_inv : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  exact infinite_dyadicStarFiber k
    (h.2.2.2 ⟨k, 0⟩ (by positivity : 0 < r) (by dsimp [r, R]; linarith) hRr₀
      (dyadicStarFiber k) (dyadicStarFiber_subset_closedBall k) (pairwise_dyadicStarFiber k)).1
end MetricPackingWitnesses
end Metric

/-! ### Metrically Proper Actions and Almost Stabilizers -/
section ProperActionsAndAlmostStabilizers
private lemma image_coe_preimage_closure {G : Type*} [Group G] (S : Set G) :
    (Subtype.val : Subgroup.closure S → G) '' ((Subtype.val : Subgroup.closure S → G) ⁻¹' S) = S :=
  Set.ext fun g ↦ ⟨fun ⟨_, hu, hgu⟩ ↦ hgu ▸ hu, fun hg ↦ ⟨⟨g, Subgroup.subset_closure hg⟩, hg, rfl⟩⟩

private lemma isFiniteSymmGenSet_preimage_closure {G : Type*} [Group G] {S : Set G}
    (hfin : S.Finite) (h1 : (1 : G) ∈ S) (hinv : S⁻¹ = S) :
    Group.IsFiniteSymmGenSet ((Subtype.val : Subgroup.closure S → G) ⁻¹' S) := by
  set H := Subgroup.closure S; set S₀ : Set H := (Subtype.val : H → G) ⁻¹' S
  refine Group.isFiniteSymmGenSet_iff.mpr
    ⟨hfin.preimage Subtype.val_injective.injOn, h1, ?_, top_unique fun ⟨g, hg⟩ _ ↦ ?_⟩
  · ext u; simp only [Set.mem_inv, S₀]; have hu := Set.ext_iff.mp hinv (u : G)
    exact ⟨fun hu' ↦ by simpa using hu.mp (by simpa using hu'),
      fun hu' ↦ by simpa using hu.mpr hu'⟩
  · have hmap : (Subgroup.closure S₀).map H.subtype = H :=
      (MonoidHom.map_closure H.subtype S₀).trans
        (congrArg Subgroup.closure (image_coe_preimage_closure S))
    obtain ⟨u, hu, hgu⟩ := hmap ▸ hg
    have hueq : u = ⟨g, hg⟩ := Subtype.ext hgu; exact hueq ▸ hu
namespace MulAction
section SMulDefs
/-- Closed orbit return set $B_{\mathrm{orb}}(\Gamma, x, R) = \{\gamma \in \Gamma :
d(\gamma \cdot x, x) \le R\}$. -/
def orbitReturnSet (Γ : Type*) {X : Type*} [PseudoMetricSpace X] [SMul Γ X] (x : X) (R : ℝ) :
    Set Γ := {γ : Γ | dist (γ • x) x ≤ R}

/-- Definitional unfolding of `MulAction.orbitReturnSet`. -/
theorem orbitReturnSet_def (Γ : Type*) {X : Type*} [PseudoMetricSpace X] [SMul Γ X] (x : X)
    (R : ℝ) : orbitReturnSet Γ x R = {γ : Γ | dist (γ • x) x ≤ R} := rfl

/-- An action of $\Gamma$ on a pseudometric space $X$ is **metrically proper** if
`MulAction.orbitReturnSet Γ x R` is finite for every $x \in X$ and $R \in \mathbb{R}$. -/
def IsMetricallyProperAction (Γ X : Type*) [PseudoMetricSpace X] [SMul Γ X] : Prop :=
  ∀ (x : X) (R : ℝ), (orbitReturnSet Γ x R).Finite

/-- Definitional unfolding of `MulAction.IsMetricallyProperAction`. -/
theorem isMetricallyProperAction_def (Γ X : Type*) [PseudoMetricSpace X] [SMul Γ X] :
    IsMetricallyProperAction Γ X = ∀ (x : X) (R : ℝ), (orbitReturnSet Γ x R).Finite := rfl

/-- Open displacement generating set $S_\varepsilon(\Gamma, x) = \{\gamma \in \Gamma :
d(\gamma \cdot x, x) < \varepsilon\}$. -/
def almostStabilizerGenSet (Γ : Type*) {X : Type*} [PseudoMetricSpace X] [SMul Γ X] (ε : ℝ)
    (x : X) : Set Γ := {γ : Γ | dist (γ • x) x < ε}

/-- Definitional unfolding of `MulAction.almostStabilizerGenSet`. -/
theorem almostStabilizerGenSet_def (Γ : Type*) {X : Type*} [PseudoMetricSpace X] [SMul Γ X] (ε : ℝ)
    (x : X) : almostStabilizerGenSet Γ ε x = {γ : Γ | dist (γ • x) x < ε} := rfl
section ImplicitSMul
variable {Γ X : Type*} [PseudoMetricSpace X] [SMul Γ X]
/-- Membership characterization for `MulAction.orbitReturnSet`. -/
@[simp, grind =] theorem mem_orbitReturnSet_iff {x : X} {R : ℝ} {γ : Γ} :
    γ ∈ orbitReturnSet Γ x R ↔ dist (γ • x) x ≤ R := Iff.rfl

/-- Monotonicity of `MulAction.orbitReturnSet` in $R_1 \le R_2$. -/
theorem orbitReturnSet_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (x : X) :
    orbitReturnSet Γ x R₁ ⊆ orbitReturnSet Γ x R₂ := fun _ hγ ↦ hγ.trans hR

/-- Unfolding characterization of `MulAction.IsMetricallyProperAction`. -/
@[simp, grind =] theorem isMetricallyProperAction_iff :
    IsMetricallyProperAction Γ X ↔ ∀ (x : X) (R : ℝ), (orbitReturnSet Γ x R).Finite := Iff.rfl

/-- Characterization of `MulAction.IsMetricallyProperAction` on nonnegative radii $R \ge 0$. -/
theorem isMetricallyProperAction_iff_of_nonneg :
    IsMetricallyProperAction Γ X ↔ ∀ (x : X) {R : ℝ}, 0 ≤ R → (orbitReturnSet Γ x R).Finite := by
  refine ⟨fun h x _ _ ↦ h x _, fun h x R ↦ ?_⟩
  rcases le_or_gt 0 R with hR | hR
  · exact h x hR
  · exact Set.finite_empty.subset fun γ hγ ↦ False.elim ((not_lt_of_ge (dist_nonneg.trans hγ)) hR)

/-- Under `MulAction.IsMetricallyProperAction`, `MulAction.orbitReturnSet Γ x R` is finite. -/
theorem IsMetricallyProperAction.finite_orbitReturnSet (h : IsMetricallyProperAction Γ X) (x : X)
    (R : ℝ) : (orbitReturnSet Γ x R).Finite := h x R

/-- Membership characterization for `MulAction.almostStabilizerGenSet`. -/
@[simp, grind =] theorem mem_almostStabilizerGenSet_iff {ε : ℝ} {x : X} {γ : Γ} :
    γ ∈ almostStabilizerGenSet Γ ε x ↔ dist (γ • x) x < ε := Iff.rfl

/-- When $\varepsilon \le 0$, `MulAction.almostStabilizerGenSet Γ ε x` is empty. -/
theorem almostStabilizerGenSet_eq_empty_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (x : X) :
    almostStabilizerGenSet Γ ε x = ∅ := by
  ext γ; simp only [mem_almostStabilizerGenSet_iff, mem_empty_iff_false, iff_false, not_lt]
  exact hε.trans dist_nonneg

/-- At threshold $0$, `MulAction.almostStabilizerGenSet Γ 0 x` is empty. -/
@[simp, grind =] theorem almostStabilizerGenSet_zero (x : X) :
    almostStabilizerGenSet Γ 0 x = ∅ := almostStabilizerGenSet_eq_empty_of_nonpos le_rfl x

/-- Monotonicity of `MulAction.almostStabilizerGenSet` in $\varepsilon_1 \le \varepsilon_2$. -/
theorem almostStabilizerGenSet_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X) :
    almostStabilizerGenSet Γ ε₁ x ⊆ almostStabilizerGenSet Γ ε₂ x := fun _ hγ ↦ lt_of_lt_of_le hγ hε

/-- Under `MulAction.IsMetricallyProperAction`, $S_\varepsilon(\Gamma, x)$ is finite. -/
theorem IsMetricallyProperAction.finite_almostStabilizerGenSet (h : IsMetricallyProperAction Γ X)
    (ε : ℝ) (x : X) : (almostStabilizerGenSet Γ ε x).Finite :=
  (h x ε).subset fun _ hγ ↦ mem_orbitReturnSet_iff.mpr (le_of_lt hγ)
end ImplicitSMul
end SMulDefs
section MonoidAction
variable {Γ X : Type*} [Monoid Γ] [PseudoMetricSpace X] [MulAction Γ X]
/-- For $R \ge 0$, $1 \in \Gamma$ belongs to `MulAction.orbitReturnSet Γ x R`. -/
theorem one_mem_orbitReturnSet {R : ℝ} (hR : 0 ≤ R) (x : X) : (1 : Γ) ∈ orbitReturnSet Γ x R := by
  simpa only [mem_orbitReturnSet_iff, one_smul, dist_self] using hR

/-- For $\varepsilon > 0$, $1 \in S_\varepsilon(\Gamma, x)$. -/
theorem one_mem_almostStabilizerGenSet {ε : ℝ} (hε : 0 < ε) (x : X) :
    (1 : Γ) ∈ almostStabilizerGenSet Γ ε x := by
  simpa only [mem_almostStabilizerGenSet_iff, one_smul, dist_self] using hε

/-- Iterated triangle-inequality displacement bound: if every $s \in S \subseteq \Gamma$ satisfies
$d(s \cdot x, x) \le \delta$ under an isometric action, then every $w \in S^m$ satisfies
$d(w \cdot x, x) \le m \delta$. -/
theorem dist_smul_le_of_mem_pow [IsIsometricSMul Γ X] {S : Set Γ} {x : X} {δ : ℝ}
    (hS : ∀ s ∈ S, dist (s • x) x ≤ δ) :
    ∀ {m : ℕ} {w : Γ}, w ∈ S ^ m → dist (w • x) x ≤ (m : ℝ) * δ := by
  intro m; induction m with
  | zero => intro w hw; rcases Set.mem_singleton_iff.mp (pow_zero S ▸ hw) with rfl; simp
  | succ m ih =>
    rintro _ ⟨u, hu, s, hs, rfl⟩
    calc dist ((u * s) • x) x = dist (u • (s • x)) x := by rw [mul_smul]
      _ ≤ dist (u • (s • x)) (u • x) + dist (u • x) x := dist_triangle _ _ _
      _ = dist (s • x) x + dist (u • x) x := by rw [dist_smul]
      _ ≤ δ + (m : ℝ) * δ := add_le_add (hS s hs) (ih hu)
      _ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- Every word $w \in S_\varepsilon(\Gamma, x)^m$ under an isometric action satisfies
$d(w \cdot x, x) \le m \varepsilon$. -/
theorem dist_smul_le_of_mem_pow_almostStabilizerGenSet [IsIsometricSMul Γ X] {ε : ℝ} {x : X}
    {m : ℕ} {w : Γ} (hw : w ∈ almostStabilizerGenSet Γ ε x ^ m) : dist (w • x) x ≤ (m : ℝ) * ε :=
  dist_smul_le_of_mem_pow (fun _ hs ↦ le_of_lt hs) hw
end MonoidAction
section GroupSMulDefs
/-- The **almost stabilizer** subgroup $\Gamma_\varepsilon(x) =
\langle S_\varepsilon(\Gamma, x) \rangle \le \Gamma$ at threshold $\varepsilon$ and $x \in X$. -/
def almostStabilizer (Γ : Type*) [Group Γ] {X : Type*} [PseudoMetricSpace X] [SMul Γ X] (ε : ℝ)
    (x : X) : Subgroup Γ := Subgroup.closure (almostStabilizerGenSet Γ ε x)

/-- Definitional unfolding of `MulAction.almostStabilizer`. -/
theorem almostStabilizer_def (Γ : Type*) [Group Γ] {X : Type*} [PseudoMetricSpace X] [SMul Γ X]
    (ε : ℝ) (x : X) :
    almostStabilizer Γ ε x = Subgroup.closure (almostStabilizerGenSet Γ ε x) := rfl

/-- `MulAction.almostStabilizerGenSet` is contained in `MulAction.almostStabilizer`. -/
theorem subset_almostStabilizer (Γ : Type*) [Group Γ] {X : Type*} [PseudoMetricSpace X] [SMul Γ X]
    (ε : ℝ) (x : X) : almostStabilizerGenSet Γ ε x ⊆ (almostStabilizer Γ ε x : Set Γ) :=
  Subgroup.subset_closure
section ImplicitGroupSMul
variable {Γ X : Type*} [Group Γ] [PseudoMetricSpace X] [SMul Γ X]
/-- Membership characterization for `MulAction.almostStabilizer`. -/
@[simp, grind =] theorem mem_almostStabilizer_iff {ε : ℝ} {x : X} {γ : Γ} :
    γ ∈ almostStabilizer Γ ε x ↔ γ ∈ Subgroup.closure (almostStabilizerGenSet Γ ε x) := Iff.rfl

/-- Every element displacing $x$ by strictly less than $\varepsilon$ lies in
`MulAction.almostStabilizer Γ ε x`. -/
theorem mem_almostStabilizer_of_dist_lt {ε : ℝ} {x : X} {γ : Γ} (h : dist (γ • x) x < ε) :
    γ ∈ almostStabilizer Γ ε x := Subgroup.subset_closure h

/-- When $\varepsilon \le 0$, `MulAction.almostStabilizer Γ ε x` is $\bot$. -/
theorem almostStabilizer_eq_bot_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (x : X) :
    almostStabilizer Γ ε x = ⊥ := by
  rw [almostStabilizer_def, almostStabilizerGenSet_eq_empty_of_nonpos hε, Subgroup.closure_empty]

/-- At threshold $0$, `MulAction.almostStabilizer Γ 0 x` is trivial. -/
@[simp, grind =] theorem almostStabilizer_zero (x : X) : almostStabilizer Γ 0 x = ⊥ :=
  almostStabilizer_eq_bot_of_nonpos le_rfl x

/-- Monotonicity of `MulAction.almostStabilizer` in $\varepsilon_1 \le \varepsilon_2$. -/
theorem almostStabilizer_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X) :
    almostStabilizer Γ ε₁ x ≤ almostStabilizer Γ ε₂ x :=
  Subgroup.closure_mono (almostStabilizerGenSet_mono hε x)
end ImplicitGroupSMul
end GroupSMulDefs
section GroupAction
variable {Γ X : Type*} [Group Γ] [PseudoMetricSpace X] [MulAction Γ X]
/-- Restriction of `MulAction.IsMetricallyProperAction` to any subgroup $\Lambda \le \Gamma$. -/
theorem IsMetricallyProperAction.subgroup (h : IsMetricallyProperAction Γ X) (Λ : Subgroup Γ) :
    IsMetricallyProperAction Λ X := fun x R ↦ (h x R).preimage Subtype.val_injective.injOn

/-- Every point stabilizer $\Gamma_x$ of a metrically proper action is finite. -/
theorem IsMetricallyProperAction.finite_stabilizer (h : IsMetricallyProperAction Γ X) (x : X) :
    (stabilizer Γ x : Set Γ).Finite :=
  (h x 0).subset fun γ hγ ↦ by
    rw [SetLike.mem_coe, mem_stabilizer_iff] at hγ; simp [mem_orbitReturnSet_iff, hγ]
section Isometric
variable [IsIsometricSMul Γ X]
private lemma dist_inv_smul_self (γ : Γ) (x : X) : dist (γ⁻¹ • x) x = dist (γ • x) x := by
  rw [← dist_smul γ (γ⁻¹ • x) x, smul_inv_smul, dist_comm]

/-- Under an isometric group action, `MulAction.orbitReturnSet Γ x R` is symmetric. -/
@[simp, grind =] theorem inv_orbitReturnSet (x : X) (R : ℝ) :
    (orbitReturnSet Γ x R)⁻¹ = orbitReturnSet Γ x R := by ext γ; simp [dist_inv_smul_self]

/-- Under an isometric group action, $S_\varepsilon(\Gamma, x)^{-1} = S_\varepsilon(\Gamma, x)$. -/
@[simp, grind =] theorem inv_almostStabilizerGenSet (ε : ℝ) (x : X) :
    (almostStabilizerGenSet Γ ε x)⁻¹ = almostStabilizerGenSet Γ ε x := by
  ext γ; simp [dist_inv_smul_self]

/-- Conjugation covariance $S_\varepsilon(\Gamma, g \cdot x) =
(\mathrm{conj}\ g)(S_\varepsilon(\Gamma, x))$ under an isometric action. -/
theorem almostStabilizerGenSet_smul (ε : ℝ) (g : Γ) (x : X) :
    almostStabilizerGenSet Γ ε (g • x) = MulAut.conj g '' almostStabilizerGenSet Γ ε x := by
  ext γ; simp only [mem_almostStabilizerGenSet_iff, mem_image]
  refine ⟨fun hγ ↦ ⟨g⁻¹ * γ * g, ?_, by rw [MulAut.conj_apply]; group⟩, ?_⟩
  · rwa [← dist_smul g ((g⁻¹ * γ * g) • x) x, mul_smul, mul_smul, smul_inv_smul]
  · rintro ⟨h, hh, rfl⟩; rwa [MulAut.conj_apply, mul_smul, mul_smul, inv_smul_smul, dist_smul]

/-- Conjugation covariance $\Gamma_\varepsilon(g \cdot x) =
(\mathrm{conj}\ g)(\Gamma_\varepsilon(x))$ under an isometric action. -/
theorem almostStabilizer_smul (ε : ℝ) (g : Γ) (x : X) :
    almostStabilizer Γ ε (g • x) = (almostStabilizer Γ ε x).map (MulAut.conj g).toMonoidHom := by
  rw [almostStabilizer_def, almostStabilizerGenSet_smul, almostStabilizer_def]
  exact (MonoidHom.map_closure (MulAut.conj g).toMonoidHom _).symm

/-- For $\varepsilon > 0$ under a metrically proper isometric action, the preimage of
$S_\varepsilon(\Gamma, x)$ in $\Gamma_\varepsilon(x)$ satisfies `Group.IsFiniteSymmGenSet`. -/
theorem IsMetricallyProperAction.isFiniteSymmGenSet_preimage_almostStabilizer
    (h : IsMetricallyProperAction Γ X) {ε : ℝ} (hε : 0 < ε) (x : X) :
    Group.IsFiniteSymmGenSet
      ((Subtype.val : almostStabilizer Γ ε x → Γ) ⁻¹' almostStabilizerGenSet Γ ε x) :=
  isFiniteSymmGenSet_preimage_closure (h.finite_almostStabilizerGenSet ε x)
    (one_mem_almostStabilizerGenSet hε x) (inv_almostStabilizerGenSet ε x)

/-- Under a metrically proper isometric action, `MulAction.almostStabilizer Γ ε x` is finitely
generated (`Group.FG`) for all $\varepsilon \in \mathbb{R}$ and $x \in X$. -/
theorem IsMetricallyProperAction.fg_almostStabilizer (h : IsMetricallyProperAction Γ X) (ε : ℝ)
    (x : X) : Group.FG (almostStabilizer Γ ε x) := by
  rcases le_or_gt ε 0 with hε | hε
  · refine Group.fg_iff'.mpr ⟨0, ∅, Finset.card_empty, top_unique fun ⟨g, hg⟩ _ ↦ ?_⟩
    rw [almostStabilizer_eq_bot_of_nonpos hε x, Subgroup.mem_bot] at hg; subst hg; exact one_mem _
  · exact (h.isFiniteSymmGenSet_preimage_almostStabilizer hε x).fg
end Isometric
end GroupAction
section ProperActionWitnesses
@[instance_reducible]
private def addCastMulAction (A : Type*) [AddGroup A] (castHom : A →+ ℝ) :
    MulAction (Multiplicative A) ℝ where
  smul g x := castHom g.toAdd + x
  one_smul x := by change castHom (1 : Multiplicative A).toAdd + x = x; simp
  mul_smul g h x := by
    change castHom (g * h).toAdd + x = castHom g.toAdd + (castHom h.toAdd + x)
    rw [toAdd_mul, map_add, add_assoc]

private lemma addCastIsIsometricSMul (A : Type*) [AddGroup A] (castHom : A →+ ℝ) :
    @IsIsometricSMul (Multiplicative A) ℝ _ (addCastMulAction A castHom).toSMul :=
  let _ : MulAction (Multiplicative A) ℝ := addCastMulAction A castHom
  ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ by
    change dist (castHom g.toAdd + x) (castHom g.toAdd + y) = dist x y; simp [Real.dist_eq]⟩

/-- Positive `[Nontrivial]` witness for `MulAction.IsMetricallyProperAction`: `Multiplicative ℤ`
acting isometrically and metrically properly by integer translations on $\mathbb{R}$. -/
theorem exists_isMetricallyProperAction :
    ∃ (Γ X : Type) (_ : Group Γ) (_ : Nontrivial Γ) (_ : MetricSpace X) (_ : Nontrivial X)
      (_ : MulAction Γ X) (_ : IsIsometricSMul Γ X), IsMetricallyProperAction Γ X := by
  let act := addCastMulAction ℤ (Int.castAddHom ℝ)
  refine ⟨Multiplicative ℤ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    act, addCastIsIsometricSMul ℤ (Int.castAddHom ℝ), ?_⟩
  let _ : MulAction (Multiplicative ℤ) ℝ := act
  refine isMetricallyProperAction_iff_of_nonneg.mpr fun x {R} _ ↦ ?_
  let N : ℤ := ⌊R⌋ + 1
  refine ((Set.finite_Icc (-N) N).image Multiplicative.ofAdd).subset fun g hg ↦ ?_
  change |(g.toAdd : ℝ) + x - x| ≤ R at hg; rw [add_sub_cancel_right, abs_le] at hg
  have hhi : (g.toAdd : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith [Int.lt_floor_add_one R]
  have hlo : ((-N : ℤ) : ℝ) < (g.toAdd : ℝ) := by
    dsimp [N]; push_cast; linarith [Int.lt_floor_add_one R]
  exact ⟨g.toAdd, ⟨(Int.cast_lt.mp hlo).le, (Int.cast_lt.mp hhi).le⟩, rfl⟩

/-- Negative `[Nontrivial]` witness for `MulAction.IsMetricallyProperAction`: `Multiplicative ℚ`
acting isometrically by rational translations on $\mathbb{R}$ is not metrically proper. -/
theorem exists_not_isMetricallyProperAction :
    ∃ (Γ X : Type) (_ : Group Γ) (_ : Nontrivial Γ) (_ : MetricSpace X) (_ : Nontrivial X)
      (_ : MulAction Γ X) (_ : IsIsometricSMul Γ X), ¬ IsMetricallyProperAction Γ X := by
  let act := addCastMulAction ℚ (Rat.castHom ℝ)
  refine ⟨Multiplicative ℚ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    act, addCastIsIsometricSMul ℚ (Rat.castHom ℝ), ?_⟩
  let _ : MulAction (Multiplicative ℚ) ℝ := act; intro h
  let ι : ℕ → Multiplicative ℚ := fun k ↦ Multiplicative.ofAdd (1 / ((k : ℚ) + 1))
  have hinj : Function.Injective ι := fun a b hab ↦ by
    simpa [one_div] using congrArg (·⁻¹) (Multiplicative.ofAdd.injective hab)
  have hrange : Set.range ι ⊆ orbitReturnSet (Multiplicative ℚ) (0 : ℝ) 1 := by
    rintro _ ⟨k, rfl⟩; change |((1 / ((k : ℚ) + 1) : ℚ) : ℝ) + 0 - 0| ≤ 1
    push_cast; rw [add_zero, sub_zero, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  exact Set.infinite_univ
    (((h 0 1).subset hrange).preimage hinj.injOn |>.subset fun k _ ↦ ⟨k, rfl⟩)
end ProperActionWitnesses
end MulAction
end ProperActionsAndAlmostStabilizers

/-! ### Orbit-Return Approximate Subgroups and Shifted Ternary Tripling Extraction -/
section OrbitPackingAndTripling
section OrbitCover
variable {Γ X : Type*} [Group Γ] [PseudoMetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
private lemma exists_subset_mul_orbitReturnSet_of_orbit_cover {x : X} {r : ℝ} {W : Set Γ}
    {Y : Set X} (hYfin : Y.Finite) (hcov : ∀ w ∈ W, w • x ∈ ⋃ y ∈ Y, Metric.closedBall y r) :
    ∃ Z : Set Γ, Z.Finite ∧ Z ⊆ W ∧ Z.ncard ≤ Y.ncard ∧
      W ⊆ Z * MulAction.orbitReturnSet Γ x (2 * r) := by
  classical
  let Y' : Set X := {y : X | y ∈ Y ∧ ∃ z ∈ W, z • x ∈ Metric.closedBall y r}
  have hY'sub : Y' ⊆ Y := fun _ hy ↦ hy.1; have hY'fin : Y'.Finite := hYfin.subset hY'sub
  let pick : X → Γ := fun y ↦ if h : ∃ z ∈ W, z • x ∈ Metric.closedBall y r then h.choose else 1
  have hpick : ∀ {y : X}, y ∈ Y' → pick y ∈ W ∧ pick y • x ∈ Metric.closedBall y r := fun hy ↦ by
    have hex := hy.2; simp only [pick, hex, ↓reduceDIte]; exact hex.choose_spec
  refine ⟨pick '' Y', hY'fin.image pick, fun _ ⟨_, hy, h⟩ ↦ h ▸ (hpick hy).1,
    (Set.ncard_image_le hY'fin).trans (Set.ncard_le_ncard hY'sub hYfin), fun w hw ↦ ?_⟩
  obtain ⟨y, hyY, hwy⟩ := Set.mem_iUnion₂.mp (hcov w hw)
  have hy' : y ∈ Y' := ⟨hyY, w, hw, hwy⟩
  have hpy := Metric.mem_closedBall.mp (hpick hy').2; rw [Metric.mem_closedBall] at hwy
  refine ⟨pick y, ⟨y, hy', rfl⟩, (pick y)⁻¹ * w, ?_, mul_inv_cancel_left (pick y) w⟩
  rw [MulAction.mem_orbitReturnSet_iff]
  calc dist (((pick y)⁻¹ * w) • x) x = dist (w • x) (pick y • x) := by
        rw [← dist_smul (pick y) (((pick y)⁻¹ * w) • x) x, mul_smul, smul_inv_smul, dist_comm]
    _ ≤ dist (w • x) y + dist y (pick y • x) := dist_triangle _ _ _
    _ ≤ 2 * r := by rw [dist_comm y]; linarith

/-- Under `Metric.HasBoundedFourOnePacking X K` and `MulAction.IsMetricallyProperAction Γ X` for an
isometric action on $X$, `MulAction.orbitReturnSet Γ x 2` is a finite $K$-approximate subgroup. -/
theorem Metric.isApproximateSubgroup_orbitReturnSet_two {K : ℝ}
    (hpack : Metric.HasBoundedFourOnePacking X K) (hprop : MulAction.IsMetricallyProperAction Γ X)
    (x : X) : (MulAction.orbitReturnSet Γ x 2).Finite ∧
      IsApproximateSubgroup K (MulAction.orbitReturnSet Γ x 2) := by
  set A := MulAction.orbitReturnSet Γ x 2
  have h1 : (1 : Γ) ∈ A := MulAction.one_mem_orbitReturnSet (by norm_num) x
  obtain ⟨Y, hYfin, hYcard, hYcov⟩ := Metric.hasBoundedFourOnePacking_iff.mp hpack x
  have hA2_cov : ∀ w ∈ A * A, w • x ∈ ⋃ y ∈ Y, Metric.closedBall y 1 := fun w hw ↦ by
    have hw_pow : w ∈ A ^ 2 := by simpa only [sq] using hw
    have hdist : dist (w • x) x ≤ (2 : ℕ) * (2 : ℝ) :=
      MulAction.dist_smul_le_of_mem_pow (fun _ hs ↦ MulAction.mem_orbitReturnSet_iff.mp hs) hw_pow
    exact hYcov (Metric.mem_closedBall.mpr (by norm_num at hdist; exact hdist))
  obtain ⟨Z, hZfin, -, hZY, hZcov⟩ :=
    exists_subset_mul_orbitReturnSet_of_orbit_cover hYfin hA2_cov
  rw [show (2 : ℝ) * 1 = 2 by ring] at hZcov
  exact ⟨hprop x 2, isApproximateSubgroup_iff_exists_finite.mpr
    ⟨⟨1, h1⟩, h1, MulAction.inv_orbitReturnSet x 2, Z, hZfin,
      (Nat.cast_le.mpr hZY).trans hYcard, hZcov⟩⟩

private lemma ncard_mul_le_ncard {G : Type*} [Group G] {U V : Set G} (hU : U.Finite)
    (hV : V.Finite) : (U * V).ncard ≤ U.ncard * V.ncard := by
  rw [← Set.image2_mul, ← Set.image_prod, ← Set.ncard_prod]
  exact Set.ncard_image_le (hU.prod hV)

/-- Under `Metric.HasUniformSmallScalePacking X K r₀ D` and `MulAction.IsMetricallyProperAction Γ X`
for an isometric action on $X$, whenever $0 < \varepsilon$ and $2 R_0 \varepsilon \le r_0$, the
closed return set $B = \mathrm{orbitReturnSet}\ \Gamma\ x\ (2\varepsilon)$ is finite, contains $1$,
is symmetric, and satisfies $|B^m| \le K (2 m)^D |B|$ for all $1 \le m \le R_0$. -/
theorem Metric.ncard_pow_orbitReturnSet_le_of_hasUniformSmallScalePacking {K r₀ D : ℝ}
    (hpack : Metric.HasUniformSmallScalePacking X K r₀ D)
    (hprop : MulAction.IsMetricallyProperAction Γ X) (x : X) {R₀ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε_le : 2 * (R₀ : ℝ) * ε ≤ r₀) :
    let B := MulAction.orbitReturnSet Γ x (2 * ε)
    B.Finite ∧ (1 : Γ) ∈ B ∧ B⁻¹ = B ∧
      ∀ {m : ℕ}, 1 ≤ m → m ≤ R₀ → ((B ^ m).ncard : ℝ) ≤ K * (2 * (m : ℝ)) ^ D * (B.ncard : ℝ) := by
  set B := MulAction.orbitReturnSet Γ x (2 * ε); have hBfin : B.Finite := hprop x (2 * ε)
  refine ⟨hBfin, MulAction.one_mem_orbitReturnSet (by positivity) x,
    MulAction.inv_orbitReturnSet x (2 * ε), fun {m} hm1 hmR₀ ↦ ?_⟩
  have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_le : (m : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hmR₀
  obtain ⟨Y, hYfin, -, hYcard, hYcov⟩ :=
    hpack.exists_closedBall_cover x (r := ε) (R := 2 * (m : ℝ) * ε) hε (by nlinarith) (by nlinarith)
  have hBm_cov : ∀ w ∈ B ^ m, w • x ∈ ⋃ y ∈ Y, Metric.closedBall y ε := fun w hw ↦ by
    have hdist : dist (w • x) x ≤ (m : ℝ) * (2 * ε) :=
      MulAction.dist_smul_le_of_mem_pow (fun _ hs ↦ MulAction.mem_orbitReturnSet_iff.mp hs) hw
    exact hYcov (Metric.mem_closedBall.mpr (by linarith))
  obtain ⟨Z, hZfin, -, hZY, hZcov⟩ :=
    exists_subset_mul_orbitReturnSet_of_orbit_cover hYfin hBm_cov
  have hncard : (B ^ m).ncard ≤ Z.ncard * B.ncard :=
    (Set.ncard_le_ncard hZcov (hZfin.mul hBfin)).trans (ncard_mul_le_ncard hZfin hBfin)
  rw [show 2 * (m : ℝ) * ε / ε = 2 * (m : ℝ) by field_simp] at hYcard
  calc ((B ^ m).ncard : ℝ) ≤ (Z.ncard : ℝ) * (B.ncard : ℝ) := by exact_mod_cast hncard
    _ ≤ (Y.ncard : ℝ) * (B.ncard : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hZY) (Nat.cast_nonneg _)
    _ ≤ K * (2 * (m : ℝ)) ^ D * (B.ncard : ℝ) :=
        mul_le_mul_of_nonneg_right hYcard (Nat.cast_nonneg _)
end OrbitCover
/-- Shifted ternary small-tripling extraction above scale $M_0 \ge 1$: if a finite symmetric subset
$S \subseteq G$ containing $1$ satisfies $|S^m| \le C m^D |S|$ for all $1 \le m \le M_0 3^t$ with
$C M_0^D < 3^t$, then there exists $0 \le j < t$ such that $B = S^{M_0 3^j}$ satisfies
$S^{M_0} \subseteq B$, $|B^3| \le 3^{D + 1} |B|$, and $B^2$ is a finite
$3^{3(D + 1)}$-approximate subgroup of $G$. -/
theorem Group.exists_tripling_scale_of_bounded_ncard_pow_le {G : Type*} [Group G] {S : Set G}
    (hSfin : S.Finite) (h1 : (1 : G) ∈ S) (hinv : S⁻¹ = S) {M₀ t : ℕ} (hM₀ : 1 ≤ M₀) {C D : ℝ}
    (hlt : C * (M₀ : ℝ) ^ D < (3 : ℝ) ^ t)
    (hbound : ∀ {m : ℕ}, 1 ≤ m → m ≤ M₀ * 3 ^ t →
      ((S ^ m).ncard : ℝ) ≤ C * (m : ℝ) ^ D * (S.ncard : ℝ)) :
    ∃ j : ℕ, j < t ∧ let B := S ^ (M₀ * 3 ^ j)
      S ^ M₀ ⊆ B ∧ ((B ^ 3).ncard : ℝ) ≤ (3 : ℝ) ^ (D + 1) * (B.ncard : ℝ) ∧
        (B ^ 2).Finite ∧ IsApproximateSubgroup (((3 : ℝ) ^ (D + 1)) ^ 3) (B ^ 2) := by
  have hpow_fin : ∀ n : ℕ, (S ^ n).Finite := fun n ↦
    Group.cayleyBall_def S n ▸ Group.finite_cayleyBall hSfin n
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → S ^ a ⊆ S ^ b := fun hab ↦ by
    rw [← Group.cayleyBall_def, ← Group.cayleyBall_def]; exact Group.cayleyBall_mono h1 hab
  have hS_pos : 0 < (S.ncard : ℝ) := by exact_mod_cast (Set.ncard_pos hSfin).mpr ⟨1, h1⟩
  have hSM₀_ge : (S.ncard : ℝ) ≤ ((S ^ M₀).ncard : ℝ) := by
    simpa only [pow_one, Nat.cast_le] using Set.ncard_le_ncard (hpow_mono hM₀) (hpow_fin M₀)
  by_contra! hno
  have hstep : ∀ j < t,
      (3 : ℝ) ^ (D + 1) * ((S ^ (M₀ * 3 ^ j)).ncard : ℝ) <
        ((S ^ (M₀ * 3 ^ (j + 1))).ncard : ℝ) := fun j hj ↦ by
    set B := S ^ (M₀ * 3 ^ j)
    have hsubM : S ^ M₀ ⊆ B := hpow_mono (Nat.le_mul_of_pos_right M₀ (pow_pos (by decide) j))
    have hB2fin : (B ^ 2).Finite := by rw [← pow_mul]; exact hpow_fin _
    have hB3 : B ^ 3 = S ^ (M₀ * 3 ^ (j + 1)) := by rw [← pow_mul, mul_assoc, ← pow_succ]
    by_contra! hle; rw [← hB3] at hle
    exact hno j hj ⟨hsubM, hle, hB2fin, Group.isApproximateSubgroup_sq_of_ncard_pow_three_le
      (hpow_fin _) (Set.one_mem_pow h1) (by rw [← inv_pow, hinv]) hle⟩
  have hind : ∀ j ≤ t,
      ((3 : ℝ) ^ (D + 1)) ^ j * (S.ncard : ℝ) ≤ ((S ^ (M₀ * 3 ^ j)).ncard : ℝ) := by
    intro j; induction j with
    | zero => intro _; simpa using hSM₀_ge
    | succ j ih =>
      intro hj1; have hj : j < t := Nat.lt_of_succ_le hj1
      calc ((3 : ℝ) ^ (D + 1)) ^ (j + 1) * (S.ncard : ℝ)
          = (3 : ℝ) ^ (D + 1) * (((3 : ℝ) ^ (D + 1)) ^ j * (S.ncard : ℝ)) := by ring
        _ ≤ (3 : ℝ) ^ (D + 1) * ((S ^ (M₀ * 3 ^ j)).ncard : ℝ) :=
            mul_le_mul_of_nonneg_left (ih hj.le) (by positivity)
        _ ≤ ((S ^ (M₀ * 3 ^ (j + 1))).ncard : ℝ) := (hstep j hj).le
  have hlow := hind t le_rfl
  have hup := hbound (Nat.mul_pos hM₀ (pow_pos (by decide) t)) le_rfl
  have hpow_eq : ((3 : ℝ) ^ (D + 1)) ^ t = (3 : ℝ) ^ t * ((3 : ℝ) ^ t) ^ D := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, mul_pow, mul_comm,
      ← Real.rpow_natCast ((3 : ℝ) ^ D) t, ← Real.rpow_mul (by norm_num), mul_comm D (t : ℝ),
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hm_rpow : ((M₀ * 3 ^ t : ℕ) : ℝ) ^ D = (M₀ : ℝ) ^ D * ((3 : ℝ) ^ t) ^ D := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.mul_rpow (Nat.cast_nonneg M₀) (by positivity)]
  rw [hpow_eq] at hlow; rw [hm_rpow] at hup
  have hle_C : (3 : ℝ) ^ t ≤ C * (M₀ : ℝ) ^ D := le_of_mul_le_mul_right
    (by linarith : (3 : ℝ) ^ t * (((3 : ℝ) ^ t) ^ D * (S.ncard : ℝ)) ≤
      C * (M₀ : ℝ) ^ D * (((3 : ℝ) ^ t) ^ D * (S.ncard : ℝ)))
    (mul_pos (by positivity) hS_pos)
  linarith
end OrbitPackingAndTripling

end
