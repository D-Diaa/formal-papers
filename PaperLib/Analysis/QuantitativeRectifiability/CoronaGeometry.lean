module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaDecomposition

/-! # Corona geometry (`lipschitzWith_smul_nnreal`, `clampBall`, `truncSet`). -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace MeasureTheory

variable {m d : ℕ}

/-- Radial `clampBall`. -/
noncomputable def clampBall (x₀ : EuclideanSpace ℝ (Fin m)) (R : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if ‖y - x₀‖ ≤ R then y else x₀ + (R / ‖y - x₀‖) • (y - x₀)

theorem clampBall_eq_self {x₀ y : EuclideanSpace ℝ (Fin m)} {R : ℝ} (hy : dist y x₀ ≤ R) :
    clampBall x₀ R y = y := by
  simp [clampBall, ← dist_eq_norm, hy]

theorem clampBall_mem_closedBall (x₀ : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 ≤ R)
    (y : EuclideanSpace ℝ (Fin m)) :
    clampBall x₀ R y ∈ closedBall x₀ R := by
  rw [mem_closedBall, dist_eq_norm]
  by_cases h : ‖y - x₀‖ ≤ R
  · simp [clampBall, h]
  · simp [clampBall, h, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ R (by linarith)]

theorem lipschitzWith_clampBall (x₀ : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (clampBall x₀ R) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  let c := clampBall x₀ R
  have hin (a b : EuclideanSpace ℝ (Fin m)) : 0 ≤ inner ℝ (a - c a) (c a - c b) := by
    by_cases h : ‖a - x₀‖ ≤ R
    · simp [c, clampBall, h]
    · set t := R / ‖a - x₀‖
      have hd : t * ‖a - x₀‖ = R := div_mul_cancel₀ R (by linarith)
      have hca : c a = x₀ + t • (a - x₀) := by simp [c, clampBall, h, t]
      rw [show a - c a = (1 - t) • (a - x₀) by rw [hca]; module,
        show c a - c b = t • (a - x₀) - (c b - x₀) by rw [hca]; module,
        real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, sq, ← mul_assoc, hd]
      have h2 : inner ℝ (a - x₀) (c b - x₀) ≤ R * ‖a - x₀‖ := by
        nlinarith [real_inner_le_norm (a - x₀) (c b - x₀), norm_nonneg (a - x₀),
          dist_eq_norm (c b) x₀ ▸ mem_closedBall.mp (clampBall_mem_closedBall x₀ hR b)]
      nlinarith
  have h1 := hin y₁ y₂; have h2 := hin y₂ y₁
  have h3 := real_inner_le_norm (y₁ - y₂) (c y₁ - c y₂)
  have h4 := real_inner_self_eq_norm_sq (c y₁ - c y₂)
  simp only [inner_sub_left, inner_sub_right] at h1 h2 h3 h4
  simpa [dist_eq_norm] using (by
    nlinarith [norm_nonneg (c y₁ - c y₂), norm_nonneg (y₁ - y₂)] : ‖c y₁ - c y₂‖ ≤ ‖y₁ - y₂‖)

theorem lipschitzWith_smul_nnreal (c : ℝ≥0) :
    LipschitzWith c (fun u : EuclideanSpace ℝ (Fin d) ↦ (c : ℝ) • u) :=
  LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]

theorem measurableSet_image_ball_of_continuous
    {d m : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : Continuous f)
    {r : ℝ} (hr : 0 < r) :
    MeasurableSet (f '' ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  rw [show ball (0 : EuclideanSpace ℝ (Fin d)) r =
      ⋃ n : ℕ, closedBall 0 (r - r * (16⁻¹ : ℝ) ^ n) by
    ext u
    simp only [mem_ball, mem_closedBall, mem_iUnion]
    refine ⟨fun hu ↦ ?_, fun ⟨n, _⟩ ↦ by nlinarith [show (0 : ℝ) < (16⁻¹ : ℝ) ^ n by positivity]⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (by linarith : 0 < r - dist u 0) hr)
      (by norm_num : (16⁻¹ : ℝ) < 1)
    exact ⟨n, by linarith [(lt_div_iff₀' hr).mp hn]⟩, image_iUnion]
  exact .iUnion fun _ ↦ ((isCompact_closedBall _ _).image hf).measurableSet

section

variable {E : Set (EuclideanSpace ℝ (Fin m))} (T : DyadicCubeTree m E)
  (isGood : ℤ → EuclideanSpace ℝ (Fin m) → Prop)
  (plane : ℤ → EuclideanSpace ℝ (Fin m) → Submodule ℝ (EuclideanSpace ℝ (Fin m)))

private lemma anc_eq_anc_parent (k₀ : ℤ) {a b : ℕ} (hab : a < b) (z : EuclideanSpace ℝ (Fin m)) :
    T.anc (k₀ + a) (b - a) z = T.anc (k₀ + a) (b - 1 - a) (T.parent (k₀ + (b - 1 : ℕ)) z) := by
  rw [show b - a = b - 1 - a + 1 by omega, T.anc_succ,
    show (k₀ + (a : ℤ)) + ((b - 1 - a : ℕ) : ℤ) = k₀ + ((b - 1 : ℕ) : ℤ) by omega]

private lemma cube_subset_of_anc {k₀ : ℤ} {a b : ℕ} (hab : a ≤ b)
    {x p : EuclideanSpace ℝ (Fin m)} (hx : x ∈ T.net (k₀ + a)) (hp : p ∈ T.net (k₀ + b))
    (ha : T.anc (k₀ + a) (b - a) p = x) : T.cube (k₀ + b) p ⊆ T.cube (k₀ + a) x := fun y hy ↦ by
  have hk : (k₀ + (a : ℤ)) + ((b - a : ℕ) : ℤ) = k₀ + (b : ℤ) := by omega
  rw [T.cube_eq_biUnion_desc (b - a) hx]
  exact mem_iUnion₂.mpr ⟨p, ⟨hk.symm ▸ hp, ha⟩, hk.symm ▸ hy⟩

/-- Good set of a Corona tree. -/
def treeGoodSet (k₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin m)) (nS : ℕ)
    (xS : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y ∈ T.cube (k₀ + nS) xS \ T.overlapSet k₀ |
    ∀ n ≥ nS, ∀ z ∈ T.descFinset k₀ n x₀, y ∈ T.cube (k₀ + n) z →
      coronaTop T isGood plane (1 / 16) k₀ n z = some (nS, xS)}

/-- Stopping cube predicate of a Corona tree. -/
def isTreeStop (k₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin m)) (nS : ℕ)
    (xS : EuclideanSpace ℝ (Fin m)) (n : ℕ) (z : EuclideanSpace ℝ (Fin m)) : Prop :=
  nS < n ∧ z ∈ T.descFinset k₀ n x₀ ∧
    coronaTop T isGood plane (1 / 16) k₀ (n - 1) (T.parent (k₀ + (n - 1 : ℕ)) z) =
      some (nS, xS) ∧
    coronaTop T isGood plane (1 / 16) k₀ n z ≠ some (nS, xS)

theorem isStoppingCube_of_isTreeStop {k₀ : ℤ} {x₀ xS z : EuclideanSpace ℝ (Fin m)} {nS n : ℕ}
    (h : isTreeStop T isGood plane k₀ x₀ nS xS n z) :
    isStoppingCube T isGood plane (1 / 16) k₀ n z := by
  by_cases hg : isGood (k₀ + n) z
  · rcases n with _ | j
    · have h1 := h.1; omega
    by_cases ha : subspaceAngle (plane (k₀ + (j + 1 : ℕ)) z) (plane (k₀ + nS) xS) ≤ 1 / 16
    · exact (h.2.2.2 (coronaTop_succ_of_good_some_le T isGood plane (1 / 16) k₀ j nS
        hg h.2.2.1 ha)).elim
    · exact .inr (coronaTop_succ_of_good_some_gt T isGood plane (1 / 16) k₀ j nS hg h.2.2.1 ha)
  · exact .inl hg

theorem cube_subset_of_isTreeStop {k₀ : ℤ} {x₀ xS z : EuclideanSpace ℝ (Fin m)} {nS n : ℕ}
    (hxS_net : xS ∈ T.net (k₀ + nS)) (h : isTreeStop T isGood plane k₀ x₀ nS xS n z) :
    T.cube (k₀ + n) z ⊆ T.cube (k₀ + nS) xS :=
  cube_subset_of_anc T h.1.le hxS_net (T.mem_descFinset.mp h.2.1).1 (by
    rw [anc_eq_anc_parent T k₀ h.1, (coronaTop_le_and_anc T isGood plane (1 / 16) k₀ h.2.2.1).2.1])

section

variable (k₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin m)) (nQ : ℕ)

/-- Stopping cube depths below `nQ`. -/
def stopDepths (y : EuclideanSpace ℝ (Fin m)) : Set ℕ :=
  {n | nQ < n ∧ ∃ z ∈ T.descFinset k₀ n x₀,
    y ∈ T.cube (k₀ + n) z ∧ isStoppingCube T isGood plane (1 / 16) k₀ n z}

/-- Truncated cube set. -/
def truncSet (xQ : EuclideanSpace ℝ (Fin m)) (r : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y ∈ T.cube (k₀ + nQ) xQ \ T.overlapSet k₀ |
    ∀ F : Finset ℕ, (F : Set ℕ) ⊆ stopDepths T isGood plane k₀ x₀ nQ y → F.card < r}

@[simp] theorem truncSet_zero (xQ : EuclideanSpace ℝ (Fin m)) :
    truncSet T isGood plane k₀ x₀ nQ xQ 0 = ∅ := by
  ext y; simpa [truncSet] using fun _ _ ↦ ⟨∅, by simp⟩

theorem measurableSet_truncSet (xQ : EuclideanSpace ℝ (Fin m)) (r : ℕ) :
    MeasurableSet (truncSet T isGood plane k₀ x₀ nQ xQ r) := by
  rw [show truncSet T isGood plane k₀ x₀ nQ xQ r = (T.cube (k₀ + nQ) xQ \ T.overlapSet k₀) \
      ⋃ F : Finset ℕ, ⋃ (_ : r ≤ F.card), ⋂ n ∈ F, ⋃ (_ : nQ < n),
        ⋃ z ∈ T.descFinset k₀ n x₀,
          ⋃ (_ : isStoppingCube T isGood plane (1 / 16) k₀ n z), T.cube (k₀ + n) z by
    ext y
    simp only [truncSet, stopDepths, mem_sdiff, mem_iUnion, mem_iInter, subset_def, Finset.mem_coe]
    grind]
  exact ((T.measurableSet_cube _ _).diff (.iUnion fun _ ↦ .biUnion (T.countable_net _)
    fun _ _ ↦ .biUnion ((T.countable_net _).mono sdiff_subset) fun _ _ ↦
      (T.measurableSet_cube _ _).inter (T.measurableSet_cube _ _))).diff
    (.iUnion fun F ↦ .iUnion fun _ ↦ .biInter F.countable_toSet fun _ _ ↦ .iUnion fun _ ↦
      .biUnion (T.descFinset _ _ _).countable_toSet fun _ _ ↦
        .iUnion fun _ ↦ T.measurableSet_cube _ _)

end

end

section

variable {E : Set (EuclideanSpace ℝ (Fin m))} (hE_closed : IsClosed E)
  (T : DyadicCubeTree m E) {ε : ℝ} (hε1 : ε ≤ 1 / 1000)
  (isGood : ℤ → EuclideanSpace ℝ (Fin m) → Prop)
  (plane : ℤ → EuclideanSpace ℝ (Fin m) → Submodule ℝ (EuclideanSpace ℝ (Fin m)))
  (hplane : ∀ k x, isGood k x → IsBilateralFlat m d E x (christScale k) 32 ε x (plane k x))

include hE_closed hε1 hplane

private theorem dist_coordProj_ge_of_coronaAnc
    {k₀ : ℤ} {xS p y₁ y₂ : EuclideanSpace ℝ (Fin m)} {nS nP : ℕ}
    (hS : Module.finrank ℝ (plane (k₀ + nS) xS) = d) (hp_net : p ∈ T.net (k₀ + nP))
    (htopP : coronaTop T isGood plane (1 / 16) k₀ nP p = some (nS, xS))
    (hy₁ : y₁ ∈ T.cube (k₀ + nP) p) (hy₂ : y₂ ∈ T.cube (k₀ + nS) xS)
    (hsep : christScale (k₀ + nP) / 64 ≤ dist y₁ y₂) :
    (1 / 2 : ℝ) * dist y₁ y₂ ≤ dist (coordProj hS xS y₁) (coordProj hS xS y₂) := by
  have htop := coronaTop_le_and_anc T isGood plane (1 / 16) k₀ htopP
  by_cases hlt : dist y₁ y₂ < 30 * christScale (k₀ + nP)
  · have hflat := hplane _ _ (coronaTop_isGood_of_eq_some T isGood plane (1 / 16) k₀ htopP)
    have hd := mem_ball.mp (T.cube_subset_ball _ p hy₁)
    obtain ⟨z₁, hz₁, hdz₁⟩ := hflat.2.1 y₁ (T.cube_subset_set hE_closed _ _ hy₁)
      (by linarith [christScale_pos (k₀ + nP)])
    obtain ⟨z₂, hz₂, hdz₂⟩ := hflat.2.1 y₂ (T.cube_subset_set hE_closed _ _ hy₂)
      (by linarith [dist_triangle y₂ y₁ p, dist_comm y₂ y₁])
    let π := coordProj hS xS
    let q := (plane (k₀ + nS) xS).starProjection (z₁ - z₂)
    have hs : p + z₁ - (p + z₂) = z₁ - z₂ := by module
    have h1 := dist_triangle4 y₁ (p + z₁) (p + z₂) y₂
    have h2 := dist_triangle4 (π (p + z₁)) (π y₁) (π y₂) (π (p + z₂))
    rw [dist_eq_norm (p + z₁), hs, dist_comm (p + z₂)] at h1
    rw [dist_eq_norm, norm_coordProj_sub, hs] at h2
    nlinarith [christScale_pos (k₀ + nP), norm_nonneg (z₁ - z₂), htop.2.2.2 (by norm_num),
      (show q + (z₁ - z₂ - q) = z₁ - z₂ by module) ▸ norm_add_le q (z₁ - z₂ - q),
      norm_sub_starProjection_le_subspaceAngle _ (plane (k₀ + nS) xS) ((plane _ _).sub_mem hz₁ hz₂),
      dist_coordProj_le hS xS (p + z₁) y₁, dist_coordProj_le hS xS y₂ (p + z₂),
      dist_comm (p + z₁) y₁]
  · rcases eq_or_lt_of_le htop.1 with rfl | hltS
    · linarith [mem_ball.mp (T.cube_subset_ball _ xS ((by simpa using htop.2.1 : p = xS) ▸ hy₁)),
        mem_ball.mp (T.cube_subset_ball _ xS hy₂),
        dist_triangle y₁ xS y₂, dist_comm xS y₂, christScale_pos (k₀ + nS)]
    cases nP with
    | zero => omega
    | succ n' =>
      have hp := T.parent_mem (k₀ + n') p (by simpa [add_assoc] using hp_net)
      have ha : T.anc (k₀ + n') (n' + 1 - n') p = T.parent (k₀ + n') p := by
        simpa using T.anc_succ (k₀ + n') 0 p
      rw [Nat.cast_succ, ← add_assoc, christScale_succ] at hlt
      exact dist_coordProj_ge_of_coronaAnc hS hp
        (ha ▸ coronaTop_eq_some_of_between T isGood plane (1 / 16) k₀ htopP (by omega) (by omega))
        (cube_subset_of_anc T (by omega) hp hp_net ha hy₁) hy₂
        (by linarith [christScale_pos (k₀ + n')])

theorem dist_coordProj_ge_on_treeGoodSet
    {k₀ : ℤ} {x₀ xS y₁ y₂ : EuclideanSpace ℝ (Fin m)} {nS : ℕ}
    (hxS_desc : xS ∈ T.descFinset k₀ nS x₀)
    (hS : Module.finrank ℝ (plane (k₀ + nS) xS) = d)
    (hy₁ : y₁ ∈ treeGoodSet T isGood plane k₀ x₀ nS xS)
    (hy₂ : y₂ ∈ treeGoodSet T isGood plane k₀ x₀ nS xS) :
    (1 / 2 : ℝ) * dist y₁ y₂ ≤ dist (coordProj hS xS y₁) (coordProj hS xS y₂) := by
  by_cases h : y₁ = y₂
  · simp [h]
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
    (div_pos (by linarith [dist_pos.mpr h] : (0 : ℝ) < 64 * dist y₁ y₂)
      (christScale_pos (k₀ + nS))) (by norm_num : (16⁻¹ : ℝ) < 1)
  obtain ⟨hxS, hxSa⟩ := T.mem_descFinset.mp hxS_desc
  obtain ⟨p, ⟨hp, hpa⟩, hyp⟩ := mem_iUnion₂.mp (T.cube_eq_biUnion_desc j hxS ▸ hy₁.1.1)
  have hk : (k₀ + (nS : ℤ)) + (j : ℤ) = k₀ + ((nS + j : ℕ) : ℤ) := by omega
  exact dist_coordProj_ge_of_coronaAnc hE_closed T hε1 isGood plane hplane hS (hk ▸ hp)
    (hy₁.2 _ (by omega) p
      (T.mem_descFinset.mpr ⟨hk ▸ hp, by rw [T.anc_add, hpa, hxSa]⟩) (hk ▸ hyp))
    (hk ▸ hyp) hy₂.1.1 (by
      rw [← hk, christScale_add_nat]
      linarith [(lt_div_iff₀' (christScale_pos (k₀ + nS))).mp hj])

theorem treeStop_separation
    {k₀ : ℤ} {x₀ xS z₁ z₂ : EuclideanSpace ℝ (Fin m)} {nS n₁ n₂ : ℕ}
    (hxS_desc : xS ∈ T.descFinset k₀ nS x₀)
    (hS : Module.finrank ℝ (plane (k₀ + nS) xS) = d)
    (h1 : isTreeStop T isGood plane k₀ x₀ nS xS n₁ z₁)
    (h2 : isTreeStop T isGood plane k₀ x₀ nS xS n₂ z₂)
    (hne : (n₁, z₁) ≠ (n₂, z₂)) (hle : n₁ ≤ n₂) :
    christScale (k₀ + n₁) / 4 ≤ dist z₁ z₂ ∧
    (1 / 2 : ℝ) * dist z₁ z₂ ≤ dist (coordProj hS xS z₁) (coordProj hS xS z₂) ∧
    Disjoint (T.cube (k₀ + n₁) z₁ \ T.overlapSet k₀)
      (T.cube (k₀ + n₂) z₂ \ T.overlapSet k₀) := by
  have hmc {k z} (hz : z ∈ T.net k) :=
    T.ball_inter_subset_cube hE_closed hz
      ⟨T.net_subset _ hz, mem_ball_self (by linarith [christScale_pos k])⟩
  have hz₁ := (T.mem_descFinset.mp h1.2.1).1
  have hz₂ := (T.mem_descFinset.mp h2.2.1).1
  set w := T.anc (k₀ + n₁) (n₂ - n₁) z₂
  have hw : w ∈ T.net (k₀ + n₁) :=
    T.anc_mem (by rwa [show (k₀ + (n₁ : ℤ)) + ((n₂ - n₁ : ℕ) : ℤ) = k₀ + (n₂ : ℤ) by omega])
  have hws : T.cube (k₀ + n₂) z₂ ⊆ T.cube (k₀ + n₁) w := cube_subset_of_anc T hle hw hz₂ rfl
  have hwn : w ≠ z₁ := fun h ↦ by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have h2 : z₂ = z₁ := by simpa [w] using h
      grind
    · exact h1.2.2.2 <| by
        simpa only [← h, w, anc_eq_anc_parent T k₀ hlt z₂] using
          coronaTop_eq_some_of_between T isGood plane (1 / 16) k₀ h2.2.2.1 h1.1.le (by omega)
  have hs : christScale (k₀ + n₁) / 4 ≤ dist z₁ z₂ :=
    not_lt.mp fun hd ↦ T.not_mem_cubeExt_of_dist_lt hz₁ (dist_comm z₁ z₂ ▸ hd)
      (mem_iUnion₂.mpr ⟨w, ⟨hw, hwn⟩, hws (hmc hz₂)⟩)
  refine ⟨hs, ?_, disjoint_left.mpr fun y hy₁ hy₂ ↦ hy₁.2 <| mem_iUnion.mpr ⟨n₁,
    mem_iUnion₂.mpr ⟨z₁, hz₁, mem_iUnion₂.mpr ⟨w, ⟨hw, hwn⟩, hy₁.1, hws hy₂.1⟩⟩⟩⟩
  rcases n₁ with _ | n'
  · have h11 := h1.1; omega
  have hp := T.parent_mem (k₀ + n') z₁ (by simpa [add_assoc] using hz₁)
  exact dist_coordProj_ge_of_coronaAnc hE_closed T hε1 isGood plane hplane hS hp h1.2.2.1
    (cube_subset_of_anc T (by omega) hp hz₁ (by simpa using T.anc_succ (k₀ + n') 0 z₁) (hmc hz₁))
    (cube_subset_of_isTreeStop T isGood plane (T.mem_descFinset.mp hxS_desc).1 h2 (hmc hz₂))
    (by rw [Nat.cast_succ, ← add_assoc, christScale_succ] at hs; linarith)

end

theorem half_measure_le_truncSet {C M_tot : ℝ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : IsADRegularSetWith d C E) (T : DyadicCubeTree m E)
    (isGood : ℤ → EuclideanSpace ℝ (Fin m) → Prop)
    (plane : ℤ → EuclideanSpace ℝ (Fin m) → Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    {k₀ : ℤ} {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ T.net k₀)
    (h10 : ENNReal.ofReal (10 * christScale k₀) ≤ ediam E)
    (hpack : ∀ (K : ℕ) (B : ℕ → Finset (EuclideanSpace ℝ (Fin m))),
      (∀ n ≤ K, ∀ z ∈ B n, z ∈ T.descFinset k₀ n x₀ ∧
        isStoppingCube T isGood plane (1 / 16) k₀ n z) →
      (∑ n ∈ Finset.range (K + 1), ∑ z ∈ B n, μH[d] (T.cube (k₀ + n) z)) ≤
        ENNReal.ofReal M_tot * μH[d] (T.cube k₀ x₀)) :
    ENNReal.ofReal (1 / 2) * μH[d] (T.cube k₀ x₀) ≤
      μH[d] (truncSet T isGood plane k₀ x₀ 0 x₀ (Nat.ceil (2 * M_tot) + 1)) := by
  classical
  set N : ℕ := Nat.ceil (2 * M_tot) + 1
  let q := μH[d] (T.cube k₀ x₀)
  let hq := ENNReal.ofReal (1 / 2) * q
  let S (n : ℕ) :=
    (T.descFinset k₀ n x₀).filter fun z ↦ isStoppingCube T isGood plane (1 / 16) k₀ n z
  let U (n : ℕ) := ⋃ z ∈ S n, T.cube (k₀ + n) z
  let D := {y | (N : ℝ≥0∞) ≤ ∑' n, (U n).indicator 1 y}
  have hU (n : ℕ) : MeasurableSet (U n) :=
    .biUnion (S n).countable_toSet fun z _ ↦ T.measurableSet_cube _ z
  have hdeep : μH[d] D ≤ hq := by
    refine (ENNReal.mul_le_mul_iff_right (a := N) (by simp [N]) (by simp)).mp ?_
    have hM : ENNReal.ofReal M_tot ≤ N * ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by push_cast [N]; linarith [Nat.le_ceil (2 * M_tot)])
    rw [← mul_assoc]
    refine (mul_meas_ge_le_lintegral (Measurable.tsum fun n ↦
      measurable_one.indicator (hU n)) _).trans ?_
    rw [lintegral_tsum fun n ↦ (measurable_one.indicator (hU n)).aemeasurable,
      ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun
      | 0 => by simp
      | K + 1 => by
        simp_rw [lintegral_indicator_one (hU _)]
        exact ((Finset.sum_le_sum fun _ _ ↦ measure_biUnion_finset_le _ _).trans
          (hpack K S fun _ _ _ hz ↦ Finset.mem_filter.mp hz)).trans (by gcongr)
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by simp)
    ((T.measure_cube_bounds hE hx₀ ((ENNReal.ofReal_le_ofReal
      (by linarith [christScale_pos k₀])).trans h10)).2.trans_lt (by simp)).ne)).mp <|
    (by rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num :
      hq + hq = q).trans_le <|
    (measure_sdiff_null (T.measure_overlapSet_eq_zero hE h10)).symm.trans_le <|
    (measure_mono (t := truncSet T isGood plane k₀ x₀ 0 x₀ N ∪ D) fun y hy ↦
      by_cases (fun h : y ∈ D ↦ .inr h) fun h ↦ .inl ⟨by simpa using hy, fun F hFs ↦ by
        simpa using ((Finset.sum_le_sum fun n hn ↦ show (1 : ℝ≥0∞) ≤ (U n).indicator 1 y by
          obtain ⟨_, z, hz, hyz, hs⟩ := hFs hn
          have hyU : y ∈ U n := mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hs⟩, hyz⟩
          simp [hyU]).trans (sum_le_tsum F)).trans_lt (not_le.mp h)⟩).trans
      ((measure_union_le _ _).trans (by gcongr))

end MeasureTheory
