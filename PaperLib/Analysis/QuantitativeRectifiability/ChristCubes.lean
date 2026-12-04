module

public import PaperLib.Analysis.QuantitativeRectifiability.Basic

import Mathlib.Order.Zorn

/-!
# Christ Dyadic Cubes

Nested closed Christ dyadic cubes on Ahlfors–David regular subsets of $\mathbb{R}^m$.
-/

@[expose] public section

namespace MeasureTheory

open Set Metric Measure
open scoped ENNReal NNReal

/-- Dyadic scale $16^{-k}$. -/
noncomputable def christScale (k : ℤ) : ℝ := (16 : ℝ) ^ (-k)

theorem christScale_pos (k : ℤ) : 0 < christScale k := zpow_pos (by norm_num) _

theorem christScale_add_nat (k : ℤ) (n : ℕ) :
    christScale (k + n) = christScale k * ((16 : ℝ)⁻¹) ^ n := by
  rw [christScale, christScale, neg_add, zpow_add₀ (by norm_num), inv_pow, ← zpow_natCast,
    ← zpow_neg]

theorem christScale_succ (k : ℤ) : christScale (k + 1) = christScale k / 16 := by
  simpa [div_eq_mul_inv] using christScale_add_nat k 1

theorem christScale_eq_two_zpow (k : ℤ) : christScale k = (2 : ℝ) ^ (-(4 * k)) := by
  rw [christScale, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, ← zpow_mul, mul_neg]

theorem christScale_anti {j k : ℤ} (hjk : j ≤ k) : christScale k ≤ christScale j :=
  zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hjk)

section NetAndPacking

variable {m : ℕ}

private lemma exists_maximal_separated_net (E : Set (EuclideanSpace ℝ (Fin m))) {r : ℝ}
    (hr : 0 < r) :
    ∃ X ⊆ E, (∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ dist x y) ∧
      ∀ y ∈ E, ∃ x ∈ X, dist y x < r := by
  obtain ⟨X, ⟨hXE, hX⟩, hmax⟩ := zorn_subset
    {X | X ⊆ E ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ dist x y} fun c hc hch ↦
    ⟨⋃₀ c, ⟨sUnion_subset fun _ h ↦ (hc h).1, fun x ⟨_, h1, hx⟩ y ⟨_, h2, hy⟩ ↦
      (hch.total h1 h2).elim (fun h ↦ (hc h2).2 x (h hx) y hy)
        (fun h ↦ (hc h1).2 x hx y (h hy))⟩, fun _ ↦ subset_sUnion_of_mem⟩
  refine ⟨X, hXE, hX, fun y hy ↦ by_contra fun h ↦ ?_⟩
  push Not at h
  have hsub := hmax ⟨insert_subset hy hXE, ?_⟩ (subset_insert y X)
  · linarith [h y (hsub (mem_insert y X)), dist_self y]
  · rintro a (rfl | ha) b (rfl | hb) hne
    exacts [(hne rfl).elim, h b hb, dist_comm b a ▸ h a ha, hX a ha b hb hne]

private lemma sum_measure_inter_ball_le {d : ℕ} {C : ℝ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : IsADRegularSetWith d C E) {S : Finset (EuclideanSpace ℝ (Fin m))} {r : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r ≤ dist x y)
    (hsub : ∀ x ∈ S, E ∩ ball x r ⊆ U) :
    ∑ x ∈ S, μH[d] (E ∩ ball x r) ≤ μH[d] U := by
  rw [← measure_biUnion_finset (fun x hx y hy hne ↦ disjoint_left.mpr fun z hz1 hz2 ↦ by
    linarith [dist_triangle_left x y z, mem_ball.mp hz1.2, mem_ball.mp hz2.2, hsep x hx y hy hne])
    fun _ _ ↦ hE.isClosed.measurableSet.inter measurableSet_ball]
  exact measure_mono (iUnion₂_subset hsub)

theorem card_separated_inter_ball_le {d : ℕ} {C : ℝ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : IsADRegularSetWith d C E) {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ E)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hR_diam : ENNReal.ofReal (R + r / 2) ≤ ediam E)
    {S : Finset (EuclideanSpace ℝ (Fin m))}
    (hSE : ∀ s ∈ S, s ∈ E ∧ s ∈ ball x₀ R)
    (hsep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → r ≤ dist s₁ s₂) :
    (S.card : ℝ) ≤ C ^ 2 * ((R + r / 2) / (r / 2)) ^ d := by
  have hC := hE.pos_constant
  have h1 : ENNReal.ofReal ((S.card : ℝ) * (C⁻¹ * (r / 2) ^ d)) ≤
      ENNReal.ofReal (C * (R + r / 2) ^ d) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact ((Finset.sum_le_sum fun s hs ↦ hE.lower_bound (hSE s hs).1 (by positivity)
      ((ENNReal.ofReal_le_ofReal (by linarith)).trans hR_diam)).trans
      (sum_measure_inter_ball_le hE (fun x hx y hy hne ↦ by linarith [hsep x hx y hy hne])
        fun s hs y ⟨hyE, hy⟩ ↦ ⟨hyE, mem_ball.mpr <| by
          linarith [dist_triangle y s x₀, mem_ball.mp hy, mem_ball.mp (hSE s hs).2]⟩)).trans
      (hE.upper_bound hx₀ (by linarith) hR_diam)
  exact ((le_div_iff₀ (by positivity)).mpr
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1)).trans_eq <| by
    rw [mul_div_mul_comm, div_inv_eq_mul, sq, ← div_pow]

end NetAndPacking

/-- Christ dyadic cube tree on $E$. -/
structure DyadicCubeTree (m : ℕ) (E : Set (EuclideanSpace ℝ (Fin m))) where
  /-- Level-$k$ net. -/
  net : ℤ → Set (EuclideanSpace ℝ (Fin m))
  /-- Net subset of $E$. -/
  net_subset : ∀ k, net k ⊆ E
  /-- Net separation. -/
  net_separated : ∀ k x y, x ∈ net k → y ∈ net k → x ≠ y → christScale k ≤ dist x y
  /-- Net covering. -/
  net_cover : ∀ k y, y ∈ E → ∃ x ∈ net k, dist y x < christScale k
  /-- Parent map. -/
  parent : ℤ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  /-- Parent in net. -/
  parent_mem : ∀ k x, x ∈ net (k + 1) → parent k x ∈ net k
  /-- Parent distance bound. -/
  dist_parent_lt : ∀ k x, x ∈ net (k + 1) → dist x (parent k x) < christScale k
  /-- Unique close parent. -/
  parent_eq_of_dist_lt : ∀ k x z, x ∈ net (k + 1) → z ∈ net k →
    dist x z < christScale k / 2 → parent k x = z

theorem exists_dyadicCubeTree {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin m))) :
    Nonempty (DyadicCubeTree m E) := by
  classical
  have hn k := exists_maximal_separated_net E (christScale_pos k)
  let net k := (hn k).choose
  have hs k := (hn k).choose_spec
  have hp k x : ∃ p, x ∈ net (k + 1) → p ∈ net k ∧ dist x p < christScale k ∧
      ∀ z ∈ net k, dist x z < christScale k / 2 → p = z := by
    by_cases hx : x ∈ net (k + 1)
    · by_cases h : ∃ z ∈ net k, dist x z < christScale k / 2
      · obtain ⟨z, hz, hd⟩ := h
        exact ⟨z, fun _ ↦ ⟨hz, hd.trans (half_lt_self (christScale_pos k)), fun z' hz' hd' ↦
          by_contra fun hne ↦ by
            linarith [dist_triangle_left z z' x, (hs k).2.1 z hz z' hz' hne]⟩⟩
      · obtain ⟨p, hp, hd⟩ := (hs k).2.2 x ((hs (k + 1)).1 hx)
        exact ⟨p, fun _ ↦ ⟨hp, hd, fun z hz hd ↦ (h ⟨z, hz, hd⟩).elim⟩⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  exact ⟨⟨net, fun k ↦ (hs k).1, fun k x y hx hy ↦ (hs k).2.1 x hx y hy, fun k ↦ (hs k).2.2,
    fun k x ↦ (hp k x).choose, fun k x hx ↦ ((hp k x).choose_spec hx).1,
    fun k x hx ↦ ((hp k x).choose_spec hx).2.1, fun k x z hx ↦ ((hp k x).choose_spec hx).2.2 z⟩⟩

namespace DyadicCubeTree

variable {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}

/-- Iterated ancestor map. -/
noncomputable def anc (T : DyadicCubeTree m E) (k : ℤ) :
    ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  | 0, x => x
  | n + 1, x => anc T k n (T.parent (k + n) x)

variable (T : DyadicCubeTree m E)

@[simp] theorem anc_zero (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) : T.anc k 0 x = x := rfl

theorem anc_succ (k : ℤ) (n : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    T.anc k (n + 1) x = T.anc k n (T.parent (k + n) x) := rfl

theorem anc_mem {k : ℤ} {n : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ T.net (k + n)) :
    T.anc k n x ∈ T.net k := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    exact ih (T.parent_mem _ x (by rwa [show (k + n) + 1 = k + (n + 1 : ℕ) by omega]))

theorem anc_add (k : ℤ) (a b : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    T.anc k (a + b) x = T.anc k a (T.anc (k + a) b x) := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, anc_succ, ih, anc_succ, show k + (a + b : ℕ) = (k + a) + b by omega]

private lemma anc_succ_left (k : ℤ) (n : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    T.anc k (n + 1) x = T.parent k (T.anc (k + 1) n x) := by
  simpa [anc, Nat.add_comm] using T.anc_add k 1 n x

theorem dist_anc_le_const {k : ℤ} {n : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ T.net (k + n)) :
    dist x (T.anc k n x) ≤ (16 / 15 : ℝ) * christScale k := by
  induction n generalizing k x with
  | zero => simp [(christScale_pos k).le]
  | succ n ih =>
    rw [show k + (n + 1 : ℕ) = (k + 1) + n by omega] at hx
    rw [T.anc_succ_left]
    linarith [ih hx, T.dist_parent_lt k _ (T.anc_mem hx), christScale_succ k,
      dist_triangle x (T.anc (k + 1) n x) (T.parent k (T.anc (k + 1) n x))]

theorem finite_net_inter_ball (k : ℤ) (p : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    (T.net k ∩ ball p r).Finite := by
  obtain ⟨t, ht, hcov⟩ := totallyBounded_iff.mp
    ((isCompact_closedBall p r).totallyBounded.subset
      ((inter_subset_right (s := T.net k)).trans ball_subset_closedBall))
    (christScale k / 2) (half_pos (christScale_pos k))
  refine (ht.biUnion (t := fun q ↦ T.net k ∩ ball q (christScale k / 2))
    fun q _ ↦ Set.Subsingleton.finite fun x hx y hy ↦ by_contra fun hne ↦ by
      linarith [T.net_separated k x y hx.1 hy.1 hne, dist_triangle_right x y q,
        mem_ball.mp hx.2, mem_ball.mp hy.2]).subset fun x hx ↦ ?_
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion₂.mpr ⟨q, hq, hx.1, hxq⟩

theorem countable_net (k : ℤ) : (T.net k).Countable := by
  refine (countable_iUnion fun n : ℕ ↦ (T.finite_net_inter_ball k 0 n).countable).mono fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact mem_iUnion.mpr ⟨n, hx, by simpa using hn⟩

/-- Level-$(k+1)$ children of $x$. -/
def children (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x' ∈ T.net (k + 1) | T.parent k x' = x}

theorem finite_children (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) : (T.children k x).Finite :=
  (T.finite_net_inter_ball (k + 1) x (christScale k)).subset
    fun x' ⟨h1, h2⟩ ↦ ⟨h1, mem_ball.mpr (h2 ▸ T.dist_parent_lt k x' h1)⟩

/-- Closed Christ cube $R_k(x)$. -/
def cube (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  closure (⋃ n : ℕ, {z ∈ T.net (k + n) | T.anc k n z = x})

/-- Same-scale exterior of `cube k x`. -/
def cubeExt (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  ⋃ x' ∈ T.net k \ {x}, T.cube k x'

/-- Relative boundary strip of `cube k x`. -/
def cubeBdry (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y ∈ T.cube k x | ∃ w ∈ T.cubeExt k x, dist y w < t * christScale k}

theorem measurableSet_cube (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) : MeasurableSet (T.cube k x) :=
  isClosed_closure.measurableSet

theorem cube_subset_set (hE : IsClosed E) (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) :
    T.cube k x ⊆ E :=
  closure_minimal (iUnion_subset fun n _ h ↦ T.net_subset (k + n) h.1) hE

theorem cube_subset_ball (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) :
    T.cube k x ⊆ ball x (2 * christScale k) :=
  (closure_minimal (iUnion_subset fun _ _ h ↦ mem_closedBall.mpr <|
    h.2 ▸ T.dist_anc_le_const h.1) isClosed_closedBall).trans <|
    closedBall_subset_ball (by linarith [christScale_pos k])

private lemma cube_mono_anc {k : ℤ} {n : ℕ} {x z : EuclideanSpace ℝ (Fin m)}
    (hanc : T.anc k n z = x) : T.cube (k + n) z ⊆ T.cube k x :=
  closure_mono <| iUnion_subset fun j _ h ↦
    mem_iUnion.mpr ⟨n + j, by rw [show k + (n + j : ℕ) = (k + n) + j by omega]; exact h.1,
      by rw [T.anc_add, h.2, hanc]⟩

private lemma exists_cube_mem {k : ℤ} {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ E) :
    ∃ c ∈ T.net k, dist c y < (31 / 15 : ℝ) * christScale k ∧ y ∈ T.cube k c := by
  let S := T.net k ∩ ball y ((31 / 15 : ℝ) * christScale k)
  have hc : IsClosed (⋃ c ∈ S, T.cube k c) :=
    (T.finite_net_inter_ball _ _ _).isClosed_biUnion fun _ _ ↦ isClosed_closure
  suffices y ∈ ⋃ c ∈ S, T.cube k c by
    obtain ⟨c, ⟨h1, h2⟩, h3⟩ := mem_iUnion₂.mp this; exact ⟨c, h1, mem_ball.mp h2, h3⟩
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (christScale_pos k))
    (by norm_num : (16 : ℝ)⁻¹ < 1)
  obtain ⟨z, hz, hdz⟩ := T.net_cover (k + n) y hy
  refine ⟨z, mem_iUnion₂.mpr ⟨T.anc k n z, ⟨T.anc_mem hz, mem_ball.mpr <| by
    linarith [dist_comm (T.anc k n z) y, dist_triangle y z (T.anc k n z),
      T.dist_anc_le_const hz, christScale_anti (by omega : k ≤ k + n)]⟩,
    subset_closure (mem_iUnion.mpr ⟨n, hz, rfl⟩)⟩, hdz.trans ?_⟩
  rw [christScale_add_nat]
  exact (lt_div_iff₀' (christScale_pos k)).mp hn

theorem iUnion_cube_eq (hE : IsClosed E) (k : ℤ) : (⋃ x ∈ T.net k, T.cube k x) = E :=
  Subset.antisymm (iUnion₂_subset fun x _ ↦ T.cube_subset_set hE k x) fun _ hy ↦
    let ⟨c, hc, _, hyc⟩ := T.exists_cube_mem (k := k) hy; mem_iUnion₂.mpr ⟨c, hc, hyc⟩

theorem cube_eq_biUnion_desc {k : ℤ} (n : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ T.net k) :
    T.cube k x = ⋃ z ∈ {z ∈ T.net (k + n) | T.anc k n z = x}, T.cube (k + n) z := by
  have hch {j w} (hw : w ∈ T.net j) :
      T.cube j w ⊆ ⋃ w' ∈ T.children j w, T.cube (j + 1) w' := by
    refine closure_minimal (iUnion_subset fun i z ⟨hz, ha⟩ ↦ ?_)
      ((T.finite_children j w).isClosed_biUnion fun _ _ ↦ isClosed_closure)
    cases i with
    | zero =>
      rw [anc_zero] at ha; subst ha
      obtain ⟨c, hc, hd, hzc⟩ := T.exists_cube_mem (k := j + 1) (T.net_subset j hw)
      exact mem_iUnion₂.mpr ⟨c, ⟨hc, T.parent_eq_of_dist_lt j c z hc hw
        (by linarith [christScale_succ j, christScale_pos j])⟩, hzc⟩
    | succ i =>
      rw [show j + (i + 1 : ℕ) = (j + 1) + i by omega] at hz
      exact mem_iUnion₂.mpr ⟨T.anc (j + 1) i z, ⟨T.anc_mem hz, T.anc_succ_left j i z ▸ ha⟩,
        subset_closure (mem_iUnion.mpr ⟨i, hz, rfl⟩)⟩
  refine Subset.antisymm ?_ (iUnion₂_subset fun _ h ↦ T.cube_mono_anc h.2)
  induction n with
  | zero => exact fun y hy ↦ by simpa [hx] using hy
  | succ n ih =>
    refine ih.trans (iUnion₂_subset fun w ⟨hw, hwa⟩ ↦
      (hch hw).trans (iUnion₂_subset fun z ⟨hz, hzp⟩ ↦ ?_))
    rw [show k + (n + 1 : ℕ) = (k + n) + 1 by omega]
    exact subset_biUnion_of_mem (u := fun z' ↦ T.cube (k + n + 1) z')
      ⟨hz, by rw [anc_succ, hzp, hwa]⟩

theorem not_mem_cubeExt_of_dist_lt {k : ℤ} {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ T.net k)
    (hdist : dist y x < christScale k / 4) : y ∉ T.cubeExt k x := fun hy ↦ by
  obtain ⟨x', ⟨hx', hne⟩, hy'⟩ := mem_iUnion₂.mp hy
  obtain ⟨z, hz_desc, hdyz⟩ := Metric.mem_closure_iff.mp hy' _ (sub_pos.mpr hdist)
  obtain ⟨n, hz, hanc⟩ := mem_iUnion.mp hz_desc
  cases n with
  | zero =>
    rw [anc_zero] at hanc
    linarith [hanc ▸ T.net_separated k x' x hx' hx hne, dist_triangle_left z x y, christScale_pos k]
  | succ n =>
    rw [show k + (n + 1 : ℕ) = (k + 1) + n by omega] at hz
    exact hne (hanc ▸ (T.anc_succ_left k n z).trans (T.parent_eq_of_dist_lt k _ x (T.anc_mem hz) hx
      (by linarith [dist_triangle_left (T.anc (k + 1) n z) x z, dist_triangle_left z x y,
        T.dist_anc_le_const hz, christScale_succ k, christScale_pos k])))

theorem ball_inter_subset_cube (hE : IsClosed E) {k : ℤ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ T.net k) :
    E ∩ ball x (christScale k / 4) ⊆ T.cube k x := fun y ⟨hyE, hyb⟩ ↦ by
  obtain ⟨x', hx', hy'⟩ := mem_iUnion₂.mp (T.iUnion_cube_eq hE k ▸ hyE)
  exact by_cases (fun h : x' = x ↦ h ▸ hy') fun h ↦
    (T.not_mem_cubeExt_of_dist_lt hx (mem_ball.mp hyb) (mem_iUnion₂.mpr ⟨x', ⟨hx', h⟩, hy'⟩)).elim

section ADRProperties

variable {d : ℕ} {C : ℝ}

theorem measure_cube_bounds (hE : IsADRegularSetWith d C E) {k : ℤ}
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ T.net k)
    (hscale : ENNReal.ofReal (2 * christScale k) ≤ ediam E) :
    ENNReal.ofReal (C⁻¹ * (christScale k / 4) ^ d) ≤ μH[d] (T.cube k x) ∧
      μH[d] (T.cube k x) ≤ ENNReal.ofReal (C * (2 * christScale k) ^ d) := by
  have hk := christScale_pos k
  exact ⟨(hE.lower_bound (T.net_subset k hx) (by positivity)
      ((ENNReal.ofReal_le_ofReal (by linarith)).trans hscale)).trans
      (measure_mono (T.ball_inter_subset_cube hE.isClosed hx)),
    (measure_mono (subset_inter (T.cube_subset_set hE.isClosed k x)
      (T.cube_subset_ball k x))).trans (hE.upper_bound (T.net_subset k hx) (by positivity) hscale)⟩

theorem card_children_le (hE : IsADRegularSetWith d C E) {k : ℤ}
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ T.net k)
    (hscale : ENNReal.ofReal (2 * christScale k) ≤ ediam E) :
    ((T.finite_children k x).toFinset.card : ℝ) ≤ C ^ 2 * (33 : ℝ) ^ d := by
  have hk := christScale_pos k
  have hm {s} (h : s ∈ (T.finite_children k x).toFinset) :=
    (T.finite_children k x).mem_toFinset.mp h
  have h := card_separated_inter_ball_le hE (T.net_subset k hx) hk (christScale_pos (k + 1))
    ((ENNReal.ofReal_le_ofReal (by rw [christScale_succ]; linarith)).trans hscale)
    (fun s hs ↦ ⟨T.net_subset _ (hm hs).1,
      mem_ball.mpr ((hm hs).2 ▸ T.dist_parent_lt k s (hm hs).1)⟩)
    (fun s₁ h1 s₂ h2 ↦ T.net_separated _ s₁ s₂ (hm h1).1 (hm h2).1)
  rwa [show (christScale k + christScale (k + 1) / 2) / (christScale (k + 1) / 2) = 33 by
    rw [christScale_succ]; field_simp; ring] at h

theorem exists_boundary_scale (hE : IsADRegularSetWith d C E) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∀ (k : ℤ) (x : EuclideanSpace ℝ (Fin m)), x ∈ T.net k →
        ENNReal.ofReal (10 * christScale k) ≤ ediam E →
        μH[d] (T.cubeBdry k x τ) ≤ ENNReal.ofReal ε * μH[d] (T.cube k x) := by
  have hC := hE.pos_constant
  let K := C ^ 2 * (48 : ℝ) ^ d
  have hK : 0 < K := by positivity
  let q := K / (1 + K)
  have hq0 : 0 ≤ q := by positivity
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε
    ((div_lt_one (by positivity)).mpr (by linarith) : q < 1)
  refine ⟨((16 : ℝ)⁻¹) ^ (2 * r), by positivity, pow_le_one₀ (by norm_num) (by norm_num),
    fun k x hx hscale ↦ ?_⟩
  have hpow (j : ℕ) : μH[d] (T.cubeBdry k x (((16 : ℝ)⁻¹) ^ (2 * j))) ≤
      ENNReal.ofReal (q ^ j) * μH[d] (T.cube k x) := by
    induction j with
    | zero => simpa using measure_mono (s := T.cubeBdry k x 1) fun _ h ↦ h.1
    | succ j ih =>
      set n := 2 * j + 1
      set s := christScale (k + n) with hs_def
      have hs : 0 < s := christScale_pos _
      have hwB : ((16 : ℝ)⁻¹) ^ (2 * j) * christScale k = 16 * s := by
        rw [hs_def, christScale_add_nat, pow_succ]; ring
      have hwA : ((16 : ℝ)⁻¹) ^ (2 * (j + 1)) * christScale k = s / 16 := by
        rw [hs_def, christScale_add_nat, mul_add, pow_add, pow_succ]; ring
      let A := T.cubeBdry k x (((16 : ℝ)⁻¹) ^ (2 * (j + 1)))
      let B := T.cubeBdry k x (((16 : ℝ)⁻¹) ^ (2 * j))
      let Zs := {z ∈ T.net (k + n) | T.anc k n z = x ∧ (T.cube (k + n) z ∩ A).Nonempty}
      have hZf : Zs.Finite :=
        (T.finite_net_inter_ball (k + n) x (2 * christScale k)).subset fun z ⟨h1, h2, _⟩ ↦
          ⟨h1, mem_ball.mpr <| by linarith [h2 ▸ T.dist_anc_le_const h1, christScale_pos k]⟩
      obtain ⟨Z', hZ'sub, hZ'sep, hZ'cov⟩ :=
        exists_maximal_separated_net Zs (by positivity : 0 < 4 * s)
      have hZ'f := hZf.subset hZ'sub
      let F := hZ'f.toFinset
      have hFm {z} (hz : z ∈ F) := hZ'f.mem_toFinset.mp hz
      have h6d : ENNReal.ofReal (6 * s) ≤ ediam E :=
        (ENNReal.ofReal_le_ofReal (by linarith [christScale_anti (by omega : k ≤ k + n)])).trans
          hscale
      have hsd : μH[d] A ≤ ENNReal.ofReal K * μH[d] (B \ A) := by
        refine (measure_mono ?_).trans
          ((measure_biUnion_finset_le F fun z ↦ E ∩ ball z (6 * s)).trans ?_)
        · intro y hy
          obtain ⟨z₀, ⟨hzn, ha⟩, hyz⟩ := mem_iUnion₂.mp (T.cube_eq_biUnion_desc n hx ▸ hy.1)
          obtain ⟨z, hz', hdz⟩ := hZ'cov z₀ ⟨hzn, ha, y, hyz, hy⟩
          exact mem_iUnion₂.mpr ⟨z, hZ'f.mem_toFinset.mpr hz',
            T.cube_subset_set hE.isClosed k x hy.1, mem_ball.mpr <| by
              linarith [dist_triangle y z₀ z, mem_ball.mp (T.cube_subset_ball _ z₀ hyz)]⟩
        · refine (Finset.sum_le_sum (g := fun z ↦ ENNReal.ofReal K * μH[d] (E ∩ ball z (s / 8)))
            fun z hz ↦ ?_).trans ?_
          · have hzE := T.net_subset _ (hZ'sub (hFm hz)).1
            refine (hE.upper_bound hzE (by positivity) h6d).trans ?_
            rw [show C * (6 * s) ^ d = K * (C⁻¹ * (s / 8) ^ d) by
              dsimp [K]; rw [mul_mul_mul_comm, ← mul_pow, show (48 : ℝ) * (s / 8) = 6 * s by ring,
                sq, mul_inv_cancel_right₀ hC.ne'], ENNReal.ofReal_mul hK.le]
            gcongr
            exact hE.lower_bound hzE (by positivity)
              ((ENNReal.ofReal_le_ofReal (by linarith)).trans h6d)
          · rw [← Finset.mul_sum]
            gcongr
            refine sum_measure_inter_ball_le hE
              (fun z₁ h1 z₂ h2 hne ↦ by linarith [hZ'sep z₁ (hFm h1) z₂ (hFm h2) hne])
              fun z hz y ⟨hyE, hyb⟩ ↦ ?_
            obtain ⟨hzn, ha, y₀, hy₀, _, w₀, hw₀, hdw₀⟩ := hZ'sub (hFm hz)
            have hyc := T.ball_inter_subset_cube hE.isClosed hzn
              ⟨hyE, ball_subset_ball (by linarith) hyb⟩
            refine ⟨⟨T.cube_mono_anc ha hyc, w₀, hw₀, by
              linarith [dist_triangle y z w₀, dist_triangle_left z w₀ y₀,
                mem_ball.mp (T.cube_subset_ball _ z hyc),
                mem_ball.mp (T.cube_subset_ball _ z hy₀)]⟩, fun ⟨_, w, hw, hdw⟩ ↦ ?_⟩
            obtain ⟨x', ⟨hx', hne⟩, hwx'⟩ := mem_iUnion₂.mp hw
            obtain ⟨z', ⟨hz', hza⟩, hwz'⟩ := mem_iUnion₂.mp (T.cube_eq_biUnion_desc n hx' ▸ hwx')
            exact T.not_mem_cubeExt_of_dist_lt hzn
              (by linarith [dist_triangle_left w z y, mem_ball.mp hyb])
              (mem_iUnion₂.mpr ⟨z', ⟨hz', fun h1 ↦ hne (show x' = x by
                rw [← hza, show z' = z from h1, ha])⟩, hwz'⟩)
      have hadd : μH[d] (B \ A) + μH[d] A = μH[d] B := by
        rw [← measure_union disjoint_sdiff_self_left (by
            rw [show A = T.cube k x ∩ ⋃ w ∈ T.cubeExt k x, ball w (s / 16) by
              ext; rw [← hwA]; simp [A, cubeBdry]]
            exact (T.measurableSet_cube k x).inter
              (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet),
          sdiff_union_of_subset
            (show A ⊆ B from fun _ h ↦ ⟨h.1, let ⟨w, hw, hd⟩ := h.2; ⟨w, hw, by linarith⟩⟩)]
      refine (?_ : μH[d] A ≤ ENNReal.ofReal q * μH[d] B).trans <| by
        rw [pow_succ', ENNReal.ofReal_mul hq0, mul_assoc]; gcongr
      rw [← ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (1 + K))
        (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (by linarith), show (1 + K) * q = K by dsimp [q]; field_simp,
        ENNReal.ofReal_add zero_le_one hK.le, ENNReal.ofReal_one, add_mul, one_mul, ← hadd, mul_add]
      gcongr
  exact (hpow r).trans (by gcongr)

/-- Union of pairwise overlaps at scales $\ge k_0$. -/
def overlapSet (k₀ : ℤ) : Set (EuclideanSpace ℝ (Fin m)) :=
  ⋃ n : ℕ, ⋃ x ∈ T.net (k₀ + n), ⋃ x' ∈ T.net (k₀ + n) \ {x},
    T.cube (k₀ + n) x ∩ T.cube (k₀ + n) x'

theorem measure_overlapSet_eq_zero (hE : IsADRegularSetWith d C E) {k₀ : ℤ}
    (hscale : ENNReal.ofReal (10 * christScale k₀) ≤ ediam E) :
    μH[d] (T.overlapSet k₀) = 0 := by
  refine measure_iUnion_null fun n ↦
    (measure_biUnion_null_iff (T.countable_net (k₀ + n))).mpr fun x hx ↦
    (measure_biUnion_null_iff ((T.countable_net (k₀ + n)).mono sdiff_subset)).mpr
      fun x' hx' ↦ le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  have hC := hE.pos_constant
  have hk := christScale_pos (k₀ + n)
  have hsn : ENNReal.ofReal (10 * christScale (k₀ + n)) ≤ ediam E :=
    (ENNReal.ofReal_le_ofReal (by linarith [christScale_anti (by omega : k₀ ≤ k₀ + n)])).trans
      hscale
  set M := C * (2 * christScale (k₀ + n)) ^ d
  have hM : 0 < M := by positivity
  obtain ⟨τ, hτ, _, hbd⟩ := T.exists_boundary_scale hE (by positivity : 0 < (ε : ℝ) / M)
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal, ← div_mul_cancel₀ (ε : ℝ) hM.ne',
    ENNReal.ofReal_mul (by positivity)]
  refine (measure_mono ?_).trans ((hbd _ x hx hsn).trans ?_)
  · exact fun y ⟨h1, h2⟩ ↦ ⟨h1, y, mem_iUnion₂.mpr ⟨x', hx', h2⟩, by rw [dist_self]; positivity⟩
  · gcongr
    exact (T.measure_cube_bounds hE hx ((ENNReal.ofReal_le_ofReal (by linarith)).trans hsn)).2

end ADRProperties

end DyadicCubeTree

end MeasureTheory
