module

public import Mathlib.Topology.Instances.Rat

import Mathlib.Data.Rat.Encodable

/-!
# Strict-Contraction Order Automorphisms of Countable Dense Subsets of ℝ

This module proves by a Cantor back-and-forth recursion that every countable dense subset
$D \subseteq \mathbb{R}$ admits an order automorphism $e : \↥D \simeqo \↥D$ that strictly
contracts all nonzero pairwise distances, $\mathrm{dist}(e(x), e(y)) < \mathrm{dist}(x, y)$ for
all $x \neq y$ in $\↥D$.

1. **One-step back-and-forth extensions**: Given a finite subset $s \subseteq \↥D$ and a map
   $f : \↥D \to \↥D$ that is strictly monotone and strictly distance-contracting on $s$, any new
   domain point $z \in \↥D$ (`Real.exists_forth_strictContraction_of_dense`) or target value
   $w \in \↥D$ (`Real.exists_back_strictContraction_of_dense`) can be accommodated on
   $\mathrm{insert}(z, s)$ by choosing a witness in a nonempty open interval of $D$.
2. **Countable dense subsets and rational specialization**: Alternating the forth and back
   extensions along an enumeration $\mathbb{N} \simeq \↥D$ produces a global strictly
   distance-contracting order automorphism
   (`Real.exists_strictContraction_orderIso_of_countable_dense`), specializing in particular to
   $\mathbb{Q}$ (`Real.exists_strictContraction_orderIso_rat`).
3. **Sharpness of density**: The countable non-dense subset $\mathbb{Z} \subseteq \mathbb{R}$
   admits no strictly distance-contracting order automorphism
   (`Real.not_exists_strictContraction_orderIso_range_int`).

## Main declarations

* `Real.exists_forth_strictContraction_of_dense`: one-step domain extension of a finite strictly
  distance-contracting strictly monotone map on a dense subset $D \subseteq \mathbb{R}$.
* `Real.exists_back_strictContraction_of_dense`: one-step range extension of a finite strictly
  distance-contracting strictly monotone map on a dense subset $D \subseteq \mathbb{R}$.
* `Real.exists_strictContraction_orderIso_of_countable_dense`: every countable dense subset
  $D \subseteq \mathbb{R}$ admits a strictly distance-contracting order automorphism
  $\↥D \simeqo \↥D$.
* `Real.exists_strictContraction_orderIso_rat`: $\mathbb{Q}$ admits a strictly distance-contracting
  order automorphism $\mathbb{Q} \simeqo \mathbb{Q}$.
* `Real.not_exists_strictContraction_orderIso_range_int`: the range of $\mathbb{Z}$ in $\mathbb{R}$
  admits no strictly distance-contracting order automorphism, witnessing sharpness of `Dense D`.
-/

@[expose] public section

namespace Real

section Helpers

private lemma exists_mem_Ioo_of_dense {D : Set ℝ} (hd : Dense D) {a b : ℝ} (hab : a < b) :
    ∃ w : ↥D, a < (w : ℝ) ∧ (w : ℝ) < b := by
  obtain ⟨x, hxIoo, hxD⟩ := hd.inter_open_nonempty (Set.Ioo a b) isOpen_Ioo
    (Set.nonempty_Ioo.mpr hab)
  exact ⟨⟨x, hxD⟩, hxIoo.1, hxIoo.2⟩

private lemma infinite_subtype_of_dense {D : Set ℝ} (hd : Dense D) : Infinite ↥D := by
  have hex : ∀ n : ℕ, ∃ w : ↥D, (n : ℝ) < (w : ℝ) ∧ (w : ℝ) < (n : ℝ) + 1 :=
    fun n ↦ exists_mem_Ioo_of_dense hd (lt_add_one (n : ℝ))
  choose g hg using hex
  refine Infinite.of_injective g fun m n hmn ↦ ?_
  have hm := hg m
  have hn := hg n
  have hval : (g m : ℝ) = (g n : ℝ) := congrArg Subtype.val hmn
  have hlt1 : (m : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlt2 : (n : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hmn1 : m < n + 1 := Nat.cast_lt.mp hlt1
  have hnm1 : n < m + 1 := Nat.cast_lt.mp hlt2
  omega

private lemma exists_mem_between_finsets {D : Set ℝ} (hd : Dense D)
    (LB UB : Finset ℝ) (hlt : ∀ l ∈ LB, ∀ u ∈ UB, l < u) :
    ∃ z : ↥D, (∀ l ∈ LB, l < (z : ℝ)) ∧ (∀ u ∈ UB, (z : ℝ) < u) := by
  by_cases hLB : LB.Nonempty
  · by_cases hUB : UB.Nonempty
    · have hmax_lt_min : LB.max' hLB < UB.min' hUB :=
        hlt _ (LB.max'_mem hLB) _ (UB.min'_mem hUB)
      obtain ⟨z, hz1, hz2⟩ := exists_mem_Ioo_of_dense hd hmax_lt_min
      exact ⟨z, fun l hl ↦ (LB.le_max' l hl).trans_lt hz1,
        fun u hu ↦ hz2.trans_le (UB.min'_le u hu)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hUB
      obtain ⟨z, hz1, _⟩ := exists_mem_Ioo_of_dense hd (lt_add_one (LB.max' hLB))
      exact ⟨z, fun l hl ↦ (LB.le_max' l hl).trans_lt hz1,
        fun u hu ↦ False.elim (by simp [hUB] at hu)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hLB
    by_cases hUB : UB.Nonempty
    · obtain ⟨z, _, hz2⟩ := exists_mem_Ioo_of_dense hd (sub_one_lt (UB.min' hUB))
      exact ⟨z, fun l hl ↦ False.elim (by simp [hLB] at hl),
        fun u hu ↦ hz2.trans_le (UB.min'_le u hu)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hUB
      obtain ⟨z, _, _⟩ := exists_mem_Ioo_of_dense hd zero_lt_one
      exact ⟨z, fun l hl ↦ False.elim (by simp [hLB] at hl),
        fun u hu ↦ False.elim (by simp [hUB] at hu)⟩

private lemma subtype_dist_of_lt {D : Set ℝ} {x y : ↥D} (hxy : x < y) :
    dist x y = (y : ℝ) - (x : ℝ) := by
  have hlt : (x : ℝ) < (y : ℝ) := hxy
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]

private lemma sub_lt_sub_of_lt {D : Set ℝ} {s : Finset ↥D} {f : ↥D → ↥D}
    (hmono : StrictMonoOn f s)
    (hdist : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → dist (f x) (f y) < dist x y)
    {x y : ↥D} (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) :
    (f y : ℝ) - (f x : ℝ) < (y : ℝ) - (x : ℝ) := by
  have hfx : f x < f y := hmono hx hy hxy
  have hd := hdist hx hy (ne_of_lt hxy)
  rwa [subtype_dist_of_lt hfx, subtype_dist_of_lt hxy] at hd

private lemma dist_lt_of_strictMonoOn_of_sub_lt {D : Set ℝ} {t : Finset ↥D} {g : ↥D → ↥D}
    (hmono : StrictMonoOn g t)
    (hsub : ∀ ⦃x⦄, x ∈ t → ∀ ⦃y⦄, y ∈ t → x < y →
      (g y : ℝ) - (g x : ℝ) < (y : ℝ) - (x : ℝ))
    ⦃x⦄ (hx : x ∈ t) ⦃y⦄ (hy : y ∈ t) (hne : x ≠ y) :
    dist (g x) (g y) < dist x y := by
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · rw [subtype_dist_of_lt (hmono hx hy hxy), subtype_dist_of_lt hxy]
    exact hsub hx hy hxy
  · rw [dist_comm (g x) (g y), dist_comm x y,
      subtype_dist_of_lt (hmono hy hx hyx), subtype_dist_of_lt hyx]
    exact hsub hy hx hyx

private lemma update_strictContraction_of_bounds {D : Set ℝ} [DecidableEq ↥D]
    {s : Finset ↥D} {f : ↥D → ↥D}
    (hmono : StrictMonoOn f s)
    (hdist : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → dist (f x) (f y) < dist x y)
    {z w : ↥D} (hz : z ∉ s)
    (hleft : ∀ x ∈ s, x < z →
      (f x : ℝ) < (w : ℝ) ∧ (w : ℝ) - (f x : ℝ) < (z : ℝ) - (x : ℝ))
    (hright : ∀ y ∈ s, z < y →
      (w : ℝ) < (f y : ℝ) ∧ (f y : ℝ) - (w : ℝ) < (y : ℝ) - (z : ℝ)) :
    (∀ x ∈ s, Function.update f z w x = f x) ∧
    Function.update f z w z = w ∧
    StrictMonoOn (Function.update f z w) (insert z s : Finset ↥D) ∧
    (∀ ⦃x⦄, x ∈ insert z s → ∀ ⦃y⦄, y ∈ insert z s → x ≠ y →
      dist (Function.update f z w x) (Function.update f z w y) < dist x y) := by
  have hagree : ∀ x ∈ s, Function.update f z w x = f x := fun x hx ↦
    Function.update_of_ne (ne_of_mem_of_not_mem hx hz) w f
  have hself : Function.update f z w z = w := Function.update_self z w f
  have hmono' : StrictMonoOn (Function.update f z w) (insert z s : Finset ↥D) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd hxy (lt_irrefl _)
    · rw [hself, hagree y hy]
      exact (hright y hy hxy).1
    · rw [hagree x hx, hself]
      exact (hleft x hx hxy).1
    · rw [hagree x hx, hagree y hy]
      exact hmono hx hy hxy
  have hsub' : ∀ ⦃x⦄, x ∈ insert z s → ∀ ⦃y⦄, y ∈ insert z s → x < y →
      (Function.update f z w y : ℝ) - (Function.update f z w x : ℝ) < (y : ℝ) - (x : ℝ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd hxy (lt_irrefl _)
    · rw [hself, hagree y hy]
      exact (hright y hy hxy).2
    · rw [hagree x hx, hself]
      exact (hleft x hx hxy).2
    · rw [hagree x hx, hagree y hy]
      exact sub_lt_sub_of_lt hmono hdist hx hy hxy
  exact ⟨hagree, hself, hmono', dist_lt_of_strictMonoOn_of_sub_lt hmono' hsub'⟩

end Helpers

/-- One-step forth extension for finite strictly distance-contracting strictly monotone maps on a
dense subset $D \subseteq \mathbb{R}$: given a finite subset $s \subseteq \↥D$, a map
$f : \↥D \to \↥D$ that is strictly monotone and strictly distance-contracting on $s$, and any point
$z \in \↥D$, there exists $f' : \↥D \to \↥D$ agreeing with $f$ on $s$ that is strictly monotone and
strictly distance-contracting on $\mathrm{insert}(z, s)$. -/
theorem exists_forth_strictContraction_of_dense {D : Set ℝ} (hd : Dense D)
    (s : Finset ↥D) (f : ↥D → ↥D)
    (hmono : StrictMonoOn f s)
    (hdist : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → dist (f x) (f y) < dist x y)
    (z : ↥D) :
    ∃ f' : ↥D → ↥D,
      (∀ x ∈ s, f' x = f x) ∧
      StrictMonoOn f' (insert z s : Finset ↥D) ∧
      ∀ ⦃x⦄, x ∈ insert z s → ∀ ⦃y⦄, y ∈ insert z s → x ≠ y →
        dist (f' x) (f' y) < dist x y := by
  classical
  by_cases hz : z ∈ s
  · refine ⟨f, fun _ _ ↦ rfl, ?_, ?_⟩
    · simpa only [Finset.insert_eq_of_mem hz] using hmono
    · simpa only [Finset.insert_eq_of_mem hz] using hdist
  · let Lset : Finset ↥D := s.filter (· < z)
    let Rset : Finset ↥D := s.filter (z < ·)
    let LB : Finset ℝ :=
      Lset.image (fun x ↦ (f x : ℝ)) ∪
        Rset.image (fun y ↦ (f y : ℝ) + ((z : ℝ) - (y : ℝ)))
    let UB : Finset ℝ :=
      Lset.image (fun x ↦ (f x : ℝ) + ((z : ℝ) - (x : ℝ))) ∪
        Rset.image (fun y ↦ (f y : ℝ))
    have hLB_UB : ∀ l ∈ LB, ∀ u ∈ UB, l < u := by
      intro l hl u hu
      simp only [LB, UB, Lset, Rset, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        at hl hu
      rcases hl with ⟨x, ⟨hx, hxz⟩, rfl⟩ | ⟨y, ⟨hy, hzy⟩, rfl⟩ <;>
        rcases hu with ⟨x', ⟨hx', hx'z⟩, rfl⟩ | ⟨y', ⟨hy', hzy'⟩, rfl⟩
      · rcases lt_trichotomy x x' with hxx' | rfl | hx'x
        · have hfx : (f x : ℝ) < (f x' : ℝ) := hmono hx hx' hxx'
          have hzx' : (x' : ℝ) < (z : ℝ) := hx'z
          linarith
        · have hxz_real : (x : ℝ) < (z : ℝ) := hxz
          linarith
        · have hsub := sub_lt_sub_of_lt hmono hdist hx' hx hx'x
          have hxz_real : (x : ℝ) < (z : ℝ) := hxz
          linarith
      · exact hmono hx hy' (hxz.trans hzy')
      · have hsub := sub_lt_sub_of_lt hmono hdist hx' hy (hx'z.trans hzy)
        linarith
      · rcases lt_trichotomy y y' with hyy' | rfl | hy'y
        · have hfy : (f y : ℝ) < (f y' : ℝ) := hmono hy hy' hyy'
          have hzy_real : (z : ℝ) < (y : ℝ) := hzy
          linarith
        · have hzy_real : (z : ℝ) < (y : ℝ) := hzy
          linarith
        · have hsub := sub_lt_sub_of_lt hmono hdist hy' hy hy'y
          have hzy'_real : (z : ℝ) < (y' : ℝ) := hzy'
          linarith
    obtain ⟨w, hwLB, hwUB⟩ := exists_mem_between_finsets hd LB UB hLB_UB
    have hleft : ∀ x ∈ s, x < z →
        (f x : ℝ) < (w : ℝ) ∧ (w : ℝ) - (f x : ℝ) < (z : ℝ) - (x : ℝ) := by
      intro x hx hxz
      have hxL : x ∈ Lset := Finset.mem_filter.mpr ⟨hx, hxz⟩
      have hl : (f x : ℝ) < (w : ℝ) :=
        hwLB _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxL))
      have hu : (w : ℝ) < (f x : ℝ) + ((z : ℝ) - (x : ℝ)) :=
        hwUB _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxL))
      exact ⟨hl, by linarith⟩
    have hright : ∀ y ∈ s, z < y →
        (w : ℝ) < (f y : ℝ) ∧ (f y : ℝ) - (w : ℝ) < (y : ℝ) - (z : ℝ) := by
      intro y hy hzy
      have hyR : y ∈ Rset := Finset.mem_filter.mpr ⟨hy, hzy⟩
      have hl : (f y : ℝ) + ((z : ℝ) - (y : ℝ)) < (w : ℝ) :=
        hwLB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyR))
      have hu : (w : ℝ) < (f y : ℝ) :=
        hwUB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyR))
      exact ⟨hu, by linarith⟩
    obtain ⟨hagree, _, hmono', hdist'⟩ :=
      update_strictContraction_of_bounds hmono hdist hz hleft hright
    exact ⟨Function.update f z w, hagree, hmono', hdist'⟩

/-- One-step back extension for finite strictly distance-contracting strictly monotone maps on a
dense subset $D \subseteq \mathbb{R}$: given a finite subset $s \subseteq \↥D$, a map
$f : \↥D \to \↥D$ that is strictly monotone and strictly distance-contracting on $s$, and any
target point $w \in \↥D$, there exist $z \in \↥D$ and $f' : \↥D \to \↥D$ agreeing with $f$ on $s$
such that $f'(z) = w$ and $f'$ is strictly monotone and strictly distance-contracting on
$\mathrm{insert}(z, s)$. -/
theorem exists_back_strictContraction_of_dense {D : Set ℝ} (hd : Dense D)
    (s : Finset ↥D) (f : ↥D → ↥D)
    (hmono : StrictMonoOn f s)
    (hdist : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → dist (f x) (f y) < dist x y)
    (w : ↥D) :
    ∃ (z : ↥D) (f' : ↥D → ↥D),
      (∀ x ∈ s, f' x = f x) ∧
      f' z = w ∧
      StrictMonoOn f' (insert z s : Finset ↥D) ∧
      ∀ ⦃x⦄, x ∈ insert z s → ∀ ⦃y⦄, y ∈ insert z s → x ≠ y →
        dist (f' x) (f' y) < dist x y := by
  classical
  by_cases hw : ∃ z ∈ s, f z = w
  · obtain ⟨z, hz, hfz⟩ := hw
    refine ⟨z, f, fun _ _ ↦ rfl, hfz, ?_, ?_⟩
    · simpa only [Finset.insert_eq_of_mem hz] using hmono
    · simpa only [Finset.insert_eq_of_mem hz] using hdist
  · push Not at hw
    let Lset : Finset ↥D := s.filter (fun x ↦ f x < w)
    let Rset : Finset ↥D := s.filter (fun y ↦ w < f y)
    let LB : Finset ℝ := Lset.image (fun x : ↥D ↦ (x : ℝ) + ((w : ℝ) - (f x : ℝ)))
    let UB : Finset ℝ := Rset.image (fun y : ↥D ↦ (y : ℝ) + ((w : ℝ) - (f y : ℝ)))
    have hLB_UB : ∀ l ∈ LB, ∀ u ∈ UB, l < u := by
      intro l hl u hu
      simp only [LB, UB, Lset, Rset, Finset.mem_image, Finset.mem_filter] at hl hu
      obtain ⟨x, ⟨hx, hfxw⟩, rfl⟩ := hl
      obtain ⟨y, ⟨hy, hwfy⟩, rfl⟩ := hu
      have hfxfy : f x < f y := hfxw.trans hwfy
      have hxy : x < y := by
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · exact hxy
        · exact False.elim (lt_irrefl _ hfxfy)
        · exact False.elim (lt_asymm hfxfy (hmono hy hx hyx))
      have hsub := sub_lt_sub_of_lt hmono hdist hx hy hxy
      linarith
    obtain ⟨z, hzLB, hzUB⟩ := exists_mem_between_finsets hd LB UB hLB_UB
    have hx_lt_z : ∀ x ∈ s, f x < w →
        x < z ∧ (w : ℝ) - (f x : ℝ) < (z : ℝ) - (x : ℝ) := by
      intro x hx hfxw
      have hxL : x ∈ Lset := Finset.mem_filter.mpr ⟨hx, hfxw⟩
      have hbound : (x : ℝ) + ((w : ℝ) - (f x : ℝ)) < (z : ℝ) :=
        hzLB _ (Finset.mem_image_of_mem _ hxL)
      have hfw_real : (f x : ℝ) < (w : ℝ) := hfxw
      have hxz_real : (x : ℝ) < (z : ℝ) := by linarith
      exact ⟨hxz_real, by linarith⟩
    have hz_lt_y : ∀ y ∈ s, w < f y →
        z < y ∧ (f y : ℝ) - (w : ℝ) < (y : ℝ) - (z : ℝ) := by
      intro y hy hwfy
      have hyR : y ∈ Rset := Finset.mem_filter.mpr ⟨hy, hwfy⟩
      have hbound : (z : ℝ) < (y : ℝ) + ((w : ℝ) - (f y : ℝ)) :=
        hzUB _ (Finset.mem_image_of_mem _ hyR)
      have hwfy_real : (w : ℝ) < (f y : ℝ) := hwfy
      have hzy_real : (z : ℝ) < (y : ℝ) := by linarith
      exact ⟨hzy_real, by linarith⟩
    have hz_not_mem : z ∉ s := by
      intro hzs
      rcases lt_or_gt_of_ne (hw z hzs) with hfzw | hwfz
      · exact lt_irrefl _ (hx_lt_z z hzs hfzw).1
      · exact lt_irrefl _ (hz_lt_y z hzs hwfz).1
    have hleft : ∀ x ∈ s, x < z →
        (f x : ℝ) < (w : ℝ) ∧ (w : ℝ) - (f x : ℝ) < (z : ℝ) - (x : ℝ) := by
      intro x hx hxz
      rcases lt_or_gt_of_ne (hw x hx) with hfxw | hwfx
      · exact ⟨hfxw, (hx_lt_z x hx hfxw).2⟩
      · exact absurd hxz (not_lt.mpr (hz_lt_y x hx hwfx).1.le)
    have hright : ∀ y ∈ s, z < y →
        (w : ℝ) < (f y : ℝ) ∧ (f y : ℝ) - (w : ℝ) < (y : ℝ) - (z : ℝ) := by
      intro y hy hzy
      rcases lt_or_gt_of_ne (hw y hy) with hfyw | hwfy
      · exact absurd hzy (not_lt.mpr (hx_lt_z y hy hfyw).1.le)
      · exact ⟨hwfy, (hz_lt_y y hy hwfy).2⟩
    obtain ⟨hagree, hself, hmono', hdist'⟩ :=
      update_strictContraction_of_bounds hmono hdist hz_not_mem hleft hright
    exact ⟨z, Function.update f z w, hagree, hself, hmono', hdist'⟩

section Chain

private structure PartialStrictContraction (D : Set ℝ) where
  dom : Finset ↥D
  toFun : ↥D → ↥D
  strictMonoOn : ∀ ⦃x⦄, x ∈ dom → ∀ ⦃y⦄, y ∈ dom → x < y → toFun x < toFun y
  dist_lt : ∀ ⦃x⦄, x ∈ dom → ∀ ⦃y⦄, y ∈ dom → x ≠ y → dist (toFun x) (toFun y) < dist x y

private def PartialStrictContraction.empty (D : Set ℝ) : PartialStrictContraction D where
  dom := ∅
  toFun := id
  strictMonoOn _ hx := False.elim (Finset.notMem_empty _ hx)
  dist_lt _ hx := False.elim (Finset.notMem_empty _ hx)

private lemma PartialStrictContraction.forth_exists {D : Set ℝ} (hd : Dense D)
    (p : PartialStrictContraction D) (z : ↥D) :
    ∃ p' : PartialStrictContraction D,
      p.dom ⊆ p'.dom ∧ z ∈ p'.dom ∧ ∀ x ∈ p.dom, p'.toFun x = p.toFun x := by
  classical
  have hmono : StrictMonoOn p.toFun p.dom := fun x hx y hy hxy ↦ p.strictMonoOn hx hy hxy
  obtain ⟨f', hagree, hmono', hdist'⟩ :=
    exists_forth_strictContraction_of_dense hd p.dom p.toFun hmono p.dist_lt z
  refine ⟨⟨insert z p.dom, f', fun x hx y hy hxy ↦ hmono' hx hy hxy, hdist'⟩,
    Finset.subset_insert z p.dom, Finset.mem_insert_self z p.dom, hagree⟩

private lemma PartialStrictContraction.back_exists {D : Set ℝ} (hd : Dense D)
    (p : PartialStrictContraction D) (w : ↥D) :
    ∃ p' : PartialStrictContraction D,
      p.dom ⊆ p'.dom ∧ (∃ z ∈ p'.dom, p'.toFun z = w) ∧
        ∀ x ∈ p.dom, p'.toFun x = p.toFun x := by
  classical
  have hmono : StrictMonoOn p.toFun p.dom := fun x hx y hy hxy ↦ p.strictMonoOn hx hy hxy
  obtain ⟨z, f', hagree, hfz, hmono', hdist'⟩ :=
    exists_back_strictContraction_of_dense hd p.dom p.toFun hmono p.dist_lt w
  refine ⟨⟨insert z p.dom, f', fun x hx y hy hxy ↦ hmono' hx hy hxy, hdist'⟩,
    Finset.subset_insert z p.dom, ⟨z, Finset.mem_insert_self z p.dom, hfz⟩, hagree⟩

private noncomputable def PartialStrictContraction.step {D : Set ℝ} (hd : Dense D)
    (u : ↥D) (p : PartialStrictContraction D) : PartialStrictContraction D :=
  let p₁ := Classical.choose (p.forth_exists hd u)
  Classical.choose (p₁.back_exists hd u)

private lemma PartialStrictContraction.step_spec {D : Set ℝ} (hd : Dense D)
    (u : ↥D) (p : PartialStrictContraction D) :
    p.dom ⊆ (p.step hd u).dom ∧
    u ∈ (p.step hd u).dom ∧
    (∃ z ∈ (p.step hd u).dom, (p.step hd u).toFun z = u) ∧
    ∀ x ∈ p.dom, (p.step hd u).toFun x = p.toFun x := by
  let p₁ := Classical.choose (p.forth_exists hd u)
  have hp₁ : p.dom ⊆ p₁.dom ∧ u ∈ p₁.dom ∧ ∀ x ∈ p.dom, p₁.toFun x = p.toFun x :=
    Classical.choose_spec (p.forth_exists hd u)
  have hp₂ : p₁.dom ⊆ (p.step hd u).dom ∧
      (∃ z ∈ (p.step hd u).dom, (p.step hd u).toFun z = u) ∧
      ∀ x ∈ p₁.dom, (p.step hd u).toFun x = p₁.toFun x :=
    Classical.choose_spec (p₁.back_exists hd u)
  refine ⟨hp₁.1.trans hp₂.1, hp₂.1 hp₁.2.1, hp₂.2.1, fun x hx ↦ ?_⟩
  rw [hp₂.2.2 x (hp₁.1 hx), hp₁.2.2 x hx]

private noncomputable def PartialStrictContraction.chain {D : Set ℝ} (hd : Dense D)
    (enum : ℕ → ↥D) : ℕ → PartialStrictContraction D
  | 0 => PartialStrictContraction.empty D
  | n + 1 => (chain hd enum n).step hd (enum n)

private lemma PartialStrictContraction.chain_dom_mono {D : Set ℝ} (hd : Dense D)
    (enum : ℕ → ↥D) {m n : ℕ} (hmn : m ≤ n) :
    (PartialStrictContraction.chain hd enum m).dom ⊆
      (PartialStrictContraction.chain hd enum n).dom := by
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih =>
    exact ih.trans (PartialStrictContraction.step_spec hd (enum k)
      (PartialStrictContraction.chain hd enum k)).1

private lemma PartialStrictContraction.chain_toFun_eq_of_le {D : Set ℝ} (hd : Dense D)
    (enum : ℕ → ↥D) {m n : ℕ} (hmn : m ≤ n) {x : ↥D}
    (hx : x ∈ (PartialStrictContraction.chain hd enum m).dom) :
    (PartialStrictContraction.chain hd enum n).toFun x =
      (PartialStrictContraction.chain hd enum m).toFun x := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hxk : x ∈ (PartialStrictContraction.chain hd enum k).dom :=
      PartialStrictContraction.chain_dom_mono hd enum hmk hx
    change ((PartialStrictContraction.chain hd enum k).step hd (enum k)).toFun x = _
    rw [(PartialStrictContraction.step_spec hd (enum k)
      (PartialStrictContraction.chain hd enum k)).2.2.2 x hxk, ih]

end Chain

/-- Every countable dense subset $D \subseteq \mathbb{R}$ admits an order automorphism
$e : \↥D \simeqo \↥D$ that strictly contracts all nonzero distances:
$\mathrm{dist}(e(x), e(y)) < \mathrm{dist}(x, y)$ for all $x \neq y$ in $\↥D$. -/
theorem exists_strictContraction_orderIso_of_countable_dense {D : Set ℝ}
    (hc : D.Countable) (hd : Dense D) :
    ∃ e : ↥D ≃o ↥D, ∀ x y : ↥D, x ≠ y → dist (e x) (e y) < dist x y := by
  have hcnt : Countable ↥D := hc.to_subtype
  have hinf : Infinite ↥D := infinite_subtype_of_dense hd
  obtain ⟨enum⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ↥D)
  let C : ℕ → PartialStrictContraction D := PartialStrictContraction.chain hd enum
  have hmem_succ : ∀ x : ↥D, x ∈ (C (enum.symm x + 1)).dom := by
    intro x
    have hstep := (PartialStrictContraction.step_spec hd (enum (enum.symm x)) (C (enum.symm x))).2.1
    simpa only [C, PartialStrictContraction.chain, Equiv.apply_symm_apply] using hstep
  let F : ↥D → ↥D := fun x ↦ (C (enum.symm x + 1)).toFun x
  have hF_eq : ∀ {n : ℕ} {x : ↥D}, x ∈ (C n).dom → F x = (C n).toFun x := by
    intro n x hx
    rcases le_total n (enum.symm x + 1) with hle | hge
    · exact PartialStrictContraction.chain_toFun_eq_of_le hd enum hle hx
    · exact (PartialStrictContraction.chain_toFun_eq_of_le hd enum hge (hmem_succ x)).symm
  have hF_mono : StrictMono F := by
    intro x y hxy
    let N : ℕ := max (enum.symm x + 1) (enum.symm y + 1)
    have hxN : x ∈ (C N).dom :=
      PartialStrictContraction.chain_dom_mono hd enum (le_max_left _ _) (hmem_succ x)
    have hyN : y ∈ (C N).dom :=
      PartialStrictContraction.chain_dom_mono hd enum (le_max_right _ _) (hmem_succ y)
    rw [hF_eq hxN, hF_eq hyN]
    exact (C N).strictMonoOn hxN hyN hxy
  have hF_dist : ∀ x y : ↥D, x ≠ y → dist (F x) (F y) < dist x y := by
    intro x y hne
    let N : ℕ := max (enum.symm x + 1) (enum.symm y + 1)
    have hxN : x ∈ (C N).dom :=
      PartialStrictContraction.chain_dom_mono hd enum (le_max_left _ _) (hmem_succ x)
    have hyN : y ∈ (C N).dom :=
      PartialStrictContraction.chain_dom_mono hd enum (le_max_right _ _) (hmem_succ y)
    rw [hF_eq hxN, hF_eq hyN]
    exact (C N).dist_lt hxN hyN hne
  have hF_surj : Function.Surjective F := by
    intro w
    obtain ⟨z, hz_mem, hz_eq⟩ :=
      (PartialStrictContraction.step_spec hd (enum (enum.symm w)) (C (enum.symm w))).2.2.1
    have hz_mem' : z ∈ (C (enum.symm w + 1)).dom := hz_mem
    refine ⟨z, ?_⟩
    rw [hF_eq hz_mem']
    simpa only [C, PartialStrictContraction.chain, Equiv.apply_symm_apply] using hz_eq
  refine ⟨hF_mono.orderIsoOfSurjective F hF_surj, fun x y hne ↦ ?_⟩
  simpa only [StrictMono.coe_orderIsoOfSurjective] using hF_dist x y hne

/-- The rational numbers $\mathbb{Q}$ admit an order automorphism
$e : \mathbb{Q} \simeqo \mathbb{Q}$ that strictly contracts all nonzero distances:
$\mathrm{dist}(e(p), e(q)) < \mathrm{dist}(p, q)$ for all $p \neq q$ in $\mathbb{Q}$. -/
theorem exists_strictContraction_orderIso_rat :
    ∃ e : ℚ ≃o ℚ, ∀ p q : ℚ, p ≠ q → dist (e p) (e q) < dist p q := by
  let D : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hc : D.Countable := Set.countable_range ((↑) : ℚ → ℝ)
  have hd : Dense D := Rat.denseRange_cast
  obtain ⟨eD, heD⟩ := exists_strictContraction_orderIso_of_countable_dense hc hd
  let ι : ℚ ≃o ↥D := (Rat.cast_strictMono (K := ℝ)).orderIso ((↑) : ℚ → ℝ)
  have hι_coe : ∀ q : ℚ, ((ι q : ↥D) : ℝ) = (q : ℝ) := fun _ ↦ rfl
  have hι_symm_coe : ∀ x : ↥D, ((ι.symm x : ℚ) : ℝ) = (x : ℝ) := by
    intro x
    rw [← hι_coe (ι.symm x), ι.apply_symm_apply x]
  refine ⟨(ι.trans eD).trans ι.symm, fun p q hpq ↦ ?_⟩
  have hne : ι p ≠ ι q := ι.injective.ne hpq
  have hlt : dist (eD (ι p)) (eD (ι q)) < dist (ι p) (ι q) := heD (ι p) (ι q) hne
  rw [← Rat.dist_cast, ← Rat.dist_cast p q]
  simp only [OrderIso.trans_apply]
  rw [hι_symm_coe (eD (ι p)), hι_symm_coe (eD (ι q))]
  simpa only [Subtype.dist_eq, hι_coe] using hlt

/-- The countable non-dense subset $\mathrm{range}(\mathbb{Z} \to \mathbb{R}) \subseteq \mathbb{R}$
admits no strictly distance-contracting order automorphism, showing that the density hypothesis
`Dense D` in `Real.exists_strictContraction_orderIso_of_countable_dense` cannot be omitted. -/
theorem not_exists_strictContraction_orderIso_range_int :
    ¬ ∃ e : ↥(Set.range ((↑) : ℤ → ℝ)) ≃o ↥(Set.range ((↑) : ℤ → ℝ)),
      ∀ x y : ↥(Set.range ((↑) : ℤ → ℝ)), x ≠ y → dist (e x) (e y) < dist x y := by
  rintro ⟨e, he⟩
  let x₀ : ↥(Set.range ((↑) : ℤ → ℝ)) := ⟨0, 0, Int.cast_zero⟩
  let x₁ : ↥(Set.range ((↑) : ℤ → ℝ)) := ⟨1, 1, Int.cast_one⟩
  have hx01 : x₀ ≠ x₁ := by
    intro h
    have hval : (0 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at hval
  have hlt : dist (e x₀) (e x₁) < dist x₀ x₁ := he x₀ x₁ hx01
  have hdist01 : dist x₀ x₁ = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    norm_num [x₀, x₁]
  obtain ⟨m, hm⟩ := (e x₀).2
  obtain ⟨n, hn⟩ := (e x₁).2
  have hmn : m ≠ n := by
    intro hEq
    apply e.injective.ne hx01
    apply Subtype.ext
    rw [← hm, ← hn, hEq]
  have h1le_int : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmn)
  have h1le : (1 : ℝ) ≤ dist (e x₀) (e x₁) := by
    rw [Subtype.dist_eq, ← hm, ← hn, Real.dist_eq]
    exact_mod_cast h1le_int
  linarith

end Real
