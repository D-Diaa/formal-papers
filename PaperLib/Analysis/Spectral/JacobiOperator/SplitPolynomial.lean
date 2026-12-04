module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

/-!
# Split Real Polynomials and Floquet Spectral Bands

Derivative nonvanishing on `|P(x)| < 2`, critical-value lower bounds `2 ≤ |P(c)|`, and the
`IsBand` characterization of Floquet spectral bands for real polynomials $P \in \mathbb{R}[X]$
such that $P - c$ splits over $\mathbb{R}$ for every $c \in [-2, 2]$.

## Main declarations

- `JacobiOperator.derivative_eval_ne_zero_of_abs_eval_lt_two`,
  `JacobiOperator.critical_abs_eval_ge_two`.
- `JacobiOperator.IsBand`, `JacobiOperator.isBand_def`, `JacobiOperator.isBand_iff`,
  `JacobiOperator.IsBand.abs_eval_lt_two_of_mem_Ioo`,
  `JacobiOperator.IsBand.abs_eval_endpoints`.
- `JacobiOperator.two_le_rootMultiplicity_of_deriv_eq_zero`,
  `JacobiOperator.rootMultiplicity_eq_one_of_deriv_ne_zero`,
  `JacobiOperator.strictMonoOrAntiOn_of_deriv_ne_zero`,
  `JacobiOperator.abs_eval_ge_of_splits`, `JacobiOperator.isBand_endpoints_eq`.
-/

public section

noncomputable section

namespace JacobiOperator

/-- If `F ≠ 0` vanishes at `x` together with its derivative, `2 ≤ F.rootMultiplicity x`. -/
lemma two_le_rootMultiplicity_of_deriv_eq_zero {F : Polynomial ℝ} (hF : F ≠ 0) {x : ℝ}
    (hx : F.eval x = 0) (hx' : F.derivative.eval x = 0) : 2 ≤ F.rootMultiplicity x := by
  obtain ⟨H, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hx
  have hH0 : H.eval x = 0 := by
    have hderiv : Polynomial.eval x ((Polynomial.X - Polynomial.C x) * H).derivative = 0 := hx'
    rw [Polynomial.derivative_mul] at hderiv
    simp only [Polynomial.eval_add, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hderiv
    exact hderiv
  obtain ⟨K, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hH0
  exact (Polynomial.le_rootMultiplicity_iff hF).mpr ⟨K, by ring⟩

private lemma continuousOn_ne_zero_const_sign_of_convex {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ContinuousOn f s) (hne : ∀ x ∈ s, f x ≠ 0) :
    (∀ x ∈ s, 0 < f x) ∨ (∀ x ∈ s, f x < 0) := by
  have hpos_of : ∀ {g : ℝ → ℝ}, ContinuousOn g s → (∀ x ∈ s, g x ≠ 0) →
      (∃ m ∈ s, 0 < g m) → ∀ x ∈ s, 0 < g x := fun {g} hg hgn ⟨m, hm, hgm⟩ x hx ↦ by
    by_contra hx_np; have hgx : g x < 0 := lt_of_le_of_ne (not_lt.mp hx_np) (hgn x hx)
    rcases le_total x m with hxm | hmx
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hxm (hg.mono (hs.ordConnected.out hx hm))
        ⟨hgx.le, hgm.le⟩; exact hgn z (hs.ordConnected.out hx hm hz) hz0
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hmx (hg.mono (hs.ordConnected.out hm hx))
        ⟨hgx.le, hgm.le⟩; exact hgn z (hs.ordConnected.out hm hx hz) hz0
  by_cases hne_s : s.Nonempty
  · obtain ⟨m, hm⟩ := hne_s
    rcases lt_or_gt_of_ne (hne m hm) with hm_neg | hm_pos
    · right; intro x hx
      have hpos := hpos_of hf.neg (fun y hy ↦ neg_ne_zero.mpr (hne y hy))
        ⟨m, hm, neg_pos.mpr hm_neg⟩ x hx
      rw [Pi.neg_apply] at hpos; linarith
    · exact Or.inl (hpos_of hf hne ⟨m, hm, hm_pos⟩)
  · left; intro x hx; exact absurd ⟨x, hx⟩ hne_s

/-- A real polynomial whose derivative never vanishes on `(a, b)` is strictly monotone or
strictly antitone on `[a, b]`. -/
lemma strictMonoOrAntiOn_of_deriv_ne_zero {P : Polynomial ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.Ioo a b, P.derivative.eval x ≠ 0) :
    StrictMonoOn P.eval (Set.Icc a b) ∨ StrictAntiOn P.eval (Set.Icc a b) := by
  rcases continuousOn_ne_zero_const_sign_of_convex (convex_Ioo a b)
      P.derivative.continuousOn hderiv with hpos | hneg
  · left; refine strictMonoOn_of_deriv_pos (convex_Icc a b) P.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [P.deriv]; exact hpos x hx
  · right; refine strictAntiOn_of_deriv_neg (convex_Icc a b) P.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [P.deriv]; exact hneg x hx

private lemma exists_sep_radius (S T : Finset ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ S, ∀ u ∈ T, u ≠ r → 2 * ε < |u - r| := by
  classical
  let D := (S ×ˢ T).filter fun p ↦ p.2 ≠ p.1
  by_cases hD : D.Nonempty
  · let d := D.inf' hD fun p ↦ |p.2 - p.1|
    have hd : 0 < d := (Finset.lt_inf'_iff hD).mpr fun p hp ↦
      abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    refine ⟨d / 3, by linarith, fun r hr u hu hur ↦ ?_⟩
    have hmem : (r, u) ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hu⟩, hur⟩
    have hle : d ≤ |(r, u).2 - (r, u).1| := Finset.inf'_le (fun p : ℝ × ℝ ↦ |p.2 - p.1|) hmem
    dsimp at hle; linarith
  · refine ⟨1, zero_lt_one, fun r hr u hu hur ↦ ?_⟩
    exact absurd ⟨(r, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hu⟩, hur⟩⟩ hD

/-- Lower bound on `|F.eval x|` for a split real polynomial `F` outside an `ε`-neighborhood
of all its roots. -/
lemma abs_eval_ge_of_splits {F : Polynomial ℝ} (hF : F.Splits) {ε : ℝ} (hε : 0 ≤ ε)
    {x : ℝ} (hx : ∀ r ∈ F.roots, ε ≤ |x - r|) :
    |F.leadingCoeff| * ε ^ F.roots.card ≤ |F.eval x| := by
  rw [hF.eval_eq_prod_roots, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hgen : ∀ s : Multiset ℝ, (∀ r ∈ s, ε ≤ |x - r|) → ε ^ s.card ≤ |(s.map (x - ·)).prod| := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons r t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', abs_mul]
      exact mul_le_mul (hs r (Multiset.mem_cons_self r t))
        (ih fun r' hr' ↦ hs r' (Multiset.mem_cons_of_mem hr')) (by positivity) (abs_nonneg _)
  exact hgen F.roots hx

/-- A simple root (`g.eval y = 0` and `g'.eval y ≠ 0`) has `rootMultiplicity` equal to `1`. -/
lemma rootMultiplicity_eq_one_of_deriv_ne_zero {g : Polynomial ℝ} (hg : g ≠ 0) {y : ℝ}
    (hy : g.eval y = 0) (hy' : g.derivative.eval y ≠ 0) : g.rootMultiplicity y = 1 := by
  have h1 : 1 ≤ g.rootMultiplicity y := (Polynomial.rootMultiplicity_pos hg).mpr hy
  have hlt : g.rootMultiplicity y < 2 := by
    by_contra hge
    obtain ⟨K, rfl⟩ := (Polynomial.le_rootMultiplicity_iff hg).mp (not_lt.mp hge)
    have hderiv : Polynomial.eval y ((Polynomial.X - Polynomial.C y) ^ 2 * K).derivative = 0 := by
      rw [Polynomial.derivative_mul]
      simp [Polynomial.derivative_pow]
    exact hy' hderiv
  omega

private lemma card_roots_sub_C_filter_Ioo_le_one {F : Polynomial ℝ} {η a b : ℝ}
    (hg : F - Polynomial.C η ≠ 0) (hderiv : ∀ y ∈ Set.Ioo a b, F.derivative.eval y ≠ 0) :
    ((F - Polynomial.C η).roots.filter (· ∈ Set.Ioo a b)).card ≤ 1 := by
  classical
  let g := F - Polynomial.C η; let f := g.roots.filter (· ∈ Set.Ioo a b)
  have hF_m := strictMonoOrAntiOn_of_deriv_ne_zero hderiv
  have hinj : Set.InjOn g.eval (Set.Ioo a b) := fun x hx y hy hxy ↦ by
    have hFxy : F.eval x = F.eval y := by
      have h1 : g.eval x = F.eval x - η := by simp [g]
      have h2 : g.eval y = F.eval y - η := by simp [g]
      linarith
    rcases hF_m with hm | ha
    · exact hm.injOn (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hFxy
    · exact ha.injOn (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hFxy
  by_cases hf : f.toFinset.Nonempty
  · have hsub : f.toFinset.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      have hx' := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx)
      have hy' := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hy)
      exact hinj hx'.2 hy'.2 (((Polynomial.mem_roots hg).mp hx'.1).trans
        ((Polynomial.mem_roots hg).mp hy'.1).symm)
    have hcard_eq : f.card = f.toFinset.card := by
      rw [← Multiset.toFinset_sum_count_eq f, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy' := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hy)
      rw [Multiset.count_filter_of_pos hy'.2, Polynomial.count_roots,
        rootMultiplicity_eq_one_of_deriv_ne_zero hg ((Polynomial.mem_roots hg).mp hy'.1)
          (by simpa [g] using hderiv y hy'.2)]
    exact hcard_eq ▸ hsub
  · rw [Finset.not_nonempty_iff_eq_empty, Multiset.toFinset_eq_empty] at hf
    change f.card ≤ 1; rw [hf]; simp

private lemma card_roots_filter_mono_sub {g : Polynomial ℝ} {p q : ℝ → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ y ∈ g.roots, p y → q y) :
    (g.roots.filter p).card ≤ (g.roots.filter q).card := by
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun y ↦ ?_)
  simp only [Multiset.count_filter]
  by_cases hy : y ∈ g.roots
  · by_cases hpy : p y <;> simp [hpy, (h y hy ·)]
  · simp [Multiset.count_eq_zero.mpr hy]

private lemma card_roots_near_root_le {F : Polynomial ℝ} (hF_ne : F ≠ 0) {r ε η : ℝ} (hε : 0 < ε)
    (hη_ne : η ≠ 0) (hg_ne : F - Polynomial.C η ≠ 0) (hr : F.eval r = 0)
    (hderiv : ∀ y ∈ Set.Ioo (r - ε) (r + ε), y ≠ r → F.derivative.eval y ≠ 0) :
    ((F - Polynomial.C η).roots.filter (· ∈ Set.Ioo (r - ε) (r + ε))).card ≤
      F.rootMultiplicity r := by
  classical
  let g := F - Polynomial.C η
  by_cases hm1 : F.rootMultiplicity r = 1
  · rw [hm1]
    refine card_roots_sub_C_filter_Ioo_le_one hg_ne fun y hy hdy ↦ ?_
    by_cases hyr : y = r
    · subst hyr; have h2 := two_le_rootMultiplicity_of_deriv_eq_zero hF_ne hr hdy; omega
    · exact hderiv y hy hyr hdy
  · have h2 : 2 ≤ F.rootMultiplicity r := by
      have h1 := (Polynomial.rootMultiplicity_pos hF_ne).mpr hr; omega
    have hnot_r : r ∉ g.roots := fun hmr ↦ by
      have hgr := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hg_ne).mp hmr)
      rw [Polynomial.eval_sub, hr, Polynomial.eval_C, zero_sub, neg_eq_zero] at hgr
      exact hη_ne hgr
    have hsub_add : (g.roots.filter (· ∈ Set.Ioo (r - ε) (r + ε))).card ≤
        (g.roots.filter (· ∈ Set.Ioo (r - ε) r)).card +
          (g.roots.filter (· ∈ Set.Ioo r (r + ε))).card := by
      rw [← Multiset.card_add]
      refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun y ↦ ?_)
      simp only [Multiset.count_add, Multiset.count_filter]
      by_cases hyr : y = r
      · subst hyr; simp [Multiset.count_eq_zero.mpr hnot_r]
      · rcases lt_or_gt_of_ne hyr with hlt | hgt <;> by_cases hy1 : y ∈ Set.Ioo (r - ε) (r + ε)
        · simp [hy1, show y ∈ Set.Ioo (r - ε) r from ⟨hy1.1, hlt⟩,
            show y ∉ Set.Ioo r (r + ε) from fun h ↦ absurd hlt (not_lt.mpr h.1.le)]
        · simp [hy1]
        · simp [hy1, show y ∈ Set.Ioo r (r + ε) from ⟨hgt, hy1.2⟩,
            show y ∉ Set.Ioo (r - ε) r from fun h ↦ absurd hgt (not_lt.mpr h.2.le)]
        · simp [hy1]
    have hL := card_roots_sub_C_filter_Ioo_le_one hg_ne
      (fun y hy ↦ hderiv y ⟨hy.1, hy.2.trans (by linarith)⟩ hy.2.ne)
    have hR := card_roots_sub_C_filter_Ioo_le_one hg_ne
      (fun y hy ↦ hderiv y ⟨(by linarith : r - ε < r).trans hy.1, hy.2⟩ hy.1.ne')
    have hsub_add' : ((F - Polynomial.C η).roots.filter (· ∈ Set.Ioo (r - ε) (r + ε))).card ≤
        ((F - Polynomial.C η).roots.filter (· ∈ Set.Ioo (r - ε) r)).card +
          ((F - Polynomial.C η).roots.filter (· ∈ Set.Ioo r (r + ε))).card := hsub_add
    omega

/-- For any real polynomial $P$ of positive degree such that $P - c$ splits over $\mathbb{R}$
for all $c \in [-2, 2]$, if $|P(x_0)| < 2$ then $P'(x_0) \ne 0$. -/
theorem derivative_eval_ne_zero_of_abs_eval_lt_two {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits) {x₀ : ℝ}
    (hx₀ : |P.eval x₀| < 2) : P.derivative.eval x₀ ≠ 0 := by
  classical
  intro hderiv0
  let c₀ : ℝ := P.eval x₀; let F : Polynomial ℝ := P - Polynomial.C c₀
  have hF_deg : F.natDegree = P.natDegree := Polynomial.natDegree_sub_C
  have hF_ne : F ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hF_deg ▸ hq)
  have hF_deriv_ne : F.derivative ≠ 0 := fun hd ↦ by
    have h0 := Polynomial.derivative_eq_zero.mp hd; have : 1 ≤ F.natDegree := hF_deg ▸ hq; omega
  have hF_split : F.Splits := hsplit c₀ (Set.mem_Icc.mpr (abs_le.mp hx₀.le))
  have hx₀_root : F.eval x₀ = 0 := by simp [F, c₀]
  have hm₀ : 2 ≤ F.rootMultiplicity x₀ :=
    two_le_rootMultiplicity_of_deriv_eq_zero hF_ne hx₀_root (by simpa [F] using hderiv0)
  let m₀ : ℕ := F.rootMultiplicity x₀
  obtain ⟨G, hFG, hG_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF_ne x₀
  have hG_eval : G.eval x₀ ≠ 0 := fun h0 ↦ hG_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  let S : Finset ℝ := F.roots.toFinset
  have hx₀_mem : x₀ ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF_ne).mpr hx₀_root)
  obtain ⟨ε, hε, hsep⟩ := exists_sep_radius S (S ∪ F.derivative.roots.toFinset)
  have hIoo_disj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ →
      Disjoint (Set.Ioo (r₁ - ε) (r₁ + ε)) (Set.Ioo (r₂ - ε) (r₂ + ε)) := fun r₁ hr₁ r₂ hr₂ hne ↦
    Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      have hdist := hsep r₁ hr₁ r₂ (Finset.mem_union_left _ hr₂) hne.symm
      have h1 : |y - r₁| < ε := abs_sub_lt_iff.mpr ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩
      have h2 : |y - r₂| < ε := abs_sub_lt_iff.mpr ⟨by linarith [hy₂.2], by linarith [hy₂.1]⟩
      have htri : |r₂ - r₁| ≤ |r₂ - y| + |y - r₁| := abs_sub_le r₂ y r₁
      rw [abs_sub_comm r₂ y] at htri; linarith
  have hF_deriv_Ioo : ∀ r ∈ S, ∀ y ∈ Set.Ioo (r - ε) (r + ε), y ≠ r →
      F.derivative.eval y ≠ 0 := fun r hr y hy hyr hdy ↦ by
    have hdist := hsep r hr y (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF_deriv_ne).mpr hdy))) hyr
    have hlt : |y - r| < ε := abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩; linarith
  have hG_ne_Ioo : ∀ y ∈ Set.Ioo (x₀ - ε) (x₀ + ε), G.eval y ≠ 0 := fun y hy hGy ↦ by
    have hyS : y ∈ S := Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hF_ne).mpr (by rw [hFG]; simp [hGy]))
    have hdist := hsep x₀ hx₀_mem y (Finset.mem_union_left _ hyS) (fun heq ↦ hG_eval (heq ▸ hGy))
    have hlt : |y - x₀| < ε := abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩; linarith
  have hG_sign := continuousOn_ne_zero_const_sign_of_convex (convex_Ioo (x₀ - ε) (x₀ + ε))
    G.continuousOn hG_ne_Ioo
  let δ : ℝ := min (|F.leadingCoeff| * ε ^ F.roots.card / 2) ((2 - |c₀|) / 2)
  have hlc_pos : 0 < |F.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hF_ne)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  let η : ℝ := if Even m₀ then (if 0 < G.eval x₀ then -δ else δ) else δ
  have hη_ne : η ≠ 0 := by dsimp [η]; split_ifs <;> linarith
  have hη_abs : |η| = δ := by dsimp [η]; split_ifs <;> simp [abs_of_pos hδ_pos]
  have hcη : c₀ + η ∈ Set.Icc (-2) 2 := by
    rw [Set.mem_Icc, ← abs_le]
    calc |c₀ + η| ≤ |c₀| + |η| := abs_add_le c₀ η
      _ = |c₀| + δ := by rw [hη_abs]
      _ ≤ |c₀| + (2 - |c₀|) / 2 := by gcongr; exact min_le_right _ _
      _ ≤ 2 := by linarith [hx₀.le]
  let g : Polynomial ℝ := P - Polynomial.C (c₀ + η)
  have hg_eq : g = F - Polynomial.C η := by dsimp [g, F]; rw [Polynomial.C_add]; ring
  have hg_split : g.Splits := hsplit (c₀ + η) hcη
  have hg_deg : g.natDegree = P.natDegree := Polynomial.natDegree_sub_C
  have hg_ne : g ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hg_deg ▸ hq)
  have hg_ne' : F - Polynomial.C η ≠ 0 := hg_eq ▸ hg_ne
  have hg_roots_in : ∀ y ∈ g.roots, ∃ r ∈ S, y ∈ Set.Ioo (r - ε) (r + ε) := fun y hy ↦ by
    have hFy : F.eval y = η := by
      have hgy := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hg_ne).mp hy)
      rw [hg_eq, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hgy; exact hgy
    by_contra hnot; push Not at hnot
    have hge : ∀ r ∈ F.roots, ε ≤ |y - r| := fun r hr ↦ by
      rcases (not_and_or.mp ((Set.mem_Ioo).not.mp (hnot r (Multiset.mem_toFinset.mpr hr))))
        with hle | hge
      · exact le_trans (by linarith [not_lt.mp hle]) (neg_le_abs _)
      · exact le_trans (by linarith [not_lt.mp hge]) (le_abs_self _)
    have hbound := abs_eval_ge_of_splits hF_split hε.le hge
    rw [hFy, hη_abs] at hbound
    have hpos_pow : 0 < |F.leadingCoeff| * ε ^ F.roots.card := by positivity
    linarith [min_le_left (|F.leadingCoeff| * ε ^ F.roots.card / 2) ((2 - |c₀|) / 2)]
  have hg_card_le : ∀ r ∈ S,
      (g.roots.filter (· ∈ Set.Ioo (r - ε) (r + ε))).card ≤ F.rootMultiplicity r := fun r hr ↦ by
    rw [hg_eq]; exact card_roots_near_root_le hF_ne hε hη_ne hg_ne'
      ((Polynomial.mem_roots hF_ne).mp (Multiset.mem_toFinset.mp hr)) (hF_deriv_Ioo r hr)
  have hg_card_x₀ :
      (g.roots.filter (· ∈ Set.Ioo (x₀ - ε) (x₀ + ε))).card < F.rootMultiplicity x₀ := by
    have hx₀_Ioo : x₀ ∈ Set.Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith, by linarith⟩
    by_cases heven : Even m₀
    · have hη_eq : η = if 0 < G.eval x₀ then -δ else δ := by simp [η, heven]
      have hzero : g.roots.filter (· ∈ Set.Ioo (x₀ - ε) (x₀ + ε)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro y hy hyIoo
        have hFy : F.eval y = η := by
          have hgy := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hg_ne).mp hy)
          rw [hg_eq, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hgy; exact hgy
        have hF_prod : F.eval y = (y - x₀) ^ m₀ * G.eval y := by conv_lhs => rw [hFG]; simp [m₀]
        have hpow_nonneg : 0 ≤ (y - x₀) ^ m₀ := heven.pow_nonneg (y - x₀)
        rcases hG_sign with hGpos | hGneg
        · have hη_neg : η < 0 := by simp [hη_eq, hGpos x₀ hx₀_Ioo, hδ_pos]
          linarith [mul_nonneg hpow_nonneg (hGpos y hyIoo).le]
        · have hη_pos : 0 < η := by simp [hη_eq, (hGneg x₀ hx₀_Ioo).not_gt, hδ_pos]
          linarith [mul_nonpos_of_nonneg_of_nonpos hpow_nonneg (hGneg y hyIoo).le]
      rw [hzero, Multiset.card_zero]; omega
    · have hodd : Odd m₀ := Nat.not_even_iff_odd.mp heven
      have hm₃ : 3 ≤ m₀ := by obtain ⟨k, hk⟩ := hodd; omega
      have hη_eq : η = δ := by simp [η, heven]
      have hx₀_not : g.eval x₀ ≠ 0 := by simp [hg_eq, hη_eq, hx₀_root, hδ_pos.ne']
      have hsub_le_one : ∀ {u v : ℝ} (hsub : Set.Ioo u v ⊆ Set.Ioo (x₀ - ε) (x₀ + ε))
          (hx₀_out : x₀ ∉ Set.Ioo u v)
          (hbad : ∀ y ∈ Set.Ioo (x₀ - ε) (x₀ + ε), y ∉ Set.Ioo u v → g.eval y ≠ 0),
          (g.roots.filter (· ∈ Set.Ioo (x₀ - ε) (x₀ + ε))).card ≤ 1 := by
        intro u v hsub _ hbad
        refine le_trans (card_roots_filter_mono_sub (q := (· ∈ Set.Ioo u v))
            fun y hy hyIoo ↦ ?_) ?_
        · by_contra hy_not; exact hbad y hyIoo hy_not ((Polynomial.mem_roots hg_ne).mp hy)
        · rw [hg_eq]; refine card_roots_sub_C_filter_Ioo_le_one hg_ne' fun y hy ↦ ?_
          exact hF_deriv_Ioo x₀ hx₀_mem y (hsub hy) (fun heq ↦ ‹x₀ ∉ Set.Ioo u v› (heq ▸ hy))
      rcases hG_sign with hGpos | hGneg
      · have hR := hsub_le_one (u := x₀) (v := x₀ + ε)
            (fun y hy ↦ ⟨(by linarith : x₀ - ε < x₀).trans hy.1, hy.2⟩) (fun h ↦ lt_irrefl _ h.1)
            fun y hy hyR hgy ↦ by
          have hFy : F.eval y = δ := by
            rw [hg_eq, hη_eq, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hgy; exact hgy
          rcases lt_trichotomy y x₀ with hlt | rfl | hgt
          · have hF_prod : F.eval y = (y - x₀) ^ m₀ * G.eval y := by
              conv_lhs => rw [hFG]; simp [m₀]
            linarith [mul_neg_of_neg_of_pos (hodd.pow_neg_iff.mpr (sub_neg.mpr hlt)) (hGpos y hy)]
          · exact hx₀_not hgy
          · exact hyR ⟨hgt, hy.2⟩
        omega
      · have hL := hsub_le_one (u := x₀ - ε) (v := x₀)
            (fun y hy ↦ ⟨hy.1, hy.2.trans (by linarith)⟩) (fun h ↦ lt_irrefl _ h.2)
            fun y hy hyL hgy ↦ by
          have hFy : F.eval y = δ := by
            rw [hg_eq, hη_eq, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hgy; exact hgy
          rcases lt_trichotomy y x₀ with hlt | rfl | hgt
          · exact hyL ⟨hy.1, hlt⟩
          · exact hx₀_not hgy
          · have hF_prod : F.eval y = (y - x₀) ^ m₀ * G.eval y := by
              conv_lhs => rw [hFG]; simp [m₀]
            linarith [mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hgt) m₀) (hGneg y hy)]
        omega
  have hsum_card : g.roots.card =
      ∑ r ∈ S, (g.roots.filter (· ∈ Set.Ioo (r - ε) (r + ε))).card := by
    have heq_bind : g.roots =
        Multiset.bind S.val (fun r ↦ g.roots.filter (· ∈ Set.Ioo (r - ε) (r + ε))) := by
      ext y; rw [Multiset.count_bind]
      by_cases hy : y ∈ g.roots
      · obtain ⟨r₀, hr₀, hyr₀⟩ := hg_roots_in y hy
        change Multiset.count y g.roots =
          ∑ r ∈ S, Multiset.count y (g.roots.filter (· ∈ Set.Ioo (r - ε) (r + ε)))
        rw [Finset.sum_eq_single r₀]
        · rw [Multiset.count_filter_of_pos hyr₀]
        · intro r hr hrr₀
          have hnot_in : y ∉ Set.Ioo (r - ε) (r + ε) := fun h ↦
            Set.disjoint_left.mp (hIoo_disj r hr r₀ hr₀ hrr₀) h hyr₀
          rw [Multiset.count_filter, ite_eq_right_iff]; intro h; exact absurd h hnot_in
        · intro hnot; exact absurd hr₀ hnot
      · have hc0 : g.roots.count y = 0 := Multiset.count_eq_zero.mpr hy
        rw [hc0]; symm
        change (∑ r ∈ S, Multiset.count y (g.roots.filter (· ∈ Set.Ioo (r - ε) (r + ε)))) = 0
        exact Finset.sum_eq_zero fun r _ ↦ by rw [Multiset.count_filter]; split_ifs <;> simp [hc0]
    conv_lhs => rw [heq_bind]
    rw [Multiset.card_bind]; rfl
  have hlt_total : g.roots.card < F.roots.card := by
    rw [hsum_card, ← Multiset.toFinset_sum_count_eq F.roots]; simp_rw [Polynomial.count_roots]
    exact Finset.sum_lt_sum hg_card_le ⟨x₀, hx₀_mem, hg_card_x₀⟩
  have hlt_deg : g.natDegree < F.natDegree := by
    rw [hg_split.natDegree_eq_card_roots, hF_split.natDegree_eq_card_roots]; exact hlt_total
  omega

/-- At every critical point $c$ of $P$ (where $P'(c) = 0$), $|P(c)| \ge 2$. -/
theorem critical_abs_eval_ge_two {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits) {c : ℝ}
    (hc : P.derivative.eval c = 0) : 2 ≤ |P.eval c| := by
  by_contra hlt
  exact derivative_eval_ne_zero_of_abs_eval_lt_two hq hsplit (not_le.mp hlt) hc

/-- A closed interval $I = [\alpha, \beta]$ ($\alpha < \beta$) is a **Floquet spectral band** of
$P \in \mathbb{R}[X]$ if $P$ is strictly monotone or strictly antitone on $I$ and maps $I$ onto
$[-2, 2]$. -/
def IsBand (P : Polynomial ℝ) (I : Set ℝ) : Prop :=
  ∃ α β : ℝ, α < β ∧ I = Set.Icc α β ∧
    (StrictMonoOn P.eval I ∨ StrictAntiOn P.eval I) ∧ P.eval '' I = Set.Icc (-2) 2

/-- Definitional equality for `IsBand`. -/
lemma isBand_def (P : Polynomial ℝ) (I : Set ℝ) : IsBand P I = (∃ α β : ℝ, α < β ∧ I = Set.Icc α β ∧
    (StrictMonoOn P.eval I ∨ StrictAntiOn P.eval I) ∧ P.eval '' I = Set.Icc (-2) 2) := by rfl

/-- Characterization of `IsBand P I`. -/
@[simp, grind =] lemma isBand_iff (P : Polynomial ℝ) (I : Set ℝ) :
    IsBand P I ↔ ∃ α β : ℝ, α < β ∧ I = Set.Icc α β ∧
      (StrictMonoOn P.eval I ∨ StrictAntiOn P.eval I) ∧ P.eval '' I = Set.Icc (-2) 2 := by rfl

/-- Uniqueness of endpoints for a nondegenerate closed interval `[α, β] = [α', β']`. -/
lemma isBand_endpoints_eq {α β α' β' : ℝ} (hlt : α' < β')
    (hI : Set.Icc α β = Set.Icc α' β') : α = α' ∧ β = β' := by
  have hne : (Set.Icc α β).Nonempty := hI ▸ ⟨α', Set.left_mem_Icc.mpr hlt.le⟩
  obtain ⟨z, hz⟩ := hne
  have h1 := csInf_Icc (hz.1.trans hz.2)
  have h2 := csSup_Icc (hz.1.trans hz.2)
  rw [hI, csInf_Icc hlt.le] at h1
  rw [hI, csSup_Icc hlt.le] at h2
  exact ⟨h1.symm, h2.symm⟩

/-- On a band `Set.Icc α β` of `P`, every interior point $x \in (\alpha, \beta)$ satisfies
$|P(x)| < 2$. -/
theorem IsBand.abs_eval_lt_two_of_mem_Ioo {P : Polynomial ℝ} {α β : ℝ}
    (hband : IsBand P (Set.Icc α β)) {x : ℝ} (hx : x ∈ Set.Ioo α β) : |P.eval x| < 2 := by
  rcases hband with ⟨α', β', hlt, hI, hmono, himg⟩
  obtain ⟨rfl, rfl⟩ := isBand_endpoints_eq hlt hI
  have hα_mem : P.eval α ∈ Set.Icc (-2) 2 := by rw [← himg]; exact ⟨α, ⟨le_rfl, hlt.le⟩, rfl⟩
  have hβ_mem : P.eval β ∈ Set.Icc (-2) 2 := by rw [← himg]; exact ⟨β, ⟨hlt.le, le_rfl⟩, rfl⟩
  rcases hmono with hm | ha
  · exact abs_lt.mpr ⟨lt_of_le_of_lt hα_mem.1
      (hm ⟨le_rfl, hlt.le⟩ (Set.Ioo_subset_Icc_self hx) hx.1),
      lt_of_lt_of_le (hm (Set.Ioo_subset_Icc_self hx) ⟨hlt.le, le_rfl⟩ hx.2) hβ_mem.2⟩
  · exact abs_lt.mpr ⟨lt_of_le_of_lt hβ_mem.1
      (ha (Set.Ioo_subset_Icc_self hx) ⟨hlt.le, le_rfl⟩ hx.2),
      lt_of_lt_of_le (ha ⟨le_rfl, hlt.le⟩ (Set.Ioo_subset_Icc_self hx) hx.1) hα_mem.2⟩

/-- On a band `Set.Icc α β` of `P`, the endpoints satisfy $|P(\alpha)| = |P(\beta)| = 2$ and
$P(\alpha) \ne P(\beta)$. -/
theorem IsBand.abs_eval_endpoints {P : Polynomial ℝ} {α β : ℝ} (hband : IsBand P (Set.Icc α β)) :
    |P.eval α| = 2 ∧ |P.eval β| = 2 ∧ P.eval α ≠ P.eval β := by
  rcases hband with ⟨α', β', hlt, hI, hmono, himg⟩
  obtain ⟨rfl, rfl⟩ := isBand_endpoints_eq hlt hI
  have hsub : Set.Icc (-2) 2 ⊆ P.eval '' Set.Icc α β := himg.symm.subset
  obtain ⟨xneg, hxneg, hxneg_eq⟩ := hsub (show (-2 : ℝ) ∈ Set.Icc (-2) 2 by norm_num)
  obtain ⟨xpos, hxpos, hxpos_eq⟩ := hsub (show (2 : ℝ) ∈ Set.Icc (-2) 2 by norm_num)
  have hα_mem : P.eval α ∈ Set.Icc (-2) 2 := by rw [← himg]; exact ⟨α, ⟨le_rfl, hlt.le⟩, rfl⟩
  have hβ_mem : P.eval β ∈ Set.Icc (-2) 2 := by rw [← himg]; exact ⟨β, ⟨hlt.le, le_rfl⟩, rfl⟩
  rcases hmono with hm | ha
  · have hα_eq : P.eval α = -2 := le_antisymm ((lt_or_eq_of_le hxneg.1).elim
      (fun h ↦ (hm ⟨le_rfl, hlt.le⟩ hxneg h).le.trans_eq hxneg_eq) (· ▸ hxneg_eq.le)) hα_mem.1
    have hβ_eq : P.eval β = 2 := le_antisymm hβ_mem.2 ((lt_or_eq_of_le hxpos.2).elim
      (fun h ↦ hxpos_eq.ge.trans (hm hxpos ⟨hlt.le, le_rfl⟩ h).le) (· ▸ hxpos_eq.ge))
    rw [hα_eq, hβ_eq]; norm_num
  · have hα_eq : P.eval α = 2 := le_antisymm hα_mem.2 ((lt_or_eq_of_le hxpos.1).elim
      (fun h ↦ hxpos_eq.ge.trans (ha ⟨le_rfl, hlt.le⟩ hxpos h).le) (· ▸ hxpos_eq.ge))
    have hβ_eq : P.eval β = -2 := le_antisymm ((lt_or_eq_of_le hxneg.2).elim
      (fun h ↦ (ha hxneg ⟨hlt.le, le_rfl⟩ h).le.trans_eq hxneg_eq) (· ▸ hxneg_eq.le)) hβ_mem.1
    rw [hα_eq, hβ_eq]; norm_num


end JacobiOperator
