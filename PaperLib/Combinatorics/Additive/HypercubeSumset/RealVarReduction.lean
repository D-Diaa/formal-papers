module

public import PaperLib.Combinatorics.Additive.HypercubeSumset.RealVarBounds
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Reduction Lemmas for the Real-Variable BKMP Inequality

This module collects the structural reduction steps used in the inductive proof of
`Real.bkmp_ineq`:

1. **Quasiconvex minimization**: `Real.min_le_of_sign_change` and
   `Real.min_le_of_sign_change_Ici` show that a continuous differentiable function whose
   derivative cannot change sign from positive to negative attains its minimum on an interval
   at the endpoints.
2. **Coordinate reduction**: `Real.bkmp_reduce_to_vertices` pushes all interior variables
   `y_1, ..., y_r ∈ [0, u]` of the BKMP ratio to `{0, u}` via sign-change minimization.
3. **Symmetry, boundary, and midpoint splits**: `Real.bkmpSum_reflect`, `Real.bkmpSum_drop_first`,
   `Real.bkmpSum_mul_prod`, and `Real.bkmpSum_middle_step` handle the boundary (`x_0 = 1`),
   reflection (`x ↦ (1 - x_{r-1-i})`), and mixed-side (`x_{r-1} < 1/2 < x_0`) reductions.

## Main declarations

* `Real.bkmpSum`, `Real.bkmpSum_def`
* `Real.min_le_of_sign_change`, `Real.min_le_of_sign_change_Ici`
* `Real.bkmpSum_reflect`, `Real.bkmpSum_drop_first`, `Real.bkmpSum_mul_prod`
* `Real.bkmp_reduce_to_vertices`, `Real.bkmpSum_middle_step`
-/

@[expose] public section

namespace Real

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- The BKMP real-variable objective sum for `x : Fin r → ℝ`:
`∑ j : Fin (r + 1), (∏ i : Fin r, if i.val < j.val then x i else 1 - x i) ^ Real.bkmpExp r`. -/
noncomputable def bkmpSum (r : ℕ) (x : Fin r → ℝ) : ℝ :=
  ∑ j : Fin (r + 1),
    (∏ i : Fin r, if i.val < j.val then x i else 1 - x i) ^ bkmpExp r

/-- Definitional unfolding of `Real.bkmpSum`. -/
theorem bkmpSum_def (r : ℕ) (x : Fin r → ℝ) :
    bkmpSum r x = ∑ j : Fin (r + 1),
      (∏ i : Fin r, if i.val < j.val then x i else 1 - x i) ^ bkmpExp r :=
  rfl

/-- Endpoint minimum principle on `[a, b]`: if `f'` never changes sign from positive to negative
from right to left, then `min (f a) (f b) ≤ f x` for every `x ∈ [a, b]`. -/
theorem min_le_of_sign_change {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hsign : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, x ≤ y → 0 < f' y → 0 ≤ f' x) :
    ∀ x ∈ Set.Icc a b, min (f a) (f b) ≤ f x := by
  intro x hx
  by_contra! hlt
  have hxa : f x < f a := hlt.trans_le (min_le_left _ _)
  have hxb : f x < f b := hlt.trans_le (min_le_right _ _)
  have hax : a < x := lt_of_le_of_ne hx.1 (fun h ↦ by subst h; exact lt_irrefl _ hxa)
  have hxb_lt : x < b := lt_of_le_of_ne hx.2 (fun h ↦ by subst h; exact lt_irrefl _ hxb)
  obtain ⟨c₁, hc₁, hfc₁⟩ := exists_hasDerivAt_eq_slope f f' hax
    (hcont.mono (Set.Icc_subset_Icc_right hx.2))
    (fun z hz ↦ hderiv z ⟨hz.1, hz.2.trans hxb_lt⟩)
  obtain ⟨c₂, hc₂, hfc₂⟩ := exists_hasDerivAt_eq_slope f f' hxb_lt
    (hcont.mono (Set.Icc_subset_Icc_left hx.1))
    (fun z hz ↦ hderiv z ⟨hax.trans hz.1, hz.2⟩)
  have hc₁_neg : f' c₁ < 0 := by
    rw [hfc₁]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hc₂_pos : 0 < f' c₂ := by rw [hfc₂]; exact div_pos (by linarith) (by linarith)
  have hle := hsign c₁ ⟨hc₁.1, hc₁.2.trans hxb_lt⟩ c₂ ⟨hax.trans hc₂.1, hc₂.2⟩
    (hc₁.2.le.trans hc₂.1.le) hc₂_pos
  linarith

/-- Endpoint minimum principle on `[a, ∞)` with limit `c` at `+∞`. -/
theorem min_le_of_sign_change_Ici {f f' : ℝ → ℝ} {a c : ℝ}
    (hcont : ContinuousOn f (Set.Ici a))
    (hderiv : ∀ x ∈ Set.Ioi a, HasDerivAt f (f' x) x)
    (hlim : Filter.Tendsto f Filter.atTop (nhds c))
    (hsign : ∀ x ∈ Set.Ioi a, ∀ y ∈ Set.Ioi a, x ≤ y → 0 < f' y → 0 ≤ f' x) :
    ∀ x ∈ Set.Ici a, min (f a) c ≤ f x := by
  intro x hx
  by_contra! hlt
  have hxc : f x < c := hlt.trans_le (min_le_right _ _)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (eventually_gt_nhds hxc))
  set b := max (x + 1) M
  have hxb : x ≤ b := by linarith [le_max_left (x + 1) M]
  have hmin := min_le_of_sign_change (hx.trans hxb) (hcont.mono Set.Icc_subset_Ici_self)
    (fun z hz ↦ hderiv z hz.1) (fun u hu v hv huv hv' ↦ hsign u hu.1 v hv.1 huv hv')
    x ⟨hx, hxb⟩
  have hfb : f x < f b := hM b (le_max_right (x + 1) M)
  rcases min_le_iff.mp hmin with h1 | h2
  · linarith [hlt.trans_le (min_le_left _ _)]
  · linarith

/-- Reflection invariance of `Real.bkmpSum` under `x ↦ (1 - x (Fin.rev i))`. -/
theorem bkmpSum_reflect (r : ℕ) (x : Fin r → ℝ) :
    bkmpSum r (fun i ↦ 1 - x i.rev) = bkmpSum r x := by
  dsimp only [bkmpSum]
  refine (Equiv.sum_comp Fin.revPerm (fun j : Fin (r + 1) ↦
    (∏ i : Fin r, if i.val < j.val then 1 - x i.rev else 1 - (1 - x i.rev)) ^
      bkmpExp r)).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine (Equiv.prod_comp Fin.revPerm (fun i : Fin r ↦
    if i.val < (Fin.revPerm j).val then 1 - x i.rev else 1 - (1 - x i.rev))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : (Fin.rev i).val = r - (i.val + 1) := Fin.val_rev i
  have hj : (Fin.rev j).val = r + 1 - (j.val + 1) := Fin.val_rev j
  have hir : i.val < r := i.isLt
  have hjr : j.val ≤ r := Nat.lt_succ_iff.mp j.isLt
  change (if (Fin.rev i).val < (Fin.rev j).val then 1 - x (Fin.rev i).rev
      else 1 - (1 - x (Fin.rev i).rev)) =
    if i.val < j.val then x i else 1 - x i
  rw [Fin.rev_rev, sub_sub_cancel]
  by_cases hij : i.val < j.val
  · have hnot : ¬ (Fin.rev i).val < (Fin.rev j).val := by omega
    simp only [hij, ↓reduceIte, hnot]
  · have hlt : (Fin.rev i).val < (Fin.rev j).val := by omega
    simp only [hij, ↓reduceIte, hlt]

private lemma bkmp_push_endpoint {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    {A₀ B₀ u : ℝ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) u,
      min ((1 + A₀ * (1 + (0 : ℝ) ^ q) ^ (1 / q)) / (B₀ * (1 + (0 : ℝ) ^ p) ^ (1 / p)))
          ((1 + A₀ * (1 + u ^ q) ^ (1 / q)) / (B₀ * (1 + u ^ p) ^ (1 / p))) ≤
        (1 + A₀ * (1 + t ^ q) ^ (1 / q)) / (B₀ * (1 + t ^ p) ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let φ : ℝ → ℝ := fun t ↦
    (1 + A₀ * (1 + t ^ q) ^ (1 / q)) / (B₀ * (1 + t ^ p) ^ (1 / p))
  let ψ : ℝ → ℝ := fun t ↦
    A₀ * (1 + t ^ q) ^ (1 / q - 1) * (1 - t ^ (p - q)) - t ^ (p - q)
  let φ' : ℝ → ℝ := fun t ↦
    (1 + t ^ p) ^ (1 / p - 1) * t ^ (q - 1) * ψ t /
      (B₀ * ((1 + t ^ p) ^ (1 / p)) ^ 2)
  have hcont : ContinuousOn φ (Set.Icc 0 u) := by
    refine (continuous_const.add (continuous_const.mul ((continuous_const.add
      (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le)).rpow_const
        fun _ ↦ Or.inr (by positivity)))).continuousOn.div
      (continuous_const.mul ((continuous_const.add
        (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le)).rpow_const
          fun _ ↦ Or.inr (by positivity))).continuousOn ?_
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have h1tp : 0 < 1 + t ^ p := by positivity
    exact (mul_pos hB₀ (Real.rpow_pos_of_pos h1tp _)).ne'
  have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1q : 0 < 1 + t ^ q := by positivity
    have h1p : 0 < 1 + t ^ p := by positivity
    have htq := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := q)).const_add 1
    have htp := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := p)).const_add 1
    have hnum_d : HasDerivAt (fun s : ℝ ↦ 1 + A₀ * (1 + s ^ q) ^ (1 / q))
        (A₀ * (1 + t ^ q) ^ (1 / q - 1) * t ^ (q - 1)) t := by
      refine ((((Real.hasDerivAt_rpow_const (Or.inl h1q.ne') (p := 1 / q)).comp t
        htq).const_mul A₀).const_add 1).congr_deriv ?_
      have hqne := hq0.ne'
      field_simp
    have hden_d : HasDerivAt (fun s : ℝ ↦ B₀ * (1 + s ^ p) ^ (1 / p))
        (B₀ * (1 + t ^ p) ^ (1 / p - 1) * t ^ (p - 1)) t := by
      refine (((Real.hasDerivAt_rpow_const (Or.inl h1p.ne') (p := 1 / p)).comp t
        htp).const_mul B₀).congr_deriv ?_
      have hpne := hp0.ne'
      field_simp
    have hden_pos : 0 < B₀ * (1 + t ^ p) ^ (1 / p) :=
      mul_pos hB₀ (Real.rpow_pos_of_pos h1p _)
    refine (hnum_d.div hden_d hden_pos.ne').congr_deriv ?_
    have hden_sq : (B₀ * (1 + t ^ p) ^ (1 / p)) ^ 2 =
        B₀ * (B₀ * ((1 + t ^ p) ^ (1 / p)) ^ 2) := by ring
    have hp_eq : (1 + t ^ p) ^ (1 / p) = (1 + t ^ p) ^ (1 / p - 1) * (1 + t ^ p) := by
      rw [← Real.rpow_add_one h1p.ne']; congr 1; ring
    have hq_eq : (1 + t ^ q) ^ (1 / q) = (1 + t ^ q) ^ (1 / q - 1) * (1 + t ^ q) := by
      rw [← Real.rpow_add_one h1q.ne']; congr 1; ring
    have htpq : t ^ (p - 1) = t ^ (q - 1) * t ^ (p - q) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have htqp : t ^ q * t ^ (p - q) = t ^ p := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    rw [hden_sq]
    have hBne := hB₀.ne'
    have hnum_eq :
        A₀ * (1 + t ^ q) ^ (1 / q - 1) * t ^ (q - 1) * (B₀ * (1 + t ^ p) ^ (1 / p)) -
          (1 + A₀ * (1 + t ^ q) ^ (1 / q)) *
            (B₀ * (1 + t ^ p) ^ (1 / p - 1) * t ^ (p - 1)) =
        B₀ * ((1 + t ^ p) ^ (1 / p - 1) * t ^ (q - 1) * ψ t) := by
      rw [hp_eq, htpq]
      dsimp only [ψ]
      calc
        A₀ * (1 + t ^ q) ^ (1 / q - 1) * t ^ (q - 1) *
              (B₀ * ((1 + t ^ p) ^ (1 / p - 1) * (1 + t ^ p))) -
            (1 + A₀ * (1 + t ^ q) ^ (1 / q)) *
              (B₀ * (1 + t ^ p) ^ (1 / p - 1) * (t ^ (q - 1) * t ^ (p - q)))
            = B₀ * ((1 + t ^ p) ^ (1 / p - 1) * t ^ (q - 1) *
                (A₀ * (1 + t ^ q) ^ (1 / q - 1) * (1 + t ^ p) -
                  (1 + A₀ * (1 + t ^ q) ^ (1 / q)) * t ^ (p - q))) := by ring
        _ = B₀ * ((1 + t ^ p) ^ (1 / p - 1) * t ^ (q - 1) *
              (A₀ * (1 + t ^ q) ^ (1 / q - 1) * (1 + t ^ p - (1 + t ^ q) * t ^ (p - q)) -
                t ^ (p - q))) := by rw [hq_eq]; ring
        _ = B₀ * ((1 + t ^ p) ^ (1 / p - 1) * t ^ (q - 1) *
              (A₀ * (1 + t ^ q) ^ (1 / q - 1) * (1 - t ^ (p - q)) - t ^ (p - q))) := by
            rw [add_mul, one_mul, htqp]; ring_nf
    rw [hnum_eq]
    dsimp only [φ']
    field_simp [hBne]
  have hψ_anti : AntitoneOn ψ (Set.Ioc 0 1) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx.1
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 := hy.2
    have hq_exp : 1 / q - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hq0]; exact hq
    have hf1 : (1 + y ^ q) ^ (1 / q - 1) ≤ (1 + x ^ q) ^ (1 / q - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith [Real.rpow_le_rpow hx0.le hxy hq0.le]) hq_exp
    have hpq_pos : 0 ≤ p - q := by linarith
    have hpow_le : x ^ (p - q) ≤ y ^ (p - q) := Real.rpow_le_rpow hx0.le hxy hpq_pos
    have hf2 : 1 - y ^ (p - q) ≤ 1 - x ^ (p - q) := by linarith
    have hf2_nn : 0 ≤ 1 - y ^ (p - q) := sub_nonneg.mpr (Real.rpow_le_one hy0.le hy1 hpq_pos)
    have hf1_nn : 0 ≤ (1 + x ^ q) ^ (1 / q - 1) := by positivity
    have hprod : (1 + y ^ q) ^ (1 / q - 1) * (1 - y ^ (p - q)) ≤
        (1 + x ^ q) ^ (1 / q - 1) * (1 - x ^ (p - q)) :=
      mul_le_mul hf1 hf2 hf2_nn hf1_nn
    dsimp only [ψ]
    nlinarith [hA₀]
  have hsign : ∀ x ∈ Set.Ioo 0 u, ∀ y ∈ Set.Ioo 0 u, x ≤ y → 0 < φ' y → 0 ≤ φ' x := by
    intro x hx y hy hxy hφy
    have hfac_pos : ∀ t, 0 < t →
        0 < (1 + t ^ p) ^ (1 / p - 1) * t ^ (q - 1) / (B₀ * ((1 + t ^ p) ^ (1 / p)) ^ 2) :=
      fun t ht ↦ by positivity
    have hφ_eq : ∀ t, φ' t =
        ((1 + t ^ p) ^ (1 / p - 1) * t ^ (q - 1) / (B₀ * ((1 + t ^ p) ^ (1 / p)) ^ 2)) *
          ψ t := fun t ↦ by dsimp only [φ']; ring
    rw [hφ_eq y] at hφy
    have hψy : 0 < ψ y := (mul_pos_iff_of_pos_left (hfac_pos y hy.1)).mp hφy
    have hψx : 0 ≤ ψ x := hψy.le.trans (hψ_anti ⟨hx.1, hx.2.le.trans hu1⟩
      ⟨hy.1, hy.2.le.trans hu1⟩ hxy)
    rw [hφ_eq x]
    exact mul_nonneg (hfac_pos x hx.1).le hψx
  exact min_le_of_sign_change hu0.le hcont hderiv hsign

/-- Vertex reduction for the `x 0 ≤ 1 / 2` step: any `w : Fin r → ℝ` in `[0, u]` can be
pushed coordinatewise to `{0, u}` without increasing the BKMP ratio. -/
theorem bkmp_reduce_to_vertices {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (w : Fin r → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) u) :
    ∃ s : ℕ, s ≤ r ∧
      (1 + u * (1 + u ^ pExp r) ^ ((s : ℝ) / pExp r)) /
          (1 + u ^ pExp (r + 1)) ^ (((s : ℝ) + 1) / pExp (r + 1)) ≤
        (1 + u * ∏ i : Fin r, (1 + w i ^ pExp r) ^ (1 / pExp r)) /
          ((1 + u ^ pExp (r + 1)) ^ (1 / pExp (r + 1)) *
            ∏ i : Fin r, (1 + w i ^ pExp (r + 1)) ^ (1 / pExp (r + 1))) := by
  set p := pExp (r + 1); set q := pExp r
  have hp0 : 0 < p := pExp_pos (by omega)
  have hq0 : 0 < q := pExp_pos hr
  have hq1 : 1 ≤ q := by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · dsimp only [q]; rw [pExp_one]
    · exact (one_lt_pExp hr2).le
  have hqp : q < p := pExp_strictMono hr
  let F : (Fin r → ℝ) → ℝ := fun z ↦
    (1 + u * ∏ i : Fin r, (1 + z i ^ q) ^ (1 / q)) /
      ((1 + u ^ p) ^ (1 / p) * ∏ i : Fin r, (1 + z i ^ p) ^ (1 / p))
  have hstep : ∀ (k : ℕ) (hk : k ≤ r), ∃ z : Fin r → ℝ,
      (∀ i, z i ∈ Set.Icc (0 : ℝ) u) ∧ (∀ i : Fin r, i.val < k → z i = 0 ∨ z i = u) ∧
      F z ≤ F w := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨w, hw, fun i hi ↦ False.elim (Nat.not_lt_zero _ hi), le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨z, hz_mem, hz_vert, hz_le⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin r := ⟨k, hk⟩
      let restA : ℝ := u * ∏ i ∈ Finset.univ.erase i₀, (1 + z i ^ q) ^ (1 / q)
      let restB : ℝ :=
        (1 + u ^ p) ^ (1 / p) * ∏ i ∈ Finset.univ.erase i₀, (1 + z i ^ p) ^ (1 / p)
      have hrestA : 0 < restA := mul_pos hu0 (Finset.prod_pos fun i _ ↦
        Real.rpow_pos_of_pos (by have := (hz_mem i).1; positivity) _)
      have hrestB : 0 < restB := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by have := (hz_mem i).1; positivity) _)
      have hF_eval : ∀ t : ℝ,
          F (Function.update z i₀ t) =
            (1 + restA * (1 + t ^ q) ^ (1 / q)) / (restB * (1 + t ^ p) ^ (1 / p)) := by
        intro t
        dsimp only [F, restA, restB]
        have hq_prod : ∏ i : Fin r, (1 + (Function.update z i₀ t i) ^ q) ^ (1 / q) =
            (1 + t ^ q) ^ (1 / q) *
              ∏ i ∈ Finset.univ.erase i₀, (1 + z i ^ q) ^ (1 / q) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hp_prod : ∏ i : Fin r, (1 + (Function.update z i₀ t i) ^ p) ^ (1 / p) =
            (1 + t ^ p) ^ (1 / p) *
              ∏ i ∈ Finset.univ.erase i₀, (1 + z i ^ p) ^ (1 / p) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hq_prod, hp_prod]; ring
      have hmin := bkmp_push_endpoint hq1 hqp hrestA hrestB hu0 hu1 (z i₀) (hz_mem i₀)
      rw [← hF_eval 0, ← hF_eval u, ← hF_eval (z i₀), Function.update_eq_self] at hmin
      rcases min_le_iff.mp hmin with h0 | hu_le
      · refine ⟨Function.update z i₀ 0, fun i ↦ ?_, fun i hi ↦ ?_, h0.trans hz_le⟩
        · by_cases hi : i = i₀
          · subst hi; simp [hu0.le]
          · rw [Function.update_of_ne hi]; exact hz_mem i
        · by_cases hi' : i = i₀
          · subst hi'; left; simp
          · rw [Function.update_of_ne hi']
            have hne : i.val ≠ k := fun h ↦ hi' (Fin.ext h)
            exact hz_vert i (by omega)
      · refine ⟨Function.update z i₀ u, fun i ↦ ?_, fun i hi ↦ ?_, hu_le.trans hz_le⟩
        · by_cases hi : i = i₀
          · subst hi; simp [hu0.le]
          · rw [Function.update_of_ne hi]; exact hz_mem i
        · by_cases hi' : i = i₀
          · subst hi'; right; simp
          · rw [Function.update_of_ne hi']
            have hne : i.val ≠ k := fun h ↦ hi' (Fin.ext h)
            exact hz_vert i (by omega)
  obtain ⟨z, _, hz_vert, hz_le⟩ := hstep r le_rfl
  classical
  let S := Finset.univ.filter (fun i : Fin r ↦ z i = u)
  refine ⟨S.card, (Finset.card_filter_le _ _).trans (by simp), ?_⟩
  have hprod_q : ∏ i : Fin r, (1 + z i ^ q) ^ (1 / q) = (1 + u ^ q) ^ ((S.card : ℝ) / q) := by
    have hsplit : ∏ i : Fin r, (1 + z i ^ q) ^ (1 / q) =
        (∏ i ∈ S, (1 + z i ^ q) ^ (1 / q)) * (∏ i ∈ Sᶜ, (1 + z i ^ q) ^ (1 / q)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin r ↦ z i = u)]
      simp [S, Finset.compl_eq_univ_sdiff, Finset.sdiff_eq_filter]
    have hS : ∏ i ∈ S, (1 + z i ^ q) ^ (1 / q) = (1 + u ^ q) ^ ((S.card : ℝ) / q) := by
      calc
        ∏ i ∈ S, (1 + z i ^ q) ^ (1 / q) = ∏ _i ∈ S, (1 + u ^ q) ^ (1 / q) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
        _ = ((1 + u ^ q) ^ (1 / q)) ^ S.card := Finset.prod_const _
        _ = ((1 + u ^ q) ^ (1 / q)) ^ (S.card : ℝ) := (Real.rpow_natCast _ _).symm
        _ = (1 + u ^ q) ^ ((S.card : ℝ) / q) := by
          rw [← Real.rpow_mul (by positivity)]; ring_nf
    have hSc : ∏ i ∈ Sᶜ, (1 + z i ^ q) ^ (1 / q) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : z i ≠ u := by simpa [S] using hi
      have h0 : z i = 0 := (hz_vert i i.isLt).resolve_right hne
      simp [h0, hq0.ne']
    rw [hsplit, hS, hSc, mul_one]
  have hprod_p :
      (1 + u ^ p) ^ (1 / p) * ∏ i : Fin r, (1 + z i ^ p) ^ (1 / p) =
        (1 + u ^ p) ^ (((S.card : ℝ) + 1) / p) := by
    have hsplit : ∏ i : Fin r, (1 + z i ^ p) ^ (1 / p) =
        (∏ i ∈ S, (1 + z i ^ p) ^ (1 / p)) * (∏ i ∈ Sᶜ, (1 + z i ^ p) ^ (1 / p)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin r ↦ z i = u)]
      simp [S, Finset.compl_eq_univ_sdiff, Finset.sdiff_eq_filter]
    have hS : ∏ i ∈ S, (1 + z i ^ p) ^ (1 / p) = (1 + u ^ p) ^ ((S.card : ℝ) / p) := by
      calc
        ∏ i ∈ S, (1 + z i ^ p) ^ (1 / p) = ∏ _i ∈ S, (1 + u ^ p) ^ (1 / p) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
        _ = ((1 + u ^ p) ^ (1 / p)) ^ S.card := Finset.prod_const _
        _ = ((1 + u ^ p) ^ (1 / p)) ^ (S.card : ℝ) := (Real.rpow_natCast _ _).symm
        _ = (1 + u ^ p) ^ ((S.card : ℝ) / p) := by
          rw [← Real.rpow_mul (by positivity)]; ring_nf
    have hSc : ∏ i ∈ Sᶜ, (1 + z i ^ p) ^ (1 / p) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : z i ≠ u := by simpa [S] using hi
      have h0 : z i = 0 := (hz_vert i i.isLt).resolve_right hne
      simp [h0, hp0.ne']
    rw [hsplit, hS, hSc, mul_one, ← Real.rpow_add (by positivity)]
    congr 1; ring
  have hFz : F z = (1 + u * (1 + u ^ q) ^ ((S.card : ℝ) / q)) /
      (1 + u ^ p) ^ (((S.card : ℝ) + 1) / p) := by
    dsimp only [F]; rw [hprod_q, hprod_p]
  exact hFz ▸ hz_le

/-- Renormalization identity for `y ^ pExp m / (1 + y ^ pExp m)`. -/
theorem bkmpSum_mul_prod {m : ℕ} (hm : 1 ≤ m) {y : Fin m → ℝ} (hy : ∀ i, 0 < y i) :
    bkmpSum m (fun i ↦ y i ^ pExp m / (1 + y i ^ pExp m)) *
        (∏ i : Fin m, (1 + y i ^ pExp m) ^ (1 / pExp m)) =
      ∑ j : Fin (m + 1), ∏ i : Fin m, if i.val < j.val then y i else 1 := by
  set p := pExp m
  have hp0 : 0 < p := pExp_pos hm
  rw [bkmpSum_def, bkmpExp_eq_inv_pExp m, ← one_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnn : ∀ i : Fin m, 0 ≤ if i.val < j.val then y i ^ p / (1 + y i ^ p) else
      1 - y i ^ p / (1 + y i ^ p) := fun i ↦ by
    have hy0 := (hy i).le
    have hyp : 0 ≤ y i ^ p := Real.rpow_nonneg hy0 p
    have h1y : 0 < 1 + y i ^ p := by linarith
    split_ifs
    · exact div_nonneg hyp h1y.le
    · rw [sub_nonneg, div_le_one h1y]; linarith
  rw [prod_rpow_of_nonneg Finset.univ _ (fun i _ ↦ hnn i), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hyp : 0 ≤ y i ^ p := Real.rpow_nonneg (hy i).le p
  have h1y : 0 < 1 + y i ^ p := by linarith
  split_ifs with hij
  · rw [Real.div_rpow hyp h1y.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos h1y _).ne',
      ← Real.rpow_mul (hy i).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  · have hsub : 1 - y i ^ p / (1 + y i ^ p) = 1 / (1 + y i ^ p) := by field_simp; ring
    rw [hsub, Real.div_rpow (by norm_num) h1y.le, Real.one_rpow,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos h1y _).ne']

private lemma bkmpSum_mul_prod_inv {m : ℕ} (hm : 1 ≤ m) {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) :
    bkmpSum m (fun i ↦ 1 / (1 + u i ^ pExp m)) *
        (∏ i : Fin m, (1 + u i ^ pExp m) ^ (1 / pExp m)) =
      ∑ j : Fin (m + 1), ∏ i : Fin m, if j.val ≤ i.val then u i else 1 := by
  set p := pExp m
  have hp0 : 0 < p := pExp_pos hm
  rw [bkmpSum_def, bkmpExp_eq_inv_pExp m, ← one_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnn : ∀ i : Fin m, 0 ≤ if i.val < j.val then 1 / (1 + u i ^ p) else
      1 - 1 / (1 + u i ^ p) := fun i ↦ by
    have hup : 0 ≤ u i ^ p := Real.rpow_nonneg (hu i).le p
    have h1u : 0 < 1 + u i ^ p := by linarith
    split_ifs
    · exact div_nonneg zero_le_one h1u.le
    · rw [sub_nonneg, div_le_one h1u]; linarith
  rw [prod_rpow_of_nonneg Finset.univ _ (fun i _ ↦ hnn i), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hup : 0 ≤ u i ^ p := Real.rpow_nonneg (hu i).le p
  have h1u : 0 < 1 + u i ^ p := by linarith
  by_cases hij : i.val < j.val
  · have hnot : ¬ j.val ≤ i.val := by omega
    simp only [hij, ↓reduceIte, hnot]
    rw [Real.div_rpow zero_le_one h1u.le, Real.one_rpow,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos h1u _).ne']
  · have hle : j.val ≤ i.val := by omega
    have hsub : 1 - 1 / (1 + u i ^ p) = u i ^ p / (1 + u i ^ p) := by field_simp; ring
    simp only [hij, ↓reduceIte, hle]
    rw [hsub, Real.div_rpow hup h1u.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos h1u _).ne',
      ← Real.rpow_mul (hu i).le, mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma bkmp_middle_bound_A {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw0 : ∀ i, 0 < w i) (hw1 : ∀ i, w i ≤ 1) :
    1 ≤ (∏ i : Fin m, (1 + w i ^ pExp m) ^ (1 / pExp m)) ∧
      (∏ i : Fin m, (1 + w i ^ pExp m) ^ (1 / pExp m)) ≤ (m : ℝ) + 1 := by
  set q := pExp m
  have hq0 : 0 < q := pExp_pos hm
  constructor
  · refine Finset.one_le_prod₀ fun i _ ↦ ?_
    exact Real.one_le_rpow (by linarith [Real.rpow_pos_of_pos (hw0 i) q]) (by positivity)
  · calc
      ∏ i : Fin m, (1 + w i ^ q) ^ (1 / q)
          ≤ ∏ _i : Fin m, (2 : ℝ) ^ (1 / q) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg
              (by linarith [Real.rpow_pos_of_pos (hw0 i) q]) _) fun i _ ↦ ?_
            refine Real.rpow_le_rpow (by linarith [Real.rpow_pos_of_pos (hw0 i) q]) ?_
              (by positivity)
            linarith [Real.rpow_le_one (hw0 i).le (hw1 i) hq0.le]
      _ = ((2 : ℝ) ^ (1 / q)) ^ m := by simp [Finset.prod_const]
      _ = ((2 : ℝ) ^ (1 / q)) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (2 : ℝ) ^ ((m : ℝ) / q) := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
      _ = (m : ℝ) + 1 := two_pow_div_pExp hm

private lemma bkmp_middle_B_le_A {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) {w : Fin m → ℝ}
    (hw0 : ∀ i, 0 < w i) (hw1 : ∀ i, w i ≤ 1) :
    ∏ i : Fin m, (1 + w i ^ pExp n) ^ (1 / pExp n) ≤
      (∏ i : Fin m, (1 + w i ^ pExp m) ^ (1 / pExp m)) ^ (pExp m / pExp n) := by
  set p := pExp n; set q := pExp m
  have hp0 : 0 < p := pExp_pos (hm.trans hmn.le)
  have hq0 : 0 < q := pExp_pos hm
  have hqp : q ≤ p := by
    have hanti := bkmpExp_antitone_le m n hm hmn.le
    rw [bkmpExp_eq_inv_pExp n, bkmpExp_eq_inv_pExp m] at hanti
    exact (inv_le_inv₀ hp0 hq0).mp hanti
  rw [prod_rpow_of_nonneg Finset.univ _ (fun i _ ↦
    Real.rpow_nonneg (by linarith [Real.rpow_pos_of_pos (hw0 i) q]) _)]
  refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg
    (by linarith [Real.rpow_pos_of_pos (hw0 i) p]) _) fun i _ ↦ ?_
  have hpow : w i ^ p ≤ w i ^ q := Real.rpow_le_rpow_of_exponent_ge (hw0 i) (hw1 i) hqp
  have h1wq : 0 ≤ 1 + w i ^ q := by linarith [Real.rpow_pos_of_pos (hw0 i) q]
  calc
    (1 + w i ^ p) ^ (1 / p) ≤ (1 + w i ^ q) ^ (1 / p) :=
      Real.rpow_le_rpow (by linarith [Real.rpow_pos_of_pos (hw0 i) p]) (by linarith) (by positivity)
    _ = ((1 + w i ^ q) ^ (1 / q)) ^ (q / p) := by
      rw [← Real.rpow_mul h1wq]
      congr 1; field_simp [hq0.ne']

private lemma bkmp_middle_convex_term {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) {A : ℝ}
    (hA1 : 1 ≤ A) (hAm : A ≤ (m : ℝ) + 1) :
    ((m : ℝ) / (n : ℝ)) * A ^ ((pExp m / pExp n) / ((m : ℝ) / (n : ℝ))) ≤
      (m : ℝ) / (n : ℝ) + (A - 1) := by
  set p := pExp n; set q := pExp m
  set w : ℝ := (m : ℝ) / (n : ℝ)
  set γ : ℝ := (q / p) / w
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hm.trans hmn.le)
  have hp0 : 0 < p := pExp_pos (hm.trans hmn.le)
  have hq0 : 0 < q := pExp_pos hm
  have hw0 : 0 < w := div_pos hm0 hn0
  have h2m : (2 : ℝ) ^ ((m : ℝ) / q) = (m : ℝ) + 1 := two_pow_div_pExp hm
  have h2n : (2 : ℝ) ^ ((n : ℝ) / p) = (n : ℝ) + 1 := two_pow_div_pExp (hm.trans hmn.le)
  have hm_pow : ((m : ℝ) + 1) ^ γ = (n : ℝ) + 1 := by
    rw [← h2m, ← Real.rpow_mul (by norm_num), ← h2n]
    congr 1
    dsimp only [γ, w]
    field_simp [hq0.ne', hp0.ne', hm0.ne', hn0.ne']
  have hγ_ge : 1 ≤ γ := by
    by_contra! hlt
    have h1 : ((m : ℝ) + 1) ^ γ < ((m : ℝ) + 1) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) hlt
    rw [hm_pow, Real.rpow_one] at h1
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hconv := convexOn_rpow hγ_ge
  let t : ℝ := (A - 1) / (m : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hm0.le
  have ht1 : t ≤ 1 := (div_le_one hm0).mpr (by linarith)
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hA_eq : (1 - t) • (1 : ℝ) + t • ((m : ℝ) + 1) = A := by
    dsimp only [t, smul_eq_mul]; field_simp [hm0.ne']; ring
  have hineq := hconv.2 (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr (by positivity) : (m : ℝ) + 1 ∈ Set.Ici (0 : ℝ)) h1t0 ht0
    (sub_add_cancel 1 t)
  dsimp only at hineq
  rw [hA_eq, Real.one_rpow, hm_pow] at hineq
  have hrhs : (1 - t) • (1 : ℝ) + t • ((n : ℝ) + 1) = 1 + ((n : ℝ) / (m : ℝ)) * (A - 1) := by
    dsimp only [t, smul_eq_mul]; field_simp [hm0.ne']; ring
  have hineq' : A ^ γ ≤ 1 + ((n : ℝ) / (m : ℝ)) * (A - 1) := hineq.trans_eq hrhs
  calc
    w * A ^ γ ≤ w * (1 + ((n : ℝ) / (m : ℝ)) * (A - 1)) := mul_le_mul_of_nonneg_left hineq' hw0.le
    _ = w + (A - 1) := by dsimp only [w]; field_simp [hm0.ne', hn0.ne']

/-- Mixed-side inductive step: when `x (Fin.last r) < 1 / 2 < x 0` and `0 < x i < 1` everywhere,
splitting at `1 / 2` and combining weighted AM-GM with power convexity yields
`1 ≤ bkmpSum (r + 1) x`. -/
theorem bkmpSum_middle_step {r : ℕ} (hr : 1 ≤ r)
    (ih : ∀ m, 1 ≤ m → m ≤ r → ∀ y : Fin m → ℝ, Antitone y →
      (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ bkmpSum m y)
    (x : Fin (r + 1) → ℝ) (hx_anti : Antitone x) (hx_pos : ∀ i, 0 < x i)
    (hx_lt : ∀ i, x i < 1) (hx0_gt : 1 / 2 < x 0) (hxlast_lt : x (Fin.last r) < 1 / 2) :
    1 ≤ bkmpSum (r + 1) x := by
  classical
  set p := pExp (r + 1)
  have hp0 : 0 < p := pExp_pos (by omega)
  set m := (Finset.univ.filter (fun i : Fin (r + 1) ↦ (1 / 2 : ℝ) ≤ x i)).card
  have hm_ge : 1 ≤ m :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0_gt.le⟩⟩
  have hm_le : m ≤ r := by
    have hnot : Fin.last r ∉ Finset.univ.filter (fun i : Fin (r + 1) ↦ (1 / 2 : ℝ) ≤ x i) := by
      rw [Finset.mem_filter, not_and]
      intro _
      exact not_le.mpr hxlast_lt
    have hsub := Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnot⟩)
    simpa [m] using hsub
  let n₂ := r + 1 - m
  have hn₂ : 1 ≤ n₂ := by omega
  have hm_lt : m < r + 1 := by omega
  have hn₂_lt : n₂ < r + 1 := by omega
  have hm_iff : ∀ i : Fin (r + 1), i.val < m ↔ (1 / 2 : ℝ) ≤ x i := fun i ↦ by
    simpa [m] using Tuple.lt_card_ge_iff_apply_ge_of_antitone hx_anti (j := i) (a := (1 / 2 : ℝ))
  let idx₁ : Fin m → Fin (r + 1) := fun i ↦ ⟨i.val, i.isLt.trans hm_lt⟩
  let idx₂ : Fin n₂ → Fin (r + 1) := fun k ↦ ⟨m + k.val, by omega⟩
  let u : Fin m → ℝ := fun i ↦ ((1 - x (idx₁ i)) / x (idx₁ i)) ^ (1 / p)
  let v : Fin n₂ → ℝ := fun k ↦ (x (idx₂ k) / (1 - x (idx₂ k))) ^ (1 / p)
  have hu_pos : ∀ i, 0 < u i := fun i ↦
    Real.rpow_pos_of_pos (div_pos (sub_pos.mpr (hx_lt _)) (hx_pos _)) _
  have hu_le1 : ∀ i, u i ≤ 1 := fun i ↦ by
    have hhalf : (1 / 2 : ℝ) ≤ x (idx₁ i) := (hm_iff (idx₁ i)).mp i.isLt
    refine Real.rpow_le_one (div_pos (sub_pos.mpr (hx_lt _)) (hx_pos _)).le ?_ (by positivity)
    rw [div_le_one (hx_pos _)]; linarith
  have hu_mono : Monotone u := fun i j hij ↦ by
    refine Real.rpow_le_rpow (div_pos (sub_pos.mpr (hx_lt _)) (hx_pos _)).le ?_ (by positivity)
    rw [div_le_div_iff₀ (hx_pos _) (hx_pos _)]
    have := hx_anti (show idx₁ i ≤ idx₁ j from hij)
    nlinarith
  have hv_pos : ∀ k, 0 < v k := fun k ↦
    Real.rpow_pos_of_pos (div_pos (hx_pos _) (sub_pos.mpr (hx_lt _))) _
  have hv_le1 : ∀ k, v k ≤ 1 := fun k ↦ by
    have hlt : x (idx₂ k) < (1 / 2 : ℝ) := by
      by_contra! hle
      have := (hm_iff (idx₂ k)).mpr hle
      change m + k.val < m at this
      omega
    refine Real.rpow_le_one (div_pos (hx_pos _) (sub_pos.mpr (hx_lt _))).le ?_ (by positivity)
    rw [div_le_one (sub_pos.mpr (hx_lt _))]; linarith
  have hv_anti : Antitone v := fun i j hij ↦ by
    refine Real.rpow_le_rpow (div_pos (hx_pos _) (sub_pos.mpr (hx_lt _))).le ?_ (by positivity)
    rw [div_le_div_iff₀ (sub_pos.mpr (hx_lt _)) (sub_pos.mpr (hx_lt _))]
    have := hx_anti (show idx₂ i ≤ idx₂ j from Nat.add_le_add_left hij m)
    nlinarith
  have hx_u : ∀ i : Fin m, x (idx₁ i) = 1 / (1 + u i ^ p) := fun i ↦ by
    have hpow : u i ^ p = (1 - x (idx₁ i)) / x (idx₁ i) := by
      dsimp only [u]
      rw [← Real.rpow_mul (div_pos (sub_pos.mpr (hx_lt _)) (hx_pos _)).le,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hx0 := (hx_pos (idx₁ i)).ne'
    rw [hpow]; field_simp; ring
  have hx_v : ∀ k : Fin n₂, x (idx₂ k) = v k ^ p / (1 + v k ^ p) := fun k ↦ by
    have hpow : v k ^ p = x (idx₂ k) / (1 - x (idx₂ k)) := by
      dsimp only [v]
      rw [← Real.rpow_mul (div_pos (hx_pos _) (sub_pos.mpr (hx_lt _))).le,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hx1 := (sub_pos.mpr (hx_lt (idx₂ k))).ne'
    rw [hpow]; field_simp; ring
  let B₁ := ∏ i : Fin m, (1 + u i ^ p) ^ (1 / p)
  let B₂ := ∏ k : Fin n₂, (1 + v k ^ p) ^ (1 / p)
  have hB₁_pos : 0 < B₁ := Finset.prod_pos fun i _ ↦
    Real.rpow_pos_of_pos (by linarith [Real.rpow_pos_of_pos (hu_pos i) p]) _
  have hB₂_pos : 0 < B₂ := Finset.prod_pos fun k _ ↦
    Real.rpow_pos_of_pos (by linarith [Real.rpow_pos_of_pos (hv_pos k) p]) _
  have hr_eq : r + 1 = m + n₂ := by omega
  let e : Fin (r + 1) ≃ Fin m ⊕ Fin n₂ := (finCongr hr_eq).trans finSumFinEquiv.symm
  have he_inl : ∀ i : Fin m, e.symm (Sum.inl i) = idx₁ i := fun i ↦ by ext; simp [e, idx₁]
  have he_inr : ∀ k : Fin n₂, e.symm (Sum.inr k) = idx₂ k := fun k ↦ by ext; simp [e, idx₂]
  have hD_eq : ∏ i : Fin (r + 1), (1 + (if h : i.val < m then u ⟨i.val, h⟩ ^ p
      else v ⟨i.val - m, by omega⟩ ^ p)) ^ (1 / p) = B₁ * B₂ := by
    rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [he_inl i]; dsimp only [idx₁]; simp [i.isLt]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [he_inr k]; dsimp only [idx₂]
      have hnot : ¬ m + k.val < m := by omega
      simp [hnot]
  have hS_split : bkmpSum (r + 1) x * (B₁ * B₂) =
      (∑ j : Fin (m + 1), ∏ i : Fin m, if j.val ≤ i.val then u i else 1) +
        (∑ j : Fin (n₂ + 1), ∏ k : Fin n₂, if k.val < j.val then v k else 1) - 1 := by
    let den : Fin (r + 1) → ℝ := fun i ↦
      (1 + (if h : i.val < m then u ⟨i.val, h⟩ ^ p else v ⟨i.val - m, by omega⟩ ^ p)) ^ (1 / p)
    have hterm : ∀ j : Fin (r + 2),
        (∏ i : Fin (r + 1), if i.val < j.val then x i else 1 - x i) ^ bkmpExp (r + 1) *
          (B₁ * B₂) =
        ∏ i : Fin (r + 1),
          (if h : i.val < m then (if i.val < j.val then 1 else u ⟨i.val, h⟩)
            else (if i.val < j.val then v ⟨i.val - m, by omega⟩ else 1)) := by
      intro j
      rw [← hD_eq, bkmpExp_eq_inv_pExp (r + 1), ← one_div]
      have hnn : ∀ i : Fin (r + 1), 0 ≤ if i.val < j.val then x i else 1 - x i := fun i ↦ by
        split_ifs
        · exact (hx_pos i).le
        · exact (sub_pos.mpr (hx_lt i)).le
      rw [prod_rpow_of_nonneg Finset.univ _ (fun i _ ↦ hnn i), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases him : i.val < m
      · have hxi : x i = 1 / (1 + u ⟨i.val, him⟩ ^ p) := by
          simpa [idx₁] using hx_u ⟨i.val, him⟩
        have hup : 0 ≤ u ⟨i.val, him⟩ ^ p := Real.rpow_nonneg (hu_pos _).le p
        have h1u : 0 < 1 + u ⟨i.val, him⟩ ^ p := by linarith
        have h1xi : 1 - x i = u ⟨i.val, him⟩ ^ p / (1 + u ⟨i.val, him⟩ ^ p) := by
          rw [hxi]; field_simp; ring
        simp only [him, ↓reduceDIte]
        by_cases hij : i.val < j.val
        · simp only [hij, ↓reduceIte]
          change (x i) ^ (1 / p) * (1 + u ⟨i.val, him⟩ ^ p) ^ (1 / p) = 1
          rw [hxi, Real.div_rpow zero_le_one h1u.le, Real.one_rpow,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos h1u _).ne']
        · simp only [hij, ↓reduceIte]
          change (1 - x i) ^ (1 / p) * (1 + u ⟨i.val, him⟩ ^ p) ^ (1 / p) = u ⟨i.val, him⟩
          rw [h1xi, Real.div_rpow hup h1u.le,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos h1u _).ne',
            ← Real.rpow_mul (hu_pos _).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      · have hxi : x i = v ⟨i.val - m, by omega⟩ ^ p / (1 + v ⟨i.val - m, by omega⟩ ^ p) := by
          have : idx₂ ⟨i.val - m, by omega⟩ = i := by ext; simp [idx₂]; omega
          simpa [this] using hx_v ⟨i.val - m, by omega⟩
        have hvp : 0 ≤ v ⟨i.val - m, by omega⟩ ^ p := Real.rpow_nonneg (hv_pos _).le p
        have h1v : 0 < 1 + v ⟨i.val - m, by omega⟩ ^ p := by linarith
        have h1xi : 1 - x i = 1 / (1 + v ⟨i.val - m, by omega⟩ ^ p) := by
          rw [hxi]; field_simp; ring
        simp only [him, ↓reduceDIte]
        by_cases hij : i.val < j.val
        · simp only [hij, ↓reduceIte]
          change (x i) ^ (1 / p) * (1 + v ⟨i.val - m, by omega⟩ ^ p) ^ (1 / p) =
            v ⟨i.val - m, by omega⟩
          rw [hxi, Real.div_rpow hvp h1v.le,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos h1v _).ne',
            ← Real.rpow_mul (hv_pos _).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
        · simp only [hij, ↓reduceIte]
          change (1 - x i) ^ (1 / p) * (1 + v ⟨i.val - m, by omega⟩ ^ p) ^ (1 / p) = 1
          rw [h1xi, Real.div_rpow zero_le_one h1v.le, Real.one_rpow,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos h1v _).ne']
    have hsum_j : bkmpSum (r + 1) x * (B₁ * B₂) =
        ∑ j : Fin (r + 2), ∏ i : Fin (r + 1),
          (if h : i.val < m then (if i.val < j.val then 1 else u ⟨i.val, h⟩)
            else (if i.val < j.val then v ⟨i.val - m, by omega⟩ else 1)) := by
      rw [bkmpSum_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ hterm j
    rw [hsum_j]
    have hsplit_j : ∀ j : Fin (r + 2),
        (∏ i : Fin (r + 1),
          (if h : i.val < m then (if i.val < j.val then 1 else u ⟨i.val, h⟩)
            else (if i.val < j.val then v ⟨i.val - m, by omega⟩ else 1))) =
        (∏ i : Fin m, if i.val < j.val then 1 else u i) *
          (∏ k : Fin n₂, if m + k.val < j.val then v k else 1) := by
      intro j
      rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [he_inl i]; dsimp only [idx₁]; simp [i.isLt]
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [he_inr k]; dsimp only [idx₂]
        have hnot : ¬ m + k.val < m := by omega
        simp [hnot]
    simp_rw [hsplit_j]
    have hsplit_sum :
        (∑ j : Fin (r + 2), (∏ i : Fin m, if i.val < j.val then 1 else u i) *
          (∏ k : Fin n₂, if m + k.val < j.val then v k else 1)) =
        (∑ j : Fin (r + 2) with j.val ≤ m,
          ∏ i : Fin m, if j.val ≤ i.val then u i else 1) +
        (∑ j : Fin (r + 2) with m < j.val,
          ∏ k : Fin n₂, if m + k.val < j.val then v k else 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (r + 2) ↦ j.val ≤ m)]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j.val ≤ m := (Finset.mem_filter.mp hj).2
        have hp2 : ∏ k : Fin n₂, (if m + k.val < j.val then v k else 1) = 1 :=
          Finset.prod_eq_one fun k _ ↦ by simp [show ¬ m + k.val < j.val by omega]
        rw [hp2, mul_one]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hij : i.val < j.val
        · simp [hij, show ¬ j.val ≤ i.val by omega]
        · simp [hij, show j.val ≤ i.val by omega]
      · refine Finset.sum_congr (by ext j; simp) fun j hj ↦ ?_
        have hjm : m < j.val := by simpa using (Finset.mem_filter.mp hj).2
        have hp1 : ∏ i : Fin m, (if i.val < j.val then 1 else u i) = 1 :=
          Finset.prod_eq_one fun i _ ↦ by simp [show i.val < j.val by have := i.isLt; omega]
        rw [hp1, one_mul]
    rw [hsplit_sum]
    have hsum1 :
        (∑ j : Fin (r + 2) with j.val ≤ m,
          ∏ i : Fin m, if j.val ≤ i.val then u i else 1) =
        ∑ j : Fin (m + 1), ∏ i : Fin m, if j.val ≤ i.val then u i else 1 := by
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, by
          have hjm : j.val ≤ m := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change j.val ≤ m; exact Nat.lt_succ_iff.mp j.isLt⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum2 :
        (∑ j : Fin (r + 2) with m < j.val,
          ∏ k : Fin n₂, if m + k.val < j.val then v k else 1) =
        (∑ j : Fin (n₂ + 1), ∏ k : Fin n₂, if k.val < j.val then v k else 1) - 1 := by
      rw [Fin.sum_univ_succ]
      have hj0 : (∏ k : Fin n₂, if k.val < (0 : Fin (n₂ + 1)).val then v k else 1) = 1 :=
        Finset.prod_eq_one fun k _ ↦ by simp
      rw [hj0, add_sub_cancel_left]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val - m - 1, by
          have hjm : m < j.val := by simpa using (Finset.mem_filter.mp hj).2
          have := j.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 : m < j₁.val := by simpa using (Finset.mem_filter.mp hj₁).2
          have h2 : m < j₂.val := by simpa using (Finset.mem_filter.mp hj₂).2
          ext; have := Fin.mk.inj h; omega)
        (fun j _ ↦ ⟨⟨m + j.val + 1, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change m < m + j.val + 1; omega⟩,
          by ext; change m + j.val + 1 - m - 1 = j.val; omega⟩)
        (fun j hj ↦ by
          have hjm : m < j.val := by simpa using (Finset.mem_filter.mp hj).2
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          simp only [Fin.val_succ]
          by_cases hkj : m + k.val < j.val
          · simp [hkj, show k.val < j.val - m - 1 + 1 by omega]
          · simp [hkj, show ¬ k.val < j.val - m - 1 + 1 by omega])
    rw [hsum1, hsum2]; ring
  set q₁ := pExp m; set q₂ := pExp n₂
  have hq₁0 : 0 < q₁ := pExp_pos hm_ge
  have hq₂0 : 0 < q₂ := pExp_pos hn₂
  let y₁ : Fin m → ℝ := fun i ↦ 1 / (1 + u i ^ q₁)
  have hy₁_anti : Antitone y₁ := fun i j hij ↦ by
    dsimp only [y₁]
    have hui : 0 < 1 + u i ^ q₁ := by linarith [Real.rpow_pos_of_pos (hu_pos i) q₁]
    exact one_div_le_one_div_of_le hui
      (by linarith [Real.rpow_le_rpow (hu_pos i).le (hu_mono hij) hq₁0.le])
  have hy₁_mem : ∀ i, y₁ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have h1u : 0 < 1 + u i ^ q₁ := by linarith [Real.rpow_pos_of_pos (hu_pos i) q₁]
    exact ⟨div_nonneg zero_le_one h1u.le,
      (div_le_one h1u).mpr (by linarith [Real.rpow_pos_of_pos (hu_pos i) q₁])⟩
  let y₂ : Fin n₂ → ℝ := fun k ↦ v k ^ q₂ / (1 + v k ^ q₂)
  have hy₂_anti : Antitone y₂ := fun i j hij ↦ by
    dsimp only [y₂]
    have hpow : v j ^ q₂ ≤ v i ^ q₂ := Real.rpow_le_rpow (hv_pos _).le (hv_anti hij) hq₂0.le
    have h1vj : 0 < 1 + v j ^ q₂ := by linarith [Real.rpow_pos_of_pos (hv_pos j) q₂]
    have h1vi : 0 < 1 + v i ^ q₂ := by linarith [Real.rpow_pos_of_pos (hv_pos i) q₂]
    rw [div_le_div_iff₀ h1vj h1vi]
    nlinarith
  have hy₂_mem : ∀ k, y₂ k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hvp : 0 ≤ v k ^ q₂ := Real.rpow_nonneg (hv_pos k).le q₂
    have h1v : 0 < 1 + v k ^ q₂ := by linarith
    exact ⟨div_nonneg hvp h1v.le, (div_le_one h1v).mpr (by linarith)⟩
  set A₁ := ∏ i : Fin m, (1 + u i ^ q₁) ^ (1 / q₁)
  set A₂ := ∏ k : Fin n₂, (1 + v k ^ q₂) ^ (1 / q₂)
  have hA₁_pos : 0 < A₁ := Finset.prod_pos fun i _ ↦
    Real.rpow_pos_of_pos (by linarith [Real.rpow_pos_of_pos (hu_pos i) q₁]) _
  have hA₂_pos : 0 < A₂ := Finset.prod_pos fun k _ ↦
    Real.rpow_pos_of_pos (by linarith [Real.rpow_pos_of_pos (hv_pos k) q₂]) _
  have hA₁_bounds := bkmp_middle_bound_A hm_ge hu_pos hu_le1
  have hA₂_bounds := bkmp_middle_bound_A hn₂ hv_pos hv_le1
  have hA₁_le : A₁ ≤ ∑ j : Fin (m + 1), ∏ i : Fin m, if j.val ≤ i.val then u i else 1 := by
    calc
      A₁ ≤ bkmpSum m y₁ * A₁ :=
        le_mul_of_one_le_left hA₁_pos.le (ih m hm_ge hm_le y₁ hy₁_anti hy₁_mem)
      _ = ∑ j : Fin (m + 1), ∏ i : Fin m, if j.val ≤ i.val then u i else 1 :=
          bkmpSum_mul_prod_inv hm_ge hu_pos
  have hA₂_le : A₂ ≤ ∑ j : Fin (n₂ + 1), ∏ k : Fin n₂, if k.val < j.val then v k else 1 := by
    calc
      A₂ ≤ bkmpSum n₂ y₂ * A₂ :=
        le_mul_of_one_le_left hA₂_pos.le (ih n₂ hn₂ (by omega) y₂ hy₂_anti hy₂_mem)
      _ = ∑ j : Fin (n₂ + 1), ∏ k : Fin n₂, if k.val < j.val then v k else 1 :=
          bkmpSum_mul_prod hn₂ hv_pos
  have hB₁_le : B₁ ≤ A₁ ^ (q₁ / p) := bkmp_middle_B_le_A hm_ge hm_lt hu_pos hu_le1
  have hB₂_le : B₂ ≤ A₂ ^ (q₂ / p) := bkmp_middle_B_le_A hn₂ hn₂_lt hv_pos hv_le1
  set w₁ : ℝ := (m : ℝ) / ((r + 1 : ℕ) : ℝ)
  set w₂ : ℝ := (n₂ : ℝ) / ((r + 1 : ℕ) : ℝ)
  have hw₁_pos : 0 < w₁ := div_pos (Nat.cast_pos.mpr hm_ge) (by positivity)
  have hw₂_pos : 0 < w₂ := div_pos (Nat.cast_pos.mpr hn₂) (by positivity)
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    rw [← add_div, div_eq_one_iff_eq (by positivity)]
    exact_mod_cast (by omega : m + n₂ = r + 1)
  have hAMGM : B₁ * B₂ ≤ w₁ * A₁ ^ ((q₁ / p) / w₁) + w₂ * A₂ ^ ((q₂ / p) / w₂) := by
    have hpow1 : A₁ ^ (q₁ / p) = (A₁ ^ ((q₁ / p) / w₁)) ^ w₁ := by
      rw [← Real.rpow_mul hA₁_pos.le, div_mul_cancel₀ _ hw₁_pos.ne']
    have hpow2 : A₂ ^ (q₂ / p) = (A₂ ^ ((q₂ / p) / w₂)) ^ w₂ := by
      rw [← Real.rpow_mul hA₂_pos.le, div_mul_cancel₀ _ hw₂_pos.ne']
    calc
      B₁ * B₂ ≤ A₁ ^ (q₁ / p) * A₂ ^ (q₂ / p) :=
        mul_le_mul hB₁_le hB₂_le hB₂_pos.le (Real.rpow_nonneg hA₁_pos.le _)
      _ = (A₁ ^ ((q₁ / p) / w₁)) ^ w₁ * (A₂ ^ ((q₂ / p) / w₂)) ^ w₂ := by rw [hpow1, hpow2]
      _ ≤ w₁ * A₁ ^ ((q₁ / p) / w₁) + w₂ * A₂ ^ ((q₂ / p) / w₂) :=
          Real.geom_mean_le_arith_mean2_weighted hw₁_pos.le hw₂_pos.le
            (Real.rpow_nonneg hA₁_pos.le _) (Real.rpow_nonneg hA₂_pos.le _) hw_sum
  have hc1' : w₁ * A₁ ^ ((q₁ / p) / w₁) ≤ w₁ + (A₁ - 1) := by
    simpa [w₁, q₁, p, A₁] using bkmp_middle_convex_term hm_ge hm_lt hA₁_bounds.1 hA₁_bounds.2
  have hc2' : w₂ * A₂ ^ ((q₂ / p) / w₂) ≤ w₂ + (A₂ - 1) := by
    simpa [w₂, q₂, p, A₂] using bkmp_middle_convex_term hn₂ hn₂_lt hA₂_bounds.1 hA₂_bounds.2
  have hB_le_sum : B₁ * B₂ ≤ bkmpSum (r + 1) x * (B₁ * B₂) := by
    calc
      B₁ * B₂ ≤ w₁ * A₁ ^ ((q₁ / p) / w₁) + w₂ * A₂ ^ ((q₂ / p) / w₂) := hAMGM
      _ ≤ (w₁ + (A₁ - 1)) + (w₂ + (A₂ - 1)) := add_le_add hc1' hc2'
      _ = A₁ + A₂ - 1 := by linarith only [hw_sum]
      _ ≤ bkmpSum (r + 1) x * (B₁ * B₂) := by linarith only [hS_split, hA₁_le, hA₂_le]
  exact (le_mul_iff_one_le_left (mul_pos hB₁_pos hB₂_pos)).mp hB_le_sum

/-- Boundary reduction: if `x 0 = 1`, dropping index `0` reduces `bkmpSum (r + 1) x` to
`bkmpSum r`. -/
theorem bkmpSum_drop_first {r : ℕ} (hr : 1 ≤ r)
    (ih : ∀ y : Fin r → ℝ, Antitone y → (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ bkmpSum r y)
    (x : Fin (r + 1) → ℝ) (hx_anti : Antitone x) (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hx0 : x 0 = 1) :
    1 ≤ bkmpSum (r + 1) x := by
  let x' : Fin r → ℝ := fun i ↦ x i.succ
  have hx'_anti : Antitone x' := fun i j hij ↦ hx_anti (Fin.succ_le_succ_iff.mpr hij)
  have hx'_mem : ∀ i, x' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hx_mem i.succ
  have hih := ih x' hx'_anti hx'_mem
  have hexp : bkmpExp (r + 1) ≤ bkmpExp r := bkmpExp_antitone_le r (r + 1) hr (Nat.le_succ r)
  have hexp_pos : 0 < bkmpExp (r + 1) := bkmpExp_pos (r + 1) (by omega)
  have hterm : ∀ j : Fin (r + 1),
      (∏ i : Fin r, if i.val < j.val then x' i else 1 - x' i) ^ bkmpExp r ≤
        (∏ i : Fin (r + 1), if i.val < j.succ.val then x i else 1 - x i) ^ bkmpExp (r + 1) := by
    intro j
    have hprod_eq : (∏ i : Fin (r + 1), if i.val < j.succ.val then x i else 1 - x i) =
        ∏ i : Fin r, if i.val < j.val then x' i else 1 - x' i := by
      rw [Fin.prod_univ_succ]
      simp [hx0, x']
    rw [hprod_eq]
    have h0 : 0 ≤ ∏ i : Fin r, if i.val < j.val then x' i else 1 - x' i :=
      Finset.prod_nonneg fun i _ ↦ by
        split_ifs
        · exact (hx'_mem i).1
        · exact sub_nonneg.mpr (hx'_mem i).2
    have h1 : (∏ i : Fin r, if i.val < j.val then x' i else 1 - x' i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ by
        split_ifs
        · exact (hx'_mem i).1
        · exact sub_nonneg.mpr (hx'_mem i).2) (fun i _ ↦ by
        split_ifs
        · exact (hx'_mem i).2
        · linarith [(hx'_mem i).1])
    rcases eq_or_lt_of_le h0 with hzero | hpos
    · rw [← hzero, Real.zero_rpow (bkmpExp_pos r hr).ne', Real.zero_rpow hexp_pos.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos h1 hexp
  have hsum_le : bkmpSum r x' ≤ bkmpSum (r + 1) x := by
    dsimp only [bkmpSum]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0 : 0 ≤ (∏ i : Fin (r + 1), if i.val < (0 : Fin (r + 2)).val then x i else 1 - x i) ^
        bkmpExp (r + 1) := by
      refine Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) _
      split_ifs
      · exact (hx_mem i).1
      · exact sub_nonneg.mpr (hx_mem i).2
    linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j]
  exact hih.trans hsum_le

end Real
