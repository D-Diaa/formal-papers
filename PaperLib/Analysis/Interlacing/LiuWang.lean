module

public import PaperLib.Analysis.Interlacing.Obreschkoff

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Liu–Wang's Interlacing Theorem

Proof of Liu–Wang's interlacing criterion for polynomial linear combinations `F = a f + b g` and
`G = c f + d g` of interlacing real-rooted polynomials `g ≪ f`, together with the dual weak
sign-alternation criterion (`≥ 0`) for `g ≪ f`.

## Main declarations

- `brandenInterlaces_right_of_eval_sortedRootsDesc_sign_nonneg`: dual weak sign-alternation
  criterion (`≥ 0`) for `g ≪ f` when `g` has simple roots.
- `brandenInterlaces_of_det_nonneg_of_const_left`,
  `isPosLeadRealRooted_left_of_det_nonneg_of_const_left`,
  `isPosLeadRealRooted_right_of_det_nonneg_of_const_left`,
  `brandenInterlaces_only_of_det_nonneg_of_const_left`: Case 1 of Liu–Wang's theorem (`c` is a
  positive constant and `deg G ≤ deg g + 1`).
- `brandenInterlaces_of_det_nonneg_of_const_right`,
  `isPosLeadRealRooted_left_of_det_nonneg_of_const_right`,
  `isPosLeadRealRooted_right_of_det_nonneg_of_const_right`,
  `brandenInterlaces_only_of_det_nonneg_of_const_right`: Case 2 of Liu–Wang's theorem (`d` is a
  positive constant and `deg G ≤ deg f`).
- `brandenInterlaces_of_liuWang`, `splits_left_of_liuWang`, `splits_right_of_liuWang`,
  `brandenInterlaces_only_of_liuWang`: unified Liu–Wang interlacing theorem and projections.
-/

@[expose] public section

namespace Polynomial

/-! ### Sign-change degree bounds and dual weak sign-alternation criterion -/

section SignAlternation

private lemma exists_eval_pos_of_gt {f : ℝ[X]} (hlead : 0 < f.leadingCoeff) (B : ℝ) :
    ∃ x > B, 0 < f.eval x := by
  by_cases hdeg : f.natDegree = 0
  · exact ⟨B + 1, by linarith, by
      rw [eq_C_of_natDegree_eq_zero hdeg, eval_C]; simpa [leadingCoeff, hdeg] using hlead⟩
  · rcases (((f.tendsto_atTop_of_leadingCoeff_nonneg
        (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)) hlead.le).eventually
        (Filter.eventually_gt_atTop (0 : ℝ))).and
      (Filter.eventually_gt_atTop B)).exists with ⟨x, hfx, hxB⟩
    exact ⟨x, hxB, hfx⟩

private lemma exists_root_Ioo_of_mul_neg {f : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hneg : f.eval u * f.eval v < 0) : ∃ r, u < r ∧ r < v ∧ f.eval r = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hu | hu
  · rcases intermediate_value_Ioo huv.le f.continuous.continuousOn ⟨hu, by nlinarith⟩ with
      ⟨r, ⟨hr1, hr2⟩, hfr⟩
    exact ⟨r, hr1, hr2, hfr⟩
  · rcases intermediate_value_Ioo' huv.le f.continuous.continuousOn ⟨by nlinarith, hu⟩ with
      ⟨r, ⟨hr1, hr2⟩, hfr⟩
    exact ⟨r, hr1, hr2, hfr⟩

private lemma sub_one_le_natDegree_of_eval_mul_neg {l : List ℝ} (hl : l.Pairwise (· > ·))
    {p : ℝ[X]} (hp0 : p ≠ 0)
    (hneg : ∀ (k : ℕ) (hk : k + 1 < l.length), p.eval l[k] * p.eval l[k + 1] < 0) :
    l.length - 1 ≤ p.natDegree := by
  classical
  have hmid : ∀ i : Fin (l.length - 1),
      ∃ r, l[i.val + 1]'(by omega) < r ∧ r < l[i.val]'(by omega) ∧ p.eval r = 0 := fun i ↦
    exists_root_Ioo_of_mul_neg
      (List.pairwise_iff_getElem.mp hl i.val (i.val + 1) (by omega) (by omega) (Nat.lt_succ_self _))
      (by simpa [mul_comm] using hneg i.val (by omega))
  choose r hr_gt hr_lt hr_zero using hmid
  have hanti : ∀ i j : Fin (l.length - 1), i < j → r j < r i := fun i j hij ↦ by
    have hle : l[j.val]'(by omega) ≤ l[i.val + 1]'(by omega) := by
      rcases eq_or_lt_of_le (show i.val + 1 ≤ j.val by omega) with heq | hlt
      · simp [heq]
      · exact (List.pairwise_iff_getElem.mp hl (i.val + 1) j.val (by omega) (by omega) hlt).le
    exact (hr_lt j).trans (hle.trans_lt (hr_gt i))
  have hinj : Function.Injective r := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (ne_of_lt (hanti i j hlt) hij.symm).elim
    · rfl
    · exact (ne_of_lt (hanti j i hgt) hij).elim
  have hsub : Finset.univ.image r ⊆ p.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr (hr_zero i))
  have hcard : l.length - 1 ≤ p.roots.toFinset.card := by
    calc l.length - 1 = (Finset.univ : Finset (Fin (l.length - 1))).card := by simp
      _ = (Finset.univ.image r).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  exact hcard.trans ((Multiset.toFinset_card_le p.roots).trans (card_roots' p))

private lemma neg_one_pow_mul_succ (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
  rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

private lemma pairwise_gt_sortedRootsDesc_of_nodup {g : ℝ[X]} (hnd : g.roots.Nodup) :
    g.sortedRootsDesc.Pairwise (· > ·) :=
  List.pairwise_iff_getElem.mpr fun _ _ hi hj hij ↦
    sortedRootsDesc_strictAnti_of_nodup hnd hi hj hij

/-- Dual weak sign-alternation criterion (`≥ 0`) for `g ≪ f`: if `g` is positive-leading
real-rooted with simple roots `b_0 > ⋯ > b_{n-1}`, `f` has positive leading coefficient with
`deg f ∈ {deg g, deg g + 1}`, and `(-1)^(k+1) * f(b_k) ≥ 0` for all `k < n`, then `f` is
positive-leading real-rooted and `g ≪ f`. -/
theorem brandenInterlaces_right_of_eval_sortedRootsDesc_sign_nonneg {f g : ℝ[X]}
    (hg : g.IsPosLeadRealRooted) (hnd : g.roots.Nodup) (hlead : 0 < f.leadingCoeff)
    (hdeg : f.natDegree = g.natDegree ∨ f.natDegree = g.natDegree + 1)
    (hsign : ∀ (k : ℕ) (hk : k < g.sortedRootsDesc.length),
      0 ≤ (-1 : ℝ) ^ (k + 1) * f.eval g.sortedRootsDesc[k]) :
    f.IsPosLeadRealRooted ∧ g.BrandenInterlaces f := by
  let B : ℝ := if h : 0 < g.sortedRootsDesc.length then g.sortedRootsDesc[0] else 0
  rcases exists_eval_pos_of_gt hlead B with ⟨U, hU_gt, hU_pos⟩
  have hU_gt_all : ∀ r ∈ g.roots, r < U := fun r hr ↦ by
    rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr hr) with ⟨i, hi, rfl⟩
    have h0 : 0 < g.sortedRootsDesc.length := by omega
    exact lt_of_le_of_lt (sortedRootsDesc_antitone h0 hi (Nat.zero_le i))
      (by simpa only [B, h0, ↓reduceDIte] using hU_gt)
  have hg₁_pos := isPosLeadRealRooted_mul (isPosLeadRealRooted_X_sub_C U) hg
  have hg₁_roots : ((X - C U) * g).roots = U ::ₘ g.roots := by
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero U) hg.ne_zero), roots_X_sub_C,
      Multiset.singleton_add]
  have hg₁_nd : ((X - C U) * g).roots.Nodup :=
    hg₁_roots ▸ Multiset.nodup_cons.mpr ⟨fun hU ↦ lt_irrefl U (hU_gt_all U hU), hnd⟩
  have hg₁_sort : ((X - C U) * g).sortedRootsDesc = U :: g.sortedRootsDesc := by
    rw [sortedRootsDesc_def, sortedRootsDesc_def, hg₁_roots,
      Multiset.sort_cons U g.roots (· ≥ ·) fun r hr ↦ (hU_gt_all r hr).le]
  have hg₁_deg : ((X - C U) * g).natDegree = g.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero U) hg.ne_zero, natDegree_X_sub_C, add_comm]
  have hsign₁ : ∀ (k : ℕ) (hk : k < ((X - C U) * g).sortedRootsDesc.length),
      (0 : ℝ) ≤ (-1 : ℝ) ^ k * f.eval ((X - C U) * g).sortedRootsDesc[k] := fun k hk ↦ by
    cases k with
    | zero => simp [hg₁_sort, hU_pos.le]
    | succ j =>
      have hj : j < g.sortedRootsDesc.length := by rw [hg₁_sort, List.length_cons] at hk; omega
      simpa only [hg₁_sort, List.getElem_cons_succ] using hsign j hj
  rcases brandenInterlaces_of_eval_sortedRootsDesc_sign_nonneg hg₁_pos hg₁_nd hlead
      (by rw [hg₁_deg]; omega) hsign₁ with ⟨hf_pos, hf_int⟩
  have hint := hf_int.hasInterlacingRoots hf_pos.ne_zero hg₁_pos.ne_zero
  have hflen := length_sortedRootsDesc_of_splits hf_pos.splits
  have hglen := length_sortedRootsDesc_of_splits hg.splits
  refine ⟨hf_pos, brandenInterlaces_of_hasInterlacingRoots hg hf_pos
    ((hasInterlacingRoots_iff g f).mpr ⟨by omega, fun i hi hi' ↦ ?_, fun i hi hi' ↦ ?_⟩)⟩
  · simpa only [hg₁_sort, List.getElem_cons_succ] using
      ((hasInterlacingRoots_iff _ _).mp hint).2.2 i hi' (by rw [hg₁_sort, List.length_cons]; omega)
  · simpa only [hg₁_sort, List.getElem_cons_succ] using
      ((hasInterlacingRoots_iff _ _).mp hint).2.1 (i + 1) hi'
        (by rw [hg₁_sort, List.length_cons]; omega)

end SignAlternation

/-! ### Liu–Wang's interlacing theorem -/

section LiuWang

private lemma exists_coprime_reduction {f g F G a b c d : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (hF_lead : 0 < F.leadingCoeff) (hG_lead : 0 < G.leadingCoeff)
    (hF : F = a * f + b * g) (hG : G = c * f + d * g)
    (hdeg_FG : F.natDegree = G.natDegree ∨ F.natDegree = G.natDegree + 1)
    (hgf : g.BrandenInterlaces f)
    (hΔ : ∀ r : ℝ, G.eval r = 0 → 0 ≤ (a * d - b * c).eval r) :
    ∃ h f₀ g₀ F₀ G₀ : ℝ[X],
      h.IsPosLeadRealRooted ∧ f₀.IsPosLeadRealRooted ∧ g₀.IsPosLeadRealRooted ∧
      IsCoprime g₀ f₀ ∧ g₀.BrandenInterlaces f₀ ∧
      f = h * f₀ ∧ g = h * g₀ ∧ F = h * F₀ ∧ G = h * G₀ ∧
      F₀ = a * f₀ + b * g₀ ∧ G₀ = c * f₀ + d * g₀ ∧
      0 < F₀.leadingCoeff ∧ 0 < G₀.leadingCoeff ∧
      (F₀.natDegree = G₀.natDegree ∨ F₀.natDegree = G₀.natDegree + 1) ∧
      (∀ r : ℝ, G₀.eval r = 0 → 0 ≤ (a * d - b * c).eval r) ∧
      f.natDegree = h.natDegree + f₀.natDegree ∧
      g.natDegree = h.natDegree + g₀.natDegree ∧
      G.natDegree = h.natDegree + G₀.natDegree := by
  rcases exists_isCoprime_factor_of_isPosLeadRealRooted hg hf with
    ⟨h, g₀, f₀, hh, hg₀, hf₀, hcop, hg_eq, hf_eq⟩
  let F₀ : ℝ[X] := a * f₀ + b * g₀
  let G₀ : ℝ[X] := c * f₀ + d * g₀
  have hF_eq : F = h * F₀ := by rw [hF, hf_eq, hg_eq]; dsimp only [F₀]; ring
  have hG_eq : G = h * G₀ := by rw [hG, hf_eq, hg_eq]; dsimp only [G₀]; ring
  have hF₀_lead : 0 < F₀.leadingCoeff :=
    pos_of_mul_pos_right (by rwa [← leadingCoeff_mul, ← hF_eq]) hh.leadingCoeff_pos.le
  have hG₀_lead : 0 < G₀.leadingCoeff :=
    pos_of_mul_pos_right (by rwa [← leadingCoeff_mul, ← hG_eq]) hh.leadingCoeff_pos.le
  have hF₀_ne : F₀ ≠ 0 := leadingCoeff_ne_zero.mp hF₀_lead.ne'
  have hG₀_ne : G₀ ≠ 0 := leadingCoeff_ne_zero.mp hG₀_lead.ne'
  have hdegF : F.natDegree = h.natDegree + F₀.natDegree := by
    rw [hF_eq, natDegree_mul hh.ne_zero hF₀_ne]
  have hdegG : G.natDegree = h.natDegree + G₀.natDegree := by
    rw [hG_eq, natDegree_mul hh.ne_zero hG₀_ne]
  exact ⟨h, f₀, g₀, F₀, G₀, hh, hf₀, hg₀, hcop,
    (brandenInterlaces_mul_iff_of_isPosLeadRealRooted hh).mp (hg_eq ▸ hf_eq ▸ hgf),
    hf_eq, hg_eq, hF_eq, hG_eq, rfl, rfl, hF₀_lead, hG₀_lead, by omega,
    fun r hr ↦ hΔ r (by rw [hG_eq, eval_mul, hr, mul_zero]),
    by rw [hf_eq, natDegree_mul hh.ne_zero hf₀.ne_zero],
    by rw [hg_eq, natDegree_mul hh.ne_zero hg₀.ne_zero], hdegG⟩

private lemma isCoprime_left_of_const_left {g₀ f₀ d : ℝ[X]} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcop : IsCoprime g₀ f₀) : IsCoprime g₀ (C c₀ * f₀ + d * g₀) := by
  rcases hcop with ⟨u, v, huv⟩
  refine ⟨u - v * C c₀⁻¹ * d, v * C c₀⁻¹, ?_⟩
  calc (u - v * C c₀⁻¹ * d) * g₀ + v * C c₀⁻¹ * (C c₀ * f₀ + d * g₀)
      = u * g₀ + v * (C c₀⁻¹ * C c₀) * f₀ := by ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hc₀.ne', C_1, mul_one, huv]

private lemma isCoprime_right_of_const_right {g₀ f₀ c : ℝ[X]} {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hcop : IsCoprime g₀ f₀) : IsCoprime (c * f₀ + C d₀ * g₀) f₀ := by
  rcases hcop with ⟨u, v, huv⟩
  refine ⟨u * C d₀⁻¹, v - u * C d₀⁻¹ * c, ?_⟩
  calc u * C d₀⁻¹ * (c * f₀ + C d₀ * g₀) + (v - u * C d₀⁻¹ * c) * f₀
      = u * (C d₀⁻¹ * C d₀) * g₀ + v * f₀ := by ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hd₀.ne', C_1, mul_one, huv]

section ConstLeft

variable {f g F G a b d : ℝ[X]} {c₀ : ℝ}
  (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
  (hF_lead : 0 < F.leadingCoeff) (hG_lead : 0 < G.leadingCoeff)
  (hF : F = a * f + b * g) (hG : G = C c₀ * f + d * g)
  (hdeg_FG : F.natDegree = G.natDegree ∨ F.natDegree = G.natDegree + 1)
  (hgf : g.BrandenInterlaces f)
  (hc₀ : 0 < c₀) (hdeg_G : G.natDegree ≤ g.natDegree + 1)
  (hΔ : ∀ r : ℝ, G.eval r = 0 → 0 ≤ (a * d - b * C c₀).eval r)

include hf hg hF_lead hG_lead hF hG hdeg_FG hgf hc₀ hdeg_G hΔ in
/-- Case 1 of Liu–Wang's interlacing theorem: if `f, g` are positive-leading real-rooted with
`g ≪ f`, `F = a f + b g` and `G = c₀ f + d g` have positive leading coefficients with `c₀ > 0`,
`deg F ∈ {deg G, deg G + 1}`, `deg G ≤ deg g + 1`, and `(a d - b c₀)(r) ≥ 0` at every real root
`r` of `G`, then `G` and `F` are positive-leading real-rooted and `G ≪ F`. -/
theorem brandenInterlaces_of_det_nonneg_of_const_left :
    G.IsPosLeadRealRooted ∧ F.IsPosLeadRealRooted ∧ G.BrandenInterlaces F := by
  rcases exists_coprime_reduction hf hg hF_lead hG_lead hF hG hdeg_FG hgf hΔ with
    ⟨h, f₀, g₀, F₀, G₀, hh, hf₀, hg₀, hcop, h₀, _, _, hF_eq, hG_eq, hF₀_eq, hG₀_eq,
      hF₀_lead, hG₀_lead, hdeg_FG₀, hΔ₀, _, hdeg_g, hdeg_G_eq⟩
  have hG₀_ne : G₀ ≠ 0 := leadingCoeff_ne_zero.mp hG₀_lead.ne'
  have hg₀_nd : g₀.roots.Nodup :=
    (h₀.hasInterlacingRoots hg₀.ne_zero hf₀.ne_zero).nodup_left_of_isCoprime
      hg₀.ne_zero hf₀.ne_zero hcop
  have hsign_G : ∀ (k : ℕ) (hk : k < g₀.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ (k + 1) * G₀.eval g₀.sortedRootsDesc[k] := fun k hk ↦ by
    have hgr : g₀.eval g₀.sortedRootsDesc[k] = 0 :=
      (mem_roots hg₀.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
    have hGe : G₀.eval g₀.sortedRootsDesc[k] = c₀ * f₀.eval g₀.sortedRootsDesc[k] := by
      simp [hG₀_eq, hgr]
    rw [hGe, show (-1 : ℝ) ^ (k + 1) * (c₀ * f₀.eval g₀.sortedRootsDesc[k]) =
      c₀ * ((-1 : ℝ) ^ (k + 1) * f₀.eval g₀.sortedRootsDesc[k]) by ring]
    exact mul_pos hc₀
      (eval_sortedRootsDesc_right_sign_pos_of_brandenInterlaces_of_isCoprime hg₀ hf₀ hcop h₀ hk)
  have hdeg_gG_le : g₀.natDegree ≤ G₀.natDegree := by
    rcases Nat.eq_zero_or_pos g₀.sortedRootsDesc.length with hl0 | hlpos
    · have := length_sortedRootsDesc_of_splits hg₀.splits; omega
    · rcases exists_eval_pos_of_gt hG₀_lead g₀.sortedRootsDesc[0] with ⟨U, hU_gt, hU_pos⟩
      have hpair : (U :: g₀.sortedRootsDesc).Pairwise (· > ·) :=
        List.pairwise_cons.mpr ⟨fun r hr ↦ by
          rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
          exact (sortedRootsDesc_antitone hlpos hi (Nat.zero_le i)).trans_lt hU_gt,
          pairwise_gt_sortedRootsDesc_of_nodup hg₀_nd⟩
      have hneg : ∀ (k : ℕ) (hk : k + 1 < (U :: g₀.sortedRootsDesc).length),
          G₀.eval (U :: g₀.sortedRootsDesc)[k] *
            G₀.eval (U :: g₀.sortedRootsDesc)[k + 1] < 0 := fun k hk ↦ by
        cases k with
        | zero =>
          have h0 := hsign_G 0 hlpos
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          simp only [zero_add, pow_one, neg_mul, one_mul] at h0
          nlinarith
        | succ j =>
          have hj1 : j + 1 < g₀.sortedRootsDesc.length := by
            rw [List.length_cons] at hk; omega
          simp only [List.getElem_cons_succ]
          have h1 := mul_pos (hsign_G j (by omega)) (hsign_G (j + 1) hj1)
          have h2 := neg_one_pow_mul_succ (j + 1)
          nlinarith
      have hle := sub_one_le_natDegree_of_eval_mul_neg hpair hG₀_ne hneg
      have hglen := length_sortedRootsDesc_of_splits hg₀.splits
      simp only [List.length_cons, Nat.add_sub_cancel] at hle; omega
  have hdeg_G₀ : G₀.natDegree = g₀.natDegree ∨ G₀.natDegree = g₀.natDegree + 1 := by omega
  rcases brandenInterlaces_right_of_eval_sortedRootsDesc_sign hg₀ hg₀_nd hG₀_lead hdeg_G₀
    hsign_G with ⟨hG₀, hg₀G₀⟩
  have hcop_gG : IsCoprime g₀ G₀ := hG₀_eq ▸ isCoprime_left_of_const_left hc₀ hcop
  have hG₀_nd : G₀.roots.Nodup :=
    (hg₀G₀.hasInterlacingRoots hg₀.ne_zero hG₀.ne_zero).nodup_right_of_isCoprime
      hg₀.ne_zero hG₀.ne_zero hcop_gG
  have hsign_F : ∀ (k : ℕ) (hk : k < G₀.sortedRootsDesc.length),
      0 ≤ (-1 : ℝ) ^ (k + 1) * F₀.eval G₀.sortedRootsDesc[k] := fun k hk ↦ by
    set t := G₀.sortedRootsDesc[k]
    have hGt : G₀.eval t = 0 :=
      (mem_roots hG₀.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
    have hrel : c₀ * f₀.eval t = -(d.eval t * g₀.eval t) := by
      have hGt' : c₀ * f₀.eval t + d.eval t * g₀.eval t = 0 := by simpa [hG₀_eq] using hGt
      linarith
    have hmul : c₀ * ((-1 : ℝ) ^ (k + 1) * F₀.eval t) =
        (a * d - b * C c₀).eval t * ((-1 : ℝ) ^ k * g₀.eval t) := by
      have hFe : c₀ * F₀.eval t = -(a * d - b * C c₀).eval t * g₀.eval t := by
        simp only [hF₀_eq, eval_add, eval_mul, eval_sub, eval_C]
        calc c₀ * (a.eval t * f₀.eval t + b.eval t * g₀.eval t)
            = a.eval t * (c₀ * f₀.eval t) + b.eval t * c₀ * g₀.eval t := by ring
          _ = a.eval t * -(d.eval t * g₀.eval t) + b.eval t * c₀ * g₀.eval t := by rw [hrel]
          _ = -(a.eval t * d.eval t - b.eval t * c₀) * g₀.eval t := by ring
      calc c₀ * ((-1 : ℝ) ^ (k + 1) * F₀.eval t)
          = (-1 : ℝ) ^ (k + 1) * (c₀ * F₀.eval t) := by ring
        _ = (-1 : ℝ) ^ (k + 1) * (-(a * d - b * C c₀).eval t * g₀.eval t) := by rw [hFe]
        _ = (a * d - b * C c₀).eval t * ((-1 : ℝ) ^ k * g₀.eval t) := by rw [pow_succ]; ring
    have hg_pos : 0 < (-1 : ℝ) ^ k * g₀.eval t :=
      eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime hg₀ hG₀ hcop_gG hg₀G₀ hk
    exact nonneg_of_mul_nonneg_right (hmul ▸ mul_nonneg (hΔ₀ t hGt) hg_pos.le) hc₀
  rcases brandenInterlaces_right_of_eval_sortedRootsDesc_sign_nonneg hG₀ hG₀_nd hF₀_lead
    hdeg_FG₀ hsign_F with ⟨hF₀, hG₀F₀⟩
  rw [hG_eq, hF_eq]
  exact ⟨isPosLeadRealRooted_mul hh hG₀, isPosLeadRealRooted_mul hh hF₀, hG₀F₀.mul_common_left hh⟩

include hf hg hF_lead hG_lead hF hG hdeg_FG hgf hc₀ hdeg_G hΔ in
/-- Left real-rootedness projection of Case 1 of Liu–Wang's theorem (`G.IsPosLeadRealRooted`). -/
theorem isPosLeadRealRooted_left_of_det_nonneg_of_const_left : G.IsPosLeadRealRooted :=
  (brandenInterlaces_of_det_nonneg_of_const_left hf hg hF_lead hG_lead hF hG hdeg_FG hgf hc₀
    hdeg_G hΔ).1

include hf hg hF_lead hG_lead hF hG hdeg_FG hgf hc₀ hdeg_G hΔ in
/-- Right real-rootedness projection of Case 1 of Liu–Wang's theorem (`F.IsPosLeadRealRooted`). -/
theorem isPosLeadRealRooted_right_of_det_nonneg_of_const_left : F.IsPosLeadRealRooted :=
  (brandenInterlaces_of_det_nonneg_of_const_left hf hg hF_lead hG_lead hF hG hdeg_FG hgf hc₀
    hdeg_G hΔ).2.1

include hf hg hF_lead hG_lead hF hG hdeg_FG hgf hc₀ hdeg_G hΔ in
/-- Interlacing projection of Case 1 of Liu–Wang's theorem (`G ≪ F`). -/
theorem brandenInterlaces_only_of_det_nonneg_of_const_left : G.BrandenInterlaces F :=
  (brandenInterlaces_of_det_nonneg_of_const_left hf hg hF_lead hG_lead hF hG hdeg_FG hgf hc₀
    hdeg_G hΔ).2.2

end ConstLeft

section ConstRight

variable {f g F G a b c : ℝ[X]} {d₀ : ℝ}
  (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
  (hF_lead : 0 < F.leadingCoeff) (hG_lead : 0 < G.leadingCoeff)
  (hF : F = a * f + b * g) (hG : G = c * f + C d₀ * g)
  (hdeg_FG : F.natDegree = G.natDegree ∨ F.natDegree = G.natDegree + 1)
  (hgf : g.BrandenInterlaces f)
  (hd₀ : 0 < d₀) (hdeg_G : G.natDegree ≤ f.natDegree)
  (hΔ : ∀ r : ℝ, G.eval r = 0 → 0 ≤ (a * C d₀ - b * c).eval r)

include hf hg hF_lead hG_lead hF hG hdeg_FG hgf hd₀ hdeg_G hΔ in
/-- Case 2 of Liu–Wang's interlacing theorem: if `f, g` are positive-leading real-rooted with
`g ≪ f`, `F = a f + b g` and `G = c f + d₀ g` have positive leading coefficients with `d₀ > 0`,
`deg F ∈ {deg G, deg G + 1}`, `deg G ≤ deg f`, and `(a d₀ - b c)(r) ≥ 0` at every real root `r`
of `G`, then `G` and `F` are positive-leading real-rooted and `G ≪ F`. -/
theorem brandenInterlaces_of_det_nonneg_of_const_right :
    G.IsPosLeadRealRooted ∧ F.IsPosLeadRealRooted ∧ G.BrandenInterlaces F := by
  rcases exists_coprime_reduction hf hg hF_lead hG_lead hF hG hdeg_FG hgf hΔ with
    ⟨h, f₀, g₀, F₀, G₀, hh, hf₀, hg₀, hcop, h₀, _, _, hF_eq, hG_eq, hF₀_eq, hG₀_eq,
      hF₀_lead, hG₀_lead, hdeg_FG₀, hΔ₀, hdeg_f, _, hdeg_G_eq⟩
  have hG₀_ne : G₀ ≠ 0 := leadingCoeff_ne_zero.mp hG₀_lead.ne'
  have hf₀_nd : f₀.roots.Nodup :=
    (h₀.hasInterlacingRoots hg₀.ne_zero hf₀.ne_zero).nodup_right_of_isCoprime
      hg₀.ne_zero hf₀.ne_zero hcop
  have hsign_G : ∀ (k : ℕ) (hk : k < f₀.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * G₀.eval f₀.sortedRootsDesc[k] := fun k hk ↦ by
    have hfr : f₀.eval f₀.sortedRootsDesc[k] = 0 :=
      (mem_roots hf₀.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
    have hGe : G₀.eval f₀.sortedRootsDesc[k] = d₀ * g₀.eval f₀.sortedRootsDesc[k] := by
      simp [hG₀_eq, hfr]
    rw [hGe, show (-1 : ℝ) ^ k * (d₀ * g₀.eval f₀.sortedRootsDesc[k]) =
      d₀ * ((-1 : ℝ) ^ k * g₀.eval f₀.sortedRootsDesc[k]) by ring]
    exact mul_pos hd₀
      (eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime hg₀ hf₀ hcop h₀ hk)
  have hdeg_fG_le : f₀.natDegree - 1 ≤ G₀.natDegree := by
    have hneg : ∀ (k : ℕ) (hk : k + 1 < f₀.sortedRootsDesc.length),
        G₀.eval f₀.sortedRootsDesc[k] * G₀.eval f₀.sortedRootsDesc[k + 1] < 0 := fun k hk ↦ by
      have h1 := mul_pos (hsign_G k (by omega)) (hsign_G (k + 1) hk)
      have h2 := neg_one_pow_mul_succ k
      nlinarith
    have hle := sub_one_le_natDegree_of_eval_mul_neg
      (pairwise_gt_sortedRootsDesc_of_nodup hf₀_nd) hG₀_ne hneg
    have hflen := length_sortedRootsDesc_of_splits hf₀.splits
    omega
  have hdeg_G₀ : f₀.natDegree = G₀.natDegree ∨ f₀.natDegree = G₀.natDegree + 1 := by omega
  rcases brandenInterlaces_of_eval_sortedRootsDesc_sign hf₀ hf₀_nd hG₀_lead hdeg_G₀
    hsign_G with ⟨hG₀, hG₀f₀⟩
  have hcop_Gf : IsCoprime G₀ f₀ := hG₀_eq ▸ isCoprime_right_of_const_right hd₀ hcop
  have hG₀_nd : G₀.roots.Nodup :=
    (hG₀f₀.hasInterlacingRoots hG₀.ne_zero hf₀.ne_zero).nodup_left_of_isCoprime
      hG₀.ne_zero hf₀.ne_zero hcop_Gf
  have hsign_F : ∀ (k : ℕ) (hk : k < G₀.sortedRootsDesc.length),
      0 ≤ (-1 : ℝ) ^ (k + 1) * F₀.eval G₀.sortedRootsDesc[k] := fun k hk ↦ by
    set t := G₀.sortedRootsDesc[k]
    have hGt : G₀.eval t = 0 :=
      (mem_roots hG₀.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
    have hrel : d₀ * g₀.eval t = -(c.eval t * f₀.eval t) := by
      have hGt' : c.eval t * f₀.eval t + d₀ * g₀.eval t = 0 := by simpa [hG₀_eq] using hGt
      linarith
    have hmul : d₀ * ((-1 : ℝ) ^ (k + 1) * F₀.eval t) =
        (a * C d₀ - b * c).eval t * ((-1 : ℝ) ^ (k + 1) * f₀.eval t) := by
      have hFe : d₀ * F₀.eval t = (a * C d₀ - b * c).eval t * f₀.eval t := by
        simp only [hF₀_eq, eval_add, eval_mul, eval_sub, eval_C]
        calc d₀ * (a.eval t * f₀.eval t + b.eval t * g₀.eval t)
            = a.eval t * d₀ * f₀.eval t + b.eval t * (d₀ * g₀.eval t) := by ring
          _ = a.eval t * d₀ * f₀.eval t + b.eval t * -(c.eval t * f₀.eval t) := by rw [hrel]
          _ = (a.eval t * d₀ - b.eval t * c.eval t) * f₀.eval t := by ring
      calc d₀ * ((-1 : ℝ) ^ (k + 1) * F₀.eval t)
          = (-1 : ℝ) ^ (k + 1) * (d₀ * F₀.eval t) := by ring
        _ = (-1 : ℝ) ^ (k + 1) * ((a * C d₀ - b * c).eval t * f₀.eval t) := by rw [hFe]
        _ = (a * C d₀ - b * c).eval t * ((-1 : ℝ) ^ (k + 1) * f₀.eval t) := by ring
    have hf_pos : 0 < (-1 : ℝ) ^ (k + 1) * f₀.eval t :=
      eval_sortedRootsDesc_right_sign_pos_of_brandenInterlaces_of_isCoprime hG₀ hf₀ hcop_Gf
        hG₀f₀ hk
    exact nonneg_of_mul_nonneg_right (hmul ▸ mul_nonneg (hΔ₀ t hGt) hf_pos.le) hd₀
  rcases brandenInterlaces_right_of_eval_sortedRootsDesc_sign_nonneg hG₀ hG₀_nd hF₀_lead
    hdeg_FG₀ hsign_F with ⟨hF₀, hG₀F₀⟩
  rw [hG_eq, hF_eq]
  exact ⟨isPosLeadRealRooted_mul hh hG₀, isPosLeadRealRooted_mul hh hF₀, hG₀F₀.mul_common_left hh⟩

include hf hg hF_lead hG_lead hF hG hdeg_FG hgf hd₀ hdeg_G hΔ in
/-- Left real-rootedness projection of Case 2 of Liu–Wang's theorem (`G.IsPosLeadRealRooted`). -/
theorem isPosLeadRealRooted_left_of_det_nonneg_of_const_right : G.IsPosLeadRealRooted :=
  (brandenInterlaces_of_det_nonneg_of_const_right hf hg hF_lead hG_lead hF hG hdeg_FG hgf hd₀
    hdeg_G hΔ).1

include hf hg hF_lead hG_lead hF hG hdeg_FG hgf hd₀ hdeg_G hΔ in
/-- Right real-rootedness projection of Case 2 of Liu–Wang's theorem (`F.IsPosLeadRealRooted`). -/
theorem isPosLeadRealRooted_right_of_det_nonneg_of_const_right : F.IsPosLeadRealRooted :=
  (brandenInterlaces_of_det_nonneg_of_const_right hf hg hF_lead hG_lead hF hG hdeg_FG hgf hd₀
    hdeg_G hΔ).2.1

include hf hg hF_lead hG_lead hF hG hdeg_FG hgf hd₀ hdeg_G hΔ in
/-- Interlacing projection of Case 2 of Liu–Wang's theorem (`G ≪ F`). -/
theorem brandenInterlaces_only_of_det_nonneg_of_const_right : G.BrandenInterlaces F :=
  (brandenInterlaces_of_det_nonneg_of_const_right hf hg hF_lead hG_lead hF hG hdeg_FG hgf hd₀
    hdeg_G hΔ).2.2

end ConstRight

section Unified

variable {f g F G a b c d : ℝ[X]}
  (hf_lead : 0 < f.leadingCoeff) (hg_lead : 0 < g.leadingCoeff)
  (hF_lead : 0 < F.leadingCoeff) (hG_lead : 0 < G.leadingCoeff)
  (hF : F = a * f + b * g) (hG : G = c * f + d * g)
  (hdeg_FG : F.natDegree = G.natDegree ∨ F.natDegree = G.natDegree + 1)
  (hf_splits : f.Splits) (hg_splits : g.Splits)
  (hgf : g.BrandenInterlaces f)
  (hΔ : ∀ r : ℝ, G.eval r = 0 → 0 ≤ (a * d - b * c).eval r)
  (hcase : (∃ c₀ : ℝ, 0 < c₀ ∧ c = C c₀ ∧ G.natDegree ≤ g.natDegree + 1) ∨
    (∃ d₀ : ℝ, 0 < d₀ ∧ d = C d₀ ∧ G.natDegree ≤ f.natDegree))

include hf_lead hg_lead hF_lead hG_lead hF hG hdeg_FG hf_splits hg_splits hgf hΔ hcase in
/-- Liu–Wang's interlacing theorem: let `f, g, F, G ∈ ℝ[X]` have strictly positive leading
coefficients with `F = a f + b g`, `G = c f + d g`, `deg F ∈ {deg G, deg G + 1}`, `f` and `g`
real-rooted with `g ≪ f`, and `(a d - b c)(r) ≥ 0` at every real root `r` of `G`. If either `c`
is a positive constant with `deg G ≤ deg g + 1`, or `d` is a positive constant with
`deg G ≤ deg f`, then `G` and `F` are positive-leading real-rooted and `G ≪ F`. -/
theorem brandenInterlaces_of_liuWang :
    G.IsPosLeadRealRooted ∧ F.IsPosLeadRealRooted ∧ G.BrandenInterlaces F := by
  have hf : f.IsPosLeadRealRooted := (isPosLeadRealRooted_iff f).mpr ⟨hf_splits, hf_lead⟩
  have hg : g.IsPosLeadRealRooted := (isPosLeadRealRooted_iff g).mpr ⟨hg_splits, hg_lead⟩
  rcases hcase with ⟨c₀, hc₀, rfl, hdeg_G⟩ | ⟨d₀, hd₀, rfl, hdeg_G⟩
  · exact brandenInterlaces_of_det_nonneg_of_const_left hf hg hF_lead hG_lead hF hG hdeg_FG hgf
      hc₀ hdeg_G hΔ
  · exact brandenInterlaces_of_det_nonneg_of_const_right hf hg hF_lead hG_lead hF hG hdeg_FG hgf
      hd₀ hdeg_G hΔ

include hf_lead hg_lead hF_lead hG_lead hF hG hdeg_FG hf_splits hg_splits hgf hΔ hcase in
/-- Left splitting projection of Liu–Wang's interlacing theorem (`G.Splits`). -/
theorem splits_left_of_liuWang : G.Splits :=
  (brandenInterlaces_of_liuWang hf_lead hg_lead hF_lead hG_lead hF hG hdeg_FG hf_splits hg_splits
    hgf hΔ hcase).1.splits

include hf_lead hg_lead hF_lead hG_lead hF hG hdeg_FG hf_splits hg_splits hgf hΔ hcase in
/-- Right splitting projection of Liu–Wang's interlacing theorem (`F.Splits`). -/
theorem splits_right_of_liuWang : F.Splits :=
  (brandenInterlaces_of_liuWang hf_lead hg_lead hF_lead hG_lead hF hG hdeg_FG hf_splits hg_splits
    hgf hΔ hcase).2.1.splits

include hf_lead hg_lead hF_lead hG_lead hF hG hdeg_FG hf_splits hg_splits hgf hΔ hcase in
/-- Interlacing projection of Liu–Wang's interlacing theorem (`G ≪ F`). -/
theorem brandenInterlaces_only_of_liuWang : G.BrandenInterlaces F :=
  (brandenInterlaces_of_liuWang hf_lead hg_lead hF_lead hG_lead hF hG hdeg_FG hf_splits hg_splits
    hgf hΔ hcase).2.2

end Unified

end LiuWang

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness for Case 1 of Liu–Wang's theorem: applying `a = X`, `b = -1`, `c₀ = 1`,
`d = X` to `g = X + 2 ≪ (X + 1)(X + 3) = f` yields `2 X^2 + 6 X + 3 ≪ X^3 + 4 X^2 + 2 X - 2`. -/
theorem liuWang_witness_const_left :
    (C 2 * X ^ 2 + C 6 * X + C 3 : ℝ[X]).IsPosLeadRealRooted ∧
      (X ^ 3 + C 4 * X ^ 2 + C 2 * X - C 2 : ℝ[X]).IsPosLeadRealRooted ∧
      (C 2 * X ^ 2 + C 6 * X + C 3 : ℝ[X]).BrandenInterlaces
        (X ^ 3 + C 4 * X ^ 2 + C 2 * X - C 2) := by
  set f : ℝ[X] := (X + C 1) * (X + C 3)
  set g : ℝ[X] := X + C 2
  set F : ℝ[X] := X ^ 3 + C 4 * X ^ 2 + C 2 * X - C 2
  set G : ℝ[X] := C 2 * X ^ 2 + C 6 * X + C 3
  have hf : f.IsPosLeadRealRooted :=
    isPosLeadRealRooted_mul (isPosLeadRealRooted_X_add_C 1) (isPosLeadRealRooted_X_add_C 3)
  have hg : g.IsPosLeadRealRooted := isPosLeadRealRooted_X_add_C 2
  have hG_deg : G.natDegree = 2 := by
    have h1 : (C 2 * X ^ 2 + C 6 * X : ℝ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;>
        simp [natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0),
          natDegree_C_mul (by norm_num : (6 : ℝ) ≠ 0)]
    rw [show G = (C 2 * X ^ 2 + C 6 * X) + C 3 from rfl,
      natDegree_add_eq_left_of_natDegree_lt (by rw [h1, natDegree_C]; omega), h1]
  have hG_lead : 0 < G.leadingCoeff := by
    rw [leadingCoeff, hG_deg]; simp [G]
  have hF_deg : F.natDegree = 3 := by
    have h2 : (X ^ 3 + C 4 * X ^ 2 : ℝ[X]).natDegree = 3 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;>
        simp [natDegree_C_mul (by norm_num : (4 : ℝ) ≠ 0)]
    have h1 : (X ^ 3 + C 4 * X ^ 2 + C 2 * X : ℝ[X]).natDegree = 3 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by
        rw [h2, natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), natDegree_X]; omega), h2]
    rw [show F = (X ^ 3 + C 4 * X ^ 2 + C 2 * X) - C 2 from rfl,
      natDegree_sub_eq_left_of_natDegree_lt (by rw [h1, natDegree_C]; omega), h1]
  have hF_lead : 0 < F.leadingCoeff := by
    rw [leadingCoeff, hF_deg]; simp [F]
  have hg_deg : g.natDegree = 1 := by simp [g]
  have hF_eq : F = X * f + (-1) * g := by
    simp only [F, f, g, map_ofNat, C_1]; ring
  have hG_eq : G = C 1 * f + X * g := by
    simp only [G, f, g, map_ofNat, C_1]; ring
  exact brandenInterlaces_of_det_nonneg_of_const_left hf hg hF_lead hG_lead hF_eq hG_eq
    (Or.inr (by omega)) brandenInterlaces_X_add_two_mul zero_lt_one (by omega)
    fun r _ ↦ by simp only [eval_sub, eval_mul, eval_X, eval_neg, eval_one, eval_C]; nlinarith

/-- Non-vacuity witness for Case 2 of Liu–Wang's theorem (where `c = -1` is negative so Case 1
does not apply): applying `a = 2`, `b = X`, `c = -1`, `d₀ = 2` to `g = X + 2 ≪ X + 1 = f` yields
`X + 3 ≪ X^2 + 4 X + 2`. -/
theorem liuWang_witness_const_right :
    (X + C 3 : ℝ[X]).IsPosLeadRealRooted ∧
      (X ^ 2 + C 4 * X + C 2 : ℝ[X]).IsPosLeadRealRooted ∧
      (X + C 3 : ℝ[X]).BrandenInterlaces (X ^ 2 + C 4 * X + C 2) := by
  set f : ℝ[X] := X + C 1
  set g : ℝ[X] := X + C 2
  set F : ℝ[X] := X ^ 2 + C 4 * X + C 2
  set G : ℝ[X] := X + C 3
  have hf : f.IsPosLeadRealRooted := isPosLeadRealRooted_X_add_C 1
  have hg : g.IsPosLeadRealRooted := isPosLeadRealRooted_X_add_C 2
  have hgf : g.BrandenInterlaces f := brandenInterlaces_of_hasInterlacingRoots hg hf
    ((hasInterlacingRoots_iff g f).mpr ⟨Or.inl (by
        simp only [f, g, sortedRootsDesc_X_add_C, List.length_singleton]),
      fun i hi _ ↦ by
        simp only [g, f, sortedRootsDesc_X_add_C, List.length_singleton] at hi ⊢
        have : i = 0 := by omega
        subst this; norm_num,
      fun i _ hi' ↦ by
        simp only [f, sortedRootsDesc_X_add_C, List.length_singleton] at hi'
        omega⟩)
  have hF_deg : F.natDegree = 2 := by
    have h1 : (X ^ 2 + C 4 * X : ℝ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;>
        simp [natDegree_C_mul (by norm_num : (4 : ℝ) ≠ 0)]
    rw [show F = (X ^ 2 + C 4 * X) + C 2 from rfl,
      natDegree_add_eq_left_of_natDegree_lt (by rw [h1, natDegree_C]; omega), h1]
  have hF_lead : 0 < F.leadingCoeff := by
    rw [leadingCoeff, hF_deg]; simp [F]
  have hG_deg : G.natDegree = 1 := by simp [G]
  have hG_lead : 0 < G.leadingCoeff := (isPosLeadRealRooted_X_add_C 3).leadingCoeff_pos
  have hf_deg : f.natDegree = 1 := by simp [f]
  have hF_eq : F = C 2 * f + X * g := by
    simp only [F, f, g, map_ofNat, C_1]; ring
  have hG_eq : G = (-C 1) * f + C 2 * g := by
    simp only [G, f, g, map_ofNat, C_1]; ring
  exact brandenInterlaces_of_liuWang hf.leadingCoeff_pos hg.leadingCoeff_pos hF_lead hG_lead
    hF_eq hG_eq (Or.inr (by omega)) hf.splits hg.splits hgf
    (fun r hr ↦ by
      simp only [G, eval_add, eval_X, eval_C] at hr
      simp only [eval_sub, eval_mul, eval_X, eval_neg, eval_C]
      linarith)
    (Or.inr ⟨2, by norm_num, rfl, by omega⟩)

end Witnesses

end Polynomial
