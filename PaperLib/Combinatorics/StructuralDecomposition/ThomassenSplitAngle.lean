module

public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenFaceLift

/-!
# Split-Direction Selection for Thomassen Uncontraction

Proves the angular geometry lemmas selecting a valid split vector `u : ℂ` for vertex
uncontraction in Thomassen's convex drawing proof:

* `SimpleGraph.exists_split_dir_interior`: split direction for an interior vertex fan (`z ∉ outer`)
  when `N_G(y) \ {x}` is a contiguous arc `[p, q]`.
* `SimpleGraph.exists_split_dir_outer_inner`: split direction for an outer vertex fan (`z ∈ outer`)
  when both outer neighbors `0` and `d - 1` belong to `N_G(x)`.
* `SimpleGraph.exists_split_dir_outer_boundary`: split direction for an outer vertex fan
  (`z ∈ outer`) when `0 ∈ N_G(x)` and `d - 1 ∉ N_G(x)`.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set

section AngleHelpers

lemma cross2D_exp_mul_I (θ₁ θ₂ : ℝ) :
    cross2D (Complex.exp (↑θ₁ * I)) (Complex.exp (↑θ₂ * I)) = Real.sin (θ₂ - θ₁) := by
  rw [cross2D_def, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_sub]
  ring

lemma cross2D_exp_I_right (θ : ℝ) (z : ℂ) :
    cross2D (Complex.exp (↑θ * I)) z = ‖z‖ * Real.sin (z.arg - θ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  have hz : (↑‖z‖ : ℂ) * Complex.exp (↑z.arg * I) = ‖z‖ • Complex.exp (↑z.arg * I) :=
    Complex.real_smul.symm
  rw [hz, cross2D_smul_right, cross2D_exp_mul_I]

lemma cross2D_eq_norm_mul_sin (z w : ℂ) :
    cross2D z w = ‖z‖ * ‖w‖ * Real.sin (w.arg - z.arg) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I w]
  have hz : (↑‖z‖ : ℂ) * Complex.exp (↑z.arg * I) = ‖z‖ • Complex.exp (↑z.arg * I) :=
    Complex.real_smul.symm
  have hw : (↑‖w‖ : ℂ) * Complex.exp (↑w.arg * I) = ‖w‖ • Complex.exp (↑w.arg * I) :=
    Complex.real_smul.symm
  rw [hz, hw, cross2D_smul_left, cross2D_smul_right, cross2D_exp_mul_I, mul_assoc]

lemma cross2D_mul_right_scale (a b e : ℂ) :
    cross2D (a * e) (b * e) = (e.re ^ 2 + e.im ^ 2) * cross2D a b := by
  simp only [cross2D_def, Complex.mul_re, Complex.mul_im]
  ring

lemma lt_pi_of_sin_pos_of_lt_two_pi {x : ℝ}
    (h2 : x < 2 * Real.pi) (hs : 0 < Real.sin x) : x < Real.pi := by
  by_contra hge
  push Not at hge
  have hsn : 0 ≤ Real.sin (x - Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have heq : Real.sin x = -Real.sin (x - Real.pi) := by
    have := Real.sin_add_pi (x - Real.pi)
    rw [sub_add_cancel] at this; exact this
  linarith

lemma exists_mem_Ioo_avoiding {lo hi : ℝ} (hlt : lo < hi) (S : Finset ℝ) :
    ∃ t ∈ Set.Ioo lo hi, t ∉ S := by
  have hinf : (Set.Ioo lo hi \ (S : Set ℝ)).Infinite :=
    (Set.Ioo_infinite hlt).sdiff S.finite_toSet
  obtain ⟨t, ht1, ht2⟩ := hinf.nonempty
  exact ⟨t, ht1, fun hm ↦ ht2 hm⟩

end AngleHelpers

section InteriorDirection

/-- Existence of a valid split direction `u : ℂ` for an interior vertex fan whose `y`-neighbors
form the contiguous interval `[p, q]` (`p < q`) and whose `x`-neighbors have size at least `2`
and avoid `(p, q)`. -/
theorem exists_split_dir_interior {d : ℕ} (hd : 3 ≤ d) {r : Fin d → ℂ} (hr0 : ∀ i, r i ≠ 0)
    (hmono : StrictMono (fun i ↦ (r i).arg))
    (hstep : ∀ i : Fin d, 0 < cross2D (r i) (r ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩))
    {p q : Fin d} (hpq : p < q) (hpA hqA : Prop)
    (hA_ge2 : ∃ i₁ i₂ : Fin d, i₁ ≠ i₂ ∧
      (i₁ < p ∨ q < i₁ ∨ (hpA ∧ i₁ = p) ∨ (hqA ∧ i₁ = q)) ∧
      (i₂ < p ∨ q < i₂ ∨ (hpA ∧ i₂ = p) ∨ (hqA ∧ i₂ = q))) :
    ∃ u : ℂ, u ≠ 0 ∧
      (∀ i : Fin d, cross2D u (r i) ≠ 0) ∧
      0 < cross2D (r p) u ∧
      (¬ hpA → 0 < cross2D (r ⟨(p.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩) u) ∧
      0 < cross2D u (r q) ∧
      (¬ hqA → 0 < cross2D u (r ⟨(q.val + 1) % d, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i j : Fin d, i ≠ j → p ≤ j → j ≤ q →
        (i < p ∨ q < i ∨ (hpA ∧ i = p) ∨ (hqA ∧ i = q)) →
        ¬ (cross2D (r i) u * cross2D (r i) (r j) < 0 ∧
           0 < cross2D u (r i) * cross2D u (r j))) := by
  classical
  have hp_lt := p.isLt
  have hq_lt := q.isLt
  have hpq_v : p.val < q.val := Fin.lt_def.mp hpq
  let α : Fin d → ℝ := fun i ↦ (r i).arg
  have hα_range : ∀ i : Fin d, -Real.pi < α i ∧ α i ≤ Real.pi := fun i ↦
    ⟨Complex.neg_pi_lt_arg (r i), Complex.arg_le_pi (r i)⟩
  let ψ : Fin d → ℝ := fun i ↦ if p ≤ i then α i - α p else α i - α p + 2 * Real.pi
  have hψ_p : ψ p = 0 := by simp [ψ]
  have hψ_range : ∀ i : Fin d, 0 ≤ ψ i ∧ ψ i < 2 * Real.pi := fun i ↦ by
    dsimp only [ψ]
    have h1 := hα_range i
    have h2 := hα_range p
    split_ifs with h
    · have hle : α p ≤ α i := hmono.monotone h
      constructor <;> linarith
    · have hlt : α i < α p := hmono (lt_of_not_ge h)
      constructor <;> linarith
  have hψ_sub_sin : ∀ (i : Fin d) (t : ℝ),
      Real.sin (α i - (α p + t)) = Real.sin (ψ i - t) := fun i t ↦ by
    dsimp only [ψ]
    split_ifs with h
    · ring_nf
    · rw [show α i - (α p + t) = (α i - α p + 2 * Real.pi - t) - 2 * Real.pi by ring,
        Real.sin_sub_two_pi]
  have hψ_diff_sin : ∀ i j : Fin d,
      Real.sin (α j - α i) = Real.sin (ψ j - ψ i) := fun i j ↦ by
    dsimp only [ψ]
    split_ifs with hj hi
    · ring_nf
    · rw [show α j - α i = (α j - α p - (α i - α p + 2 * Real.pi)) + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
    · rw [show α j - α i = (α j - α p + 2 * Real.pi - (α i - α p)) - 2 * Real.pi by ring,
        Real.sin_sub_two_pi]
    · ring_nf
  have hψ_lt_of_le_lt : ∀ {i j : Fin d}, p ≤ i → i < j → ψ i < ψ j := fun {i j} hpi hij ↦ by
    dsimp only [ψ]
    have hpj : p ≤ j := le_trans hpi hij.le
    simp only [hpi, hpj, ite_true]
    have := hmono hij; linarith
  have hψ_lt_of_lt_lt : ∀ {i j : Fin d}, i < j → j < p → ψ i < ψ j := fun {i j} hij hjp ↦ by
    dsimp only [ψ]
    have h1 : ¬ p ≤ i := not_le_of_gt (hij.trans hjp)
    have h2 : ¬ p ≤ j := not_le_of_gt hjp
    simp only [h1, h2, ite_false]
    have := hmono hij; linarith
  have hψ_le_lt_wrap : ∀ {i j : Fin d}, p ≤ i → j < p → ψ i < ψ j := fun {i j} hpi hjp ↦ by
    dsimp only [ψ]
    have h2 : ¬ p ≤ j := not_le_of_gt hjp
    simp only [hpi, h2, ite_true, ite_false]
    have h1 := hα_range i; have h2' := hα_range j; linarith
  have hψ_q_pos : 0 < ψ q := by rw [← hψ_p]; exact hψ_lt_of_le_lt le_rfl hpq
  let pPrev : Fin d := ⟨(p.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
  let qNext : Fin d := ⟨(q.val + 1) % d, Nat.mod_lt _ (by omega)⟩
  have hpPrev_succ : (⟨(pPrev.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = p := by
    apply Fin.ext; dsimp only [pPrev]
    by_cases hp0 : p.val = 0
    · have h1 : (0 + d - 1) % d = d - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hp0, h1, show d - 1 + 1 = d by omega, Nat.mod_self]
    · have h1 : (p.val + d - 1) % d = p.val - 1 := by
        rw [show p.val + d - 1 = d + (p.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show p.val - 1 + 1 = p.val by omega, Nat.mod_eq_of_lt hp_lt]
  have hpPrev_out : ¬ hpA → (pPrev < p ∨ q < pPrev) := by
    intro hnp
    by_cases hp0 : p.val = 0
    · right
      have hpv : pPrev.val = d - 1 := by
        dsimp only [pPrev]; rw [hp0, zero_add, Nat.mod_eq_of_lt (by omega)]
      by_contra hle; push Not at hle
      have hqd : q.val = d - 1 := by have := Fin.le_def.mp hle; omega
      rcases hA_ge2 with ⟨i₁, i₂, hne, h1, h2⟩
      have hsub : ∀ i : Fin d, (i < p ∨ q < i ∨ (hpA ∧ i = p) ∨ (hqA ∧ i = q)) → i = q := by
        intro i hi
        rcases hi with h | h | ⟨h, _⟩ | ⟨_, h⟩
        · exfalso; have := Fin.lt_def.mp h; omega
        · exfalso; have := Fin.lt_def.mp h; have := i.isLt; omega
        · exact (hnp h).elim
        · exact h
      exact hne ((hsub i₁ h1).trans (hsub i₂ h2).symm)
    · left
      have hpv : pPrev.val = p.val - 1 := by
        dsimp only [pPrev]
        rw [show p.val + d - 1 = d + (p.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      exact Fin.lt_def.mpr (by omega)
  have hqNext_out : ¬ hqA → (qNext < p ∨ q < qNext) := by
    intro hnq
    by_cases hqd : q.val + 1 = d
    · left
      have hqv : qNext.val = 0 := by dsimp only [qNext]; rw [hqd, Nat.mod_self]
      by_contra hle; push Not at hle
      have hp0 : p.val = 0 := by have := Fin.le_def.mp hle; omega
      rcases hA_ge2 with ⟨i₁, i₂, hne, h1, h2⟩
      have hsub : ∀ i : Fin d, (i < p ∨ q < i ∨ (hpA ∧ i = p) ∨ (hqA ∧ i = q)) → i = p := by
        intro i hi
        rcases hi with h | h | ⟨_, h⟩ | ⟨h, _⟩
        · exfalso; have := Fin.lt_def.mp h; omega
        · exfalso; have := Fin.lt_def.mp h; have := i.isLt; omega
        · exact h
        · exact (hnq h).elim
      exact hne ((hsub i₁ h1).trans (hsub i₂ h2).symm)
    · right
      have hqv : qNext.val = q.val + 1 := by
        dsimp only [qNext]; rw [Nat.mod_eq_of_lt (by omega)]
      exact Fin.lt_def.mpr (by omega)
  have hδ1_lt_pi : ¬ hpA → 0 < 2 * Real.pi - ψ pPrev ∧ 2 * Real.pi - ψ pPrev < Real.pi := by
    intro hnp
    have h0 : 0 < 2 * Real.pi - ψ pPrev := by linarith [(hψ_range pPrev).2]
    have h2 : 2 * Real.pi - ψ pPrev < 2 * Real.pi := by
      have hpos : 0 < ψ pPrev := by
        rcases hpPrev_out hnp with hlt | hgt
        · rw [← hψ_p]; exact hψ_le_lt_wrap le_rfl hlt
        · rw [← hψ_p]; exact hψ_lt_of_le_lt le_rfl (hpq.trans hgt)
      linarith
    have hcr := hstep pPrev
    rw [hpPrev_succ, cross2D_eq_norm_mul_sin] at hcr
    change 0 < ‖r pPrev‖ * ‖r p‖ * Real.sin (α p - α pPrev) at hcr
    rw [hψ_diff_sin, hψ_p, zero_sub] at hcr
    have hsin_eq : Real.sin (-ψ pPrev) = Real.sin (2 * Real.pi - ψ pPrev) := by
      rw [show -ψ pPrev = (2 * Real.pi - ψ pPrev) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
    rw [hsin_eq] at hcr
    have hnorm : 0 < ‖r pPrev‖ * ‖r p‖ :=
      mul_pos (norm_pos_iff.mpr (hr0 pPrev)) (norm_pos_iff.mpr (hr0 p))
    exact ⟨h0, lt_pi_of_sin_pos_of_lt_two_pi h2 (pos_of_mul_pos_right hcr hnorm.le)⟩
  have hδ2_lt_pi : ¬ hqA → 0 < ψ qNext - ψ q ∧ ψ qNext - ψ q < Real.pi := by
    intro hnq
    have h0 : 0 < ψ qNext - ψ q := by
      rcases hqNext_out hnq with hlt | hgt
      · have := hψ_le_lt_wrap hpq.le hlt; linarith
      · have := hψ_lt_of_le_lt hpq.le hgt; linarith
    have h2 : ψ qNext - ψ q < 2 * Real.pi := by linarith [(hψ_range qNext).2, hψ_q_pos]
    have hcr := hstep q
    change 0 < cross2D (r q) (r qNext) at hcr
    rw [cross2D_eq_norm_mul_sin] at hcr
    change 0 < ‖r q‖ * ‖r qNext‖ * Real.sin (α qNext - α q) at hcr
    rw [hψ_diff_sin] at hcr
    have hnorm : 0 < ‖r q‖ * ‖r qNext‖ :=
      mul_pos (norm_pos_iff.mpr (hr0 q)) (norm_pos_iff.mpr (hr0 qNext))
    exact ⟨h0, lt_pi_of_sin_pos_of_lt_two_pi h2 (pos_of_mul_pos_right hcr hnorm.le)⟩
  let δ₁ : ℝ := if hpA then 0 else 2 * Real.pi - ψ pPrev
  let δ₂ : ℝ := if hqA then 0 else ψ qNext - ψ q
  have hδ₁_bounds : 0 ≤ δ₁ ∧ δ₁ < Real.pi := by
    dsimp only [δ₁]; split_ifs with h
    · exact ⟨le_rfl, Real.pi_pos⟩
    · exact ⟨(hδ1_lt_pi h).1.le, (hδ1_lt_pi h).2⟩
  have hδ₂_bounds : 0 ≤ δ₂ ∧ δ₂ < Real.pi := by
    dsimp only [δ₂]; split_ifs with h
    · exact ⟨le_rfl, Real.pi_pos⟩
    · exact ⟨(hδ2_lt_pi h).1.le, (hδ2_lt_pi h).2⟩
  have hsum_lt : ψ q + δ₂ < 2 * Real.pi - δ₁ := by
    by_cases hp : hpA <;> by_cases hq : hqA <;> simp only [δ₁, δ₂, hp, hq, ite_true, ite_false]
    · linarith [(hψ_range q).2]
    · linarith [(hψ_range qNext).2]
    · rcases hpPrev_out hp with hlt | hgt
      · have := hψ_le_lt_wrap hpq.le hlt; linarith
      · have := hψ_lt_of_le_lt hpq.le hgt; linarith
    · have hlt_ψ : ψ qNext < ψ pPrev := by
        have hpPrev_ne_qNext : pPrev ≠ qNext := by
          intro heq
          rcases hA_ge2 with ⟨i₁, i₂, hne, h1, h2⟩
          have huniq : ∀ i : Fin d, (i < p ∨ q < i ∨ (hpA ∧ i = p) ∨ (hqA ∧ i = q)) →
              i = qNext := by
            intro i hi
            rcases hi with hlt | hgt | ⟨h, _⟩ | ⟨h, _⟩
            · have hv1 := Fin.lt_def.mp hlt
              have hv2 := congrArg Fin.val heq; dsimp only [pPrev, qNext] at hv2
              have hp0 : p.val ≠ 0 := by omega
              rw [show p.val + d - 1 = d + (p.val - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)] at hv2
              by_cases hqd : q.val + 1 = d
              · rw [hqd, Nat.mod_self] at hv2
                apply Fin.ext; dsimp only [qNext]; rw [hqd, Nat.mod_self]; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
            · have hv1 := Fin.lt_def.mp hgt; have hi_lt := i.isLt
              have hv2 := congrArg Fin.val heq; dsimp only [pPrev, qNext] at hv2
              have hqd : q.val + 1 < d := by omega
              rw [Nat.mod_eq_of_lt hqd] at hv2
              by_cases hp0 : p.val = 0
              · rw [hp0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv2
                apply Fin.ext; dsimp only [qNext]; rw [Nat.mod_eq_of_lt hqd]; omega
              · rw [show p.val + d - 1 = d + (p.val - 1) by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt (by omega)] at hv2
                omega
            · exact (hp h).elim
            · exact (hq h).elim
          exact hne ((huniq i₁ h1).trans (huniq i₂ h2).symm)
        rcases hqNext_out hq with hq_lt | hq_gt <;> rcases hpPrev_out hp with hp_lt | hp_gt
        · have hpv : pPrev.val = p.val - 1 := by
            have hp0 : p.val ≠ 0 := by have := Fin.lt_def.mp hp_lt; omega
            dsimp only [pPrev]
            rw [show p.val + d - 1 = d + (p.val - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          have hlt' : qNext < pPrev := Fin.lt_def.mpr (by
            have h1 := Fin.lt_def.mp hq_lt
            have h2 : qNext.val ≠ pPrev.val := fun h ↦ hpPrev_ne_qNext (Fin.ext h.symm)
            omega)
          exact hψ_lt_of_lt_lt hlt' hp_lt
        · exfalso
          have h1 := Fin.lt_def.mp hq_lt
          have h2 := Fin.lt_def.mp hp_gt
          have hpv : pPrev.val = p.val - 1 := by
            dsimp only [pPrev]
            rw [show p.val + d - 1 = d + (p.val - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          omega
        · exact hψ_le_lt_wrap (le_trans hpq.le hq_gt.le) hp_lt
        · have hqv : qNext.val = q.val + 1 := by
            have hqd : q.val + 1 < d := by
              have := Fin.lt_def.mp hq_gt; have := qNext.isLt; omega
            dsimp only [qNext]; rw [Nat.mod_eq_of_lt hqd]
          have hlt' : qNext < pPrev := Fin.lt_def.mpr (by
            have h1 := Fin.lt_def.mp hp_gt
            have h2 : qNext.val ≠ pPrev.val := fun h ↦ hpPrev_ne_qNext (Fin.ext h.symm)
            omega)
          exact hψ_lt_of_le_lt (le_trans hpq.le hq_gt.le) hlt'
      linarith
  let lo : ℝ := max 0 (ψ q + δ₂ - Real.pi)
  let hi : ℝ := min (Real.pi - δ₁) (ψ q)
  have hlo_hi : lo < hi := by
    dsimp only [lo, hi]
    refine max_lt (lt_min (by linarith) hψ_q_pos) (lt_min (by linarith) (by linarith))
  let bad : Finset ℝ :=
    Finset.univ.image ψ ∪ Finset.univ.image (fun i ↦ ψ i - Real.pi) ∪
      Finset.univ.image (fun i ↦ ψ i + Real.pi)
  obtain ⟨t, ⟨ht_lo, ht_hi⟩, ht_nbad⟩ := exists_mem_Ioo_avoiding hlo_hi bad
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht_lo
  have ht_lo2 : ψ q + δ₂ - Real.pi < t := lt_of_le_of_lt (le_max_right _ _) ht_lo
  have ht_hi1 : t < Real.pi - δ₁ := lt_of_lt_of_le ht_hi (min_le_left _ _)
  have ht_hi2 : t < ψ q := lt_of_lt_of_le ht_hi (min_le_right _ _)
  have ht_lt_pi : t < Real.pi := by linarith
  have ht_ne : ∀ i : Fin d, t ≠ ψ i ∧ t ≠ ψ i - Real.pi ∧ t ≠ ψ i + Real.pi := fun i ↦ by
    refine ⟨fun h ↦ ht_nbad ?_, fun h ↦ ht_nbad ?_, fun h ↦ ht_nbad ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  let u : ℂ := Complex.exp (↑(α p + t) * I)
  have hcr_u : ∀ i : Fin d, cross2D u (r i) = ‖r i‖ * Real.sin (ψ i - t) := fun i ↦ by
    dsimp only [u]; rw [cross2D_exp_I_right]; congr 1; exact hψ_sub_sin i t
  refine ⟨u, Complex.exp_ne_zero _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hcr_u i]
    refine mul_ne_zero (norm_ne_zero_iff.mpr (hr0 i)) ?_
    have hlo' : -Real.pi < ψ i - t := by linarith [(hψ_range i).1, ht_lt_pi]
    have hhi' : ψ i - t < 2 * Real.pi := by linarith [(hψ_range i).2, ht0]
    have hne0 : ψ i - t ≠ 0 := fun h ↦ (ht_ne i).1 (by linarith)
    have hnepi : ψ i - t ≠ Real.pi := fun h ↦ (ht_ne i).2.1 (by linarith)
    rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
    · exact ne_of_lt (by
        have := Real.sin_pos_of_pos_of_lt_pi (x := -(ψ i - t)) (by linarith) (by linarith)
        rw [Real.sin_neg] at this; linarith)
    · rcases lt_or_gt_of_ne hnepi with hltpi | hgtpi
      · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hgt0 hltpi)
      · exact ne_of_lt (by
          have := Real.sin_pos_of_pos_of_lt_pi (x := ψ i - t - Real.pi) (by linarith) (by linarith)
          have h2 := Real.sin_add_pi (ψ i - t - Real.pi)
          rw [sub_add_cancel] at h2; linarith)
  · rw [cross2D_skew, hcr_u p, hψ_p, zero_sub, Real.sin_neg, mul_neg, neg_neg]
    exact mul_pos (norm_pos_iff.mpr (hr0 p)) (Real.sin_pos_of_pos_of_lt_pi ht0 ht_lt_pi)
  · intro hnp
    rw [cross2D_skew, hcr_u pPrev]
    have hδ1_eq : δ₁ = 2 * Real.pi - ψ pPrev := by simp only [δ₁, hnp, ite_false]
    have hsin : -Real.sin (ψ pPrev - t) = Real.sin (t + δ₁) := by
      rw [← Real.sin_neg, show -(ψ pPrev - t) = (t + δ₁) - 2 * Real.pi by linarith,
        Real.sin_sub_two_pi]
    rw [← mul_neg, hsin]
    exact mul_pos (norm_pos_iff.mpr (hr0 pPrev))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · rw [hcr_u q]
    exact mul_pos (norm_pos_iff.mpr (hr0 q))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · intro hnq
    rw [hcr_u qNext]
    have hδ2_eq : δ₂ = ψ qNext - ψ q := by simp only [δ₂, hnq, ite_false]
    exact mul_pos (norm_pos_iff.mpr (hr0 qNext))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · intro i j hij hpj hjq hiA ⟨hprod1, hprod2⟩
    let ψ' : ℝ := if i = p then 2 * Real.pi else ψ i
    have hψ'_ge : ψ q + δ₂ ≤ ψ' := by
      dsimp only [ψ']
      split_ifs with hip
      · linarith
      · rcases hiA with hlt | hgt | ⟨_, heq⟩ | ⟨hq, heq⟩
        · by_cases hq : hqA <;> simp only [δ₂, hq, ite_true, ite_false]
          · linarith [hψ_le_lt_wrap hpq.le hlt]
          · have hqv_le : ψ qNext ≤ ψ i := by
              rcases hqNext_out hq with hq_lt | hq_gt
              · have hqv : qNext.val = 0 := by
                  by_cases hqd : q.val + 1 = d
                  · dsimp only [qNext]; rw [hqd, Nat.mod_self]
                  · exfalso
                    have hqv' : qNext.val = q.val + 1 := by
                      dsimp only [qNext]; rw [Nat.mod_eq_of_lt (by omega)]
                    have := Fin.lt_def.mp hq_lt; omega
                have hle0 : qNext ≤ i := Fin.le_def.mpr (by omega)
                rcases eq_or_lt_of_le hle0 with rfl | hlt'
                · exact le_rfl
                · exact (hψ_lt_of_lt_lt hlt' hlt).le
              · exact (hψ_le_lt_wrap (le_trans hpq.le hq_gt.le) hlt).le
            linarith
        · by_cases hq : hqA <;> simp only [δ₂, hq, ite_true, ite_false]
          · linarith [hψ_lt_of_le_lt hpq.le hgt]
          · have hi_lt := i.isLt
            have hgt_v := Fin.lt_def.mp hgt
            have hqv : qNext.val = q.val + 1 := by
              dsimp only [qNext]; rw [Nat.mod_eq_of_lt (by omega)]
            have hle' : qNext ≤ i := Fin.le_def.mpr (by omega)
            have hp_qNext : p ≤ qNext := Fin.le_def.mpr (by omega)
            rcases eq_or_lt_of_le hle' with rfl | hlt'
            · linarith
            · have := hψ_lt_of_le_lt hp_qNext hlt'; linarith
        · exact (hip heq).elim
        · subst heq; simp only [δ₂, hq, ite_true]; linarith
    have hψ'_le : ψ' ≤ 2 * Real.pi - δ₁ := by
      dsimp only [ψ']
      split_ifs with hip
      · subst hip
        have hp : hpA := by
          rcases hiA with h | h | ⟨h, _⟩ | ⟨_, h⟩
          · exact (lt_irrefl _ h).elim
          · exact (lt_asymm hpq h).elim
          · exact h
          · exact (ne_of_lt hpq h).elim
        simp only [δ₁, hp, ite_true]; linarith
      · by_cases hp : hpA <;> simp only [δ₁, hp, ite_true, ite_false]
        · linarith [(hψ_range i).2]
        · rcases hiA with hlt | hgt | ⟨hp', _⟩ | ⟨_, heq⟩
          · have hlt_v := Fin.lt_def.mp hlt
            have hpv : pPrev.val = p.val - 1 := by
              dsimp only [pPrev]
              rw [show p.val + d - 1 = d + (p.val - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)]
            have hle' : i ≤ pPrev := Fin.le_def.mpr (by omega)
            rcases eq_or_lt_of_le hle' with rfl | hlt'
            · linarith
            · have hp_lt' : pPrev < p := Fin.lt_def.mpr (by omega)
              have := hψ_lt_of_lt_lt hlt' hp_lt'; linarith
          · rcases hpPrev_out hp with hp_lt' | hp_gt
            · have := hψ_le_lt_wrap (le_trans hpq.le hgt.le) hp_lt'; linarith
            · have hpv : pPrev.val = d - 1 := by
                by_cases hp0 : p.val = 0
                · dsimp only [pPrev]; rw [hp0, zero_add, Nat.mod_eq_of_lt (by omega)]
                · exfalso
                  have hpv' : pPrev.val = p.val - 1 := by
                    dsimp only [pPrev]
                    rw [show p.val + d - 1 = d + (p.val - 1) by omega, Nat.add_mod_left,
                      Nat.mod_eq_of_lt (by omega)]
                  have := Fin.lt_def.mp hp_gt; omega
              have hle' : i ≤ pPrev := Fin.le_def.mpr (by have := i.isLt; omega)
              rcases eq_or_lt_of_le hle' with rfl | hlt'
              · linarith
              · have := hψ_lt_of_le_lt (le_trans hpq.le hgt.le) hlt'; linarith
          · exact (hp hp').elim
          · subst heq
            rcases hpPrev_out hp with hp_lt' | hp_gt
            · have := hψ_le_lt_wrap hpq.le hp_lt'; linarith
            · have := hψ_lt_of_le_lt hpq.le hp_gt; linarith
    have hψj_bounds : 0 ≤ ψ j ∧ ψ j ≤ ψ q := by
      refine ⟨(hψ_range j).1, ?_⟩
      rcases eq_or_lt_of_le hjq with rfl | hlt
      · exact le_rfl
      · exact (hψ_lt_of_le_lt hpj hlt).le
    have hψj_lt_ψ' : ψ j < ψ' := by
      rcases eq_or_lt_of_le hψj_bounds.2 with heq | hlt
      · have hjq_eq : j = q := by
          rcases eq_or_lt_of_le hjq with rfl | hlt'
          · rfl
          · exfalso; exact ne_of_lt (hψ_lt_of_le_lt hpj hlt') heq
        subst hjq_eq
        dsimp only [ψ'] at hψ'_ge ⊢
        split_ifs with hip
        · linarith [(hψ_range j).2]
        · rcases hiA with hlt' | hgt' | ⟨_, heq'⟩ | ⟨_, heq'⟩
          · exact hψ_le_lt_wrap hpj hlt'
          · exact hψ_lt_of_le_lt hpj hgt'
          · exact (hip heq').elim
          · exact (hij heq').elim
      · linarith
    have hψ'_sub_lt_ψj : ψ' - 2 * Real.pi < ψ j := by
      dsimp only [ψ']
      split_ifs with hip
      · subst hip
        have hjp_lt : i < j := lt_of_le_of_ne hpj hij
        have : 0 < ψ j := by rw [← hψ_p]; exact hψ_lt_of_le_lt le_rfl hjp_lt
        linarith
      · have := (hψ_range i).2; linarith
    have hsin_ui : Real.sin (ψ i - t) = Real.sin (ψ' - t) := by
      dsimp only [ψ']; split_ifs with hip
      · subst hip; rw [hψ_p, show (0 : ℝ) - t = (2 * Real.pi - t) - 2 * Real.pi by ring,
          Real.sin_sub_two_pi]
      · rfl
    have hsin_ij : Real.sin (α j - α i) = Real.sin (ψ j - ψ') := by
      rw [hψ_diff_sin]
      dsimp only [ψ']; split_ifs with hip
      · subst hip; rw [hψ_p, show ψ j - 0 = (ψ j - 2 * Real.pi) + 2 * Real.pi by ring,
          Real.sin_add_two_pi]
      · rfl
    have hcr_ui : cross2D u (r i) = ‖r i‖ * Real.sin (ψ' - t) := by
      rw [hcr_u i, hsin_ui]
    have hcr_uj : cross2D u (r j) = ‖r j‖ * Real.sin (ψ j - t) := hcr_u j
    have hcr_ij : cross2D (r i) (r j) = ‖r i‖ * ‖r j‖ * Real.sin (ψ j - ψ') := by
      rw [cross2D_eq_norm_mul_sin]; change ‖r i‖ * ‖r j‖ * Real.sin (α j - α i) = _
      rw [hsin_ij]
    have hne_pi : ψ' - t ≠ Real.pi := by
      dsimp only [ψ']; split_ifs with hip
      · subst hip; intro heq; exact (ht_ne i).2.2 (by rw [hψ_p]; linarith)
      · intro heq; exact (ht_ne i).2.1 (by linarith)
    have hnorm_i : 0 < ‖r i‖ := norm_pos_iff.mpr (hr0 i)
    have hnorm_j : 0 < ‖r j‖ := norm_pos_iff.mpr (hr0 j)
    rcases lt_or_gt_of_ne hne_pi with hlt_pi | hgt_pi
    · have hsui : 0 < Real.sin (ψ' - t) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt_pi
      have hpos_ui : 0 < cross2D u (r i) := by rw [hcr_ui]; exact mul_pos hnorm_i hsui
      have hpos_uj : 0 < cross2D u (r j) := pos_of_mul_pos_right hprod2 hpos_ui.le
      have hsuj : 0 < Real.sin (ψ j - t) := by
        rw [hcr_uj] at hpos_uj; exact pos_of_mul_pos_right hpos_uj hnorm_j.le
      have hψj_gt_t : t < ψ j := by
        by_contra hle; push Not at hle
        have hsn : 0 ≤ Real.sin (t - ψ j) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have : Real.sin (ψ j - t) = -Real.sin (t - ψ j) := by
          rw [← Real.sin_neg]; congr 1; ring
        linarith
      have hsij_neg : Real.sin (ψ j - ψ') < 0 := by
        have hpos := Real.sin_pos_of_pos_of_lt_pi (x := ψ' - ψ j) (by linarith) (by linarith)
        have : Real.sin (ψ j - ψ') = -Real.sin (ψ' - ψ j) := by
          rw [← Real.sin_neg]; congr 1; ring
        linarith
      have hneg_ij : cross2D (r i) (r j) < 0 := by
        rw [hcr_ij]; exact mul_neg_of_pos_of_neg (mul_pos hnorm_i hnorm_j) hsij_neg
      have hneg_iu : cross2D (r i) u < 0 := by rw [cross2D_skew]; linarith
      have : 0 < cross2D (r i) u * cross2D (r i) (r j) := mul_pos_of_neg_of_neg hneg_iu hneg_ij
      linarith
    · have hsui_neg : Real.sin (ψ' - t) < 0 := by
        have hpos := Real.sin_pos_of_pos_of_lt_pi
          (x := ψ' - t - Real.pi) (by linarith) (by linarith)
        have h2 := Real.sin_add_pi (ψ' - t - Real.pi)
        rw [sub_add_cancel] at h2; linarith
      have hneg_ui : cross2D u (r i) < 0 := by
        rw [hcr_ui]; exact mul_neg_of_pos_of_neg hnorm_i hsui_neg
      have hneg_uj : cross2D u (r j) < 0 := by
        by_contra hge; push Not at hge
        have : cross2D u (r i) * cross2D u (r j) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg_ui.le hge
        linarith
      have hsuj_neg : Real.sin (ψ j - t) < 0 := by
        rw [hcr_uj] at hneg_uj
        by_contra hge; push Not at hge
        have : 0 ≤ ‖r j‖ * Real.sin (ψ j - t) := mul_nonneg hnorm_j.le hge
        linarith
      have hψj_lt_t : ψ j < t := by
        by_contra hge; push Not at hge
        have hsn : 0 ≤ Real.sin (ψ j - t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      have hsij_pos : 0 < Real.sin (ψ j - ψ') := by
        have heq : Real.sin (ψ j - ψ') = Real.sin (ψ j - (ψ' - 2 * Real.pi)) := by
          rw [show ψ j - (ψ' - 2 * Real.pi) = (ψ j - ψ') + 2 * Real.pi by ring,
            Real.sin_add_two_pi]
        rw [heq]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hpos_ij : 0 < cross2D (r i) (r j) := by
        rw [hcr_ij]; exact mul_pos (mul_pos hnorm_i hnorm_j) hsij_pos
      have hpos_iu : 0 < cross2D (r i) u := by rw [cross2D_skew]; linarith
      have : 0 < cross2D (r i) u * cross2D (r i) (r j) := mul_pos hpos_iu hpos_ij
      linarith

end InteriorDirection

section OuterDirections

/-- Split direction for an outer vertex fan when both boundary neighbors `0` and `d - 1` belong
to `N_G(x)` and `N_G(y) \ {x} = [p, q]` (`0 ≤ p < q ≤ d - 1`). Points `u` strictly inside the
fan sector `(φ p, φ q) ⊆ (0, φ (d - 1))`. -/
theorem exists_split_dir_outer_inner {d : ℕ} (hd : 3 ≤ d) {r : Fin d → ℂ} (hr0 : ∀ i, r i ≠ 0)
    (hmono : StrictMono (fun i ↦ (r i / r ⟨0, by omega⟩).arg))
    (hφ0 : (r ⟨0, by omega⟩ / r ⟨0, by omega⟩).arg = 0)
    (hφlast : (r ⟨d - 1, by omega⟩ / r ⟨0, by omega⟩).arg < Real.pi)
    {p q : Fin d} (hpq : p < q) :
    ∃ u : ℂ, u ≠ 0 ∧
      (∀ i : Fin d, cross2D u (r i) ≠ 0) ∧
      (∀ i : Fin d, i ≤ p → 0 < cross2D (r i) u) ∧
      (∀ i : Fin d, q ≤ i → 0 < cross2D u (r i)) ∧
      (∀ i j : Fin d, i ≠ j → p ≤ j → j ≤ q → (i ≤ p ∨ q ≤ i) →
        ¬ (cross2D (r i) u * cross2D (r i) (r j) < 0 ∧
           0 < cross2D u (r i) * cross2D u (r j))) := by
  classical
  let e₀ : ℂ := r ⟨0, by omega⟩
  have he₀ : e₀ ≠ 0 := hr0 ⟨0, by omega⟩
  have he₀_sq : 0 < e₀.re ^ 2 + e₀.im ^ 2 := by
    have hor : e₀.re ≠ 0 ∨ e₀.im ≠ 0 := by
      by_contra h; push Not at h; exact he₀ (Complex.ext h.1 h.2)
    rcases hor with hre | him
    · positivity
    · positivity
  let z : Fin d → ℂ := fun i ↦ r i / e₀
  have hz0 : ∀ i : Fin d, z i ≠ 0 := fun i ↦ div_ne_zero (hr0 i) he₀
  let φ : Fin d → ℝ := fun i ↦ (z i).arg
  have hφ_bounds : ∀ i : Fin d, 0 ≤ φ i ∧ φ i < Real.pi := fun i ↦ by
    have h0 : 0 ≤ φ i := by
      have := hmono.monotone (Fin.le_def.mpr (Nat.zero_le i.val) : (⟨0, by omega⟩ : Fin d) ≤ i)
      linarith [hφ0]
    have h1 : φ i ≤ φ ⟨d - 1, by omega⟩ :=
      hmono.monotone (Fin.le_def.mpr (show i.val ≤ d - 1 by have := i.isLt; omega))
    exact ⟨h0, lt_of_le_of_lt h1 hφlast⟩
  have hφ_pq : φ p < φ q := hmono hpq
  obtain ⟨t, ⟨htp, htq⟩, ht_avoid⟩ := exists_mem_Ioo_avoiding hφ_pq (Finset.univ.image φ)
  have ht_ne : ∀ i : Fin d, t ≠ φ i := fun i h ↦
    ht_avoid (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  have ht_bounds : 0 < t ∧ t < Real.pi :=
    ⟨lt_of_le_of_lt (hφ_bounds p).1 htp, lt_trans htq (hφ_bounds q).2⟩
  let u : ℂ := Complex.exp (↑t * I) * e₀
  have hcr_u : ∀ i : Fin d,
      cross2D u (r i) = (e₀.re ^ 2 + e₀.im ^ 2) * (‖z i‖ * Real.sin (φ i - t)) := fun i ↦ by
    have hri : r i = z i * e₀ := (div_mul_cancel₀ (r i) he₀).symm
    conv_lhs => rw [hri]
    dsimp only [u]
    rw [cross2D_mul_right_scale, cross2D_exp_I_right]
  have hcr_ij : ∀ i j : Fin d,
      cross2D (r i) (r j) = (e₀.re ^ 2 + e₀.im ^ 2) * (‖z i‖ * ‖z j‖ * Real.sin (φ j - φ i)) := by
    intro i j
    have hri : r i = z i * e₀ := (div_mul_cancel₀ (r i) he₀).symm
    have hrj : r j = z j * e₀ := (div_mul_cancel₀ (r j) he₀).symm
    conv_lhs => rw [hri, hrj]
    rw [cross2D_mul_right_scale, cross2D_eq_norm_mul_sin]
  refine ⟨u, mul_ne_zero (Complex.exp_ne_zero _) he₀, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hcr_u i]
    refine mul_ne_zero (ne_of_gt he₀_sq) (mul_ne_zero (norm_ne_zero_iff.mpr (hz0 i)) ?_)
    rcases lt_or_gt_of_ne (ht_ne i) with hlt | hgt
    · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(hφ_bounds i).2]))
    · exact ne_of_lt (by
        have hpos := Real.sin_pos_of_pos_of_lt_pi (x := t - φ i)
          (by linarith) (by linarith [(hφ_bounds i).1, ht_bounds.2])
        have : Real.sin (φ i - t) = -Real.sin (t - φ i) := by rw [← Real.sin_neg]; congr 1; ring
        linarith)
  · intro i hip
    rw [cross2D_skew, hcr_u i]
    have hφi : φ i ≤ φ p := hmono.monotone hip
    have hpos := Real.sin_pos_of_pos_of_lt_pi (x := t - φ i)
      (by linarith) (by linarith [(hφ_bounds i).1, ht_bounds.2])
    have hsin : Real.sin (φ i - t) = -Real.sin (t - φ i) := by rw [← Real.sin_neg]; congr 1; ring
    rw [hsin, mul_neg, mul_neg, neg_neg]
    exact mul_pos he₀_sq (mul_pos (norm_pos_iff.mpr (hz0 i)) hpos)
  · intro i hqi
    rw [hcr_u i]
    have hφi : φ q ≤ φ i := hmono.monotone hqi
    have hpos := Real.sin_pos_of_pos_of_lt_pi (x := φ i - t)
      (by linarith) (by linarith [(hφ_bounds i).2, ht_bounds.1])
    exact mul_pos he₀_sq (mul_pos (norm_pos_iff.mpr (hz0 i)) hpos)
  · intro i j hij hpj hjq hor ⟨hprod1, hprod2⟩
    have hni : 0 < ‖z i‖ := norm_pos_iff.mpr (hz0 i)
    have hnj : 0 < ‖z j‖ := norm_pos_iff.mpr (hz0 j)
    rcases hor with hip | hqi
    · have hφi : φ i ≤ φ p := hmono.monotone hip
      have hpos_iu : 0 < cross2D (r i) u := by
        rw [cross2D_skew, hcr_u i]
        have hpos := Real.sin_pos_of_pos_of_lt_pi (x := t - φ i)
          (by linarith) (by linarith [(hφ_bounds i).1, ht_bounds.2])
        have hsin : Real.sin (φ i - t) = -Real.sin (t - φ i) := by
          rw [← Real.sin_neg]; congr 1; ring
        rw [hsin, mul_neg, mul_neg, neg_neg]
        exact mul_pos he₀_sq (mul_pos hni hpos)
      have hij_lt : i < j := lt_of_le_of_ne (le_trans hip hpj) hij
      have hφ_lt : φ i < φ j := hmono hij_lt
      have hpos_ij : 0 < cross2D (r i) (r j) := by
        rw [hcr_ij i j]
        have hlt_pi : φ j - φ i < Real.pi := by linarith [(hφ_bounds i).1, (hφ_bounds j).2]
        exact mul_pos he₀_sq (mul_pos (mul_pos hni hnj)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt_pi))
      have : 0 < cross2D (r i) u * cross2D (r i) (r j) := mul_pos hpos_iu hpos_ij
      linarith
    · have hφi : φ q ≤ φ i := hmono.monotone hqi
      have hpos_ui : 0 < cross2D u (r i) := by
        rw [hcr_u i]
        exact mul_pos he₀_sq (mul_pos hni
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(hφ_bounds i).2, ht_bounds.1])))
      have hneg_iu : cross2D (r i) u < 0 := by rw [cross2D_skew]; linarith
      have hji_lt : j < i := lt_of_le_of_ne (le_trans hjq hqi) hij.symm
      have hφ_lt : φ j < φ i := hmono hji_lt
      have hneg_ij : cross2D (r i) (r j) < 0 := by
        rw [hcr_ij i j]
        have hpos := Real.sin_pos_of_pos_of_lt_pi (x := φ i - φ j)
          (by linarith) (by linarith [(hφ_bounds i).2, (hφ_bounds j).1])
        have hsin : Real.sin (φ j - φ i) = -Real.sin (φ i - φ j) := by
          rw [← Real.sin_neg]; congr 1; ring
        rw [hsin, mul_neg, mul_neg]
        exact neg_lt_zero.mpr (mul_pos he₀_sq (mul_pos (mul_pos hni hnj) hpos))
      have : 0 < cross2D (r i) u * cross2D (r i) (r j) := mul_pos_of_neg_of_neg hneg_iu hneg_ij
      linarith

/-- Split direction for an outer vertex fan when `0 ∈ N_G(x)`, `d - 1 ∉ N_G(x)`, and
`N_G(y) \ {x} = [p, d - 1]` (`0 < p < d - 1`). Points `u` just past `r (d - 1)` in
`(φ (d - 1), π)` so that `0 < cross2D (r i) u` for EVERY neighbor `i`. -/
theorem exists_split_dir_outer_boundary {d : ℕ} (hd : 3 ≤ d) {r : Fin d → ℂ} (hr0 : ∀ i, r i ≠ 0)
    (hmono : StrictMono (fun i ↦ (r i / r ⟨0, by omega⟩).arg))
    (hφ0 : (r ⟨0, by omega⟩ / r ⟨0, by omega⟩).arg = 0)
    (hφlast : (r ⟨d - 1, by omega⟩ / r ⟨0, by omega⟩).arg < Real.pi)
    {p : Fin d} :
    ∃ u : ℂ, u ≠ 0 ∧
      (∀ i : Fin d, 0 < cross2D (r i) u) ∧
      (∀ i j : Fin d, i ≠ j → i ≤ p → p ≤ j →
        ¬ (cross2D (r i) u * cross2D (r i) (r j) < 0 ∧
           0 < cross2D u (r i) * cross2D u (r j))) := by
  let e₀ : ℂ := r ⟨0, by omega⟩
  have he₀ : e₀ ≠ 0 := hr0 ⟨0, by omega⟩
  have he₀_sq : 0 < e₀.re ^ 2 + e₀.im ^ 2 := by
    have hor : e₀.re ≠ 0 ∨ e₀.im ≠ 0 := by
      by_contra h; push Not at h; exact he₀ (Complex.ext h.1 h.2)
    rcases hor with hre | him
    · positivity
    · positivity
  let z : Fin d → ℂ := fun i ↦ r i / e₀
  have hz0 : ∀ i : Fin d, z i ≠ 0 := fun i ↦ div_ne_zero (hr0 i) he₀
  let φ : Fin d → ℝ := fun i ↦ (z i).arg
  have hφ_bounds : ∀ i : Fin d, 0 ≤ φ i ∧ φ i ≤ φ ⟨d - 1, by omega⟩ := fun i ↦ by
    have h0 : 0 ≤ φ i := by
      have := hmono.monotone (Fin.le_def.mpr (Nat.zero_le i.val) : (⟨0, by omega⟩ : Fin d) ≤ i)
      linarith [hφ0]
    have h1 : φ i ≤ φ ⟨d - 1, by omega⟩ :=
      hmono.monotone (Fin.le_def.mpr (show i.val ≤ d - 1 by have := i.isLt; omega))
    exact ⟨h0, h1⟩
  let t : ℝ := (φ ⟨d - 1, by omega⟩ + Real.pi) / 2
  have ht_gt : φ ⟨d - 1, by omega⟩ < t := by dsimp only [t]; linarith
  have ht_lt : t < Real.pi := by dsimp only [t]; linarith
  let u : ℂ := Complex.exp (↑t * I) * e₀
  have hcr_u : ∀ i : Fin d,
      cross2D (r i) u = (e₀.re ^ 2 + e₀.im ^ 2) * (‖z i‖ * Real.sin (t - φ i)) := fun i ↦ by
    have hri : r i = z i * e₀ := (div_mul_cancel₀ (r i) he₀).symm
    conv_lhs => rw [hri]
    dsimp only [u]
    rw [cross2D_mul_right_scale, cross2D_skew, cross2D_exp_I_right]
    have hsin : Real.sin (φ i - t) = -Real.sin (t - φ i) := by rw [← Real.sin_neg]; congr 1; ring
    rw [hsin]; ring
  have hcr_ij : ∀ i j : Fin d,
      cross2D (r i) (r j) = (e₀.re ^ 2 + e₀.im ^ 2) * (‖z i‖ * ‖z j‖ * Real.sin (φ j - φ i)) := by
    intro i j
    have hri : r i = z i * e₀ := (div_mul_cancel₀ (r i) he₀).symm
    have hrj : r j = z j * e₀ := (div_mul_cancel₀ (r j) he₀).symm
    conv_lhs => rw [hri, hrj]
    rw [cross2D_mul_right_scale, cross2D_eq_norm_mul_sin]
  have hpos_all : ∀ i : Fin d, 0 < cross2D (r i) u := fun i ↦ by
    rw [hcr_u i]
    have h1 : 0 < t - φ i := by linarith [(hφ_bounds i).2]
    have h2 : t - φ i < Real.pi := by linarith [(hφ_bounds i).1]
    exact mul_pos he₀_sq (mul_pos (norm_pos_iff.mpr (hz0 i)) (Real.sin_pos_of_pos_of_lt_pi h1 h2))
  refine ⟨u, mul_ne_zero (Complex.exp_ne_zero _) he₀, hpos_all, ?_⟩
  intro i j hij hip hpj ⟨hprod1, _⟩
  have hij_lt : i < j := lt_of_le_of_ne (le_trans hip hpj) hij
  have hφ_lt : φ i < φ j := hmono hij_lt
  have hpos_ij : 0 < cross2D (r i) (r j) := by
    rw [hcr_ij i j]
    exact mul_pos he₀_sq (mul_pos (mul_pos (norm_pos_iff.mpr (hz0 i)) (norm_pos_iff.mpr (hz0 j)))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [(hφ_bounds i).1, (hφ_bounds j).2, hφlast])))
  have : 0 < cross2D (r i) u * cross2D (r i) (r j) := mul_pos (hpos_all i) hpos_ij
  linarith

end OuterDirections

end SimpleGraph
