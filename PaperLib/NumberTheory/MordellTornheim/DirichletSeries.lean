module

public import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization

import PaperLib.NumberTheory.MultipleZeta.Duality
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.PathConnected

/-!
# Double Mordell--Tornheim Dirichlet Series

This module develops the double Mordell--Tornheim Dirichlet series
$\zeta_{\mathrm{MT}}^{\mathrm{ser}}(s_1, s_2; s_3) = \sum_{m, n \ge 1} m^{-s_1} n^{-s_2}
(m + n)^{-s_3}$ on its exact Okamoto--Onozuka domain of absolute convergence
$\Omega_{\mathrm{MT}} \subseteq \mathbb{C}^3$, establishes joint holomorphy on
$\Omega_{\mathrm{MT}}$, swap symmetry, Tornheim's partial-fraction recurrence, boundary
evaluations at $s_1 = 0$ and $s_2 = 0$, and Tornheim's identity
$\zeta_{\mathrm{MT}}^{\mathrm{ser}}(1, 1; 1) = 2\zeta(3)$.

## Main declarations

- `MultipleZeta.mordellTornheimConvDomain`, `MultipleZeta.mordellTornheimConvDomain_def`,
  `MultipleZeta.mem_mordellTornheimConvDomain_iff`,
  `MultipleZeta.isOpen_mordellTornheimConvDomain`, `MultipleZeta.convex_mordellTornheimConvDomain`,
  `MultipleZeta.isPreconnected_mordellTornheimConvDomain`,
  `MultipleZeta.mem_mordellTornheimConvDomain_swap_iff`: the open convex domain
  $\Omega_{\mathrm{MT}}$ of absolute convergence.
- `MultipleZeta.mordellTornheimTerm`, `MultipleZeta.mordellTornheimTerm_def`,
  `MultipleZeta.mordellTornheimTerm_apply`, `MultipleZeta.norm_mordellTornheimTerm`,
  `MultipleZeta.mordellTornheimSeries`, `MultipleZeta.mordellTornheimSeries_def`,
  `MultipleZeta.mordellTornheimSeries_eq_tsum_pnat`,
  `MultipleZeta.mordellTornheimSeries_eq_tsum_tsum`: the double Mordell--Tornheim Dirichlet
  series and reindexing identities.
- `MultipleZeta.summable_norm_mordellTornheimTerm_iff`,
  `MultipleZeta.summable_mordellTornheimTerm_of_mem_convDomain`: Okamoto--Onozuka exact absolute
  convergence criterion.
- `MultipleZeta.differentiableOn_mordellTornheimSeries`, `MultipleZeta.mordellTornheimSeries_swap`,
  `MultipleZeta.mem_mordellTornheimConvDomain_of_shift`,
  `MultipleZeta.mordellTornheimSeries_eq_add_shift`,
  `MultipleZeta.mem_mordellTornheimConvDomain_zero_left`,
  `MultipleZeta.mordellTornheimSeries_zero_left`, `MultipleZeta.mordellTornheimSeries_zero_nat`,
  `MultipleZeta.mordellTornheimSeries_nat_zero`,
  `MultipleZeta.mordellTornheimSeries_one_one_one`: joint holomorphy on $\Omega_{\mathrm{MT}}$,
  swap symmetry, Tornheim recurrence, MZV boundary values, and Tornheim's evaluation
  $\zeta_{\mathrm{MT}}^{\mathrm{ser}}(1, 1; 1) = 2\zeta(3)$.
-/

@[expose] public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

section DoubleSeries

/-- The exact open convex domain $\Omega_{\mathrm{MT}} \subseteq \mathbb{C}^3$ of absolute
convergence for the double Mordell--Tornheim Dirichlet series, defined by
$\mathrm{Re}(s_1 + s_3) > 1$, $\mathrm{Re}(s_2 + s_3) > 1$, and
$\mathrm{Re}(s_1 + s_2 + s_3) > 2$. -/
def mordellTornheimConvDomain : Set (ℂ × ℂ × ℂ) :=
  {s | 1 < (s.1 + s.2.2).re ∧ 1 < (s.2.1 + s.2.2).re ∧ 2 < (s.1 + s.2.1 + s.2.2).re}

/-- Definitional expansion of `MultipleZeta.mordellTornheimConvDomain`. -/
lemma mordellTornheimConvDomain_def :
    mordellTornheimConvDomain = {s : ℂ × ℂ × ℂ |
      1 < (s.1 + s.2.2).re ∧ 1 < (s.2.1 + s.2.2).re ∧ 2 < (s.1 + s.2.1 + s.2.2).re} := rfl

/-- Membership characterization for `MultipleZeta.mordellTornheimConvDomain`. -/
@[simp, grind =]
theorem mem_mordellTornheimConvDomain_iff (s : ℂ × ℂ × ℂ) :
    s ∈ mordellTornheimConvDomain ↔
      1 < (s.1 + s.2.2).re ∧ 1 < (s.2.1 + s.2.2).re ∧ 2 < (s.1 + s.2.1 + s.2.2).re := Iff.rfl

/-- The convergence domain `MultipleZeta.mordellTornheimConvDomain` is open in $\mathbb{C}^3$. -/
theorem isOpen_mordellTornheimConvDomain : IsOpen mordellTornheimConvDomain :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp
    (continuous_fst.add (continuous_snd.comp continuous_snd)))).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp
      ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)))).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp
        ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd)))))

/-- The convergence domain `MultipleZeta.mordellTornheimConvDomain` is convex in
$\mathbb{C}^3$. -/
theorem convex_mordellTornheimConvDomain : Convex ℝ mordellTornheimConvDomain := by
  intro x hx y hy a b ha hb hab
  rw [mem_mordellTornheimConvDomain_iff] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul] at hx hy ⊢
  have hcomb (u₁ u₂ v₁ v₂ c : ℝ) (hu : c < u₁ + u₂) (hv : c < v₁ + v₂) :
      c < (a * u₁ + b * v₁) + (a * u₂ + b * v₂) := by
    rw [show (a * u₁ + b * v₁) + (a * u₂ + b * v₂) = a * (u₁ + u₂) + b * (v₁ + v₂) by ring]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have := mul_lt_mul_of_pos_left hu ha_pos; have := mul_le_mul_of_nonneg_left hv.le hb
      have : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
  refine ⟨hcomb _ _ _ _ 1 hx.1 hy.1, hcomb _ _ _ _ 1 hx.2.1 hy.2.1, ?_⟩
  have := hcomb (x.1.re + x.2.1.re) x.2.2.re (y.1.re + y.2.1.re) y.2.2.re 2
    (by linarith [hx.2.2]) (by linarith [hy.2.2])
  linarith

/-- The convergence domain `MultipleZeta.mordellTornheimConvDomain` is preconnected in
$\mathbb{C}^3$. -/
theorem isPreconnected_mordellTornheimConvDomain : IsPreconnected mordellTornheimConvDomain :=
  convex_mordellTornheimConvDomain.isPreconnected

/-- The convergence domain `MultipleZeta.mordellTornheimConvDomain` is invariant under swapping
the first two variables. -/
theorem mem_mordellTornheimConvDomain_swap_iff (s₁ s₂ s₃ : ℂ) :
    (s₁, s₂, s₃) ∈ mordellTornheimConvDomain ↔ (s₂, s₁, s₃) ∈ mordellTornheimConvDomain := by
  simp only [mem_mordellTornheimConvDomain_iff, Complex.add_re]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- The $(m, n)$-th term $(m + 1)^{-s_1} (n + 1)^{-s_2} (m + n + 2)^{-s_3}$ of the double
Mordell--Tornheim Dirichlet series, indexed by `ℕ × ℕ`. -/
noncomputable def mordellTornheimTerm (s₁ s₂ s₃ : ℂ) (mn : ℕ × ℕ) : ℂ :=
  ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) * ((mn.1 + mn.2 + 2 : ℂ) ^ (-s₃))

/-- Definitional expansion of `MultipleZeta.mordellTornheimTerm`. -/
lemma mordellTornheimTerm_def (s₁ s₂ s₃ : ℂ) :
    mordellTornheimTerm s₁ s₂ s₃ = fun mn : ℕ × ℕ ↦
      ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) * ((mn.1 + mn.2 + 2 : ℂ) ^ (-s₃)) := rfl

/-- Evaluation formula for `MultipleZeta.mordellTornheimTerm`. -/
@[simp, grind =]
theorem mordellTornheimTerm_apply (s₁ s₂ s₃ : ℂ) (mn : ℕ × ℕ) :
    mordellTornheimTerm s₁ s₂ s₃ mn =
      ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) * ((mn.1 + mn.2 + 2 : ℂ) ^ (-s₃)) := rfl

/-- Exact norm formula for `MultipleZeta.mordellTornheimTerm`. -/
theorem norm_mordellTornheimTerm (s₁ s₂ s₃ : ℂ) (mn : ℕ × ℕ) :
    ‖mordellTornheimTerm s₁ s₂ s₃ mn‖ =
      ((mn.1 + 1 : ℝ) ^ (-s₁.re)) * ((mn.2 + 1 : ℝ) ^ (-s₂.re)) *
        ((mn.1 + mn.2 + 2 : ℝ) ^ (-s₃.re)) := by
  rw [mordellTornheimTerm_apply, norm_mul, norm_mul,
    show (mn.1 + 1 : ℂ) = ((mn.1 + 1 : ℝ) : ℂ) by push_cast; rfl,
    show (mn.2 + 1 : ℂ) = ((mn.2 + 1 : ℝ) : ℂ) by push_cast; rfl,
    show (mn.1 + mn.2 + 2 : ℂ) = ((mn.1 + mn.2 + 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    Complex.neg_re, Complex.neg_re, Complex.neg_re]

/-- The double Mordell--Tornheim Dirichlet series
$\zeta_{\mathrm{MT}}^{\mathrm{ser}}(s_1, s_2; s_3) = \sum_{m, n \ge 0}
(m + 1)^{-s_1} (n + 1)^{-s_2} (m + n + 2)^{-s_3}$. -/
noncomputable def mordellTornheimSeries (s₁ s₂ s₃ : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, mordellTornheimTerm s₁ s₂ s₃ mn

/-- Definitional expansion of `MultipleZeta.mordellTornheimSeries`. -/
lemma mordellTornheimSeries_def (s₁ s₂ s₃ : ℂ) :
    mordellTornheimSeries s₁ s₂ s₃ = ∑' mn : ℕ × ℕ, mordellTornheimTerm s₁ s₂ s₃ mn := rfl

/-- Positive-integer reindexing of `MultipleZeta.mordellTornheimSeries` over `ℕ+ × ℕ+`. -/
theorem mordellTornheimSeries_eq_tsum_pnat (s₁ s₂ s₃ : ℂ) :
    mordellTornheimSeries s₁ s₂ s₃ = ∑' mn : ℕ+ × ℕ+,
      ((mn.1 : ℂ) ^ (-s₁)) * ((mn.2 : ℂ) ^ (-s₂)) * (((mn.1 : ℂ) + (mn.2 : ℂ)) ^ (-s₃)) := by
  let e : ℕ+ × ℕ+ ≃ ℕ × ℕ :=
    { toFun := fun mn ↦ (mn.1.1 - 1, mn.2.1 - 1)
      invFun := fun mn ↦ (⟨mn.1 + 1, Nat.succ_pos _⟩, ⟨mn.2 + 1, Nat.succ_pos _⟩)
      left_inv := fun mn ↦ Prod.ext (PNat.eq (Nat.sub_add_cancel mn.1.pos))
        (PNat.eq (Nat.sub_add_cancel mn.2.pos))
      right_inv := fun mn ↦ Prod.ext (Nat.add_sub_cancel _ 1) (Nat.add_sub_cancel _ 1) }
  rw [mordellTornheimSeries_def, ← e.tsum_eq]; refine tsum_congr fun mn ↦ ?_
  rw [mordellTornheimTerm_apply]
  have h1 : ((e mn).1 : ℂ) + 1 = (mn.1 : ℂ) := by exact_mod_cast Nat.sub_add_cancel mn.1.pos
  have h2 : ((e mn).2 : ℂ) + 1 = (mn.2 : ℂ) := by exact_mod_cast Nat.sub_add_cancel mn.2.pos
  rw [show ((e mn).1 : ℂ) + ((e mn).2 : ℂ) + 2 = (mn.1 : ℂ) + (mn.2 : ℂ) by rw [← h1, ← h2]; ring,
    h1, h2]

/-- Iterated `tsum` decomposition of `MultipleZeta.mordellTornheimSeries` under summability. -/
theorem mordellTornheimSeries_eq_tsum_tsum {s₁ s₂ s₃ : ℂ}
    (hs : Summable (mordellTornheimTerm s₁ s₂ s₃)) :
    mordellTornheimSeries s₁ s₂ s₃ = ∑' m : ℕ, ∑' n : ℕ, mordellTornheimTerm s₁ s₂ s₃ (m, n) := by
  rw [mordellTornheimSeries_def, hs.tsum_prod' hs.prod_factor]

private lemma summable_shift_nat_rpow_of_lt {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ p) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)).congr fun _ ↦ by push_cast; rfl

private lemma summable_shift_nat_rpow_iff {p : ℝ} :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ p) ↔ p < -1 := by
  rw [show (fun n : ℕ ↦ (n + 1 : ℝ) ^ p) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ p by
    ext n; push_cast; rfl]
  exact (summable_nat_add_iff 1).trans Real.summable_nat_rpow

private lemma rpow_neg_ge_min_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {c : ℝ} (hc : 1 ≤ c)
    (hbc : b ≤ c * a) (σ : ℝ) : min 1 (c ^ (-σ)) * a ^ (-σ) ≤ b ^ (-σ) := by
  by_cases hσ : 0 ≤ σ
  · have h1 := Real.rpow_le_rpow_of_nonpos (ha.trans_le hab) hbc (by linarith : -σ ≤ 0)
    have h2 : c ^ (-σ) * a ^ (-σ) = (c * a) ^ (-σ) :=
      (Real.mul_rpow (zero_le_one.trans hc) ha.le).symm
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ha.le _)).trans (h2 ▸ h1)
  · have := Real.rpow_le_rpow ha.le hab (by linarith : 0 ≤ -σ)
    have := mul_le_mul_of_nonneg_right (min_le_left 1 (c ^ (-σ))) (Real.rpow_nonneg ha.le (-σ))
    linarith

private lemma rpow_neg_le_max_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {c : ℝ} (hc : 1 ≤ c)
    (hbc : b ≤ c * a) (σ : ℝ) : b ^ (-σ) ≤ max 1 (c ^ (-σ)) * a ^ (-σ) := by
  by_cases hσ : 0 ≤ σ
  · have := Real.rpow_le_rpow_of_nonpos ha hab (by linarith : -σ ≤ 0)
    have := mul_le_mul_of_nonneg_right (le_max_left 1 (c ^ (-σ))) (Real.rpow_nonneg ha.le (-σ))
    linarith
  · have h1 := Real.rpow_le_rpow (by linarith [mul_pos (zero_lt_one.trans_le hc) ha]) hbc
      (by linarith : 0 ≤ -σ)
    have h2 : (c * a) ^ (-σ) = c ^ (-σ) * a ^ (-σ) := Real.mul_rpow (zero_le_one.trans hc) ha.le
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha.le _))

private lemma norm_mordellTornheimTerm_swap (s₁ s₂ s₃ : ℂ) (mn : ℕ × ℕ) :
    ‖mordellTornheimTerm s₁ s₂ s₃ mn‖ = ‖mordellTornheimTerm s₂ s₁ s₃ (mn.2, mn.1)‖ := by
  rw [norm_mordellTornheimTerm, norm_mordellTornheimTerm]; dsimp only
  rw [add_comm (mn.1 : ℝ) (mn.2 : ℝ)]; ring

private lemma one_lt_snd_add_re_of_summable {s₁ s₂ s₃ : ℂ}
    (hsum : Summable (fun mn : ℕ × ℕ ↦ ‖mordellTornheimTerm s₁ s₂ s₃ mn‖)) : 1 < (s₂ + s₃).re := by
  have hslice : Summable (fun n : ℕ ↦ ‖mordellTornheimTerm s₁ s₂ s₃ (0, n)‖) :=
    hsum.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
  let c : ℝ := min 1 ((2 : ℝ) ^ (-s₃.re))
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  have hle (n : ℕ) : c * (n + 1 : ℝ) ^ (-(s₂.re + s₃.re)) ≤
      ‖mordellTornheimTerm s₁ s₂ s₃ (0, n)‖ := by
    rw [norm_mordellTornheimTerm]; dsimp only
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hr3 := rpow_neg_ge_min_mul hn_pos (by simp : (n + 1 : ℝ) ≤ ((0 : ℕ) : ℝ) + n + 2)
      one_le_two (by simp; linarith : ((0 : ℕ) : ℝ) + n + 2 ≤ 2 * (n + 1 : ℝ)) s₃.re
    rw [show ((0 : ℕ) + 1 : ℝ) ^ (-s₁.re) = 1 by simp, one_mul,
      show (n + 1 : ℝ) ^ (-(s₂.re + s₃.re)) = (n + 1 : ℝ) ^ (-s₂.re) * (n + 1 : ℝ) ^ (-s₃.re) by
        rw [← Real.rpow_add hn_pos]; ring_nf]
    exact (by ring : c * ((n + 1 : ℝ) ^ (-s₂.re) * (n + 1 : ℝ) ^ (-s₃.re)) =
      (n + 1 : ℝ) ^ (-s₂.re) * (c * (n + 1 : ℝ) ^ (-s₃.re))).trans_le
      (mul_le_mul_of_nonneg_left hr3 (Real.rpow_nonneg hn_pos.le _))
  have hlt := summable_shift_nat_rpow_iff.mp (by
    simpa only [inv_mul_cancel_left₀ hc.ne'] using
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hslice).mul_left c⁻¹)
  rw [Complex.add_re]; linarith

private lemma two_lt_sum_re_of_summable {s₁ s₂ s₃ : ℂ}
    (hsum : Summable (fun mn : ℕ × ℕ ↦ ‖mordellTornheimTerm s₁ s₂ s₃ mn‖)) :
    2 < (s₁ + s₂ + s₃).re := by
  let g : (Σ n : ℕ, Fin (n + 1)) → ℕ × ℕ := fun z ↦ (z.1 + z.2.1, z.1)
  have hg : Function.Injective g := by
    rintro ⟨n₁, j₁⟩ ⟨n₂, j₂⟩ h
    have hn : n₁ = n₂ := (Prod.ext_iff.mp h).2; subst hn
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel (Prod.ext_iff.mp h).1)))
  have houter := ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp
    (hsum.comp_injective hg)).2
  let c₁ : ℝ := min 1 ((2 : ℝ) ^ (-s₁.re)); let c₃ : ℝ := min 1 ((3 : ℝ) ^ (-s₃.re))
  have hc : 0 < c₁ * c₃ := mul_pos (lt_min zero_lt_one (by positivity))
    (lt_min zero_lt_one (by positivity))
  have hle (n : ℕ) : (c₁ * c₃) * (n + 1 : ℝ) ^ (1 - (s₁.re + s₂.re + s₃.re)) ≤
      ∑' j : Fin (n + 1), ‖mordellTornheimTerm s₁ s₂ s₃ (n + j.1, n)‖ := by
    rw [tsum_fintype]
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hterm (j : Fin (n + 1)) : (c₁ * c₃) * (n + 1 : ℝ) ^ (-(s₁.re + s₂.re + s₃.re)) ≤
        ‖mordellTornheimTerm s₁ s₂ s₃ (n + j.1, n)‖ := by
      rw [norm_mordellTornheimTerm]; dsimp only
      have hj_le : (j.1 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.2
      have hr1 := rpow_neg_ge_min_mul hn_pos
        (by push_cast; linarith : (n + 1 : ℝ) ≤ ((n + j.1 : ℕ) : ℝ) + 1)
        one_le_two (by push_cast; linarith : ((n + j.1 : ℕ) : ℝ) + 1 ≤ 2 * (n + 1 : ℝ)) s₁.re
      have hr3 := rpow_neg_ge_min_mul hn_pos
        (by push_cast; linarith : (n + 1 : ℝ) ≤ ((n + j.1 : ℕ) : ℝ) + n + 2)
        (by norm_num : (1 : ℝ) ≤ 3)
        (by push_cast; linarith : ((n + j.1 : ℕ) : ℝ) + n + 2 ≤ 3 * (n + 1 : ℝ)) s₃.re
      rw [show (n + 1 : ℝ) ^ (-(s₁.re + s₂.re + s₃.re)) =
          (n + 1 : ℝ) ^ (-s₁.re) * (n + 1 : ℝ) ^ (-s₂.re) * (n + 1 : ℝ) ^ (-s₃.re) by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf]
      exact (by ring : (c₁ * c₃) * ((n + 1 : ℝ) ^ (-s₁.re) * (n + 1 : ℝ) ^ (-s₂.re) *
          (n + 1 : ℝ) ^ (-s₃.re)) = (c₁ * (n + 1 : ℝ) ^ (-s₁.re)) * (n + 1 : ℝ) ^ (-s₂.re) *
          (c₃ * (n + 1 : ℝ) ^ (-s₃.re))).trans_le
        (mul_le_mul (mul_le_mul_of_nonneg_right hr1 (Real.rpow_nonneg hn_pos.le _)) hr3
          (by positivity) (by positivity))
    calc (c₁ * c₃) * (n + 1 : ℝ) ^ (1 - (s₁.re + s₂.re + s₃.re))
        = ∑ _j : Fin (n + 1), (c₁ * c₃) * (n + 1 : ℝ) ^ (-(s₁.re + s₂.re + s₃.re)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            show (1 - (s₁.re + s₂.re + s₃.re)) = 1 + (-(s₁.re + s₂.re + s₃.re)) by ring,
            Real.rpow_add hn_pos, Real.rpow_one]; push_cast; ring
      _ ≤ ∑ j : Fin (n + 1), ‖mordellTornheimTerm s₁ s₂ s₃ (n + j.1, n)‖ :=
          Finset.sum_le_sum fun j _ ↦ hterm j
  have hlt := summable_shift_nat_rpow_iff.mp (by
    simpa only [inv_mul_cancel_left₀ hc.ne'] using
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle houter).mul_left (c₁ * c₃)⁻¹)
  simp only [Complex.add_re]; linarith

private lemma exists_sector_majorant_of_mem_convDomain {s₁ s₂ s₃ : ℂ}
    (hs : (s₁, s₂, s₃) ∈ mordellTornheimConvDomain) :
    ∃ u : ℕ × ℕ → ℝ, Summable u ∧ (∀ mn, 0 ≤ u mn) ∧
      ∀ mn : ℕ × ℕ, mn.1 ≤ mn.2 → ‖mordellTornheimTerm s₁ s₂ s₃ mn‖ ≤ u mn := by
  rw [mem_mordellTornheimConvDomain_iff, Complex.add_re, Complex.add_re, Complex.add_re,
    Complex.add_re] at hs
  rcases hs with ⟨_, hs₂₃, hs₁₂₃⟩
  let C₃ : ℝ := max 1 ((2 : ℝ) ^ (-s₃.re))
  have hC₃ : 0 < C₃ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound_mn (mn : ℕ × ℕ) (hle : mn.1 ≤ mn.2) : ‖mordellTornheimTerm s₁ s₂ s₃ mn‖ ≤
      C₃ * ((mn.1 + 1 : ℝ) ^ (-s₁.re) * (mn.2 + 1 : ℝ) ^ (-(s₂.re + s₃.re))) := by
    rw [norm_mordellTornheimTerm]
    have hn_pos : (0 : ℝ) < mn.2 + 1 := by positivity
    have hmn_real : (mn.1 : ℝ) ≤ mn.2 := by exact_mod_cast hle
    have hr3 := rpow_neg_le_max_mul hn_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) mn.1] : (mn.2 + 1 : ℝ) ≤ (mn.1 : ℝ) + mn.2 + 2)
      one_le_two (by linarith : (mn.1 : ℝ) + mn.2 + 2 ≤ 2 * (mn.2 + 1 : ℝ)) s₃.re
    rw [show (mn.2 + 1 : ℝ) ^ (-(s₂.re + s₃.re)) =
        (mn.2 + 1 : ℝ) ^ (-s₂.re) * (mn.2 + 1 : ℝ) ^ (-s₃.re) by
      rw [← Real.rpow_add hn_pos]; ring_nf]
    exact (mul_le_mul_of_nonneg_left hr3 (by positivity)).trans_eq (by ring)
  by_cases hs₁ : 1 < s₁.re
  · exact ⟨fun mn ↦ C₃ * ((mn.1 + 1 : ℝ) ^ (-s₁.re) * (mn.2 + 1 : ℝ) ^ (-(s₂.re + s₃.re))),
      ((summable_shift_nat_rpow_of_lt (by linarith : -s₁.re < -1)).mul_of_nonneg
        (summable_shift_nat_rpow_of_lt (by linarith : -(s₂.re + s₃.re) < -1))
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C₃,
      fun _ ↦ by positivity, hbound_mn⟩
  · push Not at hs₁
    let ε : ℝ := (s₁.re + s₂.re + s₃.re - 2) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    refine ⟨fun mn ↦ C₃ * ((mn.1 + 1 : ℝ) ^ (-(1 + ε)) * (mn.2 + 1 : ℝ) ^ (-(1 + ε))),
      ((summable_shift_nat_rpow_of_lt (by linarith : -(1 + ε) < -1)).mul_of_nonneg
        (summable_shift_nat_rpow_of_lt (by linarith : -(1 + ε) < -1))
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C₃,
      fun _ ↦ by positivity, fun mn hle ↦ (hbound_mn mn hle).trans (mul_le_mul_of_nonneg_left ?_
        hC₃.le)⟩
    have hm_pos : (0 : ℝ) < mn.1 + 1 := by positivity
    have hn_pos : (0 : ℝ) < mn.2 + 1 := by positivity
    have h1_le := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm_pos.le
      (by exact_mod_cast Nat.add_le_add_right hle 1 : (mn.1 + 1 : ℝ) ≤ mn.2 + 1)
      (by linarith : 0 ≤ 1 - s₁.re + ε)) (Real.rpow_nonneg hm_pos.le (s₁.re - 1 - ε))
    rw [← Real.rpow_add hm_pos, show (1 - s₁.re + ε) + (s₁.re - 1 - ε) = 0 by ring,
      Real.rpow_zero] at h1_le
    have hmul := mul_le_mul_of_nonneg_left h1_le (mul_nonneg
      (Real.rpow_nonneg hm_pos.le (-s₁.re)) (Real.rpow_nonneg hn_pos.le (-(s₂.re + s₃.re))))
    rw [mul_one] at hmul; refine hmul.trans_eq ?_
    rw [show (mn.1 + 1 : ℝ) ^ (-s₁.re) * (mn.2 + 1 : ℝ) ^ (-(s₂.re + s₃.re)) *
        ((mn.2 + 1 : ℝ) ^ (1 - s₁.re + ε) * (mn.1 + 1 : ℝ) ^ (s₁.re - 1 - ε)) =
        ((mn.1 + 1 : ℝ) ^ (-s₁.re) * (mn.1 + 1 : ℝ) ^ (s₁.re - 1 - ε)) *
        ((mn.2 + 1 : ℝ) ^ (-(s₂.re + s₃.re)) * (mn.2 + 1 : ℝ) ^ (1 - s₁.re + ε)) by ring,
      ← Real.rpow_add hm_pos, ← Real.rpow_add hn_pos]
    congr 1; · congr 1; ring
    · congr 1; dsimp [ε]; ring

/-- **Okamoto--Onozuka exact convergence criterion**: the double Mordell--Tornheim Dirichlet
series is absolutely summable over `ℕ × ℕ` if and only if
`(s₁, s₂, s₃) ∈ mordellTornheimConvDomain`. -/
theorem summable_norm_mordellTornheimTerm_iff {s₁ s₂ s₃ : ℂ} :
    Summable (fun mn : ℕ × ℕ ↦ ‖mordellTornheimTerm s₁ s₂ s₃ mn‖) ↔
      (s₁, s₂, s₃) ∈ mordellTornheimConvDomain := by
  constructor
  · intro hsum
    have hswap := ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hsum).congr fun mn ↦
      (norm_mordellTornheimTerm_swap s₂ s₁ s₃ mn).symm
    rw [mem_mordellTornheimConvDomain_iff]
    exact ⟨by simpa [add_comm] using one_lt_snd_add_re_of_summable hswap,
      one_lt_snd_add_re_of_summable hsum, two_lt_sum_re_of_summable hsum⟩
  · intro hs
    obtain ⟨u₁, hu₁_sum, hu₁_nn, hu₁_le⟩ := exists_sector_majorant_of_mem_convDomain hs
    obtain ⟨u₂, hu₂_sum, hu₂_nn, hu₂_le⟩ := exists_sector_majorant_of_mem_convDomain
      ((mem_mordellTornheimConvDomain_swap_iff s₁ s₂ s₃).mp hs)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun mn ↦ ?_)
      (hu₁_sum.add ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hu₂_sum))
    rcases le_total mn.1 mn.2 with hle | hle
    · exact (hu₁_le mn hle).trans (le_add_of_nonneg_right (hu₂_nn _))
    · rw [norm_mordellTornheimTerm_swap]
      exact (hu₂_le (mn.2, mn.1) hle).trans (le_add_of_nonneg_left (hu₁_nn _))

/-- Summability of `MultipleZeta.mordellTornheimTerm` on
`MultipleZeta.mordellTornheimConvDomain`. -/
theorem summable_mordellTornheimTerm_of_mem_convDomain {s₁ s₂ s₃ : ℂ}
    (hs : (s₁, s₂, s₃) ∈ mordellTornheimConvDomain) : Summable (mordellTornheimTerm s₁ s₂ s₃) :=
  (summable_norm_mordellTornheimTerm_iff.mpr hs).of_norm

private lemma three_factor_rpow_log_le {x₁ x₂ x₃ w₁ w₂ w₃ σ₁ σ₂ σ₃ η : ℝ}
    (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hx₃ : 1 ≤ x₃) (hη : 0 < η)
    (hw₁ : σ₁ + η ≤ w₁) (hw₂ : σ₂ + η ≤ w₂) (hw₃ : σ₃ + η ≤ w₃) :
    x₁ ^ (-w₁) * x₂ ^ (-w₂) * x₃ ^ (-w₃) * (Real.log x₁ + Real.log x₂ + Real.log x₃) ≤
      (3 / η) * (x₁ ^ (-σ₁) * x₂ ^ (-σ₂) * x₃ ^ (-σ₃)) := by
  have hterm (A B C WA WB WC SA SB SC : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
      (hWA : SA + η ≤ WA) (hWB : SB + η ≤ WB) (hWC : SC + η ≤ WC) :
      (A ^ (-WA) * Real.log A) * B ^ (-WB) * C ^ (-WC) ≤
        (1 / η) * (A ^ (-SA) * B ^ (-SB) * C ^ (-SC)) := by
    have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
    have hlog : Real.log A ≤ A ^ η / η := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hA_pos η)
      rw [Real.log_rpow hA_pos] at h1; rw [le_div_iff₀ hη]; linarith
    have hrA : A ^ (-WA) * Real.log A ≤ (1 / η) * A ^ (-SA) :=
      (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
        ((by rw [mul_div_assoc', ← Real.rpow_add hA_pos]; ring_nf :
          A ^ (-WA) * (A ^ η / η) = (1 / η) * A ^ (η - WA)).trans_le
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by linarith))
            (by positivity)))
    exact (mul_le_mul (mul_le_mul hrA (Real.rpow_le_rpow_of_exponent_le hB (by linarith :
      -WB ≤ -SB)) (by positivity) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hC (by linarith : -WC ≤ -SC))
      (by positivity) (by positivity)).trans_eq (by ring)
  have h1 : x₁ ^ (-w₁) * x₂ ^ (-w₂) * x₃ ^ (-w₃) * Real.log x₁ ≤
      (1 / η) * (x₁ ^ (-σ₁) * x₂ ^ (-σ₂) * x₃ ^ (-σ₃)) := by
    simpa only [show x₁ ^ (-w₁) * x₂ ^ (-w₂) * x₃ ^ (-w₃) * Real.log x₁ =
      (x₁ ^ (-w₁) * Real.log x₁) * x₂ ^ (-w₂) * x₃ ^ (-w₃) by ring] using
      hterm x₁ x₂ x₃ w₁ w₂ w₃ σ₁ σ₂ σ₃ hx₁ hx₂ hx₃ hw₁ hw₂ hw₃
  have h2 : x₁ ^ (-w₁) * x₂ ^ (-w₂) * x₃ ^ (-w₃) * Real.log x₂ ≤
      (1 / η) * (x₁ ^ (-σ₁) * x₂ ^ (-σ₂) * x₃ ^ (-σ₃)) := by
    simpa only [show x₁ ^ (-w₁) * x₂ ^ (-w₂) * x₃ ^ (-w₃) * Real.log x₂ =
      (x₂ ^ (-w₂) * Real.log x₂) * x₁ ^ (-w₁) * x₃ ^ (-w₃) by ring,
      show x₂ ^ (-σ₂) * x₁ ^ (-σ₁) * x₃ ^ (-σ₃) =
        x₁ ^ (-σ₁) * x₂ ^ (-σ₂) * x₃ ^ (-σ₃) by ring] using
      hterm x₂ x₁ x₃ w₂ w₁ w₃ σ₂ σ₁ σ₃ hx₂ hx₁ hx₃ hw₂ hw₁ hw₃
  have h3 : x₁ ^ (-w₁) * x₂ ^ (-w₂) * x₃ ^ (-w₃) * Real.log x₃ ≤
      (1 / η) * (x₁ ^ (-σ₁) * x₂ ^ (-σ₂) * x₃ ^ (-σ₃)) := by
    simpa only [show x₁ ^ (-w₁) * x₂ ^ (-w₂) * x₃ ^ (-w₃) * Real.log x₃ =
      (x₃ ^ (-w₃) * Real.log x₃) * x₁ ^ (-w₁) * x₂ ^ (-w₂) by ring,
      show x₃ ^ (-σ₃) * x₁ ^ (-σ₁) * x₂ ^ (-σ₂) =
        x₁ ^ (-σ₁) * x₂ ^ (-σ₂) * x₃ ^ (-σ₃) by ring] using
      hterm x₃ x₁ x₂ w₃ w₁ w₂ σ₃ σ₁ σ₂ hx₃ hx₁ hx₂ hw₃ hw₁ hw₂
  rw [mul_add, mul_add]
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

private lemma hasFDerivAt_mordellTornheimTerm (mn : ℕ × ℕ) (w : ℂ × ℂ × ℂ) :
    HasFDerivAt (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimTerm s.1 s.2.1 s.2.2 mn)
      (mordellTornheimTerm w.1 w.2.1 w.2.2 mn •
        (-(Real.log (mn.1 + 1 : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ) -
          (Real.log (mn.2 + 1 : ℝ) : ℂ) •
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) -
          (Real.log (mn.1 + mn.2 + 2 : ℝ) : ℂ) •
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))))) w := by
  let L₁ : ℂ × ℂ × ℂ →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let L₂ : ℂ × ℂ × ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let L₃ : ℂ × ℂ × ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  have hd (a : ℝ) (ha : 0 < a) (L : ℂ × ℂ × ℂ →L[ℂ] ℂ) :
      HasFDerivAt (fun s : ℂ × ℂ × ℂ ↦ (a : ℂ) ^ (-L s))
        (((a : ℂ) ^ (-L w) * (Real.log a : ℂ)) • (-L)) w := by
    rw [Complex.ofReal_log ha.le]
    exact (L.hasFDerivAt.neg).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))
  have hf_eq : (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimTerm s.1 s.2.1 s.2.2 mn) =
      fun s ↦ ((mn.1 + 1 : ℝ) : ℂ) ^ (-L₁ s) * ((mn.2 + 1 : ℝ) : ℂ) ^ (-L₂ s) *
        ((mn.1 + mn.2 + 2 : ℝ) : ℂ) ^ (-L₃ s) := by
    ext s; simp only [mordellTornheimTerm_apply, L₁, L₂, L₃, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']; push_cast; rfl
  rw [hf_eq]
  refine (((hd (mn.1 + 1) (by positivity) L₁).mul (hd (mn.2 + 1) (by positivity) L₂)).mul
    (hd (mn.1 + mn.2 + 2) (by positivity) L₃)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  have hL1 : L₁ h = h.1 := rfl; have hL2 : L₂ h = h.2.1 := rfl; have hL3 : L₃ h = h.2.2 := rfl
  have hw1 : L₁ w = w.1 := rfl; have hw2 : L₂ w = w.2.1 := rfl; have hw3 : L₃ w = w.2.2 := rfl
  simp only [add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul, Pi.mul_apply,
    mordellTornheimTerm_apply]
  rw [hL1, hL2, hL3, hw1, hw2, hw3]; push_cast; ring

private lemma isOpen_convex_re_box (s₀ : ℂ × ℂ × ℂ) {η : ℝ} (hη : 0 < η) :
    let V : Set (ℂ × ℂ × ℂ) :=
      {s | |s.1.re - s₀.1.re| < η ∧ |s.2.1.re - s₀.2.1.re| < η ∧ |s.2.2.re - s₀.2.2.re| < η}
    IsOpen V ∧ Convex ℝ V ∧ s₀ ∈ V := by
  refine ⟨(isOpen_lt (continuous_abs.comp ((Complex.continuous_re.comp continuous_fst).sub
      continuous_const)) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp ((Complex.continuous_re.comp
      (continuous_fst.comp continuous_snd)).sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ((Complex.continuous_re.comp
        (continuous_snd.comp continuous_snd)).sub continuous_const)) continuous_const)),
    fun x hx y hy a b ha hb hab ↦ ?_, ⟨by simpa using hη, by simpa using hη, by simpa using hη⟩⟩
  change |x.1.re - s₀.1.re| < η ∧ |x.2.1.re - s₀.2.1.re| < η ∧ |x.2.2.re - s₀.2.2.re| < η at hx
  change |y.1.re - s₀.1.re| < η ∧ |y.2.1.re - s₀.2.1.re| < η ∧ |y.2.2.re - s₀.2.2.re| < η at hy
  change |(a • x + b • y).1.re - s₀.1.re| < η ∧ |(a • x + b • y).2.1.re - s₀.2.1.re| < η ∧
    |(a • x + b • y).2.2.re - s₀.2.2.re| < η
  have hstep (u v c : ℝ) (hu : |u - c| < η) (hv : |v - c| < η) : |(a * u + b * v) - c| < η := by
    rw [show (a * u + b * v) - c = a * (u - c) + b * (v - c) by
      calc (a * u + b * v) - c = (a * u + b * v) - (a + b) * c := by rw [hab, one_mul]
        _ = a * (u - c) + b * (v - c) := by ring]
    have htri := abs_add_le (a * (u - c)) (b * (v - c))
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have := mul_lt_mul_of_pos_left hu ha_pos
      have := mul_le_mul_of_nonneg_left hv.le hb
      nlinarith
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul]
  exact ⟨hstep _ _ _ hx.1 hy.1, hstep _ _ _ hx.2.1 hy.2.1, hstep _ _ _ hx.2.2 hy.2.2⟩

/-- Joint complex differentiability (holomorphy) of `MultipleZeta.mordellTornheimSeries` on
`MultipleZeta.mordellTornheimConvDomain`. -/
theorem differentiableOn_mordellTornheimSeries :
    DifferentiableOn ℂ (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimSeries s.1 s.2.1 s.2.2)
      mordellTornheimConvDomain := by
  intro s₀ hs₀
  rw [mem_mordellTornheimConvDomain_iff, Complex.add_re, Complex.add_re, Complex.add_re,
    Complex.add_re] at hs₀
  let d : ℝ := min (s₀.1.re + s₀.2.2.re - 1)
    (min (s₀.2.1.re + s₀.2.2.re - 1) (s₀.1.re + s₀.2.1.re + s₀.2.2.re - 2))
  have hd : 0 < d := lt_min (by linarith [hs₀.1])
    (lt_min (by linarith [hs₀.2.1]) (by linarith [hs₀.2.2]))
  let η : ℝ := d / 8; have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨hVo, hVc, hs₀V⟩ := isOpen_convex_re_box s₀ hη
  let σ₁ : ℝ := s₀.1.re - 2 * η; let σ₂ : ℝ := s₀.2.1.re - 2 * η; let σ₃ : ℝ := s₀.2.2.re - 2 * η
  have hσ_mem : ((σ₁ : ℂ), (σ₂ : ℂ), (σ₃ : ℂ)) ∈ mordellTornheimConvDomain := by
    rw [mem_mordellTornheimConvDomain_iff]; simp only [Complex.add_re, Complex.ofReal_re]
    have hd1 : d ≤ s₀.1.re + s₀.2.2.re - 1 := min_le_left _ _
    have hd2 : d ≤ s₀.2.1.re + s₀.2.2.re - 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hd3 : d ≤ s₀.1.re + s₀.2.1.re + s₀.2.2.re - 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by dsimp [σ₁, σ₃, η]; linarith, by dsimp [σ₂, σ₃, η]; linarith,
      by dsimp [σ₁, σ₂, σ₃, η]; linarith⟩
  let L₁ : ℂ × ℂ × ℂ →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let L₂ : ℂ × ℂ × ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let L₃ : ℂ × ℂ × ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  have hL₁ : ‖L₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, Prod.norm_def]; exact le_max_left ‖x.1‖ ‖x.2‖
  have hL₂ : ‖L₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, Prod.norm_def, Prod.norm_def]
    exact (le_max_left ‖x.2.1‖ ‖x.2.2‖).trans (le_max_right ‖x.1‖ _)
  have hL₃ : ‖L₃‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, Prod.norm_def, Prod.norm_def]
    exact (le_max_right ‖x.2.1‖ ‖x.2.2‖).trans (le_max_right ‖x.1‖ _)
  have hbound (mn : ℕ × ℕ) (w : ℂ × ℂ × ℂ)
      (hw : |w.1.re - s₀.1.re| < η ∧ |w.2.1.re - s₀.2.1.re| < η ∧ |w.2.2.re - s₀.2.2.re| < η) :
      ‖mordellTornheimTerm w.1 w.2.1 w.2.2 mn •
        (-(Real.log (mn.1 + 1 : ℝ) : ℂ) • L₁ - (Real.log (mn.2 + 1 : ℝ) : ℂ) • L₂ -
          (Real.log (mn.1 + mn.2 + 2 : ℝ) : ℂ) • L₃)‖ ≤
        (3 / η) * ‖mordellTornheimTerm σ₁ σ₂ σ₃ mn‖ := by
    have hm1 : (1 : ℝ) ≤ mn.1 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) mn.1]
    have hn1 : (1 : ℝ) ≤ mn.2 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) mn.2]
    have hmn1 : (1 : ℝ) ≤ mn.1 + mn.2 + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) mn.1, Nat.cast_nonneg (α := ℝ) mn.2]
    have hsm (x : ℝ) (hx : 1 ≤ x) (L : ℂ × ℂ × ℂ →L[ℂ] ℂ) (hL : ‖L‖ ≤ 1) :
        ‖(Real.log x : ℂ) • L‖ ≤ Real.log x := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hx)]
      exact mul_le_of_le_one_right (Real.log_nonneg hx) hL
    have hLnorm :
        ‖-(Real.log (mn.1 + 1 : ℝ) : ℂ) • L₁ - (Real.log (mn.2 + 1 : ℝ) : ℂ) • L₂ -
          (Real.log (mn.1 + mn.2 + 2 : ℝ) : ℂ) • L₃‖ ≤
          Real.log (mn.1 + 1 : ℝ) + Real.log (mn.2 + 1 : ℝ) + Real.log (mn.1 + mn.2 + 2 : ℝ) := by
      have h1 := norm_sub_le (-(Real.log (mn.1 + 1 : ℝ) : ℂ) • L₁ -
        (Real.log (mn.2 + 1 : ℝ) : ℂ) • L₂) ((Real.log (mn.1 + mn.2 + 2 : ℝ) : ℂ) • L₃)
      have h2 := norm_sub_le (-(Real.log (mn.1 + 1 : ℝ) : ℂ) • L₁)
        ((Real.log (mn.2 + 1 : ℝ) : ℂ) • L₂)
      have hn1' : ‖-(Real.log (mn.1 + 1 : ℝ) : ℂ) • L₁‖ ≤ Real.log (mn.1 + 1 : ℝ) := by
        rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hm1)]
        exact mul_le_of_le_one_right (Real.log_nonneg hm1) hL₁
      have := hsm _ hn1 L₂ hL₂; have := hsm _ hmn1 L₃ hL₃; linarith
    rw [norm_smul, norm_mordellTornheimTerm, norm_mordellTornheimTerm, Complex.ofReal_re,
      Complex.ofReal_re, Complex.ofReal_re]
    exact (mul_le_mul_of_nonneg_left hLnorm (by positivity)).trans
      (three_factor_rpow_log_le (σ₁ := σ₁) (σ₂ := σ₂) (σ₃ := σ₃) hm1 hn1 hmn1 hη
        (by dsimp [σ₁]; linarith [(abs_lt.mp hw.1).1])
        (by dsimp [σ₂]; linarith [(abs_lt.mp hw.2.1).1])
        (by dsimp [σ₃]; linarith [(abs_lt.mp hw.2.2).1]))
  have hs₀_conv : (s₀.1, s₀.2.1, s₀.2.2) ∈ mordellTornheimConvDomain := by
    rw [mem_mordellTornheimConvDomain_iff, Complex.add_re, Complex.add_re, Complex.add_re,
      Complex.add_re]; exact hs₀
  exact (hasFDerivAt_tsum_of_isPreconnected
    ((summable_norm_mordellTornheimTerm_iff.mpr hσ_mem).mul_left (3 / η)) hVo hVc.isPreconnected
    (fun mn w _ ↦ hasFDerivAt_mordellTornheimTerm mn w) hbound hs₀V
    (summable_mordellTornheimTerm_of_mem_convDomain hs₀_conv)
    hs₀V).differentiableAt.differentiableWithinAt

/-- Swap symmetry of `MultipleZeta.mordellTornheimSeries` in the first two variables. -/
theorem mordellTornheimSeries_swap (s₁ s₂ s₃ : ℂ) :
    mordellTornheimSeries s₁ s₂ s₃ = mordellTornheimSeries s₂ s₁ s₃ := by
  rw [mordellTornheimSeries_def, mordellTornheimSeries_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun mn ↦ ?_
  rw [mordellTornheimTerm_apply, mordellTornheimTerm_apply]
  dsimp only [Equiv.prodComm_apply, Prod.swap]; rw [add_comm (mn.2 : ℂ) (mn.1 : ℂ)]; ring

/-- Membership of `(s₁, s₂, s₃)` in `MultipleZeta.mordellTornheimConvDomain` implied by
membership of the two shifted arguments `(s₁ - 1, s₂, s₃ + 1)` and `(s₁, s₂ - 1, s₃ + 1)`. -/
theorem mem_mordellTornheimConvDomain_of_shift {s₁ s₂ s₃ : ℂ}
    (h₁ : (s₁ - 1, s₂, s₃ + 1) ∈ mordellTornheimConvDomain)
    (h₂ : (s₁, s₂ - 1, s₃ + 1) ∈ mordellTornheimConvDomain) :
    (s₁, s₂, s₃) ∈ mordellTornheimConvDomain := by
  rw [mem_mordellTornheimConvDomain_iff] at h₁ h₂ ⊢
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at h₁ h₂ ⊢
  exact ⟨by linarith [h₁.1], by linarith [h₂.2.1], by linarith [h₁.2.2]⟩

/-- Tornheim's partial-fraction recurrence for `MultipleZeta.mordellTornheimSeries`. -/
theorem mordellTornheimSeries_eq_add_shift {s₁ s₂ s₃ : ℂ}
    (h₁ : (s₁ - 1, s₂, s₃ + 1) ∈ mordellTornheimConvDomain)
    (h₂ : (s₁, s₂ - 1, s₃ + 1) ∈ mordellTornheimConvDomain) :
    mordellTornheimSeries s₁ s₂ s₃ =
      mordellTornheimSeries (s₁ - 1) s₂ (s₃ + 1) + mordellTornheimSeries s₁ (s₂ - 1) (s₃ + 1) := by
  rw [mordellTornheimSeries_def, mordellTornheimSeries_def, mordellTornheimSeries_def,
    ← (summable_mordellTornheimTerm_of_mem_convDomain h₁).tsum_add
      (summable_mordellTornheimTerm_of_mem_convDomain h₂)]
  refine tsum_congr fun mn ↦ ?_
  rw [mordellTornheimTerm_apply, mordellTornheimTerm_apply, mordellTornheimTerm_apply]
  have ha : (mn.1 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero mn.1
  have hb : (mn.2 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero mn.2
  have hc : (mn.1 + mn.2 + 2 : ℂ) ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (by exact_mod_cast Nat.succ_ne_zero (mn.1 + mn.2 + 1) : ((mn.1 + mn.2 + 2 : ℕ) : ℂ) ≠ 0)
  rw [show -(s₁ - 1) = -s₁ + 1 by ring, Complex.cpow_add _ _ ha, Complex.cpow_one,
    show -(s₂ - 1) = -s₂ + 1 by ring, Complex.cpow_add _ _ hb, Complex.cpow_one,
    show -(s₃ + 1) = -s₃ + (-1) by ring, Complex.cpow_add _ _ hc, Complex.cpow_neg_one]
  calc (mn.1 + 1 : ℂ) ^ (-s₁) * (mn.2 + 1 : ℂ) ^ (-s₂) * (mn.1 + mn.2 + 2 : ℂ) ^ (-s₃)
      = (mn.1 + 1 : ℂ) ^ (-s₁) * (mn.2 + 1 : ℂ) ^ (-s₂) * (mn.1 + mn.2 + 2 : ℂ) ^ (-s₃) *
          (((mn.1 + 1 : ℂ) + (mn.2 + 1 : ℂ)) * (mn.1 + mn.2 + 2 : ℂ)⁻¹) := by
        rw [show (mn.1 + 1 : ℂ) + (mn.2 + 1 : ℂ) = (mn.1 + mn.2 + 2 : ℂ) by ring,
          mul_inv_cancel₀ hc, mul_one]
    _ = _ := by ring

/-- Membership of `(0, s₂, s₃)` in `MultipleZeta.mordellTornheimConvDomain` when
$\mathrm{Re}(s_3) > 1$ and $\mathrm{Re}(s_2 + s_3) > 2$. -/
theorem mem_mordellTornheimConvDomain_zero_left {s₂ s₃ : ℂ} (hs₃ : 1 < s₃.re)
    (hs₂₃ : 2 < (s₂ + s₃).re) : (0, s₂, s₃) ∈ mordellTornheimConvDomain := by
  rw [mem_mordellTornheimConvDomain_iff]; simp only [zero_add]
  exact ⟨hs₃, by rw [Complex.add_re] at hs₂₃ ⊢; linarith, hs₂₃⟩

/-- Boundary evaluation of `MultipleZeta.mordellTornheimSeries` at $s_1 = 0$ as a double series
over strictly decreasing pairs $k > n \ge 1$ under the convergence hypotheses $\mathrm{Re}(s_3) > 1$
and $\mathrm{Re}(s_2 + s_3) > 2$. -/
theorem mordellTornheimSeries_zero_left {s₂ s₃ : ℂ} (hs₃ : 1 < s₃.re)
    (hs₂₃ : 2 < (s₂ + s₃).re) : mordellTornheimSeries 0 s₂ s₃ =
      ∑' u : {u : Fin 2 → ℕ // StrictAnti u},
        ((u.1 1 + 1 : ℂ) ^ (-s₂)) * ((u.1 0 + 1 : ℂ) ^ (-s₃)) := by
  let e : ℕ × ℕ ≃ {u : Fin 2 → ℕ // StrictAnti u} :=
    { toFun := fun mn ↦ ⟨![mn.1 + mn.2 + 1, mn.2], fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl 0)
        · change mn.2 < mn.1 + mn.2 + 1; omega
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl 1)⟩
      invFun := fun u ↦ (u.1 0 - u.1 1 - 1, u.1 1)
      left_inv := fun mn ↦ Prod.ext (by dsimp; omega) rfl
      right_inv := fun u ↦ Subtype.ext (funext fun i ↦ by
        have hlt : u.1 1 < u.1 0 := u.2 Fin.zero_lt_one
        fin_cases i <;> [exact (by dsimp; omega); rfl]) }
  have hsum := (summable_mordellTornheimTerm_of_mem_convDomain
    (mem_mordellTornheimConvDomain_zero_left hs₃ hs₂₃)).hasSum
  have heq : (fun u : {u : Fin 2 → ℕ // StrictAnti u} ↦ mordellTornheimTerm 0 s₂ s₃ (e.symm u)) =
      fun u ↦ ((u.1 1 + 1 : ℂ) ^ (-s₂)) * ((u.1 0 + 1 : ℂ) ^ (-s₃)) := by
    ext u; rw [mordellTornheimTerm_apply]
    have hlt : u.1 1 < u.1 0 := u.2 Fin.zero_lt_one
    have he1 : ((e.symm u).1 : ℂ) + (e.symm u).2 + 2 = (u.1 0 : ℂ) + 1 := by
      dsimp [e]; exact_mod_cast (by omega : (u.1 0 - u.1 1 - 1) + u.1 1 + 2 = u.1 0 + 1)
    rw [neg_zero, Complex.cpow_zero, one_mul, he1]; rfl
  rw [mordellTornheimSeries_def, ← heq]
  exact ((e.symm.hasSum_iff).mpr hsum).tsum_eq.symm

/-- Boundary MZV bridge at $s_1 = 0$ and integer weights $k_2 \ge 1$, $k_3 \ge 2$:
$\zeta_{\mathrm{MT}}^{\mathrm{ser}}(0, k_2; k_3) = \zeta(k_2, k_3)$. -/
theorem mordellTornheimSeries_zero_nat {k₂ k₃ : ℕ} (hk₂ : 1 ≤ k₂) (hk₃ : 2 ≤ k₃) :
    mordellTornheimSeries 0 k₂ k₃ = (mzv [k₂, k₃] : ℂ) := by
  rw [mordellTornheimSeries_zero_left
      (by simp only [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k₃))
      (by simp only [Complex.add_re, Complex.natCast_re]; exact_mod_cast (by omega : 2 < k₂ + k₃)),
    mzv_def, List.reverse_cons, List.reverse_singleton, List.singleton_append, multipleZeta_def,
    Complex.ofReal_tsum]
  refine tsum_congr fun u ↦ ?_
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]; rw [Fin.prod_univ_two]
  simp only [Fin.isValue, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_one,
    List.getElem_cons_succ, Complex.ofReal_mul, one_div]
  rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_natCast, Complex.cpow_natCast, mul_comm]
  push_cast; rfl

/-- Boundary MZV bridge at $s_2 = 0$ and integer weights $k_1 \ge 1$, $k_3 \ge 2$:
$\zeta_{\mathrm{MT}}^{\mathrm{ser}}(k_1, 0; k_3) = \zeta(k_1, k_3)$. -/
theorem mordellTornheimSeries_nat_zero {k₁ k₃ : ℕ} (hk₁ : 1 ≤ k₁) (hk₃ : 2 ≤ k₃) :
    mordellTornheimSeries k₁ 0 k₃ = (mzv [k₁, k₃] : ℂ) := by
  rw [mordellTornheimSeries_swap, mordellTornheimSeries_zero_nat hk₁ hk₃]

/-- Tornheim's evaluation $\zeta_{\mathrm{MT}}^{\mathrm{ser}}(1, 1; 1) = 2\zeta(3)$. -/
theorem mordellTornheimSeries_one_one_one :
    mordellTornheimSeries 1 1 1 = 2 * riemannZeta 3 := by
  rw [mordellTornheimSeries_eq_add_shift
    (by rw [mem_mordellTornheimConvDomain_iff]; norm_num)
    (by rw [mem_mordellTornheimConvDomain_iff]; norm_num)]
  have h012 : mordellTornheimSeries ((1 : ℂ) - 1) (1 : ℂ) ((1 : ℂ) + 1) = (mzv [1, 2] : ℂ) := by
    simpa only [sub_self, Nat.cast_one, show (1 : ℂ) + 1 = (2 : ℕ) by norm_num] using
      mordellTornheimSeries_zero_nat (k₂ := 1) (k₃ := 2) le_rfl (by omega)
  have h102 : mordellTornheimSeries (1 : ℂ) ((1 : ℂ) - 1) ((1 : ℂ) + 1) = (mzv [1, 2] : ℂ) := by
    simpa only [sub_self, Nat.cast_one, show (1 : ℂ) + 1 = (2 : ℕ) by norm_num] using
      mordellTornheimSeries_nat_zero (k₁ := 1) (k₃ := 2) le_rfl (by omega)
  have hmzv12 : (mzv [1, 2] : ℂ) = riemannZeta 3 := by
    rw [mzv_def, List.reverse_cons, List.reverse_singleton, List.singleton_append,
      multipleZeta_two_one_eq_three, multipleZeta_singleton_eq_riemannZeta (by omega : 2 ≤ 3)]
    norm_num
  rw [h012, h102, hmzv12, two_mul]

end DoubleSeries

end MultipleZeta
