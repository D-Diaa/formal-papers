module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generic Implicit Algebraic Lifting

This module proves continuous local lifting of real solutions to rational-coefficient polynomial
systems at $\mathbb{Q}$-algebraically independent parameters under standard Lean axioms, without
quantifier elimination: if $F_i(X, Y) \in \mathbb{Q}[X_\sigma, Y_\rho]$ ($i \in \tau$) vanishes at
$(p, y_0)$ over a $\mathbb{Q}$-generic point $p \in \mathbb{R}^\sigma$, then there exists a
continuous local section $q \mapsto \eta(q)$ near $p$ with $\eta(p) = y_0$ and $F_i(q, \eta(q)) = 0$
for all $i \in \tau$.

## Main declarations

* `EuclideanGeometry.exists_continuous_aeval_eq_zero_near_generic`: continuous local lifting of
  real solutions to $\mathbb{Q}$-polynomial systems at $\mathbb{Q}$-generic parameters.
-/

public section

open scoped Topology

namespace EuclideanGeometry

section PseudoDivAndSimpleRoot

private lemma exists_pseudo_div {R : Type*} [CommRing R] (H G : Polynomial R) {d : ℕ}
    (hd : 0 < d) (hdeg : H.natDegree = d) :
    ∃ (N : ℕ) (Q Rrem : Polynomial R),
      Polynomial.C (H.coeff d) ^ N * G = Q * H + Rrem ∧ (Rrem = 0 ∨ Rrem.natDegree < d) := by
  induction hn : G.natDegree using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hG0 : G = 0
    · subst hG0
      exact ⟨0, 0, 0, by simp, Or.inl rfl⟩
    · by_cases hlt : n < d
      · exact ⟨0, 0, G, by simp, Or.inr (hn ▸ hlt)⟩
      · have hd_le : d ≤ n := Nat.le_of_not_lt hlt
        let c : R := H.coeff d
        let M : Polynomial R := Polynomial.monomial (n - d) (G.coeff n)
        let G₁ : Polynomial R := Polynomial.C c * G - M * H
        have hG₁_coeff_zero : ∀ k : ℕ, n ≤ k → G₁.coeff k = 0 := fun k hk ↦ by
          dsimp only [G₁, M]
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hk_eq : k = (k - (n - d)) + (n - d) := by omega
          conv_lhs => rhs; rw [hk_eq, Polynomial.coeff_monomial_mul]
          by_cases hkn : k = n
          · subst hkn
            rw [Nat.sub_sub_self hd_le]
            dsimp only [c]
            ring
          · have hgt : n < k := Nat.lt_of_le_of_ne hk (Ne.symm hkn)
            have hGk : G.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hn ▸ hgt)
            have hHk : H.coeff (k - (n - d)) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hGk, hHk]
            ring
        by_cases hG₁0 : G₁ = 0
        · refine ⟨1, M, 0, ?_, Or.inl rfl⟩
          rw [pow_one, add_zero]
          exact sub_eq_zero.mp hG₁0
        · have hdeg₁ : G₁.natDegree < n := by
            by_contra hge
            have hle : n ≤ G₁.natDegree := Nat.le_of_not_lt hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hG₁0 (hG₁_coeff_zero G₁.natDegree hle)
          obtain ⟨N₁, Q₁, R₁, hEq₁, hR₁⟩ := ih G₁.natDegree hdeg₁ G₁ rfl
          refine ⟨N₁ + 1, Q₁ + Polynomial.C c ^ N₁ * M, R₁, ?_, hR₁⟩
          have hstep : Polynomial.C c ^ (N₁ + 1) * G =
              Polynomial.C c ^ N₁ * G₁ + Polynomial.C c ^ N₁ * M * H := by
            dsimp only [G₁]
            rw [pow_succ]
            ring
          rw [hstep, hEq₁]
          ring

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mul_endpoints_neg_of_deriv_ne_zero {P : Polynomial ℝ} {a b r : ℝ}
    (har : a < r) (hrb : r < b) (hr0 : P.eval r = 0)
    (hderiv : ∀ t ∈ Set.Icc a b, P.derivative.eval t ≠ 0) :
    P.eval a * P.eval b < 0 := by
  have hab : a < b := har.trans hrb
  have hinj : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, P.eval x = P.eval y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hlt
        (fun t _ ↦ (P.hasDerivAt t).continuousAt.continuousWithinAt) hxy
        (fun t _ ↦ P.hasDerivAt t)
      exact hderiv c ⟨hx.1.trans (le_of_lt hc.1), (le_of_lt hc.2).trans hy.2⟩ hc0
    · obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hgt
        (fun t _ ↦ (P.hasDerivAt t).continuousAt.continuousWithinAt) hxy.symm
        (fun t _ ↦ P.hasDerivAt t)
      exact hderiv c ⟨hy.1.trans (le_of_lt hc.1), (le_of_lt hc.2).trans hx.2⟩ hc0
  have hr_mem : r ∈ Set.Icc a b := ⟨le_of_lt har, le_of_lt hrb⟩
  have ha_ne : P.eval a ≠ 0 := fun h0 ↦ (ne_of_lt har) (hinj a ⟨le_rfl, le_of_lt hab⟩ r hr_mem
    (h0.trans hr0.symm))
  have hb_ne : P.eval b ≠ 0 := fun h0 ↦ (ne_of_gt hrb) (hinj b ⟨le_of_lt hab, le_rfl⟩ r hr_mem
    (h0.trans hr0.symm))
  by_contra hnot_neg
  have hpos : 0 < P.eval a * P.eval b :=
    lt_of_le_of_ne (le_of_not_gt hnot_neg) (mul_ne_zero ha_ne hb_ne).symm
  have hcont : ContinuousOn (fun t ↦ P.eval t) (Set.Icc a b) :=
    fun t _ ↦ (P.hasDerivAt t).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · have hb_neg : P.eval b < 0 := by nlinarith
    obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr_mem⟩ hcont
    have hcr : P.eval r ≤ P.eval c := hc_max hr_mem
    rw [hr0] at hcr
    have hca : c ≠ a := fun h ↦ by subst h; linarith
    have hcb : c ≠ b := fun h ↦ by subst h; linarith
    have hc_ioo : c ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hc_mem.1 hca.symm, lt_of_le_of_ne hc_mem.2 hcb⟩
    have hloc : IsLocalMax (fun t ↦ P.eval t) c :=
      hc_max.isLocalMax (Icc_mem_nhds hc_ioo.1 hc_ioo.2)
    exact hderiv c hc_mem (hloc.hasDerivAt_eq_zero (P.hasDerivAt c))
  · have hb_pos : 0 < P.eval b := by nlinarith
    obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn ⟨r, hr_mem⟩ hcont
    have hcr : P.eval c ≤ P.eval r := hc_min hr_mem
    rw [hr0] at hcr
    have hca : c ≠ a := fun h ↦ by subst h; linarith
    have hcb : c ≠ b := fun h ↦ by subst h; linarith
    have hc_ioo : c ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hc_mem.1 hca.symm, lt_of_le_of_ne hc_mem.2 hcb⟩
    have hloc : IsLocalMin (fun t ↦ P.eval t) c :=
      hc_min.isLocalMin (Icc_mem_nhds hc_ioo.1 hc_ioo.2)
    exact hderiv c hc_mem (hloc.hasDerivAt_eq_zero (P.hasDerivAt c))

private lemma exists_root_Ioo_of_mul_neg {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hmul : P.eval a * P.eval b < 0) :
    ∃ t ∈ Set.Ioo a b, P.eval t = 0 := by
  have ha_ne : P.eval a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; exact lt_irrefl 0 hmul
  have hb_ne : P.eval b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; exact lt_irrefl 0 hmul
  have hcont : ContinuousOn (fun t ↦ P.eval t) (Set.Icc a b) :=
    fun t _ ↦ (P.hasDerivAt t).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · have hb_pos : 0 < P.eval b := by nlinarith
    obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc (le_of_lt hab) hcont
      ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
    have hta : t ≠ a := fun h ↦ ha_ne (h ▸ ht0)
    have htb : t ≠ b := fun h ↦ hb_ne (h ▸ ht0)
    exact ⟨t, ⟨lt_of_le_of_ne ht_mem.1 hta.symm, lt_of_le_of_ne ht_mem.2 htb⟩, ht0⟩
  · have hb_neg : P.eval b < 0 := by nlinarith
    obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc' (le_of_lt hab) hcont
      ⟨le_of_lt hb_neg, le_of_lt ha_pos⟩
    have hta : t ≠ a := fun h ↦ ha_ne (h ▸ ht0)
    have htb : t ≠ b := fun h ↦ hb_ne (h ▸ ht0)
    exact ⟨t, ⟨lt_of_le_of_ne ht_mem.1 hta.symm, lt_of_le_of_ne ht_mem.2 htb⟩, ht0⟩

private lemma exists_continuous_simple_root_lift {X : Type*} [TopologicalSpace X]
    (φ : X → Polynomial ℝ) {M : ℕ}
    (hdeg : ∀ w : X, (φ w).natDegree < M)
    (hcoeff_cont : ∀ k : ℕ, Continuous (fun w : X ↦ (φ w).coeff k))
    {w₀ : X} {α : ℝ} (hroot : (φ w₀).eval α = 0)
    (hderiv : (φ w₀).derivative.eval α ≠ 0) :
    ∃ (U : Set X) (θ : X → ℝ),
      IsOpen U ∧ w₀ ∈ U ∧ ContinuousOn θ U ∧ θ w₀ = α ∧
      ∀ w ∈ U, (φ w).eval (θ w) = 0 := by
  have heval_eq : ∀ (w : X) (t : ℝ),
      (φ w).eval t = ∑ k ∈ Finset.range M, (φ w).coeff k * t ^ k := fun w t ↦ by
    rw [Polynomial.eval_eq_sum_range' (hdeg w)]
  have hderiv_deg : ∀ w : X, (φ w).derivative.natDegree < M := fun w ↦
    (Polynomial.natDegree_derivative_le (φ w)).trans_lt (by have := hdeg w; omega)
  have hderiv_eq : ∀ (w : X) (t : ℝ),
      (φ w).derivative.eval t =
        ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * (φ w).coeff (k + 1) * t ^ k := fun w t ↦ by
    rw [Polynomial.eval_eq_sum_range' (hderiv_deg w)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_derivative]
    push_cast
    ring
  have heval_cont : Continuous (fun wt : X × ℝ ↦ (φ wt.1).eval wt.2) := by
    have heq : (fun wt : X × ℝ ↦ (φ wt.1).eval wt.2) =
        fun wt ↦ ∑ k ∈ Finset.range M, (φ wt.1).coeff k * wt.2 ^ k :=
      funext fun wt ↦ heval_eq wt.1 wt.2
    rw [heq]
    exact continuous_finset_sum_real _ _ fun k _ ↦
      ((hcoeff_cont k).comp continuous_fst).mul (continuous_snd.pow k)
  have hderiv_cont : Continuous (fun wt : X × ℝ ↦ (φ wt.1).derivative.eval wt.2) := by
    have heq : (fun wt : X × ℝ ↦ (φ wt.1).derivative.eval wt.2) =
        fun wt ↦ ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * (φ wt.1).coeff (k + 1) * wt.2 ^ k :=
      funext fun wt ↦ hderiv_eq wt.1 wt.2
    rw [heq]
    exact continuous_finset_sum_real _ _ fun k _ ↦
      (continuous_const.mul ((hcoeff_cont (k + 1)).comp continuous_fst)).mul
        (continuous_snd.pow k)
  have hnhds : {wt : X × ℝ | (φ wt.1).derivative.eval wt.2 ≠ 0} ∈ 𝓝 (w₀, α) :=
    (isOpen_ne.preimage hderiv_cont).mem_nhds hderiv
  rw [nhds_prod_eq] at hnhds
  obtain ⟨V₁, hV₁_nhds, V₂, hV₂_nhds, hV₁₂⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨U₁, hU₁_sub, hU₁_open, hw₀_U₁⟩ := mem_nhds_iff.mp hV₁_nhds
  obtain ⟨δ₀, hδ₀_pos, hball_V₂⟩ := Metric.mem_nhds_iff.mp hV₂_nhds
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hIcc_sub : Set.Icc (α - δ) (α + δ) ⊆ Metric.ball α δ₀ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [δ] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hderiv_nz : ∀ w ∈ U₁, ∀ t ∈ Set.Icc (α - δ) (α + δ), (φ w).derivative.eval t ≠ 0 :=
    fun w hw t ht ↦ hV₁₂ (Set.mk_mem_prod (hU₁_sub hw) (hball_V₂ (hIcc_sub ht)))
  have hinj_Icc : ∀ w ∈ U₁, ∀ x ∈ Set.Icc (α - δ) (α + δ), ∀ y ∈ Set.Icc (α - δ) (α + δ),
      (φ w).eval x = (φ w).eval y → x = y := by
    intro w hw x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hlt
        (fun t _ ↦ ((φ w).hasDerivAt t).continuousAt.continuousWithinAt) hxy
        (fun t _ ↦ (φ w).hasDerivAt t)
      exact hderiv_nz w hw c ⟨hx.1.trans (le_of_lt hc.1), (le_of_lt hc.2).trans hy.2⟩ hc0
    · obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hgt
        (fun t _ ↦ ((φ w).hasDerivAt t).continuousAt.continuousWithinAt) hxy.symm
        (fun t _ ↦ (φ w).hasDerivAt t)
      exact hderiv_nz w hw c ⟨hy.1.trans (le_of_lt hc.1), (le_of_lt hc.2).trans hx.2⟩ hc0
  have hmul_w₀ : (φ w₀).eval (α - δ) * (φ w₀).eval (α + δ) < 0 :=
    mul_endpoints_neg_of_deriv_ne_zero (by linarith) (by linarith) hroot (hderiv_nz w₀ hw₀_U₁)
  let U : Set X := U₁ ∩ {w : X | (φ w).eval (α - δ) * (φ w).eval (α + δ) < 0}
  have hcont_at_t : ∀ t : ℝ, Continuous (fun w : X ↦ (φ w).eval t) := fun t ↦
    heval_cont.comp (continuous_id.prodMk continuous_const)
  have hU_open : IsOpen U := hU₁_open.inter
    (isOpen_lt ((hcont_at_t (α - δ)).mul (hcont_at_t (α + δ))) continuous_const)
  have hw₀_U : w₀ ∈ U := ⟨hw₀_U₁, hmul_w₀⟩
  have hex : ∀ w ∈ U, ∃ t ∈ Set.Ioo (α - δ) (α + δ), (φ w).eval t = 0 := fun w hw ↦
    exists_root_Ioo_of_mul_neg (by linarith) hw.2
  classical
  let θ : X → ℝ := fun w ↦ if hw : w ∈ U then Classical.choose (hex w hw) else α
  have hθ_spec : ∀ w (hw : w ∈ U),
      θ w ∈ Set.Ioo (α - δ) (α + δ) ∧ (φ w).eval (θ w) = 0 := fun w hw ↦ by
    simpa only [θ, hw, ↓reduceDIte] using Classical.choose_spec (hex w hw)
  have hθ_w₀ : θ w₀ = α := by
    obtain ⟨hmem, h0⟩ := hθ_spec w₀ hw₀_U
    exact hinj_Icc w₀ hw₀_U₁ (θ w₀) ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩ α
      ⟨by linarith, by linarith⟩ (h0.trans hroot.symm)
  have hθ_cont : ContinuousOn θ U := by
    intro w₁ hw₁
    rw [continuousWithinAt_iff_continuousAt (hU_open.mem_nhds hw₁), ContinuousAt,
      Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨hθ₁_ioo, hθ₁_zero⟩ := hθ_spec w₁ hw₁
    let r : ℝ := min (ε / 2) (min (θ w₁ - (α - δ)) ((α + δ) - θ w₁) / 2)
    have hr_pos : 0 < r := by
      dsimp only [r]
      refine lt_min (half_pos hε) (half_pos (lt_min ?_ ?_)) <;> linarith [hθ₁_ioo.1, hθ₁_ioo.2]
    have hr_sub : Set.Icc (θ w₁ - r) (θ w₁ + r) ⊆ Set.Icc (α - δ) (α + δ) := fun t ht ↦ by
      have hr2 : r ≤ min (θ w₁ - (α - δ)) ((α + δ) - θ w₁) / 2 := min_le_right _ _
      have h1 : min (θ w₁ - (α - δ)) ((α + δ) - θ w₁) ≤ θ w₁ - (α - δ) := min_le_left _ _
      have h2 : min (θ w₁ - (α - δ)) ((α + δ) - θ w₁) ≤ (α + δ) - θ w₁ := min_le_right _ _
      constructor <;> linarith [ht.1, ht.2]
    have hmul_w₁ : (φ w₁).eval (θ w₁ - r) * (φ w₁).eval (θ w₁ + r) < 0 :=
      mul_endpoints_neg_of_deriv_ne_zero (by linarith) (by linarith) hθ₁_zero
        (fun t ht ↦ hderiv_nz w₁ hw₁.1 t (hr_sub ht))
    let W' : Set X := U ∩ {w : X | (φ w).eval (θ w₁ - r) * (φ w).eval (θ w₁ + r) < 0}
    have hW'_open : IsOpen W' := hU_open.inter
      (isOpen_lt ((hcont_at_t (θ w₁ - r)).mul (hcont_at_t (θ w₁ + r))) continuous_const)
    have hw₁_W' : w₁ ∈ W' := ⟨hw₁, hmul_w₁⟩
    refine Filter.mem_of_superset (hW'_open.mem_nhds hw₁_W') fun w hw ↦ ?_
    obtain ⟨t', ht'_ioo, ht'_zero⟩ := exists_root_Ioo_of_mul_neg (by linarith) hw.2
    have ht'_eq : θ w = t' := hinj_Icc w hw.1.1 (θ w)
      ⟨le_of_lt (hθ_spec w hw.1).1.1, le_of_lt (hθ_spec w hw.1).1.2⟩ t'
      (hr_sub ⟨le_of_lt ht'_ioo.1, le_of_lt ht'_ioo.2⟩) ((hθ_spec w hw.1).2.trans ht'_zero.symm)
    change dist (θ w) (θ w₁) < ε
    rw [Real.dist_eq, ht'_eq, abs_lt]
    have hr_ε : r ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith [ht'_ioo.1, ht'_ioo.2]
  exact ⟨U, θ, hU_open, hw₀_U, hθ_cont, hθ_w₀, fun w hw ↦ (hθ_spec w hw).2⟩

end PseudoDivAndSimpleRoot

section AlgebraicTowerLifting

private lemma aeval_coe_intermediateField {γ : Type*} {K : IntermediateField ℚ ℝ}
    (z : γ → K) (P : MvPolynomial γ ℚ) :
    ((MvPolynomial.aeval z P : K) : ℝ) = MvPolynomial.aeval (fun i ↦ (z i : ℝ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; rfl
  | add P₁ P₂ h₁ h₂ => simp only [map_add, IntermediateField.coe_add, h₁, h₂]
  | mul_X P j hP => simp only [map_mul, MvPolynomial.aeval_X, IntermediateField.coe_mul, hP]

private lemma eval₂_optionEquivLeft_real {γ : Type*} (z : γ → ℝ) (t : ℝ)
    (P : MvPolynomial (Option γ) ℚ) :
    (MvPolynomial.optionEquivLeft ℚ γ P).eval₂ (MvPolynomial.aeval z).toRingHom t =
      MvPolynomial.aeval (Option.rec t z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C, Polynomial.eval₂_C]
  | add P₁ P₂ h₁ h₂ => rw [map_add, Polynomial.eval₂_add, h₁, h₂, map_add]
  | mul_X P x hP =>
    cases x with
    | none =>
      rw [map_mul, MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        hP, map_mul, MvPolynomial.aeval_X]
    | some i =>
      rw [map_mul, MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        hP, map_mul, MvPolynomial.aeval_X]
      simp

private lemma algebraicIndependent_option_of_transcendental {γ : Type*}
    {z : γ → ℝ} (hz : AlgebraicIndependent ℚ z) {α : ℝ}
    (htrans : Transcendental (IntermediateField.adjoin ℚ (Set.range z)) α) :
    AlgebraicIndependent ℚ (Option.rec α z : Option γ → ℝ) := by
  rw [algebraicIndependent_iff]
  intro P hP
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range z)
  let zK : γ → K := fun i ↦ ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let Q : Polynomial (MvPolynomial γ ℚ) := MvPolynomial.optionEquivLeft ℚ γ P
  let f : Polynomial K := Q.map (MvPolynomial.aeval zK).toRingHom
  have hf_eval : Polynomial.aeval α f = 0 := by
    rw [Polynomial.aeval_def]
    have hhom : ((algebraMap (↥K) ℝ).comp (MvPolynomial.aeval (R := ℚ) zK).toRingHom :
        MvPolynomial γ ℚ →+* ℝ) = (MvPolynomial.aeval (R := ℚ) z).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp [zK]
    dsimp only [f]
    rw [Polynomial.eval₂_map, hhom, eval₂_optionEquivLeft_real, hP]
  have hf0 : f = 0 := by
    by_contra hne
    exact htrans ⟨f, hne, hf_eval⟩
  have hQ0 : Q = 0 := by
    ext k m
    have hck : MvPolynomial.aeval zK (Q.coeff k) = 0 := by
      have h := congrArg (fun p : Polynomial K ↦ p.coeff k) hf0
      simpa [f] using h
    have hck0 : Q.coeff k = 0 := algebraicIndependent_iff.mp hz (Q.coeff k) <| by
      rw [← aeval_coe_intermediateField zK, hck, ZeroMemClass.coe_zero]
    simp [hck0]
  exact (MvPolynomial.optionEquivLeft ℚ γ).injective (by simpa [Q] using hQ0)

private lemma exists_cleared_minpoly {γ : Type*} (z : γ → ℝ) {α : ℝ}
    (halg : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) α) :
    ∃ (d : ℕ) (H : Polynomial (MvPolynomial γ ℚ)),
      0 < d ∧
      H.natDegree = d ∧
      MvPolynomial.aeval z (H.coeff d) ≠ 0 ∧
      (H.map (MvPolynomial.aeval z).toRingHom).eval α = 0 ∧
      (H.map (MvPolynomial.aeval z).toRingHom).derivative.eval α ≠ 0 ∧
      ∀ Rrem : Polynomial (MvPolynomial γ ℚ),
        (Rrem = 0 ∨ Rrem.natDegree < d) →
        (Rrem.map (MvPolynomial.aeval z).toRingHom).eval α = 0 →
          ∀ k : ℕ, MvPolynomial.aeval z (Rrem.coeff k) = 0 := by
  classical
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range z)
  have hfrac : ∀ x ∈ K, ∃ P Q : MvPolynomial γ ℚ,
      MvPolynomial.aeval z Q ≠ 0 ∧ x * MvPolynomial.aeval z Q = MvPolynomial.aeval z P := by
    let S : Subfield ℝ :=
      { carrier := {x : ℝ | ∃ P Q : MvPolynomial γ ℚ,
          MvPolynomial.aeval z Q ≠ 0 ∧ x * MvPolynomial.aeval z Q = MvPolynomial.aeval z P}
        mul_mem' := fun {u v} ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩ ↦
          ⟨P₁ * P₂, Q₁ * Q₂, by simp [hQ₁, hQ₂], by
            simp only [map_mul]
            linear_combination v * MvPolynomial.aeval z Q₂ * h₁ + MvPolynomial.aeval z P₁ * h₂⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := fun {u v} ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩ ↦
          ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by simp [hQ₁, hQ₂], by
            simp only [map_add, map_mul]
            linear_combination MvPolynomial.aeval z Q₂ * h₁ + MvPolynomial.aeval z Q₁ * h₂⟩
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        neg_mem' := fun {u} ⟨P, Q, hQ, h⟩ ↦ ⟨-P, Q, hQ, by simp [← h]⟩
        inv_mem' := fun {u} ⟨P, Q, hQ, h⟩ ↦ by
          by_cases hu : u = 0
          · subst hu; exact ⟨0, 1, by simp, by simp⟩
          · have hP : MvPolynomial.aeval z P ≠ 0 := fun h0 ↦ by
              rw [h0] at h; exact hu ((mul_eq_zero.mp h).resolve_right hQ)
            exact ⟨Q, P, hP, by field_simp [hu]; linarith⟩ }
    let S' : IntermediateField ℚ ℝ :=
      { S with algebraMap_mem' := fun r ↦ ⟨MvPolynomial.C r, 1, by simp, by simp⟩ }
    have hle : K ≤ S' := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩)
    exact fun x hx ↦ hle hx
  let m : Polynomial K := minpoly K α
  have hint : IsIntegral K α := halg.isIntegral
  let d : ℕ := m.natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos hint
  have hm_monic : m.Monic := minpoly.monic hint
  have hm_deriv_ne : Polynomial.aeval α m.derivative ≠ 0 := by
    intro h0
    have hderiv_ne : m.derivative ≠ 0 := fun hd0 ↦ by
      have hdeg := Polynomial.derivative_eq_zero.mp hd0
      omega
    have hlt : m.derivative.natDegree < d := Polynomial.natDegree_derivative_lt (by omega)
    have hdvd : m ∣ m.derivative := minpoly.dvd K α h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
    omega
  choose P Q hQ hPQ using fun i : Fin (d + 1) ↦ hfrac (m.coeff i.1).1 (m.coeff i.1).2
  let D : MvPolynomial γ ℚ := ∏ i : Fin (d + 1), Q i
  have hDz_ne : MvPolynomial.aeval z D ≠ 0 := by
    dsimp only [D]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hQ i
  let H : Polynomial (MvPolynomial γ ℚ) :=
    ∑ i : Fin (d + 1), Polynomial.monomial i.1 (P i * ∏ j ∈ Finset.univ.erase i, Q j)
  have hH_coeff : ∀ k : ℕ, H.coeff k =
      if hk : k < d + 1 then P ⟨k, hk⟩ * ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, Q j else 0 := by
    intro k
    change Polynomial.lcoeff (MvPolynomial γ ℚ) k H = _
    dsimp only [H]
    rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hk : k < d + 1
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hne
        have hval : i.1 ≠ k := fun h ↦ hne (Fin.ext h)
        simp [hval]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hval : i.1 ≠ k := by omega
      simp [hval]
  have hH_map : H.map (MvPolynomial.aeval z).toRingHom =
      Polynomial.C (MvPolynomial.aeval z D) * m.map (algebraMap (↥K) ℝ) := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map, hH_coeff k]
    by_cases hk : k < d + 1
    · simp only [hk, ↓reduceDIte, map_mul, map_prod]
      have hD_split : MvPolynomial.aeval z D =
          MvPolynomial.aeval z (Q ⟨k, hk⟩) *
            ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, MvPolynomial.aeval z (Q j) := by
        dsimp only [D]
        rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ ⟨k, hk⟩), map_mul, map_prod]
      have hci : ((m.coeff k : K) : ℝ) * MvPolynomial.aeval z (Q ⟨k, hk⟩) =
          MvPolynomial.aeval z (P ⟨k, hk⟩) := hPQ ⟨k, hk⟩
      rw [hD_split]
      change MvPolynomial.aeval z (P ⟨k, hk⟩) *
          ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, MvPolynomial.aeval z (Q j) =
        MvPolynomial.aeval z (Q ⟨k, hk⟩) *
          (∏ j ∈ Finset.univ.erase ⟨k, hk⟩, MvPolynomial.aeval z (Q j)) * ((m.coeff k : K) : ℝ)
      linear_combination
        (∏ j ∈ Finset.univ.erase ⟨k, hk⟩, MvPolynomial.aeval z (Q j)) * hci.symm
    · simp only [hk, ↓reduceDIte, map_zero]
      have hgt : d < k := by omega
      have hm0 : m.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      simp [hm0]
  have hHd_ne : MvPolynomial.aeval z (H.coeff d) ≠ 0 := by
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff d) hH_map
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map] at hc
    have hmd : algebraMap (↥K) ℝ (m.coeff d) = 1 := by
      change ((m.leadingCoeff : K) : ℝ) = 1
      rw [hm_monic.leadingCoeff]; rfl
    change (MvPolynomial.aeval z).toRingHom (H.coeff d) ≠ 0
    rw [hc, hmd, mul_one]
    exact hDz_ne
  have hH_deg : H.natDegree = d := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [hH_coeff k]
      have hnot : ¬ k < d + 1 := by omega
      simp [hnot]
    · exact Polynomial.le_natDegree_of_ne_zero fun h0 ↦ hHd_ne (by rw [h0, map_zero])
  have hH_eval : (H.map (MvPolynomial.aeval z).toRingHom).eval α = 0 := by
    rw [hH_map, Polynomial.eval_mul, Polynomial.eval_C]
    have hm0 : (m.map (algebraMap (↥K) ℝ)).eval α = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using minpoly.aeval K α
    rw [hm0, mul_zero]
  have hH_deriv : (H.map (MvPolynomial.aeval z).toRingHom).derivative.eval α ≠ 0 := by
    rw [hH_map, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.derivative_map]
    have hm' : (m.derivative.map (algebraMap (↥K) ℝ)).eval α =
        Polynomial.aeval α m.derivative := by
      simp [Polynomial.aeval_def, Polynomial.eval_map]
    rw [hm']
    exact mul_ne_zero hDz_ne hm_deriv_ne
  refine ⟨d, H, hd_pos, hH_deg, hHd_ne, hH_eval, hH_deriv, fun Rrem hRdeg hReval k ↦ ?_⟩
  let zK : γ → K := fun i ↦ ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let rK : Polynomial K := Rrem.map (MvPolynomial.aeval zK).toRingHom
  have hrK_eval : Polynomial.aeval α rK = 0 := by
    have hmap : rK.map (algebraMap (↥K) ℝ) = Rrem.map (MvPolynomial.aeval z).toRingHom := by
      dsimp only [rK]
      rw [Polynomial.map_map]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro q; simp
      · intro i; simp [zK]
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap]
    exact hReval
  have hrK0 : rK = 0 := by
    by_contra hne
    have hdvd : m ∣ rK := minpoly.dvd K α hrK_eval
    have hle : d ≤ rK.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
    rcases hRdeg with rfl | hlt
    · simp [rK] at hne
    · have hle2 : rK.natDegree ≤ Rrem.natDegree := Polynomial.natDegree_map_le
      omega
  have hck : MvPolynomial.aeval zK (Rrem.coeff k) = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff k) hrK0
    simpa [rK] using h
  rw [← aeval_coe_intermediateField zK, hck, ZeroMemClass.coe_zero]

private lemma continuousOn_aeval_comp {X γ : Type*} [TopologicalSpace X]
    {W : Set X} {Φ : X → (γ → ℝ)} (hΦ : ContinuousOn Φ W) (P : MvPolynomial γ ℚ) :
    ContinuousOn (fun w ↦ MvPolynomial.aeval (Φ w) P) W := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.aeval_C] using continuousOn_const
  | add P₁ P₂ h₁ h₂ =>
    have heq : (fun w ↦ MvPolynomial.aeval (Φ w) (P₁ + P₂)) =
        fun w ↦ MvPolynomial.aeval (Φ w) P₁ + MvPolynomial.aeval (Φ w) P₂ :=
      funext fun _ ↦ map_add _ _ _
    rw [heq]
    exact h₁.add h₂
  | mul_X P i hP =>
    have heq : (fun w ↦ MvPolynomial.aeval (Φ w) (P * MvPolynomial.X i)) =
        fun w ↦ MvPolynomial.aeval (Φ w) P * Φ w i :=
      funext fun _ ↦ by simp
    rw [heq]
    exact hP.mul ((continuous_apply i).comp_continuousOn hΦ)

private def sumFinSnocEquiv (γ₀ : Type*) (j : ℕ) : Option (γ₀ ⊕ Fin j) ≃ γ₀ ⊕ Fin (j + 1) where
  toFun
    | none => Sum.inr (Fin.last j)
    | some (Sum.inl g) => Sum.inl g
    | some (Sum.inr k) => Sum.inr k.castSucc
  invFun
    | Sum.inl g => some (Sum.inl g)
    | Sum.inr k => Fin.lastCases none (fun k₀ ↦ some (Sum.inr k₀)) k
  left_inv x := by
    rcases x with _ | (g | k)
    · simp
    · rfl
    · simp
  right_inv y := by
    rcases y with g | k
    · rfl
    · refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k <;> simp

private lemma isAlgebraic_mono {K L : IntermediateField ℚ ℝ} (hKL : K ≤ L) {α : ℝ}
    (halg : IsAlgebraic (↥K) α) : IsAlgebraic (↥L) α := by
  obtain ⟨p₀, hp₀_ne, hp₀_eval⟩ := halg
  let incl : ↥K →+* ↥L :=
    { toFun := fun x ↦ ⟨x.1, hKL x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hinj : Function.Injective incl :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥L → ℝ) h)
  refine ⟨p₀.map incl, Polynomial.map_ne_zero_iff hinj |>.mpr hp₀_ne, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hhom : (algebraMap (↥L) ℝ).comp incl = algebraMap (↥K) ℝ := rfl
  rw [hhom, ← Polynomial.aeval_def]
  exact hp₀_eval

private lemma exists_continuous_tower_lift {γ₀ : Type*}
    {z₀ : γ₀ → ℝ} (hz₀ : AlgebraicIndependent ℚ z₀)
    {s : ℕ} (a : Fin s → ℝ)
    (halg : ∀ j : Fin s, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z₀)) (a j)) :
    ∃ (W : Set (γ₀ → ℝ)) (Φ : (γ₀ → ℝ) → (γ₀ ⊕ Fin s → ℝ)),
      IsOpen W ∧ z₀ ∈ W ∧ ContinuousOn Φ W ∧ Φ z₀ = Sum.elim z₀ a ∧
      (∀ w ∈ W, ∀ g : γ₀, Φ w (Sum.inl g) = w g) ∧
      ∀ P : MvPolynomial (γ₀ ⊕ Fin s) ℚ,
        MvPolynomial.aeval (Sum.elim z₀ a) P = 0 →
          ∃ U : Set (γ₀ → ℝ), U ⊆ W ∧ IsOpen U ∧ z₀ ∈ U ∧
            ∀ w ∈ U, MvPolynomial.aeval (Φ w) P = 0 := by
  induction s with
  | zero =>
    let Φ₀ : (γ₀ → ℝ) → (γ₀ ⊕ Fin 0 → ℝ) := fun w ↦ Sum.elim w Fin.elim0
    have hΦ₀_cont : Continuous Φ₀ := continuous_pi fun x ↦ by
      rcases x with g | k
      · exact continuous_apply g
      · exact Fin.elim0 k
    have hz₀_eq : Sum.elim z₀ a = Φ₀ z₀ := by
      ext x
      rcases x with g | k
      · rfl
      · exact Fin.elim0 k
    have hindep : AlgebraicIndependent ℚ (Sum.elim z₀ a) := by
      let e : γ₀ ≃ γ₀ ⊕ Fin 0 :=
        { toFun := Sum.inl
          invFun := fun x ↦ match x with | Sum.inl g => g | Sum.inr k => Fin.elim0 k
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ match x with | Sum.inl _ => rfl | Sum.inr k => Fin.elim0 k }
      have hcomp : Sum.elim z₀ a = (Sum.elim z₀ a ∘ e) ∘ e.symm := by
        ext x; simp
      have heq : Sum.elim z₀ a ∘ e = z₀ := rfl
      rw [hcomp, heq]
      exact hz₀.comp e.symm e.symm.injective
    refine ⟨Set.univ, Φ₀, isOpen_univ, Set.mem_univ z₀, hΦ₀_cont.continuousOn, hz₀_eq.symm,
      fun _ _ _ ↦ rfl, fun P hP ↦ ?_⟩
    have hP0 : P = 0 := algebraicIndependent_iff.mp hindep P hP
    exact ⟨Set.univ, Set.Subset.rfl, isOpen_univ, Set.mem_univ z₀, fun w _ ↦ by simp [hP0]⟩
  | succ j ih =>
    let aInit : Fin j → ℝ := fun k ↦ a k.castSucc
    obtain ⟨W_j, Φ_j, hW_j_open, hz₀_Wj, hΦ_j_cont, hΦ_j_z₀, hΦ_j_inl, hvanish_j⟩ :=
      ih aInit (fun k ↦ halg k.castSucc)
    let z_j : γ₀ ⊕ Fin j → ℝ := Sum.elim z₀ aInit
    let α : ℝ := a (Fin.last j)
    have hK_le : IntermediateField.adjoin ℚ (Set.range z₀) ≤
        IntermediateField.adjoin ℚ (Set.range z_j) :=
      IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨g, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl g, rfl⟩)
    have halg_j : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z_j)) α :=
      isAlgebraic_mono hK_le (halg (Fin.last j))
    obtain ⟨d, H, hd_pos, hH_deg, hHd_ne, hH_eval, hH_deriv, hH_rem⟩ :=
      exists_cleared_minpoly z_j halg_j
    let X := {w : γ₀ → ℝ // w ∈ W_j}
    let w₀ : X := ⟨z₀, hz₀_Wj⟩
    let φ : X → Polynomial ℝ := fun w ↦ H.map (MvPolynomial.aeval (Φ_j w.1)).toRingHom
    have hφ_w₀ : φ w₀ = H.map (MvPolynomial.aeval z_j).toRingHom := by
      dsimp only [φ, w₀]; rw [hΦ_j_z₀]
    have hφ_deg : ∀ w : X, (φ w).natDegree < d + 1 := fun w ↦
      Polynomial.natDegree_map_le.trans_lt (by omega)
    have hφ_coeff_cont : ∀ k : ℕ, Continuous (fun w : X ↦ (φ w).coeff k) := fun k ↦ by
      have heq : (fun w : X ↦ (φ w).coeff k) =
          fun w : X ↦ MvPolynomial.aeval (Φ_j w.1) (H.coeff k) :=
        funext fun w ↦ Polynomial.coeff_map _ k
      rw [heq]
      exact (continuousOn_aeval_comp hΦ_j_cont (H.coeff k)).domRestrict
    obtain ⟨U_sub, θ_sub, hU_sub_open, hw₀_Usub, hθ_sub_cont, hθ_sub_w₀, hθ_sub_root⟩ :=
      exists_continuous_simple_root_lift φ hφ_deg hφ_coeff_cont
        (by rwa [hφ_w₀]) (by rwa [hφ_w₀])
    let W' : Set (γ₀ → ℝ) := Subtype.val '' U_sub
    have hW'_sub : W' ⊆ W_j := by rintro _ ⟨w, _, rfl⟩; exact w.2
    have hW'_open : IsOpen W' := hW_j_open.isOpenMap_subtype_val U_sub hU_sub_open
    have hz₀_W' : z₀ ∈ W' := ⟨w₀, hw₀_Usub, rfl⟩
    classical
    let θ : (γ₀ → ℝ) → ℝ := fun w ↦ if hw : w ∈ W_j then θ_sub ⟨w, hw⟩ else α
    have hθ_cont : ContinuousOn θ W' := by
      rw [continuousOn_iff_continuous_domRestrict]
      let toSub : W' → U_sub := fun w ↦
        ⟨⟨w.1, hW'_sub w.2⟩, by
          rcases w.2 with ⟨u, hu, heq⟩
          have : (⟨w.1, hW'_sub w.2⟩ : X) = u := Subtype.ext heq.symm
          rwa [this]⟩
      have htoSub_cont : Continuous toSub :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      have heq : W'.domRestrict θ = U_sub.domRestrict θ_sub ∘ toSub := by
        ext w
        simp only [Set.domRestrict, Function.comp_apply, θ, toSub, hW'_sub w.2, ↓reduceDIte]
      rw [heq]
      exact (continuousOn_iff_continuous_domRestrict.mp hθ_sub_cont).comp htoSub_cont
    let e := sumFinSnocEquiv γ₀ j
    let Φ' : (γ₀ → ℝ) → (γ₀ ⊕ Fin (j + 1) → ℝ) :=
      fun w x ↦ Option.rec (θ w) (Φ_j w) (e.symm x)
    have hΦ'_cont : ContinuousOn Φ' W' := by
      rw [continuousOn_pi]
      intro x
      rcases hx : e.symm x with _ | y
      · simpa [Φ', hx] using hθ_cont
      · have hfn : (fun w : γ₀ → ℝ ↦ Φ' w x) = (fun p : γ₀ ⊕ Fin j → ℝ ↦ p y) ∘ Φ_j := by
          ext w; simp [Φ', hx]
        rw [hfn]
        exact (continuous_apply y).comp_continuousOn (hΦ_j_cont.mono hW'_sub)
    have hΦ'_z₀ : Φ' z₀ = Sum.elim z₀ a := by
      ext x
      rcases x with g | k
      · simp [Φ', e, sumFinSnocEquiv, hΦ_j_z₀]
      · refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
        · simp [Φ', e, sumFinSnocEquiv, θ, hz₀_Wj, w₀, hθ_sub_w₀, α]
        · simp [Φ', e, sumFinSnocEquiv, hΦ_j_z₀, aInit]
    have hΦ'_inl : ∀ w ∈ W', ∀ g : γ₀, Φ' w (Sum.inl g) = w g := fun w hw g ↦ by
      change Φ_j w (Sum.inl g) = w g
      exact hΦ_j_inl w (hW'_sub hw) g
    refine ⟨W', Φ', hW'_open, hz₀_W', hΦ'_cont, hΦ'_z₀, hΦ'_inl, fun P hP ↦ ?_⟩
    let P_opt : MvPolynomial (Option (γ₀ ⊕ Fin j)) ℚ := MvPolynomial.rename e.symm P
    have hP_opt_eval : MvPolynomial.aeval (Option.rec α z_j) P_opt = 0 := by
      dsimp only [P_opt]
      rw [MvPolynomial.aeval_rename]
      have hcomp : Option.rec α z_j ∘ e.symm = Sum.elim z₀ a := by
        rw [← hΦ'_z₀]
        ext x
        dsimp only [Function.comp_apply, Φ']
        rw [show θ z₀ = α by simp [θ, hz₀_Wj, w₀, hθ_sub_w₀], hΦ_j_z₀]
      rwa [hcomp]
    let G : Polynomial (MvPolynomial (γ₀ ⊕ Fin j) ℚ) :=
      MvPolynomial.optionEquivLeft ℚ (γ₀ ⊕ Fin j) P_opt
    obtain ⟨N, Q, Rrem, hdiv, hRdeg⟩ := exists_pseudo_div H G hd_pos hH_deg
    have hG_eval : (G.map (MvPolynomial.aeval z_j).toRingHom).eval α = 0 := by
      rw [Polynomial.eval_map]
      exact (eval₂_optionEquivLeft_real z_j α P_opt).trans hP_opt_eval
    have hRrem_eval : (Rrem.map (MvPolynomial.aeval z_j).toRingHom).eval α = 0 := by
      have hm := congrArg (fun p ↦ (Polynomial.map (MvPolynomial.aeval z_j).toRingHom p).eval α)
        hdiv
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add,
        hG_eval, hH_eval, mul_zero, zero_add] at hm
      exact hm.symm
    have hRrem_coeffs : ∀ k : ℕ, MvPolynomial.aeval z_j (Rrem.coeff k) = 0 :=
      hH_rem Rrem hRdeg hRrem_eval
    choose U_k hUk_sub hUk_open hz₀_Uk hUk_zero using
      fun k : Fin d ↦ hvanish_j (Rrem.coeff k.1) (hRrem_coeffs k.1)
    let U_c : Set (γ₀ → ℝ) := {w ∈ W' | MvPolynomial.aeval (Φ_j w) (H.coeff d) ≠ 0}
    have hUc_open : IsOpen U_c := by
      have hcont : ContinuousOn (fun w ↦ MvPolynomial.aeval (Φ_j w) (H.coeff d)) W' :=
        (continuousOn_aeval_comp hΦ_j_cont (H.coeff d)).mono hW'_sub
      exact hcont.isOpen_inter_preimage hW'_open isOpen_ne
    have hz₀_Uc : z₀ ∈ U_c := ⟨hz₀_W', by rwa [hΦ_j_z₀]⟩
    let U : Set (γ₀ → ℝ) := U_c ∩ ⋂ k : Fin d, U_k k
    have hU_open : IsOpen U := hUc_open.inter (isOpen_iInter_of_finite hUk_open)
    have hz₀_U : z₀ ∈ U := ⟨hz₀_Uc, Set.mem_iInter.mpr hz₀_Uk⟩
    refine ⟨U, fun w hw ↦ hw.1.1, hU_open, hz₀_U, fun w hw ↦ ?_⟩
    have hw_W' : w ∈ W' := hw.1.1
    have hc_ne : MvPolynomial.aeval (Φ_j w) (H.coeff d) ≠ 0 := hw.1.2
    have hRrem_w : Rrem.map (MvPolynomial.aeval (Φ_j w)).toRingHom = 0 := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      rcases hRdeg with rfl | hlt
      · simp
      · by_cases hk : k < d
        · exact hUk_zero ⟨k, hk⟩ w (Set.mem_iInter.mp hw.2 ⟨k, hk⟩)
        · have hgt : Rrem.natDegree < k := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    have hH_w : (H.map (MvPolynomial.aeval (Φ_j w)).toRingHom).eval (θ w) = 0 := by
      rcases hw_W' with ⟨u, hu, rfl⟩
      simpa [θ, u.2, φ] using hθ_sub_root u hu
    have hm := congrArg
      (fun p ↦ (Polynomial.map (MvPolynomial.aeval (Φ_j w)).toRingHom p).eval (θ w)) hdiv
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_add,
      hRrem_w, add_zero, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      hH_w, mul_zero] at hm
    have hG_w : (G.map (MvPolynomial.aeval (Φ_j w)).toRingHom).eval (θ w) = 0 :=
      (mul_eq_zero.mp hm).resolve_left (pow_ne_zero N hc_ne)
    rw [Polynomial.eval_map, eval₂_optionEquivLeft_real] at hG_w
    have hPe : P = MvPolynomial.rename e P_opt := by
      dsimp only [P_opt]
      rw [MvPolynomial.rename_rename, show e ∘ e.symm = id from funext e.apply_symm_apply,
        MvPolynomial.rename_id, AlgHom.id_apply]
    rw [hPe, MvPolynomial.aeval_rename]
    have hcomp : Φ' w ∘ e = Option.rec (θ w) (Φ_j w) := by
      ext x; simp [Φ']
    rwa [hcomp]

/-- **Generic Implicit Algebraic Lifting Theorem**: if a finite system of rational polynomials
$F_i \in \mathbb{Q}[X_\sigma, Y_\rho]$ vanishes at $(p, y_0)$ where $p \colon \sigma \to \mathbb{R}$
is $\mathbb{Q}$-algebraically independent, then there exist an open neighborhood $U$ of $p$ and a
continuous map $\eta \colon (\sigma \to \mathbb{R}) \to (\rho \to \mathbb{R})$ with $\eta(p) = y_0$
such that $F_i(q, \eta(q)) = 0$ for all $q \in U$ and all $i \in \tau$. -/
theorem exists_continuous_aeval_eq_zero_near_generic
    {σ ρ τ : Type*} [Finite σ] [Finite ρ] [Finite τ]
    (F : τ → MvPolynomial (σ ⊕ ρ) ℚ) {p : σ → ℝ} (hp : AlgebraicIndependent ℚ p)
    {y₀ : ρ → ℝ} (hF : ∀ i : τ, MvPolynomial.aeval (Sum.elim p y₀) (F i) = 0) :
    ∃ (U : Set (σ → ℝ)) (η : (σ → ℝ) → (ρ → ℝ)),
      IsOpen U ∧ p ∈ U ∧ ContinuousOn η U ∧ η p = y₀ ∧
      ∀ q ∈ U, ∀ i : τ, MvPolynomial.aeval (Sum.elim q (η q)) (F i) = 0 := by
  classical
  cases nonempty_fintype σ
  cases nonempty_fintype ρ
  cases nonempty_fintype τ
  let IndepSet : Finset ρ → Prop := fun B ↦
    AlgebraicIndependent ℚ (Sum.elim p (fun b : B ↦ y₀ b.1))
  have hempty : IndepSet ∅ := by
    let e : σ ≃ σ ⊕ ({x : ρ // x ∈ (∅ : Finset ρ)}) :=
      { toFun := Sum.inl
        invFun := fun z ↦
          match z with | Sum.inl x => x | Sum.inr b => (Finset.notMem_empty _ b.2).elim
        left_inv := fun _ ↦ rfl
        right_inv := fun z ↦
          match z with | Sum.inl _ => rfl | Sum.inr b => (Finset.notMem_empty _ b.2).elim }
    have hcomp : Sum.elim p (fun b : ({x : ρ // x ∈ (∅ : Finset ρ)}) ↦ y₀ b.1) = p ∘ e.symm := by
      ext z
      rcases z with x | b
      · rfl
      · exact (Finset.notMem_empty _ b.2).elim
    dsimp only [IndepSet]
    rw [hcomp]
    exact hp.comp e.symm e.symm.injective
  let valid : Finset (Finset ρ) := Finset.univ.filter IndepSet
  have hvalid_ne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hempty⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ := valid.exists_max_image Finset.card hvalid_ne
  have hB_indep : AlgebraicIndependent ℚ (Sum.elim p (fun b : B ↦ y₀ b.1)) :=
    (Finset.mem_filter.mp hB_mem).2
  let Atype := {a : ρ // a ∉ B}
  let s : ℕ := Fintype.card Atype
  let eA : Fin s ≃ Atype := (Fintype.equivFin Atype).symm
  let z₀ : σ ⊕ B → ℝ := Sum.elim p (fun b : B ↦ y₀ b.1)
  have halg : ∀ j : Fin s,
      IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z₀)) (y₀ (eA j).1) := by
    intro j
    by_contra htrans
    have hind_opt := algebraicIndependent_option_of_transcendental hB_indep htrans
    let a₀ := (eA j).1
    have ha₀ : a₀ ∉ B := (eA j).2
    let emb : σ ⊕ ({x : ρ // x ∈ insert a₀ B}) ↪ Option (σ ⊕ B) :=
      { toFun := fun x ↦ match x with
          | Sum.inl g => some (Sum.inl g)
          | Sum.inr ⟨r, hr⟩ =>
            if h : r = a₀ then none
            else some (Sum.inr ⟨r, (Finset.mem_insert.mp hr).resolve_left h⟩)
        inj' := by
          rintro (g₁ | ⟨r₁, hr₁⟩) (g₂ | ⟨r₂, hr₂⟩) h
          · simpa using h
          · by_cases h₂ : r₂ = a₀ <;> simp [h₂] at h
          · by_cases h₁ : r₁ = a₀ <;> simp [h₁] at h
          · by_cases h₁ : r₁ = a₀ <;> by_cases h₂ : r₂ = a₀
            · exact congrArg Sum.inr (Subtype.ext (h₁.trans h₂.symm))
            · simp [h₁, h₂] at h
            · simp [h₁, h₂] at h
            · simpa [h₁, h₂] using h }
    have hcomp : Sum.elim p (fun b : ({x : ρ // x ∈ insert a₀ B}) ↦ y₀ b.1) =
        Option.rec (y₀ a₀) z₀ ∘ emb := by
      ext x
      rcases x with g | ⟨r, hr⟩
      · rfl
      · change y₀ r = Option.rec (y₀ a₀) z₀
          (if h : r = a₀ then none
           else some (Sum.inr ⟨r, (Finset.mem_insert.mp hr).resolve_left h⟩))
        by_cases h : r = a₀
        · simp [h]
        · simp [h, z₀]
    have hind_ins : IndepSet (insert a₀ B) := by
      dsimp only [IndepSet]
      rw [hcomp]
      exact hind_opt.comp emb emb.injective
    have hle := hB_max (insert a₀ B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind_ins⟩)
    rw [Finset.card_insert_of_notMem ha₀] at hle
    omega
  obtain ⟨W, Φ, hW_open, hz₀_W, hΦ_cont, hΦ_z₀, hΦ_inl, hvanish⟩ :=
    exists_continuous_tower_lift hB_indep (fun j ↦ y₀ (eA j).1) halg
  let reindex : (σ ⊕ ρ) ≃ ((σ ⊕ B) ⊕ Fin s) :=
    { toFun := fun x ↦ match x with
        | Sum.inl g => Sum.inl (Sum.inl g)
        | Sum.inr r => if hr : r ∈ B then Sum.inl (Sum.inr ⟨r, hr⟩)
            else Sum.inr (eA.symm ⟨r, hr⟩)
      invFun := fun y ↦ match y with
        | Sum.inl (Sum.inl g) => Sum.inl g
        | Sum.inl (Sum.inr b) => Sum.inr b.1
        | Sum.inr j => Sum.inr (eA j).1
      left_inv := fun x ↦ by
        rcases x with g | r
        · rfl
        · by_cases hr : r ∈ B <;> simp [hr]
      right_inv := fun y ↦ by
        rcases y with (g | ⟨b, hb⟩) | j
        · rfl
        · simp [hb]
        · simp [(eA j).2] }
  have hval_z₀ : Sum.elim z₀ (fun j : Fin s ↦ y₀ (eA j).1) ∘ reindex = Sum.elim p y₀ := by
    ext x
    rcases x with g | r
    · rfl
    · by_cases hr : r ∈ B <;> simp [reindex, hr, z₀]
  choose U_i hUi_sub hUi_open hz₀_Ui hUi_zero using fun i : τ ↦
    hvanish (MvPolynomial.rename reindex (F i)) (by
      rw [MvPolynomial.aeval_rename, hval_z₀, hF i])
  let sect : (σ → ℝ) → (σ ⊕ B → ℝ) := fun q ↦ Sum.elim q (fun b : B ↦ y₀ b.1)
  have hsect_cont : Continuous sect :=
    continuous_pi fun x ↦ by
      rcases x with g | b
      · exact continuous_apply g
      · exact continuous_const
  have hsect_p : sect p = z₀ := rfl
  let U : Set (σ → ℝ) := sect ⁻¹' (W ∩ ⋂ i : τ, U_i i)
  have hU_open : IsOpen U :=
    (hW_open.inter (isOpen_iInter_of_finite hUi_open)).preimage hsect_cont
  have hp_U : p ∈ U := by
    change z₀ ∈ W ∩ ⋂ i : τ, U_i i
    exact ⟨hz₀_W, Set.mem_iInter.mpr hz₀_Ui⟩
  let η : (σ → ℝ) → (ρ → ℝ) := fun q r ↦ Φ (sect q) (reindex (Sum.inr r))
  have hη_cont : ContinuousOn η U := by
    rw [continuousOn_pi]
    intro r
    exact ((continuous_apply (reindex (Sum.inr r))).comp_continuousOn hΦ_cont).comp
      hsect_cont.continuousOn (fun q hq ↦ hq.1)
  have hη_p : η p = y₀ := by
    ext r
    dsimp only [η]
    rw [hsect_p, hΦ_z₀]
    exact congr_fun hval_z₀ (Sum.inr r)
  refine ⟨U, η, hU_open, hp_U, hη_cont, hη_p, fun q hq i ↦ ?_⟩
  have hzero := hUi_zero i (sect q) (Set.mem_iInter.mp hq.2 i)
  rw [MvPolynomial.aeval_rename] at hzero
  have hcomp : Φ (sect q) ∘ reindex = Sum.elim q (η q) := by
    ext x
    rcases x with g | r
    · exact hΦ_inl (sect q) hq.1 (Sum.inl g)
    · rfl
  rwa [hcomp] at hzero

end AlgebraicTowerLifting

end EuclideanGeometry
