/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Fractional.NewtonDinkelbach.LookAhead
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Radzik's Strongly Polynomial Bounds via Polyhedral Extreme Points

Polyhedral extreme-point existence for line-free finite polyhedra, Radzik's $O(p \log p)$ linear
and $O(n^2 \log n)$ quadratic bounds for geometrically decaying sums over $\{-1, 0, 1\}^p$ via
integer Cramer determinants (`Matrix.det_le`), and the resulting $O(p \log p)$ Look-Ahead
Newton–Dinkelbach iteration bound for binary fractional combinatorial optimization.

## Main results

* Extreme points of line-free finite polyhedra (`PaperLib.Optimization`):
  `exists_extremePoint_polyhedron_of_lineFree`, `exists_extremePoint_polyhedron_of_nonneg`.
* Radzik's linear and quadratic bounds (`PaperLib.Optimization`):
  `two_pow_pred_le_of_radzik`, `radzik_linear_bound`, `radzik_linear_bound_abs`,
  `radzik_quadratic_bound`, `lookAhead_finiteAffineMin_binary_trace_bound`.

## References

* Tomasz Radzik, *Newton's method for fractional combinatorial optimization*,
  Proceedings of the 33rd Annual Symposium on Foundations of Computer Science, IEEE, 1992,
  `doi:10.1109/sfcs.1992.267785`.
* Tomasz Radzik, *Fractional Combinatorial Optimization*, in
  *Handbook of Combinatorial Optimization*, Springer, 1998, `doi:10.1007/978-1-4613-0303-9_6`.
* Werner Dinkelbach, *On Nonlinear Fractional Programming*, Management Science, 1967,
  `doi:10.1287/mnsc.13.7.492`.
* George L. Nemhauser and Laurence A. Wolsey, *Integer and Combinatorial Optimization*,
  John Wiley & Sons, 1988, `doi:10.1002/9781118627372`.
* R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

/-! ### Extreme points of line-free finite polyhedra -/

section PolyhedronExtreme

private lemma dotProduct_eq_dual_apply {p : ℕ} (φ : Module.Dual ℝ (Fin p → ℝ))
    (v : Fin p → ℝ) :
    v ⬝ᵥ (fun j ↦ φ (Pi.single j 1)) = φ v := by
  conv_rhs => rw [pi_eq_sum_univ v]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

private lemma span_active_eq_top_of_ker_eq_zero {p : ℕ} {ι : Type*}
    {row : ι → Fin p → ℝ} {act : Set ι}
    (hker : ∀ w : Fin p → ℝ, (∀ r ∈ act, row r ⬝ᵥ w = 0) → w = 0) :
    Submodule.span ℝ (row '' act) = ⊤ := by
  by_contra hne
  have hlt : Submodule.span ℝ (row '' act) < ⊤ := lt_top_iff_ne_top.mpr hne
  have hfin : Module.finrank ℝ (Submodule.span ℝ (row '' act)) <
      Module.finrank ℝ (Fin p → ℝ) := by
    simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt hlt
  have hadd := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span ℝ (row '' act))
  have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ (row '' act)).dualAnnihilator := by omega
  have hne_bot : (Submodule.span ℝ (row '' act)).dualAnnihilator ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let w : Fin p → ℝ := fun j ↦ φ (Pi.single j 1)
  have hw_zero : w = 0 := hker w fun r hr ↦ by
    rw [dotProduct_eq_dual_apply]
    exact (Submodule.mem_dualAnnihilator _).mp hφ_mem (row r)
      (Submodule.subset_span ⟨r, hr, rfl⟩)
  apply hφ_ne
  refine LinearMap.ext fun v ↦ ?_
  have hdot := dotProduct_eq_dual_apply φ v
  have hwv : v ⬝ᵥ w = 0 := by rw [hw_zero, dotProduct_zero]
  rw [← hdot, hwv, LinearMap.zero_apply]

/-- Every nonempty line-free finite polyhedron in a finite-dimensional real vector space admits
at least one extreme point. -/
theorem exists_extremePoint_polyhedron_of_lineFree {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    {f : ι → Module.Dual ℝ E} {b : ι → ℝ}
    (hne : (TauCeti.polyhedron f b).Nonempty)
    (hline : ∀ x ∈ TauCeti.polyhedron f b, ∀ w : E, w ≠ 0 →
      ∃ t : ℝ, x + t • w ∉ TauCeti.polyhedron f b) :
    (Set.extremePoints ℝ (TauCeti.polyhedron f b)).Nonempty := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let N : ℕ := Module.finrank ℝ (Module.Dual ℝ E)
  have hstep : ∀ k : ℕ, ∀ x ∈ TauCeti.polyhedron f b,
      N - Module.finrank ℝ (Submodule.span ℝ (f '' TauCeti.activeSet f b x)) = k →
        ∃ x_ext ∈ TauCeti.polyhedron f b,
          ∀ w : E, (∀ r ∈ TauCeti.activeSet f b x_ext, f r w = 0) → w = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hx hrank
      by_cases hker : ∀ w : E, (∀ r ∈ TauCeti.activeSet f b x, f r w = 0) → w = 0
      · exact ⟨x, hx, hker⟩
      · push Not at hker
        obtain ⟨w, hw_act, hw_ne⟩ := hker
        obtain ⟨t₀, ht₀⟩ := hline x hx w hw_ne
        have ht₀_ne : t₀ ≠ 0 := by
          intro hzero
          subst hzero
          simp only [zero_smul, add_zero] at ht₀
          exact ht₀ hx
        let w' : E := if 0 < t₀ then w else -w
        let t' : ℝ := if 0 < t₀ then t₀ else -t₀
        have ht'_pos : 0 < t' := by
          dsimp only [t']
          split_ifs with h
          · exact h
          · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) ht₀_ne)
        have hsmul_eq : t' • w' = t₀ • w := by
          dsimp only [t', w']
          split_ifs
          · rfl
          · simp [neg_smul, smul_neg]
        have hx_out : x + t' • w' ∉ TauCeti.polyhedron f b := by rwa [hsmul_eq]
        have hw'_act : ∀ r ∈ TauCeti.activeSet f b x, f r w' = 0 := fun r hr ↦ by
          dsimp only [w']
          split_ifs
          · exact hw_act r hr
          · rw [map_neg, hw_act r hr, neg_zero]
        have hexists_neg : ∃ r : ι, f r w' < 0 := by
          by_contra hnone
          push Not at hnone
          apply hx_out
          rw [TauCeti.mem_polyhedron]
          intro r
          rw [map_add, map_smul, smul_eq_mul]
          have h1 : b r ≤ f r x := TauCeti.mem_polyhedron.mp hx r
          have h2 : 0 ≤ t' * f r w' := mul_nonneg ht'_pos.le (hnone r)
          linarith
        let negSet : Finset ι := Finset.univ.filter fun r ↦ f r w' < 0
        have hneg_ne : negSet.Nonempty := by
          obtain ⟨r, hr⟩ := hexists_neg
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
        let ratio : ι → ℝ := fun r ↦ (f r x - b r) / (-f r w')
        let t_star : ℝ := negSet.inf' hneg_ne ratio
        have ht_star_pos : 0 < t_star := by
          rw [Finset.lt_inf'_iff]
          intro r hr
          have hr_neg : f r w' < 0 := (Finset.mem_filter.mp hr).2
          have hr_not_act : r ∉ TauCeti.activeSet f b x := fun hact ↦ by
            have hz := hw'_act r hact
            linarith
          have hlt : b r < f r x := lt_of_le_of_ne (TauCeti.mem_polyhedron.mp hx r) fun heq ↦
            hr_not_act (TauCeti.mem_activeSet.mpr heq.symm)
          exact div_pos (sub_pos.mpr hlt) (neg_pos.mpr hr_neg)
        let x' : E := x + t_star • w'
        have hx' : x' ∈ TauCeti.polyhedron f b := TauCeti.mem_polyhedron.mpr fun r ↦ by
          dsimp only [x']
          rw [map_add, map_smul, smul_eq_mul]
          rcases le_or_gt 0 (f r w') with hr_nonneg | hr_neg
          · have h1 : b r ≤ f r x := TauCeti.mem_polyhedron.mp hx r
            have h2 : 0 ≤ t_star * f r w' := mul_nonneg ht_star_pos.le hr_nonneg
            linarith
          · have hr_mem : r ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_neg⟩
            have hle : t_star ≤ ratio r := Finset.inf'_le ratio hr_mem
            have hneg_pos : 0 < -f r w' := neg_pos.mpr hr_neg
            have hmul := (le_div_iff₀ hneg_pos).mp hle
            linarith
        have hact_sub : TauCeti.activeSet f b x ⊆ TauCeti.activeSet f b x' := fun r hr ↦ by
          have hr_eq : f r x = b r := TauCeti.mem_activeSet.mp hr
          rw [TauCeti.mem_activeSet]
          dsimp only [x']
          rw [map_add, map_smul, smul_eq_mul, hr_eq, hw'_act r hr, mul_zero, add_zero]
        obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := negSet.exists_mem_eq_inf' hneg_ne ratio
        have hr₀_neg : f r₀ w' < 0 := (Finset.mem_filter.mp hr₀_mem).2
        have hr₀_act : r₀ ∈ TauCeti.activeSet f b x' := by
          rw [TauCeti.mem_activeSet]
          dsimp only [x']
          rw [map_add, map_smul, smul_eq_mul]
          have ht_eq : t_star = ratio r₀ := hr₀_eq
          have hne_w : f r₀ w' ≠ 0 := hr₀_neg.ne
          rw [ht_eq]
          dsimp only [ratio]
          field_simp
          ring
        have hnot_mem : f r₀ ∉ Submodule.span ℝ (f '' TauCeti.activeSet f b x) := by
          intro hmem
          have hzero : f r₀ w' = 0 := by
            refine Submodule.span_induction (p := fun φ _ ↦ φ w' = 0) ?_ ?_ ?_ ?_ hmem
            · rintro _ ⟨r, hr, rfl⟩; exact hw'_act r hr
            · simp
            · intro φ₁ φ₂ _ _ h₁ h₂; simp [h₁, h₂]
            · intro c φ _ hφ; simp [hφ]
          linarith
        have hspan_lt :
            Submodule.span ℝ (f '' TauCeti.activeSet f b x) <
              Submodule.span ℝ (f '' TauCeti.activeSet f b x') := by
          refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono hact_sub)) fun heq ↦ ?_
          apply hnot_mem
          rw [heq]
          exact Submodule.subset_span ⟨r₀, hr₀_act, rfl⟩
        have hfr_lt :
            Module.finrank ℝ (Submodule.span ℝ (f '' TauCeti.activeSet f b x)) <
              Module.finrank ℝ (Submodule.span ℝ (f '' TauCeti.activeSet f b x')) :=
          Submodule.finrank_lt_finrank_of_lt hspan_lt
        have hfr_le :
            Module.finrank ℝ (Submodule.span ℝ (f '' TauCeti.activeSet f b x')) ≤ N :=
          Submodule.finrank_le _
        have hrem_lt :
            N - Module.finrank ℝ (Submodule.span ℝ (f '' TauCeti.activeSet f b x')) < k := by
          omega
        exact ih _ hrem_lt x' hx' rfl
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x_ext, hx_ext, hker⟩ := hstep _ x₀ hx₀ rfl
  exact ⟨x_ext, TauCeti.mem_extremePoints_polyhedron_iff.mpr ⟨hx_ext, hker⟩⟩

/-- Every nonempty finite polyhedron in `Fin p → ℝ` contained in the nonnegative orthant
`{x | ∀ j, 0 ≤ x j}` admits at least one extreme point. -/
theorem exists_extremePoint_polyhedron_of_nonneg {p : ℕ} {ι : Type*} [Finite ι]
    {f : ι → Module.Dual ℝ (Fin p → ℝ)} {b : ι → ℝ}
    (hne : (TauCeti.polyhedron f b).Nonempty)
    (hnonneg : TauCeti.polyhedron f b ⊆ {x : Fin p → ℝ | ∀ j, 0 ≤ x j}) :
    (Set.extremePoints ℝ (TauCeti.polyhedron f b)).Nonempty := by
  refine exists_extremePoint_polyhedron_of_lineFree hne fun x _ w hw ↦ ?_
  have hex : ∃ j : Fin p, w j ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hw (funext hzero)
  obtain ⟨j, hj⟩ := hex
  refine ⟨(-1 - x j) / w j, fun hmem ↦ ?_⟩
  have hj_nonneg : 0 ≤ (x + ((-1 - x j) / w j) • w) j := hnonneg hmem j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj_nonneg
  have hval : x j + (-1 - x j) / w j * w j = -1 := by
    field_simp
    ring
  linarith

end PolyhedronExtreme

/-! ### Radzik's geometric-decay sign-sum bounds -/

section RadzikBounds

private noncomputable def dotLinearMap {p : ℕ} (v : Fin p → ℝ) : Module.Dual ℝ (Fin p → ℝ) where
  toFun x := v ⬝ᵥ x
  map_add' := dotProduct_add v
  map_smul' c x := by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]

private lemma dotLinearMap_apply {p : ℕ} (v x : Fin p → ℝ) :
    dotLinearMap v x = v ⬝ᵥ x := rfl

private lemma backwards_pow_mul_le {q : ℕ} {u : Fin q → ℝ} (hq : 0 < q)
    (hdec : ∀ (i : ℕ) (hi : i + 1 < q),
      u ⟨i + 1, hi⟩ ≤ (1 / 2 : ℝ) * u ⟨i, Nat.lt_of_succ_lt hi⟩) :
    ∀ (m : ℕ) (hm : m < q),
      (2 : ℝ) ^ (q - 1 - m) * u ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ ≤ u ⟨m, hm⟩ := by
  have hstep : ∀ d m (hm : m < q), m + d = q - 1 →
      (2 : ℝ) ^ d * u ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ ≤ u ⟨m, hm⟩ := by
    intro d
    induction d with
    | zero =>
      intro m hm hmq
      have hmq' : m = q - 1 := by omega
      subst hmq'
      simp
    | succ d ih =>
      intro m hm hmd
      have hsucc : m + 1 < q := by omega
      have hih := ih (m + 1) hsucc (by omega)
      have hdm := hdec m hsucc
      rw [pow_succ']
      linarith
  intro m hm
  exact hstep (q - 1 - m) m hm (by omega)

private lemma nat_factorial_le_pow (p : ℕ) : Nat.factorial p ≤ p ^ p := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : n ^ n ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) n
    exact Nat.mul_le_mul_left (n + 1) (ih.trans hpow)

private lemma abs_intCast_of_ternary {y : ℝ} (hy : y = -1 ∨ y = 0 ∨ y = 1) :
    ((if y = 1 then (1 : ℤ) else if y = -1 then -1 else 0 : ℤ) : ℝ) = y ∧
      |if y = 1 then (1 : ℤ) else if y = -1 then -1 else 0| ≤ 1 := by
  rcases hy with rfl | rfl | rfl <;> norm_num

/-- **Radzik's exponential polyhedral determinant bound**: if `c : Fin p → ℝ` (`0 ≤ c`) and
`y : Fin q → Fin p → ℝ` with entries in `{-1, 0, 1}` satisfy `0 < y last ⬝ᵥ c` and
`y (i + 1) ⬝ᵥ c ≤ (1 / 2) * (y i ⬝ᵥ c)`, then `(2 : ℝ) ^ (q - 1) ≤ p * p! * 3 ^ p`. -/
theorem two_pow_pred_le_of_radzik {p q : ℕ} {c : Fin p → ℝ} {y : Fin q → Fin p → ℝ}
    (hq : 0 < q) (hc : ∀ j, 0 ≤ c j)
    (hy : ∀ i j, y i j = -1 ∨ y i j = 0 ∨ y i j = 1)
    (hpos : 0 < y ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ ⬝ᵥ c)
    (hdec : ∀ (i : ℕ) (hi : i + 1 < q),
      y ⟨i + 1, hi⟩ ⬝ᵥ c ≤ (1 / 2 : ℝ) * (y ⟨i, Nat.lt_of_succ_lt hi⟩ ⬝ᵥ c)) :
    (2 : ℝ) ^ (q - 1) ≤ (p : ℝ) * (Nat.factorial p : ℝ) * (3 : ℝ) ^ p := by
  classical
  let last : Fin q := ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩
  let ι := Fin p ⊕ Fin (q - 1) ⊕ Bool
  let row : ι → Fin p → ℝ :=
    Sum.elim (fun j ↦ Pi.single j 1)
      (Sum.elim
        (fun i : Fin (q - 1) ↦
          y ⟨i.1, by omega⟩ - (2 : ℝ) • y ⟨i.1 + 1, by omega⟩)
        (fun flag : Bool ↦ if flag then y last else -y last))
  let bound : ι → ℝ :=
    Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun _ ↦ 0) (fun flag : Bool ↦ if flag then 1 else -1))
  let duals : ι → Module.Dual ℝ (Fin p → ℝ) := fun r ↦ dotLinearMap (row r)
  let P : Set (Fin p → ℝ) := TauCeti.polyhedron duals bound
  let z₀ : Fin p → ℝ := (y last ⬝ᵥ c)⁻¹ • c
  have hz₀_mem : z₀ ∈ P := TauCeti.mem_polyhedron.mpr fun r ↦ by
    rcases r with j | (i | flag)
    · simp only [duals, dotLinearMap_apply, row, bound, Sum.elim_inl, z₀, dotProduct_smul,
        smul_eq_mul]
      have hsing : (Pi.single j (1 : ℝ) : Fin p → ℝ) ⬝ᵥ c = c j := by simp
      rw [hsing]
      exact mul_nonneg (inv_nonneg.mpr hpos.le) (hc j)
    · simp only [duals, dotLinearMap_apply, row, bound, Sum.elim_inr, Sum.elim_inl, z₀,
        dotProduct_smul, smul_eq_mul, sub_dotProduct, smul_dotProduct]
      have hstep := hdec i.1 (by omega)
      have hsub : 0 ≤ y ⟨i.1, by omega⟩ ⬝ᵥ c - 2 * (y ⟨i.1 + 1, by omega⟩ ⬝ᵥ c) := by linarith
      exact mul_nonneg (inv_nonneg.mpr hpos.le) hsub
    · cases flag
      · simp only [duals, dotLinearMap_apply, row, bound, Sum.elim_inr, Bool.false_eq_true,
          ↓reduceIte, neg_dotProduct, dotProduct_smul, smul_eq_mul, z₀]
        rw [mul_neg, inv_mul_cancel₀ hpos.ne']
      · simp only [duals, dotLinearMap_apply, row, bound, Sum.elim_inr, ↓reduceIte,
          dotProduct_smul, smul_eq_mul, z₀]
        rw [inv_mul_cancel₀ hpos.ne']
  have hP_nonneg : P ⊆ {x : Fin p → ℝ | ∀ j, 0 ≤ x j} := by
    intro x hx j
    have hj := TauCeti.mem_polyhedron.mp hx (Sum.inl j)
    simpa [duals, dotLinearMap_apply, row, bound] using hj
  obtain ⟨z_star, hz_ext⟩ := exists_extremePoint_polyhedron_of_nonneg ⟨z₀, hz₀_mem⟩ hP_nonneg
  rw [TauCeti.mem_extremePoints_polyhedron_iff] at hz_ext
  rcases hz_ext with ⟨hz_mem, hker_aux⟩
  have hker : ∀ w : Fin p → ℝ, (∀ r ∈ TauCeti.activeSet duals bound z_star, row r ⬝ᵥ w = 0) →
      w = 0 := fun w hw ↦ hker_aux w fun r hr ↦ hw r hr
  have hspan_top : Submodule.span ℝ (row '' TauCeti.activeSet duals bound z_star) = ⊤ :=
    span_active_eq_top_of_ker_eq_zero hker
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent ℝ (row '' TauCeti.activeSet duals bound z_star)
  have ht_top : Submodule.span ℝ t = ⊤ := ht_span.trans hspan_top
  have ht_fin : t.Finite :=
    (Set.finite_range row).subset (ht_sub.trans (Set.image_subset_range _ _))
  let _ : Fintype t := ht_fin.fintype
  have hrange : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : t → Fin p → ℝ)) := by
    rw [Subtype.range_coe]
    exact ht_top.ge
  let B : Module.Basis t ℝ (Fin p → ℝ) := Module.Basis.mk ht_li hrange
  have hcard : Fintype.card t = p := by
    have hfr := (Module.finrank_eq_card_basis B).symm
    simp only [Module.finrank_pi, Fintype.card_fin] at hfr
    exact hfr
  let e : Fin p ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hchoose : ∀ x : t, ∃ r ∈ TauCeti.activeSet duals bound z_star, row r = x.1 :=
    fun x ↦ ht_sub x.2
  choose r_fun hr_act hr_eq using fun k : Fin p ↦ hchoose (e k)
  have hrow_li : LinearIndependent ℝ (fun k : Fin p ↦ row (r_fun k)) := by
    have hfun : (fun k : Fin p ↦ row (r_fun k)) = (fun x : t ↦ x.1) ∘ e :=
      funext fun k ↦ hr_eq k
    rw [hfun]
    exact ht_li.comp e e.injective
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun k j ↦ row (r_fun k) j
  have hM_li : LinearIndependent ℝ M.row := hrow_li
  have hM_det_ne : M.det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_row hM_li)
  let yZ : Fin q → Fin p → ℤ := fun i j ↦
    if y i j = 1 then 1 else if y i j = -1 then -1 else 0
  have hyZ_cast (i : Fin q) (j : Fin p) : (yZ i j : ℝ) = y i j :=
    (abs_intCast_of_ternary (hy i j)).1
  have hyZ_abs (i : Fin q) (j : Fin p) : |yZ i j| ≤ 1 :=
    (abs_intCast_of_ternary (hy i j)).2
  let rowZ : ι → Fin p → ℤ :=
    Sum.elim (fun j ↦ Pi.single j 1)
      (Sum.elim
        (fun i : Fin (q - 1) ↦ fun j ↦ yZ ⟨i.1, by omega⟩ j - 2 * yZ ⟨i.1 + 1, by omega⟩ j)
        (fun flag : Bool ↦ fun j ↦ if flag then yZ last j else -yZ last j))
  have hrowZ_cast (s : ι) (j : Fin p) : (rowZ s j : ℝ) = row s j := by
    rcases s with j₀ | (i | flag)
    · simp only [rowZ, row, Sum.elim_inl, Pi.single_apply]
      split_ifs <;> simp
    · simp only [rowZ, row, Sum.elim_inr, Sum.elim_inl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [hyZ_cast, hyZ_cast]
    · cases flag <;> simp [rowZ, row, hyZ_cast]
  have hrowZ_abs (s : ι) (j : Fin p) : |rowZ s j| ≤ 3 := by
    rcases s with j₀ | (i | flag)
    · simp only [rowZ, Sum.elim_inl, Pi.single_apply]
      split_ifs <;> norm_num
    · simp only [rowZ, Sum.elim_inr, Sum.elim_inl]
      have h1 := hyZ_abs ⟨i.1, by omega⟩ j
      have h2 := hyZ_abs ⟨i.1 + 1, by omega⟩ j
      have h3 : |yZ ⟨i.1, by omega⟩ j - 2 * yZ ⟨i.1 + 1, by omega⟩ j| ≤
          |yZ ⟨i.1, by omega⟩ j| + |2 * yZ ⟨i.1 + 1, by omega⟩ j| :=
        abs_sub _ _
      have h4 : |2 * yZ ⟨i.1 + 1, by omega⟩ j| = 2 * |yZ ⟨i.1 + 1, by omega⟩ j| := by
        rw [abs_mul]; norm_num
      omega
    · cases flag
      · simp only [rowZ, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, abs_neg]
        exact (hyZ_abs last j).trans (by norm_num)
      · simp only [rowZ, Sum.elim_inr, ↓reduceIte]
        exact (hyZ_abs last j).trans (by norm_num)
  let Mℤ : Matrix (Fin p) (Fin p) ℤ := Matrix.of fun k j ↦ rowZ (r_fun k) j
  have hM_eq_map : M = Mℤ.map (Int.cast : ℤ → ℝ) := by
    ext k j
    simp [M, Mℤ, hrowZ_cast]
  have hdet_cast : M.det = (Mℤ.det : ℝ) := by
    rw [hM_eq_map]
    exact (RingHom.map_det (Int.castRingHom ℝ) Mℤ).symm
  have hdetZ_ne : Mℤ.det ≠ 0 := by
    intro h0
    apply hM_det_ne
    rw [hdet_cast, h0, Int.cast_zero]
  have hdet_one_le : (1 : ℝ) ≤ |M.det| := by
    have h1 : (1 : ℤ) ≤ |Mℤ.det| := Int.one_le_abs hdetZ_ne
    have h2 : (1 : ℝ) ≤ ((|Mℤ.det| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [hdet_cast, Int.cast_abs] using h2
  have hM_abs_le (k j : Fin p) : |M k j| ≤ 3 := by
    have h1 := hrowZ_abs (r_fun k) j
    have h2 : (|rowZ (r_fun k) j| : ℝ) ≤ 3 := by exact_mod_cast h1
    simpa [M, hrowZ_cast, Int.cast_abs] using h2
  let rhs : Fin p → ℝ := fun k ↦ bound (r_fun k)
  have hM_mulVec : M *ᵥ z_star = rhs := by
    ext k
    have hact : dotLinearMap (row (r_fun k)) z_star = bound (r_fun k) :=
      TauCeti.mem_activeSet.mp (hr_act k)
    simpa [M, rhs, Matrix.mulVec, dotLinearMap_apply] using hact
  have hcramer : M.det • z_star = M.adjugate *ᵥ rhs := by
    calc M.det • z_star = (M.det • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ z_star := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (M.adjugate * M) *ᵥ z_star := by rw [Matrix.adjugate_mul]
      _ = M.adjugate *ᵥ rhs := by rw [← Matrix.mulVec_mulVec, hM_mulVec]
  have hr_inj : Function.Injective r_fun := by
    intro k₁ k₂ heq
    have hrow_eq : row (r_fun k₁) = row (r_fun k₂) := congrArg row heq
    exact hrow_li.injective hrow_eq
  have hbool_unique : ∀ k₁ k₂ : Fin p,
      (∃ b₁ : Bool, r_fun k₁ = Sum.inr (Sum.inr b₁)) →
      (∃ b₂ : Bool, r_fun k₂ = Sum.inr (Sum.inr b₂)) →
      k₁ = k₂ := by
    rintro k₁ k₂ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    by_contra hkne
    have hrne : r_fun k₁ ≠ r_fun k₂ := fun h ↦ hkne (hr_inj h)
    have hbne : b₁ ≠ b₂ := fun h ↦ hrne (by rw [hb₁, hb₂, h])
    have hsum_zero : row (r_fun k₁) + row (r_fun k₂) = 0 := by
      rw [hb₁, hb₂]
      cases b₁ <;> cases b₂
      · exact absurd rfl hbne
      · simp [row]
      · simp [row]
      · exact absurd rfl hbne
    have hlin := linearIndependent_iff'.mp hrow_li {k₁, k₂} (fun _ ↦ (1 : ℝ)) (by
      rw [Finset.sum_pair hkne, one_smul, one_smul, hsum_zero])
    exact one_ne_zero (hlin k₁ (Finset.mem_insert_self _ _))
  have hadj_le (j k₀ : Fin p) :
      |M.adjugate j k₀| ≤ (Nat.factorial p : ℝ) * (3 : ℝ) ^ p := by
    rw [Matrix.adjugate_apply]
    have hupd :
        ∀ a b : Fin p, AbsoluteValue.abs (M.updateRow k₀ (Pi.single j 1) a b) ≤ (3 : ℝ) := by
      intro a b
      rw [Matrix.updateRow_apply, AbsoluteValue.abs_apply]
      split_ifs with ha
      · simp only [Pi.single_apply]
        split_ifs <;> norm_num
      · exact hM_abs_le a b
    have hdet_bound := Matrix.det_le (abv := AbsoluteValue.abs) hupd
    simpa [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] using hdet_bound
  have hz_bound (j : Fin p) : 0 ≤ z_star j ∧ z_star j ≤ (Nat.factorial p : ℝ) * (3 : ℝ) ^ p := by
    have hnonneg : 0 ≤ z_star j := hP_nonneg hz_mem j
    refine ⟨hnonneg, ?_⟩
    have hdet_mul : M.det * z_star j = ∑ k : Fin p, M.adjugate j k * rhs k := by
      have h := congrFun hcramer j
      simpa [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] using h
    have hprod_le : |M.det| * |z_star j| ≤ (Nat.factorial p : ℝ) * (3 : ℝ) ^ p := by
      rw [← abs_mul, hdet_mul]
      by_cases hex : ∃ k₀ : Fin p, ∃ b₀ : Bool, r_fun k₀ = Sum.inr (Sum.inr b₀)
      · obtain ⟨k₀, b₀, hk₀⟩ := hex
        have hsum_single :
            ∑ k : Fin p, M.adjugate j k * rhs k = M.adjugate j k₀ * rhs k₀ := by
          refine Finset.sum_eq_single k₀ ?_ (fun hk ↦ absurd (Finset.mem_univ k₀) hk)
          intro k _ hkne
          have hrhs0 : rhs k = 0 := by
            rcases hrk : r_fun k with j' | (i' | flag')
            · simp [rhs, hrk, bound]
            · simp [rhs, hrk, bound]
            · exact absurd (hbool_unique k k₀ ⟨flag', hrk⟩ ⟨b₀, hk₀⟩) hkne
          rw [hrhs0, mul_zero]
        rw [hsum_single, abs_mul]
        have hrhs_abs : |rhs k₀| = 1 := by
          simp only [rhs, hk₀, bound, Sum.elim_inr]
          cases b₀ <;> norm_num
        rw [hrhs_abs, mul_one]
        exact hadj_le j k₀
      · push Not at hex
        have hsum_zero : ∑ k : Fin p, M.adjugate j k * rhs k = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hrhs0 : rhs k = 0 := by
            rcases hrk : r_fun k with j' | (i' | flag')
            · simp [rhs, hrk, bound]
            · simp [rhs, hrk, bound]
            · exact absurd hrk (hex k flag')
          rw [hrhs0, mul_zero]
        rw [hsum_zero, abs_zero]
        positivity
    have hz_abs : |z_star j| ≤ (Nat.factorial p : ℝ) * (3 : ℝ) ^ p := by
      nlinarith [abs_nonneg (z_star j)]
    exact (abs_of_nonneg hnonneg).symm ▸ hz_abs
  have hlast_one : y last ⬝ᵥ z_star = 1 := by
    have h1 := TauCeti.mem_polyhedron.mp hz_mem (Sum.inr (Sum.inr true))
    have h2 := TauCeti.mem_polyhedron.mp hz_mem (Sum.inr (Sum.inr false))
    simp only [duals, dotLinearMap_apply, row, bound, Sum.elim_inr, ↓reduceIte,
      Bool.false_eq_true, neg_dotProduct] at h1 h2
    linarith
  have hdec_z (i : ℕ) (hi : i + 1 < q) :
      y ⟨i + 1, hi⟩ ⬝ᵥ z_star ≤ (1 / 2 : ℝ) * (y ⟨i, Nat.lt_of_succ_lt hi⟩ ⬝ᵥ z_star) := by
    have h1 := TauCeti.mem_polyhedron.mp hz_mem (Sum.inr (Sum.inl ⟨i, by omega⟩))
    simp only [duals, dotLinearMap_apply, row, bound, Sum.elim_inr, Sum.elim_inl,
      sub_dotProduct, smul_dotProduct, smul_eq_mul] at h1
    linarith
  have hpow_le := backwards_pow_mul_le (u := fun m ↦ y m ⬝ᵥ z_star) hq hdec_z 0 hq
  rw [Nat.sub_zero, show (⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ : Fin q) = last from rfl,
    hlast_one, mul_one] at hpow_le
  have hy0_le : y ⟨0, hq⟩ ⬝ᵥ z_star ≤ (p : ℝ) * ((Nat.factorial p : ℝ) * (3 : ℝ) ^ p) := by
    calc y ⟨0, hq⟩ ⬝ᵥ z_star
        = ∑ j : Fin p, y ⟨0, hq⟩ j * z_star j := rfl
      _ ≤ ∑ _j : Fin p, (Nat.factorial p : ℝ) * (3 : ℝ) ^ p := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hy_le : y ⟨0, hq⟩ j ≤ 1 := by
            rcases hy ⟨0, hq⟩ j with h | h | h <;> linarith
          have hz_nonneg := (hz_bound j).1
          have hz_top := (hz_bound j).2
          calc y ⟨0, hq⟩ j * z_star j ≤ 1 * z_star j :=
                mul_le_mul_of_nonneg_right hy_le hz_nonneg
            _ = z_star j := one_mul _
            _ ≤ (Nat.factorial p : ℝ) * (3 : ℝ) ^ p := hz_top
      _ = (p : ℝ) * ((Nat.factorial p : ℝ) * (3 : ℝ) ^ p) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- **Radzik's linear $O(p \log p)$ bound** for nonnegative weights `c : Fin p → ℝ`:
any sequence `y : Fin q → Fin p → ℝ` with entries in `{-1, 0, 1}` satisfying
`0 < y last ⬝ᵥ c` (when `0 < q`) and `y (i + 1) ⬝ᵥ c ≤ (1 / 2) * (y i ⬝ᵥ c)` has length
`q ≤ 3 * p * Real.logb 2 (p + 2) + 1`. -/
theorem radzik_linear_bound {p q : ℕ} {c : Fin p → ℝ} {y : Fin q → Fin p → ℝ}
    (hc : ∀ j, 0 ≤ c j)
    (hy : ∀ i j, y i j = -1 ∨ y i j = 0 ∨ y i j = 1)
    (hpos : ∀ hq : 0 < q, 0 < y ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ ⬝ᵥ c)
    (hdec : ∀ (i : ℕ) (hi : i + 1 < q),
      y ⟨i + 1, hi⟩ ⬝ᵥ c ≤ (1 / 2 : ℝ) * (y ⟨i, Nat.lt_of_succ_lt hi⟩ ⬝ᵥ c)) :
    (q : ℝ) ≤ 3 * (p : ℝ) * Real.logb 2 ((p : ℝ) + 2) + 1 := by
  have hlog_nonneg : 0 ≤ Real.logb 2 ((p : ℝ) + 2) :=
    Real.logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) p])
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero]
    positivity
  · have hp_pos : 0 < p := by
      by_contra hp0
      have hpz : p = 0 := Nat.eq_zero_of_not_pos hp0
      subst hpz
      have hz : y ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ ⬝ᵥ c = 0 := by simp [dotProduct]
      linarith [hpos hq]
    have hexp := two_pow_pred_le_of_radzik hq hc hy (hpos hq) hdec
    have hpoly : (p : ℝ) * (Nat.factorial p : ℝ) * (3 : ℝ) ^ p ≤ ((p : ℝ) + 2) ^ (3 * p) := by
      have hp_le : (p : ℝ) ≤ (p : ℝ) + 2 := by linarith
      have hfac_nat : Nat.factorial p ≤ p ^ p := nat_factorial_le_pow p
      have hfac_le : (Nat.factorial p : ℝ) ≤ ((p : ℝ) + 2) ^ p := by
        have h1 : (Nat.factorial p : ℝ) ≤ (p : ℝ) ^ p := by exact_mod_cast hfac_nat
        have h2 : (p : ℝ) ^ p ≤ ((p : ℝ) + 2) ^ p :=
          pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le p
        exact h1.trans h2
      have h3_le : (3 : ℝ) ^ p ≤ ((p : ℝ) + 2) ^ p := by
        have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
        exact pow_le_pow_left₀ (by norm_num) (by linarith) p
      have hprod :
          (p : ℝ) * (Nat.factorial p : ℝ) * (3 : ℝ) ^ p ≤
            ((p : ℝ) + 2) * ((p : ℝ) + 2) ^ p * ((p : ℝ) + 2) ^ p := by
        gcongr
      have hcomb :
          ((p : ℝ) + 2) * ((p : ℝ) + 2) ^ p * ((p : ℝ) + 2) ^ p = ((p : ℝ) + 2) ^ (2 * p + 1) := by
        ring
      have hpow_mono : ((p : ℝ) + 2) ^ (2 * p + 1) ≤ ((p : ℝ) + 2) ^ (3 * p) :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p]) (by omega)
      exact hprod.trans (hcomb ▸ hpow_mono)
    have hle_pow : (2 : ℝ) ^ (q - 1) ≤ ((p : ℝ) + 2) ^ (3 * p) := hexp.trans hpoly
    have hlog_le :
        Real.logb 2 ((2 : ℝ) ^ (q - 1)) ≤ Real.logb 2 (((p : ℝ) + 2) ^ (3 * p)) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) hle_pow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog_le
    have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub hq, Nat.cast_one]
    rw [hq_cast] at hlog_le
    push_cast at hlog_le
    linarith

/-- Sign-free extension of `radzik_linear_bound` for arbitrary `c : Fin p → ℝ` (replacing each
negative entry by its absolute value and flipping the corresponding sign of `y`). -/
theorem radzik_linear_bound_abs {p q : ℕ} {c : Fin p → ℝ} {y : Fin q → Fin p → ℝ}
    (hy : ∀ i j, y i j = -1 ∨ y i j = 0 ∨ y i j = 1)
    (hpos : ∀ hq : 0 < q, 0 < y ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ ⬝ᵥ c)
    (hdec : ∀ (i : ℕ) (hi : i + 1 < q),
      y ⟨i + 1, hi⟩ ⬝ᵥ c ≤ (1 / 2 : ℝ) * (y ⟨i, Nat.lt_of_succ_lt hi⟩ ⬝ᵥ c)) :
    (q : ℝ) ≤ 3 * (p : ℝ) * Real.logb 2 ((p : ℝ) + 2) + 1 := by
  let c' : Fin p → ℝ := fun j ↦ |c j|
  let y' : Fin q → Fin p → ℝ := fun i j ↦ if 0 ≤ c j then y i j else -y i j
  have hdot (i : Fin q) : y' i ⬝ᵥ c' = y i ⬝ᵥ c := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c', y']
    split_ifs with hc
    · rw [abs_of_nonneg hc]
    · rw [abs_of_neg (lt_of_not_ge hc)]; ring
  refine radzik_linear_bound (c := c') (y := y') (fun j ↦ abs_nonneg _) ?_ ?_ ?_
  · intro i j
    dsimp only [y']
    split_ifs <;> rcases hy i j with h | h | h <;> simp [h]
  · intro hq
    rw [hdot]
    exact hpos hq
  · intro i hi
    rw [hdot, hdot]
    exact hdec i hi

/-- **Radzik's quadratic $O(n^2 \log n)$ bound**: any sequence `y : Fin q → Fin n → ℝ` with
entries in `{-1, 0, 1}` and bilinear form `y i ⬝ᵥ (C *ᵥ y i)` decaying by `1 / 2` per step
with `0 < y last ⬝ᵥ (C *ᵥ y last)` (when `0 < q`) has length
`q ≤ 6 * n ^ 2 * Real.logb 2 (n + 2) + 1`. -/
theorem radzik_quadratic_bound {n q : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {y : Fin q → Fin n → ℝ}
    (hy : ∀ i j, y i j = -1 ∨ y i j = 0 ∨ y i j = 1)
    (hpos : ∀ hq : 0 < q,
      0 < y ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ ⬝ᵥ (C *ᵥ y ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩))
    (hdec : ∀ (i : ℕ) (hi : i + 1 < q),
      y ⟨i + 1, hi⟩ ⬝ᵥ (C *ᵥ y ⟨i + 1, hi⟩) ≤
        (1 / 2 : ℝ) * (y ⟨i, Nat.lt_of_succ_lt hi⟩ ⬝ᵥ (C *ᵥ y ⟨i, Nat.lt_of_succ_lt hi⟩))) :
    (q : ℝ) ≤ 6 * (n : ℝ) ^ 2 * Real.logb 2 ((n : ℝ) + 2) + 1 := by
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let c' : Fin (n * n) → ℝ := fun k ↦ C (e.symm k).1 (e.symm k).2
  let y' : Fin q → Fin (n * n) → ℝ := fun i k ↦
    y i (e.symm k).1 * y i (e.symm k).2
  have hdot (i : Fin q) : y' i ⬝ᵥ c' = y i ⬝ᵥ (C *ᵥ y i) := by
    calc y' i ⬝ᵥ c'
        = ∑ k : Fin (n * n), y' i k * c' k := rfl
      _ = ∑ ab : Fin n × Fin n, y i ab.1 * y i ab.2 * C ab.1 ab.2 :=
          Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      _ = ∑ a : Fin n, y i a * (C *ᵥ y i) a := by
          simp only [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
  have hlin := radzik_linear_bound_abs (p := n * n) (q := q) (c := c') (y := y') ?_ ?_ ?_
  · have hlog_sq : Real.logb 2 (((n * n : ℕ) : ℝ) + 2) ≤ 2 * Real.logb 2 ((n : ℝ) + 2) := by
      have hsq : (((n * n : ℕ) : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ 2 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos_arg : (0 : ℝ) < ((n * n : ℕ) : ℝ) + 2 := by positivity
      calc Real.logb 2 (((n * n : ℕ) : ℝ) + 2)
          ≤ Real.logb 2 (((n : ℝ) + 2) ^ 2) := Real.logb_le_logb_of_le one_lt_two hpos_arg hsq
        _ = 2 * Real.logb 2 ((n : ℝ) + 2) := by rw [Real.logb_pow]; norm_num
    have hmul :
        3 * ((n * n : ℕ) : ℝ) * Real.logb 2 (((n * n : ℕ) : ℝ) + 2) ≤
          6 * (n : ℝ) ^ 2 * Real.logb 2 ((n : ℝ) + 2) := by
      have hn2 : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
      have h1 :
          3 * ((n * n : ℕ) : ℝ) * Real.logb 2 (((n * n : ℕ) : ℝ) + 2) =
            3 * (n : ℝ) ^ 2 * Real.logb 2 (((n * n : ℕ) : ℝ) + 2) := by
        rw [hn2]
      have h2 :
          3 * (n : ℝ) ^ 2 * Real.logb 2 (((n * n : ℕ) : ℝ) + 2) ≤
            3 * (n : ℝ) ^ 2 * (2 * Real.logb 2 ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      linarith
    linarith
  · intro i k
    rcases hy i (e.symm k).1 with h1 | h1 | h1 <;>
      rcases hy i (e.symm k).2 with h2 | h2 | h2 <;>
      simp [y', h1, h2]
  · intro hq
    rw [hdot]
    exact hpos hq
  · intro i hi
    rw [hdot, hdot]
    exact hdec i hi

/-- **Strongly polynomial $O(p \log p)$ Look-Ahead Newton–Dinkelbach bound** for any binary
combinatorial fractional minimization instance `min_{i ∈ S} (x i ⬝ᵥ a₀) / (x i ⬝ᵥ b₀)` with
`x i ∈ {0, 1}^p` and `0 < x i ⬝ᵥ b₀`: any Look-Ahead Newton–Dinkelbach trace has length
`k ≤ 6 * p * Real.logb 2 (p + 2) + 3`. -/
theorem lookAhead_finiteAffineMin_binary_trace_bound {ι : Type*} {p k : ℕ}
    {S : Finset ι} (hS : S.Nonempty) (x : ι → Fin p → ℝ) (a₀ b₀ : Fin p → ℝ)
    (hx : ∀ i ∈ S, ∀ j, x i j = 0 ∨ x i j = 1)
    (hb : ∀ i ∈ S, 0 < x i ⬝ᵥ b₀)
    {δ g : ℕ → ℝ} {succ : ℕ → Bool}
    (htrace : IsLookAheadNDTrace
      (finiteAffineMin S hS (fun i ↦ x i ⬝ᵥ a₀) (fun i ↦ x i ⬝ᵥ b₀)) δ g succ k) :
    (k : ℝ) ≤ 6 * (p : ℝ) * Real.logb 2 ((p : ℝ) + 2) + 3 := by
  let a : ι → ℝ := fun i ↦ x i ⬝ᵥ a₀
  let b : ι → ℝ := fun i ↦ x i ⬝ᵥ b₀
  let F := finiteAffineMin S hS a b
  have hlog_nonneg : 0 ≤ Real.logb 2 ((p : ℝ) + 2) :=
    Real.logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) p])
  by_cases hk : k ≤ 2
  · have hk_le : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have hprod : 0 ≤ 6 * (p : ℝ) * Real.logb 2 ((p : ℝ) + 2) :=
      mul_nonneg (by positivity) hlog_nonneg
    linarith
  · push Not at hk
    let q : ℕ := k / 2
    have hq_pos : 0 < q := by omega
    have hconc : ConcaveOn ℝ Set.univ F := concaveOn_finiteAffineMin S hS a b
    have hanti : StrictAnti F := strictAnti_finiteAffineMin hS a b hb
    let δ_star : ℝ := S.inf' hS fun i ↦ a i / b i
    have hroot : F δ_star = 0 := finiteAffineMin_root hS a b hb
    have hcross : ∀ t, t < δ_star ↔ 0 < F t := lt_iff_pos_of_strictAnti_zero hanti hroot
    have hact (m : Fin q) :
        ∃ idx ∈ PaperLib.Convex.activeMinSet S hS (fun j t ↦ a j - t * b j) (δ (2 * m.1)),
          -b idx = sInf (scalarConcaveSuperdiff F (δ (2 * m.1))) :=
      exists_mem_activeMinSet_neg_eq_sInf_scalarConcaveSuperdiff hS a b (δ (2 * m.1))
    choose idx hidx_act hidx_eq using hact
    let y : Fin q → Fin p → ℝ := fun m ↦ x (idx m)
    let w : Fin p → ℝ := a₀ - δ_star • b₀
    have hdiv_eq (m : Fin q) :
        concaveBregmanDiv F δ_star (δ (2 * m.1)) = y m ⬝ᵥ w := by
      have hm_lt : 2 * m.1 + 1 < k := by omega
      have hstep := (isLookAheadNDTrace_iff.mp htrace).2.2.2 (2 * m.1) (by omega)
      have hlt_root : δ_star < δ (2 * m.1) :=
        (hstep.le_next hroot hcross).trans_lt hstep.next_lt
      rw [concaveBregmanDiv_eq_of_lt hconc hlt_root, hroot, sub_zero, ← hidx_eq m]
      have hmem := hidx_act m
      rw [PaperLib.Convex.mem_activeMinSet_iff, ← finiteAffineMin_def] at hmem
      have hF_eq : F (δ (2 * m.1)) = a (idx m) - δ (2 * m.1) * b (idx m) := hmem.2.symm
      rw [hF_eq]
      have hlin : a (idx m) - δ (2 * m.1) * b (idx m) + (-b (idx m)) * (δ_star - δ (2 * m.1)) =
          a (idx m) - δ_star * b (idx m) := by ring
      rw [hlin]
      simp only [a, b, w, y, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hpos_last : 0 < y ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ ⬝ᵥ w := by
      rw [← hdiv_eq ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩]
      exact htrace.concaveBregmanDiv_pos hconc hroot hcross (by omega)
    have hdec_even (m : ℕ) (hm : m + 1 < q) :
        y ⟨m + 1, hm⟩ ⬝ᵥ w ≤ (1 / 2 : ℝ) * (y ⟨m, Nat.lt_of_succ_lt hm⟩ ⬝ᵥ w) := by
      rw [← hdiv_eq ⟨m + 1, hm⟩, ← hdiv_eq ⟨m, Nat.lt_of_succ_lt hm⟩]
      have htwo := htrace.concaveBregmanDiv_step_two hconc hroot hcross (i := 2 * m) (by omega)
      simpa [Nat.mul_add] using htwo.le
    have hy_bin (m : Fin q) (j : Fin p) : y m j = -1 ∨ y m j = 0 ∨ y m j = 1 := by
      have hiS : idx m ∈ S := PaperLib.Convex.activeMinSet_subset S hS _ _ (hidx_act m)
      rcases hx (idx m) hiS j with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
    have hrad := radzik_linear_bound_abs hy_bin (fun _ ↦ hpos_last) hdec_even
    have hk_le_q : (k : ℝ) ≤ 2 * (q : ℝ) + 1 := by
      have : k ≤ 2 * q + 1 := by omega
      exact_mod_cast this
    linarith

end RadzikBounds

/-! ### Concrete geometric-decay example -/

-- Standard basis vectors `y 0, y 1, y 2` with weights `c = ![4, 2, 1]` satisfy the hypotheses
-- and conclusion of `radzik_linear_bound` for `p = q = 3`.
example :
    let c : Fin 3 → ℝ := ![4, 2, 1]
    let y : Fin 3 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
    (∀ j, 0 ≤ c j) ∧
      (∀ i j, y i j = -1 ∨ y i j = 0 ∨ y i j = 1) ∧
      0 < y ⟨2, by decide⟩ ⬝ᵥ c ∧
      (∀ (i : ℕ) (hi : i + 1 < 3),
        y ⟨i + 1, hi⟩ ⬝ᵥ c ≤ (1 / 2 : ℝ) * (y ⟨i, Nat.lt_of_succ_lt hi⟩ ⬝ᵥ c)) ∧
      (3 : ℝ) ≤ 3 * (3 : ℝ) * Real.logb 2 ((3 : ℝ) + 2) + 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · norm_num [dotProduct, Fin.sum_univ_three]
  · intro i hi
    rcases i with _ | _ | _
    · norm_num [dotProduct, Fin.sum_univ_three]
    · norm_num [dotProduct, Fin.sum_univ_three]
    · omega
  · have hlog : (1 : ℝ) ≤ Real.logb 2 ((3 : ℝ) + 2) := by
      have hle := Real.logb_le_logb_of_le one_lt_two (by norm_num)
        (show (2 : ℝ) ≤ 3 + 2 by norm_num)
      rwa [Real.logb_self_eq_one one_lt_two] at hle
    linarith

end PaperLib.Optimization
