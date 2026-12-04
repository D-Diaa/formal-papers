module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Euclidean Dual Product Equivalence

This module develops the directional quotient characterization of the real operator dual norm and
the canonical linear isometric equivalence identifying the strong dual of a finite $\ell^2$-product
of real normed spaces with the $\ell^2$-product of their strong duals.

Given a real normed space `X` and a continuous linear functional `φ : StrongDual ℝ X`,
`NormedSpace.dualNormQuotientSet φ` is the set of directional quotients `φ x / ‖x‖` over nonzero
vectors `x : X`. Whenever `X` is nontrivial, this set is nonempty and bounded above with supremum
equal to `‖φ‖` (`NormedSpace.norm_strongDual_eq_sSup`), whereas on subsingletons
`dualNormQuotientSet φ = ∅` and `‖φ‖ = 0`.

For a finite $\ell^2$-power `PiLp 2 (fun _ : Fin n ↦ X)` over a real normed space `X`, the
bilinear pairing `NormedSpace.euclideanDualPairing φ x = ∑ i : Fin n, φ i (x i)` satisfies the
Cauchy--Schwarz inequality `|euclideanDualPairing φ x| ≤ ‖φ‖ * ‖x‖`
(`NormedSpace.abs_euclideanDualPairing_le`) and induces the canonical linear isometric equivalence
`NormedSpace.euclideanDualLinearIsometryEquiv :`
`PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X) ≃ₗᵢ[ℝ] StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ X))`.

## Main declarations

* `NormedSpace.dualNormQuotientSet`: set of directional quotients `φ x / ‖x‖` for `x ≠ 0`.
* `NormedSpace.bddAbove_dualNormQuotientSet`, `NormedSpace.dualNormQuotientSet_nonempty`,
  `NormedSpace.dualNormQuotientSet_eq_empty`: boundedness, nonemptiness under `[Nontrivial X]`,
  and emptiness under `[Subsingleton X]`.
* `NormedSpace.norm_strongDual_eq_sSup`: exact supremum formula `‖φ‖ = sSup (dualNormQuotientSet φ)`
  for nontrivial real normed spaces.
* `NormedSpace.norm_strongDual_eq_sSup_of_subsingleton`: subsingleton bridge `‖φ‖ = 0` and
  `sSup (dualNormQuotientSet φ) = 0`.
* `NormedSpace.euclideanDualPairing`: coordinate sum pairing between
  `PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X)` and `PiLp 2 (fun _ : Fin n ↦ X)`.
* `NormedSpace.abs_euclideanDualPairing_le`: Cauchy--Schwarz inequality for
  `NormedSpace.euclideanDualPairing`.
* `NormedSpace.euclideanDualLinearIsometryEquiv`, `NormedSpace.euclideanDualContinuousLinearEquiv`:
  canonical linear isometric and continuous linear equivalences identifying the strong dual of
  `PiLp 2 (fun _ : Fin n ↦ X)` with `PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X)`.
* `NormedSpace.norm_strongDual_eq_sSup_real_witness`,
  `NormedSpace.nontrivial_piLp_of_pos`, `NormedSpace.subsingleton_piLp_zero`,
  `NormedSpace.exists_euclideanDualPairing_eq_norm_mul_norm`,
  `NormedSpace.exists_euclideanDualPairing_strict_lt`: active witnesses and nontrivial/subsingleton
  separation.
-/

@[expose] public section

open Real Set

namespace NormedSpace

/-! ### Directional quotient supremum for the operator dual norm -/

section DualNormQuotient

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The set of directional norm quotients `φ x / ‖x‖` over nonzero vectors `x : X` for a real
continuous linear functional `φ : StrongDual ℝ X`. -/
noncomputable def dualNormQuotientSet (φ : StrongDual ℝ X) : Set ℝ :=
  (fun x ↦ φ x / ‖x‖) '' {x : X | x ≠ 0}

/-- Defining image formula for `NormedSpace.dualNormQuotientSet`. -/
theorem dualNormQuotientSet_def (φ : StrongDual ℝ X) :
    dualNormQuotientSet φ = (fun x ↦ φ x / ‖x‖) '' {x : X | x ≠ 0} :=
  rfl

/-- Membership characterization for `NormedSpace.dualNormQuotientSet`. -/
@[simp, grind =]
theorem mem_dualNormQuotientSet_iff {φ : StrongDual ℝ X} {r : ℝ} :
    r ∈ dualNormQuotientSet φ ↔ ∃ x : X, x ≠ 0 ∧ φ x / ‖x‖ = r :=
  Iff.rfl

/-- Every directional quotient `φ x / ‖x‖` at a nonzero vector `x` is bounded above by `‖φ‖`. -/
theorem apply_div_norm_le_norm (φ : StrongDual ℝ X) {x : X} (hx : x ≠ 0) :
    φ x / ‖x‖ ≤ ‖φ‖ :=
  div_le_of_le_mul₀ (norm_pos_iff.mpr hx).le (norm_nonneg φ)
    ((le_abs_self (φ x)).trans (by simpa [Real.norm_eq_abs] using φ.le_opNorm x))

/-- The directional quotient set `NormedSpace.dualNormQuotientSet φ` is bounded above by `‖φ‖`. -/
theorem bddAbove_dualNormQuotientSet (φ : StrongDual ℝ X) :
    BddAbove (dualNormQuotientSet φ) :=
  ⟨‖φ‖, by rintro _ ⟨x, hx, rfl⟩; exact apply_div_norm_le_norm φ hx⟩

/-- When `X` is nontrivial, `NormedSpace.dualNormQuotientSet φ` is nonempty. -/
theorem dualNormQuotientSet_nonempty [Nontrivial X] (φ : StrongDual ℝ X) :
    (dualNormQuotientSet φ).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact ⟨φ x / ‖x‖, x, hx, rfl⟩

/-- Nonemptiness of `NormedSpace.dualNormQuotientSet φ` is equivalent to `Nontrivial X`. -/
theorem dualNormQuotientSet_nonempty_iff (φ : StrongDual ℝ X) :
    (dualNormQuotientSet φ).Nonempty ↔ Nontrivial X := by
  refine ⟨?_, fun _ ↦ dualNormQuotientSet_nonempty φ⟩
  rintro ⟨_, x, hx, _⟩
  exact ⟨⟨x, 0, hx⟩⟩

/-- When `X` is a subsingleton, `NormedSpace.dualNormQuotientSet φ` is empty. -/
@[simp]
theorem dualNormQuotientSet_eq_empty [Subsingleton X] (φ : StrongDual ℝ X) :
    dualNormQuotientSet φ = ∅ := by
  ext r
  simp [Subsingleton.elim _ (0 : X)]

/-- Emptiness of `NormedSpace.dualNormQuotientSet φ` is equivalent to `Subsingleton X`. -/
theorem dualNormQuotientSet_eq_empty_iff (φ : StrongDual ℝ X) :
    dualNormQuotientSet φ = ∅ ↔ Subsingleton X := by
  rw [← Set.not_nonempty_iff_eq_empty, dualNormQuotientSet_nonempty_iff,
    not_nontrivial_iff_subsingleton]

/-- On any nontrivial real normed space `X`, the operator norm of `φ : StrongDual ℝ X` equals
`sSup (dualNormQuotientSet φ)`. -/
theorem norm_strongDual_eq_sSup [Nontrivial X] (φ : StrongDual ℝ X) :
    ‖φ‖ = sSup (dualNormQuotientSet φ) := by
  refine le_antisymm ?_ (csSup_le (dualNormQuotientSet_nonempty φ) fun _ ⟨x, hx, hr⟩ ↦
    hr ▸ apply_div_norm_le_norm φ hx)
  set M : ℝ := sSup (dualNormQuotientSet φ)
  have hbdd : BddAbove (dualNormQuotientSet φ) := bddAbove_dualNormQuotientSet φ
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    rcases le_total 0 (φ x₀) with hpos | hneg
    · exact (div_nonneg hpos hx₀_pos.le).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
    · have hpos' : 0 ≤ φ (-x₀) / ‖-x₀‖ := by
        rw [map_neg, norm_neg]
        exact div_nonneg (neg_nonneg.mpr hneg) hx₀_pos.le
      exact hpos'.trans (le_csSup hbdd ⟨-x₀, neg_ne_zero.mpr hx₀, rfl⟩)
  refine φ.opNorm_le_bound hM_nonneg fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hupper : φ x ≤ M * ‖x‖ := (div_le_iff₀ hx_pos).mp (le_csSup hbdd ⟨x, hx, rfl⟩)
    have hlower : -φ x ≤ M * ‖x‖ := by
      have hneg := le_csSup hbdd ⟨-x, neg_ne_zero.mpr hx, rfl⟩
      dsimp only at hneg
      rwa [map_neg, norm_neg, div_le_iff₀ hx_pos] at hneg
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, hupper⟩

/-- On a nontrivial real normed space `X`, `‖φ‖ ≤ C` holds if and only if every directional
quotient `φ x / ‖x‖` at a nonzero vector is at most `C`. -/
theorem norm_strongDual_le_iff [Nontrivial X] {φ : StrongDual ℝ X} {C : ℝ} :
    ‖φ‖ ≤ C ↔ ∀ x : X, x ≠ 0 → φ x / ‖x‖ ≤ C := by
  rw [norm_strongDual_eq_sSup]
  refine ⟨fun h x hx ↦ (le_csSup (bddAbove_dualNormQuotientSet φ) ⟨x, hx, rfl⟩).trans h,
    fun h ↦ csSup_le (dualNormQuotientSet_nonempty φ) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- If `NormedSpace.dualNormQuotientSet φ` is empty, then `X` is a subsingleton and `‖φ‖ = 0`. -/
theorem norm_strongDual_eq_zero_of_dualNormQuotientSet_eq_empty {φ : StrongDual ℝ X}
    (h : dualNormQuotientSet φ = ∅) : ‖φ‖ = 0 := by
  have : Subsingleton X := (dualNormQuotientSet_eq_empty_iff φ).mp h
  exact ContinuousLinearMap.opNorm_subsingleton φ

/-- Subsingleton bridge for `NormedSpace.norm_strongDual_eq_sSup`: when `X` is a subsingleton,
both `‖φ‖` and `sSup (dualNormQuotientSet φ)` vanish. -/
theorem norm_strongDual_eq_sSup_of_subsingleton [Subsingleton X] (φ : StrongDual ℝ X) :
    ‖φ‖ = 0 ∧ sSup (dualNormQuotientSet φ) = 0 := by
  simp

end DualNormQuotient

/-! ### Euclidean dual pairing on finite `L²` products -/

section EuclideanDualPairing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

/-- The canonical Euclidean dual pairing between `φ : PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X)`
and `x : PiLp 2 (fun _ : Fin n ↦ X)`, given by `∑ i : Fin n, φ i (x i)`. -/
def euclideanDualPairing (φ : PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X))
    (x : PiLp 2 (fun _ : Fin n ↦ X)) : ℝ :=
  ∑ i : Fin n, φ i (x i)

/-- Defining coordinate-sum formula for `NormedSpace.euclideanDualPairing`. -/
theorem euclideanDualPairing_def (φ : PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X))
    (x : PiLp 2 (fun _ : Fin n ↦ X)) :
    euclideanDualPairing φ x = ∑ i : Fin n, φ i (x i) :=
  rfl

/-- Component-sum evaluation for `NormedSpace.euclideanDualPairing`. -/
@[simp, grind =]
theorem euclideanDualPairing_apply (φ : PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X))
    (x : PiLp 2 (fun _ : Fin n ↦ X)) :
    euclideanDualPairing φ x = ∑ i : Fin n, φ i (x i) :=
  rfl

/-- Evaluating `NormedSpace.euclideanDualPairing` against a single-coordinate primal vector
`PiLp.single 2 i v`. -/
theorem euclideanDualPairing_single_right (φ : PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X))
    (i : Fin n) (v : X) :
    euclideanDualPairing φ (PiLp.single 2 i v) = φ i v := by
  rw [euclideanDualPairing_apply, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    rw [PiLp.single_eq_of_ne _ hj, map_zero]

/-- Evaluating `NormedSpace.euclideanDualPairing` at a single-coordinate dual functional
`PiLp.single 2 i ψ`. -/
theorem euclideanDualPairing_single_left (i : Fin n) (ψ : StrongDual ℝ X)
    (x : PiLp 2 (fun _ : Fin n ↦ X)) :
    euclideanDualPairing (PiLp.single 2 i ψ) x = ψ (x i) := by
  rw [euclideanDualPairing_apply, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    rw [PiLp.single_eq_of_ne _ hj, zero_apply]

/-- **Cauchy--Schwarz inequality** for `NormedSpace.euclideanDualPairing`:
`|euclideanDualPairing φ x| ≤ ‖φ‖ * ‖x‖`. -/
theorem abs_euclideanDualPairing_le (φ : PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X))
    (x : PiLp 2 (fun _ : Fin n ↦ X)) :
    |euclideanDualPairing φ x| ≤ ‖φ‖ * ‖x‖ := by
  calc
    |euclideanDualPairing φ x| = |∑ i : Fin n, φ i (x i)| := by
      rw [euclideanDualPairing_apply]
    _ ≤ ∑ i : Fin n, |φ i (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ‖φ i‖ * ‖x i‖ :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.norm_eq_abs] using (φ i).le_opNorm (x i)
    _ ≤ √(∑ i : Fin n, ‖φ i‖ ^ 2) * √(∑ i : Fin n, ‖x i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖φ i‖) (fun i ↦ ‖x i‖)
    _ = ‖φ‖ * ‖x‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]

end EuclideanDualPairing

/-! ### Linear isometric equivalence for the dual of an `L²` product -/

section EuclideanDualEquiv

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ)

private lemma piLp_single_smul (i : Fin n) (c : ℝ) (v : X) :
    c • (PiLp.single 2 i v : PiLp 2 (fun _ : Fin n ↦ X)) = PiLp.single 2 i (c • v) := by
  ext j
  by_cases hj : j = i <;> simp [hj]

omit [NormedSpace ℝ X] in
private lemma piLp_sum_single (x : PiLp 2 (fun _ : Fin n ↦ X)) :
    (∑ i : Fin n, PiLp.single 2 i (x i)) = x := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [PiLp.ofLp_single, Pi.single_eq_of_ne hij.symm]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- The canonical real-linear isometric equivalence identifying
`PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X)` with `StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ X))`
via `NormedSpace.euclideanDualPairing`. -/
noncomputable def euclideanDualLinearIsometryEquiv :
    PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X) ≃ₗᵢ[ℝ]
      StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ X)) where
  toFun φ :=
    LinearMap.mkContinuous
      ({ toFun := fun x ↦ euclideanDualPairing φ x
         map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
         map_smul' := fun c x ↦ by simp [Finset.mul_sum] } :
          PiLp 2 (fun _ : Fin n ↦ X) →ₗ[ℝ] ℝ)
      ‖φ‖
      fun x ↦ by simpa [Real.norm_eq_abs] using abs_euclideanDualPairing_le φ x
  invFun ψ :=
    WithLp.toLp 2 fun i : Fin n ↦
      LinearMap.mkContinuous
        ({ toFun := fun v ↦ ψ (PiLp.single 2 i v)
           map_add' := fun u v ↦ by simp [PiLp.single_add]
           map_smul' := fun c v ↦ by
             rw [RingHom.id_apply, ← piLp_single_smul, map_smul] } : X →ₗ[ℝ] ℝ)
        ‖ψ‖
        fun v ↦ by simpa [PiLp.norm_single] using ψ.le_opNorm (PiLp.single 2 i v)
  left_inv φ := by
    ext i v
    exact euclideanDualPairing_single_right φ i v
  right_inv ψ := by
    ext x
    change (∑ i : Fin n, ψ (PiLp.single 2 i (x i))) = ψ x
    rw [← map_sum, piLp_sum_single]
  map_add' φ₁ φ₂ := by
    ext x
    change (∑ i : Fin n, (φ₁ + φ₂) i (x i)) =
      (∑ i : Fin n, φ₁ i (x i)) + ∑ i : Fin n, φ₂ i (x i)
    simp [Finset.sum_add_distrib]
  map_smul' c φ := by
    ext x
    change (∑ i : Fin n, (c • φ) i (x i)) = c * ∑ i : Fin n, φ i (x i)
    simp [Finset.mul_sum]
  norm_map' φ := by
    let Φ : StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ X)) :=
      LinearMap.mkContinuous
        ({ toFun := fun x ↦ euclideanDualPairing φ x
           map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
           map_smul' := fun c x ↦ by simp [Finset.mul_sum] } :
            PiLp 2 (fun _ : Fin n ↦ X) →ₗ[ℝ] ℝ)
        ‖φ‖
        fun x ↦ by simpa [Real.norm_eq_abs] using abs_euclideanDualPairing_le φ x
    change ‖Φ‖ = ‖φ‖
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _) ?_
    by_cases hφ : φ = 0
    · simp [hφ]
    · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
      by_contra hlt
      push Not at hlt
      set θ : ℝ := (‖Φ‖ / ‖φ‖ + 1) / 2 with hθ_def
      have hdiv : ‖Φ‖ / ‖φ‖ < 1 := (div_lt_one hφ_pos).mpr hlt
      have hθ_lt : θ < 1 := by linarith
      have hθ_mul : ‖Φ‖ < θ * ‖φ‖ := (div_lt_iff₀ hφ_pos).mp (by linarith)
      have hex : ∀ i : Fin n, ∃ xi : X, ‖xi‖ = ‖φ i‖ ∧ θ * ‖φ i‖ ^ 2 ≤ φ i xi := by
        intro i
        by_cases hi : φ i = 0
        · exact ⟨0, by simp [hi], by simp [hi]⟩
        · have hni : Nontrivial X := by
            by_contra hnot
            rw [not_nontrivial_iff_subsingleton] at hnot
            exact hi (Subsingleton.elim _ _)
          have hi_pos : 0 < ‖φ i‖ := norm_pos_iff.mpr hi
          have hlt_sSup : θ * ‖φ i‖ < sSup (dualNormQuotientSet (φ i)) := by
            rw [← norm_strongDual_eq_sSup]
            exact mul_lt_of_lt_one_left hi_pos hθ_lt
          obtain ⟨r, ⟨v, hv, rfl⟩, hr⟩ :=
            exists_lt_of_lt_csSup (dualNormQuotientSet_nonempty (φ i)) hlt_sSup
          have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          refine ⟨(‖φ i‖ / ‖v‖) • v, ?_, ?_⟩
          · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hi_pos.le hv_pos.le),
              div_mul_cancel₀ _ hv_pos.ne']
          · dsimp only at hr
            calc
              θ * ‖φ i‖ ^ 2 = ‖φ i‖ * (θ * ‖φ i‖) := by ring
              _ ≤ ‖φ i‖ * (φ i v / ‖v‖) := mul_le_mul_of_nonneg_left hr.le hi_pos.le
              _ = φ i ((‖φ i‖ / ‖v‖) • v) := by
                rw [map_smul, smul_eq_mul]
                ring
      choose x hx_norm hx_eval using hex
      let xLp : PiLp 2 (fun _ : Fin n ↦ X) := WithLp.toLp 2 x
      have hxLp_norm : ‖xLp‖ = ‖φ‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.toLp_apply, hx_norm i]
      have hΦ_ge : θ * ‖φ‖ ^ 2 ≤ Φ xLp := by
        calc
          θ * ‖φ‖ ^ 2 = θ * ∑ i : Fin n, ‖φ i‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
          _ = ∑ i : Fin n, θ * ‖φ i‖ ^ 2 := Finset.mul_sum _ _ _
          _ ≤ ∑ i : Fin n, φ i (x i) := Finset.sum_le_sum fun i _ ↦ hx_eval i
          _ = Φ xLp := rfl
      have hΦ_le : Φ xLp ≤ ‖Φ‖ * ‖φ‖ := by
        calc
          Φ xLp ≤ |Φ xLp| := le_abs_self _
          _ ≤ ‖Φ‖ * ‖xLp‖ := by simpa [Real.norm_eq_abs] using Φ.le_opNorm xLp
          _ = ‖Φ‖ * ‖φ‖ := by rw [hxLp_norm]
      have hcontra : θ * ‖φ‖ ^ 2 ≤ ‖Φ‖ * ‖φ‖ := hΦ_ge.trans hΦ_le
      rw [sq, ← mul_assoc] at hcontra
      exact absurd (le_of_mul_le_mul_right hcontra hφ_pos) (not_le.mpr hθ_mul)

/-- The continuous linear equivalence underlying
`NormedSpace.euclideanDualLinearIsometryEquiv`. -/
noncomputable abbrev euclideanDualContinuousLinearEquiv :
    PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X) ≃L[ℝ]
      StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ X)) :=
  (euclideanDualLinearIsometryEquiv X n).toContinuousLinearEquiv

variable {X n}

/-- Forward evaluation formula for `NormedSpace.euclideanDualLinearIsometryEquiv`. -/
@[simp, grind =]
theorem euclideanDualLinearIsometryEquiv_apply
    (φ : PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X))
    (x : PiLp 2 (fun _ : Fin n ↦ X)) :
    euclideanDualLinearIsometryEquiv X n φ x = ∑ i : Fin n, φ i (x i) :=
  rfl

/-- Bridge expressing `NormedSpace.euclideanDualLinearIsometryEquiv` in terms of
`NormedSpace.euclideanDualPairing`. -/
theorem euclideanDualLinearIsometryEquiv_apply_eq_pairing
    (φ : PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X))
    (x : PiLp 2 (fun _ : Fin n ↦ X)) :
    euclideanDualLinearIsometryEquiv X n φ x = euclideanDualPairing φ x :=
  rfl

/-- Forward evaluation at a single-coordinate vector `PiLp.single 2 i v`. -/
theorem euclideanDualLinearIsometryEquiv_apply_single
    (φ : PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X)) (i : Fin n) (v : X) :
    euclideanDualLinearIsometryEquiv X n φ (PiLp.single 2 i v) = φ i v :=
  euclideanDualPairing_single_right φ i v

/-- Forward evaluation of a single-coordinate dual functional `PiLp.single 2 i ψ`. -/
theorem euclideanDualLinearIsometryEquiv_single_apply
    (ψ : StrongDual ℝ X) (i : Fin n) (x : PiLp 2 (fun _ : Fin n ↦ X)) :
    euclideanDualLinearIsometryEquiv X n (PiLp.single 2 i ψ) x = ψ (x i) :=
  euclideanDualPairing_single_left i ψ x

/-- Componentwise evaluation of `(NormedSpace.euclideanDualLinearIsometryEquiv X n).symm` via
`PiLp.single 2`. -/
@[simp, grind =]
theorem euclideanDualLinearIsometryEquiv_symm_apply
    (ψ : StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ X))) (i : Fin n) (v : X) :
    ((euclideanDualLinearIsometryEquiv X n).symm ψ) i v = ψ (PiLp.single 2 i v) :=
  rfl

/-- Componentwise evaluation of `(NormedSpace.euclideanDualLinearIsometryEquiv X n).symm` after
transporting through `WithLp.equiv 2`. -/
theorem withLpEquiv_euclideanDualLinearIsometryEquiv_symm_apply
    (ψ : StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ X))) (i : Fin n) (v : X) :
    WithLp.equiv 2 (Fin n → StrongDual ℝ X)
      ((euclideanDualLinearIsometryEquiv X n).symm ψ) i v = ψ (PiLp.single 2 i v) :=
  rfl

/-- Forward evaluation of `NormedSpace.euclideanDualLinearIsometryEquiv` on `WithLp.equiv 2`
representatives. -/
theorem euclideanDualLinearIsometryEquiv_comp_withLpEquiv_symm
    (φ : Fin n → StrongDual ℝ X) (x : Fin n → X) :
    euclideanDualLinearIsometryEquiv X n
      ((WithLp.equiv 2 (Fin n → StrongDual ℝ X)).symm φ)
      ((WithLp.equiv 2 (Fin n → X)).symm x) = ∑ i : Fin n, φ i (x i) :=
  rfl

/-- Squared operator norm of `NormedSpace.euclideanDualLinearIsometryEquiv X n φ`. -/
theorem norm_sq_euclideanDualLinearIsometryEquiv
    (φ : PiLp 2 (fun _ : Fin n ↦ StrongDual ℝ X)) :
    ‖euclideanDualLinearIsometryEquiv X n φ‖ ^ 2 = ∑ i : Fin n, ‖φ i‖ ^ 2 := by
  rw [(euclideanDualLinearIsometryEquiv X n).norm_map φ, PiLp.norm_sq_eq_of_L2]

/-- Squared operator norm of any functional `ψ : StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ X))`
expressed as the sum of squared norms of its coordinate restrictions. -/
theorem norm_strongDual_piLp_sq
    (ψ : StrongDual ℝ (PiLp 2 (fun _ : Fin n ↦ X))) :
    ‖ψ‖ ^ 2 = ∑ i : Fin n, ‖((euclideanDualLinearIsometryEquiv X n).symm ψ) i‖ ^ 2 := by
  rw [← (euclideanDualLinearIsometryEquiv X n).symm.norm_map ψ, PiLp.norm_sq_eq_of_L2]

end EuclideanDualEquiv

/-! ### Active witnesses and nontrivial/subsingleton separation -/

section Witnesses

/-- Active witness for `NormedSpace.norm_strongDual_eq_sSup` on `ℝ`: the scaled identity
functional `(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ` satisfies `‖φ‖ = sSup (dualNormQuotientSet φ) = 2`
and `2 ∈ dualNormQuotientSet φ`, while `-2 ∈ dualNormQuotientSet φ` demonstrates sign
separation inside the quotient set. -/
theorem norm_strongDual_eq_sSup_real_witness :
    ∃ φ : StrongDual ℝ ℝ,
      ‖φ‖ = sSup (dualNormQuotientSet φ) ∧
      ‖φ‖ = 2 ∧
      (2 : ℝ) ∈ dualNormQuotientSet φ ∧
      (-2 : ℝ) ∈ dualNormQuotientSet φ := by
  let φ : StrongDual ℝ ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hnorm : ‖φ‖ = 2 := by simp [φ, norm_smul]
  refine ⟨φ, norm_strongDual_eq_sSup φ, hnorm, ?_, ?_⟩
  · exact ⟨1, one_ne_zero, by simp [φ]⟩
  · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp [φ]⟩

/-- For `n > 0` and a nontrivial normed additive group `X`, `PiLp 2 (fun _ : Fin n ↦ X)` is
nontrivial. -/
theorem nontrivial_piLp_of_pos {X : Type*} [NormedAddCommGroup X]
    [Nontrivial X] {n : ℕ} (hn : 0 < n) :
    Nontrivial (PiLp 2 (fun _ : Fin n ↦ X)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨⟨PiLp.single 2 i₀ v, 0, fun h ↦ hv ?_⟩⟩
  have := congrArg (fun x : PiLp 2 (fun _ : Fin n ↦ X) ↦ x i₀) h
  simpa using this

/-- The zero-fold `L²` power `PiLp 2 (fun _ : Fin 0 ↦ X)` is a subsingleton (and hence every
continuous linear functional on it has zero norm and empty `dualNormQuotientSet`). -/
theorem subsingleton_piLp_zero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Subsingleton (PiLp 2 (fun _ : Fin 0 ↦ X)) ∧
      ∀ ψ : StrongDual ℝ (PiLp 2 (fun _ : Fin 0 ↦ X)),
        ‖ψ‖ = 0 ∧ dualNormQuotientSet ψ = ∅ := by
  refine ⟨⟨fun x y ↦ PiLp.ext fun i ↦ Fin.elim0 i⟩, fun ψ ↦
    ⟨ContinuousLinearMap.opNorm_subsingleton ψ, ?_⟩⟩
  have : Subsingleton (PiLp 2 (fun _ : Fin 0 ↦ X)) :=
    ⟨fun x y ↦ PiLp.ext fun i ↦ Fin.elim0 i⟩
  exact dualNormQuotientSet_eq_empty ψ

/-- Active witness on the nontrivial Euclidean plane `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` achieving
equality in `NormedSpace.abs_euclideanDualPairing_le` with positive norm `5`. -/
theorem exists_euclideanDualPairing_eq_norm_mul_norm :
    ∃ (φ : PiLp 2 (fun _ : Fin 2 ↦ StrongDual ℝ ℝ))
      (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      ‖φ‖ = 5 ∧ ‖x‖ = 5 ∧
      |euclideanDualPairing φ x| = ‖φ‖ * ‖x‖ ∧
      ‖euclideanDualLinearIsometryEquiv ℝ 2 φ‖ = 5 := by
  let idR : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  let φ : PiLp 2 (fun _ : Fin 2 ↦ StrongDual ℝ ℝ) :=
    WithLp.toLp 2 ![((3 : ℝ) • idR), ((4 : ℝ) • idR)]
  let x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![(3 : ℝ), (4 : ℝ)]
  have hφ_norm : ‖φ‖ = 5 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have h0 : ‖φ 0‖ = 3 := by simp [φ, idR, norm_smul]
    have h1 : ‖φ 1‖ = 4 := by simp [φ, idR, norm_smul]
    rw [h0, h1, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx_norm : ‖x‖ = 5 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have h0 : ‖x 0‖ = 3 := by simp [x]
    have h1 : ‖x 1‖ = 4 := by simp [x]
    rw [h0, h1, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpair : euclideanDualPairing φ x = 25 := by
    rw [euclideanDualPairing_apply, Fin.sum_univ_two]
    simp [φ, x, idR]
    norm_num
  refine ⟨φ, x, hφ_norm, hx_norm, ?_, ?_⟩
  · rw [hpair, hφ_norm, hx_norm]
    norm_num
  · rw [(euclideanDualLinearIsometryEquiv ℝ 2).norm_map φ, hφ_norm]

/-- Strict separation witness on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`: orthogonal single-coordinate
elements satisfy `|euclideanDualPairing φ x| < ‖φ‖ * ‖x‖`. -/
theorem exists_euclideanDualPairing_strict_lt :
    ∃ (φ : PiLp 2 (fun _ : Fin 2 ↦ StrongDual ℝ ℝ))
      (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      |euclideanDualPairing φ x| < ‖φ‖ * ‖x‖ := by
  let φ : PiLp 2 (fun _ : Fin 2 ↦ StrongDual ℝ ℝ) :=
    PiLp.single 2 0 (ContinuousLinearMap.id ℝ ℝ)
  let x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := PiLp.single 2 1 (1 : ℝ)
  refine ⟨φ, x, ?_⟩
  have hpair : euclideanDualPairing φ x = 0 := by
    rw [euclideanDualPairing_single_left]
    simp [x]
  have hφ : ‖φ‖ = 1 := by simp [φ]
  have hx : ‖x‖ = 1 := by simp [x]
  rw [hpair, hφ, hx]
  norm_num

end Witnesses

end NormedSpace
