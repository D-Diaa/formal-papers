module

public import PaperLib.Analysis.Polynomial.CriticalValues.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Variational Formula, Nonvanishing Jacobian, and Openness of Critical Increments

Establishes the exact Fréchet derivative of the polynomial critical increment map
`PaperLib.Polynomial.criticalIncrement`, proves that this derivative is a linear isomorphism at
every point of the open ordered positive chamber `PaperLib.Polynomial.OrderedPosChamber`, and
deduces via the Inverse Function Theorem that `criticalIncrement '' OrderedPosChamber m` is open
in `Fin m → ℝ`:

1. **Lagrange integral representation of the Fréchet derivative**: defines
   `PaperLib.Polynomial.criticalIncrementFDeriv u : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)` in terms of
   subinterval integrals of the nodal Lagrange factors `nodalLagrangePoly (Fin.cons 0 u) j.succ`,
   and proves `hasFDerivAt_criticalIncrement`, `fderiv_criticalIncrement`, and
   `hasStrictFDerivAt_criticalIncrement` by showing that all endpoint chain-rule terms vanish at
   the roots of `nodalDerivPoly (Fin.cons 0 u)`.
2. **Nonsingularity via polynomial sign-change orthogonality**: proves
   `criticalIncrementFDeriv_injective` on `OrderedPosChamber m` by duality: any covector orthogonal
   to the range of `criticalIncrementFDeriv u` induces a piecewise-constant step weight on the
   subintervals `[y_i, y_{i + 1}]` that integrates to zero against `nodalLagrangePoly y j.succ`
   (`1 ≤ j ≤ m`), against `nodalLagrangePoly y 0` by the zero-sum nodal identity, and hence against
   every polynomial of degree at most `m`; constructing a sign-change nodal polynomial of degree at
   most `m - 1` matching all nonzero step weights forces the covector to vanish.
3. **Continuous linear isomorphism and openness**: upgrades `criticalIncrementFDeriv u` to
   `PaperLib.Polynomial.criticalIncrementEquiv` in finite dimensions and applies the Inverse
   Function Theorem to prove `isOpen_image_criticalIncrement_orderedPosChamber`, together with
   positive and boundary-degeneracy witnesses for `m = 1`.

## Main definitions

- `PaperLib.Polynomial.criticalIncrementFDeriv`
- `PaperLib.Polynomial.criticalIncrementEquiv`

## Main results

- `PaperLib.Polynomial.criticalIncrementFDeriv_apply`,
  `PaperLib.Polynomial.hasFDerivAt_criticalIncrement`,
  `PaperLib.Polynomial.fderiv_criticalIncrement`,
  `PaperLib.Polynomial.hasStrictFDerivAt_criticalIncrement`
- `PaperLib.Polynomial.criticalIncrementFDeriv_injective`,
  `PaperLib.Polynomial.criticalIncrementFDeriv_surjective`,
  `PaperLib.Polynomial.criticalIncrementFDeriv_bijective`
- `PaperLib.Polynomial.toContinuousLinearMap_criticalIncrementEquiv`,
  `PaperLib.Polynomial.isOpen_image_criticalIncrement_orderedPosChamber`
- `PaperLib.Polynomial.criticalIncrementFDeriv_one_apply_zero`,
  `PaperLib.Polynomial.criticalIncrementFDeriv_zero_eq_zero`,
  `PaperLib.Polynomial.not_injective_criticalIncrementFDeriv_zero`

## References

- A. F. Beardon, T. K. Carne, and T. W. Ng, *The Critical Values of a Polynomial*,
  Constructive Approximation 18 (2002), 343–354, DOI: 10.1007/s00365-002-0506-1.
- R. Thom, *L'équivalence d'une fonction différentiable et d'un polynome*, Topology 3 (1965),
  297–307, DOI: 10.1016/0040-9383(65)90079-0.
- Z. Jelonek, *On the generalized critical values of a polynomial mapping*, Manuscripta Math.
  110 (2003), 145–157, DOI: 10.1007/s00229-002-0320-x.
-/

public section

open scoped ContDiff Topology

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### 1. Exact Fréchet derivative of `criticalIncrement` -/

section FDeriv

/-- Explicit Fréchet derivative of `criticalIncrement` at `u : Fin m → ℝ`, acting on `v : Fin m → ℝ`
by `(criticalIncrementFDeriv u v) i =
(-1) ^ (m - i + 1) * ∑ j, v j * ∫_{y_i}^{y_{i + 1}} L_{y, j + 1}` for `y = Fin.cons 0 u`. -/
noncomputable def criticalIncrementFDeriv {m : ℕ} (u : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin m ↦
    (-1 : ℝ) ^ (m - (i : ℕ) + 1) •
      ∑ j : Fin m,
        (ContinuousLinearMap.proj j).smulRight
          (∫ t in (Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc)..
              (Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ),
            (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 u) j.succ).eval t)

theorem criticalIncrementFDeriv_def {m : ℕ} (u : Fin m → ℝ) :
    criticalIncrementFDeriv u =
      ContinuousLinearMap.pi fun i : Fin m ↦
        (-1 : ℝ) ^ (m - (i : ℕ) + 1) •
          ∑ j : Fin m,
            (ContinuousLinearMap.proj j).smulRight
              (∫ t in (Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc)..
                  (Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ),
                (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 u) j.succ).eval t) := by
  rfl

@[simp, grind =]
theorem criticalIncrementFDeriv_apply {m : ℕ} (u v : Fin m → ℝ) (i : Fin m) :
    criticalIncrementFDeriv u v i =
      (-1 : ℝ) ^ (m - (i : ℕ) + 1) *
        ∑ j : Fin m, v j *
          ∫ t in (Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc)..
              (Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ),
            (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 u) j.succ).eval t := by
  rw [criticalIncrementFDeriv_def]
  simp only [ContinuousLinearMap.pi_apply, smul_apply, smul_eq_mul, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

/-- Derivative of nodal antiderivative evaluation at the `k`-th extended node `Fin.cons 0 u k`:
the boundary chain-rule term vanishes because `nodalDerivPoly` vanishes at every node. -/
private theorem hasFDerivAt_eval_nodalAntideriv_cons_zero {m : ℕ} (u : Fin m → ℝ)
    (k : Fin (m + 1)) :
    HasFDerivAt
      (fun w : Fin m → ℝ ↦
        (nodalAntideriv (Fin.cons (α := fun _ ↦ ℝ) 0 w)).eval
          (Fin.cons (α := fun _ ↦ ℝ) 0 w k))
      (-∑ j : Fin m,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).smulRight
          ((polyIntegral (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 u) j.succ)).eval
            (Fin.cons (α := fun _ ↦ ℝ) 0 u k)))
      u := by
  have hg := hasFDerivAt_cons_zero u
  have hh : HasFDerivAt (fun w : Fin m → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) 0 w k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) k).comp
        (consZeroCLM m)) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) k).hasFDerivAt.comp u hg
  refine (PaperLib.HasFDerivAt.eval_nodalAntideriv hg hh).congr_fderiv ?_
  ext v
  simp only [eval_nodalDerivPoly_node, zero_smul, zero_sub, neg_apply, neg_inj, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, consZeroCLM_apply]
  rw [Fin.sum_univ_succ]
  simp

/-- Exact Fréchet derivative of `criticalIncrement` at every `u : Fin m → ℝ`. -/
theorem hasFDerivAt_criticalIncrement {m : ℕ} (u : Fin m → ℝ) :
    HasFDerivAt criticalIncrement (criticalIncrementFDeriv u) u := by
  rw [criticalIncrementFDeriv_def, hasFDerivAt_pi]
  intro i
  have hcoord : (fun w : Fin m → ℝ ↦ criticalIncrement w i) =
      fun w : Fin m → ℝ ↦ (-1 : ℝ) ^ (m - (i : ℕ)) *
        ((nodalAntideriv (Fin.cons (α := fun _ ↦ ℝ) 0 w)).eval
            (Fin.cons (α := fun _ ↦ ℝ) 0 w i.succ) -
          (nodalAntideriv (Fin.cons (α := fun _ ↦ ℝ) 0 w)).eval
            (Fin.cons (α := fun _ ↦ ℝ) 0 w i.castSucc)) := by
    ext w
    exact criticalIncrement_apply w i
  rw [hcoord]
  have hd := ((hasFDerivAt_eval_nodalAntideriv_cons_zero u i.succ).sub
    (hasFDerivAt_eval_nodalAntideriv_cons_zero u i.castSucc)).const_mul
      ((-1 : ℝ) ^ (m - (i : ℕ)))
  refine hd.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, sub_apply, neg_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  have hdiff :
      (-∑ j : Fin m, v j *
          (polyIntegral (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 u) j.succ)).eval
            (Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ)) -
        (-∑ j : Fin m, v j *
          (polyIntegral (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 u) j.succ)).eval
            (Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc)) =
      -(∑ j : Fin m, v j *
        ∫ t in (Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc)..
            (Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ),
          (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 u) j.succ).eval t) := by
    rw [neg_sub_neg, ← Finset.sum_sub_distrib]
    have hsum :
        (∑ j : Fin m,
          (v j *
              (polyIntegral (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 u) j.succ)).eval
                (Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc) -
            v j *
              (polyIntegral (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 u) j.succ)).eval
                (Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ))) =
        ∑ j : Fin m, -(v j *
          ∫ t in (Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc)..
              (Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ),
            (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 u) j.succ).eval t) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← eval_sub_eval_polyIntegral_eq_integral]
      ring
    rw [hsum, Finset.sum_neg_distrib]
  rw [hdiff, pow_succ]
  ring

@[simp, grind =]
theorem fderiv_criticalIncrement {m : ℕ} (u : Fin m → ℝ) :
    fderiv ℝ criticalIncrement u = criticalIncrementFDeriv u :=
  (hasFDerivAt_criticalIncrement u).fderiv

/-- Strict Fréchet differentiability of `criticalIncrement` at every `u : Fin m → ℝ`. -/
theorem hasStrictFDerivAt_criticalIncrement {m : ℕ} (u : Fin m → ℝ) :
    HasStrictFDerivAt criticalIncrement (criticalIncrementFDeriv u) u :=
  contDiff_criticalIncrement.contDiffAt.hasStrictFDerivAt (hasFDerivAt_criticalIncrement u)
    (by simp)

end FDeriv

/-! ### 2. Nonsingularity of `criticalIncrementFDeriv u` on `OrderedPosChamber m` and openness -/

section Nonsingular

/-- Finite-dimensional transpose-injectivity criterion on `Fin m → ℝ`: if no nonzero covector
`w : Fin m → ℝ` annihilates the image of `L`, then `L` is injective. -/
private theorem injective_of_forall_sum_mul_eq_zero {m : ℕ}
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (htrans : ∀ w : Fin m → ℝ, (∀ v : Fin m → ℝ, ∑ i : Fin m, w i * L v i = 0) → w = 0) :
    Function.Injective L := by
  classical
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w j ↦ ∑ i : Fin m, w i * L (Pi.single j 1) i
      map_add' := fun w₁ w₂ ↦ by
        ext j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        ext j
        simp [mul_assoc, Finset.mul_sum] }
  have hpair : ∀ w v : Fin m → ℝ, ∑ i : Fin m, w i * L v i = ∑ j : Fin m, v j * T w j := by
    intro w v
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    have hLv : ∀ i : Fin m, L v i = ∑ j : Fin m, v j * L (Pi.single j 1) i := by
      intro i
      conv_lhs => rw [hv]
      rw [map_sum]
      simp
    calc
      ∑ i : Fin m, w i * L v i
        = ∑ i : Fin m, ∑ j : Fin m, w i * (v j * L (Pi.single j 1) i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hLv i, Finset.mul_sum]
      _ = ∑ j : Fin m, ∑ i : Fin m, v j * (w i * L (Pi.single j 1) i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ j : Fin m, v j * T w j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum]
            rfl
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    refine htrans w fun v ↦ ?_
    rw [hpair, hw]
    simp
  have hT_surj : Function.Surjective T := (LinearEquiv.ofInjectiveEndo T hT_inj).surjective
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  ext j
  obtain ⟨w, hw⟩ := hT_surj (Pi.single j 1)
  have h0 : ∑ i : Fin m, w i * L v i = 0 := by
    rw [hv]
    simp
  rw [hpair, hw] at h0
  simpa [Pi.single_apply] using h0

/-- If `y : Fin (m + 1) → ℝ` is strictly increasing and `σ : Fin m → ℝ` satisfies
`∑ i, σ i * ∫_{y_i}^{y_{i + 1}} Q = 0` for every polynomial `Q` of degree at most `m`, then
`σ = 0`. -/
private theorem eq_zero_of_forall_natDegree_le_sum_integral_eq_zero {m : ℕ}
    {y : Fin (m + 1) → ℝ} (hy : StrictMono y) {σ : Fin m → ℝ}
    (horth : ∀ Q : ℝ[X], Q.natDegree ≤ m →
      ∑ i : Fin m, σ i * ∫ t in (y i.castSucc)..(y i.succ), Q.eval t = 0) :
    σ = 0 := by
  classical
  by_contra hσ_ne
  let A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ σ i ≠ 0
  have hA_nonempty : A.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i : Fin m, σ i ≠ 0 := by
      by_contra! h
      apply hσ_ne
      ext i
      exact h i
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hA_pos : 0 < A.card := Finset.card_pos.mpr hA_nonempty
  have hA_le : A.card ≤ m :=
    (Finset.card_le_card (Finset.subset_univ A)).trans (by simp)
  let r : ℕ := A.card - 1
  have hr : A.card = r + 1 := by omega
  let idx : Fin (r + 1) ↪o Fin m := A.orderEmbOfFin hr
  have hidx_mem : ∀ q : Fin (r + 1), σ (idx q) ≠ 0 := fun q ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem A hr q)).2
  let B : Finset (Fin r) :=
    Finset.univ.filter fun ℓ : Fin r ↦ σ (idx ℓ.castSucc) * σ (idx ℓ.succ) < 0
  let Bgt : Fin (r + 1) → Finset (Fin r) := fun q ↦ B.filter fun ℓ ↦ q < ℓ.succ
  let s₀ : ℝ := if 0 < σ (idx 0) then (-1 : ℝ) ^ B.card else -((-1 : ℝ) ^ B.card)
  have hs₀_ne : s₀ ≠ 0 := by
    dsimp only [s₀]
    split_ifs <;> exact ne_of_apply_ne abs (by simp)
  have hsign : ∀ q : Fin (r + 1), 0 < σ (idx q) * (s₀ * (-1 : ℝ) ^ (Bgt q).card) := by
    intro q
    induction q using Fin.induction with
    | zero =>
      have hBgt0 : Bgt 0 = B := by
        ext ℓ
        simp [Bgt, Fin.succ_pos]
      have hpow : (-1 : ℝ) ^ B.card * (-1 : ℝ) ^ B.card = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [hBgt0]
      dsimp only [s₀]
      split_ifs with h0
      · rw [hpow, mul_one]
        exact h0
      · rw [neg_mul, hpow, mul_neg_one]
        have hlt : σ (idx 0) < 0 := lt_of_le_of_ne (not_lt.mp h0) (hidx_mem 0)
        linarith
    | succ p ih =>
      by_cases hpB : p ∈ B
      · have hprod_neg : σ (idx p.castSucc) * σ (idx p.succ) < 0 := (Finset.mem_filter.mp hpB).2
        have hBgt_eq : Bgt p.castSucc = insert p (Bgt p.succ) := by
          ext ℓ
          simp only [Bgt, Finset.mem_filter, Finset.mem_insert, ← Fin.val_fin_lt,
            Fin.val_castSucc, Fin.val_succ]
          refine ⟨fun ⟨hB, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
            · exact Or.inl (Fin.ext heq.symm)
            · exact Or.inr ⟨hB, by omega⟩
          · rcases h with rfl | ⟨hB, hlt⟩
            · exact ⟨hpB, Nat.lt_succ_self _⟩
            · exact ⟨hB, by omega⟩
        have hp_notMem : p ∉ Bgt p.succ := by
          simp [Bgt]
        have hcard_step : (Bgt p.castSucc).card = (Bgt p.succ).card + 1 := by
          rw [hBgt_eq, Finset.card_insert_of_notMem hp_notMem]
        rw [hcard_step, pow_succ, mul_neg_one] at ih
        nlinarith [sq_pos_of_ne_zero (hidx_mem p.castSucc)]
      · have hprod_nonneg : 0 ≤ σ (idx p.castSucc) * σ (idx p.succ) := by
          by_contra hlt
          exact hpB (Finset.mem_filter.mpr ⟨Finset.mem_univ p, not_le.mp hlt⟩)
        have hprod_pos : 0 < σ (idx p.castSucc) * σ (idx p.succ) :=
          lt_of_le_of_ne hprod_nonneg
            (mul_ne_zero (hidx_mem p.castSucc) (hidx_mem p.succ)).symm
        have hBgt_eq : Bgt p.castSucc = Bgt p.succ := by
          ext ℓ
          simp only [Bgt, Finset.mem_filter, ← Fin.val_fin_lt, Fin.val_castSucc, Fin.val_succ]
          refine ⟨fun ⟨hB, _⟩ ↦ ⟨hB, ?_⟩, fun ⟨hB, _⟩ ↦ ⟨hB, by omega⟩⟩
          have hne : ℓ ≠ p := fun h ↦ hpB (h ▸ hB)
          have hne_val : (ℓ : ℕ) ≠ (p : ℕ) := fun h ↦ hne (Fin.ext h)
          omega
        rw [hBgt_eq] at ih
        nlinarith [sq_pos_of_ne_zero (hidx_mem p.castSucc)]
  let z : Fin r → ℝ := fun ℓ ↦ y (idx ℓ.succ).castSucc
  let P : ℝ[X] := ∏ ℓ ∈ B, (X - C (z ℓ))
  let Q : ℝ[X] := C s₀ * P
  have hQ_deg : Q.natDegree ≤ m := by
    have hP_deg : P.natDegree = B.card := by
      dsimp only [P]
      rw [natDegree_prod_of_monic B (fun ℓ ↦ X - C (z ℓ)) fun ℓ _ ↦ monic_X_sub_C (z ℓ)]
      simp
    have hB_le : B.card ≤ r :=
      (Finset.card_le_card (Finset.subset_univ B)).trans (by simp)
    rw [natDegree_C_mul hs₀_ne, hP_deg]
    omega
  have hP_abs : ∀ (q : Fin (r + 1)) {t : ℝ},
      t ∈ Set.Icc (y (idx q).castSucc) (y (idx q).succ) →
        (-1 : ℝ) ^ (Bgt q).card * P.eval t = ∏ ℓ ∈ B, |t - z ℓ| := by
    intro q t ht
    have hP_eval : P.eval t = ∏ ℓ ∈ B, (t - z ℓ) := by
      simp [P, eval_prod]
    rw [hP_eval]
    rw [← Finset.prod_filter_mul_prod_filter_not B (fun ℓ : Fin r ↦ q < ℓ.succ)
      (fun ℓ ↦ t - z ℓ)]
    rw [← Finset.prod_filter_mul_prod_filter_not B (fun ℓ : Fin r ↦ q < ℓ.succ)
      (fun ℓ ↦ |t - z ℓ|)]
    change (-1 : ℝ) ^ (Bgt q).card *
        ((∏ ℓ ∈ Bgt q, (t - z ℓ)) * ∏ ℓ ∈ B.filter (fun ℓ ↦ ¬ q < ℓ.succ), (t - z ℓ)) =
      (∏ ℓ ∈ Bgt q, |t - z ℓ|) * ∏ ℓ ∈ B.filter (fun ℓ ↦ ¬ q < ℓ.succ), |t - z ℓ|
    have hp₁ : (∏ ℓ ∈ Bgt q, (t - z ℓ)) =
        (-1 : ℝ) ^ (Bgt q).card * ∏ ℓ ∈ Bgt q, |t - z ℓ| := by
      have hneg : (∏ ℓ ∈ Bgt q, (t - z ℓ)) = ∏ ℓ ∈ Bgt q, (-1 * |t - z ℓ|) := by
        refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
        have hlt_q : q < ℓ.succ := (Finset.mem_filter.mp hℓ).2
        have hlt_idx : idx q < idx ℓ.succ := idx.strictMono hlt_q
        have hle_fin : (idx q).succ ≤ (idx ℓ.succ).castSucc := by
          rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          exact Fin.lt_def.mp hlt_idx
        have hle_t : t ≤ z ℓ := ht.2.trans (hy.monotone hle_fin)
        rw [abs_of_nonpos (sub_nonpos.mpr hle_t)]
        ring
      rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
    have hp₂ : (∏ ℓ ∈ B.filter (fun ℓ ↦ ¬ q < ℓ.succ), (t - z ℓ)) =
        ∏ ℓ ∈ B.filter (fun ℓ ↦ ¬ q < ℓ.succ), |t - z ℓ| := by
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hle_q : ℓ.succ ≤ q := not_lt.mp (Finset.mem_filter.mp hℓ).2
      have hle_idx : (idx ℓ.succ).castSucc ≤ (idx q).castSucc :=
        Fin.castSucc_le_castSucc_iff.mpr (idx.monotone hle_q)
      have hge_t : z ℓ ≤ t := (hy.monotone hle_idx).trans ht.1
      exact (abs_of_nonneg (sub_nonneg.mpr hge_t)).symm
    have hpow : (-1 : ℝ) ^ (Bgt q).card * (-1 : ℝ) ^ (Bgt q).card = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hp₁, hp₂]
    calc
      (-1 : ℝ) ^ (Bgt q).card *
          (((-1 : ℝ) ^ (Bgt q).card * ∏ ℓ ∈ Bgt q, |t - z ℓ|) *
            ∏ ℓ ∈ B.filter (fun ℓ ↦ ¬ q < ℓ.succ), |t - z ℓ|)
        = ((-1 : ℝ) ^ (Bgt q).card * (-1 : ℝ) ^ (Bgt q).card) *
            ((∏ ℓ ∈ Bgt q, |t - z ℓ|) *
              ∏ ℓ ∈ B.filter (fun ℓ ↦ ¬ q < ℓ.succ), |t - z ℓ|) := by ring
      _ = (∏ ℓ ∈ Bgt q, |t - z ℓ|) *
            ∏ ℓ ∈ B.filter (fun ℓ ↦ ¬ q < ℓ.succ), |t - z ℓ| := by rw [hpow, one_mul]
  have hQ_term_pos : ∀ q : Fin (r + 1),
      0 < σ (idx q) * ∫ t in (y (idx q).castSucc)..(y (idx q).succ), Q.eval t := by
    intro q
    rw [← intervalIntegral.integral_const_mul]
    have hab : y (idx q).castSucc < y (idx q).succ := hy Fin.castSucc_lt_succ
    have hfac : ∀ {t : ℝ}, t ∈ Set.Icc (y (idx q).castSucc) (y (idx q).succ) →
        σ (idx q) * Q.eval t =
          (σ (idx q) * (s₀ * (-1 : ℝ) ^ (Bgt q).card)) * ∏ ℓ ∈ B, |t - z ℓ| := by
      intro t ht
      have hpow : (-1 : ℝ) ^ (Bgt q).card * (-1 : ℝ) ^ (Bgt q).card = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have hQ_eval : Q.eval t = s₀ * P.eval t := by simp [Q]
      rw [hQ_eval, ← hP_abs q ht]
      calc
        σ (idx q) * (s₀ * P.eval t)
          = σ (idx q) * (s₀ * (((-1 : ℝ) ^ (Bgt q).card * (-1 : ℝ) ^ (Bgt q).card) *
              P.eval t)) := by rw [hpow, one_mul]
        _ = (σ (idx q) * (s₀ * (-1 : ℝ) ^ (Bgt q).card)) *
              ((-1 : ℝ) ^ (Bgt q).card * P.eval t) := by ring
    refine intervalIntegral.integral_pos hab
      ((continuous_const.mul Q.continuous).continuousOn)
      (fun t ht ↦ ?_) ?_
    · rw [hfac ⟨ht.1.le, ht.2⟩]
      exact mul_nonneg (hsign q).le (Finset.prod_nonneg fun ℓ _ ↦ abs_nonneg _)
    · let mid : ℝ := (y (idx q).castSucc + y (idx q).succ) / 2
      have hmid_oo : mid ∈ Set.Ioo (y (idx q).castSucc) (y (idx q).succ) := by
        dsimp only [mid]
        constructor <;> linarith
      refine ⟨mid, ⟨hmid_oo.1.le, hmid_oo.2.le⟩, ?_⟩
      rw [hfac ⟨hmid_oo.1.le, hmid_oo.2.le⟩]
      refine mul_pos (hsign q) (Finset.prod_pos fun ℓ _ ↦ abs_pos.mpr (sub_ne_zero.mpr ?_))
      rcases lt_or_ge q ℓ.succ with hlt_q | hle_q
      · have hle_fin : (idx q).succ ≤ (idx ℓ.succ).castSucc := by
          rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          exact Fin.lt_def.mp (idx.strictMono hlt_q)
        exact (lt_of_lt_of_le hmid_oo.2 (hy.monotone hle_fin)).ne
      · have hle_idx : (idx ℓ.succ).castSucc ≤ (idx q).castSucc :=
          Fin.castSucc_le_castSucc_iff.mpr (idx.monotone hle_q)
        exact (lt_of_le_of_lt (hy.monotone hle_idx) hmid_oo.1).ne'
  have hsum_pos : 0 < ∑ i : Fin m, σ i * ∫ t in (y i.castSucc)..(y i.succ), Q.eval t := by
    have hrestrict :
        (∑ i : Fin m, σ i * ∫ t in (y i.castSucc)..(y i.succ), Q.eval t) =
          ∑ i ∈ A, σ i * ∫ t in (y i.castSucc)..(y i.succ), Q.eval t := by
      symm
      refine Finset.sum_subset (Finset.subset_univ A) fun i _ hiA ↦ ?_
      have h0 : σ i = 0 := by
        by_contra hne
        exact hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [h0, zero_mul]
    rw [hrestrict, ← Finset.map_orderEmbOfFin_univ A hr, Finset.sum_map]
    exact Finset.sum_pos (fun q _ ↦ hQ_term_pos q) Finset.univ_nonempty
  linarith [horth Q hQ_deg]

/-- For every `u ∈ OrderedPosChamber m`, `criticalIncrementFDeriv u` is injective. -/
theorem criticalIncrementFDeriv_injective {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) :
    Function.Injective (criticalIncrementFDeriv u) := by
  classical
  change Function.Injective (criticalIncrementFDeriv u).toLinearMap
  refine injective_of_forall_sum_mul_eq_zero (criticalIncrementFDeriv u).toLinearMap fun w hw ↦ ?_
  let y : Fin (m + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) 0 u
  have hy : StrictMono y := strictMono_cons_zero_of_mem_orderedPosChamber hu
  let σ : Fin m → ℝ := fun i ↦ (-1 : ℝ) ^ (m - (i : ℕ) + 1) * w i
  have hL_succ : ∀ j : Fin m,
      ∑ i : Fin m, σ i *
        ∫ t in (y i.castSucc)..(y i.succ), (nodalLagrangePoly y j.succ).eval t = 0 := by
    intro j
    have htest := hw (Pi.single j 1)
    have hrew : (∑ i : Fin m, w i * (criticalIncrementFDeriv u).toLinearMap (Pi.single j 1) i) =
        ∑ i : Fin m, σ i *
          ∫ t in (y i.castSucc)..(y i.succ), (nodalLagrangePoly y j.succ).eval t := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change w i * criticalIncrementFDeriv u (Pi.single j 1) i = _
      rw [criticalIncrementFDeriv_apply,
        Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
          (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
      simp only [Pi.single_eq_same, one_mul, σ, y]
      ring
    rwa [← hrew]
  have hL_zero :
      ∑ i : Fin m, σ i *
        ∫ t in (y i.castSucc)..(y i.succ), (nodalLagrangePoly y 0).eval t = 0 := by
    have hzero_sub : ∀ i : Fin m,
        ∫ t in (y i.castSucc)..(y i.succ), (nodalLagrangePoly y 0).eval t =
          -∑ j : Fin m, ∫ t in (y i.castSucc)..(y i.succ),
            (nodalLagrangePoly y j.succ).eval t := by
      intro i
      have hsum := sum_integral_eval_nodalLagrangePoly_eq_zero y
        ⟨i.castSucc, rfl⟩ ⟨i.succ, rfl⟩
      rw [Fin.sum_univ_succ] at hsum
      linarith
    calc
      ∑ i : Fin m, σ i *
          ∫ t in (y i.castSucc)..(y i.succ), (nodalLagrangePoly y 0).eval t
        = -∑ j : Fin m, ∑ i : Fin m, σ i *
            ∫ t in (y i.castSucc)..(y i.succ), (nodalLagrangePoly y j.succ).eval t := by
            trans ∑ i : Fin m, -(∑ j : Fin m, σ i *
              ∫ t in (y i.castSucc)..(y i.succ), (nodalLagrangePoly y j.succ).eval t)
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hzero_sub i, mul_neg, Finset.mul_sum]
            · rw [Finset.sum_neg_distrib, Finset.sum_comm]
      _ = 0 := by rw [Finset.sum_eq_zero fun j _ ↦ hL_succ j, neg_zero]
  have hL_all : ∀ j : Fin (m + 1),
      ∑ i : Fin m, σ i *
        ∫ t in (y i.castSucc)..(y i.succ), (nodalLagrangePoly y j).eval t = 0 :=
    Fin.cases hL_zero hL_succ
  have horth : ∀ Q : ℝ[X], Q.natDegree ≤ m →
      ∑ i : Fin m, σ i * ∫ t in (y i.castSucc)..(y i.succ), Q.eval t = 0 := by
    intro Q hQ
    obtain ⟨c, rfl⟩ := exists_eq_sum_C_mul_nodalLagrangePoly hy.injective Q hQ
    have hint : ∀ i : Fin m,
        (∫ t in (y i.castSucc)..(y i.succ),
          (∑ j : Fin (m + 1), C (c j) * nodalLagrangePoly y j).eval t) =
        ∑ j : Fin (m + 1), c j *
          ∫ t in (y i.castSucc)..(y i.succ), (nodalLagrangePoly y j).eval t := by
      intro i
      have heval : (fun t ↦ (∑ j : Fin (m + 1), C (c j) * nodalLagrangePoly y j).eval t) =
          fun t ↦ ∑ j : Fin (m + 1), c j * (nodalLagrangePoly y j).eval t := by
        ext t
        simp [eval_finsetSum]
      rw [heval, intervalIntegral.integral_finsetSum (f := fun j t ↦
        c j * (nodalLagrangePoly y j).eval t) fun j _ ↦
        (continuous_const.mul (nodalLagrangePoly y j).continuous).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact intervalIntegral.integral_const_mul _ _
    calc
      ∑ i : Fin m, σ i *
          ∫ t in (y i.castSucc)..(y i.succ),
            (∑ j : Fin (m + 1), C (c j) * nodalLagrangePoly y j).eval t
        = ∑ j : Fin (m + 1), c j *
            ∑ i : Fin m, σ i *
              ∫ t in (y i.castSucc)..(y i.succ), (nodalLagrangePoly y j).eval t := by
            trans ∑ i : Fin m, ∑ j : Fin (m + 1), c j * (σ i *
              ∫ t in (y i.castSucc)..(y i.succ), (nodalLagrangePoly y j).eval t)
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hint i, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hL_all j, mul_zero]
  have hσ_zero : σ = 0 := eq_zero_of_forall_natDegree_le_sum_integral_eq_zero hy horth
  ext i
  have hi : (-1 : ℝ) ^ (m - (i : ℕ) + 1) * w i = 0 := congr_fun hσ_zero i
  have hpow_ne : (-1 : ℝ) ^ (m - (i : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp hi).resolve_left hpow_ne

/-- For every `u ∈ OrderedPosChamber m`, `criticalIncrementFDeriv u` is surjective. -/
theorem criticalIncrementFDeriv_surjective {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) :
    Function.Surjective (criticalIncrementFDeriv u) :=
  (LinearEquiv.ofInjectiveEndo (criticalIncrementFDeriv u).toLinearMap
    (criticalIncrementFDeriv_injective hu)).surjective

/-- For every `u ∈ OrderedPosChamber m`, `criticalIncrementFDeriv u` is bijective. -/
theorem criticalIncrementFDeriv_bijective {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) :
    Function.Bijective (criticalIncrementFDeriv u) :=
  ⟨criticalIncrementFDeriv_injective hu, criticalIncrementFDeriv_surjective hu⟩

/-- Continuous linear equivalence `(Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)` induced by the invertible
Fréchet derivative `criticalIncrementFDeriv u` at `u ∈ OrderedPosChamber m`. -/
noncomputable def criticalIncrementEquiv {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
  (LinearEquiv.ofInjectiveEndo (criticalIncrementFDeriv u).toLinearMap
    (criticalIncrementFDeriv_injective hu)).toContinuousLinearEquiv

theorem criticalIncrementEquiv_def {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) :
    criticalIncrementEquiv hu =
      (LinearEquiv.ofInjectiveEndo (criticalIncrementFDeriv u).toLinearMap
        (criticalIncrementFDeriv_injective hu)).toContinuousLinearEquiv := by
  rfl

@[simp, grind =]
theorem criticalIncrementEquiv_apply {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) (v : Fin m → ℝ) :
    criticalIncrementEquiv hu v = criticalIncrementFDeriv u v := by
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_criticalIncrementEquiv {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) :
    (criticalIncrementEquiv hu : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) = criticalIncrementFDeriv u := by
  ext v i
  rfl

@[simp, grind =]
theorem criticalIncrementFDeriv_symm_apply {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) (w : Fin m → ℝ) :
    criticalIncrementFDeriv u ((criticalIncrementEquiv hu).symm w) = w := by
  exact (criticalIncrementEquiv hu).apply_symm_apply w

@[simp, grind =]
theorem criticalIncrementEquiv_symm_fderiv_apply {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) (v : Fin m → ℝ) :
    (criticalIncrementEquiv hu).symm (criticalIncrementFDeriv u v) = v := by
  exact (criticalIncrementEquiv hu).symm_apply_apply v

/-- By the Inverse Function Theorem, the image `criticalIncrement '' OrderedPosChamber m` is an
open subset of `Fin m → ℝ`. -/
theorem isOpen_image_criticalIncrement_orderedPosChamber (m : ℕ) :
    IsOpen (criticalIncrement '' OrderedPosChamber m) := by
  rw [isOpen_iff_mem_nhds]
  rintro d ⟨u, hu, rfl⟩
  have hstrict : HasStrictFDerivAt criticalIncrement
      (criticalIncrementEquiv hu : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) u := by
    rw [toContinuousLinearMap_criticalIncrementEquiv]
    exact hasStrictFDerivAt_criticalIncrement u
  rw [← hstrict.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map ((isOpen_orderedPosChamber m).mem_nhds hu)

end Nonsingular

/-! ### 3. Concrete positive and boundary-degeneracy witnesses (`m = 1`) -/

section Witnesses

/-- Explicit Jacobian evaluation at `u = ![1] ∈ OrderedPosChamber 1`:
`criticalIncrementFDeriv ![1] ![1] 0 = 3 / 2` (matching `(d/du)(u^3 / 2)|_{u = 1} = 3 / 2`, so
`criticalIncrementFDeriv ![1] ![2 / 3] 0 = 1`). -/
theorem criticalIncrementFDeriv_one_apply_zero (c : ℝ) :
    criticalIncrementFDeriv (![(1 : ℝ)] : Fin 1 → ℝ) (![c] : Fin 1 → ℝ) 0 = (3 / 2) * c := by
  rw [criticalIncrementFDeriv_apply, Fin.sum_univ_one]
  have hL : (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 ![(1 : ℝ)]) (1 : Fin 2)) =
      C 3 * X := by
    refine Polynomial.funext fun t ↦ ?_
    rw [eval_nodalLagrangePoly]
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase, Finset.prod_singleton]
    simp only [Fin.cons_zero, sub_zero, eval_mul, eval_C, eval_X]
    norm_num
  have hint :
      (∫ t in (0 : ℝ)..1,
        (nodalLagrangePoly (Fin.cons (α := fun _ ↦ ℝ) 0 ![(1 : ℝ)]) (1 : Fin 2)).eval t) =
      3 / 2 := by
    rw [hL, ← eval_sub_eval_polyIntegral_eq_integral, polyIntegral_C_mul, polyIntegral_X]
    norm_num
  simp only [Fin.val_zero, Nat.sub_zero, Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
    Fin.cons_one, Matrix.cons_val_zero]
  rw [hint]
  ring

/-- Unit-output witness (`m = 1`): `criticalIncrementFDeriv ![1] ![2 / 3] 0 = 1` and
`criticalIncrementFDeriv ![1] ![1] 0 = 3 / 2`. -/
theorem criticalIncrementFDeriv_one_unit :
    criticalIncrementFDeriv (![(1 : ℝ)] : Fin 1 → ℝ) (![(2 / 3 : ℝ)] : Fin 1 → ℝ) 0 = 1 ∧
      criticalIncrementFDeriv (![(1 : ℝ)] : Fin 1 → ℝ) (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 3 / 2 := by
  rw [criticalIncrementFDeriv_one_apply_zero, criticalIncrementFDeriv_one_apply_zero]
  norm_num

/-- Boundary-degeneracy witness (`m = 1`): at `0 ∉ OrderedPosChamber 1`, `criticalIncrementFDeriv 0`
vanishes identically, showing that `u ∈ OrderedPosChamber m` cannot be dropped in
`criticalIncrementFDeriv_injective`. -/
theorem criticalIncrementFDeriv_zero_eq_zero :
    criticalIncrementFDeriv (0 : Fin 1 → ℝ) = 0 := by
  ext v i
  fin_cases i
  simp [criticalIncrementFDeriv_apply]

/-- Non-injectivity of `criticalIncrementFDeriv 0` on the boundary `0 ∉ OrderedPosChamber 1`. -/
theorem not_injective_criticalIncrementFDeriv_zero :
    ¬ Function.Injective (criticalIncrementFDeriv (0 : Fin 1 → ℝ)) := by
  rw [criticalIncrementFDeriv_zero_eq_zero]
  intro hinj
  have h01 : (0 : Fin 1 → ℝ) = ![(1 : ℝ)] := hinj (by simp)
  have hval := congr_fun h01 0
  norm_num at hval

end Witnesses

end PaperLib.Polynomial
