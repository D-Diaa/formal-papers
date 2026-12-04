module

public import PaperLib.Optimization.NonlinearProgramming.ParametricQuadratic.CriticalRegion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.MetricSpace.Lipschitz

import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Topology.PL.Lipschitz

/-!
# Lipschitz Continuity of Piecewise-Affine Maps and Parametric QP Optimizers

Lipschitz continuity results for piecewise-affine maps (`TauCeti.IsPiecewiseAffineOn`) on convex
domains in real normed spaces, specialized to multiparametric quadratic programming (mpQP) optimal
solution maps (`PaperLib.Optimization.mpqpOptSol`), together with sharp quantitative bounds,
Euclidean coordinate-norm transport, and explicit non-vacuity and convexity-sharpness checks.

1. **Piecewise-affine Lipschitz theorem (explicit supremum bound and existential form)**:
   `PaperLib.Optimization.lipschitzOnWith_of_isPiecewiseAffineOn_pieces` shows that if a map
   `f : E → F` between real normed spaces agrees with continuous affine maps `A i` on a finite
   cover of convex polyhedra `C i` covering a convex set `V`, then `f` is `LipschitzOnWith K f V`
   with the sharp constant `K = Finset.univ.sup fun i ↦ ‖(A i).contLinear‖₊`. As an immediate
   corollary, `PaperLib.Optimization.exists_lipschitzOnWith_of_isPiecewiseAffineOn` yields
   existence of a global Lipschitz constant on `V` without finite-dimensionality or compactness
   assumptions.
2. **Lipschitz continuity of mpQP optimizers (without LICQ)**: combining
   `PaperLib.Optimization.convex_mpqpFeasibleParams` and
   `PaperLib.Optimization.isPiecewiseAffineOn_mpqpOptSol`,
   `PaperLib.Optimization.exists_lipschitzOnWith_mpqpOptSol` establishes global Lipschitz
   continuity of `mpqpOptSol P F c G W S` on `mpqpFeasibleParams G W S` whenever `P.PosDef` and
   `ιq` is finite. Transporting across `WithLp.equiv 2`,
   `PaperLib.Optimization.exists_lipschitzOnWith_mpqpOptSol_euclidean` proves the corresponding
   global Lipschitz bound between `EuclideanSpace ℝ ιx` and `EuclideanSpace ℝ ιz`.
3. **Concrete and sharpness checks**:
   - An internal 1D box-constrained projection check verifies that
     $\min_{0 \le z \le 1} \frac{1}{2} z^2 - x z$ has sharp global Lipschitz constant `1` on
     `Set.univ`.
   - `PaperLib.Optimization.exists_isPiecewiseAffineOn_not_lipschitzOnWith_nonconvex`: convexity
     of `V` is essential; on the nonconvex two-ray union
     `V = {p : Fin 2 → ℝ | 0 < p 0 ∧ (p 1 = 0 ∨ p 1 = p 0)}`, the locally constant map
     `p ↦ if p 1 = 0 then 0 else 1` is piecewise affine and continuous on `V`, yet fails to be
     Lipschitz on `V`.

## Main declarations

- `PaperLib.Optimization.lipschitzOnWith_of_isPiecewiseAffineOn_pieces`: sharp supremum-norm
  Lipschitz bound for a map given by a finite convex-polyhedral piecewise-affine cover of a convex
  set.
- `PaperLib.Optimization.exists_lipschitzOnWith_of_isPiecewiseAffineOn`: global Lipschitz
  continuity for any `TauCeti.IsPiecewiseAffineOn f V` on a convex set `V` in real normed spaces.
- `PaperLib.Optimization.exists_lipschitzOnWith_mpqpOptSol`: global Lipschitz continuity of
  `mpqpOptSol P F c G W S` on `mpqpFeasibleParams G W S` (for `ιx → ℝ` to `ιz → ℝ`).
- `PaperLib.Optimization.exists_lipschitzOnWith_mpqpOptSol_euclidean`: Euclidean-norm
  (`EuclideanSpace`) global Lipschitz continuity of the mpQP optimizer.
- `PaperLib.Optimization.exists_isPiecewiseAffineOn_not_lipschitzOnWith_nonconvex`: counterexample
  showing that convexity cannot be dropped from `exists_lipschitzOnWith_of_isPiecewiseAffineOn`.

## References

- R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer, 1998, DOI `10.1007/978-3-642-02431-3`.
- F. Borrelli, A. Bemporad, M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, DOI `10.1017/9781139061759`.
- A. Bemporad, M. Morari, V. Dua, E. N. Pistikopoulos, *The explicit linear quadratic regulator for
  constrained systems*, Automatica **38** (2002), no. 1, 3–20,
  DOI `10.1016/S0005-1098(01)00174-1`.
- W. W. Hager, *Lipschitz continuity for constrained processes*, SIAM Journal on Control and
  Optimization **17** (1979), no. 3, 321–338, DOI `10.1137/0317026`.
-/

public section

open Matrix Set
open scoped NNReal

namespace PaperLib.Optimization

section PiecewiseAffine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Sharp Lipschitz bound for piecewise-affine maps on convex sets**: if `f : E → F` agrees with
continuous affine maps `A i` on a finite family of convex polyhedra `C i` covering a convex set
`V`, then `f` is `LipschitzOnWith K f V` with `K = Finset.univ.sup fun i ↦ ‖(A i).contLinear‖₊`. -/
theorem lipschitzOnWith_of_isPiecewiseAffineOn_pieces {n : ℕ} {f : E → F} {V : Set E}
    (hconv : Convex ℝ V) (C : Fin n → Set E) (A : Fin n → (E →ᴬ[ℝ] F))
    (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i)) (hcov : V ⊆ ⋃ i, C i)
    (heq : ∀ i, Set.EqOn f (A i) (V ∩ C i)) :
    LipschitzOnWith (Finset.univ.sup fun i : Fin n ↦ ‖(A i).contLinear‖₊) f V := by
  refine hconv.lipschitzOnWith_of_finite_closed_cover C (fun i ↦ (hC i).isClosed) hcov
    fun i ↦ ?_
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [heq i hx, heq i hy, dist_eq_norm, dist_eq_norm, ← vsub_eq_sub (A i x) (A i y),
    ← (A i).contLinear_apply_vsub, vsub_eq_sub]
  refine ((A i).contLinear.le_opNorm (x - y)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Finset.le_sup (f := fun j : Fin n ↦ ‖(A j).contLinear‖₊) (Finset.mem_univ i))
    (norm_nonneg _)

/-- **Global Lipschitz continuity of piecewise-affine maps**: every map `f : E → F` between real
normed spaces that is piecewise affine (`TauCeti.IsPiecewiseAffineOn`) on a convex set `V` is
globally Lipschitz on `V`. No finite-dimensionality or compactness assumption is needed. -/
theorem exists_lipschitzOnWith_of_isPiecewiseAffineOn {f : E → F} {V : Set E}
    (hconv : Convex ℝ V) (hpwa : TauCeti.IsPiecewiseAffineOn f V) :
    ∃ K : ℝ≥0, LipschitzOnWith K f V :=
  hpwa.exists_lipschitzOnWith hconv

end PiecewiseAffine

section MPQPLipschitz

variable {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx] [Finite ιq]

/-- **Global Lipschitz continuity of the mpQP optimizer (without LICQ)**: whenever `P` is positive
definite and the inequality constraint index `ιq` is finite, `mpqpOptSol P F c G W S` is
globally Lipschitz on `mpqpFeasibleParams G W S`. -/
theorem exists_lipschitzOnWith_mpqpOptSol
    {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (mpqpOptSol P F c G W S) (mpqpFeasibleParams G W S) :=
  exists_lipschitzOnWith_of_isPiecewiseAffineOn (convex_mpqpFeasibleParams G W S)
    (isPiecewiseAffineOn_mpqpOptSol hP F c G W S)

/-- **Euclidean-norm Lipschitz continuity of the mpQP optimizer**: transporting
`mpqpOptSol P F c G W S` across `WithLp.equiv 2` yields a globally Lipschitz map from
`(WithLp.equiv 2 (ιx → ℝ)) ⁻¹' mpqpFeasibleParams G W S ⊆ EuclideanSpace ℝ ιx` into
`EuclideanSpace ℝ ιz`. -/
theorem exists_lipschitzOnWith_mpqpOptSol_euclidean
    {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K
        ((WithLp.equiv 2 (ιz → ℝ)).symm ∘ mpqpOptSol P F c G W S ∘ WithLp.equiv 2 (ιx → ℝ))
        ((WithLp.equiv 2 (ιx → ℝ)) ⁻¹' mpqpFeasibleParams G W S) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_mpqpOptSol hP F c G W S
  let ex : EuclideanSpace ℝ ιx ≃L[ℝ] (ιx → ℝ) := EuclideanSpace.equiv ιx ℝ
  let ez : EuclideanSpace ℝ ιz ≃L[ℝ] (ιz → ℝ) := EuclideanSpace.equiv ιz ℝ
  have hex : LipschitzOnWith ‖(ex : EuclideanSpace ℝ ιx →L[ℝ] (ιx → ℝ))‖₊
      (WithLp.equiv 2 (ιx → ℝ))
      ((WithLp.equiv 2 (ιx → ℝ)) ⁻¹' mpqpFeasibleParams G W S) :=
    (ex.lipschitzWith).lipschitzOnWith
  have hez : LipschitzOnWith ‖(ez.symm : (ιz → ℝ) →L[ℝ] EuclideanSpace ℝ ιz)‖₊
      (WithLp.equiv 2 (ιz → ℝ)).symm Set.univ :=
    (ez.symm.lipschitzWith).lipschitzOnWith
  have h1 : LipschitzOnWith (K * ‖(ex : EuclideanSpace ℝ ιx →L[ℝ] (ιx → ℝ))‖₊)
      (mpqpOptSol P F c G W S ∘ WithLp.equiv 2 (ιx → ℝ))
      ((WithLp.equiv 2 (ιx → ℝ)) ⁻¹' mpqpFeasibleParams G W S) :=
    hK.comp hex (Set.mapsTo_preimage _ _)
  have h2 := hez.comp h1 (Set.mapsTo_univ _ _)
  exact ⟨‖(ez.symm : (ιz → ℝ) →L[ℝ] EuclideanSpace ℝ ιz)‖₊ *
      (K * ‖(ex : EuclideanSpace ℝ ιx →L[ℝ] (ιx → ℝ))‖₊), h2⟩

end MPQPLipschitz

section Witnesses

private lemma posDef_one_fin1_lip : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  have hquad : star x ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) = (x 0) ^ 2 := by
    simp [dotProduct, sq]
  rw [hquad]
  exact sq_pos_of_ne_zero hx0

private lemma mpqpOptSol_box1D_lip (x : Fin 1 → ℝ) :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Matrix (Fin 1) (Fin 1) ℝ := -1
    let c : Fin 1 → ℝ := 0
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 1
    let W : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 1
    let S : Matrix (Fin 2) (Fin 1) ℝ := 0
    mpqpOptSol P F c G W S x = fun _ ↦ min (max (x 0) 0) 1 := by
  intro P F c G W S
  let zStar : Fin 1 → ℝ := fun _ ↦ min (max (x 0) 0) 1
  have hfeas_iff : ∀ u : Fin 1 → ℝ, IsMPQPFeasible G W S x u ↔ 0 ≤ u 0 ∧ u 0 ≤ 1 := by
    intro u
    rw [isMPQPFeasible_iff]
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp only [G, W, S, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.zero_apply,
        zero_mul, add_zero, ↓reduceIte, neg_mul, one_mul] at h0
      simp only [G, W, S, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.zero_apply,
        zero_mul, add_zero, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, one_mul] at h1
      exact ⟨by linarith, h1⟩
    · rintro ⟨hu0, hu1⟩ i
      fin_cases i
      · simp only [G, W, S, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Fin.zero_eta,
          Matrix.zero_apply, zero_mul, add_zero, ↓reduceIte, neg_mul, one_mul]
        linarith
      · simp only [G, W, S, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Fin.mk_one,
          Matrix.zero_apply, zero_mul, add_zero, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
          one_mul]
        exact hu1
  have hz_opt : IsMPQPOpt P F c (0 : Matrix (Fin 1) (Fin 1) ℝ) G W S x zStar := by
    refine isMPQPOpt_iff.mpr ⟨(hfeas_iff zStar).mpr
        ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩,
      fun w hw ↦ ?_⟩
    obtain ⟨hw0, hw1⟩ := (hfeas_iff w).mp hw
    have hobj_z : mpqpObj P F c 0 x zStar = (1 / 2 : ℝ) * (zStar 0) ^ 2 - x 0 * zStar 0 := by
      simp [mpqpObj_def, P, F, c, dotProduct, mulVec]; ring
    have hobj_w : mpqpObj P F c 0 x w = (1 / 2 : ℝ) * (w 0) ^ 2 - x 0 * w 0 := by
      simp [mpqpObj_def, P, F, c, dotProduct, mulVec]; ring
    rw [hobj_z, hobj_w]
    have hvi : 0 ≤ (zStar 0 - x 0) * (w 0 - zStar 0) := by
      dsimp only [zStar]
      rcases le_total (x 0) 0 with hx0 | hx0
      · rw [max_eq_right hx0, min_eq_left zero_le_one]; nlinarith
      · rcases le_total (x 0) 1 with hx1 | hx1
        · rw [max_eq_left hx0, min_eq_left hx1]; ring_nf; exact le_rfl
        · rw [max_eq_left hx0, min_eq_right hx1]; nlinarith
    nlinarith [sq_nonneg (w 0 - zStar 0)]
  exact mpqpOptSol_eq_of_isMPQPOpt posDef_one_fin1_lip hz_opt

/-- **Concrete mpQP Lipschitz witness**: the 1D box-constrained projection
$\min_{0 \le z \le 1} \frac{1}{2} z^2 - x z$ on `Fin 1 → ℝ` is `1`-Lipschitz on `Set.univ`. -/
private theorem lipschitzOnWith_mpqpOptSol_box1D_witness :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Matrix (Fin 1) (Fin 1) ℝ := -1
    let c : Fin 1 → ℝ := 0
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 1
    let W : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 1
    let S : Matrix (Fin 2) (Fin 1) ℝ := 0
    LipschitzOnWith 1 (mpqpOptSol P F c G W S) Set.univ := by
  intro P F c G W S
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [mpqpOptSol_box1D_lip x, mpqpOptSol_box1D_lip y]
  simp only [NNReal.coe_one, one_mul, dist_pi_le_iff (dist_nonneg)]
  intro i
  fin_cases i
  rw [Real.dist_eq]
  have hle : |min (max (x 0) 0) 1 - min (max (y 0) 0) 1| ≤ |x 0 - y 0| := by
    have hmono : ∀ a b : ℝ, a ≤ b → min (max a 0) 1 - min (max b 0) 1 ≤ 0 := fun a b hab ↦
      sub_nonpos.mpr (min_le_min_right 1 (max_le_max_right 0 hab))
    have hdiff : ∀ a b : ℝ, b ≤ a → min (max a 0) 1 - min (max b 0) 1 ≤ a - b := fun a b hba ↦ by
      rcases le_total a 0 with ha0 | ha0
      · have hb0 : b ≤ 0 := hba.trans ha0
        simp [max_eq_right ha0, max_eq_right hb0]; linarith
      · rcases le_total b 0 with hb0 | hb0
        · simp only [max_eq_left ha0, max_eq_right hb0, min_eq_left zero_le_one, sub_zero]
          exact (min_le_left _ _).trans (by linarith)
        · rw [max_eq_left ha0, max_eq_left hb0]
          rcases le_total a 1 with ha1 | ha1
          · have hb1 : b ≤ 1 := hba.trans ha1
            rw [min_eq_left ha1, min_eq_left hb1]
          · rw [min_eq_right ha1]
            rcases le_total b 1 with hb1 | hb1
            · rw [min_eq_left hb1]; linarith
            · rw [min_eq_right hb1]; linarith
    rw [abs_sub_le_iff]
    constructor
    · rcases le_total (x 0) (y 0) with hxy | hyx
      · exact (hmono _ _ hxy).trans (abs_nonneg _)
      · exact (hdiff _ _ hyx).trans (le_abs_self _)
    · rcases le_total (y 0) (x 0) with hyx | hxy
      · exact (hmono _ _ hyx).trans (abs_nonneg _)
      · rw [abs_sub_comm]
        exact (hdiff _ _ hxy).trans (le_abs_self _)
  exact hle.trans (by simpa only [Real.dist_eq] using dist_le_pi_dist x y 0)

/-- **Convexity-sharpness witness**: there exist a nonconvex set `V ⊆ (Fin 2 → ℝ)` and a map
`f : (Fin 2 → ℝ) → ℝ` such that `TauCeti.IsPiecewiseAffineOn f V` (and hence `ContinuousOn f V`),
yet `f` is not Lipschitz on `V`. -/
theorem exists_isPiecewiseAffineOn_not_lipschitzOnWith_nonconvex :
    ∃ (V : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ),
      ¬ Convex ℝ V ∧
      TauCeti.IsPiecewiseAffineOn f V ∧
      ContinuousOn f V ∧
      ¬ ∃ K : ℝ≥0, LipschitzOnWith K f V := by
  let V : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ (p 1 = 0 ∨ p 1 = p 0)}
  let f : (Fin 2 → ℝ) → ℝ := fun p ↦ if p 1 = 0 then 0 else 1
  let g0 : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj 1).toContinuousAffineMap
  let l1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
      (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let g1 : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ := l1.toContinuousAffineMap
  let C0 : Set (Fin 2 → ℝ) := {p | g0 p ≤ 0}
  let C1 : Set (Fin 2 → ℝ) := {p | g1 p ≤ 0}
  let A0 : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (Fin 2 → ℝ) 0
  let A1 : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (Fin 2 → ℝ) 1
  have hpwa : TauCeti.IsPiecewiseAffineOn f V := by
    refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Bool)
      (C := fun b ↦ cond b C0 C1) (A := fun b ↦ cond b A0 A1) ?_ ?_ ?_
    · rintro (_ | _)
      · exact TauCeti.isConvexPolyhedron_setOf_le g1
      · exact TauCeti.isConvexPolyhedron_setOf_le g0
    · intro p hp
      rcases hp.2 with hp1 | hp1
      · exact Set.mem_iUnion.mpr ⟨true, show g0 p ≤ 0 by simp [g0, hp1]⟩
      · exact Set.mem_iUnion.mpr ⟨false, show g1 p ≤ 0 by
          simp [g1, l1, hp1]; linarith [hp.1]⟩
    · rintro (_ | _) p ⟨hpV, hpC⟩
      · have hp1 : p 1 ≠ 0 := by
          have hpg1 : p 0 - 2 * p 1 ≤ 0 := by simpa [C1, g1, l1] using hpC
          intro h0
          rw [h0] at hpg1
          linarith [hpV.1]
        simp [f, A1, hp1]
      · have hp1 : p 1 = 0 := by
          have hp0ge : p 1 ≤ 0 := by simpa [C0, g0] using hpC
          rcases hpV.2 with h0 | h0
          · exact h0
          · linarith [hpV.1]
        simp [f, A0, hp1]
  have hnonconv : ¬ Convex ℝ V := by
    intro hconv
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let y : Fin 2 → ℝ := fun _ ↦ 1
    have hx : x ∈ V := ⟨by norm_num [x], Or.inl (by simp [x])⟩
    have hy : y ∈ V := ⟨by norm_num [y], Or.inr rfl⟩
    have hmid := hconv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hm0 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 = 1 := by simp [x, y]; norm_num
    have hm1 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 1 = 1 / 2 := by simp [x, y]
    rcases hmid.2 with h0 | h1
    · rw [hm1] at h0; norm_num at h0
    · rw [hm0, hm1] at h1; norm_num at h1
  have hnotlip : ¬ ∃ K : ℝ≥0, LipschitzOnWith K f V := by
    rintro ⟨K, hK⟩
    let δ : ℝ := 1 / (2 * ((K : ℝ) + 1))
    have hδpos : 0 < δ := by positivity
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then δ else 0
    let y : Fin 2 → ℝ := fun _ ↦ δ
    have hx : x ∈ V := ⟨by simpa [x] using hδpos, Or.inl (by simp [x])⟩
    have hy : y ∈ V := ⟨hδpos, Or.inr rfl⟩
    have hdist_f : dist (f x) (f y) = 1 := by
      have hx1 : f x = 0 := by simp [f, x]
      have hy1 : f y = 1 := by simp [f, y, hδpos.ne']
      rw [hx1, hy1, Real.dist_eq, zero_sub, abs_neg, abs_one]
    have hdist_xy : dist x y ≤ δ := by
      rw [dist_pi_le_iff hδpos.le]
      intro i
      fin_cases i
      · simp [x, y, hδpos.le]
      · simp [x, y, Real.dist_eq, abs_of_pos hδpos]
    have hbound := hK.dist_le_mul x hx y hy
    rw [hdist_f] at hbound
    have hle_mul : (K : ℝ) * dist x y ≤ (K : ℝ) * δ :=
      mul_le_mul_of_nonneg_left hdist_xy K.coe_nonneg
    have hlt : (K : ℝ) * δ < 1 := by
      dsimp only [δ]
      have hpos : 0 < (K : ℝ) + 1 := by positivity
      calc (K : ℝ) * (1 / (2 * ((K : ℝ) + 1)))
          = (K : ℝ) / (2 * ((K : ℝ) + 1)) := by ring
        _ < ((K : ℝ) + 1) / (2 * ((K : ℝ) + 1)) :=
            div_lt_div_of_pos_right (lt_add_one _) (by positivity)
        _ = 1 / 2 := by field_simp [hpos.ne']
        _ < 1 := by norm_num
    linarith
  exact ⟨V, f, hnonconv, hpwa, hpwa.continuousOn, hnotlip⟩

end Witnesses

end PaperLib.Optimization
