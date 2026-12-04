module

public import PaperLib.NumericalAnalysis.Approximation.LowerGrid.Basic

/-!
# Multivariate Shifted-Box Interpolation and Gasca–Lebrón Aitken–Neville Recursion

This module develops multivariate Lagrange polynomial interpolation on shifted Cartesian grid
stencils in `ℝ^d` and the Gasca–Lebrón tensor-product Aitken–Neville recursion on
`MvPolynomial (Fin d) ℝ`, building on `LowerGrid.boxInterpPoly`, `LowerGrid.polySpace`, and
`LowerGrid.boxFinset`.

## Main declarations

* `PaperLib.LowerGrid.stencilBoxPoly`: shifted `(l + 1)^d` Cartesian box Lagrange interpolation
  polynomial in `MvPolynomial (Fin d) ℝ`, together with nodal evaluation
  (`PaperLib.LowerGrid.stencilBoxPoly_eval_node`,
  `PaperLib.LowerGrid.stencilBoxPoly_eval_node_of_injective`), unisolvency
  (`PaperLib.LowerGrid.stencilBoxPoly_unique`), polynomial and constant reproduction
  (`PaperLib.LowerGrid.stencilBoxPoly_eq_self`, `PaperLib.LowerGrid.stencilBoxPoly_const`),
  linearity (`PaperLib.LowerGrid.stencilBoxPoly_add`, `PaperLib.LowerGrid.stencilBoxPoly_sub`,
  `PaperLib.LowerGrid.stencilBoxPoly_smul`, `PaperLib.LowerGrid.stencilBoxPoly_finset_sum`),
  index shifting (`PaperLib.LowerGrid.stencilBoxPoly_shift`), separable product factorization
  (`PaperLib.LowerGrid.eval_stencilBoxPoly_prod`), and the univariate bridge
  (`PaperLib.LowerGrid.eval_stencilBoxPoly_finOne`).
* `PaperLib.LowerGrid.mvNevilleCoordWeight` and `PaperLib.LowerGrid.mvNevilleWeight`: univariate
  and tensor-product Gasca–Lebrón Aitken–Neville linear weights, partition of unity
  (`PaperLib.LowerGrid.sum_mvNevilleCoordWeight_eq_one`,
  `PaperLib.LowerGrid.sum_mvNevilleWeight_eq_one`), strict `(0, 1)` interior bounds
  (`PaperLib.LowerGrid.mvNevilleWeight_pos`, `PaperLib.LowerGrid.mvNevilleWeight_lt_one`,
  `PaperLib.LowerGrid.mvNevilleWeight_mem_Ioo`), and explicit bivariate four-corner formulas
  (`PaperLib.LowerGrid.mvNevilleWeight_finTwo`,
  `PaperLib.LowerGrid.sum_mvNevilleWeight_finTwo_mul`).
* `PaperLib.LowerGrid.eval_stencilBoxPoly_succ`,
  `PaperLib.LowerGrid.eval_stencilBoxPoly_succ_of_injective`, and
  `PaperLib.LowerGrid.eval_stencilBoxPoly_succ_finTwo`: the Gasca–Lebrón multivariate
  Aitken–Neville recursion expressing a level-`(l + 1)` shifted-box interpolant as a
  `2^d`-corner weighted combination of level-`l` shifted-box interpolants.
* `PaperLib.LowerGrid.mvNevilleUp` and `PaperLib.LowerGrid.mvNevilleUp_stencilBoxPoly_eq`: iterated
  `s`-step multivariate linear Aitken–Neville evaluation from degree level `r` up to `r + s`.
* `PaperLib.LowerGrid.eval_stencilBoxPoly_optimal_weights` and
  `PaperLib.LowerGrid.eval_stencilBoxPoly_optimal_weights_shift`: lifting of univariate
  degree-`(2r - 1)` optimal linear weights to `d`-dimensional tensor-product optimal weights for
  arbitrary multivariate functions `f : (Fin d → ℝ) → ℝ`.

## References

* M. Gasca and A. López-Carmona, *A general recurrence interpolation formula and its applications
  to multivariate interpolation*, J. Approx. Theory **34** (1982), 361–374,
  `doi:10.1016/0021-9045(82)90078-8`.
* M. Gasca and E. Lebrón, *A Note on Recurrence Interpolation Formulae for Certain Sets of Points
  in Rk*, International Series of Numerical Mathematics, Birkhäuser, 1983, pp. 77–85,
  `doi:10.1007/978-3-0348-6743-6_6`.
* M. Gasca and E. Lebrón, *On Aitken-Neville Formulae for Multivariate Interpolation*,
  North-Holland Mathematics Studies, Elsevier, 1987, pp. 133–140,
  `doi:10.1016/s0304-0208(08)71725-0`.
* Mariano Gasca and Thomas Sauer, *Polynomial interpolation in several variables*, Adv. Comput.
  Math. **12** (2000), 377–410, `doi:10.1023/a:1018981505752`.
* Jesús Carnicer, Mariano Gasca, and Tomas Sauer, *Aitken–Neville sets, principal lattices and
  divided differences*, J. Approx. Theory **156** (2008), 154–172,
  `doi:10.1016/j.jat.2008.04.019`.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, Texts in Applied Mathematics,
  Springer, 2002, `doi:10.1007/978-0-387-21738-3`.
* Alfio Quarteroni, Riccardo Sacco, and Fausto Saleri, *Numerical Mathematics*, Texts in Applied
  Mathematics, Springer, 2006, `doi:10.1007/b98885`.
-/

public section

open scoped Polynomial

namespace PaperLib.LowerGrid

open _root_.LowerGrid

/-! ### 1. Shifted Cartesian box interpolation (`stencilBoxPoly`) -/

/-- The tensor-product Lagrange interpolation polynomial in `MvPolynomial (Fin d) ℝ` for `f` on the
shifted `(l + 1)^d` Cartesian grid box `∏ i, {x i (j i), ..., x i (j i + l)}`. -/
noncomputable def stencilBoxPoly {d : ℕ} (x : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → ℕ) (l : ℕ) : MvPolynomial (Fin d) ℝ :=
  boxInterpPoly (fun i m ↦ x i (j i + m)) (fun _ ↦ l + 1) f

/-- Definitional unfolding of `PaperLib.LowerGrid.stencilBoxPoly` in terms of
`LowerGrid.boxInterpPoly`. -/
theorem stencilBoxPoly_def {d : ℕ} (x : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → ℕ) (l : ℕ) :
    stencilBoxPoly x f j l =
      boxInterpPoly (fun i m ↦ x i (j i + m)) (fun _ ↦ l + 1) f := by
  rfl

/-- Pointwise evaluation of `PaperLib.LowerGrid.stencilBoxPoly` as a tensor-product Lagrange sum. -/
@[simp, grind =]
theorem eval_stencilBoxPoly {d : ℕ} (x : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → ℕ) (l : ℕ) (y : Fin d → ℝ) :
    MvPolynomial.eval y (stencilBoxPoly x f j l) =
      ∑ k : Fin d → Fin (l + 1),
        f (fun i ↦ x i (j i + k i)) *
          ∏ i : Fin d,
            (univariateLagrangeBasis (fun m ↦ x i (j i + m)) (l + 1) (k i)).eval (y i) := by
  simp [stencilBoxPoly_def]

/-- `stencilBoxPoly x f j l` depends on `f` only through its values at the `(l + 1)^d` shifted
stencil nodes `fun i ↦ x i (j i + k i)`. -/
theorem stencilBoxPoly_congr {d : ℕ} (x : Fin d → ℕ → ℝ) {f g : (Fin d → ℝ) → ℝ}
    {j : Fin d → ℕ} {l : ℕ}
    (hfg : ∀ k : Fin d → Fin (l + 1), f (fun i ↦ x i (j i + k i)) = g (fun i ↦ x i (j i + k i))) :
    stencilBoxPoly x f j l = stencilBoxPoly x g j l := by
  rw [stencilBoxPoly_def, stencilBoxPoly_def, boxInterpPoly_def, boxInterpPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hfg k]

/-- `stencilBoxPoly x f j l` lies in `polySpace (boxFinset (fun _ ↦ l + 1))` of coordinatewise
degree at most `l`. -/
theorem stencilBoxPoly_mem_polySpace {d : ℕ} (x : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → ℕ) (l : ℕ) :
    stencilBoxPoly x f j l ∈ polySpace (boxFinset (fun _ ↦ l + 1)) := by
  rw [stencilBoxPoly_def]
  exact boxInterpPoly_mem_polySpace _ _ _

private lemma exists_injective_shift_ext {d : ℕ} {x : Fin d → ℕ → ℝ} {j : Fin d → ℕ} {l : ℕ}
    (hx : ∀ i, Set.InjOn (x i) (Set.Icc (j i) (j i + l))) :
    ∃ p : Fin d → ℕ → ℝ,
      (∀ i, Function.Injective (p i)) ∧
      (∀ i m, m ≤ l → p i m = x i (j i + m)) ∧
      ∀ f, stencilBoxPoly x f j l = boxInterpPoly p (fun _ ↦ l + 1) f := by
  let S : Fin d → Finset ℝ := fun i ↦ (Finset.range (l + 1)).image (fun m ↦ x i (j i + m))
  have hS : ∀ i, (S i).Nonempty := fun i ↦
    ⟨x i (j i + 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ l))⟩
  let M : Fin d → ℝ := fun i ↦ (S i).max' (hS i)
  let p : Fin d → ℕ → ℝ := fun i m ↦ if m ≤ l then x i (j i + m) else M i + (m : ℝ)
  have hp_le : ∀ i m, m ≤ l → p i m ≤ M i := fun i m hm ↦ by
    simp only [p, hm, ↓reduceIte]
    exact Finset.le_max' (S i) _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  have hp_gt : ∀ i m, ¬ m ≤ l → M i < p i m := fun i m hm ↦ by
    simp only [p, hm, ↓reduceIte]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hp_inj : ∀ i, Function.Injective (p i) := fun i a b hab ↦ by
    by_cases ha : a ≤ l <;> by_cases hb : b ≤ l
    · simp only [p, ha, hb, ↓reduceIte] at hab
      have hja : j i + a ∈ Set.Icc (j i) (j i + l) := ⟨by omega, by omega⟩
      have hjb : j i + b ∈ Set.Icc (j i) (j i + l) := ⟨by omega, by omega⟩
      exact Nat.add_left_cancel (hx i hja hjb hab)
    · linarith [hp_le i a ha, hp_gt i b hb]
    · linarith [hp_gt i a ha, hp_le i b hb]
    · simp only [p, ha, hb, ↓reduceIte] at hab
      have hab' : (a : ℝ) = (b : ℝ) := by linarith
      exact Nat.cast_injective hab'
  refine ⟨p, hp_inj, fun i m hm ↦ by simp [p, hm], fun f ↦ ?_⟩
  rw [stencilBoxPoly_def, boxInterpPoly_def, boxInterpPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_le : ∀ i, (k i : ℕ) ≤ l := fun i ↦ Nat.lt_succ_iff.mp (k i).isLt
  have hfun : (fun i ↦ x i (j i + k i)) = (fun i ↦ p i (k i)) :=
    funext fun i ↦ by simp [p, hk_le i]
  have hbasis : tensorLagrangeBasis (fun i m ↦ x i (j i + m)) (fun _ ↦ l + 1) k =
      tensorLagrangeBasis p (fun _ ↦ l + 1) k := by
    rw [tensorLagrangeBasis_def, tensorLagrangeBasis_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [univariateLagrangeBasis_def, univariateLagrangeBasis_def]
    have hv : (fun r : Fin (l + 1) ↦ x i (j i + r)) = (fun r : Fin (l + 1) ↦ p i r) :=
      funext fun r ↦ by simp [p, Nat.lt_succ_iff.mp r.isLt]
    rw [hv]
  rw [hfun, hbasis]

/-- Nodal interpolation property of `PaperLib.LowerGrid.stencilBoxPoly` under coordinatewise
injectivity on `Set.Icc (j i) (j i + l)`. -/
theorem stencilBoxPoly_eval_node {d : ℕ} {x : Fin d → ℕ → ℝ} {j : Fin d → ℕ} {l : ℕ}
    (hx : ∀ i, Set.InjOn (x i) (Set.Icc (j i) (j i + l)))
    (f : (Fin d → ℝ) → ℝ) (m : Fin d → Fin (l + 1)) :
    MvPolynomial.eval (fun i ↦ x i (j i + m i)) (stencilBoxPoly x f j l) =
      f (fun i ↦ x i (j i + m i)) := by
  obtain ⟨p, hp_inj, hp_eq, hpoly⟩ := exists_injective_shift_ext hx
  have hm_eq : (fun i ↦ x i (j i + m i)) = (fun i ↦ p i (m i)) :=
    funext fun i ↦ (hp_eq i (m i) (Nat.lt_succ_iff.mp (m i).isLt)).symm
  rw [hpoly f, hm_eq]
  exact boxInterpPoly_eval_node hp_inj f (mem_boxFinset.mpr fun i ↦ (m i).isLt)

/-- Nodal interpolation property of `PaperLib.LowerGrid.stencilBoxPoly` when each coordinate
sequence `x i` is globally injective. -/
theorem stencilBoxPoly_eval_node_of_injective {d : ℕ} {x : Fin d → ℕ → ℝ}
    (hx : ∀ i, Function.Injective (x i)) (f : (Fin d → ℝ) → ℝ) (j : Fin d → ℕ) {l : ℕ}
    (m : Fin d → Fin (l + 1)) :
    MvPolynomial.eval (fun i ↦ x i (j i + m i)) (stencilBoxPoly x f j l) =
      f (fun i ↦ x i (j i + m i)) :=
  stencilBoxPoly_eval_node (fun i ↦ (hx i).injOn) f m

/-- Unisolvency on a shifted Cartesian box: `stencilBoxPoly x f j l` is the unique polynomial in
`polySpace (boxFinset (fun _ ↦ l + 1))` interpolating `f` at all `(l + 1)^d` stencil nodes. -/
theorem stencilBoxPoly_unique {d : ℕ} {x : Fin d → ℕ → ℝ} {j : Fin d → ℕ} {l : ℕ}
    (hx : ∀ i, Set.InjOn (x i) (Set.Icc (j i) (j i + l))) {f : (Fin d → ℝ) → ℝ}
    {q : MvPolynomial (Fin d) ℝ} (hq : q ∈ polySpace (boxFinset (fun _ ↦ l + 1)))
    (hinterp : ∀ m : Fin d → Fin (l + 1),
      MvPolynomial.eval (fun i ↦ x i (j i + m i)) q = f (fun i ↦ x i (j i + m i))) :
    q = stencilBoxPoly x f j l := by
  obtain ⟨p, hp_inj, hp_eq, hpoly⟩ := exists_injective_shift_ext hx
  rw [hpoly f, ← sum_boxFinset_deltaInterpPoly, ← lowerInterpPoly_def]
  refine lowerInterpPoly_unique hp_inj (isLowerFinset_boxFinset _) hq fun ν hν ↦ ?_
  let m : Fin d → Fin (l + 1) := fun i ↦ ⟨ν i, mem_boxFinset.mp hν i⟩
  have hν_eq : (fun i ↦ p i (ν i)) = (fun i ↦ x i (j i + m i)) :=
    funext fun i ↦ hp_eq i (ν i) (Nat.lt_succ_iff.mp (mem_boxFinset.mp hν i))
  rw [hν_eq]
  exact hinterp m

/-- Polynomial reproduction: under coordinatewise injectivity on `Set.Icc (j i) (j i + l)`,
`stencilBoxPoly` reproduces every polynomial `q ∈ polySpace (boxFinset (fun _ ↦ l + 1))`. -/
theorem stencilBoxPoly_eq_self {d : ℕ} {x : Fin d → ℕ → ℝ} {j : Fin d → ℕ} {l : ℕ}
    (hx : ∀ i, Set.InjOn (x i) (Set.Icc (j i) (j i + l))) {q : MvPolynomial (Fin d) ℝ}
    (hq : q ∈ polySpace (boxFinset (fun _ ↦ l + 1))) :
    stencilBoxPoly x (fun z ↦ MvPolynomial.eval z q) j l = q :=
  (stencilBoxPoly_unique hx hq fun _ ↦ rfl).symm

/-- Polynomial reproduction for `PaperLib.LowerGrid.stencilBoxPoly` under global coordinatewise
injectivity. -/
theorem stencilBoxPoly_eq_self_of_injective {d : ℕ} {x : Fin d → ℕ → ℝ}
    (hx : ∀ i, Function.Injective (x i)) (j : Fin d → ℕ) {l : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q ∈ polySpace (boxFinset (fun _ ↦ l + 1))) :
    stencilBoxPoly x (fun z ↦ MvPolynomial.eval z q) j l = q :=
  stencilBoxPoly_eq_self (fun i ↦ (hx i).injOn) hq

/-- Constant reproduction: under coordinatewise injectivity on `Set.Icc (j i) (j i + l)`,
`stencilBoxPoly` reproduces every constant function `fun _ ↦ c`. -/
theorem stencilBoxPoly_const {d : ℕ} {x : Fin d → ℕ → ℝ} {j : Fin d → ℕ} {l : ℕ}
    (hx : ∀ i, Set.InjOn (x i) (Set.Icc (j i) (j i + l))) (c : ℝ) :
    stencilBoxPoly x (fun _ ↦ c) j l = MvPolynomial.C c := by
  have hc_mem : (MvPolynomial.C c : MvPolynomial (Fin d) ℝ) ∈
      polySpace (boxFinset (fun _ ↦ l + 1)) := by
    rw [mem_polySpace]
    intro m hm
    have hm0 : m = 0 := by
      by_contra hne
      exact MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_C, Ne.symm hne])
    subst hm0
    exact mem_boxFinset.mpr fun _ ↦ Nat.zero_lt_succ l
  simpa using stencilBoxPoly_eq_self hx hc_mem

/-- Constant reproduction for `PaperLib.LowerGrid.stencilBoxPoly` under global coordinatewise
injectivity. -/
theorem stencilBoxPoly_const_of_injective {d : ℕ} {x : Fin d → ℕ → ℝ}
    (hx : ∀ i, Function.Injective (x i)) (j : Fin d → ℕ) (l : ℕ) (c : ℝ) :
    stencilBoxPoly x (fun _ ↦ c) j l = MvPolynomial.C c :=
  stencilBoxPoly_const (fun i ↦ (hx i).injOn) c

/-- At level `l = 0`, `stencilBoxPoly` is unconditionally the constant polynomial with value
`f (fun i ↦ x i (j i))`. -/
@[simp, grind =]
theorem stencilBoxPoly_zero {d : ℕ} (x : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) (j : Fin d → ℕ) :
    stencilBoxPoly x f j 0 = MvPolynomial.C (f (fun i ↦ x i (j i))) := by
  have hcongr : stencilBoxPoly x f j 0 = stencilBoxPoly x (fun _ ↦ f (fun i ↦ x i (j i))) j 0 :=
    stencilBoxPoly_congr x fun k ↦ by
      congr 1; funext i
      have hk0 : (k i : ℕ) = 0 := Nat.lt_one_iff.mp (k i).isLt
      rw [hk0, Nat.add_zero]
  have hinj : ∀ i, Set.InjOn (x i) (Set.Icc (j i) (j i + 0)) := fun i ↦ by
    rw [Nat.add_zero, Set.Icc_self]
    exact Set.injOn_singleton (x i) (j i)
  rw [hcongr, stencilBoxPoly_const hinj]

/-- `stencilBoxPoly` maps the zero function to `0`. -/
@[simp, grind =]
theorem stencilBoxPoly_zero_fun {d : ℕ} (x : Fin d → ℕ → ℝ) (j : Fin d → ℕ) (l : ℕ) :
    stencilBoxPoly x 0 j l = 0 := by
  simp [stencilBoxPoly_def, boxInterpPoly_def]

/-- Additivity of `PaperLib.LowerGrid.stencilBoxPoly` in the interpolated function. -/
theorem stencilBoxPoly_add {d : ℕ} (x : Fin d → ℕ → ℝ) (f g : (Fin d → ℝ) → ℝ)
    (j : Fin d → ℕ) (l : ℕ) :
    stencilBoxPoly x (f + g) j l = stencilBoxPoly x f j l + stencilBoxPoly x g j l := by
  simp [stencilBoxPoly_def, boxInterpPoly_def, add_smul, Finset.sum_add_distrib]

/-- Subtraction linearity of `PaperLib.LowerGrid.stencilBoxPoly` in the interpolated function. -/
theorem stencilBoxPoly_sub {d : ℕ} (x : Fin d → ℕ → ℝ) (f g : (Fin d → ℝ) → ℝ)
    (j : Fin d → ℕ) (l : ℕ) :
    stencilBoxPoly x (f - g) j l = stencilBoxPoly x f j l - stencilBoxPoly x g j l := by
  simp [stencilBoxPoly_def, boxInterpPoly_def, sub_smul, Finset.sum_sub_distrib]

/-- Scalar-multiplication linearity of `PaperLib.LowerGrid.stencilBoxPoly` in the interpolated
function. -/
theorem stencilBoxPoly_smul {d : ℕ} (x : Fin d → ℕ → ℝ) (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → ℕ) (l : ℕ) :
    stencilBoxPoly x (c • f) j l = c • stencilBoxPoly x f j l := by
  rw [stencilBoxPoly_def, stencilBoxPoly_def, boxInterpPoly_def, boxInterpPoly_def,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- Finite-sum linearity of `PaperLib.LowerGrid.stencilBoxPoly` in the interpolated function. -/
theorem stencilBoxPoly_finset_sum {d : ℕ} {ι : Type*} (x : Fin d → ℕ → ℝ) (s : Finset ι)
    (F : ι → (Fin d → ℝ) → ℝ) (j : Fin d → ℕ) (l : ℕ) :
    stencilBoxPoly x (fun z ↦ ∑ a ∈ s, F a z) j l = ∑ a ∈ s, stencilBoxPoly x (F a) j l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact stencilBoxPoly_zero_fun x j l
  | @insert a s ha ih =>
    have hfun : (fun z ↦ ∑ b ∈ insert a s, F b z) = F a + (fun z ↦ ∑ b ∈ s, F b z) := by
      funext z; simp [Finset.sum_insert ha]
    rw [hfun, stencilBoxPoly_add, ih, Finset.sum_insert ha]

/-- Coordinate index-shift identity for `PaperLib.LowerGrid.stencilBoxPoly`. -/
theorem stencilBoxPoly_shift {d : ℕ} (x : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (k j : Fin d → ℕ) (l : ℕ) :
    stencilBoxPoly (fun i m ↦ x i (k i + m)) f j l =
      stencilBoxPoly x f (fun i ↦ k i + j i) l := by
  simp only [stencilBoxPoly_def, Nat.add_assoc]

/-- Zero-offset specialization of `PaperLib.LowerGrid.stencilBoxPoly_shift`. -/
theorem stencilBoxPoly_shift_zero {d : ℕ} (x : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (k : Fin d → ℕ) (l : ℕ) :
    stencilBoxPoly (fun i m ↦ x i (k i + m)) f 0 l = stencilBoxPoly x f k l := by
  simpa using stencilBoxPoly_shift x f k 0 l

/-- **Separable product factorization**: for any separable product `z ↦ ∏ i, g i (z i)`, the
evaluation of `stencilBoxPoly` factors as the product of the univariate `Lagrange.interpolate`
evaluations along the `d` coordinate axes. -/
theorem eval_stencilBoxPoly_prod {d : ℕ} (x : Fin d → ℕ → ℝ) (g : Fin d → ℝ → ℝ)
    (j : Fin d → ℕ) (l : ℕ) (y : Fin d → ℝ) :
    MvPolynomial.eval y (stencilBoxPoly x (fun z ↦ ∏ i : Fin d, g i (z i)) j l) =
      ∏ i : Fin d,
        (_root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 1)))
          (fun m ↦ x i (j i + m)) (fun m ↦ g i (x i (j i + m)))).eval (y i) := by
  rw [eval_stencilBoxPoly]
  have hrhs : ∀ i : Fin d,
      (_root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 1)))
        (fun m ↦ x i (j i + m)) (fun m ↦ g i (x i (j i + m)))).eval (y i) =
      ∑ m : Fin (l + 1),
        g i (x i (j i + m)) *
          (univariateLagrangeBasis (fun r ↦ x i (j i + r)) (l + 1) m).eval (y i) := fun i ↦ by
    simp [_root_.Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      univariateLagrangeBasis_def]
  simp_rw [hrhs]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.prod_mul_distrib).symm

/-- **Univariate bridge (`d = 1`)**: for `d = 1`, evaluating `stencilBoxPoly` coincides with
evaluating the univariate `Lagrange.interpolate` polynomial on `Fin (l + 1)`. -/
theorem eval_stencilBoxPoly_finOne (x : Fin 1 → ℕ → ℝ) (f : (Fin 1 → ℝ) → ℝ)
    (j : Fin 1 → ℕ) (l : ℕ) (y : Fin 1 → ℝ) :
    MvPolynomial.eval y (stencilBoxPoly x f j l) =
      (_root_.Lagrange.interpolate Finset.univ (fun m : Fin (l + 1) ↦ x 0 (j 0 + m))
        (fun m ↦ f (fun _ ↦ x 0 (j 0 + m)))).eval (y 0) := by
  let g : Fin 1 → ℝ → ℝ := fun _ t ↦ f (fun _ ↦ t)
  have hf_eq : f = fun z : Fin 1 → ℝ ↦ ∏ i : Fin 1, g i (z i) := by
    funext z
    rw [Fin.prod_univ_one]
    exact congrArg f (funext fun i ↦ congrArg z (Subsingleton.elim i 0))
  conv_lhs => rw [hf_eq]
  rw [eval_stencilBoxPoly_prod x g j l y, Fin.prod_univ_one]

/-! ### 2. Gasca–Lebrón multivariate Aitken–Neville weights -/

/-- Univariate Aitken–Neville linear weight at coordinate stencil index `j` and degree level `l`
for the left (`b = 0`) or right (`b = 1`) sub-stencil at evaluation point `t`. -/
noncomputable def mvNevilleCoordWeight (x : ℕ → ℝ) (j l : ℕ) (b : Fin 2) (t : ℝ) : ℝ :=
  if (b : ℕ) = 0 then (t - x (j + l + 1)) / (x j - x (j + l + 1))
  else (x j - t) / (x j - x (j + l + 1))

/-- Definitional unfolding of `PaperLib.LowerGrid.mvNevilleCoordWeight`. -/
theorem mvNevilleCoordWeight_def (x : ℕ → ℝ) (j l : ℕ) (b : Fin 2) (t : ℝ) :
    mvNevilleCoordWeight x j l b t =
      if (b : ℕ) = 0 then (t - x (j + l + 1)) / (x j - x (j + l + 1))
      else (x j - t) / (x j - x (j + l + 1)) := by
  rfl

/-- Evaluation of `PaperLib.LowerGrid.mvNevilleCoordWeight` at `b = 0` (left sub-stencil
weight). -/
@[simp, grind =]
theorem mvNevilleCoordWeight_zero (x : ℕ → ℝ) (j l : ℕ) (t : ℝ) :
    mvNevilleCoordWeight x j l 0 t = (t - x (j + l + 1)) / (x j - x (j + l + 1)) := by
  simp [mvNevilleCoordWeight_def]

/-- Evaluation of `PaperLib.LowerGrid.mvNevilleCoordWeight` at `b = 1` (right sub-stencil
weight). -/
@[simp, grind =]
theorem mvNevilleCoordWeight_one (x : ℕ → ℝ) (j l : ℕ) (t : ℝ) :
    mvNevilleCoordWeight x j l 1 t = (x j - t) / (x j - x (j + l + 1)) := by
  simp [mvNevilleCoordWeight_def]

/-- Partition of unity for the univariate Aitken–Neville weights when `x j ≠ x (j + l + 1)`. -/
theorem sum_mvNevilleCoordWeight_eq_one {x : ℕ → ℝ} {j l : ℕ} (hne : x j ≠ x (j + l + 1))
    (t : ℝ) :
    ∑ b : Fin 2, mvNevilleCoordWeight x j l b t = 1 := by
  rw [Fin.sum_univ_two, mvNevilleCoordWeight_zero, mvNevilleCoordWeight_one, ← add_div,
    show (t - x (j + l + 1)) + (x j - t) = x j - x (j + l + 1) by ring]
  exact div_self (sub_ne_zero.mpr hne)

/-- Strict `(0, 1)` bounds for `mvNevilleCoordWeight` when `t` lies strictly between `x j` and
`x (j + l + 1)`. -/
theorem mvNevilleCoordWeight_mem_Ioo {x : ℕ → ℝ} {j l : ℕ} {t : ℝ}
    (ht : x j < t ∧ t < x (j + l + 1)) (b : Fin 2) :
    mvNevilleCoordWeight x j l b t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : x j - x (j + l + 1) < 0 := by linarith [ht.1, ht.2]
  fin_cases b
  · simp only [Fin.zero_eta, mvNevilleCoordWeight_zero]
    refine ⟨div_pos_of_neg_of_neg (by linarith [ht.2]) hden, ?_⟩
    rw [div_lt_one_of_neg hden]
    linarith [ht.1]
  · simp only [Fin.mk_one, mvNevilleCoordWeight_one]
    refine ⟨div_pos_of_neg_of_neg (by linarith [ht.1]) hden, ?_⟩
    rw [div_lt_one_of_neg hden]
    linarith [ht.2]

/-- Multivariate Gasca–Lebrón tensor-product Aitken–Neville weight for corner shift
`v : Fin d → Fin 2` at evaluation point `y : Fin d → ℝ`. -/
noncomputable def mvNevilleWeight {d : ℕ} (x : Fin d → ℕ → ℝ) (j : Fin d → ℕ) (l : ℕ)
    (v : Fin d → Fin 2) (y : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, mvNevilleCoordWeight (x i) (j i) l (v i) (y i)

/-- Definitional unfolding of `PaperLib.LowerGrid.mvNevilleWeight`. -/
theorem mvNevilleWeight_def {d : ℕ} (x : Fin d → ℕ → ℝ) (j : Fin d → ℕ) (l : ℕ)
    (v : Fin d → Fin 2) (y : Fin d → ℝ) :
    mvNevilleWeight x j l v y =
      ∏ i : Fin d, mvNevilleCoordWeight (x i) (j i) l (v i) (y i) := by
  rfl

/-- Partition of unity for the `2^d` multivariate Gasca–Lebrón Aitken–Neville weights when the
outer stencil endpoints are distinct in every coordinate. -/
theorem sum_mvNevilleWeight_eq_one {d : ℕ} {x : Fin d → ℕ → ℝ} {j : Fin d → ℕ} {l : ℕ}
    (hne : ∀ i, x i (j i) ≠ x i (j i + l + 1)) (y : Fin d → ℝ) :
    ∑ v : Fin d → Fin 2, mvNevilleWeight x j l v y = 1 := by
  simp_rw [mvNevilleWeight_def]
  exact (Fintype.prod_sum
    (fun (i : Fin d) (b : Fin 2) ↦ mvNevilleCoordWeight (x i) (j i) l b (y i))).symm.trans
    (Finset.prod_eq_one fun i _ ↦ sum_mvNevilleCoordWeight_eq_one (hne i) (y i))

/-- Strict positivity of `mvNevilleWeight` when `y i` lies strictly between `x i (j i)` and
`x i (j i + l + 1)` in every coordinate. -/
theorem mvNevilleWeight_pos {d : ℕ} {x : Fin d → ℕ → ℝ} {j : Fin d → ℕ} {l : ℕ}
    {y : Fin d → ℝ} (hy : ∀ i, x i (j i) < y i ∧ y i < x i (j i + l + 1))
    (v : Fin d → Fin 2) :
    0 < mvNevilleWeight x j l v y := by
  rw [mvNevilleWeight_def]
  exact Finset.prod_pos fun i _ ↦ (mvNevilleCoordWeight_mem_Ioo (hy i) (v i)).1

/-- Strict upper bound `mvNevilleWeight < 1` in positive dimension `0 < d` when `y i` lies strictly
between `x i (j i)` and `x i (j i + l + 1)` in every coordinate. -/
theorem mvNevilleWeight_lt_one {d : ℕ} (hd : 0 < d) {x : Fin d → ℕ → ℝ} {j : Fin d → ℕ}
    {l : ℕ} {y : Fin d → ℝ} (hy : ∀ i, x i (j i) < y i ∧ y i < x i (j i + l + 1))
    (v : Fin d → Fin 2) :
    mvNevilleWeight x j l v y < 1 := by
  rw [mvNevilleWeight_def]
  let i₀ : Fin d := ⟨0, hd⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi₀ := mvNevilleCoordWeight_mem_Ioo (hy i₀) (v i₀)
  have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase i₀,
      mvNevilleCoordWeight (x i) (j i) l (v i) (y i) :=
    Finset.prod_pos fun i _ ↦ (mvNevilleCoordWeight_mem_Ioo (hy i) (v i)).1
  have hle_one : ∀ s : Finset (Fin d),
      ∏ i ∈ s, mvNevilleCoordWeight (x i) (j i) l (v i) (y i) ≤ 1 := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hi_mem := mvNevilleCoordWeight_mem_Ioo (hy i) (v i)
      nlinarith [hi_mem.1, hi_mem.2, ih]
  calc mvNevilleCoordWeight (x i₀) (j i₀) l (v i₀) (y i₀) *
        ∏ i ∈ Finset.univ.erase i₀, mvNevilleCoordWeight (x i) (j i) l (v i) (y i)
      < 1 * ∏ i ∈ Finset.univ.erase i₀, mvNevilleCoordWeight (x i) (j i) l (v i) (y i) :=
        mul_lt_mul_of_pos_right hi₀.2 hrest_pos
    _ ≤ 1 := by linarith [hle_one (Finset.univ.erase i₀)]

/-- Strict `(0, 1)` membership of `mvNevilleWeight` in positive dimension `0 < d` when `y i` lies
strictly between `x i (j i)` and `x i (j i + l + 1)` in every coordinate. -/
theorem mvNevilleWeight_mem_Ioo {d : ℕ} (hd : 0 < d) {x : Fin d → ℕ → ℝ} {j : Fin d → ℕ}
    {l : ℕ} {y : Fin d → ℝ} (hy : ∀ i, x i (j i) < y i ∧ y i < x i (j i + l + 1))
    (v : Fin d → Fin 2) :
    mvNevilleWeight x j l v y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mvNevilleWeight_pos hy v, mvNevilleWeight_lt_one hd hy v⟩

/-- Explicit two-factor formula for `mvNevilleWeight` in dimension `d = 2`. -/
@[simp, grind =]
theorem mvNevilleWeight_finTwo (x : Fin 2 → ℕ → ℝ) (j : Fin 2 → ℕ) (l : ℕ)
    (v : Fin 2 → Fin 2) (y : Fin 2 → ℝ) :
    mvNevilleWeight x j l v y =
      mvNevilleCoordWeight (x 0) (j 0) l (v 0) (y 0) *
        mvNevilleCoordWeight (x 1) (j 1) l (v 1) (y 1) := by
  rw [mvNevilleWeight_def, Fin.prod_univ_two]

/-- Explicit four-corner expansion of a bivariate (`d = 2`) `mvNevilleWeight`-weighted sum over
`{0, 1}^2`. -/
theorem sum_mvNevilleWeight_finTwo_mul (x : Fin 2 → ℕ → ℝ) (j : Fin 2 → ℕ) (l : ℕ)
    (y : Fin 2 → ℝ) (F : (Fin 2 → Fin 2) → ℝ) :
    ∑ v : Fin 2 → Fin 2, mvNevilleWeight x j l v y * F v =
      (y 0 - x 0 (j 0 + l + 1)) / (x 0 (j 0) - x 0 (j 0 + l + 1)) *
        ((y 1 - x 1 (j 1 + l + 1)) / (x 1 (j 1) - x 1 (j 1 + l + 1))) * F ![0, 0] +
      (x 0 (j 0) - y 0) / (x 0 (j 0) - x 0 (j 0 + l + 1)) *
        ((y 1 - x 1 (j 1 + l + 1)) / (x 1 (j 1) - x 1 (j 1 + l + 1))) * F ![1, 0] +
      (y 0 - x 0 (j 0 + l + 1)) / (x 0 (j 0) - x 0 (j 0 + l + 1)) *
        ((x 1 (j 1) - y 1) / (x 1 (j 1) - x 1 (j 1 + l + 1))) * F ![0, 1] +
      (x 0 (j 0) - y 0) / (x 0 (j 0) - x 0 (j 0 + l + 1)) *
        ((x 1 (j 1) - y 1) / (x 1 (j 1) - x 1 (j 1 + l + 1))) * F ![1, 1] := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun v ↦ by funext i; fin_cases i <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  rw [Fintype.sum_equiv e _ (fun p ↦ mvNevilleWeight x j l (e.symm p) y * F (e.symm p))
    (fun v ↦ by rw [e.symm_apply_apply]), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, e, Equiv.coe_fn_symm_mk, mvNevilleWeight_finTwo,
    Matrix.cons_val_zero, Matrix.cons_val_one, mvNevilleCoordWeight_zero,
    mvNevilleCoordWeight_one]
  ring

/-! ### 3. Gasca–Lebrón tensor-product Aitken–Neville recursion and lifting -/

private lemma eval_interpolate_succ_eq {u : ℕ → ℝ} {j l : ℕ}
    (hu : Set.InjOn u (Set.Icc j (j + l + 1))) (g : ℝ → ℝ) (t : ℝ) :
    (_root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 2))) (fun m ↦ u (j + m))
      (fun m ↦ g (u (j + m)))).eval t =
    ∑ b : Fin 2,
      mvNevilleCoordWeight u j l b t *
        (_root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 1)))
          (fun m ↦ u (j + (b : ℕ) + m))
          (fun m ↦ g (u (j + (b : ℕ) + m)))).eval t := by
  let P₀ : ℝ[X] :=
    _root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 1))) (fun m ↦ u (j + m))
      (fun m ↦ g (u (j + m)))
  let P₁ : ℝ[X] :=
    _root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 1))) (fun m ↦ u (j + 1 + m))
      (fun m ↦ g (u (j + 1 + m)))
  let Q : ℝ[X] :=
    (u j - u (j + l + 1))⁻¹ •
      ((Polynomial.X - Polynomial.C (u (j + l + 1))) * P₀ +
        (Polynomial.C (u j) - Polynomial.X) * P₁)
  have hu_ne : u j ≠ u (j + l + 1) := fun h ↦ by
    have hj_eq := hu ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h
    omega
  have hsub_ne : u j - u (j + l + 1) ≠ 0 := sub_ne_zero.mpr hu_ne
  have hinj_full : Set.InjOn (fun m : Fin (l + 2) ↦ u (j + m))
      (Finset.univ : Finset (Fin (l + 2))) := fun a _ b _ hab ↦
    Fin.ext (Nat.add_left_cancel
      (hu ⟨by omega, by have := a.isLt; omega⟩ ⟨by omega, by have := b.isLt; omega⟩ hab))
  have hinj₀ : Set.InjOn (fun m : Fin (l + 1) ↦ u (j + m))
      (Finset.univ : Finset (Fin (l + 1))) := fun a _ b _ hab ↦
    Fin.ext (Nat.add_left_cancel
      (hu ⟨by omega, by have := a.isLt; omega⟩ ⟨by omega, by have := b.isLt; omega⟩ hab))
  have hinj₁ : Set.InjOn (fun m : Fin (l + 1) ↦ u (j + 1 + m))
      (Finset.univ : Finset (Fin (l + 1))) := fun a _ b _ hab ↦
    Fin.ext (Nat.add_left_cancel
      (hu ⟨by omega, by have := a.isLt; omega⟩ ⟨by omega, by have := b.isLt; omega⟩ hab))
  have hP₀_deg : P₀.degree ≤ (l : WithBot ℕ) := by
    have hdeg :=
      _root_.Lagrange.degree_interpolate_lt (fun m : Fin (l + 1) ↦ g (u (j + m))) hinj₀
    rw [Finset.card_univ, Fintype.card_fin] at hdeg
    have hlt : P₀ ∈ Polynomial.degreeLT ℝ (l + 1) := Polynomial.mem_degreeLT.mpr hdeg
    exact Polynomial.mem_degreeLE.mp (Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ) ▸ hlt)
  have hP₁_deg : P₁.degree ≤ (l : WithBot ℕ) := by
    have hdeg :=
      _root_.Lagrange.degree_interpolate_lt (fun m : Fin (l + 1) ↦ g (u (j + 1 + m))) hinj₁
    rw [Finset.card_univ, Fintype.card_fin] at hdeg
    have hlt : P₁ ∈ Polynomial.degreeLT ℝ (l + 1) := Polynomial.mem_degreeLT.mpr hdeg
    exact Polynomial.mem_degreeLE.mp (Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ) ▸ hlt)
  have hQ_deg : Q.degree < (Finset.univ : Finset (Fin (l + 2))).card := by
    have hmul₀ : (Polynomial.X - Polynomial.C (u (j + l + 1))) * P₀ ∈
        Polynomial.degreeLE ℝ (l + 1) := by
      rw [Polynomial.mem_degreeLE]
      refine (Polynomial.degree_mul_le _ _).trans ?_
      rw [add_comm]
      exact add_le_add hP₀_deg (Polynomial.degree_X_sub_C_le _)
    have hmul₁ : (Polynomial.C (u j) - Polynomial.X) * P₁ ∈
        Polynomial.degreeLE ℝ (l + 1) := by
      rw [Polynomial.mem_degreeLE]
      have hdeg_lin : (Polynomial.C (u j) - Polynomial.X).degree ≤ 1 := by
        rw [show Polynomial.C (u j) - Polynomial.X = -(Polynomial.X - Polynomial.C (u j)) by ring,
          Polynomial.degree_neg]
        exact Polynomial.degree_X_sub_C_le _
      refine (Polynomial.degree_mul_le _ _).trans ?_
      rw [add_comm]
      exact add_le_add hP₁_deg hdeg_lin
    have hQ_le : Q ∈ Polynomial.degreeLE ℝ (l + 1) :=
      Submodule.smul_mem _ _ (Submodule.add_mem _ hmul₀ hmul₁)
    have hQ_lt : Q ∈ Polynomial.degreeLT ℝ (l + 2) :=
      (Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ)).symm ▸ hQ_le
    simpa [Finset.card_univ, Fintype.card_fin] using Polynomial.mem_degreeLT.mp hQ_lt
  have hQ_nodes : ∀ m : Fin (l + 2), Q.eval (u (j + m)) = g (u (j + m)) := fun m ↦ by
    simp only [Q, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hm0 : (m : ℕ) = 0
    · have hP₀_val : P₀.eval (u (j + 0)) = g (u (j + 0)) :=
        _root_.Lagrange.eval_interpolate_at_node (fun r : Fin (l + 1) ↦ g (u (j + r))) hinj₀
          (Finset.mem_univ (0 : Fin (l + 1)))
      simp only [hm0, Nat.add_zero] at hP₀_val ⊢
      rw [hP₀_val, sub_self, zero_mul, add_zero, inv_mul_cancel_left₀ hsub_ne]
    · by_cases hml : (m : ℕ) = l + 1
      · let rmax : Fin (l + 1) := ⟨l, Nat.lt_succ_self l⟩
        have hP₁_val : P₁.eval (u (j + 1 + rmax)) = g (u (j + 1 + rmax)) :=
          _root_.Lagrange.eval_interpolate_at_node
            (fun r : Fin (l + 1) ↦ g (u (j + 1 + r))) hinj₁ (Finset.mem_univ rmax)
        have hidx : j + 1 + (rmax : ℕ) = j + l + 1 := by dsimp [rmax]; omega
        rw [hidx] at hP₁_val
        simp only [hml, ← Nat.add_assoc]
        rw [hP₁_val, sub_self, zero_mul, zero_add, inv_mul_cancel_left₀ hsub_ne]
      · have hm_lt : (m : ℕ) < l + 1 := by have := m.isLt; omega
        let r₀ : Fin (l + 1) := ⟨m, hm_lt⟩
        let r₁ : Fin (l + 1) := ⟨(m : ℕ) - 1, by omega⟩
        have hP₀_val : P₀.eval (u (j + m)) = g (u (j + m)) :=
          _root_.Lagrange.eval_interpolate_at_node (fun r : Fin (l + 1) ↦ g (u (j + r))) hinj₀
            (Finset.mem_univ r₀)
        have hP₁_val : P₁.eval (u (j + m)) = g (u (j + m)) := by
          have hr₁ := _root_.Lagrange.eval_interpolate_at_node
            (fun r : Fin (l + 1) ↦ g (u (j + 1 + r))) hinj₁ (Finset.mem_univ r₁)
          have hidx : j + 1 + (r₁ : ℕ) = j + m := by dsimp [r₁]; omega
          rw [hidx] at hr₁
          exact hr₁
        rw [hP₀_val, hP₁_val,
          show (u (j + m) - u (j + l + 1)) * g (u (j + m)) +
              (u j - u (j + m)) * g (u (j + m)) =
            (u j - u (j + l + 1)) * g (u (j + m)) by ring,
          inv_mul_cancel_left₀ hsub_ne]
  have hQ_eq :
      _root_.Lagrange.interpolate (Finset.univ : Finset (Fin (l + 2))) (fun m ↦ u (j + m))
        (fun m ↦ g (u (j + m))) = Q := by
    have heq := _root_.Lagrange.eq_interpolate hinj_full hQ_deg
    simpa [hQ_nodes] using heq.symm
  rw [hQ_eq, Fin.sum_univ_two]
  simp only [Q, P₀, P₁, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mvNevilleCoordWeight_zero, mvNevilleCoordWeight_one, Fin.val_zero, Nat.add_zero, Fin.val_one]
  ring

private lemma eval_stencilBoxPoly_lift_coord {d : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin d → ℕ → ℝ) (j : Fin d → ℕ) (N M : ℕ) (offset : Fin d → ι → ℕ)
    (hbound : ∀ i a (m : Fin (M + 1)), offset i a + m < N + 1)
    (w : Fin d → ι → ℝ) (y : Fin d → ℝ)
    (hw : ∀ (i : Fin d) (g : ℝ → ℝ),
      (_root_.Lagrange.interpolate (Finset.univ : Finset (Fin (N + 1))) (fun m ↦ x i (j i + m))
        (fun m ↦ g (x i (j i + m)))).eval (y i) =
      ∑ a : ι, w i a *
        (_root_.Lagrange.interpolate (Finset.univ : Finset (Fin (M + 1)))
          (fun m ↦ x i (j i + offset i a + m))
          (fun m ↦ g (x i (j i + offset i a + m)))).eval (y i))
    (f : (Fin d → ℝ) → ℝ) :
    MvPolynomial.eval y (stencilBoxPoly x f j N) =
      ∑ a : Fin d → ι,
        (∏ i : Fin d, w i (a i)) *
          MvPolynomial.eval y (stencilBoxPoly x f (fun i ↦ j i + offset i (a i)) M) := by
  classical
  let S : Finset (Fin d → ℝ) :=
    Fintype.piFinset fun i ↦
      (Finset.univ : Finset (Fin (N + 1))).image (fun m : Fin (N + 1) ↦ x i (j i + m))
  let δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun u z ↦ ∏ i : Fin d, if z i = u i then (1 : ℝ) else 0
  let F : (Fin d → ℝ) → ℝ := fun z ↦ ∑ u ∈ S, f u * δ u z
  have hF_eq : ∀ z ∈ S, F z = f z := fun z hz ↦ by
    simp only [F, δ]
    rw [Finset.sum_eq_single z]
    · simp
    · intro u _ huz
      obtain ⟨i, hi⟩ : ∃ i, z i ≠ u i := by
        by_contra hall; push Not at hall; exact huz (funext hall).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    · exact fun hnot ↦ absurd hz hnot
  have hLHS_congr : stencilBoxPoly x f j N = stencilBoxPoly x F j N :=
    stencilBoxPoly_congr x fun k ↦ (hF_eq _ (Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_image_of_mem (fun m : Fin (N + 1) ↦ x i (j i + m)) (Finset.mem_univ (k i)))).symm
  have hRHS_congr : ∀ a : Fin d → ι,
      stencilBoxPoly x f (fun i ↦ j i + offset i (a i)) M =
        stencilBoxPoly x F (fun i ↦ j i + offset i (a i)) M := fun a ↦
    stencilBoxPoly_congr x fun m ↦ (hF_eq _ (Fintype.mem_piFinset.mpr fun i ↦ by
      let m' : Fin (N + 1) := ⟨offset i (a i) + m i, hbound i (a i) (m i)⟩
      have hmem := Finset.mem_image_of_mem (fun r : Fin (N + 1) ↦ x i (j i + r))
        (Finset.mem_univ m')
      simpa [m', Nat.add_assoc] using hmem)).symm
  have hsep : ∀ g : Fin d → ℝ → ℝ,
      MvPolynomial.eval y (stencilBoxPoly x (fun z ↦ ∏ i : Fin d, g i (z i)) j N) =
        ∑ a : Fin d → ι,
          (∏ i : Fin d, w i (a i)) *
            MvPolynomial.eval y
              (stencilBoxPoly x (fun z ↦ ∏ i : Fin d, g i (z i))
                (fun i ↦ j i + offset i (a i)) M) := fun g ↦ by
    rw [eval_stencilBoxPoly_prod]
    simp_rw [hw]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_mul_distrib, eval_stencilBoxPoly_prod]
  have hδ : ∀ u : Fin d → ℝ,
      MvPolynomial.eval y (stencilBoxPoly x (δ u) j N) =
        ∑ a : Fin d → ι,
          (∏ i : Fin d, w i (a i)) *
            MvPolynomial.eval y
              (stencilBoxPoly x (δ u) (fun i ↦ j i + offset i (a i)) M) :=
    fun u ↦ hsep (fun i t ↦ if t = u i then (1 : ℝ) else 0)
  have hF_sum : F = fun z ↦ ∑ u ∈ S, (f u • δ u) z := by
    funext z; simp [F, Pi.smul_apply, smul_eq_mul]
  rw [hLHS_congr]
  simp_rw [hRHS_congr]
  rw [hF_sum, stencilBoxPoly_finset_sum, map_sum]
  simp_rw [stencilBoxPoly_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hδ,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [← mul_assoc, mul_comm (f _) (∏ i : Fin d, w i (a i)), mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [stencilBoxPoly_finset_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [stencilBoxPoly_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- **Gasca–Lebrón tensor-product Aitken–Neville theorem**: under coordinatewise injectivity on
`Set.Icc (j i) (j i + l + 1)`, the level-`(l + 1)` shifted-box interpolant evaluates as the
`mvNevilleWeight`-weighted sum of the `2^d` corner level-`l` shifted-box interpolants. -/
theorem eval_stencilBoxPoly_succ {d : ℕ} {x : Fin d → ℕ → ℝ} {j : Fin d → ℕ} {l : ℕ}
    (hx : ∀ i, Set.InjOn (x i) (Set.Icc (j i) (j i + l + 1)))
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    MvPolynomial.eval y (stencilBoxPoly x f j (l + 1)) =
      ∑ v : Fin d → Fin 2,
        mvNevilleWeight x j l v y *
          MvPolynomial.eval y (stencilBoxPoly x f (fun i ↦ j i + (v i : ℕ)) l) := by
  simpa [mvNevilleWeight_def] using
    eval_stencilBoxPoly_lift_coord x j (l + 1) l (fun _ (b : Fin 2) ↦ (b : ℕ))
      (fun _ b m ↦ by have := b.isLt; have := m.isLt; omega)
      (fun i b ↦ mvNevilleCoordWeight (x i) (j i) l b (y i)) y
      (fun i g ↦ eval_interpolate_succ_eq (hx i) g (y i)) f

/-- Gasca–Lebrón tensor-product Aitken–Neville recursion under global coordinatewise injectivity. -/
theorem eval_stencilBoxPoly_succ_of_injective {d : ℕ} {x : Fin d → ℕ → ℝ}
    (hx : ∀ i, Function.Injective (x i)) (f : (Fin d → ℝ) → ℝ) (j : Fin d → ℕ) (l : ℕ)
    (y : Fin d → ℝ) :
    MvPolynomial.eval y (stencilBoxPoly x f j (l + 1)) =
      ∑ v : Fin d → Fin 2,
        mvNevilleWeight x j l v y *
          MvPolynomial.eval y (stencilBoxPoly x f (fun i ↦ j i + (v i : ℕ)) l) :=
  eval_stencilBoxPoly_succ (fun i ↦ (hx i).injOn) f y

/-- Explicit four-corner bivariate (`d = 2`) Gasca–Lebrón Aitken–Neville recursion. -/
theorem eval_stencilBoxPoly_succ_finTwo {x : Fin 2 → ℕ → ℝ} {j : Fin 2 → ℕ} {l : ℕ}
    (hx : ∀ i, Set.InjOn (x i) (Set.Icc (j i) (j i + l + 1)))
    (f : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) :
    MvPolynomial.eval y (stencilBoxPoly x f j (l + 1)) =
      (y 0 - x 0 (j 0 + l + 1)) / (x 0 (j 0) - x 0 (j 0 + l + 1)) *
        ((y 1 - x 1 (j 1 + l + 1)) / (x 1 (j 1) - x 1 (j 1 + l + 1))) *
        MvPolynomial.eval y (stencilBoxPoly x f j l) +
      (x 0 (j 0) - y 0) / (x 0 (j 0) - x 0 (j 0 + l + 1)) *
        ((y 1 - x 1 (j 1 + l + 1)) / (x 1 (j 1) - x 1 (j 1 + l + 1))) *
        MvPolynomial.eval y (stencilBoxPoly x f ![j 0 + 1, j 1] l) +
      (y 0 - x 0 (j 0 + l + 1)) / (x 0 (j 0) - x 0 (j 0 + l + 1)) *
        ((x 1 (j 1) - y 1) / (x 1 (j 1) - x 1 (j 1 + l + 1))) *
        MvPolynomial.eval y (stencilBoxPoly x f ![j 0, j 1 + 1] l) +
      (x 0 (j 0) - y 0) / (x 0 (j 0) - x 0 (j 0 + l + 1)) *
        ((x 1 (j 1) - y 1) / (x 1 (j 1) - x 1 (j 1 + l + 1))) *
        MvPolynomial.eval y (stencilBoxPoly x f ![j 0 + 1, j 1 + 1] l) := by
  rw [eval_stencilBoxPoly_succ hx f y, sum_mvNevilleWeight_finTwo_mul]
  have h00 : (fun i : Fin 2 ↦ j i + ((![0, 0] : Fin 2 → Fin 2) i : ℕ)) = j := by
    funext i; fin_cases i <;> simp
  have h10 : (fun i : Fin 2 ↦ j i + ((![1, 0] : Fin 2 → Fin 2) i : ℕ)) = ![j 0 + 1, j 1] := by
    funext i; fin_cases i <;> simp
  have h01 : (fun i : Fin 2 ↦ j i + ((![0, 1] : Fin 2 → Fin 2) i : ℕ)) = ![j 0, j 1 + 1] := by
    funext i; fin_cases i <;> simp
  have h11 : (fun i : Fin 2 ↦ j i + ((![1, 1] : Fin 2 → Fin 2) i : ℕ)) = ![j 0 + 1, j 1 + 1] := by
    funext i; fin_cases i <;> simp
  rw [h00, h10, h01, h11]

/-! ### 4. Iterated multivariate linear Aitken–Neville expansion (`mvNevilleUp`) -/

/-- Iterated `s`-step multivariate linear Aitken–Neville evaluation upward from base degree level
`r` to degree level `r + s` over corner shifts `v : Fin d → Fin 2`. -/
noncomputable def mvNevilleUp {d : ℕ} (x : Fin d → ℕ → ℝ) (y : Fin d → ℝ)
    (r : ℕ) : ℕ → ((Fin d → ℕ) → ℝ) → (Fin d → ℕ) → ℝ
  | 0, val, j => val j
  | s + 1, val, j =>
    ∑ v : Fin d → Fin 2,
      mvNevilleWeight x j (r + s) v y *
        mvNevilleUp x y r s val (fun i ↦ j i + (v i : ℕ))

/-- Definitional characterization of `PaperLib.LowerGrid.mvNevilleUp` at `0` and `s + 1`. -/
theorem mvNevilleUp_def {d : ℕ} (x : Fin d → ℕ → ℝ) (y : Fin d → ℝ)
    (r s : ℕ) (val : (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) :
    mvNevilleUp x y r s val j =
      match s with
      | 0 => val j
      | s' + 1 =>
        ∑ v : Fin d → Fin 2,
          mvNevilleWeight x j (r + s') v y *
            mvNevilleUp x y r s' val (fun i ↦ j i + (v i : ℕ)) := by
  cases s <;> rfl

/-- Zero-step evaluation of `PaperLib.LowerGrid.mvNevilleUp`. -/
@[simp, grind =]
theorem mvNevilleUp_zero {d : ℕ} (x : Fin d → ℕ → ℝ) (y : Fin d → ℝ) (r : ℕ)
    (val : (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) :
    mvNevilleUp x y r 0 val j = val j := by
  rfl

/-- Successor-step unfolding of `PaperLib.LowerGrid.mvNevilleUp`. -/
@[simp, grind =]
theorem mvNevilleUp_succ {d : ℕ} (x : Fin d → ℕ → ℝ) (y : Fin d → ℝ) (r s : ℕ)
    (val : (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) :
    mvNevilleUp x y r (s + 1) val j =
      ∑ v : Fin d → Fin 2,
        mvNevilleWeight x j (r + s) v y *
          mvNevilleUp x y r s val (fun i ↦ j i + (v i : ℕ)) := by
  rfl

/-- Stencil-cone locality of `mvNevilleUp`: `mvNevilleUp x y r s val j` depends on `val` only at
multi-indices `k` satisfying `j i ≤ k i ∧ k i ≤ j i + s` in every coordinate. -/
theorem mvNevilleUp_congr {d : ℕ} (x : Fin d → ℕ → ℝ) (y : Fin d → ℝ) (r s : ℕ)
    {val₁ val₂ : (Fin d → ℕ) → ℝ} {j : Fin d → ℕ}
    (hval : ∀ k : Fin d → ℕ, (∀ i, j i ≤ k i ∧ k i ≤ j i + s) → val₁ k = val₂ k) :
    mvNevilleUp x y r s val₁ j = mvNevilleUp x y r s val₂ j := by
  induction s generalizing j with
  | zero =>
    exact hval j fun i ↦ ⟨le_rfl, by simp⟩
  | succ s ih =>
    rw [mvNevilleUp_succ, mvNevilleUp_succ]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [ih fun k hk ↦ hval k fun i ↦ by
      have hv := (v i).isLt
      have hki := hk i
      omega]

/-- **Iterated Gasca–Lebrón Aitken–Neville identity**: iterating `mvNevilleUp` for `s` steps from
the level-`r` shifted-box evaluations produces the exact level-`(r + s)` shifted-box evaluation. -/
theorem mvNevilleUp_stencilBoxPoly_eq {d : ℕ} {x : Fin d → ℕ → ℝ} (y : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (r s : ℕ) {j : Fin d → ℕ}
    (hx : ∀ i, Set.InjOn (x i) (Set.Icc (j i) (j i + r + s))) :
    mvNevilleUp x y r s (fun k ↦ MvPolynomial.eval y (stencilBoxPoly x f k r)) j =
      MvPolynomial.eval y (stencilBoxPoly x f j (r + s)) := by
  induction s generalizing j with
  | zero =>
    simp
  | succ s ih =>
    rw [mvNevilleUp_succ]
    have hstep : ∀ v : Fin d → Fin 2,
        mvNevilleUp x y r s (fun k ↦ MvPolynomial.eval y (stencilBoxPoly x f k r))
          (fun i ↦ j i + (v i : ℕ)) =
        MvPolynomial.eval y (stencilBoxPoly x f (fun i ↦ j i + (v i : ℕ)) (r + s)) := fun v ↦
      ih fun i ↦ (hx i).mono fun m hm ↦ by
        rcases hm with ⟨hm1, hm2⟩
        exact ⟨by omega, by omega⟩
    simp_rw [hstep]
    have hx' : ∀ i, Set.InjOn (x i) (Set.Icc (j i) (j i + (r + s) + 1)) := fun i ↦ by
      simpa [Nat.add_assoc] using hx i
    exact (eval_stencilBoxPoly_succ hx' f y).symm

/-- Iterated Gasca–Lebrón Aitken–Neville identity under global coordinatewise injectivity. -/
theorem mvNevilleUp_stencilBoxPoly_eq_of_injective {d : ℕ} {x : Fin d → ℕ → ℝ}
    (hx : ∀ i, Function.Injective (x i)) (y : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (r s : ℕ) (j : Fin d → ℕ) :
    mvNevilleUp x y r s (fun k ↦ MvPolynomial.eval y (stencilBoxPoly x f k r)) j =
      MvPolynomial.eval y (stencilBoxPoly x f j (r + s)) :=
  mvNevilleUp_stencilBoxPoly_eq y f r s fun i ↦ (hx i).injOn

/-! ### 5. Tensor-product optimal linear weights and concrete `[0, 3]^2` witness -/

/-- **Tensor-product optimal linear weights**: given univariate weights `w : Fin d → Fin r → ℝ`
(`1 ≤ r`) that decompose the `(2r)`-node univariate Lagrange interpolant along each coordinate axis
into the `r` shifted `(r + 1)`-node univariate Lagrange interpolants, their tensor products
`∏ i, w i (k i)` decompose `stencilBoxPoly x f 0 (2 * r - 1)` into the `r^d` shifted degree-`r`
box interpolants for **every** multivariate function `f : (Fin d → ℝ) → ℝ`. -/
theorem eval_stencilBoxPoly_optimal_weights {d r : ℕ} (hr : 1 ≤ r)
    (x : Fin d → ℕ → ℝ) (y : Fin d → ℝ) (w : Fin d → Fin r → ℝ)
    (hw : ∀ (i : Fin d) (g : ℝ → ℝ),
      (_root_.Lagrange.interpolate Finset.univ (fun m : Fin (2 * r) ↦ x i m)
        (fun m ↦ g (x i m))).eval (y i) =
      ∑ k : Fin r, w i k *
        (_root_.Lagrange.interpolate Finset.univ (fun m : Fin (r + 1) ↦ x i (k + m))
          (fun m ↦ g (x i (k + m)))).eval (y i))
    (f : (Fin d → ℝ) → ℝ) :
    MvPolynomial.eval y (stencilBoxPoly x f 0 (2 * r - 1)) =
      ∑ k : Fin d → Fin r,
        (∏ i : Fin d, w i (k i)) *
          MvPolynomial.eval y (stencilBoxPoly x f (fun i ↦ (k i : ℕ)) r) := by
  have h2r : 2 * r - 1 + 1 = 2 * r := by omega
  have hlift := eval_stencilBoxPoly_lift_coord x 0 (2 * r - 1) r (fun _ (k : Fin r) ↦ (k : ℕ))
    (fun _ k m ↦ by have := k.isLt; have := m.isLt; omega) w y
    (fun i g ↦ by
      let e : Fin (2 * r - 1 + 1) ≃ Fin (2 * r) := finCongr h2r
      have hL : _root_.Lagrange.interpolate (Finset.univ : Finset (Fin (2 * r - 1 + 1)))
          (fun m ↦ x i ((0 : Fin d → ℕ) i + m))
          (fun m ↦ g (x i ((0 : Fin d → ℕ) i + m))) =
        _root_.Lagrange.interpolate (Finset.univ : Finset (Fin (2 * r))) (fun m ↦ x i m)
          (fun m ↦ g (x i m)) := by
        simp only [Pi.zero_apply, Nat.zero_add, _root_.Lagrange.interpolate_apply]
        refine Fintype.sum_equiv e _ _ fun m ↦ ?_
        congr 1
        simp only [_root_.Lagrange.basis]
        refine Finset.prod_nbij' (fun q ↦ e q) (fun q ↦ e.symm q)
          (fun q hq ↦ Finset.mem_erase.mpr
            ⟨fun heq ↦ (Finset.mem_erase.mp hq).1 (e.injective heq), Finset.mem_univ _⟩)
          (fun q hq ↦ Finset.mem_erase.mpr
            ⟨fun heq ↦ (Finset.mem_erase.mp hq).1 (by simpa using congrArg e heq),
              Finset.mem_univ _⟩)
          (fun _ _ ↦ e.symm_apply_apply _)
          (fun _ _ ↦ e.apply_symm_apply _)
          (fun _ _ ↦ rfl)
      rw [hL, hw i g]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp) f
  simpa [Pi.zero_apply] using hlift

/-- Shifted-origin specialization of `PaperLib.LowerGrid.eval_stencilBoxPoly_optimal_weights`
for a stencil starting at arbitrary coordinate index `j : Fin d → ℕ`. -/
theorem eval_stencilBoxPoly_optimal_weights_shift {d r : ℕ} (hr : 1 ≤ r)
    (x : Fin d → ℕ → ℝ) (j : Fin d → ℕ) (y : Fin d → ℝ) (w : Fin d → Fin r → ℝ)
    (hw : ∀ (i : Fin d) (g : ℝ → ℝ),
      (_root_.Lagrange.interpolate Finset.univ (fun m : Fin (2 * r) ↦ x i (j i + m))
        (fun m ↦ g (x i (j i + m)))).eval (y i) =
      ∑ k : Fin r, w i k *
        (_root_.Lagrange.interpolate Finset.univ (fun m : Fin (r + 1) ↦ x i (j i + (k + m)))
          (fun m ↦ g (x i (j i + (k + m))))).eval (y i))
    (f : (Fin d → ℝ) → ℝ) :
    MvPolynomial.eval y (stencilBoxPoly x f j (2 * r - 1)) =
      ∑ k : Fin d → Fin r,
        (∏ i : Fin d, w i (k i)) *
          MvPolynomial.eval y (stencilBoxPoly x f (fun i ↦ j i + (k i : ℕ)) r) := by
  rw [← stencilBoxPoly_shift_zero x f j (2 * r - 1),
    eval_stencilBoxPoly_optimal_weights hr (fun i m ↦ x i (j i + m)) y w hw f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stencilBoxPoly_shift x f j (fun i ↦ (k i : ℕ)) r]

/-- Concrete non-vacuity witness for `d = 2, r = 2` on `[0, 3]^2`: at the midpoint
`(3 / 2, 3 / 2)` of the central cell `[1, 2]^2 ⊂ [0, 3]^2` on the integer grid `{0, 1, 2, 3}^2`,
all four Gasca–Lebrón weights equal `1 / 4 ∈ (0, 1)`, the univariate weights `1 / 2` satisfy the
optimal-weight hypothesis on `[0, 3]`, and both `mvNevilleUp` and
`eval_stencilBoxPoly_optimal_weights` reproduce the exact value `135 / 16` of the non-separable
bicubic function `z ↦ z_0^3 + z_0 z_1^3`. -/
private theorem eval_stencilBoxPoly_bicubic_witness :
    let x : Fin 2 → ℕ → ℝ := fun _ m ↦ (m : ℝ)
    let y : Fin 2 → ℝ := fun _ ↦ (3 / 2 : ℝ)
    let f : (Fin 2 → ℝ) → ℝ := fun z ↦ (z 0) ^ 3 + z 0 * (z 1) ^ 3
    (∀ v : Fin 2 → Fin 2, mvNevilleWeight x 0 2 v y = 1 / 4 ∧
      0 < mvNevilleWeight x 0 2 v y ∧ mvNevilleWeight x 0 2 v y < 1) ∧
    mvNevilleUp x y 2 1 (fun k ↦ MvPolynomial.eval y (stencilBoxPoly x f k 2)) 0 = 135 / 16 ∧
    (∑ k : Fin 2 → Fin 2,
      (∏ _ : Fin 2, (1 / 2 : ℝ)) *
        MvPolynomial.eval y (stencilBoxPoly x f (fun i ↦ (k i : ℕ)) 2)) = 135 / 16 := by
  intro x y f
  have hx_inj : ∀ i : Fin 2, Function.Injective (x i) := fun _ _ _ h ↦ Nat.cast_inj.mp h
  have hw_quarter : ∀ v : Fin 2 → Fin 2, mvNevilleWeight x 0 2 v y = 1 / 4 := fun v ↦ by
    rw [mvNevilleWeight_finTwo]
    have hc : ∀ b : Fin 2, mvNevilleCoordWeight (fun m : ℕ ↦ (m : ℝ)) 0 2 b (3 / 2) = 1 / 2 :=
      fun b ↦ by
        fin_cases b <;>
          simp only [Fin.zero_eta, Fin.mk_one, mvNevilleCoordWeight_zero,
            mvNevilleCoordWeight_one] <;>
          norm_num
    simp only [x, y, Pi.zero_apply, hc]
    norm_num
  have hmem_X : ∀ (i : Fin 2) {r : ℕ}, r < 4 →
      (MvPolynomial.X i ^ r : MvPolynomial (Fin 2) ℝ) ∈
        polySpace (boxFinset (fun _ : Fin 2 ↦ 4)) := fun i {r} hr ↦ by
    rw [mem_polySpace, MvPolynomial.X_pow_eq_monomial]
    intro m hm
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    refine mem_boxFinset.mpr fun a ↦ ?_
    by_cases ha : a = i
    · subst ha; simpa using hr
    · simp [Ne.symm ha]
  let q : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3
  have hq_mem : q ∈ polySpace (boxFinset (fun _ : Fin 2 ↦ 4)) := by
    refine Submodule.add_mem _ (hmem_X 0 (by omega)) ?_
    rw [mem_polySpace]
    intro m hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    have h₁ : m₁ = Finsupp.single 0 1 := by
      rw [← pow_one (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ),
        MvPolynomial.X_pow_eq_monomial] at hm₁
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
    have h₂ : m₂ = Finsupp.single 1 3 := by
      rw [MvPolynomial.X_pow_eq_monomial] at hm₂
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
    subst h₁ h₂
    refine mem_boxFinset.mpr fun a ↦ ?_
    fin_cases a <;> simp
  have hf_q : f = fun z ↦ MvPolynomial.eval z q := by
    funext z; simp [f, q]
  have heval_box : MvPolynomial.eval y (stencilBoxPoly x f 0 3) = 135 / 16 := by
    rw [hf_q, stencilBoxPoly_eq_self_of_injective hx_inj 0 hq_mem]
    simp only [q, y, map_add, map_mul, map_pow, MvPolynomial.eval_X]
    norm_num
  have hup :
      mvNevilleUp x y 2 1 (fun k ↦ MvPolynomial.eval y (stencilBoxPoly x f k 2)) 0 = 135 / 16 := by
    rw [mvNevilleUp_stencilBoxPoly_eq_of_injective hx_inj y f 2 1 0]
    exact heval_box
  have hw_1d : ∀ (i : Fin 2) (g : ℝ → ℝ),
      (_root_.Lagrange.interpolate Finset.univ (fun m : Fin (2 * 2) ↦ x i m)
        (fun m ↦ g (x i m))).eval (y i) =
      ∑ k : Fin 2, (1 / 2 : ℝ) *
        (_root_.Lagrange.interpolate Finset.univ (fun m : Fin (2 + 1) ↦ x i (k + m))
          (fun m ↦ g (x i (k + m)))).eval (y i) := fun i g ↦ by
    have hstep := eval_interpolate_succ_eq (u := x i) (j := 0) (l := 2) (hx_inj i).injOn g (y i)
    have hc : ∀ b : Fin 2, mvNevilleCoordWeight (x i) 0 2 b (y i) = 1 / 2 := fun b ↦ by
      fin_cases b <;>
        simp only [x, y, Fin.zero_eta, Fin.mk_one, mvNevilleCoordWeight_zero,
          mvNevilleCoordWeight_one] <;>
        norm_num
    simpa [hc] using hstep
  have hopt := eval_stencilBoxPoly_optimal_weights (r := 2) (by omega) x y
    (fun _ _ ↦ (1 / 2 : ℝ)) hw_1d f
  refine ⟨fun v ↦ ⟨hw_quarter v, by rw [hw_quarter v]; norm_num, by rw [hw_quarter v]; norm_num⟩,
    hup, ?_⟩
  rw [← hopt]
  exact heval_box

end PaperLib.LowerGrid

end
