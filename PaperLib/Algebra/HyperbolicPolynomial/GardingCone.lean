module

public import PaperLib.Algebra.HyperbolicPolynomial.BoundaryDeriv
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Hyperbolic Line Polynomials and Topological Characterizations of Hyperbolic Cones

This module defines directional line polynomials (`MvPolynomial.hyperbolicLinePoly`), Gårding
hyperbolicity (`MvPolynomial.IsHyperbolicIn`), and the open and closed hyperbolic cones
(`MvPolynomial.hyperbolicPosCone`, `MvPolynomial.hyperbolicNonnegCone`), proves real normalization
up to `p(e)`, establishes the shifted-polynomial coefficient characterizations of $C_e(p)$ and
$N_e(p)$, and identifies $C_e(p)$ as the connected component of $e$ in $\{x \mid p(x) \neq 0\}$ and
$N_e(p)$ as $\overline{C_e(p)}$.

## Main declarations

- `MvPolynomial.hyperbolicLinePoly`, `MvPolynomial.IsHyperbolicIn`,
  `MvPolynomial.hyperbolicPosCone`, `MvPolynomial.hyperbolicNonnegCone`: directional line
  polynomial, Gårding hyperbolicity, and open/closed hyperbolic cones.
- `MvPolynomial.eq_zero_of_eval_real_eq_zero`,
  `MvPolynomial.IsHyperbolicIn.exists_real_homog_normalized`: vanishing identity on `ℝ^ι` and
  normalized real representation of an `e`-hyperbolic polynomial.
- `MvPolynomial.shiftedRealLinePoly`,
  `MvPolynomial.IsHyperbolicIn.mem_hyperbolicPosCone_iff_shifted_coeff_pos`,
  `MvPolynomial.IsHyperbolicIn.mem_hyperbolicNonnegCone_iff_shifted_coeff_nonneg`: shifted
  coefficient characterizations of $C_e(p)$ and $N_e(p)$.
- `MvPolynomial.IsHyperbolicIn.isOpen_hyperbolicPosCone`,
  `MvPolynomial.IsHyperbolicIn.isClosed_hyperbolicNonnegCone`,
  `MvPolynomial.IsHyperbolicIn.hyperbolicPosCone_eq_connectedComponentIn`,
  `MvPolynomial.IsHyperbolicIn.hyperbolicNonnegCone_eq_closure`: openness, closedness, connected
  component, and closure characterizations.
-/

public section

noncomputable section

open Filter Finset Metric Set Topology

universe u

namespace MvPolynomial

/-! ### 1. Directional line polynomial, hyperbolicity, and hyperbolic cones -/

/-- Directional line polynomial `t ↦ p(x - t e)` over `ℂ` for `e, x : ι → ℝ`. -/
def hyperbolicLinePoly {ι : Type*} (p : MvPolynomial ι ℂ) (e x : ι → ℝ) : Polynomial ℂ :=
  aeval (fun i ↦ Polynomial.C (x i : ℂ) - Polynomial.C (e i : ℂ) * Polynomial.X) p

/-- Unfolding identity for `MvPolynomial.hyperbolicLinePoly`. -/
theorem hyperbolicLinePoly_def {ι : Type*} (p : MvPolynomial ι ℂ) (e x : ι → ℝ) :
    hyperbolicLinePoly p e x =
      aeval (fun i ↦ Polynomial.C (x i : ℂ) - Polynomial.C (e i : ℂ) * Polynomial.X) p := by rfl

/-- Expresses `hyperbolicLinePoly p e x` as `dirDiffPoly p (-e) (-x)`. -/
theorem hyperbolicLinePoly_eq_dirDiffPoly {ι : Type*} (p : MvPolynomial ι ℂ) (e x : ι → ℝ) :
    hyperbolicLinePoly p e x = dirDiffPoly p (-e) (-x) := by
  rw [hyperbolicLinePoly_def, dirDiffPoly_def]
  congr 1; ext i; simp [sub_eq_add_neg, add_comm]

/-- Evaluates `hyperbolicLinePoly p e x` at `t : ℂ` as `p(x - t • e)`. -/
@[simp]
theorem eval_hyperbolicLinePoly {ι : Type*} (p : MvPolynomial ι ℂ) (e x : ι → ℝ) (t : ℂ) :
    (hyperbolicLinePoly p e x).eval t = eval (fun i ↦ (x i : ℂ) - (e i : ℂ) * t) p := by
  rw [hyperbolicLinePoly_eq_dirDiffPoly, eval_dirDiffPoly]
  have hpt : (fun i ↦ ((-e) i : ℂ) * t - ((-x) i : ℂ)) =
      fun i ↦ (x i : ℂ) - (e i : ℂ) * t := by ext i; simp; ring
  rw [hpt]

/-- For a degree-`n` homogeneous polynomial `p`, `hyperbolicLinePoly p e x` has degree
at most `n`. -/
theorem IsHomogeneous.natDegree_hyperbolicLinePoly_le {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp_hom : p.IsHomogeneous n) (e x : ι → ℝ) :
    (hyperbolicLinePoly p e x).natDegree ≤ n := by
  rw [hyperbolicLinePoly_eq_dirDiffPoly]
  exact hp_hom.natDegree_dirDiffPoly_le (-e) (-x)

/-- For a degree-`n` homogeneous polynomial `p`, the degree-`n` coefficient of
`hyperbolicLinePoly p e x` equals `(-1) ^ n * p(e)`. -/
theorem IsHomogeneous.coeff_hyperbolicLinePoly_top {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp_hom : p.IsHomogeneous n) (e x : ι → ℝ) :
    (hyperbolicLinePoly p e x).coeff n = (-1 : ℂ) ^ n * eval (fun i ↦ (e i : ℂ)) p := by
  rw [hyperbolicLinePoly_eq_dirDiffPoly, hp_hom.coeff_dirDiffPoly_top]
  have hneg : (fun i ↦ ((-e) i : ℂ)) = (-1 : ℂ) • fun i ↦ (e i : ℂ) := by ext i; simp
  rw [hneg, eval_smul_of_isHomogeneous hp_hom]

/-- A polynomial `p : MvPolynomial ι ℂ` is *hyperbolic of degree `n` in direction `e`* if `p` is
homogeneous of degree `n`, `p(e) ≠ 0`, and for every `x : ι → ℝ` every complex root of
`t ↦ p(x - t e)` is real. -/
def IsHyperbolicIn {ι : Type*} (p : MvPolynomial ι ℂ) (n : ℕ) (e : ι → ℝ) : Prop :=
  p.IsHomogeneous n ∧ eval (fun i ↦ (e i : ℂ)) p ≠ 0 ∧
    ∀ x : ι → ℝ, ∀ z : ℂ, (hyperbolicLinePoly p e x).eval z = 0 → z.im = 0

/-- Unfolding identity for `MvPolynomial.IsHyperbolicIn`. -/
theorem isHyperbolicIn_def {ι : Type*} (p : MvPolynomial ι ℂ) (n : ℕ) (e : ι → ℝ) :
    p.IsHyperbolicIn n e =
      (p.IsHomogeneous n ∧ eval (fun i ↦ (e i : ℂ)) p ≠ 0 ∧
        ∀ x : ι → ℝ, ∀ z : ℂ, (hyperbolicLinePoly p e x).eval z = 0 → z.im = 0) := by rfl

/-- Extracts degree-`n` homogeneity from `p.IsHyperbolicIn n e`. -/
theorem IsHyperbolicIn.isHomogeneous {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ} {e : ι → ℝ}
    (hp : p.IsHyperbolicIn n e) : p.IsHomogeneous n := hp.1

/-- If `p.IsHyperbolicIn n e`, then `p(e) ≠ 0`. -/
theorem IsHyperbolicIn.eval_dir_ne_zero {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ} {e : ι → ℝ}
    (hp : p.IsHyperbolicIn n e) : eval (fun i ↦ (e i : ℂ)) p ≠ 0 := hp.2.1

/-- Every complex root of `hyperbolicLinePoly p e x` is real when `p.IsHyperbolicIn n e`. -/
theorem IsHyperbolicIn.im_eq_zero_of_eval_eq_zero {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) (x : ι → ℝ) {z : ℂ}
    (hz : (hyperbolicLinePoly p e x).eval z = 0) : z.im = 0 := hp.2.2 x z hz

/-- If `p.IsHyperbolicIn n e`, then `hyperbolicLinePoly p e x` has exact degree `n`
for every `x`. -/
theorem IsHyperbolicIn.natDegree_hyperbolicLinePoly {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) (x : ι → ℝ) :
    (hyperbolicLinePoly p e x).natDegree = n := by
  refine le_antisymm (hp.isHomogeneous.natDegree_hyperbolicLinePoly_le e x)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [hp.isHomogeneous.coeff_hyperbolicLinePoly_top]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) hp.eval_dir_ne_zero

/-- If `p.IsHyperbolicIn n e`, the leading coefficient of `hyperbolicLinePoly p e x` equals
`(-1) ^ n * p(e)`. -/
theorem IsHyperbolicIn.leadingCoeff_hyperbolicLinePoly {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) (x : ι → ℝ) :
    (hyperbolicLinePoly p e x).leadingCoeff = (-1 : ℂ) ^ n * eval (fun i ↦ (e i : ℂ)) p := by
  rw [Polynomial.leadingCoeff, hp.natDegree_hyperbolicLinePoly,
    hp.isHomogeneous.coeff_hyperbolicLinePoly_top]

/-- If `p.IsHyperbolicIn n e`, then `hyperbolicLinePoly p e x` is nonzero for every `x`. -/
theorem IsHyperbolicIn.hyperbolicLinePoly_ne_zero {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) (x : ι → ℝ) :
    hyperbolicLinePoly p e x ≠ 0 := by
  intro h0
  have := hp.leadingCoeff_hyperbolicLinePoly x
  rw [h0, Polynomial.leadingCoeff_zero] at this
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) hp.eval_dir_ne_zero this.symm

/-- The *open hyperbolic cone* (Gårding cone) `C_e(p)` of vectors `x : ι → ℝ` such that every
complex root of `t ↦ p(x - t e)` has strictly positive real part. -/
def hyperbolicPosCone {ι : Type*} (p : MvPolynomial ι ℂ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ r ∈ (hyperbolicLinePoly p e x).roots, 0 < r.re}

/-- Unfolding identity for `MvPolynomial.hyperbolicPosCone`. -/
theorem hyperbolicPosCone_def {ι : Type*} (p : MvPolynomial ι ℂ) (e : ι → ℝ) :
    hyperbolicPosCone p e =
      {x : ι → ℝ | ∀ r ∈ (hyperbolicLinePoly p e x).roots, 0 < r.re} := by rfl

/-- Membership characterization for the open Gårding cone `hyperbolicPosCone p e`. -/
@[simp]
theorem mem_hyperbolicPosCone_iff {ι : Type*} {p : MvPolynomial ι ℂ} {e x : ι → ℝ} :
    x ∈ hyperbolicPosCone p e ↔ ∀ r ∈ (hyperbolicLinePoly p e x).roots, 0 < r.re := by rfl

/-- The *closed hyperbolic cone* `N_e(p)` of vectors `x : ι → ℝ` such that every complex root of
`t ↦ p(x - t e)` has nonnegative real part. -/
def hyperbolicNonnegCone {ι : Type*} (p : MvPolynomial ι ℂ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ r ∈ (hyperbolicLinePoly p e x).roots, 0 ≤ r.re}

/-- Unfolding identity for `MvPolynomial.hyperbolicNonnegCone`. -/
theorem hyperbolicNonnegCone_def {ι : Type*} (p : MvPolynomial ι ℂ) (e : ι → ℝ) :
    hyperbolicNonnegCone p e =
      {x : ι → ℝ | ∀ r ∈ (hyperbolicLinePoly p e x).roots, 0 ≤ r.re} := by rfl

/-- Membership characterization for the closed hyperbolicity cone `hyperbolicNonnegCone p e`. -/
@[simp]
theorem mem_hyperbolicNonnegCone_iff {ι : Type*} {p : MvPolynomial ι ℂ} {e x : ι → ℝ} :
    x ∈ hyperbolicNonnegCone p e ↔ ∀ r ∈ (hyperbolicLinePoly p e x).roots, 0 ≤ r.re := by rfl

/-- The open Gårding cone `hyperbolicPosCone p e` is contained in `hyperbolicNonnegCone p e`. -/
theorem hyperbolicPosCone_subset_hyperbolicNonnegCone {ι : Type*} (p : MvPolynomial ι ℂ)
    (e : ι → ℝ) : hyperbolicPosCone p e ⊆ hyperbolicNonnegCone p e :=
  fun _ hx r hr ↦ (hx r hr).le

/-- Product evaluation formula `p(x) = p(e) * ∏ λ_j` in terms of the real parts of the roots of
`t ↦ p(x - t e)`. -/
theorem IsHyperbolicIn.eval_eq_eval_dir_mul_prod_roots {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) (x : ι → ℝ) :
    eval (fun i ↦ (x i : ℂ)) p =
      eval (fun i ↦ (e i : ℂ)) p *
        (((hyperbolicLinePoly p e x).roots.map Complex.re).prod : ℝ) := by
  set P := hyperbolicLinePoly p e x
  have hcard : P.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hp.natDegree_hyperbolicLinePoly]
  have hev0 : P.eval 0 = eval (fun i ↦ (x i : ℂ)) p := by simp [P]
  rw [← hev0]
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [Polynomial.eval_mul, Polynomial.eval_C, hp.leadingCoeff_hyperbolicLinePoly,
    Polynomial.eval_multiset_prod, Multiset.map_map]
  have hmset : P.roots.map (Polynomial.eval 0 ∘ fun x ↦ Polynomial.X - Polynomial.C x) =
      P.roots.map fun r : ℂ ↦ (-1 : ℂ) * (r.re : ℂ) := by
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have him := hp.im_eq_zero_of_eval_eq_zero x (Polynomial.isRoot_of_mem_roots hr)
    apply Complex.ext <;> simp [him]
  have hmc : P.roots.map (fun _ : ℂ ↦ (-1 : ℂ)) = Multiset.replicate n (-1 : ℂ) := by
    rw [← hcard]; simp
  rw [hmset, Multiset.prod_map_mul, hmc, Multiset.prod_replicate]
  have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℂ) ^ n * eval (fun i ↦ (e i : ℂ)) p *
        ((-1 : ℂ) ^ n * (P.roots.map fun x ↦ (x.re : ℂ)).prod)
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * eval (fun i ↦ (e i : ℂ)) p *
          (P.roots.map fun x ↦ (x.re : ℂ)).prod := by ring
    _ = eval (fun i ↦ (e i : ℂ)) p * (((P.roots.map Complex.re).prod : ℝ) : ℂ) := by
        rw [h1, one_mul]; congr 1
        change (Multiset.map (Complex.ofReal ∘ Complex.re) P.roots).prod = _
        rw [← Multiset.map_map Complex.ofReal Complex.re]
        exact (Complex.ofRealHom.map_multiset_prod _).symm

/-- A real multivariate polynomial on a finite index set that vanishes on `ι → ℝ` is zero. -/
theorem eq_zero_of_eval_real_eq_zero {ι : Type u} [Finite ι]
    {f : MvPolynomial ι ℝ} (hf : ∀ x : ι → ℝ, eval x f = 0) : f = 0 := by
  classical
  cases nonempty_fintype ι
  suffices ∀ m : ℕ, ∀ {κ : Type u} [Fintype κ], Fintype.card κ = m →
      ∀ g : MvPolynomial κ ℝ, (∀ x : κ → ℝ, eval x g = 0) → g = 0 from
    this (Fintype.card ι) rfl f hf
  intro m
  induction m with
  | zero =>
    intro κ _ hcard g hg
    have hemp : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
    have hgc : g = C (g.coeff 0) := by
      ext s; have hs0 : s = 0 := Finsupp.ext fun i ↦ hemp.elim i; subst hs0; simp
    have h0 := hg fun i ↦ hemp.elim i
    rw [hgc, eval_C] at h0; rw [hgc, h0, C_0]
  | succ m ihm =>
    intro κ _ hcard g hg
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    let i₀ : κ := Classical.arbitrary κ
    have hsub : Fintype.card {i : κ // i ≠ i₀} = m := by
      have := Fintype.card_congr (Equiv.optionSubtypeNe i₀)
      rw [Fintype.card_option] at this; omega
    ext s; change _ = (0 : ℝ)
    set r := s i₀
    set s' : {i : κ // i ≠ i₀} →₀ ℕ := s.comapDomain Subtype.val Subtype.val_injective.injOn
    have hs_d : s'.mapDomain Subtype.val + Finsupp.single i₀ r = s := by
      apply Finsupp.ext; intro j
      rcases eq_or_ne j i₀ with rfl | hj
      · have h0 : (s'.mapDomain Subtype.val) i₀ = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨u, hu⟩; exact u.2 hu
        simp [h0, r]
      · let u : {i : κ // i ≠ i₀} := ⟨j, hj⟩
        change (Finsupp.mapDomain Subtype.val s') u.1 + (Finsupp.single i₀ r) j = s j
        rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
          Finsupp.single_eq_of_ne hj, add_zero]
        rfl
    have hgr0 : specializeZeroAt i₀ ((pderiv i₀)^[r] g) = 0 := by
      apply ihm hsub
      intro y
      have hev_slice : ∀ (t : ℝ) (f : MvPolynomial κ ℝ),
          (aeval (fun i ↦ if hi : i = i₀ then (Polynomial.X : Polynomial ℝ)
            else Polynomial.C (y ⟨i, hi⟩)) f).eval t =
            eval (fun i ↦ if hi : i = i₀ then t else y ⟨i, hi⟩) f := fun t f ↦ by
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
        | mul_X f₁ j hj =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hj, eval_X]
          congr 1; by_cases hji : j = i₀ <;> simp [hji]
      set P : Polynomial ℝ := aeval (fun i ↦ if hi : i = i₀ then Polynomial.X
        else Polynomial.C (y ⟨i, hi⟩)) g
      have hP0 : P = 0 := Polynomial.funext fun t ↦ by
        rw [Polynomial.eval_zero]; dsimp [P]; rw [hev_slice, hg]
      have hder : ∀ (l : ℕ) (f : MvPolynomial κ ℝ),
          (Polynomial.derivative^[l]
            (aeval (fun i ↦ if hi : i = i₀ then (Polynomial.X : Polynomial ℝ)
              else Polynomial.C (y ⟨i, hi⟩)) f)).eval 0 =
            eval y (specializeZeroAt i₀ ((pderiv i₀)^[l] f)) := by
        intro l
        induction l with
        | zero =>
          intro f; simp only [Function.iterate_zero_apply, eval_specializeZeroAt]
          exact hev_slice 0 f
        | succ l ihl =>
          intro f
          have hd1 : (aeval (fun i ↦ if hi : i = i₀ then (Polynomial.X : Polynomial ℝ)
              else Polynomial.C (y ⟨i, hi⟩)) f).derivative =
              aeval (fun i ↦ if hi : i = i₀ then (Polynomial.X : Polynomial ℝ)
                else Polynomial.C (y ⟨i, hi⟩)) (pderiv i₀ f) := by
            induction f using MvPolynomial.induction_on with
            | C c => simp
            | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
            | mul_X f₁ j hj =>
              rcases eq_or_ne j i₀ with rfl | hji
              · simp [hj, mul_comm]
              · simp [hj, hji, pderiv_X_of_ne hji, mul_comm]
          rw [Function.iterate_succ_apply, hd1, ihl, Function.iterate_succ_apply]
      have h0_ev := hder r g
      change (Polynomial.derivative^[r] P).eval 0 = _ at h0_ev
      simpa [hP0] using h0_ev.symm
    have hc : (specializeZeroAt i₀ ((pderiv i₀)^[r] g)).coeff s' =
        (r.factorial : ℝ) * g.coeff s := by
      rw [coeff_specializeZeroAt]
      have hiter : ∀ (l : ℕ) (f : MvPolynomial κ ℝ) (s₀ : κ →₀ ℕ), s₀ i₀ = 0 →
          (((pderiv i₀)^[l] f).coeff s₀) =
            (l.factorial : ℝ) * f.coeff (s₀ + Finsupp.single i₀ l) := by
        intro l
        induction l with
        | zero => intro f s₀ _; simp
        | succ l ihl =>
          intro f s₀ hs₀
          rw [Function.iterate_succ_apply, ihl (pderiv i₀ f) s₀ hs₀, coeff_pderiv]
          have hv : (((s₀ + Finsupp.single i₀ l) i₀ : ℝ) + 1) = (l : ℝ) + 1 := by simp [hs₀]
          have ha : s₀ + Finsupp.single i₀ l + Finsupp.single i₀ 1 =
              s₀ + Finsupp.single i₀ (l + 1) := by rw [add_assoc, ← Finsupp.single_add]
          rw [hv, ha, Nat.factorial_succ]; push_cast; ring
      have hs'0 : (s'.mapDomain Subtype.val) i₀ = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨u, hu⟩; exact u.2 hu
      rw [hiter r g _ hs'0, hs_d]
    rw [hgr0, show (0 : MvPolynomial {i : κ // i ≠ i₀} ℝ).coeff s' = 0 from rfl] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))

/-- Every `e`-hyperbolic polynomial `p` of degree `n` is a nonzero complex scalar multiple
`p = C (p(e)) * q.map (algebraMap ℝ ℂ)` of a real homogeneous polynomial `q` with `q(e) = 1`. -/
theorem IsHyperbolicIn.exists_real_homog_normalized {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) :
    ∃ q : MvPolynomial ι ℝ, q.IsHomogeneous n ∧ eval e q = 1 ∧
      C (eval (fun i ↦ (e i : ℂ)) p)⁻¹ * p = q.map (algebraMap ℝ ℂ) := by
  classical
  set pN : MvPolynomial ι ℂ := C (eval (fun i ↦ (e i : ℂ)) p)⁻¹ * p
  have hpN_real : ∀ x : ι → ℝ, (eval (fun i ↦ (x i : ℂ)) pN).im = 0 := fun x ↦ by
    dsimp [pN]
    rw [map_mul, eval_C, hp.eval_eq_eval_dir_mul_prod_roots x,
      inv_mul_cancel_left₀ hp.eval_dir_ne_zero]
    simp
  set q : MvPolynomial ι ℝ := ∑ s ∈ pN.support, monomial s (pN.coeff s).re
  set q_im : MvPolynomial ι ℝ := ∑ s ∈ pN.support, monomial s (pN.coeff s).im
  have hq_im_ev : ∀ x : ι → ℝ, eval x q_im = (eval (fun i ↦ (x i : ℂ)) pN).im := fun x ↦ by
    dsimp [q_im]; rw [map_sum, eval_eq, Complex.im_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [eval_monomial, Finsupp.prod]
    have hpr : (∏ i ∈ s.support, ((x i : ℂ)) ^ s i) = ((∏ i ∈ s.support, x i ^ s i : ℝ) : ℂ) := by
      norm_cast
    rw [hpr, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hq_im0 : q_im = 0 :=
    eq_zero_of_eval_real_eq_zero fun x ↦ (hq_im_ev x).trans (hpN_real x)
  have hpN_eq : pN = q.map (algebraMap ℝ ℂ) := by
    ext s
    have him_s : (pN.coeff s).im = 0 := by
      by_cases hs : s ∈ pN.support
      · have h := congrArg (fun f : MvPolynomial ι ℝ ↦ f.coeff s) hq_im0
        simpa [q_im, coeff_sum, coeff_monomial, hs] using h
      · rw [notMem_support_iff.mp hs, Complex.zero_im]
    rw [coeff_map]; dsimp [q]; rw [coeff_sum]
    by_cases hs : s ∈ pN.support
    · simp only [coeff_monomial, sum_ite_eq', hs, ↓reduceIte]
      exact Complex.ext rfl (by simp [him_s])
    · simp [hs, notMem_support_iff.mp hs]
  have hpN_hom : pN.IsHomogeneous n := by
    simpa using (isHomogeneous_C ι (eval (fun i ↦ (e i : ℂ)) p)⁻¹).mul hp.isHomogeneous
  have hq_hom : q.IsHomogeneous n :=
    IsHomogeneous.of_map Complex.ofReal_injective (hpN_eq ▸ hpN_hom)
  have hqe : eval e q = 1 := by
    have hmap_ev_all : ∀ f : MvPolynomial ι ℝ,
        eval (fun i ↦ (e i : ℂ)) (f.map (algebraMap ℝ ℂ)) = (eval e f : ℂ) := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add f₁ f₂ hf hg => simp [hf, hg]
      | mul_X f₁ i hf => simp [hf]
    have hmap_ev := hmap_ev_all q
    have := congrArg (eval (fun i ↦ (e i : ℂ))) hpN_eq
    rw [map_mul, eval_C, inv_mul_cancel₀ hp.eval_dir_ne_zero, hmap_ev] at this
    exact Complex.ofReal_injective this.symm
  exact ⟨q, hq_hom, hqe, hpN_eq⟩

/-! ### 2. Shifted-polynomial coefficient and topological characterizations -/

/-- Shifted real univariate polynomial `μ ↦ q(x + μ e)` for `q : MvPolynomial ι ℝ`. -/
def shiftedRealLinePoly {ι : Type*} (q : MvPolynomial ι ℝ) (e x : ι → ℝ) : Polynomial ℝ :=
  aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X) q

/-- Unfolding identity for `MvPolynomial.shiftedRealLinePoly`. -/
theorem shiftedRealLinePoly_def {ι : Type*} (q : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    shiftedRealLinePoly q e x =
      aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X) q := by rfl

/-- Real evaluation of `shiftedRealLinePoly q e x`. -/
@[simp]
theorem eval_shiftedRealLinePoly {ι : Type*} (q : MvPolynomial ι ℝ) (e x : ι → ℝ) (t : ℝ) :
    (shiftedRealLinePoly q e x).eval t = eval (fun i ↦ x i + e i * t) q := by
  rw [shiftedRealLinePoly_def]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

/-- Mapping `shiftedRealLinePoly q e x` to `ℂ` yields `dirDiffPoly (q.map _) e (-x)`. -/
theorem map_shiftedRealLinePoly_eq_dirDiffPoly {ι : Type*} (q : MvPolynomial ι ℝ)
    (e x : ι → ℝ) :
    (shiftedRealLinePoly q e x).map (algebraMap ℝ ℂ) =
      dirDiffPoly (q.map (algebraMap ℝ ℂ)) e (-x) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [shiftedRealLinePoly_def, dirDiffPoly_def]
  | add f g hf hg =>
    rw [shiftedRealLinePoly_def, map_add, Polynomial.map_add, map_add, dirDiffPoly_def, map_add,
      ← shiftedRealLinePoly_def, ← shiftedRealLinePoly_def, ← dirDiffPoly_def, ← dirDiffPoly_def,
      hf, hg]
  | mul_X f i hf =>
    rw [shiftedRealLinePoly_def, map_mul, aeval_X, Polynomial.map_mul, map_mul, map_X,
      dirDiffPoly_def, map_mul, aeval_X, ← shiftedRealLinePoly_def, ← dirDiffPoly_def, hf]
    congr 1; simp [add_comm, sub_eq_add_neg]

/-- Complex evaluation of `(shiftedRealLinePoly q e x).map (algebraMap ℝ ℂ)`. -/
theorem eval_map_shiftedRealLinePoly {ι : Type*} (q : MvPolynomial ι ℝ) (e x : ι → ℝ) (w : ℂ) :
    ((shiftedRealLinePoly q e x).map (algebraMap ℝ ℂ)).eval w =
      (hyperbolicLinePoly (q.map (algebraMap ℝ ℂ)) e x).eval (-w) := by
  rw [map_shiftedRealLinePoly_eq_dirDiffPoly, eval_dirDiffPoly, eval_hyperbolicLinePoly]
  have hpt : (fun i ↦ (e i : ℂ) * w - ((-x) i : ℂ)) =
      fun i ↦ (x i : ℂ) - (e i : ℂ) * (-w) := by ext i; simp; ring
  rw [hpt]

private lemma continuous_coeff_shiftedRealLinePoly {ι : Type*} (q : MvPolynomial ι ℝ)
    (e : ι → ℝ) :
    ∀ k : ℕ, Continuous fun x : ι → ℝ ↦ (shiftedRealLinePoly q e x).coeff k := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c =>
    intro k
    simp only [shiftedRealLinePoly_def, aeval_C, Polynomial.algebraMap_eq, Polynomial.coeff_C]
    exact continuous_const
  | add q₁ q₂ ih₁ ih₂ =>
    intro k
    simp only [shiftedRealLinePoly_def, map_add, Polynomial.coeff_add]
    exact (ih₁ k).add (ih₂ k)
  | mul_X q₁ i ih =>
    intro k
    simp only [shiftedRealLinePoly_def, map_mul, aeval_X, Polynomial.coeff_mul]
    refine continuous_finsetSum _ fun uv _ ↦ (ih uv.1).mul ?_
    rcases uv.2 with _ | _ | m
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.mul_coeff_zero,
        Polynomial.coeff_X_zero, mul_zero, add_zero]
      exact continuous_apply i
    · simp only [zero_add, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
      exact continuous_const
    · have hfn0 : (fun x : ι → ℝ ↦
          (Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X).coeff (m + 2)) =
          fun _ ↦ 0 := funext fun x ↦ by simp
      rw [hfn0]; exact continuous_const

private lemma poly_eval_map_ofReal (S : Polynomial ℝ) (r : ℝ) :
    (S.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((Polynomial.eval r S : ℝ) : ℂ) := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

private lemma natDegree_and_coeff_shiftedRealLinePoly {ι : Type*} {q : MvPolynomial ι ℝ} {n : ℕ}
    {e : ι → ℝ} (hq_hom : q.IsHomogeneous n) (hqe : eval e q = 1) (x : ι → ℝ) :
    (shiftedRealLinePoly q e x).natDegree = n ∧
      (shiftedRealLinePoly q e x).coeff n = 1 := by
  have hmap_hom : (q.map (algebraMap ℝ ℂ)).IsHomogeneous n := hq_hom.map _
  have hmap_ev_all : ∀ f : MvPolynomial ι ℝ,
      eval (fun i ↦ (e i : ℂ)) (f.map (algebraMap ℝ ℂ)) = (eval e f : ℂ) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f₁ f₂ hf hg => simp [hf, hg]
    | mul_X f₁ i hf => simp [hf]
  have hmap_ev := hmap_ev_all q
  have hc_top : ((shiftedRealLinePoly q e x).map (algebraMap ℝ ℂ)).coeff n = 1 := by
    rw [map_shiftedRealLinePoly_eq_dirDiffPoly, hmap_hom.coeff_dirDiffPoly_top, hmap_ev, hqe,
      Complex.ofReal_one]
  have hcr : (shiftedRealLinePoly q e x).coeff n = 1 := by
    rw [Polynomial.coeff_map] at hc_top
    exact Complex.ofReal_injective hc_top
  have hdeg_le : (shiftedRealLinePoly q e x).natDegree ≤ n := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := algebraMap ℝ ℂ)
      Complex.ofReal_injective (shiftedRealLinePoly q e x)]
    rw [map_shiftedRealLinePoly_eq_dirDiffPoly]
    exact hmap_hom.natDegree_dirDiffPoly_le e (-x)
  exact ⟨le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (hcr.symm ▸ one_ne_zero)), hcr⟩

/-- Scaling `p` by a nonzero constant preserves the roots of `hyperbolicLinePoly`. -/
theorem C_mul_hyperbolicLinePoly_of_C_mul_eq {ι : Type*} {p : MvPolynomial ι ℂ}
    {q : MvPolynomial ι ℝ}
    {c : ℂ} (hc : c ≠ 0) (heq : C c * p = q.map (algebraMap ℝ ℂ)) (e x : ι → ℝ) :
    Polynomial.C c * hyperbolicLinePoly p e x =
        hyperbolicLinePoly (q.map (algebraMap ℝ ℂ)) e x ∧
      (hyperbolicLinePoly (q.map (algebraMap ℝ ℂ)) e x).roots =
        (hyperbolicLinePoly p e x).roots := by
  have hlp : Polynomial.C c * hyperbolicLinePoly p e x =
      hyperbolicLinePoly (q.map (algebraMap ℝ ℂ)) e x := by
    rw [← heq, hyperbolicLinePoly_def, hyperbolicLinePoly_def, map_mul, aeval_C]; rfl
  refine ⟨hlp, ?_⟩
  rw [← hlp, Polynomial.roots_C_mul _ hc]

/-- for normalized real `q` representing `p`,
`x ∈ C_e(p)` if and only if every coefficient of `μ ↦ q(x + μ e)` of degree `0 ≤ k ≤ n` is strictly
positive. -/
theorem IsHyperbolicIn.mem_hyperbolicPosCone_iff_shifted_coeff_pos {ι : Type*}
    {p : MvPolynomial ι ℂ} {q : MvPolynomial ι ℝ} {n : ℕ} {e x : ι → ℝ}
    (hp : p.IsHyperbolicIn n e) (hq_hom : q.IsHomogeneous n) (hqe : eval e q = 1)
    (heq : C (eval (fun i ↦ (e i : ℂ)) p)⁻¹ * p = q.map (algebraMap ℝ ℂ)) :
    x ∈ hyperbolicPosCone p e ↔ ∀ k ≤ n, 0 < (shiftedRealLinePoly q e x).coeff k := by
  have hc0 : (eval (fun i ↦ (e i : ℂ)) p)⁻¹ ≠ 0 := inv_ne_zero hp.eval_dir_ne_zero
  obtain ⟨hlp, hroots⟩ := C_mul_hyperbolicLinePoly_of_C_mul_eq hc0 heq e x
  obtain ⟨hdeg, hlead⟩ := natDegree_and_coeff_shiftedRealLinePoly hq_hom hqe x
  set S := shiftedRealLinePoly q e x
  constructor
  · intro hx
    have hhur : PaperLib.Polynomial.IsHurwitz (S.map (algebraMap ℝ ℂ)) :=
      PaperLib.Polynomial.isHurwitz_complex_iff.mpr fun w hw hev0 ↦ by
      rw [eval_map_shiftedRealLinePoly] at hev0
      have hne0 : hyperbolicLinePoly (q.map (algebraMap ℝ ℂ)) e x ≠ 0 := by
        rw [← hlp]
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) (hp.hyperbolicLinePoly_ne_zero x)
      have hmem : -w ∈ (hyperbolicLinePoly p e x).roots := by
        rw [← hroots, Polynomial.mem_roots hne0]; exact hev0
      have hpos := hx (-w) hmem
      simp only [Complex.neg_re] at hpos; linarith
    intro k hk
    exact hhur.coeff_pos_of_map_real (by rw [hdeg, hlead]; exact one_pos) k (hdeg ▸ hk)
  · intro hpos r hr
    have hr_eval0 : (hyperbolicLinePoly p e x).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    have him : r.im = 0 := hp.im_eq_zero_of_eval_eq_zero x hr_eval0
    have hS_root : S.eval (-r.re) = 0 := by
      have hSr : ((S.map (algebraMap ℝ ℂ)).eval (-r)) = 0 := by
        rw [eval_map_shiftedRealLinePoly, neg_neg, ← hlp, Polynomial.eval_mul, hr_eval0, mul_zero]
      have hreq : -r = ((-r.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [hreq, poly_eval_map_ofReal] at hSr
      exact Complex.ofReal_eq_zero.mp hSr
    by_contra hle
    have hnn : 0 ≤ -r.re := by linarith [not_lt.mp hle]
    have hgt0 : 0 < S.eval (-r.re) := by
      rw [Polynomial.eval_eq_sum_range, hdeg]
      refine lt_of_lt_of_le (b := S.coeff 0 * (-r.re) ^ 0)
        (by simpa using hpos 0 (Nat.zero_le n)) ?_
      exact single_le_sum (fun j hj ↦ mul_nonneg (hpos j (Nat.lt_succ_iff.mp (mem_range.mp hj))).le
        (pow_nonneg hnn j)) (mem_range.mpr (Nat.zero_lt_succ n))
    linarith

private lemma coeff_nonneg_mul_X_add_C {P : Polynomial ℝ} {a : ℝ} (hP : ∀ k, 0 ≤ P.coeff k)
    (ha : 0 ≤ a) : ∀ k, 0 ≤ (P * (Polynomial.X + Polynomial.C a)).coeff k := fun k ↦ by
  rcases k with _ | m
  · have hc0 : (P * (Polynomial.X + Polynomial.C a)).coeff 0 = P.coeff 0 * a := by
      simp [mul_add]
    rw [hc0]; exact mul_nonneg (hP 0) ha
  · rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    exact add_nonneg (hP m) (mul_nonneg (hP (m + 1)) ha)

/-- **Shifted-coefficient characterization of $N_e(p)$**: for normalized real `q` representing `p`,
`x ∈ N_e(p)` if and only if every coefficient of `μ ↦ q(x + μ e)` of degree `0 ≤ k ≤ n` is
nonnegative. -/
theorem IsHyperbolicIn.mem_hyperbolicNonnegCone_iff_shifted_coeff_nonneg {ι : Type*}
    {p : MvPolynomial ι ℂ} {q : MvPolynomial ι ℝ} {n : ℕ} {e x : ι → ℝ}
    (hp : p.IsHyperbolicIn n e) (hq_hom : q.IsHomogeneous n) (hqe : eval e q = 1)
    (heq : C (eval (fun i ↦ (e i : ℂ)) p)⁻¹ * p = q.map (algebraMap ℝ ℂ)) :
    x ∈ hyperbolicNonnegCone p e ↔ ∀ k ≤ n, 0 ≤ (shiftedRealLinePoly q e x).coeff k := by
  have hc0 : (eval (fun i ↦ (e i : ℂ)) p)⁻¹ ≠ 0 := inv_ne_zero hp.eval_dir_ne_zero
  obtain ⟨hlp, hroots⟩ := C_mul_hyperbolicLinePoly_of_C_mul_eq hc0 heq e x
  obtain ⟨hdeg, hlead⟩ := natDegree_and_coeff_shiftedRealLinePoly hq_hom hqe x
  set S := shiftedRealLinePoly q e x
  constructor
  · intro hx
    set SC := S.map (algebraMap ℝ ℂ)
    have hSC_deg : SC.natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg]
    have hSC_lc : SC.leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, hSC_deg, Polynomial.coeff_map, hlead, map_one]
    have hSC_roots : ∀ w ∈ SC.roots, w.im = 0 ∧ w.re ≤ 0 := by
      intro w hw
      have hev0 : SC.eval w = 0 := Polynomial.isRoot_of_mem_roots hw
      rw [eval_map_shiftedRealLinePoly] at hev0
      have hne_lp : hyperbolicLinePoly (q.map (algebraMap ℝ ℂ)) e x ≠ 0 := by
        rw [← hlp]
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) (hp.hyperbolicLinePoly_ne_zero x)
      have hmem : -w ∈ (hyperbolicLinePoly p e x).roots := by
        rw [← hroots, Polynomial.mem_roots hne_lp]; exact hev0
      have him : (-w).im = 0 :=
        hp.im_eq_zero_of_eval_eq_zero x (Polynomial.isRoot_of_mem_roots hmem)
      have hre : 0 ≤ (-w).re := hx (-w) hmem
      exact ⟨by simpa using him, by simpa using hre⟩
    let SR : Polynomial ℝ :=
      (SC.roots.map fun w : ℂ ↦ Polynomial.X + Polynomial.C (-w.re)).prod
    have hSR_map : SR.map (algebraMap ℝ ℂ) = SC := by
      dsimp [SR]
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      conv_rhs => rw [(IsAlgClosed.splits SC).eq_prod_roots, hSC_lc, Polynomial.C_1, one_mul]
      congr 1
      refine Multiset.map_congr rfl fun w hw ↦ ?_
      have hw_im := (hSC_roots w hw).1
      have hweq : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hw_im])
      conv_rhs => rw [hweq]
      simp [sub_eq_add_neg, map_neg]
    have hS_eq : S = SR :=
      Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hSR_map.symm
    rw [hS_eq]
    have hall_nn : ∀ {M : Multiset ℂ}, (∀ w ∈ M, w.re ≤ 0) →
        ∀ k, 0 ≤ ((M.map fun w : ℂ ↦ Polynomial.X + Polynomial.C (-w.re)).prod).coeff k := by
      intro M
      induction M using Multiset.induction_on with
      | empty =>
        intro _ k; simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
        split_ifs <;> norm_num
      | cons a M ih =>
        intro hM k
        rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
        exact coeff_nonneg_mul_X_add_C (ih fun w hw ↦ hM w (Multiset.mem_cons_of_mem hw))
          (by linarith [hM a (Multiset.mem_cons_self a M)]) k
    exact fun k _ ↦ hall_nn (fun w hw ↦ (hSC_roots w hw).2) k
  · intro hnn r hr
    have hr_eval0 : (hyperbolicLinePoly p e x).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    have him : r.im = 0 := hp.im_eq_zero_of_eval_eq_zero x hr_eval0
    have hS_root : S.eval (-r.re) = 0 := by
      have hSr : ((S.map (algebraMap ℝ ℂ)).eval (-r)) = 0 := by
        rw [eval_map_shiftedRealLinePoly, neg_neg, ← hlp, Polynomial.eval_mul, hr_eval0, mul_zero]
      have hreq : -r = ((-r.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [hreq, poly_eval_map_ofReal] at hSr
      exact Complex.ofReal_eq_zero.mp hSr
    by_contra hlt
    have hpos_neg : 0 < -r.re := by linarith [not_le.mp hlt]
    have hgt0 : 0 < S.eval (-r.re) := by
      rw [Polynomial.eval_eq_sum_range, hdeg]
      refine lt_of_lt_of_le (b := S.coeff n * (-r.re) ^ n)
        (by rw [hlead, one_mul]; exact pow_pos hpos_neg n) ?_
      exact single_le_sum (fun j hj ↦ mul_nonneg (hnn j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
        (pow_nonneg hpos_neg.le j)) (mem_range.mpr (Nat.lt_succ_self n))
    linarith

/-- The Gårding cone `C_e(p)` is open in `ι → ℝ`. -/
theorem IsHyperbolicIn.isOpen_hyperbolicPosCone {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) :
    IsOpen (hyperbolicPosCone p e) := by
  obtain ⟨q, hq_hom, hqe, heq⟩ := hp.exists_real_homog_normalized
  have hset : hyperbolicPosCone p e =
      ⋂ k ∈ (range (n + 1) : Finset ℕ), {x : ι → ℝ | 0 < (shiftedRealLinePoly q e x).coeff k} := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]
    exact hp.mem_hyperbolicPosCone_iff_shifted_coeff_pos hq_hom hqe heq
  rw [hset]
  exact isOpen_biInter_finset fun k _ ↦ isOpen_lt continuous_const
    (continuous_coeff_shiftedRealLinePoly q e k)

/-- The nonnegative cone `N_e(p)` is closed in `ι → ℝ`. -/
theorem IsHyperbolicIn.isClosed_hyperbolicNonnegCone {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) :
    IsClosed (hyperbolicNonnegCone p e) := by
  obtain ⟨q, hq_hom, hqe, heq⟩ := hp.exists_real_homog_normalized
  have hset : hyperbolicNonnegCone p e =
      ⋂ k ∈ (range (n + 1) : Finset ℕ), {x : ι → ℝ | 0 ≤ (shiftedRealLinePoly q e x).coeff k} := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]
    exact hp.mem_hyperbolicNonnegCone_iff_shifted_coeff_nonneg hq_hom hqe heq
  rw [hset]
  exact isClosed_biInter fun k _ ↦ isClosed_le continuous_const
    (continuous_coeff_shiftedRealLinePoly q e k)

/-- If `p.IsHyperbolicIn n e`, the hyperbolicity direction `e` lies in `hyperbolicPosCone p e`. -/
theorem IsHyperbolicIn.self_mem_hyperbolicPosCone {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) : e ∈ hyperbolicPosCone p e := by
  intro r hr
  have hev : (hyperbolicLinePoly p e e).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
  rw [eval_hyperbolicLinePoly] at hev
  have hsc : (fun i ↦ (e i : ℂ) - (e i : ℂ) * r) = (1 - r) • fun i ↦ (e i : ℂ) := by
    ext i; simp; ring
  rw [hsc, eval_smul_of_isHomogeneous hp.isHomogeneous] at hev
  rcases eq_or_ne n 0 with rfl | _
  · simp [hp.eval_dir_ne_zero] at hev
  · have h1r : 1 - r = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev).resolve_right hp.eval_dir_ne_zero)
    have hr1 : r = 1 := sub_eq_zero.mp h1r |>.symm
    simp [hr1]

/-- A polynomial `p` hyperbolic in direction `e` is nonvanishing on `hyperbolicPosCone p e`. -/
theorem IsHyperbolicIn.eval_ne_zero_of_mem_hyperbolicPosCone {ι : Type*} {p : MvPolynomial ι ℂ}
    {n : ℕ} {e x : ι → ℝ} (hp : p.IsHyperbolicIn n e) (hx : x ∈ hyperbolicPosCone p e) :
    eval (fun i ↦ (x i : ℂ)) p ≠ 0 := by
  rw [hp.eval_eq_eval_dir_mul_prod_roots x]
  refine mul_ne_zero hp.eval_dir_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
  exact (Multiset.prod_pos fun v hv ↦ by
    rcases Multiset.mem_map.mp hv with ⟨r, hr, rfl⟩; exact hx r hr).ne'

/-- For `p.IsHyperbolicIn n e`, a vector `x` lies in `hyperbolicPosCone p e` if and only if
`x ∈ hyperbolicNonnegCone p e` and `p(x) ≠ 0`. -/
theorem IsHyperbolicIn.mem_hyperbolicPosCone_iff_mem_nonneg_and_eval_ne_zero {ι : Type*}
    {p : MvPolynomial ι ℂ} {n : ℕ} {e x : ι → ℝ} (hp : p.IsHyperbolicIn n e) :
    x ∈ hyperbolicPosCone p e ↔
      x ∈ hyperbolicNonnegCone p e ∧ eval (fun i ↦ (x i : ℂ)) p ≠ 0 := by
  refine ⟨fun hx ↦ ⟨hyperbolicPosCone_subset_hyperbolicNonnegCone p e hx,
    hp.eval_ne_zero_of_mem_hyperbolicPosCone hx⟩, ?_⟩
  rintro ⟨hx_nn, hx_ne⟩ r hr
  refine lt_of_le_of_ne (hx_nn r hr) fun h0 ↦ hx_ne ?_
  rw [hp.eval_eq_eval_dir_mul_prod_roots x]
  have hprod0 : ((hyperbolicLinePoly p e x).roots.map Complex.re).prod = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, h0.symm⟩)
  simp [hprod0]

/-- Perturbing `c • x` for `x ∈ hyperbolicNonnegCone p e` (`0 ≤ c`) by `t • e` (`0 < t`) lands
in `hyperbolicPosCone p e`. -/
theorem IsHyperbolicIn.smul_add_smul_mem_hyperbolicPosCone_of_nonneg {ι : Type*}
    {p : MvPolynomial ι ℂ} {n : ℕ} {e x : ι → ℝ} (hp : p.IsHyperbolicIn n e)
    (hx : x ∈ hyperbolicNonnegCone p e) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) :
    c • x + t • e ∈ hyperbolicPosCone p e := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, zero_add]
    intro r hr
    have hev : (hyperbolicLinePoly p e (t • e)).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [eval_hyperbolicLinePoly] at hev
    have hsc : (fun i ↦ ((t • e) i : ℂ) - (e i : ℂ) * r) = ((t : ℂ) - r) • fun i ↦ (e i : ℂ) := by
      ext i; simp; ring
    rw [hsc, eval_smul_of_isHomogeneous hp.isHomogeneous] at hev
    rcases eq_or_ne n 0 with rfl | _
    · simp [hp.eval_dir_ne_zero] at hev
    · have htr : (t : ℂ) - r = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev).resolve_right hp.eval_dir_ne_zero)
      have hre : r = (t : ℂ) := (sub_eq_zero.mp htr).symm
      simpa [hre] using ht
  · intro r hr
    have hev : (hyperbolicLinePoly p e (c • x + t • e)).eval r = 0 :=
      Polynomial.isRoot_of_mem_roots hr
    rw [eval_hyperbolicLinePoly] at hev
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hsc : (fun i ↦ (((c • x + t • e) i : ℂ) - (e i : ℂ) * r)) =
        (c : ℂ) • fun i ↦ (x i : ℂ) - (e i : ℂ) * ((r - (t : ℂ)) * (c : ℂ)⁻¹) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul]
      field_simp [hcC]; ring
    rw [hsc, eval_smul_of_isHomogeneous hp.isHomogeneous] at hev
    have hev' : (hyperbolicLinePoly p e x).eval ((r - (t : ℂ)) * (c : ℂ)⁻¹) = 0 := by
      rw [eval_hyperbolicLinePoly]
      exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero n hcC)
    have hmem := (Polynomial.mem_roots (hp.hyperbolicLinePoly_ne_zero x)).mpr hev'
    have hnn := hx _ hmem
    have hre_eq : ((r - (t : ℂ)) * (c : ℂ)⁻¹).re = (r.re - t) * c⁻¹ := by
      rw [← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
      simp [mul_comm]
    rw [hre_eq] at hnn
    have : 0 ≤ r.re - t := nonneg_of_mul_nonneg_left hnn (inv_pos.mpr hc_pos)
    linarith

/-- For `x ∈ hyperbolicPosCone p e`, `0 < c`, and `0 ≤ t`, `c • x + t • e` lies in
`hyperbolicPosCone p e`. -/
theorem IsHyperbolicIn.smul_add_smul_mem_hyperbolicPosCone {ι : Type*}
    {p : MvPolynomial ι ℂ} {n : ℕ} {e x : ι → ℝ} (hp : p.IsHyperbolicIn n e)
    (hx : x ∈ hyperbolicPosCone p e) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    c • x + t • e ∈ hyperbolicPosCone p e := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_smul, add_zero]
    intro r hr
    have hev : (hyperbolicLinePoly p e (c • x)).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [eval_hyperbolicLinePoly] at hev
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hsc : (fun i ↦ (((c • x) i : ℂ) - (e i : ℂ) * r)) =
        (c : ℂ) • fun i ↦ (x i : ℂ) - (e i : ℂ) * (r * (c : ℂ)⁻¹) := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; field_simp [hcC]
    rw [hsc, eval_smul_of_isHomogeneous hp.isHomogeneous] at hev
    have hev' : (hyperbolicLinePoly p e x).eval (r * (c : ℂ)⁻¹) = 0 := by
      rw [eval_hyperbolicLinePoly]
      exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero n hcC)
    have hpos := hx _ ((Polynomial.mem_roots (hp.hyperbolicLinePoly_ne_zero x)).mpr hev')
    have hre_eq : (r * (c : ℂ)⁻¹).re = r.re * c⁻¹ := by
      rw [← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, mul_comm]
    rw [hre_eq] at hpos
    exact pos_of_mul_pos_left hpos (inv_nonneg.mpr hc.le)
  · exact hp.smul_add_smul_mem_hyperbolicPosCone_of_nonneg
      (hyperbolicPosCone_subset_hyperbolicNonnegCone p e hx) hc.le ht_pos

/-- Topological characterization: `C_e(p)` is the connected component of `e` in the real
nonvanishing locus `{x : ι → ℝ | p(x) ≠ 0}`. -/
theorem IsHyperbolicIn.hyperbolicPosCone_eq_connectedComponentIn {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) :
    hyperbolicPosCone p e =
      connectedComponentIn {x : ι → ℝ | eval (fun i ↦ (x i : ℂ)) p ≠ 0} e := by
  set Ω : Set (ι → ℝ) := {x : ι → ℝ | eval (fun i ↦ (x i : ℂ)) p ≠ 0}
  have hsub_Ω : hyperbolicPosCone p e ⊆ Ω :=
    fun x hx ↦ hp.eval_ne_zero_of_mem_hyperbolicPosCone hx
  have hseg : ∀ x ∈ hyperbolicPosCone p e, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      s • x + (1 - s) • e ∈ hyperbolicPosCone p e := by
    intro x hx s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simpa using hp.self_mem_hyperbolicPosCone
    · exact hp.smul_add_smul_mem_hyperbolicPosCone hx hs_pos (sub_nonneg.mpr hs.2)
  have hpre : IsPreconnected (hyperbolicPosCone p e) := by
    let T : Set (Set (ι → ℝ)) :=
      (fun x : ι → ℝ ↦ (fun s : ℝ ↦ s • x + (1 - s) • e) '' Set.Icc (0 : ℝ) 1) ''
        hyperbolicPosCone p e
    have hT_eq : ⋃₀ T = hyperbolicPosCone p e := by
      ext y; simp only [Set.mem_sUnion, T, Set.mem_image, exists_exists_and_eq_and]
      refine ⟨fun ⟨x, hx, s, hs, hy⟩ ↦ hy ▸ hseg x hx s hs, fun hy ↦ ⟨y, hy, 1, ?_, by simp⟩⟩
      exact ⟨zero_le_one, le_rfl⟩
    rw [← hT_eq]
    refine isPreconnected_sUnion e T (fun U hU ↦ ?_) (fun U hU ↦ ?_)
    · rcases hU with ⟨x, _, rfl⟩
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · rcases hU with ⟨x, _, rfl⟩
      have hcont : Continuous fun s : ℝ ↦ s • x + (1 - s) • e :=
        (continuous_id.smul continuous_const).add
          ((continuous_const.sub continuous_id).smul continuous_const)
      exact isPreconnected_Icc.image _ hcont.continuousOn
  apply Set.Subset.antisymm
  · exact hpre.subset_connectedComponentIn hp.self_mem_hyperbolicPosCone hsub_Ω
  · have hcl_inter : closure (hyperbolicPosCone p e) ∩ Ω ⊆ hyperbolicPosCone p e := by
      rintro x ⟨hx_cl, hx_Ω⟩
      have hx_nn : x ∈ hyperbolicNonnegCone p e :=
        hp.isClosed_hyperbolicNonnegCone.closure_subset_iff.mpr
          (hyperbolicPosCone_subset_hyperbolicNonnegCone p e) hx_cl
      exact hp.mem_hyperbolicPosCone_iff_mem_nonneg_and_eval_ne_zero.mpr ⟨hx_nn, hx_Ω⟩
    have hopen_sub : IsOpen ((↑) ⁻¹' hyperbolicPosCone p e : Set Ω) :=
      hp.isOpen_hyperbolicPosCone.preimage continuous_subtype_val
    have hclosed_sub : IsClosed ((↑) ⁻¹' hyperbolicPosCone p e : Set Ω) := by
      have heq_pre : ((↑) ⁻¹' hyperbolicPosCone p e : Set Ω) =
          (↑) ⁻¹' closure (hyperbolicPosCone p e) := by
        ext ⟨x, hxΩ⟩
        exact ⟨fun hx ↦ subset_closure hx, fun hx ↦ hcl_inter ⟨hx, hxΩ⟩⟩
      rw [heq_pre]
      exact isClosed_closure.preimage continuous_subtype_val
    have he_Ω : e ∈ Ω := hsub_Ω hp.self_mem_hyperbolicPosCone
    intro x hx_cc
    rw [connectedComponentIn_eq_image he_Ω] at hx_cc
    rcases hx_cc with ⟨y, hy_cc, rfl⟩
    have hclopen : IsClopen ((↑) ⁻¹' hyperbolicPosCone p e : Set Ω) := ⟨hclosed_sub, hopen_sub⟩
    have he_pre : (⟨e, he_Ω⟩ : Ω) ∈ ((↑) ⁻¹' hyperbolicPosCone p e : Set Ω) :=
      hp.self_mem_hyperbolicPosCone
    exact hclopen.connectedComponent_subset he_pre hy_cc

/-- Topological closure characterization: `N_e(p) = closure (C_e(p))`. -/
theorem IsHyperbolicIn.hyperbolicNonnegCone_eq_closure {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) :
    hyperbolicNonnegCone p e = closure (hyperbolicPosCone p e) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun m : ℕ ↦ x + (1 / ((m : ℝ) + 1)) • e, fun m ↦ ?_, ?_⟩
    · have hmem := hp.smul_add_smul_mem_hyperbolicPosCone_of_nonneg hx zero_le_one
        (t := 1 / ((m : ℝ) + 1)) (by positivity)
      rwa [one_smul] at hmem
    · have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim := (tendsto_const_nhds (x := x)).add (h0.smul_const e)
      rwa [zero_smul, add_zero] at hlim
  · exact hp.isClosed_hyperbolicNonnegCone.closure_subset_iff.mpr
      (hyperbolicPosCone_subset_hyperbolicNonnegCone p e)

end MvPolynomial
