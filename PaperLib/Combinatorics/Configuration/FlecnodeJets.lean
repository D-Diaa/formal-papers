module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Combinatorics.Configuration.BezoutLines

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.Analysis.Analytic.Inverse

/-!
# Surface Jets, Analytic Implicit Graphs, and the Flat-Point Lemma

Constructs the tangent frame `(frameE1, frameE2)`, second-fundamental-form polynomials
`(polyA, polyB, polyC)`, third-order jet polynomials `(polyP0, polyP1, polyP2, polyP3)`, and the
two `3 × 3` Sylvester-type minors `(polyG1, polyG4)` for a real algebraic surface `Z(f) ⊆ ℝ³`.
Establishes curve chain rules, the real-analytic local graph representation `z = φ(x, y)` near a
point with `∂₂ f ≠ 0`, the Flat-Point Lemma for irreducible surfaces of degree `≥ 2`, and a
10-monomial linear-algebraic lemma constructing a nonzero degree `≤ 2` polynomial through 9 points.

## Main definitions

- `PaperLib.Configuration.frameE1`, `PaperLib.Configuration.frameE2`: polynomial tangent frame
  `(f_z, 0, -f_x)` and `(0, f_z, -f_y)`.
- `PaperLib.Configuration.polyA`, `PaperLib.Configuration.polyB`, `PaperLib.Configuration.polyC`:
  second-fundamental-form polynomials in `ℝ[X₀, X₁, X₂]`.
- `PaperLib.Configuration.polyP0`, `PaperLib.Configuration.polyP1`,
  `PaperLib.Configuration.polyP2`, `PaperLib.Configuration.polyP3`: third-order jet polynomials.
- `PaperLib.Configuration.polyG1`, `PaperLib.Configuration.polyG4`: two `3 × 3` minors encoding
  divisibility of the third-order cubic form by the second-order quadratic form.

## Main results

- `PaperLib.Configuration.hasDerivAt_eval_comp`: chain rule for `t ↦ MvPolynomial.eval (γ t) P`.
- `PaperLib.Configuration.twoRich_coord2_properties`: at any regular two-rich point with `∂₂ f ≠ 0`,
  `polyG1 f` and `polyG4 f` vanish, and at non-flat points `B² - A C > 0`.
- `PaperLib.Configuration.exists_analytic_graph_ball`: local real-analytic graph `z = φ(x, y)` with
  uniqueness near `x₀ ∈ Z(f)` with `∂₂ f(x₀) ≠ 0`.
- `PaperLib.Configuration.not_dvd_all_flat_of_two_le`: an irreducible surface of degree `≥ 2`
  cannot have `f` dividing all three of `polyA f, polyB f, polyC f` if `Z(f)` has a point with
  `∂₂ f ≠ 0`.
- `PaperLib.Configuration.exists_nonzero_deg_le_two_vanish_nine`: existence of a nonzero
  polynomial of total degree `≤ 2` vanishing at any 9 points in `ℝ³`.

## References

- L. Guth, N. H. Katz, *On the Erdős distinct distances problem in the plane*, Annals of
  Mathematics 181 (2015), 155–190.
-/

public section

namespace PaperLib.Configuration

/-! ### Section 1: Curve Derivatives and Variable Renaming -/

/-- Chain rule for evaluating a 3-variable real polynomial along a differentiable curve
`γ : ℝ → (Fin 3 → ℝ)`. -/
theorem hasDerivAt_eval_comp (P : MvPolynomial (Fin 3) ℝ) {γ : ℝ → (Fin 3 → ℝ)}
    {v : Fin 3 → ℝ} {t₀ : ℝ} (hγ : ∀ i : Fin 3, HasDerivAt (fun t ↦ γ t i) (v i) t₀) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (γ t) P)
      (∑ i : Fin 3, MvPolynomial.eval (γ t₀) (MvPolynomial.pderiv i P) * v i) t₀ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    exact hasDerivAt_const t₀ a
  | add f g hf hg =>
    have hsum : (∑ i : Fin 3, MvPolynomial.eval (γ t₀) (MvPolynomial.pderiv i (f + g)) * v i) =
        (∑ i : Fin 3, MvPolynomial.eval (γ t₀) (MvPolynomial.pderiv i f) * v i) +
        (∑ i : Fin 3, MvPolynomial.eval (γ t₀) (MvPolynomial.pderiv i g) * v i) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [hsum]
    simpa only [map_add] using hf.fun_add hg
  | mul_X f k hf =>
    have hprod := hf.fun_mul (hγ k)
    have hsum : (∑ i : Fin 3, MvPolynomial.eval (γ t₀)
          (MvPolynomial.pderiv i (f * MvPolynomial.X k)) * v i) =
        (∑ i : Fin 3, MvPolynomial.eval (γ t₀) (MvPolynomial.pderiv i f) * v i) * γ t₀ k +
        MvPolynomial.eval (γ t₀) f * v k := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
        MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Finset.sum_eq_single k]
        · simp [Pi.single_eq_same]
        · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
        · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsum]
    simpa only [map_mul, MvPolynomial.eval_X] using hprod

private lemma hasDerivAt_eval_line (P : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (x + t • v) P)
      (∑ i : Fin 3, MvPolynomial.eval (x + t₀ • v) (MvPolynomial.pderiv i P) * v i) t₀ := by
  refine hasDerivAt_eval_comp P (γ := fun t ↦ x + t • v) (v := v) (t₀ := t₀) fun i ↦ ?_
  have h1 : (fun t : ℝ ↦ (x + t • v) i) = fun t : ℝ ↦ x i + t * v i := by ext t; simp
  rw [h1]
  simpa using (hasDerivAt_const t₀ (x i)).fun_add ((hasDerivAt_id' t₀).mul_const (v i))

private lemma line_jets_eq_zero {f : MvPolynomial (Fin 3) ℝ} {x v : Fin 3 → ℝ}
    (h : ∀ t : ℝ, MvPolynomial.eval (x + t • v) f = 0) :
    (∑ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i f) * v i = 0) ∧
    (∑ i : Fin 3, ∑ j : Fin 3,
      MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) * v i * v j = 0) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      MvPolynomial.eval x
        (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) *
        v i * v j * v k = 0) := by
  have hd1 : ∀ t : ℝ,
      ∑ i : Fin 3, MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i f) * v i = 0 := fun t ↦ by
    have h1 := hasDerivAt_eval_line f x v t
    have h0 : HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (x + s • v) f) 0 t := by
      have : (fun s : ℝ ↦ MvPolynomial.eval (x + s • v) f) = fun _ ↦ 0 := funext h
      rw [this]; exact hasDerivAt_const t 0
    exact h1.unique h0
  have hd2 : ∀ t : ℝ, ∑ i : Fin 3, ∑ j : Fin 3,
      MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
        v i * v j = 0 := fun t ↦ by
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ∑ i : Fin 3, MvPolynomial.eval (x + s • v) (MvPolynomial.pderiv i f) * v i)
        (∑ i : Fin 3, (∑ j : Fin 3,
          MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) * v j) *
          v i) t :=
      HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_eval_line (MvPolynomial.pderiv i f) x v t).mul_const _
    have h0 : HasDerivAt
        (fun s : ℝ ↦ ∑ i : Fin 3, MvPolynomial.eval (x + s • v) (MvPolynomial.pderiv i f) * v i)
        0 t := by
      have : (fun s : ℝ ↦ ∑ i : Fin 3,
          MvPolynomial.eval (x + s • v) (MvPolynomial.pderiv i f) * v i) = fun _ ↦ 0 := funext hd1
      rw [this]; exact hasDerivAt_const t 0
    have heq := hsum.unique h0
    rw [← heq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hd3 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      MvPolynomial.eval x
        (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) *
        v i * v j * v k = 0 := by
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          MvPolynomial.eval (x + s • v) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
            v i * v j)
        (∑ i : Fin 3, ∑ j : Fin 3,
          ((∑ k : Fin 3, MvPolynomial.eval (x + (0 : ℝ) • v)
            (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) * v k) *
            v i) * v j) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        ((hasDerivAt_eval_line (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) x v 0).mul_const
          (v i)).mul_const (v j)
    have h0 : HasDerivAt
        (fun s : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          MvPolynomial.eval (x + s • v) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
            v i * v j)
        0 0 := by
      have : (fun s : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          MvPolynomial.eval (x + s • v) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
            v i * v j) = fun _ ↦ 0 := funext hd2
      rw [this]; exact hasDerivAt_const 0 0
    have heq := hsum.unique h0
    rw [← heq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [zero_smul, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  exact ⟨by simpa using hd1 0, by simpa using hd2 0, hd3⟩

/-- Partial derivative commutes with variable permutation. -/
theorem pderiv_rename_equiv (e : Fin 3 ≃ Fin 3) (i : Fin 3) (f : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv (e i) (MvPolynomial.rename e f) =
      MvPolynomial.rename e (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, MvPolynomial.pderiv_X,
      smul_eq_mul, map_add, hp]
    congr 1
    by_cases hik : k = i
    · subst hik; simp [Pi.single_eq_same]
    · have hne : e k ≠ e i := fun h ↦ hik (e.injective h)
      simp [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hne]

/-- Partial differentiation does not increase total degree. -/
theorem totalDegree_pderiv_le (i : Fin 3) (f : MvPolynomial (Fin 3) ℝ) :
    (MvPolynomial.pderiv i f).totalDegree ≤ f.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  have hne : (MvPolynomial.pderiv i f).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hne
  have hne' : f.coeff (s + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hne
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne')
  have hsum : (s.sum fun _ e ↦ e) ≤ ((s + Finsupp.single i 1).sum fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl),
      Finsupp.sum_fintype _ (fun _ e ↦ e) (fun _ ↦ rfl)]
    exact Finset.sum_le_sum fun j _ ↦ by simp
  exact hsum.trans hle

/-- Variable permutation preserves total degree. -/
@[simp]
theorem totalDegree_rename_equiv (e : Fin 3 ≃ Fin 3) (f : MvPolynomial (Fin 3) ℝ) :
    (MvPolynomial.rename e f).totalDegree = f.totalDegree := by
  apply le_antisymm
  · exact MvPolynomial.totalDegree_rename_le e f
  · have h := MvPolynomial.totalDegree_rename_le e.symm (MvPolynomial.rename e f)
    rwa [MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id] at h

/-! ### Section 2: Tangent Frame and Jet Polynomials for Coordinate `2` -/

/-- Tangent frame vector `e₁ = (f_z, 0, -f_x)` in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def frameE1 (f : MvPolynomial (Fin 3) ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![MvPolynomial.pderiv 2 f, 0, -MvPolynomial.pderiv 0 f]

/-- Tangent frame vector `e₂ = (0, f_z, -f_y)` in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def frameE2 (f : MvPolynomial (Fin 3) ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![0, MvPolynomial.pderiv 2 f, -MvPolynomial.pderiv 1 f]

@[simp]
theorem frameE1_zero (f : MvPolynomial (Fin 3) ℝ) : frameE1 f 0 = MvPolynomial.pderiv 2 f := by
  simp [frameE1]

@[simp]
theorem frameE1_one (f : MvPolynomial (Fin 3) ℝ) : frameE1 f 1 = 0 := by
  simp [frameE1]

@[simp]
theorem frameE1_two (f : MvPolynomial (Fin 3) ℝ) : frameE1 f 2 = -MvPolynomial.pderiv 0 f := by
  simp [frameE1]

@[simp]
theorem frameE2_zero (f : MvPolynomial (Fin 3) ℝ) : frameE2 f 0 = 0 := by
  simp [frameE2]

@[simp]
theorem frameE2_one (f : MvPolynomial (Fin 3) ℝ) : frameE2 f 1 = MvPolynomial.pderiv 2 f := by
  simp [frameE2]

@[simp]
theorem frameE2_two (f : MvPolynomial (Fin 3) ℝ) : frameE2 f 2 = -MvPolynomial.pderiv 1 f := by
  simp [frameE2]

private noncomputable def jet2 (f : MvPolynomial (Fin 3) ℝ)
    (u v : Fin 3 → MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.pderiv j (MvPolynomial.pderiv i f) * u i * v j

private noncomputable def jet3 (f : MvPolynomial (Fin 3) ℝ)
    (u v w : Fin 3 → MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) * u i * v j * w k

/-- First second-fundamental-form polynomial `A = D²f(e₁, e₁)`. -/
noncomputable def polyA (f : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  jet2 f (frameE1 f) (frameE1 f)

/-- Mixed second-fundamental-form polynomial `B = D²f(e₁, e₂)`. -/
noncomputable def polyB (f : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  jet2 f (frameE1 f) (frameE2 f)

/-- Third second-fundamental-form polynomial `C = D²f(e₂, e₂)`. -/
noncomputable def polyC (f : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  jet2 f (frameE2 f) (frameE2 f)

/-- Third-order jet polynomial `P₀ = D³f(e₁, e₁, e₁)`. -/
noncomputable def polyP0 (f : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  jet3 f (frameE1 f) (frameE1 f) (frameE1 f)

/-- Third-order jet polynomial `P₁ = D³f(e₁, e₁, e₂)`. -/
noncomputable def polyP1 (f : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  jet3 f (frameE1 f) (frameE1 f) (frameE2 f)

/-- Third-order jet polynomial `P₂ = D³f(e₁, e₂, e₂)`. -/
noncomputable def polyP2 (f : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  jet3 f (frameE1 f) (frameE2 f) (frameE2 f)

/-- Third-order jet polynomial `P₃ = D³f(e₂, e₂, e₂)`. -/
noncomputable def polyP3 (f : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  jet3 f (frameE2 f) (frameE2 f) (frameE2 f)

/-- First `3 × 3` minor (rows 0, 1, 2) of the `4 × 3` divisibility matrix for `Q ∣ C`. -/
noncomputable def polyG1 (f : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  polyP0 f * (4 * polyB f ^ 2 - polyA f * polyC f) +
    polyA f * (3 * polyA f * polyP2 f - 6 * polyB f * polyP1 f)

/-- Fourth `3 × 3` minor (rows 1, 2, 3) of the `4 × 3` divisibility matrix for `Q ∣ C`. -/
noncomputable def polyG4 (f : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  polyP3 f * (4 * polyB f ^ 2 - polyA f * polyC f) +
    polyC f * (3 * polyC f * polyP1 f - 6 * polyB f * polyP2 f)

@[simp]
theorem eval_polyG1 (f : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (polyG1 f) =
      MvPolynomial.eval x (polyP0 f) *
          (4 * MvPolynomial.eval x (polyB f) ^ 2 -
            MvPolynomial.eval x (polyA f) * MvPolynomial.eval x (polyC f)) +
        MvPolynomial.eval x (polyA f) *
          (3 * MvPolynomial.eval x (polyA f) * MvPolynomial.eval x (polyP2 f) -
            6 * MvPolynomial.eval x (polyB f) * MvPolynomial.eval x (polyP1 f)) := by
  simp [polyG1]

@[simp]
theorem eval_polyG4 (f : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (polyG4 f) =
      MvPolynomial.eval x (polyP3 f) *
          (4 * MvPolynomial.eval x (polyB f) ^ 2 -
            MvPolynomial.eval x (polyA f) * MvPolynomial.eval x (polyC f)) +
        MvPolynomial.eval x (polyC f) *
          (3 * MvPolynomial.eval x (polyC f) * MvPolynomial.eval x (polyP1 f) -
            6 * MvPolynomial.eval x (polyB f) * MvPolynomial.eval x (polyP2 f)) := by
  simp [polyG4]

private lemma totalDegree_frameE1_le (f : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    (frameE1 f i).totalDegree ≤ f.totalDegree := by
  fin_cases i
  · exact totalDegree_pderiv_le 2 f
  · simp
  · rw [show frameE1 f ⟨2, by omega⟩ = -MvPolynomial.pderiv 0 f from rfl,
      MvPolynomial.totalDegree_neg]
    exact totalDegree_pderiv_le 0 f

private lemma totalDegree_frameE2_le (f : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    (frameE2 f i).totalDegree ≤ f.totalDegree := by
  fin_cases i
  · simp
  · exact totalDegree_pderiv_le 2 f
  · rw [show frameE2 f ⟨2, by omega⟩ = -MvPolynomial.pderiv 1 f from rfl,
      MvPolynomial.totalDegree_neg]
    exact totalDegree_pderiv_le 1 f

private lemma totalDegree_jet2_le (f : MvPolynomial (Fin 3) ℝ)
    {u v : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hu : ∀ i, (u i).totalDegree ≤ f.totalDegree)
    (hv : ∀ i, (v i).totalDegree ≤ f.totalDegree) :
    (jet2 f u v).totalDegree ≤ 3 * f.totalDegree := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  have h1 := MvPolynomial.totalDegree_mul
    (MvPolynomial.pderiv j (MvPolynomial.pderiv i f) * u i) (v j)
  have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) (u i)
  have h3 := (totalDegree_pderiv_le j _).trans (totalDegree_pderiv_le i f)
  have h4 := hu i; have h5 := hv j; omega

private lemma totalDegree_jet3_le (f : MvPolynomial (Fin 3) ℝ)
    {u v w : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hu : ∀ i, (u i).totalDegree ≤ f.totalDegree)
    (hv : ∀ i, (v i).totalDegree ≤ f.totalDegree)
    (hw : ∀ i, (w i).totalDegree ≤ f.totalDegree) :
    (jet3 f u v w).totalDegree ≤ 4 * f.totalDegree := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  have h1 := MvPolynomial.totalDegree_mul
    (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) * u i * v j) (w k)
  have h2 := MvPolynomial.totalDegree_mul
    (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) * u i) (v j)
  have h3 := MvPolynomial.totalDegree_mul
    (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) (u i)
  have h4 := (totalDegree_pderiv_le k _).trans ((totalDegree_pderiv_le j _).trans
    (totalDegree_pderiv_le i f))
  have h5 := hu i; have h6 := hv j; have h7 := hw k; omega

theorem totalDegree_polyA_le (f : MvPolynomial (Fin 3) ℝ) :
    (polyA f).totalDegree ≤ 3 * f.totalDegree :=
  totalDegree_jet2_le f (totalDegree_frameE1_le f) (totalDegree_frameE1_le f)

theorem totalDegree_polyB_le (f : MvPolynomial (Fin 3) ℝ) :
    (polyB f).totalDegree ≤ 3 * f.totalDegree :=
  totalDegree_jet2_le f (totalDegree_frameE1_le f) (totalDegree_frameE2_le f)

theorem totalDegree_polyC_le (f : MvPolynomial (Fin 3) ℝ) :
    (polyC f).totalDegree ≤ 3 * f.totalDegree :=
  totalDegree_jet2_le f (totalDegree_frameE2_le f) (totalDegree_frameE2_le f)

private lemma totalDegree_ofNat_mul_le (n : ℕ) (p : MvPolynomial (Fin 3) ℝ) :
    ((n : MvPolynomial (Fin 3) ℝ) * p).totalDegree ≤ p.totalDegree := by
  rw [← MvPolynomial.C_eq_natCast]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

theorem totalDegree_polyG1_le (f : MvPolynomial (Fin 3) ℝ) :
    (polyG1 f).totalDegree ≤ 10 * f.totalDegree := by
  have hA := totalDegree_polyA_le f
  have hB := totalDegree_polyB_le f
  have hC := totalDegree_polyC_le f
  have hP0 : (polyP0 f).totalDegree ≤ 4 * f.totalDegree :=
    totalDegree_jet3_le f (totalDegree_frameE1_le f) (totalDegree_frameE1_le f)
      (totalDegree_frameE1_le f)
  have hP1 : (polyP1 f).totalDegree ≤ 4 * f.totalDegree :=
    totalDegree_jet3_le f (totalDegree_frameE1_le f) (totalDegree_frameE1_le f)
      (totalDegree_frameE2_le f)
  have hP2 : (polyP2 f).totalDegree ≤ 4 * f.totalDegree :=
    totalDegree_jet3_le f (totalDegree_frameE1_le f) (totalDegree_frameE2_le f)
      (totalDegree_frameE2_le f)
  have h1 : (4 * polyB f ^ 2 - polyA f * polyC f).totalDegree ≤ 6 * f.totalDegree := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · have h4 : (4 * polyB f ^ 2).totalDegree ≤ (polyB f ^ 2).totalDegree :=
        totalDegree_ofNat_mul_le 4 _
      have hp := MvPolynomial.totalDegree_pow (polyB f) 2
      omega
    · have hm := MvPolynomial.totalDegree_mul (polyA f) (polyC f); omega
  have h2 : (3 * polyA f * polyP2 f - 6 * polyB f * polyP1 f).totalDegree ≤ 7 * f.totalDegree := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · have hm := MvPolynomial.totalDegree_mul (3 * polyA f) (polyP2 f)
      have h3 : (3 * polyA f).totalDegree ≤ (polyA f).totalDegree := totalDegree_ofNat_mul_le 3 _
      omega
    · have hm := MvPolynomial.totalDegree_mul (6 * polyB f) (polyP1 f)
      have h6 : (6 * polyB f).totalDegree ≤ (polyB f).totalDegree := totalDegree_ofNat_mul_le 6 _
      omega
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · have hm := MvPolynomial.totalDegree_mul (polyP0 f) (4 * polyB f ^ 2 - polyA f * polyC f); omega
  · have hm := MvPolynomial.totalDegree_mul (polyA f)
      (3 * polyA f * polyP2 f - 6 * polyB f * polyP1 f); omega

theorem totalDegree_polyG4_le (f : MvPolynomial (Fin 3) ℝ) :
    (polyG4 f).totalDegree ≤ 10 * f.totalDegree := by
  have hA := totalDegree_polyA_le f
  have hB := totalDegree_polyB_le f
  have hC := totalDegree_polyC_le f
  have hP1 : (polyP1 f).totalDegree ≤ 4 * f.totalDegree :=
    totalDegree_jet3_le f (totalDegree_frameE1_le f) (totalDegree_frameE1_le f)
      (totalDegree_frameE2_le f)
  have hP2 : (polyP2 f).totalDegree ≤ 4 * f.totalDegree :=
    totalDegree_jet3_le f (totalDegree_frameE1_le f) (totalDegree_frameE2_le f)
      (totalDegree_frameE2_le f)
  have hP3 : (polyP3 f).totalDegree ≤ 4 * f.totalDegree :=
    totalDegree_jet3_le f (totalDegree_frameE2_le f) (totalDegree_frameE2_le f)
      (totalDegree_frameE2_le f)
  have h1 : (4 * polyB f ^ 2 - polyA f * polyC f).totalDegree ≤ 6 * f.totalDegree := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · have h4 : (4 * polyB f ^ 2).totalDegree ≤ (polyB f ^ 2).totalDegree :=
        totalDegree_ofNat_mul_le 4 _
      have hp := MvPolynomial.totalDegree_pow (polyB f) 2
      omega
    · have hm := MvPolynomial.totalDegree_mul (polyA f) (polyC f); omega
  have h2 : (3 * polyC f * polyP1 f - 6 * polyB f * polyP2 f).totalDegree ≤ 7 * f.totalDegree := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · have hm := MvPolynomial.totalDegree_mul (3 * polyC f) (polyP1 f)
      have h3 : (3 * polyC f).totalDegree ≤ (polyC f).totalDegree := totalDegree_ofNat_mul_le 3 _
      omega
    · have hm := MvPolynomial.totalDegree_mul (6 * polyB f) (polyP2 f)
      have h6 : (6 * polyB f).totalDegree ≤ (polyB f).totalDegree := totalDegree_ofNat_mul_le 6 _
      omega
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · have hm := MvPolynomial.totalDegree_mul (polyP3 f) (4 * polyB f ^ 2 - polyA f * polyC f); omega
  · have hm := MvPolynomial.totalDegree_mul (polyC f)
      (3 * polyC f * polyP1 f - 6 * polyB f * polyP2 f); omega

/-- Evaluating `D²f(x)(v, w)` when `v, w ∈ T_x Z(f)` in terms of `(A, B, C)`. -/
theorem eval_hessian_tangent (f : MvPolynomial (Fin 3) ℝ) (x v w : Fin 3 → ℝ)
    (hv : ∑ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i f) * v i = 0)
    (hw : ∑ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i f) * w i = 0) :
    (MvPolynomial.eval x (MvPolynomial.pderiv 2 f)) ^ 2 *
      (∑ i : Fin 3, ∑ j : Fin 3,
        MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) * v i * w j) =
      MvPolynomial.eval x (polyA f) * v 0 * w 0 +
      MvPolynomial.eval x (polyB f) * (v 0 * w 1 + v 1 * w 0) +
      MvPolynomial.eval x (polyC f) * v 1 * w 1 := by
  let fz := MvPolynomial.eval x (MvPolynomial.pderiv 2 f)
  let e1 : Fin 3 → ℝ := fun i ↦ MvPolynomial.eval x (frameE1 f i)
  let e2 : Fin 3 → ℝ := fun i ↦ MvPolynomial.eval x (frameE2 f i)
  have htan_eq : ∀ u : Fin 3 → ℝ,
      (∑ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i f) * u i = 0) →
      ∀ i : Fin 3, fz * u i = u 0 * e1 i + u 1 * e2 i := by
    intro u hu i
    rw [Fin.sum_univ_three] at hu
    match i with
    | 0 => simp [fz, e1, e2]; ring
    | 1 => simp [fz, e1, e2]; ring
    | 2 => simp only [fz, e1, e2, frameE1_two, frameE2_two, map_neg]; linarith
  let H (a b : Fin 3 → ℝ) : ℝ :=
    ∑ i : Fin 3, ∑ j : Fin 3,
      MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) * a i * b j
  have hH_sym : H e2 e1 = H e1 e2 := by
    simp only [H]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.pderiv_comm i j]; ring
  have hLHS : fz ^ 2 * H v w = H (fun i ↦ fz * v i) (fun j ↦ fz * w j) := by
    simp only [H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hA : MvPolynomial.eval x (polyA f) = H e1 e1 := by simp [polyA, jet2, H, e1]
  have hB : MvPolynomial.eval x (polyB f) = H e1 e2 := by simp [polyB, jet2, H, e1, e2]
  have hC : MvPolynomial.eval x (polyC f) = H e2 e2 := by simp [polyC, jet2, H, e2]
  change fz ^ 2 * H v w = _
  rw [hLHS, hA, hB, hC]
  simp_rw [htan_eq v hv, htan_eq w hw]
  have hexpand : H (fun i ↦ v 0 * e1 i + v 1 * e2 i) (fun j ↦ w 0 * e1 j + w 1 * e2 j) =
      v 0 * w 0 * H e1 e1 + v 0 * w 1 * H e1 e2 + v 1 * w 0 * H e2 e1 + v 1 * w 1 * H e2 e2 := by
    have hpull : ∀ (c : ℝ) (g : Fin 3 → Fin 3 → ℝ),
        c * ∑ i : Fin 3, ∑ j : Fin 3, g i j = ∑ i : Fin 3, ∑ j : Fin 3, c * g i j := fun c g ↦ by
      simp_rw [Finset.mul_sum]
    simp only [H, hpull, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, hH_sym]; ring

/-- Evaluating `D³f(x)(v, v, v)` when `v ∈ T_x Z(f)` in terms of `(P₀, P₁, P₂, P₃)`. -/
theorem eval_cubic_tangent (f : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ)
    (hv : ∑ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i f) * v i = 0) :
    (MvPolynomial.eval x (MvPolynomial.pderiv 2 f)) ^ 3 *
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        MvPolynomial.eval x
          (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) *
          v i * v j * v k) =
      MvPolynomial.eval x (polyP0 f) * v 0 ^ 3 +
      3 * MvPolynomial.eval x (polyP1 f) * v 0 ^ 2 * v 1 +
      3 * MvPolynomial.eval x (polyP2 f) * v 0 * v 1 ^ 2 +
      MvPolynomial.eval x (polyP3 f) * v 1 ^ 3 := by
  let fz := MvPolynomial.eval x (MvPolynomial.pderiv 2 f)
  let e1 : Fin 3 → ℝ := fun i ↦ MvPolynomial.eval x (frameE1 f i)
  let e2 : Fin 3 → ℝ := fun i ↦ MvPolynomial.eval x (frameE2 f i)
  have hfv : ∀ i : Fin 3, fz * v i = v 0 * e1 i + v 1 * e2 i := by
    intro i; rw [Fin.sum_univ_three] at hv
    match i with
    | 0 => simp [fz, e1, e2]; ring
    | 1 => simp [fz, e1, e2]; ring
    | 2 => simp only [fz, e1, e2, frameE1_two, frameE2_two, map_neg]; linarith
  let T (a b c : Fin 3 → ℝ) : ℝ :=
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      MvPolynomial.eval x
        (MvPolynomial.pderiv k (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) *
        a i * b j * c k
  have hT_e112 : T e1 e2 e1 = T e1 e1 e2 := by
    simp only [T]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MvPolynomial.pderiv_comm k j]; ring
  have hT_e211 : T e2 e1 e1 = T e1 e1 e2 := by
    calc T e2 e1 e1 = T e1 e2 e1 := by
          simp only [T]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by rw [MvPolynomial.pderiv_comm i j]; ring
      _ = T e1 e1 e2 := hT_e112
  have hT_e212 : T e2 e1 e2 = T e1 e2 e2 := by
    simp only [T]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [MvPolynomial.pderiv_comm i j]; ring
  have hT_e221 : T e2 e2 e1 = T e1 e2 e2 := by
    calc T e2 e2 e1 = T e2 e1 e2 := by
          simp only [T]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [MvPolynomial.pderiv_comm k j]; ring
      _ = T e1 e2 e2 := hT_e212
  have hLHS : fz ^ 3 * T v v v = T (fun i ↦ fz * v i) (fun i ↦ fz * v i) (fun i ↦ fz * v i) := by
    simp only [T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hP0 : MvPolynomial.eval x (polyP0 f) = T e1 e1 e1 := by simp [polyP0, jet3, T, e1]
  have hP1 : MvPolynomial.eval x (polyP1 f) = T e1 e1 e2 := by simp [polyP1, jet3, T, e1, e2]
  have hP2 : MvPolynomial.eval x (polyP2 f) = T e1 e2 e2 := by simp [polyP2, jet3, T, e1, e2]
  have hP3 : MvPolynomial.eval x (polyP3 f) = T e2 e2 e2 := by simp [polyP3, jet3, T, e2]
  change fz ^ 3 * T v v v = _
  rw [hLHS, hP0, hP1, hP2, hP3]
  simp_rw [hfv]
  have hexpand :
      T (fun i ↦ v 0 * e1 i + v 1 * e2 i) (fun i ↦ v 0 * e1 i + v 1 * e2 i)
        (fun i ↦ v 0 * e1 i + v 1 * e2 i) =
      v 0 ^ 3 * T e1 e1 e1 + v 0 ^ 2 * v 1 * (T e1 e1 e2 + T e1 e2 e1 + T e2 e1 e1) +
      v 0 * v 1 ^ 2 * (T e1 e2 e2 + T e2 e1 e2 + T e2 e2 e1) + v 1 ^ 3 * T e2 e2 e2 := by
    have hpull : ∀ (c : ℝ) (g : Fin 3 → Fin 3 → Fin 3 → ℝ),
        c * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, g i j k =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, c * g i j k := fun c g ↦ by
      simp_rw [Finset.mul_sum]
    simp only [T, hpull, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexpand, hT_e112, hT_e211, hT_e212, hT_e221]
  ring

private lemma two_directions_disc_pos_and_minors_zero
    {A B C P0 P1 P2 P3 s1 t1 s2 t2 : ℝ}
    (hne : s1 * t2 - s2 * t1 ≠ 0)
    (hQ1 : A * s1 ^ 2 + 2 * B * s1 * t1 + C * t1 ^ 2 = 0)
    (hQ2 : A * s2 ^ 2 + 2 * B * s2 * t2 + C * t2 ^ 2 = 0)
    (hC1 : P0 * s1 ^ 3 + 3 * P1 * s1 ^ 2 * t1 + 3 * P2 * s1 * t1 ^ 2 + P3 * t1 ^ 3 = 0)
    (hC2 : P0 * s2 ^ 3 + 3 * P1 * s2 ^ 2 * t2 + 3 * P2 * s2 * t2 ^ 2 + P3 * t2 ^ 3 = 0) :
    ((A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) → 0 < B ^ 2 - A * C) ∧
    (P0 * (4 * B ^ 2 - A * C) + A * (3 * A * P2 - 6 * B * P1) = 0) ∧
    (P3 * (4 * B ^ 2 - A * C) + C * (3 * C * P1 - 6 * B * P2) = 0) := by
  have hQ_eq : ∃ μ : ℝ, A = μ * (t1 * t2) ∧ 2 * B = -μ * (s1 * t2 + s2 * t1) ∧
      C = μ * (s1 * s2) := by
    have h1 : A * (s1 * s2) = C * (t1 * t2) := by
      have h : (s1 * t2 - s2 * t1) * (A * (s1 * s2) - C * (t1 * t2)) =
          s2 * t2 * (A * s1 ^ 2 + 2 * B * s1 * t1 + C * t1 ^ 2) -
          s1 * t1 * (A * s2 ^ 2 + 2 * B * s2 * t2 + C * t2 ^ 2) := by ring
      rw [hQ1, hQ2, mul_zero, mul_zero, sub_self] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)
    have h2 : 2 * B * (t1 * t2) = -A * (s1 * t2 + s2 * t1) := by
      have h : (s1 * t2 - s2 * t1) * (2 * B * (t1 * t2) + A * (s1 * t2 + s2 * t1)) =
          t2 ^ 2 * (A * s1 ^ 2 + 2 * B * s1 * t1 + C * t1 ^ 2) -
          t1 ^ 2 * (A * s2 ^ 2 + 2 * B * s2 * t2 + C * t2 ^ 2) := by ring
      rw [hQ1, hQ2, mul_zero, mul_zero, sub_self] at h
      linarith [(mul_eq_zero.mp h).resolve_left hne]
    have h3 : 2 * B * (s1 * s2) = -C * (s1 * t2 + s2 * t1) := by
      have h : (s1 * t2 - s2 * t1) * (2 * B * (s1 * s2) + C * (s1 * t2 + s2 * t1)) =
          s1 ^ 2 * (A * s2 ^ 2 + 2 * B * s2 * t2 + C * t2 ^ 2) -
          s2 ^ 2 * (A * s1 ^ 2 + 2 * B * s1 * t1 + C * t1 ^ 2) := by ring
      rw [hQ1, hQ2, mul_zero, mul_zero, sub_self] at h
      linarith [(mul_eq_zero.mp h).resolve_left hne]
    by_cases ht : t1 * t2 ≠ 0
    · refine ⟨A / (t1 * t2), by rw [div_mul_cancel₀ _ ht], ?_, ?_⟩
      · rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff ht]; linarith
      · rw [div_mul_eq_mul_div, eq_div_iff ht]; linarith
    · push Not at ht
      by_cases hs : s1 * s2 ≠ 0
      · refine ⟨C / (s1 * s2), ?_, ?_, by rw [div_mul_cancel₀ _ hs]⟩
        · rw [div_mul_eq_mul_div, eq_div_iff hs]; linarith
        · rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hs]; linarith
      · push Not at hs
        have hsum_ne : s1 * t2 + s2 * t1 ≠ 0 := by
          rcases mul_eq_zero.mp ht with ht1 | ht2 <;> rcases mul_eq_zero.mp hs with hs1 | hs2
          · exfalso; apply hne; simp [ht1, hs1]
          · rw [ht1, hs2] at hne ⊢; simpa using hne
          · rw [ht2, hs1] at hne ⊢; simp only [mul_zero, zero_sub, zero_add] at hne ⊢
            exact neg_ne_zero.mp hne
          · exfalso; apply hne; simp [ht2, hs2]
        refine ⟨-(2 * B) / (s1 * t2 + s2 * t1), ?_, ?_, ?_⟩
        · rw [ht, mul_zero]
          have hA0 : A * (s1 * t2 + s2 * t1) = 0 := by rw [ht, mul_zero] at h2; linarith
          exact (mul_eq_zero.mp hA0).resolve_right hsum_ne
        · field_simp [hsum_ne]
        · rw [hs, mul_zero]
          have hC0 : C * (s1 * t2 + s2 * t1) = 0 := by rw [hs, mul_zero] at h3; linarith
          exact (mul_eq_zero.mp hC0).resolve_right hsum_ne
  rcases hQ_eq with ⟨μ, hA, hB, hC⟩
  have hC_fac : ∃ u v : ℝ,
      P0 = u * (t1 * t2) ∧
      3 * P1 = -u * (s1 * t2 + s2 * t1) + v * (t1 * t2) ∧
      3 * P2 = u * (s1 * s2) - v * (s1 * t2 + s2 * t1) ∧
      P3 = v * (s1 * s2) := by
    let Δ3 := (s1 * t2 + s2 * t1) ^ 2 - (s1 * s2) * (t1 * t2)
    have hΔ3 : Δ3 ≠ 0 := by
      have hid : 4 * Δ3 = 3 * (s1 * t2 + s2 * t1) ^ 2 + (s1 * t2 - s2 * t1) ^ 2 := by
        dsimp [Δ3]; ring
      have hsq : 0 < (s1 * t2 - s2 * t1) ^ 2 := sq_pos_of_ne_zero hne
      have hpos : 0 < Δ3 := by nlinarith [sq_nonneg (s1 * t2 + s2 * t1)]
      exact ne_of_gt hpos
    let u := (-(s1 * t2 + s2 * t1) * (3 * P1) - (t1 * t2) * (3 * P2)) / Δ3
    let v := (-(s1 * s2) * (3 * P1) - (s1 * t2 + s2 * t1) * (3 * P2)) / Δ3
    have h31 : 3 * P1 = -u * (s1 * t2 + s2 * t1) + v * (t1 * t2) := by
      dsimp [u, v]; field_simp [hΔ3]; dsimp [Δ3]; ring
    have h32 : 3 * P2 = u * (s1 * s2) - v * (s1 * t2 + s2 * t1) := by
      dsimp [u, v]; field_simp [hΔ3]; dsimp [Δ3]; ring
    have he1 : (P0 - u * (t1 * t2)) * s1 ^ 3 + (P3 - v * (s1 * s2)) * t1 ^ 3 = 0 := by
      linear_combination hC1 - s1 ^ 2 * t1 * h31 - s1 * t1 ^ 2 * h32
    have he2 : (P0 - u * (t1 * t2)) * s2 ^ 3 + (P3 - v * (s1 * s2)) * t2 ^ 3 = 0 := by
      linear_combination hC2 - s2 ^ 2 * t2 * h31 - s2 * t2 ^ 2 * h32
    have hdet3 : s1 ^ 3 * t2 ^ 3 - s2 ^ 3 * t1 ^ 3 ≠ 0 := by
      have hfac : s1 ^ 3 * t2 ^ 3 - s2 ^ 3 * t1 ^ 3 = (s1 * t2 - s2 * t1) * Δ3 := by
        dsimp [Δ3]; ring
      rw [hfac]; exact mul_ne_zero hne hΔ3
    have hP0_eq : P0 = u * (t1 * t2) := by
      have h0 : (s1 ^ 3 * t2 ^ 3 - s2 ^ 3 * t1 ^ 3) * (P0 - u * (t1 * t2)) = 0 := by
        linear_combination t2 ^ 3 * he1 - t1 ^ 3 * he2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet3)
    have hP3_eq : P3 = v * (s1 * s2) := by
      have h0 : (s1 ^ 3 * t2 ^ 3 - s2 ^ 3 * t1 ^ 3) * (P3 - v * (s1 * s2)) = 0 := by
        linear_combination s1 ^ 3 * he2 - s2 ^ 3 * he1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet3)
    exact ⟨u, v, hP0_eq, h31, h32, hP3_eq⟩
  rcases hC_fac with ⟨u, v, hP0, h31, h32, hP3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hnz
    have hμ : μ ≠ 0 := by
      intro h0; rcases hnz with h | h | h
      · exact h (by rw [hA, h0, zero_mul])
      · exact h (by linarith [show 2 * B = 0 by rw [hB, h0]; ring])
      · exact h (by rw [hC, h0, zero_mul])
    have hdisc : 4 * (B ^ 2 - A * C) = μ ^ 2 * (s1 * t2 - s2 * t1) ^ 2 := by
      have h2B : B = -μ * (s1 * t2 + s2 * t1) / 2 := by linarith
      rw [h2B, hA, hC]; ring
    have hpos : 0 < μ ^ 2 * (s1 * t2 - s2 * t1) ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hμ) (sq_pos_of_ne_zero hne)
    linarith
  · have h2B : B = -μ * (s1 * t2 + s2 * t1) / 2 := by linarith
    have hP1' : P1 = (-u * (s1 * t2 + s2 * t1) + v * (t1 * t2)) / 3 := by linarith
    have hP2' : P2 = (u * (s1 * s2) - v * (s1 * t2 + s2 * t1)) / 3 := by linarith
    rw [hA, h2B, hC, hP0, hP1', hP2']; ring
  · have h2B : B = -μ * (s1 * t2 + s2 * t1) / 2 := by linarith
    have hP1' : P1 = (-u * (s1 * t2 + s2 * t1) + v * (t1 * t2)) / 3 := by linarith
    have hP2' : P2 = (u * (s1 * s2) - v * (s1 * t2 + s2 * t1)) / 3 := by linarith
    rw [hA, h2B, hC, hP1', hP2', hP3]; ring

/-- At any regular two-rich point `x` with `∂₂ f(x) ≠ 0`, both `polyG1 f` and `polyG4 f` vanish,
and if `x` is non-flat then `B(x)² - A(x) C(x) > 0`. -/
theorem twoRich_coord2_properties {f : MvPolynomial (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hfz : MvPolynomial.eval x (MvPolynomial.pderiv 2 f) ≠ 0)
    {ℓ₁ ℓ₂ : Set (Fin 3 → ℝ)} (hℓ₁ : IsAffineLine ℓ₁) (hℓ₂ : IsAffineLine ℓ₂) (hne : ℓ₁ ≠ ℓ₂)
    (hx₁ : x ∈ ℓ₁) (hx₂ : x ∈ ℓ₂)
    (hℓ₁f : ∀ y ∈ ℓ₁, MvPolynomial.eval y f = 0)
    (hℓ₂f : ∀ y ∈ ℓ₂, MvPolynomial.eval y f = 0) :
    ((MvPolynomial.eval x (polyA f) ≠ 0 ∨ MvPolynomial.eval x (polyB f) ≠ 0 ∨
        MvPolynomial.eval x (polyC f) ≠ 0) →
      0 < MvPolynomial.eval x (polyB f) ^ 2 -
        MvPolynomial.eval x (polyA f) * MvPolynomial.eval x (polyC f)) ∧
    MvPolynomial.eval x (polyG1 f) = 0 ∧
    MvPolynomial.eval x (polyG4 f) = 0 := by
  have hdir : ∀ ℓ : Set (Fin 3 → ℝ), IsAffineLine ℓ → x ∈ ℓ →
      ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ℓ = {y | ∃ t : ℝ, y = x + t • v} := by
    intro ℓ hℓ hx
    rcases hℓ with ⟨p, v, hv, rfl⟩
    rcases hx with ⟨t₀, ht₀⟩
    refine ⟨v, hv, ?_⟩; ext y; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, rfl⟩; refine ⟨t - t₀, ?_⟩; rw [ht₀]; ext i; simp; ring
    · rintro ⟨t, rfl⟩; refine ⟨t₀ + t, ?_⟩; rw [ht₀]; ext i; simp; ring
  obtain ⟨v₁, hv₁, hℓ₁_eq⟩ := hdir ℓ₁ hℓ₁ hx₁
  obtain ⟨v₂, hv₂, hℓ₂_eq⟩ := hdir ℓ₂ hℓ₂ hx₂
  have hj1 := line_jets_eq_zero (fun t ↦ hℓ₁f _ (by rw [hℓ₁_eq]; exact ⟨t, rfl⟩))
  have hj2 := line_jets_eq_zero (fun t ↦ hℓ₂f _ (by rw [hℓ₂_eq]; exact ⟨t, rfl⟩))
  have hQ1 : MvPolynomial.eval x (polyA f) * v₁ 0 ^ 2 +
      2 * MvPolynomial.eval x (polyB f) * v₁ 0 * v₁ 1 +
      MvPolynomial.eval x (polyC f) * v₁ 1 ^ 2 = 0 := by
    have h := eval_hessian_tangent f x v₁ v₁ hj1.1 hj1.1
    rw [hj1.2.1, mul_zero] at h; linarith
  have hQ2 : MvPolynomial.eval x (polyA f) * v₂ 0 ^ 2 +
      2 * MvPolynomial.eval x (polyB f) * v₂ 0 * v₂ 1 +
      MvPolynomial.eval x (polyC f) * v₂ 1 ^ 2 = 0 := by
    have h := eval_hessian_tangent f x v₂ v₂ hj2.1 hj2.1
    rw [hj2.2.1, mul_zero] at h; linarith
  have hC1 : MvPolynomial.eval x (polyP0 f) * v₁ 0 ^ 3 +
      3 * MvPolynomial.eval x (polyP1 f) * v₁ 0 ^ 2 * v₁ 1 +
      3 * MvPolynomial.eval x (polyP2 f) * v₁ 0 * v₁ 1 ^ 2 +
      MvPolynomial.eval x (polyP3 f) * v₁ 1 ^ 3 = 0 := by
    have h := eval_cubic_tangent f x v₁ hj1.1
    rw [hj1.2.2, mul_zero] at h; exact h.symm
  have hC2 : MvPolynomial.eval x (polyP0 f) * v₂ 0 ^ 3 +
      3 * MvPolynomial.eval x (polyP1 f) * v₂ 0 ^ 2 * v₂ 1 +
      3 * MvPolynomial.eval x (polyP2 f) * v₂ 0 * v₂ 1 ^ 2 +
      MvPolynomial.eval x (polyP3 f) * v₂ 1 ^ 3 = 0 := by
    have h := eval_cubic_tangent f x v₂ hj2.1
    rw [hj2.2.2, mul_zero] at h; exact h.symm
  have hdet_ne : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0 := by
    intro hdet0
    have hproj1 : v₁ 0 ≠ 0 ∨ v₁ 1 ≠ 0 := by
      by_contra h0; push Not at h0
      have h1 := hj1.1; rw [Fin.sum_univ_three, h0.1, h0.2] at h1
      simp only [mul_zero, add_zero, zero_add] at h1
      have hv12 : v₁ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hfz
      apply hv₁; ext i; fin_cases i
      · exact h0.1
      · exact h0.2
      · exact hv12
    have hcol : ∃ lam : ℝ, v₂ 0 = lam * v₁ 0 ∧ v₂ 1 = lam * v₁ 1 := by
      rcases hproj1 with h0 | h1
      · refine ⟨v₂ 0 / v₁ 0, by rw [div_mul_cancel₀ _ h0], ?_⟩
        field_simp [h0]; linarith
      · refine ⟨v₂ 1 / v₁ 1, ?_, by rw [div_mul_cancel₀ _ h1]⟩
        field_simp [h1]; linarith
    rcases hcol with ⟨lam, hlam0, hlam1⟩
    have hlam2 : v₂ 2 = lam * v₁ 2 := by
      have h1 := hj1.1; have h2 := hj2.1
      rw [Fin.sum_univ_three] at h1 h2
      have hz : MvPolynomial.eval x (MvPolynomial.pderiv 2 f) * (v₂ 2 - lam * v₁ 2) = 0 := by
        rw [hlam0, hlam1] at h2; linear_combination h2 - lam * h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hfz)
    have hlam_ne : lam ≠ 0 := fun h0 ↦
      hv₂ (by ext i; fin_cases i <;> simp [hlam0, hlam1, hlam2, h0])
    apply hne; rw [hℓ₁_eq, hℓ₂_eq]; ext y; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, rfl⟩; refine ⟨t / lam, ?_⟩
      ext i; fin_cases i <;> simp [hlam0, hlam1, hlam2] <;> field_simp [hlam_ne]
    · rintro ⟨t, rfl⟩; refine ⟨t * lam, ?_⟩
      ext i; fin_cases i <;> simp [hlam0, hlam1, hlam2] <;> ring
  have hmain := two_directions_disc_pos_and_minors_zero hdet_ne hQ1 hQ2 hC1 hC2
  refine ⟨hmain.1, ?_, ?_⟩
  · simpa [polyG1] using hmain.2.1
  · simpa [polyG4] using hmain.2.2

/-! ### Section 3: Analytic Implicit Graph `z = φ(x, y)` -/

/-- Multivariate polynomial evaluation `(w, z) ↦ eval ![w 0, w 1, z] f` is real-analytic
everywhere. -/
theorem analyticAt_mvPolynomial_eval_prod (f : MvPolynomial (Fin 3) ℝ)
    (p : (Fin 2 → ℝ) × ℝ) :
    AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × ℝ ↦ MvPolynomial.eval ![q.1 0, q.1 1, q.2] f) p := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add g h hg hh =>
    simp only [map_add]
    exact hg.add hh
  | mul_X g i hg =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hg.mul ?_
    fin_cases i
    · exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)).analyticAt p
    · exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)).analyticAt p
    · exact (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).analyticAt p

/-- Near a point `x₀ ∈ Z(f)` with `∂₂ f(x₀) ≠ 0`, `Z(f)` is locally the graph `z = φ(x, y)` of a
real-analytic function `φ` on an open ball `Metric.ball ![x₀ 0, x₀ 1] r` with local uniqueness. -/
theorem exists_analytic_graph_ball {f : MvPolynomial (Fin 3) ℝ} {x₀ : Fin 3 → ℝ}
    (hf0 : MvPolynomial.eval x₀ f = 0)
    (hfz : MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f) ≠ 0) :
    ∃ (φ : (Fin 2 → ℝ) → ℝ) (r r_u : ℝ),
      0 < r ∧ 0 < r_u ∧ r ≤ r_u ∧
      φ ![x₀ 0, x₀ 1] = x₀ 2 ∧
      (∀ w ∈ Metric.ball ![x₀ 0, x₀ 1] r, ContDiffAt ℝ ⊤ φ w) ∧
      (∀ w ∈ Metric.ball ![x₀ 0, x₀ 1] r, MvPolynomial.eval ![w 0, w 1, φ w] f = 0) ∧
      (∀ w ∈ Metric.ball ![x₀ 0, x₀ 1] r,
        MvPolynomial.eval ![w 0, w 1, φ w] (MvPolynomial.pderiv 2 f) ≠ 0) ∧
      (∀ w ∈ Metric.ball ![x₀ 0, x₀ 1] r_u, ∀ z ∈ Metric.ball (x₀ 2) r_u,
        MvPolynomial.eval ![w 0, w 1, z] f = 0 → z = φ w) := by
  let w₀ : Fin 2 → ℝ := ![x₀ 0, x₀ 1]
  let F : (Fin 2 → ℝ) × ℝ → ℝ := fun q ↦ MvPolynomial.eval ![q.1 0, q.1 1, q.2] f
  have hF_an : AnalyticAt ℝ F (w₀, x₀ 2) := analyticAt_mvPolynomial_eval_prod f (w₀, x₀ 2)
  have hF0 : F (w₀, x₀ 2) = 0 := by
    have hpt : ![w₀ 0, w₀ 1, x₀ 2] = x₀ := by ext i; fin_cases i <;> rfl
    simpa [F, hpt] using hf0
  have hF_deriv : HasDerivAt (fun z : ℝ ↦ F (w₀, z))
      (MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f)) (x₀ 2) := by
    have h1 := hasDerivAt_eval_comp f (γ := fun z : ℝ ↦ ![w₀ 0, w₀ 1, z]) (v := ![0, 0, 1])
      (t₀ := x₀ 2) (fun i ↦ by
        fin_cases i
        · exact hasDerivAt_const (x₀ 2) (w₀ 0)
        · exact hasDerivAt_const (x₀ 2) (w₀ 1)
        · exact hasDerivAt_id' (x₀ 2))
    have hpt : ![w₀ 0, w₀ 1, x₀ 2] = x₀ := by ext i; fin_cases i <;> rfl
    simpa [F, Fin.sum_univ_three, hpt] using h1
  have hF_deriv_ne : deriv (fun z : ℝ ↦ F (w₀, z)) (x₀ 2) ≠ 0 := by
    rw [hF_deriv.deriv]; exact hfz
  obtain ⟨φ, hφ_an, hφ0, _, hiff⟩ :=
    hF_an.exists_analyticAt_eventually_eq_zero_iff hF0 hF_deriv_ne
  obtain ⟨r_u, hr_u, huniq⟩ := Metric.eventually_nhds_iff.mp hiff
  have hφ_cont : ContinuousAt φ w₀ := hφ_an.continuousAt
  have h_an_mem : {w | AnalyticAt ℝ φ w} ∈ nhds w₀ :=
    (isOpen_analyticAt ℝ φ).mem_nhds hφ_an
  have h_fz_cont : ContinuousAt
      (fun w : Fin 2 → ℝ ↦ MvPolynomial.eval ![w 0, w 1, φ w] (MvPolynomial.pderiv 2 f)) w₀ := by
    have hcont : Continuous
        (fun q : (Fin 2 → ℝ) × ℝ ↦
          MvPolynomial.eval ![q.1 0, q.1 1, q.2] (MvPolynomial.pderiv 2 f)) :=
      continuous_iff_continuousAt.mpr fun q ↦ (analyticAt_mvPolynomial_eval_prod _ q).continuousAt
    exact ContinuousAt.comp (f := fun w : Fin 2 → ℝ ↦ (w, φ w))
      (hcont.continuousAt (x := (w₀, φ w₀))) (continuousAt_id.prodMk hφ_cont)
  have h_fz_ne : MvPolynomial.eval ![w₀ 0, w₀ 1, φ w₀] (MvPolynomial.pderiv 2 f) ≠ 0 := by
    have hpt : ![w₀ 0, w₀ 1, φ w₀] = x₀ := by ext i; fin_cases i <;> simp [w₀, hφ0]
    rwa [hpt]
  have h_φ_ball : ∀ᶠ w in nhds w₀, dist (φ w) (x₀ 2) < r_u :=
    hφ_cont.eventually (by rw [hφ0]; exact Metric.ball_mem_nhds (x₀ 2) hr_u)
  have h_all : ∀ᶠ w in nhds w₀,
      AnalyticAt ℝ φ w ∧
      dist w w₀ < r_u ∧
      dist (φ w) (x₀ 2) < r_u ∧
      MvPolynomial.eval ![w 0, w 1, φ w] (MvPolynomial.pderiv 2 f) ≠ 0 := by
    filter_upwards [h_an_mem, Metric.ball_mem_nhds w₀ hr_u, h_φ_ball,
      h_fz_cont.eventually_ne h_fz_ne] with w hw1 hw2 hw3 hw4
    exact ⟨hw1, Metric.mem_ball.mp hw2, hw3, hw4⟩
  obtain ⟨r', hr', hall'⟩ := Metric.eventually_nhds_iff.mp h_all
  let r := min r' r_u
  have hr : 0 < r := lt_min hr' hr_u
  refine ⟨φ, r, r_u, hr, hr_u, min_le_right _ _, hφ0, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact (hall' (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))).1.contDiffAt
  · intro w hw
    have h1 := hall' (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))
    have hdist : dist (w, φ w) (w₀, x₀ 2) < r_u := by
      rw [Prod.dist_eq]; exact max_lt h1.2.1 h1.2.2.1
    exact (huniq hdist).mpr rfl
  · intro w hw
    exact (hall' (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))).2.2.2
  · intro w hw z hz hfz0
    have hdist : dist (w, z) (w₀, x₀ 2) < r_u := by
      rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hw) (Metric.mem_ball.mp hz)
    exact ((huniq hdist).mp hfz0).symm

/-! ### Section 4: Flat-Point Lemma -/

/-- **Flat-Point Lemma.** If `f ∈ ℝ[X₀, X₁, X₂]` is irreducible of total degree `≥ 2`, and
`x₀ ∈ Z(f)` satisfies `∂₂ f(x₀) ≠ 0`, then `f` cannot divide all three second-fundamental-form
polynomials `polyA f, polyB f, polyC f`. -/
theorem not_dvd_all_flat_of_two_le {f : MvPolynomial (Fin 3) ℝ}
    (hf_irr : Irreducible f) (hf_deg : 2 ≤ f.totalDegree)
    {x₀ : Fin 3 → ℝ} (hx₀ : MvPolynomial.eval x₀ f = 0)
    (hfz : MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f) ≠ 0) :
    ¬ (f ∣ polyA f ∧ f ∣ polyB f ∧ f ∣ polyC f) := by
  rintro ⟨⟨QA, hQA⟩, ⟨QB, hQB⟩, ⟨QC, hQC⟩⟩
  obtain ⟨φ, r, _, hr, _, _, hφ0, hφ_cd, hφ_f, hφ_fz, _⟩ := exists_analytic_graph_ball hx₀ hfz
  let w₀ : Fin 2 → ℝ := ![x₀ 0, x₀ 1]
  have haff : ∀ w ∈ Metric.ball w₀ r,
      φ w = x₀ 2 -
        (MvPolynomial.eval x₀ (MvPolynomial.pderiv 0 f) /
          MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f)) * (w 0 - x₀ 0) -
        (MvPolynomial.eval x₀ (MvPolynomial.pderiv 1 f) /
          MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f)) * (w 1 - x₀ 1) := by
    intro w hw
    let u : Fin 2 → ℝ := w - w₀
    let ray : ℝ → (Fin 2 → ℝ) := fun t ↦ w₀ + t • u
    let Γ : ℝ → (Fin 3 → ℝ) := fun t ↦ ![ray t 0, ray t 1, φ (ray t)]
    have hdist_u : dist w w₀ < r := Metric.mem_ball.mp hw
    obtain ⟨ε, hε, hray_mem⟩ : ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) (1 + ε), ray t ∈ Metric.ball w₀ r := by
      by_cases hu0 : ‖u‖ = 0
      · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
        have : u = 0 := norm_eq_zero.mp hu0
        simp [ray, this, Metric.mem_ball_self hr]
      · have hnorm_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
        have hnorm_lt : ‖u‖ < r := by simpa [u, dist_eq_norm] using hdist_u
        let ε := (r - ‖u‖) / (2 * ‖u‖)
        have hε : 0 < ε := div_pos (by linarith) (by positivity)
        refine ⟨ε, hε, fun t ht ↦ ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : ray t - w₀ = t • u := by simp [ray]
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have habs : |t| < 1 + ε := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
        have h1 : (1 + ε) * ‖u‖ = (r + ‖u‖) / 2 := by
          dsimp [ε]; field_simp [ne_of_gt hnorm_pos]; ring
        have h2 : |t| * ‖u‖ < (1 + ε) * ‖u‖ := mul_lt_mul_of_pos_right habs hnorm_pos
        linarith
    have hray_coord : ∀ (t : ℝ) (j : Fin 2), HasDerivAt (fun s ↦ ray s j) (u j) t := fun t j ↦ by
      have h1 : (fun s : ℝ ↦ ray s j) = fun s : ℝ ↦ w₀ j + s * u j := by ext s; simp [ray]
      rw [h1]
      simpa using (hasDerivAt_const t (w₀ j)).fun_add ((hasDerivAt_id' t).mul_const (u j))
    let g1 : ℝ → ℝ := fun t ↦
      -(MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 0 f) * u 0 +
        MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 1 f) * u 1) /
      MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f)
    have hg_deriv : ∀ t ∈ Set.Ioo (-ε) (1 + ε), HasDerivAt (fun s ↦ φ (ray s)) (g1 t) t := by
      intro t ht
      have hcd := hφ_cd (ray t) (hray_mem t ht)
      have hray_d : HasDerivAt ray u t := by
        simpa [ray] using (hasDerivAt_const t w₀).fun_add ((hasDerivAt_id' t).smul_const u)
      have hφ_d : HasDerivAt (fun s ↦ φ (ray s)) (fderiv ℝ φ (ray t) u) t :=
        (hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hray_d
      have hΓ_d : ∀ i : Fin 3,
          HasDerivAt (fun s ↦ Γ s i) (![u 0, u 1, fderiv ℝ φ (ray t) u] i) t := fun i ↦ by
        match i with
        | 0 => exact hray_coord t 0
        | 1 => exact hray_coord t 1
        | 2 => exact hφ_d
      have hf_d := hasDerivAt_eval_comp f hΓ_d
      have hf_0 : HasDerivAt (fun s ↦ MvPolynomial.eval (Γ s) f) 0 t := by
        have hloc : (fun s ↦ MvPolynomial.eval (Γ s) f) =ᶠ[nhds t] fun _ ↦ 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          exact hφ_f (ray s) (hray_mem s hs)
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc
      have heq := hf_d.unique hf_0
      rw [Fin.sum_univ_three] at heq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at heq
      have hfz_t : MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) ≠ 0 :=
        hφ_fz (ray t) (hray_mem t ht)
      have hval : fderiv ℝ φ (ray t) u = g1 t := by
        dsimp [g1]; field_simp [hfz_t]; linarith
      rwa [← hval]
    have hg1_deriv0 : ∀ t ∈ Set.Ioo (-ε) (1 + ε), HasDerivAt g1 0 t := by
      intro t ht
      have hΓ_d : ∀ i : Fin 3, HasDerivAt (fun s ↦ Γ s i) (![u 0, u 1, g1 t] i) t := fun i ↦ by
        match i with
        | 0 => exact hray_coord t 0
        | 1 => exact hray_coord t 1
        | 2 => exact hg_deriv t ht
      have hfz_t : MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) ≠ 0 :=
        hφ_fz (ray t) (hray_mem t ht)
      have hnum : HasDerivAt
          (fun s ↦ -(MvPolynomial.eval (Γ s) (MvPolynomial.pderiv 0 f) * u 0 +
            MvPolynomial.eval (Γ s) (MvPolynomial.pderiv 1 f) * u 1))
          (-((∑ j : Fin 3, MvPolynomial.eval (Γ t)
                (MvPolynomial.pderiv j (MvPolynomial.pderiv 0 f)) * ![u 0, u 1, g1 t] j) * u 0 +
            (∑ j : Fin 3, MvPolynomial.eval (Γ t)
                (MvPolynomial.pderiv j (MvPolynomial.pderiv 1 f)) * ![u 0, u 1, g1 t] j) * u 1))
          t :=
        (((hasDerivAt_eval_comp (MvPolynomial.pderiv 0 f) hΓ_d).mul_const (u 0)).fun_add
          ((hasDerivAt_eval_comp (MvPolynomial.pderiv 1 f) hΓ_d).mul_const (u 1))).fun_neg
      have hden := hasDerivAt_eval_comp (MvPolynomial.pderiv 2 f) hΓ_d
      have hquot := hnum.fun_div hden hfz_t
      have hv_tan : ∑ i : Fin 3, MvPolynomial.eval (Γ t) (MvPolynomial.pderiv i f) *
          ![u 0, u 1, g1 t] i = 0 := by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        dsimp [g1]; field_simp [hfz_t]; ring
      have hA0 : MvPolynomial.eval (Γ t) (polyA f) = 0 := by
        rw [hQA, map_mul, hφ_f (ray t) (hray_mem t ht), zero_mul]
      have hB0 : MvPolynomial.eval (Γ t) (polyB f) = 0 := by
        rw [hQB, map_mul, hφ_f (ray t) (hray_mem t ht), zero_mul]
      have hC0 : MvPolynomial.eval (Γ t) (polyC f) = 0 := by
        rw [hQC, map_mul, hφ_f (ray t) (hray_mem t ht), zero_mul]
      have hH0 : ∑ i : Fin 3, ∑ j : Fin 3,
          MvPolynomial.eval (Γ t) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
            ![u 0, u 1, g1 t] i * ![u 0, u 1, g1 t] j = 0 := by
        have h := eval_hessian_tangent f (Γ t) ![u 0, u 1, g1 t] ![u 0, u 1, g1 t] hv_tan hv_tan
        rw [hA0, hB0, hC0] at h
        simp only [zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hfz_t)
      have hderiv_zero :
          (-((∑ j : Fin 3, MvPolynomial.eval (Γ t)
                (MvPolynomial.pderiv j (MvPolynomial.pderiv 0 f)) * ![u 0, u 1, g1 t] j) * u 0 +
            (∑ j : Fin 3, MvPolynomial.eval (Γ t)
                (MvPolynomial.pderiv j (MvPolynomial.pderiv 1 f)) * ![u 0, u 1, g1 t] j) * u 1) *
            MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) -
          -(MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 0 f) * u 0 +
            MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 1 f) * u 1) *
            (∑ j : Fin 3, MvPolynomial.eval (Γ t)
                (MvPolynomial.pderiv j (MvPolynomial.pderiv 2 f)) * ![u 0, u 1, g1 t] j)) /
          MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) ^ 2 = 0 := by
        have hg1_mul : -(MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 0 f) * u 0 +
            MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 1 f) * u 1) =
            g1 t * MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) := by
          dsimp [g1]; field_simp [hfz_t]
        rw [hg1_mul]
        have hnum_eq :
            -((∑ j : Fin 3, MvPolynomial.eval (Γ t)
                  (MvPolynomial.pderiv j (MvPolynomial.pderiv 0 f)) * ![u 0, u 1, g1 t] j) * u 0 +
              (∑ j : Fin 3, MvPolynomial.eval (Γ t)
                  (MvPolynomial.pderiv j (MvPolynomial.pderiv 1 f)) * ![u 0, u 1, g1 t] j) * u 1) *
              MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) -
            g1 t * MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) *
              (∑ j : Fin 3, MvPolynomial.eval (Γ t)
                  (MvPolynomial.pderiv j (MvPolynomial.pderiv 2 f)) * ![u 0, u 1, g1 t] j) =
            -(MvPolynomial.eval (Γ t) (MvPolynomial.pderiv 2 f) *
              (∑ i : Fin 3, ∑ j : Fin 3,
                MvPolynomial.eval (Γ t) (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) *
                  ![u 0, u 1, g1 t] i * ![u 0, u 1, g1 t] j)) := by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
        rw [hnum_eq, hH0, mul_zero, neg_zero, zero_div]
      rwa [hderiv_zero] at hquot
    have hg1_const : ∀ t ∈ Set.Ioo (-ε) (1 + ε), g1 t = g1 0 := fun t ht ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hg1_deriv0 s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hg1_deriv0 s hs).deriv) ht ⟨by linarith, by linarith⟩
    have hdiff_d : ∀ t ∈ Set.Ioo (-ε) (1 + ε),
        HasDerivAt (fun s ↦ φ (ray s) - s * g1 0) 0 t := fun t ht ↦ by
      have h1 := (hg_deriv t ht).fun_sub ((hasDerivAt_id' t).mul_const (g1 0))
      rw [hg1_const t ht, one_mul, sub_self] at h1; exact h1
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hdiff_d s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hdiff_d s hs).deriv)
      (show (1 : ℝ) ∈ Set.Ioo (-ε) (1 + ε) from ⟨by linarith, by linarith⟩)
      (show (0 : ℝ) ∈ Set.Ioo (-ε) (1 + ε) from ⟨by linarith, by linarith⟩)
    have hray1 : ray 1 = w := by simp [ray, u]
    have hray0 : ray 0 = w₀ := by simp [ray]
    have hΓ0 : Γ 0 = x₀ := by ext i; fin_cases i <;> simp [Γ, ray, w₀, hφ0]
    simp only [hray1, hray0, one_mul, zero_mul, sub_zero] at hconst
    rw [hφ0] at hconst
    have hg10 : g1 0 = -(MvPolynomial.eval x₀ (MvPolynomial.pderiv 0 f) * (w 0 - x₀ 0) +
        MvPolynomial.eval x₀ (MvPolynomial.pderiv 1 f) * (w 1 - x₀ 1)) /
        MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f) := by
      simp only [g1, hΓ0, u, w₀, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hg10] at hconst
    linarith [show -(MvPolynomial.eval x₀ (MvPolynomial.pderiv 0 f) * (w 0 - x₀ 0) +
        MvPolynomial.eval x₀ (MvPolynomial.pderiv 1 f) * (w 1 - x₀ 1)) /
        MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f) =
      -(MvPolynomial.eval x₀ (MvPolynomial.pderiv 0 f) /
        MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f)) * (w 0 - x₀ 0) -
      (MvPolynomial.eval x₀ (MvPolynomial.pderiv 1 f) /
        MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f)) * (w 1 - x₀ 1) by ring]
  let a := MvPolynomial.eval x₀ (MvPolynomial.pderiv 0 f) /
    MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f)
  let b := MvPolynomial.eval x₀ (MvPolynomial.pderiv 1 f) /
    MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 f)
  let c := x₀ 2 + a * x₀ 0 + b * x₀ 1
  let L : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 2 + MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b * MvPolynomial.X 1 - MvPolynomial.C c
  have hpderiv2_ne : MvPolynomial.pderiv 2 f ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hfz; exact hfz rfl
  have hL_van : ∀ w ∈ Metric.ball w₀ r, MvPolynomial.eval ![w 0, w 1, φ w] L = 0 := fun w hw ↦ by
    have h := haff w hw
    simp only [L, a, b, c, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linarith
  have hdvd : f ∣ L := dvd_of_vanish_on_graph_ball hf_irr hpderiv2_ne hr hφ_f hL_van
  have hL_ne : L ≠ 0 := by
    intro h0
    have h1 := congr_arg (MvPolynomial.eval ![0, 0, c + 1]) h0
    simp only [L, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_zero, add_zero, map_zero] at h1
    linarith
  have hL_deg : L.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  rcases hdvd with ⟨Q, hQ⟩
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hL_ne (by rw [hQ, h0, mul_zero])
  have htd := MvPolynomial.totalDegree_mul_of_isDomain hf_irr.ne_zero hQ_ne
  rw [← hQ] at htd
  omega

/-! ### Section 5: Nonzero Degree `≤ 2` Polynomial Vanishing at 9 Points -/

/-- Any 9 points in `ℝ³` lie in the zero set of a nonzero polynomial of total degree `≤ 2`. -/
theorem exists_nonzero_deg_le_two_vanish_nine (q : Fin 9 → (Fin 3 → ℝ)) :
    ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
      ∀ k : Fin 9, MvPolynomial.eval (q k) Q = 0 := by
  let exps : Fin 10 → (Fin 3 →₀ ℕ) :=
    ![0,
      Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1,
      Finsupp.single 0 2, Finsupp.single 1 2, Finsupp.single 2 2,
      Finsupp.single 0 1 + Finsupp.single 1 1,
      Finsupp.single 0 1 + Finsupp.single 2 1,
      Finsupp.single 1 1 + Finsupp.single 2 1]
  have hexps_inj : Function.Injective exps := by
    intro i j hij
    have hval := fun m : Fin 3 ↦ congr_arg (fun s : Fin 3 →₀ ℕ ↦ s m) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (
      have h0 := hval 0; have h1 := hval 1; have h2 := hval 2
      simp [exps] at h0 h1 h2)
  have hexps_deg : ∀ i : Fin 10, (exps i).sum (fun _ e ↦ e) ≤ 2 := by
    intro i
    have hsum : (exps i).sum (fun _ e ↦ e) = (exps i) 0 + (exps i) 1 + (exps i) 2 := by
      rw [Finsupp.sum_fintype _ (fun _ e ↦ e) (fun _ ↦ rfl), Fin.sum_univ_three]
    rw [hsum]; fin_cases i <;> simp [exps]
  let mon (i : Fin 10) : MvPolynomial (Fin 3) ℝ := MvPolynomial.monomial (exps i) 1
  let evMap : (Fin 10 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) :=
    { toFun := fun c k ↦ ∑ i : Fin 10, c i * MvPolynomial.eval (q k) (mon i)
      map_add' := fun c₁ c₂ ↦ by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext k; simp [mul_assoc, Finset.mul_sum] }
  have hlt : Module.finrank ℝ (Fin 9 → ℝ) < Module.finrank ℝ (Fin 10 → ℝ) := by simp
  have hker_ne : LinearMap.ker evMap ≠ ⊥ := by
    intro hbot
    have h := LinearMap.finrank_range_add_finrank_ker evMap
    rw [hbot, finrank_bot, add_zero] at h
    have hle : Module.finrank ℝ (LinearMap.range evMap) ≤ Module.finrank ℝ (Fin 9 → ℝ) :=
      Submodule.finrank_le _
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let Q : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 10, MvPolynomial.C (c i) * mon i
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro hQ0
    apply hc_ne; ext i
    have hc_i := congr_arg (fun P : MvPolynomial (Fin 3) ℝ ↦ P.coeff (exps i)) hQ0
    rw [AddMonoidAlgebra.coeff_zero] at hc_i
    have hsum_coeff : Q.coeff (exps i) = c i := by
      simp only [Q, mon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact ite_eq_right fun h ↦ hji (hexps_inj h)
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum_coeff] at hc_i
    exact hc_i
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add, mon]
    exact (MvPolynomial.totalDegree_monomial_le (exps i) 1).trans (hexps_deg i)
  · intro k
    have hk := congr_fun (LinearMap.mem_ker.mp hc_mem) k
    simpa [Q, evMap, map_sum, map_mul, MvPolynomial.eval_C] using hk

end PaperLib.Configuration
