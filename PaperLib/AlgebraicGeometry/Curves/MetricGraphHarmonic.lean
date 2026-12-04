/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import PaperLib.AlgebraicGeometry.Curves.BalancedMultidegree

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Piecewise Polynomial Harmonic Analysis on Rationally Metrized Dual Graphs

This module develops continuous piecewise polynomial functions on rationally metrized dual graphs
`(G, len)` (`G : TauCeti.DualGraph ι`, `len : G.Edge → ℚ`), the algebraic polynomial antiderivative
and definite integral on `ℚ[X]`, the metric-graph Laplacian $\nabla^2$, the graph
integration-by-parts energy identity, uniqueness and constancy of harmonic functions on connected
dual graphs, and explicit evaluations on `cycle 3` and `thetaGraph`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TauCeti.DualGraph.polyAntideriv`, `TauCeti.DualGraph.polyIntegral`: `ℚ`-linear algebraic
  antiderivative and definite integral on `Polynomial ℚ`.
* `TauCeti.DualGraph.EdgePolyFun`, `TauCeti.DualGraph.constEdgePolyFun`: continuous piecewise
  polynomial functions on `(G, len)`, equipped with `AddCommGroup` and `Module ℚ` instances,
  and constant piecewise polynomial functions.
* `TauCeti.DualGraph.laplacianEdge`, `TauCeti.DualGraph.laplacianVertex`: edge second-derivative
  component $-g_e''$ and vertex inward-normal slope discrepancy
  $\sum_{t(e)=v} g_e'(\ell(e)) - \sum_{s(e)=v} g_e'(0)$ of $\nabla^2(g)$.
* `TauCeti.DualGraph.nonHarmonicEdgePolyFunTheta`: continuous piecewise quadratic function on
  `thetaGraph` with unit edge lengths.

## Main results

* `TauCeti.DualGraph.polyAntideriv_deriv`, `TauCeti.DualGraph.polyIntegral_deriv`,
  `TauCeti.DualGraph.polyIntegral_deriv_mul_add_mul_deriv`,
  `TauCeti.DualGraph.polyIntegral_mul_deriv`, `TauCeti.DualGraph.polyIntegral_sq_nonneg`,
  `TauCeti.DualGraph.polyIntegral_sq_eq_zero_iff`: fundamental theorem of calculus, algebraic
  integration by parts, nonnegativity, and definiteness of `polyIntegral` on squares.
* `TauCeti.DualGraph.sum_mul_laplacianVertex_add_sum_polyIntegral_laplacianEdge`: graph
  integration-by-parts Dirichlet energy identity.
* `TauCeti.DualGraph.eq_const_of_laplacian_eq_zero`,
  `TauCeti.DualGraph.eq_of_laplacian_eq_of_vertexVal_eq`: kernel of $\nabla^2$ on connected dual
  graphs consists of constant functions, so `g` is uniquely determined by $\nabla^2(g)$ and its
  value at one vertex.
* `TauCeti.DualGraph.natDegree_edgePoly_le_one_of_laplacianEdge_eq_zero`,
  `TauCeti.DualGraph.eq_const_of_subsingleton_vertex_of_laplacianEdge_eq_zero`: affine-linearity
  when edge Laplacians vanish and constancy on single-vertex dual graphs.
* `TauCeti.DualGraph.laplacian_constEdgePolyFun_cycle_three`,
  `TauCeti.DualGraph.laplacian_nonHarmonicEdgePolyFunTheta`: positive and negative Laplacian
  evaluations on `cycle 3` and `thetaGraph`.

## References

* M. Baker and X. Faber, *Metric properties of the tropical Abel–Jacobi map*,
  J. Algebraic Combin. **33** (2011), 349–381, `doi:10.1007/s10801-010-0247-3`.
* M. H. Baker and S. Norine, *Riemann–Roch and Abel–Jacobi theory on a finite graph*,
  Adv. Math. **215** (2007), no. 2, 766–788, `doi:10.1016/j.aim.2007.04.012`.
* M. Baker and S. Norine, *Harmonic morphisms and hyperelliptic graphs*,
  Int. Math. Res. Not. IMRN (2011), no. 15, 2914–2955, `doi:10.1093/imrn/rnp037`.
* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris, *Geometry of Algebraic Curves:
  Volume I*, Grundlehren Math. Wiss. **267**, Springer-Verlag, New York, 1985,
  `doi:10.1007/978-1-4757-5323-3`.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York, 1977, `doi:10.1007/978-1-4757-3849-0`.

## Tags

metric graph, dual graph, harmonic function, graph Laplacian, Dirichlet energy
-/

public section

namespace TauCeti

namespace DualGraph

open Finset Polynomial

universe u v

/-! ### Algebraic polynomial antiderivative and definite integral over `ℚ` -/

section PolyIntegral

/-- Formal algebraic antiderivative on `Polynomial ℚ`, sending `∑ aₙ Xⁿ` to
`∑ (aₙ / (n + 1)) X^(n + 1)`. -/
@[expose] noncomputable def polyAntideriv : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ where
  toFun p := p.sum fun n c ↦ C (c / ((n : ℚ) + 1)) * X ^ (n + 1)
  map_add' p q := by
    rw [sum_add_index] <;>
      simp only [zero_div, map_zero, zero_mul, add_div, map_add, add_mul, forall_const]
  map_smul' a p := by
    dsimp
    rw [sum_smul_index _ _ _ (fun _ ↦ by simp), Polynomial.smul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    simp [smul_eq_C_mul, mul_div_assoc, mul_assoc]

/-- Definitional formula for `polyAntideriv`. -/
lemma polyAntideriv_def (p : Polynomial ℚ) :
    polyAntideriv p = p.sum fun n c ↦ C (c / ((n : ℚ) + 1)) * X ^ (n + 1) := rfl

@[simp, grind =]
lemma polyAntideriv_zero : polyAntideriv (0 : Polynomial ℚ) = 0 := polyAntideriv.map_zero

@[simp, grind =]
lemma polyAntideriv_add (p q : Polynomial ℚ) :
    polyAntideriv (p + q) = polyAntideriv p + polyAntideriv q := polyAntideriv.map_add p q

@[simp, grind =]
lemma polyAntideriv_neg (p : Polynomial ℚ) :
    polyAntideriv (-p) = -polyAntideriv p := polyAntideriv.map_neg p

@[simp, grind =]
lemma polyAntideriv_sub (p q : Polynomial ℚ) :
    polyAntideriv (p - q) = polyAntideriv p - polyAntideriv q := polyAntideriv.map_sub p q

@[simp, grind =]
lemma eval_zero_polyAntideriv (p : Polynomial ℚ) : (polyAntideriv p).eval 0 = 0 := by
  rw [polyAntideriv_def, eval_sum]
  exact sum_eq_zero fun n _ ↦ by simp [pow_succ]

/-- Fundamental theorem of calculus for `polyAntideriv`: `(polyAntideriv p).derivative = p`. -/
@[simp, grind =]
theorem polyAntideriv_deriv (p : Polynomial ℚ) : (polyAntideriv p).derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [polyAntideriv_add, derivative_add, hp, hq]
  | monomial n a =>
    rw [polyAntideriv_def, sum_monomial_index _ _ (by simp), derivative_C_mul_X_pow]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hn,
      C_mul_X_pow_eq_monomial]

/-- Algebraic definite integral $\int_a^b p(x)\,dx := P(b) - P(a)$ on `Polynomial ℚ`. -/
@[expose] noncomputable def polyIntegral (p : Polynomial ℚ) (a b : ℚ) : ℚ :=
  (polyAntideriv p).eval b - (polyAntideriv p).eval a

/-- Definitional formula for `polyIntegral`. -/
lemma polyIntegral_def (p : Polynomial ℚ) (a b : ℚ) :
    polyIntegral p a b = (polyAntideriv p).eval b - (polyAntideriv p).eval a := rfl

@[simp, grind =]
lemma polyIntegral_zero (a b : ℚ) : polyIntegral (0 : Polynomial ℚ) a b = 0 := by
  simp [polyIntegral_def]

@[simp, grind =]
lemma polyIntegral_add (p q : Polynomial ℚ) (a b : ℚ) :
    polyIntegral (p + q) a b = polyIntegral p a b + polyIntegral q a b := by
  simp only [polyIntegral_def, polyAntideriv_add, eval_add]; ring

@[simp, grind =]
lemma polyIntegral_neg (p : Polynomial ℚ) (a b : ℚ) :
    polyIntegral (-p) a b = -polyIntegral p a b := by
  simp only [polyIntegral_def, polyAntideriv_neg, eval_neg]; ring

@[simp, grind =]
lemma polyIntegral_sub (p q : Polynomial ℚ) (a b : ℚ) :
    polyIntegral (p - q) a b = polyIntegral p a b - polyIntegral q a b := by
  simp only [polyIntegral_def, polyAntideriv_sub, eval_sub]; ring

@[simp, grind =]
lemma polyIntegral_smul (c : ℚ) (p : Polynomial ℚ) (a b : ℚ) :
    polyIntegral (c • p) a b = c * polyIntegral p a b := by
  rw [polyIntegral_def, polyIntegral_def, polyAntideriv.map_smul, smul_eq_C_mul]
  simp only [eval_mul, eval_C]; ring

/-- Definite integral of a derivative: $\int_a^b p'(x)\,dx = p(b) - p(a)$. -/
@[simp, grind =]
theorem polyIntegral_deriv (p : Polynomial ℚ) (a b : ℚ) :
    polyIntegral p.derivative a b = p.eval b - p.eval a := by
  have hderiv : (polyAntideriv p.derivative - p).derivative = 0 := by
    rw [derivative_sub, polyAntideriv_deriv, sub_self]
  have hC : polyAntideriv p.derivative - p = C ((polyAntideriv p.derivative - p).coeff 0) :=
    eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hderiv)
  have hsub : polyAntideriv p.derivative = C ((polyAntideriv p.derivative - p).coeff 0) + p :=
    eq_add_of_sub_eq hC
  rw [polyIntegral_def, hsub]
  simp only [eval_add, eval_C]; ring

/-- Algebraic integration by parts on `Polynomial ℚ`:
$\int_a^b (p' q + p q')\,dx = p(b) q(b) - p(a) q(a)$. -/
theorem polyIntegral_deriv_mul_add_mul_deriv (p q : Polynomial ℚ) (a b : ℚ) :
    polyIntegral (p.derivative * q + p * q.derivative) a b =
      p.eval b * q.eval b - p.eval a * q.eval a := by
  rw [← derivative_mul, polyIntegral_deriv, eval_mul, eval_mul]

/-- Algebraic integration by parts isolating $\int_a^b p q'\,dx$:
$\int_a^b p(x) q'(x)\,dx = p(b) q(b) - p(a) q(a) - \int_a^b p'(x) q(x)\,dx$. -/
theorem polyIntegral_mul_deriv (p q : Polynomial ℚ) (a b : ℚ) :
    polyIntegral (p * q.derivative) a b =
      p.eval b * q.eval b - p.eval a * q.eval a - polyIntegral (p.derivative * q) a b := by
  have h := polyIntegral_deriv_mul_add_mul_deriv p q a b
  rw [polyIntegral_add] at h
  linarith

private lemma eval_map_ratCast (q : Polynomial ℚ) (x : ℚ) :
    (q.map (algebraMap ℚ ℝ)).eval (x : ℝ) = ((q.eval x : ℚ) : ℝ) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (algebraMap ℚ ℝ) x

private lemma ratCast_polyIntegral_sq (p : Polynomial ℚ) (a b : ℚ) :
    (polyIntegral (p ^ 2) a b : ℝ) =
      ((polyAntideriv (p ^ 2)).map (algebraMap ℚ ℝ)).eval (b : ℝ) -
        ((polyAntideriv (p ^ 2)).map (algebraMap ℚ ℝ)).eval (a : ℝ) := by
  rw [polyIntegral_def, Rat.cast_sub, eval_map_ratCast, eval_map_ratCast]

private lemma hasDerivAt_map_polyAntideriv_sq (p : Polynomial ℚ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((polyAntideriv (p ^ 2)).map (algebraMap ℚ ℝ)).eval t)
      ((p.map (algebraMap ℚ ℝ)).eval x ^ 2) x := by
  have hp : ((polyAntideriv (p ^ 2)).map (algebraMap ℚ ℝ)).derivative =
      (p.map (algebraMap ℚ ℝ)) ^ 2 := by
    rw [derivative_map, polyAntideriv_deriv, Polynomial.map_pow]
  have h := ((polyAntideriv (p ^ 2)).map (algebraMap ℚ ℝ)).hasDerivAt x
  rwa [hp, Polynomial.eval_pow] at h

private lemma monotone_eval_map_polyAntideriv_sq (p : Polynomial ℚ) :
    Monotone (fun t : ℝ ↦ ((polyAntideriv (p ^ 2)).map (algebraMap ℚ ℝ)).eval t) :=
  monotone_of_hasDerivAt_nonneg (hasDerivAt_map_polyAntideriv_sq p) fun _ ↦ sq_nonneg _

/-- Nonnegativity of $\int_a^b p(x)^2\,dx$ for $a \le b$. -/
theorem polyIntegral_sq_nonneg (p : Polynomial ℚ) {a b : ℚ} (hab : a ≤ b) :
    0 ≤ polyIntegral (p ^ 2) a b := by
  have hle := monotone_eval_map_polyAntideriv_sq p (Rat.cast_le.mpr hab)
  exact Rat.cast_nonneg.mp (by rw [ratCast_polyIntegral_sq]; linarith)

/-- Strict positivity / definiteness of $\int_a^b p(x)^2\,dx$: when $a < b$,
$\int_a^b p(x)^2\,dx = 0 \iff p = 0$. -/
theorem polyIntegral_sq_eq_zero_iff (p : Polynomial ℚ) {a b : ℚ} (hab : a < b) :
    polyIntegral (p ^ 2) a b = 0 ↔ p = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hp ↦ by simp [hp]⟩
  -- Step 1: Monotonicity of the real antiderivative `P` on `[a, b]` forces `P` to be constant.
  let P : Polynomial ℝ := (polyAntideriv (p ^ 2)).map (algebraMap ℚ ℝ)
  have hmono : Monotone (fun t : ℝ ↦ P.eval t) := monotone_eval_map_polyAntideriv_sq p
  have hPaPb : P.eval (a : ℝ) = P.eval (b : ℝ) := by
    have h0 : (polyIntegral (p ^ 2) a b : ℝ) = 0 := by exact_mod_cast hzero
    rw [ratCast_polyIntegral_sq] at h0
    linarith
  have hconst : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), P.eval x = P.eval (a : ℝ) := fun x hx ↦ by
    have h1 : P.eval (a : ℝ) ≤ P.eval x := hmono hx.1
    have h2 : P.eval x ≤ P.eval (b : ℝ) := hmono hx.2
    linarith
  -- Step 2: Differentiate `P` on the nonempty open interval `(a, b)` to vanish `p` there.
  have hderiv0 : ∀ x ∈ Set.Ioo (a : ℝ) (b : ℝ), (p.map (algebraMap ℚ ℝ)).eval x = 0 := by
    intro x hx
    have hnhds : Set.Ioo (a : ℝ) (b : ℝ) ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
    have hev : (fun t ↦ P.eval t) =ᶠ[nhds x] fun _ ↦ P.eval (a : ℝ) :=
      Filter.eventually_of_mem hnhds fun t ht ↦ hconst t ⟨ht.1.le, ht.2.le⟩
    have hd : HasDerivAt (fun _ : ℝ ↦ P.eval (a : ℝ))
        ((p.map (algebraMap ℚ ℝ)).eval x ^ 2) x :=
      (hasDerivAt_map_polyAntideriv_sq p x).congr_of_eventuallyEq hev.symm
    exact sq_eq_zero_iff.mp (hd.unique (hasDerivAt_const x (P.eval (a : ℝ))))
  -- Step 3: Infinitely many roots in `(a, b)` force `p = 0`.
  have hmap0 : p.map (algebraMap ℚ ℝ) = 0 := by
    by_contra hne
    have hfin : ((p.map (algebraMap ℚ ℝ)).roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    have hinf : (Set.Ioo (a : ℝ) (b : ℝ)).Infinite := Set.Ioo_infinite (Rat.cast_lt.mpr hab)
    obtain ⟨x, hxIoo, hxroot⟩ := (hinf.sdiff hfin).nonempty
    exact (by simpa [mem_roots hne] using hxroot : (p.map (algebraMap ℚ ℝ)).eval x ≠ 0)
      (hderiv0 x hxIoo)
  exact Polynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective _) (by simpa using hmap0)

end PolyIntegral

/-! ### Continuous piecewise polynomial functions and graph Laplacian $\nabla^2$ -/

section EdgePolyFun

variable {ι : Type v} (G : DualGraph.{u, v} ι) (len : G.Edge → ℚ)

/-- Continuous piecewise polynomial function on a rationally metrized dual graph `(G, len)`,
assigning rational values `vertexVal v` to vertices and polynomials `edgePoly e : ℚ[X]` to
oriented edges `[0, len e]` matching at both endpoints. -/
@[ext]
structure EdgePolyFun where
  /-- Rational value at each vertex of `G`. -/
  vertexVal : G.Vertex → ℚ
  /-- Polynomial restriction along each oriented edge `e`, parametrized on `[0, len e]`. -/
  edgePoly : G.Edge → Polynomial ℚ
  /-- Continuity at the source endpoint `0` of each edge `e`. -/
  eval_zero : ∀ e, (edgePoly e).eval 0 = vertexVal (G.endpoint e 0)
  /-- Continuity at the target endpoint `len e` of each edge `e`. -/
  eval_len : ∀ e, (edgePoly e).eval (len e) = vertexVal (G.endpoint e 1)

namespace EdgePolyFun

variable {G len}

/-- The zero piecewise polynomial function on `(G, len)`. -/
noncomputable instance instZero : Zero (EdgePolyFun G len) where
  zero := ⟨0, 0, fun _ ↦ by simp, fun _ ↦ by simp⟩

@[simp, grind =]
lemma zero_vertexVal (v : G.Vertex) : (0 : EdgePolyFun G len).vertexVal v = 0 := rfl

@[simp, grind =]
lemma zero_edgePoly (e : G.Edge) : (0 : EdgePolyFun G len).edgePoly e = 0 := rfl

/-- Pointwise addition of piecewise polynomial functions on `(G, len)`. -/
noncomputable instance instAdd : Add (EdgePolyFun G len) where
  add f g :=
    { vertexVal := f.vertexVal + g.vertexVal
      edgePoly := f.edgePoly + g.edgePoly
      eval_zero := fun e ↦ by simp [f.eval_zero e, g.eval_zero e]
      eval_len := fun e ↦ by simp [f.eval_len e, g.eval_len e] }

@[simp, grind =]
lemma add_vertexVal (f g : EdgePolyFun G len) (v : G.Vertex) :
    (f + g).vertexVal v = f.vertexVal v + g.vertexVal v := rfl

@[simp, grind =]
lemma add_edgePoly (f g : EdgePolyFun G len) (e : G.Edge) :
    (f + g).edgePoly e = f.edgePoly e + g.edgePoly e := rfl

/-- Pointwise negation of piecewise polynomial functions on `(G, len)`. -/
noncomputable instance instNeg : Neg (EdgePolyFun G len) where
  neg f :=
    { vertexVal := -f.vertexVal
      edgePoly := -f.edgePoly
      eval_zero := fun e ↦ by simp [f.eval_zero e]
      eval_len := fun e ↦ by simp [f.eval_len e] }

@[simp, grind =]
lemma neg_vertexVal (f : EdgePolyFun G len) (v : G.Vertex) :
    (-f).vertexVal v = -f.vertexVal v := rfl

@[simp, grind =]
lemma neg_edgePoly (f : EdgePolyFun G len) (e : G.Edge) :
    (-f).edgePoly e = -f.edgePoly e := rfl

/-- Pointwise subtraction of piecewise polynomial functions on `(G, len)`. -/
noncomputable instance instSub : Sub (EdgePolyFun G len) where
  sub f g :=
    { vertexVal := f.vertexVal - g.vertexVal
      edgePoly := f.edgePoly - g.edgePoly
      eval_zero := fun e ↦ by simp [f.eval_zero e, g.eval_zero e]
      eval_len := fun e ↦ by simp [f.eval_len e, g.eval_len e] }

@[simp, grind =]
lemma sub_vertexVal (f g : EdgePolyFun G len) (v : G.Vertex) :
    (f - g).vertexVal v = f.vertexVal v - g.vertexVal v := rfl

@[simp, grind =]
lemma sub_edgePoly (f g : EdgePolyFun G len) (e : G.Edge) :
    (f - g).edgePoly e = f.edgePoly e - g.edgePoly e := rfl

/-- Rational scalar multiplication on piecewise polynomial functions on `(G, len)`. -/
noncomputable instance instSMulRat : SMul ℚ (EdgePolyFun G len) where
  smul c f :=
    { vertexVal := c • f.vertexVal
      edgePoly := fun e ↦ C c * f.edgePoly e
      eval_zero := fun e ↦ by simp [f.eval_zero e]
      eval_len := fun e ↦ by simp [f.eval_len e] }

@[simp, grind =]
lemma smul_vertexVal (c : ℚ) (f : EdgePolyFun G len) (v : G.Vertex) :
    (c • f).vertexVal v = c * f.vertexVal v := rfl

@[simp, grind =]
lemma smul_edgePoly (c : ℚ) (f : EdgePolyFun G len) (e : G.Edge) :
    (c • f).edgePoly e = C c * f.edgePoly e := rfl

/-- `AddCommGroup` structure on continuous piecewise polynomial functions on `(G, len)`. -/
noncomputable instance instAddCommGroup : AddCommGroup (EdgePolyFun G len) where
  add_assoc f g h := by ext <;> simp [add_assoc]
  zero_add f := by ext <;> simp
  add_zero f := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext <;> simp
  add_comm f g := by ext <;> simp [add_comm]
  sub_eq_add_neg f g := by ext <;> simp [sub_eq_add_neg]

/-- `ℚ`-vector space structure on continuous piecewise polynomial functions on `(G, len)`. -/
noncomputable instance instModuleRat : Module ℚ (EdgePolyFun G len) where
  one_smul f := by ext <;> simp
  mul_smul a b f := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a f g := by ext <;> simp [mul_add]
  add_smul a b f := by ext <;> simp [add_mul]
  zero_smul f := by ext <;> simp

end EdgePolyFun

/-- Constant piecewise polynomial function on `(G, len)` taking value `c : ℚ` everywhere. -/
@[expose] noncomputable def constEdgePolyFun (c : ℚ) : EdgePolyFun G len where
  vertexVal _ := c
  edgePoly _ := C c
  eval_zero _ := by simp
  eval_len _ := by simp

/-- Definitional formula for `constEdgePolyFun`. -/
lemma constEdgePolyFun_def (c : ℚ) :
    constEdgePolyFun G len c = ⟨fun _ ↦ c, fun _ ↦ C c, fun _ ↦ by simp, fun _ ↦ by simp⟩ :=
  rfl

@[simp, grind =]
lemma constEdgePolyFun_vertexVal (c : ℚ) (v : G.Vertex) :
    (constEdgePolyFun G len c).vertexVal v = c := rfl

@[simp, grind =]
lemma constEdgePolyFun_edgePoly (c : ℚ) (e : G.Edge) :
    (constEdgePolyFun G len c).edgePoly e = C c := rfl

@[simp, grind =]
lemma constEdgePolyFun_zero : constEdgePolyFun G len 0 = 0 := by ext <;> simp

/-- Edge component of the metric-graph Laplacian $\nabla^2(g)$ on `e`:
$-g_e''(x) \in \mathbb{Q}[X]$. -/
@[expose] noncomputable def laplacianEdge {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (g : EdgePolyFun G len) (e : G.Edge) : Polynomial ℚ :=
  -(g.edgePoly e).derivative.derivative

/-- Definitional formula for `laplacianEdge`. -/
lemma laplacianEdge_def {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (g : EdgePolyFun G len) (e : G.Edge) :
    laplacianEdge g e = -(g.edgePoly e).derivative.derivative := rfl

@[simp, grind =]
lemma laplacianEdge_zero {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ} (e : G.Edge) :
    laplacianEdge (0 : EdgePolyFun G len) e = 0 := by simp [laplacianEdge_def]

@[simp, grind =]
lemma laplacianEdge_add {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (f g : EdgePolyFun G len) (e : G.Edge) :
    laplacianEdge (f + g) e = laplacianEdge f e + laplacianEdge g e := by
  simp only [laplacianEdge_def, EdgePolyFun.add_edgePoly, derivative_add]; ring

@[simp, grind =]
lemma laplacianEdge_neg {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (g : EdgePolyFun G len) (e : G.Edge) :
    laplacianEdge (-g) e = -laplacianEdge g e := by
  simp only [laplacianEdge_def, EdgePolyFun.neg_edgePoly, derivative_neg, neg_neg]

@[simp, grind =]
lemma laplacianEdge_sub {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (f g : EdgePolyFun G len) (e : G.Edge) :
    laplacianEdge (f - g) e = laplacianEdge f e - laplacianEdge g e := by
  simp only [laplacianEdge_def, EdgePolyFun.sub_edgePoly, derivative_sub]; ring

@[simp, grind =]
lemma laplacianEdge_smul {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (c : ℚ) (g : EdgePolyFun G len) (e : G.Edge) :
    laplacianEdge (c • g) e = C c * laplacianEdge g e := by
  simp only [laplacianEdge_def, EdgePolyFun.smul_edgePoly, derivative_C_mul]; ring

@[simp, grind =]
lemma laplacianEdge_constEdgePolyFun (c : ℚ) (e : G.Edge) :
    laplacianEdge (constEdgePolyFun G len c) e = 0 := by simp [laplacianEdge_def]

/-- Vertex component of the metric-graph Laplacian $\nabla^2(g)$ at `v` (inward-normal sign
matching the positive-semidefinite Dirichlet energy pairing):
$\sum_{t(e)=v} g_e'(\ell(e)) - \sum_{s(e)=v} g_e'(0)$. -/
@[expose] noncomputable def laplacianVertex {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (g : EdgePolyFun G len) (v : G.Vertex) : ℚ :=
  ∑ e : G.Edge,
    ((if G.endpoint e 1 = v then (g.edgePoly e).derivative.eval (len e) else 0) -
     (if G.endpoint e 0 = v then (g.edgePoly e).derivative.eval 0 else 0))

/-- Definitional formula for `laplacianVertex`. -/
lemma laplacianVertex_def {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (g : EdgePolyFun G len) (v : G.Vertex) :
    laplacianVertex g v = ∑ e : G.Edge,
      ((if G.endpoint e 1 = v then (g.edgePoly e).derivative.eval (len e) else 0) -
       (if G.endpoint e 0 = v then (g.edgePoly e).derivative.eval 0 else 0)) := rfl

@[simp, grind =]
lemma laplacianVertex_zero {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ} (v : G.Vertex) :
    laplacianVertex (0 : EdgePolyFun G len) v = 0 := by simp [laplacianVertex_def]

@[simp, grind =]
lemma laplacianVertex_add {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (f g : EdgePolyFun G len) (v : G.Vertex) :
    laplacianVertex (f + g) v = laplacianVertex f v + laplacianVertex g v := by
  simp only [laplacianVertex_def, EdgePolyFun.add_edgePoly, derivative_add, eval_add,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

@[simp, grind =]
lemma laplacianVertex_neg {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (g : EdgePolyFun G len) (v : G.Vertex) :
    laplacianVertex (-g) v = -laplacianVertex g v := by
  simp only [laplacianVertex_def, EdgePolyFun.neg_edgePoly, derivative_neg, eval_neg,
    ← sum_neg_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

@[simp, grind =]
lemma laplacianVertex_sub {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (f g : EdgePolyFun G len) (v : G.Vertex) :
    laplacianVertex (f - g) v = laplacianVertex f v - laplacianVertex g v := by
  simp only [laplacianVertex_def, EdgePolyFun.sub_edgePoly, derivative_sub, eval_sub,
    ← sum_sub_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

@[simp, grind =]
lemma laplacianVertex_smul {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}
    (c : ℚ) (g : EdgePolyFun G len) (v : G.Vertex) :
    laplacianVertex (c • g) v = c * laplacianVertex g v := by
  simp only [laplacianVertex_def, EdgePolyFun.smul_edgePoly, derivative_C_mul, eval_mul, eval_C,
    mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

@[simp, grind =]
lemma laplacianVertex_constEdgePolyFun (c : ℚ) (v : G.Vertex) :
    laplacianVertex (constEdgePolyFun G len c) v = 0 := by simp [laplacianVertex_def]

end EdgePolyFun

/-! ### Integration-by-parts energy identity and uniqueness of harmonic functions -/

section EnergyAndUniqueness

variable {ι : Type v} {G : DualGraph.{u, v} ι} {len : G.Edge → ℚ}

private lemma sum_vertex_mul_laplacianVertex (f g : EdgePolyFun G len) :
    ∑ v : G.Vertex, f.vertexVal v * laplacianVertex g v =
      ∑ e : G.Edge,
        (f.vertexVal (G.endpoint e 1) * (g.edgePoly e).derivative.eval (len e) -
         f.vertexVal (G.endpoint e 0) * (g.edgePoly e).derivative.eval 0) := by
  simp_rw [laplacianVertex_def, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

/-- **Graph integration-by-parts (Dirichlet energy) identity:**
for any two continuous piecewise polynomial functions `f, g` on `(G, len)`,
$$\sum_{v \in V} f(v)\,(\nabla^2 g)_v
  + \sum_{e \in E} \int_0^{\ell(e)} f_e(x)\,(\nabla^2 g)_e(x)\,dx
  = \sum_{e \in E} \int_0^{\ell(e)} f_e'(x)\,g_e'(x)\,dx.$$ -/
theorem sum_mul_laplacianVertex_add_sum_polyIntegral_laplacianEdge (f g : EdgePolyFun G len) :
    (∑ v : G.Vertex, f.vertexVal v * laplacianVertex g v) +
        (∑ e : G.Edge, polyIntegral (f.edgePoly e * laplacianEdge g e) 0 (len e)) =
      ∑ e : G.Edge,
        polyIntegral ((f.edgePoly e).derivative * (g.edgePoly e).derivative) 0 (len e) := by
  rw [sum_vertex_mul_laplacianVertex, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  have hibp := polyIntegral_mul_deriv (f.edgePoly e) (g.edgePoly e).derivative 0 (len e)
  rw [f.eval_zero e, f.eval_len e] at hibp
  have hneg : polyIntegral (f.edgePoly e * laplacianEdge g e) 0 (len e) =
      -polyIntegral (f.edgePoly e * (g.edgePoly e).derivative.derivative) 0 (len e) := by
    rw [laplacianEdge_def, mul_neg, polyIntegral_neg]
  linarith

/-- On a connected dual graph `G` with positive edge lengths `∀ e, 0 < len e`, any continuous
piecewise polynomial function `g` satisfying $\nabla^2 g = 0$ is constant across all edges and
vertices. -/
theorem eq_const_of_laplacian_eq_zero (hlen : ∀ e, 0 < len e) {g : EdgePolyFun G len}
    (hEdge : ∀ e, laplacianEdge g e = 0) (hVert : ∀ v, laplacianVertex g v = 0)
    (v₀ : G.Vertex) : g = constEdgePolyFun G len (g.vertexVal v₀) := by
  -- Step 1: Apply the Dirichlet energy identity to `f = g` to vanish all edge energy integrals.
  have henergy := sum_mul_laplacianVertex_add_sum_polyIntegral_laplacianEdge g g
  have hsum0 : (∑ e : G.Edge, polyIntegral ((g.edgePoly e).derivative ^ 2) 0 (len e)) = 0 := by
    have hv0 : (∑ v : G.Vertex, g.vertexVal v * laplacianVertex g v) = 0 :=
      sum_eq_zero fun v _ ↦ by simp [hVert v]
    have he0 : (∑ e : G.Edge, polyIntegral (g.edgePoly e * laplacianEdge g e) 0 (len e)) = 0 :=
      sum_eq_zero fun e _ ↦ by simp [hEdge e]
    simp_rw [sq]
    linarith
  -- Step 2: Positivity of `polyIntegral` on squares forces each edge polynomial to be constant.
  have hderiv0 : ∀ e : G.Edge, (g.edgePoly e).derivative = 0 := by
    intro e
    have hnn : ∀ e' ∈ (univ : Finset G.Edge),
        0 ≤ polyIntegral ((g.edgePoly e').derivative ^ 2) 0 (len e') :=
      fun e' _ ↦ polyIntegral_sq_nonneg _ (hlen e').le
    have he_int : polyIntegral ((g.edgePoly e).derivative ^ 2) 0 (len e) = 0 :=
      (sum_eq_zero_iff_of_nonneg hnn).mp hsum0 e (mem_univ e)
    exact (polyIntegral_sq_eq_zero_iff _ (hlen e)).mp he_int
  have hedge_const : ∀ e : G.Edge, g.edgePoly e = C (g.vertexVal (G.endpoint e 0)) := by
    intro e
    have hc : g.edgePoly e = C ((g.edgePoly e).coeff 0) :=
      eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp (hderiv0 e))
    have h0 := g.eval_zero e
    rw [hc, eval_C] at h0
    rw [hc, h0]
  -- Step 3: Propagate constancy across vertices using connectivity of `G`.
  have hend_eq : ∀ e : G.Edge, g.vertexVal (G.endpoint e 0) = g.vertexVal (G.endpoint e 1) := by
    intro e
    have h1 := g.eval_len e
    rw [hedge_const e, eval_C] at h1
    exact h1
  have hvert_const : ∀ w : G.Vertex, g.vertexVal w = g.vertexVal v₀ := by
    intro w
    induction G.connected v₀ w with
    | refl => rfl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hend_eq e).symm.trans ih
      · exact (hend_eq e).trans ih
  refine EdgePolyFun.ext (funext hvert_const) (funext fun e ↦ ?_)
  rw [hedge_const e, hvert_const (G.endpoint e 0), constEdgePolyFun_edgePoly]

/-- **Uniqueness theorem for the metric-graph Laplacian $\nabla^2$:**
on a connected dual graph `G` with positive edge lengths `∀ e, 0 < len e`, a continuous piecewise
polynomial function `g` is uniquely determined by $\nabla^2(g)$ and its value at any base vertex
`v₀`. -/
theorem eq_of_laplacian_eq_of_vertexVal_eq (hlen : ∀ e, 0 < len e)
    {g₁ g₂ : EdgePolyFun G len} (hEdge : ∀ e, laplacianEdge g₁ e = laplacianEdge g₂ e)
    (hVert : ∀ v, laplacianVertex g₁ v = laplacianVertex g₂ v)
    (v₀ : G.Vertex) (hv₀ : g₁.vertexVal v₀ = g₂.vertexVal v₀) : g₁ = g₂ := by
  have hdiff := eq_const_of_laplacian_eq_zero hlen (g := g₁ - g₂)
    (fun e ↦ by simp [hEdge e]) (fun v ↦ by simp [hVert v]) v₀
  have hv0_diff : (g₁ - g₂).vertexVal v₀ = 0 := by simp [hv₀]
  rw [hv0_diff, constEdgePolyFun_zero] at hdiff
  exact sub_eq_zero.mp hdiff

/-- If the edge Laplacian $(\nabla^2 g)_e = -g_e''$ vanishes on an edge `e`, then `g.edgePoly e`
is affine-linear ($\deg(g_e) \le 1$). -/
theorem natDegree_edgePoly_le_one_of_laplacianEdge_eq_zero {g : EdgePolyFun G len} {e : G.Edge}
    (h : laplacianEdge g e = 0) : (g.edgePoly e).natDegree ≤ 1 := by
  rw [laplacianEdge_def, neg_eq_zero] at h
  have hdeg_deriv : (g.edgePoly e).derivative.natDegree = 0 := derivative_eq_zero.mp h
  rw [natDegree_derivative] at hdeg_deriv
  omega

private lemma edgePoly_derivative_eq_zero_of_natDegree_le_one {p : Polynomial ℚ} {l : ℚ}
    (hl : l ≠ 0) (hdeg : p.natDegree ≤ 1) (heq : p.eval 0 = p.eval l) : p.derivative = 0 := by
  let a : ℚ := p.coeff 0
  let b : ℚ := p.coeff 1
  have hab : p = C a + C b * X := by
    ext n
    match n with
    | 0 => simp [a]
    | 1 => simp [b]
    | n + 2 =>
      have hgt : p.natDegree < n + 2 := by omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
  rw [hab] at heq
  simp only [eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero] at heq
  have hb0 : b = 0 := (mul_eq_zero.mp (by linarith : b * l = 0)).resolve_right hl
  rw [hab, hb0, C_0, zero_mul, add_zero, derivative_C]

/-- On a single-vertex dual graph (`Subsingleton G.Vertex`), every continuous piecewise polynomial
function with vanishing edge Laplacian (`∀ e, laplacianEdge g e = 0`) is globally constant. -/
theorem eq_const_of_subsingleton_vertex_of_laplacianEdge_eq_zero [Subsingleton G.Vertex]
    (hlen : ∀ e, 0 < len e) {g : EdgePolyFun G len} (hEdge : ∀ e, laplacianEdge g e = 0)
    (v₀ : G.Vertex) : g = constEdgePolyFun G len (g.vertexVal v₀) := by
  have hVert : ∀ v : G.Vertex, laplacianVertex g v = 0 := by
    intro v
    rw [laplacianVertex_def]
    refine sum_eq_zero fun e _ ↦ ?_
    have hdeg1 : (g.edgePoly e).natDegree ≤ 1 :=
      natDegree_edgePoly_le_one_of_laplacianEdge_eq_zero (hEdge e)
    have heq : (g.edgePoly e).eval 0 = (g.edgePoly e).eval (len e) := by
      rw [g.eval_zero e, g.eval_len e, Subsingleton.elim (G.endpoint e 0) (G.endpoint e 1)]
    have hderiv := edgePoly_derivative_eq_zero_of_natDegree_le_one (hlen e).ne' hdeg1 heq
    simp [hderiv]
  exact eq_const_of_laplacian_eq_zero hlen hEdge hVert v₀

end EnergyAndUniqueness

/-! ### Explicit evaluations on `cycle 3` and `thetaGraph` -/

section Evaluations

/-- On `cycle 3` with unit edge lengths, every constant function
`constEdgePolyFun (cycle 3) (fun _ ↦ 1) c` has vanishing edge and vertex Laplacians. -/
theorem laplacian_constEdgePolyFun_cycle_three (c : ℚ) :
    (∀ e, laplacianEdge (constEdgePolyFun (cycle 3) (fun _ ↦ 1) c) e = 0) ∧
    (∀ v, laplacianVertex (constEdgePolyFun (cycle 3) (fun _ ↦ 1) c) v = 0) :=
  ⟨fun e ↦ laplacianEdge_constEdgePolyFun _ _ c e,
   fun v ↦ laplacianVertex_constEdgePolyFun _ _ c v⟩

/-- Non-harmonic continuous piecewise quadratic function on `thetaGraph` with unit edge lengths,
equal to `0` at vertex `0`, `1` at vertex `1`, and `X ^ 2` along every edge. -/
@[expose] noncomputable def nonHarmonicEdgePolyFunTheta :
    EdgePolyFun thetaGraph (fun _ ↦ (1 : ℚ)) where
  vertexVal v := if v = 0 then 0 else 1
  edgePoly _ := X ^ 2
  eval_zero _ := by simp
  eval_len _ := by simp

/-- On `thetaGraph` with unit edge lengths, `nonHarmonicEdgePolyFunTheta` has nonzero edge
Laplacian `-C 2` on every edge and nonzero vertex Laplacian `6` at vertex `1`. -/
theorem laplacian_nonHarmonicEdgePolyFunTheta :
    (∀ e, laplacianEdge nonHarmonicEdgePolyFunTheta e = -C 2) ∧
    laplacianVertex nonHarmonicEdgePolyFunTheta 1 = 6 ∧
    (∀ e, laplacianEdge nonHarmonicEdgePolyFunTheta e ≠ 0) ∧
    laplacianVertex nonHarmonicEdgePolyFunTheta 1 ≠ 0 := by
  have hEdge : ∀ e, laplacianEdge nonHarmonicEdgePolyFunTheta e = -C 2 := fun e ↦ by
    rw [laplacianEdge_def]
    change -(X ^ 2 : Polynomial ℚ).derivative.derivative = -C 2
    simp only [derivative_X_sq, derivative_C_mul, derivative_X, mul_one]
  have hVert : laplacianVertex nonHarmonicEdgePolyFunTheta 1 = 6 := by
    rw [laplacianVertex_def]
    simp only [nonHarmonicEdgePolyFunTheta, Fin.sum_univ_three]
    norm_num
  exact ⟨hEdge, hVert, fun e ↦ by rw [hEdge e]; simp, by norm_num [hVert]⟩

end Evaluations

end DualGraph

end TauCeti
