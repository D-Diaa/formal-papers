/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.LagrangeCurve
public import Mathlib.Algebra.Polynomial.Div

import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceQuadricRank.PreComb
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Universal Rational Comb Parameter Space and Exact Polynomial Division

Constructs the affine parameter type `PaperLib.AlgebraicGeometry.CombParam r s` for `s` rational
normal curve teeth meeting the Veronese spine `R₀`, the universal Lagrange curve matrices `univG`,
their specialization and uniqueness properties, the distinctness polynomial `combDistinctPoly`, and
the universal exact polynomial division `univP = univL * univQ` with degree bound `≤ r - 2` for any
quadric `Q` vanishing on the Veronese curve.

## Main definitions

* `PaperLib.AlgebraicGeometry.CombParam`, `PaperLib.AlgebraicGeometry.combSpineVar`,
  `PaperLib.AlgebraicGeometry.combToothVar`: parameter coordinates and multivariate variables for
  `s` teeth.
* `PaperLib.AlgebraicGeometry.univE`, `PaperLib.AlgebraicGeometry.univW`,
  `PaperLib.AlgebraicGeometry.univG`: universal Vandermonde frame, adjugate weights, and Lagrange
  curve matrix.
* `PaperLib.AlgebraicGeometry.univP`, `PaperLib.AlgebraicGeometry.univL`,
  `PaperLib.AlgebraicGeometry.univQ`: universal quadric pullback polynomial, monic node polynomial,
  and quotient polynomial.
* `PaperLib.AlgebraicGeometry.combDistinctPoly`: universal parameter distinctness polynomial.

## Main results

* `PaperLib.AlgebraicGeometry.univG_eval_props`,
  `PaperLib.AlgebraicGeometry.eq_smul_univG_of_hits`: specialization properties and uniqueness up
  to nonzero scalar of `univG`.
* `PaperLib.AlgebraicGeometry.univL_monic`, `PaperLib.AlgebraicGeometry.univQ_def`,
  `PaperLib.AlgebraicGeometry.univP_map_eval`, `PaperLib.AlgebraicGeometry.univL_map_eval`:
  monicity, definitional quotient identity, and specialization formulas.
* `PaperLib.AlgebraicGeometry.combDistinctPoly_ne_zero`,
  `PaperLib.AlgebraicGeometry.combDistinctPoly_eval_injective`: nonvanishing over integral domains
  and induced parameter injectivity.
* `PaperLib.AlgebraicGeometry.univ_div_exact`: exactness of `univP = univL * univQ` and degree
  bound `(univQ k r s i Q).natDegree ≤ r - 2` in `(MvPolynomial (CombParam r s) k)[X]` over any
  commutative ring `k`, proved under standard Lean axioms.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995.
* I. M. Gelfand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994.
* J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics 133, Springer,
  1992.
* A. Hirschowitz, *Sur la postulation générique des courbes rationnelles*, Acta Math. 146 (1981),
  209–230.
-/

public section

open scoped BigOperators Polynomial

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section UniversalParam

/-- Affine parameter type for `s` rational normal curve teeth meeting the Veronese spine `R₀`:
each tooth `i` has `r + 2` spine parameters (`Sum.inl`) and `r + 1` finite tooth parameters
(`Sum.inr`). -/
abbrev CombParam (r s : ℕ) := Fin s × (Fin (r + 2) ⊕ Fin (r + 1))

/-- Spine parameter variable `b_{i,m}` in `MvPolynomial (CombParam r s) k`. -/
noncomputable def combSpineVar (k : Type*) [CommSemiring k] (r s : ℕ)
    (i : Fin s) (m : Fin (r + 2)) : MvPolynomial (CombParam r s) k :=
  MvPolynomial.X (i, Sum.inl m)

/-- Evaluating the spine variable `combSpineVar k r s i m` at `ξ` yields `ξ (i, Sum.inl m)`. -/
@[simp]
theorem combSpineVar_eval {k : Type*} [CommSemiring k] (r s : ℕ)
    (i : Fin s) (m : Fin (r + 2)) (ξ : CombParam r s → k) :
    MvPolynomial.eval ξ (combSpineVar k r s i m) = ξ (i, Sum.inl m) :=
  MvPolynomial.eval_X _

/-- Tooth parameter variable `a_{i,m}` in `MvPolynomial (CombParam r s) k`. -/
noncomputable def combToothVar (k : Type*) [CommSemiring k] (r s : ℕ)
    (i : Fin s) (m : Fin (r + 1)) : MvPolynomial (CombParam r s) k :=
  MvPolynomial.X (i, Sum.inr m)

/-- Evaluating the tooth variable `combToothVar k r s i m` at `ξ` yields `ξ (i, Sum.inr m)`. -/
@[simp]
theorem combToothVar_eval {k : Type*} [CommSemiring k] (r s : ℕ)
    (i : Fin s) (m : Fin (r + 1)) (ξ : CombParam r s → k) :
    MvPolynomial.eval ξ (combToothVar k r s i m) = ξ (i, Sum.inr m) :=
  MvPolynomial.eval_X _

/-- Universal Vandermonde frame matrix `E_i` for tooth `i`. -/
noncomputable def univE (k : Type*) [CommRing k] (r s : ℕ) (i : Fin s) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (CombParam r s) k) :=
  Matrix.of fun d m ↦ veroneseHom r 1 (combSpineVar k r s i m.castSucc) d

/-- Universal adjugate weights `w_i = E_i.adjugate * veroneseHom r 1 b_{i,last}`. -/
noncomputable def univW (k : Type*) [CommRing k] (r s : ℕ) (i : Fin s) :
    Fin (r + 1) → MvPolynomial (CombParam r s) k :=
  (univE k r s i).adjugate.mulVec (veroneseHom r 1 (combSpineVar k r s i (Fin.last (r + 1))))

/-- Universal Lagrange curve matrix `G_i` for tooth `i`. -/
noncomputable def univG (k : Type*) [CommRing k] (r s : ℕ) (i : Fin s) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (CombParam r s) k) :=
  lagrangeCurveMat r (univE k r s i) (univW k r s i) (combToothVar k r s i)

private theorem univE_map_eval {k : Type*} [CommRing k] (r s : ℕ) (i : Fin s)
    (ξ : CombParam r s → k) :
    (univE k r s i).map (MvPolynomial.eval ξ) =
      Matrix.of fun d m ↦ veroneseHom r 1 (ξ (i, Sum.inl m.castSucc)) d := by
  ext d m
  simp only [univE, Matrix.map_apply, Matrix.of_apply, veroneseHom_apply, combSpineVar,
    map_mul, map_pow, map_one, MvPolynomial.eval_X]

private theorem univW_eval {k : Type*} [CommRing k] (r s : ℕ) (i : Fin s)
    (ξ : CombParam r s → k) :
    (fun m ↦ MvPolynomial.eval ξ (univW k r s i m)) =
      ((univE k r s i).map (MvPolynomial.eval ξ)).adjugate.mulVec
        (veroneseHom r 1 (ξ (i, Sum.inl (Fin.last (r + 1))))) := by
  ext m
  simp only [univW, Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hadj : MvPolynomial.eval ξ ((univE k r s i).adjugate m d) =
      ((univE k r s i).map (MvPolynomial.eval ξ)).adjugate m d := by
    have h := congrFun
      (congrFun (RingHom.map_adjugate (MvPolynomial.eval ξ) (univE k r s i)) m) d
    simpa using h
  rw [hadj]
  simp only [veroneseHom_apply, combSpineVar, map_mul, map_pow, map_one, MvPolynomial.eval_X]

private theorem univG_map_eval {k : Type*} [CommRing k] (r s : ℕ) (i : Fin s)
    (ξ : CombParam r s → k) :
    (univG k r s i).map (MvPolynomial.eval ξ) =
      lagrangeCurveMat r ((univE k r s i).map (MvPolynomial.eval ξ))
        (fun m ↦ MvPolynomial.eval ξ (univW k r s i m))
        (fun m ↦ ξ (i, Sum.inr m)) := by
  simpa [univG, combToothVar] using
    lagrangeCurveMat_map (MvPolynomial.eval ξ) r (univE k r s i) (univW k r s i)
      (combToothVar k r s i)

/-- Nondegeneracy and node-incidence properties of `(univG k r s i).map (eval ξ)` whenever the
spine and tooth parameters for tooth `i` are injective. -/
theorem univG_eval_props {k : Type*} [Field k] {r s : ℕ} (i : Fin s)
    (ξ : CombParam r s → k)
    (hb : Function.Injective fun m : Fin (r + 2) ↦ ξ (i, Sum.inl m))
    (ha : Function.Injective fun m : Fin (r + 1) ↦ ξ (i, Sum.inr m)) :
    let Eξ := (univE k r s i).map (MvPolynomial.eval ξ)
    let wξ := fun m ↦ MvPolynomial.eval ξ (univW k r s i m)
    let Gξ := (univG k r s i).map (MvPolynomial.eval ξ)
    Eξ.det ≠ 0 ∧ (∀ m, wξ m ≠ 0) ∧ Gξ.det ≠ 0 ∧
    (∀ m : Fin (r + 1), ∃ c : k, c ≠ 0 ∧
      Gξ.mulVec (veroneseHom r (ξ (i, Sum.inr m)) 1) =
        c • veroneseHom r 1 (ξ (i, Sum.inl m.castSucc))) ∧
    (Gξ.mulVec (veroneseHom r 1 0) =
      Eξ.det • veroneseHom r 1 (ξ (i, Sum.inl (Fin.last (r + 1))))) := by
  intro Eξ wξ Gξ
  have hE_eq : Eξ = Matrix.of fun d m ↦ veroneseHom r 1 (ξ (i, Sum.inl m.castSucc)) d :=
    univE_map_eval r s i ξ
  have hT : Eξ =
      (Matrix.vandermonde fun m : Fin (r + 1) ↦ ξ (i, Sum.inl m.castSucc)).transpose := by
    rw [hE_eq]; ext d m; simp [Matrix.vandermonde, veroneseHom_apply]
  have hE_det : Eξ.det ≠ 0 := by
    rw [hT, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    exact Fin.castSucc_injective _ (hb hab)
  have hEw : Eξ.mulVec wξ = Eξ.det • veroneseHom r 1 (ξ (i, Sum.inl (Fin.last (r + 1)))) := by
    change Eξ.mulVec (fun m ↦ MvPolynomial.eval ξ (univW k r s i m)) = _
    rw [univW_eval]
    change Eξ.mulVec (Eξ.adjugate.mulVec _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hw_ne : ∀ m, wξ m ≠ 0 := vandermonde_weight_ne_zero
    (fun m : Fin (r + 1) ↦ ξ (i, Sum.inl m.castSucc))
    (fun a b hab ↦ Fin.castSucc_injective _ (hb hab))
    (ξ (i, Sum.inl (Fin.last (r + 1))))
    (fun m h ↦ Fin.castSucc_ne_last m (hb h))
    wξ (by ext d; simpa [hT, Matrix.det_transpose, veroneseHom_apply] using congrFun hEw d)
  have hG_eq : Gξ = lagrangeCurveMat r Eξ wξ (fun m ↦ ξ (i, Sum.inr m)) :=
    univG_map_eval r s i ξ
  have hG_det : Gξ.det ≠ 0 := by
    rw [hG_eq]
    exact lagrangeCurveMat_det_ne_zero r Eξ wξ _ hE_det hw_ne ha
  refine ⟨hE_det, hw_ne, hG_det, fun m ↦ ?_, ?_⟩
  · rw [hG_eq, lagrangeCurveMat_at_param]
    refine ⟨wξ m * ∏ j ∈ Finset.univ.erase m, (ξ (i, Sum.inr m) - ξ (i, Sum.inr j)),
      mul_ne_zero (hw_ne m) (Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (ha h).symm), ?_⟩
    have hcol : Eξ.col m = veroneseHom r 1 (ξ (i, Sum.inl m.castSucc)) := by
      rw [hE_eq]; ext d; rfl
    rw [hcol]
  · rw [hG_eq, lagrangeCurveMat_at_inf, hEw]

/-- Every invertible matrix `g` (`g.det ≠ 0`) meeting `R₀` at `ξ(i, inl m)` via parameters
`ξ(i, inr m)` and `(1, 0)` is a nonzero scalar multiple of `(univG k r s i).map (eval ξ)`. -/
theorem eq_smul_univG_of_hits {k : Type*} [Field k] [Infinite k] {r s : ℕ} (i : Fin s)
    (ξ : CombParam r s → k) (g : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (hg_det : g.det ≠ 0)
    (hb : Function.Injective fun m : Fin (r + 2) ↦ ξ (i, Sum.inl m))
    (ha : Function.Injective fun m : Fin (r + 1) ↦ ξ (i, Sum.inr m))
    (hfin : ∀ m : Fin (r + 1), ∃ c : k,
      g.mulVec (veroneseHom r (ξ (i, Sum.inr m)) 1) =
        c • veroneseHom r 1 (ξ (i, Sum.inl m.castSucc)))
    (hinf : ∃ c : k,
      g.mulVec (veroneseHom r 1 0) =
        c • veroneseHom r 1 (ξ (i, Sum.inl (Fin.last (r + 1))))) :
    ∃ c : k, c ≠ 0 ∧ g = c • (univG k r s i).map (MvPolynomial.eval ξ) := by
  obtain ⟨hE_det, _, _, _, hGinf⟩ := univG_eval_props i ξ hb ha
  obtain ⟨c₀, hc₀_eq⟩ := hinf
  let Eξ := (univE k r s i).map (MvPolynomial.eval ξ)
  let wξ := fun m ↦ MvPolynomial.eval ξ (univW k r s i m)
  have hEw : Eξ.mulVec wξ = Eξ.det • veroneseHom r 1 (ξ (i, Sum.inl (Fin.last (r + 1)))) := by
    rw [← lagrangeCurveMat_at_inf r Eξ wξ (fun m ↦ ξ (i, Sum.inr m)), ← univG_map_eval]
    exact hGinf
  have hinf' : g.mulVec (veroneseHom r 1 0) = (c₀ * Eξ.det⁻¹) • Eξ.mulVec wξ := by
    rw [hEw, smul_smul, mul_assoc, inv_mul_cancel₀ hE_det, mul_one, hc₀_eq]
  have hfin' : ∀ m : Fin (r + 1), ∃ c : k,
      g.mulVec (veroneseHom r (ξ (i, Sum.inr m)) 1) = c • Eξ.col m := by
    intro m
    obtain ⟨c, hc⟩ := hfin m
    refine ⟨c, ?_⟩
    have hcol : Eξ.col m = veroneseHom r 1 (ξ (i, Sum.inl m.castSucc)) := by
      dsimp only [Eξ]; rw [univE_map_eval]; ext d; rfl
    rw [hcol, hc]
  have heq :=
    eq_smul_lagrangeCurveMat r g Eξ wξ (fun m ↦ ξ (i, Sum.inr m)) hE_det ha hfin' hinf'
  rw [← univG_map_eval] at heq
  have hc_ne : c₀ * Eξ.det⁻¹ ≠ 0 := by
    intro h0
    have hg0 : g = 0 := by rw [heq, h0, zero_smul]
    exact hg_det (by rw [hg0, Matrix.det_zero])
  exact ⟨c₀ * Eξ.det⁻¹, hc_ne, heq⟩

/-- Universal degree-`2r` pullback polynomial `Q(G_i · veroneseHom r T 1)` in
`(MvPolynomial (CombParam r s) k)[T]`. -/
noncomputable def univP (k : Type*) [CommRing k] (r s : ℕ) (i : Fin s)
    (Q : Quadric k r) : (MvPolynomial (CombParam r s) k)[X] :=
  evalQuadric (fun p ↦ Polynomial.C (MvPolynomial.C (Q p)))
    (((univG k r s i).map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1))

/-- Universal monic node polynomial `L_i(T) = ∏_m (T - a_{i,m})`. -/
noncomputable def univL (k : Type*) [CommRing k] (r s : ℕ) (i : Fin s) :
    (MvPolynomial (CombParam r s) k)[X] :=
  ∏ m : Fin (r + 1), (Polynomial.X - Polynomial.C (combToothVar k r s i m))

/-- The universal node polynomial `univL k r s i` is monic. -/
theorem univL_monic (k : Type*) [CommRing k] (r s : ℕ) (i : Fin s) :
    (univL k r s i).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- Universal quotient polynomial `univQ = univP /ₘ univL`. -/
noncomputable def univQ (k : Type*) [CommRing k] (r s : ℕ) (i : Fin s)
    (Q : Quadric k r) : (MvPolynomial (CombParam r s) k)[X] :=
  Polynomial.divByMonic (univP k r s i Q) (univL k r s i)

/-- Definitional equation for `univQ`. -/
theorem univQ_def (k : Type*) [CommRing k] (r s : ℕ) (i : Fin s) (Q : Quadric k r) :
    univQ k r s i Q = Polynomial.divByMonic (univP k r s i Q) (univL k r s i) := by
  rw [univQ]

/-- Helper: mapping `G.map C · veroneseHom r X 1` by `Polynomial.mapRingHom φ`. -/
theorem map_poly_mulVec_veronese {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r : ℕ) (G : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    (fun d ↦ (((G.map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1)) d).map φ) =
      ((G.map φ).map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1) := by
  ext d
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, veroneseHom_apply, one_pow, mul_one,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

/-- Evaluating `(G.map C).mulVec (veroneseHom r X 1)` at `t` recovers
`G.mulVec (veroneseHom r t 1)`. -/
theorem eval_map_C_mulVec_veronese {k : Type*} [CommRing k] {r : ℕ}
    (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (t : k) :
    (fun d ↦ (((G.map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1)) d).eval t) =
      G.mulVec (veroneseHom r t 1) := by
  ext d
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, veroneseHom_apply, one_pow, mul_one]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by simp

private theorem evalQuadric_map {R S : Type*} [CommSemiring R] [CommSemiring S] {r : ℕ}
    (f : R →+* S) (Q : Quadric R r) (v : Fin (r + 1) → R) :
    f (evalQuadric Q v) = evalQuadric (fun p ↦ f (Q p)) (fun d ↦ f (v d)) := by
  simp only [evalQuadric_def, map_sum, map_mul, quadricEvalVec_map]

/-- Specialization of `univP` at a parameter point `ξ`. -/
theorem univP_map_eval {k : Type*} [CommRing k] (r s : ℕ) (i : Fin s)
    (Q : Quadric k r) (ξ : CombParam r s → k) :
    (univP k r s i Q).map (MvPolynomial.eval ξ) =
      evalQuadric (fun p ↦ Polynomial.C (Q p))
        ((((univG k r s i).map (MvPolynomial.eval ξ)).map Polynomial.C).mulVec
          (veroneseHom r Polynomial.X 1)) := by
  change Polynomial.mapRingHom (MvPolynomial.eval ξ) (univP k r s i Q) = _
  rw [univP, evalQuadric_map]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, MvPolynomial.eval_C]
  rw [map_poly_mulVec_veronese]

/-- Specialization of `univL` at a parameter point `ξ`. -/
theorem univL_map_eval {k : Type*} [CommRing k] (r s : ℕ) (i : Fin s)
    (ξ : CombParam r s → k) :
    (univL k r s i).map (MvPolynomial.eval ξ) =
      ∏ m : Fin (r + 1), (Polynomial.X - Polynomial.C (ξ (i, Sum.inr m))) := by
  simp [univL, combToothVar, Polynomial.map_prod]

/-- Nonzero distinctness polynomial for spine and tooth parameters. -/
noncomputable def combDistinctPoly (k : Type*) [CommRing k] (r s : ℕ) :
    MvPolynomial (CombParam r s) k :=
  (∏ p : (Fin s × Fin (r + 2)) × (Fin s × Fin (r + 2)),
    if p.fst ≠ p.snd then
      combSpineVar k r s p.fst.fst p.fst.snd - combSpineVar k r s p.snd.fst p.snd.snd
    else 1) *
  (∏ i : Fin s, ∏ p : Fin (r + 1) × Fin (r + 1),
    if p.fst ≠ p.snd then combToothVar k r s i p.fst - combToothVar k r s i p.snd else 1)

/-- The parameter distinctness polynomial `combDistinctPoly k r s` is nonzero over any integral
domain `k`. -/
theorem combDistinctPoly_ne_zero {k : Type*} [CommRing k] [IsDomain k] (r s : ℕ) :
    combDistinctPoly k r s ≠ 0 := by
  have hvar_ne : ∀ α β : CombParam r s, α ≠ β →
      (MvPolynomial.X α - MvPolynomial.X β : MvPolynomial (CombParam r s) k) ≠ 0 := by
    intro α β hne h0
    have heq : (MvPolynomial.X α : MvPolynomial (CombParam r s) k) = MvPolynomial.X β :=
      sub_eq_zero.mp h0
    have hc := congrArg (fun p : MvPolynomial (CombParam r s) k ↦ p.coeff (Finsupp.single α 1)) heq
    have hne_single : Finsupp.single β 1 ≠ Finsupp.single α 1 :=
      fun h ↦ hne ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h).symm
    simp only [MvPolynomial.coeff_X, ↓reduceIte, hne_single] at hc
    exact one_ne_zero hc
  simp only [combDistinctPoly]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_)
  · split_ifs with h
    · exact hvar_ne _ _ fun heq ↦
        h (Prod.ext (Prod.mk.inj heq).1 (Sum.inl.inj (Prod.mk.inj heq).2))
    · exact one_ne_zero
  · split_ifs with h
    · exact hvar_ne _ _ fun heq ↦ h (Sum.inr.inj (congrArg Prod.snd heq))
    · exact one_ne_zero

/-- Nonvanishing of `combDistinctPoly` at `ξ` forces global injectivity of spine parameters and
per-tooth injectivity of finite tooth parameters. -/
theorem combDistinctPoly_eval_injective {k : Type*} [CommRing k] [IsDomain k] {r s : ℕ}
    {ξ : CombParam r s → k} (h : MvPolynomial.eval ξ (combDistinctPoly k r s) ≠ 0) :
    Function.Injective (fun p : Fin s × Fin (r + 2) ↦ ξ (p.fst, Sum.inl p.snd)) ∧
    (∀ i : Fin s, Function.Injective (fun m : Fin (r + 1) ↦ ξ (i, Sum.inr m))) := by
  simp only [combDistinctPoly, map_mul, map_prod, mul_ne_zero_iff] at h
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun i m₁ m₂ hm ↦ ?_⟩
  · by_contra hne
    have hfac := Finset.prod_ne_zero_iff.mp h.left (p₁, p₂) (Finset.mem_univ _)
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, combSpineVar, map_sub,
      MvPolynomial.eval_X] at hfac
    exact hfac (sub_eq_zero.mpr hp)
  · by_contra hne
    have hfac := Finset.prod_ne_zero_iff.mp
      (Finset.prod_ne_zero_iff.mp h.right i (Finset.mem_univ i)) (m₁, m₂) (Finset.mem_univ _)
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, combToothVar, map_sub,
      MvPolynomial.eval_X] at hfac
    exact hfac (sub_eq_zero.mpr hm)

private def sumIdx {r : ℕ} : Sym2 (Fin (r + 1)) → ℕ :=
  Sym2.lift ⟨fun a b ↦ a.val + b.val, fun _ _ ↦ add_comm _ _⟩

private theorem sumIdx_mk {r : ℕ} (a b : Fin (r + 1)) :
    sumIdx s(a, b) = a.val + b.val := rfl

private theorem sumIdx_le {r : ℕ} (p : Sym2 (Fin (r + 1))) : sumIdx p ≤ 2 * r := by
  induction p using Sym2.ind with
  | _ a b =>
    have ha := a.isLt
    have hb := b.isLt
    simp only [sumIdx_mk]
    omega

private theorem quadricEvalVec_veroneseHom {R : Type*} [CommSemiring R] (r : ℕ) (u v : R)
    (p : Sym2 (Fin (r + 1))) :
    quadricEvalVec (veroneseHom r u v) p = u ^ (2 * r - sumIdx p) * v ^ sumIdx p := by
  induction p using Sym2.ind with
  | _ a b =>
    have ha := a.isLt
    have hb := b.isLt
    simp only [quadricEvalVec_mk, veroneseHom_apply, sumIdx_mk]
    calc (u ^ (r - a.val) * v ^ a.val) * (u ^ (r - b.val) * v ^ b.val)
        = (u ^ (r - a.val) * u ^ (r - b.val)) * (v ^ a.val * v ^ b.val) := by ring
      _ = u ^ ((r - a.val) + (r - b.val)) * v ^ (a.val + b.val) := by rw [← pow_add, ← pow_add]
      _ = u ^ (2 * r - (a.val + b.val)) * v ^ (a.val + b.val) := by congr 2; omega

private theorem quadric_sum_fiber_eq_zero {k : Type*} [CommSemiring k] {r : ℕ}
    (Q : Quadric k r)
    (hQ : evalQuadric (fun p ↦ Polynomial.C (Q p)) (veroneseHom r Polynomial.X 1) = 0)
    (d : ℕ) (hd : d ≤ 2 * r) :
    ∑ p ∈ Finset.univ.filter (fun p : Sym2 (Fin (r + 1)) ↦ sumIdx p = d), Q p = 0 := by
  have hcoeff := congrArg (fun P : k[X] ↦ P.coeff (2 * r - d)) hQ
  simp only [evalQuadric_def, quadricEvalVec_veroneseHom, one_pow, mul_one,
    Polynomial.coeff_zero] at hcoeff
  rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
  rw [← hcoeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hp := sumIdx_le p
  by_cases hpd : sumIdx p = d
  · have h2 : 2 * r - d = 2 * r - sumIdx p := by omega
    simp only [hpd, ↓reduceIte, h2, mul_one]
  · have h2 : 2 * r - d ≠ 2 * r - sumIdx p := by omega
    simp only [hpd, ↓reduceIte, h2, mul_zero]

private theorem evalQuadric_veroneseHom_map_eq_zero {k S : Type*} [CommSemiring k]
    [CommSemiring S] {r : ℕ} (φ : k →+* S) (Q : Quadric k r)
    (hQ : evalQuadric (fun p ↦ Polynomial.C (Q p)) (veroneseHom r Polynomial.X 1) = 0)
    (u v : S) :
    evalQuadric (fun p ↦ φ (Q p)) (veroneseHom r u v) = 0 := by
  simp only [evalQuadric_def, quadricEvalVec_veroneseHom]
  rw [← Finset.sum_fiberwise_of_maps_to (g := sumIdx)
    (t := Finset.range (2 * r + 1))
    (fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (sumIdx_le p)))]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hsum : ∑ p ∈ Finset.univ.filter (fun p : Sym2 (Fin (r + 1)) ↦ sumIdx p = d),
      φ (Q p) * (u ^ (2 * r - sumIdx p) * v ^ sumIdx p) =
      (∑ p ∈ Finset.univ.filter (fun p : Sym2 (Fin (r + 1)) ↦ sumIdx p = d), φ (Q p)) *
        (u ^ (2 * r - d) * v ^ d) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hsum, ← map_sum,
    quadric_sum_fiber_eq_zero Q hQ d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)),
    map_zero, zero_mul]

private theorem quadric_eq_zero_of_le_one {k : Type*} [CommSemiring k] {r : ℕ} (hr : r ≤ 1)
    (Q : Quadric k r)
    (hQ : evalQuadric (fun p ↦ Polynomial.C (Q p)) (veroneseHom r Polynomial.X 1) = 0) :
    Q = 0 := by
  ext p
  have huniq : ∀ q : Sym2 (Fin (r + 1)), sumIdx q = sumIdx p → q = p := by
    intro q hq
    induction p using Sym2.ind with
    | _ a b =>
      induction q using Sym2.ind with
      | _ c d =>
        have ha := a.isLt
        have hb := b.isLt
        have hc := c.isLt
        have hd := d.isLt
        simp only [sumIdx_mk] at hq
        rw [Sym2.eq_iff]
        omega
  have hfilt : Finset.univ.filter (fun q : Sym2 (Fin (r + 1)) ↦ sumIdx q = sumIdx p) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq q, fun h ↦ h ▸ rfl⟩
  have hz := quadric_sum_fiber_eq_zero Q hQ (sumIdx p) (sumIdx_le p)
  rw [hfilt, Finset.sum_singleton] at hz
  exact hz

/-- Helper: degree bound `≤ 2 * r - 1` and divisibility by `L_i` for `univP` at any generic
specialization `ξ` when `2 ≤ r`. -/
private theorem eval_univP_div_and_deg {k : Type*} [Field k] {r s : ℕ} (hr : 2 ≤ r)
    (i : Fin s) (Q : Quadric k r)
    (hQ : evalQuadric (fun p ↦ Polynomial.C (Q p)) (veroneseHom r Polynomial.X 1) = 0)
    (ξ : CombParam r s → k)
    (hb : Function.Injective fun m : Fin (r + 2) ↦ ξ (i, Sum.inl m))
    (ha : Function.Injective fun m : Fin (r + 1) ↦ ξ (i, Sum.inr m)) :
    let P := (univP k r s i Q).map (MvPolynomial.eval ξ)
    let L := (univL k r s i).map (MvPolynomial.eval ξ)
    P.natDegree ≤ 2 * r - 1 ∧ P %ₘ L = 0 := by
  intro P L
  obtain ⟨_, _, _, hfin, hinf⟩ := univG_eval_props i ξ hb ha
  let Gξ := (univG k r s i).map (MvPolynomial.eval ξ)
  let vX : Fin (r + 1) → k[X] := (Gξ.map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1)
  have hvX_deg : ∀ d, (vX d).natDegree ≤ r := fun d ↦ by
    dsimp only [vX, Matrix.mulVec, dotProduct]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    simp only [Matrix.map_apply, veroneseHom_apply, one_pow, mul_one]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
  have hvX_coeff_r : ∀ d, (vX d).coeff r = Gξ.mulVec (veroneseHom r 1 0) d := by
    intro d
    simp only [vX, Matrix.mulVec, dotProduct, Matrix.map_apply, veroneseHom_apply, one_pow,
      mul_one]
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    by_cases hj : j.val = 0
    · simp [hj]
    · have hne : r - j.val ≠ r := by omega
      simp [Polynomial.coeff_X_pow, hne.symm, zero_pow hj]
  have hquad_deg : ∀ p : Sym2 (Fin (r + 1)), (quadricEvalVec vX p).natDegree ≤ 2 * r := fun p ↦ by
    induction p using Sym2.ind with
    | _ a b =>
      simp only [quadricEvalVec_mk]
      exact Polynomial.natDegree_mul_le.trans (by have := hvX_deg a; have := hvX_deg b; omega)
  have hquad_coeff : ∀ p : Sym2 (Fin (r + 1)),
      (quadricEvalVec vX p).coeff (2 * r) = quadricEvalVec (Gξ.mulVec (veroneseHom r 1 0)) p := by
    intro p
    induction p using Sym2.ind with
    | _ a b =>
      simp only [quadricEvalVec_mk, ← hvX_coeff_r]
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (r, r)]
      · intro pq hpq hne
        rw [Finset.mem_antidiagonal] at hpq
        by_cases h1 : r < pq.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (hvX_deg a) h1), zero_mul]
        · have h2 : r < pq.2 := by
            by_contra hn
            exact hne (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (hvX_deg b) h2), mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  have hP_eq : P = evalQuadric (fun p ↦ Polynomial.C (Q p)) vX := univP_map_eval r s i Q ξ
  have hP_deg_le : P.natDegree ≤ 2 * r := by
    rw [hP_eq, evalQuadric_def]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hquad_deg p)
  have hP_coeff2r : P.coeff (2 * r) = 0 := by
    rw [hP_eq, evalQuadric_def, ← Polynomial.lcoeff_apply, map_sum]
    have hsum : ∑ p : Sym2 (Fin (r + 1)),
        (Polynomial.lcoeff k (2 * r)) (Polynomial.C (Q p) * quadricEvalVec vX p) =
        evalQuadric Q (Gξ.mulVec (veroneseHom r 1 0)) := by
      rw [evalQuadric_def]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, hquad_coeff p]
    rw [hsum, hinf, evalQuadric_smul]
    have h0 := evalQuadric_veroneseHom_map_eq_zero (RingHom.id k) Q hQ 1
      (ξ (i, Sum.inl (Fin.last (r + 1))))
    simp only [RingHom.id_apply] at h0
    rw [h0, mul_zero]
  have hP_deg : P.natDegree ≤ 2 * r - 1 := by
    by_contra hgt
    have heq : P.natDegree = 2 * r := by omega
    have hne : P ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at heq; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [Polynomial.leadingCoeff, heq] at hlc
    exact hlc hP_coeff2r
  have hL_eq : L = ∏ m : Fin (r + 1), (Polynomial.X - Polynomial.C (ξ (i, Sum.inr m))) :=
    univL_map_eval r s i ξ
  have hL_monic : L.Monic := by
    rw [hL_eq]; exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  refine ⟨hP_deg, ?_⟩
  rw [Polynomial.modByMonic_eq_zero_iff_dvd hL_monic, hL_eq]
  refine Finset.prod_dvd_of_coprime ?_ fun m _ ↦ Polynomial.dvd_iff_isRoot.mpr ?_
  · intro m₁ _ m₂ _ hne
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hne (ha h)))
  · rw [Polynomial.IsRoot, hP_eq, ← Polynomial.coe_evalRingHom, evalQuadric_map]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
    have hev : (fun d ↦ (vX d).eval (ξ (i, Sum.inr m))) =
        Gξ.mulVec (veroneseHom r (ξ (i, Sum.inr m)) 1) :=
      eval_map_C_mulVec_veronese Gξ _
    rw [hev]
    obtain ⟨c, _, hc⟩ := hfin m
    rw [hc, evalQuadric_smul]
    have h0 := evalQuadric_veroneseHom_map_eq_zero (RingHom.id k) Q hQ 1
      (ξ (i, Sum.inl m.castSucc))
    simp only [RingHom.id_apply] at h0
    rw [h0, mul_zero]

private theorem univE_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r s : ℕ) (i : Fin s) :
    (univE R r s i).map (MvPolynomial.map φ) = univE S r s i := by
  ext d m
  simp only [univE, Matrix.map_apply, Matrix.of_apply, veroneseHom_apply, combSpineVar,
    map_mul, map_pow, map_one, MvPolynomial.map_X]

private theorem univW_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r s : ℕ) (i : Fin s) :
    (fun m ↦ MvPolynomial.map φ (univW R r s i m)) = univW S r s i := by
  funext m
  simp only [univW, Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hadj : MvPolynomial.map φ ((univE R r s i).adjugate m d) =
      ((univE R r s i).map (MvPolynomial.map φ)).adjugate m d := by
    have h := congrFun
      (congrFun (RingHom.map_adjugate (MvPolynomial.map φ) (univE R r s i)) m) d
    simpa using h
  rw [hadj, univE_map]
  simp only [veroneseHom_apply, combSpineVar, map_mul, map_pow, map_one, MvPolynomial.map_X]

private theorem univG_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r s : ℕ) (i : Fin s) :
    (univG R r s i).map (MvPolynomial.map φ) = univG S r s i := by
  rw [univG, univG, lagrangeCurveMat_map, univE_map, univW_map]
  congr 1
  ext m
  simp [combToothVar]

private theorem univL_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r s : ℕ) (i : Fin s) :
    (univL R r s i).map (MvPolynomial.map φ) = univL S r s i := by
  simp only [univL, combToothVar, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, MvPolynomial.map_X]

private theorem univP_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r s : ℕ) (i : Fin s) (Q : Quadric R r) :
    (univP R r s i Q).map (MvPolynomial.map φ) = univP S r s i (fun p ↦ φ (Q p)) := by
  change Polynomial.mapRingHom (MvPolynomial.map φ) (univP R r s i Q) = _
  rw [univP, evalQuadric_map]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, MvPolynomial.map_C]
  rw [map_poly_mulVec_veronese, univG_map]
  rfl

private theorem univQ_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r s : ℕ) (i : Fin s) (Q : Quadric R r) :
    (univQ R r s i Q).map (MvPolynomial.map φ) = univQ S r s i (fun p ↦ φ (Q p)) := by
  rw [univQ, univQ, Polynomial.map_divByMonic _ (univL_monic R r s i), univP_map, univL_map]

private theorem univ_div_exact_rat {r s : ℕ} (i : Fin s) (Q : Quadric ℚ r)
    (hQ : evalQuadric (fun p ↦ Polynomial.C (Q p)) (veroneseHom r Polynomial.X 1) = 0) :
    univP ℚ r s i Q = univL ℚ r s i * univQ ℚ r s i Q ∧
    (univQ ℚ r s i Q).natDegree ≤ r - 2 := by
  by_cases hr : r ≤ 1
  · have hQ0 : Q = 0 := quadric_eq_zero_of_le_one hr Q hQ
    rw [hQ0]
    have hP0 : univP ℚ r s i 0 = 0 := by simp [univP, evalQuadric_def]
    have hQ_zero : univQ ℚ r s i 0 = 0 := by simp [univQ, hP0]
    simp [hP0, hQ_zero]
  · have hr2 : 2 ≤ r := by omega
    have hzero_of_generic : ∀ p : MvPolynomial (CombParam r s) ℚ,
        (∀ ξ : CombParam r s → ℚ, MvPolynomial.eval ξ (combDistinctPoly ℚ r s) ≠ 0 →
          MvPolynomial.eval ξ p = 0) → p = 0 := by
      intro p hp
      have hprod0 : combDistinctPoly ℚ r s * p = 0 := by
        refine MvPolynomial.funext fun ξ ↦ ?_
        rw [map_mul, map_zero]
        by_cases h : MvPolynomial.eval ξ (combDistinctPoly ℚ r s) = 0
        · rw [h, zero_mul]
        · rw [hp ξ h, mul_zero]
      exact (mul_eq_zero.mp hprod0).resolve_left (combDistinctPoly_ne_zero r s)
    have hpoly_zero_of_generic : ∀ P : (MvPolynomial (CombParam r s) ℚ)[X],
        (∀ ξ : CombParam r s → ℚ, MvPolynomial.eval ξ (combDistinctPoly ℚ r s) ≠ 0 →
          P.map (MvPolynomial.eval ξ) = 0) → P = 0 := by
      intro P hP
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      rw [Polynomial.coeff_zero]
      refine hzero_of_generic (P.coeff n) fun ξ hξ ↦ ?_
      have := congrArg (fun R : ℚ[X] ↦ R.coeff n) (hP ξ hξ)
      simpa using this
    have hrem : univP ℚ r s i Q %ₘ univL ℚ r s i = 0 := by
      refine hpoly_zero_of_generic _ fun ξ hξ ↦ ?_
      obtain ⟨hb, ha⟩ := combDistinctPoly_eval_injective hξ
      rw [Polynomial.map_modByMonic (MvPolynomial.eval ξ) (univL_monic ℚ r s i)]
      exact (eval_univP_div_and_deg hr2 i Q hQ ξ
        (fun a b h ↦ (Prod.ext_iff.mp (@hb (i, a) (i, b) h)).2) (ha i)).2
    have hdiv : univP ℚ r s i Q = univL ℚ r s i * univQ ℚ r s i Q := by
      have h := Polynomial.modByMonic_add_div (univP ℚ r s i Q) (univL ℚ r s i)
      rw [hrem, zero_add] at h
      exact h.symm
    have hdeg_le : ∀ (R : (MvPolynomial (CombParam r s) ℚ)[X]),
        (∀ ξ : CombParam r s → ℚ, MvPolynomial.eval ξ (combDistinctPoly ℚ r s) ≠ 0 →
          (R.map (MvPolynomial.eval ξ)).natDegree ≤ r - 2) → R.natDegree ≤ r - 2 := by
      intro R hR
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      refine hzero_of_generic (R.coeff n) fun ξ hξ ↦ ?_
      have hd := hR ξ hξ
      have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hn)
      simpa using h0
    have hdegQ : (univQ ℚ r s i Q).natDegree ≤ r - 2 := by
      refine hdeg_le _ fun ξ hξ ↦ ?_
      obtain ⟨hb, ha⟩ := combDistinctPoly_eval_injective hξ
      have hPdeg := (eval_univP_div_and_deg hr2 i Q hQ ξ
        (fun a b h ↦ (Prod.ext_iff.mp (@hb (i, a) (i, b) h)).2) (ha i)).1
      rw [univQ, Polynomial.map_divByMonic (MvPolynomial.eval ξ) (univL_monic ℚ r s i)]
      have hLdeg : ((univL ℚ r s i).map (MvPolynomial.eval ξ)).natDegree = r + 1 := by
        rw [univL_map_eval,
          Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp
      have hLmon : ((univL ℚ r s i).map (MvPolynomial.eval ξ)).Monic :=
        (univL_monic ℚ r s i).map _
      rw [Polynomial.natDegree_divByMonic _ hLmon, hLdeg]
      omega
    exact ⟨hdiv, hdegQ⟩

private theorem univ_div_exact_int {r s : ℕ} (i : Fin s) (Q : Quadric ℤ r)
    (hQ : evalQuadric (fun p ↦ Polynomial.C (Q p)) (veroneseHom r Polynomial.X 1) = 0) :
    univP ℤ r s i Q = univL ℤ r s i * univQ ℤ r s i Q ∧
    (univQ ℤ r s i Q).natDegree ≤ r - 2 := by
  let ι : ℤ →+* ℚ := Int.castRingHom ℚ
  have hQ_rat : evalQuadric (fun p ↦ Polynomial.C (ι (Q p)))
      (veroneseHom r Polynomial.X 1) = 0 := by
    have h := congrArg (Polynomial.map ι) hQ
    change (Polynomial.mapRingHom ι) _ = Polynomial.map ι 0 at h
    rw [evalQuadric_map] at h
    simpa only [Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_zero,
      veroneseHom_map, Polynomial.map_X, map_one] using h
  obtain ⟨hdiv_rat, hdeg_rat⟩ := univ_div_exact_rat i (fun p ↦ ι (Q p)) hQ_rat
  have hinj_mv : Function.Injective (MvPolynomial.map ι :
      MvPolynomial (CombParam r s) ℤ →+* MvPolynomial (CombParam r s) ℚ) :=
    MvPolynomial.map_injective ι Int.cast_injective
  have hinj_poly : Function.Injective
      (Polynomial.map (MvPolynomial.map ι :
        MvPolynomial (CombParam r s) ℤ →+* MvPolynomial (CombParam r s) ℚ)) :=
    Polynomial.map_injective _ hinj_mv
  refine ⟨hinj_poly ?_, ?_⟩
  · rw [univP_map, Polynomial.map_mul, univL_map, univQ_map]
    exact hdiv_rat
  · rw [← Polynomial.natDegree_map_eq_of_injective hinj_mv, univQ_map]
    exact hdeg_rat

private def repSym2 (r d : ℕ) : Sym2 (Fin (r + 1)) :=
  if h : d ≤ r then s(⟨0, Nat.zero_lt_succ r⟩, ⟨d, Nat.lt_succ_of_le h⟩)
  else if h2 : d ≤ 2 * r then s(⟨d - r, by omega⟩, ⟨r, Nat.lt_succ_self r⟩)
  else s(0, 0)

private theorem sumIdx_repSym2 {r d : ℕ} (hd : d ≤ 2 * r) : sumIdx (repSym2 r d) = d := by
  unfold repSym2
  split_ifs with h1
  · simp only [sumIdx_mk, zero_add]
  · simp only [sumIdx_mk]; omega

private def elemQuadric (r : ℕ) (p : Sym2 (Fin (r + 1))) : Quadric ℤ r :=
  Pi.single p 1 - Pi.single (repSym2 r (sumIdx p)) 1

private theorem elemQuadric_vanishes (r : ℕ) (p : Sym2 (Fin (r + 1))) :
    evalQuadric (fun q ↦ Polynomial.C (elemQuadric r p q))
      (veroneseHom r Polynomial.X 1) = 0 := by
  simp only [evalQuadric_def, elemQuadric, Pi.sub_apply, map_sub, sub_mul,
    Finset.sum_sub_distrib, sub_eq_zero]
  have hsingle : ∀ a : Sym2 (Fin (r + 1)),
      ∑ q : Sym2 (Fin (r + 1)), Polynomial.C ((Pi.single a (1 : ℤ) : Quadric ℤ r) q) *
        quadricEvalVec (veroneseHom r Polynomial.X 1) q =
      Polynomial.X ^ (2 * r - sumIdx a) := fun a ↦ by
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, map_one, one_mul, quadricEvalVec_veroneseHom,
        one_pow, mul_one]
    · intro b _ hba
      simp only [Pi.single_eq_of_ne hba, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hsingle p, hsingle (repSym2 r (sumIdx p)), sumIdx_repSym2 (sumIdx_le p)]

private theorem quadric_eq_sum_elemQuadric {k : Type*} [CommRing k] {r : ℕ}
    (Q : Quadric k r)
    (hQ : evalQuadric (fun p ↦ Polynomial.C (Q p)) (veroneseHom r Polynomial.X 1) = 0) :
    Q = ∑ p : Sym2 (Fin (r + 1)), Q p • fun q ↦ ((elemQuadric r p q : ℤ) : k) := by
  ext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, elemQuadric, Pi.sub_apply,
    Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ p : Sym2 (Fin (r + 1)),
      Q p * (((Pi.single p (1 : ℤ) : Quadric ℤ r) q : ℤ) : k) = Q q := by
    rw [Finset.sum_eq_single q]
    · simp only [Pi.single_eq_same, Int.cast_one, mul_one]
    · intro p _ hpq
      simp only [Pi.single_eq_of_ne (Ne.symm hpq), Int.cast_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  have h2 : ∑ p : Sym2 (Fin (r + 1)),
      Q p * (((Pi.single (repSym2 r (sumIdx p)) (1 : ℤ) : Quadric ℤ r) q : ℤ) : k) = 0 := by
    by_cases hq : repSym2 r (sumIdx q) = q
    · have hfilt : ∑ p : Sym2 (Fin (r + 1)),
          Q p * (((Pi.single (repSym2 r (sumIdx p)) (1 : ℤ) : Quadric ℤ r) q : ℤ) : k) =
          ∑ p ∈ Finset.univ.filter (fun p : Sym2 (Fin (r + 1)) ↦ sumIdx p = sumIdx q), Q p := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpd : sumIdx p = sumIdx q
        · have heq : repSym2 r (sumIdx p) = q := by rw [hpd, hq]
          rw [heq]
          simp only [hpd, ↓reduceIte, Pi.single_eq_same, Int.cast_one, mul_one]
        · have hne : repSym2 r (sumIdx p) ≠ q := fun heq ↦
            hpd (by rw [← sumIdx_repSym2 (sumIdx_le p), heq])
          simp only [hpd, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hne), Int.cast_zero, mul_zero]
      rw [hfilt, quadric_sum_fiber_eq_zero Q hQ (sumIdx q) (sumIdx_le q)]
    · refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : repSym2 r (sumIdx p) ≠ q := fun heq ↦ by
        have hsd : sumIdx q = sumIdx p := by rw [← heq, sumIdx_repSym2 (sumIdx_le p)]
        rw [hsd] at hq
        exact hq heq
      simp only [Pi.single_eq_of_ne (Ne.symm hne), Int.cast_zero, mul_zero]
  rw [h1, h2, sub_zero]

private theorem univP_sum_smul_Q {k : Type*} [CommRing k] (r s : ℕ) (i : Fin s)
    (t : Finset (Sym2 (Fin (r + 1)))) (c : Sym2 (Fin (r + 1)) → k)
    (Qs : Sym2 (Fin (r + 1)) → Quadric k r) :
    univP k r s i (∑ p ∈ t, c p • Qs p) =
      ∑ p ∈ t, Polynomial.C (MvPolynomial.C (c p)) * univP k r s i (Qs p) := by
  induction t using Finset.cons_induction with
  | empty => simp [univP, evalQuadric_def]
  | cons a t _ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    simp only [univP, evalQuadric_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
      map_mul, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- Universal exactness of the polynomial division `univP = univL * univQ` and degree bound
`≤ r - 2` in `(MvPolynomial (CombParam r s) k)[X]` over any commutative ring `k` and for any
quadric `Q` vanishing on `veroneseHom r`. -/
theorem univ_div_exact {k : Type*} [CommRing k] {r s : ℕ} (i : Fin s)
    (Q : Quadric k r)
    (hQ : evalQuadric (fun p ↦ Polynomial.C (Q p)) (veroneseHom r Polynomial.X 1) = 0) :
    univP k r s i Q = univL k r s i * univQ k r s i Q ∧
    (univQ k r s i Q).natDegree ≤ r - 2 := by
  let ι : ℤ →+* k := Int.castRingHom k
  let qElem : Sym2 (Fin (r + 1)) → Quadric k r := fun p q ↦ ι (elemQuadric r p q)
  have hElem : ∀ p, univP k r s i (qElem p) = univL k r s i * univQ k r s i (qElem p) ∧
      (univQ k r s i (qElem p)).natDegree ≤ r - 2 := by
    intro p
    obtain ⟨hdiv_int, hdeg_int⟩ := univ_div_exact_int i (elemQuadric r p) (elemQuadric_vanishes r p)
    refine ⟨?_, ?_⟩
    · have h := congrArg (Polynomial.map (MvPolynomial.map ι)) hdiv_int
      rw [univP_map, Polynomial.map_mul, univL_map, univQ_map] at h
      exact h
    · rw [← univQ_map ι r s i (elemQuadric r p)]
      exact Polynomial.natDegree_map_le.trans hdeg_int
  let Qsum : (MvPolynomial (CombParam r s) k)[X] :=
    ∑ p : Sym2 (Fin (r + 1)), Polynomial.C (MvPolynomial.C (Q p)) * univQ k r s i (qElem p)
  have hP_eq : univP k r s i Q = univL k r s i * Qsum := by
    calc univP k r s i Q
        = univP k r s i (∑ p : Sym2 (Fin (r + 1)), Q p • qElem p) :=
          congrArg (univP k r s i) (quadric_eq_sum_elemQuadric Q hQ)
      _ = ∑ p : Sym2 (Fin (r + 1)),
            Polynomial.C (MvPolynomial.C (Q p)) * univP k r s i (qElem p) :=
          univP_sum_smul_Q r s i Finset.univ Q qElem
      _ = ∑ p : Sym2 (Fin (r + 1)),
            Polynomial.C (MvPolynomial.C (Q p)) * (univL k r s i * univQ k r s i (qElem p)) := by
          refine Finset.sum_congr rfl fun p _ ↦ by rw [(hElem p).1]
      _ = univL k r s i * Qsum := by
          simp only [Qsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hQ_eq : univQ k r s i Q = Qsum := by
    rw [univQ_def, hP_eq]
    exact Polynomial.mul_divByMonic_cancel_left Qsum (univL_monic k r s i)
  refine ⟨by rw [hQ_eq, hP_eq], ?_⟩
  rw [hQ_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans (hElem p).2

end UniversalParam

end PaperLib.AlgebraicGeometry
