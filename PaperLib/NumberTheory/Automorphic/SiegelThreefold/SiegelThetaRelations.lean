/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelThetaCoords
public import PaperLib.AlgebraicGeometry.ThetaFunction.IsotropicDescent

/-!
# $\Gamma_2(2N)$-Equivariance, Riemann Quartic Relations, and Projective Point Separation

Establishes the analytic and projective theta relations for the genus-$2$ level-$2N$ theta
coordinates `siegelThetaFiber` and `siegelThetaNull` from `SiegelThetaCoords`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **$\Gamma_2(2N)$-Equivariance and $\Gamma_2(M)$ Torsion Projective Invariance**: proves
   `siegelThetaFiber_gamma2_equivariance`, `siegelThetaNull_gamma2_equivariance`,
   `siegelLevelTorsionPoint`, `siegelThetaFiber_levelTorsion_gamma_proj_invariance`, and exact
   projective $\Gamma_2(4N)$-invariance `siegelThetaNull_gamma4_proj_invariance`.
2. **Degree-$4$ Riemann Quartic Relations**: constructs the isotropic $2$-torsion subgroup
   `siegelTwoTorsionSubgroup N` (whose vertical embedding `(siegelTwoTorsionSubgroup N).prod ⊥` is
   isotropic for `AlgebraicGeometry.analyticWeilPairing 2 (2 * N)` on the full $4$-coordinate
   torsion group), builds integral degree-$4$ polynomials `siegelRiemannQuarticPoly` via
   `AlgebraicGeometry.averagedThetaSection`, proves degree-$4$ homogeneity, non-triviality for
   $N \ge 2$, the four-variable Riemann addition identity `siegelThetaFiber_riemann_addition`,
   quartic vanishing on `siegelThetaFiber` and `siegelThetaNull`, and projective degree-$4$ scaling.
3. **Projective Fiber Point Separation**: proves Lefschetz point separation
   `siegelThetaFiber_separates_points` for all $4 \le 2N$ ($2 \le N$): two points
   $z_1, z_2 \in \mathbb{C}^2$ have proportional level-$2N$ theta coordinate vectors if and only
   if $z_1 - z_2 \in \Lambda_\Omega$.

## References

* D. Mumford, *Tata Lectures on Theta I*, Progr. Math. **28**, Birkhäuser, Boston, 1983,
  ISBN 978-0-8176-3109-3, MR0688651, Zbl 0509.14049.
* D. Mumford, *On the equations defining abelian varieties. I*, Invent. Math. **1** (1966),
  287--354, doi:10.1007/BF01389737, MR0204427, Zbl 0219.14024.
* J.-i. Igusa, *Theta Functions*, Grundlehren Math. Wiss. **194**, Springer-Verlag, Berlin, 1972,
  ISBN 978-3-540-05699-7, MR0325625, Zbl 0251.14016.
* S. Koizumi, *Theta relations and projective normality of abelian varieties*, Amer. J. Math.
  **98** (1976), no. 4, 865--889, doi:10.2307/2374034, MR0480543, Zbl 0347.14023.

## Tags

Siegel modular group, theta transformation law, Riemann quartic relations, isotropic descent,
Lefschetz projective separation, genus-2 abelian surfaces
-/

public section

noncomputable section

open Matrix Finset Complex
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold


private lemma relPairing_eq {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    modStackSympPairing R u v = u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1 :=
  shimVar_sympForm_dotProduct u v

private lemma relPeriodActionMat_eq (γ : Matrix (Fin 4) (Fin 4) ℤ) :
    siegelPeriodActionMat γ =
      Matrix.diagonal ![1, 1, -1, -1] * γ * Matrix.diagonal ![1, 1, -1, -1] := rfl

private lemma relThetaFiber_eq (N : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    (z : Fin 2 → ℂ) (a : Fin 2 → ZMod (2 * N)) :
    siegelThetaFiber N Ω z a =
      AlgebraicGeometry.thetaChar 2 ((2 * N : ℂ) • Ω.val)
        (AlgebraicGeometry.riemannTheta 2 ((2 * N : ℂ) • Ω.val))
        (fun i ↦ ((a i).val : ℂ) / (2 * N : ℂ)) 0 ((2 * N : ℂ) • z) := rfl

private lemma relRealEquiv_apply (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (v : Fin 4 → ℝ) :
    siegelRealEquiv Ω v =
      Ω.val *ᵥ (fun j ↦ (v ⟨j.val + 2, by omega⟩ : ℂ)) + fun j ↦ (v ⟨j.val, by omega⟩ : ℂ) := rfl


private def relFin4ProdEquiv (α : Type*) : (Fin 4 → α) ≃ (α × α) × (α × α) where
  toFun f := ((f 0, f 1), (f 2, f 3))
  invFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

private lemma relSummable_fin4_norm {α : Type*} (f : Fin 4 → α → ℂ)
    (hf : ∀ j, Summable fun x ↦ ‖f j x‖) :
    Summable fun n : Fin 4 → α ↦ ‖∏ j : Fin 4, f j (n j)‖ := by
  have h01 := (hf 0).mul_of_nonneg (hf 1) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have h23 := (hf 2).mul_of_nonneg (hf 3) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have h0123 := h01.mul_of_nonneg h23 (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [← (relFin4ProdEquiv α).symm.summable_iff]
  refine h0123.congr fun p ↦ ?_
  simp [relFin4ProdEquiv, Fin.prod_univ_four]; ring

private lemma relTsum_fin4_prod {α : Type*} (f : Fin 4 → α → ℂ)
    (hf : ∀ j, Summable fun x ↦ ‖f j x‖) :
    (∑' n : Fin 4 → α, ∏ j : Fin 4, f j (n j)) = ∏ j : Fin 4, ∑' x : α, f j x := by
  rw [← (relFin4ProdEquiv α).symm.tsum_eq]
  have h01 : Summable fun p : α × α ↦ ‖f 0 p.1 * f 1 p.2‖ := by
    simpa [norm_mul] using (hf 0).mul_of_nonneg (hf 1) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)
  have h23 : Summable fun p : α × α ↦ ‖f 2 p.1 * f 3 p.2‖ := by
    simpa [norm_mul] using (hf 2).mul_of_nonneg (hf 3) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)
  have hfun : (fun p : (α × α) × (α × α) ↦ ∏ j : Fin 4, f j ((relFin4ProdEquiv α).symm p j)) =
      fun p ↦ (f 0 p.1.1 * f 1 p.1.2) * (f 2 p.2.1 * f 3 p.2.2) := funext fun p ↦ by
    simp [relFin4ProdEquiv, Fin.prod_univ_four, mul_assoc]
  rw [hfun, ← tsum_mul_tsum_of_summable_norm h01 h23,
    ← tsum_mul_tsum_of_summable_norm (hf 0) (hf 1),
    ← tsum_mul_tsum_of_summable_norm (hf 2) (hf 3), Fin.prod_univ_four]
  ring

private lemma relHadamard_dot_eq (u v x y : Fin 4 → ℂ)
    (hu : 2 * v 0 = u 0 + u 1 + u 2 + u 3 ∧ 2 * v 1 = u 0 + u 1 - u 2 - u 3 ∧
      2 * v 2 = u 0 - u 1 + u 2 - u 3 ∧ 2 * v 3 = u 0 - u 1 - u 2 + u 3)
    (hx : 2 * y 0 = x 0 + x 1 + x 2 + x 3 ∧ 2 * y 1 = x 0 + x 1 - x 2 - x 3 ∧
      2 * y 2 = x 0 - x 1 + x 2 - x 3 ∧ 2 * y 3 = x 0 - x 1 - x 2 + x 3) :
    ∑ j : Fin 4, v j * y j = ∑ j : Fin 4, u j * x j := by
  simp only [Fin.sum_univ_four]
  linear_combination (1 / 4 : ℂ) * (
    (2 * v 0) * hx.1 + (x 0 + x 1 + x 2 + x 3) * hu.1 +
    (2 * v 1) * hx.2.1 + (x 0 + x 1 - x 2 - x 3) * hu.2.1 +
    (2 * v 2) * hx.2.2.1 + (x 0 - x 1 + x 2 - x 3) * hu.2.2.1 +
    (2 * v 3) * hx.2.2.2 + (x 0 - x 1 - x 2 + x 3) * hu.2.2.2)

/-! ### 1. $\Gamma_2(2N)$-Equivariance and $\Gamma_2(4N)$-Invariance -/

section Gamma2Equivariance


/-- Canonical period-frame $M$-torsion representative
`siegelRealEquiv Ω (v / M) ∈ ℂ²` attached to `Ω ∈ ℍ₂` and `v : Fin 4 → ZMod M`. -/
@[expose]
def siegelLevelTorsionPoint (M : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    (v : Fin 4 → ZMod M) : Fin 2 → ℂ :=
  siegelRealEquiv Ω (fun k ↦ ((v k).val : ℝ) / (M : ℝ))


end Gamma2Equivariance

/-! ### 2. Degree-4 Riemann Quartic Relations -/

section RiemannQuartics

/-- Embedding of the $2$-torsion group `Fin 2 → ZMod 2` into `Fin 2 → ZMod (2 * N)` via
multiplication by `N`. -/
@[expose]
def siegelTwoTorsionHom (N : ℕ) : (Fin 2 → ZMod 2) →+ (Fin 2 → ZMod (2 * N)) where
  toFun ε i := (((ε i).val * N : ℕ) : ZMod (2 * N))
  map_zero' := by ext i; simp
  map_add' ε₁ ε₂ := by
    ext i
    have hEq : ((ε₁ i).val + (ε₂ i).val) * N =
        (ε₁ i + ε₂ i).val * N + (2 * N) * (((ε₁ i).val + (ε₂ i).val) / 2) := by
      have hmod : (ε₁ i + ε₂ i).val = ((ε₁ i).val + (ε₂ i).val) % 2 := by
        simpa using ZMod.val_add (ε₁ i) (ε₂ i)
      have hdiv := Nat.div_add_mod ((ε₁ i).val + (ε₂ i).val) 2
      nlinarith
    have hZ : (((((ε₁ i).val + (ε₂ i).val) * N : ℕ) : ZMod (2 * N))) =
        ((((ε₁ i + ε₂ i).val * N : ℕ) : ZMod (2 * N))) := by
      rw [hEq, Nat.cast_add, Nat.cast_mul (2 * N), ZMod.natCast_self, zero_mul, add_zero]
    simpa [Pi.add_apply, add_mul, Nat.cast_add] using hZ.symm

/-- Evaluation of `siegelTwoTorsionHom N`. -/
@[simp]
theorem siegelTwoTorsionHom_apply (N : ℕ) (ε : Fin 2 → ZMod 2) (i : Fin 2) :
    siegelTwoTorsionHom N ε i = (((ε i).val * N : ℕ) : ZMod (2 * N)) := rfl

/-- The vertical $2$-torsion subgroup `N · (ZMod 2)^2 ≤ (ZMod (2 * N))^2`. -/
@[expose]
def siegelTwoTorsionSubgroup (N : ℕ) : AddSubgroup (Fin 2 → ZMod (2 * N)) :=
  (siegelTwoTorsionHom N).range

/-- Finite-type instance on `siegelTwoTorsionSubgroup N` for `N ≥ 1`. -/
instance instFintypeSiegelTwoTorsionSubgroup (N : ℕ) [NeZero N] :
    Fintype (siegelTwoTorsionSubgroup N) :=
  Fintype.ofFinite _

/-- The vertical $2$-torsion subgroup `(siegelTwoTorsionSubgroup N).prod ⊥` is isotropic inside the
full $4$-coordinate symplectic torsion group `(Fin 2 → ZMod (2 * N)) × (Fin 2 → ZMod (2 * N))`
for `AlgebraicGeometry.analyticWeilPairing 2 (2 * N)` (valued in `ℂˣ`). -/
theorem siegelTwoTorsionSubgroup_isotropic (N : ℕ) :
    AlgebraicGeometry.IsIsotropicSubgroup
      (fun p q : (Fin 2 → ZMod (2 * N)) × (Fin 2 → ZMod (2 * N)) ↦
        Units.mk0
          (AlgebraicGeometry.analyticWeilPairing 2 (2 * N)
            (fun i ↦ ((p.1 i).val : ℂ) / (2 * N : ℂ),
             fun i ↦ ((p.2 i).val : ℂ) / (2 * N : ℂ))
            (fun i ↦ ((q.1 i).val : ℂ) / (2 * N : ℂ),
             fun i ↦ ((q.2 i).val : ℂ) / (2 * N : ℂ)))
          (by rw [AlgebraicGeometry.analyticWeilPairing_apply]; exact Complex.exp_ne_zero _))
      ((siegelTwoTorsionSubgroup N).prod ⊥) := by
  rw [AlgebraicGeometry.isIsotropicSubgroup_iff]
  intro p hp q hq; apply Units.ext
  have hp2 : p.2 = 0 := hp.2
  have hq2 : q.2 = 0 := hq.2
  simp [hp2, hq2, AlgebraicGeometry.analyticWeilPairing_apply]

/-- Hadamard integer sum operator `H_int : (Fin 4 → Fin 2 → ℤ) → (Fin 4 → Fin 2 → ℤ)` whose half
`H = (1/2) H_int` is the orthogonal involution underlying Riemann's quartic addition formula. -/
@[expose]
def siegelHadamardInt (v : Fin 4 → Fin 2 → ℤ) : Fin 4 → Fin 2 → ℤ :=
  ![v 0 + v 1 + v 2 + v 3, v 0 + v 1 - v 2 - v 3,
    v 0 - v 1 + v 2 - v 3, v 0 - v 1 - v 2 + v 3]

/-- Integral degree-$4$ Riemann quartic polynomial over `ℤ`, written directly as a difference of
two `AlgebraicGeometry.averagedThetaSection` sums over the isotropic subgroup
`siegelTwoTorsionSubgroup N`. -/
@[expose]
def siegelRiemannQuarticPoly (N : ℕ) [NeZero N]
    (a b : Fin 4 → Fin 2 → ZMod (2 * N)) : MvPolynomial (Fin 2 → ZMod (2 * N)) ℤ :=
  AlgebraicGeometry.averagedThetaSection (siegelTwoTorsionSubgroup N)
      (fun η ↦ ∏ j : Fin 4, MvPolynomial.X (a j + η)) -
    AlgebraicGeometry.averagedThetaSection (siegelTwoTorsionSubgroup N)
      (fun η ↦ ∏ j : Fin 4, MvPolynomial.X (b j + η))

/-- Every Riemann quartic polynomial `siegelRiemannQuarticPoly N a b` is homogeneous of degree `4`.
-/
theorem siegelRiemannQuarticPoly_isHomogeneous (N : ℕ) [NeZero N]
    (a b : Fin 4 → Fin 2 → ZMod (2 * N)) :
    (siegelRiemannQuarticPoly N a b).IsHomogeneous 4 := by
  have hprod (c : Fin 4 → Fin 2 → ZMod (2 * N)) (η : Fin 2 → ZMod (2 * N)) :
      (∏ j : Fin 4,
        (MvPolynomial.X (c j + η) : MvPolynomial (Fin 2 → ZMod (2 * N)) ℤ)).IsHomogeneous 4 := by
    simpa [Finset.sum_const, Finset.card_univ] using
      MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun j : Fin 4 ↦ (MvPolynomial.X (c j + η) : MvPolynomial _ ℤ)) (fun _ ↦ 1)
        (fun j _ ↦ MvPolynomial.isHomogeneous_X ℤ (c j + η))
  rw [siegelRiemannQuarticPoly, AlgebraicGeometry.averagedThetaSection_apply,
    AlgebraicGeometry.averagedThetaSection_apply]
  exact (MvPolynomial.IsHomogeneous.sum Finset.univ _ 4 fun η _ ↦ hprod a η.1).sub
    (MvPolynomial.IsHomogeneous.sum Finset.univ _ 4 fun η _ ↦ hprod b η.1)

/-- For every `2 ≤ N`, the explicit Riemann quartic polynomial for
`a = (![2,0], 0, 0, 0)` and `b = (![1,0], ![1,0], ![1,0], ![-1,0])` is nonzero in
`MvPolynomial (Fin 2 → ZMod (2 * N)) ℤ`. -/
theorem siegelRiemannQuarticPoly_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    let a : Fin 4 → Fin 2 → ZMod (2 * N) := ![![2, 0], 0, 0, 0]
    let b : Fin 4 → Fin 2 → ZMod (2 * N) := ![![1, 0], ![1, 0], ![1, 0], ![-1, 0]]
    siegelRiemannQuarticPoly N a b ≠ 0 := by
  intro a b h0
  let v : (Fin 2 → ZMod (2 * N)) → ℤ := fun c ↦ if c = 0 ∨ c = ![2, 0] then 1 else 0
  have hev := congrArg (MvPolynomial.eval v) h0
  simp only [siegelRiemannQuarticPoly, AlgebraicGeometry.averagedThetaSection_apply, map_sub,
    map_sum, map_prod, MvPolynomial.eval_X, map_zero, sub_eq_zero] at hev
  have hLHS_ge : (1 : ℤ) ≤ ∑ η : siegelTwoTorsionSubgroup N, ∏ j : Fin 4, v (a j + η.1) := by
    have hnonneg (η : siegelTwoTorsionSubgroup N) : (0 : ℤ) ≤ ∏ j : Fin 4, v (a j + η.1) :=
      Finset.prod_nonneg fun j _ ↦ by dsimp [v]; split_ifs <;> norm_num
    have h0term : (∏ j : Fin 4, v (a j + (0 : siegelTwoTorsionSubgroup N).1)) = 1 := by
      simp [a, v, Fin.prod_univ_four]
    exact h0term ▸ Finset.single_le_sum (fun η _ ↦ hnonneg η) (Finset.mem_univ 0)
  have hRHS_eq : ∑ η : siegelTwoTorsionSubgroup N, ∏ j : Fin 4, v (b j + η.1) = 0 := by
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    obtain ⟨ε, hε⟩ := η.2
    have h0ne : v (b 0 + η.1) = 0 := by
      have hη0 : η.1 0 = (((ε 0).val * N : ℕ) : ZMod (2 * N)) := by
        simpa using (congrFun hε 0).symm
      have hb0 : (b 0 + η.1) 0 = (1 + (ε 0).val * N : ℕ) := by simp [b, hη0]
      have hlt : 1 + (ε 0).val * N < 2 * N := by have := (ε 0).val_lt; nlinarith
      have hv0 : ((b 0 + η.1) 0).val = 1 + (ε 0).val * N := by
        rw [hb0, ZMod.val_natCast_of_lt hlt]
      have hnot : ¬ (b 0 + η.1 = 0 ∨ b 0 + η.1 = ![2, 0]) := by
        rintro (h | h) <;> have h0 := congrArg (fun f : Fin 2 → ZMod (2 * N) ↦ (f 0).val) h
        · rw [hv0, Pi.zero_apply, ZMod.val_zero] at h0; omega
        · have h2v : (2 : ZMod (2 * N)).val = 2 := by
            simpa using ZMod.val_natCast_of_lt (by omega : 2 < 2 * N)
          rw [hv0] at h0; simp only [Matrix.cons_val_zero, h2v] at h0
          rcases (by have := (ε 0).val_lt; omega : (ε 0).val = 0 ∨ (ε 0).val = 1) with h1 | h1 <;>
            rw [h1] at h0 <;> omega
      simp [v, hnot]
    rw [Fin.prod_univ_four, h0ne, zero_mul, zero_mul, zero_mul]
  linarith

/-- Unconditional four-variable Riemann addition theorem for `siegelThetaFiber N Ω`:
whenever `a b : Fin 4 → Fin 2 → ℤ` satisfy `2 • b = siegelHadamardInt a` and
`2 • y = H_int x`, the isotropic $2$-torsion averages of `∏ j, ϑ_{a_j + N η}(x_j)` and
`∏ j, ϑ_{b_j + N η}(y_j)` are identically equal. -/
theorem siegelThetaFiber_riemann_addition (N : ℕ) [NeZero N]
    (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    (a b : Fin 4 → Fin 2 → ℤ)
    (hab : ∀ j : Fin 4, ∀ i : Fin 2, 2 * b j i = siegelHadamardInt a j i)
    (x y : Fin 4 → Fin 2 → ℂ)
    (hxy : ∀ i : Fin 2,
      2 * y 0 i = x 0 i + x 1 i + x 2 i + x 3 i ∧
      2 * y 1 i = x 0 i + x 1 i - x 2 i - x 3 i ∧
      2 * y 2 i = x 0 i - x 1 i + x 2 i - x 3 i ∧
      2 * y 3 i = x 0 i - x 1 i - x 2 i + x 3 i) :
    ∑ η : Fin 2 → ZMod 2, ∏ j : Fin 4,
        siegelThetaFiber N Ω (x j) (fun i ↦ ((a j i : ℤ) : ZMod (2 * N)) +
          siegelTwoTorsionHom N η i) =
      ∑ η : Fin 2 → ZMod 2, ∏ j : Fin 4,
        siegelThetaFiber N Ω (y j) (fun i ↦ ((b j i : ℤ) : ZMod (2 * N)) +
          siegelTwoTorsionHom N η i) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2N : (2 * (N : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hNC
  let α (c : Fin 2 → ℤ) (η : Fin 2 → ZMod 2) (i : Fin 2) : ℂ :=
    ((c i : ℂ) + ((η i).val : ℂ) * (N : ℂ)) / (2 * N : ℂ)
  have hterm (c : Fin 2 → ℤ) (η : Fin 2 → ZMod 2) (z : Fin 2 → ℂ) :
      siegelThetaFiber N Ω z (fun i ↦ ((c i : ℤ) : ZMod (2 * N)) + siegelTwoTorsionHom N η i) =
        ∑' n : Fin 2 → ℤ, Complex.exp (
          (Real.pi : ℂ) * Complex.I *
            AlgebraicGeometry.quadOmega 2 ((2 * N : ℂ) • Ω.val) (fun i ↦ (n i : ℂ) + α c η i) +
          2 * (Real.pi : ℂ) * Complex.I *
            AlgebraicGeometry.complexDot 2 (fun i ↦ (n i : ℂ) + α c η i) ((2 * N : ℂ) • z)) := by
    rw [relThetaFiber_eq,
      AlgebraicGeometry.thetaChar_riemannTheta_eq_tsum 2 (isSiegelUpperHalf_two_mul_smul hN Ω)]
    have hshift_k (i : Fin 2) : ∃ k : ℤ,
        (((c i : ℤ) + ((η i).val : ℤ) * (N : ℤ)) -
          ((((((c i : ℤ) : ZMod (2 * N)) + siegelTwoTorsionHom N η i).val : ℕ) : ℤ))) =
          (2 * N : ℤ) * k := by
      have hz0 : ((((c i : ℤ) + ((η i).val : ℤ) * (N : ℤ)) -
          ((((((c i : ℤ) : ZMod (2 * N)) + siegelTwoTorsionHom N η i).val : ℕ) : ℤ)) : ℤ) :
          ZMod (2 * N)) = 0 := by rw [Int.cast_sub]; simp [siegelTwoTorsionHom_apply]
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * N)).mp hz0
      exact ⟨k, by push_cast at hk; linarith⟩
    choose k hk using hshift_k
    let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
      ⟨fun n i ↦ n i + k i, fun m i ↦ m i - k i, fun _ ↦ by ext; ring, fun _ ↦ by ext; ring⟩
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun n ↦ ?_
    have hi (i : Fin 2) :
        ((e n i : ℂ) + (((((c i : ℤ) : ZMod (2 * N)) + siegelTwoTorsionHom N η i).val : ℂ) /
            (2 * N : ℂ))) = (n i : ℂ) + α c η i := by
      have hkC : ((c i : ℂ) + ((η i).val : ℂ) * (N : ℂ)) -
          ((((((c i : ℤ) : ZMod (2 * N)) + siegelTwoTorsionHom N η i).val : ℕ) : ℂ)) =
          (2 * N : ℂ) * (k i : ℂ) := by exact_mod_cast hk i
      simp only [e, α, Equiv.coe_fn_mk, Int.cast_add]
      field_simp [h2N, hNC]; linear_combination -hkC
    congr 1
    simp only [AlgebraicGeometry.quadOmega_apply, AlgebraicGeometry.bilinOmega_apply,
      AlgebraicGeometry.complexDot_apply, Matrix.mulVec, dotProduct, add_zero, Fin.sum_univ_two,
      hi]
  have hsum_single (c : Fin 2 → ℤ) (η : Fin 2 → ZMod 2) (z : Fin 2 → ℂ) :
      Summable fun n : Fin 2 → ℤ ↦ ‖Complex.exp (
        (Real.pi : ℂ) * Complex.I *
          AlgebraicGeometry.quadOmega 2 ((2 * N : ℂ) • Ω.val) (fun i ↦ (n i : ℂ) + α c η i) +
        2 * (Real.pi : ℂ) * Complex.I *
          AlgebraicGeometry.complexDot 2 (fun i ↦ (n i : ℂ) + α c η i) ((2 * N : ℂ) • z))‖ := by
    have hbase := AlgebraicGeometry.summable_norm_riemannThetaTerm 2
      (isSiegelUpperHalf_two_mul_smul hN Ω)
      ((2 * N : ℂ) • z + ((2 * N : ℂ) • Ω.val) *ᵥ α c η)
    have hmul := hbase.mul_left ‖Complex.exp ((Real.pi : ℂ) * Complex.I *
      AlgebraicGeometry.quadOmega 2 ((2 * N : ℂ) • Ω.val) (α c η) +
      2 * (Real.pi : ℂ) * Complex.I * AlgebraicGeometry.complexDot 2 (α c η) ((2 * N : ℂ) • z))‖
    refine hmul.congr fun n ↦ ?_
    rw [← norm_mul]; congr 1
    simp only [AlgebraicGeometry.riemannThetaTerm_apply, ← Complex.exp_add]; congr 1
    have h01 : Ω.val 0 1 = Ω.val 1 0 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun Ω.isSymm 1) 0
    simp only [AlgebraicGeometry.quadOmega_apply, AlgebraicGeometry.bilinOmega_apply,
      AlgebraicGeometry.complexDot_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, h01]
    ring
  let P (u : Fin 4 → Fin 2 → ℤ) : Prop :=
    ∀ j : Fin 4, ∀ i : Fin 2, (u j i - u 0 i) % 2 = 0
  let toU (p : (Fin 2 → ZMod 2) × (Fin 4 → Fin 2 → ℤ)) : {u : Fin 4 → Fin 2 → ℤ // P u} :=
    ⟨fun j i ↦ 2 * p.2 j i + ((p.1 i).val : ℤ), fun j i ↦ by
      have : (2 * p.2 j i + ((p.1 i).val : ℤ)) - (2 * p.2 0 i + ((p.1 i).val : ℤ)) =
          2 * (p.2 j i - p.2 0 i) := by ring
      rw [this]; omega⟩
  let fromU (u : {u : Fin 4 → Fin 2 → ℤ // P u}) : (Fin 2 → ZMod 2) × (Fin 4 → Fin 2 → ℤ) :=
    (fun i ↦ (u.1 0 i : ZMod 2), fun j i ↦ (u.1 j i - (((u.1 0 i : ZMod 2).val : ℤ))) / 2)
  let heqU : ((Fin 2 → ZMod 2) × (Fin 4 → Fin 2 → ℤ)) ≃ {u : Fin 4 → Fin 2 → ℤ // P u} :=
    { toFun := toU
      invFun := fromU
      left_inv := fun ⟨η, n⟩ ↦ by
        have hmod (i : Fin 2) : ((2 * n 0 i + ((η i).val : ℤ) : ℤ) : ZMod 2) = η i := by
          rw [Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul,
            zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]
        refine Prod.ext (funext hmod) (funext fun j ↦ funext fun i ↦ ?_)
        simp only [fromU, toU, hmod i, add_sub_cancel_right]; omega
      right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext <| funext fun j ↦ funext fun i ↦ by
        simp only [toU, fromU]
        have hpar := hu j i
        have h0 : (u 0 i - (((u 0 i : ZMod 2).val : ℤ))) % 2 = 0 := by
          have hz : ((u 0 i - (((u 0 i : ZMod 2).val : ℤ)) : ℤ) : ZMod 2) = 0 := by
            rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
          obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz; omega
        omega }
  let H_act (u : Fin 4 → Fin 2 → ℤ) : Fin 4 → Fin 2 → ℤ :=
    fun j i ↦ siegelHadamardInt u j i / 2
  have hH_exact (u : Fin 4 → Fin 2 → ℤ) (hu : P u) (j : Fin 4) (i : Fin 2) :
      2 * H_act u j i = siegelHadamardInt u j i := by
    have h1 := hu 1 i; have h2 := hu 2 i; have h3 := hu 3 i
    fin_cases j <;> (simp [H_act, siegelHadamardInt]; omega)
  have hH_P (u : Fin 4 → Fin 2 → ℤ) (hu : P u) : P (H_act u) := by
    intro j i
    have h1 := hu 1 i; have h2 := hu 2 i; have h3 := hu 3 i
    fin_cases j <;> simp [H_act, siegelHadamardInt] <;> omega
  have hH_inv (u : Fin 4 → Fin 2 → ℤ) (hu : P u) : H_act (H_act u) = u := by
    ext j i
    have h1 := hu 1 i; have h2 := hu 2 i; have h3 := hu 3 i
    fin_cases j <;> (simp [H_act, siegelHadamardInt]; omega)
  let eH : {u : Fin 4 → Fin 2 → ℤ // P u} ≃ {u : Fin 4 → Fin 2 → ℤ // P u} :=
    ⟨fun u ↦ ⟨H_act u.1, hH_P u.1 u.2⟩, fun u ↦ ⟨H_act u.1, hH_P u.1 u.2⟩,
      fun u ↦ Subtype.ext (hH_inv u.1 u.2), fun u ↦ Subtype.ext (hH_inv u.1 u.2)⟩
  have hfold (c : Fin 4 → Fin 2 → ℤ) (w : Fin 4 → Fin 2 → ℂ) :
      (∑ η : Fin 2 → ZMod 2, ∏ j : Fin 4,
          siegelThetaFiber N Ω (w j) (fun i ↦ ((c j i : ℤ) : ZMod (2 * N)) +
            siegelTwoTorsionHom N η i)) =
        ∑' u : {u : Fin 4 → Fin 2 → ℤ // P u},
          Complex.exp (∑ j : Fin 4, (
            (Real.pi : ℂ) * Complex.I *
              AlgebraicGeometry.quadOmega 2 ((2 * N : ℂ) • Ω.val)
                (fun i ↦ ((u.1 j i : ℂ) * (N : ℂ) + (c j i : ℂ)) / (2 * N : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I *
              AlgebraicGeometry.complexDot 2
                (fun i ↦ ((u.1 j i : ℂ) * (N : ℂ) + (c j i : ℂ)) / (2 * N : ℂ))
                ((2 * N : ℂ) • w j))) := by
    let g (η : Fin 2 → ZMod 2) (j : Fin 4) (n : Fin 2 → ℤ) : ℂ := Complex.exp (
      (Real.pi : ℂ) * Complex.I *
        AlgebraicGeometry.quadOmega 2 ((2 * N : ℂ) • Ω.val) (fun i ↦ (n i : ℂ) + α (c j) η i) +
      2 * (Real.pi : ℂ) * Complex.I *
        AlgebraicGeometry.complexDot 2 (fun i ↦ (n i : ℂ) + α (c j) η i) ((2 * N : ℂ) • w j))
    have hsum_g (η : Fin 2 → ZMod 2) :
        Summable fun n : Fin 4 → Fin 2 → ℤ ↦ ∏ j : Fin 4, g η j (n j) :=
      Summable.of_norm (relSummable_fin4_norm (g η) (fun j ↦ hsum_single (c j) η (w j)))
    have hterm_prod (η : Fin 2 → ZMod 2) :
        (∏ j : Fin 4, siegelThetaFiber N Ω (w j)
            (fun i ↦ ((c j i : ℤ) : ZMod (2 * N)) + siegelTwoTorsionHom N η i)) =
          ∑' n : Fin 4 → Fin 2 → ℤ, ∏ j : Fin 4, g η j (n j) := by
      simp_rw [hterm]
      exact (relTsum_fin4_prod (g η) (fun j ↦ hsum_single (c j) η (w j))).symm
    have hpair_sum :
        Summable fun p : (Fin 2 → ZMod 2) × (Fin 4 → Fin 2 → ℤ) ↦ ∏ j : Fin 4, g p.1 j (p.2 j) :=
      Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
        ⟨fun η ↦ relSummable_fin4_norm (g η) (fun j ↦ hsum_single (c j) η (w j)),
          Summable.of_finite⟩)
    simp_rw [hterm_prod]
    rw [← tsum_fintype (L := .unconditional _),
      ← hpair_sum.tsum_prod' (fun η ↦ hsum_g η), ← Equiv.tsum_eq heqU]
    refine tsum_congr fun ⟨η, n⟩ ↦ ?_
    rw [← Complex.exp_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg (i : Fin 2) : (n j i : ℂ) + α (c j) η i =
        ((((toU (η, n)).1 j i : ℂ) * (N : ℂ) + (c j i : ℂ)) / (2 * N : ℂ)) := by
      simp only [α, toU, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      field_simp [h2N, hNC]; ring
    simp only [heqU, Equiv.coe_fn_mk, harg]
  rw [hfold a x, hfold b y]
  conv_rhs => rw [← Equiv.tsum_eq eH]
  refine tsum_congr fun u ↦ ?_; congr 1
  let U (j : Fin 4) (p : Fin 2) : ℂ := ((u.1 j p : ℂ) * (N : ℂ) + (a j p : ℂ)) / (2 * N : ℂ)
  let V (j : Fin 4) (p : Fin 2) : ℂ := (((eH u).1 j p : ℂ) * (N : ℂ) + (b j p : ℂ)) / (2 * N : ℂ)
  have hvec (i : Fin 2) :
      2 * V 0 i = U 0 i + U 1 i + U 2 i + U 3 i ∧ 2 * V 1 i = U 0 i + U 1 i - U 2 i - U 3 i ∧
      2 * V 2 i = U 0 i - U 1 i + U 2 i - U 3 i ∧ 2 * V 3 i = U 0 i - U 1 i - U 2 i + U 3 i := by
    have hH (j : Fin 4) : (2 : ℂ) * ((eH u).1 j i : ℂ) = (siegelHadamardInt u.1 j i : ℂ) := by
      exact_mod_cast hH_exact u.1 u.2 j i
    have hB (j : Fin 4) : (2 : ℂ) * (b j i : ℂ) = (siegelHadamardInt a j i : ℂ) := by
      exact_mod_cast hab j i
    have h0 := hH 0; have h1 := hH 1; have h2 := hH 2; have h3 := hH 3
    have hb0 := hB 0; have hb1 := hB 1; have hb2 := hB 2; have hb3 := hB 3
    dsimp [siegelHadamardInt] at h0 h1 h2 h3 hb0 hb1 hb2 hb3
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add,
      Int.cast_sub] at h0 h1 h2 h3 hb0 hb1 hb2 hb3
    refine ⟨by dsimp [U, V]; field_simp [h2N, hNC]; linear_combination (N : ℂ) * h0 + hb0,
      by dsimp [U, V]; field_simp [h2N, hNC]; linear_combination (N : ℂ) * h1 + hb1,
      by dsimp [U, V]; field_simp [h2N, hNC]; linear_combination (N : ℂ) * h2 + hb2,
      by dsimp [U, V]; field_simp [h2N, hNC]; linear_combination (N : ℂ) * h3 + hb3⟩
  have hQ_eq (p q : Fin 2) : ∑ j : Fin 4, V j p * V j q = ∑ j : Fin 4, U j p * U j q :=
    relHadamard_dot_eq (U · p) (V · p) (U · q) (V · q) (hvec p) (hvec q)
  have hL_eq (p : Fin 2) : ∑ j : Fin 4, V j p * y j p = ∑ j : Fin 4, U j p * x j p :=
    relHadamard_dot_eq (U · p) (V · p) (x · p) (y · p) (hvec p) (hxy p)
  have h00 := hQ_eq 0 0; have h01 := hQ_eq 0 1; have h10 := hQ_eq 1 0; have h11 := hQ_eq 1 1
  have hl0 := hL_eq 0; have hl1 := hL_eq 1
  simp only [Fin.sum_univ_four, U, V] at h00 h01 h10 h11 hl0 hl1
  simp only [Fin.sum_univ_four, AlgebraicGeometry.quadOmega_apply,
    AlgebraicGeometry.bilinOmega_apply, AlgebraicGeometry.complexDot_apply, Matrix.mulVec,
    dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  linear_combination
    -(Real.pi : ℂ) * Complex.I * ((2 * N : ℂ) * Ω.val 0 0) * h00 -
    (Real.pi : ℂ) * Complex.I * ((2 * N : ℂ) * Ω.val 0 1) * h01 -
    (Real.pi : ℂ) * Complex.I * ((2 * N : ℂ) * Ω.val 1 0) * h10 -
    (Real.pi : ℂ) * Complex.I * ((2 * N : ℂ) * Ω.val 1 1) * h11 -
    2 * (Real.pi : ℂ) * Complex.I * (2 * N : ℂ) * hl0 -
    2 * (Real.pi : ℂ) * Complex.I * (2 * N : ℂ) * hl1

/-- Every level-$2N$ theta fiber vector `siegelThetaFiber N Ω z` satisfies the integral degree-$4$
Riemann quartic polynomial `siegelRiemannQuarticPoly N a' b'` whenever `2 • b = H_int a` (with the
fourth coordinate negated to match `(z, z, z, -z)`). -/
theorem siegelThetaFiber_satisfies_riemannQuartic (N : ℕ) [NeZero N]
    (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (z : Fin 2 → ℂ)
    (a b : Fin 4 → Fin 2 → ℤ)
    (hab : ∀ j : Fin 4, ∀ i : Fin 2, 2 * b j i = siegelHadamardInt a j i) :
    let toMod (c : Fin 4 → Fin 2 → ℤ) : Fin 4 → Fin 2 → ZMod (2 * N) :=
      ![fun i ↦ (c 0 i : ZMod (2 * N)), fun i ↦ (c 1 i : ZMod (2 * N)),
        fun i ↦ (c 2 i : ZMod (2 * N)), fun i ↦ -(c 3 i : ZMod (2 * N))]
    MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (siegelThetaFiber N Ω z)
      (siegelRiemannQuarticPoly N (toMod a) (toMod b)) = 0 := by
  intro toMod
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hinj : Function.Injective (siegelTwoTorsionHom N) := by
    intro ε₁ ε₂ h; ext i
    have hi := congrFun h i
    simp only [siegelTwoTorsionHom_apply] at hi
    have hv := congrArg ZMod.val hi
    have hlt (e : ZMod 2) : e.val * N < 2 * N := by have := e.val_lt; nlinarith
    rw [ZMod.val_natCast_of_lt (hlt (ε₁ i)), ZMod.val_natCast_of_lt (hlt (ε₂ i))] at hv
    exact ZMod.val_injective 2 (Nat.eq_of_mul_eq_mul_right hN hv)
  let eSub : (Fin 2 → ZMod 2) ≃ siegelTwoTorsionSubgroup N :=
    Equiv.ofBijective (fun ε ↦ ⟨siegelTwoTorsionHom N ε, AddMonoidHom.mem_range.mpr ⟨ε, rfl⟩⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, ε, hε⟩ ↦ ⟨ε, Subtype.ext hε⟩⟩
  have hneg2 (η : Fin 2 → ZMod 2) : -siegelTwoTorsionHom N η = siegelTwoTorsionHom N η := by
    ext i; simp only [Pi.neg_apply, siegelTwoTorsionHom_apply]
    have h2 : (((η i).val * N : ℕ) : ZMod (2 * N)) + (((η i).val * N : ℕ) : ZMod (2 * N)) = 0 := by
      rw [← Nat.cast_add, show (η i).val * N + (η i).val * N = (2 * N) * (η i).val by ring,
        Nat.cast_mul, ZMod.natCast_self, zero_mul]
    exact eq_of_sub_eq_zero (by linear_combination -h2)
  have hsum_eq (c : Fin 4 → Fin 2 → ℤ) :
      (∑ η : siegelTwoTorsionSubgroup N, ∏ j : Fin 4, siegelThetaFiber N Ω z (toMod c j + η.1)) =
        ∑ η : Fin 2 → ZMod 2, ∏ j : Fin 4,
          siegelThetaFiber N Ω (![z, z, z, -z] j)
            (fun i ↦ ((c j i : ℤ) : ZMod (2 * N)) + siegelTwoTorsionHom N η i) := by
    rw [← Equiv.sum_comp eSub]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    simp only [Fin.prod_univ_four, eSub, toMod, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    have h3 : siegelThetaFiber N Ω (-z)
        (fun i ↦ (c 3 i : ZMod (2 * N)) + siegelTwoTorsionHom N η i) =
        siegelThetaFiber N Ω z
          ((fun i ↦ -(c 3 i : ZMod (2 * N))) + siegelTwoTorsionHom N η) := by
      rw [siegelThetaFiber_neg_arg]; congr 1; ext i
      have hi : -siegelTwoTorsionHom N η i = siegelTwoTorsionHom N η i :=
        congrFun (hneg2 η) i
      change -((c 3 i : ZMod (2 * N)) + siegelTwoTorsionHom N η i) =
        -(c 3 i : ZMod (2 * N)) + siegelTwoTorsionHom N η i
      rw [neg_add, hi]
    exact congrArg (_ * ·) h3.symm
  simp only [siegelRiemannQuarticPoly, AlgebraicGeometry.averagedThetaSection_apply, map_sub,
    map_sum, map_prod, MvPolynomial.eval₂Hom_X', hsum_eq]
  refine sub_eq_zero.mpr (siegelThetaFiber_riemann_addition N Ω a b hab ![z, z, z, -z]
    ![z, z, z, -z] fun i ↦ ?_)
  refine ⟨by simp; ring, by simp; ring, by simp; ring, by simp; ring⟩

/-- Every level-$2N$ theta nullwerte vector `siegelThetaNull N Ω` satisfies the degree-$4$ Riemann
quartic polynomial `siegelRiemannQuarticPoly N (toMod a) (toMod b)`. -/
theorem siegelThetaNull_satisfies_riemannQuartic (N : ℕ) [NeZero N]
    (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (a b : Fin 4 → Fin 2 → ℤ)
    (hab : ∀ j : Fin 4, ∀ i : Fin 2, 2 * b j i = siegelHadamardInt a j i) :
    let toMod (c : Fin 4 → Fin 2 → ℤ) : Fin 4 → Fin 2 → ZMod (2 * N) :=
      ![fun i ↦ (c 0 i : ZMod (2 * N)), fun i ↦ (c 1 i : ZMod (2 * N)),
        fun i ↦ (c 2 i : ZMod (2 * N)), fun i ↦ -(c 3 i : ZMod (2 * N))]
    MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (siegelThetaNull N Ω)
      (siegelRiemannQuarticPoly N (toMod a) (toMod b)) = 0 :=
  siegelThetaFiber_satisfies_riemannQuartic N Ω 0 a b hab

/-- Projective degree-$4$ scaling invariance for `siegelRiemannQuarticPoly` over any commutative
ring `R`. -/
theorem siegelRiemannQuartic_proj_scaling (N : ℕ) [NeZero N]
    (a b : Fin 4 → Fin 2 → ZMod (2 * N)) {R : Type*} [CommRing R] (c : R)
    (v : (Fin 2 → ZMod (2 * N)) → R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) (c • v) (siegelRiemannQuarticPoly N a b) =
      c ^ 4 * MvPolynomial.eval₂Hom (Int.castRingHom R) v (siegelRiemannQuarticPoly N a b) := by
  have hH := (siegelRiemannQuarticPoly_isHomogeneous N a b).map (Int.castRingHom R)
  simpa [MvPolynomial.eval_map] using hH.eval_smul c v

end RiemannQuartics

/-! ### 3. Projective Fiber Point Separation ($4 \le 2N$) -/


end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
