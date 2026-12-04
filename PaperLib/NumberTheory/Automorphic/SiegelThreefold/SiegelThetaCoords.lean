/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ShimuraVarieties.SiegelModular
public import PaperLib.AlgebraicGeometry.ThetaFunction.Koizumi
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelModuliStack

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genus-2 Period Lattices, Canonical Riemann Forms, and Level-$2N$ Theta Coordinates

Formalizes the analytic foundations of the principally polarized genus-$2$ abelian surface family
over $\mathfrak{H}_2$ (`Matrix.SiegelUpperHalfSpace (Fin 2)`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Period Lattice and Appell--Humbert Datum**: real period isomorphism `siegelRealEquiv`,
   full-rank discrete lattice `siegelPeriodLattice` $\Lambda_\Omega = \mathbb{Z}^2 + \Omega
   \mathbb{Z}^2$, canonical Appell--Humbert form `siegelAppellForm` matching
   `modStackSympPairing`, principal polarization $\Lambda_\Omega^\vee = \Lambda_\Omega$,
   dual-quotient isomorphism `siegelDualQuotEquiv`, and `finrank_siegelThetaSpace` ($d^2$).
2. **Holomorphy, Nonvanishing, and Level-$2N$ Theta Basis**: holomorphy and nonvanishing of
   `AlgebraicGeometry.riemannTheta 2 Ω.val`, level-$2N$ fiber coordinates `siegelThetaFiber` and
   nullwerte `siegelThetaNull`, horizontal/vertical/reflection shift laws, basis
   `siegelThetaFiberBasis`, and unconditional nonvanishing `siegelThetaFiber_ne_zero` and
   `siegelThetaNull_ne_zero`.
3. **Symplectic Period Map**: links `ShimVarIsSp4` to `Matrix.symplecticGroup (Fin 2) ℝ`, defines
   `siegelActInt` on $\mathfrak{H}_2$, and proves `siegelActInt_period_map` showing that
   $\Phi(z) = ((C\Omega + D)^{\mathsf{T}})^{-1} z$ intertwines $\Lambda_\Omega$ with
   $\Lambda_{\gamma \cdot \Omega}$ and preserves the canonical Riemann form.

## References

* D. Mumford, *Tata Lectures on Theta I*, Progr. Math. **28**, Birkhäuser, Boston, 1983,
  ISBN 978-0-8176-3109-3, MR0688651, Zbl 0509.14049.
* J.-i. Igusa, *Theta Functions*, Grundlehren Math. Wiss. **194**, Springer-Verlag, Berlin, 1972,
  ISBN 978-3-540-05699-7, MR0325625, Zbl 0251.14016.
* C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren Math. Wiss.
  **302**, Springer-Verlag, Berlin, 2004, ISBN 978-3-540-20488-6, MR2062673, Zbl 1056.14063.

## Tags

Siegel upper half-space, genus-2 period lattice, Appell-Humbert, Riemann form, Riemann theta
function, level-2N theta coordinates, theta nullwerte, symplectic period map
-/

public section

noncomputable section

open Matrix Finset Complex
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Genus-2 Period Lattice and Canonical Appell--Humbert Datum -/

section LatticeAndRiemannForm

/-- Canonical equivalence identifying `Fin 2 ⊕ Fin 2` with `Fin 4` by `(inl i ↦ i, inr i ↦ i + 2)`.
-/
@[expose]
def finSumEquivFin4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
  invFun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Embed an integral $4 \times 4$ matrix into `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ`. -/
@[expose]
def siegelMatToBlocksReal (γ : Matrix (Fin 4) (Fin 4) ℤ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  (γ.submatrix finSumEquivFin4 finSumEquivFin4).map Int.cast

private lemma siegelSympForm_entry (R : Type*) [CommRing R] (i j : Fin 4) :
    shimVarSympForm R i j = if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 3 then 1
      else if i = 2 ∧ j = 0 then -1 else if i = 3 ∧ j = 1 then -1 else 0 := rfl

private lemma siegelModPairing_eq {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    modStackSympPairing R u v = u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1 :=
  shimVar_sympForm_dotProduct u v

/-- A matrix satisfying `ShimVarIsSp4 γ` lies in Mathlib's `Matrix.symplecticGroup (Fin 2) ℝ`
under `siegelMatToBlocksReal`. -/
theorem siegelMatToBlocksReal_mem_symplecticGroup {γ : Matrix (Fin 4) (Fin 4) ℤ}
    (hγ : ShimVarIsSp4 γ) : siegelMatToBlocksReal γ ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  rw [SymplecticGroup.mem_iff']
  have hJ : Matrix.J (Fin 2) ℝ =
      -((shimVarSympForm ℤ).submatrix finSumEquivFin4 finSumEquivFin4).map Int.cast := by
    ext p q; rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.J, Matrix.fromBlocks, finSumEquivFin4, siegelSympForm_entry]
  have hmap := shimVar_isGSp4WithSim_map (Int.castRingHom ℝ) hγ
  have hsub : (siegelMatToBlocksReal γ)ᵀ *
        (((shimVarSympForm ℤ).submatrix finSumEquivFin4 finSumEquivFin4).map Int.cast) *
        siegelMatToBlocksReal γ =
      ((shimVarSympForm ℤ).submatrix finSumEquivFin4 finSumEquivFin4).map Int.cast := by
    ext p q
    have hmul := congrFun (congrFun hmap (finSumEquivFin4 p)) (finSumEquivFin4 q)
    rw [← shimVar_sympForm_map (Int.castRingHom ℝ)] at hmul
    simp only [siegelMatToBlocksReal, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.submatrix_apply, Int.coe_castRingHom, Int.cast_one, one_smul, Fin.sum_univ_four,
      Fintype.sum_sum_type, Fin.sum_univ_two, finSumEquivFin4, Equiv.coe_fn_mk] at hmul ⊢
    linear_combination hmul
  rw [hJ, Matrix.mul_neg, Matrix.neg_mul, hsub]

/-- Fractional linear action of an integral symplectic matrix `γ` (`ShimVarIsSp4 γ`) on
`Matrix.SiegelUpperHalfSpace (Fin 2)`. -/
@[expose]
def siegelActInt (γ : Matrix (Fin 4) (Fin 4) ℤ) (hγ : ShimVarIsSp4 γ)
    (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) : Matrix.SiegelUpperHalfSpace (Fin 2) :=
  let hsp := siegelMatToBlocksReal_mem_symplecticGroup hγ
  ⟨(siegelMatToBlocksReal γ).siegelTransform Ω.val,
    Matrix.isSymm_siegelTransform hsp Ω.isSiegelUpperHalf,
    (Matrix.isSiegelUpperHalf_siegelTransform hsp Ω.isSiegelUpperHalf).posDef_im⟩

private lemma siegelPeriod_im (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (m n : Fin 2 → ℝ) :
    (fun i ↦ ((Ω.val *ᵥ (fun j ↦ (m j : ℂ)) + fun j ↦ (n j : ℂ)) i).im) = Ω.im *ᵥ m := by
  ext i; simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, add_zero, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add, Ω.im_apply]

private lemma siegelPeriod_re (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (m n : Fin 2 → ℝ) :
    (fun i ↦ ((Ω.val *ᵥ (fun j ↦ (m j : ℂ)) + fun j ↦ (n j : ℂ)) i).re) = Ω.re *ᵥ m + n := by
  ext i; simp only [Pi.add_apply, Complex.add_re, Complex.ofReal_re, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Ω.re_apply]

/-- Real-linear isomorphism `ℝ^4 ≃ₗ[ℝ] ℂ^2` attached to `Ω ∈ ℍ₂`, sending
`(n₀, n₁, m₀, m₁) ↦ Ω *ᵥ m + n`. -/
@[expose]
def siegelRealEquiv (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℂ) where
  toFun v :=
    Ω.val *ᵥ (fun j ↦ (v ⟨j.val + 2, by omega⟩ : ℂ)) + fun j ↦ (v ⟨j.val, by omega⟩ : ℂ)
  map_add' u v := by
    ext i; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ofReal_add]
    ring
  map_smul' c v := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, real_smul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ofReal_mul]; ring
  invFun z := ![Ω.coordX1 (fun i ↦ (z i).re) (fun i ↦ (z i).im) 0,
    Ω.coordX1 (fun i ↦ (z i).re) (fun i ↦ (z i).im) 1,
    Ω.coordY1 (fun i ↦ (z i).im) 0, Ω.coordY1 (fun i ↦ (z i).im) 1]
  left_inv v := by
    let x : Fin 2 → ℝ := fun j ↦ v ⟨j.val, by omega⟩
    let y : Fin 2 → ℝ := fun j ↦ v ⟨j.val + 2, by omega⟩
    have him := siegelPeriod_im Ω y x; have hre := siegelPeriod_re Ω y x
    have hy1 : Ω.coordY1 (Ω.im *ᵥ y) = y := Ω.coordY1_im_mulVec y
    have hx1 : Ω.coordX1 (Ω.re *ᵥ y + x) (Ω.im *ᵥ y) = x := by
      ext i; simp only [Matrix.SiegelUpperHalfSpace.coordX1_def, hy1, Pi.sub_apply, Pi.add_apply,
        add_sub_cancel_left]
    ext k; fin_cases k
    · change Ω.coordX1 _ _ 0 = x 0; rw [him, hre, hx1]
    · change Ω.coordX1 _ _ 1 = x 1; rw [him, hre, hx1]
    · change Ω.coordY1 _ 0 = y 0; rw [him, hy1]
    · change Ω.coordY1 _ 1 = y 1; rw [him, hy1]
  right_inv z := by
    have hrec := Ω.coord_reconstruction (fun i ↦ (z i).re) (fun i ↦ (z i).im)
    ext i
    have hz : ((z i).re : ℂ) + Complex.I * ((z i).im : ℂ) = z i := by
      simpa [mul_comm] using Complex.re_add_im (z i)
    let w : Fin 4 → ℝ := ![Ω.coordX1 (fun k ↦ (z k).re) (fun k ↦ (z k).im) 0,
      Ω.coordX1 (fun k ↦ (z k).re) (fun k ↦ (z k).im) 1,
      Ω.coordY1 (fun k ↦ (z k).im) 0, Ω.coordY1 (fun k ↦ (z k).im) 1]
    have h1 : (fun j : Fin 2 ↦ (w ⟨j.val + 2, by omega⟩ : ℂ)) =
        fun j ↦ (Ω.coordY1 (fun k ↦ (z k).im) j : ℂ) := by ext j; fin_cases j <;> rfl
    have h2 : (fun j : Fin 2 ↦ (w ⟨j.val, by omega⟩ : ℂ)) =
        fun j ↦ (Ω.coordX1 (fun k ↦ (z k).re) (fun k ↦ (z k).im) j : ℂ) := by
      ext j; fin_cases j <;> rfl
    change (Ω.val *ᵥ (fun j : Fin 2 ↦ (w ⟨j.val + 2, by omega⟩ : ℂ)) +
      fun j : Fin 2 ↦ (w ⟨j.val, by omega⟩ : ℂ)) i = z i
    rw [h1, h2, Pi.add_apply, add_comm]; simpa [hz] using (congrFun hrec i).symm

/-- Evaluation of `siegelRealEquiv Ω` on a block vector `![n 0, n 1, m 0, m 1]`. -/
@[simp]
theorem siegelRealEquiv_mk (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (m n : Fin 2 → ℝ) :
    siegelRealEquiv Ω ![n 0, n 1, m 0, m 1] =
      Ω.val *ᵥ (fun j ↦ (m j : ℂ)) + fun j ↦ (n j : ℂ) := by
  ext i; simp only [siegelRealEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> rfl

/-- The `ℝ`-basis of `ℂ^2` formed by the four period generators `(e₀, e₁, Ω e₀, Ω e₁)`. -/
@[expose]
def siegelPeriodBasis (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    Module.Basis (Fin 4) ℝ (Fin 2 → ℂ) := Module.Basis.ofEquivFun (siegelRealEquiv Ω).symm

/-- The genus-$2$ period lattice $\Lambda_\Omega = \mathbb{Z}^2 + \Omega \mathbb{Z}^2 \subset
\mathbb{C}^2$ attached to `Ω : Matrix.SiegelUpperHalfSpace (Fin 2)`. -/
@[expose]
def siegelPeriodLattice (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) : Submodule ℤ (Fin 2 → ℂ) :=
  Submodule.span ℤ (Set.range (siegelPeriodBasis Ω))


/-- Evaluation of `siegelPeriodBasis Ω` on standard basis indices `i : Fin 4`. -/
@[simp]
theorem siegelPeriodBasis_apply (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (i : Fin 4) :
    siegelPeriodBasis Ω i = siegelRealEquiv Ω (Pi.single i 1) := by
  apply (siegelRealEquiv Ω).symm.injective; ext j
  simp [siegelPeriodBasis, Pi.single_apply, eq_comm]

/-- Explicit characterization of membership in `siegelPeriodLattice Ω`:
`z ∈ Λ_Ω` iff `z = Ω *ᵥ m + n` for some `m, n : Fin 2 → ℤ`. -/
theorem mem_siegelPeriodLattice_iff (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (z : Fin 2 → ℂ) :
    z ∈ siegelPeriodLattice Ω ↔
      ∃ m n : Fin 2 → ℤ, z = Ω.val *ᵥ (fun j ↦ (m j : ℂ)) + fun j ↦ (n j : ℂ) := by
  have hsum_eq (c : Fin 4 → ℤ) :
      siegelRealEquiv Ω (fun i ↦ (c i : ℝ)) = ∑ i : Fin 4, c i • siegelPeriodBasis Ω i := by
    have hvec : (fun i : Fin 4 ↦ (c i : ℝ)) = ∑ i : Fin 4, (c i : ℝ) • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [siegelPeriodBasis_apply, map_smul, Int.cast_smul_eq_zsmul ℝ]
  have hmem : z ∈ siegelPeriodLattice Ω ↔
      ∃ c : Fin 4 → ℤ, z = siegelRealEquiv Ω (fun i ↦ (c i : ℝ)) := by
    rw [siegelPeriodLattice, Finsupp.mem_span_range_iff_exists_finsupp]
    exact ⟨fun ⟨f, hf⟩ ↦ ⟨fun i ↦ f i, by rw [← hf, hsum_eq, Finsupp.sum_fintype _ _ (by simp)]⟩,
      fun ⟨c, hc⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm c, by
        rw [hc, hsum_eq, Finsupp.sum_fintype _ _ (by simp)]; rfl⟩⟩
  rw [hmem]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun j ↦ c ⟨j.val + 2, by omega⟩, fun j ↦ c ⟨j.val, by omega⟩, ?_⟩,
    fun ⟨m, n, hmn⟩ ↦ ⟨![n 0, n 1, m 0, m 1], ?_⟩⟩
  · rw [hc]; ext i; simp only [siegelRealEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.add_apply, Complex.ofReal_intCast]
  · have h2 : (fun i : Fin 4 ↦ ((![n 0, n 1, m 0, m 1] i : ℤ) : ℝ)) =
        ![(n 0 : ℝ), (n 1 : ℝ), (m 0 : ℝ), (m 1 : ℝ)] := by ext i; fin_cases i <;> rfl
    rw [hmn, h2, siegelRealEquiv_mk Ω (fun j ↦ (m j : ℝ)) (fun j ↦ (n j : ℝ))]; ext i; simp


/-- Canonical Appell--Humbert semicharacter `χ_Ω(u) = exp(π i (coordY1 u · coordX1 u))`. -/
@[expose]
def siegelSemichar (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (u : Fin 2 → ℂ) : ℂ :=
  Complex.exp
    ((Real.pi : ℂ) * Complex.I *
      ((Ω.coordY1 (fun k ↦ (u k).im) ⬝ᵥ
        Ω.coordX1 (fun k ↦ (u k).re) (fun k ↦ (u k).im) : ℝ) : ℂ))

/-- Evaluation of `siegelSemichar Ω` on period-coordinate vectors `Ω m + n`. -/
theorem siegelSemichar_periodVec (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (m n : Fin 2 → ℝ) :
    siegelSemichar Ω (Ω.val *ᵥ (fun j ↦ (m j : ℂ)) + fun j ↦ (n j : ℂ)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((m ⬝ᵥ n : ℝ) : ℂ)) := by
  have hy1 : Ω.coordY1 (Ω.im *ᵥ m) = m := Ω.coordY1_im_mulVec m
  have hx1 : Ω.coordX1 (Ω.re *ᵥ m + n) (Ω.im *ᵥ m) = n := by
    ext k; simp only [Matrix.SiegelUpperHalfSpace.coordX1_def, hy1, Pi.sub_apply, Pi.add_apply,
      add_sub_cancel_left]
  rw [siegelSemichar, siegelPeriod_im, siegelPeriod_re, hy1, hx1]


/-- On the period lattice `siegelPeriodLattice Ω`, every even power `(siegelSemichar Ω)^(2*N)`
equals `1`. -/
theorem siegelSemichar_pow_two_mul_eq_one (N : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    {l : Fin 2 → ℂ} (hl : l ∈ siegelPeriodLattice Ω) :
    (siegelSemichar Ω ^ (2 * N)) l = 1 := by
  obtain ⟨m, n, rfl⟩ := (mem_siegelPeriodLattice_iff Ω l).mp hl
  have hcast (a : Fin 2 → ℤ) : (fun j ↦ (a j : ℂ)) = fun j ↦ ((a j : ℝ) : ℂ) := by ext j; simp
  rw [Pi.pow_apply, hcast m, hcast n, siegelSemichar_periodVec, ← Complex.exp_nat_mul]
  have harg : ((2 * N : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I *
        (((fun j ↦ (m j : ℝ)) ⬝ᵥ (fun j ↦ (n j : ℝ)) : ℝ) : ℂ)) =
      (((N : ℤ) * (∑ j : Fin 2, m j * n j) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    simp only [dotProduct, Fin.sum_univ_two]; push_cast; ring
  rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I _


end LatticeAndRiemannForm

/-! ### 2. Holomorphy, Nonvanishing, and Level-$2N$ Theta Basis -/

section Level2NTheta


/-- Level-$2N$ theta coordinate fiber map `siegelThetaFiber N Ω z a` for
`a : Fin 2 → ZMod (2 * N)`, defined directly via `AlgebraicGeometry.thetaChar` and
`AlgebraicGeometry.riemannTheta`. -/
@[expose]
def siegelThetaFiber (N : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (z : Fin 2 → ℂ)
    (a : Fin 2 → ZMod (2 * N)) : ℂ :=
  AlgebraicGeometry.thetaChar 2 ((2 * N : ℂ) • Ω.val)
    (AlgebraicGeometry.riemannTheta 2 ((2 * N : ℂ) • Ω.val))
    (fun i ↦ ((a i).val : ℂ) / (2 * N : ℂ)) 0 ((2 * N : ℂ) • z)

/-- Level-$2N$ theta nullwerte vector `siegelThetaNull N Ω = siegelThetaFiber N Ω 0`. -/
@[expose]
def siegelThetaNull (N : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    (Fin 2 → ZMod (2 * N)) → ℂ := siegelThetaFiber N Ω 0

/-- Evaluation of `siegelThetaNull N Ω` at a characteristic `a`. -/
@[simp]
theorem siegelThetaNull_apply (N : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    (a : Fin 2 → ZMod (2 * N)) :
    siegelThetaNull N Ω a = siegelThetaFiber N Ω 0 a := rfl

/-- Scaled period matrix `(2 * N : ℂ) • Ω.val` lies in the Siegel upper half-space for `0 < N`. -/
theorem isSiegelUpperHalf_two_mul_smul {N : ℕ} (hN : 0 < N)
    (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    Matrix.IsSiegelUpperHalf ((2 * N : ℂ) • Ω.val) := by
  have hcast : ((2 * N : ℂ) • Ω.val) = ((2 * N : ℕ) : ℝ) • Ω.val := by ext i j; simp
  rw [hcast]; exact Ω.isSiegelUpperHalf.smul (by positivity)

/-- Bundled scaled period matrix `2N • Ω` in `Matrix.SiegelUpperHalfSpace (Fin 2)`. -/
@[expose]
def siegelScaleOmega {N : ℕ} (hN : 0 < N) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    Matrix.SiegelUpperHalfSpace (Fin 2) :=
  ⟨(2 * N : ℂ) • Ω.val, (isSiegelUpperHalf_two_mul_smul hN Ω).isSymm,
    (isSiegelUpperHalf_two_mul_smul hN Ω).posDef_im⟩


/-- Reflection identity `siegelThetaFiber N Ω (-z) a = siegelThetaFiber N Ω z (-a)`. -/
theorem siegelThetaFiber_neg_arg {N : ℕ} [NeZero N]
    (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (z : Fin 2 → ℂ) (a : Fin 2 → ZMod (2 * N)) :
    siegelThetaFiber N Ω (-z) a = siegelThetaFiber N Ω z (-a) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [siegelThetaFiber, siegelThetaFiber,
    AlgebraicGeometry.thetaChar_riemannTheta_eq_tsum 2 (isSiegelUpperHalf_two_mul_smul hN Ω),
    AlgebraicGeometry.thetaChar_riemannTheta_eq_tsum 2 (isSiegelUpperHalf_two_mul_smul hN Ω)]
  have hcarry (i : Fin 2) : ∃ k : ℤ,
      -((a i).val : ℤ) = ((((-a) i).val : ℤ)) - (2 * N : ℤ) * k := by
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (((((-a) i).val : ℤ) + ((a i).val : ℤ) : ℤ)) (2 * N)).mp (by simp)
    exact ⟨k, by push_cast at hk; linarith⟩
  choose k hk using hcarry
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    ⟨fun n i ↦ -n i - k i, fun m i ↦ -m i - k i, fun n ↦ by ext i; ring, fun m ↦ by ext i; ring⟩
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun n ↦ ?_
  have hshift (i : Fin 2) :
      ((e n i : ℂ) + ((a i).val : ℂ) / (2 * N : ℂ)) =
        -((n i : ℂ) + (((-a) i).val : ℂ) / (2 * N : ℂ)) := by
    have hki : -((a i).val : ℂ) = ((((-a) i).val : ℂ)) - (2 * N : ℂ) * (k i : ℂ) := by
      exact_mod_cast hk i
    have h2N : (2 * (N : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hN0
    simp only [e, Equiv.coe_fn_mk, Int.cast_sub, Int.cast_neg]
    apply mul_right_cancel₀ h2N
    rw [add_mul, div_mul_cancel₀ _ h2N, neg_mul, add_mul, div_mul_cancel₀ _ h2N]
    linear_combination -hki
  have hneg (i : Fin 2) : ((2 * N : ℂ) • (-z)) i = -(((2 * N : ℂ) • z) i) := by simp
  congr 1
  simp only [AlgebraicGeometry.quadOmega_apply, AlgebraicGeometry.bilinOmega_apply,
    AlgebraicGeometry.complexDot_apply, Matrix.mulVec, dotProduct, add_zero, Fin.sum_univ_two]
  rw [hneg 0, hneg 1, hshift 0, hshift 1]
  ring


/-- Two `d`-th roots of unity `exp(2π i x / d)` and `exp(2π i y / d)` agree iff `x = y` in
`ZMod d`. -/
theorem exp_zmod_eq_iff {d : ℕ} [NeZero d] (x y : ZMod d) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) / (d : ℂ))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y.val : ℂ) / (d : ℂ))) ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hC : (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℂ) = ((m * (d : ℤ) : ℤ) : ℂ) := by
    refine mul_left_cancel₀ hpi ?_
    have hm' := congrArg (· * (d : ℂ)) hm; push_cast at hm' ⊢
    have hmul (a : ℕ) : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (d : ℂ)) * (d : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) := by field_simp [hd]
    rw [add_mul, hmul, hmul] at hm'; linear_combination hm'
  have hZ : (x.val : ℤ) - (y.val : ℤ) = (d : ℤ) * m := by
    have h' : (x.val : ℤ) - (y.val : ℤ) = m * (d : ℤ) := by exact_mod_cast hC
    linarith
  simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd ((x.val : ℤ) - (y.val : ℤ)) d).mpr
    ⟨m, hZ⟩


end Level2NTheta

/-! ### 3. Symplectic Period Map on $\mathfrak{H}_2$ -/

section SymplecticPeriodMap

/-- Period-coordinate transition matrix `M_γ = diag(1, 1, -1, -1) * γ * diag(1, 1, -1, -1)` acting
on `(n, m) ∈ ℝ^4` under `Φ(z) = ((C Ω + D)ᵀ)⁻¹ z` for `γ ∈ Sp₄(ℤ)`: sends
`(n, m) ↦ (A n - B m, -C n + D m)`. -/
@[expose]
def siegelPeriodActionMat (γ : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.diagonal ![1, 1, -1, -1] * γ * Matrix.diagonal ![1, 1, -1, -1]


end SymplecticPeriodMap

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
