module

public import PaperLib.RingTheory.IntegralClosure.RoundTwo

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Pohst–Zassenhaus Round-2 Linear Algebra, Basis Update, and Trace-Cramer Degree Bounds

This module completes the Pohst–Zassenhaus Round-2 maximal order framework begun in
`PaperLib.RingTheory.IntegralClosure.RoundTwo`:
* explicit finite-field linear-algebraic characterizations of `radicalSubspace` (as the kernel of
  iterated Frobenius `a ↦ a ^ (|E| ^ e)`) and `multiplierSubspace` (using only `T(α)` and `T'(α)`);
* the constructive basis update `IsOrderBasis.updateBasis` along `C ∈ GL_D(E)` dividing the first
  `r` rows by `X - α`, preserving `IsOrderBasis` and dividing `discPoly` by `(X - α) ^ (2 r)`;
* the trace-Cramer coordinate degree bound `natDegree_coord_le_of_ord_ge` showing
  `deg(p_j) ≤ 3 L_0 + r`
  for every `f = ∑ p_j(X) v_j ∈ integralClosure E[X] K` with `-ord_{P_∞}(f) ≤ r` at a unique
  infinite place `P_∞`.

## Main definitions

* `PaperLib.RingTheory.frobPowAt`: iterated Frobenius `a ↦ a ^ (|E| ^ e)` in the fiber algebra.
* `PaperLib.RingTheory.radicalSubspace`: kernel of `frobPowAt` in `Fin D → E`.
* `PaperLib.RingTheory.multiplierSubspace`: finite-field subspace cutting out `(X - α) · (A' / A)`.
* `PaperLib.RingTheory.updateTensor`: transformed polynomial multiplication tensor after basis
  enlargement at `X - α`.

## Main results

* `PaperLib.RingTheory.mem_radicalSubspace_iff`: exact equivalence with `piRadical`.
* `PaperLib.RingTheory.mem_multiplierSubspace_iff`: exact equivalence with `multiplierOrder`.
* `PaperLib.RingTheory.IsOrderBasis.updateBasis`: preservation of `IsOrderBasis` and discriminant
  degree drop `deg Δ(T') + 2 r = deg Δ(T)`.
* `PaperLib.RingTheory.natDegree_coord_le_of_ord_ge`: trace-Cramer coordinate degree bound
  `deg(p_j) ≤ 3 L_0 + r`.

## References

* Henri Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, Springer, 1993,
  Section 6.1 (Theorem 6.1.3 and Algorithm 6.1.8).
* Michael Pohst and Hans Zassenhaus, *Algorithmic Algebraic Number Theory*, Cambridge University
  Press, 1989, Chapter 6.
-/

public section

open Polynomial Matrix TauCeti
open scoped BigOperators

namespace PaperLib.RingTheory

section RoundTwoUpdate

variable {E K : Type*} [Field E] [Field K]
variable [Algebra E K] [Algebra E[X] K] [Algebra (RatFunc E) K]
variable [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K]

omit [Algebra (RatFunc E) K] [IsScalarTower E[X] (RatFunc E) K] in
private theorem algebraMap_C_eq (c : E) : algebraMap E[X] K (C c) = algebraMap E K c :=
  (IsScalarTower.algebraMap_apply E E[X] K c).symm

omit [Algebra E K] [IsScalarTower E E[X] K] in
private theorem algebraMap_poly_injective : Function.Injective (algebraMap E[X] K) := by
  have hcomp : (algebraMap E[X] K : E[X] → K) =
      (algebraMap (RatFunc E) K) ∘ (algebraMap E[X] (RatFunc E)) := by
    ext p; exact IsScalarTower.algebraMap_apply E[X] (RatFunc E) K p
  rw [hcomp]
  exact (RingHom.injective (algebraMap (RatFunc E) K)).comp
    (FaithfulSMul.algebraMap_injective E[X] (RatFunc E))

private theorem eval_sum_eq {ι : Type*} (s : Finset ι) (f : ι → E[X]) (α : E) :
    (∑ i ∈ s, f i).eval α = ∑ i ∈ s, (f i).eval α := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-! ### 3. Linear-Algebraic Characterization of the Radical and Multiplier Subspace -/

/-- Iterative `E`-algebra power `a ^ n` in the fiber algebra `(Fin D → E, mulAt T α)`.
Because `(a + b) ^ |E| = a ^ |E| + b ^ |E|` and `(c • a) ^ |E| = c • a ^ |E|`, repeated
`|E|`-th powering is an `E`-linear endomorphism of `Fin D → E`. -/
def mulAtPow {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E) (oneVec : Fin D → E)
    (a : Fin D → E) : ℕ → Fin D → E
  | 0 => oneVec
  | n + 1 => mulAt T α a (mulAtPow T α oneVec a n)

@[simp]
theorem mulAtPow_zero {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E) (oneVec a : Fin D → E) :
    mulAtPow T α oneVec a 0 = oneVec := by rfl

@[simp]
theorem mulAtPow_succ {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E) (oneVec a : Fin D → E)
    (n : ℕ) :
    mulAtPow T α oneVec a (n + 1) = mulAt T α a (mulAtPow T α oneVec a n) := by rfl

omit [Algebra E K] [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K] in
/-- Expressing `mulAtPow T α oneVec (evalCoords α p) n` as `evalCoords α` of `(∑ p_i v_i) ^ n`. -/
theorem exists_poly_pow_evalCoords {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E)
    {p1 : Fin D → E[X]} (hp1 : (1 : K) = ∑ i : Fin D, algebraMap E[X] K (p1 i) * v i)
    (p : Fin D → E[X]) :
    ∀ n : ℕ, ∃ r : Fin D → E[X],
      (∑ i : Fin D, algebraMap E[X] K (p i) * v i) ^ n =
        (∑ i : Fin D, algebraMap E[X] K (r i) * v i) ∧
      evalCoords α r = mulAtPow T α (evalCoords α p1) (evalCoords α p) n
  | 0 => ⟨p1, by simpa using hp1, rfl⟩
  | n + 1 => by
    obtain ⟨r, hr, hrev⟩ := exists_poly_pow_evalCoords h α hp1 p n
    let r' : Fin D → E[X] := fun k => ∑ i : Fin D, ∑ j : Fin D, p i * r j * T i j k
    refine ⟨r', ?_, ?_⟩
    · rw [pow_succ', hr]
      exact mul_sum_poly h p r
    · rw [evalCoords_mul, hrev]
      rfl

/-- Membership in `piRadical h α` in terms of `mulAtPow`: for any `k ≥ D` (in particular
`k = Fintype.card E ^ e ≥ D`), `liftCoords v u ∈ piRadical h α ↔ mulAtPow T α oneVec u k = 0`. -/
theorem liftCoords_mem_piRadical_iff_mulAtPow_eq_zero {D : ℕ} {v : Fin D → K}
    {T : Fin D → Fin D → Fin D → E[X]} (h : IsOrderBasis (E := E) v T) (α : E)
    {p1 : Fin D → E[X]} (hp1 : (1 : K) = ∑ i : Fin D, algebraMap E[X] K (p1 i) * v i)
    {k : ℕ} (hk : D ≤ k) (u : Fin D → E) :
    ⟨liftCoords (E := E) v u, liftCoords_mem_orderSubalgebra h u⟩ ∈ piRadical h α ↔
      mulAtPow T α (evalCoords α p1) u k = 0 := by
  let pu : Fin D → E[X] := fun i => C (u i)
  have hpu_eval : evalCoords α pu = u := evalCoords_C α u
  have hpu_val : (∑ i : Fin D, algebraMap E[X] K (pu i) * v i) = liftCoords (E := E) v u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show pu i = C (u i) from rfl, algebraMap_C_eq]
  obtain ⟨r, hr, hrev⟩ := exists_poly_pow_evalCoords h α hp1 pu k
  rw [hpu_val] at hr
  rw [hpu_eval] at hrev
  constructor
  · intro hmem
    obtain ⟨w, hw⟩ := pow_rank_mem_pi_mul_of_mem_piRadical h α hmem
    have hpowk : (liftCoords (E := E) v u) ^ k =
        algebraMap E[X] K (X - C α) *
          ((w : K) * (liftCoords (E := E) v u) ^ (k - D)) := by
      have : (liftCoords (E := E) v u) ^ k =
          (liftCoords (E := E) v u) ^ D * (liftCoords (E := E) v u) ^ (k - D) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [this, hw, mul_assoc]
    have hprod_mem : (w : K) * (liftCoords (E := E) v u) ^ (k - D) ∈ h.orderSubalgebra :=
      mul_mem w.2 (pow_mem (liftCoords_mem_orderSubalgebra h u) (k - D))
    obtain ⟨pw, hpw⟩ := h.mem_orderSubalgebra_iff_exists_poly.mp hprod_mem
    rw [hpw, Finset.mul_sum] at hpowk
    have hcoeff : ∀ i : Fin D, r i = (X - C α) * pw i := by
      have hdiff : ∑ i : Fin D, (r i - (X - C α) * pw i) • v i = 0 := by
        have h1 : (∑ i : Fin D, algebraMap E[X] K (r i) * v i) -
            (∑ i : Fin D, algebraMap E[X] K ((X - C α) * pw i) * v i) = 0 := by
          rw [sub_eq_zero, ← hr, hpowk]
          refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
        simp_rw [sub_smul, Algebra.smul_def]
        rw [Finset.sum_sub_distrib]
        exact h1
      intro i
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h.linearIndependent_poly _ hdiff i)
    rw [← hrev]
    ext i
    simp [evalCoords_apply, hcoeff i]
  · intro h0
    rw [← hrev] at h0
    have hdvd : ∀ i : Fin D, (X - C α) ∣ r i := fun i =>
      Polynomial.dvd_iff_isRoot.mpr (congrFun h0 i)
    choose s hs using hdvd
    refine ⟨k, ⟨∑ i : Fin D, algebraMap E[X] K (s i) * v i,
      h.mem_orderSubalgebra_iff_exists_poly.mpr ⟨s, rfl⟩⟩, ?_⟩
    rw [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [hs i, map_mul, mul_assoc]

/-- The linear subspace of `E^D` cutting out the Round-2 multiplier step:
`u ∈ multiplierSubspace T α N ↔ u ∈ N ∧ (∀ n ∈ N, mulAt T α u n = 0 ∧ derivMulAt T α u n ∈ N)`. -/
def multiplierSubspace {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E)
    (N : Submodule E (Fin D → E)) : Submodule E (Fin D → E) where
  carrier := {u | u ∈ N ∧ ∀ n ∈ N, mulAt T α u n = 0 ∧ derivMulAt T α u n ∈ N}
  add_mem' := by
    rintro u₁ u₂ ⟨h1, hm1⟩ ⟨h2, hm2⟩
    refine ⟨add_mem h1 h2, fun n hn => ⟨?_, ?_⟩⟩
    · rw [mulAt_add_left, (hm1 n hn).1, (hm2 n hn).1, add_zero]
    · rw [derivMulAt_add_left]
      exact add_mem (hm1 n hn).2 (hm2 n hn).2
  zero_mem' := ⟨zero_mem N, fun n _ => ⟨mulAt_zero_left T α n, by
    rw [derivMulAt_zero_left]; exact zero_mem N⟩⟩
  smul_mem' := by
    rintro c u ⟨hu, hm⟩
    refine ⟨Submodule.smul_mem N c hu, fun n hn => ⟨?_, ?_⟩⟩
    · rw [mulAt_smul_left, (hm n hn).1, smul_zero]
    · rw [derivMulAt_smul_left]
      exact Submodule.smul_mem N c (hm n hn).2

/-- Exact equivalence between `multiplierSubspace` and `multiplierOrder h α`:
for `N = {u | liftCoords v u ∈ piRadical h α}`,
`u ∈ multiplierSubspace T α N ↔ (X - C α)⁻¹ * liftCoords v u ∈ multiplierOrder h α`. -/
theorem mem_multiplierSubspace_def {D : ℕ} {T : Fin D → Fin D → Fin D → E[X]} {α : E}
    {N : Submodule E (Fin D → E)} {u : Fin D → E} :
    u ∈ multiplierSubspace T α N ↔
      u ∈ N ∧ ∀ n ∈ N, mulAt T α u n = 0 ∧ derivMulAt T α u n ∈ N := by rfl

theorem mem_multiplierSubspace_iff {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E)
    (N : Submodule E (Fin D → E))
    (hN : ∀ u : Fin D → E,
      u ∈ N ↔ ⟨liftCoords (E := E) v u, liftCoords_mem_orderSubalgebra h u⟩ ∈ piRadical h α)
    (u : Fin D → E) :
    u ∈ multiplierSubspace T α N ↔
      (algebraMap E[X] K (X - C α))⁻¹ * liftCoords (E := E) v u ∈ multiplierOrder h α := by
  let π : E[X] := X - C α
  have hpi0 : algebraMap E[X] K π ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap_poly_injective (E := E) (K := K))).mpr (X_sub_C_ne_zero α)
  -- Helper: any `x ∈ A` writes as `liftCoords v (evalCoords α p) + π * q`, so
  -- `x ∈ piRadical ↔ evalCoords α p ∈ N`.
  have hrad_iff : ∀ (p : Fin D → E[X]),
      ⟨∑ i, algebraMap E[X] K (p i) * v i, h.mem_orderSubalgebra_iff_exists_poly.mpr ⟨p, rfl⟩⟩ ∈
        piRadical h α ↔ evalCoords α p ∈ N := by
    intro p
    have hdiv : ∀ i : Fin D, ∃ qi : E[X], p i - C (evalCoords α p i) = π * qi := fun i =>
      X_sub_C_dvd_sub_C_evalCoords α p i
    choose qp hqp using hdiv
    let q : h.orderSubalgebra :=
      ⟨∑ i, algebraMap E[X] K (qp i) * v i, h.mem_orderSubalgebra_iff_exists_poly.mpr ⟨qp, rfl⟩⟩
    have hsplit :
        (⟨∑ i, algebraMap E[X] K (p i) * v i,
            h.mem_orderSubalgebra_iff_exists_poly.mpr ⟨p, rfl⟩⟩ : h.orderSubalgebra) =
          ⟨liftCoords (E := E) v (evalCoords α p), liftCoords_mem_orderSubalgebra h _⟩ +
          ⟨algebraMap E[X] K π * (q : K), mul_mem (algebraMap_mem _ π) q.2⟩ := by
      apply Subtype.ext
      change (∑ i, algebraMap E[X] K (p i) * v i) =
        liftCoords (E := E) v (evalCoords α p) + algebraMap E[X] K π * (q : K)
      rw [liftCoords_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : p i = C (evalCoords α p i) + π * qp i := eq_add_of_sub_eq' (hqp i)
      rw [hi, map_add, map_mul, add_mul, mul_assoc, algebraMap_C_eq]
    rw [hsplit, hN]
    constructor
    · intro hadd
      have hsub := sub_mem hadd (pi_mul_mem_piRadical h α q)
      convert hsub using 1
      apply Subtype.ext
      change _ = _ + _ - _
      simp [π]
    · intro hmem
      exact add_mem hmem (pi_mul_mem_piRadical h α q)
  constructor
  · rintro ⟨huN, hmul⟩ x hx
    obtain ⟨px, hpx⟩ := h.mem_orderSubalgebra_iff_exists_poly.mp x.2
    have hdiv : ∀ i : Fin D, ∃ qi : E[X], px i - C (evalCoords α px i) = π * qi := fun i =>
      X_sub_C_dvd_sub_C_evalCoords α px i
    choose qx hqx using hdiv
    let q : h.orderSubalgebra :=
      ⟨∑ i, algebraMap E[X] K (qx i) * v i, h.mem_orderSubalgebra_iff_exists_poly.mpr ⟨qx, rfl⟩⟩
    have hx_split : (x : K) =
        liftCoords (E := E) v (evalCoords α px) + algebraMap E[X] K π * (q : K) := by
      rw [hpx, liftCoords_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : px i = C (evalCoords α px i) + π * qx i := eq_add_of_sub_eq' (hqx i)
      rw [hi, map_add, map_mul, add_mul, mul_assoc, algebraMap_C_eq]
    have hnx : evalCoords α px ∈ N := by
      rw [← hrad_iff px]
      convert hx using 1
      exact Subtype.ext hpx.symm
    obtain ⟨h0, hderiv⟩ := hmul (evalCoords α px) hnx
    obtain ⟨r, hr_eq, hr_eval⟩ := exists_div_X_sub_C_and_eval_eq_derivMulAt T α h0
    let y₁ : h.orderSubalgebra :=
      ⟨∑ k, algebraMap E[X] K (r k) * v k, h.mem_orderSubalgebra_iff_exists_poly.mpr ⟨r, rfl⟩⟩
    have hy₁_rad : y₁ ∈ piRadical h α := by
      rw [hrad_iff r, hr_eval]; exact hderiv
    have hy₁_eq : (algebraMap E[X] K π)⁻¹ * liftCoords (E := E) v u *
        liftCoords (E := E) v (evalCoords α px) = (y₁ : K) := by
      have hprod : liftCoords (E := E) v u * liftCoords (E := E) v (evalCoords α px) =
          algebraMap E[X] K π * (y₁ : K) := by
        have hl1 : liftCoords (E := E) v u = ∑ i, algebraMap E[X] K (C (u i)) * v i :=
          Finset.sum_congr rfl fun i _ => by rw [algebraMap_C_eq]
        have hl2 : liftCoords (E := E) v (evalCoords α px) =
            ∑ i, algebraMap E[X] K (C (evalCoords α px i)) * v i :=
          Finset.sum_congr rfl fun i _ => by rw [algebraMap_C_eq]
        rw [hl1, hl2, mul_sum_poly h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [← hr_eq k, map_mul, mul_assoc]
      rw [mul_assoc, hprod, inv_mul_cancel_left₀ hpi0]
    let y₂ : h.orderSubalgebra :=
      ⟨liftCoords (E := E) v u, liftCoords_mem_orderSubalgebra h u⟩ * q
    have hy₂_rad : y₂ ∈ piRadical h α := Ideal.mul_mem_right q _ ((hN u).mp huN)
    refine ⟨y₁ + y₂, add_mem hy₁_rad hy₂_rad, ?_⟩
    rw [hx_split, mul_add, hy₁_eq]
    have hterm2 : (algebraMap E[X] K π)⁻¹ * liftCoords (E := E) v u *
        (algebraMap E[X] K π * (q : K)) = (y₂ : K) := by
      change _ = liftCoords (E := E) v u * (q : K)
      calc (algebraMap E[X] K π)⁻¹ * liftCoords (E := E) v u * (algebraMap E[X] K π * (q : K))
          = ((algebraMap E[X] K π)⁻¹ * algebraMap E[X] K π) *
              (liftCoords (E := E) v u * (q : K)) := by ring
        _ = liftCoords (E := E) v u * (q : K) := by rw [inv_mul_cancel₀ hpi0, one_mul]
    rw [hterm2]; rfl
  · intro hz
    -- First show `u ∈ N`: test on `π * 1 ∈ piRadical h α`.
    have huN : u ∈ N := by
      have hpi_mem : (⟨algebraMap E[X] K π, algebraMap_mem h.orderSubalgebra π⟩ :
          h.orderSubalgebra) ∈ piRadical h α := by
        convert pi_mul_mem_piRadical h α 1 using 1
        apply Subtype.ext
        simp [π]
      obtain ⟨y, hy, hyeq⟩ := hz _ hpi_mem
      have hyeq' : liftCoords (E := E) v u = (y : K) := by
        have : (algebraMap E[X] K π)⁻¹ * liftCoords (E := E) v u * algebraMap E[X] K π =
            liftCoords (E := E) v u := by
          rw [mul_comm _ (algebraMap E[X] K π), ← mul_assoc, mul_inv_cancel₀ hpi0, one_mul]
        exact this.symm.trans hyeq
      rw [hN]
      convert hy using 1
      exact Subtype.ext hyeq'
    refine ⟨huN, fun n hn => ?_⟩
    obtain ⟨y, hy, hyeq⟩ := hz ⟨liftCoords (E := E) v n, liftCoords_mem_orderSubalgebra h n⟩
      ((hN n).mp hn)
    obtain ⟨py, hpy⟩ := h.mem_orderSubalgebra_iff_exists_poly.mp y.2
    have hprod : liftCoords (E := E) v u * liftCoords (E := E) v n =
        algebraMap E[X] K π * (y : K) := by
      have h1 := congrArg (fun t => algebraMap E[X] K π * t) hyeq
      dsimp only at h1
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpi0, one_mul] at h1
      exact h1
    have hl1 : liftCoords (E := E) v u = ∑ i, algebraMap E[X] K (C (u i)) * v i :=
      Finset.sum_congr rfl fun i _ => by rw [algebraMap_C_eq]
    have hl2 : liftCoords (E := E) v n = ∑ i, algebraMap E[X] K (C (n i)) * v i :=
      Finset.sum_congr rfl fun i _ => by rw [algebraMap_C_eq]
    rw [hl1, hl2, mul_sum_poly h, hpy, Finset.mul_sum] at hprod
    have hcoeff : ∀ k : Fin D,
        (∑ i : Fin D, ∑ j : Fin D, C (u i) * C (n j) * T i j k) = π * py k := by
      have hdiff : ∑ k : Fin D,
          ((∑ i, ∑ j, C (u i) * C (n j) * T i j k) - π * py k) • v k = 0 := by
        have h1 : (∑ k, algebraMap E[X] K (∑ i, ∑ j, C (u i) * C (n j) * T i j k) * v k) -
            (∑ k, algebraMap E[X] K (π * py k) * v k) = 0 := by
          rw [sub_eq_zero, hprod]
          refine Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc]
        simp_rw [sub_smul, Algebra.smul_def]
        rw [Finset.sum_sub_distrib]
        exact h1
      intro k
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h.linearIndependent_poly _ hdiff k)
    have h0 : mulAt T α u n = 0 := by
      ext k
      have hev := congrArg (Polynomial.eval α) (hcoeff k)
      simp only [eval_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, π] at hev
      simp only [mulAt_apply, Pi.zero_apply]
      rw [← hev]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine ⟨h0, ?_⟩
    obtain ⟨r, hr_eq, hr_eval⟩ := exists_div_X_sub_C_and_eval_eq_derivMulAt T α h0
    have hr_eq_py : r = py := by
      funext k
      have h1 : π * r k = π * py k := (hr_eq k).trans (hcoeff k)
      exact mul_left_cancel₀ (show π ≠ 0 from X_sub_C_ne_zero α) h1
    rw [← hr_eval, hr_eq_py, ← hrad_iff py]
    convert hy using 1
    exact Subtype.ext hpy.symm

/-- If `multiplierSubspace T α N = ⊥`, then `multiplierOrder h α = h.orderSubalgebra`. -/
theorem multiplierOrder_eq_of_multiplierSubspace_eq_bot {D : ℕ} {v : Fin D → K}
    {T : Fin D → Fin D → Fin D → E[X]} (h : IsOrderBasis (E := E) v T) (α : E)
    (N : Submodule E (Fin D → E))
    (hN : ∀ u : Fin D → E,
      u ∈ N ↔ ⟨liftCoords (E := E) v u, liftCoords_mem_orderSubalgebra h u⟩ ∈ piRadical h α)
    (hbot : multiplierSubspace T α N = ⊥) :
    multiplierOrder h α = h.orderSubalgebra := by
  refine le_antisymm (fun z hz => ?_) (orderSubalgebra_le_multiplierOrder h α)
  have hpi_z := pi_mul_mem_of_mem_multiplierOrder h α hz
  obtain ⟨pz, hpz⟩ := h.mem_orderSubalgebra_iff_exists_poly.mp hpi_z
  let u : Fin D → E := evalCoords α pz
  let π : E[X] := X - C α
  have hpi0 : algebraMap E[X] K π ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap_poly_injective (E := E) (K := K))).mpr (X_sub_C_ne_zero α)
  have hdiv : ∀ i : Fin D, ∃ qi : E[X], pz i - C (u i) = π * qi := fun i =>
    X_sub_C_dvd_sub_C_evalCoords α pz i
  choose qz hqz using hdiv
  let q : h.orderSubalgebra :=
    ⟨∑ i, algebraMap E[X] K (qz i) * v i, h.mem_orderSubalgebra_iff_exists_poly.mpr ⟨qz, rfl⟩⟩
  have hsplit : algebraMap E[X] K π * z =
      liftCoords (E := E) v u + algebraMap E[X] K π * (q : K) := by
    rw [hpz, liftCoords_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : pz i = C (u i) + π * qz i := eq_add_of_sub_eq' (hqz i)
    rw [hi, map_add, map_mul, add_mul, mul_assoc, algebraMap_C_eq]
  have hz_sub : (algebraMap E[X] K π)⁻¹ * liftCoords (E := E) v u = z - (q : K) := by
    refine mul_left_cancel₀ hpi0 ?_
    rw [mul_inv_cancel_left₀ hpi0, mul_sub, hsplit]
    ring
  have hu_mult : (algebraMap E[X] K π)⁻¹ * liftCoords (E := E) v u ∈ multiplierOrder h α := by
    rw [hz_sub]
    exact sub_mem hz (orderSubalgebra_le_multiplierOrder h α q.2)
  have hu_mem : u ∈ multiplierSubspace T α N :=
    (mem_multiplierSubspace_iff h α N hN u).mpr hu_mult
  rw [hbot, Submodule.mem_bot] at hu_mem
  have hzero : liftCoords (E := E) v u = 0 := by simp [hu_mem]
  rw [hzero, mul_zero] at hz_sub
  have : z = (q : K) := sub_eq_zero.mp hz_sub.symm
  rw [this]
  exact q.2

/-! ### 4. Basis Update and Discriminant Degree Drop -/

/-- **Round-2 Basis Update:** given an invertible matrix `M ∈ GL_D(E)` (`M * Minv = 1`) whose first
`r` rows lie in `multiplierSubspace T α N`, replacing `v` by
`v'_i = (if i < r then (X - α)⁻¹ else 1) * ∑_l M_{i,l} v_l` yields a new `IsOrderBasis v' T'`
with `discPoly T * C (M.det ^ 2) = (X - C α) ^ (2 * r) * discPoly T'`, hence
`discPoly T' ∣ discPoly T` and `(discPoly T').natDegree + 2 * r = (discPoly T).natDegree`. -/
theorem updateBasis [Algebra.IsSeparable (RatFunc E) K] {D : ℕ} {v : Fin D → K}
    {T : Fin D → Fin D → Fin D → E[X]} (h : IsOrderBasis (E := E) v T) (α : E)
    (N : Submodule E (Fin D → E))
    (hN : ∀ u : Fin D → E,
      u ∈ N ↔ ⟨liftCoords (E := E) v u, liftCoords_mem_orderSubalgebra h u⟩ ∈ piRadical h α)
    (r : ℕ) (hr : r ≤ D) (M Minv : Matrix (Fin D) (Fin D) E)
    (hMM : M * Minv = 1) (hMM' : Minv * M = 1)
    (hrows : ∀ i : Fin D, i.val < r → M i ∈ multiplierSubspace T α N)
    (hspanU : ∀ u ∈ multiplierSubspace T α N, ∀ i : Fin D, r ≤ i.val →
      ∑ l : Fin D, u l * Minv l i = 0) :
    let π : E[X] := X - C α
    let v' : Fin D → K := fun i =>
      (if i.val < r then (algebraMap E[X] K π)⁻¹ else 1) *
        ∑ l : Fin D, algebraMap E K (M i l) * v l
    ∃ T' : Fin D → Fin D → Fin D → E[X],
      IsOrderBasis (E := E) v' T' ∧
      (∀ i j k : Fin D,
        let tildeT : E[X] :=
          ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D,
            C (M i a) * C (M j b) * T a b c * C (Minv c k)
        (if i.val < r then π else 1) * (if j.val < r then π else 1) * T' i j k =
          (if k.val < r then π else 1) * tildeT) ∧
      discPoly T * C (M.det ^ 2) = π ^ (2 * r) * discPoly T' ∧
      (discPoly T').natDegree + 2 * r = (discPoly T).natDegree ∧
      discPoly T' ∣ discPoly T := by
  intro π v'
  have hpi_ne : π ≠ 0 := X_sub_C_ne_zero α
  have hpi0 : algebraMap E[X] K π ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap_poly_injective (E := E) (K := K))).mpr hpi_ne
  have hpi_rf0 : algebraMap E[X] (RatFunc E) π ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective E[X] (RatFunc E))).mpr hpi_ne
  -- Every `v' i` lies in `multiplierOrder h α ≤ integralClosure E[X] K`.
  have hv'_mult : ∀ i : Fin D, v' i ∈ multiplierOrder h α := by
    intro i
    by_cases hi : i.val < r
    · have hmem := (mem_multiplierSubspace_iff h α N hN (M i)).mp (hrows i hi)
      simpa only [v', hi, ↓reduceIte, liftCoords_eq_sum, π] using hmem
    · simp only [v', hi, ↓reduceIte, one_mul]
      exact orderSubalgebra_le_multiplierOrder h α (liftCoords_mem_orderSubalgebra h (M i))
  let scale : Fin D → RatFunc E := fun i =>
    if i.val < r then (algebraMap E[X] (RatFunc E) π)⁻¹ else 1
  let scaleInv : Fin D → RatFunc E := fun i =>
    if i.val < r then algebraMap E[X] (RatFunc E) π else 1
  let P : Matrix (Fin D) (Fin D) (RatFunc E) :=
    Matrix.of fun i l => scale i * algebraMap E (RatFunc E) (M i l)
  let Pinv : Matrix (Fin D) (Fin D) (RatFunc E) :=
    Matrix.of fun l i => algebraMap E (RatFunc E) (Minv l i) * scaleInv i
  have hP_mul : P * Pinv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, P, Pinv, Matrix.of_apply, Matrix.one_apply]
    have hsum : ∑ l : Fin D, scale i * algebraMap E (RatFunc E) (M i l) *
        (algebraMap E (RatFunc E) (Minv l j) * scaleInv j) =
        scale i * (algebraMap E (RatFunc E) ((M * Minv) i j)) * scaleInv j := by
      simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsum, hMM, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, map_one, mul_one, scale, scaleInv]
      split_ifs
      · exact inv_mul_cancel₀ hpi_rf0
      · exact one_mul 1
    · simp [hij]
  have hPinv_mul : Pinv * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, P, Pinv, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ l : Fin D,
        algebraMap E (RatFunc E) (Minv i l) * scaleInv l *
          (scale l * algebraMap E (RatFunc E) (M l j)) =
        algebraMap E (RatFunc E) (Minv i l * M l j) := by
      intro l
      have hsl : scaleInv l * scale l = 1 := by
        simp only [scale, scaleInv]
        split_ifs
        · exact mul_inv_cancel₀ hpi_rf0
        · exact one_mul 1
      calc algebraMap E (RatFunc E) (Minv i l) * scaleInv l *
            (scale l * algebraMap E (RatFunc E) (M l j))
          = algebraMap E (RatFunc E) (Minv i l) * (scaleInv l * scale l) *
              algebraMap E (RatFunc E) (M l j) := by ring
        _ = algebraMap E (RatFunc E) (Minv i l * M l j) := by rw [hsl, mul_one, map_mul]
    simp_rw [hterm, ← map_sum]
    have hMMij := congrFun (congrFun hMM' i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hMMij
    rw [hMMij]
    split_ifs <;> simp
  have hv'_eq : ∀ i : Fin D, v' i = ∑ l : Fin D, algebraMap (RatFunc E) K (P i l) * v l := by
    intro i
    simp only [v', P, Matrix.of_apply, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc]
    congr 1
    · simp only [scale]
      split_ifs <;> simp [IsScalarTower.algebraMap_apply E[X] (RatFunc E) K]
    · congr 1
      rw [IsScalarTower.algebraMap_apply E E[X] (RatFunc E),
        ← IsScalarTower.algebraMap_apply E[X] (RatFunc E) K,
        ← IsScalarTower.algebraMap_apply E E[X] K]
  have hv_eq : ∀ l : Fin D, v l = ∑ i : Fin D, algebraMap (RatFunc E) K (Pinv l i) * v' i := by
    intro l
    simp_rw [hv'_eq, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin D,
        (∑ i : Fin D, algebraMap (RatFunc E) K (Pinv l i * P i j) * v j) =
        (if l = j then v j else 0) := by
      intro j
      rw [← Finset.sum_mul, ← map_sum]
      have h1 := congrFun (congrFun hPinv_mul l) j
      simp only [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [h1]
      split_ifs <;> simp
    simp_rw [hinner]
    simp
  have hli' : LinearIndependent (RatFunc E) v' := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    have h0 : ∑ l : Fin D, (∑ i : Fin D, g i * P i l) • v l = 0 := by
      calc ∑ l : Fin D, (∑ i : Fin D, g i * P i l) • v l
          = ∑ i : Fin D, g i • (∑ l : Fin D, algebraMap (RatFunc E) K (P i l) * v l) := by
            simp_rw [Finset.sum_smul, Finset.smul_sum, Algebra.smul_def, map_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ i : Fin D, g i • v' i := Finset.sum_congr rfl fun i _ => by rw [← hv'_eq i]
        _ = 0 := hg
    have hgp : ∀ l : Fin D, ∑ i : Fin D, g i * P i l = 0 :=
      Fintype.linearIndependent_iff.mp h.linearIndependent _ h0
    intro j
    calc g j = ∑ i : Fin D, g i * (1 : Matrix (Fin D) (Fin D) (RatFunc E)) i j := by
          simp [Matrix.one_apply]
      _ = ∑ i : Fin D, g i * ∑ l : Fin D, P i l * Pinv l j := by rw [← hP_mul]; rfl
      _ = ∑ l : Fin D, (∑ i : Fin D, g i * P i l) * Pinv l j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = 0 := by simp [hgp]
  have hspan' : Submodule.span (RatFunc E) (Set.range v') = ⊤ := by
    rw [eq_top_iff, ← h.span_eq_top, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [hv_eq l]
    exact Submodule.sum_mem _ fun i _ => by
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hv_mem' : ∀ l : Fin D, v l ∈ Submodule.span E[X] (Set.range v') := by
    intro l
    rw [hv_eq l]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hPinv_poly : Pinv l i = algebraMap E[X] (RatFunc E)
        (C (Minv l i) * if i.val < r then π else 1) := by
      simp only [Pinv, Matrix.of_apply, scaleInv, map_mul]
      congr 1
      split_ifs <;> simp
    rw [hPinv_poly, ← IsScalarTower.algebraMap_apply E[X] (RatFunc E) K, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hA_le' : h.orderSubalgebra.toSubmodule ≤ Submodule.span E[X] (Set.range v') := by
    rw [show h.orderSubalgebra.toSubmodule = Submodule.span E[X] (Set.range v) from
        Submodule.ext fun x => h.mem_orderSubalgebra_iff,
      Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact hv_mem' l
  have hspan_eq_mult : Submodule.span E[X] (Set.range v') = (multiplierOrder h α).toSubmodule := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hv'_mult i
    · intro z hz
      have hpi_z := pi_mul_mem_of_mem_multiplierOrder h α hz
      obtain ⟨pz, hpz⟩ := h.mem_orderSubalgebra_iff_exists_poly.mp hpi_z
      let u : Fin D → E := evalCoords α pz
      have hdiv : ∀ l : Fin D, ∃ ql : E[X], pz l - C (u l) = π * ql := fun l =>
        X_sub_C_dvd_sub_C_evalCoords α pz l
      choose qz hqz using hdiv
      let q : h.orderSubalgebra :=
        ⟨∑ l, algebraMap E[X] K (qz l) * v l, h.mem_orderSubalgebra_iff_exists_poly.mpr ⟨qz, rfl⟩⟩
      have hsplit : algebraMap E[X] K π * z =
      liftCoords (E := E) v u + algebraMap E[X] K π * (q : K) := by
        rw [hpz, liftCoords_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hl : pz l = C (u l) + π * qz l := eq_add_of_sub_eq' (hqz l)
        rw [hl, map_add, map_mul, add_mul, mul_assoc, algebraMap_C_eq]
      have hz_eq : z = (q : K) + (algebraMap E[X] K π)⁻¹ * liftCoords (E := E) v u := by
        have h1 : (algebraMap E[X] K π)⁻¹ * liftCoords (E := E) v u = z - (q : K) := by
          refine mul_left_cancel₀ hpi0 ?_
          rw [mul_inv_cancel_left₀ hpi0, mul_sub, hsplit]
          ring
        linear_combination -h1
      have hu_mem : u ∈ multiplierSubspace T α N := by
        rw [mem_multiplierSubspace_iff h α N hN]
        have : (algebraMap E[X] K π)⁻¹ * liftCoords (E := E) v u = z - (q : K) := by
          linear_combination -hz_eq
        rw [this]
        exact sub_mem hz (orderSubalgebra_le_multiplierOrder h α q.2)
      let w : Fin D → E := fun i => ∑ l : Fin D, u l * Minv l i
      have hw_hi : ∀ i : Fin D, r ≤ i.val → w i = 0 := hspanU u hu_mem
      have hu_eq : ∀ l : Fin D, u l = ∑ i : Fin D, w i * M i l := by
        intro l
        calc u l = ∑ a : Fin D, u a * (1 : Matrix (Fin D) (Fin D) E) a l := by
              simp [Matrix.one_apply]
          _ = ∑ a : Fin D, u a * ∑ i : Fin D, Minv a i * M i l := by rw [← hMM']; rfl
          _ = ∑ i : Fin D, (∑ a : Fin D, u a * Minv a i) * M i l := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      have hterm_eq : (algebraMap E[X] K π)⁻¹ * liftCoords (E := E) v u =
          ∑ i : Fin D, algebraMap E[X] K (C (w i)) * v' i := by
        rw [liftCoords_eq_sum, Finset.mul_sum]
        have h1 : ∑ l : Fin D, (algebraMap E[X] K π)⁻¹ * (algebraMap E K (u l) * v l) =
            ∑ i : Fin D, (algebraMap E[X] K π)⁻¹ * algebraMap E K (w i) *
              ∑ l : Fin D, algebraMap E K (M i l) * v l := by
          simp_rw [hu_eq, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
        rw [h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val < r
        · simp only [v', hi, ↓reduceIte, algebraMap_C_eq]
          ring
        · have hwi0 : w i = 0 := hw_hi i (Nat.le_of_not_lt hi)
          simp [hwi0]
      rw [hz_eq, hterm_eq]
      refine add_mem (hA_le' q.2) (Submodule.sum_mem _ fun i _ => ?_)
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmul_mem : ∀ i j : Fin D, ∃ row : Fin D → E[X],
      v' i * v' j = ∑ k : Fin D, algebraMap E[X] K (row k) * v' k := by
    intro i j
    have hmem : v' i * v' j ∈ Submodule.span E[X] (Set.range v') := by
      rw [hspan_eq_mult]
      exact (multiplierOrder h α).mul_mem (hv'_mult i) (hv'_mult j)
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨row, hrow⟩ := hmem
    exact ⟨row, by simpa [Algebra.smul_def] using hrow.symm⟩
  choose T' hT' using hmul_mem
  have h1_mem' : (1 : K) ∈ Submodule.span E[X] (Set.range v') :=
    hA_le' h.orderSubalgebra.one_mem
  have hbasis' : IsOrderBasis (E := E) v' T' :=
    ⟨hli', hspan', fun i => multiplierOrder_le_integralClosure h α (hv'_mult i), hT', h1_mem'⟩
  have hT'_rel : ∀ i j k : Fin D,
      let tildeT : E[X] :=
        ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D,
          C (M i a) * C (M j b) * T a b c * C (Minv c k)
      (if i.val < r then π else 1) * (if j.val < r then π else 1) * T' i j k =
        (if k.val < r then π else 1) * tildeT := by
    intro i j k tildeT
    have hprod_rat : ∀ i' j' : Fin D, v' i' * v' j' =
        ∑ k' : Fin D, algebraMap (RatFunc E) K
          (scale i' * scale j' * scaleInv k' *
            algebraMap E[X] (RatFunc E)
              (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D,
                C (M i' a) * C (M j' b) * T a b c * C (Minv c k'))) *
          v' k' := by
      intro i' j'
      have hexp : v' i' * v' j' =
          ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D,
            algebraMap (RatFunc E) K
              (P i' a * P j' b * algebraMap E[X] (RatFunc E) (T a b c)) * v c := by
        rw [hv'_eq i', hv'_eq j', Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_mul_mul_comm, h.mul_eq a b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [IsScalarTower.algebraMap_apply E[X] (RatFunc E) K, ← mul_assoc, ← map_mul, ← map_mul]
      rw [hexp]
      simp_rw [hv_eq, Finset.mul_sum, ← mul_assoc, ← map_mul]
      calc ∑ a, ∑ b, ∑ c, ∑ k',
              algebraMap (RatFunc E) K
                (P i' a * P j' b * algebraMap E[X] (RatFunc E) (T a b c) * Pinv c k') * v' k'
          = ∑ k', ∑ a, ∑ b, ∑ c,
              algebraMap (RatFunc E) K
                (P i' a * P j' b * algebraMap E[X] (RatFunc E) (T a b c) * Pinv c k') * v' k' := by
            conv_lhs =>
              arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = _ := by
            refine Finset.sum_congr rfl fun k' _ => ?_
            simp_rw [← Finset.sum_mul, ← map_sum]
            congr 1
            have hinner : ∀ a b c : Fin D,
                P i' a * P j' b * algebraMap E[X] (RatFunc E) (T a b c) * Pinv c k' =
                  scale i' * scale j' * scaleInv k' *
                    algebraMap E[X] (RatFunc E)
                      (C (M i' a) * C (M j' b) * T a b c * C (Minv c k')) := by
              intro a b c
              have hC_rf : ∀ x : E, algebraMap E (RatFunc E) x =
                  algebraMap E[X] (RatFunc E) (C x) := fun x => by
                rw [IsScalarTower.algebraMap_apply E E[X] (RatFunc E), Polynomial.algebraMap_eq]
              simp only [P, Pinv, Matrix.of_apply, map_mul, hC_rf]
              ring
            simp_rw [hinner, ← Finset.mul_sum, ← map_sum]
            simp only [Polynomial.C_mul]
    have hcoeff_eq : algebraMap E[X] (RatFunc E) (T' i j k) =
        scale i * scale j * scaleInv k * algebraMap E[X] (RatFunc E) tildeT := by
      have hdiff : ∑ k' : Fin D,
          (algebraMap E[X] (RatFunc E) (T' i j k') -
            scale i * scale j * scaleInv k' * algebraMap E[X] (RatFunc E)
              (∑ a, ∑ b, ∑ c, C (M i a) * C (M j b) * T a b c * C (Minv c k'))) • v' k' = 0 := by
        have h1 : (∑ k', algebraMap E[X] K (T' i j k') * v' k') -
            (∑ k', algebraMap (RatFunc E) K
              (scale i * scale j * scaleInv k' * algebraMap E[X] (RatFunc E)
                (∑ a, ∑ b, ∑ c, C (M i a) * C (M j b) * T a b c * C (Minv c k'))) * v' k') = 0 := by
          rw [← hT' i j, ← hprod_rat i j, sub_self]
        simp_rw [sub_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply E[X] (RatFunc E) K]
        rw [Finset.sum_sub_distrib]
        exact h1
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli' _ hdiff k)
    have hmul_scale : algebraMap E[X] (RatFunc E)
        ((if i.val < r then π else 1) * (if j.val < r then π else 1) * T' i j k) =
        algebraMap E[X] (RatFunc E) ((if k.val < r then π else 1) * tildeT) := by
      have hsi : algebraMap E[X] (RatFunc E) (if i.val < r then π else 1) * scale i = 1 := by
        simp only [scale]; split_ifs
        · exact mul_inv_cancel₀ hpi_rf0
        · simp
      have hsj : algebraMap E[X] (RatFunc E) (if j.val < r then π else 1) * scale j = 1 := by
        simp only [scale]; split_ifs
        · exact mul_inv_cancel₀ hpi_rf0
        · simp
      have hsk : scaleInv k = algebraMap E[X] (RatFunc E) (if k.val < r then π else 1) := by
        simp only [scaleInv]; split_ifs <;> simp
      rw [map_mul, map_mul, hcoeff_eq, hsk, map_mul]
      calc algebraMap E[X] (RatFunc E) (if i.val < r then π else 1) *
            algebraMap E[X] (RatFunc E) (if j.val < r then π else 1) *
            (scale i * scale j * algebraMap E[X] (RatFunc E) (if k.val < r then π else 1) *
              algebraMap E[X] (RatFunc E) tildeT)
          = (algebraMap E[X] (RatFunc E) (if i.val < r then π else 1) * scale i) *
            (algebraMap E[X] (RatFunc E) (if j.val < r then π else 1) * scale j) *
            (algebraMap E[X] (RatFunc E) (if k.val < r then π else 1) *
              algebraMap E[X] (RatFunc E) tildeT) := by ring
        _ = _ := by rw [hsi, hsj, one_mul, one_mul]
    exact FaithfulSMul.algebraMap_injective E[X] (RatFunc E) hmul_scale
  have hdisc_rel : discPoly T * C (M.det ^ 2) = π ^ (2 * r) * discPoly T' := by
    let G : Matrix (Fin D) (Fin D) (RatFunc E) :=
      Matrix.of fun i j => Algebra.trace (RatFunc E) K (v i * v j)
    let G' : Matrix (Fin D) (Fin D) (RatFunc E) :=
      Matrix.of fun i j => Algebra.trace (RatFunc E) K (v' i * v' j)
    have hG'_eq : G' = P * G * P.transpose := by
      ext i j
      simp only [G', G, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hv'_eq i, hv'_eq j, Finset.sum_mul, map_sum]
      calc ∑ a : Fin D, Algebra.trace (RatFunc E) K
              (algebraMap (RatFunc E) K (P i a) * v a *
                ∑ b : Fin D, algebraMap (RatFunc E) K (P j b) * v b)
          = ∑ a : Fin D, ∑ b : Fin D,
              P i a * Algebra.trace (RatFunc E) K (v a * v b) * P j b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, map_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            have h1 : algebraMap (RatFunc E) K (P i a) * v a *
                (algebraMap (RatFunc E) K (P j b) * v b) =
                (P i a * P j b) • (v a * v b) := by
              rw [Algebra.smul_def, map_mul]; ring
            rw [h1, map_smul, smul_eq_mul]; ring
        _ = ∑ b : Fin D,
              (∑ a : Fin D, P i a * Algebra.trace (RatFunc E) K (v a * v b)) * P j b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
    have hdetG' : G'.det = P.det ^ 2 * G.det := by
      rw [hG'_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    have hdetP : P.det = (∏ i : Fin D, scale i) * algebraMap E (RatFunc E) M.det := by
      have hP_fac : P = Matrix.diagonal scale * M.map (algebraMap E (RatFunc E)) := by
        ext i j; simp [P, Matrix.diagonal_mul]
      rw [hP_fac, Matrix.det_mul, Matrix.det_diagonal,
        show M.map (algebraMap E (RatFunc E)) = (algebraMap E (RatFunc E)).mapMatrix M from rfl,
        RingHom.map_det]
    have hprod_scale : (∏ i : Fin D, scale i) = (algebraMap E[X] (RatFunc E) π)⁻¹ ^ r := by
      have hcard_lt : (Finset.univ.filter fun i : Fin D => i.val < r).card = r := by
        have hemb : (Finset.univ.filter fun i : Fin D => i.val < r) =
            (Finset.univ : Finset (Fin r)).map
              ⟨fun j => ⟨j.val, j.isLt.trans_le hr⟩, fun _ _ hEq => Fin.ext (Fin.mk.inj hEq)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
        rw [hemb, Finset.card_map, Finset.card_fin]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin D => i.val < r)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin D => i.val < r), scale i =
          (algebraMap E[X] (RatFunc E) π)⁻¹ ^ r := by
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin D => i.val < r),
                (algebraMap E[X] (RatFunc E) π)⁻¹ :=
              Finset.prod_congr rfl fun i hi => by
                simp [scale, (Finset.mem_filter.mp hi).2]
          _ = (algebraMap E[X] (RatFunc E) π)⁻¹ ^ r := by rw [Finset.prod_const, hcard_lt]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin D => ¬ i.val < r), scale i = 1 :=
        Finset.prod_eq_one fun i hi => by simp [scale, (Finset.mem_filter.mp hi).2]
      rw [h1, h2, mul_one]
    have hG_map : G.det = algebraMap E[X] (RatFunc E) (discPoly T) := by
      rw [map_discPoly]; congr 1; ext i j; simp [G, h.trace_mul_eq_gramPoly]
    have hG'_map : G'.det = algebraMap E[X] (RatFunc E) (discPoly T') := by
      rw [map_discPoly]; congr 1; ext i j; simp [G', hbasis'.trace_mul_eq_gramPoly]
    have hrat_eq : algebraMap E[X] (RatFunc E) (discPoly T * C (M.det ^ 2)) =
        algebraMap E[X] (RatFunc E) (π ^ (2 * r) * discPoly T') := by
      have hdetC_rf : algebraMap E[X] (RatFunc E) (C M.det) = algebraMap E (RatFunc E) M.det := by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] (RatFunc E)]
      rw [map_mul, map_mul, Polynomial.C_pow, map_pow, map_pow, ← hG_map, ← hG'_map, hdetG',
        hdetP, hprod_scale, mul_pow, ← pow_mul, inv_pow, hdetC_rf, show r * 2 = 2 * r by ring]
      field_simp [pow_ne_zero (2 * r) hpi_rf0]
    exact FaithfulSMul.algebraMap_injective E[X] (RatFunc E) hrat_eq
  have hdetM_ne : M.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMM
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdetM2_ne : M.det ^ 2 ≠ 0 := pow_ne_zero 2 hdetM_ne
  have hdisc0 : discPoly T ≠ 0 := h.discPoly_ne_zero
  have hdisc'0 : discPoly T' ≠ 0 := hbasis'.discPoly_ne_zero
  have hdeg_drop : (discPoly T').natDegree + 2 * r = (discPoly T).natDegree := by
    have h1 := congrArg Polynomial.natDegree hdisc_rel
    rw [Polynomial.natDegree_mul hdisc0 (Polynomial.C_ne_zero.mpr hdetM2_ne),
      Polynomial.natDegree_C, add_zero,
      Polynomial.natDegree_mul (pow_ne_zero (2 * r) hpi_ne) hdisc'0,
      Polynomial.natDegree_pow, show π.natDegree = 1 from Polynomial.natDegree_X_sub_C α,
      mul_one] at h1
    omega
  have hdvd : discPoly T' ∣ discPoly T := by
    refine ⟨π ^ (2 * r) * C ((M.det ^ 2)⁻¹), ?_⟩
    have hmul := congrArg (fun p : E[X] => p * C ((M.det ^ 2)⁻¹)) hdisc_rel
    simp only [mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hdetM2_ne, Polynomial.C_1,
      mul_one] at hmul
    rw [hmul]
    ring
  exact ⟨T', hbasis', hT'_rel, hdisc_rel, hdeg_drop, hdvd⟩

end RoundTwoUpdate

/-! ### 5. Trace-Cramer Degree Bound at a Unique Infinite Place -/

section TraceCramerBound

variable {E K : Type*} [Field E] [Field K]
variable [Algebra E K] [Algebra E[X] K] [Algebra (RatFunc E) K]
variable [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K]
variable [IsScalarTower E (RatFunc E) K]

/-- **Trace degree bound at a unique infinite place:** if `P_inf` is the unique place of `K / E`
above `Place.infty E`, with `P_inf.ord (algebraMap E[X] K X) = -(D : ℤ)` (`D = [K : E(X)]`), then
every `g ∈ integralClosure E[X] K` with
`Algebra.trace (RatFunc E) K g = algebraMap E[X] (RatFunc E) h`
satisfies `D * h.natDegree ≤ -P_inf.ord g`. -/
theorem natDegree_trace_le_of_unique_infty [FiniteDimensional (RatFunc E) K]
    [Algebra.IsSeparable (RatFunc E) K]
    (hFF : IsFunctionField E K) (P_inf : Place E K)
    (huniq : ∀ P : Place E K, P.ord (algebraMap E[X] K X) < 0 → P = P_inf)
    (hX_ord : P_inf.ord (algebraMap E[X] K X) = -(Module.finrank (RatFunc E) K : ℤ))
    {g : K} (hg : g ∈ integralClosure E[X] K) {h : E[X]}
    (htr : algebraMap E[X] (RatFunc E) h = Algebra.trace (RatFunc E) K g) :
    (Module.finrank (RatFunc E) K : ℤ) * (h.natDegree : ℤ) ≤ -P_inf.ord g := by
  by_cases hh0 : h = 0
  · subst hh0
    simp only [Polynomial.natDegree_zero, Nat.cast_zero, mul_zero]
    -- `g ∈ integralClosure E[X] K` implies `P_inf.ord g ≤ 0`.
    by_cases hg0 : g = 0
    · simp [hg0]
    · -- At every place `P ≠ P_inf`, `X ∈ P.integers`, so `g ∈ P.integers`, so `P.ord g ≥ 0`.
      -- By the product formula `∑_P deg P * P.ord g = 0`, we get `P_inf.ord g ≤ 0`.
      have hother : ∀ P : Place E K, P ≠ P_inf → 0 ≤ P.ord g := by
        intro P hP
        rw [← Place.mem_integers_iff_ord_nonneg]
        have hX_int : algebraMap E[X] K X ∈ P.integers := by
          rw [Place.mem_integers_iff_ord_nonneg]
          by_contra hneg
          exact hP (huniq P (lt_of_not_ge hneg))
        have hpoly_int : ∀ p : E[X], algebraMap E[X] K p ∈ P.integers := by
          intro p
          refine Polynomial.induction_on' p
            (fun p₁ p₂ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
            (fun n c => ?_)
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, algebraMap_C_eq]
          exact mul_mem (P.algebraMap_mem_integers c) (pow_mem hX_int n)
        exact P.mem_integers_of_isIntegral hpoly_int hg
      classical
      set Div := Divisor.principal hFF (Units.mk0 g hg0)
      have hpf : ∑ P ∈ Div.support, (P.degree : ℤ) * P.ord g = 0 := by
        have h0 := Divisor.degree_principal hFF (Units.mk0 g hg0)
        rw [Divisor.degree_eq_sum_support] at h0
        rw [← h0]
        refine Finset.sum_congr rfl fun P _ => ?_
        have hc : Div P = P.ord g := Divisor.coeff_principal hFF (Units.mk0 g hg0) P
        rw [hc, mul_comm]
      have hle : (P_inf.degree : ℤ) * P_inf.ord g ≤ 0 := by
        by_cases hmem : P_inf ∈ Div.support
        · have hnonneg : ∀ P ∈ Div.support.erase P_inf, 0 ≤ (P.degree : ℤ) * P.ord g := fun P hP =>
            mul_nonneg (Nat.cast_nonneg _) (hother P (Finset.ne_of_mem_erase hP))
          have hsum_nonneg : 0 ≤ ∑ P ∈ Div.support.erase P_inf, (P.degree : ℤ) * P.ord g :=
            Finset.sum_nonneg hnonneg
          have hsplit := Finset.add_sum_erase Div.support
            (fun P => (P.degree : ℤ) * P.ord g) hmem
          linarith
        · have hord0 : P_inf.ord g = 0 := by
            by_contra hne
            exact hmem ((Divisor.mem_support_principal_iff hFF).mpr hne)
          simp [hord0]
      have hdeg_pos : (0 : ℤ) < P_inf.degree := by
        exact_mod_cast Place.one_le_degree_of_isFunctionField P_inf hFF
      nlinarith
  · -- Nonzero `h`: work in the normal closure `L` of `K / RatFunc E` inside `AlgebraicClosure K`.
    let L := IntermediateField.normalClosure (RatFunc E) K (AlgebraicClosure K)
    have : IsScalarTower E K L := IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply E (RatFunc E) K,
        ← IsScalarTower.algebraMap_apply (RatFunc E) K L,
        ← IsScalarTower.algebraMap_apply E (RatFunc E) L]
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite (RatFunc E) K L
    have hFF_L : IsFunctionField E L := hFF.finite_extension
    obtain ⟨P_L, hP_L_res⟩ :=
      Place.restrict_surjective_of_finiteDimensional (k := E) (k' := E) (F := K) (F' := L)
        hFF hFF_L P_inf
    dsimp only at hP_L_res
    -- For every `RatFunc E`-embedding `σ : K →ₐ[RatFunc E] L`, lift `σ` to an automorphism `τ` of
    -- `L`
    -- and transport `P_L` along `τ⁻¹` so all embeddings use the single canonical `Algebra K L`!
    have hval_emb : ∀ σ : K →ₐ[RatFunc E] L,
        P_L.valuation (σ g) = P_L.valuation (algebraMap K L g) := by
      intro σ
      let τHom : L →ₐ[RatFunc E] L := σ.liftNormal L
      have hτ_bij : Function.Bijective τHom :=
        ⟨τHom.injective,
          (LinearMap.injective_iff_surjective (f := τHom.toLinearMap)).mp τHom.injective⟩
      let τ : L ≃ₐ[RatFunc E] L := AlgEquiv.ofBijective τHom hτ_bij
      have hτ_comm : ∀ x : K, τ (algebraMap K L x) = σ x := fun x => by
        change σ.liftNormal L (algebraMap K L x) = σ x
        simp [AlgHom.liftNormal_commutes]
      let P' : Place E L := P_L.map (τ.symm.restrictScalars E)
      have hP'_val : ∀ y : L, P'.valuation y = P_L.valuation (τ y) := fun y => by
        rw [Place.valuation_map]
        rfl
      have hP'_ord : ∀ y : L, P'.ord y = P_L.ord (τ y) := fun y => by
        rw [Place.ord_map]
        rfl
      have hτX : τ (algebraMap K L (algebraMap E[X] K X)) =
          algebraMap K L (algebraMap E[X] K X) := by
        rw [IsScalarTower.algebraMap_apply E[X] (RatFunc E) K,
          ← IsScalarTower.algebraMap_apply (RatFunc E) K L, τ.commutes]
      have hP'_res : P'.restrict E K = P_inf := by
        refine huniq (P'.restrict E K) ?_
        have h1 := Place.ord_algebraMap_restrict (k := E) (F := K) (P' := P')
          (algebraMap E[X] K X)
        have h2 := Place.ord_algebraMap_restrict (k := E) (F := K) (P' := P_L)
          (algebraMap E[X] K X)
        rw [hP'_ord, hτX] at h1
        rw [hP_L_res, hX_ord] at h2
        have hpos1 : (0 : ℤ) < Place.ramificationIdx K P' := by
          exact_mod_cast Place.ramificationIdx_pos K P'
        have hpos2 : (0 : ℤ) < Place.ramificationIdx K P_L := by
          exact_mod_cast Place.ramificationIdx_pos K P_L
        have hDpos : (0 : ℤ) < Module.finrank (RatFunc E) K := by
          exact_mod_cast Module.finrank_pos (R := RatFunc E) (M := K)
        nlinarith
      have he_eq : Place.ramificationIdx K P' = Place.ramificationIdx K P_L := by
        have h1 := Place.ord_algebraMap_restrict (k := E) (F := K) (P' := P')
          (algebraMap E[X] K X)
        have h2 := Place.ord_algebraMap_restrict (k := E) (F := K) (P' := P_L)
          (algebraMap E[X] K X)
        rw [hP'_ord, hτX, hP'_res, hX_ord] at h1
        rw [hP_L_res, hX_ord] at h2
        have hDpos : (0 : ℤ) < Module.finrank (RatFunc E) K := by
          exact_mod_cast Module.finrank_pos (R := RatFunc E) (M := K)
        have : (Place.ramificationIdx K P' : ℤ) = (Place.ramificationIdx K P_L : ℤ) := by nlinarith
        exact_mod_cast this
      rw [← hτ_comm g, ← hP'_val,
        Place.valuation_algebraMap_restrict (k := E) (F := K) (P' := P') g,
        Place.valuation_algebraMap_restrict (k := E) (F := K) (P' := P_L) g,
        hP'_res, hP_L_res, he_eq]
    have htr_sum : algebraMap (RatFunc E) L (Algebra.trace (RatFunc E) K g) =
        ∑ σ : K →ₐ[RatFunc E] L, σ g := by
      apply L.val.injective
      change L.val (algebraMap (RatFunc E) L (Algebra.trace (RatFunc E) K g)) =
        L.val (∑ σ : K →ₐ[RatFunc E] L, σ g)
      rw [L.val.commutes, map_sum]
      have h1 := trace_eq_sum_embeddings (K := RatFunc E) (L := K) (E := AlgebraicClosure K) (x :=
        g)
      rw [h1]
      exact (Fintype.sum_equiv (normalClosure.algHomEquiv (RatFunc E) K (AlgebraicClosure K))
        (fun σ : K →ₐ[RatFunc E] L => L.val (σ g))
        (fun τ : K →ₐ[RatFunc E] AlgebraicClosure K => τ g)
        (fun _ => rfl)).symm
    have hval_le : P_L.valuation (algebraMap (RatFunc E) L (Algebra.trace (RatFunc E) K g)) ≤
        P_L.valuation (algebraMap K L g) := by
      rw [htr_sum]
      refine Valuation.map_sum_le P_L.valuation fun σ _ => ?_
      rw [hval_emb σ]
    have htr_ne : algebraMap (RatFunc E) L (Algebra.trace (RatFunc E) K g) ≠ 0 := by
      rw [← htr]
      exact (map_ne_zero_iff _ (algebraMap (RatFunc E) L).injective).mpr
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective E[X] (RatFunc E))).mpr hh0)
    have hg_ne : g ≠ 0 := by
      rintro rfl
      rw [map_zero] at htr
      exact hh0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective E[X] (RatFunc E))).mp htr)
    have hord_ge : P_L.ord (algebraMap K L g) ≤
        P_L.ord (algebraMap (RatFunc E) L (Algebra.trace (RatFunc E) K g)) := by
      rw [Place.valuation_eq_exp_neg_ord _ htr_ne,
        Place.valuation_eq_exp_neg_ord _
          ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hg_ne)] at hval_le
      have := WithZero.exp_le_exp.mp hval_le
      omega
    have hlhs : P_L.ord (algebraMap K L g) = Place.ramificationIdx K P_L * P_inf.ord g := by
      rw [Place.ord_algebraMap_restrict (k := E) (F := K), hP_L_res]
    have hrhs : P_L.ord (algebraMap (RatFunc E) L (Algebra.trace (RatFunc E) K g)) =
        Place.ramificationIdx K P_L * (-(Module.finrank (RatFunc E) K : ℤ) * (h.natDegree : ℤ))
          := by
      rw [← htr, IsScalarTower.algebraMap_apply (RatFunc E) K L,
        Place.ord_algebraMap_restrict (k := E) (F := K), hP_L_res]
      congr 1
      have hres_inf : P_inf.restrict E (RatFunc E) = Place.infty E := by
        rw [← Place.X_notMem_integers_iff_eq_infty, Place.mem_integers_iff_ord_nonneg, not_le]
        have h1 := Place.ord_algebraMap_restrict (k := E) (F := RatFunc E) (P' := P_inf)
          (RatFunc.X : RatFunc E)
        rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply E[X] (RatFunc E) K, hX_ord,
          RatFunc.algebraMap_X] at h1
        have hpos : (0 : ℤ) < Place.ramificationIdx (RatFunc E) P_inf := by
          exact_mod_cast Place.ramificationIdx_pos (RatFunc E) P_inf
        have hDpos : (0 : ℤ) < Module.finrank (RatFunc E) K := by
          exact_mod_cast Module.finrank_pos (R := RatFunc E) (M := K)
        nlinarith
      have hram_D : Place.ramificationIdx (RatFunc E) P_inf = Module.finrank (RatFunc E) K := by
        have h1 := Place.ord_algebraMap_restrict (k := E) (F := RatFunc E) (P' := P_inf)
          (RatFunc.X : RatFunc E)
        rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply E[X] (RatFunc E) K, hX_ord,
          hres_inf, RatFunc.algebraMap_X, Place.ord_infty, RatFunc.intDegree_X] at h1
        omega
      rw [Place.ord_algebraMap_restrict (k := E) (F := RatFunc E), hram_D, hres_inf,
        Place.ord_infty, RatFunc.intDegree_polynomial]
      ring
    rw [hlhs, hrhs] at hord_ge
    have he_pos : (0 : ℤ) < Place.ramificationIdx K P_L := by
      exact_mod_cast Place.ramificationIdx_pos K P_L
    nlinarith

/-- **Single-Shot Trace-Cramer Coordinate Degree Bound:** if `v : Fin D → K` is an `E[X]`-order
basis with `∀ i, -(L₀ : ℤ) ≤ P_inf.ord (v i)`, then every `f = ∑ j, p_j(X) v_j` satisfying
`-(r : ℤ) ≤ P_inf.ord f` has `(p j).natDegree ≤ 3 * L₀ + r` for all `j : Fin D`. -/
theorem natDegree_coord_le_of_ord_ge [Algebra.IsSeparable (RatFunc E) K]
    {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (hFF : IsFunctionField E K) (P_inf : Place E K)
    (huniq : ∀ P : Place E K, P.ord (algebraMap E[X] K X) < 0 → P = P_inf)
    (hX_ord : P_inf.ord (algebraMap E[X] K X) = -(D : ℤ))
    {L₀ r : ℕ} (hv_ord : ∀ i : Fin D, -(L₀ : ℤ) ≤ P_inf.ord (v i))
    {p : Fin D → E[X]}
    (hf_ord : -(r : ℤ) ≤ P_inf.ord (∑ j : Fin D, algebraMap E[X] K (p j) * v j)) :
    ∀ j : Fin D, (p j).natDegree ≤ 3 * L₀ + r := by
  have : FiniteDimensional (RatFunc E) K := Module.Finite.of_basis h.ratFuncBasis
  have hD : Module.finrank (RatFunc E) K = D := by
    rw [Module.finrank_eq_card_basis h.ratFuncBasis, Fintype.card_fin]
  have hX_ord' : P_inf.ord (algebraMap E[X] K X) = -(Module.finrank (RatFunc E) K : ℤ) := by
    rw [hD, hX_ord]
  let f : K := ∑ j : Fin D, algebraMap E[X] K (p j) * v j
  have hf_int : f ∈ integralClosure E[X] K :=
    h.orderSubalgebra_le_integralClosure (h.mem_orderSubalgebra_iff_exists_poly.mpr ⟨p, rfl⟩)
  let G : Matrix (Fin D) (Fin D) E[X] := Matrix.of (gramPoly T)
  let b : Fin D → E[X] := fun i => ∑ j : Fin D, gramPoly T i j * p j
  -- Note `algebraMap E[X] (RatFunc E) (b i) = Algebra.trace (RatFunc E) K (v i * f)`.
  have hb_tr : ∀ i : Fin D, algebraMap E[X] (RatFunc E) (b i) =
      Algebra.trace (RatFunc E) K (v i * f) := by
    intro i
    simp only [b, map_sum, map_mul, f, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h.trace_mul_eq_gramPoly i j, mul_left_comm,
      IsScalarTower.algebraMap_apply E[X] (RatFunc E) K, ← Algebra.smul_def, map_smul, smul_eq_mul,
      mul_comm]
  -- Bound `deg(G_{i,j})`: `D * deg(G_{i,j}) ≤ 2 * L₀`.
  have hG_deg : ∀ i j : Fin D, D * (G i j).natDegree ≤ 2 * L₀ := by
    intro i j
    have hord_mul : -(2 * (L₀ : ℤ)) ≤ P_inf.ord (v i * v j) := by
      by_cases hi : v i = 0
      · simp [hi]
      · by_cases hj : v j = 0
        · simp [hj]
        · rw [P_inf.ord_mul hi hj]; linarith [hv_ord i, hv_ord j]
    have hle := natDegree_trace_le_of_unique_infty hFF P_inf huniq hX_ord'
      (mul_mem (h.mem_integralClosure i) (h.mem_integralClosure j))
      (h.trace_mul_eq_gramPoly i j).symm
    rw [hD] at hle
    change (D : ℤ) * ((G i j).natDegree : ℤ) ≤ -P_inf.ord (v i * v j) at hle
    have hle' : (D : ℤ) * ((G i j).natDegree : ℤ) ≤ 2 * (L₀ : ℤ) := by linarith
    exact_mod_cast hle'
  -- Bound `deg(b_i)`: `D * deg(b_i) ≤ L₀ + r`, hence `deg(b_i) ≤ L₀ + r` (when `D ≥ 1`).
  have hb_deg : ∀ i : Fin D, (b i).natDegree ≤ L₀ + r := by
    intro i
    have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ i)
    have hord_mul : -((L₀ : ℤ) + r) ≤ P_inf.ord (v i * f) := by
      by_cases hi : v i = 0
      · simp [hi]
      · by_cases hf0 : f = 0
        · simp [hf0]
        · rw [P_inf.ord_mul hi hf0]; linarith [hv_ord i, hf_ord]
    have hle := natDegree_trace_le_of_unique_infty hFF P_inf huniq hX_ord'
      (mul_mem (h.mem_integralClosure i) hf_int) (hb_tr i)
    rw [hD] at hle
    have h1 : D * (b i).natDegree ≤ L₀ + r := by
      have hle' : (D : ℤ) * ((b i).natDegree : ℤ) ≤ (L₀ : ℤ) + (r : ℤ) := by linarith
      exact_mod_cast hle'
    exact (Nat.le_mul_of_pos_left _ hD_pos).trans h1
  -- Bound `deg((G.adjugate) j i) ≤ 2 * L₀` using the Leibniz determinant expansion!
  have hadj_deg : ∀ j i : Fin D, (G.adjugate j i).natDegree ≤ 2 * L₀ := by
    intro j i
    have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ i)
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
    simp only [Function.comp_apply]
    rw [Units.smul_def, zsmul_eq_mul]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hsign : ((Equiv.Perm.sign σ : ℤ) : E[X]).natDegree = 0 := Polynomial.natDegree_intCast _
    rw [hsign, zero_add]
    have hprod_le : (∏ k : Fin D, (G.updateRow i (Pi.single j 1)) (σ k) k).natDegree ≤
        ∑ k : Fin D, ((G.updateRow i (Pi.single j 1)) (σ k) k).natDegree :=
      Polynomial.natDegree_prod_le _ _
    refine hprod_le.trans ?_
    let k₀ : Fin D := σ.symm i
    have hmul_sum : D * ∑ k : Fin D, ((G.updateRow i (Pi.single j 1)) (σ k) k).natDegree ≤
        D * (2 * L₀) := by
      rw [Finset.mul_sum]
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin D))
        (fun k => D * ((G.updateRow i (Pi.single j 1)) (σ k) k).natDegree) (Finset.mem_univ k₀)
      rw [← hsplit]
      have hk0 : ((G.updateRow i (Pi.single j 1)) (σ k₀) k₀).natDegree = 0 := by
        have hσk0 : σ k₀ = i := σ.apply_symm_apply i
        rw [hσk0, Matrix.updateRow_self]
        by_cases hkj : k₀ = j
        · subst hkj; simp
        · simp [Pi.single_eq_of_ne hkj]
      rw [hk0, mul_zero, zero_add]
      have hrest : ∑ k ∈ Finset.univ.erase k₀,
          D * ((G.updateRow i (Pi.single j 1)) (σ k) k).natDegree ≤
          (Finset.univ.erase k₀).card * (2 * L₀) := by
        calc _ ≤ ∑ _k ∈ Finset.univ.erase k₀, (2 * L₀) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hne : σ k ≠ i := fun heq =>
                Finset.ne_of_mem_erase hk
                  (by change k = σ.symm i; rw [← heq, Equiv.symm_apply_apply])
              rw [Matrix.updateRow_ne hne]
              exact hG_deg (σ k) k
          _ = (Finset.univ.erase k₀).card * (2 * L₀) := by simp
      refine hrest.trans (Nat.mul_le_mul_right _ ?_)
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_le D 1
    exact Nat.le_of_mul_le_mul_left hmul_sum hD_pos
  -- Finally apply Cramer: `discPoly T * p j = (G.adjugate *ᵥ b) j`, and `discPoly T ≠ 0`!
  have hcramer : ∀ j : Fin D, discPoly T * p j = (G.adjugate *ᵥ b) j := by
    have hvec : G.adjugate *ᵥ b = discPoly T • p := by
      have hb_eq : b = G *ᵥ p := rfl
      rw [hb_eq, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    intro j
    exact (congrFun hvec j).symm
  intro j
  have hdisc0 : discPoly T ≠ 0 := h.discPoly_ne_zero
  by_cases hpj : p j = 0
  · simp [hpj]
  · have hdeg_eq : (discPoly T).natDegree + (p j).natDegree = ((G.adjugate *ᵥ b) j).natDegree := by
      rw [← hcramer j, Polynomial.natDegree_mul hdisc0 hpj]
    have hdeg_rhs : ((G.adjugate *ᵥ b) j).natDegree ≤ 3 * L₀ + r := by
      rw [Matrix.mulVec, dotProduct]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ => (Polynomial.natDegree_mul_le).trans ?_⟩
      linarith [hadj_deg j i, hb_deg i]
    omega

end TraceCramerBound

end PaperLib.RingTheory
