module

public import PaperLib.Combinatorics.AlternatingSignMatrix.DoubleStaircase
public import PaperLib.Combinatorics.AlternatingSignMatrix.SixVertex

import PaperLib.Combinatorics.AlternatingSignMatrix.OkadaPinching
import PaperLib.Combinatorics.AlternatingSignMatrix.YangBaxter
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Positivity

/-!
# Kuperberg–Okada–Stroganov Partition Function Identity and ASM Enumeration

This module completes the six-vertex / double-staircase Schur proof of the **Alternating Sign
Matrix Enumeration Theorem** (Zeilberger 1996, Kuperberg 1996, Okada 2006, Stroganov 2006) in
standard Lean axioms for all orders `n : ℕ`.

Combining the univariate degree bounds, top-left pinching recursions, and column-parameter
symmetry from `DoubleStaircase.lean`, `OkadaPinching.lean`, `SixVertex.lean`, and
`YangBaxter.lean`:

1. Over the Eisenstein rationals `EisensteinRat` (`ℚ(ω)` with `ω ^ 2 + ω + 1 = 0`), polynomial
   interpolation at the `n + 1` distinct points `u₀ = ω ^ 2 * v k` proves the Okada–Stroganov
   partition function identity for injective column parameters `v`, univariate polynomial
   perturbation removes the injectivity assumption, and universal specialization from
   `MvPolynomial (Fin n ⊕ Fin n) (QuadraticAlgebra ℤ (-1) (-1))` lifts the identity to **every**
   commutative ring `R` and **every** root `ω : R` of `ω ^ 2 + ω + 1 = 0`
   (`AlternatingSignMatrix.sixVertexPartitionFn_eq_doubleStaircaseEval`).
2. Specializing `u = 1, v = 1` over `EisensteinRat`, equating `sixVertexPartitionFn_ones` with
   `doubleStaircaseEval_ones`, and cancelling the nonzero cube-root prefactor yields the cleared
   and rational product formulas for `Fintype.card (AlternatingSignMatrix n)`:
   `AlternatingSignMatrix.card_mul_prod_factorial`,
   `AlternatingSignMatrix.card_eq_prod_factorial_div`, and
   `AlternatingSignMatrix.prod_factorial_dvd_prod_factorial`, together with concrete higher-order
   evaluations (`card_four = 42`, `card_five = 429`).

## Main declarations

* `AlternatingSignMatrix.sixVertexPartitionFn_eq_doubleStaircaseEval`: universal Kuperberg–Okada
  six-vertex / double-staircase Schur identity over any commutative ring `R` with
  `ω ^ 2 + ω + 1 = 0`.
* `AlternatingSignMatrix.card_mul_prod_factorial`: cleared-denominator Zeilberger–Kuperberg
  alternating sign matrix enumeration formula for all `n : ℕ`.
* `AlternatingSignMatrix.prod_factorial_dvd_prod_factorial`,
  `AlternatingSignMatrix.card_eq_prod_factorial_nat_div`, and
  `AlternatingSignMatrix.card_eq_prod_factorial_div`: exact divisibility in `ℕ` and rational
  product formula `∏_{i=0}^{n-1} (3i+1)! / (n+i)!` for `Fintype.card (AlternatingSignMatrix n)`.
* `AlternatingSignMatrix.card_four`, `AlternatingSignMatrix.card_five`, and
  `AlternatingSignMatrix.exists_ring_not_sixVertexPartitionFn_eq_doubleStaircaseEval`: non-trivial
  intended-domain evaluations (`n = 4, 5`) and hypothesis-sharpness counterexample showing the
  cube-root condition `ω ^ 2 + ω + 1 = 0` cannot be omitted.
-/

@[expose] public section

namespace AlternatingSignMatrix

/-! ### 1. Okada–Stroganov Six-Vertex / Double-Staircase Schur Identity -/

section PartitionFunctionIdentity

private theorem prefactor_succ {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    ((ω - ω ^ 2) ^ n * (-ω ^ 2) ^ n.choose 2) * (ω - ω ^ 2) =
      ((ω - ω ^ 2) ^ (n + 1) * (-ω ^ 2) ^ (n + 1).choose 2) * (-ω) ^ n := by
  let a : R := ω - ω ^ 2
  let b : R := -ω ^ 2
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
  have hpow : b ^ n * (-ω) ^ n = 1 := by
    rw [← mul_pow]
    have hbase : b * (-ω) = 1 := by
      dsimp only [b]
      linear_combination hω3
    rw [hbase, one_pow]
  change (a ^ n * b ^ n.choose 2) * a = (a ^ (n + 1) * b ^ (n + 1).choose 2) * (-ω) ^ n
  rw [hchoose, pow_add b, pow_succ a]
  calc
    (a ^ n * b ^ n.choose 2) * a = (a ^ n * a) * b ^ n.choose 2 * 1 := by ring
    _ = (a ^ n * a) * b ^ n.choose 2 * (b ^ n * (-ω) ^ n) := by rw [hpow]
    _ = (a ^ n * a * (b ^ n.choose 2 * b ^ n)) * (-ω) ^ n := by ring

private theorem sixVertexPartitionFn_eq_doubleStaircaseEval_injective :
    ∀ (n : ℕ) (u v : Fin n → EisensteinRat), Function.Injective v →
      sixVertexPartitionFn n eisensteinOmega u v =
        (eisensteinOmega - eisensteinOmega ^ 2) ^ n *
          (-eisensteinOmega ^ 2) ^ n.choose 2 *
          (∏ j : Fin n, v j) * doubleStaircaseEval n u v
  | 0, u, v, _ => by simp
  | n + 1, u, v, hv => by
    let u_tail : Fin n → EisensteinRat := Fin.tail u
    obtain ⟨P₁, hdeg₁, hev₁⟩ :=
      exists_poly_sixVertexPartitionFn_succ n eisensteinOmega u_tail v
    obtain ⟨Q, hdegQ, hevQ⟩ := exists_poly_doubleStaircaseEval_succ n u_tail v
    let c : EisensteinRat :=
      (eisensteinOmega - eisensteinOmega ^ 2) ^ (n + 1) *
        (-eisensteinOmega ^ 2) ^ (n + 1).choose 2 * ∏ j : Fin (n + 1), v j
    let P₂ : Polynomial EisensteinRat := Polynomial.C c * Q
    have hdeg₂ : P₂.natDegree ≤ n :=
      (Polynomial.natDegree_C_mul_le c Q).trans hdegQ
    have hagree : ∀ k : Fin (n + 1),
        P₁.eval (eisensteinOmega ^ 2 * v k) = P₂.eval (eisensteinOmega ^ 2 * v k) := by
      intro k
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
      let v' : Fin (n + 1) → EisensteinRat := v ∘ σ
      have hv'_zero : v' 0 = v k := by simp [v', σ]
      have hv'_eq : v ∘ σ = Fin.cons (v' 0) (Fin.tail v') := (Fin.cons_self_tail v').symm
      have hv'_inj : Function.Injective v' := hv.comp σ.injective
      have hv'_tail_inj : Function.Injective (Fin.tail v') :=
        hv'_inj.comp (Fin.succ_injective _)
      have hih := sixVertexPartitionFn_eq_doubleStaircaseEval_injective
        n u_tail (Fin.tail v') hv'_tail_inj
      have hLHS : P₁.eval (eisensteinOmega ^ 2 * v k) =
          sixVertexPartitionFn (n + 1) eisensteinOmega
            (Fin.cons (eisensteinOmega ^ 2 * v' 0) u_tail)
            (Fin.cons (v' 0) (Fin.tail v')) := by
        rw [hev₁, ← hv'_zero,
          ← sixVertexPartitionFn_perm_right eisensteinOmega_sq_add_add_one _ v σ, hv'_eq]
      have hRHS : P₂.eval (eisensteinOmega ^ 2 * v k) =
          c * doubleStaircaseEval (n + 1)
            (Fin.cons (eisensteinOmega ^ 2 * v' 0) u_tail)
            (Fin.cons (v' 0) (Fin.tail v')) := by
        simp only [P₂, Polynomial.eval_mul, Polynomial.eval_C, hevQ]
        rw [← hv'_zero,
          ← doubleStaircaseEval_perm (n + 1)
            (Fin.cons (eisensteinOmega ^ 2 * v' 0) u_tail) v 1 σ]
        change c * doubleStaircaseEval (n + 1)
          (Fin.cons (eisensteinOmega ^ 2 * v' 0) u_tail) (v ∘ σ) = _
        rw [hv'_eq]
      have hprod_v : (∏ j : Fin (n + 1), v j) = v' 0 * ∏ j : Fin n, Fin.tail v' j := by
        calc (∏ j : Fin (n + 1), v j)
            = ∏ j : Fin (n + 1), v' j := (Equiv.prod_comp σ v).symm
          _ = ∏ j : Fin (n + 1), Fin.cons (v' 0) (Fin.tail v') j := by
              rw [Fin.cons_self_tail v']
          _ = v' 0 * ∏ j : Fin n, Fin.tail v' j := Fin.prod_univ_succ _
      have hpref := prefactor_succ eisensteinOmega_sq_add_add_one n
      rw [hLHS, hRHS,
        sixVertexPartitionFn_pinch eisensteinOmega_sq_add_add_one n u_tail (v' 0) (Fin.tail v'),
        doubleStaircaseEval_pinch n eisensteinOmega_sq_add_add_one (v' 0) u_tail (Fin.tail v'),
        hih]
      simp only [c, hprod_v]
      linear_combination
        (v' 0 * (∏ j : Fin n, (eisensteinOmega * v' 0 - Fin.tail v' j)) *
          (∏ i : Fin n, (eisensteinOmega ^ 2 * u_tail i - v' 0)) *
          (∏ j : Fin n, Fin.tail v' j) *
          doubleStaircaseEval n u_tail (Fin.tail v')) * hpref
    have hinj_pts : Function.Injective (fun k : Fin (n + 1) ↦ eisensteinOmega ^ 2 * v k) := by
      intro i j hij
      exact hv (mul_left_cancel₀ (pow_ne_zero 2 eisensteinOmega_ne_zero) hij)
    have hP_eq : P₁ = P₂ :=
      Polynomial.eq_of_natDegree_lt_card_of_eval_eq P₁ P₂ hinj_pts hagree (by
        rw [Fintype.card_fin]
        exact Nat.lt_succ_of_le (max_le hdeg₁ hdeg₂))
    have hu_eq : Fin.cons (u 0) u_tail = u := Fin.cons_self_tail u
    have hgoal := congrArg (Polynomial.eval (u 0)) hP_eq
    simpa only [hev₁, P₂, Polynomial.eval_mul, Polynomial.eval_C, hevQ, hu_eq, c] using hgoal

private theorem exists_nat_injective_perturb {n : ℕ} (v : Fin n → EisensteinRat) :
    ∃ t : ℕ, Function.Injective
      (fun j : Fin n ↦ v j + (j : EisensteinRat) * (t : EisensteinRat)) := by
  classical
  let bad : Finset EisensteinRat :=
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).image
      (fun p ↦ (v p.1 - v p.2) / ((p.2 : EisensteinRat) - (p.1 : EisensteinRat)))
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : EisensteinRat) ∉ bad := by
    by_contra! hall
    have hinj : Function.Injective (fun t : ℕ ↦ (⟨(t : EisensteinRat), hall t⟩ : bad)) :=
      fun a b hab ↦ Nat.cast_injective (Subtype.ext_iff.mp hab)
    exact Infinite.not_finite (Finite.of_injective _ hinj)
  refine ⟨t, fun i j hij ↦ ?_⟩
  by_contra hne
  apply ht
  refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
  have hdiff_ne : (j : EisensteinRat) - (i : EisensteinRat) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h ↦ hne (Fin.ext (Nat.cast_injective h.symm))
  have hlin : v i - v j = ((j : EisensteinRat) - (i : EisensteinRat)) * (t : EisensteinRat) := by
    linear_combination hij
  rw [hlin, mul_div_cancel_left₀ _ hdiff_ne]

private theorem sixVertexPartitionFn_eq_doubleStaircaseEval_eisensteinRat (n : ℕ)
    (u v : Fin n → EisensteinRat) :
    sixVertexPartitionFn n eisensteinOmega u v =
      (eisensteinOmega - eisensteinOmega ^ 2) ^ n *
        (-eisensteinOmega ^ 2) ^ n.choose 2 *
        (∏ j : Fin n, v j) * doubleStaircaseEval n u v := by
  let uP : Fin n → Polynomial EisensteinRat := fun i ↦ Polynomial.C (u i)
  let vP : Fin n → Polynomial EisensteinRat :=
    fun j ↦ Polynomial.C (v j) + Polynomial.C (j : EisensteinRat) * Polynomial.X
  let L : Polynomial EisensteinRat :=
    sixVertexPartitionFn n (Polynomial.C eisensteinOmega) uP vP
  let Rpoly : Polynomial EisensteinRat :=
    (Polynomial.C eisensteinOmega - Polynomial.C eisensteinOmega ^ 2) ^ n *
      (-Polynomial.C eisensteinOmega ^ 2) ^ n.choose 2 *
      (∏ j : Fin n, vP j) * doubleStaircaseEval n uP vP
  have heval_diff : ∀ x : EisensteinRat, (L - Rpoly).eval x =
      sixVertexPartitionFn n eisensteinOmega u (fun j ↦ v j + (j : EisensteinRat) * x) -
        (eisensteinOmega - eisensteinOmega ^ 2) ^ n *
          (-eisensteinOmega ^ 2) ^ n.choose 2 *
          (∏ j : Fin n, (v j + (j : EisensteinRat) * x)) *
          doubleStaircaseEval n u (fun j ↦ v j + (j : EisensteinRat) * x) := by
    intro x
    let ev := Polynomial.evalRingHom x
    have hu_ev : ev ∘ uP = u := by funext i; simp [ev, uP]
    have hv_ev : ev ∘ vP = fun j ↦ v j + (j : EisensteinRat) * x := by
      funext j; simp [ev, vP]
    have hL_ev : ev L =
        sixVertexPartitionFn n eisensteinOmega u (fun j ↦ v j + (j : EisensteinRat) * x) := by
      dsimp only [L]
      rw [map_sixVertexPartitionFn, hu_ev, hv_ev]
      simp [ev]
    have hD_ev : ev (doubleStaircaseEval n uP vP) =
        doubleStaircaseEval n u (fun j ↦ v j + (j : EisensteinRat) * x) := by
      rw [map_doubleStaircaseEval, hu_ev, hv_ev]
    change ev (L - Rpoly) = _
    rw [map_sub, hL_ev]
    congr 1
    dsimp only [Rpoly]
    simp only [map_mul, map_pow, map_sub, map_neg, map_prod, hD_ev]
    have hprod_ev : (∏ j : Fin n, ev (vP j)) =
        ∏ j : Fin n, (v j + (j : EisensteinRat) * x) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [ev, vP]
    rw [hprod_ev]
    simp [ev]
  have hzero_poly : L - Rpoly = 0 := by
    by_contra hne
    classical
    let N := (L - Rpoly).natDegree + 1
    let gNat : ℕ → ℕ :=
      Nat.rec (Classical.choose (exists_nat_injective_perturb v))
        (fun _ prev ↦ prev + 1 + Classical.choose (exists_nat_injective_perturb
          (fun j : Fin n ↦ v j + (j : EisensteinRat) * ((prev + 1 : ℕ) : EisensteinRat))))
    have hg_strict : StrictMono gNat :=
      strictMono_nat_of_lt_succ fun m ↦ by
        change gNat m < gNat m + 1 + _
        omega
    have hg_eval : ∀ k : Fin N, (L - Rpoly).eval (Nat.cast (gNat k)) = 0 := by
      intro ⟨m, hm⟩
      cases m with
      | zero =>
        have hinj : Function.Injective
            (fun j : Fin n ↦ v j + (j : EisensteinRat) * Nat.cast (gNat 0)) :=
          Classical.choose_spec (exists_nat_injective_perturb v)
        change (L - Rpoly).eval (Nat.cast (gNat 0)) = 0
        rw [heval_diff,
          sixVertexPartitionFn_eq_doubleStaircaseEval_injective n u _ hinj, sub_self]
      | succ m =>
        let base : ℕ := gNat m + 1
        let t₀ : ℕ := Classical.choose (exists_nat_injective_perturb
          (fun j : Fin n ↦ v j + (j : EisensteinRat) * (base : EisensteinRat)))
        have ht₀ : Function.Injective (fun j : Fin n ↦
            (v j + (j : EisensteinRat) * (base : EisensteinRat)) +
              (j : EisensteinRat) * (t₀ : EisensteinRat)) :=
          Classical.choose_spec (exists_nat_injective_perturb
            (fun j : Fin n ↦ v j + (j : EisensteinRat) * (base : EisensteinRat)))
        have hg_eq : gNat (m + 1) = base + t₀ := rfl
        have hv_comb : (fun j : Fin n ↦
            v j + (j : EisensteinRat) * Nat.cast (gNat (m + 1))) =
            fun j : Fin n ↦ (v j + (j : EisensteinRat) * (base : EisensteinRat)) +
              (j : EisensteinRat) * (t₀ : EisensteinRat) := by
          funext j
          rw [hg_eq]
          push_cast
          ring
        change (L - Rpoly).eval (Nat.cast (gNat (m + 1))) = 0
        rw [heval_diff, hv_comb,
          sixVertexPartitionFn_eq_doubleStaircaseEval_injective n u _ ht₀, sub_self]
    have hinj_g : Function.Injective (fun k : Fin N ↦ (Nat.cast (gNat k) : EisensteinRat)) :=
      fun a b hab ↦ Fin.ext (hg_strict.injective (Nat.cast_injective hab))
    exact hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (L - Rpoly)
      hinj_g hg_eval (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _))
  have hev0 := heval_diff 0
  rw [hzero_poly, Polynomial.eval_zero] at hev0
  simpa using (sub_eq_zero.mp hev0.symm)

/-- **Kuperberg–Okada–Stroganov Partition Function Identity**: over any commutative ring `R`
equipped with `ω : R` satisfying `ω ^ 2 + ω + 1 = 0`, the inhomogeneous six-vertex partition
function `sixVertexPartitionFn n ω u v` equals `(ω - ω ^ 2) ^ n * (-ω ^ 2) ^ n.choose 2` times
`(∏ j, v j) * doubleStaircaseEval n u v`. -/
theorem sixVertexPartitionFn_eq_doubleStaircaseEval {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) (u v : Fin n → R) :
    sixVertexPartitionFn n ω u v =
      (ω - ω ^ 2) ^ n * (-ω ^ 2) ^ n.choose 2 *
        (∏ j : Fin n, v j) * doubleStaircaseEval n u v := by
  let P_Z := MvPolynomial (Fin n ⊕ Fin n) EisensteinInt
  let P_Q := MvPolynomial (Fin n ⊕ Fin n) EisensteinRat
  let ωZ : P_Z := MvPolynomial.C eisensteinOmegaInt
  let UZ : Fin n → P_Z := fun i ↦ MvPolynomial.X (Sum.inl i)
  let VZ : Fin n → P_Z := fun j ↦ MvPolynomial.X (Sum.inr j)
  let ι : EisensteinInt →+* EisensteinRat :=
    eisensteinLift eisensteinOmega eisensteinOmega_sq_add_add_one
  let mapι : P_Z →+* P_Q := MvPolynomial.map ι
  have hmap_inj : Function.Injective mapι :=
    MvPolynomial.map_injective ι eisensteinLift_eisensteinOmega_injective
  have huniv_Q : mapι (sixVertexPartitionFn n ωZ UZ VZ) =
      mapι ((ωZ - ωZ ^ 2) ^ n * (-ωZ ^ 2) ^ n.choose 2 *
        (∏ j : Fin n, VZ j) * doubleStaircaseEval n UZ VZ) := by
    refine MvPolynomial.funext fun x ↦ ?_
    let ψ : P_Z →+* EisensteinRat := (MvPolynomial.eval x).comp mapι
    have hψ_ω : ψ ωZ = eisensteinOmega := by
      dsimp only [ψ, mapι, ι, ωZ]
      rw [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C,
        eisensteinLift_eisensteinOmegaInt]
    have hψ_U : ψ ∘ UZ = fun i ↦ x (Sum.inl i) := by
      funext i
      dsimp only [Function.comp_apply, ψ, mapι, UZ]
      rw [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X]
    have hψ_V : ψ ∘ VZ = fun j ↦ x (Sum.inr j) := by
      funext j
      dsimp only [Function.comp_apply, ψ, mapι, VZ]
      rw [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X]
    change ψ (sixVertexPartitionFn n ωZ UZ VZ) =
      ψ ((ωZ - ωZ ^ 2) ^ n * (-ωZ ^ 2) ^ n.choose 2 *
        (∏ j : Fin n, VZ j) * doubleStaircaseEval n UZ VZ)
    rw [map_sixVertexPartitionFn, hψ_ω, hψ_U, hψ_V]
    simp only [map_mul, map_pow, map_sub, map_neg, map_prod, map_doubleStaircaseEval,
      hψ_ω, hψ_U, hψ_V]
    have hprod_x : (∏ j : Fin n, ψ (VZ j)) = ∏ j : Fin n, x (Sum.inr j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [ψ, mapι, VZ]
      rw [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X]
    rw [hprod_x]
    exact sixVertexPartitionFn_eq_doubleStaircaseEval_eisensteinRat n
      (fun i ↦ x (Sum.inl i)) (fun j ↦ x (Sum.inr j))
  have huniv_Z : sixVertexPartitionFn n ωZ UZ VZ =
      (ωZ - ωZ ^ 2) ^ n * (-ωZ ^ 2) ^ n.choose 2 *
        (∏ j : Fin n, VZ j) * doubleStaircaseEval n UZ VZ :=
    hmap_inj huniv_Q
  let φ : P_Z →+* R := MvPolynomial.eval₂Hom (eisensteinLift ω hω) (Sum.elim u v)
  have hφ_ω : φ ωZ = ω := by
    dsimp only [φ, ωZ]
    rw [MvPolynomial.eval₂Hom_C, eisensteinLift_eisensteinOmegaInt]
  have hφ_U : φ ∘ UZ = u := by
    funext i
    dsimp only [Function.comp_apply, φ, UZ]
    rw [MvPolynomial.eval₂Hom_X', Sum.elim_inl]
  have hφ_V : φ ∘ VZ = v := by
    funext j
    dsimp only [Function.comp_apply, φ, VZ]
    rw [MvPolynomial.eval₂Hom_X', Sum.elim_inr]
  have hφ_VZ_prod : (∏ j : Fin n, φ (VZ j)) = ∏ j : Fin n, v j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [φ, VZ]
    rw [MvPolynomial.eval₂Hom_X', Sum.elim_inr]
  have hgoal := congrArg φ huniv_Z
  rw [map_sixVertexPartitionFn, hφ_ω, hφ_U, hφ_V] at hgoal
  simp only [map_mul, map_pow, map_sub, map_neg, map_prod, map_doubleStaircaseEval,
    hφ_ω, hφ_U, hφ_V, hφ_VZ_prod] at hgoal
  exact hgoal

/-- Hypothesis-sharpness counterexample: the cyclotomic hypothesis `ω ^ 2 + ω + 1 = 0` in
`sixVertexPartitionFn_eq_doubleStaircaseEval` cannot be dropped (at `R = ℚ`, `ω = 2`, `n = 2`,
`u = 1`, `v = 1`, the six-vertex partition function evaluates to `72` whereas the Schur right-hand
side evaluates to `-96`). -/
theorem exists_ring_not_sixVertexPartitionFn_eq_doubleStaircaseEval :
    ∃ (ω : ℚ) (u v : Fin 2 → ℚ),
      sixVertexPartitionFn 2 ω u v ≠
        (ω - ω ^ 2) ^ 2 * (-ω ^ 2) ^ (2 : ℕ).choose 2 *
          (∏ j : Fin 2, v j) * doubleStaircaseEval 2 u v := by
  refine ⟨2, fun _ ↦ 1, fun _ ↦ 1, ?_⟩
  intro heq
  have hRHS : ((2 : ℚ) - (2 : ℚ) ^ 2) ^ 2 * (-(2 : ℚ) ^ 2) ^ (2 : ℕ).choose 2 *
      (∏ _ : Fin 2, (1 : ℚ)) * doubleStaircaseEval 2 (fun _ ↦ (1 : ℚ)) (fun _ ↦ (1 : ℚ)) =
      -96 := by
    have hones := doubleStaircaseEval_ones (R := ℚ) 2
    norm_num [Finset.prod_range_succ] at hones ⊢
    linarith
  have hLHS_int : sixVertexPartitionFn 2 (2 : ℤ) (fun _ ↦ 1) (fun _ ↦ 1) = 72 := by
    rw [sixVertexPartitionFn_def, ← Fintype.sum_equiv equivPermTwo _ _ fun _ ↦ rfl]
    decide
  have hLHS : sixVertexPartitionFn 2 (2 : ℚ) (fun _ ↦ 1) (fun _ ↦ 1) = 72 := by
    have hmap := map_sixVertexPartitionFn (Int.castRingHom ℚ) 2 (2 : ℤ) (fun _ ↦ 1) (fun _ ↦ 1)
    rw [hLHS_int] at hmap
    exact hmap.symm.trans (by norm_num)
  linarith

end PartitionFunctionIdentity

/-! ### 2. Alternating Sign Matrix Enumeration Theorem -/

section EnumerationTheorem

/-- **Alternating Sign Matrix Enumeration Theorem (cleared-denominator form)**
(Zeilberger 1996, Kuperberg 1996): for every `n : ℕ`,
`|ASM_n| * ∏_{i=0}^{n-1} (n + i)! = ∏_{i=0}^{n-1} (3i + 1)!`. -/
theorem card_mul_prod_factorial (n : ℕ) :
    Fintype.card (AlternatingSignMatrix n) * ∏ i ∈ Finset.range n, (n + i).factorial =
      ∏ i ∈ Finset.range n, (3 * i + 1).factorial := by
  let c : EisensteinRat :=
    (eisensteinOmega - eisensteinOmega ^ 2) ^ n *
      (3 : EisensteinRat) ^ n.choose 2 * (-eisensteinOmega ^ 2) ^ n.choose 2
  have hc_ne : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact pow_ne_zero n eisensteinOmega_sub_sq_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · exact pow_ne_zero _ neg_eisensteinOmega_sq_ne_zero
  have hZ := sixVertexPartitionFn_ones (R := EisensteinRat) eisensteinOmega_sq_add_add_one n
  have hS := doubleStaircaseEval_ones (R := EisensteinRat) n
  have hZS := sixVertexPartitionFn_eq_doubleStaircaseEval eisensteinOmega_sq_add_add_one n
    (fun _ ↦ (1 : EisensteinRat)) (fun _ ↦ (1 : EisensteinRat))
  simp only [Finset.prod_const_one, mul_one] at hZS
  let PF_lhs : EisensteinRat := ∏ i ∈ Finset.range n, ((n + i).factorial : EisensteinRat)
  let PF_rhs : EisensteinRat := ∏ i ∈ Finset.range n, ((3 * i + 1).factorial : EisensteinRat)
  have heq_c : c * ((Fintype.card (AlternatingSignMatrix n) : EisensteinRat) * PF_lhs) =
      c * PF_rhs := by
    calc c * ((Fintype.card (AlternatingSignMatrix n) : EisensteinRat) * PF_lhs)
        = ((Fintype.card (AlternatingSignMatrix n) : EisensteinRat) * c) * PF_lhs := by ring
      _ = sixVertexPartitionFn n eisensteinOmega (fun _ ↦ 1) (fun _ ↦ 1) * PF_lhs := by
          rw [← hZ]
      _ = (eisensteinOmega - eisensteinOmega ^ 2) ^ n *
            (-eisensteinOmega ^ 2) ^ n.choose 2 *
            (doubleStaircaseEval n (fun _ ↦ (1 : EisensteinRat)) (fun _ ↦ 1) * PF_lhs) := by
          rw [hZS]; ring
      _ = (eisensteinOmega - eisensteinOmega ^ 2) ^ n *
            (-eisensteinOmega ^ 2) ^ n.choose 2 *
            ((3 : EisensteinRat) ^ n.choose 2 * PF_rhs) := by
          rw [hS]
      _ = c * PF_rhs := by dsimp only [c]; ring
  have heq_rat : (Fintype.card (AlternatingSignMatrix n) : EisensteinRat) * PF_lhs = PF_rhs :=
    mul_left_cancel₀ hc_ne heq_c
  apply Nat.cast_injective (R := EisensteinRat)
  simpa only [PF_lhs, PF_rhs, Nat.cast_mul, Nat.cast_prod] using heq_rat

/-- Exact divisibility of the factorial products: `∏_{i=0}^{n-1} (n + i)!` divides
`∏_{i=0}^{n-1} (3i + 1)!` in `ℕ` for every `n : ℕ`. -/
theorem prod_factorial_dvd_prod_factorial (n : ℕ) :
    (∏ i ∈ Finset.range n, (n + i).factorial) ∣ ∏ i ∈ Finset.range n, (3 * i + 1).factorial :=
  ⟨Fintype.card (AlternatingSignMatrix n), ((mul_comm _ _).trans (card_mul_prod_factorial n)).symm⟩

/-- **Alternating Sign Matrix Enumeration Theorem (natural-number quotient form)**:
`|ASM_n| = (∏_{i=0}^{n-1} (3i + 1)!) / (∏_{i=0}^{n-1} (n + i)!)`. -/
theorem card_eq_prod_factorial_nat_div (n : ℕ) :
    Fintype.card (AlternatingSignMatrix n) =
      (∏ i ∈ Finset.range n, (3 * i + 1).factorial) /
        (∏ i ∈ Finset.range n, (n + i).factorial) := by
  have hpos : 0 < ∏ i ∈ Finset.range n, (n + i).factorial :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos (n + i)
  rw [← card_mul_prod_factorial n, Nat.mul_div_cancel _ hpos]

/-- **Alternating Sign Matrix Enumeration Theorem (rational product form)**: for every `n : ℕ`,
`(Fintype.card (AlternatingSignMatrix n) : ℚ) = ∏_{i=0}^{n-1} (3i + 1)! / (n + i)!`. -/
theorem card_eq_prod_factorial_div (n : ℕ) :
    (Fintype.card (AlternatingSignMatrix n) : ℚ) =
      ∏ i ∈ Finset.range n, ((3 * i + 1).factorial : ℚ) / ((n + i).factorial : ℚ) := by
  have hpos : ∀ i ∈ Finset.range n, ((n + i).factorial : ℚ) ≠ 0 :=
    fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + i))
  have hprod_ne : (∏ i ∈ Finset.range n, ((n + i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hpos
  have hcast := congrArg (Nat.cast (R := ℚ)) (card_mul_prod_factorial n)
  simp only [Nat.cast_mul, Nat.cast_prod] at hcast
  rw [Finset.prod_div_distrib, eq_div_iff hprod_ne]
  exact hcast

/-- There are `42` alternating sign matrices of order `4`. -/
@[simp]
theorem card_four : Fintype.card (AlternatingSignMatrix 4) = 42 := by
  rw [card_eq_prod_factorial_nat_div 4]
  decide

/-- There are `429` alternating sign matrices of order `5`. -/
@[simp]
theorem card_five : Fintype.card (AlternatingSignMatrix 5) = 429 := by
  rw [card_eq_prod_factorial_nat_div 5]
  decide

end EnumerationTheorem

end AlternatingSignMatrix
