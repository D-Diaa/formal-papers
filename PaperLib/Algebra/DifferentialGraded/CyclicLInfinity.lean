module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.KoszulComplex.Basic

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Cyclic `0..3` `L∞` Reduction, Additive Normal Potentials, and Hyperbolic Hermitian Splittings

This module formalizes three algebraic structures for cyclic deformation theory and shifted
symplectic local models:

1. **Cyclic `0..3` `L∞` reduction and formal potential**: on a minimal strictly unital `0..3`
   cyclic `L∞` module `(A, 𝒜, u, B, ℓ)`, every higher bracket `ℓ_r` (`r ≥ 2`) vanishes whenever
   any input lies outside degree `1` (including `(1,…,1,2)`, proved by cyclicity, strict unitality,
   and nondegeneracy of `𝒜 3 × 𝒜 0` without inverting `tr(1)`). Thus `𝒜 0 ⊔ 𝒜 3` is central and
   `ℓ_r` lands in `𝒜 2`. Over a characteristic-zero field `K`, the formal potential
   `f_N(x) = ∑_{r=2}^N B(ℓ_r(x,…,x), x)/(r+1)!` has directional derivative
   `(df_N)_x(v) = B(MC_N(x), v)`, identifying critical points with Maurer--Cartan solutions.
2. **Additive normal potential, quadratic elimination, and Koszul Euler contraction**: for
   `F(x, a, η) = f(x) + ∑_{j,i} η_j Φ_{j,i}(x) a_i` in `MvPowerSeries (σ ⊕ Fin p ⊕ Fin q) K`,
   we compute all partial differentials and verify `ι_{dF}² = 0`. When `d_P(0)` is invertible,
   `d_P(x)` is invertible over `MvPowerSeries σ K`, reducing `f + ⟨λ, d_P z⟩` to `f + ⟨λ, z'⟩`. On
   the acyclic polynomial Koszul algebra `Q = K[z', λ] ⊗_K ⋀(K^{2r})`, the Euler homotopy
   `H₀ = ∑ (β_i ∂_{z'_i} + α_i ∂_{λ_i})` satisfies
   `(d_Q H₀ + H₀ d_Q)(m ⊗ ω) = (deg m + |ω|) • (m ⊗ ω)`.
3. **Hyperbolic Hermitian splitting**: on `StrongDual ℂ W × W` with `Q((λ, w), (λ', w')) = λ(w') +
   λ'(w)` and Riesz map `J`, the real subspaces `E⁻ = {(-J w, w)}` and `E⁺ = {(J w, w)}` are
   negative/positive definite for `Re Q`, isotropic for `Im Q`, and nondegenerately paired by
   `Im Q`. For complete `W`, `σ = σ₋ + σ₊` satisfies `Im Q(σ₋, σ₊) = 0 ↔ Im (σ.1 σ.2) = 0`, with
   explicit unitary coordinate formulas on an orthonormal basis.

## Main declarations

- `TauCeti.IsCyclicLInf03`, `TauCeti.IsCyclicLInf03.bracket_eq_zero_of_exists_zero`,
  `TauCeti.IsCyclicLInf03.bracket_eq_zero_of_one_two`,
  `TauCeti.IsCyclicLInf03.bracket_eq_zero_of_not_all_one`,
  `TauCeti.IsCyclicLInf03.isCentral_zero_three`, `TauCeti.IsCyclicLInf03.bracket_mem_reduced`.
- `TauCeti.cyclicLInfPotential`, `TauCeti.cyclicLInfMC`, `TauCeti.cyclicLInfPotentialDeriv`,
  `TauCeti.cyclicLInfPotential_taylor_first`, `TauCeti.cyclicLInfPotential_deriv`,
  `TauCeti.cyclicLInfPotential_deriv_eq_zero_iff_mc`.
- `TauCeti.additiveNormalPotential`, `TauCeti.pderiv_base_additiveNormalPotential`,
  `TauCeti.pderiv_normal_additiveNormalPotential`, `TauCeti.pderiv_dual_additiveNormalPotential`,
  `TauCeti.additiveNormalKoszulDiff`, `TauCeti.additiveNormalKoszulDiff_sq_zero`.
- `TauCeti.isUnit_det_mvPowerSeries_of_isUnit_constantCoeff`,
  `TauCeti.isUnit_matrix_mvPowerSeries_of_isUnit_constantCoeff`, `TauCeti.quadraticCoordEquiv`,
  `TauCeti.quadraticElimination_pairing`, `TauCeti.quadraticKoszulDiff`,
  `TauCeti.quadraticKoszulHomotopy`, `TauCeti.quadraticKoszulDiff_sq_zero`,
  `TauCeti.quadraticKoszul_anticommutator_monomial`.
- `TauCeti.hyperbolicForm`, `TauCeti.hyperbolicNegSubspace`, `TauCeti.hyperbolicPosSubspace`,
  `TauCeti.re_hyperbolicForm_neg_lt_zero`, `TauCeti.re_hyperbolicForm_pos_pos`,
  `TauCeti.im_hyperbolicForm_neg_eq_zero`, `TauCeti.im_hyperbolicForm_pos_eq_zero`,
  `TauCeti.hyperbolicSplitPos`, `TauCeti.hyperbolicSplitNeg`, `TauCeti.hyperbolicSplit_add`,
  `TauCeti.im_hyperbolicForm_split_eq_zero_iff`, `TauCeti.hyperbolicForm_unitary_eval_basis`,
  `TauCeti.hyperbolicForm_unitary_eval_I_basis`.
-/

@[expose] public section

open scoped BigOperators DirectSum Matrix InnerProductSpace TensorProduct

namespace TauCeti

/-! ### 1. Cyclic `0..3` `L∞` reduction and formal potential -/

section CyclicLInfinity03

variable {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]

/-- A **minimal strictly unital cyclic `0..3` `L∞` structure** on an internally `ℤ`-graded
`R`-module `(A, 𝒜)` with distinguished unit `u : A` (`u ∈ 𝒜 0`), degree-`3` bilinear pairing
`B : A →ₗ[R] A →ₗ[R] R`, and multilinear brackets `ℓ r : MultilinearMap R (Fin r → A) A`. -/
class IsCyclicLInf03 (𝒜 : ℤ → Submodule R A) (u : A) (B : A →ₗ[R] A →ₗ[R] R)
    (ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin r ↦ A) A) : Prop where
  /-- The grading is supported in degrees `0, 1, 2, 3`. -/
  support : ∀ ⦃p : ℤ⦄, (p < 0 ∨ 3 < p) → 𝒜 p = ⊥
  /-- The strict unit `u` lies in degree `0`. -/
  unit_mem : u ∈ 𝒜 0
  /-- Every degree-`0` element is a scalar multiple of the unit `u` (simplicity `A^0 = R · u`). -/
  grade_zero_span : ∀ ⦃a : A⦄, a ∈ 𝒜 0 → ∃ c : R, a = c • u
  /-- The pairing vanishes off total degree `3`. -/
  pairing_deg : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → p + q ≠ 3 → B x y = 0
  /-- Nondegeneracy of the pairing `𝒜 3 × 𝒜 0 → R` against the unit `u`. -/
  nondeg_three : ∀ ⦃z : A⦄, z ∈ 𝒜 3 → B z u = 0 → z = 0
  /-- Nondegeneracy of the pairing `𝒜 2 × 𝒜 1 → R`. -/
  nondeg_two : ∀ ⦃w : A⦄, w ∈ 𝒜 2 → (∀ v ∈ 𝒜 1, B w v = 0) → w = 0
  /-- Minimality: the unary bracket vanishes. -/
  minimal : ℓ 1 = 0
  /-- Degree homogeneity: for `r ≥ 2`, `ℓ r` has cohomological degree `2 - r`. -/
  bracket_mem : ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃d : Fin r → ℤ⦄ ⦃x : Fin r → A⦄,
    (∀ i, x i ∈ 𝒜 (d i)) → ℓ r x ∈ 𝒜 ((∑ i : Fin r, d i) + (2 - (r : ℤ)))
  /-- Strict unitality: for `r ≥ 2`, `ℓ r` vanishes whenever any input equals `u`. -/
  strict_unital : ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃x : Fin r → A⦄ ⦃i : Fin r⦄, x i = u → ℓ r x = 0
  /-- Cyclic invariance of `B (ℓ r x) y` under exchanging slot `i` with `y`, up to a Koszul sign. -/
  cyclic_swap : ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃x : Fin r → A⦄ ⦃y : A⦄ (i : Fin r),
    ∃ ε : ℤˣ, B (ℓ r x) y = ε • B (ℓ r (Function.update x i y)) (x i)
  /-- On homogeneous degree-`1` inputs, `B (ℓ r x) y` is strictly symmetric under exchanging any
  input slot with `y ∈ 𝒜 1` (suspended symmetric convention). -/
  cyclic_deg_one : ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃x : Fin r → A⦄ ⦃y : A⦄,
    (∀ j, x j ∈ 𝒜 1) → y ∈ 𝒜 1 → ∀ i : Fin r,
      B (ℓ r x) y = B (ℓ r (Function.update x i y)) (x i)

namespace IsCyclicLInf03

variable {𝒜 : ℤ → Submodule R A} {u : A} {B : A →ₗ[R] A →ₗ[R] R}
  {ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin r ↦ A) A}

/-- Any homogeneous element of degree `< 0` or `> 3` vanishes. -/
theorem eq_zero_of_mem_outside (h : IsCyclicLInf03 𝒜 u B ℓ) {p : ℤ} (hp : p < 0 ∨ 3 < p)
    {x : A} (hx : x ∈ 𝒜 p) : x = 0 := by
  rw [h.support hp, Submodule.mem_bot] at hx; exact hx

/-- For `r ≥ 2`, `ℓ r` vanishes whenever any input belongs to `𝒜 0`. -/
theorem bracket_eq_zero_of_exists_zero (h : IsCyclicLInf03 𝒜 u B ℓ) {r : ℕ} (hr : 2 ≤ r)
    {x : Fin r → A} {i : Fin r} (hi : x i ∈ 𝒜 0) : ℓ r x = 0 := by
  obtain ⟨c, hc⟩ := h.grade_zero_span hi
  have hx : x = Function.update x i (c • u) := by
    ext j; by_cases hj : j = i
    · subst hj; simp [hc]
    · simp [hj]
  rw [hx, (ℓ r).map_update_smul, h.strict_unital hr (i := i) (Function.update_self i u x),
    smul_zero]

/-- **Degree-`(1,…,1,2)` vanishing via cyclicity and nondegeneracy of `A 0 × A 3`**: if `r ≥ 2` and
a homogeneous tuple has one input in `𝒜 2` and all other inputs in `𝒜 1`, then `ℓ r x = 0`.
This uses only cyclicity, strict unitality, and `nondeg_three`, without inverting `tr(1)`. -/
theorem bracket_eq_zero_of_one_two (h : IsCyclicLInf03 𝒜 u B ℓ) {r : ℕ} (hr : 2 ≤ r)
    {x : Fin r → A} {i : Fin r} (hi : x i ∈ 𝒜 2) (hrest : ∀ j : Fin r, j ≠ i → x j ∈ 𝒜 1) :
    ℓ r x = 0 := by
  let d : Fin r → ℤ := fun j ↦ if j = i then 2 else 1
  have hmem : ∀ j, x j ∈ 𝒜 (d j) := fun j ↦ by
    dsimp only [d]; split_ifs with hj; · subst hj; exact hi
    · exact hrest j hj
  have hsum : (∑ j : Fin r, d j) + (2 - (r : ℤ)) = 3 := by
    have hrewrite : ∑ j : Fin r, d j = ∑ j : Fin r, ((1 : ℤ) + if j = i then 1 else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [d]; split_ifs <;> norm_num
    have hsplit : ∑ j : Fin r, d j = (r : ℤ) + 1 := by
      rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]; simp
    omega
  apply h.nondeg_three (hsum ▸ h.bracket_mem hr hmem)
  obtain ⟨ε, hε⟩ := h.cyclic_swap hr (x := x) (y := u) i
  rw [hε, h.strict_unital hr (i := i) (Function.update_self i u x), map_zero, LinearMap.zero_apply,
    smul_zero]

/-- **Complete vanishing outside `(1,…,1)`**: for `r ≥ 2` and any homogeneous tuple `x` with degrees
`d : Fin r → ℤ`, if it is not the case that every `d j = 1`, then `ℓ r x = 0`. -/
theorem bracket_eq_zero_of_not_all_one (h : IsCyclicLInf03 𝒜 u B ℓ) {r : ℕ} (hr : 2 ≤ r)
    {d : Fin r → ℤ} {x : Fin r → A} (hx : ∀ j, x j ∈ 𝒜 (d j)) (hne : ¬ ∀ j, d j = 1) :
    ℓ r x = 0 := by
  by_cases hout : ∃ j, d j < 0 ∨ 3 < d j
  · obtain ⟨j, hj⟩ := hout
    exact (ℓ r).map_coord_zero j (h.eq_zero_of_mem_outside hj (hx j))
  push Not at hout
  by_cases hzero : ∃ j, d j = 0
  · obtain ⟨j, hj⟩ := hzero
    exact h.bracket_eq_zero_of_exists_zero hr (hj ▸ hx j)
  push Not at hzero
  have hge1 : ∀ j, 1 ≤ d j := fun j ↦ by have := (hout j).1; have := hzero j; omega
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 1 := by simpa only [not_forall] using hne
  have hdi2 : 2 ≤ d i := by have := hge1 i; omega
  by_cases hall1 : d i = 2 ∧ ∀ j, j ≠ i → d j = 1
  · exact h.bracket_eq_zero_of_one_two hr (hall1.1 ▸ hx i) (fun j hj ↦ hall1.2 j hj ▸ hx j)
  · have hge_sum : (r : ℤ) + 2 ≤ ∑ j : Fin r, d j := by
      by_cases hdi3 : 3 ≤ d i
      · have hlb : ∑ j : Fin r, (if j = i then (3 : ℤ) else 1) ≤ ∑ j : Fin r, d j :=
          Finset.sum_le_sum fun j _ ↦ by
            split_ifs with hj; · subst hj; exact hdi3
            · exact hge1 j
        have hval : ∑ j : Fin r, (if j = i then (3 : ℤ) else 1) = (r : ℤ) + 2 := by
          have hrw : ∑ j : Fin r, (if j = i then (3 : ℤ) else 1) =
              ∑ j : Fin r, ((1 : ℤ) + if j = i then 2 else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> norm_num
          rw [hrw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]; simp
        omega
      · have hdi_eq2 : d i = 2 := by omega
        obtain ⟨k, hki, hdk⟩ : ∃ k, k ≠ i ∧ d k ≠ 1 := by
          by_contra hnone; push Not at hnone; exact hall1 ⟨hdi_eq2, hnone⟩
        have hdk2 : 2 ≤ d k := by have := hge1 k; omega
        have hlb : ∑ j : Fin r, (if j = i ∨ j = k then (2 : ℤ) else 1) ≤ ∑ j : Fin r, d j :=
          Finset.sum_le_sum fun j _ ↦ by
            split_ifs with hj
            · rcases hj with rfl | rfl <;> assumption
            · exact hge1 j
        have hval : ∑ j : Fin r, (if j = i ∨ j = k then (2 : ℤ) else 1) = (r : ℤ) + 2 := by
          have hrw : ∑ j : Fin r, (if j = i ∨ j = k then (2 : ℤ) else 1) =
              ∑ j : Fin r, ((1 : ℤ) + (if j = i then 1 else 0) + (if j = k then 1 else 0)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hji : j = i
              · subst hji; simp [Ne.symm hki]
              · by_cases hjk : j = k
                · subst hjk; simp [hki]
                · simp [hji, hjk]
          rw [hrw, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; simp [add_assoc]
        omega
    exact h.eq_zero_of_mem_outside (Or.inr (by omega)) (h.bracket_mem hr hx)

/-- **Output degree on `(1,…,1)`**: for `r ≥ 2` and degree-`1` inputs `x`, `ℓ r x ∈ 𝒜 2`. -/
theorem bracket_mem_two_of_all_one (h : IsCyclicLInf03 𝒜 u B ℓ) {r : ℕ} (hr : 2 ≤ r)
    {x : Fin r → A} (hx : ∀ j, x j ∈ 𝒜 1) : ℓ r x ∈ 𝒜 2 := by
  have hmem := h.bracket_mem hr (d := fun _ ↦ 1) hx
  have hsum : (∑ _ : Fin r, (1 : ℤ)) + (2 - (r : ℤ)) = 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  rwa [hsum] at hmem

/-- **Centrality of `A 0 ⊕ A 3`**: for `r ≥ 2` on a decomposed `0..3` cyclic `L∞` algebra,
whenever any input lies in `𝒜 0 ⊔ 𝒜 3`, the bracket `ℓ r x` vanishes. -/
theorem isCentral_zero_three [DirectSum.Decomposition 𝒜] (h : IsCyclicLInf03 𝒜 u B ℓ)
    {r : ℕ} (hr : 2 ≤ r) {x : Fin r → A} {i : Fin r} (hi : x i ∈ 𝒜 0 ⊔ 𝒜 3) :
    ℓ r x = 0 := by
  rw [Submodule.mem_sup] at hi
  obtain ⟨a₀, ha₀, a₃, ha₃, ha_eq⟩ := hi
  have hx_upd : x = Function.update x i (a₀ + a₃) := by
    ext j; by_cases hj : j = i
    · subst hj; simp [ha_eq]
    · simp [hj]
  rw [hx_upd, (ℓ r).map_update_add]
  have h0 : ℓ r (Function.update x i a₀) = 0 :=
    h.bracket_eq_zero_of_exists_zero hr (i := i) (by simp [ha₀])
  have h3 : ℓ r (Function.update x i a₃) = 0 := by
    classical
    let x' := Function.update x i a₃
    have hx' : x' = fun j ↦ ∑ p ∈ (DirectSum.decompose 𝒜 (x' j)).support,
        (DirectSum.decompose 𝒜 (x' j) p : A) :=
      funext fun j ↦ (DirectSum.sum_support_decompose 𝒜 (x' j)).symm
    change ℓ r x' = 0
    rw [hx', MultilinearMap.map_sum_finset]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hdi : d i = 3 := by
      have hmem := (Fintype.mem_piFinset.mp hd) i
      have hdec : DirectSum.decompose 𝒜 (x' i) = DirectSum.of (fun p ↦ 𝒜 p) 3 ⟨a₃, ha₃⟩ := by
        simp only [x', Function.update_self]; exact DirectSum.decompose_of_mem 𝒜 ha₃
      rw [hdec, DFinsupp.mem_support_iff] at hmem
      by_contra hne3
      exact hmem (DirectSum.of_eq_of_ne (β := fun p ↦ 𝒜 p) (3 : ℤ) (d i) ⟨a₃, ha₃⟩ hne3)
    refine h.bracket_eq_zero_of_not_all_one hr (fun j ↦ (DirectSum.decompose 𝒜 (x' j) (d j)).2) ?_
    intro hall; have := hall i; omega
  rw [h0, h3, add_zero]

/-- **Reduced closure on `A 1 ⊕ A 2`**: for `r ≥ 2`, `ℓ r` sends every tuple in `A` into `𝒜 2`. -/
theorem bracket_mem_reduced [DirectSum.Decomposition 𝒜] (h : IsCyclicLInf03 𝒜 u B ℓ)
    {r : ℕ} (hr : 2 ≤ r) (x : Fin r → A) : ℓ r x ∈ 𝒜 2 := by
  classical
  have hdecomp : x = fun j ↦ ∑ p ∈ (DirectSum.decompose 𝒜 (x j)).support,
      (DirectSum.decompose 𝒜 (x j) p : A) :=
    funext fun j ↦ (DirectSum.sum_support_decompose 𝒜 (x j)).symm
  rw [hdecomp, MultilinearMap.map_sum_finset]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  by_cases hall : ∀ j, d j = 1
  · exact h.bracket_mem_two_of_all_one hr fun j ↦ hall j ▸ (DirectSum.decompose 𝒜 (x j) (d j)).2
  · rw [h.bracket_eq_zero_of_not_all_one hr (fun j ↦ (DirectSum.decompose 𝒜 (x j) (d j)).2) hall]
    exact zero_mem _

end IsCyclicLInf03

end CyclicLInfinity03

/-! ### 2. Formal cyclic `L∞` potential and Maurer--Cartan equivalence -/

section CyclicPotentialDefs

variable {K : Type*} [Field K] {A : Type*} [AddCommGroup A] [Module K A]

/-- The degree-`N` truncated **formal cyclic `L∞` potential**
`f_N(x) = ∑_{r=2}^N (1 / (r + 1)!) * B (ℓ r (x, …, x)) x`. -/
noncomputable def cyclicLInfPotential (B : A →ₗ[K] A →ₗ[K] K)
    (ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin r ↦ A) A) (N : ℕ) (x : A) : K :=
  ∑ r ∈ Finset.Icc 2 N, (((r + 1).factorial : K)⁻¹) * B (ℓ r (fun _ ↦ x)) x

/-- Definitional formula for `cyclicLInfPotential`. -/
theorem cyclicLInfPotential_def (B : A →ₗ[K] A →ₗ[K] K)
    (ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin r ↦ A) A) (N : ℕ) (x : A) :
    cyclicLInfPotential B ℓ N x =
      ∑ r ∈ Finset.Icc 2 N, (((r + 1).factorial : K)⁻¹) * B (ℓ r (fun _ ↦ x)) x := rfl

/-- The degree-`N` truncated **Maurer--Cartan element**
`MC_N(x) = ∑_{r=2}^N (1 / r!) • ℓ r (x, …, x)`. -/
noncomputable def cyclicLInfMC (ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin r ↦ A) A)
    (N : ℕ) (x : A) : A :=
  ∑ r ∈ Finset.Icc 2 N, ((r.factorial : K)⁻¹) • ℓ r (fun _ ↦ x)

/-- Definitional formula for `cyclicLInfMC`. -/
theorem cyclicLInfMC_def (ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin r ↦ A) A)
    (N : ℕ) (x : A) :
    cyclicLInfMC ℓ N x = ∑ r ∈ Finset.Icc 2 N, ((r.factorial : K)⁻¹) • ℓ r (fun _ ↦ x) := rfl

/-- The algebraic **first variation** of `g_r(x) = B (ℓ r (x,…,x)) x` at `x` in direction `v`. -/
noncomputable def cyclicTermFirstVar (B : A →ₗ[K] A →ₗ[K] K)
    (ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin r ↦ A) A) (r : ℕ) (x v : A) : K :=
  (∑ i : Fin r, B (ℓ r (Function.update (fun _ : Fin r ↦ x) i v)) x) + B (ℓ r (fun _ ↦ x)) v

/-- Definitional formula for `cyclicTermFirstVar`. -/
theorem cyclicTermFirstVar_def (B : A →ₗ[K] A →ₗ[K] K)
    (ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin r ↦ A) A) (r : ℕ) (x v : A) :
    cyclicTermFirstVar B ℓ r x v =
      (∑ i : Fin r, B (ℓ r (Function.update (fun _ : Fin r ↦ x) i v)) x) +
        B (ℓ r (fun _ ↦ x)) v := rfl

/-- The algebraic **directional derivative** `(df_N)_x(v)` of `cyclicLInfPotential B ℓ N`. -/
noncomputable def cyclicLInfPotentialDeriv (B : A →ₗ[K] A →ₗ[K] K)
    (ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin r ↦ A) A) (N : ℕ) (x v : A) : K :=
  ∑ r ∈ Finset.Icc 2 N, (((r + 1).factorial : K)⁻¹) * cyclicTermFirstVar B ℓ r x v

/-- Definitional formula for `cyclicLInfPotentialDeriv`. -/
theorem cyclicLInfPotentialDeriv_def (B : A →ₗ[K] A →ₗ[K] K)
    (ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin r ↦ A) A) (N : ℕ) (x v : A) :
    cyclicLInfPotentialDeriv B ℓ N x v =
      ∑ r ∈ Finset.Icc 2 N, (((r + 1).factorial : K)⁻¹) * cyclicTermFirstVar B ℓ r x v := rfl

private lemma multilinear_smul_subset {r : ℕ} (M : (Fin r → A) →ₘₗ[K] K)
    (t : K) (s : Finset (Fin r)) (g : Fin r → A) :
    M (fun i ↦ if i ∈ s then t • g i else g i) = t ^ s.card * M g := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    have hupd : (fun i ↦ if i ∈ insert a s then t • g i else g i) =
        Function.update (fun i ↦ if i ∈ s then t • g i else g i) a (t • g a) := by
      ext i; by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    have hupd' : (fun i ↦ if i ∈ s then t • g i else g i) =
        Function.update (fun i ↦ if i ∈ s then t • g i else g i) a (g a) := by
      ext i; by_cases hi : i = a
      · subst hi; simp [ha]
      · simp [hi]
    rw [hupd, M.map_update_smul, RingHom.id_apply, smul_eq_mul, ← hupd', ih g,
      Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]

private lemma multilinear_taylor_first {r : ℕ} (M : (Fin r → A) →ₘₗ[K] K)
    (x v : A) (t : K) :
    ∃ rest : K,
      M (fun _ ↦ x + t • v) =
        M (fun _ ↦ x) + t * (∑ i : Fin r, M (Function.update (fun _ : Fin r ↦ x) i v)) +
          t ^ 2 * rest := by
  have hsum : M (fun _ ↦ x + t • v) =
      ∑ s : Finset (Fin r), t ^ s.card * M (fun i ↦ if i ∈ s then v else x) := by
    have harg : (fun _ : Fin r ↦ x + t • v) =
        fun _ : Fin r ↦ ∑ b : Bool, if b then t • v else x := by
      funext _; simp [add_comm]
    rw [harg, MultilinearMap.map_sum_finset]
    let e : (Fin r → Bool) ≃ Finset (Fin r) :=
      { toFun := fun f ↦ Finset.univ.filter fun i ↦ f i = true
        invFun := fun s i ↦ decide (i ∈ s)
        left_inv := fun f ↦ by ext i; simp
        right_inv := fun s ↦ by ext i; simp }
    refine Fintype.sum_equiv e _ _ fun f ↦ ?_
    have harg' : (fun i : Fin r ↦ if f i = true then t • v else x) =
        fun i ↦ if i ∈ e f then t • (if i ∈ e f then v else x) else (if i ∈ e f then v else x) := by
      funext i; by_cases hf : f i = true <;> simp [e, hf]
    rw [harg', multilinear_smul_subset]
  let S0 : Finset (Finset (Fin r)) := Finset.univ.filter fun s ↦ s.card = 0
  let S1 : Finset (Finset (Fin r)) := Finset.univ.filter fun s ↦ s.card = 1
  let S2 : Finset (Finset (Fin r)) := Finset.univ.filter fun s ↦ 2 ≤ s.card
  have hpart : ∀ F : Finset (Fin r) → K,
      ∑ s : Finset (Fin r), F s = (∑ s ∈ S0, F s) + (∑ s ∈ S1, F s) + (∑ s ∈ S2, F s) := by
    intro F
    have h01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have h012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun s hs hs2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1, S2]
        at hs hs2
      rcases hs with h0 | h1 <;> omega
    have huniv : S0 ∪ S1 ∪ S2 = Finset.univ := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1, S2]
      have htri : s.card = 0 ∨ s.card = 1 ∨ 2 ≤ s.card := by omega
      tauto
    rw [← huniv, Finset.sum_union h012, Finset.sum_union h01]
  rw [hsum, hpart]
  have hS0 : ∑ s ∈ S0, t ^ s.card * M (fun i ↦ if i ∈ s then v else x) = M (fun _ ↦ x) := by
    have hS0_eq : S0 = {∅} := by ext s; simp [S0]
    rw [hS0_eq, Finset.sum_singleton]; simp
  have hS1 : ∑ s ∈ S1, t ^ s.card * M (fun i ↦ if i ∈ s then v else x) =
      t * ∑ i : Fin r, M (Function.update (fun _ : Fin r ↦ x) i v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun s hs ↦ (Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2).choose)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hs₁).2).choose_spec
      have h2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hs₂).2).choose_spec
      rw [h1, h2, heq]
    · intro i _
      refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩, ?_⟩
      exact Finset.singleton_injective
        (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm
    · intro s hs
      have hcard : s.card = 1 := (Finset.mem_filter.mp hs).2
      set a := (Finset.card_eq_one.mp hcard).choose
      have hspec : s = {a} := (Finset.card_eq_one.mp hcard).choose_spec
      have hpow : t ^ s.card = t := by rw [hcard, pow_one]
      rw [hpow]; congr 1; congr 1; funext j
      rw [hspec]; by_cases hj : j = a <;> simp [hj]
  refine ⟨∑ s ∈ S2, t ^ (s.card - 2) * M (fun i ↦ if i ∈ s then v else x), ?_⟩
  rw [hS0, hS1]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have h2 : 2 ≤ s.card := (Finset.mem_filter.mp hs).2
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h2]

/-- **First-order algebraic Taylor expansion of `cyclicLInfPotential`**: for every `x, v : A` and
`t : K`, `f_N(x + t • v) = f_N(x) + t * cyclicLInfPotentialDeriv B ℓ N x v + t^2 * rest`. -/
theorem cyclicLInfPotential_taylor_first (B : A →ₗ[K] A →ₗ[K] K)
    (ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin r ↦ A) A) (N : ℕ) (x v : A) (t : K) :
    ∃ rest : K,
      cyclicLInfPotential B ℓ N (x + t • v) =
        cyclicLInfPotential B ℓ N x + t * cyclicLInfPotentialDeriv B ℓ N x v + t ^ 2 * rest := by
  have hterm : ∀ r : ℕ, ∃ rest_r : K,
      B (ℓ r (fun _ ↦ x + t • v)) (x + t • v) =
        B (ℓ r (fun _ ↦ x)) x + t * cyclicTermFirstVar B ℓ r x v + t ^ 2 * rest_r := by
    intro r
    let M₁ : (Fin r → A) →ₘₗ[K] K := (B.flip x).compMultilinearMap (ℓ r)
    let M₂ : (Fin r → A) →ₘₗ[K] K := (B.flip v).compMultilinearMap (ℓ r)
    obtain ⟨r₁, hr₁⟩ := multilinear_taylor_first M₁ x v t
    obtain ⟨r₂, hr₂⟩ := multilinear_taylor_first M₂ x v t
    refine ⟨r₁ + (∑ i : Fin r, M₂ (Function.update (fun _ : Fin r ↦ x) i v)) + t * r₂, ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    change M₁ (fun _ ↦ x + t • v) + t * M₂ (fun _ ↦ x + t • v) =
      M₁ (fun _ ↦ x) +
        t * ((∑ i : Fin r, M₁ (Function.update (fun _ : Fin r ↦ x) i v)) + M₂ (fun _ ↦ x)) +
        t ^ 2 * (r₁ + (∑ i : Fin r, M₂ (Function.update (fun _ : Fin r ↦ x) i v)) + t * r₂)
    rw [hr₁, hr₂]; ring
  choose rest hrest using hterm
  refine ⟨∑ r ∈ Finset.Icc 2 N, (((r + 1).factorial : K)⁻¹) * rest r, ?_⟩
  simp only [cyclicLInfPotential_def, cyclicLInfPotentialDeriv_def, hrest, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

end CyclicPotentialDefs

section CyclicPotentialCharZero

variable {K : Type*} [Field K] [CharZero K] {A : Type*} [AddCommGroup A] [Module K A]

/-- **Directional derivative formula for the formal cyclic potential**: for `x, v ∈ 𝒜 1`, cyclicity
makes all `r + 1` differentiated terms of the `r`-th summand equal, so
`(df_N)_x(v) = B (MC_N(x)) v = ∑_{r=2}^N (1 / r!) * B (ℓ r (x,…,x)) v`. -/
theorem cyclicLInfPotential_deriv {𝒜 : ℤ → Submodule K A} {u : A} {B : A →ₗ[K] A →ₗ[K] K}
    {ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin r ↦ A) A} (h : IsCyclicLInf03 𝒜 u B ℓ)
    (N : ℕ) {x v : A} (hx : x ∈ 𝒜 1) (hv : v ∈ 𝒜 1) :
    cyclicLInfPotentialDeriv B ℓ N x v = B (cyclicLInfMC ℓ N x) v := by
  rw [cyclicLInfPotentialDeriv_def, cyclicLInfMC_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  rw [cyclicTermFirstVar_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin r,
      B (ℓ r (Function.update (fun _ : Fin r ↦ x) i v)) x = B (ℓ r (fun _ ↦ x)) v :=
    fun i ↦ (h.cyclic_deg_one hr2 (x := fun _ : Fin r ↦ x) (y := v) (fun _ ↦ hx) hv i).symm
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfac : ((r + 1).factorial : K) = ((r + 1 : ℕ) : K) * (r.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hr1_ne : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hfac_ne : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [hfac, mul_inv]; field_simp [hr1_ne, hfac_ne]; push_cast; ring

/-- **Critical points equal Maurer--Cartan solutions**: for `x ∈ 𝒜 1`, the directional derivative
`(df_N)_x` vanishes on `𝒜 1` if and only if `cyclicLInfMC ℓ N x = 0`. -/
theorem cyclicLInfPotential_deriv_eq_zero_iff_mc {𝒜 : ℤ → Submodule K A} {u : A}
    {B : A →ₗ[K] A →ₗ[K] K} {ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin r ↦ A) A}
    (h : IsCyclicLInf03 𝒜 u B ℓ) (N : ℕ) {x : A} (hx : x ∈ 𝒜 1) :
    (∀ v ∈ 𝒜 1, cyclicLInfPotentialDeriv B ℓ N x v = 0) ↔ cyclicLInfMC ℓ N x = 0 := by
  constructor
  · intro hcrit
    have hmc2 : cyclicLInfMC ℓ N x ∈ 𝒜 2 := by
      rw [cyclicLInfMC_def]
      refine Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_
      exact h.bracket_mem_two_of_all_one (Finset.mem_Icc.mp hr).1 (fun _ ↦ hx)
    refine h.nondeg_two hmc2 fun v hv ↦ ?_
    rw [← cyclicLInfPotential_deriv h N hx hv]; exact hcrit v hv
  · intro hmc v hv
    rw [cyclicLInfPotential_deriv h N hx hv, hmc, map_zero, LinearMap.zero_apply]

end CyclicPotentialCharZero

/-! ### 3. Additive normal potential and its Koszul differential -/

section AdditiveNormalPotential

variable {K σ : Type*} [CommRing K]

/-- Embed a power series `g : MvPowerSeries σ K` into `MvPowerSeries (σ ⊕ τ) K` by renaming
variables along `Sum.inl`. -/
noncomputable def inlPowerSeries {τ : Type*} (g : MvPowerSeries σ K) :
    MvPowerSeries (σ ⊕ τ) K :=
  MvPowerSeries.rename (Function.Embedding.inl (α := σ) (β := τ)) g

/-- Definitional formula for `inlPowerSeries`. -/
theorem inlPowerSeries_def {τ : Type*} (g : MvPowerSeries σ K) :
    inlPowerSeries (τ := τ) g =
      MvPowerSeries.rename (Function.Embedding.inl (α := σ) (β := τ)) g := rfl

/-- Partial differentiation along a base variable `Sum.inl k` commutes with `inlPowerSeries`. -/
@[simp, grind =]
theorem pderiv_inl_inlPowerSeries {τ : Type*} (k : σ) (g : MvPowerSeries σ K) :
    MvPowerSeries.pderiv (Sum.inl k : σ ⊕ τ) (inlPowerSeries g) =
      inlPowerSeries (MvPowerSeries.pderiv k g) := by
  classical
  ext n
  rw [inlPowerSeries_def, inlPowerSeries_def, MvPowerSeries.coeff_pderiv]
  let e : σ ↪ σ ⊕ τ := Function.Embedding.inl
  by_cases hmem : ∃ m : σ →₀ ℕ, m.embDomain e = n
  · obtain ⟨m, rfl⟩ := hmem
    have hadd : m.embDomain e + Finsupp.single (Sum.inl k : σ ⊕ τ) 1 =
        (m + Finsupp.single k 1).embDomain e := by
      ext s
      cases s with
      | inl a => simp [e, Finsupp.single_apply]
      | inr b => simp [e]
    rw [hadd, MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_embDomain_rename,
      MvPowerSeries.coeff_pderiv]
    have hek : (m.embDomain e) (Sum.inl k) = m k := Finsupp.embDomain_apply_self e m k
    rw [hek]
  · have hmem_map : ¬ ∃ m : σ →₀ ℕ, m.mapDomain e = n := by
      simpa only [Finsupp.embDomain_eq_mapDomain] using hmem
    have hmem_add : ¬ ∃ m : σ →₀ ℕ, m.mapDomain e = n + Finsupp.single (Sum.inl k) 1 := by
      rintro ⟨m, hm⟩
      have hmk : 1 ≤ m k := by
        have hval := DFunLike.congr_fun hm (e k)
        rw [Finsupp.mapDomain_apply_of_injective e.injective, Finsupp.add_apply] at hval
        change m k = n (Sum.inl k) + Finsupp.single (Sum.inl k) 1 (Sum.inl k) at hval
        rw [Finsupp.single_eq_same] at hval; omega
      refine hmem_map ⟨m - Finsupp.single k 1, ?_⟩
      ext s
      cases s with
      | inl a =>
        have hval := DFunLike.congr_fun hm (e a)
        rw [Finsupp.mapDomain_apply_of_injective e.injective, Finsupp.add_apply] at hval
        change m a = n (Sum.inl a) + Finsupp.single (Sum.inl k) 1 (Sum.inl a) at hval
        change (Finsupp.mapDomain e (m - Finsupp.single k 1)) (e a) = n (Sum.inl a)
        rw [Finsupp.mapDomain_apply_of_injective e.injective, Finsupp.tsub_apply,
          Finsupp.single_apply]
        by_cases hka : k = a
        · subst hka
          simp only [↓reduceIte, Finsupp.single_eq_same] at hval ⊢; omega
        · simp only [hka, ↓reduceIte, tsub_zero,
            Finsupp.single_eq_of_ne (fun h ↦ hka (Sum.inl.inj h.symm)), add_zero] at hval ⊢
          exact hval
      | inr b =>
        have hval := DFunLike.congr_fun hm (Sum.inr b)
        have hnot : (Sum.inr b : σ ⊕ τ) ∉ Set.range e := by simp [e]
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, Finsupp.add_apply,
          Finsupp.single_eq_of_ne (by simp), add_zero] at hval
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]; exact hval
    rw [MvPowerSeries.coeff_rename_eq_zero _ _ hmem_add,
      MvPowerSeries.coeff_rename_eq_zero _ _ hmem_map, zero_mul]

/-- Partial differentiation along a normal/auxiliary variable `Sum.inr j` kills `inlPowerSeries`. -/
@[simp, grind =]
theorem pderiv_inr_inlPowerSeries {τ : Type*} (j : τ) (g : MvPowerSeries σ K) :
    MvPowerSeries.pderiv (Sum.inr j : σ ⊕ τ) (inlPowerSeries g) = 0 := by
  classical
  ext n
  rw [inlPowerSeries_def, MvPowerSeries.coeff_pderiv, map_zero]
  let e : σ ↪ σ ⊕ τ := Function.Embedding.inl
  have hmem : ¬ ∃ m : σ →₀ ℕ, m.mapDomain e = n + Finsupp.single (Sum.inr j) 1 := by
    rintro ⟨m, hm⟩
    have hval := DFunLike.congr_fun hm (Sum.inr j)
    have hnot : (Sum.inr j : σ ⊕ τ) ∉ Set.range e := by simp [e]
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, Finsupp.add_apply,
      Finsupp.single_eq_same] at hval
    omega
  rw [MvPowerSeries.coeff_rename_eq_zero _ _ hmem, zero_mul]

/-- The **additive normal potential** `F(x, a, η) = f(x) + ∑_{j,i} η_j Φ_{j,i}(x) a_i` in
`MvPowerSeries (σ ⊕ Fin p ⊕ Fin q) K`. -/
noncomputable def additiveNormalPotential {p q : ℕ} (f : MvPowerSeries σ K)
    (Φ : Matrix (Fin q) (Fin p) (MvPowerSeries σ K)) :
    MvPowerSeries (σ ⊕ Fin p ⊕ Fin q) K :=
  inlPowerSeries f +
    ∑ j : Fin q, ∑ i : Fin p,
      MvPowerSeries.X (Sum.inr (Sum.inr j)) * inlPowerSeries (Φ j i) *
        MvPowerSeries.X (Sum.inr (Sum.inl i))

/-- Definitional formula for `additiveNormalPotential`. -/
theorem additiveNormalPotential_def {p q : ℕ} (f : MvPowerSeries σ K)
    (Φ : Matrix (Fin q) (Fin p) (MvPowerSeries σ K)) :
    additiveNormalPotential f Φ =
      inlPowerSeries f +
        ∑ j : Fin q, ∑ i : Fin p,
          MvPowerSeries.X (Sum.inr (Sum.inr j)) * inlPowerSeries (Φ j i) *
            MvPowerSeries.X (Sum.inr (Sum.inl i)) := rfl

/-- **Base partial differential** of `F(x, a, η)`:
`∂_{x_k} F = ∂_{x_k} f + ∑_{j,i} η_j (∂_{x_k} Φ_{j,i}) a_i`. -/
theorem pderiv_base_additiveNormalPotential {p q : ℕ} (f : MvPowerSeries σ K)
    (Φ : Matrix (Fin q) (Fin p) (MvPowerSeries σ K)) (k : σ) :
    MvPowerSeries.pderiv (Sum.inl k : σ ⊕ Fin p ⊕ Fin q) (additiveNormalPotential f Φ) =
      inlPowerSeries (MvPowerSeries.pderiv k f) +
        ∑ j : Fin q, ∑ i : Fin p,
          MvPowerSeries.X (Sum.inr (Sum.inr j)) *
            inlPowerSeries (MvPowerSeries.pderiv k (Φ j i)) *
            MvPowerSeries.X (Sum.inr (Sum.inl i)) := by
  rw [additiveNormalPotential_def, map_add, pderiv_inl_inlPowerSeries, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Derivation.leibniz, Derivation.leibniz, MvPowerSeries.pderiv_X_of_ne (by simp),
    MvPowerSeries.pderiv_X_of_ne (by simp), pderiv_inl_inlPowerSeries]
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
  ring

/-- **Normal-variable partial differential** of `F(x, a, η)`:
`∂_{a_i} F = ∑_j η_j Φ_{j,i}(x) = (Φ(x)ᵀ η)_i`. -/
theorem pderiv_normal_additiveNormalPotential {p q : ℕ} (f : MvPowerSeries σ K)
    (Φ : Matrix (Fin q) (Fin p) (MvPowerSeries σ K)) (i₀ : Fin p) :
    MvPowerSeries.pderiv (Sum.inr (Sum.inl i₀) : σ ⊕ Fin p ⊕ Fin q)
        (additiveNormalPotential f Φ) =
      ∑ j : Fin q, MvPowerSeries.X (Sum.inr (Sum.inr j)) * inlPowerSeries (Φ j i₀) := by
  classical
  rw [additiveNormalPotential_def, map_add, pderiv_inr_inlPowerSeries, zero_add, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  have hinner : ∀ i : Fin p,
      MvPowerSeries.pderiv (Sum.inr (Sum.inl i₀) : σ ⊕ Fin p ⊕ Fin q)
        (MvPowerSeries.X (Sum.inr (Sum.inr j)) * inlPowerSeries (Φ j i) *
          MvPowerSeries.X (Sum.inr (Sum.inl i))) =
      if i = i₀ then MvPowerSeries.X (Sum.inr (Sum.inr j)) * inlPowerSeries (Φ j i) else 0 := by
    intro i
    rw [Derivation.leibniz, Derivation.leibniz, pderiv_inr_inlPowerSeries,
      MvPowerSeries.pderiv_X_of_ne (by simp : (Sum.inr (Sum.inr j) : σ ⊕ Fin p ⊕ Fin q) ≠ _)]
    by_cases hi : i = i₀
    · subst hi; rw [MvPowerSeries.pderiv_X_self]; simp [smul_eq_mul]
    · have hne : (Sum.inr (Sum.inl i) : σ ⊕ Fin p ⊕ Fin q) ≠ Sum.inr (Sum.inl i₀) :=
        fun h ↦ hi (Sum.inl.inj (Sum.inr.inj h))
      rw [MvPowerSeries.pderiv_X_of_ne hne]; simp [hi]
  simp [hinner]

/-- **Dual-variable partial differential** of `F(x, a, η)`:
`∂_{η_j} F = ∑_i Φ_{j,i}(x) a_i = (Φ(x) a)_j`. -/
theorem pderiv_dual_additiveNormalPotential {p q : ℕ} (f : MvPowerSeries σ K)
    (Φ : Matrix (Fin q) (Fin p) (MvPowerSeries σ K)) (j₀ : Fin q) :
    MvPowerSeries.pderiv (Sum.inr (Sum.inr j₀) : σ ⊕ Fin p ⊕ Fin q)
        (additiveNormalPotential f Φ) =
      ∑ i : Fin p, inlPowerSeries (Φ j₀ i) * MvPowerSeries.X (Sum.inr (Sum.inl i)) := by
  classical
  rw [additiveNormalPotential_def, map_add, pderiv_inr_inlPowerSeries, zero_add, map_sum]
  have houter : ∀ j : Fin q,
      MvPowerSeries.pderiv (Sum.inr (Sum.inr j₀) : σ ⊕ Fin p ⊕ Fin q)
        (∑ i : Fin p, MvPowerSeries.X (Sum.inr (Sum.inr j)) * inlPowerSeries (Φ j i) *
          MvPowerSeries.X (Sum.inr (Sum.inl i))) =
      if j = j₀ then
        ∑ i : Fin p, inlPowerSeries (Φ j i) * MvPowerSeries.X (Sum.inr (Sum.inl i))
      else 0 := by
    intro j
    rw [map_sum]
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Derivation.leibniz, Derivation.leibniz, MvPowerSeries.pderiv_X_self,
        pderiv_inr_inlPowerSeries,
        MvPowerSeries.pderiv_X_of_ne (by simp : (Sum.inr (Sum.inl i) : σ ⊕ Fin p ⊕ Fin q) ≠ _)]
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add]; ring
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (Sum.inr (Sum.inr j) : σ ⊕ Fin p ⊕ Fin q) ≠ Sum.inr (Sum.inr j₀) := by
        intro h; exact hj (Sum.inr.inj (Sum.inr.inj h))
      rw [Derivation.leibniz, Derivation.leibniz, MvPowerSeries.pderiv_X_of_ne hne,
        pderiv_inr_inlPowerSeries,
        MvPowerSeries.pderiv_X_of_ne (by simp : (Sum.inr (Sum.inl i) : σ ⊕ Fin p ⊕ Fin q) ≠ _)]
      simp
  simp [houter]

/-- The **Koszul differential** `ι_{dF}` on the exterior algebra over
`S = MvPowerSeries (σ ⊕ Fin p ⊕ Fin q) K` associated to `F = additiveNormalPotential f Φ`. -/
noncomputable def additiveNormalKoszulDiff [Fintype σ] {p q : ℕ} (f : MvPowerSeries σ K)
    (Φ : Matrix (Fin q) (Fin p) (MvPowerSeries σ K)) :
    _root_.ExteriorAlgebra (MvPowerSeries (σ ⊕ Fin p ⊕ Fin q) K)
      ((σ ⊕ Fin p ⊕ Fin q) → MvPowerSeries (σ ⊕ Fin p ⊕ Fin q) K) →ₗ[
        MvPowerSeries (σ ⊕ Fin p ⊕ Fin q) K]
    _root_.ExteriorAlgebra (MvPowerSeries (σ ⊕ Fin p ⊕ Fin q) K)
      ((σ ⊕ Fin p ⊕ Fin q) → MvPowerSeries (σ ⊕ Fin p ⊕ Fin q) K) :=
  CliffordAlgebra.contractLeft (Q := 0)
    (Fintype.linearCombination (MvPowerSeries (σ ⊕ Fin p ⊕ Fin q) K)
      (fun v ↦ MvPowerSeries.pderiv v (additiveNormalPotential f Φ)))

/-- The Koszul differential `ι_{dF}` of `additiveNormalPotential` squares to zero. -/
@[simp, grind =]
theorem additiveNormalKoszulDiff_sq_zero [Fintype σ] {p q : ℕ} (f : MvPowerSeries σ K)
    (Φ : Matrix (Fin q) (Fin p) (MvPowerSeries σ K)) (x) :
    additiveNormalKoszulDiff f Φ (additiveNormalKoszulDiff f Φ x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ x

end AdditiveNormalPotential

/-! ### 4. Quadratic elimination over `MvPowerSeries` and Koszul Euler contraction -/

section QuadraticElimination

variable {K σ : Type*} [CommRing K]

/-- **Formal matrix determinant unit criterion**: if
`M : Matrix (Fin r) (Fin r) (MvPowerSeries σ K)` has invertible constant-term matrix, then
`M.det` is a unit. -/
theorem isUnit_det_mvPowerSeries_of_isUnit_constantCoeff {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (MvPowerSeries σ K))
    (h0 : IsUnit (M.map MvPowerSeries.constantCoeff).det) :
    IsUnit M.det := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]; rwa [RingHom.map_det]

/-- **Formal matrix invertibility**: if `M : Matrix (Fin r) (Fin r) (MvPowerSeries σ K)` has
invertible constant-term matrix `M.map MvPowerSeries.constantCoeff`, then `M` is a unit. -/
theorem isUnit_matrix_mvPowerSeries_of_isUnit_constantCoeff {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (MvPowerSeries σ K))
    (h0 : IsUnit (M.map MvPowerSeries.constantCoeff).det) :
    IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_det_mvPowerSeries_of_isUnit_constantCoeff M h0)

/-- **Quadratic elimination coordinate transformation**: for `M : Matrix (Fin r) (Fin r) S` with
`IsUnit M.det`, `z' = M *ᵥ z` is an `S`-linear equivalence `(Fin r → S) ≃ₗ[S] (Fin r → S)`. -/
noncomputable def quadraticCoordEquiv {S : Type*} [CommRing S] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) S) (hM : IsUnit M.det) :
    (Fin r → S) ≃ₗ[S] (Fin r → S) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin M) (Matrix.mulVecLin M⁻¹)
    (LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec, LinearMap.id_apply])
    (LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec, LinearMap.id_apply])

/-- Applying `quadraticCoordEquiv M hM` evaluates `M *ᵥ z`. -/
@[simp, grind =]
theorem quadraticCoordEquiv_apply {S : Type*} [CommRing S] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) S) (hM : IsUnit M.det) (z : Fin r → S) :
    quadraticCoordEquiv M hM z = M *ᵥ z := rfl

/-- Under `z' = quadraticCoordEquiv M hM z`, `f + λ ⬝ᵥ (M *ᵥ z) = f + λ ⬝ᵥ z'`. -/
theorem quadraticElimination_pairing {S : Type*} [CommRing S] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) S) (hM : IsUnit M.det) (f : S) (lam z : Fin r → S) :
    f + lam ⬝ᵥ (M *ᵥ z) = f + lam ⬝ᵥ quadraticCoordEquiv M hM z := rfl

end QuadraticElimination

section AcyclicKoszulEuler

variable {K : Type*} [CommRing K]

/-- Index type for the acyclic quadratic Koszul variables: `Sum.inl i` indexes `(z'_i, β_i)` and
`Sum.inr i` indexes `(λ_i, α_i)`, for `i : Fin r`. -/
abbrev QuadraticVar (r : ℕ) := Fin r ⊕ Fin r

variable (K) in
/-- Carrier of the acyclic polynomial Koszul algebra `Q = K[z', λ] ⊗_K ⋀(K^{2r})`. -/
abbrev QuadraticKoszulAlgebra (r : ℕ) :=
  MvPolynomial (QuadraticVar r) K ⊗[K] _root_.ExteriorAlgebra K (QuadraticVar r → K)

variable (K) in
/-- Standard basis of `QuadraticVar r → K` used for the exterior generators `β_i, α_i`. -/
noncomputable def quadraticStdBasis (r : ℕ) :
    Module.Basis (QuadraticVar r) K (QuadraticVar r → K) :=
  Pi.basisFun K (QuadraticVar r)

variable (K) in
/-- The **Koszul differential** `d_Q` on `QuadraticKoszulAlgebra K r`, sending `β_i ↦ z'_i` and
`α_i ↦ λ_i`. -/
noncomputable def quadraticKoszulDiff (r : ℕ) :
    QuadraticKoszulAlgebra K r →ₗ[K] QuadraticKoszulAlgebra K r :=
  ∑ u : QuadraticVar r,
    TensorProduct.map (LinearMap.mulLeft K (MvPolynomial.X u))
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
        ((quadraticStdBasis K r).coord u))

/-- Definitional formula for `quadraticKoszulDiff`. -/
theorem quadraticKoszulDiff_def (r : ℕ) :
    quadraticKoszulDiff K r =
      ∑ u : QuadraticVar r,
        TensorProduct.map (LinearMap.mulLeft K (MvPolynomial.X u))
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
            ((quadraticStdBasis K r).coord u)) := rfl

/-- Evaluation of `quadraticKoszulDiff` on a pure tensor `p ⊗ₜ ω`. -/
@[simp]
theorem quadraticKoszulDiff_tmul (r : ℕ) (p : MvPolynomial (QuadraticVar r) K)
    (ω : _root_.ExteriorAlgebra K (QuadraticVar r → K)) :
    quadraticKoszulDiff K r (p ⊗ₜ[K] ω) =
      ∑ u : QuadraticVar r,
        (MvPolynomial.X u * p) ⊗ₜ[K]
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
            ((quadraticStdBasis K r).coord u) ω := by
  simp [quadraticKoszulDiff_def]

variable (K) in
/-- The **odd Euler contraction homotopy** `H₀ = ∑_i (β_i ∂_{z'_i} + α_i ∂_{λ_i})` on
`QuadraticKoszulAlgebra K r`. -/
noncomputable def quadraticKoszulHomotopy (r : ℕ) :
    QuadraticKoszulAlgebra K r →ₗ[K] QuadraticKoszulAlgebra K r :=
  ∑ u : QuadraticVar r,
    TensorProduct.map (MvPolynomial.pderiv u).toLinearMap
      (LinearMap.mulLeft K (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u)))

/-- Definitional formula for `quadraticKoszulHomotopy`. -/
theorem quadraticKoszulHomotopy_def (r : ℕ) :
    quadraticKoszulHomotopy K r =
      ∑ u : QuadraticVar r,
        TensorProduct.map (MvPolynomial.pderiv u).toLinearMap
          (LinearMap.mulLeft K (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u))) := rfl

/-- Evaluation of `quadraticKoszulHomotopy` on a pure tensor `p ⊗ₜ ω`. -/
@[simp]
theorem quadraticKoszulHomotopy_tmul (r : ℕ) (p : MvPolynomial (QuadraticVar r) K)
    (ω : _root_.ExteriorAlgebra K (QuadraticVar r → K)) :
    quadraticKoszulHomotopy K r (p ⊗ₜ[K] ω) =
      ∑ u : QuadraticVar r,
        (MvPolynomial.pderiv u p) ⊗ₜ[K]
          (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u) * ω) := by
  simp [quadraticKoszulHomotopy_def]

/-- `quadraticKoszulDiff` sends `1 ⊗ β_i` to `z'_i ⊗ 1` and `1 ⊗ α_i` to `λ_i ⊗ 1`. -/
@[grind =]
theorem quadraticKoszulDiff_gen (r : ℕ) (u : QuadraticVar r) :
    quadraticKoszulDiff K r ((1 : MvPolynomial (QuadraticVar r) K) ⊗ₜ[K]
      _root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u)) =
      MvPolynomial.X u ⊗ₜ[K] (1 : _root_.ExteriorAlgebra K (QuadraticVar r → K)) := by
  rw [quadraticKoszulDiff_tmul]
  have hterm : ∀ v : QuadraticVar r,
      (MvPolynomial.X v * (1 : MvPolynomial (QuadraticVar r) K)) ⊗ₜ[K]
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
          ((quadraticStdBasis K r).coord v) (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u)) =
      if v = u then MvPolynomial.X u ⊗ₜ[K] (1 : _root_.ExteriorAlgebra K (QuadraticVar r → K))
      else 0 := by
    intro v
    rw [mul_one, CliffordAlgebra.contractLeft_ι, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases hvu : u = v
    · subst hvu; simp
    · simp [hvu, Ne.symm hvu]
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
  simp

/-- `quadraticKoszulDiff` squares to zero (`d_Q ∘ d_Q = 0`). -/
@[simp, grind =]
theorem quadraticKoszulDiff_sq_zero (r : ℕ) (x : QuadraticKoszulAlgebra K r) :
    quadraticKoszulDiff K r (quadraticKoszulDiff K r x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul p ω =>
  rw [quadraticKoszulDiff_tmul, map_sum]
  simp only [quadraticKoszulDiff_tmul]
  have hanti : ∀ u v : QuadraticVar r,
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
        ((quadraticStdBasis K r).coord v)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
          ((quadraticStdBasis K r).coord u) ω) +
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
        ((quadraticStdBasis K r).coord u)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
          ((quadraticStdBasis K r).coord v) ω) = 0 := by
    intro u v
    have hsq := CliffordAlgebra.contractLeft_contractLeft
      (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
      ((quadraticStdBasis K r).coord u + (quadraticStdBasis K r).coord v) ω
    simp only [map_add, LinearMap.add_apply, CliffordAlgebra.contractLeft_contractLeft,
      zero_add, add_zero] at hsq
    exact hsq
  let F : QuadraticVar r → QuadraticVar r → QuadraticKoszulAlgebra K r := fun u v ↦
    (MvPolynomial.X v * (MvPolynomial.X u * p)) ⊗ₜ[K]
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
        ((quadraticStdBasis K r).coord v)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
          ((quadraticStdBasis K r).coord u) ω)
  change ∑ u, ∑ v, F u v = 0
  have hdiag : ∀ u, F u u = 0 := fun u ↦ by simp [F, CliffordAlgebra.contractLeft_contractLeft]
  have hskew : ∀ u v, F u v + F v u = 0 := fun u v ↦ by
    simp only [F]
    have hmul : MvPolynomial.X v * (MvPolynomial.X u * p) =
        MvPolynomial.X u * (MvPolynomial.X v * p) := by ring
    rw [hmul, ← TensorProduct.tmul_add, hanti u v, TensorProduct.tmul_zero]
  let e := Fintype.equivFin (QuadraticVar r)
  have hpair : ∑ u : QuadraticVar r, ∑ v : QuadraticVar r, F u v =
      ∑ u : QuadraticVar r, ∑ v ∈ Finset.univ.filter (fun v ↦ e u < e v), (F u v + F v u) := by
    have hsplit : ∀ u : QuadraticVar r,
        ∑ v : QuadraticVar r, F u v =
          (∑ v ∈ Finset.univ.filter (fun v ↦ e u < e v), F u v) +
          (∑ v ∈ Finset.univ.filter (fun v ↦ e v < e u), F u v) := by
      intro u
      have h1 : Finset.univ = (Finset.univ.filter (fun v ↦ e u < e v)) ∪
          (Finset.univ.filter (fun v ↦ e v < e u)) ∪ {u} := by
        ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          Finset.mem_singleton, true_and, true_iff]
        rcases lt_trichotomy (e u) (e v) with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (e.injective h.symm)
        · exact Or.inl (Or.inr h)
      have hd1 : Disjoint (Finset.univ.filter (fun v ↦ e u < e v))
          (Finset.univ.filter (fun v ↦ e v < e u)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
      have hd2 : Disjoint ((Finset.univ.filter (fun v ↦ e u < e v)) ∪
          (Finset.univ.filter (fun v ↦ e v < e u))) {u} := by
        rw [Finset.disjoint_singleton_right]; simp
      conv_lhs => rw [h1]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, hdiag u, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_sigma', Finset.sum_sigma']
    exact Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ by simpa using hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩) (fun _ _ ↦ rfl)
  rw [hpair]; exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ hskew u v

/-- **Euler-weight anticommutator identity (`[d_Q, H₀] = deg_{z', λ, α, β}`)**: on every monomial
`p ⊗ ω` where `p = MvPolynomial.monomial m c` has polynomial degree `m.sum (fun _ k ↦ k)` and
`ω = (quadraticStdBasis K r).ExteriorAlgebra s` has exterior degree `s.card`,
`(d_Q ∘ H₀ + H₀ ∘ d_Q)(p ⊗ ω) = (m.sum (fun _ k ↦ k) + s.card) • (p ⊗ ω)`. -/
theorem quadraticKoszul_anticommutator_monomial (r : ℕ) [LinearOrder (QuadraticVar r)]
    (m : QuadraticVar r →₀ ℕ) (c : K) (s : Finset (QuadraticVar r)) :
    let ω := (quadraticStdBasis K r).ExteriorAlgebra s
    quadraticKoszulDiff K r (quadraticKoszulHomotopy K r (MvPolynomial.monomial m c ⊗ₜ[K] ω)) +
      quadraticKoszulHomotopy K r (quadraticKoszulDiff K r (MvPolynomial.monomial m c ⊗ₜ[K] ω)) =
      (m.sum (fun _ k ↦ k) + s.card) • (MvPolynomial.monomial m c ⊗ₜ[K] ω) := by
  classical
  intro ω
  simp only [quadraticKoszulHomotopy_tmul, quadraticKoszulDiff_tmul, map_sum]
  rw [Finset.sum_comm (f := fun v u ↦
    MvPolynomial.pderiv u (MvPolynomial.X v * MvPolynomial.monomial m c) ⊗ₜ[K]
      (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u) *
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
          ((quadraticStdBasis K r).coord v) ω))]
  have hcombine :
      (∑ u : QuadraticVar r, ∑ v : QuadraticVar r,
        (MvPolynomial.X v * MvPolynomial.pderiv u (MvPolynomial.monomial m c)) ⊗ₜ[K]
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
            ((quadraticStdBasis K r).coord v)
            (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u) * ω)) +
      (∑ u : QuadraticVar r, ∑ v : QuadraticVar r,
        MvPolynomial.pderiv u (MvPolynomial.X v * MvPolynomial.monomial m c) ⊗ₜ[K]
          (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u) *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
              ((quadraticStdBasis K r).coord v) ω)) =
      (∑ u : QuadraticVar r,
        (MvPolynomial.X u * MvPolynomial.pderiv u (MvPolynomial.monomial m c)) ⊗ₜ[K] ω) +
      (∑ u : QuadraticVar r,
        MvPolynomial.monomial m c ⊗ₜ[K]
          (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u) *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
              ((quadraticStdBasis K r).coord u) ω)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ v : QuadraticVar r,
        (MvPolynomial.X v * MvPolynomial.pderiv u (MvPolynomial.monomial m c)) ⊗ₜ[K]
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
            ((quadraticStdBasis K r).coord v)
            (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u) * ω) +
        MvPolynomial.pderiv u (MvPolynomial.X v * MvPolynomial.monomial m c) ⊗ₜ[K]
          (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u) *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
              ((quadraticStdBasis K r).coord v) ω) =
        if v = u then
          (MvPolynomial.X u * MvPolynomial.pderiv u (MvPolynomial.monomial m c)) ⊗ₜ[K] ω +
          MvPolynomial.monomial m c ⊗ₜ[K]
            (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u) *
              CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
                ((quadraticStdBasis K r).coord u) ω)
        else 0 := by
      intro v
      have hcar :
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
            ((quadraticStdBasis K r).coord v)
            (_root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u) * ω) =
          (if u = v then (1 : K) else 0) • ω -
            _root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u) *
              CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
                ((quadraticStdBasis K r).coord v) ω := by
        have hmul := CliffordAlgebra.contractLeft_ι_mul
          (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
          ((quadraticStdBasis K r).coord v) (quadraticStdBasis K r u) ω
        have hcoord : (quadraticStdBasis K r).coord v (quadraticStdBasis K r u) =
            if u = v then 1 else 0 := by
          rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        rwa [hcoord] at hmul
      have hpderiv_prod :
          MvPolynomial.pderiv u (MvPolynomial.X v * MvPolynomial.monomial m c) =
          (if v = u then MvPolynomial.monomial m c else 0) +
            MvPolynomial.X v * MvPolynomial.pderiv u (MvPolynomial.monomial m c) := by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
        by_cases hvu : v = u
        · subst hvu; simp
        · simp [hvu]
      rw [hcar, hpderiv_prod]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte, one_smul, TensorProduct.tmul_sub, TensorProduct.add_tmul]; abel
      · have huv : u ≠ v := Ne.symm hvu
        simp only [huv, hvu, ↓reduceIte, zero_smul, zero_sub, zero_add, TensorProduct.tmul_neg]
        abel
    rw [Finset.sum_congr rfl fun v _ ↦ hinner v]
    simp
  rw [hcombine]
  have heuler_poly :
      ∑ u : QuadraticVar r,
        (MvPolynomial.X u * MvPolynomial.pderiv u (MvPolynomial.monomial m c)) =
      (m.sum (fun _ k ↦ k)) • MvPolynomial.monomial m c := by
    have hterm : ∀ u : QuadraticVar r,
        MvPolynomial.X u * MvPolynomial.pderiv u (MvPolynomial.monomial m c) =
          (m u) • MvPolynomial.monomial m c := by
      intro u
      rw [MvPolynomial.pderiv_monomial]
      by_cases hmu : m u = 0
      · simp [hmu]
      · have hexp : Finsupp.single u 1 + (m - Finsupp.single u 1) = m := by
          ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hv : u = v
          · subst hv; simp; omega
          · simp [hv]
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, hexp, one_mul,
          mul_comm c _, ← nsmul_eq_mul, ← map_nsmul]
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have heuler_ext :
      ∑ u : QuadraticVar r,
        _root_.ExteriorAlgebra.ι K (quadraticStdBasis K r u) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (QuadraticVar r → K)))
            ((quadraticStdBasis K r).coord u) ω =
      s.card • ω := by
    simp only [ω, TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const]
  rw [← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum, heuler_poly, heuler_ext,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]

end AcyclicKoszulEuler

/-! ### 5. Hyperbolic Hermitian splitting -/

section HyperbolicHermitian

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The **complex hyperbolic bilinear form** on `StrongDual ℂ W × W`:
`Q((λ, w), (λ', w')) = λ(w') + λ'(w)`. -/
def hyperbolicForm (x y : StrongDual ℂ W × W) : ℂ := x.1 y.2 + y.1 x.2

/-- Definitional formula for `hyperbolicForm`. -/
theorem hyperbolicForm_def (x y : StrongDual ℂ W × W) :
    hyperbolicForm x y = x.1 y.2 + y.1 x.2 := rfl

/-- `hyperbolicForm` is symmetric. -/
theorem hyperbolicForm_symm (x y : StrongDual ℂ W × W) :
    hyperbolicForm x y = hyperbolicForm y x := by
  rw [hyperbolicForm_def, hyperbolicForm_def, add_comm]

/-- `hyperbolicForm` is additive in its first argument. -/
theorem hyperbolicForm_add_left (x₁ x₂ y : StrongDual ℂ W × W) :
    hyperbolicForm (x₁ + x₂) y = hyperbolicForm x₁ y + hyperbolicForm x₂ y := by
  simp only [hyperbolicForm_def, Prod.fst_add, Prod.snd_add, add_apply, map_add]; ring

/-- `hyperbolicForm` is additive in its second argument. -/
theorem hyperbolicForm_add_right (x y₁ y₂ : StrongDual ℂ W × W) :
    hyperbolicForm x (y₁ + y₂) = hyperbolicForm x y₁ + hyperbolicForm x y₂ := by
  rw [hyperbolicForm_symm, hyperbolicForm_add_left, hyperbolicForm_symm y₁, hyperbolicForm_symm y₂]

/-- Real negative-definite vector `(-J w, w) ∈ StrongDual ℂ W × W`, where
`J = InnerProductSpace.toDualMap ℂ W` sends `w ↦ (z ↦ ⟪w, z⟫_ℂ)`. -/
noncomputable def hyperbolicNegVec (w : W) : StrongDual ℂ W × W :=
  (-(InnerProductSpace.toDualMap ℂ W w), w)

/-- Real positive-definite vector `(J w, w) ∈ StrongDual ℂ W × W`. -/
noncomputable def hyperbolicPosVec (w : W) : StrongDual ℂ W × W :=
  (InnerProductSpace.toDualMap ℂ W w, w)

variable (W) in
/-- The real negative-definite subspace `E⁻_ℝ = {(-J w, w) : w ∈ W}`. -/
noncomputable def hyperbolicNegSubspace : Submodule ℝ (StrongDual ℂ W × W) where
  carrier := Set.range hyperbolicNegVec
  add_mem' := by
    rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
    refine ⟨w₁ + w₂, Prod.ext ?_ rfl⟩
    simp only [hyperbolicNegVec, map_add, Prod.fst_add]; abel
  zero_mem' := ⟨0, by simp [hyperbolicNegVec]⟩
  smul_mem' := by
    rintro c _ ⟨w, rfl⟩
    refine ⟨c • w, Prod.ext ?_ rfl⟩
    ext z
    simp only [hyperbolicNegVec, Prod.smul_fst, smul_apply, neg_apply,
      InnerProductSpace.toDualMap_apply_apply, Complex.real_smul, inner_smul_left_eq_smul, mul_neg]

variable (W) in
/-- The real positive-definite subspace `E⁺_ℝ = {(J w, w) : w ∈ W}`. -/
noncomputable def hyperbolicPosSubspace : Submodule ℝ (StrongDual ℂ W × W) where
  carrier := Set.range hyperbolicPosVec
  add_mem' := by
    rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
    refine ⟨w₁ + w₂, Prod.ext ?_ rfl⟩
    simp [hyperbolicPosVec, map_add]
  zero_mem' := ⟨0, by simp [hyperbolicPosVec]⟩
  smul_mem' := by
    rintro c _ ⟨w, rfl⟩
    refine ⟨c • w, Prod.ext ?_ rfl⟩
    ext z
    simp only [hyperbolicPosVec, Prod.smul_fst, smul_apply,
      InnerProductSpace.toDualMap_apply_apply, Complex.real_smul, inner_smul_left_eq_smul]

/-- **Hyperbolic form on `E⁻_ℝ`**: `Q((-J w, w), (-J z, z)) = -2 Re ⟪w, z⟫`. -/
theorem hyperbolicForm_neg_apply (w z : W) :
    hyperbolicForm (hyperbolicNegVec w) (hyperbolicNegVec z) =
      ((-2 * RCLike.re (⟪w, z⟫_ℂ) : ℝ) : ℂ) := by
  rw [hyperbolicForm_def, hyperbolicNegVec, hyperbolicNegVec]
  simp only [neg_apply, InnerProductSpace.toDualMap_apply_apply]
  have hconj : ⟪z, w⟫_ℂ = starRingEnd ℂ ⟪w, z⟫_ℂ := (inner_conj_symm z w).symm
  rw [hconj]
  have hadd := Complex.add_conj ⟪w, z⟫_ℂ
  rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, RCLike.re_to_complex]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hadd
  linear_combination -hadd

/-- **Hyperbolic form on `E⁺_ℝ`**: `Q((J w, w), (J z, z)) = 2 Re ⟪w, z⟫`. -/
theorem hyperbolicForm_pos_apply (w z : W) :
    hyperbolicForm (hyperbolicPosVec w) (hyperbolicPosVec z) =
      ((2 * RCLike.re (⟪w, z⟫_ℂ) : ℝ) : ℂ) := by
  rw [hyperbolicForm_def, hyperbolicPosVec, hyperbolicPosVec]
  simp only [InnerProductSpace.toDualMap_apply_apply]
  have hconj : ⟪z, w⟫_ℂ = starRingEnd ℂ ⟪w, z⟫_ℂ := (inner_conj_symm z w).symm
  rw [hconj, Complex.add_conj]; simp [Complex.ofReal_mul]

/-- **Diagonal value on `E⁻_ℝ`**: `Q((-J w, w), (-J w, w)) = -2 ‖w‖²`. -/
theorem hyperbolicForm_neg_diag (w : W) :
    hyperbolicForm (hyperbolicNegVec w) (hyperbolicNegVec w) = ((-2 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [hyperbolicForm_neg_apply, inner_self_eq_norm_sq]

/-- **Diagonal value on `E⁺_ℝ`**: `Q((J w, w), (J w, w)) = 2 ‖w‖²`. -/
theorem hyperbolicForm_pos_diag (w : W) :
    hyperbolicForm (hyperbolicPosVec w) (hyperbolicPosVec w) = ((2 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [hyperbolicForm_pos_apply, inner_self_eq_norm_sq]

/-- `E⁻_ℝ` is **negative definite** for `Re Q`. -/
theorem re_hyperbolicForm_neg_lt_zero {w : W} (hw : w ≠ 0) :
    (hyperbolicForm (hyperbolicNegVec w) (hyperbolicNegVec w)).re < 0 := by
  rw [hyperbolicForm_neg_diag, Complex.ofReal_re]
  have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw); linarith

/-- `E⁺_ℝ` is **positive definite** for `Re Q`. -/
theorem re_hyperbolicForm_pos_pos {w : W} (hw : w ≠ 0) :
    0 < (hyperbolicForm (hyperbolicPosVec w) (hyperbolicPosVec w)).re := by
  rw [hyperbolicForm_pos_diag, Complex.ofReal_re]
  have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw); linarith

/-- `E⁻_ℝ` is **isotropic** for `Im Q`. -/
@[simp, grind =]
theorem im_hyperbolicForm_neg_eq_zero (w z : W) :
    (hyperbolicForm (hyperbolicNegVec w) (hyperbolicNegVec z)).im = 0 := by
  rw [hyperbolicForm_neg_apply, Complex.ofReal_im]

/-- `E⁺_ℝ` is **isotropic** for `Im Q`. -/
@[simp, grind =]
theorem im_hyperbolicForm_pos_eq_zero (w z : W) :
    (hyperbolicForm (hyperbolicPosVec w) (hyperbolicPosVec z)).im = 0 := by
  rw [hyperbolicForm_pos_apply, Complex.ofReal_im]

/-- **Cross pairing**: `Q((-J w, w), (J z, z)) = ⟪z, w⟫ - ⟪w, z⟫`. -/
theorem hyperbolicForm_neg_pos (w z : W) :
    hyperbolicForm (hyperbolicNegVec w) (hyperbolicPosVec z) = ⟪z, w⟫_ℂ - ⟪w, z⟫_ℂ := by
  rw [hyperbolicForm_def, hyperbolicNegVec, hyperbolicPosVec]
  simp only [neg_apply, InnerProductSpace.toDualMap_apply_apply]; ring

/-- Imaginary cross pairing `Im Q((-J w, w), (J z, z)) = -2 Im ⟪w, z⟫`. -/
theorem im_hyperbolicForm_neg_pos (w z : W) :
    (hyperbolicForm (hyperbolicNegVec w) (hyperbolicPosVec z)).im = -2 * (⟪w, z⟫_ℂ).im := by
  rw [hyperbolicForm_neg_pos, Complex.sub_im]
  have hconj : (⟪z, w⟫_ℂ).im = -(⟪w, z⟫_ℂ).im := by
    have h := congrArg Complex.im (inner_conj_symm z w)
    rw [Complex.conj_im] at h; exact h.symm
  linarith

/-- Nondegeneracy of the imaginary cross pairing: pairing `(-J w, w)` with `(J (i w), i w)` gives
`-2 ‖w‖² ≠ 0` whenever `w ≠ 0`. -/
theorem im_hyperbolicForm_neg_pos_I_ne_zero {w : W} (hw : w ≠ 0) :
    (hyperbolicForm (hyperbolicNegVec w) (hyperbolicPosVec (Complex.I • w))).im ≠ 0 := by
  rw [im_hyperbolicForm_neg_pos, inner_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  have hre : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hre]
  have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw); linarith

/-- **Unitary coordinate evaluation on basis vectors**: for an orthonormal basis `b` of `W`,
`Im Q((-J v, v), (J (b j), b j)) = 2 Im ⟪b j, v⟫`. -/
theorem hyperbolicForm_unitary_eval_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ W) (v : W) (j : ι) :
    (hyperbolicForm (hyperbolicNegVec v) (hyperbolicPosVec (b j))).im =
      2 * (⟪b j, v⟫_ℂ).im := by
  rw [im_hyperbolicForm_neg_pos]
  have hconj : (⟪v, b j⟫_ℂ).im = -(⟪b j, v⟫_ℂ).im := by
    have h := congrArg Complex.im (inner_conj_symm v (b j))
    rw [Complex.conj_im] at h; exact h.symm
  linarith

/-- **Unitary coordinate evaluation on `i · b_j`**: for an orthonormal basis `b` of `W`,
`Im Q((-J v, v), (J (i b_j), i b_j)) = -2 Re ⟪b j, v⟫`. -/
theorem hyperbolicForm_unitary_eval_I_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ W) (v : W) (j : ι) :
    (hyperbolicForm (hyperbolicNegVec v) (hyperbolicPosVec (Complex.I • b j))).im =
      -2 * (⟪b j, v⟫_ℂ).re := by
  rw [im_hyperbolicForm_neg_pos, inner_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  have hconj : (⟪v, b j⟫_ℂ).re = (⟪b j, v⟫_ℂ).re := by
    have h := congrArg Complex.re (inner_conj_symm v (b j))
    rw [Complex.conj_re] at h; exact h.symm
  linarith

end HyperbolicHermitian

section HyperbolicSplitComplete

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Positive component vector `v₊ = (1/2) (s + J⁻¹ K)` in the splitting of `σ = (K, s)`. -/
noncomputable def hyperbolicVecPos (σ : StrongDual ℂ W × W) : W :=
  (2 : ℂ)⁻¹ • (σ.2 + (InnerProductSpace.toDual ℂ W).symm σ.1)

/-- Negative component vector `v₋ = (1/2) (s - J⁻¹ K)` in the splitting of `σ = (K, s)`. -/
noncomputable def hyperbolicVecNeg (σ : StrongDual ℂ W × W) : W :=
  (2 : ℂ)⁻¹ • (σ.2 - (InnerProductSpace.toDual ℂ W).symm σ.1)

/-- Positive summand `σ₊ = (J v₊, v₊) ∈ E⁺_ℝ` in the hyperbolic Hermitian splitting of `σ`. -/
noncomputable def hyperbolicSplitPos (σ : StrongDual ℂ W × W) : StrongDual ℂ W × W :=
  hyperbolicPosVec (hyperbolicVecPos σ)

/-- Negative summand `σ₋ = (-J v₋, v₋) ∈ E⁻_ℝ` in the hyperbolic Hermitian splitting of `σ`. -/
noncomputable def hyperbolicSplitNeg (σ : StrongDual ℂ W × W) : StrongDual ℂ W × W :=
  hyperbolicNegVec (hyperbolicVecNeg σ)

/-- **Direct-sum decomposition**: `σ₋ + σ₊ = σ` for every `σ ∈ StrongDual ℂ W × W`. -/
theorem hyperbolicSplit_add (σ : StrongDual ℂ W × W) :
    hyperbolicSplitNeg σ + hyperbolicSplitPos σ = σ := by
  apply Prod.ext
  · ext z
    simp only [hyperbolicSplitNeg, hyperbolicSplitPos, hyperbolicNegVec, hyperbolicPosVec,
      hyperbolicVecNeg, hyperbolicVecPos, Prod.fst_add, add_apply, neg_apply,
      InnerProductSpace.toDualMap_apply_apply, inner_smul_left, inner_sub_left, inner_add_left]
    have hinv : ⟪(InnerProductSpace.toDual ℂ W).symm σ.1, z⟫_ℂ = σ.1 z :=
      InnerProductSpace.toDual_symm_apply
    rw [hinv, map_inv₀, map_ofNat]; ring
  · simp only [hyperbolicSplitNeg, hyperbolicSplitPos, hyperbolicNegVec, hyperbolicPosVec,
      hyperbolicVecNeg, hyperbolicVecPos, Prod.snd_add, ← smul_add]
    have hsum : (σ.2 - (InnerProductSpace.toDual ℂ W).symm σ.1) +
        (σ.2 + (InnerProductSpace.toDual ℂ W).symm σ.1) = (2 : ℂ) • σ.2 := by
      rw [two_smul]; abel
    rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

/-- **Imaginary-part decomposition**: `Im Q(σ, σ) = 2 Im Q(σ₋, σ₊)`. -/
theorem im_hyperbolicForm_self_eq_two_im_split (σ : StrongDual ℂ W × W) :
    (hyperbolicForm σ σ).im =
      2 * (hyperbolicForm (hyperbolicSplitNeg σ) (hyperbolicSplitPos σ)).im := by
  have h1 : hyperbolicForm σ σ =
      hyperbolicForm (hyperbolicSplitNeg σ + hyperbolicSplitPos σ)
        (hyperbolicSplitNeg σ + hyperbolicSplitPos σ) := by rw [hyperbolicSplit_add]
  rw [h1, hyperbolicForm_add_left, hyperbolicForm_add_right, hyperbolicForm_add_right,
    hyperbolicForm_symm (hyperbolicSplitPos σ) (hyperbolicSplitNeg σ)]
  simp only [Complex.add_im, hyperbolicSplitNeg, hyperbolicSplitPos,
    im_hyperbolicForm_neg_eq_zero, im_hyperbolicForm_pos_eq_zero]
  ring

/-- **Closedness of the cosection**: `Im Q(σ₋, σ₊) = 0 ↔ Im (σ.1 σ.2) = 0`. -/
theorem im_hyperbolicForm_split_eq_zero_iff (σ : StrongDual ℂ W × W) :
    (hyperbolicForm (hyperbolicSplitNeg σ) (hyperbolicSplitPos σ)).im = 0 ↔
      (σ.1 σ.2).im = 0 := by
  have h := im_hyperbolicForm_self_eq_two_im_split σ
  have hself : (hyperbolicForm σ σ).im = 2 * (σ.1 σ.2).im := by
    rw [hyperbolicForm_def, Complex.add_im]; ring
  constructor <;> intro h0 <;> linarith

end HyperbolicSplitComplete

/-! ### 6. Nontrivial positive and negative separation witnesses -/

section SeparationWitnesses

/-- Positive witness for `IsCyclicLInf03`: on `Fin 4 → ℚ` graded by the four coordinates
`(0, 1, 2, 3)` with strict unit `u = Pi.single 0 1`, degree-`3` pairing
`B x y = x 0 * y 3 + x 3 * y 0 + x 1 * y 2 + x 2 * y 1`, and binary bracket
`ℓ 2 ![x, y] = Pi.single 2 (x 1 * y 1)` (all other `ℓ r = 0`), the structure satisfies
`IsCyclicLInf03`, has nonzero cubic potential `f(e₁) = 1 / 6`, and nonzero `MC_2(e₁)`. -/
theorem witness_cyclicLInf03_cubic :
    ∃ (𝒜 : ℤ → Submodule ℚ (Fin 4 → ℚ)) (u : Fin 4 → ℚ)
      (B : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) →ₗ[ℚ] ℚ)
      (ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id ℚ) (fun _ : Fin r ↦ Fin 4 → ℚ) (Fin 4 → ℚ)),
      IsCyclicLInf03 𝒜 u B ℓ ∧
        cyclicLInfPotential B ℓ 2 (Pi.single 1 1) = (6 : ℚ)⁻¹ ∧
        cyclicLInfMC ℓ 2 (Pi.single 1 1) ≠ 0 := by
  let piece (k : Fin 4) : Submodule ℚ (Fin 4 → ℚ) :=
    { carrier := {x | ∀ j : Fin 4, j ≠ k → x j = 0}
      add_mem' := fun hx hy j hj ↦ by rw [Pi.add_apply, hx j hj, hy j hj, add_zero]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ hx j hj ↦ by rw [Pi.smul_apply, hx j hj, smul_zero] }
  let 𝒜 : ℤ → Submodule ℚ (Fin 4 → ℚ) := fun p ↦
    if hp : 0 ≤ p ∧ p < 4 then piece ⟨p.toNat, by omega⟩ else ⊥
  let u : Fin 4 → ℚ := Pi.single 0 1
  let B : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) →ₗ[ℚ] ℚ :=
    LinearMap.mk₂ ℚ (fun x y ↦ x 0 * y 3 + x 3 * y 0 + x 1 * y 2 + x 2 * y 1)
      (fun x₁ x₂ y ↦ by simp only [Pi.add_apply]; ring)
      (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun x y₁ y₂ ↦ by simp only [Pi.add_apply]; ring)
      (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let ℓ₂ : (Fin 2 → Fin 4 → ℚ) →ₘₗ[ℚ] (Fin 4 → ℚ) :=
    { toFun := fun x ↦ Pi.single 2 (x 0 1 * x 1 1)
      map_update_add' := fun x i a b ↦ by
        fin_cases i <;> ext j <;> fin_cases j <;> simp [Pi.add_apply] <;> ring
      map_update_smul' := fun x i c a ↦ by
        fin_cases i <;> ext j <;> fin_cases j <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring }
  let ℓ : ∀ r : ℕ, (Fin r → Fin 4 → ℚ) →ₘₗ[ℚ] (Fin 4 → ℚ) := fun r ↦
    if hr : r = 2 then hr ▸ ℓ₂ else 0
  have hmem_piece : ∀ {p : ℤ} {x : Fin 4 → ℚ} (hp : 0 ≤ p ∧ p < 4),
      x ∈ 𝒜 p ↔ ∀ j : Fin 4, j ≠ ⟨p.toNat, by omega⟩ → x j = 0 := fun hp ↦ by
    simp [𝒜, hp, piece]
  have hcyc : IsCyclicLInf03 𝒜 u B ℓ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [𝒜]; split_ifs with h4 <;> [omega; rfl]
    · rw [hmem_piece (by omega)]; intro j hj; exact Pi.single_eq_of_ne hj 1
    · intro a ha
      rw [hmem_piece (by omega)] at ha
      refine ⟨a 0, ?_⟩
      ext j; fin_cases j <;> simp [u, Pi.smul_apply, ha]
    · intro p q x y hx hy hne
      by_cases hp : 0 ≤ p ∧ p < 4
      · by_cases hq : 0 ≤ q ∧ q < 4
        · rw [hmem_piece hp] at hx; rw [hmem_piece hq] at hy
          simp only [B, LinearMap.mk₂_apply]
          have hzero_pair : ∀ (a b : Fin 4), a.val + b.val = 3 → x a * y b = 0 := by
            intro a b hab
            by_cases hpa : p = a.val
            · rw [hy b (by intro h; have := congrArg Fin.val h; simp at this; omega), mul_zero]
            · rw [hx a (by intro h; apply hpa; have := congrArg Fin.val h; simp at this; omega),
                zero_mul]
          rw [hzero_pair 0 3 rfl, hzero_pair 3 0 rfl, hzero_pair 1 2 rfl, hzero_pair 2 1 rfl]; ring
        · simp [𝒜, hq] at hy; simp [hy]
      · simp [𝒜, hp] at hx; simp [hx]
    · intro z hz hB
      rw [hmem_piece (by omega)] at hz
      simp only [B, LinearMap.mk₂_apply, u, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
        Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0), mul_zero, mul_one, zero_add, add_zero]
        at hB
      ext j; fin_cases j <;> [exact hz 0 (by decide); exact hz 1 (by decide);
        exact hz 2 (by decide); exact hB]
    · intro w hw hB
      rw [hmem_piece (by omega)] at hw
      have h1 : (Pi.single 1 1 : Fin 4 → ℚ) ∈ 𝒜 1 := by
        rw [hmem_piece (by omega)]; intro j hj; exact Pi.single_eq_of_ne hj 1
      have hval := hB (Pi.single 1 1) h1
      simp only [B, LinearMap.mk₂_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
        Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
        Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1), mul_zero, mul_one, zero_add, add_zero]
        at hval
      ext j; fin_cases j <;> [exact hw 0 (by decide); exact hw 1 (by decide);
        exact hval; exact hw 3 (by decide)]
    · simp [ℓ]
    · intro r hr d x hx
      by_cases hr2 : r = 2
      · subst hr2
        simp only [ℓ, ↓reduceDIte, ℓ₂, Fin.sum_univ_two, Nat.cast_ofNat, sub_self, add_zero]
        by_cases h01 : d 0 = 1 ∧ d 1 = 1
        · rw [h01.1, h01.2]; rw [hmem_piece (by omega)]; intro j hj; exact Pi.single_eq_of_ne hj _
        · have hzero : x 0 1 * x 1 1 = 0 := by
            have hvan : ∀ k : Fin 2, d k ≠ 1 → x k 1 = 0 := by
              intro k hk
              by_cases h4 : 0 ≤ d k ∧ d k < 4
              · exact (hmem_piece h4).mp (hx k) 1
                  (by intro h; apply hk; have := congrArg Fin.val h; simp at this; omega)
              · have hk_mem := hx k; simp only [𝒜, h4, ↓reduceDIte, Submodule.mem_bot] at hk_mem
                rw [hk_mem]; rfl
            by_cases h0 : d 0 = 1
            · rw [hvan 1 (fun h ↦ h01 ⟨h0, h⟩), mul_zero]
            · rw [hvan 0 h0, zero_mul]
          change (Pi.single 2 (x 0 1 * x 1 1) : Fin 4 → ℚ) ∈ _
          rw [hzero, Pi.single_zero]; exact zero_mem _
      · simp [ℓ, hr2]
    · intro r hr x i hi
      by_cases hr2 : r = 2
      · subst hr2
        fin_cases i
        · have h0 : x 0 1 = 0 := (congrFun hi 1).trans (Pi.single_eq_of_ne (by decide) 1)
          change (Pi.single 2 (x 0 1 * x 1 1) : Fin 4 → ℚ) = 0; rw [h0, zero_mul, Pi.single_zero]
        · have h1 : x 1 1 = 0 := (congrFun hi 1).trans (Pi.single_eq_of_ne (by decide) 1)
          change (Pi.single 2 (x 0 1 * x 1 1) : Fin 4 → ℚ) = 0; rw [h1, mul_zero, Pi.single_zero]
      · simp [ℓ, hr2]
    · intro r hr x y i
      refine ⟨1, ?_⟩
      by_cases hr2 : r = 2
      · subst hr2
        fin_cases i <;> simp [ℓ, ℓ₂, B] <;> ring
      · simp [ℓ, hr2]
    · intro r hr x y _ _ i
      by_cases hr2 : r = 2
      · subst hr2
        fin_cases i <;> simp [ℓ, ℓ₂, B] <;> ring
      · simp [ℓ, hr2]
  refine ⟨𝒜, u, B, ℓ, hcyc, ?_, ?_⟩
  · simp [cyclicLInfPotential_def, ℓ, ℓ₂, B, Nat.factorial]; norm_num
  · intro h0
    have hval := congrFun h0 2
    simp [cyclicLInfMC_def, ℓ, ℓ₂, Nat.factorial] at hval

/-- Negative witness for `IsCyclicLInf03`: on any nontrivial ring `R` with trivial grading and
unit `u = 1`, the multiplication `ℓ 2 ![a, b] = a * b` fails strict unitality. -/
theorem not_isCyclicLInf03_nonunital (R : Type*) [CommRing R] [Nontrivial R]
    (B : R →ₗ[R] R →ₗ[R] R) :
    let ℓ : ∀ r : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin r ↦ R) R := fun r ↦
      if hr : r = 2 then
        hr ▸ { toFun := fun x ↦ x 0 * x 1
               map_update_add' := fun x i a b ↦ by fin_cases i <;> simp [add_mul, mul_add]
               map_update_smul' := fun x i c a ↦ by
                 fin_cases i <;> simp [mul_assoc, mul_left_comm] }
      else 0
    ¬ IsCyclicLInf03 (trivialGrading R R) (1 : R) B ℓ := by
  intro ℓ h
  have hu := h.strict_unital (r := 2) le_rfl (x := fun _ : Fin 2 ↦ (1 : R)) (i := 0) rfl
  simp [ℓ] at hu

/-- Positive witness for quadratic elimination over `MvPowerSeries`: for `M = [[1 + X 0]]` over
`MvPowerSeries (Fin 1) ℚ`, its constant-term matrix is `[[1]]`, hence `M` is invertible. -/
theorem witness_quadraticElimination_nontrivial :
    let M : Matrix (Fin 1) (Fin 1) (MvPowerSeries (Fin 1) ℚ) :=
      Matrix.of fun _ _ ↦ (1 : MvPowerSeries (Fin 1) ℚ) + MvPowerSeries.X 0
    IsUnit M ∧ M 0 0 ≠ 1 := by
  intro M
  refine ⟨isUnit_matrix_mvPowerSeries_of_isUnit_constantCoeff M ?_, ?_⟩
  · have hdet : (M.map MvPowerSeries.constantCoeff).det = (1 : ℚ) := by simp [M]
    rw [hdet]; exact isUnit_one
  · intro h1
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1)) h1
    simp [M] at hc

/-- Negative witness for formal matrix invertibility: for `M = [[X 0]]`, `M.det` is not a unit. -/
theorem not_isUnit_det_mvPowerSeries_zero_const :
    let M : Matrix (Fin 1) (Fin 1) (MvPowerSeries (Fin 1) ℚ) :=
      Matrix.of fun _ _ ↦ MvPowerSeries.X 0
    ¬ IsUnit M.det := by
  intro M h; rw [MvPowerSeries.isUnit_iff_constantCoeff, Matrix.det_fin_one] at h; simp [M] at h

/-- Positive witness for hyperbolic Hermitian splitting on `W = ℂ`. -/
theorem witness_hyperbolicHermitian_nontrivial :
    (hyperbolicForm (hyperbolicNegVec (1 : ℂ)) (hyperbolicNegVec (1 : ℂ))).re = -2 ∧
      (hyperbolicForm (hyperbolicPosVec (1 : ℂ)) (hyperbolicPosVec (1 : ℂ))).re = 2 ∧
      (hyperbolicForm (hyperbolicNegVec (1 : ℂ)) (hyperbolicNegVec (1 : ℂ))).im = 0 := by
  refine ⟨?_, ?_, im_hyperbolicForm_neg_eq_zero 1 1⟩
  · rw [hyperbolicForm_neg_diag, Complex.ofReal_re]; norm_num
  · rw [hyperbolicForm_pos_diag, Complex.ofReal_re]; norm_num

/-- Negative witness: `Re Q` fails to be positive semidefinite on `E⁻_ℝ` (`w = 1` gives `-2`). -/
theorem not_re_hyperbolicForm_neg_nonneg :
    ¬ ∀ w : ℂ, 0 ≤ (hyperbolicForm (hyperbolicNegVec w) (hyperbolicNegVec w)).re := by
  intro h; have := h 1; have := re_hyperbolicForm_neg_lt_zero (one_ne_zero : (1 : ℂ) ≠ 0); linarith

end SeparationWitnesses

end TauCeti
