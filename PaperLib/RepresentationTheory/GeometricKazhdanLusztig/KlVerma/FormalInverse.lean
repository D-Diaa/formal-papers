module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import TauCeti.RingTheory.MvPowerSeries.Derivative
public import TauCeti.RingTheory.MvPowerSeries.Order
public import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Formal Inverse Function Theorem, Linear Form Primality, and Reflection Invariants

This module develops four commutative-algebraic tools for multivariate formal power series
`MvPowerSeries σ K` over a field `K`:

1. **Linear changes of variables (`MvPowerSeries.linSubst`, `MvPowerSeries.linSubstAlgEquiv`)**:
   an invertible matrix `A : Matrix σ σ K` induces a `K`-algebra automorphism of
   `MvPowerSeries σ K` sending `X i ↦ ∑ j, C (A i j) * X j`.
2. **Multivariate Formal Inverse Function Theorem (`MvPowerSeries.formalInverseEquiv`)**:
   a family `g : σ → MvPowerSeries σ K` with vanishing constant terms and invertible linear-part
   Jacobian matrix `J i j = constantCoeff (pderiv j (g i))` induces a `K`-algebra automorphism
   `MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K` via substitution.
3. **Primality of nonzero linear forms (`MvPowerSeries.prime_X`, `MvPowerSeries.prime_linearForm`,
   `MvPowerSeries.prod_prime_pow_dvd`)**: every nonzero linear form `∑ i, C (c i) * X i` is a prime
   element of `MvPowerSeries σ K`, and divisibility by powers of pairwise non-associated primes
   combines into divisibility by their product in any integral domain.
4. **Single-coordinate sign-reflection invariants (`MvPowerSeries.negCoordEquiv`,
   `MvPowerSeries.evenCoordSubalgebra`, `MvPowerSeries.sqCoordAlgEquiv`)**: over a field with
   `(2 : K) ≠ 0`, the subalgebra fixed by `X i₀ ↦ -X i₀` is isomorphic to `MvPowerSeries σ K` via
   `X i₀ ↦ (X i₀)^2`, with exact Jacobian chain-rule factorization
   `det (∂(sqCoord (G i))/∂X_j) = (2 * X i₀) * sqCoord (det (∂G_i/∂X_j))`.
-/

public section

namespace MvPowerSeries

/-! ### 1. Linear Changes of Variables -/

section LinSubst

variable {σ K : Type*} [Fintype σ] [Field K]

/-- Linear substitution family `X i ↦ ∑ j, C (A i j) * X j` attached to a matrix `A`. -/
noncomputable def linSubst (A : Matrix σ σ K) (i : σ) : MvPowerSeries σ K :=
  ∑ j : σ, C (A i j) * X j

@[simp]
theorem constantCoeff_linSubst (A : Matrix σ σ K) (i : σ) :
    constantCoeff (linSubst A i) = 0 := by
  simp [linSubst]

theorem hasSubst_linSubst (A : Matrix σ σ K) : HasSubst (linSubst A) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_linSubst A)

@[simp]
theorem subst_linSubst_X (A : Matrix σ σ K) (i : σ) :
    subst (linSubst A) (X i : MvPowerSeries σ K) = linSubst A i :=
  subst_X (hasSubst_linSubst A) i

theorem subst_linSubst_linSubst (A B : Matrix σ σ K) (i : σ) :
    subst (linSubst B) (linSubst A i) = linSubst (A * B) i := by
  have hB := hasSubst_linSubst B
  simp only [linSubst, ← coe_substAlgHom hB, map_sum, map_mul, substAlgHom_X,
    show ∀ r : K, substAlgHom hB (C r) = C r from fun r ↦ AlgHom.commutes (substAlgHom hB) r,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem substAlgHom_linSubst_comp (A B : Matrix σ σ K) :
    (substAlgHom (hasSubst_linSubst B)).comp (substAlgHom (hasSubst_linSubst A)) =
      substAlgHom (hasSubst_linSubst (A * B)) := by
  refine AlgHom.ext fun f ↦ ?_
  simp only [AlgHom.comp_apply, coe_substAlgHom,
    subst_comp_subst_apply (hasSubst_linSubst A) (hasSubst_linSubst B)]
  congr 1
  funext i
  exact subst_linSubst_linSubst A B i

theorem substAlgHom_linSubst_one [DecidableEq σ] :
    substAlgHom (hasSubst_linSubst (1 : Matrix σ σ K)) = AlgHom.id K (MvPowerSeries σ K) := by
  refine AlgHom.ext fun f ↦ ?_
  simp only [coe_substAlgHom, AlgHom.id_apply]
  have h1 : linSubst (1 : Matrix σ σ K) = X := by
    funext i
    simp [linSubst, Matrix.one_apply]
  rw [h1, subst_self]
  rfl

/-- An invertible matrix `A` induces a `K`-algebra automorphism of `MvPowerSeries σ K` by linear
substitution `X i ↦ ∑ j, C (A i j) * X j`. -/
noncomputable def linSubstAlgEquiv [DecidableEq σ] (A : Matrix σ σ K) (hA : IsUnit A.det) :
    MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K :=
  AlgEquiv.ofAlgHom
    (substAlgHom (hasSubst_linSubst A))
    (substAlgHom (hasSubst_linSubst A⁻¹))
    (by rw [substAlgHom_linSubst_comp, Matrix.nonsing_inv_mul A hA, substAlgHom_linSubst_one])
    (by rw [substAlgHom_linSubst_comp, Matrix.mul_nonsing_inv A hA, substAlgHom_linSubst_one])

@[simp]
theorem linSubstAlgEquiv_apply [DecidableEq σ] (A : Matrix σ σ K) (hA : IsUnit A.det)
    (f : MvPowerSeries σ K) :
    linSubstAlgEquiv A hA f = subst (linSubst A) f := by
  simp [linSubstAlgEquiv]

theorem linSubstAlgEquiv_X [DecidableEq σ] (A : Matrix σ σ K) (hA : IsUnit A.det) (i : σ) :
    linSubstAlgEquiv A hA (X i) = linSubst A i := by
  rw [linSubstAlgEquiv_apply, subst_X (hasSubst_linSubst A)]

@[simp]
theorem linSubstAlgEquiv_symm_apply [DecidableEq σ] (A : Matrix σ σ K) (hA : IsUnit A.det)
    (f : MvPowerSeries σ K) :
    (linSubstAlgEquiv A hA).symm f = subst (linSubst A⁻¹) f := by
  simp [linSubstAlgEquiv]

end LinSubst

/-! ### 2. Multivariate Formal Inverse Function Theorem -/

section FormalInverse

variable {σ K : Type*} [Field K]

/-- The constant term of `∂ⱼ f` is the coefficient of `Xⱼ` in `f`. -/
theorem constantCoeff_pderiv_eq_coeff_single (j : σ) (f : MvPowerSeries σ K) :
    constantCoeff (pderiv j f) = coeff (Finsupp.single j 1) f := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
  simp

private lemma subst_zero_eq_zero [Finite σ] {f : MvPowerSeries σ K} (hf : constantCoeff f = 0) :
    subst (fun _ : σ ↦ (0 : MvPowerSeries σ K)) f = 0 := by
  classical
  ext d
  rw [map_zero, coeff_subst (hasSubst_of_constantCoeff_zero (fun _ ↦ map_zero _))]
  refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp [coeff_zero_eq_constantCoeff_apply, hf]
  · obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm
    have hprod : (m.prod fun _ e ↦ (0 : MvPowerSeries σ K) ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hk) (zero_pow hk)
    simp [hprod]

/-- Picard iteration for inverting `g i = X i + h i` with `order (h i) ≥ 2`. -/
private noncomputable def formalInvIter (h : σ → MvPowerSeries σ K) :
    ℕ → σ → MvPowerSeries σ K
  | 0, _ => 0
  | n + 1, i => X i - subst (formalInvIter h n) (h i)

private lemma constantCoeff_formalInvIter [Finite σ] {h : σ → MvPowerSeries σ K}
    (hh : ∀ i, (2 : ℕ∞) ≤ (h i).order) :
    ∀ n i, constantCoeff (formalInvIter h n i) = 0
  | 0, _ => by simp [formalInvIter]
  | n + 1, i => by
    have hn : HasSubst (formalInvIter h n) :=
      hasSubst_of_constantCoeff_zero (constantCoeff_formalInvIter hh n)
    have hh0 : constantCoeff (h i) = 0 :=
      one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by norm_num) (hh i))
    rw [formalInvIter, map_sub, constantCoeff_X,
      constantCoeff_subst_of_constantCoeff_zero hn (constantCoeff_formalInvIter hh n), hh0,
      map_zero, sub_zero]

private lemma le_order_formalInvIter_sub [Finite σ] {h : σ → MvPowerSeries σ K}
    (hh : ∀ i, (2 : ℕ∞) ≤ (h i).order) :
    ∀ n i, ((n + 1 : ℕ) : ℕ∞) ≤ (formalInvIter h (n + 1) i - formalInvIter h n i).order
  | 0, i => by
    refine one_le_order_iff_constCoeff_eq_zero.mpr ?_
    rw [map_sub, constantCoeff_formalInvIter hh 1 i, constantCoeff_formalInvIter hh 0 i, sub_self]
  | n + 1, i => by
    have ih := le_order_formalInvIter_sub hh n
    have hdiff : formalInvIter h (n + 2) i - formalInvIter h (n + 1) i =
        -(subst (formalInvIter h (n + 1)) (h i) - subst (formalInvIter h n) (h i)) := by
      simp only [formalInvIter]; ring
    rw [hdiff, order_neg]
    have hstep := le_order_subst_sub_subst (hh i)
      (hasSubst_of_constantCoeff_zero (constantCoeff_formalInvIter hh (n + 1)))
      (hasSubst_of_constantCoeff_zero (constantCoeff_formalInvIter hh n))
      (constantCoeff_formalInvIter hh (n + 1))
      (constantCoeff_formalInvIter hh n) ih
    exact (by exact_mod_cast (by omega : n + 1 + 1 ≤ n + 1 + 2 - 1) :
      ((n + 1 + 1 : ℕ) : ℕ∞) ≤ ((n + 1 + 2 - 1 : ℕ) : ℕ∞)).trans hstep

private lemma coeff_formalInvIter_eq_of_le [Finite σ] {h : σ → MvPowerSeries σ K}
    (hh : ∀ i, (2 : ℕ∞) ≤ (h i).order) {m n : ℕ} (hmn : m ≤ n) (i : σ)
    {d : σ →₀ ℕ} (hd : d.degree ≤ m) :
    coeff d (formalInvIter h n i) = coeff d (formalInvIter h m i) := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hlt : (d.degree : ℕ∞) < (formalInvIter h (k + 1) i - formalInvIter h k i).order :=
      lt_of_lt_of_le (by exact_mod_cast (Nat.lt_succ_of_le (hd.trans hmk)))
        (le_order_formalInvIter_sub hh k i)
    have h0 := coeff_of_lt_order hlt
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans ih

/-- Diagonal limit of the Picard iteration. -/
private noncomputable def formalInvLim (h : σ → MvPowerSeries σ K) (i : σ) :
    MvPowerSeries σ K :=
  fun d ↦ coeff d (formalInvIter h d.degree i)

private lemma coeff_formalInvLim_eq [Finite σ] {h : σ → MvPowerSeries σ K}
    (hh : ∀ i, (2 : ℕ∞) ≤ (h i).order) (i : σ) {n : ℕ} {d : σ →₀ ℕ} (hd : d.degree ≤ n) :
    coeff d (formalInvLim h i) = coeff d (formalInvIter h n i) :=
  (coeff_formalInvIter_eq_of_le hh hd i le_rfl).symm

private lemma constantCoeff_formalInvLim [Finite σ] {h : σ → MvPowerSeries σ K}
    (hh : ∀ i, (2 : ℕ∞) ≤ (h i).order) (i : σ) :
    constantCoeff (formalInvLim h i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalInvLim_eq hh i (n := 0) (by simp),
    coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_formalInvIter hh 0 i

private lemma le_order_formalInvLim_sub [Finite σ] {h : σ → MvPowerSeries σ K}
    (hh : ∀ i, (2 : ℕ∞) ≤ (h i).order) (n : ℕ) (i : σ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ (formalInvLim h i - formalInvIter h n i).order := by
  refine nat_le_order fun d hd ↦ ?_
  rw [map_sub, coeff_formalInvLim_eq hh i (Nat.lt_succ_iff.mp hd), sub_self]

private lemma subst_formalInvLim_self [Finite σ] {h : σ → MvPowerSeries σ K}
    (hh : ∀ i, (2 : ℕ∞) ≤ (h i).order) (i : σ) :
    subst (formalInvLim h) (X i + h i) = X i := by
  have hu0 : ∀ j, constantCoeff (formalInvLim h j) = 0 := constantCoeff_formalInvLim hh
  have hu : HasSubst (formalInvLim h) := hasSubst_of_constantCoeff_zero hu0
  rw [subst_add hu, subst_X hu]
  ext d
  set n := d.degree
  have hord := le_order_subst_sub_subst (hh i) hu
    (hasSubst_of_constantCoeff_zero (constantCoeff_formalInvIter hh n))
    hu0 (constantCoeff_formalInvIter hh n) (le_order_formalInvLim_sub hh n)
  have hlt : (d.degree : ℕ∞) <
      (subst (formalInvLim h) (h i) - subst (formalInvIter h n) (h i)).order :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : d.degree < n + 1 + 2 - 1)) hord
  have hsub := coeff_of_lt_order hlt
  rw [map_sub, sub_eq_zero] at hsub
  rw [map_add, coeff_formalInvLim_eq hh i (n := n + 1) (by omega), hsub]
  have hrec : formalInvIter h (n + 1) i + subst (formalInvIter h n) (h i) = X i := by
    simp [formalInvIter]
  rw [← map_add, hrec]

private lemma two_le_order_formalInvLim_sub_X [Finite σ] {h : σ → MvPowerSeries σ K}
    (hh : ∀ i, (2 : ℕ∞) ≤ (h i).order) (i : σ) :
    (2 : ℕ∞) ≤ (formalInvLim h i - X i).order := by
  have hu0 : ∀ j, constantCoeff (formalInvLim h j) = 0 := constantCoeff_formalInvLim hh
  have hu : HasSubst (formalInvLim h) := hasSubst_of_constantCoeff_zero hu0
  have hfix : formalInvLim h i + subst (formalInvLim h) (h i) = X i := by
    simpa [subst_add hu, subst_X hu] using subst_formalInvLim_self hh i
  have hsub : formalInvLim h i - X i = -subst (formalInvLim h) (h i) := by
    rw [← hfix]; ring
  rw [hsub, order_neg]
  have hh0 : constantCoeff (h i) = 0 :=
    one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by norm_num) (hh i))
  have h0 : subst (fun _ : σ ↦ (0 : MvPowerSeries σ K)) (h i) = 0 := subst_zero_eq_zero hh0
  have hstep := le_order_subst_sub_subst (hh i) hu
    (hasSubst_of_constantCoeff_zero (fun _ ↦ map_zero _))
    hu0 (fun _ ↦ map_zero _) (fun j ↦ by
      rw [sub_zero]
      exact one_le_order_iff_constCoeff_eq_zero.mpr (hu0 j))
  rw [h0, sub_zero] at hstep
  exact (by norm_num : (2 : ℕ∞) ≤ ((1 + 2 - 1 : ℕ) : ℕ∞)).trans hstep

/-- Two-sided inverse of `X i + h i` when `order (h i) ≥ 2`. -/
private noncomputable def formalInverseEquivOfTwoLeOrder [Finite σ] {h : σ → MvPowerSeries σ K}
    (hh : ∀ i, (2 : ℕ∞) ≤ (h i).order) :
    MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K :=
  let g : σ → MvPowerSeries σ K := fun i ↦ X i + h i
  have hg : HasSubst g := hasSubst_of_constantCoeff_zero fun i ↦ by
    rw [map_add, constantCoeff_X,
      one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by norm_num) (hh i)), add_zero]
  let u : σ → MvPowerSeries σ K := formalInvLim h
  have hu : HasSubst u := hasSubst_of_constantCoeff_zero (constantCoeff_formalInvLim hh)
  have hcompL : (substAlgHom hu).comp (substAlgHom hg) = AlgHom.id K (MvPowerSeries σ K) := by
    refine AlgHom.ext fun f ↦ ?_
    simp only [AlgHom.comp_apply, coe_substAlgHom, AlgHom.id_apply, subst_comp_subst_apply hg hu]
    have hX : (fun i ↦ subst u (g i)) = X := funext (subst_formalInvLim_self hh)
    rw [hX, subst_self]
    rfl
  let hu2 : ∀ i, (2 : ℕ∞) ≤ (u i - X i).order := two_le_order_formalInvLim_sub_X hh
  let v : σ → MvPowerSeries σ K := formalInvLim (fun i ↦ u i - X i)
  have hv : HasSubst v := hasSubst_of_constantCoeff_zero (constantCoeff_formalInvLim hu2)
  have hcompV : (substAlgHom hv).comp (substAlgHom hu) = AlgHom.id K (MvPowerSeries σ K) := by
    refine AlgHom.ext fun f ↦ ?_
    simp only [AlgHom.comp_apply, coe_substAlgHom, AlgHom.id_apply, subst_comp_subst_apply hu hv]
    have hX : (fun i ↦ subst v (u i)) = X := funext fun i ↦ by
      simpa [add_sub_cancel] using subst_formalInvLim_self hu2 i
    rw [hX, subst_self]
    rfl
  have hvg : substAlgHom hv = substAlgHom hg := by
    calc substAlgHom hv = (substAlgHom hv).comp (AlgHom.id K _) := (AlgHom.comp_id _).symm
      _ = (substAlgHom hv).comp ((substAlgHom hu).comp (substAlgHom hg)) := by rw [hcompL]
      _ = ((substAlgHom hv).comp (substAlgHom hu)).comp (substAlgHom hg) :=
        (AlgHom.comp_assoc _ _ _).symm
      _ = (AlgHom.id K _).comp (substAlgHom hg) := by rw [hcompV]
      _ = substAlgHom hg := AlgHom.id_comp _
  AlgEquiv.ofAlgHom (substAlgHom hg) (substAlgHom hu) (by rw [← hvg, hcompV]) hcompL

/-- **Multivariate Formal Inverse Function Theorem**: a family `g : σ → MvPowerSeries σ K` with
vanishing constant terms and invertible Jacobian matrix at the origin induces a `K`-algebra
automorphism of `MvPowerSeries σ K` via substitution. -/
noncomputable def formalInverseEquiv [Fintype σ] [DecidableEq σ] {g : σ → MvPowerSeries σ K}
    (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hJ : IsUnit (Matrix.of fun i j ↦ constantCoeff (pderiv j (g i))).det) :
    MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K :=
  let L : Matrix σ σ K := Matrix.of fun i j ↦ constantCoeff (pderiv j (g i))
  let g' : σ → MvPowerSeries σ K := fun i ↦ subst (linSubst L⁻¹) (g i)
  have hh2 : ∀ i, (2 : ℕ∞) ≤ (g' i - X i).order := by
    intro i
    have hg'0 : constantCoeff (g' i) = 0 := by
      rw [constantCoeff_subst_of_constantCoeff_zero (hasSubst_linSubst L⁻¹)
        (constantCoeff_linSubst L⁻¹), hg0 i, map_zero]
    have hlin (j : σ) : coeff (Finsupp.single j 1) (g' i) = if i = j then 1 else 0 := by
      have hlin' := coeff_subst_sub_subst_of_degree_le (g i)
        (constantCoeff_linSubst L⁻¹) (fun _ ↦ map_zero _)
        (fun k ↦ by
          rw [sub_zero]
          exact one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_linSubst L⁻¹ k))
        (e := Finsupp.single j 1) (by simp)
      rw [subst_zero_eq_zero (hg0 i), sub_zero] at hlin'
      rw [hlin']
      have hcoeff (k : σ) : coeff (Finsupp.single j 1) (linSubst L⁻¹ k - 0) = L⁻¹ k j := by
        rw [sub_zero, linSubst, map_sum]
        rw [Finset.sum_eq_single j]
        · simp [coeff_C_mul, coeff_X]
        · intro l _ hlj
          have hne : Finsupp.single j 1 ≠ Finsupp.single l 1 :=
            fun heq ↦ hlj ((Finsupp.single_left_inj one_ne_zero).mp heq).symm
          simp [coeff_C_mul, coeff_X, hne]
        · simp
      simp_rw [hcoeff, ← constantCoeff_pderiv_eq_coeff_single]
      have hmul : (L * L⁻¹) i j = (1 : Matrix σ σ K) i j := by
        rw [Matrix.mul_nonsing_inv L hJ]
      simpa [L, Matrix.mul_apply, Matrix.one_apply] using hmul
    refine nat_le_order fun d hd ↦ ?_
    have hdeg : d.degree = 0 ∨ d.degree = 1 := by
      have : d.degree < 2 := hd
      omega
    rcases hdeg with hd0 | hd1
    · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hd0
      subst hdz
      rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        hg'0, constantCoeff_X, sub_self]
    · obtain ⟨j, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr hd1
      rw [map_sub, hlin j, coeff_X]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 :=
          fun heq ↦ hij ((Finsupp.single_left_inj one_ne_zero).mp heq).symm
        simp [hij, hne]
  (formalInverseEquivOfTwoLeOrder hh2).trans (linSubstAlgEquiv L hJ)

@[simp]
theorem formalInverseEquiv_apply [Fintype σ] [DecidableEq σ] {g : σ → MvPowerSeries σ K}
    (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hJ : IsUnit (Matrix.of fun i j ↦ constantCoeff (pderiv j (g i))).det)
    (f : MvPowerSeries σ K) :
    formalInverseEquiv hg0 hJ f = subst g f := by
  let L : Matrix σ σ K := Matrix.of fun i j ↦ constantCoeff (pderiv j (g i))
  have hL : HasSubst (linSubst L) := hasSubst_linSubst L
  have hLinv : HasSubst (linSubst L⁻¹) := hasSubst_linSubst L⁻¹
  have hg' : HasSubst (fun i ↦ X i + (subst (linSubst L⁻¹) (g i) - X i)) := by
    have heq : (fun i ↦ X i + (subst (linSubst L⁻¹) (g i) - X i)) =
        fun i ↦ subst (linSubst L⁻¹) (g i) := funext fun i ↦ add_sub_cancel _ _
    rw [heq]
    exact hasSubst_of_constantCoeff_zero fun i ↦ by
      rw [constantCoeff_subst_of_constantCoeff_zero hLinv (constantCoeff_linSubst L⁻¹), hg0 i,
        map_zero]
  rw [formalInverseEquiv, AlgEquiv.trans_apply, formalInverseEquivOfTwoLeOrder,
    AlgEquiv.ofAlgHom_apply, coe_substAlgHom, linSubstAlgEquiv_apply,
    subst_comp_subst_apply hg' hL]
  congr 1
  funext i
  rw [add_sub_cancel, subst_comp_subst_apply hLinv hL]
  have hcomp : (fun s ↦ subst (linSubst L) (linSubst L⁻¹ s)) = X := by
    funext s
    rw [subst_linSubst_linSubst, Matrix.nonsing_inv_mul L hJ]
    simp [linSubst, Matrix.one_apply]
  rw [hcomp, subst_self]
  rfl

theorem formalInverseEquiv_X [Fintype σ] [DecidableEq σ] {g : σ → MvPowerSeries σ K}
    (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hJ : IsUnit (Matrix.of fun i j ↦ constantCoeff (pderiv j (g i))).det) (i : σ) :
    formalInverseEquiv hg0 hJ (X i) = g i := by
  rw [formalInverseEquiv_apply, subst_X (hasSubst_of_constantCoeff_zero hg0)]

end FormalInverse

/-! ### 3. Primality of Nonzero Linear Forms and Prime-Power Divisibility -/

section LinearForms

variable {σ K : Type*} [Field K]

/-- Every coordinate variable `X i₀` is a prime element of `MvPowerSeries σ K`. -/
theorem prime_X (i₀ : σ) : Prime (X i₀ : MvPowerSeries σ K) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (coeff (Finsupp.single i₀ 1)) h
    simp [coeff_X] at h1
  · intro hu
    have h0 := isUnit_iff_constantCoeff.mp hu
    simp at h0
  · intro f g hdiv
    -- Project by setting `X i₀ = 0` via `rescale`.
    let π : MvPowerSeries σ K →+* MvPowerSeries σ K :=
      rescale (Function.update (1 : σ → K) i₀ 0)
    have hπ_coeff (p : MvPowerSeries σ K) (d : σ →₀ ℕ) :
        coeff d (π p) = if d i₀ = 0 then coeff d p else 0 := by
      rw [show π p = rescale (Function.update (1 : σ → K) i₀ 0) p from rfl, coeff_rescale]
      by_cases hd : d i₀ = 0
      · simp only [hd, ↓reduceIte, Finsupp.prod]
        have h1 : ∏ j ∈ d.support, Function.update (1 : σ → K) i₀ 0 j ^ d j = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            have hne : j ≠ i₀ := fun hji ↦ by
              subst hji; exact (Finsupp.mem_support_iff.mp hj) hd
            simp [hne]
        rw [h1, one_mul]
      · simp only [hd, ↓reduceIte, Finsupp.prod]
        have h0 : ∏ j ∈ d.support, Function.update (1 : σ → K) i₀ 0 j ^ d j = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hd) (by simp [zero_pow hd])
        rw [h0, zero_mul]
    have hker (p : MvPowerSeries σ K) : π p = 0 ↔ X i₀ ∣ p := by
      constructor
      · intro hp
        have hzero : ∀ d : σ →₀ ℕ, d i₀ = 0 → coeff d p = 0 := fun d hd ↦ by
          have h := congrArg (coeff d) hp
          simpa [hπ_coeff, hd] using h
        let q : MvPowerSeries σ K := fun e ↦ coeff (e + Finsupp.single i₀ 1) p
        refine ⟨q, ext fun d ↦ ?_⟩
        by_cases hd : d i₀ = 0
        · rw [hzero d hd, X_def, coeff_monomial_mul]
          simp [hd]
        · have hdecomp : d = Finsupp.single i₀ 1 + (d - Finsupp.single i₀ 1) := by
            rw [add_comm, Finsupp.sub_add_single_one_cancel hd]
          conv_rhs => rw [hdecomp, X_def, coeff_add_monomial_mul, one_mul]
          rw [show coeff (d - Finsupp.single i₀ 1) q =
            coeff ((d - Finsupp.single i₀ 1) + Finsupp.single i₀ 1) p from rfl,
            Finsupp.sub_add_single_one_cancel hd]
      · rintro ⟨q, rfl⟩
        rw [map_mul]
        have hX0 : π (X i₀) = 0 := ext fun d ↦ by
          rw [map_zero, hπ_coeff, coeff_X]
          split_ifs with h1 h2
          · subst h2; simp at h1
          · rfl
          · rfl
        rw [hX0, zero_mul]
    have hfg : π f * π g = 0 := by rw [← map_mul, (hker _).mpr hdiv]
    rcases mul_eq_zero.mp hfg with hf | hg
    · exact Or.inl ((hker f).mp hf)
    · exact Or.inr ((hker g).mp hg)

/-- Every nonzero linear form `∑ j, C (c j) * X j` is a prime element of `MvPowerSeries σ K`. -/
theorem prime_linearForm [Fintype σ] {c : σ → K} (hc : c ≠ 0) :
    Prime (∑ j : σ, C (c j) * X j : MvPowerSeries σ K) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, c i₀ ≠ 0 := Function.ne_iff.mp hc
  let A : Matrix σ σ K := Matrix.of fun i j ↦
    if i = i₀ then c j else if i = j then 1 else 0
  have hAdet : A.det = c i₀ := by
    rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm σ)]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h1 : A i₀ i₀ = c i₀ := by simp [A]
      have h2 : ∏ j ∈ Finset.univ.erase i₀, A j j = 1 :=
        Finset.prod_eq_one fun j hj ↦ by simp [A, (Finset.mem_erase.mp hj).1]
      rw [h1, h2, mul_one]
    · intro τ _ hτ
      have hprod : ∏ j : σ, A (τ j) j = 0 := by
        by_contra hne
        apply hτ
        have hfix : ∀ j : σ, τ j ≠ i₀ → τ j = j := by
          intro j hj
          have hj0 : A (τ j) j ≠ 0 := fun hz ↦ hne (Finset.prod_eq_zero (Finset.mem_univ j) hz)
          simp only [A, Matrix.of_apply, hj, ↓reduceIte] at hj0
          by_contra hneq
          simp [hneq] at hj0
        have hfix' : ∀ j : σ, j ≠ τ.symm i₀ → τ j = j := fun j hj ↦
          hfix j (fun h ↦ hj (τ.injective (by simpa using h)))
        ext j
        simp only [Equiv.Perm.coe_one, id_eq]
        by_cases hj : j = τ.symm i₀
        · subst hj
          by_contra hne'
          have hne_i0 : i₀ ≠ τ.symm i₀ := fun heq ↦
            hne' (by rw [τ.apply_symm_apply]; exact heq)
          have h1 := hfix' i₀ hne_i0
          exact hne_i0 (τ.injective (h1.trans (τ.apply_symm_apply i₀).symm))
        · exact hfix' j hj
      rw [hprod, smul_zero]
    · simp
  have hunit : IsUnit A.det := by rw [hAdet]; exact isUnit_iff_ne_zero.mpr hi₀
  have himg : linSubstAlgEquiv A hunit (X i₀) = ∑ j : σ, C (c j) * X j := by
    rw [linSubstAlgEquiv_X, linSubst]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [A]
  rw [← himg]
  exact (MulEquiv.prime_iff (linSubstAlgEquiv A hunit).toMulEquiv).mpr (prime_X i₀)

/-- Divisibility between nonzero linear forms in `MvPowerSeries σ K` is proportionality. -/
theorem linearForm_dvd_linearForm_iff [Fintype σ] {c₁ c₂ : σ → K} :
    (∑ j : σ, C (c₁ j) * X j : MvPowerSeries σ K) ∣ ∑ j : σ, C (c₂ j) * X j ↔
      ∃ a : K, c₂ = a • c₁ := by
  classical
  have hcoeff_lin (c : σ → K) (j : σ) :
      coeff (Finsupp.single j 1) (∑ k : σ, C (c k) * X k : MvPowerSeries σ K) = c j := by
    rw [map_sum, Finset.sum_eq_single j]
    · simp [coeff_C_mul, coeff_X]
    · intro k _ hkj
      have hne : Finsupp.single j 1 ≠ Finsupp.single k 1 :=
        fun heq ↦ hkj ((Finsupp.single_left_inj one_ne_zero).mp heq).symm
      simp [coeff_C_mul, coeff_X, hne]
    · simp
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨constantCoeff q, funext fun j ↦ ?_⟩
    have hcoeff := congrArg (coeff (Finsupp.single j 1)) hq
    have hlin : (1 : ℕ∞) ≤ (∑ k : σ, C (c₁ k) * X k : MvPowerSeries σ K).order :=
      one_le_order_iff_constCoeff_eq_zero.mpr (by simp)
    rw [hcoeff_lin c₂ j, coeff_mul_eq_coeff_mul_constantCoeff_of_le_order hlin q (by simp),
      hcoeff_lin c₁ j] at hcoeff
    simp [hcoeff, mul_comm]
  · rintro ⟨a, rfl⟩
    refine ⟨C a, ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring

/-- In any commutative integral domain, divisibility by powers of pairwise non-associated primes
combines into divisibility by their product. -/
theorem prod_prime_pow_dvd {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (p : ι → R) (e : ι → ℕ) (x : R)
    (hp : ∀ i ∈ s, Prime (p i))
    (hndvd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ p i ∣ p j)
    (hdvd : ∀ i ∈ s, p i ^ e i ∣ x) :
    (∏ i ∈ s, p i ^ e i) ∣ x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod : (∏ i ∈ s, p i ^ e i) ∣ x := ih
      (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦ hndvd i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    obtain ⟨q, rfl⟩ := hprod
    have hpa : Prime (p a) := hp a (Finset.mem_insert_self a s)
    have hnot : ¬ p a ∣ ∏ i ∈ s, p i ^ e i := by
      have haux : ∀ t : Finset ι, (∀ i ∈ t, ¬ p a ∣ p i) → ¬ p a ∣ ∏ i ∈ t, p i ^ e i := by
        intro t ht
        induction t using Finset.induction with
        | empty =>
          rw [Finset.prod_empty]
          exact fun h ↦ hpa.not_isUnit (isUnit_of_dvd_one h)
        | @insert b t hb iht =>
          rw [Finset.prod_insert hb]
          intro h
          rcases hpa.dvd_or_dvd h with h1 | h2
          · exact ht b (Finset.mem_insert_self b t) (hpa.dvd_of_dvd_pow h1)
          · exact iht (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)) h2
      exact haux s fun i hi ↦
        hndvd a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun heq ↦ ha (heq ▸ hi))
    have hqa : p a ^ e a ∣ q := by
      have ha_dvd : p a ^ e a ∣ (∏ i ∈ s, p i ^ e i) * q :=
        hdvd a (Finset.mem_insert_self a s)
      clear ih hdvd hp hndvd
      generalize e a = k at ha_dvd ⊢
      induction k generalizing q with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ'] at ha_dvd ⊢
        have h1 : p a ∣ (∏ i ∈ s, p i ^ e i) * q := dvd_trans (dvd_mul_right _ _) ha_dvd
        have hq1 : p a ∣ q := (hpa.dvd_or_dvd h1).resolve_left hnot
        obtain ⟨q', rfl⟩ := hq1
        rw [mul_left_comm] at ha_dvd
        have hk : p a ^ k ∣ (∏ i ∈ s, p i ^ e i) * q' :=
          (mul_dvd_mul_iff_left hpa.ne_zero).mp ha_dvd
        exact mul_dvd_mul_left (p a) (ihk q' hk)
    obtain ⟨r, rfl⟩ := hqa
    exact ⟨r, by ring⟩

end LinearForms

/-! ### 4. Single-Coordinate Sign-Reflection Invariants -/

section ReflectionInvariants

variable {σ K : Type*} [DecidableEq σ] [Field K]

/-- The sign-flip substitution `X i₀ ↦ -X i₀`, `X j ↦ X j` (`j ≠ i₀`). -/
noncomputable def negCoordSubst (i₀ : σ) (j : σ) : MvPowerSeries σ K :=
  if j = i₀ then -X j else X j

@[simp]
theorem constantCoeff_negCoordSubst (i₀ j : σ) :
    constantCoeff (negCoordSubst (K := K) i₀ j) = 0 := by
  unfold negCoordSubst
  split_ifs <;> simp

theorem hasSubst_negCoordSubst [Finite σ] (i₀ : σ) : HasSubst (negCoordSubst (K := K) i₀) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_negCoordSubst i₀)

/-- The `K`-algebra involution of `MvPowerSeries σ K` negating coordinate `i₀`. -/
noncomputable def negCoordEquiv [Finite σ] (i₀ : σ) :
    MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K :=
  have hid : (substAlgHom (hasSubst_negCoordSubst (K := K) i₀)).comp
      (substAlgHom (hasSubst_negCoordSubst (K := K) i₀)) = AlgHom.id K (MvPowerSeries σ K) := by
    refine AlgHom.ext fun f ↦ ?_
    simp only [AlgHom.comp_apply, coe_substAlgHom, AlgHom.id_apply,
      subst_comp_subst_apply (hasSubst_negCoordSubst (K := K) i₀)
        (hasSubst_negCoordSubst (K := K) i₀)]
    have hX : (fun j ↦ subst (negCoordSubst (K := K) i₀) (negCoordSubst (K := K) i₀ j)) = X := by
      funext j
      rw [← coe_substAlgHom (hasSubst_negCoordSubst (K := K) i₀)]
      by_cases hj : j = i₀
      · subst hj
        rw [show negCoordSubst (K := K) j j = -X j by simp [negCoordSubst], map_neg,
          substAlgHom_X]
        simp [negCoordSubst]
      · rw [show negCoordSubst (K := K) i₀ j = X j by simp [negCoordSubst, hj], substAlgHom_X]
        simp [negCoordSubst, hj]
    rw [hX, subst_self]
    rfl
  AlgEquiv.ofAlgHom
    (substAlgHom (hasSubst_negCoordSubst (K := K) i₀))
    (substAlgHom (hasSubst_negCoordSubst (K := K) i₀))
    hid hid

@[simp]
theorem negCoordEquiv_X_self [Finite σ] (i₀ : σ) :
    negCoordEquiv (K := K) i₀ (X i₀) = -X i₀ := by
  rw [negCoordEquiv, AlgEquiv.ofAlgHom_apply, coe_substAlgHom,
    subst_X (hasSubst_negCoordSubst (K := K) i₀)]
  simp [negCoordSubst]

@[simp]
theorem negCoordEquiv_X_of_ne [Finite σ] {i₀ j : σ} (hj : j ≠ i₀) :
    negCoordEquiv (K := K) i₀ (X j) = X j := by
  rw [negCoordEquiv, AlgEquiv.ofAlgHom_apply, coe_substAlgHom,
    subst_X (hasSubst_negCoordSubst (K := K) i₀)]
  simp [negCoordSubst, hj]

theorem coeff_negCoordEquiv [Finite σ] (i₀ : σ) (f : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (negCoordEquiv (K := K) i₀ f) = (-1 : K) ^ d i₀ * coeff d f := by
  have hsub : negCoordEquiv (K := K) i₀ f =
      rescale (Function.update (1 : σ → K) i₀ (-1)) f := by
    rw [rescale_eq_subst, negCoordEquiv, AlgEquiv.ofAlgHom_apply, coe_substAlgHom]
    congr 1
    funext j
    by_cases hj : j = i₀ <;> simp [negCoordSubst, hj]
  rw [hsub, coeff_rescale]
  congr 1
  rw [Finsupp.prod]
  by_cases hmem : i₀ ∈ d.support
  · rw [← Finset.mul_prod_erase d.support _ hmem]
    have hrest : ∏ j ∈ d.support.erase i₀, Function.update (1 : σ → K) i₀ (-1) j ^ d j = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [hrest, mul_one, Function.update_self]
  · have hd0 : d i₀ = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hd0, pow_zero]
    exact Finset.prod_eq_one fun j hj ↦ by
      have hne : j ≠ i₀ := fun hji ↦ hmem (hji ▸ hj)
      simp [hne]

/-- The subalgebra of power series invariant under `X i₀ ↦ -X i₀`. -/
noncomputable def evenCoordSubalgebra [Finite σ] (i₀ : σ) :
    Subalgebra K (MvPowerSeries σ K) where
  carrier := {f | negCoordEquiv (K := K) i₀ f = f}
  mul_mem' {a b} ha hb := by
    change negCoordEquiv (K := K) i₀ (a * b) = a * b
    rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by
    change negCoordEquiv (K := K) i₀ (a + b) = a + b
    rw [map_add, ha, hb]
  algebraMap_mem' r := by
    change negCoordEquiv (K := K) i₀ (algebraMap K _ r) = algebraMap K _ r
    exact AlgEquiv.commutes _ r

@[simp]
theorem mem_evenCoordSubalgebra_iff [Finite σ] (i₀ : σ) (f : MvPowerSeries σ K) :
    f ∈ evenCoordSubalgebra (K := K) i₀ ↔ negCoordEquiv (K := K) i₀ f = f :=
  Iff.rfl

/-- Substitution `X i₀ ↦ (X i₀)^2`, `X j ↦ X j` (`j ≠ i₀`). -/
noncomputable def sqCoordSubst (i₀ : σ) (j : σ) : MvPowerSeries σ K :=
  if j = i₀ then (X j) ^ 2 else X j

@[simp]
theorem constantCoeff_sqCoordSubst (i₀ j : σ) :
    constantCoeff (sqCoordSubst (K := K) i₀ j) = 0 := by
  unfold sqCoordSubst
  split_ifs <;> simp

theorem hasSubst_sqCoordSubst [Finite σ] (i₀ : σ) : HasSubst (sqCoordSubst (K := K) i₀) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_sqCoordSubst i₀)

/-- The algebra homomorphism `X i₀ ↦ (X i₀)^2`, `X j ↦ X j` (`j ≠ i₀`). -/
noncomputable def sqCoordAlgHom [Finite σ] (i₀ : σ) :
    MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K :=
  substAlgHom (hasSubst_sqCoordSubst (K := K) i₀)

@[simp]
theorem sqCoordAlgHom_X_self [Finite σ] (i₀ : σ) :
    sqCoordAlgHom (K := K) i₀ (X i₀) = (X i₀) ^ 2 := by
  rw [sqCoordAlgHom, coe_substAlgHom, subst_X (hasSubst_sqCoordSubst (K := K) i₀)]
  simp [sqCoordSubst]

@[simp]
theorem sqCoordAlgHom_X_of_ne [Finite σ] {i₀ j : σ} (hj : j ≠ i₀) :
    sqCoordAlgHom (K := K) i₀ (X j) = X j := by
  rw [sqCoordAlgHom, coe_substAlgHom, subst_X (hasSubst_sqCoordSubst (K := K) i₀)]
  simp [sqCoordSubst, hj]

@[simp]
theorem constantCoeff_sqCoordAlgHom [Finite σ] (i₀ : σ) (f : MvPowerSeries σ K) :
    constantCoeff (sqCoordAlgHom (K := K) i₀ f) = constantCoeff f := by
  rw [sqCoordAlgHom, coe_substAlgHom,
    constantCoeff_subst_of_constantCoeff_zero (hasSubst_sqCoordSubst (K := K) i₀)
      (constantCoeff_sqCoordSubst i₀)]
  rfl

omit [DecidableEq σ] in
private lemma monomial_one_eq_prod_X_pow (e : σ →₀ ℕ) :
    monomial e (1 : K) = ∏ j ∈ e.support, (X j : MvPowerSeries σ K) ^ e j := by
  classical
  induction e using Finsupp.induction with
  | zero => simp [monomial_zero_eq_C]
  | single_add j k e' hj hk ih =>
    have hj0 : e' j = 0 := Finsupp.notMem_support_iff.mp hj
    have hsing : (Finsupp.single j k).support = {j} := by
      ext x
      simp [hk]
    have hdisj : Disjoint (Finsupp.single j k).support e'.support := by
      rw [hsing, Finset.disjoint_singleton_left]
      exact hj
    rw [Finsupp.support_add_eq hdisj, Finset.prod_union hdisj,
      hsing, Finset.prod_singleton,
      Finsupp.add_apply, Finsupp.single_eq_same, hj0, add_zero]
    have heq : ∏ x ∈ e'.support, (X x : MvPowerSeries σ K) ^ ((Finsupp.single j k + e') x) =
        ∏ x ∈ e'.support, (X x : MvPowerSeries σ K) ^ e' x := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : x ≠ j := fun hxj ↦ hj (hxj ▸ hx)
      simp [Finsupp.single_eq_of_ne hne]
    have hXpow : (X j : MvPowerSeries σ K) ^ k = monomial (Finsupp.single j k) 1 := by
      clear ih heq hdisj hsing hj hj0 hk
      induction k with
      | zero => simp [monomial_zero_eq_C]
      | succ k ihk =>
        rw [pow_succ, ihk, X_def, monomial_mul_monomial, mul_one, ← Finsupp.single_add]
    rw [heq, ← ih, hXpow, monomial_mul_monomial, mul_one]

theorem coeff_sqCoordAlgHom [Finite σ] (i₀ : σ) (f : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (sqCoordAlgHom (K := K) i₀ f) =
      if Even (d i₀) then coeff (d.update i₀ (d i₀ / 2)) f else 0 := by
  rw [sqCoordAlgHom, coe_substAlgHom, coeff_subst (hasSubst_sqCoordSubst (K := K) i₀)]
  let doubleCoord : (σ →₀ ℕ) → (σ →₀ ℕ) := fun m ↦ m.update i₀ (2 * m i₀)
  have hprod (m : σ →₀ ℕ) :
      (m.prod fun j k ↦ (sqCoordSubst (K := K) i₀ j) ^ k) = monomial (doubleCoord m) 1 := by
    rw [monomial_one_eq_prod_X_pow, Finsupp.prod]
    have hsupp : (doubleCoord m).support = m.support := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [doubleCoord]
      · simp [doubleCoord, hj]
    rw [hsupp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    unfold sqCoordSubst
    by_cases hj : j = i₀
    · subst hj; simp [doubleCoord, ← pow_mul]
    · simp [doubleCoord, hj]
  simp_rw [hprod]
  split_ifs with heven
  · let m₀ : σ →₀ ℕ := d.update i₀ (d i₀ / 2)
    have hm₀ : doubleCoord m₀ = d := by
      ext j
      by_cases hj : j = i₀
      · subst hj
        obtain ⟨k, hk⟩ := heven
        simp only [doubleCoord, m₀, Finsupp.coe_update, Function.update_self]
        omega
      · simp [doubleCoord, m₀, hj]
    rw [finsum_eq_single _ m₀]
    · rw [hm₀, coeff_monomial_same, smul_eq_mul, mul_one]
    · intro m hm
      have hne : doubleCoord m ≠ d := by
        intro heq
        apply hm
        ext j
        by_cases hj : j = i₀
        · subst hj
          have h0 := congrArg (fun g : σ →₀ ℕ ↦ g j) heq
          simp only [doubleCoord, Finsupp.coe_update, Function.update_self] at h0
          simp only [m₀, Finsupp.coe_update, Function.update_self]
          omega
        · have h0 := congrArg (fun g : σ →₀ ℕ ↦ g j) heq
          simpa [doubleCoord, m₀, hj] using h0
      rw [coeff_monomial_ne hne.symm, smul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    have hne : doubleCoord m ≠ d := by
      intro heq
      apply heven
      have h0 := congrArg (fun g : σ →₀ ℕ ↦ g i₀) heq
      simp only [doubleCoord, Finsupp.coe_update, Function.update_self] at h0
      exact ⟨m i₀, by omega⟩
    rw [coeff_monomial_ne hne.symm, smul_zero]

theorem sqCoordAlgHom_mem_evenCoordSubalgebra [Finite σ] (i₀ : σ) (f : MvPowerSeries σ K) :
    sqCoordAlgHom (K := K) i₀ f ∈ evenCoordSubalgebra (K := K) i₀ := by
  rw [mem_evenCoordSubalgebra_iff]
  ext d
  rw [coeff_negCoordEquiv, coeff_sqCoordAlgHom]
  split_ifs with heven
  · rw [Even.neg_one_pow heven, one_mul]
  · rw [mul_zero]

/-- In characteristic `≠ 2`, `X i₀ ↦ (X i₀)^2` identifies `MvPowerSeries σ K` with the subalgebra
of power series invariant under `X i₀ ↦ -X i₀`. -/
noncomputable def sqCoordAlgEquiv [Finite σ] (h2 : (2 : K) ≠ 0) (i₀ : σ) :
    MvPowerSeries σ K ≃ₐ[K] evenCoordSubalgebra (K := K) i₀ :=
  AlgEquiv.ofBijective
    ((sqCoordAlgHom (K := K) i₀).codRestrict (evenCoordSubalgebra (K := K) i₀)
      (sqCoordAlgHom_mem_evenCoordSubalgebra i₀))
    ⟨fun f g hfg ↦ by
        ext m
        have h := congrArg (fun x : evenCoordSubalgebra (K := K) i₀ ↦
          coeff (m.update i₀ (2 * m i₀)) x.1) hfg
        change coeff (m.update i₀ (2 * m i₀)) (sqCoordAlgHom (K := K) i₀ f) =
          coeff (m.update i₀ (2 * m i₀)) (sqCoordAlgHom (K := K) i₀ g) at h
        rw [coeff_sqCoordAlgHom, coeff_sqCoordAlgHom] at h
        simp only [Finsupp.coe_update, Function.update_self,
          Nat.mul_div_right _ (by omega : 0 < 2), Finsupp.update_idem, Finsupp.update_self,
          even_two, Even.mul_right, ↓reduceIte] at h
        exact h,
      fun ⟨f, hf⟩ ↦ by
        let g : MvPowerSeries σ K := fun m ↦ coeff (m.update i₀ (2 * m i₀)) f
        refine ⟨g, Subtype.ext (ext fun d ↦ ?_)⟩
        change coeff d (sqCoordAlgHom (K := K) i₀ g) = coeff d f
        rw [coeff_sqCoordAlgHom]
        split_ifs with heven
        · obtain ⟨k, hk⟩ := heven
          have hupd : (d.update i₀ (d i₀ / 2)).update i₀ (2 * (d.update i₀ (d i₀ / 2)) i₀) = d := by
            ext j
            by_cases hj : j = i₀
            · subst hj; simp [hk]; omega
            · simp [hj]
          change coeff ((d.update i₀ (d i₀ / 2)).update i₀
            (2 * (d.update i₀ (d i₀ / 2)) i₀)) f = coeff d f
          rw [hupd]
        · have hneg := congrArg (coeff d) hf
          rw [coeff_negCoordEquiv] at hneg
          have hodd : Odd (d i₀) := Nat.not_even_iff_odd.mp heven
          rw [Odd.neg_one_pow hodd, neg_one_mul] at hneg
          have h2f : (2 : K) * coeff d f = 0 := by
            rw [two_mul]
            exact add_eq_zero_iff_eq_neg.mpr hneg.symm
          exact ((mul_eq_zero.mp h2f).resolve_left h2).symm⟩

@[simp]
theorem coe_sqCoordAlgEquiv_apply [Finite σ] (h2 : (2 : K) ≠ 0) (i₀ : σ) (f : MvPowerSeries σ K) :
    (sqCoordAlgEquiv h2 i₀ f : MvPowerSeries σ K) = sqCoordAlgHom (K := K) i₀ f := by
  rfl

/-- Chain rule for `sqCoordAlgHom`: the Jacobian of `sqCoordAlgHom i₀ ∘ G` equals
`2 * X i₀` times `sqCoordAlgHom i₀` applied to the Jacobian of `G`. -/
theorem det_pderiv_sqCoordAlgHom [Fintype σ] (i₀ : σ) (G : σ → MvPowerSeries σ K) :
    (Matrix.of fun i j ↦ pderiv j (sqCoordAlgHom (K := K) i₀ (G i))).det =
      (2 : MvPowerSeries σ K) * X i₀ *
        sqCoordAlgHom (K := K) i₀ (Matrix.of fun i j ↦ pderiv j (G i)).det := by
  have hcol (i j : σ) : pderiv j (sqCoordAlgHom (K := K) i₀ (G i)) =
      sqCoordAlgHom (K := K) i₀ (pderiv j (G i)) *
        (if j = i₀ then (2 : MvPowerSeries σ K) * X i₀ else 1) := by
    rw [sqCoordAlgHom, coe_substAlgHom, pderiv_subst (hasSubst_sqCoordSubst (K := K) i₀)]
    rw [Finset.sum_eq_single j]
    · unfold sqCoordSubst
      split_ifs with hj
      · subst hj
        rw [Derivation.leibniz_pow]
        simp
      · simp
    · intro k _ hkj
      unfold sqCoordSubst
      have hpx : pderiv j (X k : MvPowerSeries σ K) = 0 := by
        rw [pderiv_X]; simp [Ne.symm hkj]
      split_ifs with hk
      · rw [Derivation.leibniz_pow, hpx]
        simp
      · rw [hpx, mul_zero]
    · simp
  have hmat : (Matrix.of fun i j ↦ pderiv j (sqCoordAlgHom (K := K) i₀ (G i))) =
      ((sqCoordAlgHom (K := K) i₀).mapMatrix (Matrix.of fun i j ↦ pderiv j (G i))) *
        Matrix.diagonal (fun j ↦ if j = i₀ then (2 : MvPowerSeries σ K) * X i₀ else 1) := by
    ext i j
    simp [Matrix.mul_diagonal, hcol]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, ← AlgHom.map_det, mul_comm]
  congr 1
  rw [Finset.prod_eq_single i₀]
  · simp
  · intro j _ hj; simp [hj]
  · simp

end ReflectionInvariants

end MvPowerSeries
