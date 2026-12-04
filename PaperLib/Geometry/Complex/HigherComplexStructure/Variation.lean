module

public import PaperLib.AlgebraicGeometry.HilbertScheme.PunctualPlane
public import PaperLib.RingTheory.Derivation.Polynomial
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Infinitesimal Beltrami Variations and Condition `(C)`

This module formalizes the canonical cotangent Poisson bracket on `A[p, p̄]` (built from the
canonical coefficient-wise derivation `MvPolynomial.coeffDerivation (Fin 2)`), the Simplification
Lemma for involutive ideals, the infinitesimal variation formula `beltramiVariation` under
Hamiltonian flows `H = v p^{k-1}`, and the algebraic integration-by-parts duality with the
generalized holomorphicity operator `conditionCOp`:

- `Complex.cotangentPoissonBracket`, `Complex.cotangentPoissonBracket_mem_ideal_of_generators`,
  `Complex.cotangentPoissonBracket_mod_ideal`,
  `Complex.cotangentPoissonBracket_genericZeroFiber_generators`: the cotangent Poisson bracket,
  Simplification Lemma, and involutivity of `genericZeroFiberIdeal A n μ`.
- `Complex.beltramiVariation`, `Complex.cotangentPoissonBracket_hamiltonian_genericZeroFiber`:
  infinitesimal variation `δ_k μ_m` of higher Beltrami differentials.
- `Complex.conditionCOp`, `Complex.conditionCOp_zero_beltrami`,
  `Complex.sum_mul_beltramiVariation_eq_conditionCOp`: Condition `(C)` generalized holomorphicity
  operator and its algebraic duality with `beltramiVariation`.
-/

public section

namespace Complex

open AlgebraicGeometry
open scoped BigOperators

/-! ### Cotangent Poisson bracket -/

/-- Canonical cotangent Poisson bracket `{f, g}` on `A[p, p̄]` associated to base derivations
`dz, dzbar : Derivation R A A`:
`{f, g} = (∂_p f)(∂_z g) - (∂_z f)(∂_p g) + (∂_{p̄} f)(∂_{z̄} g) - (∂_{z̄} f)(∂_{p̄} g)`. -/
@[expose] noncomputable def cotangentPoissonBracket {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (f g : PlanePoly A) : PlanePoly A :=
  MvPolynomial.pderiv 0 f * MvPolynomial.coeffDerivation (Fin 2) dz g -
    MvPolynomial.coeffDerivation (Fin 2) dz f * MvPolynomial.pderiv 0 g +
    MvPolynomial.pderiv 1 f * MvPolynomial.coeffDerivation (Fin 2) dzbar g -
    MvPolynomial.coeffDerivation (Fin 2) dzbar f * MvPolynomial.pderiv 1 g

/-- Unfolding equation for `cotangentPoissonBracket`. -/
theorem cotangentPoissonBracket_def {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (f g : PlanePoly A) :
    cotangentPoissonBracket dz dzbar f g =
      MvPolynomial.pderiv 0 f * MvPolynomial.coeffDerivation (Fin 2) dz g -
        MvPolynomial.coeffDerivation (Fin 2) dz f * MvPolynomial.pderiv 0 g +
        MvPolynomial.pderiv 1 f * MvPolynomial.coeffDerivation (Fin 2) dzbar g -
        MvPolynomial.coeffDerivation (Fin 2) dzbar f * MvPolynomial.pderiv 1 g :=
  rfl

/-- Evaluation of `cotangentPoissonBracket`. -/
@[simp]
theorem cotangentPoissonBracket_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (f g : PlanePoly A) :
    cotangentPoissonBracket dz dzbar f g =
      MvPolynomial.pderiv 0 f * MvPolynomial.coeffDerivation (Fin 2) dz g -
        MvPolynomial.coeffDerivation (Fin 2) dz f * MvPolynomial.pderiv 0 g +
        MvPolynomial.pderiv 1 f * MvPolynomial.coeffDerivation (Fin 2) dzbar g -
        MvPolynomial.coeffDerivation (Fin 2) dzbar f * MvPolynomial.pderiv 1 g :=
  rfl

/-- Skew-symmetry `{f, g} = -{g, f}` of the cotangent Poisson bracket. -/
theorem cotangentPoissonBracket_skew {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (f g : PlanePoly A) :
    cotangentPoissonBracket dz dzbar f g = -cotangentPoissonBracket dz dzbar g f := by
  rw [cotangentPoissonBracket_def, cotangentPoissonBracket_def]
  ring

/-- Self-vanishing `{f, f} = 0` of the cotangent Poisson bracket. -/
theorem cotangentPoissonBracket_self {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (f : PlanePoly A) :
    cotangentPoissonBracket dz dzbar f f = 0 := by
  rw [cotangentPoissonBracket_def]
  ring

/-- Left additivity of the cotangent Poisson bracket. -/
theorem cotangentPoissonBracket_add_left {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (f₁ f₂ g : PlanePoly A) :
    cotangentPoissonBracket dz dzbar (f₁ + f₂) g =
      cotangentPoissonBracket dz dzbar f₁ g + cotangentPoissonBracket dz dzbar f₂ g := by
  rw [cotangentPoissonBracket_def, cotangentPoissonBracket_def, cotangentPoissonBracket_def,
    map_add, map_add, map_add, map_add]
  ring

/-- Right additivity of the cotangent Poisson bracket. -/
theorem cotangentPoissonBracket_add_right {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (f g₁ g₂ : PlanePoly A) :
    cotangentPoissonBracket dz dzbar f (g₁ + g₂) =
      cotangentPoissonBracket dz dzbar f g₁ + cotangentPoissonBracket dz dzbar f g₂ := by
  rw [cotangentPoissonBracket_def, cotangentPoissonBracket_def, cotangentPoissonBracket_def,
    map_add, map_add, map_add, map_add]
  ring

/-- Left Leibniz rule `{g * f, h} = g * {f, h} + {g, h} * f`. -/
theorem cotangentPoissonBracket_mul_left {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (g f h : PlanePoly A) :
    cotangentPoissonBracket dz dzbar (g * f) h =
      g * cotangentPoissonBracket dz dzbar f h + cotangentPoissonBracket dz dzbar g h * f := by
  rw [cotangentPoissonBracket_def, cotangentPoissonBracket_def, cotangentPoissonBracket_def,
    Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz]
  ring

/-- Right Leibniz rule `{f, g * h} = g * {f, h} + {f, g} * h`. -/
theorem cotangentPoissonBracket_mul_right {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (f g h : PlanePoly A) :
    cotangentPoissonBracket dz dzbar f (g * h) =
      g * cotangentPoissonBracket dz dzbar f h + cotangentPoissonBracket dz dzbar f g * h := by
  rw [cotangentPoissonBracket_skew, cotangentPoissonBracket_mul_left,
    cotangentPoissonBracket_skew dz dzbar h f, cotangentPoissonBracket_skew dz dzbar g f]
  ring

/-! ### Simplification Lemma and involutivity of zero-fiber ideals -/

/-- If an ideal `I = Ideal.span (Set.range f)` has pairwise Poisson-involutive generators
`{f_i, f_j} ∈ I`, then `{x, f_k} ∈ I` for every `x ∈ I`. -/
theorem cotangentPoissonBracket_mem_ideal_of_generators
    {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (f : ι → PlanePoly A)
    (hinv : ∀ i j, cotangentPoissonBracket dz dzbar (f i) (f j) ∈ Ideal.span (Set.range f))
    {x : PlanePoly A} (hx : x ∈ Ideal.span (Set.range f)) (k : ι) :
    cotangentPoissonBracket dz dzbar x (f k) ∈ Ideal.span (Set.range f) := by
  set I := Ideal.span (Set.range f)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro q ⟨i, rfl⟩
    exact hinv i k
  · rw [cotangentPoissonBracket_def]
    simp only [map_zero, zero_mul, sub_self, add_zero]
    exact I.zero_mem
  · intro a b _ _ ha hb
    rw [cotangentPoissonBracket_add_left]
    exact I.add_mem ha hb
  · intro g a ha_mem ha
    rw [smul_eq_mul, cotangentPoissonBracket_mul_left]
    exact I.add_mem (I.mul_mem_left g ha) (I.mul_mem_left _ ha_mem)

/-- Simplification Lemma: for an ideal `I = Ideal.span (Set.range f)` with `{f_i, f_j} ∈ I`,
modifying a Hamiltonian `H` by any multiple `g * f_l` leaves `{H, f_k}` unchanged modulo `I`. -/
theorem cotangentPoissonBracket_mod_ideal
    {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (f : ι → PlanePoly A)
    (hinv : ∀ i j, cotangentPoissonBracket dz dzbar (f i) (f j) ∈ Ideal.span (Set.range f))
    (H g : PlanePoly A) (l k : ι) :
    cotangentPoissonBracket dz dzbar (H + g * f l) (f k) -
        cotangentPoissonBracket dz dzbar H (f k) ∈
      Ideal.span (Set.range f) := by
  rw [cotangentPoissonBracket_add_left, add_sub_cancel_left]
  apply cotangentPoissonBracket_mem_ideal_of_generators dz dzbar f hinv
  exact Ideal.mul_mem_left _ g (Ideal.subset_span ⟨l, rfl⟩)

/-- The two canonical generators `f_1 = p^n` and `f_2 = -p̄ + ∑_{i > 0} μ_i p^i` of a generic
zero-fiber ideal satisfy `{f_1, f_2} ∈ genericZeroFiberIdeal A n μ`. -/
theorem cotangentPoissonBracket_genericZeroFiber_generators
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (n : ℕ) (μ : Fin n → A) :
    cotangentPoissonBracket dz dzbar (planeX A ^ n)
        (-planeY A +
          ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX A ^ i.1 else 0) ∈
      genericZeroFiberIdeal A n μ := by
  set I := genericZeroFiberIdeal A n μ
  have hx_pow : planeX A ^ n ∈ I := by
    change planeX A ^ n ∈ genericZeroFiberIdeal A n μ
    rw [genericZeroFiberIdeal_def]
    exact Ideal.subset_span (by simp)
  have h1 : MvPolynomial.coeffDerivation (Fin 2) dz (planeX A ^ n) = 0 := by
    rcases n with _ | d
    · simp
    · rw [Derivation.leibniz_pow, planeX_def, MvPolynomial.coeffDerivation_X, smul_zero, smul_zero]
  have h2 : MvPolynomial.coeffDerivation (Fin 2) dzbar (planeX A ^ n) = 0 := by
    rcases n with _ | d
    · simp
    · rw [Derivation.leibniz_pow, planeX_def, MvPolynomial.coeffDerivation_X, smul_zero, smul_zero]
  have h3 : MvPolynomial.pderiv 1 (planeX A ^ n) = 0 := by
    rcases n with _ | d
    · simp
    · rw [Derivation.leibniz_pow, planeX_def, MvPolynomial.pderiv_X_of_ne (by decide),
        smul_zero, smul_zero]
  rw [cotangentPoissonBracket_def, h1, h2, h3, zero_mul, sub_zero, zero_mul, add_zero,
    zero_mul, sub_zero]
  have hdz :
      MvPolynomial.coeffDerivation (Fin 2) dz (-planeY A +
          ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX A ^ i.1 else 0) =
        ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (dz (μ i)) * planeX A ^ i.1 else 0 := by
    rw [map_add, map_neg, planeY_def, MvPolynomial.coeffDerivation_X, neg_zero, zero_add, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [Derivation.leibniz, MvPolynomial.coeffDerivation_C]
      rcases i with ⟨_ | d, hid⟩
      · exact absurd hi (Nat.not_lt_zero _)
      · rw [Derivation.leibniz_pow, planeX_def, MvPolynomial.coeffDerivation_X]
        simp [smul_eq_mul, mul_comm, ← planeX_def]
    · simp
  rw [hdz, Finset.mul_sum]
  refine Ideal.sum_mem I fun i _ ↦ ?_
  split_ifs with hi
  · rcases n with _ | d
    · exact absurd i.2 (Nat.not_lt_zero _)
    · rw [Derivation.leibniz_pow, planeX_def, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
        Nat.add_sub_cancel, ← planeX_def]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      rw [hj, pow_succ]
      have hrearr :
          (d + 1) • planeX A ^ d *
              (MvPolynomial.C (dz (μ i)) * (planeX A ^ j * planeX A)) =
            (((d + 1 : ℕ) : PlanePoly A) * MvPolynomial.C (dz (μ i)) * planeX A ^ j) *
              planeX A ^ (d + 1) := by
        rw [pow_succ, nsmul_eq_mul]
        ring
      rw [hrearr]
      exact I.mul_mem_left _ hx_pow
  · rw [mul_zero]
    exact I.zero_mem

/-! ### Infinitesimal Beltrami variations and Condition `(C)` -/

/-- Infinitesimal variation `δ_k μ_m` of the `m`-th higher Beltrami differential under the
`k`-th Hamiltonian component `H = v p^{k-1}`. -/
@[expose] def beltramiVariation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (μ : ℕ → A) (k : ℕ) (v : A) (m : ℕ) : A :=
  if m < k then 0
  else if m = k then
    dzbar v - μ 2 * dz v + ((k - 1 : ℕ) : A) * dz (μ 2) * v
  else
    ((k - 1 : ℕ) : A) * dz (μ (m - k + 2)) * v -
      ((m - k + 1 : ℕ) : A) * μ (m - k + 2) * dz v

/-- Unfolding equation for `beltramiVariation`. -/
theorem beltramiVariation_def {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (μ : ℕ → A) (k : ℕ) (v : A) (m : ℕ) :
    beltramiVariation dz dzbar μ k v m =
      if m < k then 0
      else if m = k then
        dzbar v - μ 2 * dz v + ((k - 1 : ℕ) : A) * dz (μ 2) * v
      else
        ((k - 1 : ℕ) : A) * dz (μ (m - k + 2)) * v -
          ((m - k + 1 : ℕ) : A) * μ (m - k + 2) * dz v :=
  rfl

/-- Lower-degree Beltrami differentials (`m < k`) are invariant under `H = v p^{k-1}`. -/
@[simp]
theorem beltramiVariation_of_lt {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (μ : ℕ → A) {k m : ℕ} (h : m < k) (v : A) :
    beltramiVariation dz dzbar μ k v m = 0 :=
  ite_eq_left_iff.mpr (fun h' ↦ absurd h h')

/-- Diagonal variation (`m = k`) under `H = v p^{k-1}`. -/
@[simp]
theorem beltramiVariation_self {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (μ : ℕ → A) (k : ℕ) (v : A) :
    beltramiVariation dz dzbar μ k v k =
      dzbar v - μ 2 * dz v + ((k - 1 : ℕ) : A) * dz (μ 2) * v := by
  rw [beltramiVariation_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl k)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Higher-degree variation (`k < m`) under `H = v p^{k-1}`. -/
@[simp]
theorem beltramiVariation_of_gt {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (μ : ℕ → A) {k m : ℕ} (h : k < m) (v : A) :
    beltramiVariation dz dzbar μ k v m =
      ((k - 1 : ℕ) : A) * dz (μ (m - k + 2)) * v -
        ((m - k + 1 : ℕ) : A) * μ (m - k + 2) * dz v := by
  rw [beltramiVariation_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Poisson bracket action of the Hamiltonian `H = v p^{k-1}` (`2 ≤ k ≤ n`) on the second
generator of `genericZeroFiberIdeal A n (fun i ↦ μ (i.1 + 1))` modulo that ideal:
`{v p^{k-1}, -p̄ + ∑_{i=1}^{n-1} μ_{i+1} p^i} ≡ ∑_{m=k}^n (δ_k μ_m) p^{m-1} (mod I_μ)`. -/
theorem cotangentPoissonBracket_hamiltonian_genericZeroFiber
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (μ : ℕ → A) (v : A) :
    cotangentPoissonBracket dz dzbar (MvPolynomial.C v * planeX A ^ (k - 1))
        (-planeY A +
          ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ (i.1 + 1)) * planeX A ^ i.1 else 0) -
        ∑ m ∈ Finset.Icc k n,
          MvPolynomial.C (beltramiVariation dz dzbar μ k v m) * planeX A ^ (m - 1) ∈
      genericZeroFiberIdeal A n (fun i : Fin n ↦ μ (i.1 + 1)) := by
  set I := genericZeroFiberIdeal A n (fun i : Fin n ↦ μ (i.1 + 1))
  have hx_pow : planeX A ^ n ∈ I := by
    change planeX A ^ n ∈ genericZeroFiberIdeal A n _
    rw [genericZeroFiberIdeal_def]
    exact Ideal.subset_span (by simp)
  set H : PlanePoly A := MvPolynomial.C v * planeX A ^ (k - 1)
  set G : PlanePoly A := -planeY A +
    ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ (i.1 + 1)) * planeX A ^ i.1 else 0
  have hH_px : MvPolynomial.pderiv 0 H =
      ((k - 1 : ℕ) : PlanePoly A) * MvPolynomial.C v * planeX A ^ (k - 2) := by
    dsimp [H]
    rw [Derivation.leibniz, planeX_def, MvPolynomial.pderiv_C, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, nsmul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_one, ← planeX_def]
    have hk_sub : k - 1 - 1 = k - 2 := by omega
    rw [hk_sub]
    ring
  have hH_py : MvPolynomial.pderiv 1 H = 0 := by
    dsimp [H]
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
      Derivation.leibniz_pow, planeX_def, MvPolynomial.pderiv_X_of_ne (by decide),
      smul_zero, smul_zero, smul_zero]
  have hH_dz :
      MvPolynomial.coeffDerivation (Fin 2) dz H = MvPolynomial.C (dz v) * planeX A ^ (k - 1) := by
    dsimp [H]
    rw [Derivation.leibniz, MvPolynomial.coeffDerivation_C]
    rcases hk_eq : k - 1 with _ | d
    · omega
    · rw [Derivation.leibniz_pow, planeX_def, MvPolynomial.coeffDerivation_X]
      simp [smul_eq_mul, mul_comm, ← planeX_def]
  have hH_dzbar :
      MvPolynomial.coeffDerivation (Fin 2) dzbar H =
        MvPolynomial.C (dzbar v) * planeX A ^ (k - 1) := by
    dsimp [H]
    rw [Derivation.leibniz, MvPolynomial.coeffDerivation_C]
    rcases hk_eq : k - 1 with _ | d
    · omega
    · rw [Derivation.leibniz_pow, planeX_def, MvPolynomial.coeffDerivation_X]
      simp [smul_eq_mul, mul_comm, ← planeX_def]
  have hG_px : MvPolynomial.pderiv 0 G =
      ∑ i : Fin n, if 0 < i.1 then
        (i.1 : PlanePoly A) * MvPolynomial.C (μ (i.1 + 1)) * planeX A ^ (i.1 - 1) else 0 := by
    dsimp [G]
    rw [map_add, map_neg, planeY_def, MvPolynomial.pderiv_X_of_ne (by decide), neg_zero, zero_add,
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
        Derivation.leibniz_pow, planeX_def, MvPolynomial.pderiv_X_self, nsmul_eq_mul,
        smul_eq_mul, smul_eq_mul, mul_one, ← planeX_def]
      ring
    · simp
  have hG_py : MvPolynomial.pderiv 1 G = -1 := by
    dsimp [G]
    rw [map_add, map_neg, planeY_def, MvPolynomial.pderiv_X_self, map_sum]
    have hzero :
        (∑ i : Fin n, MvPolynomial.pderiv 1
          (if 0 < i.1 then MvPolynomial.C (μ (i.1 + 1)) * planeX A ^ i.1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hi
      · rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
          Derivation.leibniz_pow, planeX_def, MvPolynomial.pderiv_X_of_ne (by decide),
          smul_zero, smul_zero, smul_zero]
      · simp
    rw [hzero, add_zero]
  have hG_dz : MvPolynomial.coeffDerivation (Fin 2) dz G =
      ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (dz (μ (i.1 + 1))) * planeX A ^ i.1 else 0 := by
    dsimp [G]
    rw [map_add, map_neg, planeY_def, MvPolynomial.coeffDerivation_X, neg_zero, zero_add, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [Derivation.leibniz, MvPolynomial.coeffDerivation_C]
      rcases i with ⟨_ | d, hid⟩
      · simp at hi
      · rw [Derivation.leibniz_pow, planeX_def, MvPolynomial.coeffDerivation_X]
        simp [smul_eq_mul, mul_comm, ← planeX_def]
    · simp
  have hbr :
      cotangentPoissonBracket dz dzbar H G =
        MvPolynomial.C (dzbar v) * planeX A ^ (k - 1) +
          ∑ i : Fin n, if 0 < i.1 then
            (((k - 1 : ℕ) : PlanePoly A) * MvPolynomial.C (v * dz (μ (i.1 + 1))) -
              (i.1 : PlanePoly A) * MvPolynomial.C (μ (i.1 + 1) * dz v)) *
              planeX A ^ (k + i.1 - 2)
          else 0 := by
    rw [cotangentPoissonBracket_def, hH_px, hH_py, hH_dz, hH_dzbar, hG_px, hG_py, hG_dz]
    simp only [zero_mul, add_zero, mul_neg, mul_one, sub_neg_eq_add,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · have hexp1 : (k - 2) + i.1 = k + i.1 - 2 := by omega
      have hexp2 : (k - 1) + (i.1 - 1) = k + i.1 - 2 := by omega
      calc
        ((k - 1 : ℕ) : PlanePoly A) * MvPolynomial.C v * planeX A ^ (k - 2) *
            (MvPolynomial.C (dz (μ (i.1 + 1))) * planeX A ^ i.1) -
          MvPolynomial.C (dz v) * planeX A ^ (k - 1) *
            ((i.1 : PlanePoly A) * MvPolynomial.C (μ (i.1 + 1)) * planeX A ^ (i.1 - 1)) =
          ((k - 1 : ℕ) : PlanePoly A) * (MvPolynomial.C v * MvPolynomial.C (dz (μ (i.1 + 1)))) *
              (planeX A ^ (k - 2) * planeX A ^ i.1) -
            (i.1 : PlanePoly A) * (MvPolynomial.C (μ (i.1 + 1)) * MvPolynomial.C (dz v)) *
              (planeX A ^ (k - 1) * planeX A ^ (i.1 - 1)) := by ring
        _ = (((k - 1 : ℕ) : PlanePoly A) * MvPolynomial.C (v * dz (μ (i.1 + 1))) -
              (i.1 : PlanePoly A) * MvPolynomial.C (μ (i.1 + 1) * dz v)) *
              planeX A ^ (k + i.1 - 2) := by
            rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, hexp1, hexp2]
            ring
    · simp
  rw [hbr]
  have hsum_nat :
      (∑ i : Fin n, if 0 < i.1 then
        (((k - 1 : ℕ) : PlanePoly A) * MvPolynomial.C (v * dz (μ (i.1 + 1))) -
          (i.1 : PlanePoly A) * MvPolynomial.C (μ (i.1 + 1) * dz v)) *
          planeX A ^ (k + i.1 - 2)
      else 0) =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (((k - 1 : ℕ) : PlanePoly A) * MvPolynomial.C (v * dz (μ (j + 1))) -
          (j : PlanePoly A) * MvPolynomial.C (μ (j + 1) * dz v)) *
          planeX A ^ (k + j - 2) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ if 0 < j then
        (((k - 1 : ℕ) : PlanePoly A) * MvPolynomial.C (v * dz (μ (j + 1))) -
          (j : PlanePoly A) * MvPolynomial.C (μ (j + 1) * dz v)) *
          planeX A ^ (k + j - 2)
      else 0) n]
    have hrange_eq : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange_eq, Finset.sum_insert (by simp)]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 < j) h)]
  rw [hsum_nat]
  have hsplit_Icc :
      Finset.Icc 1 (n - 1) = Finset.Icc 1 (n - k + 1) ∪ Finset.Icc (n - k + 2) (n - 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (n - k + 1)) (Finset.Icc (n - k + 2) (n - 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Icc] at hj1 hj2
    omega
  rw [hsplit_Icc, Finset.sum_union hdisj, ← add_assoc, add_sub_right_comm]
  refine I.add_mem ?_ ?_
  · have hbij :
        (∑ j ∈ Finset.Icc 1 (n - k + 1),
          (((k - 1 : ℕ) : PlanePoly A) * MvPolynomial.C (v * dz (μ (j + 1))) -
            (j : PlanePoly A) * MvPolynomial.C (μ (j + 1) * dz v)) *
            planeX A ^ (k + j - 2)) =
        ∑ m ∈ Finset.Icc k n,
          (((k - 1 : ℕ) : PlanePoly A) * MvPolynomial.C (v * dz (μ (m - k + 2))) -
            ((m - k + 1 : ℕ) : PlanePoly A) * MvPolynomial.C (μ (m - k + 2) * dz v)) *
            planeX A ^ (m - 1) := by
      refine Finset.sum_nbij' (fun j ↦ k + j - 1) (fun m ↦ m - k + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have h1 : k + j - 1 - k + 2 = j + 1 := by omega
        have h2 : k + j - 1 - k + 1 = j := by omega
        have h3 : k + j - 1 - 1 = k + j - 2 := by omega
        rw [h1, h2, h3]
    rw [hbij, ← Finset.add_sum_erase _ _ (Finset.left_mem_Icc.mpr hkn),
      ← Finset.add_sum_erase _ _ (Finset.left_mem_Icc.mpr hkn)]
    have hdiag_eq :
        MvPolynomial.C (dzbar v) * planeX A ^ (k - 1) +
          (((k - 1 : ℕ) : PlanePoly A) * MvPolynomial.C (v * dz (μ (k - k + 2))) -
            ((k - k + 1 : ℕ) : PlanePoly A) * MvPolynomial.C (μ (k - k + 2) * dz v)) *
            planeX A ^ (k - 1) =
          MvPolynomial.C (beltramiVariation dz dzbar μ k v k) * planeX A ^ (k - 1) := by
      rw [beltramiVariation_self]
      have hk0 : k - k = 0 := Nat.sub_self k
      rw [hk0]
      simp only [zero_add, Nat.cast_one, one_mul, map_add, map_sub, map_mul, map_natCast]
      ring
    have hrest_eq :
        (∑ m ∈ (Finset.Icc k n).erase k,
          (((k - 1 : ℕ) : PlanePoly A) * MvPolynomial.C (v * dz (μ (m - k + 2))) -
            ((m - k + 1 : ℕ) : PlanePoly A) * MvPolynomial.C (μ (m - k + 2) * dz v)) *
            planeX A ^ (m - 1)) =
        ∑ m ∈ (Finset.Icc k n).erase k,
          MvPolynomial.C (beltramiVariation dz dzbar μ k v m) * planeX A ^ (m - 1) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_erase, Finset.mem_Icc] at hm
      rw [beltramiVariation_of_gt dz dzbar μ (by omega : k < m) v]
      simp only [map_sub, map_mul, map_natCast]
      ring
    rw [← add_assoc, hdiag_eq, hrest_eq, sub_self]
    exact I.zero_mem
  · refine Ideal.sum_mem _ fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hexp : k + j - 2 = (k + j - 2 - n) + n := by omega
    rw [hexp, pow_add, ← mul_assoc]
    exact I.mul_mem_left _ hx_pow

/-- Condition `(C)` generalized holomorphicity operator acting on quadratic/higher
differentials `(t_2, …, t_n)` in the background of `(μ_2, …, μ_n)`:
`C_k(μ, t) = (-∂_{z̄} + μ_2 ∂_z + k (∂_z μ_2)) t_k
  + ∑_{l=1}^{n-k} ((l + k)(∂_z μ_{l+2}) t_{k+l} + (l + 1) μ_{l+2} (∂_z t_{k+l}))`. -/
@[expose] def conditionCOp {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (n : ℕ) (μ t : ℕ → A) (k : ℕ) : A :=
  -dzbar (t k) + μ 2 * dz (t k) + (k : A) * dz (μ 2) * t k +
    ∑ l ∈ Finset.Icc 1 (n - k),
      (((l + k : ℕ) : A) * dz (μ (l + 2)) * t (k + l) +
        ((l + 1 : ℕ) : A) * μ (l + 2) * dz (t (k + l)))

/-- Unfolding equation for `conditionCOp`. -/
theorem conditionCOp_def {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (n : ℕ) (μ t : ℕ → A) (k : ℕ) :
    conditionCOp dz dzbar n μ t k =
      -dzbar (t k) + μ 2 * dz (t k) + (k : A) * dz (μ 2) * t k +
        ∑ l ∈ Finset.Icc 1 (n - k),
          (((l + k : ℕ) : A) * dz (μ (l + 2)) * t (k + l) +
            ((l + 1 : ℕ) : A) * μ (l + 2) * dz (t (k + l))) :=
  rfl

/-- Evaluation of `conditionCOp`. -/
@[simp]
theorem conditionCOp_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (n : ℕ) (μ t : ℕ → A) (k : ℕ) :
    conditionCOp dz dzbar n μ t k =
      -dzbar (t k) + μ 2 * dz (t k) + (k : A) * dz (μ 2) * t k +
        ∑ l ∈ Finset.Icc 1 (n - k),
          (((l + k : ℕ) : A) * dz (μ (l + 2)) * t (k + l) +
            ((l + 1 : ℕ) : A) * μ (l + 2) * dz (t (k + l))) :=
  rfl

/-- At the trivial higher complex structure `μ = 0`, Condition `(C)` reduces to `-∂_{z̄} t_k = 0`
(classical holomorphicity of `t_k`). -/
theorem conditionCOp_zero_beltrami {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) (n : ℕ) (t : ℕ → A) (k : ℕ) :
    conditionCOp dz dzbar n 0 t k = -dzbar (t k) := by
  rw [conditionCOp_def]
  simp

/-- Algebraic integration-by-parts duality between `beltramiVariation` and `conditionCOp`:
for `2 ≤ k ≤ n`, pairing `∑_{m=2}^n t_m δ_k μ_m(v)` equals `v · C_k(μ, t)` up to exact `∂_z`
and `∂_{z̄}` total divergences. -/
theorem sum_mul_beltramiVariation_eq_conditionCOp
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dz dzbar : Derivation R A A) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (μ t : ℕ → A) (v : A) :
    (∑ m ∈ Finset.Icc 2 n, t m * beltramiVariation dz dzbar μ k v m) -
        dzbar (t k * v) + dz (μ 2 * t k * v) +
        ∑ l ∈ Finset.Icc 1 (n - k),
          dz (((l + 1 : ℕ) : A) * μ (l + 2) * t (k + l) * v) =
      v * conditionCOp dz dzbar n μ t k := by
  have hk_mem : k ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hk2, hkn⟩
  have hsplit_Icc : Finset.Icc 2 n = Finset.Icc 2 (k - 1) ∪ Finset.Icc k n := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 2 (k - 1)) (Finset.Icc k n) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_Icc] at hm1 hm2
    omega
  rw [hsplit_Icc, Finset.sum_union hdisj]
  have hlow : ∑ m ∈ Finset.Icc 2 (k - 1), t m * beltramiVariation dz dzbar μ k v m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [beltramiVariation_of_lt dz dzbar μ (by omega : m < k) v, mul_zero]
  rw [hlow, zero_add, ← Finset.add_sum_erase _ _ (Finset.left_mem_Icc.mpr hkn)]
  have hreindex :
      (∑ m ∈ (Finset.Icc k n).erase k, t m * beltramiVariation dz dzbar μ k v m) =
        ∑ l ∈ Finset.Icc 1 (n - k),
          t (k + l) *
            (((k - 1 : ℕ) : A) * dz (μ (l + 2)) * v - ((l + 1 : ℕ) : A) * μ (l + 2) * dz v) := by
    refine Finset.sum_nbij' (fun m ↦ m - k) (fun l ↦ k + l) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_erase, Finset.mem_Icc] at hm ⊢
      omega
    · intro l hl
      simp only [Finset.mem_erase, Finset.mem_Icc] at hl ⊢
      omega
    · intro m hm
      simp only [Finset.mem_erase, Finset.mem_Icc] at hm
      omega
    · intro l hl
      simp only [Finset.mem_Icc] at hl
      omega
    · intro m hm
      rw [Finset.mem_erase, Finset.mem_Icc] at hm
      rw [beltramiVariation_of_gt dz dzbar μ (by omega : k < m) v]
      have h1 : k + (m - k) = m := by omega
      have h2 : m - k + 2 = m - k + 2 := rfl
      rw [h1, h2]
  rw [hreindex, beltramiVariation_self, conditionCOp_def]
  have hdiag :
      t k * (dzbar v - μ 2 * dz v + ((k - 1 : ℕ) : A) * dz (μ 2) * v) -
          dzbar (t k * v) + dz (μ 2 * t k * v) =
        v * (-dzbar (t k) + μ 2 * dz (t k) + (k : A) * dz (μ 2) * t k) := by
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hk_cast : ((k - 1 : ℕ) : A) = (k : A) - 1 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp
    rw [hk_cast]
    ring
  have hoff :
      (∑ l ∈ Finset.Icc 1 (n - k),
        (t (k + l) *
            (((k - 1 : ℕ) : A) * dz (μ (l + 2)) * v - ((l + 1 : ℕ) : A) * μ (l + 2) * dz v) +
          dz (((l + 1 : ℕ) : A) * μ (l + 2) * t (k + l) * v))) =
      ∑ l ∈ Finset.Icc 1 (n - k),
        v * (((l + k : ℕ) : A) * dz (μ (l + 2)) * t (k + l) +
          ((l + 1 : ℕ) : A) * μ (l + 2) * dz (t (k + l))) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hnatcast : dz ((l + 1 : ℕ) : A) = 0 := by
      rw [← nsmul_one, map_nsmul, Derivation.map_one_eq_zero, smul_zero]
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hnatcast,
      smul_zero, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hcast : ((k - 1 : ℕ) : A) + ((l + 1 : ℕ) : A) = ((l + k : ℕ) : A) := by
      have hnat : (k - 1) + (l + 1) = l + k := by omega
      rw [← Nat.cast_add, hnat]
    rw [← hcast]
    ring
  have hsum_split :
      t k * (dzbar v - μ 2 * dz v + ((k - 1 : ℕ) : A) * dz (μ 2) * v) +
          (∑ l ∈ Finset.Icc 1 (n - k),
            t (k + l) *
              (((k - 1 : ℕ) : A) * dz (μ (l + 2)) * v - ((l + 1 : ℕ) : A) * μ (l + 2) * dz v)) -
          dzbar (t k * v) + dz (μ 2 * t k * v) +
          ∑ l ∈ Finset.Icc 1 (n - k),
            dz (((l + 1 : ℕ) : A) * μ (l + 2) * t (k + l) * v) =
        (t k * (dzbar v - μ 2 * dz v + ((k - 1 : ℕ) : A) * dz (μ 2) * v) -
            dzbar (t k * v) + dz (μ 2 * t k * v)) +
          ((∑ l ∈ Finset.Icc 1 (n - k),
            t (k + l) *
              (((k - 1 : ℕ) : A) * dz (μ (l + 2)) * v - ((l + 1 : ℕ) : A) * μ (l + 2) * dz v)) +
            ∑ l ∈ Finset.Icc 1 (n - k),
              dz (((l + 1 : ℕ) : A) * μ (l + 2) * t (k + l) * v)) := by
    ring
  rw [hsum_split, ← Finset.sum_add_distrib, hdiag, hoff, ← Finset.mul_sum, ← mul_add]

end Complex
