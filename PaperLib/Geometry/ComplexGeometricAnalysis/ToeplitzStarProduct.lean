module

public import PaperLib.Algebra.QuantizationMomentumMap.FormalStar
public import PaperLib.Geometry.ComplexGeometricAnalysis.SzegoKernel
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Filtered Toeplitz Operator Algebras, Asymptotic Star Products, and Dyadic Norm Bounds

Algebraic, Hilbert-space, and equivariant measure-theoretic foundations for Toeplitz quantization
and asymptotic star products:
1. Order-filtered algebras (`Algebra.IsOrderFiltration`), smoothing ideals
   (`Algebra.smoothingIdeal`), order-shifted calculi (`Algebra.orderShift`), Gerstenhaber
   associativity and `LinearMap.IsStarProductCoeffs` bridges in degree-indexed and commuting
   Reeb-inverse (`R_hat / H_hat`) settings, and leading-commutator uniqueness at order `-2`.
2. Dyadic Hilbert adjoint-power inequalities (`‖R u‖^(2^(N+1)) ≤ ‖((R†*R)^(2^N)) u‖ * ‖u‖^(…)`)
   in integer-power, `Real.rpow`, and operator-norm forms, a `[Nontrivial]` scaling counterexample
   to dropping `u`, the semiclassical operator-family filtration
   (`ContinuousLinearMap.semiclassicalOrderFiltration`), `O(m^{-2})` commutator bounds,
   semiclassical star-product associativity, and Fourier-eigenspace operator-norm descent.
3. Unitary fixed-point subspaces (`ContinuousLinearMap.unitaryFixedSubspace`), invariant
   projections (`ContinuousLinearMap.invariantProjection`), commutation with invariant subspace,
   Szegő, and Toeplitz projections (`LinearPMap.szegoProjection`, `LinearPMap.toeplitzCompression`),
   bi-invariant Haar localization identities, and stabilizer orbit collapse.
4. Positive and separating `[Nontrivial]` witnesses on `PowerSeries P` and `Polynomial ℂ`.

## Main declarations

- `Algebra.IsOrderFiltration`, `Algebra.smoothingIdeal`, `Algebra.orderShift`,
  `Algebra.isOrderFiltration_orderShift_of_shifted_mul`,
  `Algebra.starProduct_assoc_of_orderFiltered`, `Algebra.isStarProductCoeffs_of_orderFiltered`,
  `Algebra.quantize_assoc_defect_sub_sum_mem_neg_one`, `Algebra.starProduct_assoc_of_reebInverse`,
  `Algebra.isStarProductCoeffs_of_reebInverse`, `Algebra.eq_zero_of_inv_mul_quantize_mem_neg_two`,
  `Algebra.commutator_coeff_one_eq`, `Algebra.commutator_coeff_one_eq_I_smul`
- `ContinuousLinearMap.norm_sq_le_norm_adjoint_mul_mul_norm`,
  `ContinuousLinearMap.norm_pow_two_pow_le_of_adjoint_eq`,
  `ContinuousLinearMap.norm_pow_two_pow_succ_le`,
  `ContinuousLinearMap.norm_sq_le_rpow_adjoint_mul_pow`,
  `ContinuousLinearMap.opNorm_le_rpow_adjoint_mul_pow`,
  `ContinuousLinearMap.exists_not_norm_sq_le_opNorm_rpow_mul_norm_rpow`,
  `ContinuousLinearMap.semiclassicalOrderFiltration`,
  `ContinuousLinearMap.isOrderFiltration_semiclassicalOrderFiltration`,
  `ContinuousLinearMap.commutator_norm_bound_of_semiclassical_expansion`,
  `ContinuousLinearMap.starProduct_assoc_of_semiclassical_expansion`,
  `ContinuousLinearMap.isStarProductCoeffs_of_semiclassical_expansion`,
  `ContinuousLinearMap.opNorm_semiclassical_expansion_of_eigenspace_bound`
- `ContinuousLinearMap.unitaryFixedSubspace`, `ContinuousLinearMap.invariantProjection`,
  `ContinuousLinearMap.invariantProjection_comm_starProjection`,
  `ContinuousLinearMap.inf_unitaryFixedSubspace_starProjection`,
  `ContinuousLinearMap.invariantProjection_comm_of_unitary_comm`,
  `LinearPMap.invariantProjection_comm_szegoProjection`,
  `LinearPMap.harmonicSubspace_inf_unitaryFixedSubspace_starProjection`,
  `LinearPMap.invariantProjection_comm_toeplitzCompression`
- `MeasureTheory.haarConjugationAvg`, `MeasureTheory.haarConjugationAvg_conj`,
  `MeasureTheory.integral_conj_bump_mul_left_inv_eq_mul_left`,
  `MeasureTheory.integral_conj_bump_mul_left_inv_eq_mul_right`,
  `MeasureTheory.integral_conj_bump_mul_left_eq_mul_right`,
  `MeasureTheory.integral_conj_bump_stabilizer_eq`,
  `MeasureTheory.sum_stabilizer_integral_conj_bump`
- `Algebra.powerSeriesOrderFiltration`, `Algebra.isOrderFiltration_powerSeriesOrderFiltration`,
  `Algebra.exists_nontrivial_orderFiltered_starProduct`,
  `Algebra.not_isOrderFiltration_orderShift_one_powerSeries`,
  `Algebra.leadingMonomial`, `Algebra.leadingAdd`, `Algebra.leadingAdd_add_neg_ne`,
  `Algebra.leadingAdd_not_assoc`
-/

public section
open scoped InnerProductSpace

/-! ## 1. Order-Filtered Operator Algebras and Asymptotic Star Products -/

namespace Algebra

section OrderFiltration
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- An integer-indexed family `F : ℤ → Submodule R A` is an **order filtration** on an `R`-algebra
`A` if it is monotone (`k ≤ l → F k ≤ F l`) and submultiplicative (`F k * F l ⊆ F (k + l)`). -/
def IsOrderFiltration (F : ℤ → Submodule R A) : Prop :=
  (∀ {k l : ℤ}, k ≤ l → F k ≤ F l) ∧
    (∀ {k l : ℤ} {a b : A}, a ∈ F k → b ∈ F l → a * b ∈ F (k + l))

/-- Definitional unfolding of `Algebra.IsOrderFiltration`. -/
theorem isOrderFiltration_def (F : ℤ → Submodule R A) :
    IsOrderFiltration F = ((∀ {k l : ℤ}, k ≤ l → F k ≤ F l) ∧
      (∀ {k l : ℤ} {a b : A}, a ∈ F k → b ∈ F l → a * b ∈ F (k + l))) := by rfl

/-- Characterization of `Algebra.IsOrderFiltration` by monotonicity and submultiplicativity. -/
theorem isOrderFiltration_iff (F : ℤ → Submodule R A) :
    IsOrderFiltration F ↔ (∀ {k l : ℤ}, k ≤ l → F k ≤ F l) ∧
      (∀ {k l : ℤ} {a b : A}, a ∈ F k → b ∈ F l → a * b ∈ F (k + l)) := Iff.rfl

/-- Monotonicity of an order filtration: `k ≤ l → F k ≤ F l`. -/
theorem IsOrderFiltration.mono {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {k l : ℤ} (hkl : k ≤ l) : F k ≤ F l := hF.1 hkl

/-- Elementwise monotonicity of an order filtration. -/
theorem IsOrderFiltration.mem_of_le {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {k l : ℤ} (hkl : k ≤ l) {a : A} (ha : a ∈ F k) : a ∈ F l := hF.1 hkl ha

/-- Multiplicative closure of an order filtration: `a ∈ F k → b ∈ F l → a * b ∈ F (k + l)`. -/
theorem IsOrderFiltration.mul_mem {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {k l : ℤ} {a b : A} (ha : a ∈ F k) (hb : b ∈ F l) : a * b ∈ F (k + l) := hF.2 ha hb

/-- Positive natural powers of an element of order `k` have order `(n + 1) * k`. -/
theorem IsOrderFiltration.pow_succ_mem {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {k : ℤ} {a : A} (ha : a ∈ F k) : ∀ n : ℕ, a ^ (n + 1) ∈ F (((n + 1 : ℕ) : ℤ) * k)
  | 0 => by simpa using ha
  | n + 1 => by
    rw [pow_succ]; have h := hF.mul_mem (hF.pow_succ_mem ha n) ha
    rwa [show (((n + 1 : ℕ) : ℤ) * k + k) = (((n + 2 : ℕ) : ℤ) * k) by push_cast; ring] at h

/-- Natural powers of an element of order `k` have order `n * k` whenever `1 ∈ F 0`. -/
theorem IsOrderFiltration.pow_mem {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    (h1 : (1 : A) ∈ F 0) {k : ℤ} {a : A} (ha : a ∈ F k) :
    ∀ n : ℕ, a ^ n ∈ F ((n : ℤ) * k)
  | 0 => by simpa using h1
  | n + 1 => hF.pow_succ_mem ha n

/-- The **smoothing ideal** `⨅ k : ℤ, F k` of an integer-indexed filtration `F`. -/
def smoothingIdeal (F : ℤ → Submodule R A) : Submodule R A := ⨅ k : ℤ, F k

/-- Definitional unfolding of `Algebra.smoothingIdeal`. -/
theorem smoothingIdeal_def (F : ℤ → Submodule R A) : smoothingIdeal F = ⨅ k : ℤ, F k := by rfl

@[simp, grind =] theorem mem_smoothingIdeal_iff (F : ℤ → Submodule R A) {a : A} :
    a ∈ smoothingIdeal F ↔ ∀ k : ℤ, a ∈ F k := by rw [smoothingIdeal_def, Submodule.mem_iInf]

/-- Left multiplication by an element of `F k` preserves `smoothingIdeal F`. -/
theorem IsOrderFiltration.mul_mem_smoothingIdeal_left {F : ℤ → Submodule R A}
    (hF : IsOrderFiltration F) {k : ℤ} {a b : A} (ha : a ∈ F k) (hb : b ∈ smoothingIdeal F) :
    a * b ∈ smoothingIdeal F := by
  rw [mem_smoothingIdeal_iff] at hb ⊢
  intro m; have h := hF.mul_mem ha (hb (m - k)); rwa [add_sub_cancel] at h

/-- Right multiplication by an element of `F k` preserves `smoothingIdeal F`. -/
theorem IsOrderFiltration.mul_mem_smoothingIdeal_right {F : ℤ → Submodule R A}
    (hF : IsOrderFiltration F) {k : ℤ} {a b : A} (ha : a ∈ smoothingIdeal F) (hb : b ∈ F k) :
    a * b ∈ smoothingIdeal F := by
  rw [mem_smoothingIdeal_iff] at ha ⊢
  intro m; have h := hF.mul_mem (ha (m - k)) hb; rwa [sub_add_cancel] at h

/-- `smoothingIdeal F` is closed under multiplication. -/
theorem IsOrderFiltration.mul_mem_smoothingIdeal {F : ℤ → Submodule R A}
    (hF : IsOrderFiltration F) {a b : A}
    (ha : a ∈ smoothingIdeal F) (hb : b ∈ smoothingIdeal F) : a * b ∈ smoothingIdeal F :=
  hF.mul_mem_smoothingIdeal_left ((mem_smoothingIdeal_iff F).mp ha 0) hb

/-- The **order-shifted filtration** `k ↦ F (n + k)` for calculi with
`F k * F l ⊆ F (k + l - n)`. -/
def orderShift (F : ℤ → Submodule R A) (n : ℤ) : ℤ → Submodule R A := fun k ↦ F (n + k)

/-- Definitional unfolding of `Algebra.orderShift`. -/
theorem orderShift_def (F : ℤ → Submodule R A) (n : ℤ) :
    orderShift F n = fun k ↦ F (n + k) := by rfl

@[simp, grind =] theorem orderShift_apply (F : ℤ → Submodule R A) (n k : ℤ) :
    orderShift F n k = F (n + k) := by rfl

@[grind =] theorem mem_orderShift_iff (F : ℤ → Submodule R A) (n k : ℤ) {a : A} :
    a ∈ orderShift F n k ↔ a ∈ F (n + k) := Iff.rfl

/-- A monotone filtration `F` satisfying `F k * F l ⊆ F (k + l - n)` becomes an
`IsOrderFiltration` after shifting by `n`. -/
theorem isOrderFiltration_orderShift_of_shifted_mul {F : ℤ → Submodule R A} {n : ℤ}
    (hmono : ∀ {k l : ℤ}, k ≤ l → F k ≤ F l)
    (hmul : ∀ {k l : ℤ} {a b : A}, a ∈ F k → b ∈ F l → a * b ∈ F (k + l - n)) :
    IsOrderFiltration (orderShift F n) := by
  refine ⟨fun {k l} hkl ↦ hmono (by omega), fun {k l a b} ha hb ↦ ?_⟩
  have h := hmul ha hb; rwa [show n + k + (n + l) - n = n + (k + l) by omega] at h

@[simp, grind =] theorem smoothingIdeal_orderShift (F : ℤ → Submodule R A) (n : ℤ) :
    smoothingIdeal (orderShift F n) = smoothingIdeal F := by
  ext a; simp only [mem_smoothingIdeal_iff, mem_orderShift_iff]
  exact ⟨fun h k ↦ by simpa [add_sub_cancel] using h (k - n), fun h k ↦ h (n + k)⟩

end OrderFiltration

section DirectStarAssoc
variable {R P A : Type*} [CommRing R] [CommRing P] [Algebra R P] [Ring A] [Algebra R A]

private lemma sum_antidiagonal_double_sum {M : Type*} [AddCommMonoid M]
    (k : ℕ) (f : ℕ → ℕ → M) :
    ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1), f l j =
      ∑ m ∈ Finset.range (k + 1), ∑ i ∈ Finset.antidiagonal m, f i.1 i.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, (x.2, x.1)⟩) (fun y ↦ ⟨y.2.2, y.2.1⟩)
    (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, by omega⟩
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hy ⊢
    exact ⟨by omega, by omega⟩
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)

private lemma triple_mul_expansion_aux {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {T : ℕ → P →ₗ[R] A} {C : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hT_mem : ∀ (d : ℕ) (a : P), T d a ∈ F (-(d : ℤ)))
    (hT_mul : ∀ (d e N : ℕ) (a b : P),
      T d a * T e b - ∑ j ∈ Finset.range (N + 1), T (d + e + j) (C j a b) ∈
        F (-((d + e + N + 1 : ℕ) : ℤ)))
    (k : ℕ) (a b c : P) :
    ((T 0 a * T 0 b) * T 0 c -
        ∑ m ∈ Finset.range (k + 1), T m (∑ i ∈ Finset.antidiagonal m, C i.1 (C i.2 a b) c) ∈
      F (-((k + 1 : ℕ) : ℤ))) ∧
    (T 0 a * (T 0 b * T 0 c) -
        ∑ m ∈ Finset.range (k + 1), T m (∑ i ∈ Finset.antidiagonal m, C i.1 a (C i.2 b c)) ∈
      F (-((k + 1 : ℕ) : ℤ))) := by
  have hreidx (g : ℕ → ℕ → P) :
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1), T (j + l) (g l j) =
        ∑ m ∈ Finset.range (k + 1), T m (∑ i ∈ Finset.antidiagonal m, g i.1 i.2) := by
    rw [sum_antidiagonal_double_sum k (fun l j ↦ T (j + l) (g l j))]
    refine Finset.sum_congr rfl fun m _ ↦ by
      rw [map_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [show i.2 + i.1 = m by rw [add_comm]; exact Finset.mem_antidiagonal.mp hi]
  constructor
  · have h1 : (T 0 a * T 0 b - ∑ j ∈ Finset.range (k + 1), T j (C j a b)) * T 0 c ∈
        F (-((k + 1 : ℕ) : ℤ)) := by
      simpa using hF.mul_mem (by simpa using hT_mul 0 0 k a b) (hT_mem 0 c)
    have h2 : ∑ j ∈ Finset.range (k + 1), (T j (C j a b) * T 0 c -
        ∑ l ∈ Finset.range (k - j + 1), T (j + l) (C l (C j a b) c)) ∈
        F (-((k + 1 : ℕ) : ℤ)) :=
      Submodule.sum_mem _ fun j hj ↦ by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : j + (k - j) + 1 = k + 1 := by omega
        simpa only [add_zero, hexp] using hT_mul j 0 (k - j) (C j a b) c
    have hsum := (F (-((k + 1 : ℕ) : ℤ))).add_mem h1 h2
    rwa [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, hreidx (fun l j ↦ C l (C j a b) c),
      sub_add_sub_cancel] at hsum
  · have h1 : T 0 a * (T 0 b * T 0 c - ∑ j ∈ Finset.range (k + 1), T j (C j b c)) ∈
        F (-((k + 1 : ℕ) : ℤ)) := by
      simpa using hF.mul_mem (hT_mem 0 a) (by simpa using hT_mul 0 0 k b c)
    have h2 : ∑ j ∈ Finset.range (k + 1), (T 0 a * T j (C j b c) -
        ∑ l ∈ Finset.range (k - j + 1), T (j + l) (C l a (C j b c))) ∈
        F (-((k + 1 : ℕ) : ℤ)) :=
      Submodule.sum_mem _ fun j hj ↦ by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : j + (k - j) + 1 = k + 1 := by omega
        simpa only [zero_add, hexp] using hT_mul 0 j (k - j) a (C j b c)
    have hsum := (F (-((k + 1 : ℕ) : ℤ))).add_mem h1 h2
    rwa [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, hreidx (fun l j ↦ C l a (C j b c)),
      sub_add_sub_cancel] at hsum

/-- **Direct order-filtered asymptotic star-product associativity**: a degree-indexed quantization
`T : ℕ → P →ₗ[R] A` into an order-filtered algebra `(A, F)` with principal-symbol injectivity
induces Gerstenhaber-associative cochains `C` at every order `k`. -/
theorem starProduct_assoc_of_orderFiltered
    {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {T : ℕ → P →ₗ[R] A} {C : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hT_mem : ∀ (d : ℕ) (a : P), T d a ∈ F (-(d : ℤ)))
    (hT_inj : ∀ (d : ℕ) (a : P), T d a ∈ F (-((d + 1 : ℕ) : ℤ)) → a = 0)
    (hT_mul : ∀ (d e N : ℕ) (a b : P),
      T d a * T e b - ∑ j ∈ Finset.range (N + 1), T (d + e + j) (C j a b) ∈
        F (-((d + e + N + 1 : ℕ) : ℤ)))
    (k : ℕ) (a b c : P) :
    ∑ i ∈ Finset.antidiagonal k, C i.1 (C i.2 a b) c =
      ∑ i ∈ Finset.antidiagonal k, C i.1 a (C i.2 b c) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨hL, hR⟩ := triple_mul_expansion_aux hF hT_mem hT_mul k a b c
    have hdiff := (F (-((k + 1 : ℕ) : ℤ))).sub_mem hR hL
    rw [mul_assoc, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun m hm ↦ by rw [ih m (Finset.mem_range.mp hm), sub_self]),
      zero_add, ← map_sub] at hdiff
    exact sub_eq_zero.mp (hT_inj k _ hdiff)

/-- Bridge from an order-filtered asymptotic expansion to `LinearMap.IsStarProductCoeffs`. -/
theorem isStarProductCoeffs_of_orderFiltered
    {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {T : ℕ → P →ₗ[R] A} {C : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hT_mem : ∀ (d : ℕ) (a : P), T d a ∈ F (-(d : ℤ)))
    (hT_inj : ∀ (d : ℕ) (a : P), T d a ∈ F (-((d + 1 : ℕ) : ℤ)) → a = 0)
    (hT_mul : ∀ (d e N : ℕ) (a b : P),
      T d a * T e b - ∑ j ∈ Finset.range (N + 1), T (d + e + j) (C j a b) ∈
        F (-((d + e + N + 1 : ℕ) : ℤ)))
    (hC0 : C 0 = LinearMap.mul R P) (h1L : ∀ m a, C (m + 1) 1 a = 0)
    (h1R : ∀ m a, C (m + 1) a 1 = 0) :
    LinearMap.IsStarProductCoeffs C :=
  LinearMap.isStarProductCoeffs_iff.mpr
    ⟨hC0, h1L, h1R, fun k a b c ↦
      starProduct_assoc_of_orderFiltered hF hT_mem hT_inj hT_mul k a b c⟩

end DirectStarAssoc

section ReebInverseStarAssoc
variable {R P A : Type*} [CommRing R] [CommRing P] [Algebra R P] [Ring A] [Algebra R A]

private lemma pow_mul_smoothingIdeal {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {x : A} {k : ℤ} (hx : x ∈ F k) {s : A} (hs : s ∈ smoothingIdeal F) (m : ℕ) :
    x ^ m * s ∈ smoothingIdeal F ∧ s * x ^ m ∈ smoothingIdeal F := by
  cases m with
  | zero => simpa using hs
  | succ m =>
    exact ⟨hF.mul_mem_smoothingIdeal_left (hF.pow_succ_mem hx m) hs,
      hF.mul_mem_smoothingIdeal_right hs (hF.pow_succ_mem hx m)⟩

private lemma pow_mul_mem_order {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {x : A} {k : ℤ} (hx : x ∈ F k) {y : A} {d : ℤ} (hy : y ∈ F d) :
    ∀ m : ℕ, x ^ m * y ∈ F ((m : ℤ) * k + d)
  | 0 => by simpa using hy
  | m + 1 => hF.mul_mem (hF.pow_succ_mem hx m) hy

private lemma reeb_pow_mul_inv_pow_sub_mem_smoothingIdeal
    {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {R_hat H_hat : A} (hR : R_hat ∈ F 1) (hH : H_hat ∈ F (-1))
    (hRH : R_hat * H_hat - 1 ∈ smoothingIdeal F) {x : A} (hx : x ∈ F 0) :
    ∀ (j l : ℕ), j ≤ l → R_hat ^ l * (H_hat ^ j * x) - R_hat ^ (l - j) * x ∈ smoothingIdeal F
  | 0, _, _ => by simp
  | _ + 1, 0, hle => by omega
  | j + 1, l + 1, hle => by
    have hsum := (smoothingIdeal F).add_mem
      (pow_mul_smoothingIdeal hF hR
        (hF.mul_mem_smoothingIdeal_right hRH (pow_mul_mem_order hF hH hx j)) l).1
      (reeb_pow_mul_inv_pow_sub_mem_smoothingIdeal hF hR hH hRH hx j l (Nat.le_of_succ_le_succ hle))
    rwa [show R_hat ^ l * ((R_hat * H_hat - 1) * (H_hat ^ j * x)) +
        (R_hat ^ l * (H_hat ^ j * x) - R_hat ^ (l - j) * x) =
        R_hat ^ (l + 1) * (H_hat ^ (j + 1) * x) - R_hat ^ (l + 1 - (j + 1)) * x by
      rw [Nat.succ_sub_succ_eq_sub, pow_succ R_hat l, pow_succ' H_hat j]; noncomm_ring] at hsum

private lemma reeb_pow_comm_mem_smoothingIdeal
    {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {R_hat a : A} (hR : R_hat ∈ F 1) (hcomm : R_hat * a - a * R_hat ∈ smoothingIdeal F) :
    ∀ m : ℕ, R_hat ^ m * a - a * R_hat ^ m ∈ smoothingIdeal F
  | 0 => by simp
  | m + 1 => by
    have hsum := (smoothingIdeal F).add_mem
      (hF.mul_mem_smoothingIdeal_left hR (reeb_pow_comm_mem_smoothingIdeal hF hR hcomm m))
      (pow_mul_smoothingIdeal hF hR hcomm m).2
    rwa [show R_hat * (R_hat ^ m * a - a * R_hat ^ m) + (R_hat * a - a * R_hat) * R_hat ^ m =
        R_hat ^ (m + 1) * a - a * R_hat ^ (m + 1) by
      rw [pow_succ' R_hat m]; noncomm_ring] at hsum

private lemma quantize_coeff_sub_reeb_expansion_mem_neg_one
    {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {R_hat H_hat : A} (hR : R_hat ∈ F 1) (hH : H_hat ∈ F (-1))
    (hRH : R_hat * H_hat - 1 ∈ smoothingIdeal F)
    {T : P →ₗ[R] A} {C : ℕ → P →ₗ[R] P →ₗ[R] P} (hT_mem : ∀ f : P, T f ∈ F 0)
    (hT_mul : ∀ (N : ℕ) (f g : P),
      T f * T g - ∑ j ∈ Finset.range (N + 1), H_hat ^ j * T (C j f g) ∈ F (-((N + 1 : ℕ) : ℤ)))
    (l : ℕ) (f g : P) :
    T (C l f g) -
        (R_hat ^ l * (T f * T g) - ∑ s ∈ Finset.range l, R_hat ^ (l - s) * T (C s f g)) ∈
      F (-1) := by
  have herr : R_hat ^ l * (T f * T g - ∑ j ∈ Finset.range (l + 1), H_hat ^ j * T (C j f g)) ∈
      F (-1) := by
    have h := pow_mul_mem_order hF hR (hT_mul l f g) l
    rwa [show (l : ℤ) * 1 + -((l + 1 : ℕ) : ℤ) = -1 by push_cast; ring] at h
  have hcancel : ∑ j ∈ Finset.range (l + 1),
      (R_hat ^ l * (H_hat ^ j * T (C j f g)) - R_hat ^ (l - j) * T (C j f g)) ∈ F (-1) :=
    Submodule.sum_mem _ fun j hj ↦ (mem_smoothingIdeal_iff F).mp
      (reeb_pow_mul_inv_pow_sub_mem_smoothingIdeal hF hR hH hRH (hT_mem _) j l
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (-1)
  have hneg := (F (-1)).neg_mem ((F (-1)).add_mem herr hcancel)
  rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, sub_add_sub_cancel,
    Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at hneg
  rwa [show -(R_hat ^ l * (T f * T g) -
      (∑ x ∈ Finset.range l, R_hat ^ (l - x) * T (C x f g) + T (C l f g))) =
      T (C l f g) - (R_hat ^ l * (T f * T g) -
        ∑ s ∈ Finset.range l, R_hat ^ (l - s) * T (C s f g)) by abel] at hneg

private lemma double_sum_reeb_reindex {M : Type*} [AddCommMonoid M]
    (k : ℕ) (g : ℕ → ℕ → ℕ → M) :
    ∑ l ∈ Finset.range (k + 1), ∑ s ∈ Finset.range l, g (l - s) s (k - l) =
      ∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.antidiagonal (k - r), g r i.1 i.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.1 - x.2, (x.2, k - x.1)⟩) (fun y ↦ ⟨y.2.1 + y.1, y.2.1⟩)
    (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc, Finset.mem_antidiagonal] at hy ⊢
    exact ⟨by omega, by omega⟩
  · simp only [Finset.mem_sigma, Finset.mem_range] at hx
    exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_antidiagonal] at hy
    exact Sigma.ext (by dsimp only; omega) (heq_of_eq (Prod.ext rfl (by dsimp only; omega)))

private lemma sum_range_shift_sub {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → ℕ → M) :
    ∑ l ∈ Finset.range (k + 1), f l (k - l) = f 0 k + ∑ s ∈ Finset.range k, f (k - s) s := by
  rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]; congr 1
  refine Finset.sum_nbij' (fun l ↦ k - (l + 1)) (fun s ↦ k - (s + 1))
    (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega))
    (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega))
    (fun l hl ↦ by have := Finset.mem_range.mp hl; omega)
    (fun s hs ↦ by have := Finset.mem_range.mp hs; omega)
    (fun l hl ↦ by have := Finset.mem_range.mp hl; rw [show k - (k - (l + 1)) = l + 1 by omega])

/-- **Double-sum reduction for Reeb-inverse asymptotic star products**: under Gerstenhaber
associativity below order `k`, the quantized associativity defect at order `k` reduces modulo
`F (-1)` to the single-sum difference of `R_hat^l`-weighted compositions. -/
theorem quantize_assoc_defect_sub_sum_mem_neg_one
    {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {R_hat H_hat : A} (hR : R_hat ∈ F 1) (hH : H_hat ∈ F (-1))
    (hRH : R_hat * H_hat - 1 ∈ smoothingIdeal F)
    {T : P →ₗ[R] A} {C : ℕ → P →ₗ[R] P →ₗ[R] P} (hT_mem : ∀ f : P, T f ∈ F 0)
    (hT_mul : ∀ (N : ℕ) (f g : P),
      T f * T g - ∑ j ∈ Finset.range (N + 1), H_hat ^ j * T (C j f g) ∈ F (-((N + 1 : ℕ) : ℤ)))
    (k : ℕ) (a b c : P)
    (hIH : ∀ m < k, ∑ i ∈ Finset.antidiagonal m, C i.1 (C i.2 a b) c =
      ∑ i ∈ Finset.antidiagonal m, C i.1 a (C i.2 b c)) :
    T (∑ i ∈ Finset.antidiagonal k, C i.1 a (C i.2 b c) -
        ∑ i ∈ Finset.antidiagonal k, C i.1 (C i.2 a b) c) -
      (∑ l ∈ Finset.range (k + 1), R_hat ^ l * (T a * T (C (k - l) b c)) -
        ∑ l ∈ Finset.range (k + 1), R_hat ^ l * (T (C (k - l) a b) * T c)) ∈ F (-1) := by
  have hsub := (F (-1)).sub_mem
    (Submodule.sum_mem (F (-1)) fun l (_ : l ∈ Finset.range (k + 1)) ↦
      quantize_coeff_sub_reeb_expansion_mem_neg_one hF hR hH hRH hT_mem hT_mul l a (C (k - l) b c))
    (Submodule.sum_mem (F (-1)) fun l (_ : l ∈ Finset.range (k + 1)) ↦
      quantize_coeff_sub_reeb_expansion_mem_neg_one hF hR hH hRH hT_mem hT_mul l (C (k - l) a b) c)
  have hdouble :
      ∑ l ∈ Finset.range (k + 1), ∑ s ∈ Finset.range l,
          R_hat ^ (l - s) * T (C s a (C (k - l) b c)) =
        ∑ l ∈ Finset.range (k + 1), ∑ s ∈ Finset.range l,
          R_hat ^ (l - s) * T (C s (C (k - l) a b) c) := by
    rw [double_sum_reeb_reindex k (fun r s t ↦ R_hat ^ r * T (C s a (C t b c))),
      double_sum_reeb_reindex k (fun r s t ↦ R_hat ^ r * T (C s (C t a b) c))]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, ← map_sum, (hIH (k - r) (by omega)).symm]
  simp only [Finset.sum_sub_distrib] at hsub
  rw [← map_sum, ← map_sum,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ C i a (C j b c)) k,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ C i (C j a b) c) k,
    hdouble] at hsub
  rwa [show T (∑ i ∈ Finset.antidiagonal k, C i.1 a (C i.2 b c)) -
      (∑ l ∈ Finset.range (k + 1), R_hat ^ l * (T a * T (C (k - l) b c)) -
        ∑ l ∈ Finset.range (k + 1), ∑ s ∈ Finset.range l,
          R_hat ^ (l - s) * T (C s (C (k - l) a b) c)) -
      (T (∑ i ∈ Finset.antidiagonal k, C i.1 (C i.2 a b) c) -
        (∑ l ∈ Finset.range (k + 1), R_hat ^ l * (T (C (k - l) a b) * T c) -
          ∑ l ∈ Finset.range (k + 1), ∑ s ∈ Finset.range l,
            R_hat ^ (l - s) * T (C s (C (k - l) a b) c))) =
      T (∑ i ∈ Finset.antidiagonal k, C i.1 a (C i.2 b c) -
          ∑ i ∈ Finset.antidiagonal k, C i.1 (C i.2 a b) c) -
        (∑ l ∈ Finset.range (k + 1), R_hat ^ l * (T a * T (C (k - l) b c)) -
          ∑ l ∈ Finset.range (k + 1), R_hat ^ l * (T (C (k - l) a b) * T c)) by
    rw [map_sub]; abel] at hsub

/-- **Commuting Reeb-inverse asymptotic star-product associativity**: given `R_hat ∈ F 1`,
`H_hat ∈ F (-1)` with `R_hat * H_hat - 1 ∈ smoothingIdeal F`, `R_hat` commuting with `T f` modulo
`smoothingIdeal F`, `T f ∈ F (-1) → f = 0`, and `T f * T g - ∑ H_hat^j T (C j f g) ∈ F (-(N+1))`,
`C` satisfies Gerstenhaber's associativity identity at every order `k`. -/
theorem starProduct_assoc_of_reebInverse
    {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {R_hat H_hat : A} (hR : R_hat ∈ F 1) (hH : H_hat ∈ F (-1))
    (hRH : R_hat * H_hat - 1 ∈ smoothingIdeal F)
    {T : P →ₗ[R] A} {C : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hcomm : ∀ f : P, R_hat * T f - T f * R_hat ∈ smoothingIdeal F)
    (hT_mem : ∀ f : P, T f ∈ F 0) (hT_inj : ∀ f : P, T f ∈ F (-1) → f = 0)
    (hT_mul : ∀ (N : ℕ) (f g : P),
      T f * T g - ∑ j ∈ Finset.range (N + 1), H_hat ^ j * T (C j f g) ∈ F (-((N + 1 : ℕ) : ℤ)))
    (k : ℕ) (a b c : P) :
    ∑ i ∈ Finset.antidiagonal k, C i.1 (C i.2 a b) c =
      ∑ i ∈ Finset.antidiagonal k, C i.1 a (C i.2 b c) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hred := quantize_assoc_defect_sub_sum_mem_neg_one hF hR hH hRH hT_mem hT_mul k a b c ih
    have hRtel : ∑ l ∈ Finset.range (k + 1), R_hat ^ l * (T a * T (C (k - l) b c)) -
        R_hat ^ k * (T a * (T b * T c)) ∈ F (-1) := by
      have hmul : T a * (T (C k b c) - (R_hat ^ k * (T b * T c) -
          ∑ s ∈ Finset.range k, R_hat ^ (k - s) * T (C s b c))) ∈ F (-1) := by
        simpa using hF.mul_mem (hT_mem a)
          (quantize_coeff_sub_reeb_expansion_mem_neg_one hF hR hH hRH hT_mem hT_mul k b c)
      have hcl : (R_hat ^ k * T a - T a * R_hat ^ k) * (T b * T c) ∈ F (-1) :=
        (mem_smoothingIdeal_iff F).mp (hF.mul_mem_smoothingIdeal_right
          (reeb_pow_comm_mem_smoothingIdeal hF hR (hcomm a) k)
          (by simpa using hF.mul_mem (hT_mem b) (hT_mem c))) (-1)
      have hcs : ∑ s ∈ Finset.range k,
          (R_hat ^ (k - s) * T a - T a * R_hat ^ (k - s)) * T (C s b c) ∈ F (-1) :=
        Submodule.sum_mem _ fun s _ ↦ (mem_smoothingIdeal_iff F).mp
          (hF.mul_mem_smoothingIdeal_right
            (reeb_pow_comm_mem_smoothingIdeal hF hR (hcomm a) (k - s)) (hT_mem _)) (-1)
      have hcomb := (F (-1)).add_mem ((F (-1)).sub_mem hmul hcl) hcs
      rwa [show T a * (T (C k b c) - (R_hat ^ k * (T b * T c) -
          ∑ s ∈ Finset.range k, R_hat ^ (k - s) * T (C s b c))) -
        (R_hat ^ k * T a - T a * R_hat ^ k) * (T b * T c) +
        ∑ s ∈ Finset.range k, (R_hat ^ (k - s) * T a - T a * R_hat ^ (k - s)) * T (C s b c) =
        ∑ l ∈ Finset.range (k + 1), R_hat ^ l * (T a * T (C (k - l) b c)) -
          R_hat ^ k * (T a * (T b * T c)) by
        rw [sum_range_shift_sub k (fun r s ↦ R_hat ^ r * (T a * T (C s b c))), pow_zero, one_mul]
        simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]; abel]
        at hcomb
    have hLtel : ∑ l ∈ Finset.range (k + 1), R_hat ^ l * (T (C (k - l) a b) * T c) -
        R_hat ^ k * ((T a * T b) * T c) ∈ F (-1) := by
      have hmul : (T (C k a b) - (R_hat ^ k * (T a * T b) -
          ∑ s ∈ Finset.range k, R_hat ^ (k - s) * T (C s a b))) * T c ∈ F (-1) := by
        simpa using hF.mul_mem
          (quantize_coeff_sub_reeb_expansion_mem_neg_one hF hR hH hRH hT_mem hT_mul k a b)
          (hT_mem c)
      rwa [show (T (C k a b) - (R_hat ^ k * (T a * T b) -
          ∑ s ∈ Finset.range k, R_hat ^ (k - s) * T (C s a b))) * T c =
        ∑ l ∈ Finset.range (k + 1), R_hat ^ l * (T (C (k - l) a b) * T c) -
          R_hat ^ k * ((T a * T b) * T c) by
        rw [sum_range_shift_sub k (fun r s ↦ R_hat ^ r * (T (C s a b) * T c)), pow_zero, one_mul]
        simp only [sub_mul, Finset.sum_mul, mul_assoc]; abel] at hmul
    have htot := (F (-1)).add_mem hred ((F (-1)).sub_mem hRtel hLtel)
    rw [mul_assoc (T a) (T b) (T c), sub_sub_sub_cancel_right, sub_add_cancel] at htot
    exact (sub_eq_zero.mp (hT_inj _ htot)).symm

/-- Bridge from a commuting Reeb-inverse asymptotic expansion to `LinearMap.IsStarProductCoeffs`. -/
theorem isStarProductCoeffs_of_reebInverse
    {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {R_hat H_hat : A} (hR : R_hat ∈ F 1) (hH : H_hat ∈ F (-1))
    (hRH : R_hat * H_hat - 1 ∈ smoothingIdeal F)
    {T : P →ₗ[R] A} {C : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hcomm : ∀ f : P, R_hat * T f - T f * R_hat ∈ smoothingIdeal F)
    (hT_mem : ∀ f : P, T f ∈ F 0) (hT_inj : ∀ f : P, T f ∈ F (-1) → f = 0)
    (hT_mul : ∀ (N : ℕ) (f g : P),
      T f * T g - ∑ j ∈ Finset.range (N + 1), H_hat ^ j * T (C j f g) ∈ F (-((N + 1 : ℕ) : ℤ)))
    (hC0 : C 0 = LinearMap.mul R P) (h1L : ∀ m a, C (m + 1) 1 a = 0)
    (h1R : ∀ m a, C (m + 1) a 1 = 0) :
    LinearMap.IsStarProductCoeffs C :=
  LinearMap.isStarProductCoeffs_iff.mpr
    ⟨hC0, h1L, h1R, fun k a b c ↦
      starProduct_assoc_of_reebInverse hF hR hH hRH hcomm hT_mem hT_inj hT_mul k a b c⟩

end ReebInverseStarAssoc

section LeadingCommutator

/-- If `R_hat ∈ F 1` is an approximate left inverse to `H_hat` modulo `F (-1)`, then
principal-symbol injectivity at order `-1` implies injectivity of `c ↦ H_hat * T c` at order `-2`.
-/
theorem eq_zero_of_inv_mul_quantize_mem_neg_two
    {R P A : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Ring A] [Algebra R A]
    {F : ℤ → Submodule R A} (hF : IsOrderFiltration F)
    {R_hat H_hat : A} (hR : R_hat ∈ F 1) (hRH : R_hat * H_hat - 1 ∈ F (-1))
    {T : P →ₗ[R] A} {c : P} (hTc : T c ∈ F 0) (hT_inj : T c ∈ F (-1) → c = 0)
    (hH : H_hat * T c ∈ F (-2)) : c = 0 := by
  have h1 : R_hat * (H_hat * T c) ∈ F (-1) := by
    have h := hF.mul_mem hR hH; rwa [show (1 : ℤ) + -2 = -1 by norm_num] at h
  have h2 : (R_hat * H_hat - 1) * T c ∈ F (-1) := by simpa using hF.mul_mem hRH hTc
  have hsub := (F (-1)).sub_mem h1 h2
  rw [show R_hat * (H_hat * T c) - (R_hat * H_hat - 1) * T c = T c by noncomm_ring] at hsub
  exact hT_inj hsub

/-- **Leading-commutator uniqueness**: if `[T a, T b]` agrees with `H_hat * T d` modulo `F (-2)`,
the two-term expansions of `T a * T b` and `T b * T a` share `C 0 a b = C 0 b a`, and
`c ↦ H_hat * T c` is injective modulo `F (-2)`, then `C 1 a b - C 1 b a = d`. -/
theorem commutator_coeff_one_eq
    {R P A : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Ring A] [Algebra R A]
    {F : ℤ → Submodule R A} {H_hat : A}
    {T : P →ₗ[R] A} {C : ℕ → P →ₗ[R] P →ₗ[R] P} {a b d : P}
    (hcomm : T a * T b - T b * T a - H_hat * T d ∈ F (-2))
    (hab : T a * T b - (T (C 0 a b) + H_hat * T (C 1 a b)) ∈ F (-2))
    (hba : T b * T a - (T (C 0 b a) + H_hat * T (C 1 b a)) ∈ F (-2))
    (hC0 : C 0 a b = C 0 b a) (hH_inj : ∀ c : P, H_hat * T c ∈ F (-2) → c = 0) :
    C 1 a b - C 1 b a = d := by
  have h2 := (F (-2)).sub_mem hcomm ((F (-2)).sub_mem hab hba)
  rw [show (T a * T b - T b * T a - H_hat * T d) -
      ((T a * T b - (T (C 0 a b) + H_hat * T (C 1 a b))) -
        (T b * T a - (T (C 0 b a) + H_hat * T (C 1 b a)))) =
      H_hat * T (C 1 a b - C 1 b a - d) by
    rw [hC0, map_sub, map_sub, mul_sub, mul_sub]; abel] at h2
  exact sub_eq_zero.mp (hH_inj _ h2)

/-- Complex `Complex.I`-scaled specialization of `Algebra.commutator_coeff_one_eq`. -/
theorem commutator_coeff_one_eq_I_smul
    {P A : Type*} [AddCommGroup P] [Module ℂ P] [Ring A] [Algebra ℂ A]
    {F : ℤ → Submodule ℂ A} {H_hat : A}
    {T : P →ₗ[ℂ] A} {C : ℕ → P →ₗ[ℂ] P →ₗ[ℂ] P} {B : P → P → P} {a b : P}
    (hcomm : T a * T b - T b * T a - H_hat * T (Complex.I • B a b) ∈ F (-2))
    (hab : T a * T b - (T (C 0 a b) + H_hat * T (C 1 a b)) ∈ F (-2))
    (hba : T b * T a - (T (C 0 b a) + H_hat * T (C 1 b a)) ∈ F (-2))
    (hC0 : C 0 a b = C 0 b a) (hH_inj : ∀ c : P, H_hat * T c ∈ F (-2) → c = 0) :
    C 1 a b - C 1 b a = Complex.I • B a b :=
  commutator_coeff_one_eq hcomm hab hba hC0 hH_inj

end LeadingCommutator
end Algebra

/-! ## 2. Dyadic Hilbert Adjoint-Power Bounds and Semiclassical Toeplitz Expansions -/

namespace ContinuousLinearMap

section DyadicAdjointBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Basic adjoint Cauchy–Schwarz step `‖R u‖² ≤ ‖(R† * R) u‖ * ‖u‖`. -/
theorem norm_sq_le_norm_adjoint_mul_mul_norm (R : H →L[ℂ] H) (u : H) :
    ‖R u‖ ^ 2 ≤ ‖(R.adjoint * R) u‖ * ‖u‖ := by
  have hinner : ⟪(R.adjoint * R) u, u⟫_ℂ = ((‖R u‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪R.adjoint (R u), u⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]; norm_cast
  calc
    ‖R u‖ ^ 2 = ‖((‖R u‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    _ = ‖⟪(R.adjoint * R) u, u⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖(R.adjoint * R) u‖ * ‖u‖ := norm_inner_le_norm _ _

private lemma adjoint_pow_eq_self {A : H →L[ℂ] H} (hA : A.adjoint = A) :
    ∀ n : ℕ, (A ^ n).adjoint = A ^ n
  | 0 => ContinuousLinearMap.adjoint_id
  | n + 1 => calc
      (A ^ (n + 1)).adjoint = ((A ^ n).comp A).adjoint := by rw [pow_succ]; rfl
      _ = A.adjoint.comp (A ^ n).adjoint := ContinuousLinearMap.adjoint_comp _ _
      _ = A * A ^ n := by rw [hA, adjoint_pow_eq_self hA n]; rfl
      _ = A ^ (n + 1) := (pow_succ' A n).symm

/-- Dyadic power inequality for a self-adjoint bounded operator `A`:
`‖A u‖^(2^N) ≤ ‖(A^(2^N)) u‖ * ‖u‖^(2^N - 1)`. -/
theorem norm_pow_two_pow_le_of_adjoint_eq {A : H →L[ℂ] H} (hA : A.adjoint = A)
    (u : H) (N : ℕ) :
    ‖A u‖ ^ (2 ^ N) ≤ ‖(A ^ (2 ^ N)) u‖ * ‖u‖ ^ (2 ^ N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : ‖(A ^ (2 ^ N)) u‖ ^ 2 ≤ ‖(A ^ (2 ^ (N + 1))) u‖ * ‖u‖ := by
      have h := norm_sq_le_norm_adjoint_mul_mul_norm (A ^ (2 ^ N)) u
      rw [adjoint_pow_eq_self hA (2 ^ N), ← pow_add] at h
      rwa [show 2 ^ N + 2 ^ N = 2 ^ (N + 1) by ring] at h
    have hpos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    calc
      ‖A u‖ ^ (2 ^ (N + 1)) = (‖A u‖ ^ (2 ^ N)) ^ 2 := by rw [← pow_mul, pow_succ]
      _ ≤ ‖(A ^ (2 ^ N)) u‖ ^ 2 * (‖u‖ ^ (2 ^ N - 1)) ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) ih 2
      _ ≤ (‖(A ^ (2 ^ (N + 1))) u‖ * ‖u‖) * (‖u‖ ^ (2 ^ N - 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = ‖(A ^ (2 ^ (N + 1))) u‖ * ‖u‖ ^ (2 ^ (N + 1) - 1) := by
        rw [mul_assoc, ← pow_mul, ← pow_succ', show (2 ^ N - 1) * 2 + 1 = 2 ^ (N + 1) - 1 by omega]

/-- Exact dyadic vector inequality for any bounded operator `R : H →L[ℂ] H`:
`‖R u‖^(2^(N + 1)) ≤ ‖((R† * R)^(2^N)) u‖ * ‖u‖^(2^(N + 1) - 1)`. -/
theorem norm_pow_two_pow_succ_le (R : H →L[ℂ] H) (u : H) (N : ℕ) :
    ‖R u‖ ^ (2 ^ (N + 1)) ≤ ‖((R.adjoint * R) ^ (2 ^ N)) u‖ * ‖u‖ ^ (2 ^ (N + 1) - 1) := by
  have hSA : (R.adjoint * R).adjoint = R.adjoint * R := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.mul_def]
  have hpos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  calc
    ‖R u‖ ^ (2 ^ (N + 1)) = (‖R u‖ ^ 2) ^ (2 ^ N) := by rw [← pow_mul, pow_succ']
    _ ≤ ‖(R.adjoint * R) u‖ ^ (2 ^ N) * ‖u‖ ^ (2 ^ N) := by
      simpa [mul_pow] using
        pow_le_pow_left₀ (by positivity) (norm_sq_le_norm_adjoint_mul_mul_norm R u) (2 ^ N)
    _ ≤ (‖((R.adjoint * R) ^ (2 ^ N)) u‖ * ‖u‖ ^ (2 ^ N - 1)) * ‖u‖ ^ (2 ^ N) :=
      mul_le_mul_of_nonneg_right (norm_pow_two_pow_le_of_adjoint_eq hSA u N) (by positivity)
    _ = ‖((R.adjoint * R) ^ (2 ^ N)) u‖ * ‖u‖ ^ (2 ^ (N + 1) - 1) := by
      rw [mul_assoc, ← pow_add, show 2 ^ N - 1 + 2 ^ N = 2 ^ (N + 1) - 1 by omega]

/-- `Real.rpow` form of the dyadic Hilbert vector inequality:
`‖R u‖² ≤ ‖((R† * R)^(2^N)) u‖^(2^(-N)) * ‖u‖^(2 - 2^(-N))`. -/
theorem norm_sq_le_rpow_adjoint_mul_pow (R : H →L[ℂ] H) (u : H) (N : ℕ) :
    ‖R u‖ ^ 2 ≤
      ‖((R.adjoint * R) ^ (2 ^ N)) u‖ ^ ((2 : ℝ) ^ (-(N : ℤ))) *
        ‖u‖ ^ (2 - (2 : ℝ) ^ (-(N : ℤ))) := by
  have hpow := Real.rpow_le_rpow (by positivity) (norm_pow_two_pow_succ_le R u N)
    (show (0 : ℝ) ≤ (2 : ℝ) ^ (-(N : ℤ)) by positivity)
  rw [← Real.rpow_natCast ‖R u‖, ← Real.rpow_mul (norm_nonneg _),
    show ((2 ^ (N + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) = 2 by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', zpow_neg, zpow_natCast]; field_simp,
    Real.rpow_two, Real.mul_rpow (norm_nonneg _) (by positivity),
    ← Real.rpow_natCast ‖u‖, ← Real.rpow_mul (norm_nonneg _),
    show ((2 ^ (N + 1) - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) = 2 - (2 : ℝ) ^ (-(N : ℤ)) by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        pow_succ', zpow_neg, zpow_natCast]; field_simp] at hpow
  exact hpow

/-- Dyadic operator-norm bound `‖R‖ ≤ ‖(R† * R)^(2^N)‖^(2^(-(N + 1)))`. -/
theorem opNorm_le_rpow_adjoint_mul_pow (R : H →L[ℂ] H) (N : ℕ) :
    ‖R‖ ≤ ‖(R.adjoint * R) ^ (2 ^ N)‖ ^ ((2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ))) := by
  refine ContinuousLinearMap.opNorm_le_bound R (by positivity) fun u ↦ ?_
  have hpos : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
  have h1 : ‖R u‖ ^ (2 ^ (N + 1)) ≤ ‖(R.adjoint * R) ^ (2 ^ N)‖ * ‖u‖ ^ (2 ^ (N + 1)) :=
    (norm_pow_two_pow_succ_le R u N).trans <|
      (mul_le_mul_of_nonneg_right (le_opNorm _ u) (by positivity)).trans_eq <| by
        rw [mul_assoc, ← pow_succ', show 2 ^ (N + 1) - 1 + 1 = 2 ^ (N + 1) by omega]
  have h2 := Real.rpow_le_rpow (by positivity) h1
    (show (0 : ℝ) ≤ (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) by positivity)
  have hexp : ((2 ^ (N + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]; field_simp
  rw [← Real.rpow_natCast ‖R u‖, ← Real.rpow_mul (norm_nonneg _), hexp, Real.rpow_one,
    Real.mul_rpow (norm_nonneg _) (by positivity),
    ← Real.rpow_natCast ‖u‖, ← Real.rpow_mul (norm_nonneg _), hexp, Real.rpow_one] at h2
  exact h2

/-- **Scaling sharpness counterexample**: on any nontrivial complex Hilbert space `H` and for any
`N : ℕ`, omitting `u` inside the first norm of `norm_sq_le_rpow_adjoint_mul_pow` yields a false
inequality when `‖u‖ > 1` (witnessed by `R = id` and `‖u‖ = 2`). -/
theorem exists_not_norm_sq_le_opNorm_rpow_mul_norm_rpow [Nontrivial H] (N : ℕ) :
    ∃ (R : H →L[ℂ] H) (u : H),
      ¬ ‖R u‖ ^ 2 ≤
        ‖(R.adjoint * R) ^ (2 ^ N)‖ ^ ((2 : ℝ) ^ (-(N : ℤ))) *
          ‖u‖ ^ (2 - (2 : ℝ) ^ (-(N : ℤ))) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let u : H := ((2 / ‖v‖ : ℝ) : ℂ) • v
  have hvpos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
  have hunorm : ‖u‖ = 2 := by
    simp only [u, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg zero_le_two hvpos.le)]; field_simp
  refine ⟨ContinuousLinearMap.id ℂ H, u, ?_⟩
  have hid : ((ContinuousLinearMap.id ℂ H).adjoint * ContinuousLinearMap.id ℂ H) ^ (2 ^ N) =
      ContinuousLinearMap.id ℂ H := by
    rw [ContinuousLinearMap.adjoint_id, ← ContinuousLinearMap.one_def, one_mul, one_pow]
  rw [hid, ContinuousLinearMap.id_apply, ContinuousLinearMap.norm_id,
    Real.one_rpow, one_mul, hunorm]
  push Not
  have hlt : (2 : ℝ) - (2 : ℝ) ^ (-(N : ℤ)) < 2 := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℤ)) := by positivity
    linarith
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt).trans_eq (Real.rpow_two 2)

end DyadicAdjointBounds

section SemiclassicalExpansion

/-- The **semiclassical order filtration** on families of bounded operators
`f : ∀ m : ℕ, H m →L[ℂ] H m`: `f` has order `≤ k` iff `‖f m‖ = O(m^k)` for `m ≥ 1`. -/
def semiclassicalOrderFiltration (H : ℕ → Type*)
    [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℂ (H m)] :
    ℤ → Submodule ℂ (∀ m : ℕ, H m →L[ℂ] H m) :=
  fun k ↦
    { carrier := {f | ∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ‖f m‖ ≤ K * (m : ℝ) ^ k}
      add_mem' := fun {f g} ⟨Kf, hKf, hf⟩ ⟨Kg, hKg, hg⟩ ↦
        ⟨Kf + Kg, add_nonneg hKf hKg, fun m hm ↦ (norm_add_le _ _).trans <|
          (add_le_add (hf m hm) (hg m hm)).trans_eq (add_mul Kf Kg _).symm⟩
      zero_mem' := ⟨0, le_rfl, fun _ _ ↦ by simp⟩
      smul_mem' := fun c {f} ⟨Kf, hKf, hf⟩ ↦
        ⟨‖c‖ * Kf, mul_nonneg (norm_nonneg c) hKf, fun m hm ↦ by
          rw [Pi.smul_apply, norm_smul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hf m hm) (norm_nonneg c)⟩ }

/-- Definitional unfolding of `ContinuousLinearMap.semiclassicalOrderFiltration`. -/
theorem semiclassicalOrderFiltration_def (H : ℕ → Type*)
    [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℂ (H m)] (k : ℤ) :
    (semiclassicalOrderFiltration H k : Set (∀ m : ℕ, H m →L[ℂ] H m)) =
      {f | ∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ‖f m‖ ≤ K * (m : ℝ) ^ k} := by rfl

/-- Membership characterization for `ContinuousLinearMap.semiclassicalOrderFiltration`. -/
theorem mem_semiclassicalOrderFiltration_iff {H : ℕ → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℂ (H m)]
    {k : ℤ} {f : ∀ m : ℕ, H m →L[ℂ] H m} :
    f ∈ semiclassicalOrderFiltration H k ↔
      ∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ‖f m‖ ≤ K * (m : ℝ) ^ k := Iff.rfl

/-- `ContinuousLinearMap.semiclassicalOrderFiltration` is an `Algebra.IsOrderFiltration`. -/
theorem isOrderFiltration_semiclassicalOrderFiltration (H : ℕ → Type*)
    [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℂ (H m)] :
    Algebra.IsOrderFiltration (semiclassicalOrderFiltration H) := by
  refine ⟨fun {k l} hkl f ⟨K, hK, hbound⟩ ↦ ⟨K, hK, fun m hm ↦ ?_⟩,
    fun {k l a b} ⟨Ka, hKa, hba⟩ ⟨Kb, hKb, hbb⟩ ↦ ⟨Ka * Kb, mul_nonneg hKa hKb, fun m hm ↦ ?_⟩⟩
  · exact (hbound m hm).trans (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by exact_mod_cast hm) hkl) hK)
  · have hm0 : (m : ℝ) ≠ 0 := by positivity
    exact (opNorm_comp_le _ _).trans <|
      (mul_le_mul (hba m hm) (hbb m hm) (norm_nonneg _) (by positivity)).trans_eq <| by
        rw [zpow_add₀ hm0]; ring

/-- **`O(m^{-2})` semiclassical commutator bound**: if a quantization family admits a two-term
`O(m^{-2})` expansion with symmetric leading cochain `C 0 a b = C 0 b a`, then `[T m a, T m b]`
equals `m⁻¹ • T m (C 1 a b - C 1 b a)` up to `O(m^{-2})`. -/
theorem commutator_norm_bound_of_semiclassical_expansion
    {P : Type*} [AddCommGroup P] [Module ℂ P]
    {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℂ (H m)]
    {T : (m : ℕ) → P →ₗ[ℂ] (H m →L[ℂ] H m)} {C : ℕ → P →ₗ[ℂ] P →ₗ[ℂ] P} {a b : P}
    (hab : ∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m →
      ‖T m a * T m b - ∑ j ∈ Finset.range 2, ((m : ℂ)⁻¹ ^ j) • T m (C j a b)‖ ≤
        K / (m : ℝ) ^ 2)
    (hba : ∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m →
      ‖T m b * T m a - ∑ j ∈ Finset.range 2, ((m : ℂ)⁻¹ ^ j) • T m (C j b a)‖ ≤
        K / (m : ℝ) ^ 2)
    (hC0 : C 0 a b = C 0 b a) :
    ∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m →
      ‖T m a * T m b - T m b * T m a - (m : ℂ)⁻¹ • T m (C 1 a b - C 1 b a)‖ ≤
        K / (m : ℝ) ^ 2 := by
  rcases hab with ⟨K1, hK1, h1⟩; rcases hba with ⟨K2, hK2, h2⟩
  refine ⟨K1 + K2, add_nonneg hK1 hK2, fun m hm ↦ ?_⟩
  rw [show T m a * T m b - T m b * T m a - (m : ℂ)⁻¹ • T m (C 1 a b - C 1 b a) =
      (T m a * T m b - ∑ j ∈ Finset.range 2, ((m : ℂ)⁻¹ ^ j) • T m (C j a b)) -
        (T m b * T m a - ∑ j ∈ Finset.range 2, ((m : ℂ)⁻¹ ^ j) • T m (C j b a)) by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, one_smul, pow_one, hC0, map_sub, smul_sub]; abel]
  exact (norm_sub_le _ _).trans <| (add_le_add (h1 m hm) (h2 m hm)).trans_eq (add_div K1 K2 _).symm

/-- **Semiclassical star-product associativity**: a uniformly bounded, asymptotically nondegenerate
quantization family `T m : P →ₗ[ℂ] End(H m)` with an `O(m^{-(N+1)})` expansion has
Gerstenhaber-associative cochains `C`. -/
theorem starProduct_assoc_of_semiclassical_expansion
    {P : Type*} [CommRing P] [Algebra ℂ P]
    {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℂ (H m)]
    {T : (m : ℕ) → P →ₗ[ℂ] (H m →L[ℂ] H m)} {C : ℕ → P →ₗ[ℂ] P →ₗ[ℂ] P}
    (hExp : ∀ (N : ℕ) (a b : P), ∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m →
      ‖T m a * T m b - ∑ j ∈ Finset.range (N + 1), ((m : ℂ)⁻¹ ^ j) • T m (C j a b)‖ ≤
        K / (m : ℝ) ^ (N + 1))
    (hBound : ∀ a : P, ∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ‖T m a‖ ≤ K)
    (hNondeg : ∀ a : P, (∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ‖T m a‖ ≤ K / (m : ℝ)) → a = 0)
    (k : ℕ) (a b c : P) :
    ∑ i ∈ Finset.antidiagonal k, C i.1 (C i.2 a b) c =
      ∑ i ∈ Finset.antidiagonal k, C i.1 a (C i.2 b c) := by
  let Tdeg : ℕ → P →ₗ[ℂ] (∀ m : ℕ, H m →L[ℂ] H m) := fun d ↦
    { toFun x m := ((m : ℂ)⁻¹ ^ d) • T m x
      map_add' x y := funext fun m ↦ by dsimp only [Pi.add_apply]; rw [map_add, smul_add]
      map_smul' r x := funext fun m ↦ by
        dsimp only [RingHom.id_apply, Pi.smul_apply]; rw [map_smul, smul_comm] }
  have hnorm_sc (d m : ℕ) (op : H m →L[ℂ] H m) :
      ‖((m : ℂ)⁻¹ ^ d) • op‖ = ((m : ℝ) ^ d)⁻¹ * ‖op‖ := by
    rw [norm_smul, norm_pow, norm_inv, Complex.norm_natCast, inv_pow]
  have hT_mem : ∀ (d : ℕ) (x : P), Tdeg d x ∈ semiclassicalOrderFiltration H (-(d : ℤ)) := by
    intro d x; rcases hBound x with ⟨K, hK, hbx⟩
    refine ⟨K, hK, fun m hm ↦ ?_⟩
    change ‖((m : ℂ)⁻¹ ^ d) • T m x‖ ≤ K * (m : ℝ) ^ (-(d : ℤ))
    rw [hnorm_sc, zpow_neg, zpow_natCast, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hbx m hm) (by positivity)
  have hT_inj : ∀ (d : ℕ) (x : P),
      Tdeg d x ∈ semiclassicalOrderFiltration H (-((d + 1 : ℕ) : ℤ)) → x = 0 := by
    rintro d x ⟨K, hK, hbx⟩
    refine hNondeg x ⟨K, hK, fun m hm ↦ ?_⟩
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hstep : ‖((m : ℂ)⁻¹ ^ d) • T m x‖ ≤ K * (m : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) := hbx m hm
    rw [hnorm_sc, zpow_neg, zpow_natCast, pow_succ, mul_inv,
      show K * (((m : ℝ) ^ d)⁻¹ * (m : ℝ)⁻¹) = ((m : ℝ) ^ d)⁻¹ * (K / (m : ℝ)) by
        rw [div_eq_mul_inv]; ring] at hstep
    exact le_of_mul_le_mul_left hstep (by positivity)
  have hT_mul : ∀ (d e N : ℕ) (x y : P),
      Tdeg d x * Tdeg e y - ∑ j ∈ Finset.range (N + 1), Tdeg (d + e + j) (C j x y) ∈
        semiclassicalOrderFiltration H (-((d + e + N + 1 : ℕ) : ℤ)) := by
    intro d e N x y; rcases hExp N x y with ⟨K, hK, hxy⟩
    refine ⟨K, hK, fun m hm ↦ ?_⟩
    have hpt :
        (Tdeg d x * Tdeg e y - ∑ j ∈ Finset.range (N + 1), Tdeg (d + e + j) (C j x y)) m =
          ((m : ℂ)⁻¹ ^ (d + e)) •
            (T m x * T m y - ∑ j ∈ Finset.range (N + 1), ((m : ℂ)⁻¹ ^ j) • T m (C j x y)) := by
      simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, Tdeg, LinearMap.coe_mk,
        AddHom.coe_mk, smul_sub, Finset.smul_sum, smul_mul_smul_comm, smul_smul, pow_add]
    rw [hpt, hnorm_sc, zpow_neg, zpow_natCast]
    exact (mul_le_mul_of_nonneg_left (hxy m hm) (by positivity)).trans_eq <| by
      rw [div_eq_mul_inv, show d + e + N + 1 = (d + e) + (N + 1) by omega, pow_add, mul_inv]; ring
  exact Algebra.starProduct_assoc_of_orderFiltered
    (isOrderFiltration_semiclassicalOrderFiltration H) hT_mem hT_inj hT_mul k a b c

/-- Bridge from a semiclassical `O(m^{-(N+1)})` expansion to `LinearMap.IsStarProductCoeffs`. -/
theorem isStarProductCoeffs_of_semiclassical_expansion
    {P : Type*} [CommRing P] [Algebra ℂ P]
    {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℂ (H m)]
    {T : (m : ℕ) → P →ₗ[ℂ] (H m →L[ℂ] H m)} {C : ℕ → P →ₗ[ℂ] P →ₗ[ℂ] P}
    (hExp : ∀ (N : ℕ) (a b : P), ∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m →
      ‖T m a * T m b - ∑ j ∈ Finset.range (N + 1), ((m : ℂ)⁻¹ ^ j) • T m (C j a b)‖ ≤
        K / (m : ℝ) ^ (N + 1))
    (hBound : ∀ a : P, ∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ‖T m a‖ ≤ K)
    (hNondeg : ∀ a : P, (∃ K ≥ (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ‖T m a‖ ≤ K / (m : ℝ)) → a = 0)
    (hC0 : C 0 = LinearMap.mul ℂ P) (h1L : ∀ m a, C (m + 1) 1 a = 0)
    (h1R : ∀ m a, C (m + 1) a 1 = 0) :
    LinearMap.IsStarProductCoeffs C :=
  LinearMap.isStarProductCoeffs_iff.mpr
    ⟨hC0, h1L, h1R, fun k a b c ↦
      starProduct_assoc_of_semiclassical_expansion hExp hBound hNondeg k a b c⟩

private lemma pow_apply_eq_smul_of_eigen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {R_hat : V →L[ℂ] V} {W : Submodule ℂ V} {lam : ℂ}
    (hEigen : ∀ u : W, R_hat (u : V) = lam • (u : V)) (u : W) :
    ∀ k : ℕ, (R_hat ^ k) (u : V) = (lam ^ k) • (u : V)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp, pow_apply_eq_smul_of_eigen hEigen u k,
      map_smul, hEigen u, smul_smul, pow_succ]

/-- **Fourier-eigenspace operator-norm descent**: if `R_hat` acts on an invariant subspace `W` as
scalar `m : ℂ` (`m ≥ 1`), `T_f`, `T_g`, `T_C j` restrict to `T_fm`, `T_gm`, `T_Cm j` on `W`, and
`‖(R_hat^(N+1) T_f T_g - ∑_{j=0}^N R_hat^(N+1-j) T_C j) u‖ ≤ K ‖u‖` on `W`, then
`‖T_fm * T_gm - ∑_{j=0}^N m^{-j} • T_Cm j‖ ≤ K / m^(N+1)`. -/
theorem opNorm_semiclassical_expansion_of_eigenspace_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {R_hat T_f T_g : V →L[ℂ] V} {T_C : ℕ → (V →L[ℂ] V)}
    {W : Submodule ℂ V} {T_fm T_gm : W →L[ℂ] W} {T_Cm : ℕ → (W →L[ℂ] W)}
    {m N : ℕ} {K : ℝ} (hm : 1 ≤ m) (hK : 0 ≤ K)
    (hEigen : ∀ u : W, R_hat (u : V) = (m : ℂ) • (u : V))
    (hTf : ∀ u : W, T_f (u : V) = (T_fm u : V))
    (hTg : ∀ u : W, T_g (u : V) = (T_gm u : V))
    (hTC : ∀ (j : ℕ) (u : W), T_C j (u : V) = (T_Cm j u : V))
    (hBound : ∀ u : W,
      ‖(R_hat ^ (N + 1) * T_f * T_g -
          ∑ j ∈ Finset.range (N + 1), R_hat ^ (N + 1 - j) * T_C j) (u : V)‖ ≤ K * ‖(u : V)‖) :
    ‖T_fm * T_gm - ∑ j ∈ Finset.range (N + 1), ((m : ℂ)⁻¹ ^ j) • T_Cm j‖ ≤
      K / (m : ℝ) ^ (N + 1) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) ^ (N + 1) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hK hmpos.le) fun u ↦ ?_
  have heval :
      (R_hat ^ (N + 1) * T_f * T_g -
          ∑ j ∈ Finset.range (N + 1), R_hat ^ (N + 1 - j) * T_C j) (u : V) =
        ((m : ℂ) ^ (N + 1)) •
          (((T_fm * T_gm - ∑ j ∈ Finset.range (N + 1), ((m : ℂ)⁻¹ ^ j) • T_Cm j) u : W) : V) := by
    simp only [sub_apply, sum_apply, mul_apply_eq_comp, smul_apply,
      Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      smul_sub, Finset.smul_sum, smul_smul]
    rw [hTg u, hTf (T_gm u), pow_apply_eq_smul_of_eigen hEigen (T_fm (T_gm u)) (N + 1)]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N + 1 := by have := Finset.mem_range.mp hj; omega
    rw [hTC j u, pow_apply_eq_smul_of_eigen hEigen (T_Cm j u) (N + 1 - j)]
    congr 1; symm
    calc
      (m : ℂ) ^ (N + 1) * (m : ℂ)⁻¹ ^ j
          = (m : ℂ) ^ (N + 1 - j + j) * (m : ℂ)⁻¹ ^ j := by rw [Nat.sub_add_cancel hjN]
      _ = (m : ℂ) ^ (N + 1 - j) := by
            rw [pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hm0), mul_one]
  have hnorm := hBound u
  rw [heval, norm_smul, norm_pow, Complex.norm_natCast] at hnorm
  rw [div_mul_eq_mul_div, le_div_iff₀ hmpos]; simpa [mul_comm] using hnorm

end SemiclassicalExpansion

/-! ## 3. Equivariant Projections and Bi-Invariant Haar Localization -/

section UnitaryFixedSubspace
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **unitary fixed-point subspace** `{u ∈ H | ∀ g : G, U g u = u}` of a unitary representation
`U : G →* (H ≃ₗᵢ[ℂ] H)`. -/
def unitaryFixedSubspace (U : G →* (H ≃ₗᵢ[ℂ] H)) : Submodule ℂ H :=
  ⨅ g : G, LinearMap.ker ((U g).toLinearMap - LinearMap.id)

/-- Definitional unfolding of `ContinuousLinearMap.unitaryFixedSubspace`. -/
theorem unitaryFixedSubspace_def (U : G →* (H ≃ₗᵢ[ℂ] H)) :
    unitaryFixedSubspace U = ⨅ g : G, LinearMap.ker ((U g).toLinearMap - LinearMap.id) := by rfl

@[simp, grind =] theorem mem_unitaryFixedSubspace_iff (U : G →* (H ≃ₗᵢ[ℂ] H)) {u : H} :
    u ∈ unitaryFixedSubspace U ↔ ∀ g : G, U g u = u := by
  rw [unitaryFixedSubspace_def, Submodule.mem_iInf]
  exact forall_congr' fun g ↦ by simp [LinearMap.mem_ker, sub_eq_zero]

/-- The unitary fixed-point subspace `unitaryFixedSubspace U` is closed in `H`. -/
theorem isClosed_unitaryFixedSubspace (U : G →* (H ≃ₗᵢ[ℂ] H)) :
    IsClosed (unitaryFixedSubspace U : Set H) := by
  have heq : (unitaryFixedSubspace U : Set H) = ⋂ g : G, {u : H | U g u = u} := by
    ext u; simp [Set.mem_iInter]
  rw [heq]; exact isClosed_iInter fun g ↦ isClosed_eq (U g).continuous continuous_id

private lemma unitary_comm_starProjection {U : G →* (H ≃ₗᵢ[ℂ] H)} {K : Submodule ℂ H}
    [CompleteSpace K] (hK : ∀ (g : G) (u : H), u ∈ K → U g u ∈ K) (g : G) (u : H) :
    U g (K.starProjection u) = K.starProjection (U g u) := by
  have h1 : K.starProjection (U g (K.starProjection u)) = U g (K.starProjection u) :=
    Submodule.starProjection_eq_self_iff.mpr (hK g _ (Submodule.starProjection_apply_mem K u))
  have h2 : U g (u - K.starProjection u) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]; intro k hk
    have hkeq : U g (U g⁻¹ k) = k := by
      change (U g * U g⁻¹) k = k; rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [← hkeq, (U g).inner_map_map]
    exact (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal u) _
      (hK g⁻¹ k hk)
  have hdecomp : U g u = U g (K.starProjection u) + U g (u - K.starProjection u) := by
    rw [← map_add, add_sub_cancel]
  rw [hdecomp, map_add, h1, (Submodule.starProjection_apply_eq_zero_iff K).mpr h2, add_zero]

end UnitaryFixedSubspace

section UnitaryInvariantProjection
variable {G H : Type*} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Completeness of `unitaryFixedSubspace U` as a closed subspace of `H`. -/
instance instCompleteSpaceUnitaryFixedSubspace (U : G →* (H ≃ₗᵢ[ℂ] H)) :
    CompleteSpace (unitaryFixedSubspace U) := (isClosed_unitaryFixedSubspace U).completeSpace_coe

/-- Completeness of `K ⊓ unitaryFixedSubspace U` whenever `K` is complete. -/
instance instCompleteSpaceInfUnitaryFixedSubspace (U : G →* (H ≃ₗᵢ[ℂ] H)) (K : Submodule ℂ H)
    [CompleteSpace K] : CompleteSpace (K ⊓ unitaryFixedSubspace U : Submodule ℂ H) :=
  ((completeSpace_coe_iff_isComplete.mp inferInstance).isClosed.inter
    (isClosed_unitaryFixedSubspace U)).completeSpace_coe

/-- The orthogonal **invariant projection** `Π_G : H →L[ℂ] H` onto `unitaryFixedSubspace U`. -/
noncomputable def invariantProjection (U : G →* (H ≃ₗᵢ[ℂ] H)) : H →L[ℂ] H :=
  (unitaryFixedSubspace U).starProjection

/-- Definitional unfolding of `ContinuousLinearMap.invariantProjection`. -/
theorem invariantProjection_def (U : G →* (H ≃ₗᵢ[ℂ] H)) :
    invariantProjection U = (unitaryFixedSubspace U).starProjection := by rfl

/-- Every vector in the image of `invariantProjection U` is `U`-invariant. -/
theorem invariantProjection_apply_mem (U : G →* (H ≃ₗᵢ[ℂ] H)) (u : H) :
    invariantProjection U u ∈ unitaryFixedSubspace U := by
  rw [invariantProjection_def]; exact Submodule.starProjection_apply_mem _ u

@[simp, grind =] theorem invariantProjection_comp_self (U : G →* (H ≃ₗᵢ[ℂ] H)) :
    (invariantProjection U).comp (invariantProjection U) = invariantProjection U := by
  rw [invariantProjection_def]; exact (unitaryFixedSubspace U).isIdempotentElem_starProjection

@[simp, grind =] theorem invariantProjection_idem (U : G →* (H ≃ₗᵢ[ℂ] H)) (u : H) :
    invariantProjection U (invariantProjection U u) = invariantProjection U u :=
  DFunLike.congr_fun (invariantProjection_comp_self U) u

@[simp, grind =] theorem adjoint_invariantProjection (U : G →* (H ≃ₗᵢ[ℂ] H)) :
    (invariantProjection U).adjoint = invariantProjection U := by
  rw [invariantProjection_def]
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, Submodule.inner_starProjection_left_eq_right]

@[simp] theorem invariantProjection_eq_self_iff (U : G →* (H ≃ₗᵢ[ℂ] H)) (u : H) :
    invariantProjection U u = u ↔ ∀ g : G, U g u = u := by
  rw [invariantProjection_def, Submodule.starProjection_eq_self_iff, mem_unitaryFixedSubspace_iff]

@[simp, grind =] theorem invariantProjection_eq_zero_iff (U : G →* (H ≃ₗᵢ[ℂ] H)) (u : H) :
    invariantProjection U u = 0 ↔ u ∈ (unitaryFixedSubspace U)ᗮ := by
  rw [invariantProjection_def]; exact Submodule.starProjection_apply_eq_zero_iff _

/-- Left invariance `U g ∘ Π_G = Π_G` for every `g : G`. -/
theorem unitary_comp_invariantProjection (U : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) :
    (U g).toLinearIsometry.toContinuousLinearMap.comp (invariantProjection U) =
      invariantProjection U :=
  ContinuousLinearMap.ext fun u ↦
    (mem_unitaryFixedSubspace_iff U).mp (invariantProjection_apply_mem U u) g

/-- Right invariance `Π_G ∘ U g = Π_G` for every `g : G`. -/
theorem invariantProjection_comp_unitary (U : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) :
    (invariantProjection U).comp (U g).toLinearIsometry.toContinuousLinearMap =
      invariantProjection U := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  have hinv := (mem_unitaryFixedSubspace_iff U).mp (invariantProjection_apply_mem U v) g
  calc
    ⟪v, invariantProjection U (U g u)⟫_ℂ = ⟪invariantProjection U v, U g u⟫_ℂ := by
      rw [invariantProjection_def, Submodule.inner_starProjection_left_eq_right]
    _ = ⟪U g (invariantProjection U v), U g u⟫_ℂ := by rw [hinv]
    _ = ⟪invariantProjection U v, u⟫_ℂ := (U g).inner_map_map _ _
    _ = ⟪v, invariantProjection U u⟫_ℂ := by
      rw [invariantProjection_def, Submodule.inner_starProjection_left_eq_right]

/-- Any bounded operator `P` commuting with every `U g` commutes with `invariantProjection U`. -/
theorem invariantProjection_comm_of_unitary_comm (U : G →* (H ≃ₗᵢ[ℂ] H)) (P : H →L[ℂ] H)
    (hP : ∀ g : G, (U g).toLinearIsometry.toContinuousLinearMap.comp P =
      P.comp (U g).toLinearIsometry.toContinuousLinearMap) :
    (invariantProjection U).comp P = P.comp (invariantProjection U) := by
  ext u
  have h1 : P (invariantProjection U u) ∈ unitaryFixedSubspace U := by
    rw [mem_unitaryFixedSubspace_iff]; intro g
    have hcommg := DFunLike.congr_fun (hP g) (invariantProjection U u)
    have hinv := (mem_unitaryFixedSubspace_iff U).mp (invariantProjection_apply_mem U u) g
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, hinv] using hcommg
  have h2 : P (u - invariantProjection U u) ∈ (unitaryFixedSubspace U)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    have hvP : P.adjoint v ∈ unitaryFixedSubspace U := by
      rw [mem_unitaryFixedSubspace_iff]; intro g
      refine ext_inner_right ℂ fun w ↦ ?_
      have hcommg := DFunLike.congr_fun (hP g⁻¹) w
      have hinv : U g⁻¹ (U g (P.adjoint v)) = P.adjoint v := by
        change (U g⁻¹ * U g) (P.adjoint v) = P.adjoint v
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      have hcancel : U g (U g⁻¹ (P w)) = P w := by
        change (U g * U g⁻¹) (P w) = P w; rw [← map_mul, mul_inv_cancel, map_one]; rfl
      calc
        ⟪U g (P.adjoint v), w⟫_ℂ = ⟪U g⁻¹ (U g (P.adjoint v)), U g⁻¹ w⟫_ℂ :=
          ((U g⁻¹).inner_map_map _ _).symm
        _ = ⟪P.adjoint v, U g⁻¹ w⟫_ℂ := by rw [hinv]
        _ = ⟪v, P (U g⁻¹ w)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left P (U g⁻¹ w) v
        _ = ⟪v, U g⁻¹ (P w)⟫_ℂ := by
          simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry] using congrArg (⟪v, ·⟫_ℂ) hcommg.symm
        _ = ⟪U g v, U g (U g⁻¹ (P w))⟫_ℂ := ((U g).inner_map_map _ _).symm
        _ = ⟪v, P w⟫_ℂ := by rw [(mem_unitaryFixedSubspace_iff U).mp hv g, hcancel]
        _ = ⟪P.adjoint v, w⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left P w v).symm
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have horth : u - invariantProjection U u ∈ (unitaryFixedSubspace U)ᗮ := by
      rw [invariantProjection_def]; exact Submodule.sub_starProjection_mem_orthogonal u
    exact (Submodule.mem_orthogonal _ _).mp horth _ hvP
  have hdecomp : P u = P (invariantProjection U u) + P (u - invariantProjection U u) := by
    rw [← P.map_add, add_sub_cancel]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hdecomp, (invariantProjection U).map_add,
    (invariantProjection_eq_self_iff U _).mpr ((mem_unitaryFixedSubspace_iff U).mp h1),
    (invariantProjection_eq_zero_iff U _).mpr h2, add_zero]

/-- If a closed subspace `K` is `U`-invariant, then `invariantProjection U` commutes with
`K.starProjection`. -/
theorem invariantProjection_comm_starProjection (U : G →* (H ≃ₗᵢ[ℂ] H)) {K : Submodule ℂ H}
    [CompleteSpace K] (hK : ∀ (g : G) (u : H), u ∈ K → U g u ∈ K) :
    (invariantProjection U).comp K.starProjection =
      K.starProjection.comp (invariantProjection U) :=
  invariantProjection_comm_of_unitary_comm U K.starProjection fun g ↦
    ContinuousLinearMap.ext fun u ↦ unitary_comm_starProjection hK g u

/-- For a closed `U`-invariant subspace `K`, the orthogonal projection onto
`K ⊓ unitaryFixedSubspace U` equals `(invariantProjection U).comp K.starProjection`. -/
theorem inf_unitaryFixedSubspace_starProjection (U : G →* (H ≃ₗᵢ[ℂ] H)) {K : Submodule ℂ H}
    [CompleteSpace K] (hK : ∀ (g : G) (u : H), u ∈ K → U g u ∈ K) :
    (K ⊓ unitaryFixedSubspace U).starProjection =
      (invariantProjection U).comp K.starProjection := by
  have hcomm := invariantProjection_comm_starProjection U hK
  ext u; let Q : H →L[ℂ] H := (invariantProjection U).comp K.starProjection
  have hQu : Q u ∈ K ⊓ unitaryFixedSubspace U := by
    refine ⟨?_, invariantProjection_apply_mem U (K.starProjection u)⟩
    rw [show Q u = K.starProjection (invariantProjection U u) from DFunLike.congr_fun hcomm u]
    exact Submodule.starProjection_apply_mem K _
  have hsub : u - Q u ∈ (K ⊓ unitaryFixedSubspace U)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    have hvK : K.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv.1
    have hvG : invariantProjection U v = v :=
      (invariantProjection_eq_self_iff U v).mpr ((mem_unitaryFixedSubspace_iff U).mp hv.2)
    rw [inner_sub_right]
    have hQv : ⟪v, Q u⟫_ℂ = ⟪v, u⟫_ℂ := calc
      ⟪v, invariantProjection U (K.starProjection u)⟫_ℂ
          = ⟪invariantProjection U v, K.starProjection u⟫_ℂ := by
            rw [invariantProjection_def, Submodule.inner_starProjection_left_eq_right]
      _ = ⟪v, K.starProjection u⟫_ℂ := by rw [hvG]
      _ = ⟪K.starProjection v, u⟫_ℂ := (Submodule.inner_starProjection_left_eq_right K v u).symm
      _ = ⟪v, u⟫_ℂ := by rw [hvK]
    rw [hQv, sub_self]
  conv_lhs => rw [show u = Q u + (u - Q u) from (add_sub_cancel (Q u) u).symm]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hQu,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hsub, add_zero]

end UnitaryInvariantProjection
end ContinuousLinearMap

namespace LinearPMap
section EquivariantSzego
variable {G H₀ H₁ H₂ : Type*} [Group G]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- If a unitary representation `U` preserves `harmonicSubspace S₀ d₁`, then
`invariantProjection U` commutes with `szegoProjection S₀ d₁`. -/
theorem invariantProjection_comm_szegoProjection
    (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) (U : G →* (H₁ ≃ₗᵢ[ℂ] H₁))
    (hU : ∀ (g : G) (u : H₁), u ∈ harmonicSubspace S₀ d₁ → U g u ∈ harmonicSubspace S₀ d₁) :
    (ContinuousLinearMap.invariantProjection U).comp (szegoProjection S₀ d₁) =
      (szegoProjection S₀ d₁).comp (ContinuousLinearMap.invariantProjection U) := by
  rw [szegoProjection_def]; exact ContinuousLinearMap.invariantProjection_comm_starProjection U hU

/-- For `U` preserving `harmonicSubspace S₀ d₁`, the orthogonal projection onto the `U`-invariant
harmonic subspace equals `Π_G ∘ Π_𝓗`. -/
theorem harmonicSubspace_inf_unitaryFixedSubspace_starProjection
    (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) (U : G →* (H₁ ≃ₗᵢ[ℂ] H₁))
    (hU : ∀ (g : G) (u : H₁), u ∈ harmonicSubspace S₀ d₁ → U g u ∈ harmonicSubspace S₀ d₁) :
    (harmonicSubspace S₀ d₁ ⊓ ContinuousLinearMap.unitaryFixedSubspace U).starProjection =
      (ContinuousLinearMap.invariantProjection U).comp (szegoProjection S₀ d₁) := by
  rw [szegoProjection_def]; exact ContinuousLinearMap.inf_unitaryFixedSubspace_starProjection U hU

/-- If `U` preserves `harmonicSubspace S₀ d₁` and commutes with `P : H₁ →L[ℂ] H₁`, then
`invariantProjection U` commutes with `toeplitzCompression S₀ d₁ P`. -/
theorem invariantProjection_comm_toeplitzCompression
    (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) (U : G →* (H₁ ≃ₗᵢ[ℂ] H₁)) (P : H₁ →L[ℂ] H₁)
    (hU : ∀ (g : G) (u : H₁), u ∈ harmonicSubspace S₀ d₁ → U g u ∈ harmonicSubspace S₀ d₁)
    (hP : ∀ g : G, (U g).toLinearIsometry.toContinuousLinearMap.comp P =
      P.comp (U g).toLinearIsometry.toContinuousLinearMap) :
    (ContinuousLinearMap.invariantProjection U).comp (toeplitzCompression S₀ d₁ P) =
      (toeplitzCompression S₀ d₁ P).comp (ContinuousLinearMap.invariantProjection U) := by
  have hPcomm := ContinuousLinearMap.invariantProjection_comm_of_unitary_comm U P hP
  have hScomm := invariantProjection_comm_szegoProjection S₀ d₁ U hU
  rw [toeplitzCompression_def]
  calc
    (ContinuousLinearMap.invariantProjection U).comp
        ((szegoProjection S₀ d₁).comp (P.comp (szegoProjection S₀ d₁)))
        = ((ContinuousLinearMap.invariantProjection U).comp (szegoProjection S₀ d₁)).comp
            (P.comp (szegoProjection S₀ d₁)) := by rw [ContinuousLinearMap.comp_assoc]
    _ = (szegoProjection S₀ d₁).comp
            (((ContinuousLinearMap.invariantProjection U).comp P).comp (szegoProjection S₀ d₁)) :=
          by rw [hScomm]; simp only [ContinuousLinearMap.comp_assoc]
    _ = (szegoProjection S₀ d₁).comp
            (P.comp ((ContinuousLinearMap.invariantProjection U).comp (szegoProjection S₀ d₁))) :=
          by rw [hPcomm]; simp only [ContinuousLinearMap.comp_assoc]
    _ = ((szegoProjection S₀ d₁).comp (P.comp (szegoProjection S₀ d₁))).comp
            (ContinuousLinearMap.invariantProjection U) := by
          rw [hScomm]; simp only [ContinuousLinearMap.comp_assoc]

end EquivariantSzego
end LinearPMap

namespace MeasureTheory

section HaarConjugationAvgDef
variable {G E : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conjugation average `h ↦ ∫ g, χ (g * h * g⁻¹) ∂μ` of `χ : G → E` over a group `G`. -/
noncomputable def haarConjugationAvg (μ : Measure G) (χ : G → E) (h : G) : E :=
  ∫ g, χ (g * h * g⁻¹) ∂μ

/-- Definitional unfolding of `MeasureTheory.haarConjugationAvg`. -/
theorem haarConjugationAvg_def (μ : Measure G) (χ : G → E) (h : G) :
    haarConjugationAvg μ χ h = ∫ g, χ (g * h * g⁻¹) ∂μ := by rfl

/-- For a right-invariant measure `μ`, `haarConjugationAvg μ χ` is conjugation-invariant. -/
theorem haarConjugationAvg_conj [MeasurableMul G] {μ : Measure G} [Measure.IsMulRightInvariant μ]
    (χ : G → E) (a h : G) :
    haarConjugationAvg μ χ (a * h * a⁻¹) = haarConjugationAvg μ χ h := by
  rw [haarConjugationAvg_def, haarConjugationAvg_def,
    ← integral_mul_right_eq_self (fun g ↦ χ (g * h * g⁻¹)) a]
  congr 1; ext g; simp [mul_assoc]

end HaarConjugationAvgDef

section HaarLocalization
variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SMul ℂ E]

/-- Left-translation change-of-variables identity on a group with a left-invariant measure:
`∫ g, χ₁ (g_l⁻¹ * g) • F g ∂μ = ∫ g, χ₁ g • F (g_l * g) ∂μ`. -/
theorem integral_conj_bump_mul_left_inv_eq_mul_left
    {μ : Measure G} [Measure.IsMulLeftInvariant μ] (χ₁ : G → ℂ) (F : G → E) (g_l : G) :
    ∫ g, χ₁ (g_l⁻¹ * g) • F g ∂μ = ∫ g, χ₁ g • F (g_l * g) ∂μ := by
  rw [← integral_mul_left_eq_self (fun g ↦ χ₁ (g_l⁻¹ * g) • F g) g_l]
  simp only [inv_mul_cancel_left]

/-- Right-translation change-of-variables identity for conjugation-invariant `χ₁` and
right-invariant `μ`: `∫ g, χ₁ (g_l⁻¹ * g) • F g ∂μ = ∫ g, χ₁ g • F (g * g_l) ∂μ`. -/
theorem integral_conj_bump_mul_left_inv_eq_mul_right
    {μ : Measure G} [Measure.IsMulRightInvariant μ]
    {χ₁ : G → ℂ} (hχ : ∀ g h : G, χ₁ (g * h * g⁻¹) = χ₁ h) (F : G → E) (g_l : G) :
    ∫ g, χ₁ (g_l⁻¹ * g) • F g ∂μ = ∫ g, χ₁ g • F (g * g_l) ∂μ := by
  have hshift : ∀ g : G, χ₁ (g_l⁻¹ * g) = χ₁ (g * g_l⁻¹) := fun g ↦ by
    simpa [mul_assoc] using (hχ g_l (g_l⁻¹ * g)).symm
  simp_rw [hshift]
  rw [← integral_mul_right_eq_self (fun g ↦ χ₁ (g * g_l⁻¹) • F g) g_l]
  simp only [mul_inv_cancel_right]

/-- Combined bi-invariant Haar localization identity: for conjugation-invariant `χ₁` and
bi-invariant `μ`, left and right translations inside `F` produce identical integrals. -/
theorem integral_conj_bump_mul_left_eq_mul_right
    {μ : Measure G} [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    {χ₁ : G → ℂ} (hχ : ∀ g h : G, χ₁ (g * h * g⁻¹) = χ₁ h) (F : G → E) (g_l : G) :
    ∫ g, χ₁ g • F (g_l * g) ∂μ = ∫ g, χ₁ g • F (g * g_l) ∂μ := by
  rw [← integral_conj_bump_mul_left_inv_eq_mul_left χ₁ F g_l,
    integral_conj_bump_mul_left_inv_eq_mul_right hχ F g_l]

/-- **Stabilizer invariance of Haar-localized integrals**: when `g_l ∈ MulAction.stabilizer G y`,
the localized integral around `g_l` equals the localized integral around the identity. -/
theorem integral_conj_bump_stabilizer_eq {X : Type*} [MulAction G X]
    {μ : Measure G} [Measure.IsMulRightInvariant μ]
    {χ₁ : G → ℂ} (hχ : ∀ g h : G, χ₁ (g * h * g⁻¹) = χ₁ h)
    (K : X → E) {y : X} {g_l : G} (hg_l : g_l ∈ MulAction.stabilizer G y) :
    ∫ g, χ₁ (g_l⁻¹ * g) • K (g • y) ∂μ = ∫ g, χ₁ g • K (g • y) ∂μ := by
  rw [integral_conj_bump_mul_left_inv_eq_mul_right hχ (fun g ↦ K (g • y)) g_l]
  have hact : ∀ g : G, (g * g_l) • y = g • y := fun g ↦ by
    rw [mul_smul, MulAction.mem_stabilizer_iff.mp hg_l]
  simp_rw [hact]

/-- Summing Haar-localized integrals over any finite subset `S` of `MulAction.stabilizer G y`
multiplies the identity-localized integral by `S.card`. -/
theorem sum_stabilizer_integral_conj_bump {X : Type*} [MulAction G X]
    {μ : Measure G} [Measure.IsMulRightInvariant μ]
    {χ₁ : G → ℂ} (hχ : ∀ g h : G, χ₁ (g * h * g⁻¹) = χ₁ h)
    (K : X → E) {y : X} (S : Finset G) (hS : ∀ g_l ∈ S, g_l ∈ MulAction.stabilizer G y) :
    ∑ g_l ∈ S, ∫ g, χ₁ (g_l⁻¹ * g) • K (g • y) ∂μ = S.card • ∫ g, χ₁ g • K (g • y) ∂μ := by
  rw [Finset.sum_congr rfl fun g_l hg_l ↦ integral_conj_bump_stabilizer_eq hχ K (hS g_l hg_l),
    Finset.sum_const]

end HaarLocalization
end MeasureTheory

/-! ## 4. Positive and Separating `[Nontrivial]` Witnesses -/

namespace Algebra
section Witnesses

/-- The `X^k`-order filtration on `PowerSeries P`: for `k ≥ 0` it is `⊤`, and for `k < 0` it
consists of power series whose coefficients of degree `< (-k).toNat` vanish. -/
def powerSeriesOrderFiltration (P : Type*) [CommRing P] [Algebra ℂ P] :
    ℤ → Submodule ℂ (PowerSeries P) :=
  fun k ↦
    { carrier := {f | ∀ n : ℕ, n < (-k).toNat → PowerSeries.coeff n f = 0}
      add_mem' := fun {f g} hf hg n hn ↦ by rw [map_add, hf n hn, hg n hn, add_zero]
      zero_mem' := fun _ _ ↦ map_zero _
      smul_mem' := fun c {f} hf n hn ↦ by
        rw [← algebraMap_smul P c f, PowerSeries.coeff_smul, hf n hn, smul_zero] }

/-- Definitional unfolding of `Algebra.powerSeriesOrderFiltration`. -/
theorem powerSeriesOrderFiltration_def (P : Type*) [CommRing P] [Algebra ℂ P] (k : ℤ) :
    (powerSeriesOrderFiltration P k : Set (PowerSeries P)) =
      {f | ∀ n : ℕ, n < (-k).toNat → PowerSeries.coeff n f = 0} := by rfl

@[simp, grind =] theorem mem_powerSeriesOrderFiltration_iff {P : Type*} [CommRing P] [Algebra ℂ P]
    {k : ℤ} {f : PowerSeries P} :
    f ∈ powerSeriesOrderFiltration P k ↔
      ∀ n : ℕ, n < (-k).toNat → PowerSeries.coeff n f = 0 := Iff.rfl

/-- `Algebra.powerSeriesOrderFiltration P` is an `Algebra.IsOrderFiltration` on `PowerSeries P`. -/
theorem isOrderFiltration_powerSeriesOrderFiltration (P : Type*) [CommRing P] [Algebra ℂ P] :
    IsOrderFiltration (powerSeriesOrderFiltration P) := by
  refine ⟨fun {k l} hkl f hf n hn ↦ hf n (lt_of_lt_of_le hn (by omega)),
    fun {k l a b} ha hb n hn ↦ ?_⟩
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hsum : i.1 + i.2 = n := Finset.mem_antidiagonal.mp hi
  have hle : (-(k + l)).toNat ≤ (-k).toNat + (-l).toNat := by omega
  by_cases h1 : i.1 < (-k).toNat
  · rw [ha i.1 h1, zero_mul]
  · rw [hb i.2 (by omega), mul_zero]

@[simp, grind =] theorem smoothingIdeal_powerSeriesOrderFiltration
    (P : Type*) [CommRing P] [Algebra ℂ P] :
    smoothingIdeal (powerSeriesOrderFiltration P) = ⊥ := by
  ext f; simp only [mem_smoothingIdeal_iff, mem_powerSeriesOrderFiltration_iff, Submodule.mem_bot]
  exact ⟨fun h ↦ PowerSeries.ext fun n ↦ by simpa using h (-((n + 1 : ℕ) : ℤ)) n (by omega),
    fun h _ _ _ ↦ by rw [h, map_zero]⟩

/-- **Positive `[Nontrivial]` witness**: `PowerSeries ℂ` with `powerSeriesOrderFiltration ℂ`
admits a degree-indexed quantization yielding `LinearMap.IsStarProductCoeffs` and a nontrivial
`FormalStarSeries` deformation algebra. -/
theorem exists_nontrivial_orderFiltered_starProduct :
    Nontrivial (PowerSeries ℂ) ∧
      ∃ (F : ℤ → Submodule ℂ (PowerSeries ℂ)) (C : ℕ → ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ),
        IsOrderFiltration F ∧ LinearMap.IsStarProductCoeffs C ∧
          Nontrivial (FormalStarSeries C) := by
  let F := powerSeriesOrderFiltration ℂ
  let T : ℕ → ℂ →ₗ[ℂ] PowerSeries ℂ := fun d ↦
    { toFun a := PowerSeries.C a * PowerSeries.X ^ d
      map_add' a b := by rw [map_add, add_mul]
      map_smul' r a := by
        simp only [RingHom.id_apply, smul_eq_mul, map_mul, mul_assoc, PowerSeries.smul_eq_C_mul] }
  let C : ℕ → ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ := fun j ↦ if j = 0 then LinearMap.mul ℂ ℂ else 0
  have hT_mem : ∀ (d : ℕ) (a : ℂ), T d a ∈ F (-(d : ℤ)) := fun d a n hn ↦ by
    have hnd : n < d := by omega
    simp [T, hnd.ne]
  have hT_inj : ∀ (d : ℕ) (a : ℂ), T d a ∈ F (-((d + 1 : ℕ) : ℤ)) → a = 0 := fun d a h ↦ by
    simpa [T] using h d (by omega)
  have hT_mul : ∀ (d e N : ℕ) (a b : ℂ),
      T d a * T e b - ∑ j ∈ Finset.range (N + 1), T (d + e + j) (C j a b) ∈
        F (-((d + e + N + 1 : ℕ) : ℤ)) := fun d e N a b ↦ by
    have hsum : ∑ j ∈ Finset.range (N + 1), T (d + e + j) (C j a b) = T (d + e) (a * b) := by
      rw [Finset.sum_eq_single 0]
      · simp [C]
      · intro j _ hj0; simp [C, hj0]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos N))).elim
    have hmul : T d a * T e b = T (d + e) (a * b) := by
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, map_mul, pow_add]; ring
    rw [hsum, hmul, sub_self]; exact (F _).zero_mem
  have hC : LinearMap.IsStarProductCoeffs C :=
    isStarProductCoeffs_of_orderFiltered (isOrderFiltration_powerSeriesOrderFiltration ℂ)
      hT_mem hT_inj hT_mul (by simp [C]) (fun _ _ ↦ by simp [C]) (fun _ _ ↦ by simp [C])
  exact ⟨inferInstance, F, C, isOrderFiltration_powerSeriesOrderFiltration ℂ, hC, inferInstance⟩

/-- **Separating negative witness**: shifting `powerSeriesOrderFiltration ℂ` upward by `+1`
preserves monotonicity yet fails `Algebra.IsOrderFiltration` because `1 ∈ F (-1)` while
`1 * 1 ∉ F (-2)`. -/
theorem not_isOrderFiltration_orderShift_one_powerSeries :
    (∀ {k l : ℤ}, k ≤ l →
        orderShift (powerSeriesOrderFiltration ℂ) 1 k ≤
          orderShift (powerSeriesOrderFiltration ℂ) 1 l) ∧
      ¬ IsOrderFiltration (orderShift (powerSeriesOrderFiltration ℂ) 1) := by
  refine ⟨fun {k l} hkl ↦ (isOrderFiltration_powerSeriesOrderFiltration ℂ).mono (by omega),
    fun hF ↦ ?_⟩
  have h1 : (1 : PowerSeries ℂ) ∈ orderShift (powerSeriesOrderFiltration ℂ) 1 (-1) :=
    fun _ hn ↦ by omega
  have h0 : PowerSeries.coeff 0 ((1 : PowerSeries ℂ) * 1) = 0 := hF.mul_mem h1 h1 0 (by omega)
  simp at h0

/-- The leading homogeneous monomial `a_{deg p} X^{deg p}` of `p : Polynomial ℂ` (`0` if `p = 0`).
-/
noncomputable def leadingMonomial (p : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.monomial p.natDegree p.leadingCoeff

/-- Definitional unfolding of `Algebra.leadingMonomial`. -/
theorem leadingMonomial_def (p : Polynomial ℂ) :
    leadingMonomial p = Polynomial.monomial p.natDegree p.leadingCoeff := by rfl

/-- Leading-term addition `a \hat{+} b := leadingMonomial (a + b)` on homogeneous symbols
represented inside `Polynomial ℂ`. -/
noncomputable def leadingAdd (a b : Polynomial ℂ) : Polynomial ℂ :=
  leadingMonomial (a + b)

/-- Definitional unfolding of `Algebra.leadingAdd`. -/
theorem leadingAdd_def (a b : Polynomial ℂ) : leadingAdd a b = leadingMonomial (a + b) := by rfl

/-- **Failure of additive cancellation for leading-term addition**: for the homogeneous monomials
`a = X` and `b = 1` in `Polynomial ℂ`, `(a \hat{+} b) \hat{+} (-a) = 0 ≠ b`, ruling out any
additive group or vector-space structure with addition `leadingAdd`. -/
theorem leadingAdd_add_neg_ne :
    let a : Polynomial ℂ := Polynomial.X
    let b : Polynomial ℂ := 1
    leadingMonomial a = a ∧ leadingMonomial b = b ∧ leadingAdd (leadingAdd a b) (-a) ≠ b := by
  have ha : leadingMonomial (Polynomial.X : Polynomial ℂ) = Polynomial.X := by
    rw [leadingMonomial_def, Polynomial.natDegree_X, Polynomial.leadingCoeff_X,
      Polynomial.monomial_one_one_eq_X]
  have hb : leadingMonomial (1 : Polynomial ℂ) = 1 := by
    rw [leadingMonomial_def, Polynomial.natDegree_one, Polynomial.leadingCoeff_one,
      Polynomial.monomial_zero_one]
  have hab : leadingAdd (Polynomial.X : Polynomial ℂ) 1 = Polynomial.X := by
    rw [leadingAdd_def, leadingMonomial_def, ← Polynomial.C_1, Polynomial.natDegree_X_add_C,
      Polynomial.leadingCoeff_X_add_C, Polynomial.monomial_one_one_eq_X]
  refine ⟨ha, hb, ?_⟩
  rw [hab, leadingAdd_def, add_neg_cancel, leadingMonomial_def, Polynomial.leadingCoeff_zero,
    Polynomial.monomial_zero_right]
  exact zero_ne_one

/-- **Failure of associativity for leading-term addition**: for `a = X`, `-a = -X`, and `b = 1`
in `Polynomial ℂ`, `(a \hat{+} (-a)) \hat{+} b = 1 ≠ 0 = a \hat{+} ((-a) \hat{+} b)`. -/
theorem leadingAdd_not_assoc :
    let a : Polynomial ℂ := Polynomial.X
    let b : Polynomial ℂ := 1
    leadingAdd (leadingAdd a (-a)) b ≠ leadingAdd a (leadingAdd (-a) b) := by
  have h1 : leadingAdd (Polynomial.X : Polynomial ℂ) (-Polynomial.X) = 0 := by
    rw [leadingAdd_def, add_neg_cancel, leadingMonomial_def, Polynomial.leadingCoeff_zero,
      Polynomial.monomial_zero_right]
  have h2 : leadingAdd (0 : Polynomial ℂ) 1 = 1 := by
    rw [leadingAdd_def, zero_add, leadingMonomial_def, Polynomial.natDegree_one,
      Polynomial.leadingCoeff_one, Polynomial.monomial_zero_one]
  have h3 : leadingAdd (-Polynomial.X : Polynomial ℂ) 1 = -Polynomial.X := by
    rw [leadingAdd_def, leadingMonomial_def]
    have hdeg : (-Polynomial.X + 1 : Polynomial ℂ).natDegree = 1 := by
      have hlt : (1 : Polynomial ℂ).natDegree < (-Polynomial.X : Polynomial ℂ).natDegree := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_neg, Polynomial.natDegree_X]; norm_num
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_neg,
        Polynomial.natDegree_X]
    have hlc : (-Polynomial.X + 1 : Polynomial ℂ).leadingCoeff = -1 := by
      rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add, Polynomial.coeff_neg,
        Polynomial.coeff_X_one, Polynomial.coeff_one]; simp
    rw [hdeg, hlc]; simp [Polynomial.monomial_one_right_eq_X_pow]
  dsimp only; rw [h1, h2, h3, h1]; exact one_ne_zero

end Witnesses
end Algebra
