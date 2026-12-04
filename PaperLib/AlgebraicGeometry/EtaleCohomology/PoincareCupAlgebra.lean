module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.TateTwistPairing
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Coprime

/-!
# Graded Koszul Cup-Product Algebras, Proper Projection Formulas, and Trace Forms

On a separated finite-type scheme $X$ over a field, ordinary étale cohomology $H^\bullet(X, R)$
forms an associative, Koszul graded-commutative $R$-algebra under cup product, while compactly
supported cohomology $H^\bullet_c(X, R)$ forms a graded bimodule covariant under proper morphisms
and contravariant under étale morphisms (Deligne, SGA 4½, *Arcata*, §IV–V, and Milne, *Étale
Cohomology*, Ch. V, §1 and Ch. VI, §11). This module develops:

1. **Koszul commutation signs (`koszulSign`) and complementary-degree parity**:
   proving symmetry, involutivity, additivity, even-degree triviality, odd skew-symmetry, and the
   complementary-degree law `koszulSign i j = (-1) ^ i` whenever `i + j = 2 * d`.
2. **Graded cup-product algebras, compactly supported modules, and trace forms
   (`GradedCupAlgebra`, `CompactCupModule`, `FundamentalTraceForm`)**:
   explicit degree-indexed cup pairings without dependent transport casts, iterated cup powers
   `GradedCupAlgebra.cupPow`, odd-degree 2-torsion skew-symmetry, tautological proper self-modules,
   and top-degree linear trace equivalences with canonical cotrace generators.
3. **Proper–étale projection formula and coprime-degree transfer splitting (`ProperEtaleHom`)**:
   identity and composition of proper–étale morphisms, the degree-`m` transfer identity
   `f_* (f^* y) = m • y`, and split injectivity of `f^*` whenever `m` is invertible in `R` (in
   particular over `ZMod (ℓ ^ n)` when `Nat.Coprime m ℓ`).
4. **Concrete ground models (`finiteEtaleCupAlgebra`, `projectiveCupAlgebra`)**:
   zero-dimensional rank-`m` finite étale algebras with diagonal pullback and summation pushforward,
   and the even-degree truncated polynomial algebra `R[h]/(h^{d+1})` of projective space `ℙ^d` in
   arbitrary dimension `d ≥ 0`.

## Main declarations

- `AlgebraicGeometry.EtaleCohomology.koszulSign`,
  `AlgebraicGeometry.EtaleCohomology.koszulSign_symm`,
  `AlgebraicGeometry.EtaleCohomology.koszulSign_mul_self`,
  `AlgebraicGeometry.EtaleCohomology.koszulSign_even_left`,
  `AlgebraicGeometry.EtaleCohomology.koszulSign_even_right`,
  `AlgebraicGeometry.EtaleCohomology.koszulSign_one_one`,
  `AlgebraicGeometry.EtaleCohomology.koszulSign_eq_neg_one_pow_of_add_eq_two_mul`
- `AlgebraicGeometry.EtaleCohomology.GradedCupAlgebra`,
  `AlgebraicGeometry.EtaleCohomology.GradedCupAlgebra.cupPow`,
  `AlgebraicGeometry.EtaleCohomology.GradedCupAlgebra.two_smul_cup_self_of_odd`,
  `AlgebraicGeometry.EtaleCohomology.CompactCupModule`,
  `AlgebraicGeometry.EtaleCohomology.GradedCupAlgebra.toCompactCupModule`,
  `AlgebraicGeometry.EtaleCohomology.FundamentalTraceForm`
- `AlgebraicGeometry.EtaleCohomology.ProperEtaleHom`,
  `AlgebraicGeometry.EtaleCohomology.ProperEtaleHom.id`,
  `AlgebraicGeometry.EtaleCohomology.ProperEtaleHom.comp`,
  `AlgebraicGeometry.EtaleCohomology.ProperEtaleHom.pushforward_pullback_eq_degree_smul`,
  `AlgebraicGeometry.EtaleCohomology.ProperEtaleHom.injective_pullback_of_isUnit_degree`,
  `AlgebraicGeometry.EtaleCohomology.ProperEtaleHom.injective_pullback_zmod_pow_of_coprime`
- `AlgebraicGeometry.EtaleCohomology.FiniteEtaleCohomMod`,
  `AlgebraicGeometry.EtaleCohomology.finiteEtaleCupAlgebra`,
  `AlgebraicGeometry.EtaleCohomology.finiteEtaleCompactModule`,
  `AlgebraicGeometry.EtaleCohomology.pointTraceForm`,
  `AlgebraicGeometry.EtaleCohomology.finiteEtaleProperHom`,
  `AlgebraicGeometry.EtaleCohomology.ProjCohomMod`,
  `AlgebraicGeometry.EtaleCohomology.projectiveCupAlgebra`,
  `AlgebraicGeometry.EtaleCohomology.projectiveCompactModule`,
  `AlgebraicGeometry.EtaleCohomology.projectiveTraceForm`,
  `AlgebraicGeometry.EtaleCohomology.projectiveHyperplaneClass`,
  `AlgebraicGeometry.EtaleCohomology.projectiveHyperplaneClass_pow_ne_zero`,
  `AlgebraicGeometry.EtaleCohomology.projectiveLinePowerProperHom`
-/

@[expose] public section

namespace AlgebraicGeometry.EtaleCohomology

open scoped TateTwistMod

universe u v w

/-! ### 1. Koszul Commutation Sign Arithmetic -/

/-- Koszul graded-commutativity sign `ε(i, j) := (-1) ^ (i * j) : ℤ`. -/
def koszulSign (i j : ℕ) : ℤ := (-1 : ℤ) ^ (i * j)

/-- Definitional unfolding of `koszulSign`. -/
theorem koszulSign_def (i j : ℕ) : koszulSign i j = (-1 : ℤ) ^ (i * j) := rfl

/-- Left degree-zero Koszul sign is `1`. -/
@[scoped simp]
theorem koszulSign_zero_left (j : ℕ) : koszulSign 0 j = 1 := by
  simp only [koszulSign, zero_mul, pow_zero]

/-- Right degree-zero Koszul sign is `1`. -/
@[scoped simp]
theorem koszulSign_zero_right (i : ℕ) : koszulSign i 0 = 1 := by
  simp only [koszulSign, mul_zero, pow_zero]

/-- Symmetry `koszulSign i j = koszulSign j i`. -/
theorem koszulSign_symm (i j : ℕ) : koszulSign i j = koszulSign j i := by
  simp only [koszulSign, mul_comm]

/-- Involutivity `koszulSign i j * koszulSign i j = 1`. -/
@[scoped simp]
theorem koszulSign_mul_self (i j : ℕ) : koszulSign i j * koszulSign i j = 1 := by
  rw [koszulSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Left even-degree Koszul sign `koszulSign (2 * m) j = 1`. -/
@[scoped simp]
theorem koszulSign_even_left (m j : ℕ) : koszulSign (2 * m) j = 1 := by
  rw [koszulSign, mul_assoc, pow_mul, neg_one_sq, one_pow]

/-- Right even-degree Koszul sign `koszulSign i (2 * m) = 1`. -/
@[scoped simp]
theorem koszulSign_even_right (i m : ℕ) : koszulSign i (2 * m) = 1 := by
  rw [koszulSign_symm]
  exact koszulSign_even_left m i

/-- Koszul sign in degree `(1, 1)` is `-1`. -/
@[scoped simp]
theorem koszulSign_one_one : koszulSign 1 1 = -1 := rfl

/-- Left additivity `koszulSign (i₁ + i₂) j = koszulSign i₁ j * koszulSign i₂ j`. -/
theorem koszulSign_add_left (i₁ i₂ j : ℕ) :
    koszulSign (i₁ + i₂) j = koszulSign i₁ j * koszulSign i₂ j := by
  simp only [koszulSign, add_mul, pow_add]

/-- Right additivity `koszulSign i (j₁ + j₂) = koszulSign i j₁ * koszulSign i j₂`. -/
theorem koszulSign_add_right (i j₁ j₂ : ℕ) :
    koszulSign i (j₁ + j₂) = koszulSign i j₁ * koszulSign i j₂ := by
  simp only [koszulSign, mul_add, pow_add]

/-- **Complementary-Degree Parity Law**: whenever `i + j = 2 * d`, `i * j` has the same parity as
`i`, so `koszulSign i j = (-1) ^ i`. -/
theorem koszulSign_eq_neg_one_pow_of_add_eq_two_mul {i j d : ℕ} (h : i + j = 2 * d) :
    koszulSign i j = (-1 : ℤ) ^ i := by
  rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m + m = 2 * m := (two_mul m).symm
    rw [hm, koszulSign_even_left, pow_mul, neg_one_sq, one_pow]
  · have hj_odd : Odd j := by
      refine ⟨d - m - 1, ?_⟩
      omega
    rcases hj_odd with ⟨s, rfl⟩
    have hij : Odd ((2 * m + 1) * (2 * s + 1)) := by
      refine ⟨2 * m * s + m + s, ?_⟩
      ring
    have hi : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [koszulSign, Odd.neg_one_pow hij, Odd.neg_one_pow hi]

/-- Right-hand variant of the complementary-degree parity law: `koszulSign i j = (-1) ^ j` whenever
`i + j = 2 * d`. -/
theorem koszulSign_eq_neg_one_pow_right_of_add_eq_two_mul {i j d : ℕ} (h : i + j = 2 * d) :
    koszulSign i j = (-1 : ℤ) ^ j := by
  rw [koszulSign_symm]
  exact koszulSign_eq_neg_one_pow_of_add_eq_two_mul ((add_comm j i).trans h)

/-! ### 2. Graded Cup-Product Algebras, Compact Modules, and Trace Forms -/

/-- An `ℕ`-graded associative, Koszul graded-commutative `R`-algebra structure on a graded family
of `R`-modules `H : ℕ → Type v`, modeling ordinary étale cohomology `H^•(X, R)` with explicit
degree-sum witnesses `i + j = k`. -/
structure GradedCupAlgebra (R : Type u) [CommRing R] (H : ℕ → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)] : Type (max u v) where
  /-- Degree-`0` multiplicative unit `1 ∈ H^0`. -/
  one : H 0
  /-- Bilinear cup product `H^i →ₗ[R] H^j →ₗ[R] H^k` for `i + j = k`. -/
  cup : ∀ (i j k : ℕ), i + j = k → H i →ₗ[R] H j →ₗ[R] H k
  /-- Left unitality `1 ⌣ x = x`. -/
  one_cup : ∀ (j : ℕ) (x : H j), cup 0 j j (zero_add j) one x = x
  /-- Right unitality `x ⌣ 1 = x`. -/
  cup_one : ∀ (i : ℕ) (x : H i), cup i 0 i (add_zero i) x one = x
  /-- Graded associativity `(x ⌣ y) ⌣ z = x ⌣ (y ⌣ z)`. -/
  cup_assoc :
    ∀ {i j m ij jm n : ℕ} (h₁ : i + j = ij) (h₂ : ij + m = n) (h₃ : j + m = jm)
      (h₄ : i + jm = n) (x : H i) (y : H j) (z : H m),
      cup ij m n h₂ (cup i j ij h₁ x y) z = cup i jm n h₄ x (cup j m jm h₃ y z)
  /-- Koszul graded-commutativity `x ⌣ y = (-1)^(i * j) • (y ⌣ x)`. -/
  cup_comm :
    ∀ {i j k : ℕ} (h₁ : i + j = k) (h₂ : j + i = k) (x : H i) (y : H j),
      cup i j k h₁ x y = koszulSign i j • cup j i k h₂ y x

namespace GradedCupAlgebra

variable {R : Type u} [CommRing R] {H : ℕ → Type v}
  [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]

/-- Iterated cup power `x^[r] ∈ H^(2r)` of a degree-`2` cohomology class `x ∈ H^2` (such as a
hyperplane or Chern class). -/
def cupPow (A : GradedCupAlgebra R H) (x : H 2) : ∀ r : ℕ, H (2 * r)
  | 0 => A.one
  | r + 1 => A.cup (2 * r) 2 (2 * (r + 1)) (by omega) (A.cupPow x r) x

/-- Zeroth cup power is `A.one`. -/
@[scoped simp]
theorem cupPow_zero (A : GradedCupAlgebra R H) (x : H 2) :
    A.cupPow x 0 = A.one := rfl

/-- First cup power `A.cupPow x 1 = x`. -/
@[scoped simp]
theorem cupPow_one (A : GradedCupAlgebra R H) (x : H 2) :
    A.cupPow x 1 = x := by
  change A.cup 0 2 2 (zero_add 2) A.one x = x
  exact A.one_cup 2 x

/-- Multiplicativity of cup powers `x^[a] ⌣ x^[b] = x^[a + b]`. -/
theorem cup_cupPow (A : GradedCupAlgebra R H) (x : H 2) (a : ℕ) :
    ∀ b : ℕ,
      A.cup (2 * a) (2 * b) (2 * (a + b)) (by omega) (A.cupPow x a) (A.cupPow x b) =
        A.cupPow x (a + b)
  | 0 => A.cup_one (2 * a) (A.cupPow x a)
  | b + 1 => by
      have hassoc := A.cup_assoc (i := 2 * a) (j := 2 * b) (m := 2)
        (ij := 2 * (a + b)) (jm := 2 * (b + 1)) (n := 2 * (a + (b + 1)))
        (by omega) (by omega) (by omega) (by omega)
        (A.cupPow x a) (A.cupPow x b) x
      change A.cup (2 * a) (2 * (b + 1)) (2 * (a + (b + 1))) _ (A.cupPow x a)
        (A.cup (2 * b) 2 (2 * (b + 1)) _ (A.cupPow x b) x) =
        A.cup (2 * (a + b)) 2 (2 * (a + (b + 1))) _ (A.cupPow x (a + b)) x
      rw [← hassoc, A.cup_cupPow x a b]

/-- Odd-degree skew-symmetry: `(2 : ℤ) • (x ⌣ x) = 0` for every odd-degree class `x ∈ H^i`. -/
theorem two_smul_cup_self_of_odd (A : GradedCupAlgebra R H)
    {i k : ℕ} (hi : Odd i) (hk : i + i = k) (x : H i) :
    (2 : ℤ) • A.cup i i k hk x x = 0 := by
  have hcomm := A.cup_comm hk hk x x
  have hodd_mul : Odd (i * i) := hi.mul hi
  have hsign : koszulSign i i = -1 := by
    rw [koszulSign, Odd.neg_one_pow hodd_mul]
  rw [hsign, neg_one_zsmul] at hcomm
  rw [two_zsmul]
  exact add_eq_zero_iff_eq_neg.mpr hcomm

end GradedCupAlgebra

/-- An `ℕ`-graded compactly supported module `Hc` over a graded cup algebra `A`, equipped with
bilateral cup pairings compatible with `A.cup` and Koszul commutation. -/
structure CompactCupModule (R : Type u) [CommRing R]
    {H : ℕ → Type v} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    (A : GradedCupAlgebra R H)
    (Hc : ℕ → Type w) [∀ i, AddCommGroup (Hc i)] [∀ i, Module R (Hc i)] :
    Type (max u v w) where
  /-- Right-action cup pairing `H^i_c →ₗ[R] H^j →ₗ[R] H^k_c` (`i + j = k`). -/
  cupLeft : ∀ (i j k : ℕ), i + j = k → Hc i →ₗ[R] H j →ₗ[R] Hc k
  /-- Left-action cup pairing `H^i →ₗ[R] H^j_c →ₗ[R] H^k_c` (`i + j = k`). -/
  cupRight : ∀ (i j k : ℕ), i + j = k → H i →ₗ[R] Hc j →ₗ[R] Hc k
  /-- Right unitality `x ⌣_L 1 = x`. -/
  cupLeft_one : ∀ (i : ℕ) (x : Hc i), cupLeft i 0 i (add_zero i) x A.one = x
  /-- Left unitality `1 ⌣_R x = x`. -/
  one_cupRight : ∀ (j : ℕ) (x : Hc j), cupRight 0 j j (zero_add j) A.one x = x
  /-- Mixed associativity `(x ⌣_L y) ⌣_L z = x ⌣_L (y ⌣ z)`. -/
  cupLeft_assoc :
    ∀ {i j m ij jm n : ℕ} (h₁ : i + j = ij) (h₂ : ij + m = n) (h₃ : j + m = jm)
      (h₄ : i + jm = n) (x : Hc i) (y : H j) (z : H m),
      cupLeft ij m n h₂ (cupLeft i j ij h₁ x y) z =
        cupLeft i jm n h₄ x (A.cup j m jm h₃ y z)
  /-- Koszul symmetry `x ⌣_L y = (-1)^(i * j) • (y ⌣_R x)`. -/
  cupLeft_comm_cupRight :
    ∀ {i j k : ℕ} (h₁ : i + j = k) (h₂ : j + i = k) (x : Hc i) (y : H j),
      cupLeft i j k h₁ x y = koszulSign i j • cupRight j i k h₂ y x

/-- Tautological compactly supported cup module `Hc = H` of a proper scheme. -/
def GradedCupAlgebra.toCompactCupModule {R : Type u} [CommRing R]
    {H : ℕ → Type v} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    (A : GradedCupAlgebra R H) : CompactCupModule R A H where
  cupLeft := A.cup
  cupRight := A.cup
  cupLeft_one := A.cup_one
  one_cupRight := A.one_cup
  cupLeft_assoc := A.cup_assoc
  cupLeft_comm_cupRight := A.cup_comm

/-- A **fundamental trace form** in geometric dimension `d : ℕ` is a top-degree `R`-linear
equivalence `tr : Hc (2 * d) ≃ₗ[R] R`. -/
structure FundamentalTraceForm (R : Type u) [CommRing R]
    {H : ℕ → Type v} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {A : GradedCupAlgebra R H}
    {Hc : ℕ → Type w} [∀ i, AddCommGroup (Hc i)] [∀ i, Module R (Hc i)]
    (_M : CompactCupModule R A Hc) (d : ℕ) : Type (max u w) where
  /-- Top-degree trace `R`-linear equivalence `H^(2d)_c ≃ₗ[R] R`. -/
  traceEquiv : Hc (2 * d) ≃ₗ[R] R

namespace FundamentalTraceForm

variable {R : Type u} [CommRing R]
  {H : ℕ → Type v} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
  {A : GradedCupAlgebra R H}
  {Hc : ℕ → Type w} [∀ i, AddCommGroup (Hc i)] [∀ i, Module R (Hc i)]
  {M : CompactCupModule R A Hc} {d : ℕ}

/-- Underlying `R`-linear trace homomorphism `H^(2d)_c →ₗ[R] R`. -/
def trace (T : FundamentalTraceForm R M d) : Hc (2 * d) →ₗ[R] R :=
  T.traceEquiv.toLinearMap

/-- Canonical top-degree cotrace generator `η := tr⁻¹(1) ∈ H^(2d)_c`. -/
def cotraceGen (T : FundamentalTraceForm R M d) : Hc (2 * d) :=
  T.traceEquiv.symm 1

/-- Evaluation `T.trace T.cotraceGen = 1`. -/
@[scoped simp]
theorem trace_cotraceGen (T : FundamentalTraceForm R M d) :
    T.trace T.cotraceGen = 1 :=
  T.traceEquiv.apply_symm_apply 1

/-- Every top-degree class `u ∈ H^(2d)_c` equals `(T.trace u) • T.cotraceGen`. -/
theorem eq_trace_smul_cotraceGen (T : FundamentalTraceForm R M d) (u : Hc (2 * d)) :
    u = T.trace u • T.cotraceGen := by
  apply T.traceEquiv.injective
  change T.trace u = T.trace (T.trace u • T.cotraceGen)
  rw [map_smul, T.trace_cotraceGen, smul_eq_mul, mul_one]

/-- Bijectivity of `T.trace`. -/
theorem bijective_trace (T : FundamentalTraceForm R M d) :
    Function.Bijective T.trace :=
  T.traceEquiv.bijective

end FundamentalTraceForm

/-! ### 3. Proper–Étale Projection Formula and Coprime-Degree Transfer Splitting -/

/-- A proper–étale morphism between graded cup algebras with compactly supported modules consists
of a contravariant graded algebra homomorphism `pullback : HY^• → HX^•` and a covariant linear
pushforward `pushforward : HXc^• → HYc^•` satisfying the projection formula
`f_*(x ⌣_L f^*(y)) = f_*(x) ⌣_L y`. -/
structure ProperEtaleHom {R : Type u} [CommRing R]
    {HX HY : ℕ → Type v}
    [∀ i, AddCommGroup (HX i)] [∀ i, Module R (HX i)]
    [∀ i, AddCommGroup (HY i)] [∀ i, Module R (HY i)]
    {AX : GradedCupAlgebra R HX} {AY : GradedCupAlgebra R HY}
    {HXc HYc : ℕ → Type w}
    [∀ i, AddCommGroup (HXc i)] [∀ i, Module R (HXc i)]
    [∀ i, AddCommGroup (HYc i)] [∀ i, Module R (HYc i)]
    (MX : CompactCupModule R AX HXc)
    (MY : CompactCupModule R AY HYc) : Type (max u v w) where
  /-- Contravariant pullback `f^* : H_Y^j →ₗ[R] H_X^j`. -/
  pullback : ∀ j : ℕ, HY j →ₗ[R] HX j
  /-- Covariant compactly supported pushforward `f_* : H_{X,c}^i →ₗ[R] H_{Y,c}^i`. -/
  pushforward : ∀ i : ℕ, HXc i →ₗ[R] HYc i
  /-- Unitality `f^*(1_Y) = 1_X`. -/
  pullback_one : pullback 0 AY.one = AX.one
  /-- Multiplicativity `f^*(y₁ ⌣ y₂) = f^*(y₁) ⌣ f^*(y₂)`. -/
  pullback_cup :
    ∀ {i j k : ℕ} (h : i + j = k) (y₁ : HY i) (y₂ : HY j),
      pullback k (AY.cup i j k h y₁ y₂) = AX.cup i j k h (pullback i y₁) (pullback j y₂)
  /-- Proper–étale projection formula `f_*(x ⌣_L f^*(y)) = f_*(x) ⌣_L y`. -/
  proj_formula :
    ∀ {i j k : ℕ} (h : i + j = k) (x : HXc i) (y : HY j),
      pushforward k (MX.cupLeft i j k h x (pullback j y)) =
        MY.cupLeft i j k h (pushforward i x) y

namespace ProperEtaleHom

/-- Identity proper–étale morphism. -/
def id {R : Type u} [CommRing R]
    {H : ℕ → Type v} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {A : GradedCupAlgebra R H}
    {Hc : ℕ → Type w} [∀ i, AddCommGroup (Hc i)] [∀ i, Module R (Hc i)]
    (M : CompactCupModule R A Hc) : ProperEtaleHom M M where
  pullback _ := LinearMap.id
  pushforward _ := LinearMap.id
  pullback_one := rfl
  pullback_cup _ _ _ := rfl
  proj_formula _ _ _ := rfl

/-- Composition of proper–étale morphisms `(g ∘ f)^* = f^* ∘ g^*`, `(g ∘ f)_* = g_* ∘ f_*`. -/
def comp {R : Type u} [CommRing R]
    {HX HY HZ : ℕ → Type v}
    [∀ i, AddCommGroup (HX i)] [∀ i, Module R (HX i)]
    [∀ i, AddCommGroup (HY i)] [∀ i, Module R (HY i)]
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module R (HZ i)]
    {AX : GradedCupAlgebra R HX} {AY : GradedCupAlgebra R HY} {AZ : GradedCupAlgebra R HZ}
    {HXc HYc HZc : ℕ → Type w}
    [∀ i, AddCommGroup (HXc i)] [∀ i, Module R (HXc i)]
    [∀ i, AddCommGroup (HYc i)] [∀ i, Module R (HYc i)]
    [∀ i, AddCommGroup (HZc i)] [∀ i, Module R (HZc i)]
    {MX : CompactCupModule R AX HXc}
    {MY : CompactCupModule R AY HYc}
    {MZ : CompactCupModule R AZ HZc}
    (g : ProperEtaleHom MY MZ) (f : ProperEtaleHom MX MY) :
    ProperEtaleHom MX MZ where
  pullback j := (f.pullback j).comp (g.pullback j)
  pushforward i := (g.pushforward i).comp (f.pushforward i)
  pullback_one := by
    simp only [LinearMap.comp_apply, g.pullback_one, f.pullback_one]
  pullback_cup h z₁ z₂ := by
    simp only [LinearMap.comp_apply, g.pullback_cup h, f.pullback_cup h]
  proj_formula h x z := by
    simp only [LinearMap.comp_apply, f.proj_formula h, g.proj_formula h]

/-- **Transfer Identity**: for a proper morphism `f : AX.toCompactCupModule → AY.toCompactCupModule`
with `f_*(1_X) = m • 1_Y` (`m : ℕ`), every `y ∈ H_Y^j` satisfies `f_*(f^*(y)) = m • y`. -/
theorem pushforward_pullback_eq_degree_smul {R : Type u} [CommRing R]
    {HX HY : ℕ → Type v}
    [∀ i, AddCommGroup (HX i)] [∀ i, Module R (HX i)]
    [∀ i, AddCommGroup (HY i)] [∀ i, Module R (HY i)]
    {AX : GradedCupAlgebra R HX} {AY : GradedCupAlgebra R HY}
    (f : ProperEtaleHom AX.toCompactCupModule AY.toCompactCupModule)
    {m : ℕ} (hdeg : f.pushforward 0 AX.one = (m : R) • AY.one) (j : ℕ) (y : HY j) :
    f.pushforward j (f.pullback j y) = (m : R) • y := by
  have h1 : AX.toCompactCupModule.cupLeft 0 j j (zero_add j) AX.one (f.pullback j y) =
      f.pullback j y := AX.one_cup j (f.pullback j y)
  rw [← h1, f.proj_formula (zero_add j) AX.one y, hdeg]
  change AY.cup 0 j j (zero_add j) ((m : R) • AY.one) y = (m : R) • y
  rw [map_smul, LinearMap.smul_apply, AY.one_cup j y]

/-- **Split Injectivity of Pullback**: when `f_*(1_X) = m • 1_Y` with `(m : R)` invertible in `R`,
`f^*` is injective in every degree `j`. -/
theorem injective_pullback_of_isUnit_degree {R : Type u} [CommRing R]
    {HX HY : ℕ → Type v}
    [∀ i, AddCommGroup (HX i)] [∀ i, Module R (HX i)]
    [∀ i, AddCommGroup (HY i)] [∀ i, Module R (HY i)]
    {AX : GradedCupAlgebra R HX} {AY : GradedCupAlgebra R HY}
    (f : ProperEtaleHom AX.toCompactCupModule AY.toCompactCupModule)
    {m : ℕ} (hdeg : f.pushforward 0 AX.one = (m : R) • AY.one) (hu : IsUnit (m : R)) (j : ℕ) :
    Function.Injective (f.pullback j) := by
  rcases hu with ⟨u, hu_eq⟩
  have hleft : Function.LeftInverse
      (fun x ↦ (↑u⁻¹ : R) • f.pushforward j x) (f.pullback j) := by
    intro y
    dsimp only
    rw [f.pushforward_pullback_eq_degree_smul hdeg j y, ← hu_eq, smul_smul,
      Units.inv_mul, one_smul]
  exact hleft.injective

/-- Specialization to `R = ZMod (ℓ ^ n)`: if `Nat.Coprime m ℓ` and `f_*(1_X) = m • 1_Y`, then
`f^* : H_Y^j → H_X^j` is injective in every degree `j`. -/
theorem injective_pullback_zmod_pow_of_coprime {ℓ n m : ℕ}
    {HX HY : ℕ → Type v}
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    [∀ i, AddCommGroup (HY i)] [∀ i, Module (ZMod (ℓ ^ n)) (HY i)]
    {AX : GradedCupAlgebra (ZMod (ℓ ^ n)) HX} {AY : GradedCupAlgebra (ZMod (ℓ ^ n)) HY}
    (f : ProperEtaleHom AX.toCompactCupModule AY.toCompactCupModule)
    (hdeg : f.pushforward 0 AX.one = (m : ZMod (ℓ ^ n)) • AY.one)
    (hcop : Nat.Coprime m ℓ) (j : ℕ) :
    Function.Injective (f.pullback j) := by
  have hcop_pow : Nat.Coprime m (ℓ ^ n) := hcop.pow_right n
  have hu : IsUnit (m : ZMod (ℓ ^ n)) := (ZMod.isUnit_iff_coprime m (ℓ ^ n)).mpr hcop_pow
  exact f.injective_pullback_of_isUnit_degree hdeg hu j

end ProperEtaleHom

/-! ### 4. Ground Realization 1: Zero-Dimensional Rank-`m` Finite Étale Schemes -/

/-- Degree-`i` cohomology carrier of a zero-dimensional finite étale scheme of degree `m`:
equal to `Fin m → R` in degree `0` and `0` in degrees `i ≥ 1`. -/
structure FiniteEtaleCohomMod (R : Type u) [CommRing R] (m i : ℕ) : Type u where
  /-- Underlying `m`-tuple of `R`-values (forced to `0` when `i ≠ 0`). -/
  vec : Fin m → R
  /-- Vanishing in all positive degrees `i ≠ 0`. -/
  vanish : i ≠ 0 → vec = 0

namespace FiniteEtaleCohomMod

/-- Extensionality for `FiniteEtaleCohomMod`. -/
theorem ext {R : Type u} [CommRing R] {m i : ℕ} {x y : FiniteEtaleCohomMod R m i}
    (h : x.vec = y.vec) : x = y := by
  cases x
  cases y
  congr

/-- Scoped `AddCommGroup` on `FiniteEtaleCohomMod R m i`. -/
scoped instance instAddCommGroup (R : Type u) [CommRing R] (m i : ℕ) :
    AddCommGroup (FiniteEtaleCohomMod R m i) where
  zero := ⟨0, fun _ ↦ rfl⟩
  add x y := ⟨x.vec + y.vec, fun hi ↦ by rw [x.vanish hi, y.vanish hi, add_zero]⟩
  neg x := ⟨-x.vec, fun hi ↦ by rw [x.vanish hi, neg_zero]⟩
  sub x y := ⟨x.vec - y.vec, fun hi ↦ by rw [x.vanish hi, y.vanish hi, sub_zero]⟩
  nsmul k x := ⟨k • x.vec, fun hi ↦ by rw [x.vanish hi, smul_zero]⟩
  zsmul k x := ⟨k • x.vec, fun hi ↦ by rw [x.vanish hi, smul_zero]⟩
  add_assoc x y z := ext (add_assoc x.vec y.vec z.vec)
  zero_add x := ext (zero_add x.vec)
  add_zero x := ext (add_zero x.vec)
  nsmul_zero x := ext (zero_nsmul x.vec)
  nsmul_succ k x := ext (succ_nsmul x.vec k)
  zsmul_zero' x := ext (zero_zsmul x.vec)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k x.vec)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k x.vec)
  neg_add_cancel x := ext (neg_add_cancel x.vec)
  add_comm x y := ext (add_comm x.vec y.vec)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.vec y.vec)

/-- Scoped `Module R` on `FiniteEtaleCohomMod R m i`. -/
scoped instance instModule (R : Type u) [CommRing R] (m i : ℕ) :
    Module R (FiniteEtaleCohomMod R m i) where
  smul a x := ⟨a • x.vec, fun hi ↦ by rw [x.vanish hi, smul_zero]⟩
  one_smul x := ext (one_smul R x.vec)
  mul_smul a b x := ext (mul_smul a b x.vec)
  smul_zero a := ext (smul_zero a)
  smul_add a x y := ext (smul_add a x.vec y.vec)
  add_smul a b x := ext (add_smul a b x.vec)
  zero_smul x := ext (zero_smul R x.vec)

/-- Coordinate of `0` in `FiniteEtaleCohomMod`. -/
@[scoped simp]
theorem vec_zero (R : Type u) [CommRing R] (m i : ℕ) :
    (0 : FiniteEtaleCohomMod R m i).vec = 0 := rfl

/-- Coordinate of `a • x` in `FiniteEtaleCohomMod`. -/
@[scoped simp]
theorem vec_smul {R : Type u} [CommRing R] {m i : ℕ} (a : R) (x : FiniteEtaleCohomMod R m i) :
    (a • x).vec = a • x.vec := rfl

/-- Coordinate of `k • x` (`k : ℤ`) in `FiniteEtaleCohomMod`. -/
@[scoped simp]
theorem vec_zsmul {R : Type u} [CommRing R] {m i : ℕ} (k : ℤ) (x : FiniteEtaleCohomMod R m i) :
    (k • x).vec = k • x.vec := rfl

/-- Degree-`0` `R`-linear equivalence `FiniteEtaleCohomMod R m 0 ≃ₗ[R] (Fin m → R)`. -/
def degZeroEquiv (R : Type u) [CommRing R] (m : ℕ) :
    FiniteEtaleCohomMod R m 0 ≃ₗ[R] (Fin m → R) where
  toFun x := x.vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v, fun h ↦ False.elim (h rfl)⟩
  left_inv _ := ext rfl
  right_inv _ := rfl

end FiniteEtaleCohomMod

open scoped FiniteEtaleCohomMod

/-- Ground realization 1 for `GradedCupAlgebra`: zero-dimensional finite étale scheme of degree
`m : ℕ` (`H^0 = Fin m → R` with coordinatewise cup product, `H^{>0} = 0`). -/
def finiteEtaleCupAlgebra (R : Type u) [CommRing R] (m : ℕ) :
    GradedCupAlgebra R (FiniteEtaleCohomMod R m) where
  one := ⟨fun _ ↦ 1, fun h ↦ False.elim (h rfl)⟩
  cup i j k hk :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨x.vec * y.vec, fun hk0 ↦ by
            have hij : i ≠ 0 ∨ j ≠ 0 := by omega
            rcases hij with hi | hj
            · rw [x.vanish hi, zero_mul]
            · rw [y.vanish hj, mul_zero]⟩
          map_add' := fun y₁ y₂ ↦ FiniteEtaleCohomMod.ext (mul_add x.vec y₁.vec y₂.vec)
          map_smul' := fun b y ↦
            FiniteEtaleCohomMod.ext (mul_smul_comm b x.vec y.vec) }
      map_add' := fun x₁ x₂ ↦ by
        ext y : 1
        exact FiniteEtaleCohomMod.ext (add_mul x₁.vec x₂.vec y.vec)
      map_smul' := fun a x ↦ by
        ext y : 1
        exact FiniteEtaleCohomMod.ext (smul_mul_assoc a x.vec y.vec) }
  one_cup j x := by
    apply FiniteEtaleCohomMod.ext
    ext s
    exact one_mul (x.vec s)
  cup_one i x := by
    apply FiniteEtaleCohomMod.ext
    ext s
    exact mul_one (x.vec s)
  cup_assoc _ _ _ _ x y z := FiniteEtaleCohomMod.ext (mul_assoc x.vec y.vec z.vec)
  cup_comm {i j k} h₁ h₂ x y := by
    apply FiniteEtaleCohomMod.ext
    change x.vec * y.vec = koszulSign i j • (y.vec * x.vec)
    by_cases hi : i = 0
    · subst hi
      rw [koszulSign_zero_left, one_zsmul, mul_comm]
    · rw [x.vanish hi, zero_mul, mul_zero, smul_zero]

/-- Ground realization 1 for `CompactCupModule`: proper compact module of
`finiteEtaleCupAlgebra`. -/
def finiteEtaleCompactModule (R : Type u) [CommRing R] (m : ℕ) :
    CompactCupModule R (finiteEtaleCupAlgebra R m) (FiniteEtaleCohomMod R m) :=
  (finiteEtaleCupAlgebra R m).toCompactCupModule

/-- Ground realization 1 for `FundamentalTraceForm`: the zero-dimensional point (`m = 1, d = 0`)
trace isomorphism `H^0(Spec k, R) ≃ₗ[R] R`. -/
def pointTraceForm (R : Type u) [CommRing R] :
    FundamentalTraceForm R (finiteEtaleCompactModule R 1) 0 where
  traceEquiv :=
    { toFun := fun x ↦ x.vec 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun r ↦ ⟨fun _ ↦ r, fun h ↦ False.elim (h rfl)⟩
      left_inv := fun x ↦ by
        apply FiniteEtaleCohomMod.ext
        ext ⟨s, hs⟩
        have hs0 : s = 0 := by omega
        subst hs0
        rfl
      right_inv := fun _ ↦ rfl }

/-- Ground realization 1 for `ProperEtaleHom`: structure morphism `π : ∐_{s=1}^m Spec k → Spec k`
with diagonal pullback `c ↦ (c, …, c)` and summation pushforward `v ↦ ∑_s v_s`. -/
def finiteEtaleProperHom (R : Type u) [CommRing R] (m : ℕ) :
    ProperEtaleHom (finiteEtaleCompactModule R m) (finiteEtaleCompactModule R 1) where
  pullback i :=
    { toFun := fun y ↦ ⟨fun _ ↦ y.vec 0, fun hi ↦ by
        ext _
        exact congrFun (y.vanish hi) 0⟩
      map_add' := fun _ _ ↦ FiniteEtaleCohomMod.ext rfl
      map_smul' := fun _ _ ↦ FiniteEtaleCohomMod.ext rfl }
  pushforward i :=
    { toFun := fun x ↦ ⟨fun _ ↦ ∑ s : Fin m, x.vec s, fun hi ↦ by
        ext _
        rw [x.vanish hi]
        exact Finset.sum_const_zero⟩
      map_add' := fun x₁ x₂ ↦ by
        apply FiniteEtaleCohomMod.ext
        ext _
        change (∑ s : Fin m, (x₁.vec s + x₂.vec s)) =
          (∑ s : Fin m, x₁.vec s) + ∑ s : Fin m, x₂.vec s
        exact Finset.sum_add_distrib
      map_smul' := fun a x ↦ by
        apply FiniteEtaleCohomMod.ext
        ext _
        change (∑ s : Fin m, a * x.vec s) = a * ∑ s : Fin m, x.vec s
        exact (Finset.mul_sum Finset.univ (fun s ↦ x.vec s) a).symm }
  pullback_one := FiniteEtaleCohomMod.ext rfl
  pullback_cup _ _ _ := FiniteEtaleCohomMod.ext rfl
  proj_formula _ x y := by
    apply FiniteEtaleCohomMod.ext
    ext s₀
    rw [Fin.eq_zero s₀]
    change (∑ s : Fin m, x.vec s * y.vec 0) = (∑ s : Fin m, x.vec s) * y.vec 0
    exact (Finset.sum_mul Finset.univ (fun s ↦ x.vec s) (y.vec 0)).symm

/-- Degree law `π_*(1_X) = m • 1_{Spec k}` for `finiteEtaleProperHom R m`. -/
theorem finiteEtaleProperHom_pushforward_one (R : Type u) [CommRing R] (m : ℕ) :
    (finiteEtaleProperHom R m).pushforward 0 (finiteEtaleCupAlgebra R m).one =
      (m : R) • (finiteEtaleCupAlgebra R 1).one := by
  apply FiniteEtaleCohomMod.ext
  ext _
  change (∑ _s : Fin m, (1 : R)) = (m : R) * 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 5. Ground Realization 2: Projective Space `ℙ^d` Truncated Polynomial Algebra -/

/-- Degree-`i` cohomology carrier of projective space `ℙ^d` over `R`: equal to `R · h^(i/2)` when
`i % 2 = 0 ∧ i ≤ 2 * d`, and `0` in odd degrees and degrees `> 2 * d`. -/
structure ProjCohomMod (R : Type u) [CommRing R] (d i : ℕ) : Type u where
  /-- Scalar coefficient of `h^(i/2)` (forced to `0` outside even degrees `≤ 2d`). -/
  coeff : R
  /-- Vanishing in odd degrees and above top degree `2d`. -/
  vanish : ¬ (i % 2 = 0 ∧ i ≤ 2 * d) → coeff = 0

namespace ProjCohomMod

/-- Extensionality for `ProjCohomMod`. -/
theorem ext {R : Type u} [CommRing R] {d i : ℕ} {x y : ProjCohomMod R d i}
    (h : x.coeff = y.coeff) : x = y := by
  cases x
  cases y
  congr

/-- Scoped `AddCommGroup` on `ProjCohomMod R d i`. -/
scoped instance instAddCommGroup (R : Type u) [CommRing R] (d i : ℕ) :
    AddCommGroup (ProjCohomMod R d i) where
  zero := ⟨0, fun _ ↦ rfl⟩
  add x y := ⟨x.coeff + y.coeff, fun h ↦ by rw [x.vanish h, y.vanish h, add_zero]⟩
  neg x := ⟨-x.coeff, fun h ↦ by rw [x.vanish h, neg_zero]⟩
  sub x y := ⟨x.coeff - y.coeff, fun h ↦ by rw [x.vanish h, y.vanish h, sub_zero]⟩
  nsmul k x := ⟨k • x.coeff, fun h ↦ by rw [x.vanish h, smul_zero]⟩
  zsmul k x := ⟨k • x.coeff, fun h ↦ by rw [x.vanish h, smul_zero]⟩
  add_assoc x y z := ext (add_assoc x.coeff y.coeff z.coeff)
  zero_add x := ext (zero_add x.coeff)
  add_zero x := ext (add_zero x.coeff)
  nsmul_zero x := ext (zero_nsmul x.coeff)
  nsmul_succ k x := ext (succ_nsmul x.coeff k)
  zsmul_zero' x := ext (zero_zsmul x.coeff)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k x.coeff)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k x.coeff)
  neg_add_cancel x := ext (neg_add_cancel x.coeff)
  add_comm x y := ext (add_comm x.coeff y.coeff)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.coeff y.coeff)

/-- Scoped `Module R` on `ProjCohomMod R d i`. -/
scoped instance instModule (R : Type u) [CommRing R] (d i : ℕ) :
    Module R (ProjCohomMod R d i) where
  smul a x := ⟨a * x.coeff, fun h ↦ by rw [x.vanish h, mul_zero]⟩
  one_smul x := ext (one_mul x.coeff)
  mul_smul a b x := ext (mul_assoc a b x.coeff)
  smul_zero a := ext (mul_zero a)
  smul_add a x y := ext (mul_add a x.coeff y.coeff)
  add_smul a b x := ext (right_distrib a b x.coeff)
  zero_smul x := ext (zero_mul x.coeff)

/-- Coefficient of `0` in `ProjCohomMod`. -/
@[scoped simp]
theorem coeff_zero (R : Type u) [CommRing R] (d i : ℕ) :
    (0 : ProjCohomMod R d i).coeff = 0 := rfl

/-- Coefficient of `a • x` in `ProjCohomMod`. -/
@[scoped simp]
theorem coeff_smul {R : Type u} [CommRing R] {d i : ℕ} (a : R) (x : ProjCohomMod R d i) :
    (a • x).coeff = a * x.coeff := rfl

/-- Coefficient of `k • x` (`k : ℤ`) in `ProjCohomMod`. -/
@[scoped simp]
theorem coeff_zsmul {R : Type u} [CommRing R] {d i : ℕ} (k : ℤ) (x : ProjCohomMod R d i) :
    (k • x).coeff = k • x.coeff := rfl

/-- Even-degree `R`-linear equivalence `ProjCohomMod R d (2 * r) ≃ₗ[R] R` for `r ≤ d`. -/
def evenDegEquiv (R : Type u) [CommRing R] {d r : ℕ} (hr : r ≤ d) :
    ProjCohomMod R d (2 * r) ≃ₗ[R] R where
  toFun x := x.coeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨a, fun h ↦ False.elim (h ⟨by omega, by omega⟩)⟩
  left_inv _ := ext rfl
  right_inv _ := rfl

/-- Outside even degrees `≤ 2d`, `ProjCohomMod R d i` is a `Subsingleton`. -/
theorem subsingleton_of_not_even_le {R : Type u} [CommRing R] {d i : ℕ}
    (h : ¬ (i % 2 = 0 ∧ i ≤ 2 * d)) : Subsingleton (ProjCohomMod R d i) :=
  ⟨fun x y ↦ ext ((x.vanish h).trans (y.vanish h).symm)⟩

end ProjCohomMod

open scoped ProjCohomMod

/-- Ground realization 2 for `GradedCupAlgebra`: even-degree truncated polynomial algebra
`H^•(ℙ^d, R) ≅ R[h]/(h^(d+1))` in arbitrary dimension `d ≥ 0`. -/
def projectiveCupAlgebra (R : Type u) [CommRing R] (d : ℕ) :
    GradedCupAlgebra R (ProjCohomMod R d) where
  one := ⟨1, fun h ↦ False.elim (h ⟨rfl, Nat.zero_le _⟩)⟩
  cup i j k hk :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            ⟨if k % 2 = 0 ∧ k ≤ 2 * d then x.coeff * y.coeff else 0,
              fun hnot ↦ by simp only [hnot, ite_false]⟩
          map_add' := fun y₁ y₂ ↦ by
            apply ProjCohomMod.ext
            change (if k % 2 = 0 ∧ k ≤ 2 * d then x.coeff * (y₁.coeff + y₂.coeff) else 0) =
              (if k % 2 = 0 ∧ k ≤ 2 * d then x.coeff * y₁.coeff else 0) +
                (if k % 2 = 0 ∧ k ≤ 2 * d then x.coeff * y₂.coeff else 0)
            split_ifs
            · exact mul_add x.coeff y₁.coeff y₂.coeff
            · exact (add_zero 0).symm
          map_smul' := fun b y ↦ by
            apply ProjCohomMod.ext
            change (if k % 2 = 0 ∧ k ≤ 2 * d then x.coeff * (b * y.coeff) else 0) =
              b * (if k % 2 = 0 ∧ k ≤ 2 * d then x.coeff * y.coeff else 0)
            split_ifs
            · ring
            · exact (mul_zero b).symm }
      map_add' := fun x₁ x₂ ↦ by
        ext y : 1
        apply ProjCohomMod.ext
        change (if k % 2 = 0 ∧ k ≤ 2 * d then (x₁.coeff + x₂.coeff) * y.coeff else 0) =
          (if k % 2 = 0 ∧ k ≤ 2 * d then x₁.coeff * y.coeff else 0) +
            (if k % 2 = 0 ∧ k ≤ 2 * d then x₂.coeff * y.coeff else 0)
        split_ifs
        · exact add_mul x₁.coeff x₂.coeff y.coeff
        · exact (add_zero 0).symm
      map_smul' := fun a x ↦ by
        ext y : 1
        apply ProjCohomMod.ext
        change (if k % 2 = 0 ∧ k ≤ 2 * d then a * x.coeff * y.coeff else 0) =
          a * (if k % 2 = 0 ∧ k ≤ 2 * d then x.coeff * y.coeff else 0)
        split_ifs
        · exact mul_assoc a x.coeff y.coeff
        · exact (mul_zero a).symm }
  one_cup j x := by
    apply ProjCohomMod.ext
    change (if j % 2 = 0 ∧ j ≤ 2 * d then 1 * x.coeff else 0) = x.coeff
    by_cases hj : j % 2 = 0 ∧ j ≤ 2 * d
    · simp only [hj, and_self, ite_true, one_mul]
    · simp only [hj, ite_false, x.vanish hj]
  cup_one i x := by
    apply ProjCohomMod.ext
    change (if i % 2 = 0 ∧ i ≤ 2 * d then x.coeff * 1 else 0) = x.coeff
    by_cases hi : i % 2 = 0 ∧ i ≤ 2 * d
    · simp only [hi, and_self, ite_true, mul_one]
    · simp only [hi, ite_false, x.vanish hi]
  cup_assoc {i j m ij jm n} h₁ h₂ h₃ h₄ x y z := by
    apply ProjCohomMod.ext
    change (if n % 2 = 0 ∧ n ≤ 2 * d then
        (if ij % 2 = 0 ∧ ij ≤ 2 * d then x.coeff * y.coeff else 0) * z.coeff else 0) =
      (if n % 2 = 0 ∧ n ≤ 2 * d then
        x.coeff * (if jm % 2 = 0 ∧ jm ≤ 2 * d then y.coeff * z.coeff else 0) else 0)
    by_cases hi : i % 2 = 0 ∧ i ≤ 2 * d
    · by_cases hj : j % 2 = 0 ∧ j ≤ 2 * d
      · by_cases hm : m % 2 = 0 ∧ m ≤ 2 * d
        · by_cases hn : n ≤ 2 * d
          · have hij : ij % 2 = 0 ∧ ij ≤ 2 * d := ⟨by omega, by omega⟩
            have hjm : jm % 2 = 0 ∧ jm ≤ 2 * d := ⟨by omega, by omega⟩
            have hne : n % 2 = 0 ∧ n ≤ 2 * d := ⟨by omega, hn⟩
            simp only [hne, hij, hjm, and_self, ite_true, mul_assoc]
          · have hnotn : ¬ (n % 2 = 0 ∧ n ≤ 2 * d) := fun h ↦ hn h.2
            simp only [hnotn, ite_false]
        · rw [z.vanish hm]
          simp only [mul_zero, ite_self]
      · rw [y.vanish hj]
        simp only [mul_zero, zero_mul, ite_self]
    · rw [x.vanish hi]
      simp only [zero_mul, ite_self]
  cup_comm {i j k} h₁ h₂ x y := by
    apply ProjCohomMod.ext
    change (if k % 2 = 0 ∧ k ≤ 2 * d then x.coeff * y.coeff else 0) =
      koszulSign i j • (if k % 2 = 0 ∧ k ≤ 2 * d then y.coeff * x.coeff else 0)
    by_cases hi : i % 2 = 0 ∧ i ≤ 2 * d
    · have hks : koszulSign i j = 1 := by
        have hi_eq : i = 2 * (i / 2) := by omega
        rw [hi_eq, koszulSign_even_left]
      rw [hks, one_zsmul]
      split_ifs
      · exact mul_comm x.coeff y.coeff
      · rfl
    · rw [x.vanish hi]
      simp only [zero_mul, mul_zero, ite_self, smul_zero]

/-- Ground realization 2 for `CompactCupModule`: proper compact module of `ℙ^d`. -/
def projectiveCompactModule (R : Type u) [CommRing R] (d : ℕ) :
    CompactCupModule R (projectiveCupAlgebra R d) (ProjCohomMod R d) :=
  (projectiveCupAlgebra R d).toCompactCupModule

/-- Ground realization 2 for `FundamentalTraceForm`: top-degree trace isomorphism
`tr : H^(2d)(ℙ^d, R) ≃ₗ[R] R` sending `c · h^d ↦ c`. -/
def projectiveTraceForm (R : Type u) [CommRing R] (d : ℕ) :
    FundamentalTraceForm R (projectiveCompactModule R d) d where
  traceEquiv := ProjCohomMod.evenDegEquiv R (le_refl d)

/-- Hyperplane class `h ∈ H^2(ℙ^d, R)` for `d ≥ 1`. -/
def projectiveHyperplaneClass (R : Type u) [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    ProjCohomMod R d 2 :=
  ⟨1, fun hnot ↦ False.elim (hnot ⟨by decide, by omega⟩)⟩

/-- Coordinate of the `r`-th cup power `h^[r]` of `projectiveHyperplaneClass` equals `1` for every
`r ≤ d`. -/
theorem coeff_cupPow_projectiveHyperplaneClass (R : Type u) [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    ∀ {r : ℕ} (_hr : r ≤ d),
      ((projectiveCupAlgebra R d).cupPow (projectiveHyperplaneClass R hd) r).coeff = 1
  | 0, _ => rfl
  | r + 1, hr => by
      have ih := coeff_cupPow_projectiveHyperplaneClass R hd (Nat.le_of_succ_le hr)
      change (if (2 * (r + 1)) % 2 = 0 ∧ 2 * (r + 1) ≤ 2 * d then
        ((projectiveCupAlgebra R d).cupPow (projectiveHyperplaneClass R hd) r).coeff * 1
        else 0) = 1
      have hcond : (2 * (r + 1)) % 2 = 0 ∧ 2 * (r + 1) ≤ 2 * d := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ite_true, ih, mul_one]

/-- Ground non-degeneracy witness for `ℙ^d`: over any nontrivial ring `R` and `d ≥ 1`, the `d`-th
cup power `h^[d] ∈ H^(2d)(ℙ^d, R)` is nonzero and has fundamental trace `1`. -/
theorem projectiveHyperplaneClass_pow_ne_zero (R : Type u) [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 1 ≤ d) :
    (projectiveCupAlgebra R d).cupPow (projectiveHyperplaneClass R hd) d ≠ 0 ∧
      (projectiveTraceForm R d).trace
        ((projectiveCupAlgebra R d).cupPow (projectiveHyperplaneClass R hd) d) = 1 := by
  have hcoeff := coeff_cupPow_projectiveHyperplaneClass R hd (le_refl d)
  refine ⟨?_, hcoeff⟩
  intro h0
  have hc0 : ((projectiveCupAlgebra R d).cupPow (projectiveHyperplaneClass R hd) d).coeff = 0 :=
    congrArg ProjCohomMod.coeff h0
  rw [hcoeff] at hc0
  exact one_ne_zero hc0

/-- Ground realization 2 for `ProperEtaleHom`: the finite degree-`m` power endomorphism
`φ_m : ℙ^1 → ℙ^1` (`[X : Y] ↦ [X^m : Y^m]`), pulling back `1 ↦ 1`, `h ↦ m • h` and pushing
forward `1 ↦ m • 1`, `h ↦ h`. -/
def projectiveLinePowerProperHom (R : Type u) [CommRing R] (m : ℕ) :
    ProperEtaleHom (projectiveCompactModule R 1) (projectiveCompactModule R 1) where
  pullback j :=
    { toFun := fun y ↦
        ⟨if j = 0 then y.coeff else if j = 2 then (m : R) * y.coeff else 0,
          fun hnot ↦ by
            have hj0 : j ≠ 0 := by omega
            have hj2 : j ≠ 2 := by omega
            simp only [hj0, hj2, ite_false]⟩
      map_add' := fun y₁ y₂ ↦ by
        apply ProjCohomMod.ext
        change (if j = 0 then y₁.coeff + y₂.coeff
            else if j = 2 then (m : R) * (y₁.coeff + y₂.coeff) else 0) =
          (if j = 0 then y₁.coeff else if j = 2 then (m : R) * y₁.coeff else 0) +
            (if j = 0 then y₂.coeff else if j = 2 then (m : R) * y₂.coeff else 0)
        split_ifs
        · rfl
        · exact mul_add (m : R) y₁.coeff y₂.coeff
        · exact (add_zero 0).symm
      map_smul' := fun a y ↦ by
        apply ProjCohomMod.ext
        change (if j = 0 then a * y.coeff else if j = 2 then (m : R) * (a * y.coeff) else 0) =
          a * (if j = 0 then y.coeff else if j = 2 then (m : R) * y.coeff else 0)
        split_ifs
        · rfl
        · ring
        · exact (mul_zero a).symm }
  pushforward i :=
    { toFun := fun x ↦
        ⟨if i = 0 then (m : R) * x.coeff else if i = 2 then x.coeff else 0,
          fun hnot ↦ by
            have hi0 : i ≠ 0 := by omega
            have hi2 : i ≠ 2 := by omega
            simp only [hi0, hi2, ite_false]⟩
      map_add' := fun x₁ x₂ ↦ by
        apply ProjCohomMod.ext
        change (if i = 0 then (m : R) * (x₁.coeff + x₂.coeff)
            else if i = 2 then x₁.coeff + x₂.coeff else 0) =
          (if i = 0 then (m : R) * x₁.coeff else if i = 2 then x₁.coeff else 0) +
            (if i = 0 then (m : R) * x₂.coeff else if i = 2 then x₂.coeff else 0)
        split_ifs
        · exact mul_add (m : R) x₁.coeff x₂.coeff
        · rfl
        · exact (add_zero 0).symm
      map_smul' := fun a x ↦ by
        apply ProjCohomMod.ext
        change (if i = 0 then (m : R) * (a * x.coeff) else if i = 2 then a * x.coeff else 0) =
          a * (if i = 0 then (m : R) * x.coeff else if i = 2 then x.coeff else 0)
        split_ifs
        · ring
        · rfl
        · exact (mul_zero a).symm }
  pullback_one := ProjCohomMod.ext rfl
  pullback_cup {i j k} h y₁ y₂ := by
    apply ProjCohomMod.ext
    change (if k = 0 then (if k % 2 = 0 ∧ k ≤ 2 * 1 then y₁.coeff * y₂.coeff else 0)
        else if k = 2 then
          (m : R) * (if k % 2 = 0 ∧ k ≤ 2 * 1 then y₁.coeff * y₂.coeff else 0)
        else 0) =
      (if k % 2 = 0 ∧ k ≤ 2 * 1 then
        (if i = 0 then y₁.coeff else if i = 2 then (m : R) * y₁.coeff else 0) *
          (if j = 0 then y₂.coeff else if j = 2 then (m : R) * y₂.coeff else 0)
      else 0)
    by_cases hi0 : i = 0
    · subst hi0
      have hk : j = k := by omega
      subst hk
      by_cases hj0 : j = 0
      · subst hj0
        simp only [ite_true]
      · by_cases hj2 : j = 2
        · subst hj2
          simp only [hj0, ite_false, ite_true, show 2 % 2 = 0 ∧ 2 ≤ 2 * 1 by decide, and_self]
          ring
        · have hnotj : ¬ (j % 2 = 0 ∧ j ≤ 2 * 1) := by omega
          simp only [hj0, hj2, hnotj, ite_false, mul_zero]
    · by_cases hi2 : i = 2
      · subst hi2
        by_cases hj0 : j = 0
        · subst hj0
          have hk2 : k = 2 := by omega
          subst hk2
          simp only [show (2 : ℕ) ≠ 0 by decide, ite_false, ite_true,
            show 2 % 2 = 0 ∧ 2 ≤ 2 * 1 by decide, and_self]
          ring
        · have hnotk0 : k ≠ 0 := by omega
          have hnotk2 : k ≠ 2 := by omega
          have hnotk : ¬ (k % 2 = 0 ∧ k ≤ 2 * 1) := by omega
          simp only [hnotk0, hnotk2, hnotk, ite_false]
      · have hnoti : ¬ (i % 2 = 0 ∧ i ≤ 2 * 1) := by omega
        rw [y₁.vanish hnoti]
        simp only [hi0, hi2, zero_mul, ite_self, mul_zero]
  proj_formula {i j k} h x y := by
    apply ProjCohomMod.ext
    change (if k = 0 then
          (m : R) * (if k % 2 = 0 ∧ k ≤ 2 * 1 then
            x.coeff * (if j = 0 then y.coeff else if j = 2 then (m : R) * y.coeff else 0) else 0)
        else if k = 2 then
          (if k % 2 = 0 ∧ k ≤ 2 * 1 then
            x.coeff * (if j = 0 then y.coeff else if j = 2 then (m : R) * y.coeff else 0) else 0)
        else 0) =
      (if k % 2 = 0 ∧ k ≤ 2 * 1 then
        (if i = 0 then (m : R) * x.coeff else if i = 2 then x.coeff else 0) * y.coeff
      else 0)
    by_cases hi0 : i = 0
    · subst hi0
      have hk : j = k := by omega
      subst hk
      by_cases hj0 : j = 0
      · subst hj0
        simp only [ite_true, show 0 % 2 = 0 ∧ 0 ≤ 2 * 1 by decide, and_self]
        ring
      · by_cases hj2 : j = 2
        · subst hj2
          simp only [hj0, ite_false, ite_true, show 2 % 2 = 0 ∧ 2 ≤ 2 * 1 by decide, and_self]
          ring
        · have hnotj : ¬ (j % 2 = 0 ∧ j ≤ 2 * 1) := by omega
          simp only [hj0, hj2, hnotj, ite_false]
    · by_cases hi2 : i = 2
      · subst hi2
        by_cases hj0 : j = 0
        · subst hj0
          have hk2 : k = 2 := by omega
          subst hk2
          simp only [show (2 : ℕ) ≠ 0 by decide, ite_false, ite_true,
            show 2 % 2 = 0 ∧ 2 ≤ 2 * 1 by decide, and_self]
        · have hnotk0 : k ≠ 0 := by omega
          have hnotk2 : k ≠ 2 := by omega
          have hnotk : ¬ (k % 2 = 0 ∧ k ≤ 2 * 1) := by omega
          simp only [show (2 : ℕ) ≠ 0 by decide, hnotk0, hnotk2, hnotk, ite_false]
      · have hnoti : ¬ (i % 2 = 0 ∧ i ≤ 2 * 1) := by omega
        rw [x.vanish hnoti]
        simp only [hi0, hi2, zero_mul, ite_self, mul_zero]

end AlgebraicGeometry.EtaleCohomology
